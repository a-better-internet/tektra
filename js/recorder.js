/*
 * Lossless recording. The signal engine hands over its finished output as
 * 32-bit float chunks, taken after the limiter and before the listening
 * level; this turns them into 24-bit PCM WAV files.
 *
 * Files are always 24-bit / 48 kHz. If the browser would not run its audio
 * at 48 kHz (some keep the sound device's own rate, such as 44.1 kHz), the
 * engine's output is converted with a windowed-sinc resampler: 64 taps per
 * output sample, Kaiser window, flat to 20 kHz, images and aliases more
 * than 120 dB down. At 48 kHz nothing is converted and the file holds the
 * engine's samples exactly.
 *
 * Long sessions: data is batched into Blobs, which browsers may keep on disk
 * rather than in memory, and a file that reaches the WAV format's 4 GB limit
 * (about 3.75 hours at 48 kHz) is finished and recording continues in the
 * next part with no gap between them.
 */

const BYTES_PER_FRAME = 6;            // 24-bit stereo
const MAX_DATA = 3_900_000_000;       // stay clear of the 4 GiB RIFF limit
const BATCH = 8 * 1024 * 1024;        // gather this much before making a Blob
export const FILE_RATE = 48000;
export const FILE_BITS = 24;

function bessel0(x) {
  let s = 1, t = 1;
  for (let k = 1; k < 40; k++) { t *= (x / (2 * k)) * (x / (2 * k)); s += t; }
  return s;
}

/* Streaming stereo sample-rate converter (interleaved in, interleaved out). */
export class Resampler {
  constructor(inRate, outRate, zeros = 32) {
    // the kernel spans the same number of output-rate zero crossings either way
    const half = Math.ceil(zeros / Math.min(1, outRate / inRate));
    this.inRate = inRate; this.outRate = outRate; this.half = half;
    this.inFrames = 0; this.outFrames = 0; this.cap = Infinity;
    const g = (a, b) => (b ? g(b, a % b) : a);
    const d = g(inRate, outRate);
    this.num = inRate / d; this.den = outRate / d;   // input samples per output, as a fraction
    // cutoff below the lower Nyquist, so 20 kHz passes and nothing folds back
    const cut = Math.min(1, outRate / inRate) * (outRate >= 44100 && inRate >= 44100 ? 20500 / 22050 : 0.9);
    this.cut = Math.min(cut, 0.95 * Math.min(1, outRate / inRate));
    this.P = 512;                                    // kernel phases per input sample
    const n = 2 * half * this.P + 1, beta = 12, b0 = bessel0(beta);
    this.k = new Float64Array(n + 1);
    for (let i = 0; i < n; i++) {
      const x = i / this.P - half;
      const sinc = x === 0 ? 1 : Math.sin(Math.PI * this.cut * x) / (Math.PI * this.cut * x);
      const r = x / half;
      this.k[i] = this.cut * sinc * bessel0(beta * Math.sqrt(Math.max(0, 1 - r * r))) / b0;
    }
    this.L = new Float64Array(0); this.R = new Float64Array(0); this.len = 0;
    this.base = 0;        // input index of L[0]
    this.ip = 0;          // input index of the next output, integer part
    this.fr = 0;          // and its fraction, in units of 1/den
    this.prime();
  }
  prime() {
    // start with half a kernel of silence so the first output is centred on sample 0
    this.append(new Float32Array(2 * this.half));
    this.ip = this.half;
  }
  append(data) {
    const n = data.length >> 1;
    if (this.len + n > this.L.length) {
      const cap = Math.max(1024, (this.len + n) * 2);
      const L = new Float64Array(cap), R = new Float64Array(cap);
      L.set(this.L.subarray(0, this.len)); R.set(this.R.subarray(0, this.len));
      this.L = L; this.R = R;
    }
    for (let i = 0; i < n; i++) { this.L[this.len + i] = data[2 * i]; this.R[this.len + i] = data[2 * i + 1]; }
    this.len += n;
  }
  /* Feed interleaved input; returns the interleaved output it makes possible. */
  push(data) {
    this.inFrames += data.length >> 1;
    this.append(data);
    return this.run(this.len);
  }
  /* Pad with silence and return the remaining output. */
  flush() {
    // exactly as many output frames as the input's duration holds
    this.cap = Math.round((this.inFrames * this.den) / this.num);
    this.append(new Float32Array(4 * this.half));
    return this.run(this.len);
  }
  run(limit) {
    const { half, P, k, num, den } = this;
    const out = [];
    const L = this.L, R = this.R;
    while (this.outFrames < this.cap) {
      const c = this.ip - this.base;                 // centre, relative to L[0]
      if (c + half + 1 > Math.min(limit, this.len)) break;
      const f = this.fr / den;                       // 0..1 past the centre sample
      let l = 0, r = 0;
      for (let j = -half + 1; j <= half; j++) {
        const x = (f - j + half) * P;                // kernel position for input c + j
        const xi = x | 0, xf = x - xi;
        const w = k[xi] + (k[xi + 1] - k[xi]) * xf;
        l += w * L[c + j]; r += w * R[c + j];
      }
      out.push(l, r);
      this.outFrames++;
      this.fr += num;
      this.ip += Math.floor(this.fr / den);
      this.fr %= den;
    }
    // drop input no longer needed
    const keep = this.ip - this.base - half - 1;
    if (keep > 4096) {
      this.L.copyWithin(0, keep, this.len); this.R.copyWithin(0, keep, this.len);
      this.len -= keep; this.base += keep;
    }
    return Float32Array.from(out);
  }
}

function wavHeader(sampleRate, dataBytes, info) {
  const enc = new TextEncoder();
  const fields = Object.entries(info)
    .filter(([, v]) => v)
    .map(([id, v]) => {
      const b = enc.encode(`${v}\0`);
      return { id, b, pad: b.length & 1 };
    });
  const listSize = 4 + fields.reduce((n, f) => n + 8 + f.b.length + f.pad, 0);
  const size = 12 + 24 + 8 + listSize + 8;
  const buf = new ArrayBuffer(size);
  const dv = new DataView(buf);
  const u8 = new Uint8Array(buf);
  let p = 0;
  const str = (s) => { for (let i = 0; i < s.length; i++) u8[p++] = s.charCodeAt(i); };
  const u32 = (v) => { dv.setUint32(p, v, true); p += 4; };
  const u16 = (v) => { dv.setUint16(p, v, true); p += 2; };
  str('RIFF'); u32(size - 8 + dataBytes); str('WAVE');
  str('fmt '); u32(16); u16(1); u16(2); u32(sampleRate); u32(sampleRate * BYTES_PER_FRAME); u16(BYTES_PER_FRAME); u16(24);
  str('LIST'); u32(listSize); str('INFO');
  for (const f of fields) {
    str(f.id); u32(f.b.length);
    u8.set(f.b, p); p += f.b.length;
    if (f.pad) u8[p++] = 0;
  }
  str('data'); u32(dataBytes);
  return buf;
}

export class WavRecorder {
  constructor(engineRate, meta = {}) {
    this.engineRate = engineRate;
    this.sampleRate = FILE_RATE;
    this.resampler = engineRate === FILE_RATE ? null : new Resampler(engineRate, FILE_RATE);
    this.wasConverted = !!this.resampler;
    this.meta = meta;
    this.files = [];
    this.part = 0;
    this.peak = 0;
    this.clipped = 0;
    this.totalFrames = 0;
    this.onFile = null;
    this.startPart();
  }

  startPart() {
    this.part++;
    this.blobs = [];
    this.pending = [];
    this.pendingBytes = 0;
    this.dataBytes = 0;
  }

  get seconds() { return this.totalFrames / this.sampleRate; }
  get bytes() { return this.files.reduce((n, f) => n + f.blob.size, 0) + this.dataBytes; }

  get converted() { return this.wasConverted; }

  /* Interleaved stereo float samples from the engine. */
  push(data) {
    this.encode(this.resampler ? this.resampler.push(data) : data);
  }

  encode(data) {
    const n = data.length;
    const bytes = new Uint8Array(n * 3);
    let peak = this.peak, clipped = this.clipped;
    for (let i = 0, o = 0; i < n; i++, o += 3) {
      let v = data[i];
      const a = v < 0 ? -v : v;
      if (a > peak) peak = a;
      if (a >= 1) { clipped++; v = v < 0 ? -1 : 1; }
      let q = Math.round(v * 8388607);
      if (q > 8388607) q = 8388607; else if (q < -8388608) q = -8388608;
      bytes[o] = q & 255;
      bytes[o + 1] = (q >> 8) & 255;
      bytes[o + 2] = (q >> 16) & 255;
    }
    this.peak = peak;
    this.clipped = clipped;
    this.write(bytes);
  }

  write(bytes) {
    const room = MAX_DATA - this.dataBytes;
    if (bytes.length > room) {
      const fit = room - (room % BYTES_PER_FRAME);
      if (fit > 0) this.append(bytes.subarray(0, fit));
      this.finishPart();
      this.startPart();
      this.write(bytes.subarray(fit));
      return;
    }
    this.append(bytes);
  }

  append(bytes) {
    this.pending.push(bytes);
    this.pendingBytes += bytes.length;
    this.dataBytes += bytes.length;
    this.totalFrames += bytes.length / BYTES_PER_FRAME;
    if (this.pendingBytes >= BATCH) this.flush();
  }

  flush() {
    if (!this.pending.length) return;
    this.blobs.push(new Blob(this.pending));
    this.pending = [];
    this.pendingBytes = 0;
  }

  finishPart() {
    this.flush();
    if (this.dataBytes === 0) return null;
    const date = new Date();
    const title = `${this.meta.title || 'Kybernetes'}${this.part > 1 || this.meta.multi ? ` · part ${this.part}` : ''}`;
    const head = wavHeader(this.sampleRate, this.dataBytes, {
      INAM: title,
      ISFT: 'Kybernetes',
      ICRD: date.toISOString().slice(0, 10),
      ICMT: this.meta.comment || '',
    });
    const file = {
      part: this.part,
      blob: new Blob([head, ...this.blobs], { type: 'audio/wav' }),
      seconds: this.dataBytes / BYTES_PER_FRAME / this.sampleRate,
    };
    this.files.push(file);
    this.blobs = [];
    this.dataBytes = 0;
    if (this.onFile) this.onFile(file);
    return file;
  }

  /* Finish the current part and return every file made. */
  finish() {
    if (this.resampler) { this.encode(this.resampler.flush()); this.resampler = null; }
    this.finishPart();
    return this.files;
  }
}

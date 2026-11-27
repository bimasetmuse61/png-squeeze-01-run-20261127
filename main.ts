// png-squeeze: an original lossless PNG re-encoder.
// Reads each /input/<id>/image.png (1280x720 RGBA), re-encodes it as the smallest
// valid PNG it can find (colour-type / palette reduction + per-row adaptive filters
// + zlib level 9), and writes /output/<id>/image.png. Deterministic: no clock,
// no randomness, no environment-dependent choices; the same input always yields
// the same bytes. Standard library only (node:fs, node:path, node:zlib).
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { deflateSync, inflateSync } from 'node:zlib';

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const W = 1280;
const H = 720;

/* ------------------------------------------------------------------ */
/* CRC-32 (ISO 3309) and PNG chunk writing                            */
/* ------------------------------------------------------------------ */
const CRC_TABLE = (() => {
  const t = new Int32Array(256);
  for (let n = 0; n < 256; n++) {
    let c = n;
    for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
    t[n] = c;
  }
  return t;
})();

function crc32(bytes, start, end) {
  let c = -1;
  for (let i = start; i < end; i++) c = CRC_TABLE[(c ^ bytes[i]) & 0xff] ^ (c >>> 8);
  return (c ^ -1) >>> 0;
}

const ascii = (s) => {
  const b = new Uint8Array(s.length);
  for (let i = 0; i < s.length; i++) b[i] = s.charCodeAt(i);
  return b;
};

function pngOf(chunks) {
  let size = 8;
  for (const [, data] of chunks) size += 12 + data.length;
  const out = new Uint8Array(size);
  const view = new DataView(out.buffer);
  out.set([137, 80, 78, 71, 13, 10, 26, 10], 0);
  let at = 8;
  for (const [type, data] of chunks) {
    view.setUint32(at, data.length);
    out.set(ascii(type), at + 4);
    out.set(data, at + 8);
    view.setUint32(at + 8 + data.length, crc32(out, at + 4, at + 8 + data.length));
    at += 12 + data.length;
  }
  return out;
}

function ihdrOf(width, height, ct) {
  const b = new Uint8Array(13);
  const v = new DataView(b.buffer);
  v.setUint32(0, width);
  v.setUint32(4, height);
  b[8] = 8; // bit depth
  b[9] = ct; // colour type
  b[10] = 0; // compression
  b[11] = 0; // filter method
  b[12] = 0; // no interlace
  return b;
}

/* ------------------------------------------------------------------ */
/* PNG decoding to RGBA (bit depth 8, colour types 0/2/3/4/6)        */
/* ------------------------------------------------------------------ */
function paethPredictor(left, above, upLeft) {
  const p = left + above - upLeft;
  const pa = p - left < 0 ? left - p : p - left;
  const pb = p - above < 0 ? above - p : p - above;
  const pc = p - upLeft < 0 ? upLeft - p : p - upLeft;
  if (pa <= pb && pa <= pc) return left;
  if (pb <= pc) return above;
  return upLeft;
}

function decodePng(buf) {
  const view = new DataView(buf.buffer, buf.byteOffset, buf.byteLength);
  if (buf.length < 8 || view.getUint32(0) !== 0x89504e47 || view.getUint32(4) !== 0x0d0a1a0a) {
    throw new Error('not a PNG');
  }
  let at = 8;
  let width = 0;
  let height = 0;
  let ct = 6;
  let plte = null;
  let trns = null;
  const idat = [];
  while (at + 8 <= buf.length) {
    const len = view.getUint32(at);
    const type = String.fromCharCode(buf[at + 4], buf[at + 5], buf[at + 6], buf[at + 7]);
    const data = buf.subarray(at + 8, at + 8 + len);
    if (type === 'IHDR') {
      width = view.getUint32(at + 8);
      height = view.getUint32(at + 12);
      if (data[8] !== 8 || data[12] !== 0) throw new Error('unsupported IHDR');
      ct = data[9];
    } else if (type === 'PLTE') {
      plte = data;
    } else if (type === 'tRNS') {
      trns = data;
    } else if (type === 'IDAT') {
      idat.push(data);
    } else if (type === 'IEND') {
      break;
    }
    at += 12 + len;
  }
  const ch = { 0: 1, 2: 3, 3: 1, 4: 2, 6: 4 }[ct];
  if (!ch) throw new Error('unsupported colour type ' + ct);
  let total = 0;
  for (const d of idat) total += d.length;
  const z = new Uint8Array(total);
  let o = 0;
  for (const d of idat) { z.set(d, o); o += d.length; }
  const raw = inflateSync(z);
  const rowBytes = width * ch;
  const rgba = new Uint8Array(width * height * 4);
  const prev = new Uint8Array(rowBytes);
  let rp = 0;
  for (let y = 0; y < height; y++) {
    const f = raw[rp++];
    const row = raw.subarray(rp, rp + rowBytes);
    rp += rowBytes;
    const out = new Uint8Array(rowBytes);
    if (f === 0) {
      out.set(row);
    } else if (f === 1) {
      for (let x = 0; x < rowBytes; x++) {
        const l = x >= ch ? out[x - ch] : 0;
        out[x] = (row[x] + l) & 0xff;
      }
    } else if (f === 2) {
      for (let x = 0; x < rowBytes; x++) out[x] = (row[x] + prev[x]) & 0xff;
    } else if (f === 3) {
      for (let x = 0; x < rowBytes; x++) {
        const l = x >= ch ? out[x - ch] : 0;
        out[x] = (row[x] + ((l + prev[x]) >> 1)) & 0xff;
      }
    } else if (f === 4) {
      for (let x = 0; x < rowBytes; x++) {
        const l = x >= ch ? out[x - ch] : 0;
        const u = prev[x];
        const ul = x >= ch ? prev[x - ch] : 0;
        out[x] = (row[x] + paethPredictor(l, u, ul)) & 0xff;
      }
    } else {
      throw new Error('bad filter ' + f);
    }
    prev.set(out);
    // Expand the row to RGBA.
    let d = y * width * 4;
    if (ct === 6) {
      rgba.set(out, d);
    } else if (ct === 2) {
      for (let x = 0; x < width; x++) {
        rgba[d] = out[x * 3]; rgba[d + 1] = out[x * 3 + 1]; rgba[d + 2] = out[x * 3 + 2]; rgba[d + 3] = 255;
        d += 4;
      }
    } else if (ct === 0) {
      const key = trns && trns.length >= 2 ? (trns[0] << 8) | trns[1] : -1;
      for (let x = 0; x < width; x++) {
        const g = out[x];
        rgba[d] = g; rgba[d + 1] = g; rgba[d + 2] = g;
        rgba[d + 3] = g === key ? 0 : 255;
        d += 4;
      }
    } else if (ct === 4) {
      for (let x = 0; x < width; x++) {
        const g = out[x * 2];
        rgba[d] = g; rgba[d + 1] = g; rgba[d + 2] = g; rgba[d + 3] = out[x * 2 + 1];
        d += 4;
      }
    } else if (ct === 3) {
      if (!plte) throw new Error('palette PNG without PLTE');
      for (let x = 0; x < width; x++) {
        const i = out[x];
        rgba[d] = plte[i * 3]; rgba[d + 1] = plte[i * 3 + 1]; rgba[d + 2] = plte[i * 3 + 2];
        rgba[d + 3] = trns && i < trns.length ? trns[i] : 255;
        d += 4;
      }
    }
  }
  return { width, height, rgba };
}

/* ------------------------------------------------------------------ */
/* Image analysis                                                     */
/* ------------------------------------------------------------------ */
function analyse(rgba) {
  const n = rgba.length >>> 2;
  let opaque = true;
  let grey = true;
  const counts = new Map();
  let many = false;
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    const r = rgba[d], g = rgba[d + 1], b = rgba[d + 2], a = rgba[d + 3];
    if (a !== 255) opaque = false;
    if (r !== g || r !== b) grey = false;
    if (!many) {
      const key = r * 16777216 + g * 65536 + b * 256 + a;
      const k = counts.get(key);
      if (k === undefined) {
        if (counts.size === 256) many = true;
        else counts.set(key, 1);
      } else counts.set(key, k + 1);
    }
  }
  let colours = null;
  if (!many) {
    colours = [];
    for (const [key, count] of counts) {
      colours.push({
        r: (key / 16777216) | 0, g: ((key / 65536) | 0) & 255,
        b: ((key / 256) | 0) & 255, a: key & 255, count, key,
      });
    }
  }
  return { opaque, grey, colours };
}

/** The one fully transparent value the image may key by tRNS (types 0/2). */
function transparentKey(rgba, grey) {
  let key = -1;
  for (let d = 0; d < rgba.length; d += 4) {
    const a = rgba[d + 3];
    if (a === 255) continue;
    if (a !== 0) return -1;
    const v = grey ? rgba[d] : rgba[d] * 65536 + rgba[d + 1] * 256 + rgba[d + 2];
    if (key === -1) key = v;
    else if (key !== v) return -1;
  }
  if (key === -1) return -1;
  for (let d = 0; d < rgba.length; d += 4) {
    if (rgba[d + 3] !== 255) continue;
    const v = grey ? rgba[d] : rgba[d] * 65536 + rgba[d + 1] * 256 + rgba[d + 2];
    if (v === key) return -1;
  }
  return key;
}

/* ------------------------------------------------------------------ */
/* Candidate forms: {ct, samples, plte, trns}                        */
/* ------------------------------------------------------------------ */
function samplesOf(rgba, ct) {
  const n = rgba.length >>> 2;
  const ch = { 0: 1, 2: 3, 4: 2, 6: 4 }[ct];
  const out = new Uint8Array(n * ch);
  for (let i = 0, d = 0, s = 0; i < n; i++, d += 4, s += ch) {
    if (ct === 0) out[s] = rgba[d];
    else if (ct === 4) { out[s] = rgba[d]; out[s + 1] = rgba[d + 3]; }
    else if (ct === 2) { out[s] = rgba[d]; out[s + 1] = rgba[d + 1]; out[s + 2] = rgba[d + 2]; }
    else { out[s] = rgba[d]; out[s + 1] = rgba[d + 1]; out[s + 2] = rgba[d + 2]; out[s + 3] = rgba[d + 3]; }
  }
  return out;
}

/** Palette form for a colour list in a given entry order. */
function paletteForm(rgba, colours, order) {
  const lum = (c) => 299 * c.r + 587 * c.g + 114 * c.b;
  let entries;
  if (order === 'nearest') {
    // Greedy nearest-neighbour walk through colour space: spatially adjacent
    // colours get adjacent indices, so Sub/Paeth residuals stay tiny.
    const rest = [...colours].sort((x, y) => y.count - x.count || x.key - y.key);
    const transparent = rest.filter((c) => c.a !== 255).sort((x, y) => x.a - y.a || y.count - x.count);
    const opaque = rest.filter((c) => c.a === 255);
    const walk = (list) => {
      if (list.length === 0) return [];
      const out = [];
      const used = new Uint8Array(list.length);
      out.push(list[0]);
      used[0] = 1;
      for (let k = 1; k < list.length; k++) {
        const c = out[out.length - 1];
        let bestJ = -1;
        let bestD = Infinity;
        for (let j = 0; j < list.length; j++) {
          if (used[j]) continue;
          const o = list[j];
          const dr = c.r - o.r, dg = c.g - o.g, db = c.b - o.b;
          const d = dr * dr * 3 + dg * dg * 4 + db * db * 2;
          if (d < bestD) { bestD = d; bestJ = j; }
        }
        out.push(list[bestJ]);
        used[bestJ] = 1;
      }
      return out;
    };
    entries = [...walk(transparent), ...walk(opaque)];
  } else if (order === 'first') {
    entries = [...colours]; // colours arrive in first-occurrence order
  } else {
    entries = [...colours].sort((x, y) => {
      const ta = x.a === 255 ? 1 : 0;
      const tb = y.a === 255 ? 1 : 0;
      if (ta !== tb) return ta - tb; // transparent entries first: short tRNS
      if (ta === 0 && x.a !== y.a) return x.a - y.a;
      if (order === 'luminance') return lum(x) - lum(y) || x.key - y.key;
      return y.count - x.count || x.key - y.key; // by count
    });
  }
  const index = new Map();
  const plte = new Uint8Array(entries.length * 3);
  const trns = new Uint8Array(entries.length);
  let lastNonOpaque = -1;
  for (let i = 0; i < entries.length; i++) {
    const c = entries[i];
    index.set(c.key, i);
    plte[i * 3] = c.r; plte[i * 3 + 1] = c.g; plte[i * 3 + 2] = c.b;
    trns[i] = c.a;
    if (c.a !== 255) lastNonOpaque = i;
  }
  const n = rgba.length >>> 2;
  const indices = new Uint8Array(n);
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    indices[i] = index.get(rgba[d] * 16777216 + rgba[d + 1] * 65536 + rgba[d + 2] * 256 + rgba[d + 3]);
  }
  return {
    ct: 3, samples: indices, plte,
    trns: lastNonOpaque < 0 ? null : trns.subarray(0, lastNonOpaque + 1),
  };
}

function buildForms(rgba, info) {
  const forms = [];
  const { opaque, grey, colours } = info;
  if (colours) {
    for (const order of ['count', 'luminance', 'first', 'nearest']) {
      const f = paletteForm(rgba, colours, order);
      f.label = 'pal-' + order;
      forms.push(f);
    }
    if (grey) forms.push({ ct: 0, samples: samplesOf(rgba, 0), plte: null, trns: null, label: 'grey' });
    return forms; // a palette is at most a third of RGB(A); skip the rest
  }
  if (grey) {
    const key = transparentKey(rgba, true);
    if (key >= 0) {
      const trns = new Uint8Array(2);
      trns[0] = (key >> 8) & 255; trns[1] = key & 255;
      forms.push({ ct: 0, samples: samplesOf(rgba, 0), plte: null, trns, label: 'grey-trns' });
    } else if (opaque) {
      forms.push({ ct: 0, samples: samplesOf(rgba, 0), plte: null, trns: null, label: 'grey' });
    } else {
      forms.push({ ct: 4, samples: samplesOf(rgba, 4), plte: null, trns: null, label: 'grey-alpha' });
    }
    return forms;
  }
  if (opaque) {
    forms.push({ ct: 2, samples: samplesOf(rgba, 2), plte: null, trns: null, label: 'rgb' });
    return forms;
  }
  const key = transparentKey(rgba, false);
  if (key >= 0) {
    // tRNS for colour type 2 is one RGB triple, each channel a 16-bit sample
    // holding the 8-bit value (high byte 0, low byte the value).
    const t = new Uint8Array(6);
    t[0] = 0; t[1] = (key >> 16) & 255;
    t[2] = 0; t[3] = (key >> 8) & 255;
    t[4] = 0; t[5] = key & 255;
    forms.push({ ct: 2, samples: samplesOf(rgba, 2), plte: null, trns: t, label: 'rgb-trns' });
  }
  forms.push({ ct: 6, samples: rgba, plte: null, trns: null, label: 'rgba' });
  return forms;
}

/* ------------------------------------------------------------------ */
/* Filtering: all five fixed filters plus min-sum adaptive            */
/* ------------------------------------------------------------------ */
const BPP = { 0: 1, 2: 3, 3: 1, 4: 2, 6: 4 };

/* ------------------------------------------------------------------ */
/* The unfiltered stream (filter byte 0 on every row): a cheap second */
/* screening signal, since flat images often compress best unfiltered.*/
/* ------------------------------------------------------------------ */
function noneStream(samples, width, height, bpp) {
  const rowBytes = width * bpp;
  const stride = rowBytes + 1;
  const out = new Uint8Array(stride * height);
  for (let y = 0; y < height; y++) {
    out[y * stride] = 0;
    out.set(samples.subarray(y * rowBytes, (y + 1) * rowBytes), y * stride + 1);
  }
  return out;
}

/* ------------------------------------------------------------------ */
/* Filtering                                                          */
/*                                                                    */
/* One pass over the samples evaluates all five PNG filters for every */
/* row; the minimum-sum heuristic (PNG spec section 12.8) picks a     */
/* filter per row. `filterPass` returns the min-sum stream, and, when */
/* asked, the five fixed-filter streams too. The min-entropy and      */
/* fewest-pairs heuristics were tried and never beat min-sum or the    */
/* brute-force search on the practice set, so they are not computed.   */
/* ------------------------------------------------------------------ */
function filterPass(samples, width, height, bpp, wantFixed) {
  const rowBytes = width * bpp;
  const stride = rowBytes + 1;
  const minsum = new Uint8Array(stride * height);
  const fixed = wantFixed ? Array.from({ length: 5 }, () => new Uint8Array(stride * height)) : null;
  const rows = Array.from({ length: 5 }, () => new Uint8Array(rowBytes));
  const sums = new Float64Array(5);
  for (let y = 0; y < height; y++) {
    const base = y * rowBytes;
    const cur = samples.subarray(base, base + rowBytes);
    const prev = y > 0 ? samples.subarray(base - rowBytes, base) : null;
    for (let f = 0; f < 5; f++) sums[f] = 0;
    const r0 = rows[0], r1 = rows[1], r2 = rows[2], r3 = rows[3], r4 = rows[4];
    for (let x = 0; x < rowBytes; x++) {
      const v = cur[x];
      const l = x >= bpp ? cur[x - bpp] : 0;
      const u = prev ? prev[x] : 0;
      const ul = prev && x >= bpp ? prev[x - bpp] : 0;
      let b = v;
      r0[x] = b;
      let s = b >= 128 ? b - 256 : b; sums[0] += s < 0 ? -s : s;
      b = (v - l) & 255;
      r1[x] = b;
      s = b >= 128 ? b - 256 : b; sums[1] += s < 0 ? -s : s;
      b = (v - u) & 255;
      r2[x] = b;
      s = b >= 128 ? b - 256 : b; sums[2] += s < 0 ? -s : s;
      b = (v - ((l + u) >> 1)) & 255;
      r3[x] = b;
      s = b >= 128 ? b - 256 : b; sums[3] += s < 0 ? -s : s;
      b = (v - paethPredictor(l, u, ul)) & 255;
      r4[x] = b;
      s = b >= 128 ? b - 256 : b; sums[4] += s < 0 ? -s : s;
    }
    let best = 0;
    for (let f = 1; f < 5; f++) if (sums[f] < sums[best]) best = f;
    const at = y * stride;
    if (fixed) {
      for (let f = 0; f < 5; f++) {
        fixed[f][at] = f;
        fixed[f].set(rows[f], at + 1);
      }
    }
    minsum[at] = best;
    minsum.set(rows[best], at + 1);
  }
  return { fixed, minsum };
}

/**
 * Brute-force filter search: for each row, try all five filters and keep the
 * one whose zlib stream (level 6) is smallest when compressed right after
 * the 32 KiB already chosen before it, as a dictionary. This weighs each
 * row by its real incremental cost instead of a heuristic.
 */
function bruteStream(fixed, width, height, bpp) {
  const rowBytes = width * bpp;
  const stride = rowBytes + 1;
  const out = new Uint8Array(stride * height);
  for (let y = 0; y < height; y++) {
    const at = y * stride;
    const start = at - 32768 < 0 ? 0 : at - 32768;
    const before = out.subarray(start, at);
    let bestF = 0;
    let bestLen = Infinity;
    for (let f = 0; f < 5; f++) {
      const trial = fixed[f].subarray(at, at + stride);
      const opts = before.length === 0
        ? { level: 6, memLevel: 9 }
        : { level: 6, memLevel: 9, dictionary: before };
      const len = deflateSync(trial, opts).length;
      if (len < bestLen) { bestLen = len; bestF = f; }
    }
    out.set(fixed[bestF].subarray(at, at + stride), at);
  }
  return out;
}

const CHUNK_OVERHEAD = (form) =>
  (form.plte ? 12 + form.plte.length : 0) + (form.trns ? 12 + form.trns.length : 0);

/* ------------------------------------------------------------------ */
/* Encode one image                                                   */
/*                                                                    */
/* Phase 1 screens every form by its min-sum stream at zlib level 9.  */
/* Phase 2 takes the best form, runs the brute-force filter search on  */
/* it, and deflates every candidate stream at level 9, keeping the    */
/* smallest PNG (the runner-up form only contributes its screened     */
/* min-sum PNG). The winner is re-deflated under other zlib strategies */
/* and, when it is large, by the optimal-parsing deflate below.       */
/* ------------------------------------------------------------------ */
function encodeImage(rgba, width, height) {
  const info = analyse(rgba);
  const forms = buildForms(rgba, info);
  const screened = [];
  for (const form of forms) {
    const bpp = BPP[form.ct];
    const { minsum } = filterPass(form.samples, width, height, bpp, false);
    const deflated = deflateSync(minsum, { level: 9, memLevel: 9 });
    // A form whose best filter is None can look worse than it is under
    // min-sum alone, so screen by the better of the two streams.
    const none = noneStream(form.samples, width, height, bpp);
    const deflatedNone = deflateSync(none, { level: 9, memLevel: 9 });
    const bestDeflated = deflatedNone.length < deflated.length ? deflatedNone : deflated;
    screened.push({ form, minsum, deflated: bestDeflated, bytes: bestDeflated.length + CHUNK_OVERHEAD(form) });
  }
  screened.sort((a, b) => a.bytes - b.bytes);
  let best = null; // {png, buf, form, strategy, deflen}
  if (screened.length > 1) {
    const second = screened[1];
    best = {
      png: assemblePng(second.form, width, height, second.deflated),
      buf: second.minsum, form: second.form, strategy: 'minsum', deflen: second.deflated.length,
    };
  }
  const first = screened[0];
  {
    const { form, minsum } = first;
    const bpp = BPP[form.ct];
    const { fixed } = filterPass(form.samples, width, height, bpp, true);
    const brute = bruteStream(fixed, width, height, bpp);
    const candidates = [...fixed, minsum, brute];
    const names = ['none', 'sub', 'up', 'avg', 'paeth', 'minsum', 'brute'];
    for (let s = 0; s < candidates.length; s++) {
      const deflated = deflateSync(candidates[s], { level: 9, memLevel: 9 });
      const png = assemblePng(form, width, height, deflated);
      if (best === null || png.length < best.png.length) {
        best = { png, buf: candidates[s], form, strategy: names[s], deflen: deflated.length };
      }
    }
  }
  // Re-deflate the winning filtered stream under other zlib strategies; a
  // filtered-data or run-length strategy sometimes beats the default.
  for (const opts of [{ strategy: 1 }, { strategy: 3 }, { strategy: 4 }, { memLevel: 8 }]) {
    const deflated = deflateSync(best.buf, { level: 9, memLevel: 9, ...opts });
    const png = assemblePng(best.form, width, height, deflated);
    if (png.length < best.png.length) best = { png, buf: best.buf, form: best.form, strategy: best.strategy, deflen: deflated.length };
  }
  // Optimal-parsing deflate for large winners: worth its work only when the
  // zlib stream is big. The result is verified by re-inflating before use;
  // any failure falls back to the zlib stream.
  if (best.deflen > 40000) {
    try {
      const custom = customDeflate(best.buf);
      if (custom && custom.length < best.deflen) {
        const back = inflateSync(custom);
        let ok = back.length === best.buf.length;
        if (ok) for (let i = 0; i < back.length; i++) if (back[i] !== best.buf[i]) { ok = false; break; }
        if (ok) {
          const png = assemblePng(best.form, width, height, custom);
          if (png.length < best.png.length) best = { png, buf: best.buf, form: best.form, strategy: 'custom', deflen: custom.length };
        }
      }
    } catch {
      // fall back to the zlib stream
    }
  }
  if (process.env.PSQ_DEBUG) {
    console.error(`  winner: ${best.form.label ?? 'ct' + best.form.ct} strategy=${best.strategy} bytes=${best.png.length}`);
  }
  return best.png;
}

function assemblePng(form, width, height, deflated) {
  const chunks = [['IHDR', ihdrOf(width, height, form.ct)]];
  if (form.plte) chunks.push(['PLTE', form.plte]);
  if (form.trns) chunks.push(['tRNS', form.trns]);
  chunks.push(['IDAT', new Uint8Array(deflated)]);
  chunks.push(['IEND', new Uint8Array(0)]);
  return pngOf(chunks);
}

/* ------------------------------------------------------------------ */
/* Optimal-parsing DEFLATE (own implementation, RFC 1951)             */
/*                                                                    */
/* zlib's lazy matching leaves a few percent on the table for filtered */
/* screenshot data. This compressor finds matches with hash chains,   */
/* picks the parse by shortest path under the block's Huffman costs,   */
/* refines those costs once from the first parse's statistics, and    */
/* writes one dynamic Huffman block. It is deterministic and bounded:  */
/* chain depth and match length are capped, so its work scales with    */
/* the input size, never with the clock.                               */
/* ------------------------------------------------------------------ */
const LEN_BASE = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const LEN_EXTRA = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];
const DIST_BASE = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577];
const DIST_EXTRA = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13];

const LEN_SYM = new Uint8Array(259);
for (let len = 3; len <= 258; len++) {
  let s = 28;
  while (len < LEN_BASE[s]) s--;
  LEN_SYM[len] = s;
}
const DIST_SYM = new Uint8Array(32769);
for (let d = 1; d <= 32768; d++) {
  let s = 29;
  while (d < DIST_BASE[s]) s--;
  DIST_SYM[d] = s;
}
const lenSymOf = (len) => LEN_SYM[len];
const distSymOf = (d) => DIST_SYM[d];

/* ---------------- Huffman: lengths from frequencies, max 15 ------- */
// Length-limited Huffman codes: build a plain Huffman tree, clamp any
// length over maxBits, then repair the Kraft sum back to exactly 1 by
// lengthening the rarest codes (and shortening the most frequent ones if
// the sum undershoots). Any length multiset with Kraft sum 1 is a valid
// complete prefix code, so the canonical assignment always works.
function buildLengths(freqs, maxBits) {
  const n = freqs.length;
  const lengths = new Int32Array(n);
  const active = [];
  for (let i = 0; i < n; i++) if (freqs[i] > 0) active.push(i);
  if (active.length === 0) {
    // No symbol used: still hand back a complete two-code alphabet.
    lengths[0] = 1;
    if (n > 1) lengths[1] = 1;
    return lengths;
  }
  if (active.length === 1) {
    lengths[active[0]] = 1;
    // Pad to two codes so the alphabet is complete.
    const other = active[0] === 0 ? 1 : 0;
    if (other < n) lengths[other] = 1;
    return lengths;
  }
  // Min-heap of [freq, tiebreak, nodeSymbols]; builds the Huffman tree.
  const heap = [];
  const push = (item) => {
    heap.push(item);
    let i = heap.length - 1;
    while (i > 0) {
      const p = (i - 1) >> 1;
      if (heap[p][0] < heap[i][0] || (heap[p][0] === heap[i][0] && heap[p][1] <= heap[i][1])) break;
      [heap[p], heap[i]] = [heap[i], heap[p]];
      i = p;
    }
  };
  const pop = () => {
    const top = heap[0];
    const last = heap.pop();
    if (heap.length > 0) {
      heap[0] = last;
      let i = 0;
      for (;;) {
        const l = i * 2 + 1, r = l + 1;
        let m = i;
        if (l < heap.length && (heap[l][0] < heap[m][0] || (heap[l][0] === heap[m][0] && heap[l][1] < heap[m][1]))) m = l;
        if (r < heap.length && (heap[r][0] < heap[m][0] || (heap[r][0] === heap[m][0] && heap[r][1] < heap[m][1]))) m = r;
        if (m === i) break;
        [heap[m], heap[i]] = [heap[i], heap[m]];
        i = m;
      }
    }
    return top;
  };
  let tie = 0;
  for (const s of active) push([freqs[s], tie++, [s]]);
  while (heap.length > 1) {
    const a = pop();
    const b = pop();
    for (const s of a[2]) lengths[s]++;
    for (const s of b[2]) lengths[s]++;
    push([a[0] + b[0], tie++, a[2].concat(b[2])]);
  }
  // Clamp over-long codes, then repair the Kraft sum to exactly 1.
  for (const s of active) if (lengths[s] > maxBits) lengths[s] = maxBits;
  const kraft = () => {
    let k = 0;
    for (const s of active) k += 2 ** -lengths[s];
    return k;
  };
  const byFreqAsc = [...active].sort((a, b) => freqs[a] - freqs[b] || a - b);
  const byFreqDesc = [...byFreqAsc].reverse();
  let guard = 0;
  while (kraft() > 1 + 1e-12 && guard++ < 100000) {
    // Lengthen the rarest code that can still grow.
    let done = false;
    for (const s of byFreqAsc) {
      if (lengths[s] < maxBits) { lengths[s]++; done = true; break; }
    }
    if (!done) break;
  }
  guard = 0;
  while (kraft() < 1 - 1e-12 && guard++ < 100000) {
    // Shorten the most frequent code that can still shrink.
    let done = false;
    for (const s of byFreqDesc) {
      if (lengths[s] > 1) { lengths[s]--; done = true; break; }
    }
    if (!done) break;
  }
  return lengths;
}

/** Canonical Huffman codes from lengths: returns {codes, lengths}. */
function canonicalCodes(lengths) {
  const n = lengths.length;
  const maxLen = Math.max(...lengths);
  const blCount = new Int32Array(maxLen + 1);
  for (let i = 0; i < n; i++) if (lengths[i] > 0) blCount[lengths[i]]++;
  const nextCode = new Int32Array(maxLen + 1);
  let code = 0;
  for (let l = 1; l <= maxLen; l++) {
    code = (code + blCount[l - 1]) << 1;
    nextCode[l] = code;
  }
  const codes = new Int32Array(n);
  for (let i = 0; i < n; i++) {
    if (lengths[i] > 0) codes[i] = nextCode[lengths[i]]++;
  }
  return { codes, lengths };
}

/* ---------------- Bit writer --------------------------------------- */
class BitWriter {
  constructor() { this.bytes = []; this.acc = 0; this.nbits = 0; }
  write(value, len) {
    this.acc |= (value & ((1 << len) - 1)) << this.nbits;
    this.nbits += len;
    while (this.nbits >= 8) {
      this.bytes.push(this.acc & 255);
      this.acc >>>= 8;
      this.nbits -= 8;
    }
  }
  // Write a Huffman code, most-significant bit first.
  writeCode(code, len) {
    for (let i = len - 1; i >= 0; i--) this.write((code >> i) & 1, 1);
  }
  finish() {
    if (this.nbits > 0) this.bytes.push(this.acc & 255);
    return Uint8Array.from(this.bytes);
  }
}

/* ---------------- Optimal parse ------------------------------------ */
const HASH_BITS = 15;
const HASH_SIZE = 1 << HASH_BITS;
const HASH_MASK = HASH_SIZE - 1;
const OPT_CHAIN_DEPTH = 32;
const MAX_MATCH = 258;
const MIN_MATCH = 3;

function hash3(d, i) {
  return (((d[i] << 10) ^ (d[i + 1] << 5) ^ d[i + 2]) & HASH_MASK);
}

// Find match candidates at position i: returns array of [len, dist] with
// strictly increasing lengths (nearest distance for each length).
function findMatches(d, i, head, prev) {
  const n = d.length;
  const maxLen = Math.min(MAX_MATCH, n - i);
  if (maxLen < MIN_MATCH) return null;
  const h = hash3(d, i);
  let j = head[h];
  const out = [];
  let bestLen = MIN_MATCH - 1;
  let steps = 0;
  while (j >= 0 && steps < OPT_CHAIN_DEPTH) {
    const dist = i - j;
    if (dist > 32768) break;
    // Quick check: must beat bestLen to be worth a full compare.
    if (d[j + bestLen] === d[i + bestLen] && d[j] === d[i]) {
      let len = 0;
      while (len < maxLen && d[j + len] === d[i + len]) len++;
      if (len > bestLen) {
        bestLen = len;
        out.push([len, dist]);
        if (len === maxLen) break;
      }
    }
    j = prev[j];
    steps++;
  }
  return out.length ? out : null;
}

// Parse with the given per-symbol costs. Returns {symbols, litFreq, distFreq}
// symbols: array of [kind, a, b]: kind 0 literal a; kind 1 match (len a, dist b).
function parse(d, litCost, lenCost, distCost) {
  const n = d.length;
  const head = new Int32Array(HASH_SIZE).fill(-1);
  const prev = new Int32Array(n).fill(-1);
  const cost = new Float64Array(n + 1).fill(Infinity);
  const choiceLen = new Int16Array(n + 1); // 0 = literal, else match length
  const choiceDist = new Int32Array(n + 1);
  cost[0] = 0;
  for (let i = 0; i < n; i++) {
    const c = cost[i];
    if (c === Infinity) continue;
    // Literal.
    const lc = c + litCost[d[i]];
    if (lc < cost[i + 1]) { cost[i + 1] = lc; choiceLen[i + 1] = 0; }
    // Matches: the table holds positions < i only (insert i afterwards,
    // so a position can never match itself at distance 0). Walk the hash
    // chain; a candidate only counts when it beats the best length so far.
    if (i + MIN_MATCH <= n) {
      const maxLen = n - i < MAX_MATCH ? n - i : MAX_MATCH;
      const h = ((d[i] << 10) ^ (d[i + 1] << 5) ^ d[i + 2]) & HASH_MASK;
      let j = head[h];
      let bestLen = MIN_MATCH - 1;
      let steps = 0;
      while (j >= 0 && steps < OPT_CHAIN_DEPTH) {
        const dist = i - j;
        if (dist > 32768) break;
        if (d[j] === d[i] && d[j + bestLen] === d[i + bestLen]) {
          let len = 0;
          while (len < maxLen && d[j + len] === d[i + len]) len++;
          if (len > bestLen) {
            bestLen = len;
            const ls = LEN_SYM[len];
            const ds = DIST_SYM[dist];
            const mc = c + lenCost[257 + ls] + LEN_EXTRA[ls] + distCost[ds] + DIST_EXTRA[ds];
            if (mc < cost[i + len]) {
              cost[i + len] = mc;
              choiceLen[i + len] = len;
              choiceDist[i + len] = dist;
            }
            if (len === maxLen) break;
          }
        }
        j = prev[j];
        steps++;
      }
    }
    if (i + 2 < n) {
      const h = hash3(d, i);
      prev[i] = head[h];
      head[h] = i;
    }
  }
  // Backtrack.
  const symbols = [];
  const litFreq = new Float64Array(288);
  const distFreq = new Float64Array(30);
  let i = n;
  const rev = [];
  while (i > 0) {
    const len = choiceLen[i];
    if (len === 0) {
      rev.push([0, d[i - 1], 0]);
      i -= 1;
    } else {
      rev.push([1, len, choiceDist[i]]);
      i -= len;
    }
  }
  rev.reverse();
  for (const [kind, a, b] of rev) {
    symbols.push([kind, a, b]);
    if (kind === 0) litFreq[a]++;
    else { litFreq[257 + lenSymOf(a)]++; distFreq[distSymOf(b)]++; }
  }
  litFreq[256]++; // end of block
  return { symbols, litFreq, distFreq };
}

/* ---------------- Emit one dynamic block --------------------------- */
const CL_ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];

function emitBlock(w, symbols, litLens, distLens) {
  const litCodes = canonicalCodes(litLens);
  const distCodes = canonicalCodes(distLens);
  // Trim trailing zero lengths.
  let hlit = 288;
  while (hlit > 257 && litLens[hlit - 1] === 0) hlit--;
  let hdist = 30;
  while (hdist > 1 && distLens[hdist - 1] === 0) hdist--;
  const allLens = [];
  for (let i = 0; i < hlit; i++) allLens.push(litLens[i]);
  for (let i = 0; i < hdist; i++) allLens.push(distLens[i]);
  // RLE-encode the lengths.
  const rle = [];
  for (let i = 0; i < allLens.length;) {
    const v = allLens[i];
    let run = 1;
    while (i + run < allLens.length && allLens[i + run] === v) run++;
    if (v === 0) {
      let left = run;
      while (left >= 11) { const take = Math.min(left, 138); rle.push([18, take]); left -= take; }
      if (left >= 3) { rle.push([17, left]); left = 0; }
      while (left-- > 0) rle.push([0, 0]);
    } else {
      rle.push([v, 0]);
      let left = run - 1;
      while (left >= 3) { const take = Math.min(left, 6); rle.push([16, take]); left -= take; }
      while (left-- > 0) rle.push([v, 0]);
    }
    i += run;
  }
  const clFreq = new Float64Array(19);
  for (const [s] of rle) clFreq[s]++;
  const clLens = buildLengths(clFreq, 7);
  const clCodes = canonicalCodes(clLens);
  let hclen = 19;
  while (hclen > 4 && clLens[CL_ORDER[hclen - 1]] === 0) hclen--;
  w.write(1, 1); // BFINAL
  w.write(2, 2); // BTYPE dynamic
  w.write(hlit - 257, 5);
  w.write(hdist - 1, 5);
  w.write(hclen - 4, 4);
  for (let i = 0; i < hclen; i++) w.write(clLens[CL_ORDER[i]], 3);
  for (const [s, extra] of rle) {
    w.writeCode(clCodes.codes[s], clLens[s]);
    if (s === 16) w.write(extra - 3, 2);
    else if (s === 17) w.write(extra - 3, 3);
    else if (s === 18) w.write(extra - 11, 7);
  }
  for (const [kind, a, b] of symbols) {
    if (kind === 0) {
      w.writeCode(litCodes.codes[a], litLens[a]);
    } else {
      const ls = lenSymOf(a);
      w.writeCode(litCodes.codes[257 + ls], litLens[257 + ls]);
      if (LEN_EXTRA[ls]) w.write(a - LEN_BASE[ls], LEN_EXTRA[ls]);
      const ds = distSymOf(b);
      w.writeCode(distCodes.codes[ds], distLens[ds]);
      if (DIST_EXTRA[ds]) w.write(b - DIST_BASE[ds], DIST_EXTRA[ds]);
    }
  }
  w.writeCode(litCodes.codes[256], litLens[256]);
}

/* ---------------- Top level ---------------------------------------- */
function adler32(bytes) {
  let a = 1, b = 0;
  for (let i = 0; i < bytes.length;) {
    const end = Math.min(bytes.length, i + 5552);
    for (; i < end; i++) { a += bytes[i]; b += a; }
    a %= 65521; b %= 65521;
  }
  return ((b << 16) | a) >>> 0;
}

function compress(data) {
  // Iteration 1: fixed-Huffman costs.
  const fixedLit = new Float64Array(288);
  for (let i = 0; i < 288; i++) fixedLit[i] = i < 144 ? 8 : i < 256 ? 9 : i < 280 ? 7 : 8;
  const fixedLen = new Float64Array(288);
  for (let s = 257; s < 286; s++) fixedLen[s] = fixedLit[s];
  const fixedDist = new Float64Array(30).fill(5);
  let parsed = parse(data, fixedLit, fixedLen, fixedDist);
  let litLens = buildLengths(parsed.litFreq, 15);
  let distLens = buildLengths(parsed.distFreq, 15);
  if (distLens.every((l) => l === 0)) distLens[0] = 1; // a dynamic block needs a distance code
  {
    // Iteration 2: costs from the first parse's tables.
    const litCost = new Float64Array(288);
    const lenCost = new Float64Array(288);
    for (let i = 0; i < 288; i++) { litCost[i] = litLens[i]; lenCost[i] = litLens[i]; }
    const distCost = new Float64Array(30);
    for (let i = 0; i < 30; i++) distCost[i] = distLens[i];
    parsed = parse(data, litCost, lenCost, distCost);
    litLens = buildLengths(parsed.litFreq, 15);
    distLens = buildLengths(parsed.distFreq, 15);
    if (distLens.every((l) => l === 0)) distLens[0] = 1;
  }
  const w = new BitWriter();
  emitBlock(w, parsed.symbols, litLens, distLens);
  const raw = w.finish();
  const out = new Uint8Array(raw.length + 6);
  out[0] = 0x78; out[1] = 0xda;
  out.set(raw, 2);
  const ad = adler32(data);
  out[out.length - 4] = (ad >>> 24) & 255;
  out[out.length - 3] = (ad >>> 16) & 255;
  out[out.length - 2] = (ad >>> 8) & 255;
  out[out.length - 1] = ad & 255;
  return out;
}

// Optimal-parsing DEFLATE: hash-chain match finding, shortest-path parse,
// length-limited Huffman tables, two cost-refinement iterations, one
// dynamic block. Deterministic; returns the zlib stream, or throws.
function customDeflate(data) {
  return compress(data);
}


/* ------------------------------------------------------------------ */
/* Main                                                               */
/* ------------------------------------------------------------------ */
for (const id of readdirSync(I).sort()) {
  const data = readFileSync(join(I, id, 'image.png'));
  const { width, height, rgba } = decodePng(new Uint8Array(data));
  if (width !== W || height !== H) throw new Error(id + ': unexpected size ' + width + 'x' + height);
  const png = encodeImage(rgba, width, height);
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'image.png'), png);
}

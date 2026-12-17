var QRCode = (function () {
  var T = [0, [10, 1, 16, 0, 0], [16, 1, 28, 0, 0], [26, 1, 44, 0, 0], [18, 2, 32, 0, 0], [24, 2, 43, 0, 0],
    [16, 4, 27, 0, 0], [18, 4, 31, 0, 0], [22, 2, 38, 2, 39], [22, 3, 36, 2, 37], [26, 4, 43, 1, 44]];
  var AL = [0, [], [6, 18], [6, 22], [6, 26], [6, 30], [6, 34], [6, 22, 38], [6, 24, 42], [6, 26, 46], [6, 28, 50]];
  var EXP = [], LOG = [], x = 1, i;
  for (i = 0; i < 255; i++) { EXP[i] = x; LOG[x] = i; x <<= 1; if (x & 256) x ^= 0x11d; }
  for (i = 255; i < 512; i++) EXP[i] = EXP[i - 255];

  function gmul(a, b) { return a && b ? EXP[LOG[a] + LOG[b]] : 0; }

  function rsEc(data, n) {
    var g = [1], r = new Array(n).fill(0), i, j, ng;
    for (i = 0; i < n; i++) {
      ng = new Array(g.length + 1).fill(0);
      for (j = 0; j < g.length; j++) { ng[j] ^= g[j]; ng[j + 1] ^= gmul(g[j], EXP[i]); }
      g = ng;
    }
    data.forEach(d => {
      var f = d ^ r[0];
      r.shift(); r.push(0);
      for (var k = 0; k < n; k++) r[k] ^= gmul(g[k + 1], f);
    });
    return r;
  }

  function bch(d, poly, n) {
    var r = d << n, k;
    for (k = 30; k >= n; k--) if (r >>> k & 1) r ^= poly << (k - n);
    return r;
  }

  function codewords(text) {
    var s = unescape(encodeURIComponent(text)), bits = [], v, t, cb, cap, i, pad;
    function put(val, len) { for (var k = len - 1; k >= 0; k--) bits.push(val >> k & 1); }
    for (v = 1; ; v++) {
      if (!T[v]) throw new Error('Text too long');
      t = T[v]; cb = v < 10 ? 8 : 16;
      cap = (t[1] * t[2] + t[3] * t[4]) * 8;
      if (4 + cb + 8 * s.length <= cap) break;
    }
    put(4, 4); put(s.length, cb);
    for (i = 0; i < s.length; i++) put(s.charCodeAt(i), 8);
    put(0, Math.min(4, cap - bits.length));
    while (bits.length % 8) bits.push(0);
    for (pad = 0xEC; bits.length < cap; pad ^= 0xFD) put(pad, 8);
    var cw = [];
    for (i = 0; i < bits.length; i += 8) cw.push(bits.slice(i, i + 8).reduce((a, b) => a * 2 + b, 0));
    return { v: v, t: t, cw: cw };
  }

  function interleave(cw, t) {
    var blocks = [], k = 0, out = [], i;
    [[t[1], t[2]], [t[3], t[4]]].forEach(g => {
      for (var c = 0; c < g[0]; c++) { var d = cw.slice(k, k + g[1]); k += g[1]; blocks.push({ d: d, e: rsEc(d, t[0]) }); }
    });
    var maxD = Math.max.apply(null, blocks.map(b => b.d.length));
    for (i = 0; i < maxD; i++) blocks.forEach(b => { if (i < b.d.length) out.push(b.d[i]); });
    for (i = 0; i < t[0]; i++) blocks.forEach(b => out.push(b.e[i]));
    return out;
  }

  function fmtPos(n) {
    var p = [], i;
    for (i = 0; i < 6; i++) p.push([i, 8, i]);
    p.push([6, 8, 7], [7, 8, 8], [8, 7, 8]);
    for (i = 9; i < 15; i++) p.push([i, 14 - i, 8]);
    for (i = 0; i < 8; i++) p.push([i, n - 1 - i, 8]);
    for (i = 8; i < 15; i++) p.push([i, 8, n - 15 + i]);
    return p;
  }

  function verPos(n) {
    var p = [], i;
    for (i = 0; i < 18; i++) { var a = n - 11 + i % 3, b = Math.floor(i / 3); p.push([i, a, b], [i, b, a]); }
    return p;
  }

  function base(v) {
    var n = 17 + 4 * v, M = [], F = [], y, x, dx, dy, k;
    for (y = 0; y < n; y++) { M.push(new Array(n).fill(false)); F.push(new Array(n).fill(false)); }
    function set(x, y, d) { M[y][x] = d; F[y][x] = true; }
    [[3, 3], [n - 4, 3], [3, n - 4]].forEach(c => {
      for (dy = -4; dy <= 4; dy++) for (dx = -4; dx <= 4; dx++) {
        var fx = c[0] + dx, fy = c[1] + dy;
        var d = Math.max(Math.abs(dx), Math.abs(dy));
        if (fx >= 0 && fy >= 0 && fx < n && fy < n) set(fx, fy, d !== 2 && d !== 4);
      }
    });
    for (k = 8; k < n - 8; k++) { set(6, k, k % 2 === 0); set(k, 6, k % 2 === 0); }
    var al = AL[v], last = al[al.length - 1];
    al.forEach(ay => al.forEach(ax => {
      if ((ax === 6 && ay === 6) || (ax === 6 && ay === last) || (ax === last && ay === 6)) return;
      for (dy = -2; dy <= 2; dy++) for (dx = -2; dx <= 2; dx++) set(ax + dx, ay + dy, Math.max(Math.abs(dx), Math.abs(dy)) !== 1);
    }));
    fmtPos(n).forEach(p => { F[p[2]][p[1]] = true; });
    if (v >= 7) verPos(n).forEach(p => { F[p[2]][p[1]] = true; });
    set(8, n - 8, true);
    return { n: n, M: M, F: F };
  }

  var MASK = [
    (r, c) => (r + c) % 2 === 0,
    (r, c) => r % 2 === 0,
    (r, c) => c % 3 === 0,
    (r, c) => (r + c) % 3 === 0,
    (r, c) => (Math.floor(r / 2) + Math.floor(c / 3)) % 2 === 0,
    (r, c) => (r * c) % 2 + (r * c) % 3 === 0,
    (r, c) => ((r * c) % 2 + (r * c) % 3) % 2 === 0,
    (r, c) => ((r + c) % 2 + (r * c) % 3) % 2 === 0
  ];

  var FINDER_A = [1, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0];
  var FINDER_B = [0, 0, 0, 0, 1, 0, 1, 1, 1, 0, 1];

  function linePenalty(line, n) {
    var p = 0, run = 1, c, k, ma, mb, prev = line[0];
    for (c = 1; c < n; c++) {
      if (line[c] === prev) run++;
      else { if (run >= 5) p += run - 2; run = 1; prev = line[c]; }
    }
    if (run >= 5) p += run - 2;
    for (c = 0; c <= n - 11; c++) {
      ma = mb = true;
      for (k = 0; k < 11 && (ma || mb); k++) {
        if (line[c + k] !== FINDER_A[k]) ma = false;
        if (line[c + k] !== FINDER_B[k]) mb = false;
      }
      if (ma || mb) p += 40;
    }
    return p;
  }

  function penalty(m) {
    var n = m.length, p = 0, dark = 0, r, c, t, line = new Array(n);
    for (r = 0; r < n; r++) for (c = 0; c < n; c++) {
      if (m[r][c]) dark++;
      if (r < n - 1 && c < n - 1 && m[r][c] === m[r][c + 1] && m[r][c] === m[r + 1][c] && m[r][c] === m[r + 1][c + 1]) p += 3;
    }
    for (r = 0; r < n; r++) {
      for (c = 0; c < n; c++) line[c] = m[r][c] ? 1 : 0;
      p += linePenalty(line, n);
    }
    for (c = 0; c < n; c++) {
      for (r = 0; r < n; r++) line[r] = m[r][c] ? 1 : 0;
      p += linePenalty(line, n);
    }
    return p + Math.floor(Math.abs(dark * 100 / (n * n) - 50) / 5) * 10;
  }

  function encode(text) {
    var q = codewords(text), out = interleave(q.cw, q.t), v = q.v;
    var b = base(v), M = b.M, F = b.F, n = b.n, bits = [], idx = 0, up = true, right, c, j, x, y, m;
    out.forEach(byte => { for (var k = 7; k >= 0; k--) bits.push(byte >> k & 1); });
    for (right = n - 1; right > 0; right -= 2) {
      if (right === 6) right = 5;
      for (c = 0; c < n; c++) for (j = 0; j < 2; j++) {
        x = right - j; y = up ? n - 1 - c : c;
        if (!F[y][x]) { M[y][x] = idx < bits.length && bits[idx] === 1; idx++; }
      }
      up = !up;
    }
    var best = null, bestP = Infinity;
    for (m = 0; m < 8; m++) {
      var mat = M.map(row => row.slice());
      for (y = 0; y < n; y++) for (x = 0; x < n; x++) if (!F[y][x] && MASK[m](y, x)) mat[y][x] = !mat[y][x];
      var fb = ((m << 10) | bch(m, 0x537, 10)) ^ 0x5412;
      fmtPos(n).forEach(p => { mat[p[2]][p[1]] = (fb >> p[0] & 1) === 1; });
      if (v >= 7) {
        var vb = (v << 12) | bch(v, 0x1F25, 12);
        verPos(n).forEach(p => { mat[p[2]][p[1]] = (vb >> p[0] & 1) === 1; });
      }
      var pen = penalty(mat);
      if (pen < bestP) { bestP = pen; best = mat; }
    }
    return best;
  }

  function toCanvas(canvas, text) {
    var m = encode(text), n = m.length, q = 4, mg = 4, ctx = canvas.getContext('2d'), r, c;
    var size = (n + 2 * mg) * q;
    if (canvas.width !== size) canvas.width = canvas.height = size;
    ctx.fillStyle = '#fff'; ctx.fillRect(0, 0, canvas.width, canvas.height);
    ctx.fillStyle = '#000';
    for (r = 0; r < n; r++) for (c = 0; c < n; c++) if (m[r][c]) ctx.fillRect((c + mg) * q, (r + mg) * q, q, q);
  }

  return { toCanvas: toCanvas, encode: encode };
})();

// Nonogram solver: exact DP line solving + probing + DFS. Node 22 stdlib only.
// Deterministic: budgets counted in line solves, never wall clock.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
const U = 0, F = 1, E = 2;
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
let eB = new Int32Array(129), fB = new Int32Array(129), fwd = new Uint8Array(8192), bwd = new Uint8Array(8192), cE = new Uint8Array(129), fM = new Int32Array(129);
function SL(l, c, o) {
  let n = l.length, k = c.length;
  fwd.fill(0, 0, (k + 1) * (n + 1)); bwd.fill(0, 0, (k + 1) * (n + 2));
  for (let i = 0; i < n; i++) { eB[i + 1] = eB[i] + (l[i] == 2); fB[i + 1] = fB[i] + (l[i] == 1); }
  let ne = (a, b) => eB[b] - eB[a] == 0, nf = (a, b) => fB[b] - fB[a] == 0, W = n + 1;
  for (let i = 0; i <= n; i++) fwd[i] = nf(0, i) ? 1 : 0;
  for (let j = 1; j <= k; j++) { let q = c[j - 1];
    for (let i = 1; i <= n; i++) { let t = fwd[j * W + i - 1] == 1 && l[i - 1] != 1, s = i - q;
      if (!t && s >= 0 && ne(s, i)) t = j == 1 ? fwd[s] == 1 : s >= 1 && l[s - 1] != 1 && fwd[(j - 1) * W + s - 1] == 1;
      fwd[j * W + i] = t ? 1 : 0; } }
  if (fwd[k * W + n] != 1) return false;
  let W2 = n + 2;
  for (let i = 0; i <= n; i++) bwd[k * W2 + i] = nf(i, n) ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) { let q = c[j];
    for (let i = n - 1; i >= 0; i--) { let t = l[i] != 1 && bwd[j * W2 + i + 1] == 1, e = i + q;
      if (!t && e <= n && ne(i, e)) t = j == k - 1 ? bwd[k * W2 + e] == 1 : e < n && l[e] != 1 && bwd[(j + 1) * W2 + e + 1] == 1;
      bwd[j * W2 + i] = t ? 1 : 0; } }
  for (let i = 0; i < n; i++) { cE[i] = 0;
    if (l[i] == 1) continue;
    for (let j = 0; j <= k; j++) if (fwd[j * W + i] == 1 && bwd[j * W2 + i + 1] == 1) { cE[i] = 1; break; } }
  for (let i = 0; i <= n; i++) fM[i] = 0;
  for (let j = 0; j < k; j++) { let q = c[j];
    for (let s = 0; s + q <= n; s++) { if (!ne(s, s + q)) continue;
      let le = j == 0 ? fwd[s] == 1 : s >= 1 && l[s - 1] != 1 && fwd[j * W + s - 1] == 1; if (!le) continue;
      let e = s + q, ri = j == k - 1 ? bwd[k * W2 + e] == 1 : e < n && l[e] != 1 && bwd[(j + 1) * W2 + e + 1] == 1; if (!ri) continue;
      fM[s]++; fM[e]--; } }
  let r = 0;
  for (let i = 0; i < n; i++) { r += fM[i]; let f = r > 0, e = cE[i] == 1;
    if (!f && !e) return false;
    o[i] = f && e ? U : f ? F : E; }
  return true;
}
function PP(t) {
  let L = t.split('\n');
  while (L.length && L[L.length - 1] == '') L.pop();
  let [W, H] = L[0].trim().split(/\s+/).map(Number);
  let cl = (s) => { s = (s ?? '0').trim(); return s == '' || s == '0' ? [] : s.split(/\s+/).map(Number); };
  let r = [], c = [];
  for (let y = 0; y < H; y++) r.push(cl(L[1 + y]));
  for (let x = 0; x < W; x++) c.push(cl(L[1 + H + x]));
  return { w: W, h: H, r, c };
}
function VF(p, g) {
  let lc = (a) => { let o = [], x = 0; for (let v of a) { if (v == F) x++; else if (x) { o.push(x); x = 0; } } if (x) o.push(x); return o; };
  let sm = (a, b) => a.length == b.length && a.every((v, i) => v == b[i]);
  for (let y = 0; y < p.h; y++) if (!sm(lc(g.subarray(y * p.w, (y + 1) * p.w)), p.r[y])) return false;
  for (let x = 0; x < p.w; x++) { let col = []; for (let y = 0; y < p.h; y++) col.push(g[y * p.w + x]); if (!sm(lc(col), p.c[x])) return false; }
  return true;
}
function LS(p, g, ctx, B, dR, dC) {
  let W = p.w, H = p.h;
  let rD = dR ?? new Uint8Array(H).fill(1), cD = dC ?? new Uint8Array(W).fill(1);
  let rB = new Int8Array(W), rO = new Int8Array(W), cB = new Int8Array(H), cO = new Int8Array(H);
  for (let m = true; m;) {
    m = false;
    for (let y = 0; y < H; y++) {
      if (!rD[y]) continue; rD[y] = 0;
      let u = 0;
      for (let x = 0; x < W; x++) { rB[x] = g[y * W + x]; if (rB[x] == U) u++; }
      if (!u) continue;
      if (++ctx.w > B) return 'stuck';
      if (!SL(rB.subarray(0, W), p.r[y], rO.subarray(0, W))) return 'contra';
      for (let x = 0; x < W; x++) if (rO[x] != rB[x]) { g[y * W + x] = rO[x]; cD[x] = 1; m = true; }
    }
    for (let x = 0; x < W; x++) {
      if (!cD[x]) continue; cD[x] = 0;
      let u = 0;
      for (let y = 0; y < H; y++) { cB[y] = g[y * W + x]; if (cB[y] == U) u++; }
      if (!u) continue;
      if (++ctx.w > B) return 'stuck';
      if (!SL(cB.subarray(0, H), p.c[x], cO.subarray(0, H))) return 'contra';
      for (let y = 0; y < H; y++) if (cO[y] != cB[y]) { g[y * W + x] = cO[y]; rD[y] = 1; m = true; }
    }
  }
  for (let i = 0; i < g.length; i++) if (g[i] == U) return 'stuck';
  return VF(p, g) ? 'solved' : 'contra';
}
function TR(p, g, cell, v, ctx, B) {
  let h = g.slice();
  h[cell] = v;
  let dr = new Uint8Array(p.h), dc = new Uint8Array(p.w);
  dr[(cell / p.w) | 0] = 1; dc[cell % p.w] = 1;
  return { g: h, s: LS(p, h, ctx, B, dr, dc) };
}
function PR(p, g, ctx, B) {
  let s = LS(p, g, ctx, B);
  if (s != 'stuck' || ctx.w > B) return s;
  for (let mv = true; mv;) {
    mv = false;
    for (let cell = 0; cell < g.length; cell++) {
      if (g[cell] != U) continue;
      let a = TR(p, g, cell, F, ctx, B);
      if (a.s == 'solved') { g.set(a.g); return 'solved'; }
      let b = TR(p, g, cell, E, ctx, B);
      if (ctx.w > B) return 'stuck';
      if (b.s == 'solved' && a.s == 'contra') { g.set(b.g); return 'solved'; }
      if (a.s == 'contra' && b.s == 'contra') return 'contra';
      let ch = false;
      if (a.s == 'contra') { g.set(b.g); ch = true; }
      else if (b.s == 'contra') { g.set(a.g); ch = true; }
      else {
        for (let i = 0; i < g.length; i++) if (g[i] == U && a.g[i] != U && a.g[i] == b.g[i]) { g[i] = a.g[i]; ch = true; }
        if (ch) { s = LS(p, g, ctx, B); if (s != 'stuck') return s; }
      }
      if (ch) mv = true;
    }
  }
  return 'stuck';
}
function BC(p, g) {
  let W = p.w, H = p.h, best = -1, bn = Infinity;
  for (let y = 0; y < H; y++) { let n = 0, f = -1;
    for (let x = 0; x < W; x++) if (g[y * W + x] == U) { n++; if (f < 0) f = y * W + x; }
    if (n && n < bn) { bn = n; best = f; } }
  for (let x = 0; x < W; x++) { let n = 0, f = -1;
    for (let y = 0; y < H; y++) if (g[y * W + x] == U) { n++; if (f < 0) f = y * W + x; }
    if (n && n < bn) { bn = n; best = f; } }
  return best;
}
function SR(p, B) {
  let ctx = { w: 0 }, out = false;
  let visit = (g) => {
    if (out) return null;
    let s = PR(p, g, ctx, B);
    if (ctx.w > B) out = true;
    if (out || s == 'contra') return null;
    if (s == 'solved') return g;
    let cell = BC(p, g);
    for (let v of [F, E]) { let h = g.slice(); h[cell] = v; let r = visit(h); if (r) return r; if (out) return null; }
    return null;
  };
  let g = visit(new Int8Array(p.w * p.h));
  return { g, w: ctx.w, done: !out };
}
function FB(p) {
  let ctx = { w: 0 }, g = new Int8Array(p.w * p.h);
  LS(p, g, ctx, Infinity);
  for (let y = 0; y < p.h; y++) {
    let f = 0, k = 0;
    for (let x = 0; x < p.w; x++) { if (g[y * p.w + x] == F) f++; if (g[y * p.w + x] != U) k++; }
    let r = k ? f / k : 0.5;
    for (let x = 0; x < p.w; x++) if (g[y * p.w + x] == U) g[y * p.w + x] = r >= 0.5 ? F : E;
  }
  return g;
}
for (let id of readdirSync(I).sort()) {
  let p = PP(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  let r = SR(p, p.w * p.h > 2500 ? 40000 : 150000);
  let g = r.g ? r.g : FB(p);
  let rows = [];
  for (let y = 0; y < p.h; y++) { let s = ''; for (let x = 0; x < p.w; x++) s += g[y * p.w + x] == F ? '#' : '.'; rows.push(s); }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), rows.join('\n') + '\n');
}

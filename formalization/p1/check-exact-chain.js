// Run with Node.js. Independent small cases for the exact ordered length.
// Eight variable slots, with repetitions.  The modes are P1,Q1,P2,Q2.
// Build the four relations from the permutations, not from any proof tables.
// Each assignment set fits one signed 32-bit mask because n <= 5.
"use strict";

function check(n) {
  const relation = new Uint8Array(256);
  for (let i = 0; i < 3; i++) for (let j = 0; j < 3; j++) if (i !== j) {
    const k = 3 - i - j;
    for (let hole = 0; hole < 2; hole++) {
      const word = (1 << i) | (8 << j) | (k === 0 ? 64 : 0)
                 | (k === 1 + hole ? 128 : 0);
      relation[word] |= (i === 0 && j === 1 ? 2 : 3) << (2 * hole);
    }
  }

  const masks = Array.from({length: 4}, () => new Set());
  const m = 1 << n, full = m === 32 ? -1 : (1 << m) - 1;
  const labels = new Uint8Array(8);
  for (let index = 0; index < n ** 8; index++) {
    for (let d = 0, q = index; d < 8; d++, q = Math.floor(q / n))
      labels[d] = q % n;
    const bitsets = [0, 0, 0, 0];
    for (let f = 0; f < m; f++) {
      let w = 0;
      for (let d = 7; d >= 0; d--) w = (w << 1) | ((f >> labels[d]) & 1);
      for (let j = 0, c = relation[w]; c; c >>= 1, j++)
        if (c & 1) bitsets[j] |= 1 << f;
    }
    for (let j = 0; j < 4; j++) masks[j].add(bitsets[j]);
  }

  // The best continuation after any prefix is the longest strictly
  // descending chain of feasible assignment sets from its current set.
  const all = new Set(masks.flatMap(S => [...S])), cache = new Map();
  function best(X) {
    if (cache.has(X)) return cache.get(X);
    let ans = 0;
    for (const S of all) if ((X & S) !== X) ans = Math.max(ans, 1 + best(X & S));
    cache.set(X, ans);
    return ans;
  }

  // Along a chain of maximum length, each step drops best by exactly one.
  // A family stores all still-possible feasible sets for a fixed mode prefix.
  // Count mode words, not the potentially many paths witnessing each word.
  const memo = new Map();
  function count(F, d) {
    if (!d) return Number(F.size > 0);
    const key = d + ":" + [...F].sort((a,b) => a-b).join(",");
    if (memo.has(key)) return memo.get(key);
    let ans = 0;
    for (const mode of masks) {
      const G = new Set();
      for (const X of F) for (const S of mode)
        if ((X & S) !== X && best(X & S) === d - 1) G.add(X & S);
      if (G.size) ans += count(G, d - 1);
    }
    memo.set(key, ans);
    return ans;
  }

  const t = best(full), words = count(new Set([full]), t);
  const k = Math.max(0, Math.floor((n - 1) / 2));
  if (t !== (n < 3 ? n : n + 1 + k * (k - 1) / 2) || words !== 4 ** t)
    throw new Error("case n=" + n);
  return [n, n ** 8, all.size, t, words];
}

for (let n = 0; n <= 5; n++) console.log(...check(n));

#!/usr/bin/env python3
"""Finite checks for Two parabolas for the punctured identity, §§2–4.

Usage: python3 verify_parabolas.py 3 5
Prime fields only. Exhaustive in witness/clause pairs (q**10 tests), not in
Boolean assignments. This does not prove the asymptotic bounds.
"""

import argparse
from collections import Counter
from itertools import permutations, product
from math import isqrt


def check(ok, message):
    if not ok:
        raise AssertionError(message)


def verify(q):
    # A vertex is tagged by its class. Each edge also has its own bit.
    def add(x, h):
        return tuple((u + v) % q for u, v in zip(x, h))

    H = [(r, r*r % q, 0) for r in range(q)]
    V = [(0, s*s % q, s) for s in range(q)]
    ids, edges, corners = {}, {}, set()
    squares = []
    for g, h, v in product(product(range(q), repeat=3), H, V):
        points = (g, add(g, h), add(add(g, h), v), add(g, v))
        square = tuple(ids.setdefault((i, p), len(ids)) for i, p in enumerate(points))
        squares.append(square)
        for i, u in enumerate(square):
            corner = (square[i-1], u, square[(i+1) % 4])
            check(corner not in corners, "repeated corner")
            corners.add(corner)
            edges.setdefault((u, corner[2]), len(edges))

    n = len(ids)
    check((n, len(edges), len(squares)) == (4*q**3, 4*q**4, q**5), "sizes")
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    check(all(len(a) == 2*q for a in adj), "degrees")
    # Each vertex has q neighbours in each adjacent class.
    for (i, p), u in ids.items():
        check(sum((v, u) in edges for v in adj[u]) == q, "incoming degree")
    check(len(corners) == n*q*q, "incomplete links")

    # (3), in row-major order with the last position removed.
    clauses = [(x, a, n+edges[x, a], b, y, n+edges[y, b],
                n+edges[b, x], n+edges[a, y]) for x, a, y, b in squares]
    words = {tuple(int(j == perm[i]) for i in range(3) for j in range(3))[:8]
             for perm in permutations(range(3))}
    target = (1, 0, 0, 0, 1, 0, 0, 0)
    check(len(words) == 6 and target in words, "puncturing")

    counts = Counter()
    side_vertices = {u for (i, p), u in ids.items() if i in (1, 3)}
    for t, (x, _, y, _) in enumerate(squares):
        ones = {x, y} | (side_vertices - adj[x] - adj[y])
        bits = [int(u in ones) for u in range(n)]
        bits += [1 - bits[u] - bits[v] for u, v in edges]
        check(min(bits) >= 0, "adjacent ones")
        for j, (u, v, w, a, b, c, d, e) in enumerate(clauses):
            word = (bits[u], bits[v], bits[w], bits[a],
                    bits[b], bits[c], bits[d], bits[e])
            if word not in words or (word == target) != (j == t):
                raise AssertionError((q, t, j, word))
            counts[word] += 1
    print(f"q={q}: {n + len(edges)} bits, {len(clauses)} clauses, "
          f"{len(corners)} corners, {sum(counts.values())} tests passed")
    for word in sorted(words):
        print(" ", "".join(map(str, word)), counts[word])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("q", type=int, nargs="+", help="odd prime(s), e.g. 3 5")
    for q in parser.parse_args().q:
        if q < 3 or any(q % d == 0 for d in range(2, isqrt(q)+1)):
            parser.error(f"{q} is not an odd prime")
        verify(q)

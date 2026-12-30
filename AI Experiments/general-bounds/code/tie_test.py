#!/usr/bin/env python3
"""Lemma "no contact next to a clean piece" for small random weight multisets M, where ties of g are frequent and second contacts do occur.
Pieces use options of maximal g_M (type E) whose direction occurs in M; pairs have the same or neighbouring directions of M in the arc."""
import sys, random
from collections import defaultdict
from fractions import Fraction as Fr
from common import need, finish
from options_test import free_pieces, options, phi
random.seed(4); st = defaultdict(int)
cl = lambda v: (max(abs(v[0]), abs(v[1])), min(abs(v[0]), abs(v[1])))
F4 = (lambda x, y: (x, y), lambda x, y: (-y, x), lambda x, y: (-x, -y), lambda x, y: (y, -x))
for n in (6, 7):
    P = free_pieces(n); O = []
    for c in P:
        B, R = options(c); mids = [(p[0] + q[0], p[1] + q[1]) for p, q, _ in B]; L = []
        for (i, j), r in R.items():
            v = r[0]
            if r[1] or v[0] % 2 or cl(v)[0] == cl(v)[1]: continue
            f = next(f for f in F4 if f(*v)[0] > abs(f(*v)[1])); o = mids[i]
            L.append((f(*v), [f(2 * x + 1 - o[0], 2 * y + 1 - o[1]) for x, y in c], [f(x - o[0], y - o[1]) for x, y in mids]))
        O.append((L, max, [cl(r[0]) for r in R.values()]))
    classes = [(2 * a, 2 * c) for a in range(1, n + 1) for c in range(a) if a + c <= n]
    for trial in range(150 if n == 6 else 60):
        M = {w: random.choice((1, 1, 2, 3)) for w in random.sample(classes, random.randint(2, 7))}
        g = {}
        def G(v):
            v = cl(v)
            if v not in g: g[v] = sum(k * phi(v, w) for w, k in M.items())
            return g[v]
        dirs = sorted({s * Fr(w[1], w[0]) for w in M for s in (1, -1)}); forms = defaultdict(list)
        for L, _, vs in O:
            top = max(map(G, vs))
            for v, C, E in L:
                if G(v) < top: continue
                clean = all(G(e) < top for e in E if e != v) and all(G((v[0] - e[0], v[1] - e[1])) < top for e in E if e != (0, 0))
                forms[Fr(v[1], v[0])].append((v, C, clean))
                forms[Fr(-v[1], v[0])].append(((v[0], -v[1]), [(v[0] - x, y - v[1]) for x, y in C], clean))
        for t in range(4000):
            k = random.randrange(len(dirs)); k2 = min(len(dirs) - 1, k + random.randrange(2))
            if not forms[dirs[k]] or not forms[dirs[k2]]: continue
            v, p, c1 = random.choice(forms[dirs[k]]); w, q, c2 = random.choice(forms[dirs[k2]])
            p = set(p); q = {(x + v[0], y + v[1]) for x, y in q}
            e = sum((x + dx, y + dy) in q for x, y in p for dx, dy in ((2, 0), (-2, 0), (0, 2), (0, -2)))
            kind = "clean" if c1 or c2 else "other"
            st[kind + " pairs"] += 1; st[kind + " overlap"] += bool(p & q); st[kind + " contacts"] += e > 1
print("  ", dict(st))
need(st["clean pairs"] > 1000 and st["clean overlap"] == st["clean contacts"] == 0, "no second contact next to a clean piece")
need(st["other contacts"] > 100, "the test is not empty: other pairs do have second contacts")
finish()

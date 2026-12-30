#!/usr/bin/env python3
"""Tests with all real pieces (n = 8, 9).  g = g_M for a selection M in which every piece uses a best option (fixed point iteration).
(1) A clean piece (all other end edges have a value of g that is smaller by more than 0, from both ends) followed or preceded by any piece with a best
    option in the same or the neighbouring direction: one common edge only, no overlap.   Contacts of arbitrary pairs are counted for comparison.
(2) Diagonal options of class (b,b) with |z-x|_1 <= 2b for all boundary edges: pockets of two such pieces have at most 2 (b+b')^2 cells."""
import sys, random
from collections import defaultdict
from fractions import Fraction as Fr
from common import need, finish
from options_test import free_pieces, options, phi, holes, nbr
random.seed(3)
cl = lambda v: (max(abs(v[0]), abs(v[1])), min(abs(v[0]), abs(v[1])))
for n in map(int, sys.argv[1:] or (8, 9)):
    P = free_pieces(n); O = []                                                            # doubled vectors
    for c in P:
        B, R = options(c); O.append((c, B, [(k, r) for k, r in R.items()]))
    M = {(2, 0): 1, (4, 2): 1}
    for it in range(15):
        g = {}
        def G(v):
            v = cl(v)
            if v not in g: g[v] = sum(k * phi(v, w) for w, k in M.items())
            return g[v]
        new = defaultdict(int)
        for c, B, R in O: new[cl(max((r[0] for _, r in R if r[1] == 0 and r[0][0] % 2 == 0), key=G))] += 1
        if new == M: break
        M = dict(new)
    # placed forms: in-edge vertical at the origin, vector (a, +-c), a > c;   (cells relative to the midpoint z_in, boundary edge midpoints doubled)
    forms = defaultdict(list)
    for c, B, R in O:
        top = max(G(r[0]) for _, r in R)
        for (i, j), r in R:
            if G(r[0]) < top or r[1] != 0 or r[0][0] % 2 or cl(r[0])[0] == cl(r[0])[1]: continue
            v = r[0]; mids = [(p[0] + q[0], p[1] + q[1]) for p, q, _ in B]; o = mids[i]
            tr = next(f for f in (lambda x, y: (x, y), lambda x, y: (-y, x), lambda x, y: (-x, -y), lambda x, y: (y, -x)) if f(*v)[0] > abs(f(*v)[1]))
            E = [tr(x - o[0], y - o[1]) for x, y in mids]; C = [tr(2 * x + 1 - o[0], 2 * y + 1 - o[1]) for x, y in c]; v = tr(*v)
            clean = all(G(e) < top for e in E if e != v) and all(G((v[0] - e[0], v[1] - e[1])) < top for e in E if e != (0, 0))
            forms[v].append((C, clean))
            C2 = [(v[0] - x, y) for x, y in C]                                             # mirror image with ends exchanged: vector (a,-c)
            forms[v[0], -v[1]].append(([(x, y - v[1]) for x, y in C2], clean))
    dirs = sorted(forms, key=lambda v: Fr(v[1], v[0])); bysl = defaultdict(list)
    for v in dirs: bysl[Fr(v[1], v[0])].append(v)
    sl = sorted(bysl); st = defaultdict(int)
    print("  n = %d: %d pieces, %d directions in an arc, forms %d, clean %d" % (n, len(P), len(sl), sum(map(len, forms.values())), sum(c for f in forms.values() for _, c in f)))
    for t in range(120000):
        k = random.randrange(len(sl)); k2 = min(len(sl) - 1, k + random.randrange(2))
        v, w = random.choice(bysl[sl[k]]), random.choice(bysl[sl[k2]]); (p, c1), (q, c2) = random.choice(forms[v]), random.choice(forms[w])
        p = set(p); q = {(x + v[0], y + v[1]) for x, y in q}
        e = sum((x + dx, y + dy) in q for x, y in p for dx, dy in ((2, 0), (-2, 0), (0, 2), (0, -2)))
        kind = "clean" if c1 or c2 else "both not clean"
        st[kind, "pairs"] += 1; st[kind, "overlap"] += bool(p & q); st[kind, "second contacts"] += e > 1
    print("  ", dict(st))
    need(st["clean", "pairs"] > 1000 and st["clean", "overlap"] == st["clean", "second contacts"] == 0, "n = %d: no overlap, no second contact next to a clean piece" % n)
    diag = []
    for c, B, R in O:
        for (i, j), r in R:
            v = r[0]
            if abs(v[0]) != abs(v[1]) or r[1] != 1: continue
            mids = [(p[0] + q[0], p[1] + q[1]) for p, q, _ in B]; b2 = abs(v[0])
            for z, s in ((mids[i], 0), (mids[j], 1)):
                if all(abs(x - z[0]) + abs(y - z[1]) <= 2 * b2 for x, y in mids):
                    e = r[4 + s]; f = next(f for f in (lambda x, y: (x, y), lambda x, y: (-y, x), lambda x, y: (-x, -y), lambda x, y: (y, -x)) if f(*e) == ((1, 0) if s else (-1, 0)))
                    diag.append((s, b2, [f(2 * x + 1 - z[0], 2 * y + 1 - z[1]) for x, y in c]))
    A_ = [d for d in diag if d[0]]; B_ = [d for d in diag if not d[0]]; cnt = pk = 0; ok = True; mx = 0
    for t in range(200000):
        (_, b, p), (_, b2, q) = random.choice(A_), random.choice(B_)
        if random.random() < .5: q = [(x, -y) for x, y in q]
        U = set(p) | set(q)
        if len(U) < 2 * n: continue
        cnt += 1; W = {((x - 1) // 2, y // 2) for x, y in U}
        h = holes(W); own = sum(map(len, holes({((x - 1) // 2, y // 2) for x, y in p}))) + sum(map(len, holes({((x - 1) // 2, y // 2) for x, y in q})))
        s = sum(map(len, h)) - own
        if s: pk += 1; ok &= (b + b2)**2 >= 2 * s; mx = max(mx, 2 * s / (b + b2)**2)              # b doubled
    need(ok and pk, "n = %d: %d disjoint pairs of diagonal pieces, %d with pockets, largest pocket/bound %.3f" % (n, cnt, pk, mx))
finish()

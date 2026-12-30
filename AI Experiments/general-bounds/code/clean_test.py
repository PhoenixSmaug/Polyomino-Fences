#!/usr/bin/env python3
"""Tests of the clean family C_n(a,c) (Lemma "clean pieces") by complete enumeration for small a, c, j = n-a-c:
connectivity, end cells alone in their columns, the norm bounds for ALL pairs of cells, distinctness, multiplicity of the free pieces,
the count by the recursion used in slopes.py and the product bounds; and the change of Delta under a corner move (Lemma "corner move")."""
import sys, itertools
from common import need, finish
from options_test import free_pieces, options, norm, SYM, components
from slopes import depth, count_family, E
from collections import Counter
from math import comb

def family(a, c, j):
    """all pieces: path R w R from (0,0) to (a-1,c); below the lowest path cell of column i another e_i <= lo_i + depth_i cells"""
    for ups in itertools.combinations(range(a - 3 + c), c):
        lo = []; hi = []; r = 0; col = 1; lo.append(0)
        for k in range(a - 3 + c):
            if k in ups: r += 1
            else: hi.append(r); lo.append(r); col += 1
        hi.append(r); assert len(lo) == a - 2 == len(hi) and r == c
        caps = [lo[i] + depth(a, c, i + 1) for i in range(a - 2)]
        def rec(i, left):
            if i == a - 2:
                if left == 0: yield ()
                return
            for e in range(min(caps[i], left) + 1):
                for t in rec(i + 1, left - e): yield (e,) + t
        for e in rec(0, j):
            yield frozenset([(0, 0), (a - 1, c)] + [(i + 1, y) for i in range(a - 2) for y in range(lo[i] - e[i], hi[i] + 1)])
ok = Counter(); tot = 0
for a in range(4, 11):
    for c in range(0, a):
        for j in range(0, 7):
            if a + c + j > 15 or (a + c + j > 13 and a > 8): continue
            fam = list(family(a, c, j)); n = a + c + j; tot += len(fam)
            if not fam: continue
            ok["count"] += len(set(fam)) != len(fam) or len(fam) != count_family(a, c, j)
            if c <= 3 and a >= 2 * c + 1: ok["product bound"] += len(fam) < comb(a + c - 3, c) * E(a, j)
            free = Counter()
            for p in fam:
                ok["cells"] += len(p) != n or components(p) != 1
                s, t = (0, 0), (a - 1, c); L = sorted(p)
                for q, r in itertools.combinations(L, 2):
                    if (q, r) == (s, t): continue
                    X, Y = abs(q[0] - r[0]), abs(q[1] - r[1])
                    ok["X+Y"] += X + Y > a + c - 2; ok["X"] += X > a - 2; ok["Y"] += Y > (a - 2 if c <= a - 2 else a - 1)
                free[min(norm([f(*q) for q in p]) for f in SYM)] += 1
            ok["multiplicity"] += max(free.values()) > (2 if 0 < c < a - 1 else 4)
for k in sorted(ok): need(ok[k] == 0, "clean family, %d placed pieces: %s" % (tot, k))
# corner move: consecutive edges of the same cell; |Delta' - Delta| <= |det(v, v'-v)|/2 + 1/8
bad = cnt = 0
for n in (5, 6, 7, 8):
    for p in free_pieces(n):
        B, R = options(p); m = len(B)
        for (i, j), r in R.items():
            j2 = (j + 1) % m
            if j2 == i or B[j][2] != B[j2][2]: continue
            r2 = R[i, j2]; v, v2 = r[0], r2[0]                                    # doubled coordinates; r[3] = 8 Delta
            cnt += 1; bad += abs(r2[3] - r[3]) > abs(v[0] * v2[1] - v[1] * v2[0]) + 1
need(bad == 0, "corner move, %d pairs of options, n = 5..8" % cnt)
finish()

#!/usr/bin/env python3
"""Lemma "residues" and the known gaps: for the best known multisets (n = 8..20) the lower bound (1/16) sum theta_j rho(m_j), maximised over all index sets
without neighbours, must not exceed F(M) + sum Delta - f(n).  Also: every slope with a0+c0 <= n occurs in these multisets.  A test, not part of a proof."""
import os
from fractions import Fraction as Fr
from math import gcd
from common import need, finish, HERE
phi = lambda v, w: max(v[0] * (w[0] + w[1]), (v[0] + v[1]) * w[0]); rho = lambda x: (x % 8) * (8 - x % 8); det = lambda p, q: p[0] * q[1] - p[1] * q[0]
ok = full = True
for l in open(os.path.join(HERE, "data", "multisets.txt")):
    if l[0] == "#": continue
    t = list(map(int, l.split())); n = t[0]; M = {(t[i], t[i + 1]): t[i + 2] for i in range(3, len(t), 3)}; S = {}
    for (a, c), k in M.items():
        if a > c and a % 2 == 0:
            g = gcd(a // 2, c // 2); u = (a // 2 // g, c // 2 // g); S[u] = S.get(u, 0) + g * k
    U = sorted(S, key=lambda u: Fr(u[1], u[0])); x = y = Fr(0)
    full &= len(U) == sum(gcd(a, c) == 1 for a in range(1, n + 1) for c in range(a) if a + c <= n)
    for j, u in enumerate(U):
        p, q = U[j - 1] if j else (1, 0), U[j + 1] if j + 1 < len(U) else (1, 1)
        w = Fr(det(p, u) * det(u, q), det(p, q)) * rho(S[u]) if u[1] else 0
        x, y = max(x, y), x + w
    gap = Fr(sum(p * q * phi(v, w) for v, p in M.items() for w, q in M.items()), 64) + Fr(t[2], 8) - t[1]; b = max(x, y) / 16; ok &= b <= gap
    print("  n = %2d: residue bound %6.2f, exact gap %6.2f" % (n, b, gap))
need(ok, "residue bound <= exact gap, n = 8..20"); need(full, "every slope occurs, n = 8..20"); finish()

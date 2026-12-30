#!/usr/bin/env python3
"""Section "Numerical observations": least-squares fits of sqrt(f(n))/A(n) to c n^nu + (correction terms), nu = 0.64115 fixed, and the relaxation gap
F_opt(n) - f(n) for 8 <= n <= 20 from the stored multisets.  Observations, not proofs; the checks only compare with the numbers printed in the text."""
import math, os
from fractions import Fraction as Fr
import numpy as np
from common import A, need, finish, HERE
F = {}; GAP = {}
phi = lambda v, w: max(v[0] * (w[0] + w[1]), (v[0] + v[1]) * w[0])
for l in open(os.path.join(HERE, "data", "multisets.txt")):
    if l[0] == "#": continue
    t = list(map(int, l.split())); n = t[0]; F[n] = t[1]; M = {(t[i], t[i + 1]): t[i + 2] for i in range(3, len(t), 3)}
    assert sum(M.values()) == A[n]
    GAP[n] = Fr(sum(p * q * phi(v, w) for v, p in M.items() for w, q in M.items()), 64) + Fr(t[2], 8) - t[1]
print("  gap F_opt - f:", " ".join("%d: %s (%.3f n^2)" % (n, float(g), float(g) / n**2) for n, g in GAP.items()))
need(all(.08 < g / n**2 < .13 for n, g in GAP.items()), "gap/n^2 between 0.08 and 0.13")
nu = .64115; r = {n: math.sqrt(F[n]) / A[n] for n in F}
def fit(ns, ex):
    X = np.array([[n**(nu + e) for e in ex] for n in ns]); y = np.array([r[n] for n in ns])
    return np.linalg.lstsq(X, y, rcond=None)[0]
c = fit(range(12, 21), (0, -nu)); print("  sqrt(f)/A = %.4f n^nu %+.4f on 12..20, C = c^2 = %.4f" % (c[0], c[1], c[0]**2))
need(abs(c[0] - .4155) < 1e-4 and abs(c[1] + .142) < 1e-3, "coefficients of the fit")
need(all(abs((.4155 * n**nu - .142) / r[n] - 1) < 3e-4 for n in range(12, 21)), "relative error of the rounded formula for sqrt(f)/A below 3e-4 on 12..20")
C = [fit(range(lo, hi + 1), ex)[0]**2 for ex in ((0, -nu), (0, -nu, -1), (0, -nu, -2 * nu), (0, -.5, -1)) for lo, hi in ((11, 15), (12, 18), (14, 20), (12, 20), (16, 20))]
print("  C over all windows and forms: %.4f .. %.4f" % (min(C), max(C)))
need(min(C) > .167 and max(C) < .180, "spread of C inside 0.167 .. 0.180")
finish()

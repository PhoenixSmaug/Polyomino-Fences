#!/usr/bin/env python3
"""Psi_n = min over symmetric convex bodies W of (E diam_W)^2 / (4 area W), from histograms of fronts (data/fronts*.txt, written by exact.cpp).
Minimisation by averaged best responses: for a fractional choice M, F(M) is a lower and the quotient for W = K*_M an upper bound for Psi_n
(floating point).  Compared with the known f(n)/A(n)^2.   Usage: psi.py [directory with fronts*.txt]"""
import glob, os, sys
import numpy as np
from common import A, need, finish, HERE
def prepare(items):
    """items: list of (weight, [(a, c), ...]); returns classes, index matrix (padded), weights"""
    cl = {}; rows = [(w, [cl.setdefault(v, len(cl)) for v in F]) for w, F in items]
    k = max(len(r) for _, r in rows); w = np.array([w for w, _ in rows], float)
    return np.array(list(cl), float), np.array([r + [r[0]] * (k - len(r)) for _, r in rows]), w / w.sum()
def g_of(C, m, V=None):
    """g_M(v) for the weights m on the classes C, at the classes V (default C)"""
    V = C if V is None else V; s = C[:, 1] / C[:, 0]; o = np.argsort(s, kind="stable")
    ca = np.r_[0, np.cumsum(C[o, 0] * m[o])]; cc = np.r_[0, np.cumsum(C[o, 1] * m[o])]; i = np.searchsorted(s[o], V[:, 1] / V[:, 0], side="left")
    return V[:, 0] * ca[-1] + V[:, 1] * ca[i] + V[:, 0] * (cc[-1] - cc[i])
def psi(items, it=3000, tol=1e-6):
    C, I, w = prepare(items); row = np.arange(len(I)); l = np.hypot(C[:, 0], C[:, 1])[I]; mu = (w * l.max(1)).sum()
    m = np.zeros(len(C)); np.add.at(m, I[row, l.argmax(1)], w); lo, up = 0, 9e9
    for _ in range(it):
        g = g_of(C, m); F = (m * g).sum() / 16; G = g[I]; lo = max(lo, F); up = min(up, (w * G.max(1)).sum()**2 / (256 * F))
        if up / lo - 1 < tol: break
        x = np.zeros(len(C)); np.add.at(x, I[row, G.argmax(1)], w); d = x - m; gd = g_of(C, d); q2 = (d * gd).sum() / 16; q1 = (m * gd).sum() / 8
        t = 1. if q2 >= 0 else min(1., -q1 / (2 * q2))
        if t <= 0: break
        m = m + t * d
    return dict(lo=lo, up=up, mu=mu, m=m, C=C)
def read(name):
    out = []
    for l in open(name):
        z = list(map(int, l.split())); out.append((z[0], [(z[i] / 2, z[i + 1] / 2) for i in range(1, len(z), 2)]))
    return out
if __name__ == "__main__":
    f = {int(l.split()[0]): int(l.split()[1]) for l in open(os.path.join(HERE, "data", "multisets.txt")) if l[0] != "#"}
    d = sys.argv[1] if len(sys.argv) > 1 else os.path.join(HERE, "data"); ok = low = True; R = []
    for n in range(8, 18):
        name = os.path.join(d, "fronts%d.txt" % n)
        if not os.path.exists(name): continue
        it = read(name); need(sum(w for w, _ in it) == A[n], "n = %d: %d pieces" % (n, A[n])); r = psi(it); q = f[n] / A[n]**2; R.append((n, r["up"] / q - 1))
        print("  Psi in [%.6f, %.6f], f/A^2 = %.6f, mu = %.5f, 4 pi Psi/mu^2 = %.5f" % (r["lo"], r["up"], q, r["mu"], 4 * np.pi * r["up"] / r["mu"]**2))
        ok &= r["up"] / r["lo"] - 1 < 2e-6; low &= r["mu"]**2 / 16 <= r["up"] * (1 + 1e-9) and r["lo"] <= r["mu"]**2 / 4 / np.pi * (1 + 1e-9)
    need(ok and low and R, "brackets for Psi_n, mu^2/16 <= Psi_n <= mu^2/4 pi")
    need(all(-1e-6 < e < 4e-4 for n, e in R if n >= 10), "f(n)/A^2 and Psi_n agree up to 0.04 %, n >= 10"); finish()

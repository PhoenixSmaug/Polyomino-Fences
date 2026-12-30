#!/usr/bin/env python3
"""Theorem "upper bound", part (a): bounds U(n) for f(n)/A(n)^2, 5 <= n <= NMAX (default 70), from the path sums and the linear bound.
The path sums are rounded upward by pathsums.cpp; everything that decides is exact rational arithmetic here.
Usage: upper_table.py ./pathsums ./slots [NMAX] [-t tablefile]"""
import subprocess, sys, os
from fractions import Fraction as Fr
from common import a, A, need, finish, HERE

pathsums, slots = sys.argv[1:3]
NMAX = int(sys.argv[3]) if len(sys.argv) > 3 else 70
rows = [list(map(int, l.split())) for l in open(os.path.join(HERE, "data", "slots18.txt"))]
need(all(r[1] == a[r[0]] for r in rows) and [r[0] for r in rows] == list(range(1, 19)), "slot table: numbers of polyominoes agree with the published ones")
new = [list(map(int, l.split())) for l in subprocess.run([slots, "13"], capture_output=True, text=True, check=True).stdout.splitlines()]
need(new == rows[:13], "slot table: recomputed for up to 13 cells")
coef = "\n".join("%d %d %d %d %d" % (r[0], *r[2:]) for r in rows) + "\n" + "\n".join("%d" % m + (" %d" % (m * a[m])) * 4 for m in range(19, 71))
cap = {}
for l in subprocess.run([pathsums, str(NMAX)], input=coef, capture_output=True, text=True, check=True).stdout.splitlines():
    n, x, y, v = l.split(); cap.setdefault(int(n), {})[int(x), int(y)] = Fr(float.fromhex(v))
for n in (6, 10, 12):                                             # test: the path sums bound the exact numbers
    ex = [list(map(int, l.split())) for l in subprocess.run([slots, str(n), "x"], capture_output=True, text=True, check=True).stdout.splitlines()]
    need(all(cap[n].get((x, y), 0) >= v for x, y, v in ex), "path sums >= exact N_n(X,Y), n = %d; largest quotient %.2f" % (n, max(float(cap[n][x, y] / v) for x, y, v in ex)))

phi = lambda v, w: max(v[0] * (w[0] + w[1]), (v[0] + v[1]) * w[0])
srt = lambda x, y: (max(x, y), min(x, y))
def fill(C, total, L):
    """Largest G over fillings of the capacities C with `total` vectors, and H, and the multiset of the filling."""
    memo = {}
    def g(v):
        if v not in memo: memo[v] = sum(m * phi(v, w) for w, m in L.items())
        return memo[v]
    val = {k: max((g((k[0] + 1, k[1])), (k[0] + 1, k[1])), (g(srt(k[0], k[1] + 1)), srt(k[0], k[1] + 1))) for k in C}
    rest = total; G = 0; M = {}
    for k in sorted(C, key=lambda k: -val[k][0]):
        t = min(rest, C[k]); G += t * val[k][0]; M[val[k][1]] = M.get(val[k][1], 0) + t; rest -= t
        if rest == 0: break
    assert rest == 0
    return G, sum(m * g(w) for w, m in L.items()), M
U = {}
for n in range(5, NMAX + 1):
    T = A[n] if n in A else -(-a[n] // 8)
    h = (n + 1) // 2
    C = {k: min(v, (v + h * a[h]) / 2) for k, v in cap[n].items()}
    Cf = {k: float(v / T) for k, v in C.items()}
    L = {(1, 0): 1., (2, 1): 1.}; best = (9e99, None)              # the choice of L influences only the quality
    for it in range(120):
        G, H, M = fill(Cf, 1.0, L)
        if G * G / H < best[0]: best = (G * G / H, dict(L))
        l = 1 / (it + 1); L = {v: (1 - l) * L.get(v, 0) + l * M.get(v, 0) for v in set(L) | set(M)} if it else M
    Li = {v: round(m * 10**9) for v, m in best[1].items()}; Li = {v: m for v, m in Li.items() if m > 0}
    G, H, _ = fill(C, Fr(T), Li)
    U[n] = G * G / (16 * H * T * T) + Fr(n * n, 8 * T)
need(all(25 * U[n] <= n * n for n in range(9, NMAX + 1)), "U(n) <= n^2/25 for 9 <= n <= %d (largest quotient %.6f at n = 9)" % (NMAX, U[9] / 81))
need(all(40 * U[n] <= n * n for n in range(26, NMAX + 1)), "U(n) <= n^2/40 for 26 <= n <= %d" % NMAX)
if "-t" in sys.argv:
    with open(sys.argv[sys.argv.index("-t") + 1], "w") as f:
        for n in U: f.write("%d %.6f\n" % (n, float(U[n]) + 5e-7))
finish()

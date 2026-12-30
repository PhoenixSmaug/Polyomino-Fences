#!/usr/bin/env python3
"""Table and plot data: exact values, S_0 of Theorem "lower bound" (Burnside), and the stored upper bounds U(n) (data/upper70.txt, written by
upper_table.py -t).  Checks U_s by brute force for small s, n.   Usage: bounds_table.py [output directory]"""
import itertools, math, os, sys
from math import comb
from common import a, A, need, finish, HERE
F = {5: 128, 6: 1597, 7: 19733, 8: 279378, 9: 4010382, 10: 60946897, 11: 935299524, 12: 14634455888, 13: 229946898210, 14: 3637981626331, 15: 57696722580881,
     16: 917858093797379, 17: 14627764259598025, 18: 233572915622194227, 19: 3735351333953780790, 20: 59824850558333171730}
def orbits(s, n):
    """Number of orbits of n-element subsets of an s x s square under its eight symmetries."""
    def fixed(f, l):                                      # f fixed cells, all other cells in cycles of length l
        return sum(comb(f, i) * comb((s * s - f) // l, (n - i) // l) for i in range(min(f, n) + 1) if (n - i) % l == 0)
    o = s % 2
    t = comb(s * s, n) + fixed(o, 2) + 2 * fixed(o, 4) + 2 * fixed(s * o, 2) + 2 * fixed(s, 2)
    assert t % 8 == 0
    return t // 8
def brute(s, n):
    sy = [lambda x, y: (x, y), lambda x, y: (y, x)]; sy = [lambda x, y, f=f, p=p, q=q: ((s - 1 - f(x, y)[0]) if p else f(x, y)[0], (s - 1 - f(x, y)[1]) if q else f(x, y)[1]) for f in sy for p in (0, 1) for q in (0, 1)]
    cells = [(x, y) for x in range(s) for y in range(s)]
    return len({min(tuple(sorted(g(*c) for c in K)) for g in sy) for K in itertools.combinations(cells, n)})
need(all(orbits(s, n) == brute(s, n) for s in range(1, 5) for n in range(0, 7)), "Burnside formula for U_s against brute force, s <= 4, n <= 6")
def S0(n):
    T = A[n] if n in A else -(-a[n] // 8); t = s = 0
    while True:
        u = orbits(s, n)
        if u >= T: return t, T
        t += T - u; s += 1
U = {int(l.split()[0]): float(l.split()[1]) for l in open(os.path.join(HERE, "data", "upper70.txt"))}
need(all(F[n] <= U[n] * A[n]**2 for n in F), "exact values below the upper bounds")
if len(sys.argv) > 1:
    tab = open(os.path.join(sys.argv[1], "tab-bounds.tex"), "w"); dat = open(os.path.join(sys.argv[1], "plot.dat"), "w"); dat.write("n opt lo up iso fit\n")
    for n in range(5, 71):
        s, T = S0(n); lo = (s - 2)**2 / 16 / T**2; r = F[n] / T**2 if n in F else None
        if n >= 16: lo -= 2 * n * n / T
        fit = (0.4155 * n**0.64115 - 0.142)**2
        dat.write("%d %s %.5f %.5f %.4f %.4f\n" % (n, "%.5f" % r if r else "nan", lo, U[n], n * n / 4 / math.pi, fit))
        if n <= 20 or n % 10 == 0:
            tab.write("%d & %s & %s & %.4f & %s & %.2f & %.2f\\\\\n" % (n, "%.4f" % r if r else "--", "%.4f" % (lo - 5e-5) if n >= 16 else "--", U[n] + 5e-5, "%.1f" % (100 * (U[n] / r - 1)) if r else "--", n * n / 25, n * n / 4 / math.pi))
finish()

#!/usr/bin/env python3
"""Theorem "square-root growth": runs strip.cpp for m = 14, u = 23/50 (integer certificate), compares its counts for small rectangles with brute force,
and evaluates omega = m log(4.0025 u)/log Lambda in interval arithmetic.   Usage: strip_check.py ./strip"""
import subprocess, sys
from mpmath import iv, mpf
from common import need, finish
iv.dps = 30
run = lambda *x: subprocess.run([sys.argv[1], *map(str, x)], capture_output=True, text=True, check=True).stdout.split()
def brute(m, L):
    n = 0; idx = lambda r, c: r * L + c
    nb = [sum(1 << idx(p, q) for p, q in ((r + 1, c), (r - 1, c), (r, c + 1), (r, c - 1)) if 0 <= p < m and 0 <= q < L) for r in range(m) for c in range(L)]
    edge_rows = sum(1 << idx(r, c) for r in {0, m - 1} for c in range(L))
    for S in range(1 << (m * L)):
        reach = S & edge_rows; front = reach                    # everything connected with the first or last row
        while front:
            i = (front & -front).bit_length() - 1; front &= front - 1; new = nb[i] & S & ~reach; reach |= new; front |= new
        n += reach == S
    return n
for m, L in ((3, 5), (4, 4), (5, 3)): need(int(run("count", m, L)[0]) == brute(m, L), "admissible subsets of a %d x %d rectangle" % (m, L))
def omega(m, p, q):
    out = run(m, p, q); num, den = out[-1].split("/")
    return m * iv.log(iv.mpf("4.0025") * p / q) / iv.log(iv.mpf(int(num)) / int(den)), " ".join(out)
al, text = omega(14, 23, 50); print("  " + text)
need(al.a > mpf("2.315"), "omega >= %.5f > 2.315" % (float(al.a) - 5e-6))
need(al.a > mpf("2.315") and (al / iv.pi**2).a > mpf("0.2345") and iv.sqrt(4 * al / iv.pi).a > mpf("1.716"), "omega > 2.315, omega/pi^2 > 0.2345, sqrt(4 omega/pi) > 1.716")
al, _ = omega(1, 1, 1); need(al.a > 2, "m = 1, u = 1: omega > 2")
finish()

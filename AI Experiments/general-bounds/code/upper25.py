#!/usr/bin/env python3
"""Repeats all finite computations of the proof of Theorem "bound for all n >= 5", f(n) <= n^2 A(n)^2 / 25 for n >= 5, in exact arithmetic (integers and Fractions).
Standard library only, no input files, independent of the Lean files. Run: python3 upper25.py   (pypy3 also works)
It checks the numbers, not the lemmas. Every failed check raises an AssertionError."""
import sys, time
from fractions import Fraction as Fr
from math import comb, isqrt
from collections import Counter

T0 = time.time()
def say(*x): print(f"[{time.time() - T0:5.1f} s]", *x, flush=True)

# --- Step 1: fixed polyominoes: numbers a(1..13), boxes and symmetry numbers for n <= 11 (Redelmeier's algorithm)
def new_cells(u, seen):
    x, y = u
    return [q for q in ((x + 1, y), (x - 1, y), (x, y + 1), (x, y - 1)) if (q[1] > 0 or (q[1] == 0 and q[0] >= 0)) and q not in seen]

def count(n):
    """number of fixed n-ominoes; the last level is only counted"""
    def rec(U, seen, k):
        if k == 1: return len(U)
        r, U = 0, list(U)
        while U:
            N = new_cells(U[-1], seen); U.pop()
            r += rec(U + N, seen.union(N), k - 1)
        return r
    return rec([(0, 0)], {(0, 0)}, n)

def polyominoes(n):
    """all fixed n-ominoes, first cell in reading order = origin"""
    def rec(U, seen, P):
        U = list(U)
        while U:
            u = U.pop(); Q = P + (u,)
            if len(Q) == n: yield Q
            else:
                N = new_cells(u, seen)
                yield from rec(U + N, seen.union(N), Q)
    yield from rec([(0, 0)], {(0, 0)}, ())

def box_and_mult(P):
    """X = width - 1, Y = height - 1, number of the 8 grid symmetries that map P to a translate of P"""
    x0 = min(x for x, y in P); X = max(x for x, y in P) - x0; Y = max(y for x, y in P)
    S = {(x - x0, y) for x, y in P}; m = 0
    for a in (0, 1):
        for b in (0, 1):
            for c in (0, 1):
                m += all(((Y - y if b else y, X - x if c else x) if a else (X - x if b else x, Y - y if c else y)) in S for x, y in S)
    return X, Y, m

a = [None] + [count(n) for n in range(1, 14)]
say("a(1..13) =", a[1:])

# --- Step 2: 5 <= n <= 11. L = p(1,0) + q(1,1) + r(2,1)
def g(p, q, r, x, y): return p * (x + y) + 2 * q * x + r * max(3 * x, 2 * (x + y))
def H(p, q, r): return p * g(p, q, r, 1, 0) + q * g(p, q, r, 1, 1) + r * g(p, q, r, 2, 1)
f_small = {5: 128, 6: 1597}
L_box = {7: (2, 1, 4), 8: (3, 2, 5), 9: (2, 2, 5), 10: (2, 2, 5), 11: (1, 2, 4)}
print(" n      A   L=(p,q,r)     H         S   bound for f/(n^2 A^2)")
for n in range(5, 12):
    C = Counter(); num = 0
    for P in polyominoes(n):
        X, Y, m = box_and_mult(P); C[max(X, Y), min(X, Y)] += m; num += 1
    assert num == a[n]
    assert sum(C.values()) % 8 == 0
    A = sum(C.values()) // 8
    if n in f_small:
        v = Fr(f_small[n], n * n * A * A); print(f"{n:2d} {A:6d}   f = {f_small[n]} (known value) {float(v):31.6f}")
    else:
        L = L_box[n]; S8 = sum(m * g(*L, X + 1, Y) for (X, Y), m in C.items()); assert S8 % 8 == 0
        S = S8 // 8; h = H(*L)
        v = Fr(S * S, 16 * h * n * n * A * A) + Fr(1, 8 * A)
        print(f"{n:2d} {A:6d}   {L}   {h:4d} {S:9d}   {float(v):.6f}")
    assert v <= Fr(1, 25) and A * A >= 100
say("5 <= n <= 11 done")

# --- Step 3: 12 <= n <= 100
def low(t):
    """lower bound for a(t), from a(1..13) and a(i) a(j) <= a(i + j - 1)"""
    q = max(0, (t - 2) // 12)
    return a[13] ** q * a[t - 12 * q]
N1 = 100
D = [(1, 0), (0, 1), (-1, 0), (0, -1)]                       # E N W S; the opposite of h is h + 2 mod 4
gain = [2 * x + y for x, y in D]
# paths[l] = Counter of s = 2x + y over the admissible paths with l cells; state = last two steps
paths = [None, None, Counter(gain)]
st = {(h, k): Counter({gain[h] + gain[k]: 1}) for h in range(4) for k in range(4) if (h + 2) % 4 != k}
for l in range(3, N1 + 1):
    tot = Counter(); nxt = {k: Counter() for k in st}
    for (h, k), c in st.items():
        for s, v in c.items(): tot[s] += v
        for j in range(4):
            if (k + 2) % 4 == j or (h != k and (h + 2) % 4 == j): continue
            t = nxt[k, j]
            for s, v in c.items(): t[s + gain[j]] += v
    paths.append(tot); st = nxt
B = 1 << 256                                                  # quotients are rounded up to multiples of 1/B
def attached(l, m):
    """B * sum_k C(2l+2,k) C(m+k-1,2k-1) / a(l+k), rounded up"""
    if m == 0: return -(-B // low(l))
    return sum(-(-B * comb(2 * l + 2, k) * comb(m + k - 1, 2 * k - 1) // low(l + k)) for k in range(1, m + 1))
worst = (0, 0); line = []
for n in range(12, N1 + 1):
    best = None; R = {}
    for t in range(5 * n // 4, 3 * n // 2 + 1):               # any t is allowed; the best one is taken
        Q = 0
        for l in range(t // 2 + 1, n + 1):
            W = sum(v * (s + 2 - t) for s, v in paths[l].items() if s + 2 > t)
            if W:
                if l not in R: R[l] = attached(l, n - l)
                Q += W * R[l]
        G = t + Fr(8 * Q, B)                                  # bound for the mean of s_P + 2
        v = G * G / (56 * n * n) + Fr(1, low(n))
        if best is None or v < best[0]: best = (v, t)
    assert best[0] <= Fr(1, 25), n
    line.append((n, best[1], best[0])); worst = max(worst, (best[0], n))
print("  n   t   bound for f/(n^2 A^2)")
for n, t, v in line:
    if n <= 26 or n % 10 == 0: print(f"{n:3d} {t:3d}   {float(v):.6f}")
say(f"12 <= n <= {N1} done; largest value {float(worst[0]):.6f} at n = {worst[1]}")

# --- Step 4: constants for n >= 101
assert all(a[t] >= Fr(1, 2) * Fr(10, 3) ** (t - 1) for t in range(1, 14)) and Fr(10, 3) ** 12 <= a[13]
w = [81, 27, 1, 3]                                            # 3^(gain + 2)
assert max(sum(w) - w[(h + 2) % 4] for h in range(4)) == 111 and sum(w) == 112
x = Fr(3, 14); beta = 1 + Fr(3, 10) * x / (1 - x) ** 2
assert x / (1 - x) ** 2 == Fr(42, 121) and beta == Fr(668, 605)
y = Fr(111, 9) * beta ** 2 * Fr(3, 10) * x
assert y <= Fr(967, 1000) and Fr(967, 1000) / (1 - Fr(967, 1000)) <= 30
assert Fr(112, 111) * 6 * beta ** 4 * x <= 2
assert Fr(480) ** 50 * Fr(14, 3) ** (50 * 101) <= Fr(3) ** (73 * 101) and Fr(14, 3) ** 50 <= Fr(3) ** 73
n = 101
assert Fr(73 * n + 49, 50) + 1 <= Fr(149, 100) * n and Fr(149, 100) - Fr(73, 50) > 0
assert Fr(1, 2) * Fr(10, 3) ** 100 >= 10000 and Fr(149, 100) ** 2 / 56 + Fr(1, 10000) <= Fr(1, 25)
say("n >= 101: constants done. ALL CHECKS PASSED")

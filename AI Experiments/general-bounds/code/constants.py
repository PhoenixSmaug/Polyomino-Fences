#!/usr/bin/env python3
"""Exact integer checks of the numerical conditions in the proofs of
  * Theorem "lower bound"   (n >= 16),
  * Theorem "small gap"     (n >= 50),
  * Theorem "unbounded gap" (n >= 50, n = 2^k >= 64).
Each condition is tested for a range of n; the text proves by growth that it then holds for all larger n.
Exit status 1 if anything fails."""
import sys
from math import comb, gcd, isqrt
from fractions import Fraction as Fr
from common import A, a, need, finish

# ---------------------------------------------------------------- Theorem "lower bound"
def lower(n):
    Alow = A[n] if n in A else -(-a[n] // 8)
    m = n if n % 2 else n - 1
    steep = comb(m - 1, (m - 1) // 2) // 8
    r = 7 * (n + 2)**2 // 4 + 8 * n + 4
    return steep >= 8 * n + 36, r * r <= 8 * Alow, 4 * Alow > 20 * r * n
need(all(all(lower(n)) for n in range(16, 71)), "lower bound: conditions (L1)-(L3), n = 16..70")
print("  first n for which (L1)-(L3) all hold from there on:", next(n for n in range(8, 71) if all(all(lower(k)) for k in range(n, 71))))

# ---------------------------------------------------------------- Theorem "small gap"
def gap(n):
    m = n if n % 2 else n - 1
    al = (m + 1) // 2
    flat = comb(n - 1, n // 4) // 2
    steep = comb(m - 1, (m - 1) // 2) // 8
    q, sigma, tau, lam = 128 * n**3, 5 * n**4, 265 * n**5, 43 * n**6
    s = steep - q - 128 * n**4                       # steep pieces in standard use
    return dict(
        G1=flat > q + 2 * sigma,
        G2=(n - 2) * s > 2 * tau,
        G3=m * s > 2 * tau,
        G4=al * s > 2 * tau + 27 * n * n + 3 * lam,
        G5=s > 100 * n * n)
bad = [n for n in range(20, 2001) if not all(gap(n).values())]
print("  gap conditions fail for n =", bad, "in 20..2000; at the largest:", [k for k, v in gap(bad[-1]).items() if not v])
need(max(bad) < 50, "small gap: conditions (G1)-(G5), n = 50..2000")
# growth from n to n+4 (flat) and n+2 (steep), against polynomials of degree <= 6 with nonnegative coefficients
g4 = lambda n: Fr(256 * n * (n + 1) * (n + 2) * (n + 3), (n + 4) * (3 * n + 3) * (3 * n + 7) * (3 * n + 11))
need(all(Fr(comb(n + 3, (n + 4) // 4), comb(n - 1, n // 4)) >= g4(n) for n in range(50, 400)), "growth of binom(n-1, floor(n/4)) is at least the stated quotient, n = 50..399")
need(g4(50) > 8 and Fr(54, 50)**6 < 2, "flat pieces grow by more than 8 per four steps, polynomials by less than 2")
need(Fr(4 * 48 + 2, 48 + 2) > 3 and Fr(52, 50)**6 < 2, "steep pieces grow by more than 3 per two steps")

# elementary constants of the proof, divided by the power of n that is claimed (all quotients decrease in n)
def small(n):
    r = 4 * n + 2
    return dict(
        sigma=n * n * (4 * (n + 1)**2 + 6 * (n + 1)) + 8 * n <= 5 * n**4,
        steepcost=64 * n**4 + 64 * n**3 <= 66 * n**4,
        tau=4 * n * 66 * n**4 + r * r * n * n + 6 * r * n * n + 8 * n <= 265 * n**5,
        light=8 * (10 * n * n + 2) + 16 * n <= 81 * n * n and 28 * n + 6 <= 81 * n * n,
        lam=(n + 1)**2 * 81 * n**4 <= 2 * 43 * n**6)
need(all(all(small(n).values()) for n in range(50, 3000)), "auxiliary constants sigma, tau, lambda")

# deficits, polygon loss, pockets
from balance_test import bound                          # bound for the loss of the polygon
from slopes import E
ok = dict.fromkeys(["deficits: one piece <= 9 n^2, two pieces <= 18 n^2", "polygon loss < 6.86 n^2", "E(n)/n^2 decreases for each parity, E(52), E(53) < 6.86 n^2", "total loss < 28.98 n^2",
                    "at most 3 replacements by m", "slope 2/(n-2): enough clean pieces", "slope 0, class (n-5,0): mass > 36 n^2", "steep directions keep > 12 n^2 vectors"], True)
K = list(ok); prev = {}
for n in range(50, 5001):
    m = n if n % 2 else n - 1; t = 7 * n + Fr(3, 2)
    two = 8 * (n + Fr(3, 2) * n * n + 2 * (Fr(n, 4) + Fr(1, 8)) + Fr(n * n, 2) + n + Fr(n + 1, 4)) + 2 * (t + Fr(1, 2))
    one = 8 * (n + Fr(3, 4) * n * n + Fr(n, 4) + Fr(1, 8) + Fr(n * n, 8) + Fr(n, 4) + Fr(n + 1, 16)) + t + Fr(1, 2)
    ok[K[0]] &= one <= 9 * n * n and two <= 18 * n * n
    p = bound(n); e = bound(n, True) / n**2; tot = (p + 22 * n * n + 6 * n) / n**2
    ok[K[1]] &= p < Fr(686, 100) * n * n and p <= e * n * n
    ok[K[2]] &= e <= prev.get(n % 2, 99) and (n < 52 or e < Fr(686, 100)); prev[n % 2] = e
    ok[K[3]] &= tot < Fr(2898, 100)
    ok[K[4]] &= 2 * n + Fr(3 * (m - 1), 2) + Fr(1, 2) < 4 * m
    if n % 2: ok[K[5]] &= (comb(n - 3, 2) // 2 - 1) // 8 >= 2 * (-(-(n - 2) // 8)) + 2
    ok[K[6]] &= (n - 5) * (Fr(comb(n - 9, 5), 4) - 1) > 36 * n * n
    if n <= 2000: ok[K[7]] &= Fr(100 * n * n, 8) - 11 > 12 * n * n
    if n in (50, 51, 100, 5000): print("  n = %d: polygon loss <= %.2f n^2, total <= %.2f n^2" % (n, p / n**2, tot))
def closing(n):                                         # the closing step for all |p| <= 2n + 2 beta + 1/2 and the supply of the long classes
    m = n if n % 2 else n - 1; be = (m - 1) // 2
    for p in range(2 * n + 2 * be + 1):
        k = max(0, -((be - p) // m)); r = abs(p - k * m)
        if k > 3 or r > be: return False
        if r and (n - r) % 2: r -= 1
        if r > 1 and not (2 * r < n and (n - r) % 2 == 0 and 4 * (n - r) // 2 > n and comb(n - 3, (n - r) // 2) // 2 - 1 >= 8): return False
        if r == 1 and n % 2 == 0: return False
    return True
ok["closing step for all p, n = 50..400"] = all(closing(n) for n in range(50, 401))
ok["degree of E(a, .)"] = all(sum(min(i - 1, a_ - 2 - i) for i in range(1, a_ - 1)) == (a_ - 3)**2 // 4 for a_ in range(4, 300))
ok["binomial bound for E"] = all(E(a_, j) >= comb(a_ - 4, i) for a_ in (20, 35, 48) for i in (1, 2, 5) for j in range(i, min(60, (a_ - 3)**2 // 4 - i) + 1))
h = True                                                # the inequalities in the proof of Lemma "every slope", for all n >= 50
def every_slope(n):
    t = 36 * n * n; ge = lambda a_, x: a_ * (x - 1) > t; B = comb; H = Fr(1, 2)
    yield ge(n - 5, Fr(B(n - 9, 5), 4)); yield (n - 2) * ((n - 5) * (n - 6) - 1) - t == n * n * (n - 49) + 51 * n - 58 > 0
    yield ge(Fr(n + 2, 2), H * B(n - 3, 3)); S = n // 2 + 1                                # smallest S with n <= 2S-1
    yield ge(Fr(S + 1, 2), Fr(B(S - 3, 6), 8)); yield ge(S - 5, Fr(B(S - 3, 5), 4)); yield ge(S - 4, H * B(S - 3, 3) * (S - 8))
    x = n - 3; yield ge(x, H * B(x - 1, 2) * (x - 4)); yield ge(x, H * (x - 2) * B(x - 4, 2))
    x = S - 2; yield ge(x, H * B(x - 1, 2) * B(x - 4, 2)); x = (n - 1) // 2; yield ge(x, H * (x - 2) * B(x - 4, 3))   # n <= 2a+2
    x = S - 4; yield x + 6 <= (x - 3)**2 // 4
h = all(all(every_slope(n)) for n in range(50, 5001))
h &= all(Fr(2 * x + 1, 2 * x - 1)**2 < Fr(x + 1, x)**3 for x in range(22, 5001))
ok["Lemma every slope, n = 50..5000"] = h
for k_ in ok: need(ok[k_], "small gap: " + k_)

# ---------------------------------------------------------------- Theorem "unbounded gap"
pal = lambda L, c: comb(L // 2, c // 2) if L % 2 or c % 2 == 0 else 0      # palindromic 0-1 words of length L with c ones
def pal_check(L, c):
    return sum(1 for w in range(1 << L) if bin(w).count("1") == c and all((w >> i & 1) == (w >> (L - 1 - i) & 1) for i in range(L)))
need(all(pal(L, c) == pal_check(L, c) for L in range(1, 13) for c in range(L + 1)), "number of palindromic words, L <= 12")
N = lambda n, c: (comb(n - 1, c) + pal(n - 1, c)) // 2
def window(n):
    m = n if n % 2 else n - 1
    al, be = (m + 1) // 2, (m - 1) // 2
    return [c for c in range(1, n) if gcd(n, c) == 1 and (c + 1) * al <= be * (n - c - 1)]
for k in range(5, 14):
    n = 2**k
    W = window(n)
    need(W == list(range(1, n // 2 - 2, 2)), f"window for n = {n}")
    need(all((N(n, c) % 2 == 1) == (c % 4 == 3) for c in W), f"  N(c) odd exactly for c = 3 mod 4, n = {n}")
    need(sum(c % 4 == 3 for c in W) == n // 8 - 1, f"  number of c = 3 mod 4 is n/8-1, n = {n}")
rho = lambda x: (x % 8) * (8 - x % 8)
need(all(sum(rho(N(n, c)) for c in window(n)) == 16 for n in (65, 129, 257, 513)), "n = 2^k + 1: the residues add up to 16 only")
def farey_ok(n):                                        # Lemma "neighbours": theta = 1 for the slopes c/(n-c), c in W_n
    F = sorted(((Fr(c, a_), a_, c) for a_ in range(1, n + 1) for c in range(a_) if a_ + c <= n and gcd(a_, c) == 1)); W = set(window(n)); det = lambda p, q: p[1] * q[2] - p[2] * q[1]
    return all(det(F[j - 1], u) == det(u, F[j + 1]) == det(F[j - 1], F[j + 1]) == 1 and F[j - 1][1] + F[j - 1][2] < n > F[j + 1][1] + F[j + 1][2] for j, u in enumerate(F) if u[1] + u[2] == n and u[2] in W)
need(all(farey_ok(n) for n in list(range(50, 81)) + [128]), "theta = 1 for the long slopes, n = 50..80, 128")
if "-v" in sys.argv:
    for n in list(range(50, 80)) + [127, 128, 129, 256, 257, 512, 1024]:
        print("  n", n, "lower bound for the gap from the residues: %.3f" % ((sum(rho(N(n, c)) for c in window(n)) - 16) / 16))
finish()

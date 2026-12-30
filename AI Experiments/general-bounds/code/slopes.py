#!/usr/bin/env python3
"""Test of Lemma "every slope" (the proof in the text is by hand).  For n = 50..NMAX and every primitive (a0,c0), a0>c0>=0, a0+c0<=n, slope < beta/alpha,
checks that some multiple (a,c) has  clean pieces - 1 >= 24  and  a*(clean pieces - 1) > 36 n^2 , except for the classes (n-1,1) and (n-2,2) (n odd).
For n < 100 the family C(a,c) is counted exactly by a recursion if the simple bounds do not suffice; for (n-2,1) the pieces are listed, and their number
is compared with the bound (n-5)(n-6) of the text.   Usage: slopes.py [NMAX]"""
import sys
from math import comb, gcd
from functools import lru_cache
def depth(a, c, i): return max(0, min(i - 1, a - 2 - i, a - 2 - c))
@lru_cache(None)
def Epoly(a, J):
    p = [1] + [0] * J
    for i in range(1, a - 1):
        k = min(i - 1, a - 2 - i); s = 0; q = []
        for x in range(J + 1):
            s += p[x]
            if x > k: s -= p[x - k - 1]
            q.append(s)
        p = q
    return p
def E(a, j): return Epoly(a, j)[j]
def count_family(a, c, j):
    dp = [[0] * (j + 1) for _ in range(c + 1)]; dp[0][0] = 1                        # dp[row][extra cells], at the entrance of column i
    for i in range(1, a - 1):
        nd = []
        for r in range(c + 1):
            k = r + depth(a, c, i); s = 0; q = []; p = dp[r]
            for x in range(j + 1):
                s += p[x]
                if x > k: s -= p[x - k - 1]
                q.append(s)
            if r: q = [u + w for u, w in zip(q, nd[-1])]                              # climb inside the column
            nd.append(q)
        dp = nd
    return dp[c][j]
def exact_class(a, c, j):
    """number of free pieces in the family, by listing (only for c = 1, j = 1)"""
    assert c == 1 and j == 1
    S = set()
    for i0 in range(1, a - 1):                                                          # the step up is in column i0
        path = {(x, 0) for x in range(i0 + 1)} | {(x, 1) for x in range(i0, a)}
        for i in range(1, a - 1):
            lo = 0 if i <= i0 else 1
            if lo + depth(a, c, i) >= 1:
                p = path | {(i, lo - 1)}; q = {(a - 1 - x, 1 - y) for x, y in p}
                S.add(min(tuple(sorted(p)), tuple(sorted(q))))
    return len(S)
def bound(a, c, j, exact=True):
    if j == 0 or c >= 4: b = comb(a + c - 3, c)
    else: b = comb(a + c - 3, c) * E(a, j) if a >= 2 * c + 1 else 0
    if c >= 4 and j: b = (b + 1) // 2
    d = 4 if c in (0, a - 1) else 2
    b = -(-b // d)
    return b
def main(nmax):
    from common import need, finish
    worst = {}
    for n in range(50, nmax + 1):
        m = n if n % 2 else n - 1; al, be = (m + 1) // 2, (m - 1) // 2; fails = []; low = None
        for q in range(1, n + 1):
            for c0 in range(0, (q + 1) // 2):
                a0 = q - c0
                if gcd(a0, c0) != 1 or c0 * al >= be * a0: continue
                good = False
                for k in range(n // q, 0, -1):
                    a, c, j = k * a0, k * c0, n - k * q
                    if a < 5 or 2 * (a + c) < n: continue
                    b = bound(a, c, j)
                    if not (b - 1 >= 24 and a * (b - 1) > 36 * n * n) and n < 100:
                        d = 4 if c in (0, a - 1) else 2
                        b = -(-count_family(a, c, j) // d)
                        if (c, j) == (1, 1): b = exact_class(a, c, j); assert b >= (n - 5) * (n - 6)
                    if b - 1 >= 24 and a * (b - 1) > 36 * n * n:
                        good = True; r = a * (b - 1) / (36 * n * n)
                        if low is None or r < low[0]: low = (r, a, c, j)
                        break
                if not good: fails.append((a0, c0))
        want = [(n - 1, 1)] + ([(n - 2, 2)] if n % 2 else [])
        extra = [f for f in fails if f not in want]
        if extra or n in (50, 51, 60, 99, 100, 150, nmax): print("  n =", n, " not certified:", fails, " smallest certified ratio %.2f at %s" % (low[0], low[1:]), flush=True)
        if extra: worst[n] = extra
    need(not worst, "every slope except 1/(n-1), 2/(n-2) (n odd) has mass > 36 n^2 in clean pieces of one class, n = 50..%d" % nmax)
    finish()
if __name__ == "__main__": main(int(sys.argv[1]) if len(sys.argv) > 1 else 130)

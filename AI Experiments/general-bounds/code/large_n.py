#!/usr/bin/env python3
"""Theorem "upper bound", part (b) for n >= 71.
For each of eleven pairs (z, p) the exponential moment of the displacements is bounded by a Neumann series that is certified with a rational
vector; logarithms are evaluated in interval arithmetic (mpmath.iv, 40 digits); the maximum over the polygon K is taken over rational vertices.
Floating point numbers only propose the certificates."""
import itertools, math, os
from fractions import Fraction as Fr
import numpy as np
from mpmath import iv, mpf
from common import a, need, finish, HERE
iv.dps = 40

# The half planes p.(x,y) <= 1 that define K (first coordinate >= second), each with the value z used for it.
FINITE = """0.140 1.9850354 0.0002095  0.140 1.9803240 0.1800377  0.140 1.9649627 0.3686231  0.135 1.9370241 0.5657074  0.135 1.8992377 0.7439385  0.135 1.8519762 0.9068596
 0.135 1.7964614 1.0533236  0.135 1.7333813 1.1844167  0.135 1.6629672 1.3018280  0.130 1.5838140 1.4088517  0.130 1.4992419 1.5023242"""
def rows(text):
    t = [Fr(x) for x in text.split()]
    return [tuple(t[i:i + 3]) for i in range(0, len(t), 3)]

I = lambda x: iv.mpf(Fr(x).numerator) / iv.mpf(Fr(x).denominator)
hi, lo = (lambda t: mpf(t.b)), (lambda t: mpf(t.a))
LAMBDA_UP = Fr(45252, 10000)                                     # proved upper bound for the growth constant; a(m) <= LAMBDA_UP^m
SLOT = [list(map(int, l.split())) for l in open(os.path.join(HERE, "data", "slots18.txt"))]

def betas(z):
    """Upper bounds for beta_1, beta_2, beta_3, beta_m at z."""
    q = LAMBDA_UP * z; assert q < 1
    tail = sum(m * a[m] * z**m for m in range(19, 71)) + q**71 * (71 / (1 - q) + q / (1 - q)**2)
    up = lambda f: Fr(math.floor(f * 10**15) + 1, 10**15)
    return [1 + up(sum(r[i] * z**r[0] for r in SLOT) + tail) for i in (2, 3, 4, 5)]

opp = lambda p, q: (p - q) % 4 == 2                              # directions 0..3 = N, E, S, W; order N < E < S < W
STATES = [w for w in itertools.product(range(4), repeat=3) if not opp(w[0], w[1]) and not opp(w[1], w[2]) and not opp(w[0], w[2])]
INDEX = {w: i for i, w in enumerate(STATES)}

def moment(z, E, N):
    """Upper bound C for sum_n z^n sum_delta N_n(delta) E^dx N^dy (None if the certificate fails)."""
    b1, b2, b3, bm = betas(z); e = [N, E, 1 / N, 1 / E]; k = len(STATES)
    M = [[Fr(0)] * k for _ in STATES]
    for w in STATES:
        for d in range(4):
            v = (w[1], w[2], d)
            if v not in INDEX: continue
            if d == w[2]: f = b3 * b3
            elif opp(w[0], d) and w[1] == w[2]: f = b2 * b2
            else: f = b2 * b2 / (b3 * b3) * (1 if w[2] > d else bm)
            M[INDEX[w]][INDEX[v]] += z * f * e[d]
    F = np.array([[float(x) for x in r] for r in M])
    if max(abs(np.linalg.eigvals(F))) >= 1: return None
    X = [Fr(float(t) * (1 + 1e-7)).limit_denominator(10**9) for t in np.linalg.solve(np.eye(k) - F, np.ones(k))]
    if not all(X[i] > 0 and X[i] >= 1 + sum(m * t for m, t in zip(r, X) if m) for i, r in enumerate(M)): return None      # exact
    end = z * b1**3; inner = z * b2 * b2 * bm; s = sum(e)
    long_ = end * end * inner**2 * sum(e[w[0]] * e[w[1]] * e[w[2]] * X[i] for w, i in INDEX.items())
    return z * b1**4 + end * end * (s + inner * s * s) + long_

def vertices(P):
    L = [(p, q, Fr(1)) for p, q in P] + [(Fr(0), Fr(1), Fr(0)), (Fr(1), Fr(-1), Fr(0))]; V = []
    for (A, B, C), (D, E, F) in itertools.combinations(L, 2):
        d = A * E - B * D
        if d:
            x, y = (C * E - B * F) / d, (A * F - C * D) / d
            if x >= y >= 0 and all(p * x + q * y <= 1 for p, q in P): V.append((x, y))
    return V
phi = lambda v, w: max(v[0] * (w[0] + w[1]), (v[0] + v[1]) * w[0])
def kappa(V):
    f = [(float(x), float(y)) for x, y in V]; k = len(V); m = [1 / k] * k; best = (9,)
    for it in range(6000):
        g = [sum(m[j] * phi(f[i], f[j]) for j in range(k)) for i in range(k)]; H = sum(p * q for p, q in zip(m, g))
        if max(g)**2 / H < best[0]: best = (max(g)**2 / H, m[:])
        i = g.index(max(g)); l = 1 / (it + 2); m = [t * (1 - l) for t in m]; m[i] += l
    w = [round(t * 10**7) for t in best[1]]                          # an integer measure L; everything below is exact
    g = [sum(w[j] * phi(V[i], V[j]) for j in range(k) if w[j]) for i in range(k)]; H = sum(p * q for p, q in zip(w, g))
    g1 = sum(w[j] * (V[j][0] + V[j][1]) for j in range(k))            # g(1,0)
    return max(g)**2 / (16 * H), g1, H, g1 <= 2 * max(g)

def analyse(table, lam, thetas):
    P = [(p, q) for _, p, q in table]; V = vertices(P); res = []
    for z, p, q in table:
        L = -iv.log(I(z)) - iv.log(lam); cand = []
        for th in thetas:
            E, N = (Fr(math.exp(float(c) * float(hi(L)) * th)).limit_denominator(10**7) for c in (p, q))
            if N < 1: continue
            C = moment(z, E, N)
            if C is None: continue
            s = min(lo(iv.log(I(E)) / I(p)), lo(iv.log(I(N)) / I(q)))   # (log E, log N) >= s p componentwise
            cand.append((C, s, L))
        assert cand; res.append(cand)
    return V, res

l0 = iv.exp(iv.log(iv.mpf(a[70])) / 70)
c0 = min([mpf(1)] + [lo(iv.mpf(a[r]) / l0**r) for r in range(1, 70)])
print("  lambda_0 >= %.4f, c_0 >= %.4f" % (float(lo(l0)) - 5e-5, float(c0) - 5e-5))
V, res = analyse(rows(FINITE), l0, (.9, .93, .95, .97, .98, .99, .995))
k, g1, H, two = kappa(V); need(two, "g(1,0) <= 2 max g on K"); sk = iv.sqrt(I(k)); e1 = I(g1) / (4 * iv.sqrt(I(H)))
print("  kappa <= %.6f, g(1,0)/(4 sqrt H) <= %.5f" % (float(k) + 5e-7, float(hi(e1)) + 5e-6))
for n, tau, t in ((71, Fr(14, 10), Fr(1, 25)), (235, Fr(112, 100), Fr(1, 40))):
    eps = mpf(0); neg = True
    for cand in res:
        v = min(((8 * I(C) / c0 * iv.exp(n * (L - I(tau) * s))).b, (L - I(tau) * s).b) for C, s, L in cand); eps += v[0]; neg &= v[1] < 0
    b = (sk * (I(tau) + iv.mpf(3) / n) + e1 * iv.mpf([0, eps]))**2 + iv.mpf(1) / (a[70] // 8)
    need(neg and b.b < lo(I(t)), "f(n) <= n^2 A^2/%d for all n >= %d: bound %.5f, exceptional fraction %.5f" % (1 / t, n, float(b.b), float(eps)))
finish()

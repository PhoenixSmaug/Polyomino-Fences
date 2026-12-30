#!/usr/bin/env python3
"""Tests of the steps in Section "Random polyominoes are sub-ballistic" (small gaps in the text would show here; no proof depends on it), on all animals up to 7 cells and on random larger ones:
  * Lemma "partition": the recursion of the proof gives connected sets with at most 4r cells, at most n/r + 1 of them,
  * Lemma "a partition costs little": the walk with marks, its length, the bound 8r for the steps, and the decoding of the animal from the word and from X_1*...*X_N,
  * cutting at a narrow line: L and R are animals, sizes, renewal lines, narrow lines, recovery of (P, x) from (L, R), and L*R."""
import random
from common import need, finish
random.seed(7)
N4 = ((1, 0), (-1, 0), (0, 1), (0, -1))
def comp(P, c):
    S = {c}; T = [c]
    while T:
        x, y = T.pop()
        for d, e in N4:
            q = (x + d, y + e)
            if q in P and q not in S: S.add(q); T.append(q)
    return S
conn = lambda P: comp(P, next(iter(P))) == set(P)
def norm(P): a, b = min(P); return frozenset((x - a, y - b) for x, y in P)                    # b(P) = 0
def glue(P, Q): a, b = max(P); return frozenset(P) | frozenset((x + a + 1, y + b) for x, y in Q)
def cols(P):
    C = {}
    for x, y in P: C.setdefault(x, []).append(y)
    return {x: (min(v), max(v)) for x, v in C.items()}
def renewal(P): C = cols(P); return [i for i in range(max(C)) if C[i][1] == C[i + 1][0]]
def narrow(P, M): C = cols(P); return [i for i in range(max(C)) if max(C[i][1], C[i + 1][1]) - min(C[i][0], C[i + 1][0]) < M]
width = lambda P: max(P)[0] - min(P)[0] + 1

def partition(P, c, r):
    """the sets A_i and C of the proof"""
    A = []; P = set(P); deg = sum((c[0] + d, c[1] + e) in P for d, e in N4)
    if len(P) == 1: return A, {c}
    c2 = next((c[0] + d, c[1] + e) for d, e in N4 if (c[0] + d, c[1] + e) in P)
    P2 = comp(P - {c}, c2); A1, C1 = partition(P - P2, c, r); A2, C2 = partition(P2, c2, r); A = A1 + A2
    if len(C2) >= r: A.append(C2); C = C1
    else: C = C1 | C2
    assert len(C) <= 1 + deg * (r - 1) and c in C and conn(C)
    return A, C

def test(P, r, M):
    P = norm(P); n = len(P); A, C = partition(P, random.choice(sorted(P)), r); S = A + [C]
    assert all(conn(X) and len(X) <= 4 * r for X in S) and all(len(X) >= r for X in A) and (len(S) - 1) * r <= n
    assert sum(map(len, S)) == n and set().union(*S) == P
    # walk
    adj = lambda X, Y: any((x + d, y + e) in Y for x, y in X for d, e in N4)
    W = [(next(i for i, X in enumerate(S) if (0, 0) in X), 1)]; seen = {W[0][0]}
    while len(seen) < len(S):
        i, k = random.choice([(i, k) for i, (y, _) in enumerate(W) for k in range(len(S)) if k not in seen and adj(S[y], S[k])])
        W[i + 1:i + 1] = [(k, 1), (W[i][0], 0)]; seen.add(k)
    assert len(W) <= 2 * len(S) and all(adj(S[a], S[b]) for (a, _), (b, _) in zip(W, W[1:])) and sorted(k for k, m in W if m) == list(range(len(S)))
    pos = [min(S[k]) for k, _ in W]; u = [(0, 0)] + [(b[0] - a[0], b[1] - a[1]) for a, b in zip(pos, pos[1:])]
    assert pos[0] == (0, 0) and all(max(map(abs, v)) <= 8 * r for v in u)
    word = [(v, len(S[k]) if m else 0) for v, (k, m) in zip(u, W)]
    X = None
    for k, m in W:
        if m: X = norm(S[k]) if X is None else glue(X, norm(S[k]))
    assert len(X) == n and width(X) == sum(map(width, S))
    rest = sorted(X); p = (0, 0); Z = set()                                                    # decoding
    for v, s in word:
        p = (p[0] + v[0], p[1] + v[1])
        if s: block, rest = rest[:s], rest[s:]; Z |= {(x + p[0], y + p[1]) for x, y in norm(block)}
    assert Z == P
    # columns with one piece only are next to narrow lines for M = 8r
    cnt = [sum(any(x == i for x, _ in Y) for Y in S) for i in range(width(P))]; nr = set(narrow(P, 8 * r))
    assert sum(cnt) == sum(map(width, S)) and all(i in nr for i in range(width(P) - 1) if cnt[i] == cnt[i + 1] == 1)
    # cut
    ren = set(renewal(P)); nar = narrow(P, M); C = cols(P)
    for x in nar:
        y0 = min(C[x][0], C[x + 1][0]); h = max(C[x][1], C[x + 1][1]) - y0
        L = frozenset(p for p in P if p[0] <= x) | {(x + 1, y0 + i) for i in range(h + 1)}
        R = frozenset({(0, i) for i in range(h + 1)} | {(a - x, b - y0) for a, b in P if a > x})
        assert conn(L) and conn(R) and norm(L) == L and norm(R) == R and len(L) + len(R) == n + 2 * (h + 1) <= n + 2 * M
        assert {i for i in renewal(L) if i < x} == {i for i in ren if i < x} and {i for i in renewal(R) if i >= 1} == {i - x for i in ren if i > x}
        assert {i for i in narrow(R, M) if i >= 1} == {i - x for i in nar if i > x}
        x2 = width(L) - 2; y2 = cols(L)[width(L) - 1][0]; assert (x2, y2) == (x, y0)           # recovery
        assert {p for p in L if p[0] <= x2} | {(a + x2, b + y2) for a, b in R if a >= 1} == P
        assert x + 1 in renewal(glue(L, R)); count[0] += 1

count = [0]; L = {frozenset([(0, 0)])}; num = 0
for n in range(1, 8):
    for P in L:
        for r in (1, 2): test(P, r, 3); num += 1
    L = {norm(P | {(x + d, y + e)}) for P in L for x, y in P for d, e in N4 if (x + d, y + e) not in P}
need(num == 2 * (1 + 2 + 6 + 19 + 63 + 216 + 760), "all animals with at most 7 cells, r = 1, 2")
for _ in range(1500):
    n = random.randint(8, 90); P = {(0, 0)}; bias = random.choice((0, .5, .8))
    while len(P) < n:
        x, y = max(P) if random.random() < bias else random.choice(sorted(P)); d, e = random.choice(N4); P.add((x + d, y + e))
    test(P, random.randint(1, 6), random.randint(1, 8))
need(True, "1500 random animals with up to 90 cells; %d cuts at narrow lines" % count[0])
finish()

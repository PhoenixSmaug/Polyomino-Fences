#!/usr/bin/env python3
"""Tests of the statements about options (Section "Setting and tools", Lemmas "corrections", "rays", "parity", "short rotation") on all options of all
free n-ominoes, and of the Euler formula and the pocket lemma on random cell sets.  These are tests for small n, not proofs.
Usage: options_test.py [n ...]   (default 5 6 7)"""
import random, sys
from collections import defaultdict
from common import A, need, finish

SYM = [lambda x, y: (x, y), lambda x, y: (-y, x), lambda x, y: (-x, -y), lambda x, y: (y, -x), lambda x, y: (-x, y), lambda x, y: (x, -y), lambda x, y: (y, x), lambda x, y: (-y, -x)]
def norm(c):
    p = min(x for x, y in c); q = min(y for x, y in c)
    return tuple(sorted((x - p, y - q) for x, y in c))
nbr = lambda x, y: ((x + 1, y), (x - 1, y), (x, y + 1), (x, y - 1))
def free_pieces(n):
    P = {((0, 0),)}
    for _ in range(n - 1): P = {min(norm([s(*q) for q in c + (z,)]) for s in SYM) for c in P for x, y in c for z in nbr(x, y) if z not in c}
    return sorted(P)
def outer_boundary(c):
    """Directed unit edges (start, end, cell), clockwise around the piece; at a vertex where two cells touch diagonally the walk turns right."""
    C = set(c); E = {}
    for x, y in c:
        for p, q, nb in (((x, y), (x, y + 1), (x - 1, y)), ((x, y + 1), (x + 1, y + 1), (x, y + 1)), ((x + 1, y + 1), (x + 1, y), (x + 1, y)), ((x + 1, y), (x, y), (x, y - 1))):
            if nb not in C: E.setdefault(p, []).append((q, (x, y)))
    s = min(C); cur = (s, (s[0], s[1] + 1), s); B = []; z = cur
    while True:
        B.append(z); o = [(z[1], q, cell) for q, cell in E[z[1]]]
        if len(o) == 2: o = [t for t in o if t[2] == z[2]]
        z = o[0]
        if z == cur: return B
def options(c):
    """(i, j, v, D, B, 8 Delta, unit normals): v in doubled coordinates."""
    B = outer_boundary(c); m = len(B)
    mid = [(p[0] + q[0], p[1] + q[1]) for p, q, _ in B]; d = [(q[0] - p[0], q[1] - p[1]) for p, q, _ in B]
    turn = [d[i][0] * d[(i + 1) % m][1] - d[i][1] * d[(i + 1) % m][0] for i in range(m)]
    R = {}
    for i in range(m):
        D = 2; path = [mid[i]]
        for k in range(1, m):
            j = (i + k) % m; D += turn[(j - 1) % m]; path.append((2 * B[j][0][0], 2 * B[j][0][1])); Q = path + [mid[j]]
            area8 = sum(p[0] * q[1] - p[1] * q[0] for p, q in zip(Q, Q[1:] + Q[:1]))
            w = (B[j][0][0] - B[i][1][0], B[j][0][1] - B[i][1][1])
            R[i, j] = ((mid[j][0] - mid[i][0], mid[j][1] - mid[i][1]), D, (w[0] + w[1]) % 2, area8, (-d[i][1], d[i][0]), (-d[j][1], d[j][0]), mid[i], mid[j])
    return B, R
cls = lambda v: tuple(sorted((abs(v[0]), abs(v[1])), reverse=True))
phi = lambda v, w: max(v[0] * (w[0] + w[1]), (v[0] + v[1]) * w[0])

def euler(U):
    """cells - adjacent pairs + full 2x2 blocks"""
    return len(U) - sum(((x + 1, y) in U) + ((x, y + 1) in U) for x, y in U) + sum((x + 1, y) in U and (x, y + 1) in U and (x + 1, y + 1) in U for x, y in U)
def holes(U):
    """Bounded 8-components of the complement, as a list of sets."""
    x0 = min(x for x, y in U) - 1; x1 = max(x for x, y in U) + 1; y0 = min(y for x, y in U) - 1; y1 = max(y for x, y in U) + 1
    free = {(x, y) for x in range(x0, x1 + 1) for y in range(y0, y1 + 1)} - U; out = []
    while free:
        st = [free.pop()]; comp = set(st)
        while st:
            x, y = st.pop()
            for i in (-1, 0, 1):
                for j in (-1, 0, 1):
                    q = (x + i, y + j)
                    if q in free: free.remove(q); st.append(q); comp.add(q)
        if (x0, y0) not in comp: out.append(comp)
    return out
def components(U):
    U = set(U); k = 0
    while U:
        st = [U.pop()]; k += 1
        while st:
            for q in nbr(*st.pop()):
                if q in U: U.remove(q); st.append(q)
    return k

if __name__ == "__main__":
    random.seed(2)
    for n in (list(map(int, sys.argv[1:])) or [5, 6, 7]):
        P = free_pieces(n); need(len(P) == A[n], "n = %d: %d free pieces" % (n, len(P)))
        bad = defaultdict(int); data = []
        def test(name, ok): bad[name] += not ok
        for c in P:
            B, R = options(c); C = set(c); H = sum(p[0] * q[1] - p[1] * q[0] for p, q, _ in B) / 2; data.append((c, B, R))
            free_ray = {}
            for i, (p, q, (x, y)) in enumerate(B):
                e = (-(q[1] - p[1]), q[0] - p[0]); free_ray[i] = all((x + k * e[0], y + k * e[1]) not in C for k in range(1, n + 1))
            test("at most 2n+2 boundary edges", len(B) <= 2 * n + 2)
            for (i, j), (v, D, par, d8, e1, e2, m1, m2) in R.items():
                p, q = cls(v); s = R[j, i]
                test("a+c <= n", p + q <= 2 * n); test("|D| <= 2n-1", abs(D) <= 2 * n - 1)
                test("range of Delta", -(n * n + 2 * (n + 1)**2) <= d8 <= n * n)
                test("sibling", s[1] == -D and s[2] == par and cls(s[0]) == (p, q) and d8 + s[3] == 8 * H)
                pure = p % 2 == 0; test("D even iff pure", (D % 2 == 0) == pure)
                out1 = -(e1[0] * v[0] + e1[1] * v[1]); out2 = e2[0] * v[0] + e2[1] * v[1]          # > 0: outward
                if pure: test("parity, pure", ((p + q) // 2 + D // 2 - par) % 2 == 0)
                else: test("parity, mixed", ((p + q) // 2 + ((out1 > 0) == (out2 > 0)) - par) % 2 == 0)
                if out1 > 0 and out2 > 0 and free_ray[i] and free_ray[j]: test("rays", D == (0 if pure else e1[1] * e2[0] - e1[0] * e2[1]))
        allc = sorted({cls(o[0]) for _, _, R in data for o in R.values()})
        for t in range({5: 60, 6: 40}.get(n, 8)):                                                       # random multisets L
            L = {w: random.choice((1, 1, 2, 5, 100)) for w in random.sample(allc, random.randint(1, min(12, len(allc))))}
            T = sum(m * w[0] for w, m in L.items()); g = {v: sum(m * phi(v, w) for w, m in L.items()) for v in allc}
            for c, B, R in data:
                top = max(g[cls(o[0])] for o in R.values())
                for v, D, *_ in R.values():
                    if top - g[cls(v)] < T: test("deficit < T/2 implies |D| <= 1", abs(D) <= 1)                 # doubled units: g is 4 times, T twice the true value
        for k, x in sorted(bad.items()): need(x == 0, "n = %d: %s" % (n, k))
    ok = True
    for t in range(3000):
        U = {(random.randrange(7), random.randrange(7)) for _ in range(random.randrange(1, 45))}
        ok &= euler(U) == components(U) - len(holes(U))
    need(ok, "Euler formula on 3000 random cell sets")
    ok = True; cnt = 0; big = 0
    for t in range(12000):                                                                                # pocket lemma for a pair of filled pieces
        n = random.randrange(5, 15); X = []
        for _ in range(2):
            c = {(0, 0)}
            while len(c) < n:
                x, y = random.choice(sorted(c)); q = random.choice(nbr(x, y)); 
                if sum(z in c for z in nbr(*q)) == 1 or random.random() < .1: c.add(q)
            for h in holes(c): c |= h
            X.append(c)
        a_, b_ = X; dx, dy = random.randrange(-6, 7), random.randrange(-6, 7); b_ = {(x + dx, y + dy) for x, y in b_}
        e = sum(q in b_ for z in a_ for q in nbr(*z))
        if a_ & b_ or not e: continue
        U = a_ | b_; h = holes(U); mixed = euler(U) - euler(a_) - euler(b_) + e; cnt += 1
        ok &= len(h) == e - 1 - mixed and mixed >= 0 and sum(map(len, h)) <= n * n; big += bool(h)
    need(ok and big > 30, "pocket formula on %d pairs of touching pieces, %d of them with pockets" % (cnt, big))
    finish()

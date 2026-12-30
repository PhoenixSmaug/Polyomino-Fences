#!/usr/bin/env python3
"""Tests of the combinatorial steps in the growth sections: gluing and unique factorisation, insertion of bars, decomposition along a shortest
path, cutting and gluing with reconstruction. Site animals and lattice trees, dimensions 2 and 3.  Tests, not proofs.
An animal is a pair (cells, edges); cells are tuples whose first coordinate is the column (layer).   Usage: growth_test.py [random trials]"""
import itertools, random, sys
from collections import defaultdict, deque
from common import a, need, finish

add = lambda c, v: tuple(p + q for p, q in zip(c, v))
def dirs(d): return [tuple((s if i == j else 0) for j in range(d)) for i in range(d) for s in (1, -1)]
edge = lambda p, q: (p, q) if p < q else (q, p)
def all_edges(C): return frozenset(edge(c, add(c, v)) for c in C for v in dirs(len(next(iter(C)))) if add(c, v) in C)
def translate(P, v): return frozenset(add(c, v) for c in P[0]), frozenset((add(p, v), add(q, v)) for p, q in P[1])
def norm(P):
    lo = tuple(-min(x) for x in zip(*P[0])); return translate(P, lo)
def connected(P):
    C, E = P; nb = defaultdict(list)
    for p, q in E: nb[p].append(q); nb[q].append(p)
    s = next(iter(C)); seen = {s}; st = [s]
    while st:
        for q in nb[st.pop()]:
            if q not in seen: seen.add(q); st.append(q)
    return len(seen) == len(C)
def layers(P):
    L = defaultdict(list)
    for c in P[0]: L[c[0]].append(c)
    return L
def glue(P, Q, tree):
    LP, LQ = layers(P), layers(Q); t = max(LP[max(LP)]); b = min(LQ[min(LQ)])                 # tuples are compared lexicographically
    e1 = (1,) + (0,) * (len(t) - 1); goal = add(t, e1); v = tuple(g - x for g, x in zip(goal, b)); Q2 = translate(Q, v)
    C = P[0] | Q2[0]; assert len(C) == len(P[0]) + len(Q2[0])
    E = P[1] | Q2[1] | {(t, goal)}
    if not tree: assert E == all_edges(C)                                                          # exactly one edge joins the parts
    return (C, E), v
def renewal_lines(P, tree):
    L = layers(P); R = set()
    cross = defaultdict(list)
    for p, q in P[1]:
        if p[0] != q[0]: cross[min(p[0], q[0])].append((p, q))
    for i in L:
        if i + 1 in L and max(L[i])[1:] == min(L[i + 1])[1:]:
            if len(cross[i]) == 1 and cross[i][0] == (max(L[i]), min(L[i + 1])): R.add(i)
            elif not tree: raise AssertionError
    return R
def part(P, f):
    C = frozenset(c for c in P[0] if f(c)); return C, frozenset(e for e in P[1] if e[0] in C and e[1] in C)
def enumerate_animals(n, d, tree):
    o = (0,) * d; S = [{(frozenset([o]), frozenset())}]
    for _ in range(n - 1):
        T = set()
        for C, E in S[-1]:
            for c in C:
                for v in dirs(d):
                    q = add(c, v)
                    if q in C: continue
                    T.add(norm((C | {q}, E | {edge(c, q)}) if tree else (C | {q}, all_edges(C | {q}))))
        S.append(T)
    return S

def exhaustive(n, d, tree):
    S = enumerate_animals(n, d, tree); irr = defaultdict(int); tot = defaultdict(int); I = []
    for k, T in enumerate(S, 1):
        for P in T:
            w = 1 + max(c[0] for c in P[0]); tot[k, w] += 1; R = renewal_lines(P, tree)
            for i in R:
                l, r = part(P, lambda c: c[0] <= i), part(P, lambda c: c[0] > i)
                assert connected(l) and connected(r) and norm(glue(l, r, tree)[0]) == P
            if not R: irr[k, w] += 1; I.append(P)
    ok = all(v == irr[k, w] + sum(irr[i, u] * tot[k - i, w - u] for i in range(1, k) for u in range(1, w)) for (k, w), v in list(tot.items()))
    need(ok and all(map(connected, itertools.chain(*S))), "%s, d = %d, at most %d cells: unique factorisation, counts by size and width" % ("trees" if tree else "site animals", d, n))
    return S, I

def bars(P, X):
    """Insertion of two bars at every line of X (d = 2)."""
    L = {c: [y for _, y in v] for c, v in layers(P).items()}; out = set(); dx = dy = 0; new = []
    for c in range(len(L)):
        out |= {(c + dx, y + dy) for y in L[c]}
        if c in X:
            lo, hi = min(L[c] + L[c + 1]), max(L[c] + L[c + 1])
            out |= {(c + dx + 1, y + dy) for y in range(lo, hi + 1)}; new += [c + dx, c + dx + 1, c + dx + 2]
            dy += hi - lo; dx += 2; out |= {(c + dx, y + dy) for y in range(lo, hi + 1)}
    return (frozenset(out), all_edges(out)), new

def decompose(P, r, R, r1):
    """Shortest path, backbone pieces (j,0) = Lambda_j, (j,1) = K_j, big branches; big: at least r1 cells or width at least r."""
    C, E = P; nb = defaultdict(list)
    for p, q in sorted(E): nb[p].append(q); nb[q].append(p)
    w = 1 + max(c[0] for c in C); par = {c: None for c in sorted(C) if c[0] == 0}; Q = deque(par)
    while True:
        c = Q.popleft()
        if c[0] == w - 1: break
        for q in nb[c]:
            if q not in par: par[q] = c; Q.append(q)
    g = [c]
    while par[g[-1]] is not None: g.append(par[g[-1]])
    g.reverse(); own = {c: (c, None) for c in g}; Q = deque(g)
    while Q:                                                                                         # a spanning tree that contains the path
        c = Q.popleft()
        for q in nb[c]:
            if q not in own: own[q] = (own[c][0], own[c][1] or q); Q.append(q)
    br = defaultdict(set)
    for q, o in own.items(): br[o].add(q)
    J = (w - 1) // R; first = {}
    for t, c in enumerate(g): first.setdefault(c[0], t)
    label = {}; u = {}
    for j in range(J):
        t0, t1 = first[j * R], first[(j + 1) * R]; u[j] = max(t for t in range(t0, t1) if g[t][0] == j * R)
        for t in range(t0, t1): label[g[t]] = (j, int(t >= u[j]))
    for t in range(first[J * R], len(g)): label[g[t]] = (J, 0)
    back = defaultdict(set); big = defaultdict(list); width = lambda s: 1 + max(c[0] for c in s) - min(c[0] for c in s)
    for (c, b), s in br.items():
        if b is None or (len(s) < r1 and width(s) < r): back[label[c]] |= s
        else: big[label[c]].append(s)
    return g, J, first, u, back, big

def cut_and_glue(P, r, R, r1, tree):
    P = norm(P); w = 1 + max(c[0] for c in P[0])
    if w < 4 * R: return 0
    g, J, first, u, back, big = decompose(P, r, R, r1)
    assert sum(map(len, back.values())) + sum(len(s) for l in big.values() for s in l) == len(P[0])
    waste = [s for l in big.values() for s in l] + [s for (j, t), s in back.items() if t == 0]
    touched = {c[0] for s in waste for c in s}; good = {}
    for j in range(1, J):
        assert len({c[0] for c in back[j, 1]}) >= R
        if big[j, 1]: continue
        for i in range(j * R + r, (j + 1) * R - r - 1):
            if i not in touched and i + 1 not in touched: good[j] = i; break
    X = []
    for j in sorted(good):
        if (not X or (j - X[0]) % 2 == 0) and random.random() < .8: X.append(j)
    if not X: return 0
    Y = [set() for _ in range(len(X) + 1)]
    for key in list(back):
        if key[1] == 1 and key[0] in X: continue
        k = sum((x, 1) < key for x in X); Y[k] |= back[key]
        for s in big[key]: Y[k] |= s
    seq = [Y[0]]
    for k, j in enumerate(X): seq += [back[j, 1], Y[k + 1]]
    seq = [part(P, s.__contains__) for s in seq]
    assert all(s[0] and connected(s) for s in seq) and sum(len(s[0]) for s in seq) == len(P[0])
    for k, j in enumerate(X):                                                                       # position of the pieces
        assert all(c[0] <= good[j] for s in Y[:k + 1] for c in s) and all(c[0] > good[j] for s in Y[k + 1:] for c in s)
    Q = seq[0]; lines = []; shift = [(0,) * len(g[0])]
    for s in seq[1:]: lines.append(max(c[0] for c in Q[0])); Q, v = glue(Q, s, tree); shift.append(v)
    assert connected(Q) and len(Q[0]) == len(P[0])
    RQ, RP = renewal_lines(Q, tree), renewal_lines(P, tree); assert set(lines) <= RQ
    for y in Y:                                                                                     # (i): new renewal lines of Y_s lie next to some K_j
        for c in renewal_lines(part(P, y.__contains__), tree) - RP: assert any(x[0] in (c, c + 1) for j in X for x in back[j, 1])
    # (ii),(iii): cut Q at the gluing lines and join the parts again with the edges of the path
    b = [-1] + lines + [max(c[0] for c in Q[0])]; parts = [part(Q, lambda c, l=l, h=h: l < c[0] <= h) for l, h in zip(b, b[1:])]; joint = []
    for j in X: joint += [(g[u[j] - 1], g[u[j]]), (g[first[(j + 1) * R] - 1], g[first[(j + 1) * R]])]
    pos = (0,) * len(g[0]); C = set(); E = set()
    for k, Z in enumerate(parts):
        if k:
            p, q = joint[k - 1]; p2, q2 = add(p, shift[k - 1]), add(q, shift[k])                    # the marked cells in Q
            pos = tuple(x + s + (qq - pp) - y for x, s, pp, qq, y in zip(p2, pos, p, q, q2))
        Z = translate(Z, pos); C |= Z[0]; E |= Z[1]
        if k: pl = add(p2, last); E.add(edge(pl, add(q2, pos)))
        last = pos
    if not tree: E = all_edges(C)
    assert norm((frozenset(C), frozenset(E))) == P
    return len(X)

def random_animal(d, tree):
    n = random.choice([80, 200, 500]); o = (0,) * d; C = {o}; L = [o]; E = set(); bias = random.choice([1, 3, 8]); back = random.choice([.02, .1, .3]); c = o
    D = dirs(d); D = [D[0]] * bias + D[1:]
    while len(C) < n:
        if random.random() < back: c = random.choice(L[-60:] if random.random() < .7 else L)
        q = add(c, random.choice(D))
        if q not in C: C.add(q); L.append(q); E.add(edge(c, q)); c = q
        elif not tree: c = q
    return frozenset(C), frozenset(E) if tree else all_edges(C)

if __name__ == "__main__":
    random.seed(3)
    S, I = exhaustive(8, 2, False); need([len(T) for T in S] == [a[k] for k in range(1, 9)], "numbers of fixed polyominoes")
    exhaustive(6, 2, True); exhaustive(5, 3, False); exhaustive(5, 3, True)
    seen = defaultdict(int); cnt = 0; ok = True
    for P in I:
        if len(P[0]) > 7: continue
        w = 1 + max(c[0] for c in P[0])
        for k in range(1, w):
            for X in itertools.combinations(range(w - 1), k):
                Q, new = bars(P, X); R = renewal_lines(Q, False); cnt += 1; mid = tuple(new[1::3])
                ok &= connected(Q) and set(mid) <= R <= set(new); seen[norm(Q), mid] += 1
    need(ok and max(seen.values()) == 1, "insertion of bars: %d pairs (P,X), P irreducible with at most 7 cells" % cnt)
    trials = int(sys.argv[1]) if len(sys.argv) > 1 else 500
    for d, tree in ((2, False), (2, True), (3, False), (3, True)):
        c = [cut_and_glue(random_animal(d, tree), *random.choice([(2, 8, 6), (3, 12, 10), (4, 16, 12)]), tree) for _ in range(trials)]
        need(sum(c) > trials // 20, "cut, glue and reconstruct: %s, d = %d: %d animals, %d cuts" % ("trees" if tree else "site animals", d, sum(x > 0 for x in c), sum(c)))
    finish()

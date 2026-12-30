#!/usr/bin/env python3
"""Tests of the upper-bound programs (about one minute).   usage: test.py [seed] [test names]

1 formulas    F(M), sorting, linear bound, loss identity and one-arc bound in exact fractions on random polygons
2 soundness   check.cpp against brute force: a multiset whose best closed polygon reaches T is never excluded, for arbitrary multipliers
3 listing     multisets.cpp against a brute-force enumeration in Python with separate code for pieces and options (n = 5)
4 parameters  the list does not depend on the reference multiset, the interval width, the budget and mu
5 damage      wrong certificates are rejected"""
import random, subprocess, sys
from fractions import Fraction as Q
from math import atan2, gcd

import run
run.build()
R = random.Random(next((int(a) for a in sys.argv[1:] if a.isdigit()), 1))
B = run.BUILD
det = lambda u, v: u[0] * v[1] - u[1] * v[0]
rot = lambda v, k: [(v[0], v[1]), (-v[1], v[0]), (-v[0], -v[1]), (v[1], -v[0])][k % 4]
phi = lambda v, w: max(v[0] * (w[0] + w[1]), (v[0] + v[1]) * w[0])
area2 = lambda V: sum(det(V[i], V[j]) for i in range(len(V)) for j in range(i + 1, len(V)))      # twice the signed area
images = lambda v: sorted({rot(u, k) for u in (v, (v[0], -v[1])) for k in range(4)})


def by_angle(V):
    return sorted(V, key=lambda v: atan2(v[1], v[0]))


# ------------------------------------------------------------------ 1
def test_formulas(count=300):
    classes = [(4, 0), (5, 0), (6, 0), (5, 1), (4, 1), (6, 2), (3, 1), (5, 2), (2, 1), (4, 2), (4, 3), (3, 2), (Q(7, 2), Q(5, 2)), (Q(7, 2), Q(7, 2)), (3, 3)]
    done = 0
    while done < count:
        M = [R.choice(classes) for _ in range(R.randint(4, 9))]
        arcs = [(R.randrange(4), R.choice((1, -1)) if m[1] else 1) for m in M]
        V = [rot((m[0], s * m[1]), k) for m, (k, s) in zip(M, arcs)]
        if sum(v[0] for v in V) or sum(v[1] for v in V):
            continue
        done += 1
        F = Q(sum(phi(v, w) for v in M for w in M), 16)
        A = Q(area2(by_angle(V)), 2)
        W = V[:]
        R.shuffle(W)
        assert Q(area2(W), 2) <= A <= F
        cls = sorted({m for m in M if m[1] < m[0]}, key=lambda m: Q(m[1]) / m[0])
        s = [Q(m[1]) / m[0] for m in cls] + [Q(1)]
        t = [Q(m[0]) / m[1] if m[1] else None for m in cls] + [Q(1)]
        x, y, X, loss, arc = [Q(0)] * 4, [Q(0)] * 4, Q(0), Q(0), [Q(0)] * 4
        for j, c in enumerate(cls):
            for m, (k, e) in zip(M, arcs):
                if m == c:
                    x[k] += m[0]; y[k] += e * m[1]; X += m[0]
            lam = Q(R.randint(-9, 9), 5)
            for k in range(4):
                term = (s[j + 1] - s[j]) * (x[k] - X / 4) ** 2 + ((t[j] - t[j + 1]) * y[k] ** 2 if t[j] else 0)
                loss += term
                arc[k] += term + lam * (x[k] - X / 4)
        for m, (k, e) in zip(M, arcs):
            if m[0] == m[1]:
                y[k] += e * m[1]
        assert 4 * (F - A) == loss + (y[0] - y[1] + y[2] - y[3]) ** 2 / 2             # loss identity
        assert F - A >= min(arc)                                                     # one-arc bound
        L = [R.choice(classes) for _ in range(R.randint(1, 9))]
        G, H = sum(phi(v, w) for v in M for w in L), sum(phi(v, w) for v in L for w in L)
        l, u = G - R.randint(0, 40), G + R.randint(0, 40)
        assert 16 * H * F <= G * G <= (l + u) * G - l * u                            # linear bound
    print(f"1 formulas: {done} random closed polygons, exact: ok")


# ------------------------------------------------------------------ 2
def best_closed(M):
    """largest area (times 8) of a closed polygon with doubled classes M: sort all directions, sum over all choices (dynamic programming)"""
    dirs = sorted({d for m in M for d in images(m)}, key=lambda v: atan2(v[1], v[0]))
    count = {m: M.count(m) for m in M}
    cls = sorted(count)
    state = {((0, 0), tuple(count[c] for c in cls)): 0}
    for d in dirs:
        i = cls.index(tuple(sorted(map(abs, d), reverse=True)))
        new = {}
        for ((x, y), left), a in state.items():
            for k in range(left[i] + 1):
                key = ((x + k * d[0], y + k * d[1]), left[:i] + (left[i] - k,) + left[i + 1:])
                v = a + k * (x * d[1] - y * d[0])
                if v > new.get(key, -1 << 60):
                    new[key] = v
        state = new
    return state.get(((0, 0), (0,) * len(cls)))


def classes_after_cutting(M):
    slopes = {}
    for a, c in M:
        if c < a:
            h = gcd(a, c)
            slopes.setdefault((a // h, c // h), []).append(h)
    return len(slopes)


def test_soundness(count=100):
    classes = [(8, 0), (10, 0), (10, 2), (8, 2), (12, 4), (6, 2), (10, 4), (4, 2), (8, 4), (8, 6), (6, 4), (7, 5), (7, 7), (5, 5), (7, 3), (6, 6)]
    tight = tests = excluded = 0
    sample = R.sample
    while tests < count:
        kinds = sample(classes, R.randint(2, 4))
        M = [R.choice(kinds) for _ in range(R.randint(4, 10))]
        A8 = best_closed(M)
        if A8 is None or all(a == c for a, c in M):
            continue
        tests += 1
        T = R.randint(50, 5000)
        d = 8 * T - A8                                                               # so the best polygon has exactly the value T
        line = f"{d} " + " ".join(f"{a} {c} {M.count((a, c))}" for a, c in sorted(set(M)))
        r = classes_after_cutting(M)
        with open(f"{B}/t2.txt", "w") as f:                                          # arbitrary multipliers of different sizes
            for size in (0, 10, 1000, 10 ** 5, 10 ** 7):
                f.write(f"M {line}\nL {' '.join(str(R.randint(-size, size)) for _ in range(r))}\n")
            f.write("END 5\n")
        out = run.run("./check", "t2.txt", T, ok=(1,)).stdout
        assert ", 0 excluded" in out, (M, T, out)
        with open(f"{B}/t2m.txt", "w") as f:
            f.write(line + "\nDONE 1\n")
        run.run("./find_multipliers", "t2m.txt", T, "t2c.txt", 200)                  # optimised multipliers
        run.run("./check", "t2c.txt", T, ok=(1,))
        run.run("./find_multipliers", "t2m.txt", T + 1, "t2c.txt", 200)
        excluded += run.run("./check", "t2c.txt", T + 1, ok=(0, 1)).returncode == 0
    print(f"2 soundness: {tests} multisets at their exact maximum, 6 multiplier vectors each: never excluded; one cell higher: {excluded} excluded")


# ------------------------------------------------------------------ 3
def python_options(P):
    """(a,c,D,B) -> largest 8 Delta, in doubled coordinates; the boundary is followed as a list of vertices"""
    P = set(P)
    succ = {}
    for x, y in P:
        for (nx, ny), e in {(x + 1, y): ((x + 1, y + 1), (x + 1, y)), (x, y - 1): ((x + 1, y), (x, y)), (x - 1, y): ((x, y), (x, y + 1)), (x, y + 1): ((x, y + 1), (x + 1, y + 1))}.items():
            if (nx, ny) not in P:
                succ.setdefault(e[0], []).append(e[1])
    top = max(x for x, _ in P)
    ytop = max(y for x, y in P if x == top)
    path = [(top + 1, ytop + 1), (top + 1, ytop)]                                    # clockwise, interior on the right
    while True:
        a, b = path[-2:]
        h = (b[0] - a[0], b[1] - a[1])
        step = min(succ[b], key=lambda q: -det((q[0] - b[0], q[1] - b[1]), h))       # the rightmost continuation
        if (b, step) == (path[0], path[1]):
            break
        path.append(step)
    E = list(zip(path, path[1:]))
    res = {(0, 0, 0, 0): 0}
    mid = lambda e: (e[0][0] + e[1][0], e[0][1] + e[1][1])
    for i in range(len(E)):
        for k in range(1, len(E)):
            part = [E[(i + j) % len(E)] for j in range(k + 1)]
            m0, m1 = mid(part[0]), mid(part[-1])
            loop = [m0] + [(2 * p[0], 2 * p[1]) for _, p in part[:-1]] + [m1]
            d = sum(det(p, q) for p, q in zip(loop, loop[1:] + loop[:1]))
            dirs = [(q[0] - p[0], q[1] - p[1]) for p, q in part]
            D = 2 + sum(det(p, q) for p, q in zip(dirs, dirs[1:]))
            s, t = part[0][1], part[-1][0]
            key = tuple(sorted((abs(m1[0] - m0[0]), abs(m1[1] - m0[1])), reverse=True)) + (D, (s[0] + s[1] + t[0] + t[1]) % 2)
            res[key] = max(res.get(key, -10 ** 9), d)
    return res


def python_pieces(n):
    can = lambda P: min(tuple(sorted((x - min(p for p, _ in q), y - min(p for _, p in q)) for x, y in q)) for q in ([rot(c, k) for c in s] for s in (P, [(y, x) for x, y in P]) for k in range(4)))
    S = {((0, 0),)}
    for _ in range(n - 1):
        S = {can(P + ((x + a, y + b),)) for P in S for x, y in P for a, b in ((1, 0), (0, 1), (-1, 0), (0, -1)) if (x + a, y + b) not in P}
    return S


def test_listing():
    n = 5
    pieces = [python_options(P) for P in python_pieces(n)]
    assert len(pieces) == 12
    # Branch and bound over the pieces: F64 = sum phi, every phi of an open pair maximised separately over the options, 8 d shared equally.
    T0, N = 128, len(pieces)
    opt = []
    for o in pieces:
        b = {}
        for k, d in o.items():
            b[k[:2]] = max(b.get(k[:2], -10 ** 9), d)
        opt.append(list(b.items()))
    pair = lambda i, j: max((2 if i != j else 1) * phi(p, q) + Q(8 * (d + e), N if i != j else 2 * N) for p, d in opt[i] for q, e in opt[j] if i != j or p == q)
    rest = [0] * (N + 1)
    for i in range(N - 1, -1, -1):
        rest[i] = rest[i + 1] + pair(i, i) + sum(pair(i, j) for j in range(i + 1, N))
    found = {}

    def go(i, chosen, fixed, D, B, dsum):
        if i == N:
            if D == 4 and B == 0:
                M = tuple(sorted(v for v in chosen if v[0]))
                found[M] = max(found.get(M, -10 ** 9), dsum)
            return
        for (a, c, D1, B1), d in pieces[i].items():
            v = (a, c)
            exact = fixed + phi(v, v) + 2 * sum(phi(v, w) for w in chosen) + 8 * d       # = F64 + 8 d of the chosen pieces
            ch = chosen + [v]
            bound = exact + rest[i + 1]
            for j in range(i + 1, N):                                                    # open piece j against the chosen ones
                bound += max(2 * sum(phi(p, w) for w in ch) + Q(8 * len(ch) * e, N) for p, e in opt[j])
            if bound >= 64 * T0:
                go(i + 1, ch, exact, D + D1, (B + B1) % 2, dsum + d)

    go(0, [], 0, 0, 0, 0)
    value = lambda M, d: sum(phi(v, w) for v in M for w in M) + 8 * d
    best = [max(o, key=lambda k: k[0] ** 2 + k[1] ** 2)[:2] for o in pieces]             # reference: the longest vector of each piece
    with open(f"{B}/ref5.txt", "w") as f:
        f.write("0 " + " ".join(f"{a} {c} {best.count((a, c))}" for a, c in sorted(set(best))) + "\n")
    for T in (T0, T0 + 1, T0 + 2):
        run.run("./multisets", n, T, "ref5.txt", "t3.txt", 30, 60)
        cpp = {}
        for l in open(f"{B}/t3.txt").read().splitlines()[:-1]:
            z = list(map(int, l.split()))
            cpp[tuple(sorted(v for i in range(1, len(z), 3) for v in [(z[i], z[i + 1])] * z[i + 2]))] = z[0]
        assert cpp == {M: d for M, d in found.items() if value(M, d) >= 64 * T}
        print(f"3 listing: n=5, T={T}: {len(cpp)} multisets and corrections, identical to brute force: ok", flush=True)


# ------------------------------------------------------------------ 4
def test_parameters():
    for n, T in ((6, 1597), (8, 279378), (10, 60946897)):
        ref = open(f"{run.HERE}/reference/n{n}.txt").read().split()
        lists = set()
        for trial, (width, budget, mu) in enumerate(((60, 60, 19), (45, 80, 8), (70, 70, 25), (60, 90, 14))):
            if n > 6: width, budget = width * 5, budget * 6
            z = ref[:]
            if trial:                                                                # change a few multiplicities of the reference
                for i in R.sample(range(3, len(z), 3), 2):
                    z[i] = str(max(1, int(z[i]) + R.choice((-1, 1))))
            open(f"{B}/t4.txt", "w").write(" ".join(z) + "\n")
            run.run("./multisets", n, T, "t4.txt", "t4o.txt", width, budget, mu)
            lists.add(open(f"{B}/t4o.txt").read())
        assert len(lists) == 1, n
    print("4 parameters: n = 6, 8, 10, 4 parameter sets each: identical lists: ok")


# ------------------------------------------------------------------ 5
def test_damage():
    n = 7
    T = run.OPTIMUM[n][0] + 1
    cert = open(f"{run.HERE}/certificates/n{n}.txt").read().splitlines()
    def result(lines, target=T):
        open(f"{B}/t5.txt", "w").write("\n".join(lines) + "\n")
        r = subprocess.run(["./check", "t5.txt", str(target)], cwd=B, capture_output=True, text=True)
        return r.returncode
    assert result(cert) == 0
    zero = [("L" + " 0" * (len(l.split()) - 1)) if l[0] == "L" else l for l in cert]
    assert result(zero) == 1                                                         # trivial multipliers are not enough
    assert result(cert, T - 1) == 1                                                  # the optimum itself is not excluded
    assert result(cert[:-1]) == 3 and result(cert[2:]) == 3                          # truncated, multiset removed
    assert result([cert[0], cert[1] + " 5"] + cert[2:]) == 3                         # wrong number of multipliers
    assert subprocess.run(["./check", "missing.txt", str(T)], cwd=B, capture_output=True).returncode == 3
    print("5 damage: wrong, truncated and missing certificates are rejected: ok")


ALL = dict(formulas=test_formulas, soundness=test_soundness, parameters=test_parameters, damage=test_damage, listing=test_listing)
for name in [a for a in sys.argv[1:] if not a.isdigit()] or ALL:
    ALL[name]()
print("ALL TESTS PASSED")

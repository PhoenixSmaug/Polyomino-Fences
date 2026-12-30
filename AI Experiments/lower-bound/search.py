#!/usr/bin/env python3
"""Heuristic search for large n-omino fences, 8 <= n <= 15 (paper, Section 7). It is not part of the proof; every fence is checked by verify.cpp.
usage: search.py n [--runs R] [--seeds K] [--first-seed s] [--out fence.txt]
Without options, the search uses the stored seed for n (SEED), which reaches the optimum. The search depends only on its arguments, not on the clock.

  prepare     fixed point of the weights, then the list of useful options (pieces.cpp)
  anneal      K seeds with R runs each, in parallel (anneal.cpp)
  directions  for the best multisets: exact optimum of the directions (directions.cpp)
  layout      real pieces (layout.cpp), then the independent check (verify.cpp)
Other seeds may end a few cells below the optimum. The program says whether the optimum was reached."""
import argparse, collections, os, random, resource, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
from math import atan2, gcd

HERE = os.path.dirname(os.path.abspath(__file__))
OPTIMUM = {8: 279378, 9: 4010382, 10: 60946897, 11: 935299524, 12: 14634455888, 13: 229946898210, 14: 3637981626331, 15: 57696722580881}
# margins in cells for options with D = 0 and D != 0. They must cover the cost of the parity repair (n = 9, 11, 14, 15).
MARGIN = {8: (60, 100), 9: (80, 110), 10: (60, 60), 11: (1300, 1300), 12: (200, 200), 13: (200, 200), 14: (20000, 200), 15: (90000, 200)}
SEED = {8: (2, 1), 9: (2, 1), 10: (1, 1), 11: (1, 1), 12: (2, 1), 13: (2, 1), 14: (2, 1), 15: (2, 2)}                 # (seed, runs) that reach the optimum
STEPS = 5                                                                             # cells above the annealing value that are tried
RADIUS = {8: 149, 9: 570, 10: 2200, 11: 8650, 12: 34200, 13: 135700, 14: 539700, 15: 2149300}      # rough start value for the weights


def run(cmd, cwd, gigabytes=5):
    limit = lambda: resource.setrlimit(resource.RLIMIT_AS, (gigabytes << 30, gigabytes << 30))
    r = subprocess.run([str(c) for c in cmd], cwd=cwd, capture_output=True, text=True, preexec_fn=limit)
    if r.returncode:
        sys.exit(f"FAILED (exit code {r.returncode}): {' '.join(map(str, cmd))}\n{r.stdout[-2000:]}{r.stderr[-2000:]}")
    return r.stdout


def build(directory):
    os.makedirs(directory, exist_ok=True)
    for p in ("pieces", "anneal", "directions", "layout"):
        run(["g++", "-O3", "-std=c++20", "-pthread", "-w", "-o", p, f"{HERE}/{p}.cpp"], directory)
    run(["g++", "-O2", "-std=c++20", "-w", "-o", "verify", f"{HERE}/verify.cpp"], directory)


# ---------------------------------------------------------------- useful options
def phi(a, c, x, y):
    return max(a * (x + y), (a + c) * x)


def gradient(count, classes):
    """derivative of 64 F at the multiset 'count'"""
    return {(a, c): 2 * sum(m * phi(a, c, x, y) for (x, y), m in count.items()) for a, c in classes}


def read_types(name):
    it = iter(map(int, open(name).read().split()))
    next(it)
    types = []
    for _ in range(next(it)):
        m, k = next(it), next(it)
        types.append((m, [tuple(next(it) for _ in range(6)) for _ in range(k)]))
    return types


def improve(types, weights, classes):
    """best use of the types with D = 0 for the quadratic objective 64 F - 8 p: exchange groups of equal pieces while this helps"""
    types = [(m, [o for o in opts if o[2] == 0 and o[0]]) for m, opts in types]
    use, count, p = [], collections.Counter(), 0
    for m, opts in types:
        j = max(range(len(opts)), key=lambda j: weights[opts[j][:2]] - 8 * opts[j][4])
        use.append([m if i == j else 0 for i in range(len(opts))])
        count[opts[j][:2]] += m
        p += m * opts[j][4]
    w = gradient(count, classes)
    changed, rounds = True, 0
    while changed and rounds < 400:
        changed, rounds = False, rounds + 1
        for (m, opts), x in zip(types, use):
            for i in range(len(opts)):
                for j in range(len(opts)):
                    if i == j or not x[i]:
                        continue
                    u, v = opts[i][:2], opts[j][:2]
                    linear = w[v] - w[u] - 8 * (opts[j][4] - opts[i][4])
                    square = phi(*v, *v) + phi(*u, *u) - 2 * phi(*u, *v)              # moving t pieces gains t linear + t^2 square, square <= 0
                    if linear + square <= 0:
                        continue
                    t = x[i] if square >= 0 else min(x[i], max(1, (linear - square) // (-2 * square)))
                    x[i] -= t; x[j] += t
                    count[u] -= t; count[v] += t
                    p += t * (opts[j][4] - opts[i][4])
                    changed = True
                    for k in classes:
                        w[k] += 2 * t * (phi(*k, *v) - phi(*k, *u))
    value = sum(m * m2 * phi(*u, *v) for u, m in count.items() for v, m2 in count.items()) - 8 * p
    return value, w


def prepare(n, d):
    classes = sorted([(a, c) for a in range(1, 2 * n + 3) for c in range(a + 1)], key=lambda k: k[1] / k[0])
    weights = {k: int(64 * RADIUS[n] * (k[0] ** 2 + k[1] ** 2) ** .5) for k in classes}
    margin, corner = (64 * m for m in MARGIN[n])

    def pieces(m0, m1):
        with open(f"{d}/weights.txt", "w") as f:
            f.writelines(f"{a} {c} {weights[a, c]}\n" for a, c in classes)
        return run(["./pieces", n, "weights.txt", 8, m0, m1, "frame", "p", 4], d).strip()

    last = None
    for it in range(8):
        pieces(margin * (8 if it < 2 else 2), 0)
        value, weights = improve(read_types(f"{d}/p.types"), weights, classes)
        if value == last:
            break
        last = value
    print(f"prepare: {pieces(margin, corner)}; relaxed value without the conditions on D and B: {value / 64:.3f}", flush=True)


# ---------------------------------------------------------------- exact directions for a fixed multiset
def multiset(polygon):
    count, d = collections.Counter(), 0
    for l in open(polygon):
        w = l.split()
        if w[0] == "X":
            count[int(w[2]), int(w[3])] += int(w[6])
            d -= int(w[5]) * int(w[6])
    return tuple(sorted(count.items())), d


def exact_directions(polygon, T, out, d):
    """polygon with the same multiset and value >= T as large as possible; returns False if there is none (or if the parts do not fit together)"""
    M, delta = multiset(polygon)
    with open(out + ".ms", "w") as f:
        f.write(" ".join(map(str, [delta] + [z for (a, c), m in M for z in (a, c, m)])) + f"\nEND 1 {T}\n")
    if os.path.exists(out + ".dirs"):
        os.remove(out + ".dirs")
    run(["./directions", out + ".ms", T, 60000000, out + ".dirs"], d)
    return os.path.exists(out + ".dirs") and recombine(polygon, out + ".dirs", out)


def recombine(polygon, dirs, out):
    """directions.cpp cuts parallel vectors into equal parts; distribute the real vectors such that every direction gets its number of parts"""
    R = random.Random(1)
    use = [l.split() for l in open(polygon) if l[0] == "X"]
    count, corner = collections.Counter(), collections.Counter()
    for w in use:
        (corner if w[4] != "0" else count)[int(w[2]), int(w[3])] += int(w[6])
    if sum(corner.values()) != 4 or any(a != c for a, c in corner):
        return False
    D = [l.split() for l in open(dirs)]
    A8, slots = int(D[0][1]), []
    for i in range(1, len(D), 4):
        a, c = int(D[i][1]), int(D[i][2])
        target = {}
        for w in D[i:i + 4]:
            k, plus, minus = int(w[3]), int(w[4]), int(w[5])
            if c:
                target[k, 1], target[k, -1] = plus, minus
            else:
                target[k, 1] = plus + minus
        parallel = [(z, m) for z, m in count.items() if z[1] * a == c * z[0]]
        total = sum(target.values())
        members = [x for x in parallel if x[1] < 12 and x[0] == (a, c) and x[1] == total] or [x for x in parallel if x[1] >= 12]
        rest, has = dict(target), {b: collections.Counter() for b in target}
        for z, m in sorted(members, reverse=True):
            for _ in range(m):
                b = max(target, key=lambda b: rest[b])
                has[b][z] += 1
                rest[b] -= z[0] // a
        tries = 0
        while any(rest.values()):                                                    # random exchanges between two directions
            tries += 1
            if tries > 2000000:
                return False
            i1, i2 = R.sample(list(target), 2)

            def pick(b):
                v = [z for z in has[b] if has[b][z]]
                return [R.choice(v) for _ in range(R.randint(0, min(2, len(v))))] if v else []

            p, q = pick(i1), pick(i2)
            if any(has[i1][z] < p.count(z) for z in p) or any(has[i2][z] < q.count(z) for z in q):
                continue
            t = (sum(z[0] for z in q) - sum(z[0] for z in p)) // a
            if abs(rest[i1] - t) + abs(rest[i2] + t) <= abs(rest[i1]) + abs(rest[i2]):
                rest[i1] -= t; rest[i2] += t
                for z in p: has[i1][z] -= 1; has[i2][z] += 1
                for z in q: has[i2][z] -= 1; has[i1][z] += 1
        for (k, s), h in has.items():
            slots += [(k, atan2(s * z[1], z[0]), z[0], s * z[1], z, 0, m) for z, m in h.items() if m]
    corners = [z for z, m in corner.items() for _ in range(m)]
    slots += [(k, 10, *corners[k], corners[k], 1, 1) for k in range(4)]
    x = y = cross = 0
    with open(out, "w") as f:
        print("A8", A8, file=f)
        for k, _, a, c, z, D1, m in sorted(slots):
            for _ in range(k):
                a, c = -c, a
            print("S", a, c, k, *z, D1, m, file=f)
            cross += m * (x * c - y * a)
            x += a * m; y += c * m
        for w in use:
            print(*w, file=f)
    return (x, y) == (0, 0) and cross - sum(int(w[5]) * int(w[6]) for w in use) == A8


# ----------------------------------------------------------------
def value8(polygon):
    return int(open(polygon).readline().split()[1])


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("n", type=int, choices=range(8, 16))
    ap.add_argument("--runs", type=int)
    ap.add_argument("--seeds", type=int, default=1)
    ap.add_argument("--first-seed", type=int)
    ap.add_argument("--out")
    ap.add_argument("--build-dir")
    arg = ap.parse_args()
    n, goal = arg.n, OPTIMUM[arg.n]
    arg.first_seed, arg.runs = arg.first_seed or SEED[n][0], arg.runs or SEED[n][1]
    d = arg.build_dir or f"{HERE}/build-{n}"
    build(d)
    prepare(n, d)

    schedule = [(2, .1, 5e7), (1, .2, 2e7)]                                          # start and end temperature, iterations per restart

    def anneal(seed):
        t0, t1, it = schedule[seed % 2]
        run(["./anneal", "p.types", arg.runs, seed, t0, t1, it, f"a{seed}.txt"], d, 2)
        return f"{d}/a{seed}.txt"

    with ThreadPoolExecutor(4) as pool:
        polygons = sorted(pool.map(anneal, range(arg.first_seed, arg.first_seed + arg.seeds)), key=value8, reverse=True)
    print("anneal: polygon values", ", ".join(f"{value8(p) / 8:.3f}" for p in polygons), flush=True)

    best, seen = polygons[0], set()
    for i, p in enumerate(polygons):
        if value8(best) == 8 * goal or multiset(p) in seen:
            continue
        seen.add(multiset(p))
        out = f"{d}/e{i}.txt"
        start = value8(best) // 8
        for T in range(start + STEPS, start, -1):                                    # high targets are excluded quickly; the first success is the optimum
            if exact_directions(p, T, out, d):
                best = out
                break
    print(f"directions: best polygon value {value8(best) / 8:.3f}", flush=True)

    fence = os.path.abspath(arg.out) if arg.out else f"{d}/fence.txt"
    print("layout:", run(["./layout", n, "p.pieces", best, fence], d).strip(), flush=True)
    result = run(["./verify", n, fence], d).strip()
    print(result)
    area = int(result.split("area=")[1].split()[0])
    print(f"OPTIMUM REACHED: {fence}" if area == goal else f"{goal - area} cells below the optimum; try other seeds or more runs")
    sys.exit(0 if area == goal else 1)


if __name__ == "__main__":
    main()

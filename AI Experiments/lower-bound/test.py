#!/usr/bin/env python3
"""Tests of verify.cpp and of the fences built by make_fences.py (less than a minute).    usage: test.py
1 fences n = 8..12: verify.cpp gives the optimal areas
2 n = 8, 9: a separate check in Python (dense grid, flood fill) gives the same areas
3 damaged fences: verify.cpp rejects invalid ones, and agrees with the Python check on 60 random modifications of the n = 8 fence"""
import os, random, subprocess, sys
HERE = os.path.dirname(os.path.abspath(__file__))
B = HERE + "/build"
os.makedirs(B, exist_ok=True)
if not all(os.path.exists(f"{B}/fence-{n}.txt") for n in range(8, 13)):
    subprocess.run([sys.executable, HERE + "/make_fences.py", *map(str, range(8, 13))], check=True)
subprocess.run(["g++", "-O2", "-std=c++20", "-Wall", "-Wextra", "-Werror", "-o", B + "/verify", HERE + "/verify.cpp"], check=True)
OPT = {8: 279378, 9: 4010382, 10: 60946897, 11: 935299524, 12: 14634455888}
NUM = {8: 369, 9: 1285}


def verify(n, f):
    r = subprocess.run([B + "/verify", str(n), f], capture_output=True, text=True)
    assert (r.returncode == 0) == r.stdout.startswith("VALID"), r
    return int(r.stdout.split("area=")[1].split()[0]) if r.returncode == 0 else None


def python_check(n, cells):
    pieces = {}
    for p, x, y in cells: pieces.setdefault(p, []).append((x, y))
    if len(cells) != n * NUM[n] or len({c[1:] for c in cells}) != len(cells) or len(pieces) != NUM[n]: return None
    shapes = set()
    N4 = ((1, 0), (-1, 0), (0, 1), (0, -1))
    def connected(S):
        S = set(S); q = [S.pop()]
        while q:
            x, y = q.pop()
            for a, b in N4:
                if (x + a, y + b) in S: S.remove((x + a, y + b)); q.append((x + a, y + b))
        return not S
    for c in pieces.values():
        if len(c) != n or not connected(c): return None
        v = []
        for t in (c, [(y, x) for x, y in c]):
            for _ in range(4):
                t = [(-y, x) for x, y in t]; a, b = min(x for x, _ in t), min(y for _, y in t)
                v.append(tuple(sorted((x - a, y - b) for x, y in t)))
        shapes.add(min(v))
    if len(shapes) != NUM[n] or not connected([c[1:] for c in cells]): return None
    x0, y0 = min(c[1] for c in cells) - 1, min(c[2] for c in cells) - 1
    W, H = max(c[1] for c in cells) - x0 + 2, max(c[2] for c in cells) - y0 + 2
    g = bytearray(W * H)
    for _, x, y in cells: g[(y - y0) * W + x - x0] = 1
    edge = [1] * (W + 2)
    G = bytearray(edge) + b"".join(b"\1" + bytes(g[r * W:(r + 1) * W]) + b"\1" for r in range(H)) + bytearray(edge)      # frame of blocked cells
    w = W + 2
    nb = (1, -1, w, -w, w + 1, w - 1, -w + 1, -w - 1)
    def fill(s):
        G[s] = 1; q = [s]; k = 0
        while q:
            z = q.pop(); k += 1
            for d in nb:
                if not G[z + d]: G[z + d] = 1; q.append(z + d)
        return k
    fill(w + 1)                                                    # the outside
    best, s = 0, G.find(0)
    while s >= 0: best = max(best, fill(s)); s = G.find(0, s)
    return best


for n, a in OPT.items():
    assert verify(n, f"{B}/fence-{n}.txt") == a, n
print("1 fences built by make_fences.py n = 8..12 are valid and optimal: ok")
fence = {n: [tuple(map(int, l.split())) for l in open(f"{B}/fence-{n}.txt")] for n in (8, 9)}
for n in (8, 9): assert python_check(n, fence[n]) == OPT[n]
print("2 separate Python check for n = 8, 9: same areas: ok")

R, F, t = random.Random(4), fence[8], B + "/damaged.txt"
def area(cells):
    open(t, "w").write("".join("%d %d %d\n" % c for c in cells)); return verify(8, t)
ids = sorted({c[0] for c in F}); p, q = ids[3], ids[200]
far = max(c[1] for c in F) + 100
copy = [(q, c[1] + far, c[2]) for c in F if c[0] == p]
bad = {"piece missing": [c for c in F if c[0] != p], "cell missing": F[1:], "cell twice": F + [F[0]], "cell of another piece": [(q, *F[0][1:]) if c == F[0] else c for c in F],
       "duplicate piece": [c for c in F if c[0] != q] + copy, "detached piece": [(c[0], c[1] + far, c[2]) if c[0] == p else c for c in F], "empty": []}
for name, cells in bad.items(): assert area(cells) is None, name
open(t, "w").write("1 2 x\n"); assert verify(8, t) is None and verify(8, B + "/missing") is None and verify(9, f"{B}/fence-8.txt") is None
kinds = {}
for _ in range(60):
    k, dx, dy = R.choice(ids), R.randint(-2, 2), R.randint(-2, 2)
    G8 = [(c[0], c[1] + dx, c[2] + dy) if c[0] == k else c for c in F]
    a, b = area(G8), python_check(8, G8); assert a == b, (k, dx, dy, a, b)
    kind = "invalid" if a is None else "open ring" if a < 1000 else "closed"; kinds[kind] = kinds.get(kind, 0) + 1
print("3 damaged fences are rejected; 60 random modifications, both checks agree:", kinds, ": ok")
print("ALL TESTS PASSED")

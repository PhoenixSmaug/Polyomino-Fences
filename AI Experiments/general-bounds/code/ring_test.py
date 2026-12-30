#!/usr/bin/env python3
"""Builds complete rings of all free n-ominoes and measures them cell by cell.
  mode L: the construction of Theorem "lower bound" (every piece spans its longer side);
  mode G: every piece uses a best option for the weights g_M of a selection M, as nearly all pieces do in Theorem "small gap".
Checked: no overlap; only consecutive pieces share edges; region = area(K) + sum Delta - pockets; sum D = 4; mode L: the lower bound.
The theorems need larger n (steep pieces for the closing step are scarce), so this is a test of the geometry only.   Usage: ring_test.py n L|G [seed]"""
import random, sys
from collections import defaultdict
from common import A, need, finish
from options_test import free_pieces, options, phi, norm

n = int(sys.argv[1]); mode = sys.argv[2]; random.seed(int(sys.argv[3]) if len(sys.argv) > 3 else 1)
P = free_pieces(n); m = n if n % 2 else n - 1; al, be = (m + 1) // 2, (m - 1) // 2
assert len(P) == A[n]
rot = lambda v, k: ((v[0], v[1]), (-v[1], v[0]), (-v[0], -v[1]), (v[1], -v[0]))[k]

def row_options(c):
    """Options from the leftmost edge of a row to the rightmost edge of a row: (a, c, cells) with start cell (0,0), vector (a,c), a >= c >= 0."""
    r = []
    for f in (c, norm([(y, x) for x, y in c])):
        L, R = {}, {}
        for x, y in f: L[y] = min(L.get(y, x), x); R[y] = max(R.get(y, x), x)
        for y, x in L.items():
            for y2, x2 in R.items():
                p, q = x2 - x + 1, y2 - y
                if p > 0 and p >= abs(q):
                    g = [(u - x, v - y) for u, v in f] if q >= 0 else [(x2 - u, v - y2) for u, v in f]      # mirror image, ends exchanged
                    r.append((p, abs(q), tuple(g)))
    return r
def steep_form(c):
    for f in (c, norm([(-x, y) for x, y in c])):
        C = set(f)
        if (0, 0) in C and (be, be) in C and max(map(max, f)) == be:
            reach = {(0, 0)}
            for s in range(2 * be):
                reach |= {q for x, y in reach for q in ((x + 1, y), (x, y + 1)) if q in C}
            if (be, be) in reach: return f
opt = {c: row_options(c) for c in P}
if mode == "L":
    pick = {c: random.choice([t for t in opt[c] if t[0] == max(s[0] for s in opt[c])]) for c in P}
else:
    M = {(1, 0): 1, (2, 1): 1}
    for _ in range(12):
        g = {}
        def G(v):
            if v not in g: g[v] = sum(k * phi(v, w) for w, k in M.items())
            return g[v]
        pick = {}; new = defaultdict(int)
        for c in P:
            b = max(G(t[:2]) for t in opt[c]); pick[c] = random.choice([t for t in opt[c] if G(t[:2]) == b]); new[pick[c][:2]] += 1
        if new == M: break
        M = dict(new)
steep = [c for c in P if steep_form(c)]; corner = random.sample(steep, 4)
Q1 = next(c for c in P if {(n - 1, 0), (n - 1, 1)} <= {t[:2] for t in opt[c]})
if sum(sum(pick[c][:2]) for c in P if c not in corner) % 2:                                          # parity
    pick[Q1] = next(t for t in opt[Q1] if t[:2] == (n - 1, 1 - pick[Q1][1]))
group = defaultdict(list)
for c in P:
    if c not in corner: group[pick[c][:2]].append(c)
place = defaultdict(list); e = [0, 0]; rest = 0                                                       # (arc, a, signed c)
for (p, q), v in sorted(group.items()):
    random.shuffle(v)
    while len(v) >= 8:
        for k in range(4):
            for s in (1, -1): place[k, p, s * q].append(v.pop())
    for c in v:
        best = min((max(abs(e[0] + u[0]), abs(e[1] + u[1])), random.random(), k, s, u) for k in range(4) for s in (1, -1) for u in [rot((p, s * q), k)])
        place[best[2], p, best[3] * q].append(c); e[0] += best[4][0]; e[1] += best[4][1]; rest += 1
moves = 0
while e != [0, 0]:                                                                                     # exchange coordinates of steep vectors
    d = tuple(-1 if t > 0 else 1 for t in e); done = False
    for k in range(4):
        for s in (1, -1):
            for k2 in range(4):
                for s2 in (1, -1):
                    v, u = rot((al, s * be), k), rot((al, s2 * be), k2)
                    if not done and place[k, al, s * be] and (u[0] - v[0], u[1] - v[1]) == d:
                        place[k2, al, s2 * be].append(place[k, al, s * be].pop()); e = [e[0] + d[0], e[1] + d[1]]; moves += 1; done = True
    assert done, "no steep piece left; try another seed"
def largest_region(U):
    """Largest bounded 8-component of the complement: maximal free runs of the rows, joined with union-find."""
    row = defaultdict(list)
    for x, y in U: row[y].append(x)
    lo, hi = min(x for x, y in U) - 1, max(x for x, y in U) + 1; runs = [(lo, hi, min(row) - 1)]; prev = [0]; up = [0]
    def find(i):
        while up[i] != i: up[i] = up[up[i]]; i = up[i]
        return i
    for y in range(min(row), max(row) + 2):
        xs = [lo - 1] + sorted(row.get(y, [])) + [hi + 1]; cur = []
        for l, r in zip(xs, xs[1:]):
            if r - l > 1: up.append(len(runs)); cur.append(len(runs)); runs.append((l + 1, r - 1, y))
        for k in cur:
            for j in prev:
                if runs[j][0] <= runs[k][1] + 1 and runs[k][0] <= runs[j][1] + 1: up[find(k)] = find(j)
        prev = cur
    size = defaultdict(int)
    for k, (l, r, y) in enumerate(runs): size[find(k)] += r - l + 1
    return max(v for k, v in size.items() if k != find(0))
cell = {}; twice = 0; pos = (0, 0); attach = set(); V = []; D = d8 = 0; idx = 0
def add(form, v2, k):
    """Put a piece (cells with start cell (0,0), left edge of it = in-edge) at the current midpoint; v2 = doubled vector; k = arc."""
    global pos, twice, D, d8, idx
    B, R = options(form)
    i = next(i for i, (p, q, c) in enumerate(B) if c == (0, 0) and p == (0, 0) and q == (0, 1))
    r = next(r for (s, j), r in R.items() if s == i and r[0] == v2 and (r[1] == (1 if v2[0] % 2 else 0)))
    D += r[1]; d8 += r[3]; o = rot((1, 0), k)
    for t in form:
        u = rot(t, k); z = ((pos[0] + o[0] + 2 * u[0]) // 2, (pos[1] + o[1] + 2 * u[1]) // 2)
        twice += z in cell; cell[z] = idx
    attach.add(pos); u = rot(v2, k); V.append(u); pos = (pos[0] + u[0], pos[1] + u[1]); idx += 1
for k in range(4):
    for p, q in sorted({(p, q) for (kk, p, q), v in place.items() if kk == k and v}, key=lambda t: (t[1] / t[0], t[0])):
        for c in place[k, p, q]:
            a_, c_, f = pick[c]; assert (a_, c_) == (p, abs(q))
            if q < 0: f = tuple((x, -y) for x, y in f)
            add(f, (2 * p, 2 * q), k)
    add(steep_form(corner[k]), (m, m), k)
need(pos == (0, 0) and D == 4, "closed, sum D = 4   (%d pieces, %d in the remainder, %d exchanges)" % (idx, rest, moves))
need(twice == 0, "no two pieces overlap")
near = far = 0
for (x, y), i in cell.items():
    for d in ((1, 0), (0, 1)):
        j = cell.get((x + d[0], y + d[1]))
        if j is not None and j != i:
            if (2 * x + 1 + d[0], 2 * y + d[1]) in attach: continue                                    # cell centres are (2x+1, 2y)
            t = (i - j) % idx
            if min(t, idx - t) == 1: near += 1
            else: far += 1
need(far == 0, "only consecutive pieces share edges (%d second contacts of consecutive pieces)" % near)
region = largest_region(cell)
x = y = s = 0
for u in V: s += x * u[1] - y * u[0]; x += u[0]; y += u[1]
model = s + d8                                                                                          # 8 (area + sum Delta)
print("  region %d, model %.3f, difference (pockets) %.3f, n^2 A^2/25 = %.0f" % (region, model / 8, model / 8 - region, n * n * A[n]**2 / 25))
need(model % 8 == 0 and 0 <= model // 8 - region <= near * n * n, "region = area(K) + sum Delta - pockets, pockets at most n^2 per contact")
if mode == "L":
    S = sum(max(max(p) for p in zip(*c)) + 1 for c in P)
    need(region >= (S - 2)**2 / 16 - 2 * n * n * len(P), "region >= (S-2)^2/16 - 2 n^2 A")
finish()

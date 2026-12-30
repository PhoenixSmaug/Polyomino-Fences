#!/usr/bin/env python3
"""Tests Definition 3 and Lemma 4 of the paper literally on the fences n = 5..10 (run make_fences.py first).
The walk around the region follows rule (1); the option of every piece is computed from the outer boundary of this piece alone.
Checked: every piece has one block; its option contains the walk as facing part; the four equations of the lemma; the sorted polygon has at least this area."""
import os, sys
from fractions import Fraction as Q
from math import atan2, pi
HERE = os.path.dirname(os.path.abspath(__file__))
DIR = [(1, 0), (0, 1), (-1, 0), (0, -1)]                                                       # E N W S, +1 = left turn


def ahead(v, d):
    """cells right and left of the ray that starts at vertex v in direction d (cell = lower left corner)"""
    x, y = v
    return {0: ((x, y - 1), (x, y)), 1: ((x, y), (x - 1, y)), 2: ((x - 1, y), (x - 1, y - 1)), 3: ((x - 1, y - 1), (x, y - 1))}[d]


def walk(v, d, outside):
    """boundary walk by rule (1), starting with the edge (v, d); 'outside(c)' is true for the cells of X (left side)"""
    out, start = [], (v, d)
    while True:
        out.append((v, d))
        v = (v[0] + DIR[d][0], v[1] + DIR[d][1])
        q, r = ahead(v, d)
        if outside(q): d = (d - 1) % 4
        elif not outside(r): d = (d + 1) % 4
        if (v, d) == start: return out


def turn(d, e): return {0: 0, 1: 1, 3: -1}[(e - d) % 4]
def area(path): return sum(Q(p[0] * q[1] - p[1] * q[0]) for p, q in zip(path, path[1:] + path[:1])) / 2
def mid(e): return (e[0][0] + Q(DIR[e[1]][0], 2), e[0][1] + Q(DIR[e[1]][1], 2))
def end(e): return (e[0][0] + DIR[e[1]][0], e[0][1] + DIR[e[1]][1])


for n in [int(a) for a in sys.argv[1:]] or range(5, 11):
    name = f"{HERE}/data/fence-{n}.txt" if n < 8 else f"{HERE}/build/fence-{n}.txt"
    piece, cells = {}, {}
    for l in open(name):
        p, x, y = map(int, l.split()); piece[x, y] = p; cells.setdefault(p, set()).add((x, y))
    # start: go from the middle of the box to the right until a fence cell is met
    y = (min(c[1] for c in piece) + max(c[1] for c in piece)) // 2; x = (min(c[0] for c in piece) + max(c[0] for c in piece)) // 2
    assert (x, y) not in piece
    while (x + 1, y) not in piece: x += 1
    W = walk((x + 1, y), 1, lambda c: c not in piece)                                            # the edge between (x,y) and (x+1,y), upwards
    assert sum(turn(e[1], f[1]) for e, f in zip(W, W[1:] + W[:1])) == 4
    R = area([e[0] for e in W])
    edges = set(W)
    # recorded cells and changes of the piece: attachment edges (start vertex, direction away from it)
    rec = []
    for e, f in zip(W, W[1:] + W[:1]):
        w = end(e); p, (q, r) = ahead(e[0], e[1])[0], ahead(w, e[1])
        seq = [p] if turn(e[1], f[1]) == -1 else [p, q] if turn(e[1], f[1]) == 0 else [p, q, r]
        for a, b, d in zip(seq, seq[1:], ((e[1] - 1) % 4, e[1])):
            if piece[a] != piece[b]: rec.append((piece[a], piece[b], (w, d)))
    k = len(rec); assert k >= 3 and len({a for a, _, _ in rec}) == k and all(rec[i][1] == rec[(i + 1) % k][0] for i in range(k))
    sD = sB = 0; sDelta = Q(0); V = []; facing = 0
    for i in range(k):
        P = cells[rec[i][0]]; (w0, d0), eo = rec[i - 1][2], rec[i][2]
        ein = (end((w0, d0)), (d0 + 2) % 4)                                                      # in-edge, directed towards w0
        top = max(P, key=lambda c: (c[1], c[0]))                                                 # top edge of a highest cell: on the outer boundary
        O = walk((top[0], top[1] + 1), 0, lambda c: c not in P)
        a = O.index(ein); O = O[a:] + O[:a]; b = O.index(eo); part = O[:b + 1]
        s, t = end(ein), eo[0]
        sDelta += area([mid(ein), s] + [end(e) for e in part[1:-1]] + [mid(eo)])
        sD += 2 + sum(turn(e[1], f[1]) for e, f in zip(part, part[1:]))
        sB += (t[0] - s[0] + t[1] - s[1]) % 2
        V.append((mid(eo)[0] - mid(ein)[0], mid(eo)[1] - mid(ein)[1])); facing += len(part) - 2
        assert all(e in edges for e in part[1:-1])
    def poly(V):
        x = y = s = Q(0)
        for v in V: s += x * v[1] - y * v[0]; x += v[0]; y += v[1]
        return s / 2
    assert facing == len(W) and sum(v[0] for v in V) == sum(v[1] for v in V) == 0 and sD == 4 and sB % 2 == 0 and poly(V) + sDelta == R
    assert poly(sorted(V, key=lambda v: atan2(v[1], v[0]) % (2 * pi))) >= poly(V)
    print(f"n={n}: {k} pieces around the region, polygon {float(poly(V))} + corrections {float(sDelta)} = {R}: ok", flush=True)

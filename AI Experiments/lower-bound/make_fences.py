#!/usr/bin/env python3
"""Builds and checks the optimal fences for n = 5..15.    usage: make_fences.py [--search] [n ...]
n = 5, 6, 7   the fence is stored in data/ and is only checked
n = 8..15     the pieces are generated again (pieces.cpp), laid out along the stored polygon (layout.cpp) and checked cell by cell (verify.cpp)
--search      the polygon is not read from data/, but found again by the heuristic search with a stored seed (search.py)
data/polygon-n.txt: the vectors in order ("S x y arc a c D count", doubled coordinates) and the use of the piece types ("X type a c D p count").
data/weights-n.txt: the weights that define the piece types.
Output: build/fence-n.txt, one line "piece x y" per cell. n = 15: about 2 minutes, 1.2 GB of disk space, 3 GB of memory."""
import os, sys
import search

HERE = os.path.dirname(os.path.abspath(__file__))
OPTIMUM = {5: 128, 6: 1597, 7: 19733, **search.OPTIMUM}
if "-h" in sys.argv or "--help" in sys.argv:
    sys.exit(__doc__)
numbers = [int(a) for a in sys.argv[1:] if a.isdigit()] or list(OPTIMUM)
B = f"{HERE}/build"
search.build(B)
for n in numbers:
    fence = f"{B}/fence-{n}.txt"
    if n <= 7:
        fence = f"{HERE}/data/fence-{n}.txt"
    elif "--search" in sys.argv:
        os.makedirs(f"{B}/search-{n}", exist_ok=True)
        print(search.run([sys.executable, f"{HERE}/search.py", n, "--out", fence, "--build-dir", f"{B}/search-{n}"], B, 16).strip(), flush=True)
    else:
        margin, corner = (64 * m for m in search.MARGIN[n])
        search.run(["./pieces", n, f"{HERE}/data/weights-{n}.txt", 8, margin, corner, "frame", f"p{n}", 4], B)
        search.run(["./layout", n, f"p{n}.pieces", f"{HERE}/data/polygon-{n}.txt", fence, 1], B)
        for f in ("pieces", "types", "hist"):
            if os.path.exists(f"{B}/p{n}.{f}"):
                os.remove(f"{B}/p{n}.{f}")
    result = search.run(["./verify", n, fence], B).strip()
    if not result.startswith("VALID") or f" area={OPTIMUM[n]} " not in result:
        sys.exit(f"FAILED for n={n}: {result}")
    print(f"{result}   OPTIMAL: {os.path.relpath(fence, HERE)}", flush=True)
print("ALL FENCES CONFIRMED")

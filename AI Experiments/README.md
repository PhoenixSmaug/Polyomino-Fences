# Further Results on Optimal Polyomino Fences
December 23, 2026. Text and programs were written with an AI system (Claude).

| folder | content | role |
|---|---|---|
| `paper/` | *Optimal n-omino fences for 7 <= n <= 22* (`optimal-fences.pdf`, LaTeX source) | the proof |
| `upper-bound/` | programs and certificates for the upper bounds, n = 6..15 | **part of the proof** |
| `lower-bound/` | builds and checks the optimal fences, n = 5..15; heuristic search with fixed seeds | `verify.cpp` is **part of the proof**, the search is not |
| `large-n/` | upper bounds and arrangements for n = 16..22 | **part of the proof**; see the list in `large-n/README.md` |
| `lean/` | formal proof: n = 5..17, and n = 5, 6 without trusting the compiler | independent of the programs above |
| `human/` | proofs by hand for n = 5 (128) and n = 6 (1597): two separate documents and programs that check them | separate from the paper; they use its model lemma |
| `general-bounds/` | *General bounds for n-omino fences* (101 pages), its programs, `VERIFICATION.md`, and in `general-bounds/lean/` formal proofs of most main results | separate from the paper; uses its model lemma |

Requirements: Linux, Python 3.8+ (standard library only), g++ with C++20; for `large-n/` also the Boost headers and a processor with AVX2; for `lean/` and `general-bounds/lean/` elan, Mathlib and make; for `general-bounds/` numpy, mpmath and scipy; for `human/hexomino/` numpy.

## Quick check
    python3 upper-bound/run.py               # no fence is larger, n = 6..15                 1 minute, 5 GB
    python3 lower-bound/make_fences.py       # optimal fences n = 5..15, checked cell by cell   3 minutes, 2 GB of disk
    python3 large-n/run.py 16 17             # both bounds for n = 16, 17                    2 minutes
    python3 large-n/run.py 18 19 20          # both bounds for n = 18..20                    about 30 minutes, 8 GB
    python3 large-n/run.py 21                # both bounds for n = 21                       about 1.5 hours, 8 GB
    python3 large-n/run.py 22                # both bounds for n = 22                       3 to 4 hours, 8 GB
    python3 human/pentomino/verify.py        # numbers in the hand proof for n = 5          10 seconds
    python3 human/hexomino/verify.py         # the same for n = 6                          10 seconds
    general-bounds/code/run_checks.sh        # finite checks of the general bounds          2 to 3 minutes
    general-bounds/lean/build.sh             # general bounds in Lean, after `lake exe cache get`   15 to 20 minutes, 12 GB
    lean/build.sh                            # after `lake exe cache get`, see lean/README.md  1 hour, 12 GB

The large solution files are not included, because these commands write them again (into `build/` folders, up to 1.5 GB for n = 15; they can be deleted at any time). `lower-bound/make_fences.py --search` even finds the polygons again, from stored seeds.

`TESTS.md` lists what was run and with which results.

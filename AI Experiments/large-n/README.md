# n = 16..22
`python3 run.py n ...` does everything (`--upper`: only the upper bound; `--explicit`: for n = 16, 17 also writes the fence and checks it cell by cell).

| file in `src/` | purpose | part of the proof |
|---|---|---|
| `piece.h`, `table.cpp` | generate all free n-ominoes, evaluate their options, drop hopeless ones, collect types | yes, both bounds |
| `profile.h` | valid placements of a piece and their profiles (paper, Appendix A, conditions (a)-(c)) | yes, lower bound |
| `multisets2.cpp` | list of all multisets that could reach the target (paper, Section 4, "Large n") | yes, upper bound |
| `one_arc.h`, `check.cpp` | one-arc bound (paper, Section 5.2) | yes, upper bound |
| `directions.cpp`, `dir_check.py` | exact search over four arcs, two separate programs (paper, Section 5.3) | yes, upper bound for n = 17 and 21 |
| `prof2p.py`, `check_arr.py` | number of pieces per profile; check of the conditions (R1)-(R5) | yes, lower bound |
| `realize.cpp`, `verify2.cpp` | explicit fence for n = 16, 17 and its cell-by-cell check | `verify2.cpp`: lower bound for n = 16, 17 |
| `norm.py`, `relax.py`, `find_multipliers.cpp`, `arrange.py` | weights, reference multisets, multipliers, order of the pieces | no: their output is checked |

`reference/` and `certificates/` need not be trusted: `run.py` compares the certificate with the complete list and evaluates every inequality.

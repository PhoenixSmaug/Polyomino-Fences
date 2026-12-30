# Formal proof in Lean 4
Toolchain: `lean-toolchain` (v4.35.0). Mathlib version: `lake-manifest.json`.

## What is proved
`Fences/Statement.lean` contains only definitions and does not mention the method. **Read this file first.** `Goal n` says that the largest area of an n-omino fence is `optimum n`.

| theorems | files | what has to be trusted |
|---|---|---|
| `goal_5_kernel`, `goal_6_kernel`: 128, 1597 | `G5.lean`, `G6.lean` | Statement.lean and the Lean kernel (axioms propext, Classical.choice, Quot.sound) |
| `goal_5` ... `goal_17`: 128, 1597 and the values of the paper up to 14627764259598025 (n = 17) | `N5.lean` ... `N17.lean` | in addition the Lean compiler (evaluations with `native_decide`) and, with the compiled library of `mklib.sh`, a C compiler |
| `case_21`, `case_17a`, `case_17b`: no polygon with the vectors of this multiset reaches the target. These are the three multisets of the paper that need the search over four arcs (n = 21 and 17) | `FourCases.lean` | as in the second row |
| general theorems: `model` (from fences to vectors), `area2_le_halves` (sorting), `area2_le_Phi`, `Phi_mul_le` (linear bound), `lossBound`, `excl_sound` (one-arc bound), `excl4_sound` (search over four arcs); the programs for the upper bound are correct: `upper_bound`, `upper_bound_big`, `upper_bound_parts`, `Fast.upper_bound_fast`; the programs for the lower bound are correct: `lower_bound`, `lower_bound_arr` (cell by cell), `Lay.lower_bound_lay` (layout criterion) | the other files | as in the first row |

How the theorems for large n are evaluated:

| n | upper bound | lower bound |
|---|---|---|
| 5..12 | one evaluation (`U*.lean`, or inside `N*.lean`) | explicit fence, cell by cell |
| 13 | 8 parts (`P13_*`), core intervals (`C13`) | explicit fence, cell by cell (`L13`) |
| 14, 15, 16 | 6, 8, 12 parts of the fast pass (`F*_*`), core intervals (`C*`) | explicit fence, cell by cell (`L*`); 209 million cells for n = 16 |
| 17 | 60 parts of the fast pass (`F17_*`), 7 core intervals (`H17_*`) | layout criterion: 60 parts of a pass over all pieces (`G17_*`), final check (`K17`). No fence is written cell by cell in Lean |

Differences to the paper: the formal layout criterion has a stricter condition in place of condition (b) of Appendix A, and it is proved with winding numbers. The search over four arcs needs no closing condition.

There is **no** version without the compiler for n >= 7. The scheme used for n = 5, 6 needs too much memory for n = 7 in its present form.
Lean covers neither n >= 18 (apart from `case_21`) nor the general bounds; these are in `../general-bounds/lean`.

## Build
    lake exe cache get      # once: downloads Mathlib into .lake/packages (several GB)
    ./build.sh              # builds everything and prints statements and axioms; about 1 hour on 8 cores (16 threads), up to 12 GB of memory, 1 GB of disk
    ./build.sh 5 6 7 8 9    # only these n; ./build.sh 13, ./build.sh 17, ... likewise

`build.sh` ends with `LEAN BUILD COMPLETE`. Before that, it prints for every n the statement that was checked, with its axioms. There must be exactly `propext, Classical.choice, Quot.sound` and the evaluations by `native_decide`
(`check.sh n` does this for one n; it fails if there is any other axiom). `goal_5_kernel` and `goal_6_kernel` must have only the three standard axioms (`Fences/CheckKernel.lean`).
After an interruption, `build.sh` continues where it stopped. `JJ` is the number of parallel processes (default 7, about 0.7 GB each), `JL` the number of threads of the fence checks for n = 13..16 (default 8).
`b.sh` builds single modules, `c.sh` checks one file. The build does not use `lake build`.

Negative controls (optional, not part of any proof): `./b.sh Fences.Control13`, and 14, 15, 16 likewise: the programs return `false` for damaged fences, for a wrong area and if the target is the optimum itself.
`Control16` contains only two of them and takes about 25 minutes.
For the lower bound of n = 17, outside of the Lean proof: `./cexe.sh gen/LayCtl.lean tmp/layctl && (ulimit -s 1000000; tmp/layctl data/lay17 60 17 14627764259598025)`: the first line must be `true`, all others `false`.

## Files that need not be trusted
- `Data*.lean`, `Acc*.lean` (parameters, multipliers, intermediate results) and the numbers inside `P13_*`, `F*_*`, `H17_*`, `G17_*`, `C*`, `L*`: generated; wrong numbers make an evaluation fail.
- `K5*.lean`, `K6*.lean`: statements with literal intermediate results, all checked by the kernel.
- `data/`: explicit fences (n <= 9) and the arrangement for n = 17 (`lay17/`). The fences for n = 10..16 are not stored because of their size (up to 144 MB); `build.sh` writes them with `../lower-bound/make_fences.py` and `../large-n/run.py --explicit 16`.
- `gen/`: the programs that wrote these files. `stage.sh n` and `stageL.sh n area` write `K*`; `gen.py`, `genbig.py` write `Data*`; `fast.sh`, `mkfast.sh`, `lower.sh`, `lay.sh`, `mkarr.py` and others write the files for n >= 13. Apart from `conv.cpp`, `build.sh` does not use them.

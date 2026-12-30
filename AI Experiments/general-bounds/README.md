# General bounds for n-omino fences

| file | content |
|---|---|
| `general-bounds.pdf`, `general-bounds.tex` | all results with full proofs (101 pages). The introduction lists everything that is proved (Tables 1 to 4), what is conditional, numerical or open (Section 1.3), and which sections each result needs (Section 1.4) |
| `tab-bounds.tex`, `plot.dat`, `tab-mc.tex` | tables and plot data, input of the TeX file (written by `code/bounds_table.py .` and `code/mc_table.py`) |
| `VERIFICATION.md` | what was checked for each statement and by whom, and what was not checked |
| `code/` | the programs that the text refers to |
| `lean/` | formal proofs in Lean 4: Theorem 9.1, Theorem 6.1, Theorem 17.1 with Corollary 17.2, first inequality of Corollary 13.4, the inequalities of Theorem 13.2, Theorems 14.2 and 14.6, Section 21, and the theorems of Sections 22 to 27 (conditional ones as implications); list and differences in `lean/README.md` |

Parts of the text: I setting and tools (Sections 2 to 5), II bounds for all n (6 to 8), III the relaxed optimum (9 to 12), IV the exact formula and the constant 1/4 pi (13 to 16), V random polyominoes (17 to 21), VI towards the circular limit shape (22 to 27), VII numerical observations, open problems, literature (28 to 31), Appendices A and B (two long proofs of Part VI).

**The circular limit shape of optimal fences is not proved.** Part VI contains equivalent forms, reductions to open hypotheses, and theorems on what a proof can and cannot use.

Text, proofs and programs were produced with an AI system. Most main results are also proved in Lean (`lean/`).
Build the PDF with `pdflatex general-bounds` (three times).

## Programs
Needed: `g++` with C++17 and OpenMP, `python3` with `numpy`, `mpmath` and, for `spec.py` and the programs that use it, `scipy`. One command runs all quick checks and ends with a nonzero exit status if anything fails:

    code/run_checks.sh          # about 2 to 3 minutes, one thread, below 1 GB
    code/run_checks.sh full     # adds larger n for several tests, the slot table up to 18 cells (3 min) and the table U(n) up to n = 70 (about 15 min)

**Part of a proof** (the statement depends on it):

| program | checks | time | statement |
|---|---|---|---|
| `upper25.py` | a(1), ..., a(13), the table for 7 <= n <= 11, the main inequality for 12 <= n <= 100, the constants for n >= 101; exact arithmetic | 3 s | Theorem 6.1 |
| `slots.cpp` | enumerates polyominoes, coefficients of b1, b2, b3, bm (`data/slots18.txt`) | 3 min for 18 cells | Theorem 7.3 |
| `pathsums.cpp` | path sums of Lemma 7.1, every operation rounded upward | minutes for n = 70 | Theorem 7.3 |
| `upper_table.py` | U(n) in exact fractions; U(n) <= n^2/25 (9 <= n <= 70), <= n^2/40 (26 <= n <= 70) | 10 s for n <= 30, about 10 min for n <= 70 | Theorem 7.3 (1/40) and Table 5 |
| `large_n.py` | n >= 235; rational certificates, interval arithmetic | 2 s | Theorem 7.3(b) |
| `constants.py` | the conditions (L), (G), all constants of Sections 8 to 12, parities for n = 2^k; `-v` prints the bound of Theorem 12.1 for other n | 10 s | Theorems 8.1, 9.1, 12.1 |
| `strip.cpp`, `strip_check.py` | integer certificate for the eigenvalue with k = 14, u = 23/50 | 7 s | Theorem 16.1 (constant 1.716) and Theorem 16.4 (constant 0.2345) |

No program is part of a proof in Parts V and VI.

**Tests only** (small cases; no proof depends on them):

| program | tests | time |
|---|---|---|
| `slopes.py` | Lemma 10.5 (every slope): exact numbers of clean pieces, 50 <= n < 100, all slopes; simple bounds up to n = 130 | 7 s |
| `options_test.py` | Lemmas 2.3 to 2.7, 9.10(i), on all options for n = 5, 6, 7; Euler formula and formula (4.2) on random sets | 4 s |
| `balance_test.py` | the construction of Lemma 11.1 and the loss identity on the multisets for n = 10..20 (`data/multisets.txt`) and on random ones for n = 50..61 | 27 s |
| `clean_test.py` | the families C(a,c) for small a, c (Lemmas 10.2, 10.3) and Lemma 9.9 on all options, n = 5..8 | 12 s |
| `contact_test.py` | Lemmas 11.5 and 11.6 with all pieces for n = 8 (n = 9 in the full run) | 10 s / 40 s |
| `tie_test.py` | Lemma 11.6 with random weights that have ties | 17 s |
| `residue_test.py` | Lemma 12.2 against the exact gaps for n = 8..20 | 1 s |
| `ring_test.py` | whole rings for n = 9, 10: no overlap, contacts, area | 9 s |
| `growth_test.py` | factorisation, bars, cutting and gluing with reconstruction (Sections 5, 17, 18, 20); site animals and trees, d = 2, 3 | 8 s |
| `cut_test.py` | Section 17: partition, walk and decoding (Lemmas 17.3, 17.4), narrow lines, cutting with bars (Proposition 17.6), on all animals with at most 7 cells and 1500 random ones | 17 s |
| `chain_test.py` | the construction in the proof of Theorem 19.1 | 5 s |
| `holes_test.py` | Lemma 21.2 (one-cell holes and full cells) on all animals with 7 to 10 cells; the construction of Lemma 21.3 on 300 random animals | 3 s |
| `nonreal_test.py` | Appendix B: eigenvalue, W f = z^2 and amplitude for z = 1e-3, 1e-5 on a cylinder of width 7, 40 digits | 5 s |
| `exact.cpp`, `fronts.h`, `psi.py` | Psi_n for n = 8..17 against f(n) (Theorem 13.2, Section 28.2); the data for n <= 12 are recomputed (n <= 14 in the full run) | 10 s |

**Numerical observations** (Sections 28 and 29):

| program | purpose |
|---|---|
| `bounds_table.py`, `fit.py` | S_0 and the data for Table 5 and the plot; the numbers in Section 28.1 |
| `refvec500.py ARCHIVE` | evaluates the published 13 384 863 longest vectors for n = 500 (45 s). The archive (32 MB) is not included: `Second Paper/Larger-Fences/data/refvec-500-13500K-samples.tgz` in the companion repository of the paper *Optimal Polyomino Fences* |
| `mc.cpp`, `mc_table.py DIR [tab-mc.tex]` | Markov chain and Table 6. The chains (6 MB) are not included; the head of `mc_table.py` lists the calls that reproduce them (about one hour on two cores). `run_checks.sh` only makes a short test run for n = 10 |
| `harmonics.cpp`, `fourpoint.cpp`, `tailmoments.cpp` | the first two tables of Section 29.2 (complete enumeration; `data/harmonics20.txt`, `fourpoint20.txt`, `tail17.txt`) |
| `xfer.cpp`, `spec.py`, `levels.py` | transfer matrices on cylinders and their eigenvalues; `levels.py table` prints the entries of Table 7 from `data/levels-ax.txt`, `levels-di.txt` |
| `pairs.cpp`, `series.py`, `boost_table.py` | pairs of cells (`data/pairs21.txt`), Pade approximants, Table 8 |
| `cylinder_test.py`, `ising_test.py` | controls for Table 8: the same function from a transfer matrix; the Ising model |

Data: `b001168.txt`, `b000105.txt` are the OEIS files (published values, not recomputed beyond 18 cells). `multisets.txt` comes from the certificates of the fence paper. `fronts8.txt` to `fronts17.txt` are written by `exact.cpp`.

# Verification record
Text, proofs and programs were produced with an AI system. This file records the checks that were made with the same system.

*Second reading*: "rederived" = the proof was written out again step by step in a separate pass, and the constants were recomputed; "read" = the proof was read completely, step by step, in a separate pass. *Tests* look for counterexamples in small cases and are not proofs.

**Checked by Lean** (`lean/`, axioms propext, Classical.choice, Quot.sound only; the definitions there have to be compared with the text): F_opt - 29 n^2 <= f <= F_opt for n >= 50; f <= n^2A^2/25 for n >= 5; Theorem 17.1 and Corollary 17.2; f <= mu^2A^2/4 pi + n^2A/8; the model lemma, the ring lemma 4.3, Lemma 2.5.
Also checked by Lean: the inequalities of Theorem 13.2; Theorems 14.2, 14.6; Lemma 5.5; Theorem 21.1, Lemmas 21.3, 21.6, Corollary 21.7, Proposition 21.8; Lemma 22.1, Theorem 22.2, Proposition 22.4; Lemma 23.1, Theorems 23.2, 23.3 (as implications); Propositions 24.1 to 24.3, Lemmas 24.5, 24.6; Theorems 25.1, 25.2, 25.4, Corollaries 25.3, 25.6; Lemma 26.1, Theorems 26.2, 26.3; Theorem 27.1. `lean/README.md` lists where the formal statements differ from the text. The definitions and statements of this group are in `lean/Fences/Ls0.lean`.
The Lean proofs of the first group follow Sections 2 to 4, 5.2, 5.4, 6, 9 to 11 and 17. The proof of Lemma 11.1 in Lean is a variant of the one in the text (loss at most 6.75 n^2, see the remark after the proof of Theorem 9.1); the constant 29 is checked by Lean.

**The circular limit shape is not proved**, neither by hand nor in Lean. The statements of Part VI are implications, equivalences, examples, and theorems on two-point functions.

## Parts I to V (fences and random polyominoes)
| statement | second reading | tests, recomputation |
|---|---|---|
| Lemma 2.2 (model lemma) | proved in Lean; quoted from the fence paper | external input of all upper bounds |
| Lemmas 2.3-2.7 (options) | rederived | all options, n = 5..8 |
| Lemmas 3.1-3.9 (sorting, F, linear bound, loss identity) | rederived | loss identity against a direct area computation on about 200 multisets |
| Lemma 4.3 (ring lemma) | proved in Lean | 1600 pairs of touching pieces, whole rings for n = 9, 10 |
| Lemma 5.5 (lower bound for a_n) | rederived; proved in Lean | - |
| Lemmas 6.2-6.5, Theorem 6.1 (1/25) | proved in Lean; the text follows the formal proof and was read | all finite computations by `upper25.py`; the lemmas by brute force for n <= 8 and the margins with a second program |
| Lemmas 7.1, 7.2, Theorem 7.3 (1/40, Table 5) | rederived | path sums against exact numbers for n = 6, 10, 12; slot table recomputed up to 18 cells; certificates recomputed |
| Theorem 8.1 (n >= 16) | rederived | ring for n = 10 |
| Lemmas 9.2-9.8 (structure) | rederived | constants by program, n = 50..2000 plus induction |
| Lemmas 9.9-9.10, 10.2-10.5, 11.1-11.8, Theorem 9.1 (29 n^2) | rederived twice from the statements alone, with weaker constants; the present sharper proofs of Lemma 11.1 and Lemma 11.5 were read step by step. Theorem 9.1 is proved in Lean | families C(a,c) recounted with an independent program, 50 <= n < 100; closing step on real and random multisets; Lemma 11.6 with weights that have ties |
| Lemma 10.5 (every slope), proof by hand for all n >= 50 | derived from the statement alone and then read; the consequences that Theorem 9.1 needs are proved in Lean | exact counts by program for 50 <= n < 100; the bounds for n <= 5000 |
| Theorem 12.1 (7(n-16)/128) | read | parities for n = 2^k, k = 5..13; theta = 1 for n = 50..80, 128; the residue bound is below the exact gap for n = 8..20 |
| Lemma 13.1, Theorem 13.2 (exact formula), Theorem 14.2 (circular limit shape if and only if f ~ mu^2A^2/4 pi; only the equivalence, neither side is proved) | read; the constants in Theorem 13.2 were recomputed; the inequalities of Theorem 13.2 and Theorem 14.2 are proved in Lean | Psi_n against f(n), n = 8..17; the data for n = 8..13 were recomputed with an independent enumeration |
| Corollary 13.4 (1/16 to 1/4 pi) | an equivalent longer proof was rederived; the present short form had no separate second reading, apart from the first inequality, which is proved in Lean | - |
| Propositions 14.4, 14.5, Lemma 15.1, Theorem 15.2 | read | no diagonal vector among 13.4 million samples, n = 500 |
| Theorem 14.6 (first-order condition) | read and rederived; proved in Lean | - |
| Theorem 16.1 (mu >= 1.716 sqrt n) | rederived | eigenvalue certified with integers; overflow excluded by a two-line bound |
| Lemma 16.3, Theorem 16.4 (0.2345) | read | - |
| Section 17 (sub-ballistic) | Theorem 17.1 and Corollary 17.2 proved in Lean, with the argument of the text; the text itself had no separate second reading | combinatorial steps by program (`growth_test.py`, `cut_test.py`) |
| Section 18 (rate) | rederived | cut-and-glue map with reconstruction by program |
| Theorem 19.1, Corollary 22.3 (every direction) | read | construction and decoding on 1800 random chains |
| Theorem 20.1 (other animals) | rederived; the last step, which uses Section 17, was read | factorisation, cut-and-glue for trees and site animals, d = 2, 3 |
| Section 21 (regularity in n) except Lemma 21.3 | rederived and then read again step by step; proved in Lean | exchange identities (Lemma 21.2) on all animals with at most 10 cells (`holes_test.py`) |
| Lemma 21.3 (many holes, many full cells) | read; proved in Lean | construction on 300 random animals |

## Part VI and the appendices (towards the circular limit shape)
The entries describe the proofs in the text. All theorems, propositions and lemmas of this table except Lemma 22.5 and Proposition 22.6 are also proved in Lean, the conditional ones as implications.

| statement | second reading | tests, recomputation |
|---|---|---|
| Lemma 22.1, Theorem 22.2, Proposition 22.4 | read and rederived | - |
| Lemma 22.5, Proposition 22.6 (conditional) | read and rederived | - |
| Lemma 23.1, Theorems 23.2, 23.3 (reductions, conditional) | read and rederived; the final version was read again step by step | cannot be tested by small cases |
| Propositions 24.1, 24.2, 24.3 | read and rederived | - |
| Lemmas 24.5, 24.6 | read and rederived | - |
| Theorem 25.1, Appendix A | read twice | - |
| Theorem 25.2, Corollaries 25.3, 25.6 | read and rederived | - |
| Theorem 25.4 | read and rederived | the bound for the quotient of the two Bessel terms was evaluated numerically |
| Remark 25.5 | read | - |
| Lemma 26.1, Theorems 26.2, 26.3 | read and rederived | - |
| Theorem 27.1, Appendix B | read and rederived completely; the rank of the spectral projection and the passage to small momenta were read again | eigenvalue, eigenvector functional and amplitude with 40 digits (`nonreal_test.py`) |
| Sections 24.3 (discussion), 27.3 and everything marked "heuristic" | not proofs | - |

## Numerical sections
Section 28 and 29.1: gap table and fits recomputed from the certificates; the n = 500 data evaluated twice; Table 6 recomputed from the stored chains.
Section 29.2: the numbers of animals agree with the OEIS values for all n <= 21; the first row of the first table was obtained by two programs for n <= 18; all tables are recomputed for smaller n by `run_checks.sh`. Table 7: floating-point eigenvalues of exact matrices. Table 8: Pade approximants, no error bound; control by a second method at z = 0.2 (agreement 0.5 percent or better).

The second readings were made section by section. The document as a whole, with its unified notation, had no separate second reading.
The asymptotic steps (exponential rates, limits) cannot be tested by small cases. Where Lean is not named above, they rest on the proofs alone.

## External facts
- The model lemma, and the values f(5)..f(20), from the fence paper (computer-assisted proofs).
- 4.0025 < lambda <= 4.5252 (the upper bound is needed only for the constant 1/40); the published a(n) for 19 <= n <= 70 and A(n) for n > 8. The proofs behind them were not checked.
- Madras 1995, Theorem 1.1(iii), needed for Theorem 18.1 only: the original and its proof were read; it gives a(n) <= lambda^(n+2)/sqrt(2n), as used.
- Textbook facts of convex geometry (list at the beginning of Section 13) and of analysis (Bochner-Schwartz, Bernstein-Widder, Vitali, Rouche, Prokhorov; existence of Gevrey functions with compact support). They are standard; the quotations were not compared with references.
- **Not** used in any proof: Madras' pattern theorem (1999) and the preprints of Qiu (arXiv:2611.35889, 2612.26587). They are quoted for comparison. Of the first preprint, Sections 2 to 5 were read and no error was found; of its Section 6 only two lemmas were read. Remark A.3 depends on that section and says so.

## Ranges and weak points
- f <= n^2A^2/40 is proved for 26 <= n <= 70 and n >= 235, **not** for 71..234.
- Theorem 9.1 starts at n = 50. Theorem 13.2 inherits this.
- Theorem 12.1 gives an unbounded difference only for n = 2^k (and the n for which its formula is positive); it gives nothing for n = 65, 129, 257, 513.
- The circular limit shape of optimal fences (equivalently f ~ mu^2A^2/4 pi), equidistribution of the directions, and even a constant larger than 1/16 are **not** proved. At n = 500 the directions are measurably not uniform.
- The hypotheses (H_inf), (H), (U), (G) of Part VI and the continuation hypothesis of Corollary 25.6 for polyominoes are **open**. No numerical test of (H_inf) or (H) themselves was made, only of simpler consequences.
- Theorem 27.1 holds for small z only (no value of z_0 is given).
- The numerical brackets for Psi_n are floating point; Table 6 has statistical errors, and for n = 800, 1600 the samples are too small for the directions.

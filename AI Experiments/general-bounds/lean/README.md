# General bounds in Lean 4
Formal proofs of main results of *General bounds for n-omino fences* (`../general-bounds.pdf`). Toolchain: `lean-toolchain` (v4.35.0). Mathlib version: `lake-manifest.json`.

## What is proved
**The circular limit shape of optimal fences is not proved, neither here nor in the paper.**

### Bounds for f(n) and sub-ballistic growth
These statements are collected, written out, in **`Fences/GeneralAll.lean`**. They have no hypotheses. Notation: `F` is a fence of `n`-ominoes, `R` a region of it; `F.card` = A(n).

| theorem | statement | paper |
|---|---|---|
| `general_gap` | for n >= 50 the relaxed optimum F_opt exists, and F_opt - 29 n^2 <= f(n) <= F_opt | Theorem 9.1 |
| `general_upper`, `general_upper_area` | 25 f(n) <= n^2 A(n)^2 for n >= 5 | Theorem 6.1 |
| `general_subballistic` | for every delta > 0 the proportion of fixed n-ominoes with width or height >= delta n is at most exp(-c n) for large n | Theorem 17.1 |
| `general_small` | for every eps > 0: f(n) <= eps n^2 A(n)^2 for large n | Corollary 17.2 |
| `general_disc` | f(n) <= mu^2 A^2 / 4 pi + n^2 A / 8, if f(n) > 4 n^2 | Corollary 13.4, first inequality |

### The exact formula, random polyominoes, the way towards the circular limit shape
These theorems are collected in **`Fences/LimitShapeAll.lean`**. Their statements (`...Statement`) and all definitions are in **`Fences/Ls0.lean`** (namespace `Fences.LS`), which contains no proofs. Two names there, `WindowStatement` and `GlueStatement`, also exist in namespace `Fences` with another meaning; the list uses the full names.

| theorem | content | paper |
|---|---|---|
| `limit_exact` | A^2 Psi_n - 2 n^2 A <= f(n) <= A^2 Psi_n + n^2 A / 8, n >= 50 | Theorem 13.2, the inequalities |
| `limit_iff`, `limit_local` | f ~ mu^2 A^2 / 4 pi, the circular limit shape, and conditions (iii), (iv), (v) are equivalent | Theorems 14.2, 14.6 |
| `limit_two` | exp(-C (1 + log n)^2) <= a(n) lambda^(-n) <= 1 | Lemmas 5.4(a), 5.5 |
| `limit_window`, `limit_regular`, `limit_phi` | regularity of the law of the filled shape, of mu, Psi_n and f/A^2 in n | Theorem 21.1, Corollary 21.7, Proposition 21.8(a) |
| `limit_phi_cond` | **conditional**: regularity on windows eps n | Proposition 21.8(b) |
| `limit_pattern`, `limit_symm` | many one-cell holes and full cells; symmetric polyominoes are rare | Lemmas 21.3, 21.6 |
| `limit_glue`, `limit_nogo`, `limit_tilt` | models whose limit shape is not circular | Lemma 22.1, Theorem 22.2, Proposition 22.4 |
| `limit_avg` | averages over a short arc | Lemma 23.1 |
| `limit_inf` | **conditional**: (H_inf) implies the circular limit shape and its equivalent forms | Theorem 23.2 |
| `limit_UH` | **conditional**: (U) and (H) imply it; (H) alone gives a lower bound | Theorem 23.3 |
| `limit_K`, `limit_ang`, `limit_vertex` | finitely many correlation functions are not enough; growth of angular functions; the four-point function | Propositions 24.1, 24.2, 24.3 |
| `limit_shrink`, `limit_simon` | the domain D_z of exponential tilts | Lemmas 24.5, 24.6 |
| `limit_rp`, `limit_rigid`, `limit_kappa`, `limit_sharp`, `limit_family` | rotation invariance of two-point functions in the plane | Theorems 25.1, 25.2, Corollary 25.3, Theorem 25.4, Corollary 25.6 |
| `limit_sector_lemma`, `limit_finite`, `limit_sector` | weaker forms of the hypothesis | Lemma 26.1, Theorems 26.2, 26.3 |
| `limit_complex` | nonreal energies for polyominoes at small z | Theorem 27.1 |
| `limit_ff`, `limit_zc`, `limit_prop`, `limit_ref` | controls: the definitions of f(n), lambda, z_c, of the propagator and of the reference polygons are not empty | - |

"Conditional" means that the open hypothesis (`HypInf`, `HypOne`, `HypU`, or the one written in the statement) is an explicit hypothesis of the theorem. `limit_family`, `limit_rigid`, `limit_finite` and `limit_sector` hold for all functions with the stated properties; that the two-point functions of polyominoes have them is open.

**Differences between these statements and the paper**
- `limit_exact`: Psi_n is an infimum; that it is attained, by a unique body, is not proved in Lean. The two inequalities are as in the paper.
- `limit_iff`: for n -> infinity only, not along subsets of n.
- `limit_local`: 0 < delta < 1 (for delta >= 1 the vector 0 would be allowed; the condition is monotone in delta).
- `IsRefPolygon` admits every selection that satisfies the inequality for the area; so the circular limit shape in Lean speaks about at least the polygons of the paper.
- `limit_symm`, `limit_regular`: the consequences for means (last sentences of Lemma 21.6 and Corollary 21.7) are not part of the statements.
- `limit_nogo`: also with an explicit body for which (iii) fails.
- `limit_tilt`: the means are over the fixed n-ominoes with the weight g, in the paper over the free ones.
- `limit_vertex`: the behaviour under rotations is stated as a formula; the growth e^(4Y) follows from it and is not stated separately.
- `limit_complex`: for momentum k != 0 the statement says that there are two simple poles with different, nonreal squares; the expansion of the poles is stated for k = 0.

**Some formal proofs differ from the paper.** Lemma 11.1: the vectors at the four corners are moved to the next corner if necessary, so that their contribution to the last term of the loss identity has the opposite sign to that of the other vectors. This makes that term about n^2/2 instead of 2 n^2, and cruder estimates suffice for the others; the result is a loss of at most 6.75 n^2. Theorem 25.1: moment problem on [-1,1] for an exponentially damped kernel, instead of the theorems of Bochner-Schwartz and Bernstein-Widder. Theorem 27.1: zeros of one scalar function, found by an a priori estimate and the continuity method, instead of a spectral projection. Lemma 23.1: products of functions sin(x)/x instead of a Gevrey function. Theorem 25.4: integrals of Gauss functions instead of Bessel functions.

### Also in the folder
mu(n) = o(n) (`GS.mu_small`), the model lemma (`model`), the ring lemma 4.3 (`ring_statement`).

What has to be trusted: the Lean kernel, the three standard axioms propext, Classical.choice, Quot.sound, and the definitions. There is no `sorry` and no `native_decide`. **To compare with the paper, read only**
1. `Fences/Statement.lean`: polyominoes, fences, regions, areas;
2. `Fences/General.lean`: outer edges, selections, `value64`, `IsFopt64`, `ell` (units: X = 64 F_opt);  the options `optV`, `optD`, `optB`, `optd` are defined in `Fences/Model.lean`, `Phi` in `Fences/Loss.lean`, `mid` and the boundary in `Fences/Walk.lean`;
3. the first part of `Fences/Gs0.lean` (`Fixed`, `a`, `width`, `height`) and `freeCount` in `Fences/Gu0.lean`;
4. `Fences/GeneralAll.lean`;
5. for the second table: `Fences/Ls0.lean` and `Fences/LimitShapeAll.lean`.

The results that do not mention F_opt (`general_upper`, `general_subballistic`, `general_small`) need only items 1, 3 and 4.

## Not proved in Lean
Theorem 7.3 (constant 1/40), Theorem 8.1, Section 12, the second statement of Corollary 13.4, Propositions 14.4, 14.5 and Sections 15, 16, 18, 19, 20, Corollary 22.3, Lemma 22.5, Proposition 22.6, the remarks and the numerical Sections 28, 29. The open hypotheses of Part VI are not proved anywhere.

## Files
| files | content |
|---|---|
| `Statement`, `General`, `Model`, `Walk`, `Sorting`, `Linear`, `Loss`, ... | basis, shared with `../../lean` (the folder here is complete by itself) |
| `Gb*`, `Gr*` | disc bound, existence of F_opt, corrections; ring lemma |
| `Gd*`, `Ge*` | geometry of options; structure of optimal selections (Sections 9.1, 9.2) |
| `Gk*`, `Gc*` | clean pieces (Section 10); balanced polygon (Section 11.1, loss at most 6.75 n^2) |
| `Gl*`, `GapAll`, `GapExist` | layout, pockets, end of the proof (Sections 11.2, 11.3) |
| `Gs*` | Section 17 |
| `Gu*` | Section 6; `Gu3*` count the fixed polyominoes up to 13 cells in the kernel |
| `Ls0`, `LimitShapeAll` | definitions and statements; list of the theorems of the second table |
| `LsA*`, `LsB*`, `LsC*` | Sections 25, 26 without Theorem 25.1; Propositions 24.2, 24.3 |
| `LsD*`, `LsE*`, `LsH4`, `LsH5` | Lemma 5.5, Section 21 |
| `LsF*`, `LsG*`, `LsH1` to `LsH3` | Sections 13, 14 |
| `LsI*`, `LsJ*` | Section 23 |
| `LsK*`, `LsN*` | Lemmas 24.5, 24.6; Proposition 24.1 |
| `LsL*`, `LsM*` | Section 22 |
| `LsP*`, `LsQ*` | Theorem 25.1; Theorem 27.1 |
| `K5*`, `K6*`, `G5`, `G6` | f(5) = 128 and f(6) = 1597, checked by the kernel |

## Build
    lake exe cache get      # once: downloads Mathlib into .lake/packages (several GB)
    ./build.sh              # about 13 minutes with JJ=6 on 8 cores, 2 minutes more for the axiom check; a few files need about 4 GB of memory, 400 MB of disk

`build.sh` ends with `LEAN BUILD COMPLETE`. Before that, `Check.lean` prints the main statements and goes through all theorems of the folder; it fails if one of them uses another axiom. `JJ` is the number of parallel processes (default 4). `b.sh` builds single modules, `c.sh` checks one file (limit 16 GB of address space, not of memory in use). The build does not use `lake build`.

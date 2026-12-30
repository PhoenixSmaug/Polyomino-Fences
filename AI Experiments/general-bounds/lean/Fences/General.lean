import Fences.Model
import Fences.Linear
import Mathlib.Data.Set.Card
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt

/-!
# General bounds: definitions and statements

This file contains only definitions; the `..Statement` definitions are the propositions to be proved. Paper: *General bounds for n-omino fences*.

Units. As in the other files, vectors are doubled: `optV = 2 v`, so `area2` of a list of doubled vectors is 8 times the area.
`optd = 8 Δ`, and `Phi = 64 F(M)`. Hence the value `F(M) + ∑ Δ` of a selection, multiplied by 64, is `Phi + 8 ∑ optd`.
-/

namespace Fences
open Finset

/-! ### Holes and the outer boundary -/

/-- the cells in the holes of `X`, that is, in the finite 8-components of its complement -/
def holes (X : Finset Cell) : Set Cell := {c | ∃ R, IsRegion {X} R ∧ c ∈ R}

/-- a boundary edge of `P` on the outer boundary: the free cell on its left lies in no hole -/
def OuterBd (P : Finset Cell) (a : Dart) : Prop := Bd P a ∧ lc a ∉ holes P

/-- an option as in the paper: two different edges of the outer boundary (`IsOpt` alone also allows the boundary of a hole) -/
def IsOuterOpt (P : Finset Cell) (a : Dart) (k : ℕ) : Prop := IsOpt P a k ∧ OuterBd P a

/-! ### Selections and the relaxed optimum -/

/-- A selection: options `(P, a, k)` of pairwise incongruent `n`-ominoes with rotation sum 4 and even parity sum. The free `n`-ominoes that do not occur use
the null option (`v = 0`, `Δ = D = B = 0`), which contributes nothing. -/
structure IsSelection (n : ℕ) (l : List (Finset Cell × Dart × ℕ)) : Prop where
  options : ∀ x ∈ l, IsPolyomino n x.1 ∧ IsOuterOpt x.1 x.2.1 x.2.2
  distinct : l.Pairwise fun x y => ¬ Congruent x.1 y.1
  rotation : (l.map fun x => optD x.1 x.2.1 x.2.2).sum = 4
  parity : Even (l.map fun x => optB x.1 x.2.1 x.2.2).sum

/-- 64 times the value `F(M) + ∑ Δ` of a selection -/
def value64 (l : List (Finset Cell × Dart × ℕ)) : ℤ :=
  Phi (l.map fun x => optV x.1 x.2.1 x.2.2) + 8 * (l.map fun x => optd x.1 x.2.1 x.2.2).sum

/-- `X = 64 F_opt(n)`: the largest value of a selection -/
def IsFopt64 (n : ℕ) (X : ℤ) : Prop := IsGreatest {x | ∃ l, IsSelection n l ∧ value64 l = x} X

/-! ### The longest vector -/

/-- `ℓ_P`: the largest distance between the midpoints of two edges of the outer boundary -/
noncomputable def ell (P : Finset Cell) : ℝ :=
  sSup {r | ∃ a b, OuterBd P a ∧ OuterBd P b ∧ r = Real.sqrt ((((mid a).1 - (mid b).1 : ℤ) : ℝ) ^ 2 + (((mid a).2 - (mid b).2 : ℤ) : ℝ) ^ 2) / 2}

/-! ### Corrections, the relaxed optimum and the disc bound -/

/-- corrections (Lemma 2.5): `-(n²/8 + (n+1)²/4) ≤ Δ ≤ n²/8` -/
def CorrectionStatement : Prop := ∀ (n : ℕ) (P : Finset Cell) (a : Dart) (k : ℕ), IsPolyomino n P → IsOuterOpt P a k →
  optd P a k ≤ (n : ℤ) ^ 2 ∧ -((n : ℤ) ^ 2 + 2 * ((n : ℤ) + 1) ^ 2) ≤ optd P a k

/-- `f ≤ F_opt` (Corollary 3.7): every region of more than `4n²` cells has at most `F_opt(n)` cells, and `F_opt(n)` exists -/
def FoptStatement : Prop := ∀ (n : ℕ) (F : Finset (Finset Cell)) (R : Finset Cell), IsFence n F → IsRegion F R → 4 * n ^ 2 < R.card →
  ∃ X, IsFopt64 n X ∧ 64 * (R.card : ℤ) ≤ X

/-- `f ≤ μ²A²/4π + n²A/8` (Corollary 13.4, first inequality); a fence contains every free `n`-omino once, so `F.card = A` and `∑ ell = μ A` -/
def DiscStatement : Prop := ∀ (n : ℕ) (F : Finset (Finset Cell)) (R : Finset Cell), IsFence n F → IsRegion F R → 4 * n ^ 2 < R.card →
  (R.card : ℝ) ≤ (∑ P ∈ F, ell P) ^ 2 / (4 * Real.pi) + (n : ℝ) ^ 2 / 8 * F.card

/-- `ell` depends only on the free polyomino, so `∑ ell` over a fence depends only on `n` -/
def EllStatement : Prop := ∀ P Q : Finset Cell, Congruent P Q → ell P = ell Q

/-! ### Rings of pieces -/

/-- `P 0, …, P (N-1)` is a ring of `n`-ominoes: pairwise disjoint pieces, each with an option `(a i, k i)`; the outgoing edge of each piece is the incoming edge of the next one -/
structure IsRing (n N : ℕ) (P : ℕ → Finset Cell) (a : ℕ → Dart) (k : ℕ → ℕ) : Prop where
  four : 4 ≤ N
  piece : ∀ i < N, IsPolyomino n (P i)
  opt : ∀ i < N, IsOuterOpt (P i) (a i) (k i)
  link : ∀ i < N, rev (It (P i) (a i) (k i)) = a ((i + 1) % N)
  disjoint : ∀ i < N, ∀ j < N, i ≠ j → Disjoint (P i) (P j)

/-- the pockets of two pieces: the holes of the union of the two filled pieces, that is, the holes of `P ∪ Q` without the holes of `P` and of `Q` -/
def pocket (P Q : Finset Cell) : Set Cell := holes (P ∪ Q) \ (holes P ∪ holes Q)

/-- 8 times `area(K') + ∑ Δ`, where `K'` is the closed polygon of the reference vectors in the order of the ring -/
def ringArea8 (N : ℕ) (P : ℕ → Finset Cell) (a : ℕ → Dart) (k : ℕ → ℕ) : ℤ :=
  ∑ i ∈ range N, (det (mid (a i)) (mid (a ((i + 1) % N))) + optd (P i) (a i) (k i))

/-- the ring lemma (Lemma 4.3) -/
def RingStatement : Prop := ∀ (n N : ℕ) (P : ℕ → Finset Cell) (a : ℕ → Dart) (k : ℕ → ℕ), IsRing n N P a k → n + 2 < N →
  (∀ Q, IsPolyomino n Q → ∃! i, i < N ∧ Congruent Q (P i)) →
  -- two pieces have a common edge only if they are consecutive
  (∀ i < N, ∀ j < N, i ≠ j → j ≠ (i + 1) % N → i ≠ (j + 1) % N → ∀ c ∈ P i, ∀ d ∈ P j, ¬ Adj4 c d) →
  8 * ((N : ℤ) * (n : ℤ) ^ 2) < ∑ i ∈ range N, det (mid (a i)) (mid (a ((i + 1) % N))) →
  IsFence n ((range N).image P) ∧ ∃ R, IsRegion ((range N).image P) R ∧
    ringArea8 N P a k - 8 * ∑ i ∈ range N, ((pocket (P i) (P ((i + 1) % N))).ncard : ℤ) ≤ 8 * (R.card : ℤ)

/-- the size of the pockets (second part of Lemma 4.3): finite, at most `n²` cells, and none if the two pieces have only one common edge -/
def PocketStatement : Prop := ∀ (n N : ℕ) (P : ℕ → Finset Cell) (a : ℕ → Dart) (k : ℕ → ℕ), IsRing n N P a k → ∀ i < N,
  let Q := P ((i + 1) % N)
  (pocket (P i) Q).Finite ∧ (pocket (P i) Q).ncard ≤ n ^ 2 ∧
    ((∀ d e : Dart, rc d ∈ P i → lc d ∈ Q → rc e ∈ P i → lc e ∈ Q → d = e) → pocket (P i) Q = ∅)

end Fences

import Fences.Gl0

/-!
# From the selection to the layout: definitions and statements (assignment of the pieces, sum of the pockets)

Together with the statements of `Gl0.lean` they imply `GapStatement` (proved in `Gl9.lean`).
-/

namespace Fences
open Finset

/-- a piece with an option -/
abbrev Opt3 := Finset Cell × Dart × ℕ

/-- class and `D` of an option -/
def tagOf (y : Opt3) : Vec × ℤ := (cls (optV y.1 y.2.1 y.2.2), optD y.1 y.2.1 y.2.2)

/-- the input of the balancing lemma -/
def inputM (l : List Opt3) : Multiset (Vec × ℤ) := (l.map tagOf : List (Vec × ℤ))

/-- InputStatement: the hypotheses of the balancing lemma (`BalancedStatement`) hold -/
def InputStatement : Prop := ∀ (n : ℕ) (l : List Opt3) (X : Finset Cell), 50 ≤ n → IsGood n l X → HasClean n l → IsInput n (inputM l)

/-- `z` is the option `y` after a symmetry of the grid and a translation (with exchange of the two edges for a reflection) -/
structure SameOpt (n : ℕ) (y z : Opt3) : Prop where
  cong : Congruent y.1 z.1
  tag : tagOf z = tagOf y
  corr : optd z.1 z.2.1 z.2.2 = optd y.1 y.2.1 y.2.2
  defi : ∀ L d, DefLe L y.1 y.2.1 y.2.2 d → DefLe L z.1 z.2.1 z.2.2 d
  clean : ∀ L, IsCleanOpt n L y.1 y.2.1 y.2.2 → IsCleanOpt n L z.1 z.2.1 z.2.2

/-- the pieces in the list `S` fit to the vectors of the ring -/
def FitsRing (l S : List Opt3) (E : Fin 4 → List Vec) (K : Fin 4 → List (Vec × ℤ)) : Prop :=
  S.Perm l ∧ S.map tagOf = (ringTag E K).map fun t => (cls t.1, t.2.2)

/-- RealizeStatement: every assignment of the pieces to the vectors that respects class and `D` is realised by a layout -/
def RealizeStatement : Prop := ∀ (n : ℕ) (l S : List Opt3) (X : Finset Cell) (E : Fin 4 → List Vec) (K : Fin 4 → List (Vec × ℤ)), 50 ≤ n → IsGood n l X →
  IsBalanced n (inputM l) E K → FitsRing l S E K →
  ∃ P a k q, IsLayout n l.length E K P a k q ∧ ∀ (i : ℕ) (h : i < S.length), SameOpt n S[i] (P i, a i, k i)

/-- a vector of type (E) that is not diagonal -/
def Pure (t : Vec × Fin 4 × ℤ) : Prop := t.2.2 = 0 ∧ cC t.1 < cA t.1

/-- the order claim of Section 11.3: of two consecutive pieces in the same arc one is clean, or they have the same direction and `μ > 36 n²` -/
def Ordered (n : ℕ) (l S : List Opt3) (E : Fin 4 → List Vec) (K : Fin 4 → List (Vec × ℤ)) : Prop :=
  ∀ (i : ℕ) (h : i + 1 < S.length) (h' : i + 1 < (ringTag E K).length), Pure (ringTag E K)[i] → Pure (ringTag E K)[i + 1] →
    (det (ringTag E K)[i].1 (ringTag E K)[i + 1].1 = 0 ∧ 72 * (n : ℤ) ^ 2 < mu2 (vecs l) (ringTag E K)[i].1) ∨
    IsCleanOpt n (vecs l) S[i].1 S[i].2.1 S[i].2.2 ∨ IsCleanOpt n (vecs l) S[i + 1].1 S[i + 1].2.1 S[i + 1].2.2

/-- OrderStatement: after a change of the order of parallel vectors there is an assignment with the order claim -/
def OrderStatement : Prop := ∀ (n : ℕ) (l : List Opt3) (X : Finset Cell) (E : Fin 4 → List Vec) (K : Fin 4 → List (Vec × ℤ)), 50 ≤ n → IsGood n l X → HasClean n l →
  IsBalanced n (inputM l) E K → ∃ E' S, IsBalanced n (inputM l) E' K ∧ FitsRing l S E' K ∧ Ordered n l S E' K

/-- PocketSumStatement (Lemma 11.8): the sum of the pockets -/
def PocketSumStatement : Prop := ∀ (n : ℕ) (l S : List Opt3) (X : Finset Cell) (E : Fin 4 → List Vec) (K : Fin 4 → List (Vec × ℤ)) (P : ℕ → Finset Cell) (a : ℕ → Dart)
    (k : ℕ → ℕ) (q : ℕ → Fin 4), 50 ≤ n → IsGood n l X → HasClean n l → IsBalanced n (inputM l) E K → FitsRing l S E K → Ordered n l S E K →
  IsLayout n l.length E K P a k q → (∀ (i : ℕ) (h : i < S.length), SameOpt n S[i] (P i, a i, k i)) →
  (∀ i < l.length, ∀ j < l.length, i ≠ j → Disjoint (P i) (P j)) →
  ∑ i ∈ range l.length, ((pocket (P i) (P ((i + 1) % l.length))).ncard : ℤ) ≤ 22 * (n : ℤ) ^ 2 + 6 * n

end Fences

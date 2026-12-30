import Fences.General
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Random polyominoes are sub-ballistic: definitions and statements

This file contains only definitions; the `..Statement` definitions are the propositions to be proved.
Paper: *General bounds for n-omino fences*, Section "Random polyominoes are sub-ballistic", Theorem 17.1 and its corollary.
-/

namespace Fences.GS
open Finset

/-! ### Fixed polyominoes -/

/-- The fixed `n`-ominoes (polyominoes up to translation), each represented by its translate in the corner of the quadrant `x ≥ 0`, `y ≥ 0`. -/
def Fixed (n : ℕ) : Set (Finset Cell) :=
  {P | IsPolyomino n P ∧ (∀ p ∈ P, 0 ≤ p.1 ∧ 0 ≤ p.2) ∧ (∃ p ∈ P, p.1 = 0) ∧ ∃ p ∈ P, p.2 = 0}

/-- `a(n)`: the number of fixed `n`-ominoes (`ncard` is 0 for infinite sets; see `FixedStatement`) -/
noncomputable def a (n : ℕ) : ℕ := (Fixed n).ncard

/-- the number of nonempty columns -/
def width (P : Finset Cell) : ℕ := (P.image Prod.fst).card
/-- the number of nonempty rows -/
def height (P : Finset Cell) : ℕ := (P.image Prod.snd).card

/-- the definition of `a(n)` is sound: `Fixed n` is finite, and every `n`-omino has exactly one translate in it -/
def FixedStatement : Prop := ∀ n, (Fixed n).Finite ∧ ∀ P, IsPolyomino n P → ∃! Q, Q ∈ Fixed n ∧ ∃ t : Cell, Q = P.image (· + t)

/-! ### Main theorem -/

/-- **Theorem 17.1**: for every `δ > 0` the proportion of the fixed `n`-ominoes with width or height at least `δ n` decays exponentially. -/
def SubballisticStatement : Prop := ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
  ({P ∈ Fixed n | δ * n ≤ width P ∨ δ * n ≤ height P}.ncard : ℝ) ≤ Real.exp (-c * n) * a n

/-! ### Consequences for fences -/

/-- `S` contains exactly one representative of every free `n`-omino; so `S.card = A(n)` and `∑ P ∈ S, ell P = μ(n) A(n)` (by `EllStatement`) -/
def IsFreeSystem (n : ℕ) (S : Finset (Finset Cell)) : Prop :=
  (∀ P ∈ S, IsPolyomino n P) ∧ ∀ P, IsPolyomino n P → ∃! Q, Q ∈ S ∧ Congruent P Q

/-- such an `S` exists for every `n` (so `MuStatement` is not empty) -/
def FreeSystemStatement : Prop := ∀ n, ∃ S, IsFreeSystem n S

/-- `μ(n) = o(n)`: the mean of the longest vector `ell` over the free `n`-ominoes -/
def MuStatement : Prop := ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ S, IsFreeSystem n S →
  ∑ P ∈ S, ell P ≤ ε * n * S.card

/-- **Corollary**: `f(n) = o(n² A(n)²)` for actual fences; `F.card = A(n)`, since a fence contains every free `n`-omino once. -/
def FenceStatement : Prop := ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (F : Finset (Finset Cell)) (R : Finset Cell),
  IsFence n F → IsRegion F R → (R.card : ℝ) ≤ ε * (n : ℝ) ^ 2 * (F.card : ℝ) ^ 2

/-! ### Intermediate statements

The proof follows the paper (gluing, renewal structure, critical speed, narrow lines, insertion of bars, law of large numbers) with a shorter argument for
the narrow lines: `P` is cut into connected pieces of `≤ 4r` cells, which costs only `e^{o(1) n}`. Gluing all pieces in a row gives an animal with the same number of
cells and width `∑ w(piece)`. For a thin animal this sum is therefore `< 9/8 w` up to exponentially rare exceptions, so most columns meet only one piece. -/

/-- lexicographic order of the cells: first the column, then the height -/
def Lx (p q : Cell) : Prop := p.1 < q.1 ∨ p.1 = q.1 ∧ p.2 ≤ q.2

/-- An animal in normal form: connected, and the bottom cell of its first column is the origin. -/
def IsAn (P : Finset Cell) : Prop := Connected Adj4 P ∧ (0, 0) ∈ P ∧ ∀ p ∈ P, Lx (0, 0) p

/-- the number of animals with `n` cells and width at least `u` (all animals for `u = 0`) -/
noncomputable def cnt (n : ℕ) (u : ℝ) : ℕ := {P | IsAn P ∧ P.card = n ∧ u ≤ width P}.ncard

/-- `R = P * Q`: the bottom cell of the first column of `Q` is put to the right of the top cell `t` of the last column of `P` -/
def IsGlue (P Q R : Finset Cell) : Prop := ∃ t ∈ P, (∀ p ∈ P, Lx p t) ∧ R = P ∪ Q.image (· + (t + (1, 0)))

/-- an animal that is not a product (equivalent: without renewal line) -/
def Irr (P : Finset Cell) : Prop := IsAn P ∧ ¬ ∃ Q R, IsAn Q ∧ IsAn R ∧ IsGlue Q R P

/-- E1: gluing is supermultiplicative, also with widths; exponential growth -/
def GrowthStatement : Prop := (∀ m n u v, cnt m u * cnt n v ≤ cnt (m + n) (u + v)) ∧ (∀ n, 1 ≤ n → 1 ≤ cnt n n) ∧ (∀ n, cnt n 0 ≤ 25 ^ n) ∧ ∀ n, a n = cnt n 0

/-- E2: every connected set is a disjoint union of at most `n/r + 1` connected pieces of at most `4r` cells -/
def PartitionStatement : Prop := ∀ (r : ℕ) (P : Finset Cell), 1 ≤ r → Connected Adj4 P → ∃ S : Finset (Finset Cell),
  (∀ A ∈ S, Connected Adj4 A ∧ A.card ≤ 4 * r) ∧ (∀ A ∈ S, ∀ B ∈ S, A ≠ B → Disjoint A B) ∧ S.biUnion id = P ∧ S.card * r ≤ P.card + r

/-- E3: cutting into pieces costs `e^{ε n}` for large `r`: the animals that have a partition as in E2 with total width `≥ u` are at most `K e^{ε n}` times as many
as the animals of width `≥ u` -/
def CutStatement : Prop := ∀ ε : ℝ, 0 < ε → ∃ r : ℕ, 1 ≤ r ∧ ∃ K : ℝ, ∀ (n : ℕ) (u : ℝ), ({P | IsAn P ∧ P.card = n ∧ ∃ S : Finset (Finset Cell),
  (∀ A ∈ S, Connected Adj4 A ∧ A.card ≤ 4 * r) ∧ (∀ A ∈ S, ∀ B ∈ S, A ≠ B → Disjoint A B) ∧ S.biUnion id = P ∧ S.card * r ≤ P.card + r ∧
    u ≤ ∑ A ∈ S, (width A : ℝ)}.ncard : ℝ) ≤ K * Real.exp (ε * n) * cnt n u

/-- `z = 1/λ`, given by its two properties: `a(n) zⁿ ≤ 1` for all `n`, and `a(n) zⁿ` does not decay exponentially -/
def IsCrit (z : ℝ) : Prop := 0 < z ∧ z < 1 ∧ (∀ n, cnt n 0 * z ^ n ≤ 1) ∧ ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n ≥ n₀, Real.exp (-ε * n) ≤ cnt n 0 * z ^ n

/-- E4: Fekete's lemma -/
def CritStatement : Prop := ∃ z, IsCrit z

/-- speed `δ` has an exponential cost -/
def Costly (z δ : ℝ) : Prop := ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, ∀ n : ℕ, cnt n (δ * n) * z ^ n ≤ K * Real.exp (-c * n)

/-- the generating weight of a class of animals -/
noncomputable def wt (z : ℝ) (X : Finset Cell → Prop) (f : Finset Cell → ℝ) : ENNReal :=
  ∑' P : {P // X P}, ENNReal.ofReal (z ^ P.1.card * f P.1)

/-- E5: the critical weight of the irreducible animals is at most 1 (Lemma 5.4(c)) -/
def IrrStatement : Prop := ∀ z, IsCrit z → wt z Irr (fun _ => 1) ≤ 1

/-- E6: thin irreducible animals are exponentially rare (Propositions 17.5, 17.6) if speeds slightly above `1/B` are costly -/
def ThinStatement : Prop := ∀ z B δ : ℝ, IsCrit z → 1 ≤ B → Costly z δ → δ * B < 9 / 8 → ∃ c : ℝ, 0 < c ∧
  wt z (fun P => Irr P ∧ P.card ≤ B * width P) (fun P => Real.exp (c * width P)) < ⊤

/-- E7: at the critical speed the irreducible animals form a probability distribution with finite mean size (Proposition 17.7) -/
def MeanStatement : Prop := ∀ z, IsCrit z → (∃ δ, 0 < δ ∧ ¬ Costly z δ) → wt z Irr (fun _ => 1) = 1 ∧ wt z Irr (fun P => P.card) < ⊤

/-- E8: the contradiction (law of large numbers, reflection, transposition) -/
def EndStatement : Prop := ∀ z, IsCrit z → wt z Irr (fun _ => 1) = 1 → wt z Irr (fun P => P.card) < ⊤ → False

end Fences.GS

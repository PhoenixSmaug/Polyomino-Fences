import Mathlib.Order.Bounds.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Data.Int.Order.Basic
import Mathlib.Logic.Relation
import Mathlib.Data.Finset.Union

/-!
# The statement: largest areas of n-omino fences

This file contains only definitions. It does not mention anything of the proof method.
Paper, Section 1: "A fence uses every free n-omino exactly once, without overlap, such that the union of the
pieces is 4-connected. Its area is the number of cells of the largest 8-connected region of enclosed free cells."
-/

namespace Fences

/-- A cell of the square grid, given by the coordinates of its lower left corner. -/
abbrev Cell := ℤ × ℤ

/-- Two cells share an edge. -/
def Adj4 (p q : Cell) : Prop := |p.1 - q.1| + |p.2 - q.2| = 1

/-- Two different cells share an edge or a corner. -/
def Adj8 (p q : Cell) : Prop := p ≠ q ∧ |p.1 - q.1| ≤ 1 ∧ |p.2 - q.2| ≤ 1

/-- `S` is nonempty, and any two cells of `S` are joined by a chain of cells of `S` in which consecutive
cells are related by `adj`. -/
def Connected (adj : Cell → Cell → Prop) (S : Finset Cell) : Prop :=
  S.Nonempty ∧ ∀ p ∈ S, ∀ q ∈ S, Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ adj a b) p q

/-- An `n`-omino at a fixed place of the grid: `n` cells, connected through edges. -/
def IsPolyomino (n : ℕ) (P : Finset Cell) : Prop := P.card = n ∧ Connected Adj4 P

/-- The eight symmetries of the grid that fix the origin: optional swap of the coordinates, then optional
sign changes. -/
def sym (swap negX negY : Bool) (p : Cell) : Cell :=
  let q : Cell := if swap then (p.2, p.1) else p
  (if negX then -q.1 else q.1, if negY then -q.2 else q.2)

/-- `Q` arises from `P` by a rotation or reflection of the grid, followed by a translation.
The classes of this relation are the free polyominoes. -/
def Congruent (P Q : Finset Cell) : Prop :=
  ∃ (swap negX negY : Bool) (t : Cell), Q = P.image (fun p => sym swap negX negY p + t)

/-- The set of all cells covered by a set of pieces. -/
def cover (F : Finset (Finset Cell)) : Finset Cell := F.biUnion id

/-- A fence of `n`-ominoes: every free `n`-omino is used exactly once, the pieces do not overlap, and their
union is connected through edges. -/
structure IsFence (n : ℕ) (F : Finset (Finset Cell)) : Prop where
  pieces : ∀ P ∈ F, IsPolyomino n P
  each_once : ∀ P, IsPolyomino n P → ∃! Q, Q ∈ F ∧ Congruent P Q
  disjoint : ∀ P ∈ F, ∀ Q ∈ F, P ≠ Q → Disjoint P Q
  connected : Connected Adj4 (cover F)

/-- An enclosed region of `F`: a connected component, with respect to `Adj8`, of the set of free cells, which is
finite. (All components except the outside are finite; `R` is finite by its type.) -/
structure IsRegion (F : Finset (Finset Cell)) (R : Finset Cell) : Prop where
  free : ∀ p ∈ R, p ∉ cover F
  connected : Connected Adj8 R
  maximal : ∀ p ∈ R, ∀ q, Adj8 p q → q ∉ cover F → q ∈ R

/-- `A` is the area of the fence `F`: the number of cells of its largest region. -/
def IsArea (F : Finset (Finset Cell)) (A : ℕ) : Prop :=
  IsGreatest {k | ∃ R, IsRegion F R ∧ R.card = k} A

/-- `A` is the largest area of an `n`-omino fence. -/
def IsOptimalFenceArea (n A : ℕ) : Prop :=
  IsGreatest {a | ∃ F, IsFence n F ∧ IsArea F a} A

/-- The claimed optimal areas. -/
def optimum : ℕ → ℕ
  | 5 => 128
  | 6 => 1597
  | 7 => 19733
  | 8 => 279378
  | 9 => 4010382
  | 10 => 60946897
  | 11 => 935299524
  | 12 => 14634455888
  | 13 => 229946898210
  | 14 => 3637981626331
  | 15 => 57696722580881
  | 16 => 917858093797379
  | 17 => 14627764259598025
  | _ => 0

/-- **The goal**, for each `n` from 5 to 17. -/
def Goal (n : ℕ) : Prop := IsOptimalFenceArea n (optimum n)

/-- The goal splits into an upper and a lower bound. -/
theorem goal_of_bounds {n A : ℕ} (upper : ∀ F, IsFence n F → ∀ R, IsRegion F R → R.card ≤ A)
    (lower : ∃ F, IsFence n F ∧ ∃ R, IsRegion F R ∧ R.card = A) : IsOptimalFenceArea n A := by
  obtain ⟨F, hF, R, hR, hA⟩ := lower
  refine ⟨⟨F, hF, ⟨R, hR, hA⟩, ?_⟩, ?_⟩
  · rintro k ⟨R', hR', rfl⟩; exact upper F hF R' hR'
  · rintro a ⟨F', hF', ⟨R', hR', rfl⟩, _⟩; exact upper F' hF' R' hR'

end Fences

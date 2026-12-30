import Fences.General

/-!
# Geometry of options (Sections 2, 9.2 to 11.3): definitions and statements

`mid`, `optV` are doubled, `optd = 8 Δ`. The outward normal of a dart `d` of `P` (piece on the right) is `nrm d`, the direction to its left.
Every statement was also tested on all placed n-ominoes, n ≤ 7.
-/

namespace Fences

/-- outward unit normal of a boundary dart -/
def nrm (d : Dart) : Cell := dir (d.2 + 1)

/-- the `i`-th cell on the open ray from the edge `d` in the direction of the outward normal, `i = 0, 1, …` -/
def rayC (d : Dart) (i : ℕ) : Cell := lc d + ((i : ℤ) * (nrm d).1, (i : ℤ) * (nrm d).2)

/-- the open ray from `d` in the direction of the outward normal does not meet `P` -/
def RayFree (P : Finset Cell) (d : Dart) : Prop := ∀ i, rayC d i ∉ P

/-- siblings (Lemma 2.4) -/
def SiblingStatement : Prop := ∀ (P : Finset Cell) (a : Dart) (k : ℕ), Connected Adj4 P → IsOuterOpt P a k →
  ∃ k', IsOuterOpt P (It P a k) k' ∧ It P (It P a k) k' = a ∧ optV P (It P a k) k' = - optV P a k ∧ optD P (It P a k) k' = - optD P a k ∧
    Even (optB P (It P a k) k' - optB P a k) ∧ optd P a k + optd P (It P a k) k' = -8 * ((P.card : ℤ) + (holes P).ncard)

/-- rays (Lemma 2.6), opposite normals; the two rays are then disjoint automatically -/
def RaysOppositeStatement : Prop := ∀ (P : Finset Cell) (a : Dart) (k : ℕ), Connected Adj4 P → IsOpt P a k → RayFree P a → RayFree P (It P a k) →
  (It P a k).2 = a.2 + 2 → optD P a k = 0

/-- rays (Lemma 2.6), the second normal is the first one turned clockwise (`+ 3`) or counterclockwise (`+ 1`) -/
def RaysCornerStatement : Prop := ∀ (P : Finset Cell) (a : Dart) (k : ℕ), Connected Adj4 P → IsOpt P a k → RayFree P a → RayFree P (It P a k) →
  (∀ i j, rayC a i ≠ rayC (It P a k) j) →
  ((It P a k).2 = a.2 + 3 → optD P a k = 1) ∧ ((It P a k).2 = a.2 + 1 → optD P a k = -1)

/-- `s = 2 (a + c)`, where `(a, c)` is the class of the (undoubled) reference vector -/
def absV (P : Finset Cell) (a : Dart) (k : ℕ) : ℤ := |(optV P a k).1| + |(optV P a k).2|

/-- parity (Lemma 2.7), pure options (parallel edges): `B ≡ a + c + D/2 (mod 2)`; `D ≡ 0 (mod 4)` iff the normals are opposite -/
def ParityPureStatement : Prop := ∀ (P : Finset Cell) (a : Dart) (k : ℕ), 1 ≤ k → ((It P a k).2 = a.2 ∨ (It P a k).2 = a.2 + 2) →
  Even (optV P a k).1 ∧ Even (optV P a k).2 ∧ Even (optD P a k) ∧ (4 ∣ optD P a k ↔ (It P a k).2 = a.2 + 2) ∧ 4 ∣ absV P a k + optD P a k - 2 * optB P a k

/-- `n · v` -/
def dot (v w : Vec) : ℤ := v.1 * w.1 + v.2 * w.2

/-- parity (Lemma 2.7), mixed options (perpendicular edges): `B ≡ a + c + 1` if both edges are outward or both are not, `B ≡ a + c` if exactly one is outward -/
def ParityMixedStatement : Prop := ∀ (P : Finset Cell) (a : Dart) (k : ℕ), 1 ≤ k → ((It P a k).2 = a.2 + 1 ∨ (It P a k).2 = a.2 + 3) →
  Odd (optV P a k).1 ∧ Odd (optV P a k).2 ∧ Odd (optD P a k) ∧
  ((dot (nrm a) (optV P a k) < 0 ↔ 0 < dot (nrm (It P a k)) (optV P a k)) → 4 ∣ absV P a k + 2 - 2 * optB P a k) ∧
  (¬ (dot (nrm a) (optV P a k) < 0 ↔ 0 < dot (nrm (It P a k)) (optV P a k)) → 4 ∣ absV P a k - 2 * optB P a k)

/-- corner move (Lemma 9.9), as an identity: the outgoing edge moves one step on. If the next edge belongs to the same cell, the turn is `-1`. -/
def CornerOutStatement : Prop := ∀ (P : Finset Cell) (a : Dart) (k : ℕ), 1 ≤ k →
  optd P a (k + 1) = optd P a k + det (optV P a k) (optV P a (k + 1)) + tn P (It P a k) ∧ optD P a (k + 1) = optD P a k + tn P (It P a k)

/-- the same for the incoming edge -/
def CornerInStatement : Prop := ∀ (P : Finset Cell) (a : Dart) (k : ℕ), 1 ≤ k →
  optd P a (k + 1) = optd P (nxt P a) k + det (optV P a 1) (optV P (nxt P a) k) + tn P a ∧ optD P a (k + 1) = optD P (nxt P a) k + tn P a

/-- two free sides of the same cell: the next edge is the next side, with a right turn -/
def CornerNextStatement : Prop := ∀ (P : Finset Cell) (d : Dart), rc d ∈ P → rc d + dir d.2 ∉ P →
  nxt P d = (dest d, d.2 + 3) ∧ tn P d = -1 ∧ rc (nxt P d) = rc d

end Fences

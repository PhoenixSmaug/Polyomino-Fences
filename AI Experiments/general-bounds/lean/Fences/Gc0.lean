import Fences.Loss
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.Count

/-!
# Section 11.1 (balanced polygon) as a statement about vectors: definitions and the final statement

No polyominoes here. All coordinates are doubled: a class `(a, c)` of the paper is `(2a, 2c)`. So `area2` is 8 times the area and `Phi` is `64 F(M)`.
-/

namespace Fences

/-- rotation by `k` quarter turns (counterclockwise): the frame of arc `k` (0 = east, 1 = north, 2 = west, 3 = south) -/
def rotV (k : Fin 4) (v : Vec) : Vec :=
  match k with
  | 0 => v
  | 1 => (-v.2, v.1)
  | 2 => (-v.1, -v.2)
  | 3 => (v.2, -v.1)

/-- the class of a vector: sorted absolute values -/
def cls (v : Vec) : Vec := (cA v, cC v)

/-- the class `(α, β)`, doubled: `(n + 1, n - 1)` for odd `n` and `(n, n - 2)` for even `n` -/
def steepC (n : ℕ) : Vec := (2 * ((n + 1) / 2 : ℕ), 2 * ((n - 1) / 2 : ℕ))

/-- The input: one pair `(class, D)` for each piece. The fields are what Lemmas 9.6, 9.8, 10.3 and 10.4 say about a nearly optimal selection. -/
structure IsInput (n : ℕ) (M : Multiset (Vec × ℤ)) : Prop where
  /-- classes `(a, c)`, `a ≥ c ≥ 0`, `a > 0`, `a + c ≤ n` -/
  shape : ∀ x ∈ M, 0 ≤ x.1.2 ∧ x.1.2 ≤ x.1.1 ∧ 0 < x.1.1 ∧ x.1.1 + x.1.2 ≤ 2 * n
  /-- type (E): `D = 0`, integer coordinates; type (C): `D = ±1`, half-integers, diagonal or the second class `((n+1)/2, (n-1)/2)` (then `n` is even) -/
  type : ∀ x ∈ M, (x.2 = 0 ∧ Even x.1.1 ∧ Even x.1.2) ∨
    ((x.2 = 1 ∨ x.2 = -1) ∧ Odd x.1.1 ∧ (x.1.2 = x.1.1 ∨ x.1 = ((n : ℤ) + 1, (n : ℤ) - 1)))
  /-- at most one piece uses the second class -/
  second : M.countP (fun x => x.2 ≠ 0 ∧ x.1.2 ≠ x.1.1) ≤ 1
  /-- `∑ D = 4` -/
  rotation : (M.map Prod.snd).sum = 4
  /-- `∑ B` is even; with the parities of Lemma 9.8 and `∑ D = 4` this means that `∑ (a + c)` is even -/
  parity : 4 ∣ (M.map fun x => x.1.1 + x.1.2).sum
  /-- the long classes `((n+h)/2, (n-h)/2)`, `2 ≤ h < n/2` -/
  long : ∀ h : ℕ, 2 ≤ h → 2 * h < n → h % 2 = n % 2 → 16 ≤ M.count (((n : ℤ) + h, (n : ℤ) - h), 0)
  /-- the class `(α, β)` -/
  steep : 100 * n ^ 2 ≤ M.count (steepC n, 0)

/-- the vectors in the order of the ring: arc 0, corner 0, arc 1, corner 1, … -/
def ringList (E : Fin 4 → List Vec) (K : Fin 4 → List (Vec × ℤ)) : List Vec :=
  E 0 ++ (K 0).map Prod.fst ++ (E 1 ++ (K 1).map Prod.fst) ++ (E 2 ++ (K 2).map Prod.fst) ++ (E 3 ++ (K 3).map Prod.fst)

/-- The output (Lemma 11.1). `E k`: the vectors of type (E) of arc `k`; `K k`: the vectors of type (C) at the corner between the arcs `k` and `k + 1`, with their `D`. -/
structure IsBalanced (n : ℕ) (M : Multiset (Vec × ℤ)) (E : Fin 4 → List Vec) (K : Fin 4 → List (Vec × ℤ)) : Prop where
  /-- each piece is used once, with its class and its `D` -/
  classes : ((E 0 ++ E 1 ++ E 2 ++ E 3 : List Vec) : Multiset Vec).map (fun v => (cls v, (0 : ℤ))) +
    ((K 0 ++ K 1 ++ K 2 ++ K 3 : List (Vec × ℤ)) : Multiset (Vec × ℤ)).map (fun x => (cls x.1, x.2)) = M
  /-- the vectors of `E k` lie in arc `k` (diagonals included) -/
  arcs : ∀ k, ∀ v ∈ E k, ∃ x y : ℤ, |y| ≤ x ∧ v = rotV k (x, y)
  /-- and are sorted by direction -/
  sorted : ∀ k, (E k).Pairwise fun v w => 0 ≤ det v w
  /-- the corners are alternating sequences `+, -, +, …, +` -/
  alternating : ∀ k, ∃ j, (K k).map Prod.snd = 1 :: (List.replicate j [-1, 1]).flatten
  /-- of diagonal vectors and possibly the second class -/
  corner : ∀ k, ∀ x ∈ K k, (∃ b : ℤ, 0 < b ∧ x.1 = rotV k (b, b)) ∨ x.1 = rotV k ((n : ℤ) + 1, (n : ℤ) - 1)
  /-- The vector of the second class stands at the first or second place of its corner, and no diagonal vector of `E k` stands before it.
  So the order is by direction, except that this vector may be exchanged with one diagonal vector. -/
  exchange : ∀ k, ∀ i, ((K k).map Prod.fst)[i]? = some (rotV k ((n : ℤ) + 1, (n : ℤ) - 1)) → i ≤ 1 ∧ ∀ b : ℤ, rotV k (b, b) ∉ E k
  /-- the polygon is closed -/
  closed : (ringList E K).sum = 0
  /-- each direction of a pure class with `a > c > 0`, not `(α, β)`, is used at least `⌊k/8⌋ - 1` times -/
  count : ∀ v : Vec, 0 < cC v → cC v < cA v → cls v ≠ steepC n → M.count (cls v, 0) / 8 ≤ (E 0 ++ E 1 ++ E 2 ++ E 3).count v + 1
  /-- the four directions of a class `(a, 0)` at least `2⌊k/8⌋` times -/
  count_axis : ∀ v : Vec, cC v = 0 → 0 < cA v → 2 * (M.count (cls v, 0) / 8) ≤ (E 0 ++ E 1 ++ E 2 ++ E 3).count v
  /-- each steep direction is used more than `12 n²` times -/
  count_steep : ∀ v : Vec, cls v = steepC n → 12 * n ^ 2 < (E 0 ++ E 1 ++ E 2 ++ E 3).count v
  /-- `area(K') ≥ F(M) - 6.75 n²` (`432 = 64 · 6.75`) -/
  area : Phi (ringList E K) ≤ 8 * area2 (ringList E K) + 432 * (n : ℤ) ^ 2

/-- **Lemma 11.1**, with a loss of at most 6.75 n² -/
def BalancedStatement : Prop := ∀ (n : ℕ) (M : Multiset (Vec × ℤ)), 50 ≤ n → IsInput n M → ∃ E K, IsBalanced n M E K

end Fences

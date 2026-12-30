import Fences.General

/-!
# The upper bound `f(n) ≤ n² A(n)² / 25` for all `n ≥ 5` (paper, Theorem 6.1)

Definitions and statements only. The proof is that of Section 6 of the paper. It uses no published numbers `a(n)`, no bound for the growth constant, no floating
point. `a n` is the number of fixed `n`-ominoes; the only numbers that enter are `a 1, …, a 13`, counted by the kernel (`decide +kernel`).

Outline (`A = F.card`).
* `n = 5, 6`: `goal_5_kernel`, `goal_6_kernel` and `A = 12, 35` (`OrbitStatement` with `ψ = 1`).
* `7 ≤ n ≤ 11`: linear bound with the bounding boxes, summed over all fixed `n`-ominoes by the kernel (`LinearStatement`, `OrbitStatement`).
* `n ≥ 12`: linear bound with the statistic `stat`; `PathStatement` and `DecStatement` bound the number of pieces with a large statistic *relative to* `a n`:
  a piece is a path of `ℓ` cells with `k` attached polyominoes, and by `GlueStatement` the product of the numbers `a` of the attached polyominoes is at most
  `a n / a (ℓ + k)`. So only lower bounds for the numbers `a` are needed.
-/

namespace Fences.GU
open Finset

/-! ### The main statements -/

/-- **Theorem 6.1**: every region of every fence. `F.card` is the number `A(n)` of free `n`-ominoes, because a fence contains each of them once. -/
def UpperStatement : Prop := ∀ (n : ℕ) (F : Finset (Finset Cell)) (R : Finset Cell), 5 ≤ n → IsFence n F → IsRegion F R →
  25 * R.card ≤ n ^ 2 * F.card ^ 2

/-- `A(n)`: the number of free `n`-ominoes, that is, of classes of congruent `n`-ominoes -/
noncomputable def freeCount (n : ℕ) : ℕ := {C : Set (Finset Cell) | ∃ P, IsPolyomino n P ∧ C = {Q | Congruent P Q}}.ncard

/-- the same with the largest area `f(n)` and `A(n)` -/
def OptimumStatement : Prop := ∀ n X : ℕ, 5 ≤ n → IsOptimalFenceArea n X → 25 * X ≤ n ^ 2 * freeCount n ^ 2

/-! ### Fixed polyominoes -/

/-- not before the origin in reading order (rows from below, each from the left) -/
def Low (c : Cell) : Prop := 0 < c.2 ∨ (c.2 = 0 ∧ 0 ≤ c.1)

/-- the fixed `n`-ominoes, translated so that the first cell is the origin -/
def fixed (n : ℕ) : Set (Finset Cell) := {P | IsPolyomino n P ∧ (0, 0) ∈ P ∧ ∀ c ∈ P, Low c}

/-- the number of fixed `n`-ominoes -/
noncomputable def a (n : ℕ) : ℕ := (fixed n).ncard

/-- the number of the eight symmetries that map `P` to a translate of `P` -/
noncomputable def mult (P : Finset Cell) : ℕ :=
  {g : Bool × Bool × Bool | ∃ t : Cell, P = P.image fun p => sym g.1 g.2.1 g.2.2 p + t}.ncard

/-- summation over a fence and over all fixed `n`-ominoes -/
def OrbitStatement : Prop := ∀ (n : ℕ) (F : Finset (Finset Cell)) (ψ : Finset Cell → ℤ), IsFence n F → (∀ P Q, Congruent P Q → ψ P = ψ Q) →
  8 * ∑ P ∈ F, ψ P = ∑ᶠ P ∈ fixed n, mult P * ψ P

/-- gluing the last cell of one polyomino to the first cell of another one -/
def GlueStatement : Prop := ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → a i * a j ≤ a (i + j - 1)

/-! ### The linear bound -/

/-- the norm that belongs to `p` vectors `(1,0)`, `q` vectors `(1,1)` and `r` vectors `(2,1)`; `x ≥ y ≥ 0` are the sorted absolute values of the coordinates -/
def nrm (p q r x y : ℤ) : ℤ := p * (x + y) + 2 * q * x + r * max (3 * x) (2 * (x + y))
/-- the number `H` of these vectors -/
def nrmH (p q r : ℤ) : ℤ := p * nrm p q r 1 0 + q * nrm p q r 1 1 + r * nrm p q r 2 1

/-- `|R| ≤ G² / 16 H + n² A / 8`, where `G` is a sum of bounds `h P` for the norm of the reference vectors (which are doubled in Lean) -/
def LinearStatement : Prop := ∀ (p q r n : ℕ) (F : Finset (Finset Cell)) (R : Finset Cell) (h : Finset Cell → ℤ), IsFence n F → IsRegion F R → 4 * n ^ 2 < R.card →
  (∀ P ∈ F, 0 ≤ h P) → (∀ P ∈ F, ∀ e k, IsOuterOpt P e k → nrm p q r (cA (optV P e k)) (cC (optV P e k)) ≤ 2 * h P) →
  16 * nrmH p q r * R.card ≤ (∑ P ∈ F, h P) ^ 2 + 2 * nrmH p q r * n ^ 2 * F.card

/-! ### Paths with attached polyominoes -/

/-- the largest `2 x + y` for the displacement of two cells, `x ≥ y ≥ 0` the sorted absolute values of its coordinates -/
def stat (P : Finset Cell) : ℕ := P.sup fun c => P.sup fun d =>
  2 * max (c.1 - d.1).natAbs (c.2 - d.2).natAbs + min (c.1 - d.1).natAbs (c.2 - d.2).natAbs

/-- `2 x + y` for the end point `(x,y)` of a path, given by its steps -/
def ends (w : List (Fin 4)) : ℤ := (w.map fun h => 2 * (dir h).1 + (dir h).2).sum

/-- paths without two consecutive steps `x, -x` and without three consecutive steps `x, y, -x` -/
def Good : List (Fin 4) → Prop
  | x :: y :: z :: w => y ≠ x + 2 ∧ (z = x + 2 → x = y) ∧ Good (y :: z :: w)
  | [x, y] => y ≠ x + 2
  | _ => True

/-- the paths with `ℓ` steps -/
def paths (ℓ : ℕ) : Set (List (Fin 4)) := {w | w.length = ℓ ∧ Good w}

/-- upper bound for the number of ways to attach polyominoes with `m` cells in total at `r` places -/
noncomputable def dec : ℕ → ℕ → ℕ
  | 0, m => if m = 0 then 1 else 0
  | r + 1, m => dec r m + ∑ j ∈ Icc 1 m, j * a j * dec r (m - j)

/-- the pieces with a large statistic: `stat P + 2 - t` summed over the pieces where this is positive (truncated subtraction) -/
def PathStatement : Prop := ∀ (n t : ℕ) (F : Finset (Finset Cell)), 2 ≤ n → IsFence n F →
  ∑ P ∈ F, (stat P + 2 - t) ≤ ∑ ℓ ∈ Icc 2 n, (∑ᶠ w ∈ paths (ℓ - 1), (ends w + 2 - t).toNat) * dec (2 * ℓ + 2) (n - ℓ)

/-- the attached polyominoes relative to the number of all polyominoes with `ℓ + m` cells; `k` is the number of attached polyominoes -/
def DecStatement : Prop := ∀ ℓ r m : ℕ, 1 ≤ ℓ →
  (dec r m : ℚ) ≤ a (ℓ + m) * ∑ k ∈ range (m + 1), (r.choose k * (if k = 0 then (if m = 0 then 1 else 0) else (m + k - 1).choose (2 * k - 1)) : ℚ) / a (ℓ + k)

end Fences.GU

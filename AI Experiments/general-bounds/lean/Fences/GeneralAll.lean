import Fences.GapExist
import Fences.GsAll
import Fences.Gu13

/-!
# General bounds for n-omino fences: all main results

Paper: *General bounds for n-omino fences*. The definitions are in `Statement.lean` (fences, regions), `General.lean` (selections, `F_opt`, `ell`), `Gs0.lean`
(fixed polyominoes, width, height) and `Gu0.lean` (`freeCount`). Everything here has only the axioms propext, Classical.choice, Quot.sound.
In a fence `F` of `n`-ominoes `F.card = A(n)`, and `∑ P ∈ F, ell P = μ(n) A(n)`.
-/

namespace Fences
open Finset

/-- Corollary 13.4, first inequality: `f ≤ μ² A² / 4π + n² A / 8` -/
theorem general_disc (n : ℕ) (F : Finset (Finset Cell)) (R : Finset Cell) (hF : IsFence n F) (hR : IsRegion F R) (h : 4 * n ^ 2 < R.card) :
    (R.card : ℝ) ≤ (∑ P ∈ F, ell P) ^ 2 / (4 * Real.pi) + (n : ℝ) ^ 2 / 8 * F.card := disc_statement n F R hF hR h

/-- Theorem 9.1: `F_opt - 29 n² ≤ f ≤ F_opt` for `n ≥ 50`; `X = 64 F_opt(n)` -/
theorem general_gap (n : ℕ) (hn : 50 ≤ n) : ∃ X, IsFopt64 n X ∧
    (∃ F R, IsFence n F ∧ IsRegion F R ∧ X ≤ 64 * (R.card : ℤ) + 64 * (29 * (n : ℤ) ^ 2)) ∧
    ∀ F R, IsFence n F → IsRegion F R → 4 * n ^ 2 < R.card → 64 * (R.card : ℤ) ≤ X := gap_theorem n hn

/-- Theorem 17.1: a random polyomino has a width and a height of at least `δ n` only with exponentially small probability -/
theorem general_subballistic (δ : ℝ) (h : 0 < δ) : ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ({P ∈ GS.Fixed n | δ * n ≤ GS.width P ∨ δ * n ≤ GS.height P}.ncard : ℝ) ≤ Real.exp (-c * n) * GS.a n := GS.subballistic δ h

/-- Corollary 17.2: `f = o(n² A²)` -/
theorem general_small (ε : ℝ) (h : 0 < ε) : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (F : Finset (Finset Cell)) (R : Finset Cell), IsFence n F → IsRegion F R →
    (R.card : ℝ) ≤ ε * (n : ℝ) ^ 2 * (F.card : ℝ) ^ 2 := GS.fence_small ε h

/-- Theorem 6.1: `f ≤ n² A² / 25` for `n ≥ 5` -/
theorem general_upper (n : ℕ) (F : Finset (Finset Cell)) (R : Finset Cell) (hn : 5 ≤ n) (hF : IsFence n F) (hR : IsRegion F R) :
    25 * R.card ≤ n ^ 2 * F.card ^ 2 := GU.upper_statement n F R hn hF hR

/-- Theorem 6.1 with the largest area `f(n) = X` and the number `A(n)` of free `n`-ominoes -/
theorem general_upper_area (n X : ℕ) (hn : 5 ≤ n) (hX : IsOptimalFenceArea n X) : 25 * X ≤ n ^ 2 * GU.freeCount n ^ 2 := GU.optimum_statement n X hn hX

end Fences
#print axioms Fences.general_disc
#print axioms Fences.general_gap
#print axioms Fences.general_subballistic
#print axioms Fences.general_small
#print axioms Fences.general_upper
#print axioms Fences.general_upper_area

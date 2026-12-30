import Fences.GlAll
import Fences.Ge10

/-!
# The gap theorem (Theorem 9.1 of *General bounds for n-omino fences*)

For all `n ≥ 50` there is a fence of all free `n`-ominoes with a region of at least `F_opt(n) - 29 n²` cells. `F_opt` is defined in `General.lean` (`IsFopt64`),
and `FoptStatement` (proved in `GbAll.lean`) is the inequality `f ≤ F_opt`.
-/

namespace Fences

theorem gap : GapStatement := gap_of_structure structure_thm

/-- the same statement written out -/
example (n : ℕ) (X : ℤ) (hn : 50 ≤ n) (hX : IsGreatest {x | ∃ l, IsSelection n l ∧ value64 l = x} X) :
    ∃ F R, IsFence n F ∧ IsRegion F R ∧ X ≤ 64 * (R.card : ℤ) + 64 * (29 * (n : ℤ) ^ 2) := gap n X hn hX

#print axioms gap
end Fences

import Fences.Lower
import Fences.UpperBig

/-! From the two checks to the goal, for larger `n`. -/

namespace Fences

theorem optimal_of_checks_big {n A : ℕ} (hn : 1 ≤ n) (hn16 : n ≤ 32) {B : BigData} (hT : B.P.T = A + 1) (hu : upperBig B n = true)
    {s : String} (hl : checkFence n A s = true) : IsOptimalFenceArea n A := by
  refine goal_of_bounds (fun F hF R hR => ?_) (lower_bound hn hn16 hl)
  have := upper_bound_big hn hn16 hu hF hR
  omega

end Fences

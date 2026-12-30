import Fences.Lower

/-! From the two checks to the goal. -/

namespace Fences

/-- if both checks evaluate to `true`, the optimal area is `A` -/
theorem optimal_of_checks {n A : ℕ} (hn : 1 ≤ n) (hn16 : n ≤ 32) {P : Par} {Am R : ℕ} {cert : List (List Cls × List ℤ)} {br : List ℤ}
    (hT : P.T = A + 1) (hu : upperOK P Am R n cert br = true) {s : String} (hl : checkFence n A s = true) : IsOptimalFenceArea n A := by
  refine goal_of_bounds (fun F hF R hR => ?_) (lower_bound hn hn16 hl)
  have := upper_bound hn hn16 hu hF hR
  omega

end Fences

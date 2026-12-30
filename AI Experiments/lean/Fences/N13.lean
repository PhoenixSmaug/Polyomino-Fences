import Fences.LowerArr
import Fences.U13
import Fences.L13

/-! The optimal 13-omino fence. The evaluations use `native_decide` (trusts the Lean compiler). -/

namespace Fences
/-- uses `native_decide` -/
theorem goal_13 : Goal 13 :=
  goal_of_bounds (fun _ hF _ hR => Nat.lt_succ_iff.mp (Data13.upper hF hR)) (lower_bound_arr (by norm_num) (by norm_num) lower_check_13)
end Fences

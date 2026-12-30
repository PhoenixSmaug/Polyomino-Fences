import Fences.LowerArr
import Fences.U15
import Fences.L15

/-! The optimal 15-omino fence. The evaluations use `native_decide` (trusts the Lean compiler). -/

namespace Fences
/-- uses `native_decide` -/
theorem goal_15 : Goal 15 :=
  goal_of_bounds (fun _ hF _ hR => Nat.lt_succ_iff.mp (Data15.upper hF hR)) (lower_bound_arr (by norm_num) (by norm_num) lower_check_15)
end Fences

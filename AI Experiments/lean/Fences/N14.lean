import Fences.LowerArr
import Fences.U14
import Fences.L14

/-! The optimal 14-omino fence. The evaluations use `native_decide` (trusts the Lean compiler). -/

namespace Fences
/-- uses `native_decide` -/
theorem goal_14 : Goal 14 :=
  goal_of_bounds (fun _ hF _ hR => Nat.lt_succ_iff.mp (Data14.upper hF hR)) (lower_bound_arr (by norm_num) (by norm_num) lower_check_14)
end Fences

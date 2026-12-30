import Fences.LowerArr
import Fences.U16
import Fences.L16

/-! The optimal 16-omino fence. The evaluations use `native_decide` (trusts the Lean compiler). -/

namespace Fences
/-- uses `native_decide` -/
theorem goal_16 : Goal 16 :=
  goal_of_bounds (fun _ hF _ hR => Nat.lt_succ_iff.mp (Data16.upper hF hR)) (lower_bound_arr (by norm_num) (by norm_num) lower_check_16)
end Fences

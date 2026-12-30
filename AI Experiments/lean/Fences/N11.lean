import Fences.FinalBig
import Fences.U11
import Fences.L11

/-! The optimal 11-omino fence. The two evaluations use `native_decide` (trusts the Lean compiler). -/

namespace Fences
/-- uses `native_decide` -/
theorem goal_11 : Goal 11 := optimal_of_checks_big (by norm_num) (by norm_num) rfl upper_check_11 lower_check_11
end Fences

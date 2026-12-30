import Fences.FinalBig
import Fences.U12
import Fences.L12

/-! The optimal 12-omino fence. The two evaluations use `native_decide` (trusts the Lean compiler). -/

namespace Fences
/-- uses `native_decide` -/
theorem goal_12 : Goal 12 := optimal_of_checks_big (by norm_num) (by norm_num) rfl upper_check_12 lower_check_12
end Fences

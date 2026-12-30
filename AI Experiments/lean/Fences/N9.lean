import Fences.FinalBig
import Fences.U9
import Fences.L9

/-! The optimal 9-omino fence. The two evaluations use `native_decide` (trusts the Lean compiler). -/

namespace Fences
/-- uses `native_decide` -/
theorem goal_9 : Goal 9 := optimal_of_checks_big (by norm_num) (by norm_num) rfl upper_check_9 lower_check_9
end Fences

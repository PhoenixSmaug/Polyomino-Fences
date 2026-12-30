import Fences.FinalBig
import Fences.U10
import Fences.L10

/-! The optimal 10-omino fence. The two evaluations use `native_decide` (trusts the Lean compiler). -/

namespace Fences
/-- uses `native_decide` -/
theorem goal_10 : Goal 10 := optimal_of_checks_big (by norm_num) (by norm_num) rfl upper_check_10 lower_check_10
end Fences

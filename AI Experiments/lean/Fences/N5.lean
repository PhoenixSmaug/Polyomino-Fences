import Fences.Final
import Fences.Data5

/-! The optimal 5-omino fence. The two evaluations use `native_decide` (trusts the Lean compiler). -/

namespace Fences

theorem upper_check_5 : upperOK Data5.P Data5.A Data5.R 5 Data5.cert Data5.br = true := by native_decide
theorem lower_check_5 : checkFence 5 (optimum 5) (include_str "../data/fence-5.txt") = true := by native_decide

/-- uses `native_decide` -/
theorem goal_5 : Goal 5 := optimal_of_checks (by norm_num) (by norm_num) rfl upper_check_5 lower_check_5

end Fences

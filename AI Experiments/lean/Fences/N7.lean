import Fences.Final
import Fences.Data7

/-! The optimal 7-omino fence. The two evaluations use `native_decide` (trusts the Lean compiler). -/

namespace Fences

theorem upper_check_7 : upperOK Data7.P Data7.A Data7.R 7 Data7.cert Data7.br = true := by native_decide
theorem lower_check_7 : checkFence 7 (optimum 7) (include_str "../data/fence-7.txt") = true := by native_decide

/-- uses `native_decide` -/
theorem goal_7 : Goal 7 := optimal_of_checks (by norm_num) (by norm_num) rfl upper_check_7 lower_check_7

end Fences

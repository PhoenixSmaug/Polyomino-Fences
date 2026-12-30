import Fences.Final
import Fences.Data8

/-! The optimal 8-omino fence. The two evaluations use `native_decide` (trusts the Lean compiler). -/

namespace Fences

theorem upper_check_8 : upperOK Data8.P Data8.A Data8.R 8 Data8.cert Data8.br = true := by native_decide
theorem lower_check_8 : checkFence 8 (optimum 8) (include_str "../data/fence-8.txt") = true := by native_decide

/-- uses `native_decide` -/
theorem goal_8 : Goal 8 := optimal_of_checks (by norm_num) (by norm_num) rfl upper_check_8 lower_check_8

end Fences

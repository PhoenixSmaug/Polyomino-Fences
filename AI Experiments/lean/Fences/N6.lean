import Fences.Final
import Fences.Data6

/-! The optimal 6-omino fence. The two evaluations use `native_decide` (trusts the Lean compiler). -/

namespace Fences

theorem upper_check_6 : upperOK Data6.P Data6.A Data6.R 6 Data6.cert Data6.br = true := by native_decide
theorem lower_check_6 : checkFence 6 (optimum 6) (include_str "../data/fence-6.txt") = true := by native_decide

/-- uses `native_decide` -/
theorem goal_6 : Goal 6 := optimal_of_checks (by norm_num) (by norm_num) rfl upper_check_6 lower_check_6

end Fences

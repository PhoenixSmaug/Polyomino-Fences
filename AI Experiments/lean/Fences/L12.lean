import Fences.ComputeLower

/-! Evaluation of the fence check for n = 12 (`native_decide`; build with LIB=1, see mklib.sh). -/

namespace Fences
theorem lower_check_12 : checkFence 12 14634455888 (include_str "../data/fence-12.txt") = true := by native_decide
end Fences

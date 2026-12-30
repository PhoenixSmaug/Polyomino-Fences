import Fences.ComputeLower

/-! Evaluation of the fence check for n = 9 (`native_decide`; build with LIB=1, see mklib.sh). -/

namespace Fences
theorem lower_check_9 : checkFence 9 4010382 (include_str "../data/fence-9.txt") = true := by native_decide
end Fences

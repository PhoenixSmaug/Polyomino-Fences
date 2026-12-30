import Fences.ComputeLower

/-! Evaluation of the fence check for n = 11 (`native_decide`; build with LIB=1, see mklib.sh). -/

namespace Fences
theorem lower_check_11 : checkFence 11 935299524 (include_str "../data/fence-11.txt") = true := by native_decide
end Fences

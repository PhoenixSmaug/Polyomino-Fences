import Fences.ComputeLower

/-! Evaluation of the fence check for n = 10 (`native_decide`; build with LIB=1, see mklib.sh). -/

namespace Fences
theorem lower_check_10 : checkFence 10 60946897 (include_str "../data/fence-10.txt") = true := by native_decide
end Fences

import Fences.Data9

/-! Evaluation of the upper bound check for n = 9 (`native_decide`; build with LIB=1, see mklib.sh). -/

namespace Fences
theorem upper_check_9 : upperBig Data9.B 9 = true := by native_decide
end Fences

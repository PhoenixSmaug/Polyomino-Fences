import Fences.Data12

/-! Evaluation of the upper bound check for n = 12 (`native_decide`; build with LIB=1, see mklib.sh). -/

namespace Fences
theorem upper_check_12 : upperBig Data12.B 12 = true := by native_decide
end Fences

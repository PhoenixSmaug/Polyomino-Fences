import Fences.Data10

/-! Evaluation of the upper bound check for n = 10 (`native_decide`; build with LIB=1, see mklib.sh). -/

namespace Fences
theorem upper_check_10 : upperBig Data10.B 10 = true := by native_decide
end Fences

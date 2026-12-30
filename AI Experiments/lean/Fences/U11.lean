import Fences.Data11

/-! Evaluation of the upper bound check for n = 11 (`native_decide`; build with LIB=1, see mklib.sh). -/

namespace Fences
theorem upper_check_11 : upperBig Data11.B 11 = true := by native_decide
end Fences

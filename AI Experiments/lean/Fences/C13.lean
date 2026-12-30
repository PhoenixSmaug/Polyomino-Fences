import Fences.Acc13

/-! The core intervals and the conditions on the parameters, n = 13 (`native_decide`; build with LIB=1). -/

namespace Fences.Data13
/-- the same data with the break points of the core -/
def BC : BigData := { B with core := [14715681116847, 14716590958400, 14716621286452, 14716651614504, 14716681942555, 14716712270607, 14716742598659, 14716772926711, 14716803254762, 14717622112161] }
theorem fin : finOK BC 13 a8 = true := by native_decide
theorem ancestors : (repsF (13 - 6)).length ≤ 108 := by native_decide
theorem core : coreOK BC a8 = true := by native_decide
end Fences.Data13

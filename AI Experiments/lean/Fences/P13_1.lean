import Fences.Acc13

/-! Part 1 of 8 of the pass over the pieces, n = 13 (`native_decide`; build with LIB=1). -/

namespace Fences.Data13
theorem part_1 : partOK B 13 6 0 8 B.init a1 = true := by native_decide
end Fences.Data13

import Fences.Acc13

/-! Part 3 of 8 of the pass over the pieces, n = 13 (`native_decide`; build with LIB=1). -/

namespace Fences.Data13
theorem part_3 : partOK B 13 6 16 24 a2 a3 = true := by native_decide
end Fences.Data13

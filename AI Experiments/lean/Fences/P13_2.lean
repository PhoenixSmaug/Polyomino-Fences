import Fences.Acc13

/-! Part 2 of 8 of the pass over the pieces, n = 13 (`native_decide`; build with LIB=1). -/

namespace Fences.Data13
theorem part_2 : partOK B 13 6 8 16 a1 a2 = true := by native_decide
end Fences.Data13

import Fences.Acc13

/-! Part 7 of 8 of the pass over the pieces, n = 13 (`native_decide`; build with LIB=1). -/

namespace Fences.Data13
theorem part_7 : partOK B 13 6 48 61 a6 a7 = true := by native_decide
end Fences.Data13

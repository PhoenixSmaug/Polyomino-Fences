import Fences.Acc13

/-! Part 5 of 8 of the pass over the pieces, n = 13 (`native_decide`; build with LIB=1). -/

namespace Fences.Data13
theorem part_5 : partOK B 13 6 32 40 a4 a5 = true := by native_decide
end Fences.Data13

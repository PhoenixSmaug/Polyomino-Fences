import Fences.Acc13

/-! Part 4 of 8 of the pass over the pieces, n = 13 (`native_decide`; build with LIB=1). -/

namespace Fences.Data13
theorem part_4 : partOK B 13 6 24 32 a3 a4 = true := by native_decide
end Fences.Data13

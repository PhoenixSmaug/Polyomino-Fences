import Fences.Acc13

/-! Part 6 of 8 of the pass over the pieces, n = 13 (`native_decide`; build with LIB=1). -/

namespace Fences.Data13
theorem part_6 : partOK B 13 6 40 48 a5 a6 = true := by native_decide
end Fences.Data13

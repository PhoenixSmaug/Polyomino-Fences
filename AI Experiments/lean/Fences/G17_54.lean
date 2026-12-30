import Fences.ComputeLay
import Fences.Data17

/-! Part 54 of 60 of the pass with placements, n = 17 (`native_decide`; build with LIB=1). The data file need not be trusted. -/

namespace Fences.Data17
def l54 : Lay.LRes := Lay.rdRes (include_str "../data/lay17/54.txt")
theorem lay_54 : Lay.partL B.P.L B.A 56221844774 17 9 8758 8957 l54 = true := by native_decide
end Fences.Data17

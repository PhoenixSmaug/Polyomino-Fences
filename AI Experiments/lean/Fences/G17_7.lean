import Fences.ComputeLay
import Fences.Data17

/-! Part 7 of 60 of the pass with placements, n = 17 (`native_decide`; build with LIB=1). The data file need not be trusted. -/

namespace Fences.Data17
def l7 : Lay.LRes := Lay.rdRes (include_str "../data/lay17/7.txt")
theorem lay_7 : Lay.partL B.P.L B.A 56221844774 17 9 1010 1180 l7 = true := by native_decide
end Fences.Data17

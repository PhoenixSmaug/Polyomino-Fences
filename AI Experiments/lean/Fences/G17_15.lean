import Fences.ComputeLay
import Fences.Data17

/-! Part 15 of 60 of the pass with placements, n = 17 (`native_decide`; build with LIB=1). The data file need not be trusted. -/

namespace Fences.Data17
def l15 : Lay.LRes := Lay.rdRes (include_str "../data/lay17/15.txt")
theorem lay_15 : Lay.partL B.P.L B.A 56221844774 17 9 2384 2579 l15 = true := by native_decide
end Fences.Data17

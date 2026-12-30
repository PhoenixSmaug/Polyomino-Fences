import Fences.ComputeLay
import Fences.Data17

/-! Part 13 of 60 of the pass with placements, n = 17 (`native_decide`; build with LIB=1). The data file need not be trusted. -/

namespace Fences.Data17
def l13 : Lay.LRes := Lay.rdRes (include_str "../data/lay17/13.txt")
theorem lay_13 : Lay.partL B.P.L B.A 56221844774 17 9 2052 2226 l13 = true := by native_decide
end Fences.Data17

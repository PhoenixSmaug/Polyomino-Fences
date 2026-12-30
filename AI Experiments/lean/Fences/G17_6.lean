import Fences.ComputeLay
import Fences.Data17

/-! Part 6 of 60 of the pass with placements, n = 17 (`native_decide`; build with LIB=1). The data file need not be trusted. -/

namespace Fences.Data17
def l6 : Lay.LRes := Lay.rdRes (include_str "../data/lay17/6.txt")
theorem lay_6 : Lay.partL B.P.L B.A 56221844774 17 9 844 1010 l6 = true := by native_decide
end Fences.Data17

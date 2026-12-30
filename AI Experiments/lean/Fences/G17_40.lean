import Fences.ComputeLay
import Fences.Data17

/-! Part 40 of 60 of the pass with placements, n = 17 (`native_decide`; build with LIB=1). The data file need not be trusted. -/

namespace Fences.Data17
def l40 : Lay.LRes := Lay.rdRes (include_str "../data/lay17/40.txt")
theorem lay_40 : Lay.partL B.P.L B.A 56221844774 17 9 6523 6693 l40 = true := by native_decide
end Fences.Data17

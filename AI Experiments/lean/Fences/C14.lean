import Fences.Acc14
import Fences.F14_1
import Fences.F14_2
import Fences.F14_3
import Fences.F14_4
import Fences.F14_5
import Fences.F14_6

/-! Scores of the types, conditions on the parameters, core intervals, n = 14 (`native_decide`; build with LIB=1). -/

namespace Fences.Data14
def rs : List Fast.Res := [r1, r2, r3, r4, r5, r6]
/-- the same data with the break points of the core (gen/core.sh) -/
def BC : BigData := { B with core := [232801122610869, 232823548377545, 232827286005324, 232831023633104, 232834761260883, 232838498888662, 232842236516441, 232860924655339] }
theorem fin : Fast.finF BC 14 3906996 rs a1 = true := by native_decide
theorem states : (Fast.genS 6 Fast.start).length ≤ 216 := by native_decide
theorem core : coreOK BC a1 = true := by native_decide
end Fences.Data14

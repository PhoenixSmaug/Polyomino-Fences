import Fences.Acc15
import Fences.F15_1
import Fences.F15_2
import Fences.F15_3
import Fences.F15_4
import Fences.F15_5
import Fences.F15_6
import Fences.F15_7
import Fences.F15_8

/-! Scores of the types, conditions on the parameters, core intervals, n = 15 (`native_decide`; build with LIB=1). -/

namespace Fences.Data15
def rs : List Fast.Res := [r1, r2, r3, r4, r5, r6, r7, r8]
/-- the same data with the break points of the core (gen/core.sh) -/
def BC : BigData := { B with core := [3692324766703718, 3692491183147459, 3692524466436207, 3692557749724955, 3692591033013704, 3692624316302452, 3692657599591200, 3692690882879948, 3692857299323690] }
theorem fin : Fast.finF BC 15 4126210 rs a1 = true := by native_decide
theorem states : (Fast.genS 7 Fast.start).length ≤ 760 := by native_decide
theorem core : coreOK BC a1 = true := by native_decide
end Fences.Data15

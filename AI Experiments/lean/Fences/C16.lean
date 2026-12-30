import Fences.Acc16
import Fences.F16_1
import Fences.F16_2
import Fences.F16_3
import Fences.F16_4
import Fences.F16_5
import Fences.F16_6
import Fences.F16_7
import Fences.F16_8
import Fences.F16_9
import Fences.F16_10
import Fences.F16_11
import Fences.F16_12

/-! Scores of the types, conditions on the parameters, core intervals, n = 16 (`native_decide`; build with LIB=1). -/

namespace Fences.Data16
def rs : List Fast.Res := [r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12]
/-- the same data with the break points of the core (gen/core.sh) -/
def BC : BigData := { B with core := [58742814941338011, 58742919482893896, 58742921142283672, 58742922801673447, 58742924461063223, 58742926120452999, 58742927779842775, 58742929439232551, 58743027343229333] }
theorem fin : Fast.finF BC 16 6926819 rs a1 = true := by native_decide
theorem states : (Fast.genS 8 Fast.start).length ≤ 2725 := by native_decide
theorem core : coreOK BC a1 = true := by native_decide
end Fences.Data16

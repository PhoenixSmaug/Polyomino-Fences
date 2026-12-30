import Fences.Acc13
import Fences.ComputeArr

/-! Negative controls for n = 13: the same programs return `false` for wrong data. Not used in any proof. -/

namespace Fences.Data13
/-- the target `optimum` instead of `optimum + 1` is not excluded, although the other conditions hold -/
theorem control_target : (finOK { B with P := { P with T := 229946898210 } } 13 a8, coreOK { B with P := { P with T := 229946898210 } } a8) = (true, false) := by native_decide

def cuts : List (Nat × Nat) :=
    [(1, 0), (1, 15078), (1, 35401), (1, 40408), (1, 41858), (1, 55536), (1, 64324), (1, 70391), (1, 74940), (1, 80366), (1, 83357), (1, 84838), (1, 
    89553), (1, 91723), (1, 100933), (1, 105832), (1, 111814), (1, 114608), (1, 116082), (1, 121090), (1, 123532), (1, 129722), (1, 135502), (1, 139166), 
    (1, 140263), (1, 142936), (1, 149337), (1, 154720), (1, 157510), (1, 160722), (1, 166105), (1, 179067), (1, 181971), (1, 184224), (1, 188537), (1, 
    195955), (1, 197063), (1, 197292), (1, 198708), (1, 200118), (1, 201341), (1, 202872), (1, 205089), (1, 206236), (1, 207113), (1, 211768), (1, 
    213255), (1, 214035), (1, 215003), (1, 216485), (1, 216923), (1, 217830), (1, 218551), (1, 220100), (1, 221296), (1, 221879), (1, 224094), (1, 
    224887), (1, 225698), (1, 226475), (1, 226769), (4, 227959), (11, 231309), (32, 235240)]
def plc : ByteArray := (include_str "../data/pl-13.txt").toUTF8
/-- one piece is moved by one cell (last letter of the first record) -/
theorem control_damaged : fenceOK 13 229946898210 6 cuts (plc.set! 10 (if plc.get! 10 = 48 then 49 else plc.get! 10 - 1)) = false := by native_decide
/-- one piece is rotated or reflected -/
theorem control_turned : fenceOK 13 229946898210 6 cuts (plc.set! 0 (if plc.get! 0 = 48 then 52 else 48)) = false := by native_decide
/-- a wrong area -/
theorem control_area : fenceOK 13 229946898211 6 cuts plc = false := by native_decide
end Fences.Data13

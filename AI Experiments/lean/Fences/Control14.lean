import Fences.C14
import Fences.ComputeArr

/-! Negative controls for n = 14: the same programs return `false` for wrong data. Not used in any proof. -/

namespace Fences.Data14
set_option maxHeartbeats 0
/-- the target `optimum` instead of `optimum + 1` is not excluded, although the other conditions hold -/
theorem control_target : (finOK { BC with P := { P with T := 3637981626331 } } 14 a1, coreOK { BC with P := { P with T := 3637981626331 } } a1) = (true, false) := by native_decide

def cuts : List (Nat × Nat) :=
    [(1, 0), (1, 22955), (1, 55451), (1, 65284), (2, 67498), (1, 93213), (1, 109475), (1, 119158), (1, 127109), (2, 132898), (3, 147253), (3, 159518), 
    (1, 179096), (1, 193842), (1, 204079), (3, 213971), (2, 228793), (2, 243069), (2, 254670), (2, 268407), (3, 285583), (3, 297821), (1, 316701), (3, 
    326215), (2, 345892), (2, 354275), (1, 388935), (1, 393851), (2, 397614), (1, 431728), (1, 433375), (4, 438738), (6, 452084), (3, 467343), (4, 
    482526), (2, 495577), (3, 508978), (3, 524601), (3, 540604), (4, 550116), (3, 568411), (3, 578763), (5, 592083), (4, 609258), (4, 623960), (1, 
    640910), (5, 649166), (3, 664646), (3, 676559), (3, 693298), (6, 708933), (12, 719407), (7, 733737), (5, 747550), (4, 761083), (5, 778391), (11, 
    790487), (14, 803513), (10, 817765), (13, 831934), (16, 846291), (19, 859939), (43, 874474), (86, 887966)]
def plc : ByteArray := (include_str "../data/pl-14.txt").toUTF8
/-- one piece is moved by one cell (last letter of the first record) -/
theorem control_damaged : fenceOK 14 3637981626331 6 cuts (plc.set! 10 (if plc.get! 10 = 48 then 49 else plc.get! 10 - 1)) = false := by native_decide
/-- one piece is rotated or reflected -/
theorem control_turned : fenceOK 14 3637981626331 6 cuts (plc.set! 0 (if plc.get! 0 = 48 then 52 else 48)) = false := by native_decide
/-- a wrong area -/
theorem control_area : fenceOK 14 3637981626332 6 cuts plc = false := by native_decide
end Fences.Data14

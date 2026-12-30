import Fences.C16
import Fences.ComputeArr

/-! Negative controls for n = 16: the same programs return `false` for wrong data. Not used in any proof. -/

namespace Fences.Data16
set_option maxHeartbeats 0
/-- the target `optimum` instead of `optimum + 1` is not excluded, although the other conditions hold -/
theorem control_target : (finOK { BC with P := { P with T := 917858093797379 } } 16 a1, coreOK { BC with P := { P with T := 917858093797379 } } a1) = (true, false) := by native_decide

def cuts : List (Nat × Nat) :=
    [(7, 0), (9, 234875), (16, 409615), (15, 629481), (20, 818512), (17, 1025531), (7, 1243471), (25, 1435502), (22, 1635289), (18, 1841381), (25, 
    2050693), (19, 2268080), (21, 2455123), (17, 2674155), (10, 2867037), (17, 3080197), (33, 3271584), (30, 3476188), (33, 3681093), (28, 3883975), (20, 
    4096336), (30, 4291808), (30, 4497858), (29, 4707459), (29, 4905324), (31, 5121783), (24, 5313703), (23, 5521654), (22, 5728354), (32, 5941042), (35, 
    6138837), (61, 6336432), (56, 6539739), (44, 6747712), (34, 6952618), (24, 7154346), (37, 7361994), (46, 7564645), (47, 7768122), (54, 7970885), (51, 
    8178729), (48, 8381898), (44, 8587353), (46, 8793288), (51, 8992182), (53, 9199863), (51, 9401152), (56, 9605441), (45, 9809624), (128, 10014478), 
    (62, 10220385), (64, 10427624), (66, 10627518), (133, 10832491), (140, 11036449), (135, 11240266), (148, 11445929), (145, 11649275), (175, 11853253), 
    (160, 12058419), (245, 12262659), (445, 12466556), (438, 12670601), (629, 12876331)]
def plc : ByteArray := (include_str "../data/pl-16.txt").toUTF8
/-- one piece is moved by one cell (last letter of the first record) -/
theorem control_damaged : fenceOK 16 917858093797379 6 cuts (plc.set! 10 (if plc.get! 10 = 48 then 49 else plc.get! 10 - 1)) = false := by native_decide
end Fences.Data16

import Fences.C15
import Fences.ComputeArr

/-! Negative controls for n = 15: the same programs return `false` for wrong data. Not used in any proof. -/

namespace Fences.Data15
set_option maxHeartbeats 0
/-- the target `optimum` instead of `optimum + 1` is not excluded, although the other conditions hold -/
theorem control_target : (finOK { BC with P := { P with T := 57696722580881 } } 15 a1, coreOK { BC with P := { P with T := 57696722580881 } } a1) = (true, false) := by native_decide

def cuts : List (Nat × Nat) :=
    [(2, 0), (3, 84390), (2, 107170), (3, 175215), (7, 214489), (6, 269104), (3, 328548), (6, 375695), (6, 437046), (6, 482782), (7, 541252), (6, 
    600556), (4, 646343), (4, 719279), (1, 795564), (9, 806318), (8, 863525), (8, 911211), (8, 965680), (7, 1020453), (6, 1081344), (9, 1124562), (7, 
    1178819), (8, 1237426), (7, 1289178), (9, 1344578), (7, 1398616), (6, 1449911), (5, 1502175), (5, 1552677), (7, 1616017), (10, 1678621), (16, 
    1718015), (17, 1768076), (13, 1825104), (11, 1876992), (6, 1935173), (12, 1987653), (11, 2035064), (14, 2088167), (13, 2142791), (15, 2195191), (15, 
    2250420), (11, 2307202), (12, 2359171), (13, 2411453), (12, 2463157), (13, 2517836), (17, 2571708), (13, 2624254), (38, 2677106), (21, 2731349), (18, 
    2787510), (17, 2842241), (28, 2891321), (35, 2946996), (49, 2998889), (32, 3052430), (44, 3105555), (58, 3163548), (52, 3212627), (91, 3267428), 
    (142, 3319665), (233, 3376276), (1, 3426576)]
def plc : ByteArray := (include_str "../data/pl-15.txt").toUTF8
/-- one piece is moved by one cell (last letter of the first record) -/
theorem control_damaged : fenceOK 15 57696722580881 6 cuts (plc.set! 10 (if plc.get! 10 = 48 then 49 else plc.get! 10 - 1)) = false := by native_decide
/-- one piece is rotated or reflected -/
theorem control_turned : fenceOK 15 57696722580881 6 cuts (plc.set! 0 (if plc.get! 0 = 48 then 52 else 48)) = false := by native_decide
/-- a wrong area -/
theorem control_area : fenceOK 15 57696722580882 6 cuts plc = false := by native_decide
end Fences.Data15

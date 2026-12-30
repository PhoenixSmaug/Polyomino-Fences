import Fences.Acc17
import Fences.F17_1
import Fences.F17_2
import Fences.F17_3
import Fences.F17_4
import Fences.F17_5
import Fences.F17_6
import Fences.F17_7
import Fences.F17_8
import Fences.F17_9
import Fences.F17_10
import Fences.F17_11
import Fences.F17_12
import Fences.F17_13
import Fences.F17_14
import Fences.F17_15
import Fences.F17_16
import Fences.F17_17
import Fences.F17_18
import Fences.F17_19
import Fences.F17_20
import Fences.F17_21
import Fences.F17_22
import Fences.F17_23
import Fences.F17_24
import Fences.F17_25
import Fences.F17_26
import Fences.F17_27
import Fences.F17_28
import Fences.F17_29
import Fences.F17_30
import Fences.F17_31
import Fences.F17_32
import Fences.F17_33
import Fences.F17_34
import Fences.F17_35
import Fences.F17_36
import Fences.F17_37
import Fences.F17_38
import Fences.F17_39
import Fences.F17_40
import Fences.F17_41
import Fences.F17_42
import Fences.F17_43
import Fences.F17_44
import Fences.F17_45
import Fences.F17_46
import Fences.F17_47
import Fences.F17_48
import Fences.F17_49
import Fences.F17_50
import Fences.F17_51
import Fences.F17_52
import Fences.F17_53
import Fences.F17_54
import Fences.F17_55
import Fences.F17_56
import Fences.F17_57
import Fences.F17_58
import Fences.F17_59
import Fences.F17_60

/-! Scores of the types, conditions on the parameters, core intervals, n = 17 (`native_decide`; build with LIB=1). -/

namespace Fences.Data17
def rs : List Fast.Res := [r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, r30, r31, r32, r33, r34, r35, r36, r37, r38, r39, r40, r41, r42, r43, r44, r45, r46, r47, r48, r49, r50, r51, r52, r53, r54, r55, r56, r57, r58, r59, r60]
theorem fin : Fast.finF B 17 56221844774 rs a1 = true := by native_decide
theorem states : (Fast.genS 9 Fast.start).length ≤ 9910 := by native_decide
theorem core_len : (pairs B.core).length = 7 := by native_decide
end Fences.Data17

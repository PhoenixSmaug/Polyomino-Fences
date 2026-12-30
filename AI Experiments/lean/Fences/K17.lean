import Fences.G17_1
import Fences.G17_2
import Fences.G17_3
import Fences.G17_4
import Fences.G17_5
import Fences.G17_6
import Fences.G17_7
import Fences.G17_8
import Fences.G17_9
import Fences.G17_10
import Fences.G17_11
import Fences.G17_12
import Fences.G17_13
import Fences.G17_14
import Fences.G17_15
import Fences.G17_16
import Fences.G17_17
import Fences.G17_18
import Fences.G17_19
import Fences.G17_20
import Fences.G17_21
import Fences.G17_22
import Fences.G17_23
import Fences.G17_24
import Fences.G17_25
import Fences.G17_26
import Fences.G17_27
import Fences.G17_28
import Fences.G17_29
import Fences.G17_30
import Fences.G17_31
import Fences.G17_32
import Fences.G17_33
import Fences.G17_34
import Fences.G17_35
import Fences.G17_36
import Fences.G17_37
import Fences.G17_38
import Fences.G17_39
import Fences.G17_40
import Fences.G17_41
import Fences.G17_42
import Fences.G17_43
import Fences.G17_44
import Fences.G17_45
import Fences.G17_46
import Fences.G17_47
import Fences.G17_48
import Fences.G17_49
import Fences.G17_50
import Fences.G17_51
import Fences.G17_52
import Fences.G17_53
import Fences.G17_54
import Fences.G17_55
import Fences.G17_56
import Fences.G17_57
import Fences.G17_58
import Fences.G17_59
import Fences.G17_60

/-! Assignment of the pieces and the arrangement, n = 17 (`native_decide`; build with LIB=1). The data files need not be trusted. -/

namespace Fences.Data17
def al : List Lay.Alloc := Lay.rdAl (include_str "../data/lay17/al.txt")
def runs : List Lay.RunL := Lay.rdRuns (include_str "../data/lay17/runs.txt")
theorem lay_fin : Lay.finL 17 2 14627764259598025 [l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24, l25, l26, l27, l28, l29, l30, l31, l32, l33, l34, l35, l36, l37, l38, l39, l40, l41, l42, l43, l44, l45, l46, l47, l48, l49, l50, l51, l52, l53, l54, l55, l56, l57, l58, l59, l60] al runs = true := by native_decide
theorem lay_states : (Fast.genS 9 Fast.start).length ≤ 9910 := by native_decide
end Fences.Data17

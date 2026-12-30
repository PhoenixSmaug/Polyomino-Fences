import Fences.Acc17

/-! Core interval 3 of 7, n = 17 (`native_decide`; build with LIB=1). -/

namespace Fences.Data17
theorem core_3 : Fast.coreF B a1 (Fast.ordF B a1 3) 3 = true := by native_decide
end Fences.Data17

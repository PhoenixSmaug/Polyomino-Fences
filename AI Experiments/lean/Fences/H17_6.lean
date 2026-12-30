import Fences.Acc17

/-! Core interval 6 of 7, n = 17 (`native_decide`; build with LIB=1). -/

namespace Fences.Data17
theorem core_6 : Fast.coreF B a1 (Fast.ordF B a1 6) 6 = true := by native_decide
end Fences.Data17

import Fences.K6L

/-! The optimal hexomino fence, without `native_decide`. -/

namespace Fences
theorem goal_6_kernel : Goal 6 :=
  goal_of_bounds (fun _ hF _ hR => Nat.lt_succ_iff.mp (K6.upper hF hR)) K6.lower
end Fences

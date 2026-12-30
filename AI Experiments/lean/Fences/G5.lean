import Fences.K5L

/-! The optimal pentomino fence, without `native_decide`. -/

namespace Fences
theorem goal_5_kernel : Goal 5 :=
  goal_of_bounds (fun _ hF _ hR => Nat.lt_succ_iff.mp (K5.upper hF hR)) K5.lower
end Fences

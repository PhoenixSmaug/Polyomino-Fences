import Fences.U17
import Fences.L17

/-! The optimal 17-omino fence. The evaluations use `native_decide` (trusts the Lean compiler and the C compiler). -/

namespace Fences
/-- uses `native_decide` -/
theorem goal_17 : Goal 17 :=
  goal_of_bounds (fun _ hF _ hR => Nat.lt_succ_iff.mp (Data17.upper hF hR)) Data17.lower

/-- the same statement written out -/
theorem goal_17_written_out : IsGreatest {a | ∃ F, IsFence 17 F ∧ IsArea F a} 14627764259598025 := goal_17
end Fences

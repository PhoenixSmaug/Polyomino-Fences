import Fences.Gs11

/-! Random polyominoes are sub-ballistic: all main statements of `Gs0.lean`. -/

namespace Fences.GS
example : FixedStatement := fixed_statement
example : SubballisticStatement := subballistic
example : FreeSystemStatement := free_system
example : MuStatement := mu_small
example : FenceStatement := fence_small
example : GrowthStatement := growth_statement
example : PartitionStatement := partition_statement
example : CutStatement := cut_statement
example : CritStatement := crit_statement
example : IrrStatement := irr_statement
example : ThinStatement := thin_statement
example : MeanStatement := mean_statement
example : EndStatement := end_statement
end Fences.GS
#print axioms Fences.GS.fixed_statement
#print axioms Fences.GS.subballistic
#print axioms Fences.GS.free_system
#print axioms Fences.GS.mu_small
#print axioms Fences.GS.fence_small

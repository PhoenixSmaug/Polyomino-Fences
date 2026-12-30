import Fences.Gl9
import Fences.Gl15
import Fences.Gl20
import Fences.Gc9
import Fences.Gk9

/-!
# The gap theorem from `StructureStatement` alone
-/

namespace Fences

example : InputStatement := input
example : RealizeStatement := realize
example : OrderStatement := order
example : PocketSumStatement := pocket_sum

/-- `F_opt(n) - 29 n² ≤ f(n)` for `n ≥ 50`, provided that optimal selections have the structure of Sections 9.1, 9.2 and Lemma 9.10 -/
theorem gap_of_structure (h : StructureStatement) : GapStatement := gap_of balanced h clean_statement input realize order pocket_sum

end Fences
#print axioms Fences.input
#print axioms Fences.realize
#print axioms Fences.order
#print axioms Fences.pocket_sum
#print axioms Fences.gap_of_structure

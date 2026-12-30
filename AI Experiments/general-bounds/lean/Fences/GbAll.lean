import Fences.GbL1
import Fences.GrL2

/-! General bounds: all statements of `General.lean` are proved. -/

namespace Fences
/-- the ring lemma -/
theorem ring_statement : RingStatement := ring_statement_of_correction correction_statement

example : EllStatement := ell_statement
example : FoptStatement := fopt_statement
example : CorrectionStatement := correction_statement
example : DiscStatement := disc_statement
example : PocketStatement := pocket_statement
end Fences
#print axioms Fences.ell_statement
#print axioms Fences.fopt_statement
#print axioms Fences.correction_statement
#print axioms Fences.disc_statement
#print axioms Fences.pocket_statement
#print axioms Fences.ring_statement

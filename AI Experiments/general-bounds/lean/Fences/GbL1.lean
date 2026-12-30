import Fences.GbFopt

/-!
# The disc bound and `f ≤ F_opt`: the statements of `General.lean`
-/

namespace Fences

theorem ell_statement : EllStatement := ell_congr
theorem fopt_statement : FoptStatement := fopt_bound
theorem correction_statement : CorrectionStatement := correction_bounds
theorem disc_statement : DiscStatement := disc_bound

end Fences

#print axioms Fences.ell_statement
#print axioms Fences.fopt_statement
#print axioms Fences.correction_statement
#print axioms Fences.disc_statement

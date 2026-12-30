import Fences.LsA5
import Fences.LsA8
import Fences.LsB3
import Fences.LsC4
import Fences.LsC6
import Fences.LsG5
import Fences.LsH5
import Fences.LsJ6
import Fences.LsK2
import Fences.LsL3
import Fences.LsM3
import Fences.LsN3
import Fences.LsP11
import Fences.LsQ18

/-!
# Random polyominoes, the exact formula, and the way towards the circular limit shape: all main results

Paper: *General bounds for n-omino fences*, Sections 13, 14, 21 to 27. The definitions and the statements `...Statement` are written out in `Ls0.lean`.
Everything here has only the axioms propext, Classical.choice, Quot.sound.

**The circular limit shape is NOT proved.** `limit_inf` and `limit_UH` are implications; their hypotheses `HypInf`, `HypOne`, `HypU` are open.
-/

namespace Fences

/-! ## The exact formula and the equivalent forms of the circular limit shape -/
theorem limit_exact : LS.ExactStatement := LS.exact_statement
theorem limit_iff : LS.IffStatement := LS.iff_statement
theorem limit_local : LS.LocalStatement := LS.local_statement

/-! ## Uniform random polyominoes -/
theorem limit_two : LS.TwoStatement := LS.two_statement
theorem limit_pattern : LS.PatternStatement := LS.pattern_statement
theorem limit_window : LS.WindowStatement := LS.window_statement
theorem limit_symm : LS.SymmStatement := LS.symm_statement
theorem limit_regular : LS.RegularStatement := LS.regular_statement
theorem limit_phi : LS.PhiStatement := LS.phi_statement
/-- conditional -/
theorem limit_phi_cond : LS.PhiCondStatement := LS.phicond_statement

/-! ## Limits of soft methods -/
theorem limit_glue : LS.GlueStatement := LS.glue_statement
theorem limit_nogo : LS.NogoStatement := LS.nogo_statement
theorem limit_tilt : LS.TiltStatement := LS.tilt_statement

/-! ## The reduction -/
theorem limit_avg : LS.AvgStatement := LS.avg_statement
/-- conditional: the hypothesis (H_∞) implies the circular limit shape -/
theorem limit_inf : LS.InfStatement := LS.inf_statement
/-- conditional: the hypotheses (U) and (H) -/
theorem limit_UH : LS.UHStatement := LS.uh_statement

/-! ## What the hypothesis contains -/
theorem limit_K : LS.KStatement := LS.K_statement
theorem limit_ang : LS.AngStatement := LS.ang_statement
theorem limit_vertex : LS.VertexStatement := LS.vertex_statement
theorem limit_shrink : LS.ShrinkStatement := LS.shrink_statement
theorem limit_simon : LS.SimonStatement := LS.simon_statement

/-! ## Rotation invariance of two-point functions in the plane -/
theorem limit_rp : LS.RPStatement := LS.rp_statement
theorem limit_rigid : LS.RigidStatement := LS.rigid_statement
theorem limit_kappa : LS.KappaStatement := LS.kappa_statement
theorem limit_sharp : LS.SharpStatement := LS.sharp_statement
theorem limit_family : LS.FamilyStatement := LS.family_statement
theorem limit_sector_lemma : LS.SectorLemma := LS.sector_lemma
theorem limit_finite : LS.FiniteStatement := LS.finite_statement
theorem limit_sector : LS.SectorStatement := LS.sector_statement
theorem limit_complex : LS.ComplexStatement := LS.complex_statement

/-! ## Controls of the definitions -/
/-- `ff n` is the largest area of a fence -/
theorem limit_ff : LS.FfStatement := LS.ff_statement
/-- `lam` is the limit of `a(n)^{1/n}`, and `zc = 1/lam` is the critical point -/
theorem limit_zc : LS.ZcStatement := LS.zc_statement
/-- the propagator in `VertexStatement` has the right derivative and Fourier transform -/
theorem limit_prop : LS.PropStatement := LS.prop_statement
/-- `CircularLimit` does not speak about the empty set -/
theorem limit_ref (n : ℕ) (hn : 50 ≤ n) : ∃ K, LS.IsRefPolygon n K := LS.ref_exists hn

end Fences

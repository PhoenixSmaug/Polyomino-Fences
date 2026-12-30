import Fences.Gd6

/-!
# Geometry of options: all statements of Gd0.lean are proved
-/

namespace Fences

theorem gd_sibling : SiblingStatement := sibling
theorem gd_rays_opposite : RaysOppositeStatement := rays_opposite
theorem gd_rays_corner : RaysCornerStatement := rays_corner
theorem gd_parity_pure : ParityPureStatement := parity_pure
theorem gd_parity_mixed : ParityMixedStatement := parity_mixed
theorem gd_corner_out : CornerOutStatement := corner_out
theorem gd_corner_in : CornerInStatement := corner_in
theorem gd_corner_next : CornerNextStatement := corner_next

end Fences

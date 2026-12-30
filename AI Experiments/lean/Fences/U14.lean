import Fences.FastUpper
import Fences.C14

/-! The upper bound for n = 14 from 6 parts of the fast pass. -/

namespace Fences.Data14
theorem upper {F : Finset (Finset Cell)} (hF : IsFence 14 F) {R : Finset Cell} (hR : IsRegion F R) : R.card < 3637981626332 := by
  have h0 := Fast.done_zero B 3906996 14 6
  have h1 := h0.step (by norm_num) part_1
  have h2 := h1.step (by norm_num) part_2
  have h3 := h2.step (by norm_num) part_3
  have h4 := h3.step (by norm_num) part_4
  have h5 := h4.step (by norm_num) part_5
  have h6 := h5.step (by norm_num) part_6
  exact Fast.upper_bound_fast_core (by norm_num) (by norm_num) (by norm_num) (B := BC) h6 states fin core hF hR
end Fences.Data14

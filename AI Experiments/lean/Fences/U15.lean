import Fences.FastUpper
import Fences.C15

/-! The upper bound for n = 15 from 8 parts of the fast pass. -/

namespace Fences.Data15
theorem upper {F : Finset (Finset Cell)} (hF : IsFence 15 F) {R : Finset Cell} (hR : IsRegion F R) : R.card < 57696722580882 := by
  have h0 := Fast.done_zero B 4126210 15 7
  have h1 := h0.step (by norm_num) part_1
  have h2 := h1.step (by norm_num) part_2
  have h3 := h2.step (by norm_num) part_3
  have h4 := h3.step (by norm_num) part_4
  have h5 := h4.step (by norm_num) part_5
  have h6 := h5.step (by norm_num) part_6
  have h7 := h6.step (by norm_num) part_7
  have h8 := h7.step (by norm_num) part_8
  exact Fast.upper_bound_fast_core (by norm_num) (by norm_num) (by norm_num) (B := BC) h8 states fin core hF hR
end Fences.Data15

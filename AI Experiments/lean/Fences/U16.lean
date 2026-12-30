import Fences.FastUpper
import Fences.C16

/-! The upper bound for n = 16 from 12 parts of the fast pass. -/

namespace Fences.Data16
theorem upper {F : Finset (Finset Cell)} (hF : IsFence 16 F) {R : Finset Cell} (hR : IsRegion F R) : R.card < 917858093797380 := by
  have h0 := Fast.done_zero B 6926819 16 8
  have h1 := h0.step (by norm_num) part_1
  have h2 := h1.step (by norm_num) part_2
  have h3 := h2.step (by norm_num) part_3
  have h4 := h3.step (by norm_num) part_4
  have h5 := h4.step (by norm_num) part_5
  have h6 := h5.step (by norm_num) part_6
  have h7 := h6.step (by norm_num) part_7
  have h8 := h7.step (by norm_num) part_8
  have h9 := h8.step (by norm_num) part_9
  have h10 := h9.step (by norm_num) part_10
  have h11 := h10.step (by norm_num) part_11
  have h12 := h11.step (by norm_num) part_12
  exact Fast.upper_bound_fast_core (by norm_num) (by norm_num) (by norm_num) (B := BC) h12 states fin core hF hR
end Fences.Data16

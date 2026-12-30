import Fences.UpperParts
import Fences.C13
import Fences.P13_1
import Fences.P13_2
import Fences.P13_3
import Fences.P13_4
import Fences.P13_5
import Fences.P13_6
import Fences.P13_7
import Fences.P13_8

/-! The upper bound for n = 13 from 8 parts. -/

namespace Fences.Data13
theorem upper {F : Finset (Finset Cell)} (hF : IsFence 13 F) {R : Finset Cell} (hR : IsRegion F R) : R.card < 229946898211 := by
  have h0 := reached_zero B 13 6
  have h1 := h0.step (by norm_num) part_1
  have h2 := h1.step (by norm_num) part_2
  have h3 := h2.step (by norm_num) part_3
  have h4 := h3.step (by norm_num) part_4
  have h5 := h4.step (by norm_num) part_5
  have h6 := h5.step (by norm_num) part_6
  have h7 := h6.step (by norm_num) part_7
  have h8 := h7.step (by norm_num) part_8
  exact upper_bound_parts (by norm_num) (by norm_num) (h8.congr (B' := BC) rfl rfl rfl rfl) ancestors fin core hF hR
end Fences.Data13

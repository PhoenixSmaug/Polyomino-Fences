import Fences.FastUpper
import Fences.C17
import Fences.H17_0
import Fences.H17_1
import Fences.H17_2
import Fences.H17_3
import Fences.H17_4
import Fences.H17_5
import Fences.H17_6

/-! The upper bound for n = 17 from 60 parts of the fast pass. -/

namespace Fences.Data17
theorem upper {F : Finset (Finset Cell)} (hF : IsFence 17 F) {R : Finset Cell} (hR : IsRegion F R) : R.card < 14627764259598026 := by
  have h0 := Fast.done_zero B 56221844774 17 9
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
  have h13 := h12.step (by norm_num) part_13
  have h14 := h13.step (by norm_num) part_14
  have h15 := h14.step (by norm_num) part_15
  have h16 := h15.step (by norm_num) part_16
  have h17 := h16.step (by norm_num) part_17
  have h18 := h17.step (by norm_num) part_18
  have h19 := h18.step (by norm_num) part_19
  have h20 := h19.step (by norm_num) part_20
  have h21 := h20.step (by norm_num) part_21
  have h22 := h21.step (by norm_num) part_22
  have h23 := h22.step (by norm_num) part_23
  have h24 := h23.step (by norm_num) part_24
  have h25 := h24.step (by norm_num) part_25
  have h26 := h25.step (by norm_num) part_26
  have h27 := h26.step (by norm_num) part_27
  have h28 := h27.step (by norm_num) part_28
  have h29 := h28.step (by norm_num) part_29
  have h30 := h29.step (by norm_num) part_30
  have h31 := h30.step (by norm_num) part_31
  have h32 := h31.step (by norm_num) part_32
  have h33 := h32.step (by norm_num) part_33
  have h34 := h33.step (by norm_num) part_34
  have h35 := h34.step (by norm_num) part_35
  have h36 := h35.step (by norm_num) part_36
  have h37 := h36.step (by norm_num) part_37
  have h38 := h37.step (by norm_num) part_38
  have h39 := h38.step (by norm_num) part_39
  have h40 := h39.step (by norm_num) part_40
  have h41 := h40.step (by norm_num) part_41
  have h42 := h41.step (by norm_num) part_42
  have h43 := h42.step (by norm_num) part_43
  have h44 := h43.step (by norm_num) part_44
  have h45 := h44.step (by norm_num) part_45
  have h46 := h45.step (by norm_num) part_46
  have h47 := h46.step (by norm_num) part_47
  have h48 := h47.step (by norm_num) part_48
  have h49 := h48.step (by norm_num) part_49
  have h50 := h49.step (by norm_num) part_50
  have h51 := h50.step (by norm_num) part_51
  have h52 := h51.step (by norm_num) part_52
  have h53 := h52.step (by norm_num) part_53
  have h54 := h53.step (by norm_num) part_54
  have h55 := h54.step (by norm_num) part_55
  have h56 := h55.step (by norm_num) part_56
  have h57 := h56.step (by norm_num) part_57
  have h58 := h57.step (by norm_num) part_58
  have h59 := h58.step (by norm_num) part_59
  have h60 := h59.step (by norm_num) part_60
  exact Fast.upper_bound_fast (by norm_num) (by norm_num) (by norm_num) h60 states fin (ord := Fast.ordF B a1) (fun i hi => by
    rw [core_len] at hi
    interval_cases i
    exacts [core_0, core_1, core_2, core_3, core_4, core_5, core_6]) hF hR
end Fences.Data17

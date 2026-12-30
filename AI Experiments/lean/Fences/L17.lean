import Fences.LayFinal
import Fences.K17

/-! The lower bound for n = 17 from 60 parts of the pass with placements and the arrangement. -/

namespace Fences.Data17
theorem lower : ∃ F, IsFence 17 F ∧ ∃ R, IsRegion F R ∧ R.card = 14627764259598025 := by
  have h0 := Lay.doneL_zero 17 9
  have h1 := h0.step (by norm_num) lay_1
  have h2 := h1.step (by norm_num) lay_2
  have h3 := h2.step (by norm_num) lay_3
  have h4 := h3.step (by norm_num) lay_4
  have h5 := h4.step (by norm_num) lay_5
  have h6 := h5.step (by norm_num) lay_6
  have h7 := h6.step (by norm_num) lay_7
  have h8 := h7.step (by norm_num) lay_8
  have h9 := h8.step (by norm_num) lay_9
  have h10 := h9.step (by norm_num) lay_10
  have h11 := h10.step (by norm_num) lay_11
  have h12 := h11.step (by norm_num) lay_12
  have h13 := h12.step (by norm_num) lay_13
  have h14 := h13.step (by norm_num) lay_14
  have h15 := h14.step (by norm_num) lay_15
  have h16 := h15.step (by norm_num) lay_16
  have h17 := h16.step (by norm_num) lay_17
  have h18 := h17.step (by norm_num) lay_18
  have h19 := h18.step (by norm_num) lay_19
  have h20 := h19.step (by norm_num) lay_20
  have h21 := h20.step (by norm_num) lay_21
  have h22 := h21.step (by norm_num) lay_22
  have h23 := h22.step (by norm_num) lay_23
  have h24 := h23.step (by norm_num) lay_24
  have h25 := h24.step (by norm_num) lay_25
  have h26 := h25.step (by norm_num) lay_26
  have h27 := h26.step (by norm_num) lay_27
  have h28 := h27.step (by norm_num) lay_28
  have h29 := h28.step (by norm_num) lay_29
  have h30 := h29.step (by norm_num) lay_30
  have h31 := h30.step (by norm_num) lay_31
  have h32 := h31.step (by norm_num) lay_32
  have h33 := h32.step (by norm_num) lay_33
  have h34 := h33.step (by norm_num) lay_34
  have h35 := h34.step (by norm_num) lay_35
  have h36 := h35.step (by norm_num) lay_36
  have h37 := h36.step (by norm_num) lay_37
  have h38 := h37.step (by norm_num) lay_38
  have h39 := h38.step (by norm_num) lay_39
  have h40 := h39.step (by norm_num) lay_40
  have h41 := h40.step (by norm_num) lay_41
  have h42 := h41.step (by norm_num) lay_42
  have h43 := h42.step (by norm_num) lay_43
  have h44 := h43.step (by norm_num) lay_44
  have h45 := h44.step (by norm_num) lay_45
  have h46 := h45.step (by norm_num) lay_46
  have h47 := h46.step (by norm_num) lay_47
  have h48 := h47.step (by norm_num) lay_48
  have h49 := h48.step (by norm_num) lay_49
  have h50 := h49.step (by norm_num) lay_50
  have h51 := h50.step (by norm_num) lay_51
  have h52 := h51.step (by norm_num) lay_52
  have h53 := h52.step (by norm_num) lay_53
  have h54 := h53.step (by norm_num) lay_54
  have h55 := h54.step (by norm_num) lay_55
  have h56 := h55.step (by norm_num) lay_56
  have h57 := h56.step (by norm_num) lay_57
  have h58 := h57.step (by norm_num) lay_58
  have h59 := h58.step (by norm_num) lay_59
  have h60 := h59.step (by norm_num) lay_60
  exact Lay.lower_bound_lay (by norm_num) (by norm_num) (by norm_num) (by norm_num) h60 lay_states lay_fin
end Fences.Data17

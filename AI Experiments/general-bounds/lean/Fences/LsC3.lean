import Fences.LsC2

/-! [Theorem 25.4]: comparison of the two densities, continuation, bounds -/

namespace Fences.LS
open Filter Topology MeasureTheory ComplexConjugate
open Complex (I)

theorem exp_sq_bound {t : ℝ} (ht : 0 ≤ t) : t ^ 2 * Real.exp (-t) ≤ 2 := by
  have h := Real.pow_div_factorial_le_exp t ht 2
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  norm_num [Nat.factorial] at h; linarith

theorem hk_small {s : ℝ} (hs : 0 < s) (x : ℂ) : ‖x‖ ^ 4 * hk s x ≤ 32 * s ^ 2 := by
  have h := exp_sq_bound (t := ‖x‖ ^ 2 / (4 * s)) (by positivity)
  unfold hk
  have : ‖x‖ ^ 4 = 16 * s ^ 2 * (‖x‖ ^ 2 / (4 * s)) ^ 2 := by field_simp; ring
  rw [this]; nlinarith [sq_nonneg s, pow_pos hs 2]

/-- the superposition converges away from 0 -/
theorem Wa_conv {a : ℝ} (ha : 0 < a) {x : ℂ} (hx : x ≠ 0) : IntegrableOn (fun s => Wa a s * hk s x) (Set.Ioi 0) := by
  have hG := Real.Gamma_pos_of_pos ha
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hpi := Real.pi_pos
  refine (((gam_int (e := a) (by linarith) one_pos).const_mul (32 / ‖x‖ ^ 4 / (4 * Real.pi * Real.Gamma a)))).mono' ((Wa_meas a).mul (by unfold hk; fun_prop)).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ?_))
  have hs : 0 < s := hs
  have h1 := hk_small hs x
  have h2 : hk s x ≤ 32 / ‖x‖ ^ 4 * s ^ 2 := by rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
  have h3 := hk_pos s x
  have h4 : 0 ≤ Wa a s := by unfold Wa; positivity
  rw [Real.norm_of_nonneg (mul_nonneg h4 h3.le)]
  refine (mul_le_mul_of_nonneg_left h2 h4).trans (le_of_eq ?_)
  unfold Wa
  have : s ^ a = s ^ (a - 2) * s ^ 2 := by rw [← Real.rpow_natCast, ← Real.rpow_add hs]; norm_num
  rw [this, one_mul]; ring

theorem W4_conv {x : ℂ} (hx : x ≠ 0) : IntegrableOn (fun s => W4 s * hk s x) (Set.Ioi 0) := by
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hpi := Real.pi_pos
  refine (((gam_int (e := 1) (c := 4) (by linarith) (by norm_num)).const_mul (32 / ‖x‖ ^ 4 / (1536 * Real.pi)))).mono' (W4_meas.mul (by unfold hk; fun_prop)).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ?_))
  have hs : 0 < s := hs
  have h1 := hk_small hs x
  have h2 : hk s x ≤ 32 / ‖x‖ ^ 4 * s ^ 2 := by rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
  have h3 := hk_pos s x
  have h4 : 0 ≤ W4 s := by unfold W4; positivity
  rw [Real.norm_of_nonneg (mul_nonneg h4 h3.le)]
  refine (mul_le_mul_of_nonneg_left h2 h4).trans (le_of_eq ?_)
  unfold W4
  rw [Real.rpow_neg_one, Real.rpow_one]; field_simp

/-- lower bound for the first density -/
theorem Wa_lower {a : ℝ} (ha : 0 < a) : ∃ c > 0, ∀ x : ℂ, x ≠ 0 → c * Real.exp (-(‖x‖ ^ 2 / 4)) ≤ sup (Wa a) x := by
  have hG := Real.Gamma_pos_of_pos ha
  have hpi := Real.pi_pos
  set c := Real.exp (-2) * min 1 (2 ^ (a - 2)) / (4 * Real.pi * Real.Gamma a) with hc
  have hc0 : 0 < c := by have : (0 : ℝ) < min 1 (2 ^ (a - 2)) := lt_min one_pos (by positivity)
                         positivity
  refine ⟨c, hc0, fun x hx => ?_⟩
  have hsub : Set.Icc (1 : ℝ) 2 ⊆ Set.Ioi 0 := fun s hs => lt_of_lt_of_le one_pos hs.1
  have hnn : ∀ s ∈ Set.Ioi (0 : ℝ), 0 ≤ Wa a s * hk s x := fun s hs => by
    have hs : 0 < s := hs
    have := hk_pos s x; unfold Wa; positivity
  have h1 : ∫ s in Set.Icc (1 : ℝ) 2, Wa a s * hk s x ≤ sup (Wa a) x :=
    setIntegral_mono_set (Wa_conv ha hx) ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hnn)) (Eventually.of_forall hsub)
  refine le_trans ?_ h1
  have h2 : ∫ _s in Set.Icc (1 : ℝ) 2, c * Real.exp (-(‖x‖ ^ 2 / 4)) = c * Real.exp (-(‖x‖ ^ 2 / 4)) := by
    rw [setIntegral_const]; simp; norm_num
  rw [← h2]
  refine setIntegral_mono_on (integrableOn_const (by simp)) ((Wa_conv ha hx).mono_set hsub) measurableSet_Icc fun s hs => ?_
  have hs0 : 0 < s := hsub hs
  have b1 : Real.exp (-(‖x‖ ^ 2 / 4)) ≤ hk s x := by
    unfold hk; refine Real.exp_le_exp.2 (neg_le_neg ?_)
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith [hs.1])
  have b2 : min 1 ((2 : ℝ) ^ (a - 2)) ≤ s ^ (a - 2) := by
    rcases le_total 0 (a - 2) with h | h
    · exact (min_le_left _ _).trans (Real.one_le_rpow hs.1 h)
    · exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos hs0 hs.2 h)
  have b3 : Real.exp (-2) ≤ Real.exp (-s) := Real.exp_le_exp.2 (by linarith [hs.2])
  have b4 : c ≤ Wa a s := by
    rw [hc]; unfold Wa; rw [mul_comm (s ^ (a - 2))]
    have : (0 : ℝ) < min 1 (2 ^ (a - 2)) := lt_min one_pos (by positivity)
    gcongr
  exact mul_le_mul b4 b1 (Real.exp_pos _).le (hc0.le.trans b4)

/-- the second density is smaller than a multiple of the first -/
theorem W4_le {a : ℝ} (ha : 0 < a) : ∃ C > 0, ∀ x : ℂ, x ≠ 0 → ‖x‖ ^ 4 * sup W4 x ≤ C * sup (Wa a) x := by
  have hG := Real.Gamma_pos_of_pos ha
  have hpi := Real.pi_pos
  obtain ⟨c, hc0, hc⟩ := Wa_lower ha
  set k := ⌈|3 - a|⌉₊ with hk'
  set G := 4 * Real.pi * Real.Gamma a with hGG
  have hG0 : 0 < G := by positivity
  set C1 := 32 * k.factorial * G with hC1
  refine ⟨32 / c + C1, by positivity, fun x hx => ?_⟩
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  -- substitution `s = σ/2`
  have h1 : sup W4 x = (1 / 2) * ∫ σ in Set.Ioi (0 : ℝ), W4 (1 / 2 * σ) * hk (1 / 2 * σ) x := by
    have := integral_comp_mul_left_Ioi (fun s => W4 s * hk s x) 0 (show (0 : ℝ) < 1 / 2 by norm_num)
    rw [mul_zero, smul_eq_mul] at this
    rw [this]; unfold sup; norm_num; ring
  -- pointwise estimate
  have h2 : ∀ σ ∈ Set.Ioi (0 : ℝ), ‖x‖ ^ 4 * (1 / 2 * (W4 (1 / 2 * σ) * hk (1 / 2 * σ) x)) ≤ (Set.Ioc (0 : ℝ) 1).indicator (fun _ => 32 * Real.exp (-(‖x‖ ^ 2 / 4))) σ + C1 * (Wa a σ * hk σ x) := by
    intro σ hσ
    have hσ : 0 < σ := hσ
    have e1 : hk (1 / 2 * σ) x = hk σ x * hk σ x := by unfold hk; rw [← Real.exp_add]; congr 1; field_simp; ring
    have e2 : W4 (1 / 2 * σ) = 2 * σ⁻¹ * Real.exp (-(2 * σ)) / (1536 * Real.pi) := by
      unfold W4; rw [Real.rpow_neg_one]; congr 2
      · field_simp
      · congr 1; ring
    have hq := hk_pos σ x
    have b1 := hk_small hσ x
    have hd : 1 ≤ 1536 * Real.pi := by linarith [Real.pi_gt_three]
    have b2 : ‖x‖ ^ 4 * (1 / 2 * (W4 (1 / 2 * σ) * hk (1 / 2 * σ) x)) ≤ 32 * σ * Real.exp (-(2 * σ)) * hk σ x := by
      rw [e1, e2]
      calc _ = (‖x‖ ^ 4 * hk σ x) * (σ⁻¹ * Real.exp (-(2 * σ)) * hk σ x) / (1536 * Real.pi) := by ring
        _ ≤ (‖x‖ ^ 4 * hk σ x) * (σ⁻¹ * Real.exp (-(2 * σ)) * hk σ x) := div_le_self (by positivity) hd
        _ ≤ (32 * σ ^ 2) * (σ⁻¹ * Real.exp (-(2 * σ)) * hk σ x) := by gcongr
        _ = _ := by field_simp
    have hWn : 0 ≤ Wa a σ := by unfold Wa; positivity
    refine b2.trans ?_
    rcases le_or_gt σ 1 with h | h
    · rw [Set.indicator_of_mem (show σ ∈ Set.Ioc (0 : ℝ) 1 from ⟨hσ, h⟩)]
      have b3 : hk σ x ≤ Real.exp (-(‖x‖ ^ 2 / 4)) := by
        unfold hk; refine Real.exp_le_exp.2 (neg_le_neg ?_)
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      have b4 : Real.exp (-(2 * σ)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      have b5 : 0 ≤ C1 * (Wa a σ * hk σ x) := by positivity
      have b6 : 32 * σ * Real.exp (-(2 * σ)) * hk σ x ≤ 32 * 1 * 1 * Real.exp (-(‖x‖ ^ 2 / 4)) := by gcongr
      linarith
    · rw [Set.indicator_of_notMem (fun h' : σ ∈ Set.Ioc (0 : ℝ) 1 => absurd h'.2 (not_le.2 h)), zero_add]
      have b3 : σ ^ (3 - a) ≤ k.factorial * Real.exp σ := by
        have p1 : σ ^ (3 - a) ≤ σ ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le h.le ((le_abs_self _).trans (Nat.le_ceil _))
        have p2 := Real.pow_div_factorial_le_exp σ hσ.le k
        rw [Real.rpow_natCast] at p1
        rw [div_le_iff₀ (by exact_mod_cast k.factorial_pos)] at p2; linarith
      have b4 : σ = σ ^ (3 - a) * σ ^ (a - 2) := by rw [← Real.rpow_add hσ]; norm_num
      have b5 : σ * Real.exp (-(2 * σ)) ≤ k.factorial * (σ ^ (a - 2) * Real.exp (-σ)) := by
        have b6 : Real.exp (-(2 * σ)) = Real.exp (-σ) * Real.exp (-σ) := by rw [← Real.exp_add]; congr 1; ring
        have b7 : Real.exp σ * Real.exp (-σ) = 1 := by rw [← Real.exp_add]; simp
        calc σ * Real.exp (-(2 * σ)) = σ ^ (3 - a) * σ ^ (a - 2) * (Real.exp (-σ) * Real.exp (-σ)) := by rw [← b4, b6]
          _ ≤ (k.factorial * Real.exp σ) * σ ^ (a - 2) * (Real.exp (-σ) * Real.exp (-σ)) := by gcongr
          _ = k.factorial * (σ ^ (a - 2) * Real.exp (-σ)) * (Real.exp σ * Real.exp (-σ)) := by ring
          _ = _ := by rw [b7, mul_one]
      calc _ = 32 * (σ * Real.exp (-(2 * σ))) * hk σ x := by ring
        _ ≤ 32 * (k.factorial * (σ ^ (a - 2) * Real.exp (-σ))) * hk σ x := by gcongr
        _ = _ := by rw [hC1]; unfold Wa; rw [← hGG]; field_simp
  have hI1 : IntegrableOn ((Set.Ioc (0 : ℝ) 1).indicator fun _ => 32 * Real.exp (-(‖x‖ ^ 2 / 4))) (Set.Ioi 0) :=
    ((integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const (by simp))).integrableOn
  have hI2 := (Wa_conv ha hx).const_mul C1
  have hI0 : IntegrableOn (fun σ => ‖x‖ ^ 4 * (1 / 2 * (W4 (1 / 2 * σ) * hk (1 / 2 * σ) x))) (Set.Ioi 0) := by
    have := (integrableOn_Ioi_comp_mul_left_iff (fun s => W4 s * hk s x) 0 (show (0 : ℝ) < 1 / 2 by norm_num)).2 (by rw [mul_zero]; exact W4_conv hx)
    exact (this.const_mul _).const_mul _
  have h3 := setIntegral_mono_on hI0 (hI1.add hI2) measurableSet_Ioi h2
  rw [integral_const_mul, integral_const_mul, ← h1] at h3
  refine h3.trans ?_
  have h4 : ∫ σ in Set.Ioi (0 : ℝ), ((Set.Ioc (0 : ℝ) 1).indicator (fun _ => 32 * Real.exp (-(‖x‖ ^ 2 / 4))) σ + C1 * (Wa a σ * hk σ x)) =
      32 * Real.exp (-(‖x‖ ^ 2 / 4)) + C1 * sup (Wa a) x := by
    rw [integral_add hI1 hI2, integral_const_mul]
    congr 1
    rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.2 (fun s hs => hs.1), setIntegral_const]; simp
  refine (le_of_eq h4).trans ?_
  have h5 := hc x hx
  have h6 : 32 * Real.exp (-(‖x‖ ^ 2 / 4)) ≤ 32 / c * sup (Wa a) x := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc0]; nlinarith
  linarith

end Fences.LS

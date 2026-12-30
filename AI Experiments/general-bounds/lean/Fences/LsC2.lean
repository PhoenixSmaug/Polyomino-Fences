import Fences.LsC1

/-! Superpositions of Gauss functions: Fourier transforms, and the positive density of [Theorem 25.4] -/

namespace Fences.LS
open Filter Topology MeasureTheory ComplexConjugate
open Complex (I)

/-- absolute moments of the Gauss function -/
noncomputable def Mn (n : ℕ) : ℝ := ∫ y : ℂ, ‖y‖ ^ n * hk 1 y

theorem hk_cont (s : ℝ) : Continuous (hk s) := by unfold hk; fun_prop

theorem mom_int (n : ℕ) {s : ℝ} (hs : 0 < s) : Integrable fun x : ℂ => ‖x‖ ^ n * hk s x := by
  refine ((exp_hk_int hs zero_le_one).const_mul (n.factorial : ℝ)).mono' (Continuous.aestronglyMeasurable (by have := hk_cont s; fun_prop)) (Eventually.of_forall fun x => ?_)
  have h1 := Real.pow_div_factorial_le_exp ‖x‖ (norm_nonneg _) n
  rw [div_le_iff₀ (by exact_mod_cast n.factorial_pos)] at h1
  have h2 := hk_pos s x
  rw [Real.norm_of_nonneg (by positivity), one_mul, ← mul_assoc, mul_comm (n.factorial : ℝ)]
  exact mul_le_mul_of_nonneg_right h1 h2.le

theorem mom_scale (n : ℕ) {s : ℝ} (hs : 0 < s) : ∫ x : ℂ, ‖x‖ ^ n * hk s x = s ^ ((n : ℝ) / 2 + 1) * Mn n := by
  have h1 := Measure.integral_comp_smul (μ := (volume : Measure ℂ)) (fun x : ℂ => ‖x‖ ^ n * hk s x) (Real.sqrt s)
  have hq : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
  rw [Complex.finrank_real_complex, abs_of_nonneg (by positivity), Real.sq_sqrt hs.le, smul_eq_mul] at h1
  have h2 : ∀ y : ℂ, ‖Real.sqrt s • y‖ ^ n * hk s (Real.sqrt s • y) = Real.sqrt s ^ n * (‖y‖ ^ n * hk 1 y) := fun y => by
    unfold hk
    rw [norm_smul, Real.norm_of_nonneg hq.le, mul_pow, mul_pow, Real.sq_sqrt hs.le, mul_assoc]
    congr 3; field_simp
  simp only [h2] at h1
  rw [integral_const_mul] at h1
  have h3 : ∫ x : ℂ, ‖x‖ ^ n * hk s x = s * (Real.sqrt s ^ n * Mn n) := by
    show _ = s * (Real.sqrt s ^ n * ∫ y : ℂ, ‖y‖ ^ n * hk 1 y)
    rw [h1]; field_simp
  rw [h3, Real.rpow_add hs, Real.rpow_one, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hs.le]
  rw [show 1 / 2 * (n : ℝ) = n / 2 by ring]; ring

/-- the superposition with the weight `W` -/
noncomputable def sup (W : ℝ → ℝ) (x : ℂ) : ℝ := ∫ s in Set.Ioi (0 : ℝ), W s * hk s x

theorem sup_norm (W : ℝ → ℝ) {x y : ℂ} (h : ‖x‖ = ‖y‖) : sup W x = sup W y := by unfold sup hk; rw [h]

theorem ker_int (n : ℕ) {W : ℝ → ℝ} (hW : Measurable W) (hWi : IntegrableOn (fun s => |W s| * s ^ ((n : ℝ) / 2 + 1)) (Set.Ioi 0)) (p : ℂ) :
    Integrable (fun z : ℝ × ℂ => (W z.1 : ℂ) * (z.2 ^ n * (Complex.exp (-(I * ip p z.2)) * hk z.1 z.2))) ((volume.restrict (Set.Ioi 0)).prod volume) := by
  have hE : ∀ x : ℂ, ‖Complex.exp (-(I * ip p x))‖ = 1 := fun x => by
    rw [show (-(I * ip p x) : ℂ) = ((-ip p x : ℝ) : ℂ) * I by push_cast; ring]; exact Complex.norm_exp_ofReal_mul_I _
  have hn : ∀ (s : ℝ) (x : ℂ), ‖(W s : ℂ) * (x ^ n * (Complex.exp (-(I * ip p x)) * hk s x))‖ = |W s| * (‖x‖ ^ n * hk s x) := fun s x => by
    rw [norm_mul, norm_mul, norm_mul, hE, one_mul, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (hk_pos _ _).le, Real.norm_eq_abs]
  have hm : Measurable fun z : ℝ × ℂ => (W z.1 : ℂ) * (z.2 ^ n * (Complex.exp (-(I * ip p z.2)) * hk z.1 z.2)) := by
    unfold hk ip; fun_prop
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  constructor
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ?_)
    refine ((mom_int n hs).const_mul |W s|).mono' (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    exact (hn s x).le
  · simp only [hn]
    refine (hWi.mul_const (Mn n)).congr ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ?_))
    simp only; rw [integral_const_mul, mom_scale n hs]; ring

/-- the Fourier transform of `xⁿ` times a superposition -/
theorem sup_FT (n : ℕ) {W : ℝ → ℝ} (hW : Measurable W) (hWi : IntegrableOn (fun s => |W s| * s ^ ((n : ℝ) / 2 + 1)) (Set.Ioi 0)) (p : ℂ) :
    Integrable (fun x : ℂ => x ^ n * (Complex.exp (-(I * ip p x)) * sup W x)) ∧
    ∫ x : ℂ, x ^ n * (Complex.exp (-(I * ip p x)) * sup W x) =
      ∫ s in Set.Ioi (0 : ℝ), (W s : ℂ) * (4 * Real.pi * s * Complex.exp (-(s * ‖p‖ ^ 2 : ℝ)) * (-(2 * I * s) * p) ^ n) := by
  have hi := ker_int n hW hWi p
  have e : ∀ x : ℂ, ∫ s in Set.Ioi (0 : ℝ), (W s : ℂ) * (x ^ n * (Complex.exp (-(I * ip p x)) * hk s x)) = x ^ n * (Complex.exp (-(I * ip p x)) * sup W x) := fun x => by
    unfold sup
    rw [← integral_complex_ofReal, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    simp only; push_cast; ring
  constructor
  · exact hi.integral_prod_right.congr (Eventually.of_forall e)
  · rw [← integral_congr_ae (Eventually.of_forall e)]
    have := integral_integral_swap (μ := volume.restrict (Set.Ioi (0 : ℝ))) (ν := (volume : Measure ℂ))
      (f := fun s x => (W s : ℂ) * (x ^ n * (Complex.exp (-(I * ip p x)) * hk s x))) hi
    rw [← this]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    rw [integral_const_mul, hecke hs]

/-! ### the two densities -/

noncomputable def Wa (a s : ℝ) : ℝ := s ^ (a - 2) * Real.exp (-s) / (4 * Real.pi * Real.Gamma a)
noncomputable def W4 (s : ℝ) : ℝ := s ^ (-1 : ℝ) * Real.exp (-(4 * s)) / (1536 * Real.pi)

theorem Wa_meas (a : ℝ) : Measurable (Wa a) := by unfold Wa; fun_prop
theorem W4_meas : Measurable W4 := by unfold W4; fun_prop

theorem gam_int {e c : ℝ} (he : -1 < e) (hc : 0 < c) : IntegrableOn (fun s : ℝ => s ^ e * Real.exp (-(c * s))) (Set.Ioi 0) := by
  have := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := e) (b := c) he one_pos hc
  simpa only [Real.rpow_one, neg_mul] using this

theorem Wa_int {a : ℝ} (ha : 0 < a) : IntegrableOn (fun s => |Wa a s| * s ^ (((0 : ℕ) : ℝ) / 2 + 1)) (Set.Ioi 0) := by
  have hG := Real.Gamma_pos_of_pos ha
  refine ((gam_int (e := a - 1) (by linarith) one_pos).div_const (4 * Real.pi * Real.Gamma a)).congr ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ?_))
  have hs : 0 < s := hs
  have : 0 ≤ Wa a s := by unfold Wa; have := Real.pi_pos; positivity
  simp only
  rw [abs_of_nonneg this, Wa, show a - 1 = (a - 2) + 1 by ring, Real.rpow_add hs, one_mul]; norm_num; ring

theorem W4_int : IntegrableOn (fun s => |W4 s| * s ^ (((4 : ℕ) : ℝ) / 2 + 1)) (Set.Ioi 0) := by
  refine ((gam_int (e := 2) (c := 4) (by norm_num) (by norm_num)).div_const (1536 * Real.pi)).congr ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ?_))
  have hs : 0 < s := hs
  have : 0 ≤ W4 s := by unfold W4; have := Real.pi_pos; positivity
  simp only
  rw [abs_of_nonneg this, W4, show (2 : ℝ) = -1 + (((4 : ℕ) : ℝ) / 2 + 1) by norm_num, Real.rpow_add hs]; norm_num; ring

theorem FT_a {a : ℝ} (ha : 0 < a) (p : ℂ) : Integrable (fun x : ℂ => Complex.exp (-(I * ip p x)) * sup (Wa a) x) ∧
    ∫ x : ℂ, Complex.exp (-(I * ip p x)) * sup (Wa a) x = (((1 + ‖p‖ ^ 2) ^ (-a) : ℝ) : ℂ) := by
  have h := sup_FT 0 (Wa_meas a) (Wa_int ha) p
  simp only [pow_zero, one_mul, mul_one] at h
  refine ⟨h.1, h.2.trans ?_⟩
  have hG := Real.Gamma_pos_of_pos ha
  have hc : 0 < 1 + ‖p‖ ^ 2 := by positivity
  have h3 := Real.integral_rpow_mul_exp_neg_mul_Ioi ha hc
  have e : ∀ s ∈ Set.Ioi (0 : ℝ), (Wa a s : ℂ) * (4 * Real.pi * s * Complex.exp (-(s * ‖p‖ ^ 2 : ℝ))) = (((Real.Gamma a)⁻¹ * (s ^ (a - 1) * Real.exp (-((1 + ‖p‖ ^ 2) * s))) : ℝ) : ℂ) := fun s hs => by
    have hs : 0 < s := hs
    have h1 : Real.exp (-((1 + ‖p‖ ^ 2) * s)) = Real.exp (-s) * Real.exp (-(s * ‖p‖ ^ 2)) := by rw [← Real.exp_add]; congr 1; ring
    rw [h1, Wa, show a - 1 = (a - 2) + 1 by ring, Real.rpow_add hs, Real.rpow_one, ← Complex.ofReal_neg, ← Complex.ofReal_exp]
    have := Real.pi_pos
    norm_cast; field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi e, integral_complex_ofReal, integral_const_mul, h3, one_div, Real.inv_rpow hc.le, ← Real.rpow_neg hc.le]
  norm_cast; field_simp

theorem FT_4 (p : ℂ) : Integrable (fun x : ℂ => x ^ 4 * (Complex.exp (-(I * ip p x)) * sup W4 x)) ∧
    ∫ x : ℂ, x ^ 4 * (Complex.exp (-(I * ip p x)) * sup W4 x) = p ^ 4 * (((4 + ‖p‖ ^ 2) ^ (-5 : ℝ) : ℝ) : ℂ) := by
  have h := sup_FT 4 W4_meas W4_int p
  refine ⟨h.1, h.2.trans ?_⟩
  have hc : 0 < 4 + ‖p‖ ^ 2 := by positivity
  have h3 := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 5) (by norm_num) hc
  have hG : Real.Gamma 5 = 24 := by
    rw [show (5 : ℝ) = ((4 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num [Nat.factorial]
  have e : ∀ s ∈ Set.Ioi (0 : ℝ), (W4 s : ℂ) * (4 * Real.pi * s * Complex.exp (-(s * ‖p‖ ^ 2 : ℝ)) * (-(2 * I * s) * p) ^ 4) =
      p ^ 4 * (((24 : ℝ)⁻¹ * (s ^ ((5 : ℝ) - 1) * Real.exp (-((4 + ‖p‖ ^ 2) * s))) : ℝ) : ℂ) := fun s hs => by
    have hs : 0 < s := hs
    have h1 : Real.exp (-((4 + ‖p‖ ^ 2) * s)) = Real.exp (-(4 * s)) * Real.exp (-(s * ‖p‖ ^ 2)) := by rw [← Real.exp_add]; congr 1; ring
    have h2 : (-(2 * I * s) * p) ^ 4 = ((16 * s ^ 4 : ℝ) : ℂ) * p ^ 4 := by
      have : I ^ 4 = 1 := Complex.I_pow_four
      push_cast; linear_combination (16 * (s : ℂ) ^ 4 * p ^ 4) * this
    have h4 : s ^ ((5 : ℝ) - 1) = s ^ 4 := by rw [show (5 : ℝ) - 1 = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [h1, h2, h4, W4, Real.rpow_neg_one, ← Complex.ofReal_neg, ← Complex.ofReal_exp]
    have := Real.pi_pos
    push_cast
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast this.ne'
    have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    field_simp; ring
  rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul, integral_complex_ofReal, integral_const_mul, h3, hG, one_div, Real.inv_rpow hc.le, ← Real.rpow_neg hc.le]
  norm_cast; field_simp

end Fences.LS

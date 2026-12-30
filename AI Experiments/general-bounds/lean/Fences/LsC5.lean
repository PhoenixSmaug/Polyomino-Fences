import Fences.LsC4

/-! [Proposition 24.3] and the control of the propagator -/

namespace Fences.LS
open Filter Topology MeasureTheory ComplexConjugate
open Complex (I)

noncomputable def W1 (s : ℝ) : ℝ := Real.pi / (2 * s ^ 2) * Real.exp (-s)
noncomputable def Wp (s : ℝ) : ℝ := Real.pi / s * Real.exp (-s)
theorem W1_meas : Measurable W1 := by unfold W1; fun_prop
theorem Wp_meas : Measurable Wp := by unfold Wp; fun_prop

theorem dC_eq (x : ℂ) : dC x = -(conj x * sup W1 x) := by
  have e : sup W1 x = ∫ s in Set.Ioi (0 : ℝ), Real.pi / (2 * s ^ 2) * Real.exp (-s - ‖x‖ ^ 2 / (4 * s)) := by
    unfold sup
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
    simp only [W1, hk]; rw [mul_assoc, ← Real.exp_add, sub_eq_add_neg]
  rw [e, dC, neg_mul]
theorem prop_eq : prop = sup Wp := by
  funext x; unfold prop sup
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
  simp only [Wp, hk]; rw [mul_assoc, ← Real.exp_add, sub_eq_add_neg]

theorem W1_int : IntegrableOn (fun s => |W1 s| * s ^ (((1 : ℕ) : ℝ) / 2 + 1)) (Set.Ioi 0) := by
  refine ((gam_int (e := -(1 / 2)) (c := 1) (by norm_num) one_pos).const_mul (Real.pi / 2)).congr ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ?_))
  have hs : 0 < s := hs
  have hpi := Real.pi_pos
  have : 0 ≤ W1 s := by unfold W1; positivity
  simp only
  have e : s ^ (((1 : ℕ) : ℝ) / 2 + 1) = s ^ (-(1 / 2) : ℝ) * s ^ 2 := by rw [← Real.rpow_natCast, ← Real.rpow_add hs]; norm_num
  rw [abs_of_nonneg this, W1, e, one_mul]; field_simp

theorem Wp_int : IntegrableOn (fun s => |Wp s| * s ^ (((0 : ℕ) : ℝ) / 2 + 1)) (Set.Ioi 0) := by
  refine ((gam_int (e := 0) (c := 1) (by norm_num) one_pos).const_mul Real.pi).congr ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ?_))
  have hs : 0 < s := hs
  have hpi := Real.pi_pos
  have : 0 ≤ Wp s := by unfold Wp; positivity
  simp only
  rw [abs_of_nonneg this, Wp]; norm_num; field_simp

/-- the propagator in Fourier space -/
theorem prop_FT (p : ℂ) : Integrable (fun x : ℂ => Complex.exp (-(I * ip p x)) * prop x) ∧ ∫ x : ℂ, Complex.exp (-(I * ip p x)) * prop x = 4 * Real.pi ^ 2 / (‖p‖ ^ 2 + 1) := by
  have h := sup_FT 0 Wp_meas Wp_int p
  simp only [pow_zero, one_mul, mul_one] at h
  rw [prop_eq]
  refine ⟨h.1, h.2.trans ?_⟩
  have hc : 0 < 1 + ‖p‖ ^ 2 := by positivity
  have e : ∀ s ∈ Set.Ioi (0 : ℝ), (Wp s : ℂ) * (4 * Real.pi * s * Complex.exp (-(s * ‖p‖ ^ 2 : ℝ))) = ((4 * Real.pi ^ 2 * Real.exp (-(1 + ‖p‖ ^ 2) * s) : ℝ) : ℂ) := fun s hs => by
    have hs : 0 < s := hs
    have h1 : Real.exp (-(1 + ‖p‖ ^ 2) * s) = Real.exp (-s) * Real.exp (-(s * ‖p‖ ^ 2)) := by rw [← Real.exp_add]; congr 1; ring
    rw [h1, Wp, ← Complex.ofReal_neg, ← Complex.ofReal_exp]
    norm_cast; field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi e, integral_complex_ofReal, integral_const_mul, integral_exp_mul_Ioi (by linarith)]
  simp only [mul_zero, Real.exp_zero]
  push_cast; rw [neg_div_neg_eq, add_comm]; ring

/-- decay and boundedness away from 0 -/
theorem dC_bound {ρ : ℝ} (hρ : 0 < ρ) {x : ℂ} (hx : ρ ≤ ‖x‖) : ‖dC x‖ ≤ 16 * Real.pi / ρ ^ 3 := by
  have hn : 0 < ‖x‖ := hρ.trans_le hx
  have hpi := Real.pi_pos
  rw [dC_eq, norm_neg, norm_mul, Complex.norm_conj, Complex.norm_real]
  have h1 : ‖sup W1 x‖ ≤ ∫ s in Set.Ioi (0 : ℝ), 16 * Real.pi / ‖x‖ ^ 4 * Real.exp (-1 * s) := by
    refine norm_integral_le_of_norm_le ((integrableOn_exp_mul_Ioi (by norm_num) 0).const_mul _) ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ?_))
    have hs : 0 < s := hs
    have h2 := hk_small hs x
    have h3 : hk s x ≤ 32 / ‖x‖ ^ 4 * s ^ 2 := by rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
    have h4 : 0 ≤ W1 s := by unfold W1; positivity
    rw [Real.norm_of_nonneg (mul_nonneg h4 (hk_pos _ _).le)]
    refine (mul_le_mul_of_nonneg_left h3 h4).trans (le_of_eq ?_)
    unfold W1; rw [neg_one_mul]; field_simp; ring
  rw [integral_const_mul, integral_exp_mul_Ioi (by norm_num)] at h1
  norm_num at h1
  calc _ ≤ ‖x‖ * (16 * Real.pi / ‖x‖ ^ 4) := by gcongr; simpa using h1
    _ = 16 * Real.pi / ‖x‖ ^ 3 := by field_simp
    _ ≤ _ := by gcongr

/-- the Fourier transform of `∂C` -/
theorem dC_FT (p : ℂ) : Integrable (fun x : ℂ => Complex.exp (-(I * ip p x)) * dC x) ∧ ∫ x : ℂ, Complex.exp (-(I * ip p x)) * dC x = 4 * Real.pi ^ 2 * I * conj p / (1 + ‖p‖ ^ 2) := by
  have h := sup_FT 1 W1_meas W1_int (-p)
  simp only [pow_one] at h
  have hc : 0 < 1 + ‖p‖ ^ 2 := by positivity
  have hv : ∫ s in Set.Ioi (0 : ℝ), (W1 s : ℂ) * (4 * Real.pi * s * Complex.exp (-(s * ‖-p‖ ^ 2 : ℝ)) * (-(2 * I * s) * -p)) = 4 * Real.pi ^ 2 * I * p / (1 + ‖p‖ ^ 2) := by
    have e : ∀ s ∈ Set.Ioi (0 : ℝ), (W1 s : ℂ) * (4 * Real.pi * s * Complex.exp (-(s * ‖-p‖ ^ 2 : ℝ)) * (-(2 * I * s) * -p)) = I * p * ((4 * Real.pi ^ 2 * Real.exp (-(1 + ‖p‖ ^ 2) * s) : ℝ) : ℂ) := fun s hs => by
      have hs : 0 < s := hs
      have h1 : Real.exp (-(1 + ‖p‖ ^ 2) * s) = Real.exp (-s) * Real.exp (-(s * ‖p‖ ^ 2)) := by rw [← Real.exp_add]; congr 1; ring
      have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
      rw [h1, W1, norm_neg, ← Complex.ofReal_neg, ← Complex.ofReal_exp]
      push_cast; field_simp
    rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul, integral_complex_ofReal, integral_const_mul, integral_exp_mul_Ioi (by linarith)]
    simp only [mul_zero, Real.exp_zero]
    push_cast; rw [neg_div_neg_eq]; ring
  have e : ∀ x : ℂ, Complex.exp (-(I * ip p x)) * dC x = -conj (x * (Complex.exp (-(I * ip (-p) x)) * sup W1 x)) := fun x => by
    have e1 : conj (Complex.exp (-(I * ip (-p) x))) = Complex.exp (-(I * ip p x)) := by
      rw [← Complex.exp_conj]; congr 1; simp [ip]; ring
    rw [map_mul, map_mul, e1, Complex.conj_ofReal, dC_eq]; ring
  have i3 : Integrable (fun x : ℂ => conj (x * (Complex.exp (-(I * ip (-p) x)) * sup W1 x))) := Complex.conjCLE.toContinuousLinearMap.integrable_comp h.1
  constructor
  · rw [show (fun x : ℂ => Complex.exp (-(I * ip p x)) * dC x) = _ from funext e]; exact i3.neg
  · rw [integral_congr_ae (Eventually.of_forall e), integral_neg, integral_conj, h.2, hv]
    have h4 : conj (4 : ℂ) = 4 := Complex.conj_ofNat 4
    simp [h4]; ring

theorem dC_int : Integrable dC := by
  have := (dC_FT 0).1
  simpa [ip] using this

/-! ### symmetries -/

theorem dC_rot {c : ℂ} (hc : ‖c‖ = 1) (x : ℂ) : dC (c * x) = conj c * dC x := by
  rw [dC_eq, dC_eq, map_mul, sup_norm W1 (show ‖c * x‖ = ‖x‖ by rw [norm_mul, hc, one_mul])]; ring
theorem dC_conj (x : ℂ) : dC (conj x) = conj (dC x) := by
  rw [dC_eq, dC_eq, sup_norm W1 (Complex.norm_conj x)]; simp

theorem rot_integral {c : ℂ} (hc : ‖c‖ = 1) (f : ℂ → ℂ) : ∫ u, f (c * u) = ∫ u, f u := by
  have hm : c ∈ Submonoid.unitSphere ℂ := by simpa [Submonoid.unitSphere] using hc
  have := (rotation ⟨c, hm⟩).measurePreserving.integral_comp (rotation ⟨c, hm⟩).toHomeomorph.measurableEmbedding f
  exact this

theorem Iv_rot {c : ℂ} (hc : ‖c‖ = 1) (x : Fin 4 → ℂ) : Iv (fun i => c * x i) = conj c ^ 4 * Iv x := by
  unfold Iv
  rw [← rot_integral hc, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [← mul_sub, dC_rot hc, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem Iv_conj (x : Fin 4 → ℂ) : Iv (fun i => conj (x i)) = conj (Iv x) := by
  unfold Iv
  have := Complex.conjLIE.measurePreserving.integral_comp Complex.conjLIE.toHomeomorph.measurableEmbedding (fun u => ∏ i, dC (conj (x i) - u))
  rw [← this, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [Complex.conjLIE_apply, ← map_sub, dC_conj, map_prod]

theorem Iv_trans (x : Fin 4 → ℂ) (t : ℂ) : Iv (fun i => x i + t) = Iv x := by
  unfold Iv
  rw [← integral_add_right_eq_self _ t]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [add_sub_add_right_eq_sub]

theorem dC_meas : AEStronglyMeasurable dC := dC_int.aestronglyMeasurable

/-- the integral converges at distinct points -/
theorem Iv_int {x : Fin 4 → ℂ} (hx : Function.Injective x) : Integrable fun u : ℂ => ∏ i, dC (x i - u) := by
  obtain ⟨d, hd0, hd⟩ : ∃ d > 0, ∀ i j, i ≠ j → 2 * d ≤ ‖x i - x j‖ := by
    let S : Finset (Fin 4 × Fin 4) := Finset.univ.filter fun p => p.1 ≠ p.2
    have hS : S.Nonempty := ⟨(0, 1), by simp [S]⟩
    obtain ⟨p, hp, hm⟩ := S.exists_min_image (fun p => ‖x p.1 - x p.2‖) hS
    have h0 : 0 < ‖x p.1 - x p.2‖ := norm_pos_iff.2 (sub_ne_zero.2 (hx.ne (Finset.mem_filter.1 hp).2))
    exact ⟨‖x p.1 - x p.2‖ / 2, by positivity, fun i j hij => by linarith [hm (i, j) (by simp [S, hij])]⟩
  set K := 16 * Real.pi / d ^ 3 with hK
  have hK0 : 0 < K := by have := Real.pi_pos; positivity
  have hi : ∀ i, Integrable fun u : ℂ => dC (x i - u) := fun i => dC_int.comp_sub_left (x i)
  have hm : AEStronglyMeasurable fun u : ℂ => ∏ i, dC (x i - u) := by
    have := Finset.aestronglyMeasurable_fun_prod (Finset.univ : Finset (Fin 4)) (f := fun i u => dC (x i - u)) (μ := volume) fun i _ => (hi i).aestronglyMeasurable
    exact this
  refine ((integrable_finsetSum Finset.univ fun i _ => ((hi i).norm.const_mul (K ^ 3)))).mono' hm (Eventually.of_forall fun u => ?_)
  -- the nearest point
  obtain ⟨i, -, hmin⟩ := (Finset.univ : Finset (Fin 4)).exists_min_image (fun i => ‖x i - u‖) Finset.univ_nonempty
  have hfar : ∀ j, j ≠ i → ‖dC (x j - u)‖ ≤ K := fun j hj => dC_bound hd0 (by
    have h1 := hd j i hj
    have h2 := hmin j (Finset.mem_univ _)
    have h3 : ‖x j - x i‖ ≤ ‖x j - u‖ + ‖x i - u‖ := by
      have := norm_sub_le (x j - u) (x i - u); rwa [sub_sub_sub_cancel_right] at this
    linarith)
  rw [norm_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  calc _ ≤ ‖dC (x i - u)‖ * ∏ _j ∈ Finset.univ.erase i, K := by
        gcongr with j hj; exact hfar j (Finset.ne_of_mem_erase hj)
    _ = K ^ 3 * ‖dC (x i - u)‖ := by rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i)]; simp; ring
    _ ≤ _ := Finset.single_le_sum (f := fun i => K ^ 3 * ‖dC (x i - u)‖) (fun j _ => by positivity) (Finset.mem_univ i)

/-- two factors -/
theorem two_int {x y : ℂ} (h : x ≠ y) : Integrable fun v : ℂ => dC (x + v) * dC (y + v) := by
  set d := ‖x - y‖ / 2 with hd
  have hd0 : 0 < d := by have := norm_pos_iff.2 (sub_ne_zero.2 h); positivity
  set K := 16 * Real.pi / d ^ 3 with hK
  have hK0 : 0 < K := by have := Real.pi_pos; positivity
  have hi : ∀ x : ℂ, Integrable fun u : ℂ => dC (x + u) := fun x => dC_int.comp_add_left x
  refine (((hi x).norm.const_mul K).add ((hi y).norm.const_mul K)).mono' ((hi x).aestronglyMeasurable.mul (hi y).aestronglyMeasurable) (Eventually.of_forall fun v => ?_)
  simp only [Pi.add_apply]
  rw [norm_mul]
  have h3 : ‖x - y‖ ≤ ‖x + v‖ + ‖y + v‖ := by have := norm_sub_le (x + v) (y + v); rwa [add_sub_add_right_eq_sub] at this
  rcases le_total d ‖x + v‖ with h1 | h1
  · have := dC_bound hd0 h1
    nlinarith [norm_nonneg (dC (x + v)), norm_nonneg (dC (y + v)), mul_le_mul_of_nonneg_right this (norm_nonneg (dC (y + v)))]
  · have := dC_bound hd0 (x := y + v) (by linarith)
    nlinarith [norm_nonneg (dC (x + v)), norm_nonneg (dC (y + v)), mul_le_mul_of_nonneg_left this (norm_nonneg (dC (x + v)))]

end Fences.LS

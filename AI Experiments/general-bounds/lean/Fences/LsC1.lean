import Fences.LsB3

/-! Gaussian integrals in the plane; the function of [Theorem 25.4] in position space -/

namespace Fences.LS
open Filter Topology MeasureTheory ComplexConjugate
open Complex (I)

theorem gauss2 {s : ℝ} (hs : 0 < s) (α β : ℂ) : Integrable (fun x : ℂ => Complex.exp (-(‖x‖ ^ 2 / (4 * s) : ℝ) + α * x.re + β * x.im)) ∧
    ∫ x : ℂ, Complex.exp (-(‖x‖ ^ 2 / (4 * s) : ℝ) + α * x.re + β * x.im) = 4 * Real.pi * s * Complex.exp (s * (α ^ 2 + β ^ 2)) := by
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  set b : ℂ := ((-(1 / (4 * s)) : ℝ) : ℂ) with hb
  have hbr : b.re < 0 := by rw [hb, Complex.ofReal_re]; have : 0 < 1 / (4 * s) := by positivity
                            linarith
  have i1 := fun c : ℂ => integrable_cexp_quadratic' hbr c 0
  have v1 := fun c : ℂ => integral_cexp_quadratic hbr c 0
  have e : ∀ x : ℂ, Complex.exp (-(‖x‖ ^ 2 / (4 * s) : ℝ) + α * x.re + β * x.im) =
      (fun z : ℝ × ℝ => Complex.exp (b * z.1 ^ 2 + α * z.1 + 0) * Complex.exp (b * z.2 ^ 2 + β * z.2 + 0)) (Complex.measurableEquivRealProd x) := fun x => by
    simp only [Complex.measurableEquivRealProd_apply]
    rw [← Complex.exp_add]; congr 1
    rw [Complex.sq_norm, Complex.normSq_apply, hb]; push_cast; field_simp; ring
  have hp := (i1 α).mul_prod (i1 β)
  have hm := Complex.volume_preserving_equiv_real_prod
  constructor
  · rw [show (fun x : ℂ => Complex.exp (-(‖x‖ ^ 2 / (4 * s) : ℝ) + α * x.re + β * x.im)) = _ from funext e]
    exact (hm.integrable_comp_emb Complex.measurableEquivRealProd.measurableEmbedding).2 hp
  · refine (integral_congr_ae (Eventually.of_forall e)).trans ((hm.integral_comp Complex.measurableEquivRealProd.measurableEmbedding
      (fun z : ℝ × ℝ => Complex.exp (b * z.1 ^ 2 + α * z.1 + 0) * Complex.exp (b * z.2 ^ 2 + β * z.2 + 0))).trans ?_)
    rw [Measure.volume_eq_prod, integral_prod_mul (fun x : ℝ => Complex.exp (b * x ^ 2 + α * x + 0)) (fun x : ℝ => Complex.exp (b * x ^ 2 + β * x + 0)), v1, v1]
    have h4 : (Real.pi / -b : ℂ) = ((4 * Real.pi * s : ℝ) : ℂ) := by rw [hb]; push_cast; field_simp
    rw [h4]
    have h5 : ((4 * Real.pi * s : ℝ) : ℂ) ^ (1 / 2 : ℂ) * ((4 * Real.pi * s : ℝ) : ℂ) ^ (1 / 2 : ℂ) = ((4 * Real.pi * s : ℝ) : ℂ) := by
      rw [← Complex.cpow_add _ _ (by have := Real.pi_pos; exact_mod_cast (by positivity : 4 * Real.pi * s ≠ 0))]; norm_num
    calc _ = (((4 * Real.pi * s : ℝ) : ℂ) ^ (1 / 2 : ℂ) * ((4 * Real.pi * s : ℝ) : ℂ) ^ (1 / 2 : ℂ)) * (Complex.exp (0 - α ^ 2 / (4 * b)) * Complex.exp (0 - β ^ 2 / (4 * b))) := by ring
      _ = _ := by
        rw [h5, ← Complex.exp_add]; push_cast; congr 2; rw [hb]; push_cast; field_simp; ring

/-- power series coefficients are unique -/
theorem coef_unique {a b : ℕ → ℂ} {F : ℂ → ℂ} (h1 : ∀ z, HasSum (fun n => z ^ n * a n) (F z)) (h2 : ∀ z, HasSum (fun n => z ^ n * b n) (F z)) (n : ℕ) : a n = b n := by
  have key : ∀ a : ℕ → ℂ, (∀ z, HasSum (fun n => z ^ n * a n) (F z)) → HasFPowerSeriesAt F (FormalMultilinearSeries.ofScalars ℂ a) 0 := fun a h => by
    rw [hasFPowerSeriesAt_iff]
    refine Eventually.of_forall fun z => ?_
    simpa [FormalMultilinearSeries.coeff_ofScalars] using h z
  have := congrArg (fun p => p.coeff n) ((key a h1).eq_formalMultilinearSeries (key b h2))
  simpa [FormalMultilinearSeries.coeff_ofScalars] using this

/-- the Gauss weight -/
noncomputable def hk (s : ℝ) (x : ℂ) : ℝ := Real.exp (-(‖x‖ ^ 2 / (4 * s)))

theorem hk_pos (s : ℝ) (x : ℂ) : 0 < hk s x := Real.exp_pos _

theorem ip_re (p x : ℂ) : (ip p x : ℂ) = p.re * x.re + p.im * x.im := by simp [ip]

theorem exp_hk_int {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) : Integrable fun x : ℂ => Real.exp (t * ‖x‖) * hk s x := by
  have a1 := (gauss2 hs (t : ℂ) (t : ℂ)).1.norm
  have a2 := (gauss2 hs (t : ℂ) (-t : ℂ)).1.norm
  have a3 := (gauss2 hs (-t : ℂ) (t : ℂ)).1.norm
  have a4 := (gauss2 hs (-t : ℂ) (-t : ℂ)).1.norm
  refine (((a1.add a2).add a3).add a4).mono' (Continuous.aestronglyMeasurable (by unfold hk; fun_prop)) (Eventually.of_forall fun x => ?_)
  have e : ∀ u v : ℝ, ‖Complex.exp (-(‖x‖ ^ 2 / (4 * s) : ℝ) + (u : ℂ) * x.re + (v : ℂ) * x.im)‖ = Real.exp (u * x.re + v * x.im) * hk s x := fun u v => by
    rw [Complex.norm_exp, hk, ← Real.exp_add]; congr 1
    rw [show (-(‖x‖ ^ 2 / (4 * s) : ℝ) + (u : ℂ) * x.re + (v : ℂ) * x.im : ℂ) = ((-(‖x‖ ^ 2 / (4 * s)) + u * x.re + v * x.im : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]; ring
  have e1 := e t t; have e2 := e t (-t); have e3 := e (-t) t; have e4 := e (-t) (-t)
  rw [Complex.ofReal_neg] at e2 e3 e4
  simp only [Pi.add_apply]
  rw [e1, e2, e3, e4, Real.norm_of_nonneg (mul_pos (Real.exp_pos _) (hk_pos _ _)).le, ← add_mul, ← add_mul, ← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hk_pos _ _).le
  have hx := Complex.norm_le_abs_re_add_abs_im x
  have hb : Real.exp (t * ‖x‖) ≤ Real.exp (t * |x.re| + t * |x.im|) := Real.exp_le_exp.2 (by nlinarith)
  have q1 := Real.exp_pos (t * x.re + t * x.im); have q2 := Real.exp_pos (t * x.re + -t * x.im)
  have q3 := Real.exp_pos (-t * x.re + t * x.im); have q4 := Real.exp_pos (-t * x.re + -t * x.im)
  rcases abs_cases x.re with ⟨r1, _⟩ | ⟨r1, _⟩ <;> rcases abs_cases x.im with ⟨r2, _⟩ | ⟨r2, _⟩ <;> rw [r1, r2] at hb
  · linarith
  · rw [show t * x.re + t * -x.im = t * x.re + -t * x.im by ring] at hb; linarith
  · rw [show t * -x.re + t * x.im = -t * x.re + t * x.im by ring] at hb; linarith
  · rw [show t * -x.re + t * -x.im = -t * x.re + -t * x.im by ring] at hb; linarith

/-- the Fourier transform of `(x₁ ± i x₂)^4` times a Gauss function -/
theorem hecke {s : ℝ} (hs : 0 < s) (p : ℂ) (n : ℕ) : ∫ x : ℂ, x ^ n * (Complex.exp (-(I * ip p x)) * hk s x) = 4 * Real.pi * s * Complex.exp (-(s * ‖p‖ ^ 2 : ℝ)) * (-(2 * I * s) * p) ^ n := by
  -- generating function in `t`
  have hG : ∀ t : ℂ, ∫ x : ℂ, Complex.exp (t * x) * (Complex.exp (-(I * ip p x)) * hk s x) = 4 * Real.pi * s * Complex.exp (-(s * ‖p‖ ^ 2 : ℝ)) * Complex.exp (t * (-(2 * I * s) * p)) := by
    intro t
    have := (gauss2 hs (t - I * p.re) (t * I - I * p.im)).2
    rw [mul_assoc _ (Complex.exp _), ← Complex.exp_add]
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => ?_)) (this.trans ?_)
    · simp only [hk]
      rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add, ip_re]; congr 1
      have hx : x = x.re + x.im * I := (Complex.re_add_im x).symm
      push_cast; linear_combination t * hx
    · congr 2
      have hp : p = p.re + p.im * I := (Complex.re_add_im p).symm
      have : ((s * ‖p‖ ^ 2 : ℝ) : ℂ) = s * (p.re ^ 2 + p.im ^ 2) := by rw [Complex.sq_norm, Complex.normSq_apply]; push_cast; ring
      rw [this]; conv_rhs => rw [hp]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im, zero_add]
      linear_combination (s * (t ^ 2 + p.re ^ 2 + p.im ^ 2)) * Complex.I_sq
  set c := 4 * Real.pi * s * Complex.exp (-(s * ‖p‖ ^ 2 : ℝ)) with hc
  have hfac : ∀ n : ℕ, ((n.factorial : ℕ) : ℂ) ≠ 0 := fun n => by exact_mod_cast n.factorial_ne_zero
  have h2 : ∀ t : ℂ, HasSum (fun n : ℕ => t ^ n * (c * (-(2 * I * s) * p) ^ n / n.factorial)) (c * Complex.exp (t * (-(2 * I * s) * p))) := fun t => by
    have := (NormedSpace.expSeries_div_hasSum_exp (t * (-(2 * I * s) * p))).mul_left c
    rw [← Complex.exp_eq_exp_ℂ] at this
    refine this.congr_fun fun n => ?_
    rw [mul_pow]; ring
  -- integrability of all terms at once
  have hint := fun (t : ℝ) (ht : 0 ≤ t) => exp_hk_int hs ht
  have hE : ∀ x : ℂ, ‖Complex.exp (-(I * ip p x))‖ = 1 := fun x => by
    rw [show (-(I * ip p x) : ℂ) = ((-ip p x : ℝ) : ℂ) * I by push_cast; ring]; exact Complex.norm_exp_ofReal_mul_I _
  have h1 : ∀ t : ℂ, HasSum (fun n : ℕ => t ^ n * ((∫ x : ℂ, x ^ n * (Complex.exp (-(I * ip p x)) * hk s x)) / n.factorial)) (c * Complex.exp (t * (-(2 * I * s) * p))) := fun t => by
    rw [← hG]
    have hm : ∀ n : ℕ, AEStronglyMeasurable (fun x : ℂ => (t * x) ^ n / n.factorial * (Complex.exp (-(I * ip p x)) * hk s x)) volume := fun n =>
      Continuous.aestronglyMeasurable (by unfold hk ip; fun_prop)
    have hs' := hasSum_integral_of_dominated_convergence (μ := volume) (F := fun (n : ℕ) (x : ℂ) => (t * x) ^ n / n.factorial * (Complex.exp (-(I * ip p x)) * hk s x))
      (f := fun x => Complex.exp (t * x) * (Complex.exp (-(I * ip p x)) * hk s x)) (fun n x => (‖t‖ * ‖x‖) ^ n / n.factorial * hk s x) hm
      (fun n => Eventually.of_forall fun x => by
        rw [norm_mul, norm_mul, hE, one_mul, norm_div, norm_pow, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg (hk_pos _ _).le])
      (Eventually.of_forall fun x => (Real.summable_pow_div_factorial _).mul_right _)
      (by
        refine (hint ‖t‖ (norm_nonneg _)).congr (Eventually.of_forall fun x => ?_)
        simp only
        rw [tsum_mul_right, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div])
      (Eventually.of_forall fun x => by
        have := (NormedSpace.expSeries_div_hasSum_exp (t * x)).mul_right (Complex.exp (-(I * ip p x)) * hk s x)
        rwa [← Complex.exp_eq_exp_ℂ] at this)
    refine hs'.congr_fun fun n => ?_
    rw [mul_div_assoc', ← integral_const_mul, ← integral_div]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only; rw [mul_pow]; ring
  have := coef_unique h1 h2 n
  exact (div_left_inj' (hfac n)).1 this

end Fences.LS

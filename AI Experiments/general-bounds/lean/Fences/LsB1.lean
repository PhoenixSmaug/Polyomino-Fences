import Fences.LsA8

/-! Rotation of a ray integral; tools for [Theorem 26.3]. -/

namespace Fences.LS
open Filter Topology MeasureTheory ComplexConjugate
open Complex (I)

theorem holo_integral_on {α : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set α} (hs : MeasurableSet s) {F : α → ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hm : ∀ u ∈ U, AEStronglyMeasurable (F · u) (μ.restrict s)) (hd : ∀ w ∈ s, DifferentiableOn ℂ (F w) U)
    (hb : ∀ u ∈ U, ∃ r > 0, ∃ G : α → ℝ, IntegrableOn G s μ ∧ ∀ w ∈ s, ∀ v ∈ Metric.ball u r, v ∈ U → ‖F w v‖ ≤ G w) :
    DifferentiableOn ℂ (fun u => ∫ w in s, F w u ∂μ) U := by
  classical
  have := holo_integral (μ := μ) (F := fun w u => s.indicator (fun w => F w u) w) hU (fun u hu => (aestronglyMeasurable_indicator_iff hs).2 (hm u hu)) (fun w => by
    by_cases hw : w ∈ s
    · simp only [Set.indicator_of_mem hw]; exact hd w hw
    · simp only [Set.indicator_of_notMem hw]; exact differentiableOn_const _) (fun u hu => by
    obtain ⟨r, hr, G, hG, h⟩ := hb u hu
    refine ⟨r, hr, s.indicator G, (integrable_indicator_iff hs).2 hG, fun w v hv hvU => ?_⟩
    by_cases hw : w ∈ s
    · simp only [Set.indicator_of_mem hw]; exact h w hw v hv hvU
    · simp only [Set.indicator_of_notMem hw, norm_zero, le_refl])
  simpa only [integral_indicator hs] using this

/-- the integral along the ray with angle `φ` -/
noncomputable def ray (g : ℂ → ℂ) (φ : ℝ) (w : ℂ) : ℂ := ∫ r in Set.Ioi (0 : ℝ), g (r * Complex.exp (φ * I)) * Complex.exp (φ * I) * Complex.exp (-(I * w * (r * Complex.exp (φ * I))))

theorem exp_arg {s y : ℝ} (hy : |y| < Real.pi) : (Complex.exp (s + y * I)).arg = y := by
  have h := abs_lt.1 hy
  rw [Complex.exp_add, ← Complex.ofReal_exp, Complex.arg_real_mul _ (Real.exp_pos _), Complex.arg_exp_mul_I, toIocMod_eq_self]
  exact ⟨h.1, by linarith [h.2]⟩

theorem half_int {X : ℝ} (hX : 0 < X) : IntegrableOn (fun r : ℝ => (1 + r ^ (-(1 / 2) : ℝ)) * Real.exp (-X * r)) (Set.Ioi 0) ∧
    ∫ r in Set.Ioi (0 : ℝ), (1 + r ^ (-(1 / 2) : ℝ)) * Real.exp (-X * r) = X⁻¹ + Real.sqrt Real.pi * X ^ (-(1 / 2) : ℝ) := by
  have h1 : IntegrableOn (fun r : ℝ => Real.exp (-X * r)) (Set.Ioi 0) := integrableOn_exp_mul_Ioi (by linarith) 0
  have h2 : IntegrableOn (fun r : ℝ => r ^ (-(1 / 2) : ℝ) * Real.exp (-X * r)) (Set.Ioi 0) := by
    have := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := -(1 / 2)) (b := X) (by norm_num) one_pos hX
    simpa only [Real.rpow_one] using this
  have e : (fun r : ℝ => (1 + r ^ (-(1 / 2) : ℝ)) * Real.exp (-X * r)) = fun r => Real.exp (-X * r) + r ^ (-(1 / 2) : ℝ) * Real.exp (-X * r) := by funext r; ring
  rw [e]
  refine ⟨h1.add h2, ?_⟩
  rw [integral_add h1 h2]
  congr 1
  · rw [integral_exp_mul_Ioi (by linarith)]; simp
  · have := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1 / 2) (r := X) (by norm_num) hX
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num, Real.Gamma_one_half_eq] at this
    simp only [neg_mul]
    rw [this, one_div, Real.inv_rpow hX.le, ← Real.rpow_neg hX.le, one_div]; ring

/-- substitution `r = e^s` -/
theorem int_exp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) : ∫ r in Set.Ioi (0 : ℝ), f r = ∫ s : ℝ, Real.exp s • f (Real.exp s) := by
  have := integral_image_eq_integral_abs_deriv_smul (s := Set.univ) (f := Real.exp) (f' := Real.exp) MeasurableSet.univ (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt)
    Real.exp_injective.injOn f
  rw [Set.image_univ, Real.range_exp] at this
  rw [this, setIntegral_univ]; simp only [Real.abs_exp]

theorem int_exp_on {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) : IntegrableOn f (Set.Ioi (0 : ℝ)) ↔ Integrable fun s : ℝ => Real.exp s • f (Real.exp s) := by
  have := integrableOn_image_iff_integrableOn_abs_deriv_smul (s := Set.univ) (f := Real.exp) (f' := Real.exp) MeasurableSet.univ (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt)
    Real.exp_injective.injOn f
  rw [Set.image_univ, Real.range_exp] at this
  rw [this, integrableOn_univ]; simp only [Real.abs_exp]

/-- the hypotheses on `g` in an open sector -/
structure SecFun (α K k : ℝ) (g : ℂ → ℂ) : Prop where
  a0 : 0 < α
  a1 : α ≤ Real.pi / 2
  k0 : 0 < k
  K0 : 0 ≤ K
  diff : DifferentiableOn ℂ g {t | t ≠ 0 ∧ |t.arg| < α}
  bound : ∀ t : ℂ, t ≠ 0 → |t.arg| < α → ‖g t‖ ≤ K * (1 + ‖t‖ ^ (-(1 / 2) : ℝ)) * Real.exp (-k * t.re)

variable {α K k : ℝ} {g : ℂ → ℂ}

theorem ray_pt (r φ : ℝ) (hr : 0 < r) (hφ : |φ| < Real.pi) : (r * Complex.exp (φ * I) : ℂ) ≠ 0 ∧ (r * Complex.exp (φ * I) : ℂ).arg = φ ∧ ‖(r * Complex.exp (φ * I) : ℂ)‖ = r ∧
    (r * Complex.exp (φ * I) : ℂ).re = r * Real.cos φ := by
  have h := abs_lt.1 hφ
  refine ⟨mul_ne_zero (by exact_mod_cast hr.ne') (Complex.exp_ne_zero _), ?_, ?_, ?_⟩
  · rw [Complex.arg_real_mul _ hr, Complex.arg_exp_mul_I, toIocMod_eq_self]; exact ⟨h.1, by linarith [h.2]⟩
  · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]
  · rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

/-- the size of the integrand on a ray -/
theorem SecFun.le (h : SecFun α K k g) {φ : ℝ} (hφ : |φ| < α) (w : ℂ) {X : ℝ} (hX : X ≤ k * Real.cos φ + (I * w * Complex.exp (φ * I)).re) {r : ℝ} (hr : 0 < r) :
    ‖g (r * Complex.exp (φ * I)) * Complex.exp (φ * I) * Complex.exp (-(I * w * (r * Complex.exp (φ * I))))‖ ≤ K * ((1 + r ^ (-(1 / 2) : ℝ)) * Real.exp (-X * r)) := by
  obtain ⟨p1, p2, p3, p4⟩ := ray_pt r φ hr (by linarith [h.a1, Real.pi_pos])
  have hb := h.bound _ p1 (by rw [p2]; exact hφ)
  rw [p3, p4] at hb
  rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_exp]
  have e : (-(I * w * (r * Complex.exp (φ * I)))).re = -r * (I * w * Complex.exp (φ * I)).re := by
    rw [show -(I * w * (r * Complex.exp (φ * I))) = ((-r : ℝ) : ℂ) * (I * w * Complex.exp (φ * I)) by push_cast; ring, Complex.re_ofReal_mul]
  rw [e]
  have hK := h.K0
  calc _ ≤ K * (1 + r ^ (-(1 / 2) : ℝ)) * Real.exp (-k * (r * Real.cos φ)) * Real.exp (-r * (I * w * Complex.exp (φ * I)).re) := by gcongr
    _ = K * ((1 + r ^ (-(1 / 2) : ℝ)) * Real.exp (-(k * Real.cos φ + (I * w * Complex.exp (φ * I)).re) * r)) := by rw [mul_assoc, mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ _ := by
      have : 0 ≤ r ^ (-(1 / 2) : ℝ) := by positivity
      gcongr K * ((1 + _) * Real.exp ?_); nlinarith

theorem SecFun.meas (h : SecFun α K k g) {φ : ℝ} (hφ : |φ| < α) (w : ℂ) :
    AEStronglyMeasurable (fun r : ℝ => g (r * Complex.exp (φ * I)) * Complex.exp (φ * I) * Complex.exp (-(I * w * (r * Complex.exp (φ * I))))) (volume.restrict (Set.Ioi 0)) := by
  refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
  refine ContinuousOn.mul (ContinuousOn.mul ?_ continuousOn_const) (by fun_prop)
  refine h.diff.continuousOn.comp (by fun_prop) fun r hr => ?_
  obtain ⟨p1, p2, -⟩ := ray_pt r φ hr (by linarith [h.a1, Real.pi_pos])
  exact ⟨p1, by rw [p2]; exact hφ⟩

/-- the integral along a ray converges, with the bound -/
theorem SecFun.ray_le (h : SecFun α K k g) {φ : ℝ} (hφ : |φ| < α) (w : ℂ) {X : ℝ} (hX0 : 0 < X) (hX : X ≤ k * Real.cos φ + (I * w * Complex.exp (φ * I)).re) :
    IntegrableOn (fun r : ℝ => g (r * Complex.exp (φ * I)) * Complex.exp (φ * I) * Complex.exp (-(I * w * (r * Complex.exp (φ * I))))) (Set.Ioi 0) ∧
    ‖ray g φ w‖ ≤ K * (X⁻¹ + Real.sqrt Real.pi * X ^ (-(1 / 2) : ℝ)) := by
  obtain ⟨h1, h2⟩ := half_int hX0
  have hb : ∀ᵐ r : ℝ ∂(volume.restrict (Set.Ioi 0)), ‖g (r * Complex.exp (φ * I)) * Complex.exp (φ * I) * Complex.exp (-(I * w * (r * Complex.exp (φ * I))))‖ ≤
      K * ((1 + r ^ (-(1 / 2) : ℝ)) * Real.exp (-X * r)) := (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun r hr => h.le hφ w hX hr)
  refine ⟨(h1.const_mul K).mono' (h.meas hφ w) hb, ?_⟩
  refine (norm_integral_le_of_norm_le (h1.const_mul K) hb).trans (le_of_eq ?_)
  rw [integral_const_mul, h2]

/-- holomorphic dependence on `w` -/
theorem SecFun.ray_diff (h : SecFun α K k g) {φ : ℝ} (hφ : |φ| < α) :
    DifferentiableOn ℂ (ray g φ) {w | 0 < k * Real.cos φ + (I * w * Complex.exp (φ * I)).re} := by
  have hc : Continuous fun w : ℂ => k * Real.cos φ + (I * w * Complex.exp (φ * I)).re := by fun_prop
  refine holo_integral_on measurableSet_Ioi (isOpen_lt continuous_const hc) (fun w _ => h.meas hφ w) (fun r _ => by fun_prop) fun w hw => ?_
  set X := k * Real.cos φ + (I * w * Complex.exp (φ * I)).re with hX
  have hw : 0 < X := hw
  have e1 : ∀ᶠ v in 𝓝 w, X / 2 < k * Real.cos φ + (I * v * Complex.exp (φ * I)).re := (tendsto_order.1 hc.continuousAt.tendsto).1 _ (by linarith)
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 e1
  exact ⟨r, hr, _, (half_int (by linarith : 0 < X / 2)).1.const_mul K, fun ρ hρ v hv _ => h.le hφ v (hb v hv).le hρ⟩

/-- the decay of the integrand in the coordinate `ζ = log t` -/
theorem SecFun.log_le (h : SecFun α K k g) {c w y s : ℝ} (_hc : 0 < c) (hy : |y| < α) (hw : w * Real.sin y ≤ 0) (hcy : c ≤ Real.cos y) :
    ‖g (Complex.exp (s + y * I)) * Complex.exp (s + y * I) * Complex.exp (-(I * w * Complex.exp (s + y * I)))‖ ≤
      K * ((1 + Real.exp s ^ (-(1 / 2) : ℝ)) * Real.exp (-(k * c) * Real.exp s)) * Real.exp s := by
  have e : Complex.exp (s + y * I) = (Real.exp s : ℂ) * Complex.exp (y * I) := by rw [Complex.exp_add]; push_cast; rfl
  have := h.le (φ := y) hy (w : ℂ) (X := k * c) (by
    have h1 : (I * (w : ℂ) * Complex.exp (y * I)).re = -(w * Real.sin y) := by
      rw [show I * (w : ℂ) * Complex.exp (y * I) = (w : ℂ) * (I * Complex.exp (y * I)) by ring, Complex.re_ofReal_mul, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      simp
    rw [h1]; nlinarith [h.k0]) (Real.exp_pos s)
  rw [e]
  have h2 : g ((Real.exp s : ℂ) * Complex.exp (y * I)) * ((Real.exp s : ℂ) * Complex.exp (y * I)) * Complex.exp (-(I * w * ((Real.exp s : ℂ) * Complex.exp (y * I)))) =
      (Real.exp s : ℂ) * (g ((Real.exp s : ℂ) * Complex.exp (y * I)) * Complex.exp (y * I) * Complex.exp (-(I * w * ((Real.exp s : ℂ) * Complex.exp (y * I))))) := by ring
  rw [h2, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos s).le, mul_comm]
  exact mul_le_mul_of_nonneg_right this (Real.exp_pos s).le

/-- **rotation of the path**: from the positive axis to the ray with angle `ψ` -/
theorem SecFun.rotate (h : SecFun α K k g) {ψ w : ℝ} (hψ : |ψ| < α) (hw : ∀ y ∈ Set.uIcc 0 ψ, w * Real.sin y ≤ 0) : ray g 0 w = ray g ψ w := by
  have hπ := Real.pi_pos
  have hc : 0 < Real.cos ψ := Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.1 hψ).1, h.a1], by linarith [(abs_lt.1 hψ).2, h.a1]⟩
  have hy : ∀ y ∈ Set.uIcc 0 ψ, |y| ≤ |ψ| := fun y hy => by
    have := Set.abs_sub_left_of_mem_uIcc hy; simpa using this
  have hcy : ∀ y ∈ Set.uIcc 0 ψ, Real.cos ψ ≤ Real.cos y := fun y hy' => by
    rw [← Real.cos_abs ψ, ← Real.cos_abs y]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [h.a1]) (hy y hy')
  let H : ℂ → ℂ := fun ζ => g (Complex.exp ζ) * Complex.exp ζ * Complex.exp (-(I * w * Complex.exp ζ))
  have hH : DifferentiableOn ℂ H {ζ | |ζ.im| < α} := by
    refine DifferentiableOn.mul (DifferentiableOn.mul ?_ (by fun_prop)) (by fun_prop)
    refine h.diff.comp (by fun_prop) fun ζ hζ => ⟨Complex.exp_ne_zero _, ?_⟩
    have hζ : |ζ.im| < α := hζ
    rw [← Complex.re_add_im ζ, exp_arg (by linarith [h.a1])]; exact hζ
  have hray : ∀ φ : ℝ, ray g φ w = ∫ s : ℝ, H (s + φ * I) := fun φ => by
    unfold ray
    rw [int_exp]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    simp only [H]
    rw [show Complex.exp (s + φ * I) = (Real.exp s : ℂ) * Complex.exp (φ * I) by rw [Complex.exp_add]; push_cast; rfl, Complex.real_smul]; ring
  have hint : ∀ φ ∈ Set.uIcc 0 ψ, Integrable fun s : ℝ => H (s + φ * I) := fun φ hφ => by
    have hφ' : |φ| < α := (hy φ hφ).trans_lt hψ
    have h1 := (h.ray_le hφ' (w : ℂ) (X := k * Real.cos ψ) (mul_pos h.k0 hc) (by
      have h1 : (I * (w : ℂ) * Complex.exp (φ * I)).re = -(w * Real.sin φ) := by
        rw [show I * (w : ℂ) * Complex.exp (φ * I) = (w : ℂ) * (I * Complex.exp (φ * I)) by ring, Complex.re_ofReal_mul, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
        simp
      rw [h1]; nlinarith [h.k0, hcy φ hφ, hw φ hφ])).1
    rw [int_exp_on] at h1
    refine h1.congr (Eventually.of_forall fun s => ?_)
    simp only [H]
    rw [show Complex.exp (s + φ * I) = (Real.exp s : ℂ) * Complex.exp (φ * I) by rw [Complex.exp_add]; push_cast; rfl, Complex.real_smul]; ring
  -- the vertical sides
  let D : ℝ → ℝ := fun s => K * ((1 + Real.exp s ^ (-(1 / 2) : ℝ)) * Real.exp (-(k * Real.cos ψ) * Real.exp s)) * Real.exp s
  have hD : ∀ s : ℝ, ∀ y ∈ Set.uIcc 0 ψ, ‖H (s + y * I)‖ ≤ D s := fun s y hy' => h.log_le hc ((hy y hy').trans_lt hψ) (hw y hy') (hcy y hy')
  have hkc : 0 < k * Real.cos ψ := mul_pos h.k0 hc
  have hD' : ∀ s, D s = K * (Real.exp s * Real.exp (-(k * Real.cos ψ) * Real.exp s) + Real.exp (s / 2) * Real.exp (-(k * Real.cos ψ) * Real.exp s)) := fun s => by
    have : Real.exp s ^ (-(1 / 2) : ℝ) * Real.exp s = Real.exp (s / 2) := by rw [← Real.exp_mul, ← Real.exp_add]; congr 1; ring
    simp only [D]; rw [← this]; ring
  have hle1 : ∀ s, Real.exp (-(k * Real.cos ψ) * Real.exp s) ≤ 1 := fun s => Real.exp_le_one_iff.2 (by nlinarith [Real.exp_pos s])
  have hbot : Tendsto D atBot (𝓝 0) := by
    have a1 : Tendsto (fun s : ℝ => K * (Real.exp s + Real.exp (s / 2))) atBot (𝓝 0) := by
      have := (Real.tendsto_exp_atBot.add (Real.tendsto_exp_atBot.comp (tendsto_id.atBot_div_const (two_pos)))).const_mul K
      simpa using this
    refine squeeze_zero (fun s => (norm_nonneg _).trans (hD s 0 Set.left_mem_uIcc)) (fun s => ?_) a1
    rw [hD']
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) h.K0
    · exact mul_le_of_le_one_right (Real.exp_pos _).le (hle1 s)
    · exact mul_le_of_le_one_right (Real.exp_pos _).le (hle1 s)
  have htop : Tendsto D atTop (𝓝 0) := by
    have a0 : Tendsto (fun r : ℝ => r * Real.exp (-(k * Real.cos ψ) * r)) atTop (𝓝 0) := by
      have := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 _ hkc
      simpa only [Real.rpow_one] using this
    have a1 := ((a0.comp Real.tendsto_exp_atTop).const_mul (2 * K))
    rw [mul_zero] at a1
    refine squeeze_zero' (Eventually.of_forall fun s => (norm_nonneg _).trans (hD s 0 Set.left_mem_uIcc)) ?_ a1
    filter_upwards [eventually_ge_atTop 0] with s hs
    rw [hD']
    have : Real.exp (s / 2) ≤ Real.exp s := Real.exp_le_exp.2 (by linarith)
    simp only [Function.comp]
    have := mul_le_mul_of_nonneg_right this (Real.exp_pos (-(k * Real.cos ψ) * Real.exp s)).le
    nlinarith [h.K0]
  have hside : ∀ s : ℝ, ‖∫ y in (0 : ℝ)..ψ, H (s + y * I)‖ ≤ D s * |ψ| := fun s => by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := ψ) (C := D s) (f := fun y : ℝ => H (s + y * I)) fun y hy' => hD s y (Set.uIoc_subset_uIcc hy')
    rwa [sub_zero] at this
  have hrect : ∀ n : ℕ, (∫ s in (-(n : ℝ))..n, H s) - (∫ s in (-(n : ℝ))..n, H (s + ψ * I)) =
      I * (∫ y in (0 : ℝ)..ψ, H ((-(n : ℝ) : ℝ) + y * I)) - I * ∫ y in (0 : ℝ)..ψ, H ((n : ℝ) + y * I) := fun n => by
    have h1 := Complex.integral_boundary_rect_eq_zero_of_differentiableOn H ((-(n : ℝ) : ℝ) : ℂ) ((n : ℝ) + ψ * I) (hH.mono fun z hz => by
      have h2 := hz.2
      simp only [Complex.ofReal_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add] at h2
      exact (hy _ h2).trans_lt hψ)
    simp only [Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
      Complex.mul_im, zero_add, Complex.ofReal_zero, zero_mul, smul_eq_mul] at h1
    linear_combination h1
  have l1 := intervalIntegral_tendsto_integral (hint 0 Set.left_mem_uIcc) (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop (R := ℝ))) (tendsto_natCast_atTop_atTop (R := ℝ))
  have l2 := intervalIntegral_tendsto_integral (hint ψ Set.right_mem_uIcc) (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop (R := ℝ))) (tendsto_natCast_atTop_atTop (R := ℝ))
  have l3 : Tendsto (fun n : ℕ => I * (∫ y in (0 : ℝ)..ψ, H ((-(n : ℝ) : ℝ) + y * I)) - I * ∫ y in (0 : ℝ)..ψ, H ((n : ℝ) + y * I)) atTop (𝓝 0) := by
    have b1 : Tendsto (fun n : ℕ => ∫ y in (0 : ℝ)..ψ, H ((-(n : ℝ) : ℝ) + y * I)) atTop (𝓝 0) := by
      have := (hbot.comp (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop (R := ℝ)))).mul_const |ψ|
      rw [zero_mul] at this
      exact squeeze_zero_norm (fun n => hside _) this
    have b2 : Tendsto (fun n : ℕ => ∫ y in (0 : ℝ)..ψ, H ((n : ℝ) + y * I)) atTop (𝓝 0) := by
      have := (htop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).mul_const |ψ|
      rw [zero_mul] at this
      exact squeeze_zero_norm (fun n => hside _) this
    simpa using (b1.const_mul I).sub (b2.const_mul I)
  have l4 := l1.sub l2
  rw [hray, hray]
  refine sub_eq_zero.1 (tendsto_nhds_unique (l4.congr fun n => ?_) l3)
  rw [← hrect n]; simp only [Function.comp, Complex.ofReal_zero, zero_mul, add_zero]

end Fences.LS

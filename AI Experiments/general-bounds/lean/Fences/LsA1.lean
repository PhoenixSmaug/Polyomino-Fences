import Fences.Ls0

/-! Fourier coefficients and contour shifts: [Proposition 24.2] and the tools for [Theorem 25.2]. -/

namespace Fences.LS
open Filter Topology MeasureTheory ComplexConjugate
open Complex (I)

/-- a continuous function with period `π/2` and finitely many nonzero Fourier coefficients is a trigonometric polynomial -/
theorem finite_fourier {Ψ : ℝ → ℂ} (hc : Continuous Ψ) (hp : ∀ x, Ψ (x + Real.pi / 2) = Ψ x) (J : ℕ)
    (h0 : ∀ j : ℤ, (J : ℤ) < |j| → ∫ x in (-(Real.pi / 8))..(3 * Real.pi / 8), Ψ x * Complex.exp (-(4 * j * x * I)) = 0) (θ : ℝ) :
    Ψ θ = ∑ j ∈ Finset.Icc (-(J : ℤ)) J, (2 / Real.pi : ℝ) * (∫ x in (-(Real.pi / 8))..(3 * Real.pi / 8), Ψ x * Complex.exp (-(4 * j * x * I))) * Complex.exp (4 * j * θ * I) := by
  have hpi := Real.pi_pos
  have : Fact (0 < Real.pi / 2) := ⟨by positivity⟩
  have hper : Function.Periodic Ψ (Real.pi / 2) := hp
  let f : C(AddCircle (Real.pi / 2), ℂ) := ⟨hper.lift, continuous_coinduced_dom.mpr hc⟩
  have hf : ∀ x : ℝ, f (x : AddCircle (Real.pi / 2)) = Ψ x := fun x => hper.lift_coe x
  have hco : ∀ j : ℤ, fourierCoeff f j = (2 / Real.pi : ℝ) * ∫ x in (-(Real.pi / 8))..(3 * Real.pi / 8), Ψ x * Complex.exp (-(4 * j * x * I)) := by
    intro j
    rw [fourierCoeff_eq_intervalIntegral f j (-(Real.pi / 8)), show -(Real.pi / 8) + Real.pi / 2 = 3 * Real.pi / 8 by ring]
    rw [show (1 : ℝ) / (Real.pi / 2) = 2 / Real.pi by field_simp, Complex.real_smul]
    congr 1
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [hf, smul_eq_mul]
    rw [mul_comm, fourier_coe_apply]
    congr 2
    push_cast
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
    field_simp
    ring
  have hz : ∀ j ∉ Finset.Icc (-(J : ℤ)) J, fourierCoeff f j = 0 := fun j hj => by
    rw [hco, h0 j, mul_zero]
    rw [Finset.mem_Icc, ← abs_le, not_le] at hj; exact hj
  have hs := has_pointwise_sum_fourier_series_of_summable (summable_of_ne_finset_zero hz) (θ : AddCircle (Real.pi / 2))
  have h2 : HasSum (fun j : ℤ => fourierCoeff f j • fourier j (θ : AddCircle (Real.pi / 2)))
      (∑ j ∈ Finset.Icc (-(J : ℤ)) J, fourierCoeff f j • fourier j (θ : AddCircle (Real.pi / 2))) := hasSum_sum_of_ne_finset_zero
    fun j hj => by simp only [hz j hj, zero_smul]
  rw [← hf, hs.unique h2]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hco, smul_eq_mul, fourier_coe_apply]
  refine congrArg₂ _ rfl (congrArg Complex.exp ?_)
  push_cast
  have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
  field_simp
  ring

/-- one rectangle: the integral over the bottom minus the one over the height `y` is given by the vertical sides -/
theorem rect_shift {f : ℂ → ℂ} {a b y : ℝ} (hf : DifferentiableOn ℂ f {z | z.re ∈ Set.uIcc a b}) :
    (∫ x in a..b, f x) - (∫ x in a..b, f (x + y * I)) = I * (∫ t in (0 : ℝ)..y, f (a + t * I)) - I * ∫ t in (0 : ℝ)..y, f (b + t * I) := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f (a : ℂ) (b + y * I) (hf.mono (by
    intro z hz
    have := hz.1
    simpa using this))
  simp only [Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
    Complex.mul_im, zero_add, Complex.ofReal_zero, zero_mul, smul_eq_mul] at h
  linear_combination h

/-- the shifted integral is small -/
theorem shift_bound {f : ℂ → ℂ} {a b : ℝ} (hab : a ≤ b) (j : ℤ) {y M : ℝ} (hM : ∀ x ∈ Set.Icc a b, ‖f (x + y * I)‖ ≤ M) :
    ‖∫ x in a..b, f (x + y * I) * Complex.exp (-(4 * j * (x + y * I) * I))‖ ≤ M * Real.exp (4 * j * y) * (b - a) := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := M * Real.exp (4 * j * y))
    (f := fun x : ℝ => f (x + y * I) * Complex.exp (-(4 * j * (x + y * I) * I))) fun x hx => by
      rw [Set.uIoc_of_le hab] at hx
      rw [norm_mul, Complex.norm_exp]
      have e : (-(4 * j * (x + y * I) * I) : ℂ).re = 4 * j * y := by simp
      rw [e]
      exact mul_le_mul_of_nonneg_right (hM x ⟨hx.1.le, hx.2⟩) (Real.exp_pos _).le
  rwa [abs_of_nonneg (by linarith)] at this

theorem exp_per (j : ℤ) (z : ℂ) : Complex.exp (-(4 * j * (z + Real.pi / 2) * I)) = Complex.exp (-(4 * j * z * I)) := by
  rw [Complex.exp_eq_exp_iff_exists_int]
  exact ⟨-j, by push_cast; ring⟩

/-- The Fourier coefficient `j ≠ 0` of a function that is given by `G₁` for `|x| ≤ π/8` and by `G₀` for `π/8 ≤ x ≤ 3π/8` vanishes, if the two pieces continue holomorphically,
agree at the common lines, and are `o(e^{4|j|Y})` at the heights `±Y_i`. -/
theorem coef_zero {G₀ G₁ : ℂ → ℂ} (h1 : DifferentiableOn ℂ G₁ {z | z.re ∈ Set.uIcc (-(Real.pi / 8)) (Real.pi / 8)})
    (h0 : DifferentiableOn ℂ G₀ {z | z.re ∈ Set.uIcc (Real.pi / 8) (3 * Real.pi / 8)})
    (e1 : ∀ t : ℝ, G₁ ((Real.pi / 8 : ℝ) + t * I) = G₀ ((Real.pi / 8 : ℝ) + t * I))
    (e2 : ∀ t : ℝ, G₁ ((-(Real.pi / 8) : ℝ) + t * I) = G₀ ((3 * Real.pi / 8 : ℝ) + t * I))
    {Y m : ℕ → ℝ} {j : ℤ} (hj : j ≠ 0) (hb1 : ∀ i, ∀ x ∈ Set.Icc (-(Real.pi / 8)) (Real.pi / 8), ‖G₁ (x + Y i * I)‖ ≤ m i ∧ ‖G₁ (x + (-Y i : ℝ) * I)‖ ≤ m i)
    (hb0 : ∀ i, ∀ x ∈ Set.Icc (Real.pi / 8) (3 * Real.pi / 8), ‖G₀ (x + Y i * I)‖ ≤ m i ∧ ‖G₀ (x + (-Y i : ℝ) * I)‖ ≤ m i)
    (hlim : Tendsto (fun i => m i * Real.exp (-(4 * |(j : ℝ)|) * Y i)) atTop (𝓝 0)) :
    (∫ x in (-(Real.pi / 8))..(Real.pi / 8), G₁ x * Complex.exp (-(4 * j * x * I))) + (∫ x in (Real.pi / 8)..(3 * Real.pi / 8), G₀ x * Complex.exp (-(4 * j * x * I))) = 0 := by
  have hpi := Real.pi_pos
  set E : ℂ → ℂ := fun z => Complex.exp (-(4 * j * z * I)) with hE
  have dE : Differentiable ℂ E := by rw [hE]; fun_prop
  -- the shift
  have key : ∀ y : ℝ, (∫ x in (-(Real.pi / 8))..(Real.pi / 8), G₁ x * E x) + (∫ x in (Real.pi / 8)..(3 * Real.pi / 8), G₀ x * E x) =
      (∫ x in (-(Real.pi / 8))..(Real.pi / 8), G₁ (x + y * I) * E (x + y * I)) + ∫ x in (Real.pi / 8)..(3 * Real.pi / 8), G₀ (x + y * I) * E (x + y * I) := by
    intro y
    have a1 := rect_shift (y := y) (h1.mul dE.differentiableOn)
    have a0 := rect_shift (y := y) (h0.mul dE.differentiableOn)
    simp only [Pi.mul_apply] at a1 a0
    have b1 : (∫ t in (0 : ℝ)..y, G₁ ((Real.pi / 8 : ℝ) + t * I) * E ((Real.pi / 8 : ℝ) + t * I)) =
        ∫ t in (0 : ℝ)..y, G₀ ((Real.pi / 8 : ℝ) + t * I) * E ((Real.pi / 8 : ℝ) + t * I) :=
      intervalIntegral.integral_congr fun t _ => by simp only [e1]
    have b2 : (∫ t in (0 : ℝ)..y, G₁ ((-(Real.pi / 8) : ℝ) + t * I) * E ((-(Real.pi / 8) : ℝ) + t * I)) =
        ∫ t in (0 : ℝ)..y, G₀ ((3 * Real.pi / 8 : ℝ) + t * I) * E ((3 * Real.pi / 8 : ℝ) + t * I) :=
      intervalIntegral.integral_congr fun t _ => by
        have : E ((3 * Real.pi / 8 : ℝ) + t * I) = E ((-(Real.pi / 8) : ℝ) + t * I) := by
          simp only [hE]; rw [← exp_per j ((-(Real.pi / 8) : ℝ) + t * I)]; refine congrArg Complex.exp ?_; push_cast; ring
        simp only [e2, this]
    rw [b1, b2] at a1
    linear_combination a1 + a0
  -- the bound
  have hbd : ∀ i, ‖(∫ x in (-(Real.pi / 8))..(Real.pi / 8), G₁ x * E x) + (∫ x in (Real.pi / 8)..(3 * Real.pi / 8), G₀ x * E x)‖ ≤
      m i * Real.exp (-(4 * |(j : ℝ)|) * Y i) * (Real.pi / 2) := by
    intro i
    obtain ⟨y, hy, hy1, hy0⟩ : ∃ y : ℝ, 4 * j * y = -(4 * |(j : ℝ)|) * Y i ∧ (∀ x ∈ Set.Icc (-(Real.pi / 8)) (Real.pi / 8), ‖G₁ (x + y * I)‖ ≤ m i) ∧
        ∀ x ∈ Set.Icc (Real.pi / 8) (3 * Real.pi / 8), ‖G₀ (x + y * I)‖ ≤ m i := by
      rcases lt_or_gt_of_ne hj with h | h
      · refine ⟨Y i, ?_, fun x hx => (hb1 i x hx).1, fun x hx => (hb0 i x hx).1⟩
        rw [abs_of_neg (by exact_mod_cast h)]; ring
      · refine ⟨-Y i, ?_, fun x hx => (hb1 i x hx).2, fun x hx => (hb0 i x hx).2⟩
        rw [abs_of_pos (by exact_mod_cast h)]; ring
    rw [key y]
    have c1 := shift_bound (by linarith) j hy1
    have c0 := shift_bound (by linarith) j hy0
    rw [hy] at c1 c0
    refine (norm_add_le _ _).trans ((add_le_add c1 c0).trans (le_of_eq ?_))
    ring
  have hl := hlim.mul_const (Real.pi / 2)
  rw [zero_mul] at hl
  exact norm_le_zero_iff.1 (ge_of_tendsto' hl hbd)

theorem real_nhds : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) :=
  tendsto_nhdsWithin_iff.2 ⟨(Complex.continuous_ofReal.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds, by
    filter_upwards [self_mem_nhdsWithin] with x hx; simpa using hx⟩

/-- **[Proposition 24.2]** -/
theorem ang_statement : AngStatement := by
  intro Q hQ hp Y m hY hm hl
  have hpi := Real.pi_pos
  -- the period holds everywhere
  have hpc : ∀ z : ℂ, Q (z + Real.pi / 2) = Q z := by
    have h1 : AnalyticOnNhd ℂ (fun z => Q (z + Real.pi / 2)) Set.univ := (hQ.comp (by fun_prop)).differentiableOn.analyticOnNhd isOpen_univ
    have h2 : AnalyticOnNhd ℂ Q Set.univ := hQ.differentiableOn.analyticOnNhd isOpen_univ
    have h3 : ∃ᶠ z in 𝓝[≠] (0 : ℂ), Q (z + Real.pi / 2) = Q z :=
      real_nhds.frequently (Eventually.frequently (Eventually.of_forall fun x => by have := hp x; push_cast at this; exact this))
    intro z
    exact congrFun (h1.eq_of_frequently_eq h2 h3) z
  have hco : ∀ j : ℤ, ((0 : ℕ) : ℤ) < |j| → ∫ x in (-(Real.pi / 8))..(3 * Real.pi / 8), Q x * Complex.exp (-(4 * j * x * I)) = 0 := by
    intro j hj
    have hj0 : j ≠ 0 := by rintro rfl; simp at hj
    have hj1 : (1 : ℝ) ≤ |(j : ℝ)| := by
      have : 1 ≤ |j| := by exact_mod_cast hj
      exact_mod_cast this
    have hm0 : ∀ i, 0 ≤ m i := fun i => (norm_nonneg _).trans (hm i 0).1
    have hY0 : ∀ᶠ i in atTop, 0 ≤ Y i := hY.eventually_ge_atTop 0
    have := coef_zero (G₀ := Q) (G₁ := Q) hQ.differentiableOn hQ.differentiableOn (fun _ => rfl) (fun t => by
        rw [← hpc]; congr 1; push_cast; ring) (Y := Y) (m := m) hj0
      (fun i x _ => ⟨by simpa [mul_comm] using (hm i x).1, by simpa [mul_comm, sub_eq_add_neg] using (hm i x).2⟩)
      (fun i x _ => ⟨by simpa [mul_comm] using (hm i x).1, by simpa [mul_comm, sub_eq_add_neg] using (hm i x).2⟩)
      (squeeze_zero' (Eventually.of_forall fun i => mul_nonneg (hm0 i) (Real.exp_pos _).le) (by
        filter_upwards [hY0] with i hi
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (hm0 i)
        nlinarith) hl)
    rwa [intervalIntegral.integral_add_adjacent_intervals] at this <;>
      exact (Continuous.intervalIntegrable (by have := hQ.continuous; fun_prop) _ _)
  have hc : ∀ θ : ℝ, Q θ = Q 0 := by
    have h := finite_fourier (Ψ := fun x : ℝ => Q x) (hQ.continuous.comp Complex.continuous_ofReal) (fun x => by push_cast; exact hpc x) 0 hco
    intro θ
    have h1 := h θ; have h2 := h 0
    simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one, Complex.ofReal_zero] at h1 h2
    rw [h1, h2]
  have h1 : AnalyticOnNhd ℂ Q Set.univ := hQ.differentiableOn.analyticOnNhd isOpen_univ
  have h3 : ∃ᶠ z in 𝓝[≠] (0 : ℂ), Q z = Q 0 := real_nhds.frequently (Eventually.frequently (Eventually.of_forall hc))
  have := h1.eq_of_frequently_eq analyticOnNhd_const h3
  intro x y; rw [congrFun this x, congrFun this y]

end Fences.LS
#print axioms Fences.LS.ang_statement

import Fences.LsP4
import Fences.LsA8

/-! Measures on the plane with bounded mass on unit boxes, vague limits, Fourier transforms. (For [Theorem 25.1].) -/

namespace Fences.LS
open Filter Topology MeasureTheory ComplexConjugate
open Complex (I)
open scoped ENNReal

/-! ### the weight -/

noncomputable def wQ (x : ℂ) : ℝ := ((1 + x.re ^ 2) * (1 + x.im ^ 2))⁻¹
theorem wQ_pos (x : ℂ) : 0 < wQ x := by unfold wQ; positivity
theorem wQ_cont : Continuous wQ := by unfold wQ; exact Continuous.inv₀ (by fun_prop) fun x => by positivity
theorem wQ_le (x : ℂ) : wQ x ≤ 1 := by unfold wQ; exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg x.re, sq_nonneg x.im, mul_nonneg (sq_nonneg x.re) (sq_nonneg x.im)])
theorem wQ_ge (x : ℂ) : ((1 + ‖x‖ ^ 2) ^ 2)⁻¹ ≤ wQ x := by
  unfold wQ; rw [Complex.sq_norm, Complex.normSq_apply]
  gcongr; nlinarith [sq_nonneg x.re, sq_nonneg x.im, mul_nonneg (sq_nonneg x.re) (sq_nonneg x.im), sq_nonneg (x.re ^ 2), sq_nonneg (x.im ^ 2)]

/-- the closed unit box around `n` -/
def Bx (n : ℤ × ℤ) : Set ℂ := {x | |x.re - n.1| ≤ 1 / 2 ∧ |x.im - n.2| ≤ 1 / 2}

theorem box_sum : ∃ C : ℝ, 0 < C ∧ ∀ (ν : Measure ℂ) (A : ℝ), 0 ≤ A → (∀ n, ν (Bx n) ≤ ENNReal.ofReal A) → ∫⁻ x, ENNReal.ofReal (wQ x) ∂ν ≤ ENNReal.ofReal (C * A) := by
  have hs : Summable fun n : ℤ => (1 + (n : ℝ) ^ 2)⁻¹ := by
    have h1 : Summable fun n : ℕ => (1 + (n : ℝ) ^ 2)⁻¹ := by
      refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) ((summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 (by norm_num : 1 < 2)) |>.mul_left 2)
      push_cast; rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [sq_nonneg ((n : ℝ) - 1)]
    refine Summable.of_nat_of_neg ?_ ?_ <;> simpa using h1
  have hs2 : Summable fun n : ℤ × ℤ => 9 * ((1 + (n.1 : ℝ) ^ 2)⁻¹ * (1 + (n.2 : ℝ) ^ 2)⁻¹) := (hs.mul_of_nonneg hs (fun _ => by positivity) fun _ => by positivity).mul_left 9
  have hpos : ∀ n : ℤ × ℤ, 0 ≤ 9 * ((1 + (n.1 : ℝ) ^ 2)⁻¹ * (1 + (n.2 : ℝ) ^ 2)⁻¹) := fun n => by positivity
  set C := ∑' n : ℤ × ℤ, 9 * ((1 + (n.1 : ℝ) ^ 2)⁻¹ * (1 + (n.2 : ℝ) ^ 2)⁻¹) with hC
  have hC0 : 0 < C := hs2.tsum_pos hpos (0, 0) (by positivity)
  refine ⟨C, hC0, fun ν A hA h => ?_⟩
  have hcov : (⋃ n, Bx n) = Set.univ := by
    refine Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ⟨(round x.re, round x.im), ?_⟩
    exact ⟨abs_sub_round _, abs_sub_round _⟩
  have hw : ∀ n, ∀ x ∈ Bx n, wQ x ≤ 9 * ((1 + (n.1 : ℝ) ^ 2)⁻¹ * (1 + (n.2 : ℝ) ^ 2)⁻¹) := fun n x hx => by
    have key : ∀ (a : ℝ) (k : ℤ), |a - k| ≤ 1 / 2 → 1 + (k : ℝ) ^ 2 ≤ 3 * (1 + a ^ 2) := fun a k h => by
      have h1 := abs_le.1 h; nlinarith [sq_nonneg (a + (a - k)), sq_nonneg (a - k)]
    have a1 := key _ _ hx.1; have a2 := key _ _ hx.2
    unfold wQ; rw [← mul_inv, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    calc _ = (1 + (n.1 : ℝ) ^ 2) * (1 + (n.2 : ℝ) ^ 2) := one_mul _
      _ ≤ (3 * (1 + x.re ^ 2)) * (3 * (1 + x.im ^ 2)) := by gcongr
      _ = _ := by ring
  calc ∫⁻ x, ENNReal.ofReal (wQ x) ∂ν = ∫⁻ x in ⋃ n, Bx n, ENNReal.ofReal (wQ x) ∂ν := by rw [hcov, Measure.restrict_univ]
    _ ≤ ∑' n, ∫⁻ x in Bx n, ENNReal.ofReal (wQ x) ∂ν := lintegral_iUnion_le _ _
    _ ≤ ∑' n : ℤ × ℤ, ENNReal.ofReal (9 * ((1 + (n.1 : ℝ) ^ 2)⁻¹ * (1 + (n.2 : ℝ) ^ 2)⁻¹)) * ENNReal.ofReal A := by
        refine ENNReal.tsum_le_tsum fun n => ?_
        have hm : MeasurableSet {x : ℂ | |x.re - n.1| ≤ 1 / 2 ∧ |x.im - n.2| ≤ 1 / 2} :=
          (measurableSet_le (f := fun x : ℂ => |x.re - n.1|) (by fun_prop) measurable_const).inter (measurableSet_le (f := fun x : ℂ => |x.im - n.2|) (by fun_prop) measurable_const)
        calc _ ≤ ∫⁻ _x in Bx n, ENNReal.ofReal (9 * ((1 + (n.1 : ℝ) ^ 2)⁻¹ * (1 + (n.2 : ℝ) ^ 2)⁻¹)) ∂ν := setLIntegral_mono' hm fun x hx => ENNReal.ofReal_le_ofReal (hw n x hx)
          _ = _ * ν (Bx n) := setLIntegral_const _ _
          _ ≤ _ := by gcongr; exact h n
    _ = _ := by rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg hpos hs2, ← ENNReal.ofReal_mul hC0.le]

/-- the measures of moderate growth -/
def WB (A : ℝ) (ν : Measure ℂ) : Prop := ∫⁻ x, ENNReal.ofReal (wQ x) ∂ν ≤ ENNReal.ofReal A

theorem WB.int {A : ℝ} {ν : Measure ℂ} (h : WB A ν) (hA : 0 ≤ A) : Integrable wQ ν ∧ ∫ x, wQ x ∂ν ≤ A := by
  have h1 : Integrable wQ ν := ⟨wQ_cont.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => (wQ_pos x).le)]; exact h.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨h1, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff hA, ofReal_integral_eq_lintegral_ofReal h1 (ae_of_all _ fun x => (wQ_pos x).le)]; exact h

theorem WB.bd {A : ℝ} {ν : Measure ℂ} (h : WB A ν) (hA : 0 ≤ A) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℂ → E} (hf : AEStronglyMeasurable f ν) {C : ℝ} (hC : 0 ≤ C) (hb : ∀ x, ‖f x‖ ≤ C * wQ x) :
    Integrable f ν ∧ ‖∫ x, f x ∂ν‖ ≤ C * A := by
  obtain ⟨h1, h2⟩ := h.int hA
  refine ⟨(h1.const_mul C).mono' hf (ae_of_all _ hb), (norm_integral_le_of_norm_le (h1.const_mul C) (ae_of_all _ hb)).trans ?_⟩
  rw [integral_const_mul]; gcongr

theorem cut_supp (R : ℝ) : HasCompactSupport (cut R) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) (R + 1)) fun x hx => cut_zero ?_
  rw [mem_closedBall_zero_iff, not_le] at hx; exact hx.le

/-- vague limits -/
theorem Vague.wb {A : ℝ} (hA : 0 ≤ A) {ν : ℕ → Measure ℂ} {μ : Measure ℂ} [IsLocallyFiniteMeasure μ] (hv : Vague ν μ) (h : ∀ᶠ i in atTop, WB A (ν i)) : WB A μ := by
  have h1 : ∀ R : ℕ, ∫⁻ x, ENNReal.ofReal (cut R x * wQ x) ∂μ ≤ ENNReal.ofReal A := fun R => by
    have hc : Continuous fun x => cut R x * wQ x := (cut_cont R).mul wQ_cont
    have hs : HasCompactSupport fun x => cut R x * wQ x := (cut_supp R).mul_right
    have h0 : ∀ x, 0 ≤ cut R x * wQ x := fun x => mul_nonneg (cut_mem _ x).1 (wQ_pos x).le
    rw [← ofReal_integral_eq_lintegral_ofReal (hc.integrable_of_hasCompactSupport hs) (ae_of_all _ h0)]
    refine ENNReal.ofReal_le_ofReal (le_of_tendsto (hv _ hc hs) ?_)
    filter_upwards [h] with i hi
    have := hi.bd hA (f := fun x => cut R x * wQ x) hc.aestronglyMeasurable zero_le_one fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (h0 x)]; exact mul_le_mul_of_nonneg_right (cut_mem _ x).2 (wQ_pos x).le
    rw [one_mul] at this; exact (le_abs_self _).trans this.2
  refine le_of_tendsto' (lintegral_tendsto_of_tendsto_of_monotone (f := fun (R : ℕ) x => ENNReal.ofReal (cut R x * wQ x)) (fun R => ((cut_cont R).mul wQ_cont).measurable.ennreal_ofReal.aemeasurable) (ae_of_all _ fun x R S hRS => ?_) (ae_of_all _ fun x => ?_)) h1
  · refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (wQ_pos x).le)
    have : (R : ℝ) ≤ S := by exact_mod_cast hRS
    unfold cut; gcongr
  · refine tendsto_const_nhds.congr' ?_
    obtain ⟨n, hn⟩ := exists_nat_ge ‖x‖
    filter_upwards [eventually_ge_atTop n] with R hR
    rw [cut_one (hn.trans (by exact_mod_cast hR)), one_mul]

theorem Vague.lim {A : ℝ} (hA : 0 ≤ A) {ν : ℕ → Measure ℂ} {μ : Measure ℂ} [IsLocallyFiniteMeasure μ] (hv : Vague ν μ) (h : ∀ᶠ i in atTop, WB A (ν i)) {f : ℂ → ℝ} (hf : Continuous f) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ x, |f x| ≤ C * wQ x / (1 + ‖x‖)) : Tendsto (fun i => ∫ x, f x ∂ν i) atTop (𝓝 (∫ x, f x ∂μ)) := by
  have hμ := hv.wb hA h
  rw [Metric.tendsto_atTop']
  intro ε hε
  set R : ℝ := 4 * (C * A + 1) / ε with hR
  have hR0 : 0 < R := by positivity
  have hsm : C / R * A ≤ ε / 4 := by rw [hR, div_div_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  have hc : Continuous fun x => f x * cut R x := hf.mul (cut_cont R)
  have hs : HasCompactSupport fun x => f x * cut R x := (cut_supp R).mul_left
  have hfb : ∀ x, ‖f x‖ ≤ C * wQ x := fun x => (hb x).trans (div_le_self (mul_nonneg hC (wQ_pos x).le) (by linarith [norm_nonneg x]))
  have tail : ∀ {ν : Measure ℂ}, WB A ν → |∫ x, f x ∂ν - ∫ x, f x * cut R x ∂ν| ≤ ε / 4 := fun {ν} hν => by
    have i1 := (hν.bd hA hf.aestronglyMeasurable hC hfb).1
    have i2 : Integrable (fun x => f x * cut R x) ν := (hν.bd hA hc.aestronglyMeasurable hC fun x => by
      rw [norm_mul, Real.norm_of_nonneg (cut_mem R x).1]; exact (mul_le_of_le_one_right (norm_nonneg _) (cut_mem R x).2).trans (hfb x)).1
    rw [← integral_sub i1 i2]
    refine le_trans (hν.bd hA (f := fun x => f x - f x * cut R x) (hf.sub hc).aestronglyMeasurable (by positivity : 0 ≤ C / R) fun x => ?_).2 hsm
    rw [show f x - f x * cut R x = f x * (1 - cut R x) by ring, norm_mul, Real.norm_of_nonneg (by linarith [(cut_mem R x).2] : 0 ≤ 1 - cut R x)]
    rcases le_total ‖x‖ R with hx | hx
    · rw [cut_one hx, sub_self, mul_zero]; exact mul_nonneg (by positivity) (wQ_pos x).le
    · calc ‖f x‖ * (1 - cut R x) ≤ C * wQ x / (1 + ‖x‖) * 1 := mul_le_mul (hb x) (by linarith [(cut_mem R x).1]) (by linarith [(cut_mem R x).2]) (by have := (wQ_pos x).le; positivity)
        _ ≤ C * wQ x / R := by rw [mul_one]; have := (wQ_pos x).le; gcongr; linarith
        _ = _ := by ring
  obtain ⟨n, hn⟩ := Metric.tendsto_atTop'.1 (hv _ hc hs) (ε / 4) (by positivity)
  obtain ⟨n', hn'⟩ := eventually_atTop.1 h
  refine ⟨max n n', fun i hi => ?_⟩
  have h1 := hn i ((le_max_left _ _).trans_lt hi)
  have h2 := tail (hn' i ((le_max_right _ _).trans hi.le)); have h3 := tail hμ
  rw [Real.dist_eq] at h1 ⊢
  rw [abs_le] at h2 h3; rw [abs_lt] at h1 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-! ### the mass of the Fourier transform -/

theorem gauss_wQ (x : ℂ) : Real.exp (-‖x‖ ^ 2 / 4) ≤ 16 * wQ x := by
  set s := ‖x‖ ^ 2 with hs
  have hs0 : 0 ≤ s := by positivity
  have h1 : (1 + s / 2) ^ 2 ≤ 16 * Real.exp (s / 4) := by
    have h2 : 1 + s / 2 ≤ 4 * Real.exp (s / 8) := by have := Real.add_one_le_exp (s / 8); linarith
    calc (1 + s / 2) ^ 2 ≤ (4 * Real.exp (s / 8)) ^ 2 := by gcongr
      _ = 16 * (Real.exp (s / 8) * Real.exp (s / 8)) := by ring
      _ = _ := by rw [← Real.exp_add]; congr 2; ring
  have h3 : (1 + x.re ^ 2) * (1 + x.im ^ 2) ≤ (1 + s / 2) ^ 2 := by
    rw [hs, Complex.sq_norm, Complex.normSq_apply]; nlinarith [sq_nonneg (x.re ^ 2 - x.im ^ 2)]
  unfold wQ
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), neg_div, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
  linarith

theorem gauss_int2 (c x : ℂ) : ∫ p : ℂ, Complex.exp (-(‖p - c‖ ^ 2 : ℝ)) * Complex.exp (-(I * ip p x)) = Complex.exp (-(I * ip c x)) * (Real.pi * Real.exp (-‖x‖ ^ 2 / 4) : ℝ) := by
  rw [← integral_add_right_eq_self _ c]
  have h1 := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := ℂ) (b := 1) (by simp) (-I) x
  have h2 : ∀ p : ℂ, Complex.exp (-(‖p + c - c‖ ^ 2 : ℝ)) * Complex.exp (-(I * ip (p + c) x)) = Complex.exp (-(I * ip c x)) * Complex.exp (-1 * ‖p‖ ^ 2 + -I * inner ℝ x p) := fun p => by
    rw [add_sub_cancel_right, ← Complex.exp_add, ← Complex.exp_add]; congr 1
    have : (inner ℝ x p : ℝ) = ip p x := by rw [Complex.inner]; simp [ip]
    rw [this, show ip (p + c) x = ip p x + ip c x by simp [ip]; ring]; push_cast; ring
  simp_rw [h2]
  rw [integral_const_mul, h1, Complex.finrank_real_complex]
  congr 1
  rw [show (((2 : ℕ) : ℂ) / 2) = 1 by norm_num, Complex.cpow_one, div_one, Complex.ofReal_mul, Complex.ofReal_exp]
  congr 2; rw [neg_sq, Complex.I_sq]; push_cast; ring

theorem FT_ball {A : ℝ} (hA : 0 ≤ A) {ν : Measure ℂ} [IsFiniteMeasure ν] (h : WB A ν) {F : ℂ → ℝ} (h0 : ∀ p, 0 ≤ F p) (hF : ∀ p, FT ν p = F p) (c : ℂ) :
    Integrable (fun p => Real.exp (-‖p - c‖ ^ 2) * F p) ∧ ∫ p, Real.exp (-‖p - c‖ ^ 2) * F p ≤ 16 * Real.pi * A := by
  have hgi : Integrable fun p : ℂ => Real.exp (-‖p - c‖ ^ 2) := by
    have h1 := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := ℂ) (b := 1) (by simp) 0 0).norm
    have h2 : Integrable fun p : ℂ => Real.exp (-‖p‖ ^ 2) := h1.congr (ae_of_all _ fun p => by simp only; rw [Complex.norm_exp]; congr 1; simp [← Complex.ofReal_pow])
    exact h2.comp_sub_right c
  have hFc : Continuous F := by
    have : F = fun p => (FT ν p).re := by funext p; rw [hF, Complex.ofReal_re]
    rw [this]; exact Complex.continuous_re.comp (FT_cont ν)
  have hFb : ∀ p, ‖F p‖ ≤ ν.real Set.univ := fun p => by
    have h1 : ‖FT ν p‖ ≤ ν.real Set.univ := by
      unfold FT
      refine (norm_integral_le_of_norm_le_const (C := 1) (ae_of_all _ fun x => ?_)).trans (by rw [one_mul])
      rw [show -(I * ((ip p x : ℝ) : ℂ)) = ((-ip p x : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    rwa [hF, Complex.norm_real] at h1
  have hi : Integrable (fun p => Real.exp (-‖p - c‖ ^ 2) * F p) := hgi.mul_bdd (c := ν.real Set.univ) hFc.aestronglyMeasurable (ae_of_all _ hFb)
  refine ⟨hi, ?_⟩
  have e1 : ((∫ p, Real.exp (-‖p - c‖ ^ 2) * F p : ℝ) : ℂ) = ∫ x, Complex.exp (-(I * ip c x)) * (Real.pi * Real.exp (-‖x‖ ^ 2 / 4) : ℝ) ∂ν := by
    rw [← integral_complex_ofReal]
    have h1 : ∀ p : ℂ, ((Real.exp (-‖p - c‖ ^ 2) * F p : ℝ) : ℂ) = ∫ x, Complex.exp (-(‖p - c‖ ^ 2 : ℝ)) * Complex.exp (-(I * ip p x)) ∂ν := fun p => by
      rw [integral_const_mul]; change _ = _ * FT ν p; rw [hF]; push_cast; rfl
    simp_rw [h1]
    rw [integral_integral_swap]
    · exact integral_congr_ae (ae_of_all _ fun x => gauss_int2 c x)
    · refine ((hgi.comp_fst ν).mono' ?_ (ae_of_all _ fun z => ?_))
      · refine Continuous.aestronglyMeasurable ?_
        have : Continuous fun z : ℂ × ℂ => ip z.1 z.2 := by unfold ip; fun_prop
        change Continuous fun z : ℂ × ℂ => Complex.exp (-(‖z.1 - c‖ ^ 2 : ℝ)) * Complex.exp (-(I * ip z.1 z.2)); fun_prop
      · change ‖Complex.exp (-(‖z.1 - c‖ ^ 2 : ℝ)) * Complex.exp (-(I * ip z.1 z.2))‖ ≤ _
        rw [norm_mul, show -(I * ((ip z.1 z.2 : ℝ) : ℂ)) = ((-ip z.1 z.2 : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_exp]
        simp [← Complex.ofReal_pow]
  have h2 := (h.bd hA (f := fun x => Complex.exp (-(I * ip c x)) * (Real.pi * Real.exp (-‖x‖ ^ 2 / 4) : ℝ)) (Continuous.aestronglyMeasurable (by
      have : Continuous fun z : ℂ => ip c z := by unfold ip; fun_prop
      fun_prop)) (C := 16 * Real.pi) (by positivity) fun x => by
    rw [norm_mul, show -(I * ((ip c x : ℝ) : ℂ)) = ((-ip c x : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have := gauss_wQ x
    calc Real.pi * Real.exp (-‖x‖ ^ 2 / 4) ≤ Real.pi * (16 * wQ x) := by gcongr
      _ = _ := by ring).2
  rw [← e1, Complex.norm_real] at h2
  exact (le_abs_self _).trans h2

end Fences.LS

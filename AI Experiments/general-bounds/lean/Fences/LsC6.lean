import Fences.LsC5

/-! [Proposition 24.3]: the integral over the relative position is a product of two convolutions; control of the propagator -/

namespace Fences.LS
open Filter Topology MeasureTheory ComplexConjugate
open Complex (I)
open scoped Convolution

/-- the pair function -/
noncomputable def Ap (d : ℂ) : ℂ := ∫ v : ℂ, dC (d + v) * dC v

theorem dC_neg (x : ℂ) : dC (-x) = -dC x := by
  have := dC_rot (c := -1) (by simp) x
  simpa using this

theorem Ap_conv (d : ℂ) : (dC ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] dC) d = -Ap d := by
  unfold convolution Ap
  rw [← integral_neg_eq_self, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only [ContinuousLinearMap.mul_apply', dC_neg, sub_neg_eq_add]; ring

theorem Ap_rot {c : ℂ} (hc : ‖c‖ = 1) (d : ℂ) : Ap (c * d) = conj c ^ 2 * Ap d := by
  unfold Ap
  rw [← rot_integral hc, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [← mul_add, dC_rot hc]; ring

/-- the pair function is not zero -/
theorem Ap_ne : ∃ d : ℂ, d ≠ 0 ∧ Ap d ≠ 0 := by
  by_contra h
  push Not at h
  set e : ℂ → ℂ := fun x => Complex.exp (-(I * ip 1 x)) * dC x with he
  have h1 := dC_FT 1
  have h2 := integral_convolution (μ := (volume : Measure ℂ)) (ν := (volume : Measure ℂ)) (ContinuousLinearMap.mul ℂ ℂ) h1.1 h1.1
  have h3 : ∀ x : ℂ, x ≠ 0 → (e ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] e) x = 0 := fun x hx => by
    have : (e ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] e) x = Complex.exp (-(I * ip 1 x)) * (dC ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] dC) x := by
      unfold convolution
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      simp only [ContinuousLinearMap.mul_apply', he]
      have : Complex.exp (-(I * ip 1 x)) = Complex.exp (-(I * ip 1 v)) * Complex.exp (-(I * ip 1 (x - v))) := by
        rw [← Complex.exp_add]; congr 1; simp [ip]; ring
      rw [this]; ring
    rw [this, Ap_conv, h x hx]; simp
  have h4 : ∫ x : ℂ, (e ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] e) x = 0 := by
    refine integral_eq_zero_of_ae ?_
    have : ∀ᵐ x : ℂ, x ≠ 0 := by simp [ae_iff]
    exact this.mono fun x hx => h3 x hx
  rw [h4, h1.2] at h2
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  simp [hpi] at h2

theorem rot_ne {w : ℂ} (hw : w ≠ 0) : ∃ θ : ℝ, (Complex.exp (-(4 * θ) * I) * w).re ≠ w.re := by
  by_cases h : w.re = 0
  · refine ⟨Real.pi / 8, ?_⟩
    have e : Complex.exp (-(4 * ((Real.pi / 8 : ℝ) : ℂ)) * I) = -I := by
      rw [show (-(4 * ((Real.pi / 8 : ℝ) : ℂ)) * I) = -(Real.pi / 2 * I) by push_cast; ring, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
    rw [e, h]
    intro h2
    exact hw (Complex.ext h (by simpa using h2))
  · refine ⟨Real.pi / 4, ?_⟩
    have e : Complex.exp (-(4 * ((Real.pi / 4 : ℝ) : ℂ)) * I) = -1 := by
      rw [show (-(4 * ((Real.pi / 4 : ℝ) : ℂ)) * I) = -(Real.pi * I) by push_cast; ring, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
    rw [e]
    intro h2
    simp at h2
    exact h (by linarith)

/-- the integral over the relative position of the pairs -/
theorem pair_int {d : ℂ} (hd : d ≠ 0) : Integrable (fun y : ℂ => Iv ![d + y, 0 + y, d, 0]) ∧ ∫ y : ℂ, Iv ![d + y, 0 + y, d, 0] = Ap d ^ 2 := by
  have hg : Integrable fun v : ℂ => dC (d + v) * dC v := by simpa using two_int hd
  have hf : Integrable fun u : ℂ => dC (d - u) * dC (-u) := by
    have := hg.comp_neg
    simpa [sub_eq_add_neg] using this
  have hfv : ∫ u : ℂ, dC (d - u) * dC (-u) = Ap d := by
    unfold Ap; rw [← integral_neg_eq_self]; simp [sub_eq_add_neg]
  have e : (fun y : ℂ => Iv ![d + y, 0 + y, d, 0]) = ((fun u : ℂ => dC (d - u) * dC (-u)) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] (fun v : ℂ => dC (d + v) * dC v)) := by
    funext y; unfold Iv convolution
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only [Fin.prod_univ_four, ContinuousLinearMap.mul_apply', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [show d + y - u = d + (y - u) by ring, show 0 + y - u = y - u by ring, zero_sub]; ring
  rw [e]
  refine ⟨hf.integrable_convolution _ hg, ?_⟩
  rw [integral_convolution _ hf hg, hfv]
  simp only [ContinuousLinearMap.mul_apply']
  rw [show ∫ v : ℂ, dC (d + v) * dC v = Ap d from rfl]; ring

theorem exp_unit (θ : ℝ) : ‖Complex.exp (I * θ)‖ = 1 := by rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ
theorem conj_exp4 (θ : ℝ) : conj (Complex.exp (I * θ)) ^ 4 = Complex.exp (-(4 * θ) * I) := by
  rw [← Complex.exp_conj, ← Complex.exp_nat_mul]; congr 1; simp; ring

theorem vertex_statement : VertexStatement := by
  have hrot : ∀ (x : Fin 4 → ℂ) (θ : ℝ), F4 (fun i => Complex.exp (I * θ) * x i) = (Complex.exp (-(4 * θ) * I) * Iv x).re := fun x θ => by
    unfold F4; rw [Iv_rot (exp_unit θ), conj_exp4]
  obtain ⟨d, hd, hA⟩ := Ap_ne
  have hp := pair_int hd
  obtain ⟨x, hxi, hx⟩ : ∃ x : Fin 4 → ℂ, Function.Injective x ∧ Iv x ≠ 0 := by
    by_contra h
    push Not at h
    refine pow_ne_zero 2 hA ?_
    rw [← hp.2]
    refine integral_eq_zero_of_ae ?_
    have hs : ∀ᵐ y : ℂ, y ∉ ({0, d, -d} : Set ℂ) := (Set.Finite.countable (by simp)).ae_notMem _
    refine hs.mono fun y hy => h _ ?_
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hy
    obtain ⟨h0, h1, h2⟩ := hy
    have h3 : d + y ≠ 0 := fun h => h2 (by linear_combination h)
    intro i j hij
    have h1' := Ne.symm h1; have hd' := Ne.symm hd; have h0' := Ne.symm h0; have h3' := Ne.symm h3
    clear hp hrot hA h
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; simp at hij; first | exact hd hij | exact h0 hij | exact h1 hij | exact h3 hij | exact h1' hij | exact hd' hij | exact h0' hij | exact h3' hij)
  refine ⟨fun x hx => Iv_int hx, fun x t => by unfold F4; rw [Iv_trans], fun x => ?_, fun x => ?_, hrot, ⟨x, hxi, hx⟩, ?_, ?_⟩
  · unfold F4; rw [Iv_rot (by simp)]
    have : conj I ^ 4 = 1 := by rw [Complex.conj_I, neg_pow, Complex.I_pow_four]; norm_num
    rw [this, one_mul]
  · unfold F4; rw [Iv_conj, Complex.conj_re]
  · obtain ⟨θ, h⟩ := rot_ne hx
    exact ⟨x, θ, hxi, by rw [hrot]; exact h⟩
  · obtain ⟨θ, h⟩ := rot_ne (pow_ne_zero 2 hA)
    have hre : ∀ {f : ℂ → ℂ}, Integrable f → ∫ y, (f y).re = (∫ y, f y).re := fun hf => Complex.reCLM.integral_comp_comm hf
    refine ⟨![d, 0, d, 0], θ, by simpa using hd, by simpa using hd, ?_, ?_⟩
    · exact Complex.reCLM.integrable_comp hp.1
    · have hd' : Complex.exp (I * θ) * d ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) hd
      have hq := pair_int hd'
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero]
      unfold F4
      rw [hre hp.1, hre hq.1, hp.2, hq.2, Ap_rot (exp_unit θ)]
      rw [mul_pow, ← pow_mul, conj_exp4]
      exact h

/-! ### control: the propagator -/

theorem prop_deriv {r : ℝ} (hr : 0 < r) : HasDerivAt (fun r : ℝ => ∫ s in Set.Ioi (0 : ℝ), Real.pi / s * Real.exp (-s - r / (4 * s)))
    (∫ s in Set.Ioi (0 : ℝ), -(Real.pi / (4 * s ^ 2)) * Real.exp (-s - r / (4 * s))) r := by
  have hpi := Real.pi_pos
  have key : ∀ s : ℝ, 0 < s → ∀ q : ℝ, r / 2 < q → 1 / s ^ 2 * Real.exp (-s - q / (4 * s)) ≤ 128 / r ^ 2 * Real.exp (-1 * s) := fun s hs q hq => by
    have h := exp_sq_bound (t := r / (8 * s)) (by positivity)
    have h2 : Real.exp (-s - q / (4 * s)) ≤ Real.exp (-1 * s) * Real.exp (-(r / (8 * s))) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.2
      have : r / (8 * s) ≤ q / (4 * s) := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      linarith
    have h3 : 1 / s ^ 2 * Real.exp (-(r / (8 * s))) ≤ 128 / r ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have : (r / (8 * s)) ^ 2 = 1 / s ^ 2 * r ^ 2 / 64 := by field_simp; norm_num
      rw [this] at h; linarith
    calc _ ≤ 1 / s ^ 2 * (Real.exp (-1 * s) * Real.exp (-(r / (8 * s)))) := by gcongr
      _ = (1 / s ^ 2 * Real.exp (-(r / (8 * s)))) * Real.exp (-1 * s) := by ring
      _ ≤ _ := by gcongr
  have hdom := (integrableOn_exp_mul_Ioi (show (-1 : ℝ) < 0 by norm_num) 0)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Set.Ioi (0 : ℝ))) (F := fun r s => Real.pi / s * Real.exp (-s - r / (4 * s)))
    (F' := fun r s => -(Real.pi / (4 * s ^ 2)) * Real.exp (-s - r / (4 * s))) (bound := fun s => Real.pi / 4 * (128 / r ^ 2) * Real.exp (-1 * s)) (s := Set.Ioi (r / 2)) (Ioi_mem_nhds (by linarith)) ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact Eventually.of_forall fun q => Measurable.aestronglyMeasurable (by fun_prop)
  · refine (((integrableOn_exp_mul_Ioi (show (-(1 / 2) : ℝ) < 0 by norm_num) 0)).const_mul (Real.pi * (256 / r ^ 2))).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ?_))
    have hs : 0 < s := hs
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 := key s hs r (by linarith)
    have h2 : s * Real.exp (-1 * s) ≤ 2 * Real.exp (-(1 / 2) * s) := by
      have := Real.add_one_le_exp (s / 2)
      have h3 : Real.exp (-(1 / 2) * s) = Real.exp (s / 2) * Real.exp (-1 * s) := by rw [← Real.exp_add]; congr 1; ring
      rw [h3]; nlinarith [Real.exp_pos (-1 * s)]
    calc _ = Real.pi * s * (1 / s ^ 2 * Real.exp (-s - r / (4 * s))) := by field_simp
      _ ≤ Real.pi * s * (128 / r ^ 2 * Real.exp (-1 * s)) := by gcongr
      _ = Real.pi * (128 / r ^ 2) * (s * Real.exp (-1 * s)) := by ring
      _ ≤ Real.pi * (128 / r ^ 2) * (2 * Real.exp (-(1 / 2) * s)) := by gcongr
      _ = _ := by ring
  · exact Measurable.aestronglyMeasurable (by fun_prop)
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs q hq => ?_)
    have hs : 0 < s := hs
    rw [norm_mul, norm_neg, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    calc _ = Real.pi / 4 * (1 / s ^ 2 * Real.exp (-s - q / (4 * s))) := by field_simp
      _ ≤ Real.pi / 4 * (128 / r ^ 2 * Real.exp (-1 * s)) := mul_le_mul_of_nonneg_left (key s hs q hq) (by positivity)
      _ = _ := by ring
  · exact hdom.const_mul _
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs q hq => ?_)
    have hs : s ≠ 0 := (show 0 < s from hs).ne'
    have h1 : HasDerivAt (fun q : ℝ => -s - q / (4 * s)) (-(1 / (4 * s))) q := by
      simpa using ((hasDerivAt_id q).div_const (4 * s)).const_sub (-s)
    convert (h1.exp.const_mul (Real.pi / s)) using 1
    field_simp

theorem prop_statement : PropStatement := by
  refine ⟨fun x hx => ?_, ?_, fun p => (prop_FT p).2⟩
  · have hn : 0 < ‖x‖ ^ 2 := by have := norm_pos_iff.2 hx; positivity
    have h1 := (prop_deriv hn).comp_hasFDerivAt x (hasStrictFDerivAt_norm_sq x).hasFDerivAt
    refine h1.congr_fderiv ?_
    have e : ∫ s in Set.Ioi (0 : ℝ), -(Real.pi / (4 * s ^ 2)) * Real.exp (-s - ‖x‖ ^ 2 / (4 * s)) = -(1 / 2) * ∫ s in Set.Ioi (0 : ℝ), Real.pi / (2 * s ^ 2) * Real.exp (-s - ‖x‖ ^ 2 / (4 * s)) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      simp only; ring
    rw [e]
    ext h
    simp only [dC]
    simp [Complex.inner, Complex.mul_re, Complex.mul_im]
    ring
  · have := (prop_FT 0).1
    simp only [ip, Complex.zero_re, Complex.zero_im, zero_mul, add_zero, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, one_mul] at this
    exact Complex.reCLM.integrable_comp this

end Fences.LS
#print axioms Fences.LS.vertex_statement
#print axioms Fences.LS.prop_statement

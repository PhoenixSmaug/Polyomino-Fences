import Fences.LsG3

/-! The isoperimetric deficit of a convex polygon in terms of the Fourier coefficients of its edge directions -/

namespace Fences.LS
open Filter Topology MeasureTheory ComplexConjugate Finset
open Complex (I)

/-- the Fourier coefficients of `(π - x) sin x` on `[0, 2π]` -/
noncomputable def kap (k : ℤ) : ℝ := if k ^ 2 = 1 then 1 / 4 else -1 / ((k : ℝ) ^ 2 - 1)

theorem exp_int (m : ℤ) : ∫ x in (0 : ℝ)..2 * Real.pi, ((Real.pi - x : ℝ) : ℂ) * Complex.exp (-(I * m * x)) = if m = 0 then 0 else 2 * Real.pi / (I * m) := by
  split_ifs with h
  · subst h
    have : ∀ x : ℝ, ((Real.pi - x : ℝ) : ℂ) * Complex.exp (-(I * (0 : ℤ) * x)) = ((Real.pi - x : ℝ) : ℂ) := fun x => by simp
    simp only [this]
    rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_sub (by simp) (by simp), integral_id]; simp; ring_nf
  · have hm : (I * m : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast h)
    have hd : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt (fun x : ℝ => -(((Real.pi - x : ℝ) : ℂ) * Complex.exp (-(I * m * x))) / (I * m) + Complex.exp (-(I * m * x)) / (I * m) ^ 2) (((Real.pi - x : ℝ) : ℂ) * Complex.exp (-(I * m * x))) x := fun x _ => by
      have e1 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
      have h1 : HasDerivAt (fun x : ℝ => ((Real.pi - x : ℝ) : ℂ)) (-1) x := by
        have := e1.const_sub (Real.pi : ℂ); simpa using this
      have h2 : HasDerivAt (fun x : ℝ => Complex.exp (-(I * m * x))) (Complex.exp (-(I * m * x)) * -(I * m * 1)) x := (e1.const_mul (I * m)).neg.cexp
      convert (((h1.mul h2).neg.div_const (I * m)).add (h2.div_const ((I * m) ^ 2))) using 1
      field_simp; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by apply Continuous.intervalIntegrable; fun_prop)]
    have e2 : Complex.exp (-(I * m * ((2 * Real.pi : ℝ) : ℂ))) = 1 := by
      rw [show -(I * m * ((2 * Real.pi : ℝ) : ℂ)) = (-m : ℤ) * (2 * Real.pi * I) by push_cast; ring]; exact Complex.exp_int_mul_two_pi_mul_I _
    rw [e2]; simp; field_simp; ring

theorem sq1 {k : ℤ} (h : k ^ 2 = 1) : k = 1 ∨ k = -1 := by
  have : (k - 1) * (k + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.1 this with h | h <;> omega

theorem kap_eq (k : ℤ) : (kap k : ℂ) = 1 / (2 * Real.pi) * (1 / (2 * I) * ((if k - 1 = 0 then 0 else 2 * Real.pi / (I * (k - 1 : ℤ))) - (if k + 1 = 0 then 0 else 2 * Real.pi / (I * (k + 1 : ℤ))))) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  unfold kap
  by_cases h1 : k = 1
  · subst h1; norm_num; field_simp; norm_num
  by_cases h2 : k = -1
  · subst h2; norm_num; field_simp; norm_num
  have h3 : k ^ 2 ≠ 1 := fun h => by rcases sq1 h with h | h <;> contradiction
  have h4 : k - 1 ≠ 0 := by omega
  have h5 : k + 1 ≠ 0 := by omega
  rw [ite_eq_right h3, ite_eq_right h4, ite_eq_right h5]
  have h4' : ((k - 1 : ℤ) : ℂ) ≠ 0 := by exact_mod_cast h4
  have h5' : ((k + 1 : ℤ) : ℂ) ≠ 0 := by exact_mod_cast h5
  have h6 : ((k : ℂ) ^ 2 - 1) ≠ 0 := by
    have : ((k : ℂ) ^ 2 - 1) = ((k - 1 : ℤ) : ℂ) * ((k + 1 : ℤ) : ℂ) := by push_cast; ring
    rw [this]; exact mul_ne_zero h4' h5'
  push_cast at *
  field_simp
  rw [Complex.I_sq]; ring

theorem kap_summable : Summable kap := by
  have h : Summable fun k : ℤ => 4 * (1 / (k : ℝ) ^ 2) + if k = 0 then 1 else 0 :=
    ((Real.summable_one_div_int_pow.2 (by norm_num)).mul_left 4).add (hasSum_ite_eq (0 : ℤ) (1 : ℝ)).summable
  refine Summable.of_norm_bounded h fun k => ?_
  unfold kap
  by_cases h0 : k = 0
  · subst h0; norm_num
  by_cases h1 : k ^ 2 = 1
  · have : (k : ℝ) ^ 2 = 1 := by exact_mod_cast h1
    simp only [h1, h0, ite_true, ite_false, this]; norm_num
  · have h2 : (2 : ℝ) ≤ (k : ℝ) ^ 2 := by
      have h3 : 0 < k ^ 2 := by positivity
      exact_mod_cast (by omega : 2 ≤ k ^ 2)
    simp only [h1, h0, ite_false, add_zero]
    rw [Real.norm_eq_abs, abs_div, abs_neg, abs_one, abs_of_pos (by linarith), mul_one_div, div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith

theorem kser {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 2 * Real.pi) : HasSum (fun k : ℤ => (kap k : ℂ) * Complex.exp (I * k * x)) (((Real.pi - x) * Real.sin x : ℝ) : ℂ) := by
  haveI : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hpi := Real.pi_pos
  let f : ℝ → ℂ := fun x => (((Real.pi - x) * Real.sin x : ℝ) : ℂ)
  have hf : Continuous f := by fun_prop
  have hper : f 0 = f (0 + 2 * Real.pi) := by simp [f]
  let F : C(AddCircle (2 * Real.pi), ℂ) := ⟨AddCircle.liftIco (2 * Real.pi) 0 f, AddCircle.liftIco_continuous hper hf.continuousOn⟩
  have hcoef : ∀ k : ℤ, fourierCoeff F k = kap k := fun k => by
    rw [kap_eq, ← exp_int, ← exp_int]
    show fourierCoeff (AddCircle.liftIco (2 * Real.pi) 0 f) k = _
    rw [fourierCoeff_liftIco_eq, fourierCoeffOn_eq_integral]
    rw [← intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop), ← intervalIntegral.integral_const_mul]
    rw [zero_add, sub_zero, Complex.real_smul]
    congr 1
    · push_cast; ring
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp only [f, smul_eq_mul]
    rw [fourier_coe_apply]
    have e1 : Complex.exp (2 * Real.pi * I * ((-k : ℤ) : ℂ) * y / ((2 * Real.pi : ℝ) : ℂ)) = Complex.exp (-(I * k * y)) := by
      congr 1; have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
      push_cast; field_simp
    have e2 : ((Real.sin y : ℝ) : ℂ) = (Complex.exp (y * I) - Complex.exp (-y * I)) * (1 / (2 * I)) := by
      rw [Complex.ofReal_sin, Complex.sin]
      field_simp; rw [Complex.I_sq]; ring
    have e3 : Complex.exp (-(I * ((k - 1 : ℤ) : ℂ) * y)) = Complex.exp (-(I * k * y)) * Complex.exp (y * I) := by rw [← Complex.exp_add]; congr 1; push_cast; ring
    have e4 : Complex.exp (-(I * ((k + 1 : ℤ) : ℂ) * y)) = Complex.exp (-(I * k * y)) * Complex.exp (-y * I) := by rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [e1, e3, e4]; push_cast at e2 ⊢; rw [e2]; ring
  have hs : Summable (fourierCoeff F) := by
    rw [show fourierCoeff F = fun k => (kap k : ℂ) from funext hcoef]
    exact Complex.ofRealCLM.summable kap_summable
  have h := has_pointwise_sum_fourier_series_of_summable hs (x : AddCircle (2 * Real.pi))
  have hx : F (x : AddCircle (2 * Real.pi)) = f x := by
    show AddCircle.liftIco (2 * Real.pi) 0 f x = f x
    rcases h1.eq_or_lt with h | h
    · have e : (x : AddCircle (2 * Real.pi)) = ((0 : ℝ) : AddCircle (2 * Real.pi)) := by rw [h]; simpa using AddCircle.coe_period (2 * Real.pi)
      rw [e, AddCircle.liftIco_coe_apply ⟨le_rfl, by linarith⟩, h, hper]; simp
    · exact AddCircle.liftIco_coe_apply ⟨h0, by linarith⟩
  rw [hx] at h
  refine h.congr_fun fun k => ?_
  rw [hcoef, fourier_coe_apply, smul_eq_mul]; congr 2
  have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
  push_cast; field_simp

/-! ### polygons with sorted edges -/

/-- twice the signed area of the closed polygon -/
noncomputable def ar2 {N : ℕ} (v : Fin N → ℂ) : ℝ := ∑ i, ∑ j, if i < j then dt (v i) (v j) else 0
noncomputable def len1 {N : ℕ} (v : Fin N → ℂ) : ℝ := ∑ i, ‖v i‖
/-- the Fourier coefficients of the directions -/
noncomputable def sig {N : ℕ} (v : Fin N → ℂ) (k : ℤ) : ℂ := ∑ i, (‖v i‖ : ℂ) * Complex.exp (I * k * (v i).arg)

theorem sig_sq {N : ℕ} (v : Fin N → ℂ) (k : ℤ) : ((‖sig v k‖ ^ 2 : ℝ) : ℂ) = ∑ i, ∑ j, (‖v i‖ * ‖v j‖ : ℂ) * Complex.exp (I * k * ((v j).arg - (v i).arg)) := by
  have h : ((‖sig v k‖ ^ 2 : ℝ) : ℂ) = conj (sig v k) * sig v k := by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [h]; unfold sig; rw [map_sum, sum_mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  have : conj (I * k * ((v i).arg : ℂ)) = -(I * k * (v i).arg) := by simp
  rw [this, show I * k * (((v j).arg : ℂ) - (v i).arg) = -(I * k * (v i).arg) + I * k * (v j).arg by ring, Complex.exp_add]; ring

theorem dt_polar (v w : ℂ) : dt v w = ‖v‖ * ‖w‖ * Real.sin (w.arg - v.arg) := by
  unfold dt
  have a1 := Complex.norm_mul_cos_arg v; have a2 := Complex.norm_mul_sin_arg v
  have b1 := Complex.norm_mul_cos_arg w; have b2 := Complex.norm_mul_sin_arg w
  rw [Real.sin_sub, ← a1, ← a2, ← b1, ← b2]; ring

/-- **the deficit**: `2π · 2 area ≤ S² - |σ_k|²/(k² - 1)` -/
theorem deficit {N : ℕ} (v : Fin N → ℂ) (h0 : ∑ i, v i = 0) (hs : ∀ i j, i < j → (v i).arg ≤ (v j).arg) {k : ℤ} (hk : 2 ≤ k) :
    2 * Real.pi * ar2 v ≤ len1 v ^ 2 - ‖sig v k‖ ^ 2 / ((k : ℝ) ^ 2 - 1) := by
  have hpi := Real.pi_pos
  set θ : Fin N → ℝ := fun i => (v i).arg with hθ
  have hth : ∀ i, -Real.pi < θ i ∧ θ i ≤ Real.pi := fun i => ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
  -- the terms with the angles cancel
  have hz : ∑ i, ∑ j, (θ j - θ i) * dt (v i) (v j) = 0 := by
    have e : ∀ i j, (θ j - θ i) * dt (v i) (v j) = (v i).re * (θ j * (v j).im) - (v i).im * (θ j * (v j).re) - (θ i * (v i).re) * (v j).im + (θ i * (v i).im) * (v j).re := fun i j => by unfold dt; ring
    have r0 : ∑ i, (v i).re = 0 := by have := congrArg Complex.re h0; simpa using this
    have r1 : ∑ i, (v i).im = 0 := by have := congrArg Complex.im h0; simpa using this
    simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, r0, r1]; ring
  have hsym : ∑ i, ∑ j, (θ j - θ i) * dt (v i) (v j) = 2 * ∑ i, ∑ j, if i < j then (θ j - θ i) * dt (v i) (v j) else 0 := by
    have e : ∑ i, ∑ j, (θ j - θ i) * dt (v i) (v j) = ∑ i, ∑ j, (if i < j then (θ j - θ i) * dt (v i) (v j) else 0) + ∑ i, ∑ j, (if j < i then (θ j - θ i) * dt (v i) (v j) else 0) := by
      rw [← sum_add_distrib]; refine sum_congr rfl fun i _ => ?_
      rw [← sum_add_distrib]; refine sum_congr rfl fun j _ => ?_
      rcases lt_trichotomy i j with h | h | h
      · simp [h, h.not_gt]
      · subst h; simp
      · simp [h, h.not_gt]
    rw [e, sum_comm (f := fun i j => if j < i then (θ j - θ i) * dt (v i) (v j) else 0), two_mul]; congr 1
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    split_ifs
    · unfold dt; ring
    · rfl
  rw [hsym] at hz
  -- the kernel
  have hK : ∀ i j, HasSum (fun k : ℤ => (kap k : ℂ) * ((‖v i‖ * ‖v j‖ : ℂ) * Complex.exp (I * k * ((v j).arg - (v i).arg)))) ((‖v i‖ * ‖v j‖ * ((Real.pi - |θ j - θ i|) * Real.sin |θ j - θ i|) : ℝ) : ℂ) := fun i j => by
    have hb : |θ j - θ i| ≤ 2 * Real.pi := by rw [abs_le]; constructor <;> linarith [(hth i).1, (hth i).2, (hth j).1, (hth j).2]
    have h1 := kser (abs_nonneg _) hb
    have h2 : HasSum (fun k : ℤ => (kap k : ℂ) * Complex.exp (I * k * ((θ j - θ i : ℝ) : ℂ))) (((Real.pi - |θ j - θ i|) * Real.sin |θ j - θ i| : ℝ) : ℂ) := by
      rcases abs_cases (θ j - θ i) with ⟨h, _⟩ | ⟨h, _⟩
      · rwa [h] at h1 ⊢
      · rw [h] at h1 ⊢
        have h3 := (Equiv.neg ℤ).hasSum_iff.2 h1
        refine h3.congr_fun fun k => ?_
        simp only [Function.comp, Equiv.neg_apply]
        have : kap (-k) = kap k := by unfold kap; simp
        rw [this]; congr 2; push_cast; ring
    have h3 := h2.mul_left ((‖v i‖ * ‖v j‖ : ℝ) : ℂ)
    rw [← Complex.ofReal_mul] at h3
    refine h3.congr_fun fun k => ?_
    push_cast; ring
  have hT := hasSum_sum (s := univ) fun i _ => hasSum_sum (s := univ) fun j _ => hK i j
  have hT2 : HasSum (fun k : ℤ => kap k * ‖sig v k‖ ^ 2) (∑ i, ∑ j, ‖v i‖ * ‖v j‖ * ((Real.pi - |θ j - θ i|) * Real.sin |θ j - θ i|)) := by
    rw [← Complex.hasSum_ofReal]
    push_cast
    push_cast at hT
    refine hT.congr_fun fun k => ?_
    have := sig_sq v k; push_cast at this
    rw [this, mul_sum]; exact sum_congr rfl fun i _ => by rw [mul_sum]
  -- the double sum is `2 π area2`
  have hA : ∑ i, ∑ j, ‖v i‖ * ‖v j‖ * ((Real.pi - |θ j - θ i|) * Real.sin |θ j - θ i|) = 2 * Real.pi * ar2 v := by
    have e : ∑ i, ∑ j, ‖v i‖ * ‖v j‖ * ((Real.pi - |θ j - θ i|) * Real.sin |θ j - θ i|) = 2 * ∑ i, ∑ j, if i < j then (Real.pi - (θ j - θ i)) * dt (v i) (v j) else 0 := by
      have e1 : ∑ i, ∑ j, ‖v i‖ * ‖v j‖ * ((Real.pi - |θ j - θ i|) * Real.sin |θ j - θ i|) =
          ∑ i, ∑ j, (if i < j then (Real.pi - (θ j - θ i)) * dt (v i) (v j) else 0) + ∑ i, ∑ j, (if j < i then (Real.pi - (θ i - θ j)) * dt (v j) (v i) else 0) := by
        rw [← sum_add_distrib]; refine sum_congr rfl fun i _ => ?_
        rw [← sum_add_distrib]; refine sum_congr rfl fun j _ => ?_
        rcases lt_trichotomy i j with h | h | h
        · have := hs i j h
          simp only [h, h.not_gt, ite_true, ite_false, add_zero]
          rw [abs_of_nonneg (sub_nonneg.2 this), dt_polar]; ring
        · subst h; simp
        · have := hs j i h
          simp only [h, h.not_gt, ite_true, ite_false, zero_add]
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 this), dt_polar]; ring
      rw [e1, sum_comm (f := fun i j => if j < i then (Real.pi - (θ i - θ j)) * dt (v j) (v i) else 0), two_mul]
    have e2 : ∑ i, ∑ j, (if i < j then (Real.pi - (θ j - θ i)) * dt (v i) (v j) else 0) = Real.pi * ar2 v - ∑ i, ∑ j, if i < j then (θ j - θ i) * dt (v i) (v j) else 0 := by
      unfold ar2; rw [mul_sum, ← sum_sub_distrib]; refine sum_congr rfl fun i _ => ?_
      rw [mul_sum, ← sum_sub_distrib]; refine sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    rw [e, e2]; linarith
  rw [hA] at hT2
  -- the other coefficients have the right sign
  have hsig1 : ‖sig v 1‖ = 0 ∧ ‖sig v (-1)‖ = 0 := by
    have h1 : sig v 1 = 0 := by
      unfold sig; rw [← h0]; refine sum_congr rfl fun i _ => ?_
      have := Complex.norm_mul_exp_arg_mul_I (v i)
      conv_rhs => rw [← this]
      congr 2; push_cast; ring
    refine ⟨by rw [h1, norm_zero], ?_⟩
    have h2 : sig v (-1) = conj (sig v 1) := by
      unfold sig; rw [map_sum]; refine sum_congr rfl fun i _ => ?_
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]; congr 2; simp
    rw [h2, h1]; simp
  have hneg : ∀ m ∉ ({0, k} : Finset ℤ), 0 ≤ -(kap m * ‖sig v m‖ ^ 2) := fun m hm => by
    simp only [mem_insert, mem_singleton, not_or] at hm
    rw [neg_nonneg]
    by_cases h1 : m = 1
    · rw [h1, hsig1.1]; simp
    by_cases h2 : m = -1
    · rw [h2, hsig1.2]; simp
    refine mul_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
    have h3 : m ^ 2 ≠ 1 := fun h => by rcases sq1 h with h | h <;> contradiction
    unfold kap; rw [ite_eq_right h3]
    have h5 : 0 < m ^ 2 := by have := hm.1; positivity
    have : (1 : ℝ) < (m : ℝ) ^ 2 := by exact_mod_cast (by omega : 1 < m ^ 2)
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (by linarith)
  have hle := sum_le_hasSum ({0, k} : Finset ℤ) hneg hT2.neg
  rw [sum_pair (by omega)] at hle
  have hs0 : sig v 0 = (len1 v : ℂ) := by unfold sig len1; simp
  have k0 : kap 0 = 1 := by unfold kap; norm_num
  have hk2 : k ^ 2 ≠ 1 := by nlinarith
  have hkk : kap k = -(1 / ((k : ℝ) ^ 2 - 1)) := by unfold kap; rw [ite_eq_right hk2]; ring
  rw [hs0, k0, hkk, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hle
  have : ‖sig v k‖ ^ 2 / ((k : ℝ) ^ 2 - 1) = 1 / ((k : ℝ) ^ 2 - 1) * ‖sig v k‖ ^ 2 := by ring
  rw [this]; linarith

end Fences.LS

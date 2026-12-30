import Fences.LsH5

/-! Averaging operators for [Lemma 23.1] -/

namespace Fences.LS
open Filter Topology MeasureTheory Finset
open Complex (I)

/-- `½ ∫_{-1}^1 F(s + h t) dt` -/
noncomputable def Avh (h : ℝ) (F : ℝ → ℂ) (s : ℝ) : ℂ := 1 / 2 * ∫ t in (-1 : ℝ)..1, F (s + h * t)

theorem sinc_int (x : ℝ) : 1 / 2 * ∫ t in (-1 : ℝ)..1, Complex.exp (I * (x * t : ℝ)) = (Real.sinc x : ℂ) := by
  by_cases h : x = 0
  · subst h; simp [Real.sinc_zero]; norm_num
  · have hx : (I * x : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast h)
    have hd : ∀ t ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt (fun t : ℝ => Complex.exp (I * (x * t : ℝ)) / (I * x)) (Complex.exp (I * (x * t : ℝ))) t := fun t _ => by
      have e1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      have e2 : HasDerivAt (fun t : ℝ => I * ((x * t : ℝ) : ℂ)) (I * x) t := by
        have := (e1.const_mul (x : ℂ)).const_mul I; rw [mul_one] at this
        refine this.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_); push_cast; rfl
      have := e2.cexp.div_const (I * x); rwa [mul_div_assoc, div_self hx, mul_one] at this
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by apply Continuous.intervalIntegrable; fun_prop), Real.sinc_of_ne_zero h]
    push_cast
    rw [Complex.sin]
    have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast h
    have e1 : Complex.exp (I * (x * 1)) = Complex.exp (x * I) := by congr 1; ring
    have e2 : Complex.exp (I * (x * -1)) = Complex.exp (-x * I) := by congr 1; ring
    rw [e1, e2]; field_simp; rw [Complex.I_sq]; ring

/-- the action on sums of exponentials -/
theorem Avh_sum {c : ℕ → ℂ} {u : ℕ → ℝ} (hc : Summable fun N => ‖c N‖) {F : ℝ → ℂ} (hF : ∀ s : ℝ, HasSum (fun N => c N * Complex.exp (I * (u N * s : ℝ))) (F s)) (h : ℝ) :
    (Summable fun N => ‖c N * (Real.sinc (u N * h) : ℂ)‖) ∧ ∀ s : ℝ, HasSum (fun N => (c N * (Real.sinc (u N * h) : ℂ)) * Complex.exp (I * (u N * s : ℝ))) (Avh h F s) := by
  have hE : ∀ x : ℝ, ‖Complex.exp (I * (x : ℂ))‖ = 1 := fun x => by rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I x
  constructor
  · refine Summable.of_nonneg_of_le (fun N => norm_nonneg _) (fun N => ?_) hc
    rw [norm_mul, Complex.norm_real]; exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_sinc_le_one _)
  · intro s
    have h1 : HasSum (fun N => ∫ t in (-1 : ℝ)..1, c N * Complex.exp (I * (u N * (s + h * t) : ℝ))) (∫ t in (-1 : ℝ)..1, F (s + h * t)) := by
      refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun N _ => ‖c N‖) (fun N => Continuous.aestronglyMeasurable (by fun_prop)) (fun N => Eventually.of_forall fun t _ => ?_) (Eventually.of_forall fun t _ => hc) (by simp) (Eventually.of_forall fun t _ => hF _)
      rw [norm_mul, hE, mul_one]
    refine (h1.mul_left (1 / 2 : ℂ)).congr_fun fun N => ?_
    have e : ∫ t in (-1 : ℝ)..1, c N * Complex.exp (I * (u N * (s + h * t) : ℝ)) = c N * Complex.exp (I * (u N * s : ℝ)) * ∫ t in (-1 : ℝ)..1, Complex.exp (I * (u N * h * t : ℝ)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [show ((u N * (s + h * t) : ℝ) : ℂ) = (u N * h * t : ℝ) + (u N * s : ℝ) by push_cast; ring, mul_add, Complex.exp_add]; ring
    rw [e, ← sinc_int]; ring

theorem Avh_le {F : ℝ → ℂ} {M h r : ℝ} (hM : ∀ s, |s| ≤ r + h → ‖F s‖ ≤ M) (hh : 0 ≤ h) {s : ℝ} (hs : |s| ≤ r) : ‖Avh h F s‖ ≤ M := by
  unfold Avh
  have h1 : ‖∫ t in (-1 : ℝ)..1, F (s + h * t)‖ ≤ M * |1 - -1| := intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => by
    rw [Set.uIoc_of_le (by norm_num)] at ht
    refine hM _ ((abs_add_le _ _).trans (add_le_add hs ?_))
    rw [abs_mul, abs_of_nonneg hh]; exact mul_le_of_le_one_right hh (abs_le.2 ⟨ht.1.le, ht.2⟩)
  rw [norm_mul]; norm_num at h1 ⊢; linarith

/-- the first average is bounded by the integral -/
theorem Avh_first {F : ℝ → ℂ} (hF : Continuous F) {s : ℝ} (hs : |s| ≤ 3 / 4) : ‖Avh (1 / 4) F s‖ ≤ 2 * ∫ t in (-1 : ℝ)..1, ‖F t‖ := by
  unfold Avh
  have e : ∫ t in (-1 : ℝ)..1, F (s + 1 / 4 * t) = (4 : ℝ) • ∫ t in (s - 1 / 4)..(s + 1 / 4), F t := by
    have := intervalIntegral.integral_comp_add_mul (a := -1) (b := 1) F (show (1 / 4 : ℝ) ≠ 0 by norm_num) s
    rw [this, show s + 1 / 4 * -1 = s - 1 / 4 by ring, show s + 1 / 4 * 1 = s + 1 / 4 by ring]; norm_num
  rw [e, norm_mul, norm_smul]
  have h1 : ‖∫ t in (s - 1 / 4)..(s + 1 / 4), F t‖ ≤ ∫ t in (s - 1 / 4)..(s + 1 / 4), ‖F t‖ := intervalIntegral.norm_integral_le_integral_norm (by linarith)
  have h2 : ∫ t in (s - 1 / 4)..(s + 1 / 4), ‖F t‖ ≤ ∫ t in (-1 : ℝ)..1, ‖F t‖ := by
    have := abs_le.1 hs
    exact intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith) (Eventually.of_forall fun t => norm_nonneg _) (hF.norm.intervalIntegrable _ _)
  norm_num at h1 ⊢; linarith

/-- the kernel `sinc(u/4)² sinc(u/4m)^{2m}` -/
noncomputable def krn (m : ℕ) (u : ℝ) : ℝ := Real.sinc (u * (1 / 4)) ^ 2 * Real.sinc (u * (1 / (4 * m))) ^ (2 * m)
theorem krn_nn (m : ℕ) (u : ℝ) : 0 ≤ krn m u := by unfold krn; rw [pow_mul]; positivity
theorem krn_le (m : ℕ) (u : ℝ) : krn m u ≤ 1 := by
  unfold krn; rw [pow_mul]
  have h : ∀ x : ℝ, Real.sinc x ^ 2 ≤ 1 := fun x => by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_sinc_le_one x)
  exact mul_le_one₀ (h _) (by positivity) (pow_le_one₀ (sq_nonneg _) (h _))

/-- **the bound by the arc** -/
theorem arc_bound {c : ℕ → ℂ} {u : ℕ → ℝ} (hc : Summable fun N => ‖c N‖) {F : ℝ → ℂ} (hF : ∀ s : ℝ, HasSum (fun N => c N * Complex.exp (I * (u N * s : ℝ))) (F s)) (hFc : Continuous F) {m : ℕ} (hm : 1 ≤ m) :
    ‖∑' N, c N * (krn m (u N) : ℂ)‖ ≤ 2 * ∫ t in (-1 : ℝ)..1, ‖F t‖ := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  set M := 2 * ∫ t in (-1 : ℝ)..1, ‖F t‖
  obtain ⟨a1, a2⟩ := Avh_sum hc hF (1 / 4)
  obtain ⟨b1, b2⟩ := Avh_sum a1 a2 (1 / 4)
  have b3 : ∀ s, |s| ≤ 1 / 2 → ‖Avh (1 / 4) (Avh (1 / 4) F) s‖ ≤ M := fun s hs => Avh_le (r := 1 / 2) (fun s hs => Avh_first hFc (by linarith)) (by norm_num) hs
  -- iterate
  have key : ∀ j : ℕ, j ≤ 2 * m → ∃ G : ℝ → ℂ, (Summable fun N => ‖c N * ((Real.sinc (u N * (1 / 4)) ^ 2 * Real.sinc (u N * (1 / (4 * m))) ^ j : ℝ) : ℂ)‖) ∧
      (∀ s : ℝ, HasSum (fun N => (c N * ((Real.sinc (u N * (1 / 4)) ^ 2 * Real.sinc (u N * (1 / (4 * m))) ^ j : ℝ) : ℂ)) * Complex.exp (I * (u N * s : ℝ))) (G s)) ∧ ∀ s : ℝ, |s| ≤ 1 / 2 - j * (1 / (4 * m)) → ‖G s‖ ≤ M := by
    intro j
    induction j with
    | zero =>
      intro _
      have e : ∀ N, c N * ((Real.sinc (u N * (1 / 4)) ^ 2 * Real.sinc (u N * (1 / (4 * m))) ^ 0 : ℝ) : ℂ) = c N * (Real.sinc (u N * (1 / 4)) : ℂ) * (Real.sinc (u N * (1 / 4)) : ℂ) := fun N => by push_cast; ring
      exact ⟨_, by simp only [e]; exact b1, by simp only [e]; exact b2, fun s hs => b3 s (by simpa using hs)⟩
    | succ j ih =>
      intro hj
      obtain ⟨G, g1, g2, g3⟩ := ih (by omega)
      obtain ⟨h1, h2⟩ := Avh_sum g1 g2 (1 / (4 * m))
      have e : ∀ N, c N * ((Real.sinc (u N * (1 / 4)) ^ 2 * Real.sinc (u N * (1 / (4 * m))) ^ j : ℝ) : ℂ) * (Real.sinc (u N * (1 / (4 * m))) : ℂ) = c N * ((Real.sinc (u N * (1 / 4)) ^ 2 * Real.sinc (u N * (1 / (4 * m))) ^ (j + 1) : ℝ) : ℂ) := fun N => by push_cast; ring
      simp only [e] at h1 h2
      refine ⟨_, h1, h2, fun s hs => Avh_le (r := 1 / 2 - (j + 1 : ℕ) * (1 / (4 * m))) (fun s hs => g3 s ?_) (by positivity) hs⟩
      push_cast at hs; linarith
  obtain ⟨G, -, g2, g3⟩ := key (2 * m) le_rfl
  have h0 := g2 0
  simp only [mul_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one] at h0
  have e : (fun N => c N * (krn m (u N) : ℂ)) = fun N => c N * ((Real.sinc (u N * (1 / 4)) ^ 2 * Real.sinc (u N * (1 / (4 * m))) ^ (2 * m) : ℝ) : ℂ) := rfl
  rw [e, h0.tsum_eq]
  refine g3 0 ?_
  rw [abs_zero]; push_cast; field_simp; norm_num

/-- lower bound near 0 -/
theorem krn_low {m : ℕ} (hm : 1 ≤ m) {u : ℝ} (hu : |u| ≤ 1) : 1 / 2 ≤ krn m u := by
  have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hs : ∀ x : ℝ, 1 - x ^ 2 / 2 ≤ Real.sinc x := fun x => by
    by_cases h : x = 0
    · subst h; simp [Real.sinc_zero]
    · rw [Real.sinc_of_ne_zero h]
      rcases lt_or_gt_of_ne h with h1 | h1
      · have h2 : Real.sin x / x = Real.sin (-x) / (-x) := by rw [Real.sin_neg, neg_div_neg_eq]
        have hp : 0 < -x := by linarith
        rw [h2, ← neg_sq x, le_div_iff₀ hp]
        have := Real.sin_gt_sub_cube hp; nlinarith [pow_pos hp 3]
      · rw [le_div_iff₀ h1]
        have := Real.sin_gt_sub_cube h1; nlinarith [pow_pos h1 3]
  have hu2 : u ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hu
  have a1 : 31 / 32 ≤ Real.sinc (u * (1 / 4)) := le_trans (by nlinarith) (hs _)
  have a2 : 1 - 1 / (32 * m ^ 2) ≤ Real.sinc (u * (1 / (4 * m))) := by
    refine le_trans ?_ (hs _)
    have : (u * (1 / (4 * m))) ^ 2 / 2 = u ^ 2 * (1 / (32 * m ^ 2)) := by field_simp; ring
    rw [this]
    have : u ^ 2 * (1 / (32 * (m : ℝ) ^ 2)) ≤ 1 * (1 / (32 * m ^ 2)) := by gcongr
    linarith
  have q1 : 1 / (32 * (m : ℝ) ^ 2) ≤ 1 / 32 := by
    gcongr; nlinarith
  have a3 : 1 - 2 * m * (1 / (32 * (m : ℝ) ^ 2)) ≤ Real.sinc (u * (1 / (4 * m))) ^ (2 * m) := by
    refine le_trans ?_ (pow_le_pow_left₀ (by linarith) a2 _)
    have := one_add_mul_le_pow (a := -(1 / (32 * (m : ℝ) ^ 2))) (by linarith) (2 * m)
    push_cast at this; rw [← sub_eq_add_neg] at this; linarith
  have q2 : 2 * m * (1 / (32 * (m : ℝ) ^ 2)) ≤ 1 / 16 := by
    have : 2 * m * (1 / (32 * (m : ℝ) ^ 2)) = 1 / 16 * (1 / m) := by field_simp; norm_num
    rw [this]; have : 1 / (m : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hm0
    linarith
  unfold krn
  calc (1 : ℝ) / 2 ≤ (31 / 32) ^ 2 * (15 / 16) := by norm_num
    _ ≤ _ := by gcongr; linarith

/-- decay -/
theorem krn_far {m : ℕ} (hm : 1 ≤ m) {u : ℝ} (hu : 4 * m * Real.exp 1 ≤ |u|) : krn m u ≤ Real.exp (-(2 * m)) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hu0 : 0 < |u| := lt_of_lt_of_le (by positivity) hu
  have hune : u * (1 / (4 * m)) ≠ 0 := mul_ne_zero (abs_pos.1 hu0) (by positivity)
  have h1 : |Real.sinc (u * (1 / (4 * m)))| ≤ Real.exp (-1) := by
    rw [Real.sinc_of_ne_zero hune, abs_div, Real.exp_neg, div_le_iff₀ (abs_pos.2 hune)]
    refine (Real.abs_sin_le_one _).trans ?_
    rw [abs_mul, abs_of_pos (show 0 < 1 / (4 * (m : ℝ)) by positivity), inv_mul_eq_div, le_div_iff₀ (Real.exp_pos _), one_mul, mul_one_div, le_div_iff₀ (by positivity)]; linarith
  unfold krn
  have h2 : Real.sinc (u * (1 / 4)) ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_sinc_le_one _)
  have h3 : Real.sinc (u * (1 / (4 * m))) ^ (2 * m) ≤ Real.exp (-(2 * m)) := by
    rw [pow_mul, ← sq_abs, ← pow_mul]
    refine (pow_le_pow_left₀ (abs_nonneg _) h1 _).trans (le_of_eq ?_)
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  calc _ ≤ 1 * Real.exp (-(2 * m)) := by gcongr; rw [pow_mul]; positivity
    _ = _ := one_mul _

end Fences.LS

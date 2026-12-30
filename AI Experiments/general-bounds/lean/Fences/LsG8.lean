import Fences.LsG7

/-! [Theorem 14.2], (i) => (ii): the reference polygons become circular -/

namespace Fences.LS
open Filter Topology MeasureTheory ComplexConjugate Finset GS GE
open Complex (I)

noncomputable def cl (x : ℝ) : ℝ := max 0 (min 1 x)
theorem cl_nn (x : ℝ) : 0 ≤ cl x := le_max_left _ _
theorem cl_le (x : ℝ) : cl x ≤ 1 := max_le zero_le_one (min_le_left _ _)
theorem cl_one {x : ℝ} (h : 1 ≤ x) : cl x = 1 := by unfold cl; rw [min_eq_left h]; exact max_eq_right zero_le_one
theorem cl_zero {x : ℝ} (h : x ≤ 0) : cl x = 0 := max_eq_left ((min_le_right _ _).trans h)
theorem cl_mono {x y : ℝ} (h : x ≤ y) : cl x ≤ cl y := max_le_max le_rfl (min_le_min le_rfl h)
theorem cl_cont : Continuous cl := by unfold cl; fun_prop

/-- a continuous cut-off for `θ < τ` -/
noncomputable def cutf (w τ θ : ℝ) : ℝ := cl ((θ + Real.pi) / w) * cl ((τ - θ) / w)
/-- a bump that dominates the error -/
noncomputable def bmp (w τ θ : ℝ) : ℝ := 2 * (1 - cl ((θ + Real.pi) / w)) + 2 * (1 - cl ((Real.pi - θ) / w)) + (cl ((τ + 2 * w - θ) / w) - cl ((τ - w - θ) / w)) * (cl ((θ + Real.pi) / w) * cl ((Real.pi - θ) / w))

theorem cutf_cont (w τ : ℝ) : Continuous (cutf w τ) := by unfold cutf; have := cl_cont; fun_prop
theorem bmp_cont (w τ : ℝ) : Continuous (bmp w τ) := by unfold bmp; have := cl_cont; fun_prop

theorem bmp_nn {w τ θ : ℝ} (hw : 0 < w) : 0 ≤ bmp w τ θ := by
  unfold bmp
  have a1 := cl_nn ((θ + Real.pi) / w); have a2 := cl_le ((θ + Real.pi) / w)
  have b1 := cl_nn ((Real.pi - θ) / w); have b2 := cl_le ((Real.pi - θ) / w)
  have c : cl ((τ - w - θ) / w) ≤ cl ((τ + 2 * w - θ) / w) := cl_mono (by gcongr; linarith)
  have := mul_nonneg (sub_nonneg.2 c) (mul_nonneg a1 b1); linarith

theorem bmp_one {w τ θ : ℝ} (hw : 0 < w) (h1 : τ - w ≤ θ) (h2 : θ ≤ τ + w) : 1 ≤ bmp w τ θ := by
  unfold bmp
  rw [cl_one (x := (τ + 2 * w - θ) / w) (by rw [le_div_iff₀ hw]; linarith), cl_zero (x := (τ - w - θ) / w) (div_nonpos_of_nonpos_of_nonneg (by linarith) hw.le)]
  have a1 := cl_nn ((θ + Real.pi) / w); have a2 := cl_le ((θ + Real.pi) / w)
  have b1 := cl_nn ((Real.pi - θ) / w); have b2 := cl_le ((Real.pi - θ) / w)
  nlinarith [mul_nonneg (sub_nonneg.2 a2) (sub_nonneg.2 b2)]

/-- the cut-off error -/
theorem cut_err {w τ θ : ℝ} (hw : 0 < w) (p : Prop) [Decidable p] (h1 : p → θ ≤ τ + w) (h2 : ¬ p → τ - w ≤ θ) : |(if p then 1 else 0) - cutf w τ θ| ≤ bmp w τ θ := by
  have a1 := cl_nn ((θ + Real.pi) / w); have a2 := cl_le ((θ + Real.pi) / w)
  have b1 := cl_nn ((τ - θ) / w); have b2 := cl_le ((τ - θ) / w)
  have k0 : 0 ≤ cutf w τ θ := mul_nonneg a1 b1
  have k1 : cutf w τ θ ≤ 1 := mul_le_one₀ a2 b1 b2
  have hb := bmp_nn (τ := τ) (θ := θ) hw
  split_ifs with hp
  · rw [abs_of_nonneg (by linarith)]
    by_cases h3 : τ - w ≤ θ
    · have := bmp_one hw h3 (h1 hp); linarith
    · push Not at h3
      have e : cl ((τ - θ) / w) = 1 := cl_one (by rw [le_div_iff₀ hw]; linarith)
      have e2 : cutf w τ θ = cl ((θ + Real.pi) / w) := by unfold cutf; rw [e, mul_one]
      rw [e2]; unfold bmp
      have c1 := cl_nn ((Real.pi - θ) / w); have c2 := cl_le ((Real.pi - θ) / w)
      have c : cl ((τ - w - θ) / w) ≤ cl ((τ + 2 * w - θ) / w) := cl_mono (by gcongr; linarith)
      have := mul_nonneg (sub_nonneg.2 c) (mul_nonneg a1 c1); linarith
  · rw [zero_sub, abs_neg, abs_of_nonneg k0]
    by_cases h3 : θ ≤ τ + w
    · exact k1.trans (bmp_one hw (h2 hp) h3)
    · push Not at h3
      have e : cl ((τ - θ) / w) = 0 := cl_zero (div_nonpos_of_nonpos_of_nonneg (by linarith) hw.le)
      unfold cutf; rw [e, mul_zero]; exact hb

theorem step_int {a b : ℝ} (f : ℝ → ℝ) (hf : Continuous f) (h1 : ∀ θ, f θ ≤ 1) (h0 : ∀ θ, -Real.pi < θ → θ ≤ Real.pi → f θ ≤ 0 ∨ (a ≤ θ ∧ θ ≤ b)) (hab : a ≤ b) :
    ∫ θ in (-Real.pi)..Real.pi, f θ ≤ b - a := by
  have hpi := Real.pi_pos
  have hi : Integrable ((Set.Icc a b).indicator (1 : ℝ → ℝ)) := (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))
  rw [intervalIntegral.integral_of_le (by linarith)]
  calc ∫ θ in Set.Ioc (-Real.pi) Real.pi, f θ ≤ ∫ θ in Set.Ioc (-Real.pi) Real.pi, (Set.Icc a b).indicator (1 : ℝ → ℝ) θ := by
        refine setIntegral_mono_on ((hf.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self) hi.integrableOn measurableSet_Ioc fun θ hθ => ?_
        rcases h0 θ hθ.1 hθ.2 with h | h
        · exact h.trans (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
        · rw [Set.indicator_of_mem (show θ ∈ Set.Icc a b from h)]; exact h1 θ
    _ ≤ ∫ θ, (Set.Icc a b).indicator (1 : ℝ → ℝ) θ := setIntegral_le_integral hi (Eventually.of_forall fun θ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    _ = b - a := by rw [integral_indicator_one measurableSet_Icc]; simp [Measure.real, hab]

theorem bmp_int {w τ : ℝ} (hw : 0 < w) : ∫ θ in (-Real.pi)..Real.pi, bmp w τ θ ≤ 8 * w := by
  have hc := cl_cont
  have hpi := Real.pi_pos
  have i1 := step_int (a := -Real.pi) (b := -Real.pi + w) (fun θ => 1 - cl ((θ + Real.pi) / w)) (by fun_prop) (fun θ => by linarith [cl_nn ((θ + Real.pi) / w)]) (fun θ h1 _ => by
    by_cases h : θ ≤ -Real.pi + w
    · exact Or.inr ⟨h1.le, h⟩
    · left; push Not at h; rw [cl_one (by rw [le_div_iff₀ hw]; linarith)]; simp) (by linarith)
  have i2 := step_int (a := Real.pi - w) (b := Real.pi) (fun θ => 1 - cl ((Real.pi - θ) / w)) (by fun_prop) (fun θ => by linarith [cl_nn ((Real.pi - θ) / w)]) (fun θ _ h2 => by
    by_cases h : Real.pi - w ≤ θ
    · exact Or.inr ⟨h, h2⟩
    · left; push Not at h; rw [cl_one (by rw [le_div_iff₀ hw]; linarith)]; simp) (by linarith)
  have i3 := step_int (a := τ - 2 * w) (b := τ + 2 * w) (fun θ => (cl ((τ + 2 * w - θ) / w) - cl ((τ - w - θ) / w)) * (cl ((θ + Real.pi) / w) * cl ((Real.pi - θ) / w))) (by fun_prop) (fun θ => by
    have a1 := cl_nn ((θ + Real.pi) / w); have a2 := cl_le ((θ + Real.pi) / w)
    have b1 := cl_nn ((Real.pi - θ) / w); have b2 := cl_le ((Real.pi - θ) / w)
    have c : cl ((τ - w - θ) / w) ≤ cl ((τ + 2 * w - θ) / w) := cl_mono (by gcongr; linarith)
    exact mul_le_one₀ (by linarith [cl_nn ((τ - w - θ) / w), cl_le ((τ + 2 * w - θ) / w)]) (mul_nonneg a1 b1) (mul_le_one₀ a2 b1 b2)) (fun θ _ _ => by
    by_cases h : θ ≤ τ + 2 * w
    · by_cases h' : τ - 2 * w ≤ θ
      · exact Or.inr ⟨h', h⟩
      · left; push Not at h'
        rw [cl_one (x := (τ + 2 * w - θ) / w) (by rw [le_div_iff₀ hw]; linarith), cl_one (x := (τ - w - θ) / w) (by rw [le_div_iff₀ hw]; linarith)]; simp
    · left; push Not at h
      rw [cl_zero (x := (τ + 2 * w - θ) / w) (div_nonpos_of_nonpos_of_nonneg (by linarith) hw.le), cl_zero (x := (τ - w - θ) / w) (div_nonpos_of_nonpos_of_nonneg (by linarith) hw.le)]; simp) (by linarith)
  have e : ∫ θ in (-Real.pi)..Real.pi, bmp w τ θ = 2 * (∫ θ in (-Real.pi)..Real.pi, (1 - cl ((θ + Real.pi) / w))) + 2 * (∫ θ in (-Real.pi)..Real.pi, (1 - cl ((Real.pi - θ) / w))) +
      ∫ θ in (-Real.pi)..Real.pi, (cl ((τ + 2 * w - θ) / w) - cl ((τ - w - θ) / w)) * (cl ((θ + Real.pi) / w) * cl ((Real.pi - θ) / w)) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop),
      ← intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop)]
    rfl
  rw [e]; linarith

/-- the circle -/
noncomputable def Zc (τ : ℝ) : ℂ := (1 / (2 * Real.pi) : ℝ) * (-I * (Complex.exp (τ * I) + 1))
theorem Zc_int (τ : ℝ) : Zc τ = 1 / (2 * Real.pi) * ∫ θ in (-Real.pi)..τ, Complex.exp (θ * I) := by
  have h : ∀ θ : ℝ, HasDerivAt (fun θ : ℝ => -I * Complex.exp (θ * I)) (Complex.exp (θ * I)) θ := fun θ => by
    have e1 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 θ := Complex.ofRealCLM.hasDerivAt
    convert ((e1.mul_const I).cexp.const_mul (-I)) using 1
    rw [one_mul, mul_comm (Complex.exp _) I, ← mul_assoc, neg_mul, Complex.I_mul_I]; simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => h θ) (by apply Continuous.intervalIntegrable; fun_prop)]
  unfold Zc
  have : Complex.exp (((-Real.pi : ℝ) : ℂ) * I) = -1 := by push_cast; rw [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
  rw [this]; push_cast; ring
theorem Zc_lip (τ σ : ℝ) : ‖Zc τ - Zc σ‖ ≤ |τ - σ| := by
  have hpi := Real.pi_gt_three
  unfold Zc
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), ← mul_sub, norm_mul, norm_neg, Complex.norm_I, one_mul, add_sub_add_right_eq_sub]
  have h1 : 1 / (2 * Real.pi) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  calc _ ≤ 1 * |τ - σ| := by gcongr; exact exp_dist _ _
    _ = _ := one_mul _

/-- **the vertices are close to a circle** -/
theorem vert (h : Asymp) {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) : ∀ᶠ d in 𝓕, 1 ≤ d.n ∧ ∀ τ, -Real.pi ≤ τ → τ ≤ Real.pi → ∀ j : ℕ,
    (∀ i : Fin d.N, (i : ℕ) < j → (d.v i).arg ≤ τ) → (∀ i : Fin d.N, j ≤ (i : ℕ) → τ ≤ (d.v i).arg) → ‖ps d.v j / XX d - Zc τ‖ ≤ 8 * w := by
  classical
  have hpi := Real.pi_pos; have hpi3 := Real.pi_gt_three
  obtain ⟨M, hM⟩ := exists_nat_ge (max 1 (2 * Real.pi / w))
  have hM1 : (1 : ℝ) ≤ M := (le_max_left _ _).trans hM
  have hMw : 2 * Real.pi / M ≤ w := by
    have := (le_max_right _ _).trans hM; rw [div_le_iff₀ hw] at this; rw [div_le_iff₀ (by linarith)]; linarith
  let gr : Fin (M + 1) → ℝ := fun m => -Real.pi + 2 * Real.pi * m / M
  have hgr : ∀ m, -Real.pi ≤ gr m ∧ gr m ≤ Real.pi := fun m => by
    have h1 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    have h2 : (m : ℝ) ≤ M := by exact_mod_cast Nat.lt_succ_iff.1 m.2
    have h3 : 2 * Real.pi * m / M ≤ 2 * Real.pi := by rw [div_le_iff₀ (by linarith)]; gcongr
    have h4 : 0 ≤ 2 * Real.pi * m / M := by positivity
    simp only [gr]; constructor <;> linarith
  let g1 : Fin (M + 1) → ℝ → ℂ := fun m θ => Complex.exp (θ * I) * (cutf w (gr m) θ : ℂ)
  let g2 : Fin (M + 1) → ℝ → ℂ := fun m θ => (bmp w (gr m) θ : ℂ)
  have c1 : ∀ m, Continuous (g1 m) := fun m => by have := cutf_cont w (gr m); fun_prop
  have c2 : ∀ m, Continuous (g2 m) := fun m => by have := bmp_cont w (gr m); fun_prop
  have hz : cl ((-Real.pi + Real.pi) / w) = 0 := cl_zero (by simp)
  have hz' : cl ((Real.pi - Real.pi) / w) = 0 := cl_zero (by simp)
  have ho : cl ((Real.pi + Real.pi) / w) = 1 := cl_one (by rw [le_div_iff₀ hw]; linarith)
  have ho' : cl ((Real.pi - -Real.pi) / w) = 1 := cl_one (by rw [le_div_iff₀ hw]; linarith)
  have p1 : ∀ m, g1 m (-Real.pi) = g1 m Real.pi := fun m => by
    simp only [g1, cutf]; rw [hz, cl_zero (x := (gr m - Real.pi) / w) (div_nonpos_of_nonpos_of_nonneg (by linarith [(hgr m).2]) hw.le)]; simp
  have p2 : ∀ m, g2 m (-Real.pi) = g2 m Real.pi := fun m => by simp only [g2, bmp]; rw [hz, hz', ho, ho']; norm_num
  have e1 : ∀ᶠ d in 𝓕, ∀ m, dist (Lam d (g1 m)) (1 / (2 * Real.pi) * ∫ θ in (-Real.pi)..Real.pi, g1 m θ) < w :=
    Filter.eventually_all.2 fun m => (Metric.tendsto_nhds.1 (equi h (c1 m).continuousOn (p1 m))) w hw
  have e2 : ∀ᶠ d in 𝓕, ∀ m, dist (Lam d (g2 m)) (1 / (2 * Real.pi) * ∫ θ in (-Real.pi)..Real.pi, g2 m θ) < w :=
    Filter.eventually_all.2 fun m => (Metric.tendsto_nhds.1 (equi h (c2 m).continuousOn (p2 m))) w hw
  filter_upwards [e1, e2, ev_n (eventually_ge_atTop 1)] with d h1 h2 hn1
  refine ⟨hn1, fun τ ht1 ht2 j hj1 hj2 => ?_⟩
  have hX := XX_pos hn1
  -- the grid point
  obtain ⟨m, hm⟩ : ∃ m, |τ - gr m| ≤ w := by
    set x := (τ + Real.pi) / (2 * Real.pi) * M with hx
    have hx0 : 0 ≤ x := mul_nonneg (div_nonneg (by linarith) (by positivity)) (by linarith)
    have hxM : x ≤ M := by
      rw [hx]; refine mul_le_of_le_one_left (by linarith) ?_
      rw [div_le_one (by positivity)]; linarith
    refine ⟨⟨⌊x⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le hxM)⟩, ?_⟩
    have e : τ - (-Real.pi + 2 * Real.pi * ⌊x⌋₊ / M) = 2 * Real.pi / M * (x - ⌊x⌋₊) := by rw [hx]; field_simp; ring
    show |τ - (-Real.pi + 2 * Real.pi * ⌊x⌋₊ / M)| ≤ w
    rw [e, abs_mul, abs_of_pos (show 0 < 2 * Real.pi / M by positivity), abs_of_nonneg (sub_nonneg.2 (Nat.floor_le hx0))]
    have := Nat.lt_floor_add_one x
    calc 2 * Real.pi / M * (x - ⌊x⌋₊) ≤ 2 * Real.pi / M * 1 := by gcongr; linarith
      _ ≤ w := by linarith
  set σ := gr m
  have hm' := abs_le.1 hm
  have hB : (1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, bmp w σ θ ≤ 4 / 3 * w := by
    calc _ ≤ 1 / (2 * Real.pi) * (8 * w) := by gcongr; exact bmp_int hw
      _ ≤ 1 / (2 * 3) * (8 * w) := by gcongr
      _ = _ := by ring
  -- 1. the partial sum against the cut-off
  have a1 : ‖ps d.v j / XX d - Lam d (g1 m)‖ ≤ 7 / 3 * w := by
    have hr : ∑ i, ‖d.v i‖ * bmp w σ (d.v i).arg ≤ 7 / 3 * w * XX d := by
      have h3 := h2 m
      simp only [g2] at h3
      rw [Lam_real, intervalIntegral.integral_ofReal, show (1 / (2 * (Real.pi : ℂ)) * ((∫ θ in (-Real.pi)..Real.pi, bmp w σ θ : ℝ) : ℂ)) = ((1 / (2 * Real.pi) * ∫ θ in (-Real.pi)..Real.pi, bmp w σ θ : ℝ) : ℂ) by push_cast; rfl, Complex.isometry_ofReal.dist_eq, Real.dist_eq] at h3
      have h4 := (abs_lt.1 h3).2
      rw [← div_le_iff₀ hX]; linarith
    have e : ps d.v j / XX d - Lam d (g1 m) = (∑ i, (‖d.v i‖ : ℂ) * (Complex.exp ((d.v i).arg * I) * (((if (i : ℕ) < j then 1 else 0) - cutf w σ (d.v i).arg : ℝ) : ℂ))) / XX d := by
      unfold ps Lam; rw [← sub_div, ← sum_sub_distrib]; congr 1; refine sum_congr rfl fun i _ => ?_
      have := Complex.norm_mul_exp_arg_mul_I (d.v i)
      simp only [g1]
      split_ifs
      · conv_lhs => rw [← this]
        push_cast; rw [this]; ring_nf; rw [this]
      · push_cast; ring
    rw [e, norm_div, Complex.norm_real, Real.norm_of_nonneg hX.le, div_le_iff₀ hX]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ => ?_).trans hr)
    rw [norm_mul, norm_mul, Complex.norm_real, norm_norm, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    gcongr
    exact cut_err hw _ (fun hp => by linarith [hj1 i hp]) fun hp => by linarith [hj2 i (not_lt.1 hp)]
  -- 2. the integral against the circle
  have a3 : ‖1 / (2 * Real.pi) * (∫ θ in (-Real.pi)..Real.pi, g1 m θ) - Zc σ‖ ≤ 4 / 3 * w := by
    have hs := hgr m
    have hi1 : IntervalIntegrable (fun θ : ℝ => (Set.Iic σ).indicator (fun θ : ℝ => Complex.exp (θ * I)) θ) volume (-Real.pi) Real.pi := by
      rw [intervalIntegrable_iff]
      exact ((Continuous.integrableOn_Ioc (by fun_prop)).indicator measurableSet_Iic)
    have e3 : ∫ θ in (-Real.pi)..σ, Complex.exp (θ * I) = ∫ θ in (-Real.pi)..Real.pi, (Set.Iic σ).indicator (fun θ : ℝ => Complex.exp (θ * I)) θ := by
      rw [intervalIntegral.integral_of_le hs.1, intervalIntegral.integral_of_le (by linarith), setIntegral_indicator measurableSet_Iic, Set.Ioc_inter_Iic, min_eq_right hs.2]
    rw [Zc_int, e3, ← mul_sub, ← intervalIntegral.integral_sub ((c1 m).intervalIntegrable _ _) hi1, norm_mul]
    have e4 : ‖(1 / (2 * (Real.pi : ℂ)))‖ = 1 / (2 * Real.pi) := by
      rw [show (1 / (2 * (Real.pi : ℂ))) = ((1 / (2 * Real.pi) : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [e4]
    refine le_trans ?_ hB
    gcongr
    refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) (Eventually.of_forall fun θ _ => ?_) ((bmp_cont w σ).intervalIntegrable _ _)
    have e5 : g1 m θ - (Set.Iic σ).indicator (fun θ : ℝ => Complex.exp (θ * I)) θ = -(Complex.exp (θ * I) * (((if θ ≤ σ then 1 else 0) - cutf w σ θ : ℝ) : ℂ)) := by
      by_cases hθ : θ ≤ σ
      · rw [Set.indicator_of_mem (show θ ∈ Set.Iic σ from hθ)]; simp only [g1, hθ, ite_true]; push_cast; ring
      · rw [Set.indicator_of_notMem (show θ ∉ Set.Iic σ from hθ)]; simp only [g1, hθ, ite_false]; push_cast; ring
    rw [e5, norm_neg, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact cut_err hw _ (fun hp => by linarith) fun hp => by linarith [not_le.1 hp]
  have a2 := (h1 m).le
  rw [dist_eq_norm] at a2
  have a4 := Zc_lip σ τ
  rw [abs_sub_comm] at a4
  have t1 := norm_add_le (ps d.v j / XX d - Lam d (g1 m)) (Lam d (g1 m) - 1 / (2 * Real.pi) * ∫ θ in (-Real.pi)..Real.pi, g1 m θ)
  have t2 := norm_add_le (1 / (2 * Real.pi) * (∫ θ in (-Real.pi)..Real.pi, g1 m θ) - Zc σ) (Zc σ - Zc τ)
  have t3 := norm_add_le (ps d.v j / XX d - Lam d (g1 m) + (Lam d (g1 m) - 1 / (2 * Real.pi) * ∫ θ in (-Real.pi)..Real.pi, g1 m θ)) (1 / (2 * Real.pi) * (∫ θ in (-Real.pi)..Real.pi, g1 m θ) - Zc σ + (Zc σ - Zc τ))
  rw [show ps d.v j / XX d - Lam d (g1 m) + (Lam d (g1 m) - 1 / (2 * Real.pi) * ∫ θ in (-Real.pi)..Real.pi, g1 m θ) + (1 / (2 * Real.pi) * (∫ θ in (-Real.pi)..Real.pi, g1 m θ) - Zc σ + (Zc σ - Zc τ)) = ps d.v j / XX d - Zc τ by ring] at t3
  linarith

end Fences.LS

import Fences.LsF2

/-! The isoperimetric inequality (with the mean width) and Minkowski's inequality for bodies -/

namespace Fences.LS
open Filter Topology MeasureTheory ComplexConjugate Finset
open Complex (I)

variable {W : Set ℂ}

theorem ii_sumS {κ : Type*} (T : Finset κ) {f : κ → ℝ → ℝ} (h : ∀ j ∈ T, IntervalIntegrable (f j) volume 0 1) : IntervalIntegrable (fun τ => ∑ j ∈ T, f j τ) volume 0 1 := by
  have := IntervalIntegrable.sum T h
  convert this using 1; ext τ; simp

/-- the mixed form: `2 X X' - ∫ Y Y'` -/
theorem form_int {ι κ : Type*} (S : Finset ι) (T : Finset κ) (a s : ι → ℝ) (b t : κ → ℝ) (hs : ∀ i ∈ S, 0 ≤ s i ∧ s i ≤ 1) (ht : ∀ j ∈ T, 0 ≤ t j ∧ t j ≤ 1) :
    ∑ i ∈ S, ∑ j ∈ T, a i * b j * (1 + max (s i) (t j)) =
      2 * (∑ i ∈ S, a i) * (∑ j ∈ T, b j) - ∫ τ in (0 : ℝ)..1, (∑ i ∈ S, (Set.Ioi (s i)).indicator (fun _ => a i) τ) * ∑ j ∈ T, (Set.Ioi (t j)).indicator (fun _ => b j) τ := by
  have e : ∀ i ∈ S, ∀ j ∈ T, IntervalIntegrable (fun τ => (Set.Ioi (s i)).indicator (fun _ => a i) τ * (Set.Ioi (t j)).indicator (fun _ => b j) τ) volume 0 1 ∧
      ∫ τ in (0 : ℝ)..1, (Set.Ioi (s i)).indicator (fun _ => a i) τ * (Set.Ioi (t j)).indicator (fun _ => b j) τ = a i * b j * (1 - max (s i) (t j)) := fun i hi j hj => by
    have h1 := cut_integral (f := fun _ => a i * b j) continuous_const (le_max_of_le_left (hs i hi).1 : 0 ≤ max (s i) (t j)) (max_le (hs i hi).2 (ht j hj).2)
    have e : (fun τ => (Set.Ioi (s i)).indicator (fun _ => a i) τ * (Set.Ioi (t j)).indicator (fun _ => b j) τ) = (Set.Ioi (max (s i) (t j))).indicator (fun _ => a i * b j) := by
      funext τ
      by_cases h : s i < τ <;> by_cases h' : t j < τ <;> simp [Set.indicator, h, h']
    rw [e]; refine ⟨h1.1, h1.2.trans ?_⟩
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have e2 : ∀ τ, (∑ i ∈ S, (Set.Ioi (s i)).indicator (fun _ => a i) τ) * ∑ j ∈ T, (Set.Ioi (t j)).indicator (fun _ => b j) τ =
      ∑ i ∈ S, ∑ j ∈ T, (Set.Ioi (s i)).indicator (fun _ => a i) τ * (Set.Ioi (t j)).indicator (fun _ => b j) τ := fun τ => sum_mul_sum _ _ _ _
  simp only [e2]
  rw [intervalIntegral.integral_finset_sum fun i hi => ii_sumS _ fun j hj => (e i hi j hj).1]
  rw [sum_congr rfl fun i hi => intervalIntegral.integral_finset_sum fun j hj => (e i hi j hj).1]
  rw [sum_congr rfl fun i hi => sum_congr rfl fun j hj => (e i hi j hj).2]
  rw [mul_assoc, sum_mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by ring

/-- the reversed Cauchy–Schwarz inequality -/
theorem form_cs {ι κ : Type*} (S : Finset ι) (T : Finset κ) (a s : ι → ℝ) (b t : κ → ℝ) (hs : ∀ i ∈ S, 0 ≤ s i ∧ s i ≤ 1) (ht : ∀ j ∈ T, 0 ≤ t j ∧ t j ≤ 1)
    (ha : ∀ i ∈ S, 0 ≤ a i) (hb : ∀ j ∈ T, 0 ≤ b j) :
    (∑ i ∈ S, ∑ i' ∈ S, a i * a i' * (1 + max (s i) (s i'))) * (∑ j ∈ T, ∑ j' ∈ T, b j * b j' * (1 + max (t j) (t j'))) ≤ (∑ i ∈ S, ∑ j ∈ T, a i * b j * (1 + max (s i) (t j))) ^ 2 := by
  set X := ∑ i ∈ S, a i with hX
  set X' := ∑ j ∈ T, b j with hX'
  set A := ∑ i ∈ S, ∑ i' ∈ S, a i * a i' * (1 + max (s i) (s i'))
  set B := ∑ j ∈ T, ∑ j' ∈ T, b j * b j' * (1 + max (t j) (t j'))
  set C := ∑ i ∈ S, ∑ j ∈ T, a i * b j * (1 + max (s i) (t j))
  have hX0 : 0 ≤ X := sum_nonneg ha
  -- `A ≥ X²`
  have hA : X ^ 2 ≤ A := by
    rw [hX, sq, sum_mul_sum]
    refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
    have h1 := mul_nonneg (ha i hi) (ha j hj)
    have h2 : 0 ≤ max (s i) (s j) := le_max_of_le_left (hs i hi).1
    nlinarith
  rcases hX0.eq_or_lt with h0 | h0
  · have hz : ∀ i ∈ S, a i = 0 := (sum_eq_zero_iff_of_nonneg ha).1 (hX ▸ h0.symm)
    have : A = 0 := sum_eq_zero fun i hi => sum_eq_zero fun j _ => by rw [hz i hi]; ring
    rw [this, zero_mul]; positivity
  -- the quadratic form at `(X', -X)`
  have key : X' ^ 2 * A - 2 * X * X' * C + X ^ 2 * B ≤ 0 := by
    let Y : ℝ → ℝ := fun τ => ∑ i ∈ S, (Set.Ioi (s i)).indicator (fun _ => a i) τ
    let Y' : ℝ → ℝ := fun τ => ∑ j ∈ T, (Set.Ioi (t j)).indicator (fun _ => b j) τ
    have m1 : Measurable Y := Finset.measurable_fun_sum _ fun i _ => measurable_const.indicator measurableSet_Ioi
    have m2 : Measurable Y' := Finset.measurable_fun_sum _ fun i _ => measurable_const.indicator measurableSet_Ioi
    have b1 : ∀ τ, |Y τ| ≤ ∑ i ∈ S, |a i| := fun τ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => by by_cases h : s i < τ <;> simp [Set.indicator, h])
    have b2 : ∀ τ, |Y' τ| ≤ ∑ i ∈ T, |b i| := fun τ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => by by_cases h : t i < τ <;> simp [Set.indicator, h])
    have ii : ∀ {F G : ℝ → ℝ} {M M' : ℝ}, Measurable F → Measurable G → (∀ τ, |F τ| ≤ M) → (∀ τ, |G τ| ≤ M') → IntervalIntegrable (fun τ => F τ * G τ) volume 0 1 := by
      intro F G M M' hF hG h1 h2
      refine (intervalIntegrable_const (c := M * M')).mono_fun (hF.mul hG).aestronglyMeasurable (Eventually.of_forall fun τ => ?_)
      show |F τ * G τ| ≤ |M * M'|
      rw [abs_mul]
      have := (abs_nonneg _).trans (h1 τ)
      exact (mul_le_mul (h1 τ) (h2 τ) (abs_nonneg _) this).trans (le_abs_self _)
    have f1 : A = 2 * X * X - ∫ τ in (0 : ℝ)..1, Y τ * Y τ := form_int S S a s a s hs hs
    have f2 : B = 2 * X' * X' - ∫ τ in (0 : ℝ)..1, Y' τ * Y' τ := form_int T T b t b t ht ht
    have f3 : C = 2 * X * X' - ∫ τ in (0 : ℝ)..1, Y τ * Y' τ := form_int S T a s b t hs ht
    have h1 : 0 ≤ ∫ τ in (0 : ℝ)..1, (X' * Y τ - X * Y' τ) ^ 2 := intervalIntegral.integral_nonneg zero_le_one fun τ _ => sq_nonneg _
    have h2 : ∫ τ in (0 : ℝ)..1, (X' * Y τ - X * Y' τ) ^ 2 = X' ^ 2 * (∫ τ in (0 : ℝ)..1, Y τ * Y τ) - 2 * X * X' * (∫ τ in (0 : ℝ)..1, Y τ * Y' τ) + X ^ 2 * ∫ τ in (0 : ℝ)..1, Y' τ * Y' τ := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub ((ii m1 m1 b1 b1).const_mul _) ((ii m1 m2 b1 b2).const_mul _),
        ← intervalIntegral.integral_add (((ii m1 m1 b1 b1).const_mul _).sub ((ii m1 m2 b1 b2).const_mul _)) ((ii m2 m2 b2 b2).const_mul _)]
      exact intervalIntegral.integral_congr fun τ _ => by ring
    rw [h2] at h1; rw [f1, f2, f3]; nlinarith
  have hA0 : 0 < A := lt_of_lt_of_le (by positivity) hA
  -- discriminant
  have h3 : (X * C - X' * A) ^ 2 ≥ 0 := sq_nonneg _
  have h4 : X ^ 2 * (A * B) ≤ X ^ 2 * C ^ 2 := by nlinarith
  exact le_of_mul_le_mul_left h4 (by positivity)

/-- **Minkowski's inequality** for a body and a multiset of classes `b_j (1, t_j)` -/
theorem mink (hb : IsBody W) {κ : Type*} (T : Finset κ) (b t : κ → ℝ) (ht : ∀ j ∈ T, 0 ≤ t j ∧ t j ≤ 1) (hb0 : ∀ j ∈ T, 0 ≤ b j) :
    (∑ j ∈ T, ∑ j' ∈ T, b j * b j' * (1 + max (t j) (t j'))) * area W ≤ 4 * (∑ j ∈ T, b j * hW W ⟨1, t j⟩) ^ 2 := by
  set B := ∑ j ∈ T, ∑ j' ∈ T, b j * b j' * (1 + max (t j) (t j'))
  set V := ∑ j ∈ T, b j * hW W ⟨1, t j⟩
  have hB0 : 0 ≤ B := sum_nonneg fun i hi => sum_nonneg fun j hj => mul_nonneg (mul_nonneg (hb0 i hi) (hb0 j hj)) (by have := (ht i hi).1.trans (le_max_left (t i) (t j)); linarith)
  have key : ∀ N : ℕ, 1 ≤ N → B * (area W * (1 - 1 / N)) ≤ 4 * V ^ 2 := fun N hN => by
    obtain ⟨a, s, h1, h2, h3, h4⟩ := poly hb hN
    have h5 := form_cs (range N) T a s b t (fun i hi => h2 i (mem_range.1 hi)) ht (fun i hi => (h1 i (mem_range.1 hi)).le) hb0
    have h6 : ∑ i ∈ range N, ∑ j ∈ T, a i * b j * (1 + max (s i) (t j)) ≤ V := by
      rw [sum_comm]
      refine sum_le_sum fun j hj => ?_
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (h3 (t j) (ht j hj).1 (ht j hj).2) (hb0 j hj))
      rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
    have h7 : 0 ≤ ∑ i ∈ range N, ∑ j ∈ T, a i * b j * (1 + max (s i) (t j)) := sum_nonneg fun i hi => sum_nonneg fun j hj =>
      mul_nonneg (mul_nonneg (h1 i (mem_range.1 hi)).le (hb0 j hj)) (by have := (ht j hj).1.trans (le_max_right (s i) (t j)); linarith)
    have h8 := pow_le_pow_left₀ h7 h6 2
    calc _ ≤ B * (4 * ∑ i ∈ range N, ∑ j ∈ range N, a i * a j * (1 + max (s i) (s j))) := by gcongr
      _ = 4 * ((∑ i ∈ range N, ∑ j ∈ range N, a i * a j * (1 + max (s i) (s j))) * B) := by ring
      _ ≤ _ := by linarith
  have hl : Tendsto (fun N : ℕ => B * (area W * (1 - 1 / (N : ℝ)))) atTop (𝓝 (B * (area W * (1 - 0)))) :=
    ((tendsto_const_nhds.sub tendsto_one_div_atTop_nhds_zero_nat).const_mul _).const_mul _
  rw [sub_zero, mul_one] at hl
  exact le_of_tendsto hl (eventually_atTop.2 ⟨1, fun N hN => key N hN⟩)

theorem hW_cont (hb : IsBody W) : Continuous (hW W) := by
  obtain ⟨M, hM⟩ := hb.compact.isBounded.exists_norm_le
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 hb.zero)
  have key : ∀ v w, hW W v - hW W w ≤ M * ‖v - w‖ := fun v w => by
    have h1 := hW_add hb w (v - w)
    rw [add_sub_cancel] at h1
    have h2 : hW W (v - w) ≤ M * ‖v - w‖ := hW_le hb fun u hu => (ip_leb _ _).trans (by gcongr; exact hM u hu)
    linarith
  refine LipschitzWith.continuous (K := ⟨M, hM0⟩) (LipschitzWith.of_dist_le_mul fun v w => ?_)
  rw [Real.dist_eq, dist_eq_norm, abs_le]
  have h1 := key v w; have h2 := key w v; rw [norm_sub_rev] at h2
  constructor
  · show -(M * ‖v - w‖) ≤ _; linarith
  · exact h1

/-- the mean of the support function over the circle (half of the mean width) -/
noncomputable def hbar (W : Set ℂ) : ℝ := 4 / Real.pi * ∫ θ in (0 : ℝ)..Real.pi / 4, hW W (Complex.exp (θ * I))

/-- the mean of one summand -/
theorem edge_int {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : ∫ θ in (0 : ℝ)..Real.pi / 4, max (Real.cos θ * (1 + s)) (Real.cos θ + Real.sin θ) = Real.sqrt (1 + s ^ 2) := by
  set β := Real.arctan s with hβ
  have b0 : 0 ≤ β := Real.arctan_nonneg.2 h0
  have b1 : β ≤ Real.pi / 4 := by rw [← Real.arctan_one]; exact Real.arctan_strictMono.monotone h1
  have hpi := Real.pi_pos
  have hcos : 0 < Real.cos β := Real.cos_arctan_pos s
  have hsin : Real.sin β = s * Real.cos β := by rw [← Real.tan_mul_cos hcos.ne', hβ, Real.tan_arctan]
  have hc : Continuous fun θ => max (Real.cos θ * (1 + s)) (Real.cos θ + Real.sin θ) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 β) (hc.intervalIntegrable β _)]
  have cmp : ∀ θ, 0 ≤ θ → θ ≤ Real.pi / 4 → Real.sin (θ - β) = Real.cos β * (Real.sin θ - s * Real.cos θ) := fun θ _ _ => by rw [Real.sin_sub, hsin]; ring
  have i1 : ∫ θ in (0 : ℝ)..β, max (Real.cos θ * (1 + s)) (Real.cos θ + Real.sin θ) = ∫ θ in (0 : ℝ)..β, Real.cos θ * (1 + s) := by
    refine intervalIntegral.integral_congr fun θ hθ => max_eq_left ?_
    rw [Set.uIcc_of_le b0] at hθ
    have h2 := cmp θ hθ.1 (hθ.2.trans b1)
    have h3 : Real.sin (θ - β) ≤ 0 := Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [hθ.2]) (by linarith [hθ.1])
    rw [h2] at h3
    have := nonpos_of_mul_nonpos_right h3 hcos; linarith
  have i2 : ∫ θ in β..Real.pi / 4, max (Real.cos θ * (1 + s)) (Real.cos θ + Real.sin θ) = ∫ θ in β..Real.pi / 4, (Real.cos θ + Real.sin θ) := by
    refine intervalIntegral.integral_congr fun θ hθ => max_eq_right ?_
    rw [Set.uIcc_of_le b1] at hθ
    have h2 := cmp θ (b0.trans hθ.1) hθ.2
    have h3 : 0 ≤ Real.sin (θ - β) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1]) (by linarith [hθ.2])
    rw [h2] at h3
    have := nonneg_of_mul_nonneg_right h3 hcos; linarith
  rw [i1, i2, intervalIntegral.integral_mul_const, integral_cos, intervalIntegral.integral_add (Real.continuous_cos.intervalIntegrable _ _) (Real.continuous_sin.intervalIntegrable _ _), integral_cos, integral_sin, Real.sin_zero, Real.sin_pi_div_four, Real.cos_pi_div_four]
  have h4 : Real.sqrt (1 + s ^ 2) = Real.cos β * (1 + s ^ 2) := by
    rw [hβ, Real.cos_arctan]; field_simp; rw [Real.sq_sqrt (by positivity)]
  rw [h4, hsin]; ring

/-- **the isoperimetric inequality** in terms of the mean of the support function -/
theorem isoper (hb : IsBody W) : area W ≤ Real.pi * hbar W ^ 2 := by
  have hpi := Real.pi_pos
  have hc : Continuous fun θ : ℝ => hW W (Complex.exp (θ * I)) := (hW_cont hb).comp (by fun_prop)
  set J := ∫ θ in (0 : ℝ)..Real.pi / 4, hW W (Complex.exp (θ * I)) with hJ
  have key : ∀ N : ℕ, 1 ≤ N → area W * (1 - 1 / N) ≤ 16 / Real.pi * J ^ 2 := fun N hN => by
    obtain ⟨a, s, h1, h2, h3, h4⟩ := poly hb hN
    have h5 : ∑ i ∈ range N, a i * Real.sqrt (1 + s i ^ 2) ≤ J := by
      have e : ∑ i ∈ range N, a i * Real.sqrt (1 + s i ^ 2) = ∫ θ in (0 : ℝ)..Real.pi / 4, ∑ i ∈ range N, a i * max (Real.cos θ * (1 + s i)) (Real.cos θ + Real.sin θ) := by
        rw [intervalIntegral.integral_finset_sum fun i _ => by apply Continuous.intervalIntegrable; fun_prop]
        refine sum_congr rfl fun i hi => ?_
        rw [intervalIntegral.integral_const_mul, edge_int (h2 i (mem_range.1 hi)).1 (h2 i (mem_range.1 hi)).2]
      rw [e]
      refine intervalIntegral.integral_mono_on (by positivity) (by apply Continuous.intervalIntegrable; fun_prop) (hc.intervalIntegrable _ _) fun θ hθ => ?_
      have c0 : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      have t0 : 0 ≤ Real.tan θ := Real.tan_nonneg_of_nonneg_of_le_pi_div_two hθ.1 (by linarith [hθ.2])
      have t1 : Real.tan θ ≤ 1 := by
        rw [← Real.tan_pi_div_four]
        rcases hθ.2.eq_or_lt with h | h
        · rw [h]
        · exact (Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two hθ.1 (by linarith) h).le
      have h6 := mul_le_mul_of_nonneg_left (h3 _ t0 t1) c0.le
      have e2 : Complex.exp (θ * I) = (Real.cos θ : ℝ) * (⟨1, Real.tan θ⟩ : ℂ) := by
        apply Complex.ext
        · rw [Complex.exp_ofReal_mul_I_re, Complex.re_ofReal_mul, mul_one]
        · rw [Complex.exp_ofReal_mul_I_im, Complex.im_ofReal_mul, mul_comm, Real.tan_mul_cos c0.ne']
      rw [e2, hW_smul hb c0.le]
      refine le_trans (le_of_eq ?_) h6
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      have e3 : Real.cos θ * (1 + max (s i) (Real.tan θ)) = max (Real.cos θ * (1 + s i)) (Real.cos θ + Real.sin θ) := by
        rw [mul_add, mul_one, mul_max_of_nonneg _ _ c0.le, mul_comm (Real.cos θ) (Real.tan θ), Real.tan_mul_cos c0.ne', ← max_add_add_left]
        congr 1; ring
      rw [mul_left_comm, e3]
    have h6 : ∑ i ∈ range N, ∑ j ∈ range N, a i * a j * (1 + max (s i) (s j)) ≤ 4 / Real.pi * (∑ i ∈ range N, a i * Real.sqrt (1 + s i ^ 2)) ^ 2 := by
      have := slope_ineq (fun i : Fin N => a i) (fun i : Fin N => s i) (fun i => (h2 i i.2).1) fun i => (h2 i i.2).2
      rw [← Fin.sum_univ_eq_sum_range (fun i => a i * Real.sqrt (1 + s i ^ 2)), ← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range N, a i * a j * (1 + max (s i) (s j)))]
      simp only [← Fin.sum_univ_eq_sum_range (fun j => a _ * a j * (1 + max (s _) (s j)))]
      exact this
    have h7 : 0 ≤ ∑ i ∈ range N, a i * Real.sqrt (1 + s i ^ 2) := sum_nonneg fun i hi => mul_nonneg (h1 i (mem_range.1 hi)).le (Real.sqrt_nonneg _)
    calc _ ≤ 4 * ∑ i ∈ range N, ∑ j ∈ range N, a i * a j * (1 + max (s i) (s j)) := h4
      _ ≤ 4 * (4 / Real.pi * J ^ 2) := by gcongr; exact h6.trans (by gcongr)
      _ = _ := by ring
  have hl : Tendsto (fun N : ℕ => area W * (1 - 1 / (N : ℝ))) atTop (𝓝 (area W * (1 - 0))) :=
    (tendsto_const_nhds.sub tendsto_one_div_atTop_nhds_zero_nat).const_mul _
  rw [sub_zero, mul_one] at hl
  refine (le_of_tendsto hl (eventually_atTop.2 ⟨1, fun N hN => key N hN⟩)).trans (le_of_eq ?_)
  unfold hbar; rw [← hJ]; field_simp; ring

end Fences.LS

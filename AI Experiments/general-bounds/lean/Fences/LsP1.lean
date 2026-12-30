import Fences.LsA7

/-! The Hausdorff moment problem on `[-1,1]`: a bounded sequence with positive Hankel forms is a moment sequence. (For [Theorem 25.1].) -/

namespace Fences.LS
open Filter Topology MeasureTheory Finset Polynomial

/-- the functional with the moments `m` -/
noncomputable def Lm (m : ℕ → ℝ) : ℝ[X] →ₗ[ℝ] ℝ := Polynomial.lsum fun i => m i • LinearMap.id
theorem Lm_mon (m : ℕ → ℝ) (i : ℕ) (a : ℝ) : Lm m (monomial i a) = m i * a := by simp [Lm, Polynomial.lsum_apply]
theorem Lm_X (m : ℕ → ℝ) (i : ℕ) : Lm m (X ^ i) = m i := by rw [X_pow_eq_monomial, Lm_mon, mul_one]
theorem Lm_eq (m : ℕ → ℝ) (p : ℝ[X]) : Lm m p = ∑ i ∈ range (p.natDegree + 1), p.coeff i * m i := by
  conv_lhs => rw [p.as_sum_range]
  rw [map_sum]; exact sum_congr rfl fun i _ => by rw [Lm_mon, mul_comm]

variable {m : ℕ → ℝ} {B : ℝ}

theorem Lm_sq (hpos : ∀ (N : ℕ) (c : ℕ → ℝ), 0 ≤ ∑ s ∈ range N, ∑ t ∈ range N, c s * c t * m (s + t)) (q : ℝ[X]) : 0 ≤ Lm m (q * q) := by
  have : Lm m (q * q) = ∑ s ∈ range (q.natDegree + 1), ∑ t ∈ range (q.natDegree + 1), q.coeff s * q.coeff t * m (s + t) := by
    conv_lhs => rw [q.as_sum_range, sum_mul_sum]
    rw [map_sum]; refine sum_congr rfl fun s _ => ?_
    rw [map_sum]; refine sum_congr rfl fun t _ => ?_
    rw [monomial_mul_monomial, Lm_mon]; ring
  rw [this]; exact hpos _ _

/-- a bounded convex sequence decreases -/
theorem conv_bdd {a : ℕ → ℝ} (h : ∀ n, 2 * a (n + 1) ≤ a n + a (n + 2)) (hb : ∀ n, a n ≤ B) : a 1 ≤ a 0 := by
  by_contra hc; push Not at hc
  have h1 : ∀ n, a 1 - a 0 ≤ a (n + 1) - a n := fun n => by
    induction n with
    | zero => exact le_rfl
    | succ n ih => have := h n; linarith
  have h2 : ∀ n : ℕ, a 0 + n * (a 1 - a 0) ≤ a n := fun n => by
    induction n with
    | zero => simp
    | succ n ih => have := h1 n; push_cast; linarith
  obtain ⟨n, hn⟩ := exists_nat_gt ((B - a 0) / (a 1 - a 0))
  rw [div_lt_iff₀ (by linarith)] at hn
  linarith [h2 n, hb n]

theorem Lm_one_sub (hb : ∀ t, |m t| ≤ B) (hpos : ∀ (N : ℕ) (c : ℕ → ℝ), 0 ≤ ∑ s ∈ range N, ∑ t ∈ range N, c s * c t * m (s + t)) (q : ℝ[X]) : 0 ≤ Lm m ((1 - X ^ 2) * (q * q)) := by
  set a : ℕ → ℝ := fun n => Lm m (X ^ (2 * n) * (q * q)) with ha
  have h1 : a 1 ≤ a 0 := by
    refine conv_bdd (B := ∑ i ∈ range ((q * q).natDegree + 1), |(q * q).coeff i| * B) (fun n => ?_) fun n => ?_
    · have := Lm_sq hpos (X ^ n * q - X ^ (n + 2) * q)
      have e : (X ^ n * q - X ^ (n + 2) * q) * (X ^ n * q - X ^ (n + 2) * q) = X ^ (2 * n) * (q * q) - (2 : ℝ) • (X ^ (2 * (n + 1)) * (q * q)) + X ^ (2 * (n + 2)) * (q * q) := by
        rw [Polynomial.smul_eq_C_mul, show (C 2 : ℝ[X]) = 2 from rfl]; ring
      rw [e, map_add, map_sub, map_smul, smul_eq_mul] at this
      simp only [ha]; linarith
    · have e : a n = ∑ i ∈ range ((q * q).natDegree + 1), (q * q).coeff i * m (2 * n + i) := by
        simp only [ha]
        conv_lhs => rw [(q * q).as_sum_range, mul_sum]
        rw [map_sum]; refine sum_congr rfl fun i _ => ?_
        rw [X_pow_eq_monomial, monomial_mul_monomial, Lm_mon, one_mul, mul_comm]
      rw [e]; refine sum_le_sum fun i _ => (le_abs_self _).trans ?_
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _)
  have e : (1 - X ^ 2) * (q * q) = X ^ (2 * 0) * (q * q) - X ^ (2 * 1) * (q * q) := by ring
  rw [e, map_sub]; simp only [ha] at h1; linarith

/-- positivity on the Bernstein polynomials -/
theorem Lm_bern (hb : ∀ t, |m t| ≤ B) (hpos : ∀ (N : ℕ) (c : ℕ → ℝ), 0 ≤ ∑ s ∈ range N, ∑ t ∈ range N, c s * c t * m (s + t)) (i j : ℕ) : 0 ≤ Lm m ((1 + X) ^ i * (1 - X) ^ j) := by
  have hq := Lm_sq hpos; have hr := Lm_one_sub hb hpos
  have hp : ∀ q : ℝ[X], 0 ≤ Lm m ((1 + X) * (q * q)) := fun q => by
    have e : (1 + X) * (q * q) = (1 / 2 : ℝ) • (((1 + X) * q) * ((1 + X) * q) + (1 - X ^ 2) * (q * q)) := by
      have h2 : (C (1 / 2 : ℝ) : ℝ[X]) * 2 = 1 := by rw [show (2 : ℝ[X]) = C 2 from rfl, ← C_mul]; norm_num
      rw [Polynomial.smul_eq_C_mul]; linear_combination (-(1 + X) * (q * q)) * h2
    rw [e, map_smul, map_add, smul_eq_mul]; have := hq ((1 + X) * q); have := hr q; positivity
  have hm : ∀ q : ℝ[X], 0 ≤ Lm m ((1 - X) * (q * q)) := fun q => by
    have e : (1 - X) * (q * q) = (1 / 2 : ℝ) • (((1 - X) * q) * ((1 - X) * q) + (1 - X ^ 2) * (q * q)) := by
      have h2 : (C (1 / 2 : ℝ) : ℝ[X]) * 2 = 1 := by rw [show (2 : ℝ[X]) = C 2 from rfl, ← C_mul]; norm_num
      rw [Polynomial.smul_eq_C_mul]; linear_combination (-(1 - X) * (q * q)) * h2
    rw [e, map_smul, map_add, smul_eq_mul]; have := hq ((1 - X) * q); have := hr q; positivity
  obtain ⟨i', hi⟩ := Nat.even_or_odd' i; obtain ⟨j', hj⟩ := Nat.even_or_odd' j
  set q : ℝ[X] := (1 + X) ^ i' * (1 - X) ^ j'
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · convert hq q using 2; simp only [q]; ring
  · convert hm q using 2; simp only [q]; ring
  · convert hp q using 2; simp only [q]; ring
  · convert hr q using 2; simp only [q]; ring

/-- the factorial moments of the binomial distribution -/
theorem bern_fact (x : ℝ[X]) {n t : ℕ} (ht : t ≤ n) : ∑ k ∈ range (n + 1), ((k.choose t * n.choose k : ℕ) : ℝ[X]) * (x ^ k * (1 - x) ^ (n - k)) = (n.choose t : ℝ[X]) * x ^ t := by
  have h1 : ∑ k ∈ range (n + 1), ((k.choose t * n.choose k : ℕ) : ℝ[X]) * (x ^ k * (1 - x) ^ (n - k)) =
      ∑ k ∈ Ico t (n + 1), ((k.choose t * n.choose k : ℕ) : ℝ[X]) * (x ^ k * (1 - x) ^ (n - k)) := by
    rw [range_eq_Ico]; symm
    refine sum_subset (Ico_subset_Ico_left (Nat.zero_le _)) fun k hk hk' => ?_
    rw [mem_Ico] at hk hk'
    rw [Nat.choose_eq_zero_of_lt (by omega : k < t)]; simp
  rw [h1, sum_Ico_eq_sum_range, show n + 1 - t = (n - t) + 1 by omega]
  have h2 := add_pow x (1 - x) (n - t)
  rw [add_sub_cancel, one_pow] at h2
  calc _ = ∑ k ∈ range (n - t + 1), ((n.choose t : ℝ[X]) * x ^ t) * (x ^ k * (1 - x) ^ (n - t - k) * ((n - t).choose k : ℝ[X])) := by
        refine sum_congr rfl fun k hk => ?_
        have hk := mem_range.1 hk
        have h3 : n.choose (t + k) * (t + k).choose t = n.choose t * (n - t).choose k := by
          have := Nat.choose_mul (n := n) (k := t + k) (s := t) (by omega)
          rwa [show t + k - t = k by omega] at this
        rw [mul_comm ((t + k).choose t), h3, show n - (t + k) = n - t - k by omega, pow_add]; push_cast; ring
    _ = _ := by rw [← mul_sum, ← h2, mul_one]

/-- ordinary against factorial moments, uniformly -/
theorem fact_close (t : ℕ) : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k ≤ n, |((k : ℝ) / n) ^ t - (k.choose t : ℝ) / n.choose t| ≤ ε := by
  induction t with
  | zero => intro ε hε; exact Eventually.of_forall fun n k _ => by simp [hε.le]
  | succ t ih =>
    intro ε hε
    have h1 : Tendsto (fun n : ℕ => (t : ℝ) / n) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
    filter_upwards [ih (ε / 2) (by linarith), h1.eventually_le_const (show 0 < min (ε / 4) (1 / 2) by positivity), eventually_ge_atTop (t + 1)] with n h2 h3 hn k hk
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hkn : (k : ℝ) ≤ n := by exact_mod_cast hk
    have h3a := h3.trans (min_le_left _ _); have h3b := h3.trans (min_le_right _ _)
    rw [div_le_iff₀ hn0] at h3a h3b
    have hnt : (0 : ℝ) < n - t := by have : (t : ℝ) + 1 ≤ n := by { exact_mod_cast hn }
                                     linarith
    have hc : (0 : ℝ) < n.choose t := by exact_mod_cast Nat.choose_pos (by omega)
    -- the recursion
    have rec_ : ∀ j : ℕ, (j.choose (t + 1) : ℝ) * (t + 1) = j.choose t * (j - t) := fun j => by
      rcases le_or_gt t j with h | h
      · have := Nat.choose_succ_right_eq j t
        have h4 : ((j - t : ℕ) : ℝ) = j - t := by push_cast [h]; ring
        rw [← h4]; exact_mod_cast this
      · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega : j < t + 1)]; simp
    have e : (k.choose (t + 1) : ℝ) / n.choose (t + 1) = (k.choose t : ℝ) / n.choose t * ((k - t) / (n - t)) := by
      have a1 := rec_ k; have a2 := rec_ n
      have ht0 : (0 : ℝ) < (t : ℝ) + 1 := by positivity
      rw [← mul_div_mul_right _ _ ht0.ne', a1, a2]; field_simp
    have hA : 0 ≤ (k.choose t : ℝ) / n.choose t ∧ (k.choose t : ℝ) / n.choose t ≤ 1 := by
      refine ⟨by positivity, (div_le_one hc).2 (by exact_mod_cast Nat.choose_le_choose t hk)⟩
    set A := (k.choose t : ℝ) / n.choose t
    set y := (k : ℝ) / n with hy
    have hy0 : 0 ≤ y := by positivity
    have hy1 : y ≤ 1 := (div_le_one hn0).2 hkn
    have h5 : |y - (k - t) / (n - t)| ≤ ε / 2 := by
      have : y - (k - t) / (n - t) = t * (n - k) / (n * (n - t)) := by rw [hy]; field_simp; ring
      rw [this, abs_of_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (by positivity)), div_le_iff₀ (by positivity)]
      calc (t : ℝ) * (n - k) ≤ (ε / 4 * n) * n := mul_le_mul h3a (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by linarith) (by positivity)
        _ ≤ _ := by have : (n : ℝ) ≤ 2 * (n - t) := by { linarith }
                    calc ε / 4 * n * n ≤ ε / 4 * n * (2 * (n - t)) := by gcongr
                      _ = _ := by ring
    rw [e, pow_succ, show y ^ t * y - A * ((k - t) / (n - t)) = (y ^ t - A) * y + A * (y - (k - t) / (n - t)) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hy0, abs_of_nonneg hA.1]
    have a1 : |y ^ t - A| * y ≤ ε / 2 * 1 := mul_le_mul (h2 k hk) hy1 hy0 (by linarith)
    have a2 : A * |y - (k - t) / (n - t)| ≤ 1 * (ε / 2) := mul_le_mul hA.2 h5 (abs_nonneg _) zero_le_one
    linarith

/-- **the moment problem** -/
theorem hausdorff (hb : ∀ t, |m t| ≤ B) (hpos : ∀ (N : ℕ) (c : ℕ → ℝ), 0 ≤ ∑ s ∈ range N, ∑ t ∈ range N, c s * c t * m (s + t)) :
    ∃ ρ : Measure ℝ, IsFiniteMeasure ρ ∧ ρ (Set.Icc (-1) 1)ᶜ = 0 ∧ ∀ t, ∫ x, x ^ t ∂ρ = m t := by
  set x : ℝ[X] := C (1 / 2) * (1 + X) with hx
  have hx1 : 1 - x = C (1 / 2) * (1 - X) := by
    have h2 : (C (1 / 2 : ℝ) : ℝ[X]) * 2 = 1 := by rw [show (2 : ℝ[X]) = C 2 from rfl, ← C_mul]; norm_num
    rw [hx]; linear_combination -h2
  set L := Lm m
  have hβ : ∀ n k, 0 ≤ L (x ^ k * (1 - x) ^ (n - k)) := fun n k => by
    have : x ^ k * (1 - x) ^ (n - k) = ((1 / 2 : ℝ) ^ k * (1 / 2) ^ (n - k)) • ((1 + X) ^ k * (1 - X) ^ (n - k)) := by
      rw [hx1, hx, Polynomial.smul_eq_C_mul, mul_pow, mul_pow, C_mul, C_pow, C_pow]; ring
    rw [this, map_smul, smul_eq_mul]; exact mul_nonneg (by positivity) (Lm_bern hb hpos _ _)
  -- the weights of the discrete measures
  set w : ℕ → ℕ → ℝ := fun n k => n.choose k * L (x ^ k * (1 - x) ^ (n - k)) with hw
  have hw0 : ∀ n k, 0 ≤ w n k := fun n k => mul_nonneg (Nat.cast_nonneg _) (hβ n k)
  have hmom : ∀ {n t : ℕ}, t ≤ n → ∑ k ∈ range (n + 1), w n k * ((k.choose t : ℝ) / n.choose t) = L (x ^ t) := fun {n t} ht => by
    have h1 := congrArg L (bern_fact x ht)
    have h2 : ∀ (c : ℕ) (p : ℝ[X]), L ((c : ℝ[X]) * p) = c * L p := fun c p => by rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
    rw [map_sum] at h1; simp only [h2] at h1
    have hc : (0 : ℝ) < n.choose t := by exact_mod_cast Nat.choose_pos ht
    rw [← mul_right_inj' hc.ne', ← h1, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    simp only [hw]; push_cast; field_simp
  have hsum : ∀ n, ∑ k ∈ range (n + 1), w n k = m 0 := fun n => by
    have := hmom (n := n) (Nat.zero_le _); simp only [Nat.choose_zero_right, Nat.cast_one, div_one, mul_one, pow_zero] at this
    rw [this, ← Lm_X m 0, pow_zero]
  have hm0 : 0 ≤ m 0 := by rw [← hsum 0]; exact sum_nonneg fun k _ => hw0 _ _
  -- convergence of the moments
  have hlim : ∀ t, Tendsto (fun n : ℕ => ∑ k ∈ range (n + 1), w n k * ((k : ℝ) / n) ^ t) atTop (𝓝 (L (x ^ t))) := fun t => by
    rw [Metric.tendsto_atTop']
    intro ε hε
    obtain ⟨n₀, h1⟩ := eventually_atTop.1 (fact_close t (ε / (2 * (m 0 + 1))) (by positivity))
    refine ⟨max n₀ t, fun n hn => ?_⟩
    have hn1 : n₀ ≤ n := (le_max_left _ _).trans hn.le
    have hn2 : t ≤ n := (le_max_right _ _).trans hn.le
    rw [Real.dist_eq, ← hmom hn2, ← sum_sub_distrib]
    calc _ ≤ ∑ k ∈ range (n + 1), w n k * (ε / (2 * (m 0 + 1))) := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
          rw [← mul_sub, abs_mul, abs_of_nonneg (hw0 n k)]
          exact mul_le_mul_of_nonneg_left (h1 n hn1 k (by have := mem_range.1 hk; omega)) (hw0 n k)
      _ = m 0 / (m 0 + 1) * (ε / 2) := by rw [← sum_mul, hsum]; field_simp
      _ ≤ 1 * (ε / 2) := by gcongr; rw [div_le_one (by positivity)]; linarith
      _ < ε := by linarith
  -- a measure on [0,1]
  obtain ⟨ρ, hρf, hρs, hρ⟩ : ∃ ρ : Measure ℝ, IsFiniteMeasure ρ ∧ ρ (Set.Icc 0 1)ᶜ = 0 ∧ ∀ t, ∫ y, y ^ t ∂ρ = L (x ^ t) := by
    rcases hm0.eq_or_lt with h0 | h0
    · refine ⟨0, inferInstance, by simp, fun t => ?_⟩
      rw [integral_zero_measure]
      have h1 : ∀ n k, k ∈ range (n + 1) → w n k = 0 := fun n k hk => (sum_eq_zero_iff_of_nonneg fun k _ => hw0 n k).1 ((hsum n).trans h0.symm) k hk
      refine tendsto_nhds_unique ?_ (hlim t)
      refine tendsto_const_nhds.congr fun n => (sum_eq_zero fun k hk => by rw [h1 n k hk, zero_mul]).symm
    · let pt' : ℕ → ℕ → unitInterval := fun n k => Set.projIcc 0 1 zero_le_one ((k : ℝ) / n)
      have hpt : ∀ n k, k ≤ n → ((pt' n k : unitInterval) : ℝ) = (k : ℝ) / n := fun n k hk => by
        have h2 : (k : ℝ) / n ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hk) (Nat.cast_nonneg _)⟩
        simp only [pt']; rw [Set.projIcc_of_mem _ h2]
      let μ : ℕ → Measure unitInterval := fun n => ∑ k ∈ range (n + 1), ENNReal.ofReal (w n k / m 0) • Measure.dirac (pt' n k)
      have hP : ∀ n, IsProbabilityMeasure (μ n) := fun n => ⟨by
        simp only [μ]; rw [Measure.finsetSum_apply]
        simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
        rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => div_nonneg (hw0 n k) hm0, ← sum_div, hsum, div_self h0.ne', ENNReal.ofReal_one]⟩
      let PP : ℕ → ProbabilityMeasure unitInterval := fun n => ⟨μ n, hP n⟩
      obtain ⟨ν, φ, hφ, hl⟩ := CompactSpace.tendsto_subseq PP
      have hν : ∀ t, ∫ y : unitInterval, (y : ℝ) ^ t ∂(ν : Measure unitInterval) = L (x ^ t) / m 0 := fun t => by
        have h1 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hl (BoundedContinuousFunction.mkOfCompact ⟨fun y : unitInterval => (y : ℝ) ^ t, by fun_prop⟩)
        refine tendsto_nhds_unique h1 ((((hlim t).comp hφ.tendsto_atTop).div_const (m 0)).congr fun i => ?_)
        simp only [Function.comp, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk]
        change _ = ∫ y : unitInterval, (y : ℝ) ^ t ∂(μ (φ i))
        simp only [μ]
        rw [integral_finsetSum_measure fun k _ => (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top, sum_div]
        refine sum_congr rfl fun k hk => ?_
        rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (div_nonneg (hw0 _ k) hm0), hpt _ _ (by have := mem_range.1 hk; omega), smul_eq_mul]; ring
      refine ⟨ENNReal.ofReal (m 0) • (ν : Measure unitInterval).map Subtype.val, ?_, ?_, fun t => ?_⟩
      · haveI := Measure.isFiniteMeasure_map (ν : Measure unitInterval) Subtype.val
        exact ⟨by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
      · rw [Measure.smul_apply, Measure.map_apply measurable_subtype_coe measurableSet_Icc.compl]
        have : (Subtype.val ⁻¹' (Set.Icc (0 : ℝ) 1)ᶜ : Set unitInterval) = ∅ := by ext y; simp [y.2.1, y.2.2]
        rw [this]; simp
      · rw [integral_smul_measure, integral_map measurable_subtype_coe.aemeasurable (by fun_prop), hν, ENNReal.toReal_ofReal hm0, smul_eq_mul]; field_simp
  -- polynomials
  have hint : ∀ p : ℝ[X], Integrable (fun y => p.eval y) ρ := fun p => by
    have h1 : ρ.restrict (Set.Icc 0 1) = ρ := Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; exact hρs)
    rw [← h1]; exact p.continuous.continuousOn.integrableOn_compact isCompact_Icc
  have hpoly : ∀ p : ℝ[X], ∫ y, p.eval y ∂ρ = L (p.comp x) := fun p => by
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
    conv_rhs => rw [p.as_sum_range_C_mul_X_pow]
    have hcs : (∑ i ∈ range (p.natDegree + 1), C (p.coeff i) * X ^ i).comp x = ∑ i ∈ range (p.natDegree + 1), (C (p.coeff i) * X ^ i).comp x := map_sum (compRingHom x) _ _
    rw [hcs]
    simp only [eval_finset_sum, eval_mul, eval_C, eval_pow, eval_X, mul_comp, C_comp, pow_comp, X_comp]
    rw [integral_finset_sum _ fun i _ => ?_, map_sum]
    · refine sum_congr rfl fun i _ => ?_
      rw [integral_const_mul, hρ, ← Polynomial.smul_eq_C_mul, map_smul, smul_eq_mul]
    · have := hint (C (p.coeff i) * X ^ i); simpa using this
  have hf : Measurable fun y : ℝ => 2 * y - 1 := by fun_prop
  refine ⟨ρ.map fun y => 2 * y - 1, Measure.isFiniteMeasure_map _ _, ?_, fun t => ?_⟩
  · rw [Measure.map_apply hf measurableSet_Icc.compl]
    refine measure_mono_null (fun y hy => ?_) hρs
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hy ⊢
    rcases hy with h | h
    · left; linarith
    · right; linarith
  · rw [integral_map hf.aemeasurable (by fun_prop)]
    have h1 := hpoly ((C 2 * X - 1) ^ t)
    simp only [eval_pow, eval_sub, eval_mul, eval_C, eval_X, eval_one, pow_comp, sub_comp, mul_comp, C_comp, X_comp, one_comp] at h1
    rw [h1, ← Lm_X m t]; congr 2
    rw [hx, ← mul_assoc, ← C_mul]; norm_num

end Fences.LS

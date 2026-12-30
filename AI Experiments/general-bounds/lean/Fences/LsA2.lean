import Fences.Ls0

/-! Vitali's theorem for locally bounded sequences of holomorphic functions, and holomorphic parameter integrals. (Not in Mathlib.) -/

namespace Fences.LS
open Filter Topology MeasureTheory ComplexConjugate
open Complex (I)

/-- coefficients of the Taylor series -/
noncomputable def tc (h : ℂ → ℂ) (c : ℂ) (i : ℕ) : ℂ := (i.factorial : ℂ)⁻¹ * iteratedDeriv i h c

theorem tc_sum {h : ℂ → ℂ} {c : ℂ} {r : ℝ} (hd : DifferentiableOn ℂ h (Metric.ball c r)) {w : ℂ} (hw : w ∈ Metric.ball c r) :
    HasSum (fun i => tc h c i * (w - c) ^ i) (h w) := by
  have := Complex.hasSum_taylorSeries_on_ball hd hw
  have e : (fun i => tc h c i * (w - c) ^ i) = fun i : ℕ => (i.factorial : ℂ)⁻¹ • (w - c) ^ i • iteratedDeriv i h c := by
    funext i; simp only [tc, smul_eq_mul]; ring
  rw [e]; exact this

theorem tc_le {h : ℂ → ℂ} {c : ℂ} {r M : ℝ} (hr : 0 < r) (hd : DifferentiableOn ℂ h (Metric.ball c (2 * r))) (hM : ∀ w ∈ Metric.ball c (2 * r), ‖h w‖ ≤ M) (i : ℕ) :
    ‖tc h c i‖ ≤ M / r ^ i := by
  have h1 : DiffContOnCl ℂ h (Metric.ball c r) := by
    refine DifferentiableOn.diffContOnCl (hd.mono ?_)
    rw [closure_ball _ hr.ne']; exact Metric.closedBall_subset_ball (by linarith)
  have h2 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le i hr h1 (C := M) fun w hw => hM w (by
    rw [Metric.mem_sphere] at hw; rw [Metric.mem_ball, hw]; linarith)
  unfold tc
  have hf : (0 : ℝ) < i.factorial := by exact_mod_cast i.factorial_pos
  rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hf]
  refine h2.trans (le_of_eq ?_); ring

/-- the remainder after `k` terms, for `|w - c| ≤ σ < r` -/
theorem tc_rem {h : ℂ → ℂ} {c : ℂ} {r M σ : ℝ} (hr : 0 < r) (hd : DifferentiableOn ℂ h (Metric.ball c (2 * r))) (hM : ∀ w ∈ Metric.ball c (2 * r), ‖h w‖ ≤ M)
    (hσ : σ < r) (k : ℕ) {w : ℂ} (hw : ‖w - c‖ ≤ σ) :
    ‖h w - ∑ i ∈ Finset.range k, tc h c i * (w - c) ^ i‖ ≤ M * (‖w - c‖ / r) ^ k * (1 - σ / r)⁻¹ := by
  have hσ0 : 0 ≤ σ := (norm_nonneg _).trans hw
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM c (Metric.mem_ball_self (by linarith)))
  have hs := tc_sum hd (w := w) (by rw [Metric.mem_ball, dist_eq_norm]; linarith)
  have h1 := (hasSum_nat_add_iff' k).2 hs
  have hq : ‖w - c‖ / r ≤ σ / r := by gcongr
  have hq1 : σ / r < 1 := (div_lt_one hr).2 hσ
  have hg := (hasSum_geometric_of_lt_one (r := ‖w - c‖ / r) (by positivity) (hq.trans_lt hq1)).mul_left (M * (‖w - c‖ / r) ^ k)
  refine (h1.norm_le_of_bounded hg fun i => ?_).trans ?_
  · rw [norm_mul, norm_pow]
    calc _ ≤ M / r ^ (i + k) * ‖w - c‖ ^ (i + k) := by gcongr; exact tc_le hr hd hM _
      _ = _ := by rw [pow_add, pow_add, div_pow, div_pow]; field_simp
  · gcongr

/-- uniformly bounded holomorphic functions that tend to 0 at points accumulating at `c` tend to 0 uniformly near `c` -/
theorem small_of_small {ι : Type*} {l : Filter ι} {h : ι → ℂ → ℂ} {c : ℂ} {r M σ : ℝ} (hr : 0 < r) (hd : ∀ p, DifferentiableOn ℂ (h p) (Metric.ball c (2 * r)))
    (hM : ∀ p, ∀ w ∈ Metric.ball c (2 * r), ‖h p w‖ ≤ M) (hf : ∃ᶠ w in 𝓝[≠] c, Tendsto (h · w) l (𝓝 0)) (hσ : σ < r) (hσ0 : 0 ≤ σ) :
    ∀ ε > 0, ∀ᶠ p in l, ∀ w, ‖w - c‖ ≤ σ → ‖h p w‖ ≤ ε := by
  rcases l.eq_or_neBot with rfl | hl
  · simp
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (Filter.nonempty_of_neBot l).some c (Metric.mem_ball_self (by linarith)))
  -- the coefficients tend to 0
  have hco : ∀ k, Tendsto (fun p => tc (h p) c k) l (𝓝 0) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
    rw [NormedAddGroup.tendsto_nhds_zero]
    intro ε hε
    set η := min (r / 2) (ε * r ^ (k + 1) / (4 * M + 1)) with hη
    have hη0 : 0 < η := by
      refine lt_min (by linarith) ?_
      positivity
    have hne : ∀ᶠ w in 𝓝[≠] c, w ≠ c ∧ ‖w - c‖ < η := by
      refine (eventually_mem_nhdsWithin.mono fun w hw => hw).and (mem_nhdsWithin_of_mem_nhds ?_)
      filter_upwards [Metric.ball_mem_nhds c hη0] with w hw
      rwa [Metric.mem_ball, dist_eq_norm] at hw
    obtain ⟨w, hw0, hwc, hwη⟩ := (hf.and_eventually hne).exists
    have hn : 0 < ‖w - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hwc)
    have hT : Tendsto (fun p => h p w - ∑ i ∈ Finset.range k, tc (h p) c i * (w - c) ^ i) l (𝓝 0) := by
      have := hw0.sub (tendsto_finsetSum (Finset.range k) fun i hi => (ih i (Finset.mem_range.1 hi)).mul_const ((w - c) ^ i))
      simpa using this
    have hT' := (NormedAddGroup.tendsto_nhds_zero.1 hT) (ε / 2 * ‖w - c‖ ^ k) (by positivity)
    filter_upwards [hT'] with p hp
    have hr2 : ‖w - c‖ ≤ r / 2 := hwη.le.trans (min_le_left _ _)
    have hR := tc_rem hr (hd p) (hM p) (σ := r / 2) (by linarith) (k + 1) hr2
    rw [Finset.sum_range_succ] at hR
    have e1 : (1 - r / 2 / r)⁻¹ = 2 := by field_simp; norm_num
    rw [e1] at hR
    have h3 : ‖tc (h p) c k‖ * ‖w - c‖ ^ k < ε / 2 * ‖w - c‖ ^ k + M * (‖w - c‖ / r) ^ (k + 1) * 2 := by
      rw [← norm_pow, ← norm_mul]
      calc _ = ‖(h p w - ∑ i ∈ Finset.range k, tc (h p) c i * (w - c) ^ i) - (h p w - (∑ i ∈ Finset.range k, tc (h p) c i * (w - c) ^ i + tc (h p) c k * (w - c) ^ k))‖ := by
            congr 1; ring
        _ ≤ _ := (norm_sub_le _ _)
        _ < _ := by rw [norm_pow]; exact add_lt_add_of_lt_of_le hp hR
    have h4 : M * (‖w - c‖ / r) ^ (k + 1) * 2 ≤ ε / 2 * ‖w - c‖ ^ k := by
      have h5 : ‖w - c‖ ≤ ε * r ^ (k + 1) / (4 * M + 1) := hwη.le.trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at h5
      have h6 : 4 * M * ‖w - c‖ ≤ ε * r ^ (k + 1) := by nlinarith
      rw [div_pow, mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      calc _ = (4 * M * ‖w - c‖) * (‖w - c‖ ^ k / 2) := by ring
        _ ≤ (ε * r ^ (k + 1)) * (‖w - c‖ ^ k / 2) := by gcongr
        _ = _ := by ring
    have : ‖tc (h p) c k‖ * ‖w - c‖ ^ k < ε * ‖w - c‖ ^ k := by linarith
    exact lt_of_mul_lt_mul_right this (by positivity)
  intro ε hε
  have hq1 : σ / r < 1 := (div_lt_one hr).2 hσ
  obtain ⟨k, hk⟩ : ∃ k : ℕ, M * (σ / r) ^ k * (1 - σ / r)⁻¹ < ε / 2 := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hq1).const_mul M).mul_const (1 - σ / r)⁻¹
    simp only [mul_zero, zero_mul] at this
    exact (this.eventually_lt_const (by positivity)).exists
  have hs : Tendsto (fun p => ∑ i ∈ Finset.range k, ‖tc (h p) c i‖ * σ ^ i) l (𝓝 0) := by
    have := tendsto_finsetSum (Finset.range k) fun i _ => ((hco i).norm.mul_const (σ ^ i))
    simpa using this
  filter_upwards [hs.eventually_lt_const (show 0 < ε / 2 by positivity)] with p hp w hw
  have hR := tc_rem hr (hd p) (hM p) hσ k hw
  have h1 : ‖∑ i ∈ Finset.range k, tc (h p) c i * (w - c) ^ i‖ ≤ ∑ i ∈ Finset.range k, ‖tc (h p) c i‖ * σ ^ i := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, norm_pow]; gcongr
  have h2 : M * (‖w - c‖ / r) ^ k * (1 - σ / r)⁻¹ ≤ M * (σ / r) ^ k * (1 - σ / r)⁻¹ := by
    have : 0 < 1 - σ / r := by linarith
    gcongr
  calc ‖h p w‖ = ‖(h p w - ∑ i ∈ Finset.range k, tc (h p) c i * (w - c) ^ i) + ∑ i ∈ Finset.range k, tc (h p) c i * (w - c) ^ i‖ := by congr 1; ring
    _ ≤ _ := norm_add_le _ _
    _ ≤ ε := by linarith

/-- the same for convergence -/
theorem cauchy_near {f : ℕ → ℂ → ℂ} {c : ℂ} {r M σ : ℝ} (hr : 0 < r) (hd : ∀ p, DifferentiableOn ℂ (f p) (Metric.ball c (2 * r)))
    (hM : ∀ p, ∀ w ∈ Metric.ball c (2 * r), ‖f p w‖ ≤ M) (hf : ∃ᶠ w in 𝓝[≠] c, CauchySeq (f · w)) (hσ : σ < r) (hσ0 : 0 ≤ σ) :
    ∀ ε > 0, ∀ᶠ p : ℕ × ℕ in atTop, ∀ w, ‖w - c‖ ≤ σ → ‖f p.1 w - f p.2 w‖ ≤ ε := by
  refine small_of_small (h := fun p : ℕ × ℕ => fun w => f p.1 w - f p.2 w) (M := M + M) hr (fun p => (hd p.1).sub (hd p.2))
    (fun p w hw => (norm_sub_le _ _).trans (add_le_add (hM p.1 w hw) (hM p.2 w hw))) (hf.mono fun w hw => ?_) hσ hσ0
  rw [cauchySeq_iff_tendsto_dist_atTop_0] at hw
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa [dist_eq_norm] using hw

/-- **Vitali's theorem** -/
theorem vitali {U : Set ℂ} (hU : IsOpen U) (hc : IsPreconnected U) {f : ℕ → ℂ → ℂ} (hd : ∀ n, DifferentiableOn ℂ (f n) U)
    (hb : ∀ z ∈ U, ∃ r > 0, ∃ M : ℝ, ∀ n, ∀ w ∈ Metric.ball z r, ‖f n w‖ ≤ M) {x : ℂ} (hx : x ∈ U) (hf : ∃ᶠ w in 𝓝[≠] x, CauchySeq (f · w)) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g U ∧ TendstoLocallyUniformlyOn f g atTop U := by
  -- balls
  have hB : ∀ z ∈ U, ∃ r > 0, ∃ M : ℝ, Metric.ball z (4 * r) ⊆ U ∧ ∀ n, ∀ w ∈ Metric.ball z (4 * r), ‖f n w‖ ≤ M := by
    intro z hz
    obtain ⟨r, hr, M, hM⟩ := hb z hz
    obtain ⟨s, hs, hsU⟩ := Metric.isOpen_iff.1 hU z hz
    refine ⟨min r s / 4, by positivity, M, ?_, fun n w hw => hM n w (Metric.ball_subset_ball ?_ hw)⟩
    · rw [mul_div_cancel₀ _ (by norm_num)]; exact (Metric.ball_subset_ball (min_le_right _ _)).trans hsU
    · rw [mul_div_cancel₀ _ (by norm_num)]; exact min_le_left _ _
  let V : Set ℂ := {z | ∀ᶠ w in 𝓝 z, CauchySeq (f · w)}
  have hVo : IsOpen V := isOpen_iff_mem_nhds.2 fun z hz => eventually_eventually_nhds.2 hz
  have near : ∀ (c : ℂ) (r M : ℝ), 0 < r → (∀ p, DifferentiableOn ℂ (f p) (Metric.ball c (2 * r))) → (∀ p, ∀ w ∈ Metric.ball c (2 * r), ‖f p w‖ ≤ M) →
      (∃ᶠ w in 𝓝[≠] c, CauchySeq (f · w)) → ∀ z ∈ Metric.ball c r, z ∈ V := by
    intro c r M hr h1 h2 h3 z hz
    refine Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hz) fun w hw => ?_
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have := cauchy_near hr h1 h2 h3 hw (norm_nonneg _)
    show CauchySeq (f · w)
    rw [cauchySeq_iff_tendsto_dist_atTop_0, Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [this (ε / 2) (by positivity)] with p hp
    have := hp w le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, dist_eq_norm]; linarith
  have hxV : x ∈ V := by
    obtain ⟨r, hr, M, h1, h2⟩ := hB x hx
    exact near x r M hr (fun p => (hd p).mono ((Metric.ball_subset_ball (by linarith)).trans h1)) (fun p w hw => h2 p w (Metric.ball_subset_ball (by linarith) hw)) hf x
      (Metric.mem_ball_self hr)
  have hUV : U ⊆ V := by
    refine hc.subset_of_closure_inter_subset hVo ⟨x, hx, hxV⟩ ?_
    rintro z ⟨hz, hzU⟩
    obtain ⟨r, hr, M, h1, h2⟩ := hB z hzU
    obtain ⟨w, hwV, hw⟩ := Metric.mem_closure_iff.1 hz r hr
    have hsub : Metric.ball w (2 * r) ⊆ Metric.ball z (4 * r) := Metric.ball_subset_ball' (by rw [dist_comm]; linarith)
    refine near w r M hr (fun p => (hd p).mono (hsub.trans h1)) (fun p v hv => h2 p v (hsub hv)) ?_ z (by rwa [Metric.mem_ball])
    exact (Filter.Eventually.filter_mono nhdsWithin_le_nhds hwV).frequently
  have hlim : ∀ z ∈ U, ∃ l, Tendsto (f · z) atTop (𝓝 l) := fun z hz => cauchySeq_tendsto_of_complete (hUV hz).self_of_nhds
  choose! g hg using hlim
  have hT : TendstoLocallyUniformlyOn f g atTop U := by
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro ε hε z hz
    obtain ⟨r, hr, M, h1, h2⟩ := hB z hz
    have hsub : Metric.ball z (2 * r) ⊆ Metric.ball z (4 * r) := Metric.ball_subset_ball (by linarith)
    refine ⟨Metric.ball z (r / 2), mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ (by linarith)), ?_⟩
    have := cauchy_near hr (fun p => (hd p).mono (hsub.trans h1)) (fun p w hw => h2 p w (hsub hw))
      ((Filter.Eventually.filter_mono nhdsWithin_le_nhds (hUV hz)).frequently) (σ := r / 2) (by linarith) (by linarith) (ε / 2) (by linarith)
    rw [← prod_atTop_atTop_eq] at this
    filter_upwards [this.curry] with n hn w hw
    have hw' : ‖w - z‖ ≤ r / 2 := by rw [Metric.mem_ball, dist_eq_norm] at hw; exact hw.le
    have hwU : w ∈ U := h1 (Metric.ball_subset_ball (by linarith) hw)
    have h3 : Tendsto (fun m => ‖f n w - f m w‖) atTop (𝓝 ‖f n w - g w‖) := (tendsto_const_nhds.sub (hg w hwU)).norm
    have h4 := le_of_tendsto h3 (hn.mono fun m hm => hm w hw')
    rw [dist_comm, dist_eq_norm]; linarith
  exact ⟨g, hT.differentiableOn (Eventually.of_forall hd) hU, hT⟩

/-- a holomorphic parameter integral -/
theorem holo_integral {α : Type*} [MeasurableSpace α] {μ : Measure α} {F : α → ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hm : ∀ u ∈ U, AEStronglyMeasurable (F · u) μ)
    (hd : ∀ w, DifferentiableOn ℂ (F w) U) (hb : ∀ u ∈ U, ∃ r > 0, ∃ G : α → ℝ, Integrable G μ ∧ ∀ w, ∀ v ∈ Metric.ball u r, v ∈ U → ‖F w v‖ ≤ G w) :
    DifferentiableOn ℂ (fun u => ∫ w, F w u ∂μ) U := by
  intro u hu
  obtain ⟨r, hr, G, hG, hGb⟩ := hb u hu
  obtain ⟨s, hs, hsU⟩ := Metric.isOpen_iff.1 hU u hu
  set t := min r s / 2 with ht
  have ht0 : 0 < t := by positivity
  have htr : 2 * t ≤ r := by rw [ht]; linarith [min_le_left r s]
  have hts : 2 * t ≤ s := by rw [ht]; linarith [min_le_right r s]
  have hsub : ∀ v ∈ Metric.ball u t, Metric.closedBall v (t / 2) ⊆ U ∩ Metric.ball u r := by
    intro v hv w hw
    rw [Metric.mem_ball] at hv; rw [Metric.mem_closedBall] at hw
    have : dist w u < 2 * t := by linarith [dist_triangle w v u]
    exact ⟨hsU (by rw [Metric.mem_ball]; linarith), by rw [Metric.mem_ball]; linarith⟩
  have huU : Metric.ball u t ⊆ U := fun v hv => (hsub v hv (Metric.mem_closedBall_self (by linarith))).1
  have hder : ∀ w, ∀ v ∈ Metric.ball u t, ‖deriv (F w) v‖ ≤ 2 / t * G w := by
    intro w v hv
    have h1 : DiffContOnCl ℂ (F w) (Metric.ball v (t / 2)) := by
      refine DifferentiableOn.diffContOnCl ((hd w).mono ?_)
      rw [closure_ball _ (by positivity)]; exact fun z hz => (hsub v hv hz).1
    have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (C := G w) (by positivity : 0 < t / 2) h1 fun z hz =>
      hGb w z (hsub v hv (Metric.sphere_subset_closedBall hz)).2 (hsub v hv (Metric.sphere_subset_closedBall hz)).1
    refine this.trans (le_of_eq ?_); field_simp
  have hdu : AEStronglyMeasurable (fun w => deriv (F w) u) μ := by
    -- the derivative is a limit of difference quotients
    have hseq : ∀ w, Tendsto (fun n : ℕ => ((t / (2 * (n + 1)) : ℝ) : ℂ)⁻¹ • (F w (u + (t / (2 * (n + 1)) : ℝ)) - F w u)) atTop (𝓝 (deriv (F w) u)) := by
      intro w
      have h1 := ((hd w).differentiableAt (hU.mem_nhds hu)).hasDerivAt.tendsto_slope_zero
      refine h1.comp (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩)
      · rw [show (0 : ℂ) = ((0 : ℝ) : ℂ) by simp]
        refine (Complex.continuous_ofReal.tendsto 0).comp ?_
        have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (t / 2)
        rw [mul_zero] at this
        refine this.congr fun n => ?_
        field_simp
      · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Complex.ofReal_eq_zero]; positivity
    refine aestronglyMeasurable_of_tendsto_ae atTop (fun n => ?_) (Eventually.of_forall hseq)
    have hmem : u + ((t / (2 * (n + 1)) : ℝ) : ℂ) ∈ Metric.ball u t := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [div_lt_iff₀ (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
    exact ((hm _ (huU hmem)).sub (hm u hu)).const_smul ((t / (2 * (n + 1)) : ℝ) : ℂ)⁻¹
  have := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := fun v w => F w v) (F' := fun v w => deriv (F w) v) (x₀ := u) (s := Metric.ball u t)
    (bound := fun w => 2 / t * G w) (Metric.ball_mem_nhds u ht0) (eventually_of_mem (Metric.ball_mem_nhds u ht0) fun v hv => hm v (huU hv))
    (hG.mono' (hm u hu) (Eventually.of_forall fun w => hGb w u (Metric.mem_ball_self hr) hu)) hdu (Eventually.of_forall fun w v hv => hder w v hv) (hG.const_mul _)
    (Eventually.of_forall fun w v hv => ((hd w).differentiableAt (hU.mem_nhds (huU hv))).hasDerivAt)
  exact this.2.differentiableAt.differentiableWithinAt

end Fences.LS

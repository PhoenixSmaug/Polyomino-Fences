import Fences.LsP7

/-! Rotation invariance of the tangent. (For [Theorem 25.1].) -/

namespace Fences.LS
open Filter Topology MeasureTheory ComplexConjugate
open Complex (I)
open scoped ENNReal ContDiff FourierTransform Manifold

/-! ### smooth functions determine a measure -/

theorem smooth_le {μ₁ μ₂ : Measure ℂ} [IsLocallyFiniteMeasure μ₁] [IsLocallyFiniteMeasure μ₂] (h : ∀ f : ℂ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → ∫ x, f x ∂μ₁ = ∫ x, f x ∂μ₂)
    {U : Set ℂ} (hU : IsOpen U) : μ₁ U ≤ μ₂ U := by
  rw [hU.measure_eq_iSup_isCompact μ₁]
  refine iSup₂_le fun K hKU => iSup_le fun hK => ?_
  obtain ⟨V, hV, hKV, hVU, hVc⟩ := exists_open_between_and_isCompact_closure hK hU hKU
  obtain ⟨f, f0, f1, f2⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := (⊤ : ℕ∞)) (𝓘(ℝ, ℂ)) (s := Vᶜ) (t := K) hV.isClosed_compl hK.isClosed (Set.disjoint_left.2 fun x hx hx' => hx (hKV hx'))
  have hf : ContDiff ℝ ∞ f := f.contMDiff.contDiff
  have hs : HasCompactSupport f := HasCompactSupport.intro hVc fun x hx => f0 fun hxV => hx (subset_closure hxV)
  have i1 : Integrable f μ₁ := hf.continuous.integrable_of_hasCompactSupport hs
  have i2 : Integrable f μ₂ := hf.continuous.integrable_of_hasCompactSupport hs
  have h0 : ∀ x, 0 ≤ f x := fun x => (f2 x).1
  calc μ₁ K = ∫⁻ x, K.indicator 1 x ∂μ₁ := (lintegral_indicator_one hK.measurableSet).symm
    _ ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ₁ := lintegral_mono fun x => by
        by_cases hx : x ∈ K
        · rw [Set.indicator_of_mem hx, f1 hx]; simp
        · rw [Set.indicator_of_notMem hx]; exact zero_le
    _ = ENNReal.ofReal (∫ x, f x ∂μ₁) := (ofReal_integral_eq_lintegral_ofReal i1 (ae_of_all _ h0)).symm
    _ = ENNReal.ofReal (∫ x, f x ∂μ₂) := by rw [h f hf hs]
    _ = ∫⁻ x, ENNReal.ofReal (f x) ∂μ₂ := ofReal_integral_eq_lintegral_ofReal i2 (ae_of_all _ h0)
    _ ≤ ∫⁻ x, U.indicator 1 x ∂μ₂ := lintegral_mono fun x => by
        by_cases hx : x ∈ U
        · rw [Set.indicator_of_mem hx, Pi.one_apply, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (f2 x).2
        · have : f x = 0 := f0 fun hxV => hx (hVU (subset_closure hxV))
          simp [this]
    _ = μ₂ U := lintegral_indicator_one hU.measurableSet

theorem smooth_ext {μ₁ μ₂ : Measure ℂ} [IsLocallyFiniteMeasure μ₁] [IsLocallyFiniteMeasure μ₂] (h : ∀ f : ℂ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → ∫ x, f x ∂μ₁ = ∫ x, f x ∂μ₂) : μ₁ = μ₂ := by
  ext A _
  rw [A.measure_eq_iInf_isOpen μ₁, A.measure_eq_iInf_isOpen μ₂]
  refine iInf_congr fun U => iInf_congr fun _ => iInf_congr fun hU => ?_
  exact le_antisymm (smooth_le h hU) (smooth_le (fun f a b => (h f a b).symm) hU)

theorem lf_map {μ : Measure ℂ} [IsLocallyFiniteMeasure μ] {f : ℂ → ℂ} (hf : Measurable f) (hn : ∀ x, ‖f x‖ = ‖x‖) : IsLocallyFiniteMeasure (μ.map f) := ⟨fun x => by
  refine ⟨Metric.ball 0 (‖x‖ + 1), Metric.isOpen_ball.mem_nhds (by simp), ?_⟩
  rw [Measure.map_apply hf measurableSet_ball]
  have : f ⁻¹' Metric.ball 0 (‖x‖ + 1) = Metric.ball 0 (‖x‖ + 1) := by ext y; simp [hn]
  rw [this]; exact (measure_mono Metric.ball_subset_closedBall).trans_lt (isCompact_closedBall _ _).measure_lt_top⟩

variable {ν : Bool → ℕ → Measure ℂ} {F : Bool → ℕ → ℂ → ℝ} {s : Bool → ℕ → ℝ} {μ : Measure ℂ} {A : ℝ} {C : ℂ → ℝ}

/-- test functions with support in the good set -/
theorem SeqD.goodlim (h : SeqD ν F s μ A) (hC : ∀ b p, Good b p → Tendsto (F b · p) atTop (𝓝 (C p))) {b : Bool} {K : Set ℂ} (hK : IsCompact K) (hKg : ∀ p ∈ K, Good b p)
    {φ : ℂ → ℝ} (hφ : Continuous φ) (h0 : ∀ p ∉ K, φ p = 0) : Tendsto (fun i => ∫ p, φ p * F b i p) atTop (𝓝 (∫ p, φ p * C p)) := by
  have c1 : Continuous fun p => cw b p := by unfold cw ip; fun_prop
  have c2 : Continuous fun p => ck b p := by unfold ck ip; fun_prop
  obtain ⟨t, ht, ht1, htK⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ ∀ p ∈ K, t ≤ |cw b p| ∧ t ≤ |ck b p| := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, le_rfl, fun p hp => absurd hp (Set.notMem_empty _)⟩
    · obtain ⟨p, hp, hmin⟩ := hK.exists_isMinOn hne (f := fun p => min |cw b p| |ck b p|) (by fun_prop)
      have := hKg p hp
      refine ⟨min 1 (min |cw b p| |ck b p|), lt_min one_pos (lt_min (abs_pos.2 this.1) (abs_pos.2 this.2)), min_le_left _ _, fun q hq => ?_⟩
      have h2 : min |cw b p| |ck b p| ≤ min |cw b q| |ck b q| := hmin hq
      exact ⟨(min_le_right _ _).trans (h2.trans (min_le_left _ _)), (min_le_right _ _).trans (h2.trans (min_le_right _ _))⟩
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (f := fun p => |cw b p| + |ck b p|) (by fun_prop)
  have hsm : ∀ᶠ i in atTop, s b i * (2 * M) ≤ 1 := by
    have := (h.sl b).mul_const (2 * M); rw [zero_mul] at this; exact this.eventually_le_const one_pos
  have hsupp : HasCompactSupport φ := HasCompactSupport.intro hK h0
  refine tendsto_integral_filter_of_dominated_convergence (fun p => |φ p| * (3072 * A / t ^ 2)) (Eventually.of_forall fun i => (hφ.mul (h.cont b i)).aestronglyMeasurable) ?_ ?_ ?_
  · filter_upwards [hsm] with i hi
    refine ae_of_all _ fun p => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h.nn b i p)]
    by_cases hp : p ∈ K
    · have hm := hM p hp
      rw [Real.norm_of_nonneg (by positivity)] at hm
      have := h.up b i ht ht1 (htK p hp).1 (htK p hp).2 (by linarith [abs_nonneg (ck b p)]) (by linarith [abs_nonneg (cw b p)]) hi
      gcongr
    · rw [h0 p hp]; simp
  · exact (hφ.abs.integrable_of_hasCompactSupport hsupp.norm).mul_const _
  · refine ae_of_all _ fun p => ?_
    by_cases hp : p ∈ K
    · exact (hC b p (hKg p hp)).const_mul _
    · simp only [h0 p hp, zero_mul]; exact tendsto_const_nhds

/-- the angular cutoff -/
noncomputable def ang2 (p : ℂ) : ℝ := (2 * p.re * p.im / (p.re ^ 2 + p.im ^ 2)) ^ 2
noncomputable def kapA (p : ℂ) : ℝ := Real.smoothTransition (3 * ang2 p - 1)

theorem den_pos {p : ℂ} (hp : p ≠ 0) : 0 < p.re ^ 2 + p.im ^ 2 := by
  have := Complex.normSq_pos.2 hp; rw [Complex.normSq_apply] at this; nlinarith

/-- test functions that vanish near 0 -/
theorem SeqD.offlim (h : SeqD ν F s μ A) (hcC : ContinuousOn C {0}ᶜ) (hC : ∀ b p, Good b p → Tendsto (F b · p) atTop (𝓝 (C p))) {φ : ℂ → ℝ} (h1 : ContDiff ℝ ∞ φ) (h2 : HasCompactSupport φ) (h0 : (0 : ℂ) ∉ tsupport φ) :
    Integrable (fun p => φ p * C p) ∧ Tendsto (fun i => ∫ p, φ p * F false i p) atTop (𝓝 (∫ p, φ p * C p)) := by
  have hz : ∀ᶠ p in 𝓝 (0 : ℂ), φ p = 0 := by
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds h0] with p hp; exact image_eq_zero_of_notMem_tsupport hp
  have hsmooth : ContDiff ℝ ∞ fun p => φ p * kapA p := by
    rw [contDiff_iff_contDiffAt]; intro p
    by_cases hp : p = 0
    · subst hp
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hz] with q hq; rw [hq, zero_mul]
    · refine h1.contDiffAt.mul ?_
      have hre : ContDiffAt ℝ ∞ (fun p : ℂ => p.re) p := Complex.reCLM.contDiff.contDiffAt
      have him : ContDiffAt ℝ ∞ (fun p : ℂ => p.im) p := Complex.imCLM.contDiff.contDiffAt
      have hang : ContDiffAt ℝ ∞ ang2 p := by
        unfold ang2
        exact (((contDiffAt_const.mul hre).mul him).div ((hre.pow 2).add (him.pow 2)) (den_pos hp).ne').pow 2
      exact ContDiffAt.comp p (Real.smoothTransition.contDiff.contDiffAt) ((contDiffAt_const.mul hang).sub contDiffAt_const)
  have hsmooth2 : ContDiff ℝ ∞ fun p => φ p * (1 - kapA p) := by
    have : (fun p => φ p * (1 - kapA p)) = fun p => φ p - φ p * kapA p := by funext p; ring
    rw [this]; exact h1.sub hsmooth
  have hKc : IsCompact (tsupport φ) := h2
  have hne : ∀ p ∈ tsupport φ, p ≠ 0 := fun p hp h => h0 (h ▸ hp)
  -- the two compact sets
  set K₁ : Set ℂ := tsupport φ ∩ {p | (p.re ^ 2 + p.im ^ 2) ^ 2 ≤ 3 * (2 * p.re * p.im) ^ 2} with hK₁
  set K₂ : Set ℂ := tsupport φ ∩ {p | 3 * (2 * p.re * p.im) ^ 2 ≤ 2 * (p.re ^ 2 + p.im ^ 2) ^ 2} with hK₂
  have k1 : IsCompact K₁ := hKc.inter_right (isClosed_le (by fun_prop) (by fun_prop))
  have k2 : IsCompact K₂ := hKc.inter_right (isClosed_le (by fun_prop) (by fun_prop))
  have g1 : ∀ p ∈ K₁, Good false p := fun p hp => by
    have hd := den_pos (hne p hp.1); have h3 : (p.re ^ 2 + p.im ^ 2) ^ 2 ≤ 3 * (2 * p.re * p.im) ^ 2 := hp.2
    have h4 : 0 < (p.re ^ 2 + p.im ^ 2) ^ 2 := by positivity
    constructor
    · intro h5; have h5 : p.re = 0 := by simpa [cw, ip, fn] using h5
      rw [h5] at h3 h4; nlinarith
    · intro h5; have h5 : p.im = 0 := by simpa [ck, ip, fe] using h5
      rw [h5] at h3 h4; nlinarith
  have g2 : ∀ p ∈ K₂, Good true p := fun p hp => by
    have hd := den_pos (hne p hp.1); have h3 : 3 * (2 * p.re * p.im) ^ 2 ≤ 2 * (p.re ^ 2 + p.im ^ 2) ^ 2 := hp.2
    have h4 : 0 < (p.re ^ 2 + p.im ^ 2) ^ 2 := by positivity
    have h6 : (Real.sqrt 2) ≠ 0 := by positivity
    have e1 : cw true p = (p.re - p.im) / Real.sqrt 2 := by simp [cw, ip, fn, Complex.div_ofReal_re, Complex.div_ofReal_im]; ring
    have e2 : ck true p = (p.re + p.im) / Real.sqrt 2 := by simp [ck, ip, fe, Complex.div_ofReal_re, Complex.div_ofReal_im]; ring
    constructor
    · rw [e1]; intro h5; have h5 := (div_eq_zero_iff.1 h5).resolve_right h6
      have h5 : p.re = p.im := by linarith
      rw [h5] at h3 h4; nlinarith
    · rw [e2]; intro h5; have h5 := (div_eq_zero_iff.1 h5).resolve_right h6
      have h5 : p.re = -p.im := by linarith
      rw [h5] at h3 h4; nlinarith
  have z1 : ∀ p ∉ K₁, φ p * kapA p = 0 := fun p hp => by
    by_cases hpt : p ∈ tsupport φ
    · have h3 : ¬ (p.re ^ 2 + p.im ^ 2) ^ 2 ≤ 3 * (2 * p.re * p.im) ^ 2 := fun h => hp ⟨hpt, h⟩
      have hd := den_pos (hne p hpt)
      have : 3 * ang2 p - 1 ≤ 0 := by
        unfold ang2; rw [div_pow, ← mul_div_assoc, sub_nonpos, div_le_one (by positivity)]; exact (not_le.1 h3).le
      unfold kapA; rw [Real.smoothTransition.zero_of_nonpos this, mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport hpt, zero_mul]
  have z2 : ∀ p ∉ K₂, φ p * (1 - kapA p) = 0 := fun p hp => by
    by_cases hpt : p ∈ tsupport φ
    · have h3 : ¬ 3 * (2 * p.re * p.im) ^ 2 ≤ 2 * (p.re ^ 2 + p.im ^ 2) ^ 2 := fun h => hp ⟨hpt, h⟩
      have hd := den_pos (hne p hpt)
      have : 1 ≤ 3 * ang2 p - 1 := by
        unfold ang2; rw [div_pow, ← mul_div_assoc, le_sub_iff_add_le, le_div_iff₀ (by positivity)]; linarith [not_le.1 h3]
      unfold kapA; rw [Real.smoothTransition.one_of_one_le this, sub_self, mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport hpt, zero_mul]
  have l1 := h.goodlim hC k1 g1 hsmooth.continuous z1
  have l2 := h.goodlim hC k2 g2 hsmooth2.continuous z2
  -- transfer of the second part between the frames
  have hc2 : HasCompactSupport fun p => φ p * (1 - kapA p) := h2.mul_right
  have hc1 : HasCompactSupport fun p => φ p * kapA p := h2.mul_right
  obtain ⟨L, hL⟩ := h.test hsmooth2 hc2
  have hLe := tendsto_nhds_unique (hL true) l2
  have l3 := hL false; rw [hLe] at l3
  -- integrability
  have hint : ∀ {ψ : ℂ → ℝ}, Continuous ψ → HasCompactSupport ψ → (∀ p, φ p = 0 → ψ p = 0) → Integrable fun p => ψ p * C p := fun {ψ} a1 a2 a3 => by
    refine Continuous.integrable_of_hasCompactSupport ?_ a2.mul_right
    rw [continuous_iff_continuousAt]; intro p
    by_cases hp : p = 0
    · subst hp
      refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [hz] with q hq; rw [a3 q hq, zero_mul]
    · exact a1.continuousAt.mul (hcC.continuousAt (isOpen_compl_singleton.mem_nhds hp))
  refine ⟨hint h1.continuous h2 fun _ h => h, ?_⟩
  have e1 : ∫ p, φ p * C p = (∫ p, φ p * kapA p * C p) + ∫ p, φ p * (1 - kapA p) * C p := by
    rw [← integral_add (hint hsmooth.continuous hc1 fun p h => by rw [h, zero_mul]) (hint hsmooth2.continuous hc2 fun p h => by rw [h, zero_mul])]
    exact integral_congr_ae (ae_of_all _ fun p => by ring)
  rw [e1]
  refine (l1.add l3).congr fun i => ?_
  have hF := h.cont false i
  have i1 : Integrable fun p => φ p * kapA p * F false i p := (hsmooth.continuous.mul hF).integrable_of_hasCompactSupport hc1.mul_right
  have i2 : Integrable fun p => φ p * (1 - kapA p) * F false i p := (hsmooth2.continuous.mul hF).integrable_of_hasCompactSupport hc2.mul_right
  rw [← integral_add i1 i2]
  exact integral_congr_ae (ae_of_all _ fun p => by ring)

/-- the weighted mass of the transforms -/
theorem SeqD.wF (h : SeqD ν F s μ A) : ∃ B : ℝ, 0 ≤ B ∧ ∀ b i, Integrable (fun p => wQ p * F b i p) ∧ ∫ p, wQ p * F b i p ≤ B := by
  obtain ⟨C₁, hC₁, hbox⟩ := box_sum
  have hA := h.A0
  refine ⟨C₁ * (48 * Real.pi * A), by positivity, fun b i => ?_⟩
  haveI := h.fin b i
  have hFm : Measurable fun p => ENNReal.ofReal (F b i p) := (h.cont b i).measurable.ennreal_ofReal
  set σ := (volume : Measure ℂ).withDensity fun p => ENNReal.ofReal (F b i p) with hσ
  have h1 : ∀ n, σ (Bx n) ≤ ENNReal.ofReal (48 * Real.pi * A) := fun n => by
    set c : ℂ := ⟨(n.1 : ℝ), (n.2 : ℝ)⟩
    obtain ⟨g1, g2⟩ := FT_ball hA (h.wb b i) (h.nn b i) (h.ft b i) c
    have hm : MeasurableSet {x : ℂ | |x.re - n.1| ≤ 1 / 2 ∧ |x.im - n.2| ≤ 1 / 2} :=
      (measurableSet_le (f := fun x : ℂ => |x.re - n.1|) (by fun_prop) measurable_const).inter (measurableSet_le (f := fun x : ℂ => |x.im - n.2|) (by fun_prop) measurable_const)
    have hp0 : ∀ p, 0 ≤ 3 * (Real.exp (-‖p - c‖ ^ 2) * F b i p) := fun p => by have := h.nn b i p; positivity
    calc σ (Bx n) = ∫⁻ p in Bx n, ENNReal.ofReal (F b i p) := withDensity_apply _ hm
      _ ≤ ∫⁻ p in Bx n, ENNReal.ofReal (3 * (Real.exp (-‖p - c‖ ^ 2) * F b i p)) := setLIntegral_mono' hm fun p hp => by
          refine ENNReal.ofReal_le_ofReal ?_
          have h3 : ‖p - c‖ ^ 2 ≤ 1 := by
            have a1 := abs_le.1 hp.1; have a2 := abs_le.1 hp.2
            rw [Complex.sq_norm, Complex.normSq_apply]; simp only [Complex.sub_re, Complex.sub_im, c]; nlinarith
          have h6 : Real.exp (-1) ≤ Real.exp (-‖p - c‖ ^ 2) := Real.exp_le_exp.2 (by linarith)
          have h7 : (1 : ℝ) / 3 ≤ Real.exp (-1) := by rw [Real.exp_neg, ← one_div]; exact one_div_le_one_div_of_le (Real.exp_pos _) (by linarith [Real.exp_one_lt_d9])
          have := h.nn b i p; nlinarith
      _ ≤ ∫⁻ p, ENNReal.ofReal (3 * (Real.exp (-‖p - c‖ ^ 2) * F b i p)) := setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (∫ p, 3 * (Real.exp (-‖p - c‖ ^ 2) * F b i p)) := (ofReal_integral_eq_lintegral_ofReal (g1.const_mul 3) (ae_of_all _ hp0)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by rw [integral_const_mul]; linarith)
  have h2 := hbox σ _ (by positivity) h1
  have h0 : ∀ p, 0 ≤ wQ p * F b i p := fun p => mul_nonneg (wQ_pos p).le (h.nn b i p)
  have h3 : ∫⁻ p, ENNReal.ofReal (wQ p * F b i p) ≤ ENNReal.ofReal (C₁ * (48 * Real.pi * A)) := by
    rw [hσ, lintegral_withDensity_eq_lintegral_mul _ hFm wQ_cont.measurable.ennreal_ofReal] at h2
    refine le_trans (le_of_eq (lintegral_congr fun p => ?_)) h2
    rw [ENNReal.ofReal_mul (wQ_pos p).le, mul_comm]; rfl
  have hi : Integrable fun p => wQ p * F b i p := ⟨(wQ_cont.mul (h.cont b i)).aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ h0)]; exact h3.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hi, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ h0)]; exact h3

end Fences.LS

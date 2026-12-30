import Fences.LsP8
import Fences.LsN1

/-! Rotation invariance of the tangent, second part; compactness. (For [Theorem 25.1].) -/

namespace Fences.LS
open Filter Topology MeasureTheory ComplexConjugate
open Complex (I)
open scoped ENNReal ContDiff FourierTransform

variable {ν : Bool → ℕ → Measure ℂ} {F : Bool → ℕ → ℂ → ℝ} {s : Bool → ℕ → ℝ} {μ : Measure ℂ} {A : ℝ} {C : ℂ → ℝ}

/-- the radial cutoff -/
noncomputable def rcut (η M : ℝ) (p : ℂ) : ℝ := Real.smoothTransition (‖p‖ ^ 2 / η - 1) * Real.smoothTransition (M + 1 - ‖p‖ ^ 2)
theorem rcut_smooth (η M : ℝ) : ContDiff ℝ ∞ (rcut η M) := by
  unfold rcut
  have h : ContDiff ℝ ∞ fun p : ℂ => ‖p‖ ^ 2 := contDiff_norm_sq ℝ
  exact (Real.smoothTransition.contDiff.comp ((h.div_const _).sub contDiff_const)).mul (Real.smoothTransition.contDiff.comp (contDiff_const.sub h))
theorem rcut_mem (η M : ℝ) (p : ℂ) : 0 ≤ rcut η M p ∧ rcut η M p ≤ 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _), mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)⟩
theorem rcut_one {η M : ℝ} (hη : 0 < η) {p : ℂ} (h1 : 2 * η ≤ ‖p‖ ^ 2) (h2 : ‖p‖ ^ 2 ≤ M) : rcut η M p = 1 := by
  unfold rcut
  rw [Real.smoothTransition.one_of_one_le (by rw [le_sub_iff_add_le, le_div_iff₀ hη]; linarith), Real.smoothTransition.one_of_one_le (by linarith), one_mul]
theorem rcut_zero {η M : ℝ} (hη : 0 < η) {p : ℂ} (h : ‖p‖ ^ 2 ≤ η) : rcut η M p = 0 := by
  unfold rcut; rw [Real.smoothTransition.zero_of_nonpos (by rw [sub_nonpos, div_le_one hη]; exact h), zero_mul]
theorem rcut_supp {η M : ℝ} (hM : 0 ≤ M) : HasCompactSupport (rcut η M) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) (M + 1)) fun p hp => ?_
  rw [mem_closedBall_zero_iff, not_le] at hp
  unfold rcut; rw [Real.smoothTransition.zero_of_nonpos (x := M + 1 - ‖p‖ ^ 2) (by nlinarith), mul_zero]
theorem rcut_off {η M : ℝ} (hη : 0 < η) {φ : ℂ → ℝ} : (0 : ℂ) ∉ tsupport fun p => φ p * rcut η M p := by
  rw [notMem_tsupport_iff_eventuallyEq]
  have : ∀ᶠ p : ℂ in 𝓝 0, ‖p‖ ^ 2 < η := (by fun_prop : Continuous fun p : ℂ => ‖p‖ ^ 2).continuousAt.eventually_lt continuousAt_const (by simpa using hη)
  filter_upwards [this] with p hp; rw [rcut_zero hη hp.le, mul_zero]; rfl

theorem schw_pw (s : SchwartzMap ℂ ℂ) : ∃ D : ℝ, 0 ≤ D ∧ ∀ x, ‖s x‖ ≤ D / (1 + ‖x‖) ^ 5 := by
  set M := 2 ^ 5 * (Finset.Iic ((5, 0) : ℕ × ℕ)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) s
  have h' : ∀ x, (1 + ‖x‖) ^ 5 * ‖s x‖ ≤ M := fun x => by
    have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (5, 0)) (k := 5) (n := 0) le_rfl le_rfl s x
    rwa [norm_iteratedFDeriv_zero] at h
  exact ⟨M, le_trans (by positivity) (h' 0), fun x => by rw [le_div_iff₀ (by positivity), mul_comm]; exact h' x⟩
theorem pw_wQ (x : ℂ) : ((1 + ‖x‖) ^ 4)⁻¹ ≤ wQ x := by
  refine le_trans ?_ (wQ_ge x)
  have hn := norm_nonneg x
  have : (1 + ‖x‖ ^ 2) ^ 2 ≤ (1 + ‖x‖) ^ 4 := by
    rw [show (1 + ‖x‖) ^ 4 = ((1 + ‖x‖) ^ 2) ^ 2 by ring]; gcongr; nlinarith
  gcongr

/-- **invariance under rotations** -/
theorem SeqD.rotM (h : SeqD ν F s μ A) (c : Circle) : μ.map (fun x => (c : ℂ) * x) = μ := by
  haveI := h.lf
  have hcn : ∀ x : ℂ, ‖(c : ℂ) * x‖ = ‖x‖ := fun x => by simp
  have hcm : Measurable fun x : ℂ => (c : ℂ) * x := by fun_prop
  haveI := lf_map (μ := μ) hcm hcn
  obtain ⟨C, hC0, hC⟩ := h.lim
  obtain ⟨hcC, hrad⟩ := h.radial hC0 hC
  obtain ⟨B, hB0, hB⟩ := h.wF
  refine smooth_ext fun f hf hfs => ?_
  rw [integral_map hcm.aemeasurable hf.continuous.aestronglyMeasurable]
  have hpi := Real.pi_pos
  -- `f` as a Fourier transform
  let f₁ : ℂ → ℂ := fun y => (f ((2 * Real.pi) • y) : ℂ)
  have hf₁ : ContDiff ℝ ∞ f₁ := Complex.ofRealCLM.contDiff.comp (hf.comp (contDiff_const_smul _))
  have hf₁s : HasCompactSupport f₁ := (hfs.comp_smul (by positivity : (2 * Real.pi) ≠ 0)).comp_left (g := fun x : ℝ => (x : ℂ)) Complex.ofReal_zero
  let S : SchwartzMap ℂ ℂ := hf₁s.toSchwartzMap hf₁
  let g : SchwartzMap ℂ ℂ := 𝓕⁻ S
  have hg : 𝓕 g = S := FourierTransform.fourier_fourierInv_eq S
  have hgS : ∀ x : ℂ, 𝓕 g ((2 * Real.pi)⁻¹ • x) = f x := fun x => by
    rw [hg]; change (f ((2 * Real.pi) • ((2 * Real.pi)⁻¹ • x)) : ℂ) = _
    rw [smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
  have e1 : ∀ (ν' : Measure ℂ) [IsFiniteMeasure ν'], ∫ p, g p * FT ν' p = ((∫ x, f x ∂ν' : ℝ) : ℂ) := fun ν' _ => by
    rw [FT_schw]; simp_rw [hgS]; rw [integral_complex_ofReal]
  -- the difference on the Fourier side
  let ψ : ℂ → ℂ := fun p => g (c * p) - g p
  have hgc : Continuous g := g.continuous
  have hψc : Continuous ψ := by simp only [ψ]; fun_prop
  have hgd : ContDiff ℝ ∞ g := g.smooth ⊤
  have hψd : ContDiff ℝ ∞ ψ := (hgd.comp (contDiff_const.mul contDiff_id)).sub hgd
  have hFTb : ∀ (ν' : Measure ℂ) [IsFiniteMeasure ν'], ∀ p, ‖FT ν' p‖ ≤ ν'.real Set.univ := fun ν' _ p => by
    unfold FT
    refine (norm_integral_le_of_norm_le_const (C := 1) (ae_of_all _ fun x => ?_)).trans (by rw [one_mul])
    rw [show -(I * ((ip p x : ℝ) : ℂ)) = ((-ip p x : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hgFi : ∀ (ν' : Measure ℂ) [IsFiniteMeasure ν'], Integrable fun p => g p * FT ν' p := fun ν' _ =>
    g.integrable.mul_bdd (c := ν'.real Set.univ) (FT_cont ν').aestronglyMeasurable (ae_of_all _ (hFTb ν'))
  have hgci : Integrable fun p => g (c * p) := ((rot_mp c).integrable_comp hgc.aestronglyMeasurable).2 g.integrable
  have hgcFi : ∀ i, Integrable fun p => g (c * p) * FT (ν false i) p := fun i => by
    haveI := h.fin false i
    exact hgci.mul_bdd (c := (ν false i).real Set.univ) (FT_cont _).aestronglyMeasurable (ae_of_all _ (hFTb _))
  have e2 : ∀ i, ∫ p, ψ p * (F false i p : ℂ) = (((∫ x, f (c * x) ∂(ν false i)) - ∫ x, f x ∂(ν false i) : ℝ) : ℂ) := fun i => by
    haveI := h.fin false i
    haveI : IsFiniteMeasure ((ν false i).map fun x => (c : ℂ) * x) := Measure.isFiniteMeasure_map _ _
    have h1 : ∫ p, g (c * p) * FT (ν false i) p = ∫ p, g p * FT ((ν false i).map fun x => (c : ℂ) * x) p := by
      have h2 : ∀ q, FT ((ν false i).map fun x => (c : ℂ) * x) q = FT (ν false i) (conj (c : ℂ) * q) := fun q => by
        have := FT_rot (ν false i) (conj (c : ℂ)) q; rwa [Complex.conj_conj] at this
      have hcc : (conj (c : ℂ)) * c = 1 := by rw [mul_comm, Complex.mul_conj, Circle.normSq_coe]; simp
      have h3 := (rot_mp c).integral_comp (g := fun q => g q * FT ((ν false i).map fun x => (c : ℂ) * x) q) ((Homeomorph.mulLeft₀ (c : ℂ) c.coe_ne_zero).measurableEmbedding)
      rw [← h3]; refine integral_congr_ae (ae_of_all _ fun p => ?_)
      simp only; rw [h2, ← mul_assoc, hcc, one_mul]
    have h4 : ∫ p, ψ p * (F false i p : ℂ) = (∫ p, g (c * p) * FT (ν false i) p) - ∫ p, g p * FT (ν false i) p := by
      rw [← integral_sub (hgcFi i) (hgFi _)]
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      simp only [ψ]; rw [h.ft]; ring
    rw [h4, h1, e1, e1, integral_map hcm.aemeasurable hf.continuous.aestronglyMeasurable]; push_cast; ring
  -- the bound of `ψ`
  obtain ⟨D, hD0, hD⟩ := schw_pw g
  have hψb : ∀ p, ‖ψ p‖ ≤ 2 * D / (1 + ‖p‖) * wQ p := fun p => by
    have h1 := hD (c * p); rw [hcn] at h1
    calc ‖ψ p‖ ≤ ‖g (c * p)‖ + ‖g p‖ := norm_sub_le _ _
      _ ≤ D / (1 + ‖p‖) ^ 5 + D / (1 + ‖p‖) ^ 5 := add_le_add h1 (hD p)
      _ = 2 * D / (1 + ‖p‖) * ((1 + ‖p‖) ^ 4)⁻¹ := by field_simp; ring
      _ ≤ _ := by gcongr; exact pw_wQ p
  -- the limit on an annulus is zero
  have hann : ∀ η M : ℝ, 0 < η → 0 ≤ M → ∀ ℓ : ℂ →L[ℝ] ℝ, Tendsto (fun i => ∫ p, ℓ (ψ p) * rcut η M p * F false i p) atTop (𝓝 0) := fun η M hη hM ℓ => by
    have a1 := (h.offlim hcC hC (φ := fun p => ℓ (ψ p) * rcut η M p) ((ℓ.contDiff.comp hψd).mul (rcut_smooth η M)) (rcut_supp hM).mul_left (rcut_off hη)).2
    have a2 := (h.offlim hcC hC (φ := fun p => ℓ (g p) * rcut η M p) ((ℓ.contDiff.comp hgd).mul (rcut_smooth η M)) (rcut_supp hM).mul_left (rcut_off hη)).1
    have a3 : ∀ p : ℂ, rcut η M (c * p) = rcut η M p ∧ C (c * p) = C p := fun p => by
      refine ⟨by unfold rcut; rw [hcn], ?_⟩
      by_cases hp : p = 0
      · rw [hp, mul_zero]
      · exact (hrad p _ hp (hcn p).symm).symm
    have me := (Homeomorph.mulLeft₀ (c : ℂ) c.coe_ne_zero).measurableEmbedding
    have a4 := (rot_mp c).integral_comp me (g := fun p => ℓ (g p) * rcut η M p * C p)
    have a5 : Integrable fun p : ℂ => ℓ (g (c * p)) * rcut η M (c * p) * C (c * p) := ((rot_mp c).integrable_comp_emb me).2 a2
    simp only [(a3 _).1, (a3 _).2] at a4 a5
    have a6 : ∫ p, ℓ (ψ p) * rcut η M p * C p = 0 := by
      have : ∀ p, ℓ (ψ p) * rcut η M p * C p = ℓ (g (c * p)) * rcut η M p * C p - ℓ (g p) * rcut η M p * C p := fun p => by simp only [ψ, map_sub]; ring
      simp_rw [this]; rw [integral_sub a5 a2, a4, sub_self]
    rwa [a6] at a1
  -- the difference tends to 0
  have hFint : ∀ i {φ : ℂ → ℝ}, Continuous φ → (∃ E : ℝ, 0 ≤ E ∧ ∀ p, |φ p| ≤ E * wQ p) → Integrable (fun p => φ p * F false i p) := fun i φ a ⟨E, hE, hb⟩ => by
    refine ((hB false i).1.const_mul E).mono' (a.mul (h.cont false i)).aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h.nn false i p), ← mul_assoc]; exact mul_le_mul_of_nonneg_right (hb p) (h.nn false i p)
  have hD1 : ∀ p : ℂ, 2 * D / (1 + ‖p‖) ≤ 2 * D := fun p => div_le_self (by positivity) (by linarith [norm_nonneg p])
  have hzero : ∀ ℓ : ℂ →L[ℝ] ℝ, (∀ z, |ℓ z| ≤ ‖z‖) → Tendsto (fun i => ∫ p, ℓ (ψ p) * F false i p) atTop (𝓝 0) := fun ℓ hℓ => by
    rw [Metric.tendsto_atTop']
    intro ε hε
    set ε₁ := ε / (2 * (B + 1)) with hε₁
    have hε1 : 0 < ε₁ := by positivity
    have hψ0 : ψ 0 = 0 := by simp [ψ]
    obtain ⟨r, hr, hrb⟩ := Metric.continuous_iff.1 hψc 0 (ε₁ / 4) (by positivity)
    set η := min (1 / 2) (r ^ 2 / 4) with hη
    have hη0 : 0 < η := by positivity
    set M := (2 * D / ε₁) ^ 2 with hM
    have hsm : ∀ p, |ℓ (ψ p) * (1 - rcut η M p)| ≤ ε₁ * wQ p := fun p => by
      have hw := (wQ_pos p).le
      have b1 := rcut_mem η M p
      rw [abs_mul, abs_of_nonneg (by linarith [b1.2] : 0 ≤ 1 - rcut η M p)]
      rcases lt_or_ge (‖p‖ ^ 2) (2 * η) with h1 | h1
      · have h2 : ‖p‖ ^ 2 ≤ 1 := by linarith [min_le_left (1 / 2) (r ^ 2 / 4)]
        have h3 : ‖p‖ < r := by
          refine lt_of_pow_lt_pow_left₀ 2 hr.le ?_
          have := min_le_right (1 / 2) (r ^ 2 / 4); nlinarith
        have h4 := hrb p (by rwa [dist_zero_right]); rw [hψ0, dist_zero_right] at h4
        have h5 : 1 / 4 ≤ wQ p := by
          refine le_trans ?_ (wQ_ge p)
          rw [one_div]; have : (1 + ‖p‖ ^ 2) ^ 2 ≤ (1 + 1) ^ 2 := by gcongr
          exact inv_anti₀ (by positivity) (by linarith)
        calc _ ≤ ε₁ / 4 * 1 := mul_le_mul ((hℓ _).trans h4.le) (by linarith [b1.1]) (by linarith [b1.2]) (by positivity)
          _ = ε₁ * (1 / 4) := by ring
          _ ≤ _ := by gcongr
      · rcases le_total (‖p‖ ^ 2) M with h2 | h2
        · rw [rcut_one hη0 h1 h2, sub_self, mul_zero]; positivity
        · have h3 : 2 * D / ε₁ ≤ ‖p‖ := le_of_sq_le_sq h2 (norm_nonneg _)
          have h4 : 2 * D / (1 + ‖p‖) ≤ ε₁ := by
            rw [div_le_iff₀ (by positivity)]; rw [div_le_iff₀ hε1] at h3; nlinarith [norm_nonneg p]
          calc _ ≤ ‖ψ p‖ * 1 := mul_le_mul (hℓ _) (by linarith [b1.1]) (by linarith [b1.2]) (norm_nonneg _)
            _ ≤ 2 * D / (1 + ‖p‖) * wQ p := by rw [mul_one]; exact hψb p
            _ ≤ _ := by gcongr
    obtain ⟨n, hn⟩ := Metric.tendsto_atTop'.1 (hann η M hη0 (by positivity) ℓ) (ε / 2) (by positivity)
    refine ⟨n, fun i hi => ?_⟩
    have h1 := hn i hi; rw [Real.dist_eq, sub_zero] at h1 ⊢
    have hrc : Continuous (rcut η M) := (rcut_smooth η M).continuous
    have hℓc : Continuous fun p => ℓ (ψ p) := ℓ.continuous.comp hψc
    have i1 := hFint i (φ := fun p => ℓ (ψ p) * rcut η M p) (hℓc.mul hrc) ⟨2 * D, by positivity, fun p => by
      have b1 := rcut_mem η M p
      rw [abs_mul, abs_of_nonneg b1.1]
      calc _ ≤ ‖ψ p‖ * 1 := mul_le_mul (hℓ _) b1.2 b1.1 (norm_nonneg _)
        _ ≤ 2 * D / (1 + ‖p‖) * wQ p := by rw [mul_one]; exact hψb p
        _ ≤ _ := mul_le_mul_of_nonneg_right (hD1 p) (wQ_pos p).le⟩
    have i2 := hFint i (φ := fun p => ℓ (ψ p) * (1 - rcut η M p)) (hℓc.mul (continuous_const.sub hrc)) ⟨ε₁, hε1.le, hsm⟩
    have e3 : ∫ p, ℓ (ψ p) * F false i p = (∫ p, ℓ (ψ p) * rcut η M p * F false i p) + ∫ p, ℓ (ψ p) * (1 - rcut η M p) * F false i p := by
      rw [← integral_add i1 i2]; exact integral_congr_ae (ae_of_all _ fun p => by ring)
    have e4 : |∫ p, ℓ (ψ p) * (1 - rcut η M p) * F false i p| ≤ ε₁ * B := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le ((hB false i).1.const_mul ε₁) (ae_of_all _ fun p => ?_)).trans ?_
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h.nn false i p), ← mul_assoc]; exact mul_le_mul_of_nonneg_right (hsm p) (h.nn false i p)
      · rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (hB false i).2 hε1.le
    have e5 : ε₁ * B ≤ ε / 2 := by
      rw [hε₁, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    rw [e3]; exact (abs_add_le _ _).trans_lt (by linarith)
  have hre := hzero Complex.reCLM Complex.abs_re_le_norm
  -- the limits on the other side
  have v1 := h.vag false f hf.continuous hfs
  have v2 := h.vag false (fun x => f (c * x)) (by have := hf.continuous; fun_prop) (hfs.comp_homeomorph (Homeomorph.mulLeft₀ (c : ℂ) c.coe_ne_zero))
  have e6 : ∀ i, ∫ p, Complex.reCLM (ψ p) * F false i p = (∫ x, f (c * x) ∂(ν false i)) - ∫ x, f x ∂(ν false i) := fun i => by
    have hi : Integrable fun p => ψ p * (F false i p : ℂ) := by
      refine ((hB false i).1.const_mul (2 * D)).mono' (hψc.mul (Complex.continuous_ofReal.comp (h.cont false i))).aestronglyMeasurable (ae_of_all _ fun p => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (h.nn false i p), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((hψb p).trans (mul_le_mul_of_nonneg_right (hD1 p) (wQ_pos p).le)) (h.nn false i p)
    have h1 := congrArg Complex.re (e2 i)
    rw [Complex.ofReal_re] at h1; rw [← h1]
    have h2 : ∫ p, (ψ p * (F false i p : ℂ)).re = (∫ p, ψ p * (F false i p : ℂ)).re := integral_re hi
    rw [← h2]; exact integral_congr_ae (ae_of_all _ fun p => by simp)
  have h3 := tendsto_nhds_unique (hre.congr e6) (v2.sub v1)
  linarith

/-! ### compactness -/

/-- **a subsequence converges vaguely** -/
theorem vague_compact {ν : ℕ → Measure ℂ} (hA : 0 ≤ A) (h : ∀ i, WB A (ν i)) (h1 : ∀ i, 1 ≤ ν i {x : ℂ | |x.re| ≤ 1 ∧ |x.im| ≤ 1}) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ μ : Measure ℂ, IsLocallyFiniteMeasure μ ∧ Vague (fun i => ν (φ i)) μ := by
  let v : ℂ → ℝ := fun x => wQ x / (1 + ‖x‖ ^ 2)
  have hvc : Continuous v := wQ_cont.div (by fun_prop) fun x => by positivity
  have hv0 : ∀ x, 0 < v x := fun x => div_pos (wQ_pos x) (by positivity)
  have hvw : ∀ x, v x ≤ wQ x := fun x => div_le_self (wQ_pos x).le (by nlinarith [sq_nonneg ‖x‖])
  have hvi : ∀ i, Integrable v (ν i) := fun i => ((h i).bd hA hvc.aestronglyMeasurable zero_le_one fun x => by rw [Real.norm_of_nonneg (hv0 x).le, one_mul]; exact hvw x).1
  -- the total masses
  let a : ℕ → ℝ := fun i => ∫ x, v x ∂(ν i)
  have ha1 : ∀ i, 1 / 12 ≤ a i := fun i => by
    have hm : MeasurableSet {x : ℂ | |x.re| ≤ 1 ∧ |x.im| ≤ 1} := (measurableSet_le (f := fun x : ℂ => |x.re|) (by fun_prop) measurable_const).inter (measurableSet_le (f := fun x : ℂ => |x.im|) (by fun_prop) measurable_const)
    have h2 : ∀ x ∈ {x : ℂ | |x.re| ≤ 1 ∧ |x.im| ≤ 1}, 1 / 12 ≤ v x := fun x hx => by
      have b1 : x.re ^ 2 ≤ 1 := by rw [sq_le_one_iff_abs_le_one]; exact hx.1
      have b2 : x.im ^ 2 ≤ 1 := by rw [sq_le_one_iff_abs_le_one]; exact hx.2
      simp only [v, wQ]; rw [Complex.sq_norm, Complex.normSq_apply, inv_eq_one_div, div_div]
      refine one_div_le_one_div_of_le (mul_pos (by positivity) (by nlinarith [mul_self_nonneg x.re, mul_self_nonneg x.im])) ?_
      calc (1 + x.re ^ 2) * (1 + x.im ^ 2) * (1 + (x.re * x.re + x.im * x.im)) ≤ (1 + 1) * (1 + 1) * (1 + (1 + 1)) := by gcongr <;> nlinarith
        _ = 12 := by norm_num
    have hfin : ν i {x : ℂ | |x.re| ≤ 1 ∧ |x.im| ≤ 1} ≠ ⊤ := by
      have := (hvi i).measure_ge_lt_top (ε := 1 / 12) (by norm_num)
      exact ((measure_mono h2).trans_lt this).ne
    calc (1 : ℝ) / 12 ≤ 1 / 12 * (ν i).real {x : ℂ | |x.re| ≤ 1 ∧ |x.im| ≤ 1} := by
          have : (1 : ℝ) ≤ (ν i).real {x : ℂ | |x.re| ≤ 1 ∧ |x.im| ≤ 1} := by rw [Measure.real, ← ENNReal.toReal_one]; exact ENNReal.toReal_mono hfin (h1 i)
          linarith
      _ = ∫ _x in {x : ℂ | |x.re| ≤ 1 ∧ |x.im| ≤ 1}, (1 / 12 : ℝ) ∂(ν i) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ x in {x : ℂ | |x.re| ≤ 1 ∧ |x.im| ≤ 1}, v x ∂(ν i) := setIntegral_mono_on (integrableOn_const hfin) (hvi i).integrableOn hm h2
      _ ≤ a i := setIntegral_le_integral (hvi i) (ae_of_all _ fun x => (hv0 x).le)
  have ha0 : ∀ i, 0 < a i := fun i => by linarith [ha1 i]
  have ha2 : ∀ i, a i ≤ A := fun i => (integral_mono (hvi i) ((h i).int hA).1 hvw).trans ((h i).int hA).2
  -- probability measures
  let d : ℕ → ℂ → ℝ≥0∞ := fun i x => ENNReal.ofReal (v x / a i)
  have hdm : ∀ i, Measurable (d i) := fun i => (hvc.div_const _).measurable.ennreal_ofReal
  let π' : ℕ → Measure ℂ := fun i => (ν i).withDensity (d i)
  have hP : ∀ i, IsProbabilityMeasure (π' i) := fun i => ⟨by
    simp only [π', d]; rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal ((hvi i).div_const _) (ae_of_all _ fun x => (div_pos (hv0 x) (ha0 i)).le), integral_div, div_self (ha0 i).ne', ENNReal.ofReal_one]⟩
  have hπ : ∀ i (f : ℂ → ℝ), ∫ x, f x ∂(π' i) = (∫ x, v x * f x ∂(ν i)) / a i := fun i f => by
    simp only [π']; rw [integral_withDensity_eq_integral_toReal_smul (hdm i) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ← integral_div]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [d, smul_eq_mul]; rw [ENNReal.toReal_ofReal (div_pos (hv0 x) (ha0 i)).le]; ring
  have h2nd : ∀ i, Integrable (fun x : ℂ => ‖x‖ ^ 2) (π' i) ∧ ∫ x, ‖x‖ ^ 2 ∂(π' i) ≤ 12 * A := fun i => by
    have b1 : ∀ x : ℂ, ‖v x * ‖x‖ ^ 2‖ ≤ 1 * wQ x := fun x => by
      rw [Real.norm_of_nonneg (mul_nonneg (hv0 x).le (by positivity)), one_mul]; simp only [v]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith [(wQ_pos x).le, sq_nonneg ‖x‖]
    have b2 := (h i).bd hA (f := fun x : ℂ => v x * ‖x‖ ^ 2) (hvc.mul (by fun_prop)).aestronglyMeasurable zero_le_one b1
    constructor
    · simp only [π']
      rw [integrable_withDensity_iff_integrable_smul' (hdm i) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      refine (b2.1.div_const (a i)).congr (ae_of_all _ fun x => ?_)
      simp only [d, smul_eq_mul]; rw [ENNReal.toReal_ofReal (div_pos (hv0 x) (ha0 i)).le]; ring
    · rw [hπ, div_le_iff₀ (ha0 i)]
      have b3 := (le_abs_self _).trans b2.2
      nlinarith [ha1 i]
  obtain ⟨φ₁, hφ₁, π₀, hl⟩ := exists_limit hP h2nd
  -- the masses converge along a further subsequence
  obtain ⟨a₀, ha₀, φ₂, hφ₂, hl₂⟩ := (isCompact_Icc (a := (1 / 12 : ℝ)) (b := A)).tendsto_subseq (x := fun i => a (φ₁ i)) fun i => ⟨ha1 _, ha2 _⟩
  have ha₀0 : 0 < a₀ := by linarith [ha₀.1]
  let e : ℂ → ℝ≥0∞ := fun x => ENNReal.ofReal (a₀ / v x)
  have hec : Continuous fun x => a₀ / v x := continuous_const.div hvc fun x => (hv0 x).ne'
  have hem : Measurable e := hec.measurable.ennreal_ofReal
  refine ⟨fun i => φ₁ (φ₂ i), hφ₁.comp hφ₂, (π₀ : Measure ℂ).withDensity e, ?_, fun f hf hfs => ?_⟩
  · refine ⟨fun x => ⟨Metric.ball x 1, Metric.ball_mem_nhds _ one_pos, ?_⟩⟩
    obtain ⟨M, hM⟩ := (isCompact_closedBall x 1).exists_bound_of_continuousOn hec.continuousOn
    rw [withDensity_apply _ measurableSet_ball]
    calc ∫⁻ y in Metric.ball x 1, e y ∂(π₀ : Measure ℂ) ≤ ∫⁻ _y in Metric.ball x 1, ENNReal.ofReal M ∂(π₀ : Measure ℂ) := setLIntegral_mono' measurableSet_ball fun y hy =>
          ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hM y (Metric.ball_subset_closedBall hy)))
      _ < ⊤ := by rw [setLIntegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  · -- the integrals
    have hgc : Continuous fun x => f x / v x := hf.div hvc fun x => (hv0 x).ne'
    have hgs : HasCompactSupport fun x => f x / v x := by simp only [div_eq_mul_inv]; exact hfs.mul_right
    obtain ⟨M, hM⟩ := hgs.exists_bound_of_continuous hgc
    have h3 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 (hl.comp hφ₂.tendsto_atTop) (BoundedContinuousFunction.ofNormedAddCommGroup (fun x => f x / v x) hgc M hM)
    simp only [BoundedContinuousFunction.coe_ofNormedAddCommGroup] at h3
    have h4 := hl₂.mul h3
    have e1 : ∫ x, f x ∂((π₀ : Measure ℂ).withDensity e) = a₀ * ∫ x, f x / v x ∂(π₀ : Measure ℂ) := by
      rw [integral_withDensity_eq_integral_toReal_smul hem (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [e, smul_eq_mul]; rw [ENNReal.toReal_ofReal (div_pos ha₀0 (hv0 x)).le]; ring
    rw [e1]
    refine h4.congr fun i => ?_
    change a (φ₁ (φ₂ i)) * ∫ x, f x / v x ∂(π' (φ₁ (φ₂ i))) = _
    rw [hπ, mul_div_cancel₀ _ (ha0 _).ne']
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have := (hv0 x).ne'; simp only; field_simp

end Fences.LS

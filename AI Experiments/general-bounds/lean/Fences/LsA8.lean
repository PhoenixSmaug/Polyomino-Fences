import Fences.LsA7

/-! [Corollary 25.6] -/

namespace Fences.LS
open Filter Topology MeasureTheory ComplexConjugate
open Complex (I)

variable {δ N : ℝ} {m : ℝ → ℝ}

theorem H4_eq (p : ℂ) : H4 p = (p ^ 4).re := by
  have : p ^ 4 = (p * p) * (p * p) := by ring
  rw [this]; simp [H4, Complex.mul_re, Complex.mul_im]; ring
theorem H4_le (p : ℂ) : |H4 p| ≤ ‖p‖ ^ 4 := by
  rw [H4_eq, ← norm_pow]; exact Complex.abs_re_le_norm _
theorem H4_cont : Continuous H4 := by unfold H4; fun_prop

/-- a cutoff function: 1 for `|x| ≤ R`, 0 for `|x| ≥ R + 1` -/
noncomputable def cut (R : ℝ) (x : ℂ) : ℝ := max 0 (min 1 (R + 1 - ‖x‖))
theorem cut_cont (R : ℝ) : Continuous (cut R) := by unfold cut; fun_prop
theorem cut_mem (R : ℝ) (x : ℂ) : 0 ≤ cut R x ∧ cut R x ≤ 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
theorem cut_one {R : ℝ} {x : ℂ} (h : ‖x‖ ≤ R) : cut R x = 1 := by
  unfold cut; rw [min_eq_left (by linarith), max_eq_right zero_le_one]
theorem cut_zero {R : ℝ} {x : ℂ} (h : R + 1 ≤ ‖x‖) : cut R x = 0 := by
  unfold cut; exact max_eq_left ((min_le_right _ _).trans (by linarith))

/-- a bounded function with an isotropic law integrates to 0 if it is odd under the rotation by 45 degrees -/
theorem H4_radial {ν : Measure ℂ} (h : RadialM ν) (R : ℝ) : ∫ x, H4 x * cut R x ∂ν = 0 := by
  set c : ℂ := Complex.exp ((Real.pi / 4 : ℝ) * I) with hc
  have hn : ‖c‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have h4 : c ^ 4 = -1 := by
    rw [hc, ← Complex.exp_nat_mul, show ((4 : ℕ) : ℂ) * ((Real.pi / 4 : ℝ) * I) = Real.pi * I by push_cast; ring, Complex.exp_pi_mul_I]
  have h1 : ∫ x, H4 x * cut R x ∂ν = ∫ x, H4 (c * x) * cut R (c * x) ∂ν := by
    conv_lhs => rw [← h.1 c hn]
    exact integral_map (by fun_prop) ((H4_cont.mul (cut_cont R)).aestronglyMeasurable)
  have h2 : ∀ x, H4 (c * x) * cut R (c * x) = -(H4 x * cut R x) := fun x => by
    have : cut R (c * x) = cut R x := by unfold cut; rw [norm_mul, hn, one_mul]
    rw [this, H4_eq, mul_pow, h4, H4_eq]; simp
  simp only [h2, integral_neg] at h1
  linarith

/-- **[Corollary 25.6]** -/
theorem family_statement : FamilyStatement := by
  intro G χ ξ hG hD hχ hχ0 hξ hξl δ N m h0 h1 hN hm hs hE
  set μ : ℕ → Measure ℂ := fun j => lm (fun x => G j x / χ j) (ξ j) with hμ
  have hw : ∀ j x, 0 ≤ G j x / χ j := fun j x => div_nonneg (hG j x) (hχ0 j).le
  have hP : ∀ j, IsProbabilityMeasure (μ j) := fun j => lm_prob (hw j) _ (by have := (hχ j).div_const (χ j); rwa [div_self (hχ0 j).ne'] at this)
  have hnp : ∀ j x, ‖pt x / ξ j‖ = ‖pt x‖ / ξ j := fun j x => by rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hξ j).1.le]
  have h2s : ∀ j, HasSum (fun x => G j x / χ j * ‖pt x / ξ j‖ ^ 2) 1 := fun j => by
    have := (hξ j).2.div_const (χ j * ξ j ^ 2)
    rw [div_self (mul_pos (hχ0 j) (pow_pos (hξ j).1 2)).ne'] at this
    refine this.congr_fun fun x => ?_
    rw [hnp]; have := (hξ j).1; have := hχ0 j; field_simp
  have h2 : ∀ j, Integrable (fun x : ℂ => ‖x‖ ^ 2) (μ j) ∧ ∫ x, ‖x‖ ^ 2 ∂(μ j) = 1 := fun j => by
    have := lm_int (hw j) (ξ j) (f := fun x : ℂ => ‖x‖ ^ 2) (by simpa using (h2s j).summable)
    exact ⟨this.1, this.2.unique (h2s j)⟩
  have hsub : ∀ (φ : ℕ → ℕ) (ν : ProbabilityMeasure ℂ), StrictMono φ → Tendsto (fun i => mkP (μ (φ i)) (hP _)) atTop (𝓝 ν) → RadialM (ν : Measure ℂ) := by
    intro φ ν hφ hl
    have hFT := FT_lim hl
    refine rigidM h0 h1 hN hm hs ?_ (limit_ext h0 h1 hN hm (fun p _ => hFT p) fun b k hk R => ?_)
    · intro p
      have a1 := hFT (I * p); have a2 := hFT (conj p); have a3 := hFT p
      have a4 : ∀ i, FT (μ (φ i)) (I * p) = FT (μ (φ i)) p ∧ FT (μ (φ i)) (conj p) = FT (μ (φ i)) p := fun i => by
        have := lm_D4 (w := fun x => G (φ i) x / χ (φ i)) (fun x => ⟨by simp only [(hD (φ i) x).1], by simp only [(hD (φ i) x).2]⟩) (ξ (φ i))
        exact D4_FT this.1 this.2 p
      exact ⟨tendsto_nhds_unique (a1.congr fun i => (a4 i).1) a3, tendsto_nhds_unique (a2.congr fun i => (a4 i).2) a3⟩
    · obtain ⟨d1, d2, d3, d4, d5, d6⟩ := image_rec h0 h1 R
      obtain ⟨j₀, hj⟩ := hE b k _ hk d1 d2 d3 d4 d5 d6
      filter_upwards [hφ.tendsto_atTop.eventually_ge_atTop j₀] with i hi
      obtain ⟨S, s1, s2, s3⟩ := hj _ hi
      refine ⟨fun u => S (Complex.cot u ^ 2), s1.comp (((cot_diff h1).pow 2).mono (rec_sub h0 R)) fun u hu => ⟨u, hu, rfl⟩, fun x hx => ?_,
        fun u hu => s3 u (rec_sub h0 R hu) ⟨u, hu, rfl⟩⟩
      have hp := cot_pos h1 (rec_sub h0 R hx)
      have := s2 (Real.cot x ^ 2) (by positivity) ⟨x, hx, by push_cast; rfl⟩
      rw [Real.sqrt_sq hp.le] at this
      refine Eq.trans ?_ this
      push_cast; rfl
  refine ⟨tight_of_second (B := 1) (by rintro _ ⟨j, rfl⟩; exact ⟨(h2 j).1, (h2 j).2.le⟩), fun φ ν hφ hν hf => ?_, fun ε B hε hB => ?_⟩
  · exact hsub φ (mkP ν hν) hφ (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 hf)
  -- fourth moments
  have hcut : ∀ R : ℝ, Tendsto (fun j => ∫ x, H4 x * cut R x ∂(μ j)) atTop (𝓝 0) := by
    intro R
    refine tendsto_of_subseq_tendsto fun ns hns => ?_
    obtain ⟨φ₁, hφ₁, hφ₁'⟩ := strictMono_subseq_of_tendsto_atTop hns
    obtain ⟨φ, hφ, ν, hl⟩ := exists_limit (μ := fun i => μ (ns (φ₁ i))) (fun i => hP _) (B := 1) fun i => ⟨(h2 _).1, (h2 _).2.le⟩
    have hr := hsub (fun i => ns (φ₁ (φ i))) ν (hφ₁'.comp hφ) hl
    refine ⟨fun i => φ₁ (φ i), ?_⟩
    have hbc : ∀ x : ℂ, ‖H4 x * cut R x‖ ≤ (|R| + 1) ^ 4 := fun x => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (cut_mem R x).1]
      rcases le_or_gt (R + 1) ‖x‖ with h | h
      · rw [cut_zero h, mul_zero]; positivity
      · calc _ ≤ ‖x‖ ^ 4 * 1 := mul_le_mul (H4_le x) (cut_mem R x).2 (cut_mem R x).1 (by positivity)
          _ ≤ _ := by rw [mul_one]; exact pow_le_pow_left₀ (norm_nonneg _) (by linarith [le_abs_self R]) 4
    have := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hl (BoundedContinuousFunction.ofNormedAddCommGroup (fun x => H4 x * cut R x) (H4_cont.mul (cut_cont R)) _ hbc)
    simp only [BoundedContinuousFunction.coe_ofNormedAddCommGroup, H4_radial hr] at this
    exact this
  -- integrability
  have h4s : ∀ j, Summable fun x => G j x / χ j * ‖pt x / ξ j‖ ^ (4 + ε) := fun j => by
    obtain ⟨s, -, hs⟩ := hB j; exact hs.summable.congr fun x => mul_comm _ _
  have hB' : ∀ j, ∑' x, G j x / χ j * ‖pt x / ξ j‖ ^ (4 + ε) ≤ B := fun j => by
    obtain ⟨s, h3, hs⟩ := hB j
    have : HasSum (fun x => G j x / χ j * ‖pt x / ξ j‖ ^ (4 + ε)) s := hs.congr_fun fun x => mul_comm _ _
    rw [this.tsum_eq]; exact h3
  have hpow : ∀ t : ℝ, 0 ≤ t → t ^ 4 ≤ 1 + t ^ (4 + ε) := fun t ht => by
    rcases le_total t 1 with h | h
    · have := pow_le_one₀ (n := 4) ht h; have := Real.rpow_nonneg ht (4 + ε); linarith
    · have : t ^ (4 : ℝ) ≤ t ^ (4 + ε) := Real.rpow_le_rpow_of_exponent_le h (by linarith)
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
      push_cast at this; linarith
  have h1s : ∀ j, Summable fun x => G j x / χ j := fun j => (hχ j).summable.div_const _
  have h44 : ∀ j, Summable fun x => G j x / χ j * ‖pt x / ξ j‖ ^ 4 := fun j =>
    Summable.of_nonneg_of_le (fun x => mul_nonneg (hw j x) (by positivity)) (fun x => by
      calc _ ≤ G j x / χ j * (1 + ‖pt x / ξ j‖ ^ (4 + ε)) := mul_le_mul_of_nonneg_left (hpow _ (norm_nonneg _)) (hw j x)
        _ = G j x / χ j + G j x / χ j * ‖pt x / ξ j‖ ^ (4 + ε) := by ring) ((h1s j).add (h4s j))
  have iH := fun j => lm_int (hw j) (ξ j) (f := H4) (Summable.of_nonneg_of_le (fun x => mul_nonneg (hw j x) (norm_nonneg _)) (fun x => mul_le_mul_of_nonneg_left (H4_le _) (hw j x)) (h44 j))
  have i4 := fun j => lm_int (hw j) (ξ j) (f := fun x : ℂ => ‖x‖ ^ 4) (by simpa using h44 j)
  have ie := fun j => lm_int (hw j) (ξ j) (f := fun x : ℂ => ‖x‖ ^ (4 + ε)) (by
    refine (h4s j).congr fun x => ?_
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)])
  have ieB : ∀ j, ∫ x, ‖x‖ ^ (4 + ε) ∂(μ j) ≤ B := fun j => by rw [← (ie j).2.tsum_eq]; exact hB' j
  -- the ratio
  have hge : ∀ j, 1 ≤ ∫ x, ‖x‖ ^ 4 ∂(μ j) := fun j => by
    have := hP j
    have h3 : ∫ x, (2 * ‖x‖ ^ 2 - 1) ∂(μ j) ≤ ∫ x, ‖x‖ ^ 4 ∂(μ j) :=
      integral_mono (((h2 j).1.const_mul 2).sub (integrable_const _)) (i4 j).1 fun x => by nlinarith [sq_nonneg (‖x‖ ^ 2 - 1)]
    rw [integral_sub ((h2 j).1.const_mul 2) (integrable_const _), integral_const_mul, (h2 j).2] at h3
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h3
    linarith
  have hratio : ∀ j, (∑' x, G j x * H4 (pt x)) / ∑' x, G j x * ‖pt x‖ ^ 4 = (∫ x, H4 x ∂(μ j)) / ∫ x, ‖x‖ ^ 4 ∂(μ j) := fun j => by
    have a := hχ0 j; have b := (hξ j).1
    have e1 : ∑' x, G j x * H4 (pt x) = χ j * ξ j ^ 4 * ∫ x, H4 x ∂(μ j) := by
      rw [← (iH j).2.tsum_eq, ← tsum_mul_left]
      refine tsum_congr fun x => ?_
      have : H4 (pt x / ξ j) = H4 (pt x) / ξ j ^ 4 := by
        rw [H4_eq, H4_eq, div_pow, ← Complex.ofReal_pow, Complex.div_ofReal_re]
      rw [this, smul_eq_mul]; field_simp
    have e2 : ∑' x, G j x * ‖pt x‖ ^ 4 = χ j * ξ j ^ 4 * ∫ x, ‖x‖ ^ 4 ∂(μ j) := by
      rw [← (i4 j).2.tsum_eq, ← tsum_mul_left]
      refine tsum_congr fun x => ?_
      rw [hnp, smul_eq_mul]; field_simp
    rw [e1, e2, mul_div_mul_left _ _ (by positivity)]
  simp only [hratio]
  -- the numerator tends to 0
  have hnum : Tendsto (fun j => ∫ x, H4 x ∂(μ j)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop']
    intro η hη
    have hB0 : 0 ≤ B := (tsum_nonneg fun x => mul_nonneg (hw 0 x) (Real.rpow_nonneg (norm_nonneg _) _)).trans (hB' 0)
    obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 < R ∧ B * R ^ (-ε) < η / 2 := by
      have := (tendsto_rpow_neg_atTop hε).const_mul B
      rw [mul_zero] at this
      exact ((eventually_gt_atTop 0).and (this.eventually_lt_const (by linarith))).exists
    obtain ⟨n, hn⟩ := Metric.tendsto_atTop'.1 (hcut R) (η / 2) (by linarith)
    refine ⟨n, fun j hj => ?_⟩
    have h5 := hn j hj
    rw [Real.dist_eq, sub_zero] at h5 ⊢
    have := hP j
    have hci : Integrable (fun x => H4 x * cut R x) (μ j) := (i4 j).1.mono' ((H4_cont.mul (cut_cont R)).aestronglyMeasurable) (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (cut_mem R x).1]
      calc _ ≤ ‖x‖ ^ 4 * 1 := mul_le_mul (H4_le x) (cut_mem R x).2 (cut_mem R x).1 (by positivity)
        _ = _ := mul_one _)
    have hd : |∫ x, (H4 x - H4 x * cut R x) ∂(μ j)| ≤ B * R ^ (-ε) := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le ((ie j).1.mul_const (R ^ (-ε))) (Eventually.of_forall fun x => ?_)).trans ?_
      · rw [Real.norm_eq_abs, show H4 x - H4 x * cut R x = H4 x * (1 - cut R x) by ring, abs_mul, abs_of_nonneg (show 0 ≤ 1 - cut R x by linarith [(cut_mem R x).2])]
        rcases le_or_gt ‖x‖ R with h | h
        · rw [cut_one h, sub_self, mul_zero]; positivity
        · have hx0 : 0 < ‖x‖ := hR0.trans h
          have h6 : 1 ≤ ‖x‖ ^ ε * R ^ (-ε) := by
            rw [Real.rpow_neg hR0.le, ← div_eq_mul_inv, one_le_div (by positivity)]
            exact Real.rpow_le_rpow hR0.le h.le hε.le
          calc _ ≤ ‖x‖ ^ 4 * 1 := mul_le_mul (H4_le x) (by linarith [(cut_mem R x).1]) (by linarith [(cut_mem R x).2]) (by positivity)
            _ ≤ ‖x‖ ^ 4 * (‖x‖ ^ ε * R ^ (-ε)) := by gcongr
            _ = _ := by
              rw [Real.rpow_add hx0, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      · rw [integral_mul_const]; exact mul_le_mul_of_nonneg_right (ieB j) (by positivity)
    have he : ∫ x, H4 x ∂(μ j) = ∫ x, (H4 x - H4 x * cut R x) ∂(μ j) + ∫ x, H4 x * cut R x ∂(μ j) := by
      rw [integral_sub (iH j).1 hci]; ring
    rw [he]
    refine (abs_add_le _ _).trans_lt ?_
    linarith
  refine squeeze_zero_norm (fun j => ?_) (tendsto_zero_iff_norm_tendsto_zero.1 hnum)
  rw [norm_div, Real.norm_of_nonneg (zero_le_one.trans (hge j))]
  exact div_le_self (norm_nonneg _) (hge j)

end Fences.LS
#print axioms Fences.LS.family_statement
#print axioms Fences.LS.finite_statement

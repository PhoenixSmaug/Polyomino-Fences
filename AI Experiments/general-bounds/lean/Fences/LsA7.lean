import Fences.LsA6

/-! [Theorem 26.2] and [Corollary 25.6] -/

namespace Fences.LS
open Filter Topology MeasureTheory ComplexConjugate
open Complex (I)

variable {δ N : ℝ} {m : ℝ → ℝ}

/-- a probability measure as an element of the space of probability measures -/
def mkP (μ : Measure ℂ) (h : IsProbabilityMeasure μ) : ProbabilityMeasure ℂ := ⟨μ, h⟩

/-- a subsequence of probability measures with bounded second moments converges -/
theorem exists_limit {μ : ℕ → Measure ℂ} (hP : ∀ i, IsProbabilityMeasure (μ i)) {B : ℝ} (h : ∀ i, Integrable (fun x : ℂ => ‖x‖ ^ 2) (μ i) ∧ ∫ x, ‖x‖ ^ 2 ∂(μ i) ≤ B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ν : ProbabilityMeasure ℂ, Tendsto (fun i => mkP (μ (φ i)) (hP _)) atTop (𝓝 ν) := by
  let P : ℕ → ProbabilityMeasure ℂ := fun i => mkP (μ i) (hP i)
  have hc : IsCompact (closure (Set.range P)) := isCompact_closure_of_isTightMeasureSet (tight_of_second (B := B) (by
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; exact h i))
  obtain ⟨ν, -, φ, hφ, hl⟩ := hc.tendsto_subseq (x := P) fun i => subset_closure ⟨i, rfl⟩
  exact ⟨φ, hφ, ν, hl⟩

theorem FT_lim {μ : ℕ → ProbabilityMeasure ℂ} {ν : ProbabilityMeasure ℂ} (h : Tendsto μ atTop (𝓝 ν)) (p : ℂ) :
    Tendsto (fun i => FT (μ i : Measure ℂ) p) atTop (𝓝 (FT (ν : Measure ℂ) p)) := by
  have := ProbabilityMeasure.tendsto_iff_tendsto_charFun.1 h (-p)
  simpa only [FT_eq] using this

theorem ip_le (u v : ℂ) : |ip u v| ≤ ‖u‖ * ‖v‖ := by
  have : ip u v = inner ℝ u v := by rw [Complex.inner]; simp [ip]; ring
  rw [this]; exact abs_real_inner_le_norm u v

/-- the Fourier transform is Lipschitz if the second moment is bounded -/
theorem FT_lip {μ : Measure ℂ} [IsProbabilityMeasure μ] (h1 : Integrable (fun x : ℂ => ‖x‖ ^ 2) μ) (h2 : ∫ x, ‖x‖ ^ 2 ∂μ ≤ 1) (p q : ℂ) : ‖FT μ p - FT μ q‖ ≤ ‖p - q‖ := by
  have hi : ∀ p, Integrable (fun x : ℂ => Complex.exp (-(I * ip p x))) μ := fun p =>
    (integrable_const (1 : ℝ)).mono' (Continuous.aestronglyMeasurable (by unfold ip; fun_prop)) (Eventually.of_forall fun x => by
      rw [show (-(I * ip p x) : ℂ) = ((-ip p x : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I])
  unfold FT
  rw [← integral_sub (hi p) (hi q)]
  have hb : ∀ x : ℂ, ‖Complex.exp (-(I * ip p x)) - Complex.exp (-(I * ip q x))‖ ≤ ‖p - q‖ * ((1 + ‖x‖ ^ 2) / 2) := by
    intro x
    have e : Complex.exp (-(I * ip p x)) - Complex.exp (-(I * ip q x)) = Complex.exp ((-ip q x : ℝ) * I) * (Complex.exp (I * (-(ip (p - q) x) : ℝ)) - 1) := by
      rw [mul_sub, ← Complex.exp_add, mul_one]
      congr 1 <;> congr 1 <;> simp [ip] <;> ring
    rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
    rw [norm_neg, Real.norm_eq_abs]
    refine (ip_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    nlinarith [sq_nonneg (‖x‖ - 1)]
  have hint : Integrable (fun x : ℂ => ‖p - q‖ * ((1 + ‖x‖ ^ 2) / 2)) μ := (((integrable_const _).add h1).div_const _).const_mul _
  refine (norm_integral_le_of_norm_le hint (Eventually.of_forall hb)).trans ?_
  rw [integral_const_mul, integral_div, integral_add (integrable_const _) h1]
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
  nlinarith [norm_nonneg (p - q)]

/-- **[Theorem 26.2]** -/
theorem finite_statement : FiniteStatement := by
  intro δ N m h0 h1 hN hm hs r₁ r₂ ε hr1 hr2 hε
  by_contra hcon
  push Not at hcon
  have H := fun i : ℕ => hcon ((i : ℝ) + 1) (by positivity)
  choose μ hP hI hJ hS hS2 hE p p' hp1 hpp hp2 hlt using H
  obtain ⟨φ, hφ, ν, hl⟩ := exists_limit hP fun i => ⟨hS i, hS2 i⟩
  -- convergent points
  have hcomp : IsCompact (Metric.closedBall (0 : ℂ) r₂ ×ˢ Metric.closedBall (0 : ℂ) r₂) := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨⟨q, q'⟩, -, ψ, hψ, hq⟩ := hcomp.tendsto_subseq (x := fun i => (p (φ i), p' (φ i))) fun i =>
    ⟨by simpa using hp2 (φ i), by simpa [← hpp (φ i)] using hp2 (φ i)⟩
  have hq1 : Tendsto (fun i => p (φ (ψ i))) atTop (𝓝 q) := (continuous_fst.tendsto _).comp hq
  have hq2 : Tendsto (fun i => p' (φ (ψ i))) atTop (𝓝 q') := (continuous_snd.tendsto _).comp hq
  have hFT := FT_lim hl
  have hrad : RadialM (ν : Measure ℂ) := by
    refine rigidM h0 h1 hN hm hs ?_ (limit_ext h0 h1 hN hm (fun p _ => hFT p) fun b k hk R => ?_)
    · intro p
      have a1 := hFT (I * p); have a2 := hFT (conj p); have a3 := hFT p
      have a4 : ∀ i, FT (μ (φ i)) (I * p) = FT (μ (φ i)) p ∧ FT (μ (φ i)) (conj p) = FT (μ (φ i)) p := fun i => D4_FT (hI _) (hJ _) p
      exact ⟨tendsto_nhds_unique (a1.congr fun i => (a4 i).1) a3, tendsto_nhds_unique (a2.congr fun i => (a4 i).2) a3⟩
    · obtain ⟨i₀, hi₀⟩ := exists_nat_ge (max (R + 1 : ℝ) (max k k⁻¹))
      filter_upwards [eventually_ge_atTop i₀] with i hi
      have h3 : (max (R + 1 : ℝ) (max k k⁻¹)) ≤ (φ i : ℝ) + 1 := by
        have : (i₀ : ℝ) ≤ φ i := by exact_mod_cast hi.trans (hφ.id_le i)
        linarith
      have h4 : (R + 1 : ℝ) ≤ (φ i : ℝ) + 1 := (le_max_left _ _).trans h3
      have h5 : k ≤ (φ i : ℝ) + 1 := ((le_max_left _ _).trans (le_max_right _ _)).trans h3
      have h6 : k⁻¹ ≤ (φ i : ℝ) + 1 := ((le_max_right _ _).trans (le_max_right _ _)).trans h3
      obtain ⟨S, s1, s2, s3⟩ := hE (φ i) b k (inv_le_of_inv_le₀ hk h6) h5
      have hsub : ∀ u ∈ Rec δ R, u ∈ Sig δ ∧ |u.im| < (φ i : ℝ) + 1 := fun u hu => ⟨rec_sub h0 R hu, hu.2.trans_le h4⟩
      exact ⟨S, s1.mono hsub, fun x hx => s2 x (hsub _ hx).1, fun u hu => s3 u (hsub _ hu).1 (hsub _ hu).2⟩
  have hlim : ∀ (s : ℕ → ℂ) (q : ℂ), Tendsto (fun i => s (φ (ψ i))) atTop (𝓝 q) → Tendsto (fun i => FT (μ (φ (ψ i))) (s (φ (ψ i)))) atTop (𝓝 (FT (ν : Measure ℂ) q)) := by
    intro s q hsq
    have b1 := (hFT q).comp hψ.tendsto_atTop
    have b2 : Tendsto (fun i => FT (μ (φ (ψ i))) (s (φ (ψ i))) - FT (μ (φ (ψ i))) q) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun i => ?_) (tendsto_iff_norm_sub_tendsto_zero.1 hsq)
      have := hP (φ (ψ i))
      exact FT_lip (hS _) (hS2 _) _ _
    have := b2.add b1
    rw [zero_add] at this
    exact this.congr fun i => sub_add_cancel _ _
  have hd := ((hlim p q hq1).sub (hlim p' q' hq2)).norm
  have hge : ε ≤ ‖FT (ν : Measure ℂ) q - FT (ν : Measure ℂ) q'‖ := ge_of_tendsto' hd fun i => (hlt _).le
  have hnq : ‖q‖ = ‖q'‖ := tendsto_nhds_unique hq1.norm ((hq2.norm).congr fun i => (hpp _).symm)
  have hq0 : q ≠ 0 := by
    have : r₁ ≤ ‖q‖ := ge_of_tendsto' hq1.norm fun i => hp1 _
    exact norm_pos_iff.1 (hr1.trans_le this)
  rw [radial_of hrad q q' hq0 hnq, sub_self, norm_zero] at hge
  linarith

/-! ### rescaled lattice measures -/

theorem lm_int {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {w : Cell → ℝ} (hw : ∀ x, 0 ≤ w x) (s : ℝ) {f : ℂ → E}
    (h : Summable fun x => w x * ‖f (pt x / s)‖) : Integrable f (lm w s) ∧ HasSum (fun x => w x • f (pt x / s)) (∫ x, f x ∂lm w s) := by
  have h1 : Integrable f (lm w s) := by
    unfold lm; refine integrable_sum_dirac (fun x => ENNReal.ofReal_ne_top) ?_
    simpa only [ENNReal.toReal_ofReal (hw _)] using h
  refine ⟨h1, ?_⟩
  have := hasSum_integral_measure h1
  simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw _)] at this
  exact this

theorem lm_prob {w : Cell → ℝ} (hw : ∀ x, 0 ≤ w x) (s : ℝ) (h : HasSum w 1) : IsProbabilityMeasure (lm w s) := by
  refine ⟨?_⟩
  unfold lm
  rw [Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg hw h.summable, h.tsum_eq, ENNReal.ofReal_one]

/-- the eight symmetries act on the cells -/
def rotE : Cell ≃ Cell := ⟨fun x => (-x.2, x.1), fun x => (x.2, -x.1), fun x => by simp, fun x => by simp⟩
def refE : Cell ≃ Cell := ⟨fun x => (x.1, -x.2), fun x => (x.1, -x.2), fun x => by simp, fun x => by simp⟩

theorem lm_D4 {w : Cell → ℝ} (h : D4l w) (s : ℝ) : (lm w s).map (I * ·) = lm w s ∧ (lm w s).map conj = lm w s := by
  constructor
  · unfold lm
    rw [Measure.map_sum (by fun_prop)]
    conv_rhs => rw [← Measure.sum_comp_equiv rotE]
    congr 1; funext x
    rw [Function.comp, Measure.map_smul _ (by fun_prop), Measure.map_dirac' (by fun_prop)]
    have e : I * (pt x / s) = pt (rotE x) / s := by
      rw [mul_div_assoc']; congr 1; apply Complex.ext <;> simp [pt, rotE]
    rw [e, show w (rotE x) = w x from (h x).1]
  · unfold lm
    rw [Measure.map_sum (Complex.continuous_conj.measurable.aemeasurable)]
    conv_rhs => rw [← Measure.sum_comp_equiv refE]
    congr 1; funext x
    rw [Function.comp, Measure.map_smul _ (Complex.continuous_conj.measurable.aemeasurable), Measure.map_dirac' (Complex.continuous_conj.measurable)]
    have e : conj (pt x / s) = pt (refE x) / s := by
      rw [map_div₀, Complex.conj_ofReal]; congr 1; apply Complex.ext <;> simp [pt, refE]
    rw [e, show w (refE x) = w x from (h x).2]

/-! ### images of the rectangles under `cot²` -/

/-- a point with real positive `cot²` is real -/
theorem real_of_cot (h1 : δ < Real.pi / 8) {u : ℂ} (hu : u ∈ Sig δ) {x : ℝ} (hx : 0 < x) (h : Complex.cot u ^ 2 = x) : u = u.re ∧ x = Real.cot u.re ^ 2 := by
  have hs := sin_ne h1 hu
  have hre := sig_re h1 hu
  have hpi := Real.pi_pos
  have h2 := cot_add_one hs
  rw [h] at h2
  have h3 : Complex.sin u ^ 2 = ((1 / (x + 1) : ℝ) : ℂ) := by
    have : (x : ℂ) + 1 ≠ 0 := by exact_mod_cast (by positivity : x + 1 ≠ 0)
    push_cast; rw [eq_div_iff this, h2]; field_simp
  have hsu : Complex.sin u = ⟨Real.sin u.re * Real.cosh u.im, Real.cos u.re * Real.sinh u.im⟩ := by
    rw [Complex.sin_eq]
    apply Complex.ext <;> simp [Complex.sin_ofReal_re, Complex.cos_ofReal_re, Complex.sinh_ofReal_re, Complex.cosh_ofReal_re, Complex.sin_ofReal_im, Complex.cos_ofReal_im,
      Complex.sinh_ofReal_im, Complex.cosh_ofReal_im]
  have h4 := congrArg Complex.im h3
  rw [Complex.ofReal_im, hsu, pow_two, Complex.mul_im] at h4
  simp only at h4
  have p1 := Real.sin_pos_of_pos_of_lt_pi hre.1 (by linarith)
  have p2 : 0 < Real.cos u.re := Real.cos_pos_of_mem_Ioo ⟨by linarith, hre.2⟩
  have p3 := Real.cosh_pos u.im
  have h5 : Real.sinh u.im = 0 := by
    have : (2 * (Real.sin u.re * Real.cosh u.im * Real.cos u.re)) * Real.sinh u.im = 0 := by linarith
    rcases mul_eq_zero.1 this with h6 | h6
    · exact absurd h6 (by positivity)
    · exact h6
  have h6 : u.im = 0 := Real.sinh_eq_zero.1 h5
  have h7 : u = u.re := by apply Complex.ext <;> simp [h6]
  refine ⟨h7, ?_⟩
  rw [h7, ← Complex.ofReal_cot] at h
  exact_mod_cast h.symm

theorem image_rec (h0 : 0 < δ) (h1 : δ < Real.pi / 8) (R : ℕ) : let D := (fun u => Complex.cot u ^ 2) '' Rec δ R
    IsOpen D ∧ IsPreconnected D ∧ IsCompact (closure D) ∧ closure D ⊆ Om δ ∧ {x : ℝ | 0 < x ∧ (x : ℂ) ∈ D}.Nonempty ∧ {x : ℝ | 0 < x ∧ (x : ℂ) ∈ D}.OrdConnected := by
  intro D
  have hd : DifferentiableOn ℂ (fun u => Complex.cot u ^ 2) (Sig δ) := (cot_diff h1).pow 2
  have hcl : closure (Rec δ R) ⊆ Sig δ := by
    have : closure (Rec δ R) ⊆ {u : ℂ | |u.re - Real.pi / 4| ≤ Real.pi / 8 + δ - δ / (R + 1)} :=
      closure_minimal (fun u hu => hu.1.le) (isClosed_le (by fun_prop) continuous_const)
    intro u hu
    have h3 : |u.re - Real.pi / 4| ≤ Real.pi / 8 + δ - δ / (R + 1) := this hu
    have : 0 < δ / (R + 1 : ℝ) := by positivity
    rw [mem_sig]; linarith
  have hK : IsCompact (closure (Rec δ R)) := by
    refine Bornology.IsBounded.isCompact_closure ((Metric.isBounded_closedBall (x := (0 : ℂ)) (r := Real.pi + 1 + (R + 1))).subset fun u hu => ?_)
    rw [mem_closedBall_zero_iff]
    refine (Complex.norm_le_abs_re_add_abs_im u).trans (add_le_add ?_ hu.2.le)
    have h3 := abs_lt.1 hu.1
    have : 0 < δ / (R + 1 : ℝ) := by positivity
    rw [abs_le]; constructor <;> linarith [Real.pi_pos, Real.pi_gt_three]
  have hK2 : IsCompact ((fun u => Complex.cot u ^ 2) '' closure (Rec δ R)) := hK.image_of_continuousOn (hd.continuousOn.mono hcl)
  have hsub : closure D ⊆ (fun u => Complex.cot u ^ 2) '' closure (Rec δ R) := closure_minimal (Set.image_mono subset_closure) hK2.isClosed
  -- the real points
  have hreal : {x : ℝ | 0 < x ∧ (x : ℂ) ∈ D} = (fun y : ℝ => Real.cot y ^ 2) '' {y : ℝ | (y : ℂ) ∈ Rec δ R} := by
    ext x; constructor
    · rintro ⟨hx, u, hu, hux⟩
      obtain ⟨a1, a2⟩ := real_of_cot h1 (rec_sub h0 R hu) hx hux
      exact ⟨u.re, by show (u.re : ℂ) ∈ Rec δ R; rw [← a1]; exact hu, a2.symm⟩
    · rintro ⟨y, hy, rfl⟩
      have := cot_pos h1 (rec_sub h0 R hy)
      exact ⟨by positivity, y, hy, by simp only; push_cast; rfl⟩
  have hint : {y : ℝ | (y : ℂ) ∈ Rec δ R} = Metric.ball (Real.pi / 4) (Real.pi / 8 + δ - δ / (R + 1)) := by
    ext y
    have h2 : (0 : ℝ) < (R : ℝ) + 1 := by positivity
    show (_ ∧ _) ↔ _
    rw [Metric.mem_ball, Real.dist_eq, Complex.ofReal_re, Complex.ofReal_im, abs_zero]; tauto
  have hcot : ContinuousOn (fun y : ℝ => Real.cot y ^ 2) {y : ℝ | (y : ℂ) ∈ Rec δ R} := by
    have : ContinuousOn (fun y : ℝ => Real.cos y / Real.sin y) {y : ℝ | (y : ℂ) ∈ Rec δ R} := by
      refine Real.continuous_cos.continuousOn.div Real.continuous_sin.continuousOn fun y hy => ?_
      have := sig_re h1 (rec_sub h0 R hy)
      rw [Complex.ofReal_re] at this
      exact (Real.sin_pos_of_pos_of_lt_pi this.1 (by linarith [Real.pi_pos])).ne'
    refine (this.pow 2).congr fun y _ => ?_
    simp only [Real.cot_eq_cos_div_sin, Pi.pow_apply]
  refine ⟨?_, (rec_conv δ R).isPreconnected.image _ (hd.continuousOn.mono (rec_sub h0 R)), hK2.of_isClosed_subset isClosed_closure hsub, hsub.trans (Set.image_mono hcl), ?_, ?_⟩
  · rcases (hd.analyticOnNhd (sig_open δ)).is_constant_or_isOpen (sig_conv δ).isPreconnected with ⟨w, hw⟩ | h2
    · exfalso
      have a1 := hw _ (pi4_mem h0)
      have a2 := hw _ (mem_sig_real h0 (x := 3 * Real.pi / 8) ⟨by linarith [Real.pi_pos], le_rfl⟩)
      have b1 := (real_of_cot h1 (pi4_mem h0) (x := 1) one_pos (by
        rw [← Complex.ofReal_cot, Real.cot_eq_cos_div_sin, Real.cos_pi_div_four, Real.sin_pi_div_four, div_self (by positivity)]; simp)).2
      beta_reduce at a1 a2
      rw [← a2, ← Complex.ofReal_cot, ← Complex.ofReal_cot] at a1
      have a3 : Real.cot (Real.pi / 4) ^ 2 = Real.cot (3 * Real.pi / 8) ^ 2 := by exact_mod_cast a1
      rw [Complex.ofReal_re] at b1
      rw [← b1] at a3
      have hs := Real.sin_pos_of_pos_of_lt_pi (x := 3 * Real.pi / 8) (by positivity) (by linarith [Real.pi_pos])
      rw [Real.cot_eq_cos_div_sin, div_pow, eq_div_iff (by positivity), one_mul] at a3
      have a4 : Real.cos (2 * (3 * Real.pi / 8)) = 0 := by rw [Real.cos_two_mul']; linarith
      have a5 : Real.cos (2 * (3 * Real.pi / 8)) = -(Real.sqrt 2 / 2) := by
        rw [show 2 * (3 * Real.pi / 8) = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub, Real.cos_pi_div_four]
      rw [a5] at a4
      have : 0 < Real.sqrt 2 := by positivity
      linarith
    · exact h2 _ (rec_sub h0 R) (rec_open δ R)
  · rw [hreal]; exact ⟨_, Real.pi / 4, rec_pi4 h0 R, rfl⟩
  · rw [hreal]
    refine (IsPreconnected.image ?_ _ hcot).ordConnected
    rw [hint]; exact (convex_ball _ _).isPreconnected

end Fences.LS

import Fences.LsA5

/-! Limits of functions with extensions on growing domains; compactness of measures with bounded second moment. Tools for [Corollary 25.6, Theorem 26.2, Theorem 26.3, Theorem 25.1]. -/

namespace Fences.LS
open Filter Topology MeasureTheory ComplexConjugate
open Complex (I)

variable {δ N : ℝ} {m : ℝ → ℝ}

/-- (H2) with fixed `k` is a local bound -/
theorem bound_loc (_h0 : 0 < δ) (h1 : δ < Real.pi / 8) (hN : 0 ≤ N) (hm : LocBdd m) {k : ℝ} (hk : 0 < k) {u : ℂ} (hu : u ∈ Sig δ) :
    ∃ r > 0, ∃ M : ℝ, ∀ v ∈ Metric.ball u r, v ∈ Sig δ → ∀ S, Bound2 N m k v S → ‖S‖ ≤ M := by
  obtain ⟨B, hB⟩ := hm.2 (|u.im| + 1)
  have hs : 0 < ‖Complex.sin u‖ := norm_pos_iff.2 (sin_ne h1 hu)
  have hc : Continuous fun v => ‖Complex.sin v‖ := by fun_prop
  have e1 : ∀ᶠ v in 𝓝 u, ‖Complex.sin u‖ / 2 < ‖Complex.sin v‖ := (tendsto_order.1 hc.continuousAt.tendsto).1 _ (by linarith)
  have e2 : ∀ᶠ v in 𝓝 u, ‖Complex.sin v‖ < 2 * ‖Complex.sin u‖ := (tendsto_order.1 hc.continuousAt.tendsto).2 _ (by linarith)
  have e3 : ∀ᶠ v in 𝓝 u, |v.im| < |u.im| + 1 := (tendsto_order.1 (by fun_prop : Continuous fun v : ℂ => |v.im|).continuousAt.tendsto).2 _ (by linarith)
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 (e1.and (e2.and e3))
  refine ⟨r, hr, ((k / (‖Complex.sin u‖ / 2)) ^ N + (k / (2 * ‖Complex.sin u‖)) ^ (-N)) * B, fun v hv hvs S hS => ?_⟩
  obtain ⟨a1, a2, a3⟩ := hb v hv
  refine hS.trans ?_
  have hsv : 0 < ‖Complex.sin v‖ := by linarith
  have hm0 : 0 ≤ m |v.im| := zero_le_one.trans (hm.1 _ (abs_nonneg _))
  have b1 : (k / ‖Complex.sin v‖) ^ N ≤ (k / (‖Complex.sin u‖ / 2)) ^ N := Real.rpow_le_rpow (by positivity) (by gcongr) hN
  have b2 : (k / ‖Complex.sin v‖) ^ (-N) ≤ (k / (2 * ‖Complex.sin u‖)) ^ (-N) := Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) (by linarith)
  exact mul_le_mul (add_le_add b1 b2) (hB _ (abs_nonneg _) a3.le) hm0 (by positivity)

/-- an exhaustion of the strip by rectangles -/
def Rec (δ : ℝ) (R : ℕ) : Set ℂ := {u | |u.re - Real.pi / 4| < Real.pi / 8 + δ - δ / (R + 1) ∧ |u.im| < R + 1}

theorem rec_open (δ : ℝ) (R : ℕ) : IsOpen (Rec δ R) := (isOpen_lt (by fun_prop : Continuous fun u : ℂ => |u.re - Real.pi / 4|) continuous_const).inter (isOpen_lt (by fun_prop : Continuous fun u : ℂ => |u.im|) continuous_const)
theorem rec_conv (δ : ℝ) (R : ℕ) : Convex ℝ (Rec δ R) := by
  have : Rec δ R = Complex.reLm ⁻¹' (Metric.ball (Real.pi / 4) (Real.pi / 8 + δ - δ / (R + 1))) ∩ Complex.imLm ⁻¹' (Metric.ball 0 (R + 1)) := by
    ext u; simp [Rec, Real.dist_eq]
  rw [this]; exact ((convex_ball _ _).linear_preimage _).inter ((convex_ball _ _).linear_preimage _)
theorem rec_sub (h0 : 0 < δ) (R : ℕ) : Rec δ R ⊆ Sig δ := fun u hu => by
  rw [mem_sig]; have : 0 < δ / (R + 1 : ℝ) := by positivity
  linarith [hu.1]
theorem rec_mono (h0 : 0 < δ) {R S : ℕ} (h : R ≤ S) : Rec δ R ⊆ Rec δ S := fun u hu => by
  have h' : (R : ℝ) ≤ S := by exact_mod_cast h
  have : δ / (S + 1 : ℝ) ≤ δ / (R + 1 : ℝ) := by gcongr
  exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
theorem rec_pi4 (h0 : 0 < δ) (R : ℕ) : ((Real.pi / 4 : ℝ) : ℂ) ∈ Rec δ R := by
  have : δ / (R + 1 : ℝ) ≤ δ := div_le_self h0.le (by linarith [Nat.cast_nonneg (α := ℝ) R])
  refine ⟨?_, ?_⟩
  · simp only [Complex.ofReal_re, sub_self, abs_zero]; linarith [Real.pi_pos]
  · simp only [Complex.ofReal_im, abs_zero]; positivity
theorem rec_union (h0 : 0 < δ) {u : ℂ} (hu : u ∈ Sig δ) : ∃ R, u ∈ Rec δ R := by
  rw [mem_sig] at hu
  set d := Real.pi / 8 + δ - |u.re - Real.pi / 4| with hd
  have hd0 : 0 < d := by linarith
  obtain ⟨R, hR⟩ := exists_nat_gt (max |u.im| (δ / d))
  have h1 := (le_max_left _ _).trans_lt hR
  have h2 := (le_max_right _ _).trans_lt hR
  refine ⟨R, ?_, by linarith⟩
  have : δ / (R + 1 : ℝ) < d := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hd0] at h2
    nlinarith
  linarith

/-- extensions on growing domains with the same bound pass to a pointwise limit -/
theorem limit_ext (h0 : 0 < δ) (h1 : δ < Real.pi / 8) (hN : 0 ≤ N) (hm : LocBdd m) {Ci : ℕ → ℂ → ℂ} {C : ℂ → ℂ} (hC : ∀ p, p ≠ 0 → Tendsto (Ci · p) atTop (𝓝 (C p)))
    (hE : ∀ (b : Bool) (k : ℝ), 0 < k → ∀ R : ℕ, ∀ᶠ i in atTop, ∃ T : ℂ → ℂ, DifferentiableOn ℂ T (Rec δ R) ∧
      (∀ x : ℝ, (x : ℂ) ∈ Rec δ R → T x = Ci i (k * (Real.cot x * fn b + fe b))) ∧ ∀ u ∈ Rec δ R, Bound2 N m k u (T u)) : ExtT δ N m C := by
  intro b k hk
  have hne : ∀ x : ℝ, (x : ℂ) ∈ Sig δ → (k : ℂ) * (Real.cot x * fn b + fe b) ≠ 0 := by
    intro x hx h2
    have a1 := sig_re h1 hx
    rw [Complex.ofReal_re] at a1
    have hs := Real.sin_pos_of_pos_of_lt_pi a1.1 (by linarith [Real.pi_pos])
    have := dir_eq b x hs.ne'
    rcases mul_eq_zero.1 h2 with h5 | h5
    · exact hk.ne' (by exact_mod_cast h5)
    · rw [h5, mul_zero] at this
      have h6 := congrArg norm this
      rw [norm_zero, norm_mul, Complex.norm_exp_ofReal_mul_I, (fn_ne b).1] at h6; norm_num at h6
  have key : ∀ R : ℕ, ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (Rec δ R) ∧ (∀ x : ℝ, (x : ℂ) ∈ Rec δ R → g x = C (k * (Real.cot x * fn b + fe b))) ∧ ∀ u ∈ Rec δ R, Bound2 N m k u (g u) := by
    intro R
    obtain ⟨i₀, hi⟩ := eventually_atTop.1 (hE b k hk R)
    choose! T t1 t2 t3 using hi
    have hreal : ∀ x : ℝ, (x : ℂ) ∈ Rec δ R → Tendsto (fun n => T (n + i₀) x) atTop (𝓝 (C (k * (Real.cot x * fn b + fe b)))) := fun x hx =>
      (((hC _ (hne x (rec_sub h0 R hx))).comp (tendsto_add_atTop_nat i₀))).congr fun n => (t2 (n + i₀) (by omega) x hx).symm
    have hnear : ∀ᶠ y : ℝ in 𝓝 (Real.pi / 4), (y : ℂ) ∈ Rec δ R := Complex.continuous_ofReal.continuousAt.eventually_mem ((rec_open δ R).mem_nhds (rec_pi4 h0 R))
    obtain ⟨g, hg, hT⟩ := vitali (rec_open δ R) (rec_conv δ R).isPreconnected (f := fun n => T (n + i₀)) (fun n => t1 _ (by omega)) (fun z hz => by
        obtain ⟨r, hr, M, hM⟩ := bound_loc h0 h1 hN hm hk (rec_sub h0 R hz)
        obtain ⟨s, hs, hsU⟩ := Metric.isOpen_iff.1 (rec_open δ R) z hz
        refine ⟨min r s, by positivity, M, fun n w hw => ?_⟩
        have hwR := hsU (Metric.ball_subset_ball (min_le_right _ _) hw)
        exact hM w (Metric.ball_subset_ball (min_le_left _ _) hw) (rec_sub h0 R hwR) _ (t3 _ (by omega) w hwR))
      (rec_pi4 h0 R) ((real_nhds' _).frequently (Filter.Eventually.filter_mono nhdsWithin_le_nhds (hnear.mono fun x hx => (hreal x hx).cauchySeq)).frequently)
    refine ⟨g, hg, fun x hx => tendsto_nhds_unique (hT.tendsto_at hx) (hreal x hx), fun u hu => ?_⟩
    exact le_of_tendsto (hT.tendsto_at hu).norm (Eventually.of_forall fun n => t3 _ (by omega) u hu)
  choose G g1 g2 g3 using key
  have hG : ∀ R S u, u ∈ Rec δ R → u ∈ Rec δ S → G R u = G S u := by
    have : ∀ R S, R ≤ S → ∀ u ∈ Rec δ R, G R u = G S u := fun R S hRS u hu =>
      eq_of_real (rec_open δ R) (rec_conv δ R).isPreconnected (g1 R) ((g1 S).mono (rec_mono h0 hRS)) (rec_pi4 h0 R)
        ((Complex.continuous_ofReal.continuousAt.eventually_mem ((rec_open δ R).mem_nhds (rec_pi4 h0 R))).mono fun x hx => by rw [g2 R x hx, g2 S x (rec_mono h0 hRS hx)]) hu
    intro R S u hR hS
    rcases le_total R S with h | h
    · exact this R S h u hR
    · exact (this S R h u hS).symm
  choose! ρ hρ using fun u (hu : u ∈ Sig δ) => rec_union h0 hu
  refine ⟨fun u => G (ρ u) u, fun u hu => ?_, fun x hx => g2 _ x (hρ _ hx), fun u hu => g3 _ u (hρ _ hu)⟩
  have hn := (rec_open δ (ρ u)).mem_nhds (hρ u hu)
  refine ((((g1 (ρ u)).differentiableAt hn).congr_of_eventuallyEq ?_)).differentiableWithinAt
  filter_upwards [hn] with v hv
  exact hG _ _ v (hρ v (rec_sub h0 _ hv)) hv

/-! ### measures -/

theorem FT_eq (μ : Measure ℂ) (p : ℂ) : FT μ p = charFun μ (-p) := by
  rw [charFun_apply]; unfold FT
  congr 1; funext x; congr 1
  rw [inner_neg_right, Complex.inner]
  simp only [ip, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  push_cast; ring

theorem ip_mul (c p x : ℂ) : ip (c * p) x = ip p (conj c * x) := by simp [ip]; ring
theorem ip_conj (p x : ℂ) : ip (conj p) x = ip p (conj x) := by simp [ip]

theorem FT_rot (μ : Measure ℂ) (c p : ℂ) : FT (μ.map (conj c * ·)) p = FT μ (c * p) := by
  unfold FT
  rw [integral_map (by fun_prop) (Continuous.aestronglyMeasurable (by unfold ip; fun_prop))]
  simp only [ip_mul]
theorem FT_conj (μ : Measure ℂ) (p : ℂ) : FT (μ.map conj) p = FT μ (conj p) := by
  unfold FT
  rw [integral_map (Complex.continuous_conj.measurable.aemeasurable) (Continuous.aestronglyMeasurable (by unfold ip; fun_prop))]
  simp only [ip_conj]

theorem FT_ext {μ ν : Measure ℂ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : ∀ p, FT μ p = FT ν p) : μ = ν :=
  Measure.ext_of_charFun (funext fun t => by have := h (-t); rwa [FT_eq, FT_eq, neg_neg] at this)

theorem FT_cont (μ : Measure ℂ) [IsFiniteMeasure μ] : Continuous (FT μ) := by
  have : FT μ = fun p => charFun μ (-p) := funext fun p => FT_eq μ p
  rw [this]; exact continuous_charFun.comp continuous_neg

theorem radialM_of {μ : Measure ℂ} [IsFiniteMeasure μ] (h : Radial (FT μ)) : RadialM μ := by
  have h' : ∀ p q, ‖p‖ = ‖q‖ → FT μ p = FT μ q := fun p q hpq => by
    by_cases hp : p = 0
    · have : q = 0 := by rw [← norm_eq_zero, ← hpq, hp, norm_zero]
      rw [hp, this]
    · exact h p q hp hpq
  constructor
  · intro c hc
    have : IsFiniteMeasure (μ.map (c * ·)) := Measure.isFiniteMeasure_map _ _
    refine FT_ext fun p => ?_
    have := FT_rot μ (conj c) p
    rw [Complex.conj_conj] at this
    rw [this]; exact h' _ _ (by rw [norm_mul, Complex.norm_conj, hc, one_mul])
  · have : IsFiniteMeasure (μ.map conj) := Measure.isFiniteMeasure_map _ _
    refine FT_ext fun p => ?_
    rw [FT_conj]; exact h' _ _ (Complex.norm_conj p)

theorem radial_of {μ : Measure ℂ} (h : RadialM μ) : Radial (FT μ) := by
  intro p q hp hpq
  have hn : (‖p‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 hp).ne'
  have hq : q ≠ 0 := by rw [← norm_pos_iff, ← hpq]; exact norm_pos_iff.2 hp
  have := FT_rot μ (q / p) p
  rw [h.1 _ (by rw [Complex.norm_conj, norm_div, ← hpq, div_self (norm_pos_iff.2 hp).ne']), div_mul_cancel₀ _ hp] at this
  exact this

theorem D4_FT {μ : Measure ℂ} (h1 : μ.map (I * ·) = μ) (h2 : μ.map conj = μ) : D4 (FT μ) := by
  intro p
  refine ⟨?_, by rw [← FT_conj, h2]⟩
  -- rotation by `i` three times
  have h3 : ∀ q, FT μ (-I * q) = FT μ q := fun q => by
    have := FT_rot μ (-I) q
    rw [map_neg, Complex.conj_I, neg_neg, h1] at this; exact this.symm
  have := h3 (I * p)
  rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul] at this
  exact this.symm

/-- **[Theorem 25.2] for measures** -/
theorem rigidM (hd : 0 < δ) (hd1 : δ < Real.pi / 8) (hN : 0 ≤ N) (hm : LocBdd m) (hs : Slow 4 m) {μ : Measure ℂ} [IsFiniteMeasure μ] (hD : D4 (FT μ)) (hE : ExtT δ N m (FT μ)) :
    RadialM μ := radialM_of ((rigidT hd hd1 hN hm (FT_cont μ).continuousOn hD hE).1 hs)

/-- second moments give tightness -/
theorem tight_of_second {S : Set (Measure ℂ)} {B : ℝ} (h : ∀ μ ∈ S, Integrable (fun x : ℂ => ‖x‖ ^ 2) μ ∧ ∫ x, ‖x‖ ^ 2 ∂μ ≤ B) : IsTightMeasureSet S := by
  refine isTightMeasureSet_of_tendsto_measure_norm_gt (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h := fun r : ℝ => ENNReal.ofReal (B / r ^ 2)) ?_
    (Eventually.of_forall fun _ => zero_le) ?_)
  · rw [show (0 : ENNReal) = ENNReal.ofReal 0 by simp]
    exact ENNReal.tendsto_ofReal (tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero))
  · filter_upwards [eventually_gt_atTop 0] with r hr
    refine iSup₂_le fun μ hμ => ?_
    obtain ⟨h1, h2⟩ := h μ hμ
    have h3 := meas_ge_le_lintegral_div (μ := μ) (f := fun x : ℂ => ENNReal.ofReal (‖x‖ ^ 2)) (by fun_prop) (ε := ENNReal.ofReal (r ^ 2)) (by simpa using hr.ne') ENNReal.ofReal_ne_top
    rw [← ofReal_integral_eq_lintegral_ofReal h1 (Eventually.of_forall fun x => by positivity), ← ENNReal.ofReal_div_of_pos (by positivity)] at h3
    refine (measure_mono fun x hx => ?_).trans (h3.trans (ENNReal.ofReal_le_ofReal (by gcongr)))
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hr.le (le_of_lt hx) 2)

end Fences.LS

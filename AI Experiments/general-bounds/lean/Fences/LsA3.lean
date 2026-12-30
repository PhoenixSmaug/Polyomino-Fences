import Fences.LsA1
import Fences.LsA2

/-! Rigidity [Theorem 25.2]: holomorphic extension on the strip `Sig δ` and the smeared angular function. -/

namespace Fences.LS
open Filter Topology MeasureTheory ComplexConjugate
open Complex (I)

/-! ### the strip -/

theorem sig_open (δ : ℝ) : IsOpen (Sig δ) := isOpen_lt (by fun_prop) continuous_const
theorem sig_conv (δ : ℝ) : Convex ℝ (Sig δ) := by
  have : Sig δ = Complex.reLm ⁻¹' (Metric.ball (Real.pi / 4) (Real.pi / 8 + δ)) := by
    ext u; simp [Sig, Real.dist_eq]
  rw [this]; exact (convex_ball _ _).linear_preimage _

variable {δ : ℝ}

theorem mem_sig {u : ℂ} : u ∈ Sig δ ↔ |u.re - Real.pi / 4| < Real.pi / 8 + δ := Iff.rfl

theorem sig_re (h : δ < Real.pi / 8) {u : ℂ} (hu : u ∈ Sig δ) : 0 < u.re ∧ u.re < Real.pi / 2 := by
  have := abs_lt.1 (mem_sig.1 hu); constructor <;> linarith [this.1, this.2]

theorem sin_re_pos (h : δ < Real.pi / 8) {u : ℂ} (hu : u ∈ Sig δ) : 0 < (Complex.sin u).re := by
  have := sig_re h hu
  rw [Complex.sin_eq, Complex.add_re, ← Complex.ofReal_sin, ← Complex.ofReal_cosh, ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [← Complex.ofReal_mul, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]
  exact mul_pos (Real.sin_pos_of_pos_of_lt_pi this.1 (by linarith [Real.pi_pos])) (Real.cosh_pos _)

theorem sin_ne (h : δ < Real.pi / 8) {u : ℂ} (hu : u ∈ Sig δ) : Complex.sin u ≠ 0 := fun h0 => by
  have := sin_re_pos h hu; rw [h0] at this; simp at this

theorem mem_sig_real {x : ℝ} (h0 : 0 < δ) (hx : x ∈ Set.Icc (Real.pi / 8) (3 * Real.pi / 8)) : (x : ℂ) ∈ Sig δ := by
  rw [mem_sig, Complex.ofReal_re, abs_lt]; constructor <;> linarith [hx.1, hx.2]

/-- the hypotheses (H1), (H2) in the coordinate `u` -/
def ExtT (δ N : ℝ) (m : ℝ → ℝ) (C : ℂ → ℂ) : Prop := ∀ (b : Bool) (k : ℝ), 0 < k → ∃ T : ℂ → ℂ, DifferentiableOn ℂ T (Sig δ) ∧
  (∀ x : ℝ, (x : ℂ) ∈ Sig δ → T x = C (k * (Real.cot x * fn b + fe b))) ∧ ∀ u ∈ Sig δ, Bound2 N m k u (T u)

theorem cot_pos (h : δ < Real.pi / 8) {x : ℝ} (hx : (x : ℂ) ∈ Sig δ) : 0 < Real.cot x := by
  have := sig_re h hx
  rw [Complex.ofReal_re] at this
  rw [Real.cot_eq_cos_div_sin]
  exact div_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith, this.2⟩) (Real.sin_pos_of_pos_of_lt_pi this.1 (by linarith [Real.pi_pos]))

theorem cot_diff (h : δ < Real.pi / 8) : DifferentiableOn ℂ Complex.cot (Sig δ) := by
  have : Complex.cot = fun u => Complex.cos u / Complex.sin u := by funext u; exact Complex.cot_eq_cos_div_sin u
  rw [this]
  exact Complex.differentiable_cos.differentiableOn.div Complex.differentiable_sin.differentiableOn fun u hu => sin_ne h hu

theorem ext_extT (h : δ < Real.pi / 8) {N : ℝ} {m : ℝ → ℝ} {C : ℂ → ℂ} (hE : Ext δ N m C) : ExtT δ N m C := by
  intro b k hk
  obtain ⟨S, h1, h2, h3⟩ := hE b k hk
  refine ⟨fun u => S (Complex.cot u ^ 2), h1.comp ((cot_diff h).pow 2) fun u hu => ⟨u, hu, rfl⟩, fun x hx => ?_, h3⟩
  have hp := cot_pos h hx
  have := h2 (Real.cot x ^ 2) (by positivity) ⟨x, hx, by push_cast; rfl⟩
  rw [Real.sqrt_sq hp.le] at this
  rw [← this]; push_cast; rfl

/-! ### bounds -/

section
variable {N : ℝ} {m : ℝ → ℝ} {C : ℂ → ℂ} {T : Bool → ℝ → ℂ → ℂ}

/-- a family of extensions -/
structure Fam (δ N : ℝ) (m : ℝ → ℝ) (C : ℂ → ℂ) (T : Bool → ℝ → ℂ → ℂ) : Prop where
  d0 : 0 < δ
  d1 : δ < Real.pi / 8
  N0 : 0 ≤ N
  loc : LocBdd m
  cont : ContinuousOn C {0}ᶜ
  sym : D4 C
  diff : ∀ b k, 0 < k → DifferentiableOn ℂ (T b k) (Sig δ)
  real : ∀ b k, 0 < k → ∀ x : ℝ, (x : ℂ) ∈ Sig δ → T b k x = C (k * (Real.cot x * fn b + fe b))
  bound : ∀ b k, 0 < k → ∀ u ∈ Sig δ, Bound2 N m k u (T b k u)

theorem fn_ne (b : Bool) : ‖fn b‖ = 1 ∧ fe b = I * fn b := by
  cases b
  · simp [fn, fe]
  · have h2 : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
    constructor
    · simp only [fn, ite_true, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
      rw [Complex.norm_def, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.one_re, Complex.I_re, Complex.sub_im, Complex.one_im, Complex.I_im]
      norm_num
    · simp only [fn, fe, ite_true]
      rw [mul_div_assoc']; congr 1; linear_combination Complex.I_sq

theorem dir_eq (b : Bool) (x : ℝ) (hx : Real.sin x ≠ 0) : (Real.sin x : ℂ) * (Real.cot x * fn b + fe b) = Complex.exp (x * I) * fn b := by
  have : ((Real.cot x : ℝ) : ℂ) = Real.cos x / Real.sin x := by rw [Real.cot_eq_cos_div_sin]; push_cast; rfl
  rw [(fn_ne b).2, this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have h0 : ((Real.sin x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hx
  field_simp

theorem frame_exp (x : ℝ) : Complex.exp (x * I) * fn false = Complex.exp (x * I) ∧ Complex.exp ((x + Real.pi / 4 : ℝ) * I) * fn true = Complex.exp (x * I) := by
  constructor
  · simp [fn]
  · have : fn true = Complex.exp ((-(Real.pi / 4) : ℝ) * I) := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
      simp only [fn, ite_true]
      have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by simp
      have h3 : ((Real.sqrt 2 : ℝ) : ℂ) * (Real.sqrt 2 : ℝ) = 2 := by rw [← Complex.ofReal_mul]; norm_num
      push_cast
      field_simp
      linear_combination (I - 1) * h3
    rw [this, ← Complex.exp_add]; congr 1; push_cast; ring

/-- values of `T` on the circle of radius `r` -/
theorem Fam.circle (h : Fam δ N m C T) {r : ℝ} (hr : 0 < r) (b : Bool) {x : ℝ} (hx : (x : ℂ) ∈ Sig δ) :
    T b (r * Real.sin x) x = C (r * (Complex.exp (x * I) * fn b)) := by
  have h1 := sig_re h.d1 hx
  rw [Complex.ofReal_re] at h1
  have hs := Real.sin_pos_of_pos_of_lt_pi h1.1 (by linarith [Real.pi_pos])
  rw [h.real b _ (mul_pos hr hs) x hx, ← dir_eq b x hs.ne']; congr 1; push_cast; ring

theorem exp_quarter (x : ℝ) : Complex.exp ((x + Real.pi / 2 : ℝ) * I) = I * Complex.exp (x * I) := by
  rw [show ((x + Real.pi / 2 : ℝ) : ℂ) * I = x * I + Real.pi / 2 * I by push_cast; ring, Complex.exp_add, Complex.exp_pi_div_two_mul_I]; ring

/-- the period of `C` on circles -/
theorem per_C (h : D4 C) (r x : ℝ) : C (r * Complex.exp ((x + Real.pi / 2 : ℝ) * I)) = C (r * Complex.exp (x * I)) := by
  rw [exp_quarter, ← (h (r * Complex.exp (x * I))).1]; congr 1; ring

/-- reduction of an angle modulo `π/2` -/
theorem reduce (x : ℝ) : ∃ y ∈ Set.Icc (-(Real.pi / 8)) (3 * Real.pi / 8), ∀ {C : ℂ → ℂ}, D4 C → ∀ r : ℝ, C (r * Complex.exp (x * I)) = C (r * Complex.exp (y * I)) := by
  have hpi := Real.pi_pos
  have h2 : 0 < Real.pi / 2 := by positivity
  refine ⟨toIcoMod h2 (-(Real.pi / 8)) x, ?_, fun {C} hC r => ?_⟩
  · have := toIcoMod_mem_Ico h2 (-(Real.pi / 8)) x
    exact ⟨this.1, by linarith [this.2]⟩
  · have hp : Function.Periodic (fun x : ℝ => C (r * Complex.exp (x * I))) (Real.pi / 2) := fun x => per_C hC r x
    rw [toIcoMod]
    exact (hp.sub_zsmul_eq _).symm

/-- the polynomial bound at real points -/
theorem Fam.le (h : Fam δ N m C T) {p : ℂ} (hp : p ≠ 0) : ‖C p‖ ≤ (‖p‖ ^ N + ‖p‖ ^ (-N)) * m 0 := by
  have hpi := Real.pi_pos
  have hr : 0 < ‖p‖ := norm_pos_iff.2 hp
  have key : ∀ (b : Bool) (x : ℝ), x ∈ Set.Icc (Real.pi / 8) (3 * Real.pi / 8) → ‖C (‖p‖ * (Complex.exp (x * I) * fn b))‖ ≤ (‖p‖ ^ N + ‖p‖ ^ (-N)) * m 0 := by
    intro b x hx
    have hx' := mem_sig_real h.d0 hx
    have hs := Real.sin_pos_of_pos_of_lt_pi (show 0 < x by linarith [hx.1]) (by linarith [hx.2])
    have := h.bound b (‖p‖ * Real.sin x) (mul_pos hr hs) x hx'
    rw [h.circle hr b hx'] at this
    unfold Bound2 at this
    rw [← Complex.ofReal_sin, Complex.norm_real, Real.norm_of_nonneg hs.le, mul_div_cancel_right₀ _ hs.ne', Complex.ofReal_im, abs_zero] at this
    exact this
  have hpe : p = ‖p‖ * Complex.exp (p.arg * I) := (Complex.norm_mul_exp_arg_mul_I p).symm
  obtain ⟨y, hy, h1⟩ := reduce p.arg
  rw [show C p = C (‖p‖ * Complex.exp (y * I)) by rw [← h1 h.sym, ← hpe]]
  rcases le_total y (Real.pi / 8) with hy1 | hy1
  · have := key true (y + Real.pi / 4) ⟨by linarith [hy.1], by linarith⟩
    rwa [(frame_exp y).2] at this
  · have := key false y ⟨hy1, hy.2⟩
    rwa [(frame_exp y).1] at this

/-- local bound, uniform in `k` -/
theorem Fam.loc_bound (h : Fam δ N m C T) (b : Bool) {k₁ k₂ : ℝ} (h1 : 0 < k₁) {u : ℂ} (hu : u ∈ Sig δ) :
    ∃ r > 0, ∃ M : ℝ, ∀ k, k₁ ≤ k → k ≤ k₂ → ∀ v ∈ Metric.ball u r, v ∈ Sig δ → ‖T b k v‖ ≤ M := by
  have hs : 0 < ‖Complex.sin u‖ := norm_pos_iff.2 (sin_ne h.d1 hu)
  have hc : Continuous fun v => ‖Complex.sin v‖ := by fun_prop
  obtain ⟨B, hB⟩ := h.loc.2 (|u.im| + 1)
  have e1 : ∀ᶠ v in 𝓝 u, ‖Complex.sin u‖ / 2 < ‖Complex.sin v‖ := (tendsto_order.1 hc.continuousAt.tendsto).1 _ (by linarith)
  have e2 : ∀ᶠ v in 𝓝 u, ‖Complex.sin v‖ < 2 * ‖Complex.sin u‖ := (tendsto_order.1 hc.continuousAt.tendsto).2 _ (by linarith)
  have e3 : ∀ᶠ v in 𝓝 u, |v.im| < |u.im| + 1 := (tendsto_order.1 (by fun_prop : Continuous fun v : ℂ => |v.im|).continuousAt.tendsto).2 _ (by linarith)
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 (e1.and (e2.and e3))
  refine ⟨r, hr, ((k₂ / (‖Complex.sin u‖ / 2)) ^ N + (k₁ / (2 * ‖Complex.sin u‖)) ^ (-N)) * B, fun k hk1 hk2 v hv hvs => ?_⟩
  obtain ⟨a1, a2, a3⟩ := hb v hv
  have hk : 0 < k := h1.trans_le hk1
  have hk20 : 0 < k₂ := hk.trans_le hk2
  refine (h.bound b k hk v hvs).trans ?_
  have hsv : 0 < ‖Complex.sin v‖ := by linarith
  have hm0 : 0 ≤ m |v.im| := zero_le_one.trans (h.loc.1 _ (abs_nonneg _))
  have b1 : (k / ‖Complex.sin v‖) ^ N ≤ (k₂ / (‖Complex.sin u‖ / 2)) ^ N := Real.rpow_le_rpow (by positivity) (by gcongr) h.N0
  have b2 : (k / ‖Complex.sin v‖) ^ (-N) ≤ (k₁ / (2 * ‖Complex.sin u‖)) ^ (-N) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) (by linarith [h.N0])
  exact mul_le_mul (add_le_add b1 b2) (hB _ (abs_nonneg _) a3.le) hm0 (by positivity)

/-- points of the real line accumulate at `π/4` -/
theorem real_nhds' (x : ℝ) : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] x) (𝓝[≠] (x : ℂ)) :=
  tendsto_nhdsWithin_iff.2 ⟨(Complex.continuous_ofReal.tendsto x).mono_left nhdsWithin_le_nhds, by
    filter_upwards [self_mem_nhdsWithin] with y hy; simpa using hy⟩

theorem sig_real_near {x : ℝ} (hx : (x : ℂ) ∈ Sig δ) : ∀ᶠ y : ℝ in 𝓝 x, (y : ℂ) ∈ Sig δ :=
  Complex.continuous_ofReal.continuousAt.eventually_mem ((sig_open δ).mem_nhds hx)

/-- two holomorphic functions on an open connected set that agree at real points near one of its real points are equal -/
theorem eq_of_real {U : Set ℂ} (hU : IsOpen U) (hc : IsPreconnected U) {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U) {x : ℝ} (hx : (x : ℂ) ∈ U)
    (h : ∀ᶠ y : ℝ in 𝓝 x, f y = g y) : Set.EqOn f g U :=
  (hf.analyticOnNhd hU).eqOn_of_preconnected_of_frequently_eq (hg.analyticOnNhd hU) hc hx
    ((real_nhds' x).frequently (Filter.Eventually.filter_mono nhdsWithin_le_nhds h).frequently)

theorem pi4_mem (h0 : 0 < δ) : ((Real.pi / 4 : ℝ) : ℂ) ∈ Sig δ := mem_sig_real h0 ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

/-- `k ↦ T b k u` is continuous -/
theorem Fam.cont_k (h : Fam δ N m C T) (b : Bool) {u : ℂ} (hu : u ∈ Sig δ) : ContinuousOn (fun k => T b k u) (Set.Ioi 0) := by
  intro k₀ hk₀
  have hk₀ : 0 < k₀ := hk₀
  refine ContinuousAt.continuousWithinAt ?_
  refine tendsto_of_seq_tendsto fun κ hκ => ?_
  -- a modified sequence with values in `[k₀/2, 2k₀]`
  set κ' : ℕ → ℝ := fun n => max (k₀ / 2) (min (κ n) (2 * k₀)) with hκ'
  have h1 : ∀ n, k₀ / 2 ≤ κ' n := fun n => le_max_left _ _
  have h2 : ∀ n, κ' n ≤ 2 * k₀ := fun n => max_le (by linarith) (min_le_right _ _)
  have h0 : ∀ n, 0 < κ' n := fun n => lt_of_lt_of_le (by linarith) (h1 n)
  have h3 : Tendsto κ' atTop (𝓝 k₀) := by
    have : Tendsto κ' atTop (𝓝 (max (k₀ / 2) (min k₀ (2 * k₀)))) := tendsto_const_nhds.max (hκ.min tendsto_const_nhds)
    rwa [min_eq_left (by linarith), max_eq_right (by linarith)] at this
  have h4 : ∀ᶠ n in atTop, κ' n = κ n := by
    filter_upwards [hκ.eventually_const_lt (show k₀ / 2 < k₀ by linarith), hκ.eventually_lt_const (show k₀ < 2 * k₀ by linarith)] with n a1 a2
    rw [hκ']; simp only; rw [min_eq_left a2.le, max_eq_right a1.le]
  have hreal : ∀ x : ℝ, (x : ℂ) ∈ Sig δ → Tendsto (fun n => T b (κ' n) x) atTop (𝓝 (T b k₀ x)) := by
    intro x hx
    rw [h.real b k₀ hk₀ x hx]
    have hne : (k₀ : ℂ) * (Real.cot x * fn b + fe b) ≠ 0 := by
      have a1 := sig_re h.d1 hx
      rw [Complex.ofReal_re] at a1
      have hs := Real.sin_pos_of_pos_of_lt_pi a1.1 (by linarith [Real.pi_pos])
      intro h0
      have := dir_eq b x hs.ne'
      rcases mul_eq_zero.1 h0 with h5 | h5
      · exact hk₀.ne' (by exact_mod_cast h5)
      · rw [h5, mul_zero] at this
        have h6 := congrArg norm this
        rw [norm_zero, norm_mul, Complex.norm_exp_ofReal_mul_I, (fn_ne b).1] at h6; norm_num at h6
    have hC : ContinuousAt C ((k₀ : ℂ) * (Real.cot x * fn b + fe b)) := h.cont.continuousAt (isOpen_compl_singleton.mem_nhds hne)
    have : Tendsto (fun n => ((κ' n : ℝ) : ℂ) * (Real.cot x * fn b + fe b)) atTop (𝓝 (k₀ * (Real.cot x * fn b + fe b))) :=
      ((Complex.continuous_ofReal.tendsto k₀).comp h3).mul_const _
    exact (hC.tendsto.comp this).congr fun n => (h.real b _ (h0 n) x hx).symm
  obtain ⟨g, hg, hT⟩ := vitali (sig_open δ) (sig_conv δ).isPreconnected (f := fun n => T b (κ' n)) (fun n => h.diff b _ (h0 n)) (fun z hz => by
      obtain ⟨r, hr, M, hM⟩ := h.loc_bound b (k₁ := k₀ / 2) (k₂ := 2 * k₀) (by linarith) hz
      obtain ⟨s, hs, hsU⟩ := Metric.isOpen_iff.1 (sig_open δ) z hz
      exact ⟨min r s, by positivity, M, fun n w hw => hM _ (h1 n) (h2 n) w (Metric.ball_subset_ball (min_le_left _ _) hw) (hsU (Metric.ball_subset_ball (min_le_right _ _) hw))⟩)
    (pi4_mem h.d0) ((real_nhds' _).frequently (Filter.Eventually.filter_mono nhdsWithin_le_nhds
      ((sig_real_near (pi4_mem h.d0)).mono fun x hx => (hreal x hx).cauchySeq)).frequently)
  have hgT := eq_of_real (sig_open δ) (sig_conv δ).isPreconnected hg (h.diff b k₀ hk₀) (pi4_mem h.d0)
    ((sig_real_near (pi4_mem h.d0)).mono fun x hx => tendsto_nhds_unique (hT.tendsto_at hx) (hreal x hx))
  have := hT.tendsto_at hu
  rw [hgT hu] at this
  exact this.congr' (h4.mono fun n hn => by simp only [hn, Function.comp])

end
end Fences.LS

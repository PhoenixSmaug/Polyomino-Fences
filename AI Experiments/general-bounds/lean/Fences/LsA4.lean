import Fences.LsA3

/-! Rigidity [Theorem 25.2], conclusion. -/

namespace Fences.LS
open Filter Topology MeasureTheory ComplexConjugate
open Complex (I)

variable {δ N : ℝ} {m : ℝ → ℝ} {C : ℂ → ℂ} {T : Bool → ℝ → ℂ → ℂ}

theorem gauss_int {β : ℝ} (hβ : 0 < β) (a c : ℝ) : Integrable fun v : ℝ => Real.exp (-β * (v - a) ^ 2 + c * v) := by
  have := (integrable_cexp_quadratic (b := (β : ℂ)) (by simpa using hβ) ((2 * β * a + c : ℝ) : ℂ) ((-β * a ^ 2 : ℝ) : ℂ)).norm
  refine this.congr (Eventually.of_forall fun v => ?_)
  simp only [Complex.norm_exp]
  congr 1
  rw [show (-(β : ℂ) * (v : ℂ) ^ 2 + ((2 * β * a + c : ℝ) : ℂ) * v + ((-β * a ^ 2 : ℝ) : ℂ)) = ((-β * v ^ 2 + (2 * β * a + c) * v + -β * a ^ 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.ofReal_re]
  ring

/-- the smeared function in the coordinate `u` -/
noncomputable def Wb (T : Bool → ℝ → ℂ → ℂ) (β a : ℝ) (b : Bool) (u : ℂ) : ℂ :=
  ∫ w : ℝ, Complex.exp (-(β : ℂ) * ((w : ℂ) - a - Complex.log (Complex.sin u)) ^ 2) * T b (Real.exp w) u

/-- the weight -/
noncomputable def gw (β a N v : ℝ) : ℝ := Real.exp (-β * (v - a) ^ 2 + N * v) + Real.exp (-β * (v - a) ^ 2 + (-N) * v)

theorem gw_int {β : ℝ} (hβ : 0 < β) (a N : ℝ) : Integrable (gw β a N) := (gauss_int hβ a N).add (gauss_int hβ a (-N))
theorem gw_pos (β a N v : ℝ) : 0 < gw β a N v := by unfold gw; positivity

theorem norm_gauss (h : δ < Real.pi / 8) {β : ℝ} (hβ : 0 < β) (a w : ℝ) {u : ℂ} (hu : u ∈ Sig δ) :
    ‖Complex.exp (-(β : ℂ) * ((w : ℂ) - a - Complex.log (Complex.sin u)) ^ 2)‖ ≤ Real.exp (β * Real.pi ^ 2 / 4) * Real.exp (-β * (w - Real.log ‖Complex.sin u‖ - a) ^ 2) := by
  have h1 := sin_re_pos h hu
  have h2 : |(Complex.sin u).arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl h1)
  rw [Complex.norm_exp, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have e : (-(β : ℂ) * ((w : ℂ) - a - Complex.log (Complex.sin u)) ^ 2).re = -β * (w - Real.log ‖Complex.sin u‖ - a) ^ 2 + β * (Complex.sin u).arg ^ 2 := by
    rw [← Complex.ofReal_neg, Complex.re_ofReal_mul, pow_two, Complex.mul_re]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.log_re, Complex.sub_im, Complex.ofReal_im, Complex.log_im]
    ring
  rw [e]
  have h3 : (Complex.sin u).arg ^ 2 ≤ (Real.pi / 2) ^ 2 := sq_le_sq' (by linarith [(abs_lt.1 h2).1]) (abs_lt.1 h2).2.le
  nlinarith

theorem q_pow (N w : ℝ) {s : ℝ} (hs : 0 < s) : (Real.exp w / s) ^ N = Real.exp (N * (w - Real.log s)) := by
  rw [show Real.exp w / s = Real.exp (w - Real.log s) by rw [Real.exp_sub, Real.exp_log hs], ← Real.exp_mul]; congr 1; ring

/-- the integrand is bounded by a translate of a fixed function -/
theorem Fam.maj (h : Fam δ N m C T) {β : ℝ} (hβ : 0 < β) (a w : ℝ) (b : Bool) {u : ℂ} (hu : u ∈ Sig δ) :
    ‖Complex.exp (-(β : ℂ) * ((w : ℂ) - a - Complex.log (Complex.sin u)) ^ 2) * T b (Real.exp w) u‖ ≤
      Real.exp (β * Real.pi ^ 2 / 4) * m |u.im| * gw β a N (w - Real.log ‖Complex.sin u‖) := by
  have hs : 0 < ‖Complex.sin u‖ := norm_pos_iff.2 (sin_ne h.d1 hu)
  have h1 := norm_gauss h.d1 hβ a w hu
  have h2 := h.bound b _ (Real.exp_pos w) u hu
  unfold Bound2 at h2
  rw [q_pow N w hs, q_pow (-N) w hs] at h2
  rw [norm_mul]
  refine (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
  unfold gw
  rw [Real.exp_add, Real.exp_add]; ring

theorem Fam.meas (h : Fam δ N m C T) (β a : ℝ) (b : Bool) {u : ℂ} (hu : u ∈ Sig δ) :
    AEStronglyMeasurable (fun w : ℝ => Complex.exp (-(β : ℂ) * ((w : ℂ) - a - Complex.log (Complex.sin u)) ^ 2) * T b (Real.exp w) u) volume := by
  refine Continuous.aestronglyMeasurable (Continuous.mul (by fun_prop) ?_)
  exact (h.cont_k b hu).comp_continuous Real.continuous_exp fun w => Real.exp_pos w

/-- the growth of the smeared function -/
theorem Fam.Wb_le (h : Fam δ N m C T) {β : ℝ} (hβ : 0 < β) (a : ℝ) (b : Bool) {u : ℂ} (hu : u ∈ Sig δ) :
    ‖Wb T β a b u‖ ≤ (Real.exp (β * Real.pi ^ 2 / 4) * ∫ v, gw β a N v) * m |u.im| := by
  have h1 : Integrable fun w => Real.exp (β * Real.pi ^ 2 / 4) * m |u.im| * gw β a N (w - Real.log ‖Complex.sin u‖) :=
    ((gw_int hβ a N).comp_sub_right _).const_mul _
  refine (norm_integral_le_of_norm_le h1 (Eventually.of_forall fun w => h.maj hβ a w b hu)).trans (le_of_eq ?_)
  rw [integral_const_mul, integral_sub_right_eq_self (gw β a N)]; ring

theorem Fam.Wb_diff (h : Fam δ N m C T) {β : ℝ} (hβ : 0 < β) (a : ℝ) (b : Bool) : DifferentiableOn ℂ (Wb T β a b) (Sig δ) := by
  refine holo_integral (sig_open δ) (fun u hu => h.meas β a b hu) (fun w => ?_) fun u hu => ?_
  · refine DifferentiableOn.mul ?_ (h.diff b _ (Real.exp_pos w))
    intro u hu
    have hl : u ∈ Sig δ → Complex.sin u ∈ Complex.slitPlane := fun hu => Or.inl (sin_re_pos h.d1 hu)
    have : DifferentiableAt ℂ (fun u => Complex.log (Complex.sin u)) u := Complex.differentiable_sin.differentiableAt.clog (hl hu)
    exact (((((differentiableAt_const _).sub this).pow 2).const_mul _).cexp).differentiableWithinAt
  · have hs : 0 < ‖Complex.sin u‖ := norm_pos_iff.2 (sin_ne h.d1 hu)
    obtain ⟨B, hB⟩ := h.loc.2 (|u.im| + 1)
    have hcl : ContinuousAt (fun v => Real.log ‖Complex.sin v‖) u := ContinuousAt.log (by fun_prop) hs.ne'
    have e1 : ∀ᶠ v in 𝓝 u, |Real.log ‖Complex.sin v‖| < |Real.log ‖Complex.sin u‖| + 1 := (tendsto_order.1 hcl.abs.tendsto).2 _ (by linarith)
    have e3 : ∀ᶠ v in 𝓝 u, |v.im| < |u.im| + 1 := (tendsto_order.1 (by fun_prop : Continuous fun v : ℂ => |v.im|).continuousAt.tendsto).2 _ (by linarith)
    obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 (e1.and e3)
    set Λ := |Real.log ‖Complex.sin u‖| + 1 with hΛ
    have hΛ0 : 0 ≤ Λ := by positivity
    have hβ2 : 0 < β / 2 := by linarith
    refine ⟨r, hr, fun w => Real.exp (β * Real.pi ^ 2 / 4) * B * (Real.exp (β * Λ ^ 2 + N * Λ) * gw (β / 2) a N w), ((gw_int hβ2 a N).const_mul _).const_mul _, fun w v hv hvs => ?_⟩
    obtain ⟨a1, a3⟩ := hb v hv
    refine (h.maj hβ a w b hvs).trans ?_
    set L := Real.log ‖Complex.sin v‖
    have hm := hB _ (abs_nonneg _) a3.le
    have hm0 : 0 ≤ m |v.im| := zero_le_one.trans (h.loc.1 _ (abs_nonneg _))
    have hL := abs_lt.1 a1
    have hL2 : L ^ 2 ≤ Λ ^ 2 := sq_le_sq' (by linarith) (by linarith)
    have hq : -β * (w - L - a) ^ 2 ≤ -(β / 2) * (w - a) ^ 2 + β * L ^ 2 := by nlinarith [sq_nonneg (w - a - 2 * L)]
    have hN := h.N0
    have key : gw β a N (w - L) ≤ Real.exp (β * Λ ^ 2 + N * Λ) * gw (β / 2) a N w := by
      unfold gw
      rw [mul_add, ← Real.exp_add, ← Real.exp_add]
      refine add_le_add (Real.exp_le_exp.2 ?_) (Real.exp_le_exp.2 ?_) <;> nlinarith [mul_le_mul_of_nonneg_left hL.1.le hN, mul_le_mul_of_nonneg_left hL.2.le hN, mul_le_mul_of_nonneg_left hL2 hβ.le]
    have := gw_pos β a N (w - L)
    show _ ≤ Real.exp (β * Real.pi ^ 2 / 4) * B * (Real.exp (β * Λ ^ 2 + N * Λ) * gw (β / 2) a N w)
    have hB0 : 0 ≤ B := hm0.trans hm
    exact mul_le_mul (mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le) key this.le (by positivity)

/-- the smeared function on circles -/
noncomputable def Ph (C : ℂ → ℂ) (β a x : ℝ) : ℂ := ∫ v : ℝ, (Real.exp (-β * (v - a) ^ 2) : ℂ) * C (Real.exp v * Complex.exp (x * I))

theorem Fam.Wb_real (h : Fam δ N m C T) (β a : ℝ) (b : Bool) {x : ℝ} (hx : (x : ℂ) ∈ Sig δ) :
    Wb T β a b x = ∫ v : ℝ, (Real.exp (-β * (v - a) ^ 2) : ℂ) * C (Real.exp v * (Complex.exp (x * I) * fn b)) := by
  have h1 := sig_re h.d1 hx
  rw [Complex.ofReal_re] at h1
  have hs := Real.sin_pos_of_pos_of_lt_pi h1.1 (by linarith [Real.pi_pos])
  unfold Wb
  rw [← integral_add_right_eq_self _ (Real.log (Real.sin x))]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only
  rw [Real.exp_add, Real.exp_log hs, h.circle (Real.exp_pos v) b hx, ← Complex.ofReal_sin, ← Complex.ofReal_log hs.le]
  congr 1
  rw [Complex.ofReal_exp]; congr 1; push_cast; ring

/-- the Fourier coefficients of the smeared function vanish -/
theorem Fam.smear_zero (h : Fam δ N m C T) {β : ℝ} (hβ : 0 < β) (a : ℝ) {κ : ℝ} (hsl : Slow κ m) {j : ℤ} (hj : j ≠ 0) (hκ : κ ≤ 4 * |(j : ℝ)|)
    (hcP : Continuous (Ph C β a)) : ∫ x in (-(Real.pi / 8))..(3 * Real.pi / 8), Ph C β a x * Complex.exp (-(4 * j * x * I)) = 0 := by
  have hpi := Real.pi_pos
  obtain ⟨Y, hY, hl⟩ := hsl
  have hδ := h.d0
  set A := Real.exp (β * Real.pi ^ 2 / 4) * ∫ v, gw β a N v
  have hA : 0 ≤ A := mul_nonneg (Real.exp_pos _).le (integral_nonneg fun v => (gw_pos β a N v).le)
  have r0 : ∀ x : ℝ, (x : ℂ) ∈ Sig δ → Wb T β a false x = Ph C β a x := fun x hx => by
    rw [h.Wb_real β a false hx]; simp only [(frame_exp x).1]; rfl
  have r1 : ∀ x : ℝ, ((x + Real.pi / 4 : ℝ) : ℂ) ∈ Sig δ → Wb T β a true ((x + Real.pi / 4 : ℝ) : ℂ) = Ph C β a x := fun x hx => by
    rw [h.Wb_real β a true hx]; simp only [(frame_exp x).2]; rfl
  have rp : ∀ x : ℝ, Ph C β a (x + Real.pi / 2) = Ph C β a x := fun x => by
    unfold Ph; simp only [per_C h.sym]
  -- agreement on the overlaps
  have hS : ∀ c : ℝ, IsOpen {z : ℂ | |z.re - c| < δ} ∧ IsPreconnected {z : ℂ | |z.re - c| < δ} := fun c => by
    refine ⟨isOpen_lt (by fun_prop) continuous_const, ?_⟩
    have : {z : ℂ | |z.re - c| < δ} = Complex.reLm ⁻¹' (Metric.ball c δ) := by ext u; simp [Real.dist_eq]
    rw [this]; exact ((convex_ball _ _).linear_preimage _).isPreconnected
  have hnear : ∀ c : ℝ, ∀ᶠ y : ℝ in 𝓝 c, |y - c| < δ := fun c => by
    have := Metric.ball_mem_nhds c hδ
    filter_upwards [this] with y hy; rwa [Metric.mem_ball, Real.dist_eq] at hy
  have t1 : DifferentiableOn ℂ (fun z => Wb T β a true (z + Real.pi / 4)) {z | |z.re| < Real.pi / 8 + δ} := by
    refine (h.Wb_diff hβ a true).comp (by fun_prop) fun z hz => ?_
    rw [mem_sig]; simpa using hz
  have t2 : DifferentiableOn ℂ (fun z => Wb T β a false (z + Real.pi / 2)) {z | |z.re + Real.pi / 4| < Real.pi / 8 + δ} := by
    refine (h.Wb_diff hβ a false).comp (by fun_prop) fun z hz => ?_
    rw [mem_sig]
    have : (z + Real.pi / 2 : ℂ).re - Real.pi / 4 = z.re + Real.pi / 4 := by simp; ring
    rwa [this]
  have o1 := eq_of_real (hS (Real.pi / 8)).1 (hS (Real.pi / 8)).2 (x := Real.pi / 8) (t1.mono fun z hz => by
      have := abs_lt.1 (show |z.re - Real.pi / 8| < δ from hz)
      show |z.re| < _; rw [abs_lt]; constructor <;> linarith [this.1, this.2])
    ((h.Wb_diff hβ a false).mono fun z hz => by
      have := abs_lt.1 (show |z.re - Real.pi / 8| < δ from hz)
      rw [mem_sig, abs_lt]; constructor <;> linarith [this.1, this.2]) (by show |_| < δ; simpa using hδ) (by
      filter_upwards [hnear (Real.pi / 8)] with y hy
      have hy' := abs_lt.1 hy
      have e : (y : ℂ) + Real.pi / 4 = ((y + Real.pi / 4 : ℝ) : ℂ) := by push_cast; rfl
      simp only [e]
      rw [r1 y, r0 y]
      · rw [mem_sig, Complex.ofReal_re, abs_lt]; constructor <;> linarith [hy'.1, hy'.2]
      · rw [mem_sig, Complex.ofReal_re, abs_lt]; constructor <;> linarith [hy'.1, hy'.2])
  have o2 := eq_of_real (hS (-(Real.pi / 8))).1 (hS (-(Real.pi / 8))).2 (x := -(Real.pi / 8)) (t1.mono fun z hz => by
      have := abs_lt.1 (show |z.re - -(Real.pi / 8)| < δ from hz)
      show |z.re| < _; rw [abs_lt]; constructor <;> linarith [this.1, this.2])
    (t2.mono fun z hz => by
      have := abs_lt.1 (show |z.re - -(Real.pi / 8)| < δ from hz)
      show |z.re + Real.pi / 4| < Real.pi / 8 + δ; rw [abs_lt]; constructor <;> linarith [this.1, this.2]) (by show |_| < δ; simpa using hδ) (by
      filter_upwards [hnear (-(Real.pi / 8))] with y hy
      have hy' := abs_lt.1 hy
      have e : (y : ℂ) + Real.pi / 4 = ((y + Real.pi / 4 : ℝ) : ℂ) := by push_cast; rfl
      have e' : (y : ℂ) + Real.pi / 2 = ((y + Real.pi / 2 : ℝ) : ℂ) := by push_cast; rfl
      simp only [e, e']
      rw [r1 y, r0 (y + Real.pi / 2), rp]
      · rw [mem_sig, Complex.ofReal_re, abs_lt]; constructor <;> linarith [hy'.1, hy'.2]
      · rw [mem_sig, Complex.ofReal_re, abs_lt]; constructor <;> linarith [hy'.1, hy'.2])
  -- the bounds
  have hm1 : ∀ y : ℝ, 0 ≤ m |y| := fun y => zero_le_one.trans (h.loc.1 _ (abs_nonneg _))
  have b0 : ∀ i, ∀ x ∈ Set.Icc (Real.pi / 8) (3 * Real.pi / 8), ∀ y : ℝ, |y| = |Y i| → ‖Wb T β a false (x + y * I)‖ ≤ A * m |Y i| := fun i x hx y hy => by
    have := h.Wb_le hβ a false (u := x + y * I) (by rw [mem_sig, abs_lt]; simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, zero_mul, sub_zero, add_zero]; constructor <;> linarith [hx.1, hx.2])
    simpa [hy] using this
  have b1 : ∀ i, ∀ x ∈ Set.Icc (-(Real.pi / 8)) (Real.pi / 8), ∀ y : ℝ, |y| = |Y i| → ‖Wb T β a true (x + y * I + Real.pi / 4)‖ ≤ A * m |Y i| := fun i x hx y hy => by
    have := h.Wb_le hβ a true (u := x + y * I + Real.pi / 4) (by
      rw [mem_sig, abs_lt]
      have : (x + y * I + Real.pi / 4 : ℂ).re = x + Real.pi / 4 := by simp
      rw [this]; constructor <;> linarith [hx.1, hx.2])
    simpa [hy] using this
  have hz := coef_zero (G₀ := Wb T β a false) (G₁ := fun z => Wb T β a true (z + Real.pi / 4)) (Y := Y) (m := fun i => A * m |Y i|) (j := j)
    (t1.mono fun z hz => by
      have : z.re ∈ Set.uIcc (-(Real.pi / 8)) (Real.pi / 8) := hz
      rw [Set.uIcc_of_le (by linarith)] at this
      show |z.re| < _; rw [abs_lt]; constructor <;> linarith [this.1, this.2])
    ((h.Wb_diff hβ a false).mono fun z hz => by
      have : z.re ∈ Set.uIcc (Real.pi / 8) (3 * Real.pi / 8) := hz
      rw [Set.uIcc_of_le (by linarith)] at this
      rw [mem_sig, abs_lt]; constructor <;> linarith [this.1, this.2])
    (fun t => o1 (by show |_| < δ; simpa using hδ))
    (fun t => by
      have := o2 (x := (-(Real.pi / 8) : ℝ) + t * I) (by show |_| < δ; simpa using hδ)
      simp only at this ⊢
      rw [this]; congr 1; push_cast; ring) hj
    (fun i x hx => ⟨b1 i x hx _ rfl, b1 i x hx _ (abs_neg (Y i))⟩) (fun i x hx => ⟨b0 i x hx _ rfl, b0 i x hx _ (abs_neg (Y i))⟩) (by
      have hl' := hl.const_mul A
      rw [mul_zero] at hl'
      refine squeeze_zero' (Eventually.of_forall fun i => mul_nonneg (mul_nonneg hA (hm1 _)) (Real.exp_pos _).le) ?_ hl'
      filter_upwards [hY.eventually_ge_atTop 0] with i hi
      rw [abs_of_nonneg hi, mul_assoc]
      have := zero_le_one.trans (h.loc.1 _ hi)
      gcongr)
  have c1 : (∫ x in (-(Real.pi / 8))..(Real.pi / 8), Wb T β a true (x + Real.pi / 4) * Complex.exp (-(4 * j * x * I))) =
      ∫ x in (-(Real.pi / 8))..(Real.pi / 8), Ph C β a x * Complex.exp (-(4 * j * x * I)) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by linarith)] at hx
    have e : (x : ℂ) + Real.pi / 4 = ((x + Real.pi / 4 : ℝ) : ℂ) := by push_cast; rfl
    simp only [e]; rw [r1 x (by rw [mem_sig, Complex.ofReal_re, abs_lt]; constructor <;> linarith [hx.1, hx.2])]
  have c0 : (∫ x in (Real.pi / 8)..(3 * Real.pi / 8), Wb T β a false x * Complex.exp (-(4 * j * x * I))) =
      ∫ x in (Real.pi / 8)..(3 * Real.pi / 8), Ph C β a x * Complex.exp (-(4 * j * x * I)) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by linarith)] at hx
    beta_reduce; rw [r0 x (mem_sig_real hδ hx)]
  beta_reduce at hz
  rw [c1, c0, intervalIntegral.integral_add_adjacent_intervals] at hz
  · exact hz
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- the average, rescaled -/
noncomputable def Qn (C : ℂ → ℂ) (a : ℝ) (n : ℕ) (x : ℝ) : ℂ := ∫ t : ℝ, (Real.exp (-t ^ 2) : ℂ) * C (Real.exp (a + t / (n + 1)) * Complex.exp (x * I))

theorem Ph_Qn (C : ℂ → ℂ) (a : ℝ) (n : ℕ) (x : ℝ) : Ph C (((n : ℝ) + 1) ^ 2) a x = (((n : ℝ) + 1)⁻¹ : ℝ) * Qn C a n x := by
  have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  unfold Ph Qn
  rw [← integral_add_right_eq_self _ a]
  have := Measure.integral_comp_mul_left (fun v : ℝ => (Real.exp (-((n : ℝ) + 1) ^ 2 * v ^ 2) : ℂ) * C (Real.exp (v + a) * Complex.exp (x * I))) ((n : ℝ) + 1)⁻¹
  rw [inv_inv, abs_of_pos h1, Complex.real_smul] at this
  have e : (∫ v : ℝ, (Real.exp (-((n : ℝ) + 1) ^ 2 * (v + a - a) ^ 2) : ℂ) * C (Real.exp (v + a) * Complex.exp (x * I))) =
      ∫ v : ℝ, (Real.exp (-((n : ℝ) + 1) ^ 2 * v ^ 2) : ℂ) * C (Real.exp (v + a) * Complex.exp (x * I)) := by simp only [add_sub_cancel_right]
  rw [e, eq_comm]
  have e2 : (∫ t : ℝ, (Real.exp (-t ^ 2) : ℂ) * C (Real.exp (a + t / (n + 1)) * Complex.exp (x * I))) =
      ∫ t : ℝ, (Real.exp (-((n : ℝ) + 1) ^ 2 * (((n : ℝ) + 1)⁻¹ * t) ^ 2) : ℂ) * C (Real.exp (((n : ℝ) + 1)⁻¹ * t + a) * Complex.exp (x * I)) := by
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    beta_reduce
    rw [show -((n : ℝ) + 1) ^ 2 * (((n : ℝ) + 1)⁻¹ * t) ^ 2 = -t ^ 2 by field_simp, show ((n : ℝ) + 1)⁻¹ * t + a = a + t / (n + 1) by ring]
  rw [e2, this, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ h1.ne', Complex.ofReal_one, one_mul]

theorem Fam.C_exp_le (h : Fam δ N m C T) (a : ℝ) (n : ℕ) (x t : ℝ) :
    ‖(Real.exp (-t ^ 2) : ℂ) * C (Real.exp (a + t / (n + 1)) * Complex.exp (x * I))‖ ≤ 2 * Real.exp (N * |a|) * m 0 * gw 1 0 N t := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hm0 : 0 ≤ m 0 := zero_le_one.trans (h.loc.1 _ le_rfl)
  set v := a + t / (n + 1) with hv
  have hne : (Real.exp v * Complex.exp (x * I) : ℂ) ≠ 0 := by simp
  have hle := h.le hne
  have hno : ‖(Real.exp v * Complex.exp (x * I) : ℂ)‖ = Real.exp v := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  rw [hno, ← Real.exp_mul, ← Real.exp_mul] at hle
  have hvt : |v| ≤ |a| + |t| := by
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < n + 1)]; exact div_le_self (abs_nonneg _) h1
  have hvv := abs_le.1 hvt
  have hN := h.N0
  have a1 : Real.exp (v * N) ≤ Real.exp (N * |a|) * Real.exp (N * |t|) := by rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_; nlinarith
  have a2 : Real.exp (v * -N) ≤ Real.exp (N * |a|) * Real.exp (N * |t|) := by rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_; nlinarith
  have a3 : Real.exp (N * |t|) ≤ Real.exp (N * t) + Real.exp (-N * t) := by
    rcases abs_cases t with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e]
    · linarith [Real.exp_pos (-N * t)]
    · rw [show N * -t = -N * t by ring]; linarith [Real.exp_pos (N * t)]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  calc _ ≤ Real.exp (-t ^ 2) * ((Real.exp (N * |a|) * Real.exp (N * |t|) + Real.exp (N * |a|) * Real.exp (N * |t|)) * m 0) := by gcongr; exact hle.trans (by gcongr)
    _ = 2 * Real.exp (N * |a|) * m 0 * (Real.exp (-t ^ 2) * Real.exp (N * |t|)) := by ring
    _ ≤ 2 * Real.exp (N * |a|) * m 0 * (Real.exp (-t ^ 2) * (Real.exp (N * t) + Real.exp (-N * t))) := by gcongr
    _ = _ := by unfold gw; rw [mul_add, ← Real.exp_add, ← Real.exp_add]; congr 3 <;> ring_nf

theorem Fam.C_cont (h : Fam δ N m C T) : Continuous fun p : ℝ × ℝ => C (Real.exp p.1 * Complex.exp (p.2 * I)) :=
  h.cont.comp_continuous (by fun_prop) fun p => by simp

theorem Fam.Qn_cont (h : Fam δ N m C T) (a : ℝ) (n : ℕ) : Continuous (Qn C a n) := by
  refine continuous_of_dominated (fun x => ?_) (fun x => Eventually.of_forall fun t => h.C_exp_le a n x t) ((gw_int one_pos 0 N).const_mul _) (Eventually.of_forall fun t => ?_)
  · exact (Continuous.mul (by fun_prop) (h.C_cont.comp (by fun_prop : Continuous fun t : ℝ => (a + t / (n + 1), x)))).aestronglyMeasurable
  · exact continuous_const.mul (h.C_cont.comp (by fun_prop : Continuous fun x : ℝ => (a + t / (n + 1), x)))

theorem Fam.Qn_lim (h : Fam δ N m C T) (a x : ℝ) : Tendsto (fun n => Qn C a n x) atTop (𝓝 (Real.sqrt Real.pi * C (Real.exp a * Complex.exp (x * I)))) := by
  have e : (Real.sqrt Real.pi * C (Real.exp a * Complex.exp (x * I)) : ℂ) = ∫ t : ℝ, (Real.exp (-t ^ 2) : ℂ) * C (Real.exp a * Complex.exp (x * I)) := by
    rw [integral_mul_const]; congr 1
    have := integral_gaussian 1
    simp only [neg_mul, one_mul, div_one] at this
    rw [← this, ← integral_complex_ofReal]
  rw [e]
  refine tendsto_integral_of_dominated_convergence (fun t => 2 * Real.exp (N * |a|) * m 0 * gw 1 0 N t) (fun n => ?_) ((gw_int one_pos 0 N).const_mul _)
    (fun n => Eventually.of_forall fun t => h.C_exp_le a n x t) (Eventually.of_forall fun t => ?_)
  · exact (Continuous.mul (by fun_prop) (h.C_cont.comp (by fun_prop : Continuous fun t : ℝ => (a + t / (n + 1), x)))).aestronglyMeasurable
  · refine tendsto_const_nhds.mul ?_
    have h1 : Tendsto (fun n : ℕ => (a + t / ((n : ℝ) + 1), x)) atTop (𝓝 (a, x)) := by
      refine Tendsto.prodMk_nhds ?_ tendsto_const_nhds
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul t
      rw [mul_zero] at this
      have := this.const_add a
      rw [add_zero] at this
      exact this.congr fun n => by ring
    exact (h.C_cont.tendsto (a, x)).comp h1

/-- the Fourier coefficients of `C` on circles vanish -/
theorem Fam.coef (h : Fam δ N m C T) {κ : ℝ} (hsl : Slow κ m) {j : ℤ} (hj : j ≠ 0) (hκ : κ ≤ 4 * |(j : ℝ)|) (a : ℝ) :
    ∫ x in (-(Real.pi / 8))..(3 * Real.pi / 8), C (Real.exp a * Complex.exp (x * I)) * Complex.exp (-(4 * j * x * I)) = 0 := by
  have h0 : ∀ n : ℕ, ∫ x in (-(Real.pi / 8))..(3 * Real.pi / 8), Qn C a n x * Complex.exp (-(4 * j * x * I)) = 0 := by
    intro n
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have e : Ph C (((n : ℝ) + 1) ^ 2) a = fun x => (((n : ℝ) + 1)⁻¹ : ℝ) * Qn C a n x := funext fun x => Ph_Qn C a n x
    have := h.smear_zero (β := ((n : ℝ) + 1) ^ 2) (by positivity) a hsl hj hκ (by rw [e]; exact continuous_const.mul (h.Qn_cont a n))
    rw [e] at this
    simp only [mul_assoc] at this
    rw [intervalIntegral.integral_const_mul] at this
    rcases mul_eq_zero.1 this with h1 | h1
    · exact absurd h1 (by exact_mod_cast (inv_pos.2 hn).ne')
    · simpa only [mul_assoc] using h1
  have hlim : Tendsto (fun n => ∫ x in (-(Real.pi / 8))..(3 * Real.pi / 8), Qn C a n x * Complex.exp (-(4 * j * x * I))) atTop
      (𝓝 (∫ x in (-(Real.pi / 8))..(3 * Real.pi / 8), Real.sqrt Real.pi * C (Real.exp a * Complex.exp (x * I)) * Complex.exp (-(4 * j * x * I)))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => ∫ t, 2 * Real.exp (N * |a|) * m 0 * gw 1 0 N t) (Eventually.of_forall fun n => ?_)
      (Eventually.of_forall fun n => Eventually.of_forall fun x _ => ?_) intervalIntegrable_const (Eventually.of_forall fun x _ => (h.Qn_lim a x).mul_const _)
    · have := h.Qn_cont a n
      exact (Continuous.aestronglyMeasurable (by fun_prop))
    · have e : ‖Complex.exp (-(4 * j * x * I))‖ = 1 := by
        rw [show (-(4 * j * x * I) : ℂ) = ((-(4 * j * x) : ℝ) : ℂ) * I by push_cast; ring]; exact Complex.norm_exp_ofReal_mul_I _
      rw [norm_mul, e, mul_one]
      exact norm_integral_le_of_norm_le ((gw_int one_pos 0 N).const_mul _) (Eventually.of_forall fun t => h.C_exp_le a n x t)
  simp only [h0] at hlim
  have := tendsto_nhds_unique hlim tendsto_const_nhds
  simp only [mul_assoc] at this
  rw [intervalIntegral.integral_const_mul] at this
  rcases mul_eq_zero.1 this with h1 | h1
  · exact absurd h1 (by simp [Real.pi_ne_zero, Real.sqrt_eq_zero', Real.pi_pos])
  · simpa only [mul_assoc] using h1

theorem Fam.expand (h : Fam δ N m C T) (J : ℕ) (hsl : Slow (4 * (J + 1)) m) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    C (r * Complex.exp (θ * I)) = ∑ j ∈ Finset.Icc (-(J : ℤ)) J, (2 / Real.pi : ℝ) *
      (∫ x in (-(Real.pi / 8))..(3 * Real.pi / 8), C (r * Complex.exp (x * I)) * Complex.exp (-(4 * j * x * I))) * Complex.exp (4 * j * θ * I) := by
  have e : Real.exp (Real.log r) = r := Real.exp_log hr
  refine finite_fourier (Ψ := fun x : ℝ => C (r * Complex.exp (x * I))) ?_ (fun x => per_C h.sym r x) J (fun j hj => ?_) θ
  · have := h.C_cont.comp (by fun_prop : Continuous fun x : ℝ => (Real.log r, x))
    simp only [Function.comp_def, e] at this; exact this
  · have hj0 : j ≠ 0 := by rintro rfl; simp at hj; omega
    have := h.coef hsl hj0 (by
      have : (J : ℤ) + 1 ≤ |j| := hj
      have : ((J : ℝ) + 1) ≤ |(j : ℝ)| := by exact_mod_cast this
      linarith) (Real.log r)
    rwa [e] at this

/-- **[Theorem 25.2]** in the coordinate `u` -/
theorem rigidT (hd : 0 < δ) (hd1 : δ < Real.pi / 8) (hN : 0 ≤ N) (hm : LocBdd m) (hc : ContinuousOn C {0}ᶜ) (hs : D4 C) (hE : ExtT δ N m C) :
    (Slow 4 m → Radial C) ∧ ∀ J : ℕ, Slow (4 * (J + 1)) m →
      ∃ c : ℤ → ℝ → ℂ, ∀ r θ : ℝ, 0 < r → C (r * Complex.exp (θ * I)) = ∑ j ∈ Finset.Icc (-(J : ℤ)) J, c j r * Complex.exp (4 * j * θ * I) := by
  choose! T h1 h2 h3 using hE
  have h : Fam δ N m C T := ⟨hd, hd1, hN, hm, hc, hs, h1, h2, h3⟩
  refine ⟨fun hsl p q hp hpq => ?_, fun J hsl => ⟨_, fun r θ hr => h.expand J hsl hr θ⟩⟩
  have hr : 0 < ‖p‖ := norm_pos_iff.2 hp
  have := fun θ => h.expand 0 (by simpa using hsl) hr θ
  simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one] at this
  have e1 := this p.arg; have e2 := this q.arg
  rw [Complex.norm_mul_exp_arg_mul_I] at e1
  rw [hpq, Complex.norm_mul_exp_arg_mul_I, ← hpq] at e2
  rw [e1, e2]

/-- **[Theorem 25.2]** -/
theorem rigid_statement : RigidStatement := fun _ _ _ _ hd hd1 hN hm hc hs hE => rigidT hd hd1 hN hm hc hs (ext_extT hd1 hE)

end Fences.LS
#print axioms Fences.LS.rigid_statement

import Fences.LsQ15

/-! The continuation of the momentum function and its poles. (For [Theorem 27.1].) -/

namespace Fences.LS
open Filter Topology
open Complex (I)
open ComplexConjugate

/-! ### the order of a pole -/

theorem pole_order {a n d : ℂ → ℂ} {w : ℂ} (ha : AnalyticAt ℂ a w) (hn : AnalyticAt ℂ n w) (hd : AnalyticAt ℂ d w) (h0 : d w = 0) (h1 : deriv d w ≠ 0) (h2 : n w ≠ 0) : meromorphicOrderAt (fun u => a u + n u / d u) w = -1 := by
  have hm : MeromorphicAt (fun u => a u + n u / d u) w := ha.meromorphicAt.add (hn.meromorphicAt.div hd.meromorphicAt)
  rw [show (-1 : WithTop ℤ) = ((-1 : ℤ) : WithTop ℤ) from rfl, meromorphicOrderAt_eq_int_iff hm]
  -- `d = (u - w) d₁`
  obtain ⟨d₁, hd1, hdw⟩ : ∃ d₁ : ℂ → ℂ, AnalyticAt ℂ d₁ w ∧ ∀ᶠ u in 𝓝 w, d u = (u - w) * d₁ u := by
    have h3 : 1 ≤ analyticOrderAt d w := by rw [ENat.one_le_iff_ne_zero, hd.analyticOrderAt_ne_zero]; exact h0
    obtain ⟨g, hg, h4⟩ := (natCast_le_analyticOrderAt hd (n := 1)).1 (by exact_mod_cast h3)
    exact ⟨g, hg, h4.mono fun u hu => by rw [hu, pow_one, smul_eq_mul]⟩
  have hd1w : d₁ w ≠ 0 := fun h => h1 (by
    have h5 : HasDerivAt (fun u => (u - w) * d₁ u) (1 * d₁ w + (w - w) * deriv d₁ w) w := ((hasDerivAt_id w).sub_const w).mul hd1.differentiableAt.hasDerivAt
    rw [h, mul_zero, sub_self, zero_mul, add_zero] at h5
    exact (h5.congr_of_eventuallyEq hdw).deriv)
  refine ⟨fun u => (u - w) * a u + n u / d₁ u, ((analyticAt_id.sub analyticAt_const).mul ha).add (hn.div hd1 hd1w), by simp only [sub_self, zero_mul, zero_add]; exact div_ne_zero h2 hd1w, ?_⟩
  have h6 : ∀ᶠ u in 𝓝[≠] w, d₁ u ≠ 0 := (hd1.continuousAt.eventually_ne hd1w).filter_mono nhdsWithin_le_nhds
  filter_upwards [hdw.filter_mono nhdsWithin_le_nhds, h6, self_mem_nhdsWithin] with u hu hu1 hu2
  have hu3 : u - w ≠ 0 := sub_ne_zero.2 hu2
  rw [hu, smul_eq_mul, zpow_neg_one]; field_simp

/-! ### the energies -/

/-- the energy of an eigenvalue -/
noncomputable def om (l : ℂ) : ℂ := I * Complex.log (1 / l)
theorem om_eq {l : ℂ} (h : l.im ≠ 0) : om l = -I * Complex.log l ∧ (om l).re = l.arg ∧ (om l).im = -Real.log ‖l‖ := by
  have harg : l.arg ≠ Real.pi := fun h' => h (Complex.arg_eq_pi_iff.1 h').2
  have e : om l = -I * Complex.log l := by unfold om; rw [one_div, Complex.log_inv _ harg]; ring
  refine ⟨e, ?_, ?_⟩ <;> rw [e] <;> simp [Complex.log_re, Complex.log_im]
theorem om_exp {l : ℂ} (h : l.im ≠ 0) : Complex.exp (I * om l) = l := by
  have h0 : l ≠ 0 := by rintro rfl; simp at h
  rw [(om_eq h).1, show I * (-I * Complex.log l) = -(I * I) * Complex.log l by ring, Complex.I_mul_I, neg_neg, one_mul, Complex.exp_log h0]
theorem om_sq {l : ℂ} (h : l.im ≠ 0) (h1 : ‖l‖ < 1) : (om l ^ 2).im ≠ 0 := by
  obtain ⟨-, a, b⟩ := om_eq h
  have h0 : 0 < ‖l‖ := norm_pos_iff.2 (by rintro rfl; simp at h)
  have hlog : Real.log ‖l‖ < 0 := Real.log_neg h0 h1
  have harg : l.arg ≠ 0 := fun h' => h (Complex.arg_eq_zero_iff.1 h').2
  rw [sq, Complex.mul_im, a, b]
  have : l.arg * -Real.log ‖l‖ + -Real.log ‖l‖ * l.arg = 2 * (l.arg * -Real.log ‖l‖) := by ring
  rw [this]; exact mul_ne_zero two_ne_zero (mul_ne_zero harg (by linarith))
theorem om_ne {l l' : ℂ} (h : 0 < l.im) (h' : l'.im < 0) (h1 : ‖l‖ < 1) (h1' : ‖l'‖ < 1) : om l ^ 2 ≠ om l' ^ 2 := by
  obtain ⟨-, a, b⟩ := om_eq h.ne'; obtain ⟨-, a', b'⟩ := om_eq h'.ne
  have p := Real.log_neg (norm_pos_iff.2 (by rintro rfl; simp at h)) h1
  have p' := Real.log_neg (norm_pos_iff.2 (by rintro rfl; simp at h')) h1'
  have q : 0 < l.arg := lt_of_le_of_ne (Complex.arg_nonneg_iff.2 h.le) fun h2 => h.ne' (Complex.arg_eq_zero_iff.1 h2.symm).2
  have q' : l'.arg < 0 := Complex.arg_neg_iff.2 h'
  intro he
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 he with h2 | h2
  · have := congrArg Complex.re h2; rw [a, a'] at this; linarith
  · have := congrArg Complex.im h2; rw [Complex.neg_im, b, b'] at this; linarith

/-! ### the domain -/

def U0 : Set ℂ := {w | |w.im| < Real.log 2}
/-- the part of the domain that belongs to one half of the strip -/
def Us (h σ : ℝ) : Set ℂ := {w | (0 < σ * w.re ∧ σ * w.re < Real.pi) ∧ (|(Complex.exp (I * w)).re - h ^ 4| < h ^ 5 ∧ h ^ 5 / 2 < σ * (Complex.exp (I * w)).im) ∧ ‖Complex.exp (I * w)‖ < 2}
def La (h σ : ℝ) : Set ℂ := {l | (|l.re - h ^ 4| < h ^ 5 ∧ h ^ 5 / 2 < σ * l.im) ∧ ‖l‖ < 2}

theorem Us_open (h σ : ℝ) : IsOpen (Us h σ) := by
  have c : Continuous fun w : ℂ => Complex.exp (I * w) := by fun_prop
  have o1 : IsOpen {w : ℂ | 0 < σ * w.re ∧ σ * w.re < Real.pi} := (isOpen_lt continuous_const (by fun_prop : Continuous fun w : ℂ => σ * w.re)).inter (isOpen_lt (by fun_prop : Continuous fun w : ℂ => σ * w.re) continuous_const)
  have o2 : IsOpen {w : ℂ | |(Complex.exp (I * w)).re - h ^ 4| < h ^ 5 ∧ h ^ 5 / 2 < σ * (Complex.exp (I * w)).im} :=
    (isOpen_lt (by fun_prop : Continuous fun w : ℂ => |(Complex.exp (I * w)).re - h ^ 4|) continuous_const).inter (isOpen_lt continuous_const (by fun_prop : Continuous fun w : ℂ => σ * (Complex.exp (I * w)).im))
  exact o1.inter (o2.inter (isOpen_lt c.norm continuous_const))

theorem La_im {h σ : ℝ} (h0 : 0 < h) {l : ℂ} (hl : l ∈ La h σ) : 0 < σ * l.im := lt_trans (by positivity) hl.1.2
theorem La_im' {h σ : ℝ} (h0 : 0 < h) {l : ℂ} (hl : l ∈ La h σ) : l.im ≠ 0 := fun h => by have := La_im h0 hl; rw [h, mul_zero] at this; exact lt_irrefl _ this

theorem om_mem {h σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (h0 : 0 < h) {l : ℂ} (hl : l ∈ La h σ) : om l ∈ Us h σ := by
  have hi := La_im h0 hl
  have hi' := La_im' h0 hl
  have he := om_exp hi'
  refine ⟨?_, ?_⟩
  · rw [(om_eq hi').2.1]
    rcases hσ with rfl | rfl
    · rw [one_mul] at hi ⊢
      exact ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.2 hi.le) fun h2 => hi' (Complex.arg_eq_zero_iff.1 h2.symm).2, lt_of_le_of_ne (Complex.arg_le_pi l) fun h2 => hi' (Complex.arg_eq_pi_iff.1 h2).2⟩
    · have h3 : l.im < 0 := by linarith
      have := Complex.arg_neg_iff.2 h3; have := Complex.neg_pi_lt_arg l
      constructor <;> linarith
  · rw [he]; exact hl

theorem Us_image {h σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (h0 : 0 < h) : Us h σ = om '' La h σ := by
  refine Set.Subset.antisymm (fun w hw => ?_) (by rintro _ ⟨l, hl, rfl⟩; exact om_mem hσ h0 hl)
  have hl : Complex.exp (I * w) ∈ La h σ := hw.2
  refine ⟨_, hl, ?_⟩
  rw [(om_eq (La_im' h0 hl)).1, Complex.log_exp]
  · rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  · simp; rcases hσ with rfl | rfl <;> linarith [hw.1.1, hw.1.2, Real.pi_pos]
  · simp; rcases hσ with rfl | rfl <;> linarith [hw.1.1, hw.1.2, Real.pi_pos]

theorem La_conv (h σ : ℝ) : Convex ℝ (La h σ) := by
  have : La h σ = (Complex.reLm ⁻¹' (Metric.ball (h ^ 4) (h ^ 5)) ∩ (σ • Complex.imLm) ⁻¹' (Set.Ioi (h ^ 5 / 2))) ∩ Metric.ball 0 2 := by ext l; simp [La, Real.dist_eq]
  rw [this]; exact (((convex_ball _ _).linear_preimage _).inter ((convex_Ioi _).linear_preimage _)).inter (convex_ball _ _)
theorem Us_conn {h σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (h0 : 0 < h) : IsPreconnected (Us h σ) := by
  rw [Us_image hσ h0]
  refine (La_conv h σ).isPreconnected.image _ fun l hl => ?_
  have hi := La_im' h0 hl
  have hc : ContinuousAt (fun l => -I * Complex.log l) l := continuousAt_const.mul (continuousAt_clog (Or.inr hi))
  refine (hc.congr ?_).continuousWithinAt
  filter_upwards [(isOpen_ne_fun Complex.continuous_im continuous_const).mem_nhds hi] with l' hl'
  exact (om_eq hl').1.symm

theorem U0_open : IsOpen U0 := isOpen_lt (by fun_prop) continuous_const
theorem U0_conn : IsPreconnected U0 := by
  have : U0 = Complex.imLm ⁻¹' (Metric.ball 0 (Real.log 2)) := by ext l; simp [U0, Real.dist_eq]
  rw [this]; exact ((convex_ball _ _).linear_preimage _).isPreconnected

/-- a common point -/
theorem U_meet {h σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (h0 : 0 < h) (h1 : h ≤ 1 / 2) : ∃ w, w ∈ U0 ∧ w ∈ Us h σ := by
  set l : ℂ := ⟨h ^ 4, σ⟩ with hl
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hh4 : h ^ 4 ≤ 1 / 16 := by calc h ^ 4 ≤ (1 / 2) ^ 4 := by gcongr
                                   _ = _ := by norm_num
  have hh5 : h ^ 5 ≤ 1 := pow_le_one₀ h0.le (by linarith)
  have n1 : 1 ≤ ‖l‖ := by
    refine le_trans ?_ (Complex.abs_im_le_norm l)
    simp only [hl]; rcases hσ with rfl | rfl <;> norm_num
  have n2 : ‖l‖ ≤ 17 / 16 := by
    refine (Complex.norm_le_abs_re_add_abs_im l).trans ?_
    simp only [hl]; rw [abs_of_nonneg (by positivity)]; rcases hσ with rfl | rfl <;> norm_num <;> linarith
  have hla : l ∈ La h σ := ⟨⟨by simp only [hl]; rw [sub_self, abs_zero]; positivity, by simp only [hl]; rw [hσ2]; linarith⟩, by linarith⟩
  refine ⟨om l, ?_, om_mem hσ h0 hla⟩
  unfold U0; rw [Set.mem_setOf_eq, (om_eq (La_im' h0 hla)).2.2, abs_neg, abs_of_nonneg (Real.log_nonneg n1)]
  exact Real.log_lt_log (by linarith) (by linarith)

/-- the domain of the continuation -/
def UDm (h : ℝ) : Set ℂ := (U0 ∪ Us h 1) ∪ Us h (-1)
theorem UDm_open (h : ℝ) : IsOpen (UDm h) := (U0_open.union (Us_open h 1)).union (Us_open h (-1))
theorem UDm_conn {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1 / 2) : IsPreconnected (UDm h) := by
  obtain ⟨w, a, b⟩ := U_meet (Or.inl rfl) h0 h1; obtain ⟨w', a', b'⟩ := U_meet (Or.inr rfl) h0 h1
  exact (U0_conn.union w a b (Us_conn (Or.inl rfl) h0)).union w' (Or.inl a') b' (Us_conn (Or.inr rfl) h0)
theorem UDm_real (h x : ℝ) : (x : ℂ) ∈ UDm h := Or.inl (Or.inl (by unfold U0; simp; exact Real.log_pos one_lt_two))
theorem Us_sub {h σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : Us h σ ⊆ UDm h := by
  rcases hσ with rfl | rfl
  · exact fun w hw => Or.inl (Or.inr hw)
  · exact fun w hw => Or.inr hw

theorem exp_norm (w : ℂ) : ‖Complex.exp (I * w)‖ = Real.exp (-w.im) ∧ ‖Complex.exp (-(I * w))‖ = Real.exp w.im := by
  rw [Complex.norm_exp, Complex.norm_exp]; simp

/-- the strip in the variable `λ` -/
theorem La_lz {h σ : ℝ} (h0 : 0 < h) {l : ℂ} (hl : |l.re - h ^ 4| < h ^ 5 ∧ h ^ 5 / 2 < σ * l.im) : ∃ ν ∈ SP σ, l = lz h ν := by
  have h5 : (0 : ℝ) < h ^ 5 := by positivity
  have hhc : (h : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  refine ⟨((h ^ 5 : ℝ) : ℂ)⁻¹ * (l - ((h ^ 4 : ℝ) : ℂ)), ⟨?_, ?_⟩, ?_⟩
  · rw [← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.sub_re, Complex.ofReal_re, abs_mul, abs_of_pos (by positivity), inv_mul_lt_iff₀ h5, mul_one]; exact hl.1
  · rw [← Complex.ofReal_inv, Complex.im_ofReal_mul, Complex.sub_im, Complex.ofReal_im, sub_zero, mul_left_comm, lt_inv_mul_iff₀ h5]; linarith [hl.2]
  · unfold lz; push_cast; field_simp; ring
theorem lz_La {h σ : ℝ} (h0 : 0 < h) {ν : ℂ} (hν : ν ∈ SP σ) : |(lz h ν).re - h ^ 4| < h ^ 5 ∧ h ^ 5 / 2 < σ * (lz h ν).im := by
  have h5 : (0 : ℝ) < h ^ 5 := by positivity
  have e : lz h ν = ((h ^ 4 : ℝ) : ℂ) + ((h ^ 5 : ℝ) : ℂ) * ν := by unfold lz; push_cast; ring
  rw [e, Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.ofReal_re, Complex.ofReal_im, add_sub_cancel_left, zero_add, abs_mul, abs_of_pos h5]
  exact ⟨by nlinarith [hν.1], by nlinarith [hν.2]⟩

end Fences.LS

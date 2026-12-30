import Fences.LsP2

/-! Harnack inequality and continuation for one kernel. (For [Theorem 25.1].) -/

namespace Fences.LS
open Filter Topology MeasureTheory
open Complex (I)

variable {H : ℤ × ℤ → ℝ}

theorem yy_bd {w : ℝ} (h0 : 0 < w) (h1 : w ≤ 1) : w ^ 2 / 2 ≤ 2 - 2 * Real.cos w ∧ 2 - 2 * Real.cos w ≤ w ^ 2 := by
  have h2 := abs_le.1 (Real.cos_bound (x := w) (by rw [abs_of_pos h0]; exact h1))
  rw [abs_of_pos h0] at h2
  have h3 : w ^ 4 ≤ w ^ 2 := pow_le_pow_of_le_one h0.le h1 (by norm_num)
  have h4 := Real.one_sub_sq_div_two_le_cos (x := w)
  constructor <;> nlinarith [h2.1, h2.2]

/-- `sin` against the chord -/
theorem yy_ratio {w w' : ℝ} (h0 : 0 < w) (h : w ≤ w') (h1 : w' ≤ 1) : 2 - 2 * Real.cos w ≤ 2 - 2 * Real.cos w' ∧ (2 - 2 * Real.cos w') / (2 - 2 * Real.cos w) ≤ (w' / w) ^ 2 := by
  have hpi := Real.pi_gt_three
  have e : ∀ x : ℝ, 2 - 2 * Real.cos x = (2 * Real.sin (x / 2)) ^ 2 := fun x => by
    have := Real.cos_sq (x / 2); rw [show 2 * (x / 2) = x by ring] at this
    have := Real.sin_sq_add_cos_sq (x / 2); nlinarith
  have hs : 0 < Real.sin (w / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hs' : 0 < Real.sin (w' / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  constructor
  · have := Real.cos_le_cos_of_nonneg_of_le_pi h0.le (by linarith) h; linarith
  · rw [e, e, ← div_pow, mul_div_mul_left _ _ two_ne_zero]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    have m1 : (0 : ℝ) ∈ Set.Icc 0 Real.pi := ⟨le_rfl, Real.pi_pos.le⟩
    have m2 : w' / 2 ∈ Set.Icc 0 Real.pi := ⟨by linarith, by linarith⟩
    have m3 : 0 ≤ 1 - w / w' := by rw [sub_nonneg]; exact div_le_one_of_le₀ h (by linarith)
    have m4 : 0 ≤ w / w' := div_nonneg h0.le (by linarith)
    have hc := strictConcaveOn_sin_Icc.concaveOn.2 m1 m2 m3 m4 (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.sin_zero] at hc
    have hw' : 0 < w' := by linarith
    rw [show w / w' * (w' / 2) = w / 2 by field_simp] at hc
    rw [div_le_div_iff₀ hs h0]
    rw [div_mul_eq_mul_div, div_le_iff₀ hw'] at hc; linarith

theorem Pk_int {ρ : Measure ℝ} [IsFiniteMeasure ρ] (hl : ∀ᵐ l ∂ρ, -1 < l ∧ l < 1) {y : ℝ} (hy : 0 < y) (hy1 : y ≤ 1) : Integrable (fun l => Pk l y) ρ := by
  have h1 : ρ.restrict (Set.Icc (-1) 1) = ρ := Measure.restrict_eq_self_of_ae_mem (hl.mono fun l h => ⟨h.1.le, h.2.le⟩)
  rw [← h1]
  refine ContinuousOn.integrableOn_compact isCompact_Icc ?_
  unfold Pk
  exact ContinuousOn.div (by fun_prop) (by fun_prop) fun l hl => (Dk_pos hl.1 hl.2 hy hy1).ne'

/-- **the Harnack inequality** -/
theorem Ker.har (hH : Ker H) (k : ℝ) {w w' : ℝ} (h0 : 0 < w) (h : w ≤ w') (h1 : w' ≤ 1) :
    0 ≤ Fk H w k ∧ Fk H w k ≤ (w' / w) ^ 2 * Fk H w' k ∧ Fk H w' k ≤ (w' / w) ^ 2 * Fk H w k := by
  obtain ⟨ρ, hf, hl, hF⟩ := hH.rep k
  have a := yy_bd h0 (h.trans h1); have a' := yy_bd (h0.trans_le h) h1
  obtain ⟨b1, b2⟩ := yy_ratio h0 h h1
  have hy : 0 < 2 - 2 * Real.cos w := lt_of_lt_of_le (by positivity) a.1
  have hy' : 0 < 2 - 2 * Real.cos w' := hy.trans_le b1
  have hy1 : 2 - 2 * Real.cos w' ≤ 1 := a'.2.trans (pow_le_one₀ (by linarith) h1)
  have i := Pk_int hl hy (b1.trans hy1); have i' := Pk_int hl hy' hy1
  have n : 0 ≤ Fk H w k := by rw [hF]; exact integral_nonneg_of_ae (hl.mono fun l hl => Pk_nn hl.1.le hl.2.le hy (b1.trans hy1))
  have n' : 0 ≤ Fk H w' k := by rw [hF]; exact integral_nonneg_of_ae (hl.mono fun l hl => Pk_nn hl.1.le hl.2.le hy' hy1)
  refine ⟨n, le_trans ?_ (mul_le_mul_of_nonneg_right b2 n'), le_trans ?_ (mul_le_mul_of_nonneg_right b2 n)⟩
  · rw [hF, hF, ← integral_const_mul]
    exact integral_mono_ae i (i'.const_mul _) (hl.mono fun l hl => (Pk_har hl.1.le hl.2.le hy b1 hy1).1)
  · rw [hF, hF, ← integral_const_mul]
    exact integral_mono_ae i' (i.const_mul _) (hl.mono fun l hl => (Pk_har hl.1.le hl.2.le hy b1 hy1).2)

/-! ### continuation -/

/-- the constant of the strip -/
noncomputable def s0 (δ : ℝ) : ℝ := Real.cos (Real.pi / 4 + 2 * δ)
noncomputable def Bs (δ Y : ℝ) : ℝ := 8 * Real.exp (2 * Y) / s0 δ ^ 2

variable {δ : ℝ}
theorem s0_pos (h0 : 0 < δ) (h1 : δ < Real.pi / 8) : 0 < s0 δ ∧ s0 δ ≤ 1 :=
  ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩, Real.cos_le_one _⟩
theorem Bs_ge (h0 : 0 < δ) (h1 : δ < Real.pi / 8) {Y : ℝ} (hY : 0 ≤ Y) : 8 ≤ Bs δ Y := by
  obtain ⟨a, b⟩ := s0_pos h0 h1
  have : 1 ≤ Real.exp (2 * Y) := Real.one_le_exp (by linarith)
  unfold Bs; rw [le_div_iff₀ (by positivity)]
  have : s0 δ ^ 2 ≤ 1 := pow_le_one₀ a.le b
  nlinarith

theorem mobius {t s q H : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hsq : s ^ 2 + q ^ 2 = 1) (hH : 1 ≤ H) (ht : |t| ≤ 1) :
    s ^ 4 / 16 ≤ (1 + t * (q * H)) ^ 2 + t ^ 2 * (s ^ 2 * (H ^ 2 - 1)) := by
  have e : (1 + t * (q * H)) ^ 2 + t ^ 2 * (s ^ 2 * (H ^ 2 - 1)) = (t * H + q) ^ 2 + s ^ 2 * (1 - t ^ 2) := by linear_combination (t ^ 2 * H ^ 2 - 1) * hsq
  rw [e]
  have hq : |q| ≤ 1 := by rw [← sq_le_one_iff_abs_le_one]; nlinarith
  have hq2 : s ^ 2 / 2 ≤ 1 - |q| := by have : |q| ^ 2 = q ^ 2 := sq_abs q; nlinarith [abs_nonneg q]
  have ht2 : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
  have ha := abs_nonneg t
  rcases le_total ((1 + |q|) / 2) |t| with h | h
  · have h1 : |t| ≤ |t * H| := by rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ H)]; nlinarith
    have h2 : |t * H| - |q| ≤ |t * H + q| := by have := abs_sub_abs_le_abs_sub (t * H) (-q); rwa [abs_neg, sub_neg_eq_add] at this
    have h3 : s ^ 2 / 4 ≤ |t * H + q| := by linarith
    have h4 : (s ^ 2 / 4) ^ 2 ≤ (t * H + q) ^ 2 := by rw [← sq_abs (t * H + q)]; exact pow_le_pow_left₀ (by positivity) h3 2
    have h5 : 0 ≤ s ^ 2 * (1 - t ^ 2) := mul_nonneg (sq_nonneg _) (by rw [ht2]; nlinarith)
    nlinarith
  · have h1 : s ^ 2 / 4 ≤ 1 - t ^ 2 := by rw [ht2]; nlinarith
    have h2 : s ^ 2 * (s ^ 2 / 4) ≤ s ^ 2 * (1 - t ^ 2) := by gcongr
    nlinarith [sq_nonneg (t * H + q), sq_nonneg (s ^ 2)]

theorem strip_low (h0 : 0 < δ) (h1 : δ < Real.pi / 8) {u : ℂ} (hu : u ∈ Sig δ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : a + b ≤ Bs δ |u.im| * ‖(a : ℂ) + b * Complex.cot u ^ 2‖ := by
  rcases (add_nonneg ha hb).eq_or_lt with h | hab
  · have : 0 ≤ Bs δ |u.im| := (by norm_num : (0 : ℝ) ≤ 8).trans (Bs_ge h0 h1 (abs_nonneg _))
    rw [← h]; positivity
  obtain ⟨p1, p2⟩ := s0_pos h0 h1
  have hs := sin_ne h1 hu
  set x := u.re; set y := u.im
  have hx := abs_lt.1 (mem_sig.1 hu)
  set s := Real.sin (2 * x) with hsd
  have hss : s0 δ ≤ s := by
    rw [hsd, ← Real.cos_pi_div_two_sub, ← Real.cos_abs]; unfold s0
    refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) ?_
    rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
  set t := (b - a) / (a + b) with ht
  have ht1 : |t| ≤ 1 := by rw [ht, abs_div, abs_of_pos hab, div_le_one hab, abs_le]; constructor <;> linarith
  have hm := mobius (t := t) (s := s) (q := Real.cos (2 * x)) (H := Real.cosh (2 * y)) (p1.le.trans hss) (Real.sin_le_one _) (Real.sin_sq_add_cos_sq _) (Real.one_le_cosh _) ht1
  have hc : Complex.cos (2 * u) = ⟨Real.cos (2 * x) * Real.cosh (2 * y), -(Real.sin (2 * x) * Real.sinh (2 * y))⟩ := by
    have : 2 * u = ((2 * x : ℝ) : ℂ) + ((2 * y : ℝ) : ℂ) * I := by apply Complex.ext <;> simp [x, y]
    rw [this, Complex.cos_add_mul_I]
    apply Complex.ext <;> simp [← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, -Complex.ofReal_mul]
  have hn : s ^ 2 / 4 ≤ ‖1 + (t : ℂ) * Complex.cos (2 * u)‖ := by
    refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
    rw [Complex.sq_norm, Complex.normSq_apply, hc]
    simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    have h2 : Real.sinh (2 * y) ^ 2 = Real.cosh (2 * y) ^ 2 - 1 := by rw [Real.sinh_sq]
    calc (s ^ 2 / 4) ^ 2 = s ^ 4 / 16 := by ring
      _ ≤ _ := hm
      _ = _ := by rw [← h2]; ring
  -- multiply by `sin²`
  have e : ((a : ℂ) + b * Complex.cot u ^ 2) * Complex.sin u ^ 2 = (a + b) / 2 * (1 + (t : ℂ) * Complex.cos (2 * u)) := by
    rw [Complex.cot_eq_cos_div_sin, Complex.cos_two_mul]
    have h3 := Complex.sin_sq_add_cos_sq u
    have h4 : (a : ℂ) + b ≠ 0 := by exact_mod_cast hab.ne'
    have h5 : ((a : ℂ) + b * (Complex.cos u / Complex.sin u) ^ 2) * Complex.sin u ^ 2 = a * Complex.sin u ^ 2 + b * Complex.cos u ^ 2 := by field_simp
    rw [h5, ht]; push_cast; field_simp; linear_combination (2 * a) * h3
  have hsn : ‖Complex.sin u‖ ≤ Real.exp |y| := by
    have h6 : ‖Complex.sin u‖ ^ 2 ≤ Real.cosh y ^ 2 := by
      have : u = (x : ℂ) + (y : ℂ) * I := by apply Complex.ext <;> simp [x, y]
      rw [this, Complex.sin_add_mul_I, Complex.sq_norm, Complex.normSq_apply]
      simp [← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, -Complex.ofReal_mul]
      nlinarith [Real.sin_sq_add_cos_sq x, Real.sinh_sq y, Real.cosh_pos y, sq_nonneg (Real.cos x)]
    refine (abs_le_of_sq_le_sq' h6 (Real.cosh_pos _).le).2.trans ?_
    rw [← Real.cosh_abs, Real.cosh_eq]
    have := Real.exp_le_exp.2 (show -|y| ≤ |y| by linarith [abs_nonneg y]); linarith
  have hsn2 : ‖Complex.sin u‖ ^ 2 ≤ Real.exp (2 * |y|) := by
    calc _ ≤ Real.exp |y| ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hsn 2
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  have h7 := congrArg norm e
  rw [norm_mul, norm_pow, norm_mul, show ((a : ℂ) + b) / 2 = (((a + b) / 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h7
  have h8 : (a + b) * s0 δ ^ 2 / 8 ≤ ‖(a : ℂ) + b * Complex.cot u ^ 2‖ * Real.exp (2 * |y|) := by
    calc (a + b) * s0 δ ^ 2 / 8 ≤ (a + b) * s ^ 2 / 8 := by gcongr
      _ = (a + b) / 2 * (s ^ 2 / 4) := by ring
      _ ≤ (a + b) / 2 * ‖1 + (t : ℂ) * Complex.cos (2 * u)‖ := by gcongr
      _ = _ := h7.symm
      _ ≤ _ := by gcongr
  unfold Bs
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith

/-- the complex kernel against the real one -/
theorem Dk_low (h0 : 0 < δ) (h1 : δ < Real.pi / 8) {u : ℂ} (hu : u ∈ Sig δ) {τ l y₁ : ℝ} {Y : ℂ} (hτ : 0 < τ) (hτ1 : τ * (‖Complex.cot u ^ 2‖ + 1) ≤ 1)
    (hY : ‖Y - τ * Complex.cot u ^ 2‖ ≤ τ / (2 * Bs δ |u.im|)) (hy0 : 0 < y₁) (hy1 : y₁ ≤ τ) (hl0 : -1 < l) (hl1 : l < 1) :
    (1 - l) ^ 2 + l * y₁ ≤ 2 * Bs δ |u.im| * ‖Dk l Y‖ := by
  have hB := Bs_ge h0 h1 (abs_nonneg u.im)
  set B := Bs δ |u.im|
  have hB0 : 0 < B := by linarith
  rcases le_or_gt 0 l with hl | hl
  · have h2 := strip_low h0 h1 hu (sq_nonneg (1 - l)) (mul_nonneg hl hτ.le)
    have e : Dk l Y = (((1 - l) ^ 2 : ℝ) + ((l * τ : ℝ) : ℂ) * Complex.cot u ^ 2) + l * (Y - τ * Complex.cot u ^ 2) := by unfold Dk; push_cast; ring
    have h3 : ‖(((1 - l) ^ 2 : ℝ) : ℂ) + ((l * τ : ℝ) : ℂ) * Complex.cot u ^ 2‖ ≤ ‖Dk l Y‖ + l * (τ / (2 * B)) := by
      have h4 := norm_sub_le (Dk l Y) (l * (Y - τ * Complex.cot u ^ 2))
      rw [e, add_sub_cancel_right, ← e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hl] at h4
      exact h4.trans (by gcongr)
    have h5 : (1 - l) ^ 2 + l * τ ≤ B * ‖Dk l Y‖ + l * τ / 2 := by
      calc _ ≤ B * _ := h2
        _ ≤ B * (‖Dk l Y‖ + l * (τ / (2 * B))) := by gcongr
        _ = _ := by field_simp
    have h6 : l * y₁ ≤ l * τ := by gcongr
    nlinarith [sq_nonneg (1 - l)]
  · have hYn : ‖Y‖ ≤ 1 := by
      have h2 := norm_add_le (Y - τ * Complex.cot u ^ 2) (τ * Complex.cot u ^ 2)
      rw [sub_add_cancel, norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ.le] at h2
      have h3 : τ / (2 * B) ≤ τ := div_le_self hτ.le (by linarith)
      linarith
    have h3 : (1 - l) ^ 2 ≤ ‖Dk l Y‖ + (-l) := by
      have h4 := norm_sub_le (Dk l Y) (l * Y)
      have e : Dk l Y - l * Y = (((1 - l) ^ 2 : ℝ) : ℂ) := by unfold Dk; push_cast; ring
      rw [e, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), norm_mul, Complex.norm_real, Real.norm_of_nonpos hl.le] at h4
      nlinarith
    have h7 : (1 - l) ^ 2 ≤ 4 / 3 * ‖Dk l Y‖ := by nlinarith [sq_nonneg (1 + l)]
    have h8 : 4 / 3 * ‖Dk l Y‖ ≤ 2 * B * ‖Dk l Y‖ := by gcongr; linarith
    nlinarith

/-- on the rectangles `sin` is bounded below, and `cot` is bounded -/
theorem cot_bd (h0 : 0 < δ) (h1 : δ < Real.pi / 8) (R : ℕ) : ∃ M : ℝ, 0 < M ∧ ∀ u ∈ Rec δ R, ‖Complex.cot u‖ ≤ M := by
  have hsub : closure (Rec δ R) ⊆ Sig δ := by
    intro u hu
    have hcl : closure (Rec δ R) ⊆ {u : ℂ | |u.re - Real.pi / 4| ≤ Real.pi / 8 + δ - δ / (R + 1)} :=
      closure_minimal (fun u hu => hu.1.le) (isClosed_le (by fun_prop) continuous_const)
    have h2 : 0 < δ / (R + 1 : ℝ) := by positivity
    have h3 : |u.re - Real.pi / 4| ≤ Real.pi / 8 + δ - δ / (R + 1) := hcl hu
    rw [mem_sig]; linarith
  have hb : Bornology.IsBounded (Rec δ R) := by
    refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨2 + (R + 1), fun u hu => ?_⟩
    have h2 := sig_re h1 (rec_sub h0 R hu)
    rw [mem_closedBall_zero_iff]
    have h3 := Complex.norm_le_abs_re_add_abs_im u
    have h4 := hu.2; have := Real.pi_lt_d2
    rw [abs_of_pos h2.1] at h3; linarith [h2.2]
  have hc : IsCompact (closure (Rec δ R)) := hb.isCompact_closure
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuousOn ((cot_diff h1).continuousOn.mono hsub)
  exact ⟨max M 1, by positivity, fun u hu => (hM u (subset_closure hu)).trans (le_max_left _ _)⟩

/-- **the continuation** -/
theorem Ker.cont (h0 : 0 < δ) (h1 : δ < Real.pi / 8) (R : ℕ) : ∃ κ₀ > 0, ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∀ {H : ℤ × ℤ → ℝ}, Ker H → ∀ k : ℝ, ∃ T : ℂ → ℂ, DifferentiableOn ℂ T (Rec δ R) ∧
    (∀ x : ℝ, (x : ℂ) ∈ Rec δ R → T x = Fk H (κ * Real.cot x) k) ∧ ∀ u ∈ Rec δ R, ‖T u‖ ≤ 2 * Bs δ |u.im| * Fk H κ k := by
  obtain ⟨M, hM0, hM⟩ := cot_bd h0 h1 R
  have hBb : ∀ u ∈ Rec δ R, Bs δ |u.im| ≤ Bs δ (R + 1) := fun u hu => by
    have := (s0_pos h0 h1).1; have := hu.2; unfold Bs; gcongr
  set B₁ := Bs δ (R + 1) with hB₁
  have hB₁8 : 8 ≤ B₁ := Bs_ge h0 h1 (by positivity)
  refine ⟨min 1 (min (1 / M) (min (1 / (M + 1)) (1 / (M ^ 2 * (2 * B₁ + 1))))), by positivity, fun κ hκ hκ0 H hH k => ?_⟩
  have k1 : κ ≤ 1 := hκ0.trans (min_le_left _ _)
  have k2 : κ * M ≤ 1 := by rw [← le_div_iff₀ hM0]; exact hκ0.trans ((min_le_right _ _).trans (min_le_left _ _))
  have k3 : κ * (M + 1) ≤ 1 := by rw [← le_div_iff₀ (by positivity)]; exact hκ0.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have k4 : κ * (M ^ 2 * (2 * B₁ + 1)) ≤ 1 := by rw [← le_div_iff₀ (by positivity)]; exact hκ0.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨ρ, hf, hl, hF⟩ := hH.rep k
  set y₁ := 2 - 2 * Real.cos κ with hy₁
  obtain ⟨a1, a2⟩ := yy_bd hκ k1
  have hy0 : 0 < y₁ := lt_of_lt_of_le (by positivity) a1
  have hy1 : y₁ ≤ 1 := a2.trans (pow_le_one₀ hκ.le k1)
  let Y : ℂ → ℂ := fun u => 2 - 2 * Complex.cos (κ * Complex.cot u)
  -- the kernel
  have hlow : ∀ u ∈ Rec δ R, ∀ l : ℝ, -1 < l → l < 1 → (1 - l) ^ 2 + l * y₁ ≤ 2 * Bs δ |u.im| * ‖Dk l (Y u)‖ := fun u hu l hl0 hl1 => by
    have huS := rec_sub h0 R hu
    have hcM := hM u hu
    refine Dk_low h0 h1 huS (τ := κ ^ 2) (by positivity) ?_ ?_ hy0 a2 hl0 hl1
    · rw [norm_pow]
      calc κ ^ 2 * (‖Complex.cot u‖ ^ 2 + 1) ≤ κ ^ 2 * (M ^ 2 + 1) := by gcongr
        _ ≤ (κ * (M + 1)) ^ 2 := by rw [mul_pow]; gcongr; nlinarith
        _ ≤ 1 := pow_le_one₀ (by positivity) k3
    · have hwn : ‖(κ : ℂ) * Complex.cot u‖ ≤ κ * M := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hκ.le]; gcongr
      have h2 := Complex.cos_bound (hwn.trans k2)
      have e : Y u - ((κ ^ 2 : ℝ) : ℂ) * Complex.cot u ^ 2 = -2 * (Complex.cos (κ * Complex.cot u) - (1 - (κ * Complex.cot u) ^ 2 / 2)) := by simp only [Y]; push_cast; ring
      rw [e, norm_mul, show ‖(-2 : ℂ)‖ = 2 by simp]
      have hB8 := Bs_ge h0 h1 (abs_nonneg u.im)
      rw [le_div_iff₀ (by positivity)]
      have h5 : κ * M ^ 2 * (2 * B₁) ≤ 1 := by nlinarith [mul_nonneg hκ.le (sq_nonneg M)]
      have h6 : κ * M ^ 2 ≤ 1 := by nlinarith [mul_nonneg hκ.le (sq_nonneg M)]
      calc 2 * ‖Complex.cos (κ * Complex.cot u) - (1 - (κ * Complex.cot u) ^ 2 / 2)‖ * (2 * Bs δ |u.im|)
          ≤ 2 * ((κ * M) ^ 4 * (5 / 96)) * (2 * B₁) := by
            gcongr
            · exact h2.trans (by gcongr)
            · exact hBb u hu
        _ = (κ * M) ^ 4 * (2 * B₁) * (5 / 48) := by ring
        _ = κ ^ 2 * ((κ * M ^ 2) * (κ * M ^ 2 * (2 * B₁))) * (5 / 48) := by ring
        _ ≤ κ ^ 2 * (1 * 1) * (5 / 48) := by gcongr
        _ ≤ κ ^ 2 := by nlinarith [sq_nonneg κ]
  have hD0 : ∀ u ∈ Rec δ R, ∀ l : ℝ, -1 < l → l < 1 → Dk l (Y u) ≠ 0 := fun u hu l hl0 hl1 h => by
    have h2 := hlow u hu l hl0 hl1; rw [h, norm_zero, mul_zero] at h2
    exact absurd h2 (not_le.2 (Dk_pos hl0.le hl1.le hy0 hy1))
  classical
  let F : ℝ → ℂ → ℂ := fun l u => if -1 < l ∧ l < 1 then ((1 - l ^ 2 : ℝ) : ℂ) / Dk l (Y u) else 0
  have hFb : ∀ u ∈ Rec δ R, ∀ l, ‖F l u‖ ≤ 2 * Bs δ |u.im| * (if -1 < l ∧ l < 1 then Pk l y₁ else 0) := fun u hu l => by
    by_cases hc : -1 < l ∧ l < 1
    · simp only [F]; rw [ite_eq_left hc, ite_eq_left hc]
      have hn : 0 ≤ 1 - l ^ 2 := by nlinarith [hc.1, hc.2]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hn]; unfold Pk
      have d1 := Dk_pos hc.1.le hc.2.le hy0 hy1
      rw [← mul_div_assoc, div_le_div_iff₀ (norm_pos_iff.2 (hD0 u hu l hc.1 hc.2)) d1]
      calc _ ≤ (1 - l ^ 2) * (2 * Bs δ |u.im| * ‖Dk l (Y u)‖) := mul_le_mul_of_nonneg_left (hlow u hu l hc.1 hc.2) hn
        _ = _ := by ring
    · simp only [F]; rw [ite_eq_right hc, ite_eq_right hc]; simp
  have hIi : Integrable (fun l => if -1 < l ∧ l < 1 then Pk l y₁ else 0) ρ := (Pk_int hl hy0 hy1).congr (hl.mono fun l h => (ite_eq_left h).symm)
  have hP0 : ∀ l, 0 ≤ (if -1 < l ∧ l < 1 then Pk l y₁ else 0) := fun l => by split_ifs with h; exacts [Pk_nn h.1.le h.2.le hy0 hy1, le_rfl]
  refine ⟨fun u => ∫ l, F l u ∂ρ, ?_, fun x hx => ?_, fun u hu => ?_⟩
  · refine holo_integral (rec_open δ R) (fun u hu => ?_) (fun l => ?_) fun u hu => ⟨1, one_pos, fun l => 2 * B₁ * (if -1 < l ∧ l < 1 then Pk l y₁ else 0), hIi.const_mul _, fun l v _ hv => ?_⟩
    · refine Measurable.aestronglyMeasurable ?_
      refine Measurable.ite (measurableSet_Ioo (a := (-1 : ℝ)) (b := 1)) ?_ measurable_const
      unfold Dk; fun_prop
    · by_cases hc : -1 < l ∧ l < 1
      · simp only [F, ite_eq_left hc]
        have hYd : DifferentiableOn ℂ Y (Rec δ R) := by
          have := (cot_diff h1).mono (rec_sub h0 R)
          exact (((this.const_mul (κ : ℂ)).ccos).const_mul 2).const_sub 2
        refine DifferentiableOn.div (differentiableOn_const _) ?_ fun u hu => hD0 u hu l hc.1 hc.2
        unfold Dk; exact (hYd.const_mul _).const_add _
      · simp only [F, ite_eq_right hc]; exact differentiableOn_const _
    · refine (hFb v hv l).trans ?_
      exact mul_le_mul_of_nonneg_right (by linarith [hBb v hv]) (hP0 l)
  · rw [hF, ← integral_complex_ofReal]
    refine integral_congr_ae (hl.mono fun l h => ?_)
    simp only [F, ite_eq_left h, Y, Dk, Pk]; push_cast; rfl
  · refine (norm_integral_le_of_norm_le (hIi.const_mul _) (ae_of_all _ (hFb u hu))).trans (le_of_eq ?_)
    rw [integral_const_mul, hF]; congr 1
    exact integral_congr_ae (hl.mono fun l h => ite_eq_left h)

end Fences.LS

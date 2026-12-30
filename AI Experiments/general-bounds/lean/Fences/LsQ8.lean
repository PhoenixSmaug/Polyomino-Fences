import Fences.LsQ7

/-! The zeros of the scalar function, and the numerator. (For [Theorem 27.1].) -/

namespace Fences.LS
open Filter Topology
open Complex (I)

variable {K z k : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- the centre `± i √2` -/
noncomputable def cc (σ : ℝ) : ℂ := ((σ * Real.sqrt 2 : ℝ) : ℂ) * I
theorem cc_sq {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : cc σ ^ 2 = -2 := by
  have h : (σ * Real.sqrt 2) ^ 2 = 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; rcases hσ with rfl | rfl <;> norm_num
  unfold cc; rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, h]; push_cast; ring
theorem s2_bd : 1.414 ≤ Real.sqrt 2 ∧ Real.sqrt 2 ≤ 1.415 := ⟨Real.le_sqrt_of_sq_le (by norm_num), by rw [Real.sqrt_le_left (by norm_num)]; norm_num⟩
theorem cc_norm {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : ‖cc σ‖ = Real.sqrt 2 := by
  unfold cc; rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
  rcases hσ with rfl | rfl <;> simp

theorem cc_ball {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {ν : ℂ} (h : ‖ν - cc σ‖ ≤ 3 / 8) : ν ∈ SP σ ∧ 1 ≤ ‖ν‖ ∧ ‖ν‖ ≤ 9 / 5 ∧ 12 / 5 ≤ ‖ν + cc σ‖ := by
  obtain ⟨a, b⟩ := s2_bd
  have hc := cc_norm hσ
  have h1 := (Complex.abs_re_le_norm (ν - cc σ)).trans h; have h2 := (Complex.abs_im_le_norm (ν - cc σ)).trans h
  have e1 : (cc σ).re = 0 := by simp [cc]
  have e2 : (cc σ).im = σ * Real.sqrt 2 := by simp [cc]
  rw [Complex.sub_re, e1, sub_zero] at h1; rw [Complex.sub_im, e2] at h2
  have h2 := abs_le.1 h2
  refine ⟨⟨by linarith, ?_⟩, ?_, ?_, ?_⟩
  · rcases hσ with rfl | rfl <;> linarith
  · have := norm_sub_norm_le (cc σ) ν; rw [norm_sub_rev, hc] at this; linarith
  · have := norm_sub_norm_le ν (cc σ); rw [hc] at this; linarith
  · have h3 : ν + cc σ = 2 * cc σ + (ν - cc σ) := by ring
    have h4 := norm_sub_norm_le (2 * cc σ) (-(ν - cc σ))
    rw [sub_neg_eq_add, ← h3, norm_neg, norm_mul, hc] at h4; simp only [Complex.norm_ofNat] at h4; linarith

/-- the limit function `1 + 2/ν²` -/
theorem pp_low {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {ν : ℂ} (h : ‖ν - cc σ‖ ≤ 3 / 8) : ‖ν - cc σ‖ / 2 ≤ ‖1 + 2 / ν ^ 2‖ := by
  obtain ⟨-, a, b, c⟩ := cc_ball hσ h
  have h0 : ν ≠ 0 := norm_pos_iff.1 (by linarith)
  have e : 1 + 2 / ν ^ 2 = (ν - cc σ) * (ν + cc σ) / ν ^ 2 := by
    have : (ν - cc σ) * (ν + cc σ) = ν ^ 2 + 2 := by linear_combination -(cc_sq hσ)
    rw [this]; field_simp
  rw [e, norm_div, norm_mul, norm_pow, le_div_iff₀ (by positivity)]
  have h1 : ‖ν‖ ^ 2 ≤ (9 / 5) ^ 2 := by gcongr
  have h2 := norm_nonneg (ν - cc σ)
  calc _ ≤ ‖ν - cc σ‖ / 2 * (9 / 5) ^ 2 := by gcongr
    _ ≤ ‖ν - cc σ‖ * (12 / 5) := by nlinarith
    _ ≤ _ := by gcongr

theorem alg_x {h ν : ℂ} (hν : ν ≠ 0) (hx : 1 + h * ν ≠ 0) : 2 / ν ^ 2 = 2 / ((1 + h * ν) * ν ^ 2) + 2 * h / ((1 + h * ν) * ν) := by
  generalize hy : 1 + h * ν = y at hx
  have h2 : h * ν = y - 1 := by rw [← hy]; ring
  rw [div_add_div _ _ (mul_ne_zero hx (pow_ne_zero 2 hν)) (mul_ne_zero hx hν), div_eq_div_iff (pow_ne_zero 2 hν) (mul_ne_zero (mul_ne_zero hx (pow_ne_zero 2 hν)) (mul_ne_zero hx hν))]
  linear_combination (-(2 * y * ν ^ 3)) * h2

theorem zeros (hK : 1 ≤ K) : ∃ C : ℝ, 4 ≤ C ∧ ∀ h : ℝ, 0 < h → h * C ≤ 1 → ∀ (z k : ℝ), z = h ^ 2 → ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] (D : Dat E K z k), ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
    (∀ ν : ℂ, Strip ν → Rgl D.Tc (lz h ν)) ∧ (∃ ν, ‖ν - cc σ‖ ≤ 1 / 4 ∧ D.D0 (lz h ν) = 0) ∧
    ∀ ν, ‖ν - cc σ‖ ≤ 1 / 4 → D.D0 (lz h ν) = 0 → ‖ν - cc σ‖ ≤ C * h ∧ deriv D.D0 (lz h ν) ≠ 0 ∧ D.W (D.psi (lz h ν)) ≠ 0 := by
  obtain ⟨Ca, hCa, hreg⟩ := strip_reg hK
  obtain ⟨Cb, hCb, has⟩ := asym hK
  refine ⟨Ca + 32 * (Cb + 8), by linarith, fun h h0 hC z k hz E _ _ _ D σ hσ => ?_⟩
  have c1 : h * Ca ≤ 1 := by nlinarith
  have c2 : h * Cb ≤ 1 := by nlinarith
  have c3 : (Cb + 8) * h ≤ 1 / 32 := by nlinarith
  have hh4 : h ≤ 1 / 4 := by nlinarith
  have reg : ∀ ν, Strip ν → Rgl D.Tc (lz h ν) := fun ν hν => hreg h h0 c1 z k hz D ν hν
  set f : ℂ → ℂ := fun ν => D.D0 (lz h ν) with hf
  have hfd : ∀ ν, Strip ν → DifferentiableAt ℂ f ν := fun ν hν => (D.D0_diff (reg ν hν)).comp ν (lz_diff h ν)
  have heq : ∀ ν, Strip ν → lz h ν • D.psi (lz h ν) - (D.T1 (D.psi (lz h ν)) + D.T2 (D.psi (lz h ν)) + D.T3 (D.psi (lz h ν))) + D.e (D.psi (lz h ν)) • D.T3 D.d = D.T3 D.d := fun ν hν => by
    have h1 := Rs_eq (reg ν hν) (D.T3 D.d)
    rw [D.Tc_app] at h1
    refine Eq.trans ?_ h1; unfold Dat.psi; abel
  -- comparison with the limit
  have hcmp : ∀ ν, ‖ν - cc σ‖ ≤ 3 / 8 → ‖f ν - (1 + 2 / ν ^ 2)‖ ≤ (Cb + 8) * h := fun ν hν => by
    obtain ⟨b1, b2, b3, -⟩ := cc_ball hσ hν
    have hst := SP_strip hσ b1
    have h1 := (has h h0 c2 z k hz D ν hst _ (heq ν hst)).1
    obtain ⟨-, hν0, hx0, -, -⟩ := quot_bd h0 hh4 hst
    obtain ⟨-, s2, -, -, -, -⟩ := strip_bd h0 hh4 hst
    have e : f ν - (1 + 2 / ν ^ 2) = -(D.e (D.psi (lz h ν)) + 2 / ((1 + h * ν) * ν ^ 2)) - 2 * h / ((1 + h * ν) * ν) := by
      simp only [hf, Dat.D0]; rw [alg_x hν0 hx0]; ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    have h2 : ‖2 * (h : ℂ) / ((1 + h * ν) * ν)‖ ≤ 8 * h := by
      rw [norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg h0.le, div_le_iff₀ (by positivity)]; simp only [Complex.norm_ofNat]
      have : 1 / 2 * 1 ≤ ‖1 + (h : ℂ) * ν‖ * ‖ν‖ := by gcongr
      nlinarith
    rw [norm_neg]; linarith
  refine ⟨reg, ?_, fun ν hν h1 => ?_⟩
  · -- existence: the maximum principle for `1/f`
    by_contra hcon; push Not at hcon
    have hne : ∀ ν ∈ Metric.closedBall (cc σ) (1 / 4), f ν ≠ 0 := fun ν hν => hcon ν (by rwa [mem_closedBall_iff_norm] at hν)
    have hst : ∀ ν ∈ Metric.closedBall (cc σ) (1 / 4), Strip ν := fun ν hν => SP_strip hσ (cc_ball hσ (by rw [mem_closedBall_iff_norm] at hν; linarith)).1
    have hd : DiffContOnCl ℂ (fun ν => (f ν)⁻¹) (Metric.ball (cc σ) (1 / 4)) := by
      refine DifferentiableOn.diffContOnCl fun ν hν => ?_
      rw [closure_ball _ (by norm_num)] at hν
      exact ((hfd ν (hst ν hν)).inv (hne ν hν)).differentiableWithinAt
    have hb : ∀ ν ∈ frontier (Metric.ball (cc σ) (1 / 4)), ‖(f ν)⁻¹‖ ≤ 16 := fun ν hν => by
      rw [frontier_ball _ (by norm_num), mem_sphere_iff_norm] at hν
      have a1 := pp_low hσ (ν := ν) (by linarith); have a2 := hcmp ν (by linarith)
      have a3 := norm_sub_norm_le (1 + 2 / ν ^ 2) (f ν); rw [norm_sub_rev] at a3
      rw [_root_.norm_inv, inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have h1 := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hd hb (z := cc σ) (subset_closure (Metric.mem_ball_self (by norm_num)))
    have a2 := hcmp (cc σ) (by rw [sub_self, norm_zero]; norm_num)
    have a4 : 1 + 2 / cc σ ^ 2 = 0 := by rw [cc_sq hσ]; norm_num
    rw [a4, sub_zero] at a2
    have a5 : 0 < ‖f (cc σ)‖ := norm_pos_iff.2 (hne _ (Metric.mem_closedBall_self (by norm_num)))
    rw [_root_.norm_inv, inv_le_comm₀ a5 (by norm_num)] at h1
    linarith
  · have a1 := pp_low hσ (ν := ν) (by linarith); have a2 := hcmp ν (by linarith)
    obtain ⟨b1, b2, b3, -⟩ := cc_ball hσ (ν := ν) (by linarith)
    have hst := SP_strip hσ b1
    have hν0 : ν ≠ 0 := norm_pos_iff.1 (by linarith)
    have h1' : f ν = 0 := h1
    rw [h1', zero_sub, norm_neg] at a2
    refine ⟨by nlinarith, fun hd0 => ?_, fun hW => ?_⟩
    · -- the derivative
      have hfν : HasDerivAt f 0 ν := by
        have h2 := (D.D0_diff (reg ν hst)).hasDerivAt.comp ν (lz_diff h ν).hasDerivAt
        rw [hd0, zero_mul] at h2; exact h2
      have hp : HasDerivAt (fun ν : ℂ => 1 + 2 / ν ^ 2) (-4 / ν ^ 3) ν := by
        have h2 := ((hasDerivAt_pow 2 ν).inv (pow_ne_zero 2 hν0)).const_mul 2 |>.const_add 1
        have e1 : (2 : ℂ) * (-(((2 : ℕ) : ℂ) * ν ^ (2 - 1)) / (ν ^ 2) ^ 2) = -4 / ν ^ 3 := by push_cast; field_simp; norm_num
        rw [← e1]; exact h2
      have hsub : ∀ w, ‖w - ν‖ ≤ 1 / 8 → ‖w - cc σ‖ ≤ 3 / 8 := fun w hw => by
        have := norm_add_le (w - ν) (ν - cc σ); rw [sub_add_sub_cancel] at this; linarith
      have hdc : DiffContOnCl ℂ (fun ν => f ν - (1 + 2 / ν ^ 2)) (Metric.ball ν (1 / 8)) := by
        refine DifferentiableOn.diffContOnCl fun w hw => ?_
        rw [closure_ball _ (by norm_num), mem_closedBall_iff_norm] at hw
        obtain ⟨g1, g2, -, -⟩ := cc_ball hσ (hsub w hw)
        have hw0 : w ≠ 0 := norm_pos_iff.1 (by linarith)
        have hw2 : w ^ 2 ≠ 0 := pow_ne_zero 2 hw0
        have hp2 : DifferentiableAt ℂ (fun ν : ℂ => 1 + 2 / ν ^ 2) w := by fun_prop (disch := assumption)
        exact ((hfd w (SP_strip hσ g1)).sub hp2).differentiableWithinAt
      have h3 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0 : ℝ) < 1 / 8) hdc (C := (Cb + 8) * h) fun w hw => hcmp w (hsub w (by rw [mem_sphere_iff_norm] at hw; exact hw.le))
      have h7 : deriv (fun ν => f ν - (1 + 2 / ν ^ 2)) ν = 0 - -4 / ν ^ 3 := (hfν.sub hp).deriv
      rw [h7, zero_sub, norm_neg, norm_div, norm_neg, norm_pow] at h3
      simp only [Complex.norm_ofNat] at h3
      have h4 : ‖ν‖ ^ 3 ≤ (9 / 5) ^ 3 := by gcongr
      have h5 : (4 : ℝ) / (9 / 5) ^ 3 ≤ 4 / ‖ν‖ ^ 3 := by gcongr
      have h6 : (Cb + 8) * h / (1 / 8) ≤ 1 / 4 := by rw [div_le_iff₀ (by norm_num)]; linarith
      norm_num at h5; linarith
    · -- the functional
      have he : D.e (D.psi (lz h ν)) = 1 := (sub_eq_zero.1 h1).symm
      have h2 := (has h h0 c2 z k hz D ν hst _ (heq ν hst)).2 he (by linarith)
      rw [hW, zero_sub, norm_neg, norm_mul, fph_norm, mul_one, norm_pow, Complex.norm_real, Real.norm_of_nonneg h0.le] at h2
      have h3 : Cb * h ^ 5 ≤ 1 / 32 * h ^ 4 := by
        have : Cb * h ≤ 1 / 32 := by nlinarith
        calc _ = Cb * h * h ^ 4 := by ring
          _ ≤ _ := by gcongr
      nlinarith [pow_pos h0 4]

/-- **the numerator**: from the duality for the state `d` -/
theorem Dat.dual [CompleteSpace E] (D : Dat E K z k) {h : ℝ} (h0 : 0 < h) (hz : z = h ^ 2) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (reg : ∀ ν, Strip ν → Rgl D.Tc (lz h ν)) {U : E} {e' : E →L[ℂ] ℂ} {c : ℂ} (hc : c ≠ 0)
    (hd : ∀ t : ℕ, c * D.W ((D.T ^ t) D.d) = e' ((D.T ^ t) U)) {ν : ℂ} (hν : ν ∈ SP σ) (h1 : D.D0 (lz h ν) = 0) (hW : D.W (D.psi (lz h ν)) ≠ 0) : D.e (Rs D.Tc (lz h ν) U) ≠ 0 := by
  -- the identity on the strip
  let Δ : ℂ → ℂ := fun ν => c * (D.D0 (lz h ν) * D.W (Rs D.Tc (lz h ν) D.d) + D.e (Rs D.Tc (lz h ν) D.d) * D.W (D.psi (lz h ν))) - (D.D0 (lz h ν) * e' (Rs D.Tc (lz h ν) U) + D.e (Rs D.Tc (lz h ν) U) * e' (D.psi (lz h ν)))
  have hRd : ∀ (g : E) (Φ : E →L[ℂ] ℂ) ν, ν ∈ SP σ → DifferentiableAt ℂ (fun ν => Φ (Rs D.Tc (lz h ν) g)) ν := fun g Φ ν hν => by
    have a1 : DifferentiableAt ℂ (fun ν => Rs D.Tc (lz h ν)) ν := (Rs_diff (reg ν (SP_strip hσ hν))).comp ν (lz_diff h ν)
    exact Φ.differentiableAt.comp ν (a1.clm_apply (differentiableAt_const g))
  have hD0 : ∀ ν ∈ SP σ, DifferentiableAt ℂ (fun ν => D.D0 (lz h ν)) ν := fun ν hν => (D.D0_diff (reg ν (SP_strip hσ hν))).comp ν (lz_diff h ν)
  have hΔd : DifferentiableOn ℂ Δ (SP σ) := fun ν hν => by
    refine DifferentiableAt.differentiableWithinAt ?_
    exact ((differentiableAt_const c).mul (((hD0 ν hν).mul (hRd D.d D.W ν hν)).add ((hRd D.d D.e ν hν).mul (hRd (D.T3 D.d) D.W ν hν)))).sub
      (((hD0 ν hν).mul (hRd U e' ν hν)).add ((hRd U D.e ν hν).mul (hRd (D.T3 D.d) e' ν hν)))
  obtain ⟨ν₁, hν₁, hbig⟩ := SP_big hσ h0 (max ‖D.T‖ ‖D.Tc‖)
  have hev : Δ =ᶠ[𝓝 ν₁] 0 := by
    have h2 : ∀ᶠ ν in 𝓝 ν₁, max ‖D.T‖ ‖D.Tc‖ < ‖lz h ν‖ := continuousAt_const.eventually_lt (lz_cont h).norm.continuousAt hbig
    filter_upwards [h2] with ν hν2
    have r1 := (le_max_left ‖D.T‖ ‖D.Tc‖).trans_lt hν2; have r2 := (le_max_right ‖D.T‖ ‖D.Tc‖).trans_lt hν2
    have s1 := congrArg D.W (D.sherman (reg_big r1) (reg_big r2) D.d); have s2 := congrArg e' (D.sherman (reg_big r1) (reg_big r2) U)
    simp only [map_add, map_smul, smul_eq_mul] at s1 s2
    have s3 : c * D.W (Rs D.T (lz h ν) D.d) = e' (Rs D.T (lz h ν) U) := by
      have t1 := ((Rs_series r1 D.d).mapL D.W).mul_left c; have t2 := (Rs_series r1 U).mapL e'
      refine t1.unique (t2.congr_fun fun t => ?_)
      simp only [Function.comp, map_smul, smul_eq_mul]; rw [← hd]; ring
    simp only [Δ, Pi.zero_apply]; rw [← s1, ← s2, ← s3]; ring
  have hΔ := (hΔd.analyticOnNhd (SP_open σ)).eqOn_zero_of_preconnected_of_eventuallyEq_zero (SP_conv σ).isPreconnected hν₁ hev hν
  simp only [Δ, Pi.zero_apply] at hΔ
  have hst := SP_strip hσ hν
  have hν0 : ν ≠ 0 := by rintro rfl; have := hst.2; simp at this; linarith
  have hl : lz h ν - (z : ℂ) ^ 2 ≠ 0 := by
    have : lz h ν - (z : ℂ) ^ 2 = ((h ^ 5 : ℝ) : ℂ) * ν := by rw [hz]; unfold lz; push_cast; ring
    rw [this]; exact mul_ne_zero (by exact_mod_cast (by positivity : h ^ 5 ≠ 0)) hν0
  rw [h1, zero_mul, zero_mul, zero_add, zero_add, D.Rs_d (reg ν hst) hl, map_smul, smul_eq_mul, D.da.2.1, mul_one] at hΔ
  intro h2
  rw [h2, zero_mul, sub_zero] at hΔ
  exact mul_ne_zero hc (mul_ne_zero (inv_ne_zero hl) hW) hΔ

end Fences.LS

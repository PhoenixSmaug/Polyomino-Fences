import Fences.LsQ6

/-! The operator without one column on the strips, its resolvent, and the scalar function `D₀` whose zeros are the poles. (For [Theorem 27.1].) -/

namespace Fences.LS
open Filter Topology
open Complex (I)

variable {K z k : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- the transfer operator, and the same without the transitions from `d` to at least three cells -/
noncomputable def Dat.T (D : Dat E K z k) : E →L[ℂ] E := D.T1 + D.T2 + D.T3
noncomputable def Dat.Tc (D : Dat E K z k) : E →L[ℂ] E := D.T - D.e.smulRight (D.T3 D.d)
theorem Dat.Tc_app (D : Dat E K z k) (g : E) : D.Tc g = D.T1 g + D.T2 g + D.T3 g - D.e g • D.T3 D.d := by simp [Dat.Tc, Dat.T]

/-! ### the continuity method -/

theorem unit_low [CompleteSpace E] {A : E →L[ℂ] E} (hA : IsUnit A) {C : ℝ} (hC : 0 < C) (h : ∀ g, ‖g‖ ≤ C * ‖A g‖) {B : E →L[ℂ] E} (hB : ‖B - A‖ * C < 1) : IsUnit B := by
  obtain ⟨u, rfl⟩ := hA
  have h1 : ‖((u⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E)‖ ≤ C := ContinuousLinearMap.opNorm_le_bound _ hC.le fun g => by
    refine (h _).trans (le_of_eq ?_)
    rw [← ContinuousLinearMap.mul_apply, u.mul_inv]; rfl
  have e : B = u * (1 - ((u⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) * (u - B)) := by rw [mul_sub, mul_one, ← mul_assoc, u.mul_inv, one_mul, sub_sub_cancel]
  rw [e]
  refine u.isUnit.mul (isUnit_one_sub_of_norm_lt_one ((norm_mul_le _ _).trans_lt ?_))
  rw [norm_sub_rev] at hB
  calc _ ≤ C * ‖(u : E →L[ℂ] E) - B‖ := by gcongr
    _ < 1 := by rw [mul_comm]; exact hB

theorem cont_method [CompleteSpace E] {S : Set ℂ} (hS : IsPreconnected S) (hSo : IsOpen S) {f : ℂ → E →L[ℂ] E} (hf : Continuous f) {C : ℝ} (hC : 0 < C) (h : ∀ ν ∈ S, ∀ g, ‖g‖ ≤ C * ‖f ν g‖) (h0 : ∃ ν ∈ S, IsUnit (f ν)) : ∀ ν ∈ S, IsUnit (f ν) := by
  have ho : IsOpen {ν | IsUnit (f ν)} := Units.isOpen.preimage hf
  refine hS.subset_of_closure_inter_subset ho h0 fun ν ⟨h1, h2⟩ => ?_
  have hd : ∀ᶠ ν' in 𝓝 ν, ‖f ν - f ν'‖ * C < 1 := by
    have : Continuous fun ν' => ‖f ν - f ν'‖ * C := by fun_prop
    exact this.continuousAt.eventually_lt continuousAt_const (by simp)
  obtain ⟨ν', h3, h4⟩ := mem_closure_iff_nhds.1 h1 _ (inter_mem hd (hSo.mem_nhds h2))
  exact unit_low h4 hC (h ν' h3.2) h3.1

/-! ### resolvents -/

/-- the resolvent -/
noncomputable def Rs (A : E →L[ℂ] E) (l : ℂ) : E →L[ℂ] E := Ring.inverse (l • (1 : E →L[ℂ] E) - A)
def Rgl (A : E →L[ℂ] E) (l : ℂ) : Prop := IsUnit (l • (1 : E →L[ℂ] E) - A)

variable {A : E →L[ℂ] E}

theorem Rs_eq {l : ℂ} (h : Rgl A l) (g : E) : l • Rs A l g - A (Rs A l g) = g := by
  have := congrArg (fun B : E →L[ℂ] E => B g) (Ring.mul_inverse_cancel _ h)
  simpa [Rs] using this
theorem Rs_uni {l : ℂ} (h : Rgl A l) {f g : E} (he : l • f - A f = g) : Rs A l g = f := by
  have := congrArg (fun B : E →L[ℂ] E => B f) (Ring.inverse_mul_cancel _ h)
  simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply] at this
  rw [he] at this; exact this

theorem reg_big [CompleteSpace E] {l : ℂ} (h : ‖A‖ < ‖l‖) : Rgl A l := by
  have h0 : l ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt h)
  have e : l • (1 : E →L[ℂ] E) - A = l • (1 - l⁻¹ • A) := by rw [smul_sub, smul_smul, mul_inv_cancel₀ h0, one_smul]
  unfold Rgl; rw [e]
  have h1 : IsUnit (1 - l⁻¹ • A) := isUnit_one_sub_of_norm_lt_one (by
    rw [norm_smul, _root_.norm_inv, inv_mul_lt_iff₀ (norm_pos_iff.2 h0), mul_one]; exact h)
  obtain ⟨u, hu⟩ := h1
  exact ⟨Units.mk0 l h0 • u, by rw [Units.val_smul, hu]; rfl⟩

theorem Rs_diff [CompleteSpace E] {l : ℂ} (h : Rgl A l) : DifferentiableAt ℂ (Rs A) l := by
  obtain ⟨u, hu⟩ := h
  have h1 : DifferentiableAt ℂ (Ring.inverse : (E →L[ℂ] E) → E →L[ℂ] E) (l • (1 : E →L[ℂ] E) - A) := by rw [← hu]; exact differentiableAt_inverse u.isUnit
  exact h1.comp l (by fun_prop)

theorem reg_open [CompleteSpace E] (A : E →L[ℂ] E) : IsOpen {l | Rgl A l} := Units.isOpen.preimage (by fun_prop : Continuous fun l : ℂ => l • (1 : E →L[ℂ] E) - A)

/-- the Neumann series -/
theorem Rs_series [CompleteSpace E] {l : ℂ} (h : ‖A‖ < ‖l‖) (g : E) : HasSum (fun t : ℕ => (l⁻¹) ^ (t + 1) • (A ^ t) g) (Rs A l g) := by
  have h0 : l ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt h)
  have hq : ‖l⁻¹ • A‖ < 1 := by
    rw [norm_smul, _root_.norm_inv, inv_mul_lt_iff₀ (norm_pos_iff.2 h0), mul_one]; exact h
  have hs := (summable_geometric_of_norm_lt_one hq).hasSum
  set B := ∑' n, (l⁻¹ • A) ^ n with hB
  have h1 : (1 - l⁻¹ • A) * B = 1 := by rw [hB]; exact mul_neg_geom_series _ hq
  have h2 : Rs A l g = l⁻¹ • B g := by
    refine Rs_uni (reg_big h) ?_
    have := congrArg (fun X : E →L[ℂ] E => X g) h1
    simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply] at this
    rw [map_smul, smul_smul, mul_inv_cancel₀ h0, one_smul]; exact this
  rw [h2]
  have h3 := (hs.mapL (ContinuousLinearMap.apply ℂ E g)).const_smul l⁻¹
  refine h3.congr_fun fun t => ?_
  simp only [Function.comp, ContinuousLinearMap.apply_apply, smul_pow, ContinuousLinearMap.smul_apply]
  rw [smul_smul, pow_succ']

/-! ### the scalar function -/

namespace Dat
variable (D : Dat E K z k)

/-- the solution with the right side `T_3 d` -/
noncomputable def psi (l : ℂ) : E := Rs D.Tc l (D.T3 D.d)
noncomputable def D0 (l : ℂ) : ℂ := 1 - D.e (D.psi l)

theorem T_eq (g : E) : D.T g = D.Tc g + D.e g • D.T3 D.d := by simp [Dat.Tc]

/-- where both resolvents exist -/
theorem D0_ne {l : ℂ} (h : Rgl D.T l) (hc : Rgl D.Tc l) : D.D0 l ≠ 0 := fun h0 => by
  have h1 : D.e (D.psi l) = 1 := (sub_eq_zero.1 h0).symm
  have h2 : l • D.psi l - D.T (D.psi l) = 0 := by rw [T_eq, h1, one_smul, ← sub_sub, psi, Rs_eq hc, sub_self]
  have h3 := Rs_uni h h2
  rw [map_zero] at h3; rw [← h3, map_zero] at h1; exact zero_ne_one h1

theorem sherman {l : ℂ} (h : Rgl D.T l) (hc : Rgl D.Tc l) (g : E) : D.D0 l • Rs D.T l g = D.D0 l • Rs D.Tc l g + D.e (Rs D.Tc l g) • D.psi l := by
  have h0 := D.D0_ne h hc
  have h1 : Rs D.T l g = Rs D.Tc l g + (D.e (Rs D.Tc l g) / D.D0 l) • D.psi l := by
    refine Rs_uni h ?_
    set u := Rs D.Tc l g with hu
    set q := D.e u / D.D0 l with hq
    have e1 : l • u - D.Tc u = g := Rs_eq hc g
    have e2 : l • D.psi l - D.Tc (D.psi l) = D.T3 D.d := Rs_eq hc _
    have e3 : D.e u + q * D.e (D.psi l) = q := by
      have : D.e u = q * D.D0 l := by rw [hq, div_mul_cancel₀ _ h0]
      rw [this]; unfold D0; ring
    rw [T_eq, map_add, map_add, map_smul, map_smul, smul_eq_mul, e3]
    calc _ = (l • u - D.Tc u) + q • (l • D.psi l - D.Tc (D.psi l)) - q • D.T3 D.d := by module
      _ = g := by rw [e1, e2]; abel
  rw [h1, smul_add, smul_smul, mul_div_cancel₀ _ h0]

theorem Rs_d {l : ℂ} (hc : Rgl D.Tc l) (hl : l - (z : ℂ) ^ 2 ≠ 0) : Rs D.Tc l D.d = (l - (z : ℂ) ^ 2)⁻¹ • D.d := by
  refine Rs_uni hc ?_
  have h1 : D.Tc D.d = ((z : ℂ) ^ 2) • D.d := by
    have a1 := D.t1d D.d; have a2 := D.t2d D.d
    rw [D.da.1] at a1 a2
    rw [Tc_app, a1, a2, D.da.2.1]; module
  rw [map_smul, h1, smul_comm l, ← smul_sub, ← sub_smul, smul_smul, inv_mul_cancel₀ hl, one_smul]

theorem D0_diff [CompleteSpace E] {l : ℂ} (h : Rgl D.Tc l) : DifferentiableAt ℂ D.D0 l := by
  have h1 : DifferentiableAt ℂ D.psi l := (Rs_diff h).clm_apply (differentiableAt_const _)
  exact (differentiableAt_const _).sub (D.e.differentiableAt.comp l h1)

end Dat

/-! ### the strips -/

/-- the two halves of the strip -/
def SP (σ : ℝ) : Set ℂ := {ν | |ν.re| < 1 ∧ 1 / 2 < σ * ν.im}
theorem SP_strip {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {ν : ℂ} (h : ν ∈ SP σ) : Strip ν := by
  refine ⟨h.1, ?_⟩; have := h.2
  rcases hσ with rfl | rfl
  · rw [one_mul] at this; exact this.trans_le (le_abs_self _)
  · rw [neg_one_mul] at this; exact this.trans_le (neg_le_abs _)
theorem SP_open (σ : ℝ) : IsOpen (SP σ) := (isOpen_lt (by fun_prop : Continuous fun ν : ℂ => |ν.re|) continuous_const).inter (isOpen_lt continuous_const (by fun_prop : Continuous fun ν : ℂ => σ * ν.im))
theorem SP_conv (σ : ℝ) : Convex ℝ (SP σ) := by
  have : SP σ = Complex.reLm ⁻¹' (Metric.ball 0 1) ∩ (σ • Complex.imLm) ⁻¹' (Set.Ioi (1 / 2)) := by ext ν; simp [SP, Real.dist_eq]
  rw [this]; exact ((convex_ball _ _).linear_preimage _).inter ((convex_Ioi _).linear_preimage _)

theorem lz_cont (h : ℝ) : Continuous (lz h) := by unfold lz; fun_prop
theorem lz_diff (h : ℝ) : Differentiable ℂ (lz h) := by unfold lz; fun_prop

/-- the points of the strip far away -/
theorem SP_big {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {h : ℝ} (h0 : 0 < h) (B : ℝ) : ∃ ν ∈ SP σ, B < ‖lz h ν‖ := by
  set t := max 1 ((|B| + 1) / h ^ 5) with ht
  have t1 : 1 ≤ t := le_max_left _ _
  have t2 : |B| + 1 ≤ t * h ^ 5 := by rw [← div_le_iff₀ (by positivity)]; exact le_max_right _ _
  refine ⟨((σ * t : ℝ) : ℂ) * I, ⟨by simp, ?_⟩, ?_⟩
  · simp; rcases hσ with rfl | rfl <;> linarith
  · have e : (lz h (((σ * t : ℝ) : ℂ) * I)).im = h ^ 5 * (σ * t) := by
      have : lz h (((σ * t : ℝ) : ℂ) * I) = ((h ^ 4 : ℝ) : ℂ) + ((h ^ 5 * (σ * t) : ℝ) : ℂ) * I := by unfold lz; push_cast; ring
      rw [this]; simp [-Complex.ofReal_mul, -Complex.ofReal_pow]
    have h1 := Complex.abs_im_le_norm (lz h (((σ * t : ℝ) : ℂ) * I))
    have h2 : |σ * t| = t := by rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ t)]; rcases hσ with rfl | rfl <;> simp
    rw [e, abs_mul, h2, abs_of_nonneg (by positivity)] at h1
    linarith [le_abs_self B]

/-- **regularity on the strips** -/
theorem strip_reg (hK : 1 ≤ K) : ∃ C : ℝ, 4 ≤ C ∧ ∀ h : ℝ, 0 < h → h * C ≤ 1 → ∀ (z k : ℝ), z = h ^ 2 → ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] (D : Dat E K z k), ∀ ν : ℂ, Strip ν → Rgl D.Tc (lz h ν) := by
  obtain ⟨C, hC, hap⟩ := apriori hK
  refine ⟨C, hC, fun h h0 h1 z k hz E _ _ _ D ν hν => ?_⟩
  obtain ⟨σ, hσ, hνσ⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ν ∈ SP σ := by
    obtain ⟨a, b⟩ := hν
    rcases abs_cases ν.im with ⟨e, -⟩ | ⟨e, -⟩
    · exact ⟨1, Or.inl rfl, a, by rw [one_mul, ← e]; exact b⟩
    · exact ⟨-1, Or.inr rfl, a, by rw [neg_one_mul, ← e]; exact b⟩
  have hh1 : h ≤ 1 := by nlinarith
  refine cont_method (S := SP σ) (f := fun ν => lz h ν • (1 : E →L[ℂ] E) - D.Tc) (SP_conv σ).isPreconnected (SP_open σ) (by have := lz_cont h; fun_prop) (C := 5 * C / h ^ 6) (by positivity) (fun ν' hν' g => ?_) ?_ ν hνσ
  · set r := (lz h ν' • (1 : E →L[ℂ] E) - D.Tc) g with hr
    have e : lz h ν' • g - (D.T1 g + D.T2 g + D.T3 g) + D.e g • D.T3 D.d = r := by
      rw [hr, ContinuousLinearMap.sub_apply, D.Tc_app]; simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply]; abel
    set ρ := ‖r‖ / h ^ 6 with hρ
    obtain ⟨m1, ma, mb, md, m3⟩ := hap h h0 h1 z k hz D ν' (SP_strip hσ hν') g r ρ (by positivity) (le_of_eq (by rw [hρ]; field_simp)) e
    have hρ0 : 0 ≤ ρ := by positivity
    have k1 : C * h * ρ ≤ C * ρ := by
      have : C * h * ρ ≤ C * 1 * ρ := by gcongr
      linarith
    have k2 : C * h ^ 2 * ρ ≤ C * ρ := by
      have : C * h ^ 2 * ρ ≤ C * 1 * ρ := by gcongr; exact pow_le_one₀ h0.le hh1
      linarith
    have a1 := norm_add_le (D.P1 g + D.Pa g + D.Pb g + D.Pd g) (D.P3 g)
    have a2 := norm_add_le (D.P1 g + D.Pa g + D.Pb g) (D.Pd g)
    have a3 := norm_add_le (D.P1 g + D.Pa g) (D.Pb g)
    have a4 := norm_add_le (D.P1 g) (D.Pa g)
    rw [← D.sm g] at a1
    have e2 : 5 * C / h ^ 6 * ‖r‖ = 5 * (C * ρ) := by rw [hρ]; ring
    rw [e2]; linarith
  · obtain ⟨ν', h2, h3⟩ := SP_big hσ h0 ‖D.Tc‖
    exact ⟨ν', h2, reg_big h3⟩

end Fences.LS

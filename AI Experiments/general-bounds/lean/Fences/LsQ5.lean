import Fences.LsQ4

/-! The a priori estimate for the transfer operator without one column, abstract form. (For [Theorem 27.1].) -/

namespace Fences.LS
open Complex (I)

/-- the properties of the transfer operator `T1 + T2 + T3` that are used; `K` does not depend on `z` and `k`.
`P1, Pa, Pb, Pd, P3`: projections to the states with one cell, pairs in one block with distance `≥ 2`, adjacent pairs, pairs in two blocks, states with at least three cells. -/
structure Dat (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] (K z k : ℝ) where
  (P1 Pa Pb Pd P3 V R T1 T2 T3 : E →L[ℂ] E)
  (d a : E)
  (e W ep VV V2 : E →L[ℂ] ℂ)
  hK : 1 ≤ K
  nP : ‖P1‖ ≤ K ∧ ‖Pa‖ ≤ K ∧ ‖Pb‖ ≤ K ∧ ‖Pd‖ ≤ K ∧ ‖P3‖ ≤ K
  nV : ‖V‖ ≤ K
  nR : ‖R‖ ≤ K
  nT : ‖T1‖ ≤ K * z ∧ ‖T2‖ ≤ K * z ^ 2 ∧ ‖T3‖ ≤ K * z ^ 3
  nd : ‖d‖ ≤ K ∧ ‖a‖ ≤ K ∧ ‖e‖ ≤ K
  nW : ‖W‖ ≤ K ∧ ‖ep‖ ≤ K ∧ ‖VV‖ ≤ K ∧ ‖V2‖ ≤ K
  sm : ∀ g, g = P1 g + Pa g + Pb g + Pd g + P3 g
  t1 : ∀ g, P1 (T1 g) = T1 g ∧ Pa (T1 g) = 0 ∧ Pb (T1 g) = 0 ∧ Pd (T1 g) = 0 ∧ P3 (T1 g) = 0
  t2 : ∀ g, P1 (T2 g) = 0 ∧ P3 (T2 g) = 0
  t3 : ∀ g, P1 (T3 g) = 0 ∧ Pa (T3 g) = 0 ∧ Pb (T3 g) = 0 ∧ Pd (T3 g) = 0 ∧ P3 (T3 g) = T3 g
  t11 : ∀ g, T1 (P1 g) = (z : ℂ) • P1 g
  t1a : ∀ g, T1 (Pa g) = (z : ℂ) • V (Pa g)
  t1b : ∀ g, T1 (Pb g) = (z : ℂ) • V (Pb g)
  t1d : ∀ g, T1 (Pd g) = 0
  t2a : ∀ g, T2 (Pa g) = (z ^ 2 : ℂ) • Pa g - (2 * z ^ 2 : ℂ) • R (Pa g) + T2 (V (Pa g))
  t2b : ∀ g, T2 (Pb g) = (z ^ 2 : ℂ) • Pb g - (2 * z ^ 2 : ℂ) • R (Pb g) + T2 (V (Pb g))
  t2d : ∀ g, T2 (Pd g) = (z ^ 2 : ℂ) • Pd g
  ta1 : ∀ g, Pa (T2 (P1 g)) = 0
  vP : ∀ g, P1 (V g) = V g
  ra : ∀ g, Pd (R (Pa g)) = R (Pa g) ∧ Pa (R (Pa g)) = 0 ∧ Pb (R (Pa g)) = 0
  rb : ∀ g, R (Pb g) = Pb g
  or' : ∀ g, Pa (Pa g) = Pa g ∧ Pa (Pb g) = 0 ∧ Pa (Pd g) = 0 ∧ Pb (Pa g) = 0 ∧ Pb (Pb g) = Pb g ∧ Pb (Pd g) = 0 ∧ Pd (Pa g) = 0 ∧ Pd (Pb g) = 0 ∧ Pd (Pd g) = Pd g
  key : ∀ g, ‖Pa (T2 (T3 (Pd g))) - (z ^ 5 * e g : ℂ) • a‖ ≤ K * z ^ 6 * ‖Pd g‖
  da : Pd d = d ∧ e d = 1 ∧ R a = d ∧ Pa a = a
  eP : ∀ g, e (Pd g) = e g
  ept : ∀ g, ep (T1 g) = z * VV g ∧ ep (P1 g) = ep g
  v1 : ∀ g, VV (P1 g) = ep g ∧ V2 (P1 g) = ep g
  va : ∀ g, V2 (Pa g) = 2 * VV (Pa g) ∧ V2 (Pb g) = 2 * VV (Pb g) ∧ V2 (Pd g) = 0 ∧ VV (Pd g) = 0
  vv : ‖V2 (T3 d) - 2 * VV (T3 d) - z ^ 3 * (VV a + fph k 1)‖ ≤ K * z ^ 4
  ww : ∀ g, ‖W g - VV g - z * V2 g‖ ≤ K * z ^ 2 * ‖g‖
  wd : ‖W d‖ ≤ K * z ^ 3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {K z k : ℝ}

theorem opb {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G] {Φ : F →L[ℂ] G} {C D : ℝ} (h : ‖Φ‖ ≤ C) {g : F} (hg : ‖g‖ ≤ D) : ‖Φ g‖ ≤ C * D :=
  (Φ.le_opNorm g).trans (mul_le_mul h hg (norm_nonneg _) ((norm_nonneg _).trans h))

/-- the components of the equation `(λ - T_c) g = r` -/
theorem Dat.comp (D : Dat E K z k) {l : ℂ} (hz : (z : ℂ) ≠ 0) {g r : E} (h : l • g - (D.T1 g + D.T2 g + D.T3 g) + D.e g • D.T3 D.d = r) :
    (l - z) • D.P1 g = (z : ℂ) • D.V (D.Pa g + D.Pb g) + D.T1 (D.P3 g) + D.P1 r ∧
    (l - z ^ 2) • D.Pa g = D.Pa (D.T2 (D.P3 g)) + D.Pa r ∧
    (l + z ^ 2) • D.Pb g = D.Pb ((z : ℂ)⁻¹ • D.T2 (l • D.P1 g - D.T1 (D.P3 g) - D.P1 r) + D.T2 (D.P3 g) + r) ∧
    (l - z ^ 2) • D.Pd g = -((2 * z ^ 2 : ℂ) • D.R (D.Pa g)) + D.Pd ((z : ℂ)⁻¹ • D.T2 (l • D.P1 g - D.T1 (D.P3 g) - D.P1 r) + D.T2 (D.P3 g) + r) ∧
    l • D.P3 g = D.T3 g - D.e g • D.T3 D.d + D.P3 r := by
  have hg : l • g = D.T1 g + D.T2 g + D.T3 g - D.e g • D.T3 D.d + r := by rw [← h]; abel
  have e1 : D.T1 g = (z : ℂ) • D.P1 g + (z : ℂ) • D.V (D.Pa g) + (z : ℂ) • D.V (D.Pb g) + D.T1 (D.P3 g) := by
    conv_lhs => rw [D.sm g]
    rw [map_add, map_add, map_add, map_add, D.t11, D.t1a, D.t1b, D.t1d, add_zero]
  have e2 : D.T2 g = D.T2 (D.P1 g) + ((z ^ 2 : ℂ) • D.Pa g - (2 * z ^ 2 : ℂ) • D.R (D.Pa g) + D.T2 (D.V (D.Pa g))) + ((z ^ 2 : ℂ) • D.Pb g - (2 * z ^ 2 : ℂ) • D.Pb g + D.T2 (D.V (D.Pb g))) + (z ^ 2 : ℂ) • D.Pd g + D.T2 (D.P3 g) := by
    conv_lhs => rw [D.sm g]
    rw [map_add, map_add, map_add, map_add, D.t2a, D.t2b, D.t2d, D.rb]
  have c1 : (l - z) • D.P1 g = (z : ℂ) • D.V (D.Pa g + D.Pb g) + D.T1 (D.P3 g) + D.P1 r := by
    have := congrArg D.P1 hg
    simp only [map_add, map_sub, map_smul, (D.t1 g).1, (D.t2 g).1, (D.t3 g).1, (D.t3 D.d).1, smul_zero, add_zero, sub_zero] at this
    rw [sub_smul, this, e1, map_add, smul_add]; abel
  -- the pairs that come from single cells
  have c2 : D.T2 (D.P1 g) + D.T2 (D.V (D.Pa g)) + D.T2 (D.V (D.Pb g)) = (z : ℂ)⁻¹ • D.T2 (l • D.P1 g - D.T1 (D.P3 g) - D.P1 r) := by
    have : l • D.P1 g - D.T1 (D.P3 g) - D.P1 r = (z : ℂ) • (D.P1 g + D.V (D.Pa g) + D.V (D.Pb g)) := by
      rw [sub_smul, sub_eq_iff_eq_add] at c1; rw [c1, map_add, smul_add, smul_add, smul_add]; abel
    rw [this, map_smul, smul_smul, inv_mul_cancel₀ hz, one_smul, map_add, map_add]
  have e3 : D.T2 g = (z ^ 2 : ℂ) • D.Pa g - (2 * z ^ 2 : ℂ) • D.R (D.Pa g) - (z ^ 2 : ℂ) • D.Pb g + (z ^ 2 : ℂ) • D.Pd g + ((z : ℂ)⁻¹ • D.T2 (l • D.P1 g - D.T1 (D.P3 g) - D.P1 r) + D.T2 (D.P3 g)) := by
    rw [e2, ← c2, mul_smul, two_smul]; module
  have hv : ∀ v, D.Pa (D.T2 (D.V v)) = 0 := fun v => by rw [← D.vP, D.ta1]
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9⟩ := D.or' g
  refine ⟨c1, ?_, ?_, ?_, ?_⟩
  · have := congrArg D.Pa hg
    simp only [map_add, map_sub, map_smul, (D.t1 g).2.1, (D.t3 g).2.1, (D.t3 D.d).2.1, smul_zero, add_zero, sub_zero, zero_add] at this
    rw [sub_smul, this, e2]
    simp only [map_add, map_sub, map_smul, D.ta1, hv, o1, o2, o3, (D.ra g).2.1, smul_zero]; abel
  · have := congrArg D.Pb hg
    simp only [map_add, map_sub, map_smul, (D.t1 g).2.2.1, (D.t3 g).2.2.1, (D.t3 D.d).2.2.1, smul_zero, add_zero, sub_zero, zero_add] at this
    rw [add_smul, this, e3]
    simp only [map_add, map_sub, map_smul, o4, o5, o6, (D.ra g).2.2, smul_zero]; abel
  · have := congrArg D.Pd hg
    simp only [map_add, map_sub, map_smul, (D.t1 g).2.2.2.1, (D.t3 g).2.2.2.1, (D.t3 D.d).2.2.2.1, smul_zero, add_zero, sub_zero, zero_add] at this
    rw [sub_smul, this, e3]
    simp only [map_add, map_sub, map_smul, o7, o8, o9, (D.ra g).1, smul_zero]; abel
  · have := congrArg D.P3 hg
    simp only [map_add, map_sub, map_smul, (D.t1 g).2.2.2.2, (D.t2 g).2, (D.t3 g).2.2.2.2, (D.t3 D.d).2.2.2.2, zero_add] at this
    exact this

/-- the point `λ = z² (1 + √z ν)`, `h = √z` -/
noncomputable def lz (h : ℝ) (ν : ℂ) : ℂ := h ^ 4 * (1 + h * ν)
def Strip (ν : ℂ) : Prop := |ν.re| < 1 ∧ 1 / 2 < |ν.im|

theorem strip_bd {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1 / 4) {ν : ℂ} (hν : Strip ν) :
    1 / 2 ≤ ‖ν‖ ∧ 1 / 2 ≤ ‖1 + (h : ℂ) * ν‖ ∧ 1 ≤ ‖2 + (h : ℂ) * ν‖ ∧ ‖1 + (h : ℂ) * ν‖ ≤ ‖2 + (h : ℂ) * ν‖ ∧ ‖1 + (h : ℂ) * ν‖ ≤ 3 * ‖ν‖ ∧ h ^ 2 / 2 ≤ ‖lz h ν - (h ^ 2 : ℝ)‖ := by
  obtain ⟨a, b⟩ := hν
  have a' := abs_lt.1 a
  have hn : 1 / 2 ≤ ‖ν‖ := b.le.trans (Complex.abs_im_le_norm ν)
  have hre : -(1 / 4) ≤ h * ν.re ∧ h * ν.re ≤ 1 / 4 := by constructor <;> nlinarith
  have e1 : (1 + (h : ℂ) * ν).re = 1 + h * ν.re := by simp
  have e2 : (2 + (h : ℂ) * ν).re = 2 + h * ν.re := by simp
  refine ⟨hn, ?_, ?_, ?_, ?_, ?_⟩
  · refine le_trans ?_ (Complex.re_le_norm _); rw [e1]; linarith
  · refine le_trans ?_ (Complex.re_le_norm _); rw [e2]; linarith
  · rw [Complex.norm_def, Complex.norm_def]; apply Real.sqrt_le_sqrt
    rw [Complex.normSq_apply, Complex.normSq_apply]; simp; nlinarith
  · calc _ ≤ ‖(1 : ℂ)‖ + ‖(h : ℂ) * ν‖ := norm_add_le _ _
      _ = 1 + h * ‖ν‖ := by rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg h0.le]
      _ ≤ _ := by nlinarith
  · have e3 : ((h ^ 2 : ℝ) : ℂ) - lz h ν = ((h ^ 2 : ℝ) : ℂ) * (1 - (h ^ 2 : ℝ) * (1 + h * ν)) := by unfold lz; push_cast; ring
    rw [norm_sub_rev, e3, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have e4 : 1 / 2 ≤ ‖1 - ((h ^ 2 : ℝ) : ℂ) * (1 + h * ν)‖ := by
      refine le_trans ?_ (Complex.re_le_norm _)
      rw [Complex.sub_re, Complex.re_ofReal_mul, e1, Complex.one_re]
      have : h ^ 2 ≤ 1 / 16 := by nlinarith
      nlinarith
    nlinarith [sq_nonneg h]

theorem lz_norm {h : ℝ} (h0 : 0 < h) (ν : ℂ) : ‖lz h ν‖ = h ^ 4 * ‖1 + (h : ℂ) * ν‖ := by
  unfold lz; rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg h0.le]

/-- the component with three cells, two steps later -/
theorem Dat.two (D : Dat E K z k) {y g r : E} {h G ρ : ℝ} (h0 : 0 < h) (h1 : h ≤ 1) (hz : z = h ^ 2) (hG : 0 ≤ G) (hρ : 0 ≤ ρ) (hr : ‖r‖ ≤ h ^ 6 * ρ)
    (g1 : ‖D.P1 g‖ ≤ h * G) (ga : ‖D.Pa g‖ ≤ h * G) (gb : ‖D.Pb g‖ ≤ h ^ 2 * G) (gd : ‖D.Pd g‖ ≤ G) (g3 : ‖D.P3 g‖ ≤ h ^ 2 * G)
    (e3 : y = D.T3 g - D.e g • D.T3 D.d + D.P3 r) : ‖D.Pa (D.T2 y)‖ ≤ 6 * K ^ 3 * h ^ 11 * G + K ^ 3 * h ^ 10 * ρ := by
  have hK := D.hK
  have hK0 : 0 < K := by linarith
  have n1 : ‖D.T1‖ ≤ K * h ^ 2 := D.nT.1.trans (le_of_eq (by rw [hz]))
  have n2 : ‖D.T2‖ ≤ K * (h ^ 2) ^ 2 := D.nT.2.1.trans (le_of_eq (by rw [hz]))
  have n3 : ‖D.T3‖ ≤ K * (h ^ 2) ^ 3 := D.nT.2.2.trans (le_of_eq (by rw [hz]))
  have hz6 : z ^ 6 = h ^ 12 := by rw [hz]; ring
  have hzc : (z : ℂ) = ((h ^ 2 : ℝ) : ℂ) := by rw [hz]
  obtain ⟨p1, pa, pb, pd, p3⟩ := D.nP
  set v := D.P1 g + D.Pa g + D.Pb g + D.P3 g with hv
  have e1 : D.Pa (D.T2 y) = (D.Pa (D.T2 (D.T3 (D.Pd g))) - (z ^ 5 * D.e g : ℂ) • D.a) - D.e g • (D.Pa (D.T2 (D.T3 (D.Pd D.d))) - (z ^ 5 * D.e D.d : ℂ) • D.a) + D.Pa (D.T2 (D.T3 v)) + D.Pa (D.T2 (D.P3 r)) := by
    have h2 : D.T3 g = D.T3 (D.Pd g) + D.T3 v := by rw [← map_add]; congr 1; conv_lhs => rw [D.sm g]
                                                    rw [hv]; abel
    rw [e3, h2, D.da.1, D.da.2.1]
    simp only [map_add, map_sub, map_smul, mul_one]; module
  have hvn : ‖v‖ ≤ 4 * h * G := by
    have a1 := norm_add_le (D.P1 g + D.Pa g + D.Pb g) (D.P3 g); have a2 := norm_add_le (D.P1 g + D.Pa g) (D.Pb g); have a3 := norm_add_le (D.P1 g) (D.Pa g)
    have a4 : h ^ 2 * G ≤ h * G := by gcongr; nlinarith
    rw [hv]; linarith
  have b1 := D.key g; have b2 := D.key D.d
  rw [D.da.1] at b2
  have he : ‖D.e g‖ ≤ K * G := by rw [← D.eP]; exact opb D.nd.2.2 gd
  have c1 : ‖D.Pa (D.T2 (D.T3 v))‖ ≤ K * (K * (h ^ 2) ^ 2 * (K * (h ^ 2) ^ 3 * (4 * h * G))) := opb pa (opb n2 (opb n3 hvn))
  have c2 : ‖D.Pa (D.T2 (D.P3 r))‖ ≤ K * (K * (h ^ 2) ^ 2 * (K * (h ^ 6 * ρ))) := opb pa (opb n2 (opb p3 hr))
  have c3 : ‖D.Pa (D.T2 (D.T3 (D.Pd g))) - (z ^ 5 * D.e g : ℂ) • D.a‖ ≤ K * h ^ 12 * G := by
    refine b1.trans ?_; rw [hz6]; gcongr
  have c4 : ‖D.e g • (D.Pa (D.T2 (D.T3 (D.Pd D.d))) - (z ^ 5 * D.e D.d : ℂ) • D.a)‖ ≤ (K * G) * (K * h ^ 12 * K) := by
    rw [norm_smul]; refine mul_le_mul he ?_ (norm_nonneg _) (by positivity)
    rw [D.da.1]; refine b2.trans ?_; rw [hz6]; gcongr; exact D.nd.1
  rw [e1]
  have t := norm_add_le ((D.Pa (D.T2 (D.T3 (D.Pd g))) - (z ^ 5 * D.e g : ℂ) • D.a) - D.e g • (D.Pa (D.T2 (D.T3 (D.Pd D.d))) - (z ^ 5 * D.e D.d : ℂ) • D.a) + D.Pa (D.T2 (D.T3 v))) (D.Pa (D.T2 (D.P3 r)))
  have t2 := norm_add_le ((D.Pa (D.T2 (D.T3 (D.Pd g))) - (z ^ 5 * D.e g : ℂ) • D.a) - D.e g • (D.Pa (D.T2 (D.T3 (D.Pd D.d))) - (z ^ 5 * D.e D.d : ℂ) • D.a)) (D.Pa (D.T2 (D.T3 v)))
  have t3 := norm_sub_le (D.Pa (D.T2 (D.T3 (D.Pd g))) - (z ^ 5 * D.e g : ℂ) • D.a) (D.e g • (D.Pa (D.T2 (D.T3 (D.Pd D.d))) - (z ^ 5 * D.e D.d : ℂ) • D.a))
  have k1 : K * h ^ 12 * G ≤ K ^ 3 * h ^ 11 * G := by
    have : K ≤ K ^ 3 := le_self_pow₀ hK (by norm_num)
    have h2 : h ^ 12 ≤ h ^ 11 := pow_le_pow_of_le_one h0.le h1 (by norm_num)
    gcongr
  have k2 : (K * G) * (K * h ^ 12 * K) ≤ K ^ 3 * h ^ 11 * G := by
    have h2 : h ^ 12 ≤ h ^ 11 := pow_le_pow_of_le_one h0.le h1 (by norm_num)
    calc _ = K ^ 3 * h ^ 12 * G := by ring
      _ ≤ _ := by gcongr
  have k3 : K * (K * (h ^ 2) ^ 2 * (K * (h ^ 2) ^ 3 * (4 * h * G))) = 4 * (K ^ 3 * h ^ 11 * G) := by ring
  have k4 : K * (K * (h ^ 2) ^ 2 * (K * (h ^ 6 * ρ))) = K ^ 3 * h ^ 10 * ρ := by ring
  linarith

set_option maxHeartbeats 4000000 in
/-- **the a priori estimate** -/
theorem apriori (hK : 1 ≤ K) : ∃ C : ℝ, 4 ≤ C ∧ ∀ h : ℝ, 0 < h → h * C ≤ 1 → ∀ (z k : ℝ), z = h ^ 2 → ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (D : Dat E K z k), ∀ ν : ℂ, Strip ν → ∀ (g r : E) (ρ : ℝ), 0 ≤ ρ → ‖r‖ ≤ h ^ 6 * ρ →
    lz h ν • g - (D.T1 g + D.T2 g + D.T3 g) + D.e g • D.T3 D.d = r →
    ‖D.P1 g‖ ≤ C * h * ρ ∧ ‖D.Pa g‖ ≤ C * h * ρ ∧ ‖D.Pb g‖ ≤ C * h ^ 2 * ρ ∧ ‖D.Pd g‖ ≤ C * ρ ∧ ‖D.P3 g‖ ≤ C * h ^ 2 * ρ := by
  have hK0 : 0 < K := by linarith
  have pK : ∀ n : ℕ, 1 ≤ K ^ n := fun n => one_le_pow₀ hK
  refine ⟨20000 * K ^ 10, by have := pK 10; linarith, fun h h0 hC z k hz E _ _ D ν hν g r ρ hρ hr heq => ?_⟩
  have h4 : h ≤ 1 / 4 := by have := pK 10; nlinarith
  have h1 : h ≤ 1 := by linarith
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := strip_bd h0 h4 hν
  set l := lz h ν with hl
  set x := 1 + (h : ℂ) * ν with hx
  have hln : ‖l‖ = h ^ 4 * ‖x‖ := lz_norm h0 ν
  have hz0 : (z : ℂ) ≠ 0 := by rw [show (z : ℂ) = ((h ^ 2 : ℝ) : ℂ) by rw [hz]]; exact_mod_cast (by positivity : h ^ 2 ≠ 0)
  obtain ⟨c1, ca, cb, cd, c3⟩ := D.comp hz0 heq
  have n1 : ‖D.T1‖ ≤ K * h ^ 2 := D.nT.1.trans (le_of_eq (by rw [hz]))
  have n2 : ‖D.T2‖ ≤ K * (h ^ 2) ^ 2 := D.nT.2.1.trans (le_of_eq (by rw [hz]))
  have n3 : ‖D.T3‖ ≤ K * (h ^ 2) ^ 3 := D.nT.2.2.trans (le_of_eq (by rw [hz]))
  have hz6 : z ^ 6 = h ^ 12 := by rw [hz]; ring
  have hzc : (z : ℂ) = ((h ^ 2 : ℝ) : ℂ) := by rw [hz]
  obtain ⟨p1, pa, pb, pd, p3⟩ := D.nP
  set G := ‖D.P1 g‖ / h + ‖D.Pa g‖ / h + ‖D.Pb g‖ / h ^ 2 + ‖D.Pd g‖ + ‖D.P3 g‖ / h ^ 2 with hG
  have q1 : 0 ≤ ‖D.P1 g‖ / h := by positivity
  have qa : 0 ≤ ‖D.Pa g‖ / h := by positivity
  have qb : 0 ≤ ‖D.Pb g‖ / h ^ 2 := by positivity
  have q3 : 0 ≤ ‖D.P3 g‖ / h ^ 2 := by positivity
  have qd := norm_nonneg (D.Pd g)
  have hG0 : 0 ≤ G := by positivity
  have g1 : ‖D.P1 g‖ ≤ h * G := by rw [mul_comm, ← div_le_iff₀ h0]; linarith
  have ga : ‖D.Pa g‖ ≤ h * G := by rw [mul_comm, ← div_le_iff₀ h0]; linarith
  have gb : ‖D.Pb g‖ ≤ h ^ 2 * G := by rw [mul_comm, ← div_le_iff₀ (by positivity)]; linarith
  have gd : ‖D.Pd g‖ ≤ G := by linarith
  have g3 : ‖D.P3 g‖ ≤ h ^ 2 * G := by rw [mul_comm, ← div_le_iff₀ (by positivity)]; linarith
  set X := h * G + ρ with hX
  have hX0 : 0 ≤ X := by positivity
  have hGX : h * G ≤ X := by linarith
  have hρX : ρ ≤ X := by have : 0 ≤ h * G := by { positivity }
                         linarith
  have hl0 : h ^ 4 / 2 ≤ ‖l‖ := by rw [hln]; nlinarith [pow_pos h0 4]
  have hln0 : 0 < ‖l‖ := lt_of_lt_of_le (by positivity) hl0
  have hνl : l - (z : ℂ) ^ 2 = (h ^ 5 : ℝ) * ν := by rw [hl, hzc]; unfold lz; push_cast; ring
  have hνl2 : l + (z : ℂ) ^ 2 = (h ^ 4 : ℝ) * (2 + h * ν) := by rw [hl, hzc]; unfold lz; push_cast; ring
  have hν0 : 0 < ‖ν‖ := by linarith
  -- pairs in one block
  have hA : ‖D.Pa g‖ ≤ 24 * K ^ 3 * h * X := by
    have b1 := D.two h0 h1 hz hG0 hρ hr g1 ga gb gd g3 c3
    rw [map_smul, map_smul, norm_smul] at b1
    have b2 : ‖D.Pa (D.T2 (D.P3 g))‖ ≤ 12 * K ^ 3 * h ^ 7 * G + 2 * K ^ 3 * h ^ 6 * ρ := by
      have : h ^ 4 / 2 * ‖D.Pa (D.T2 (D.P3 g))‖ ≤ h ^ 4 / 2 * (12 * K ^ 3 * h ^ 7 * G + 2 * K ^ 3 * h ^ 6 * ρ) := by
        calc _ ≤ ‖l‖ * ‖D.Pa (D.T2 (D.P3 g))‖ := by gcongr
          _ ≤ _ := b1
          _ = _ := by ring
      exact le_of_mul_le_mul_left this (by positivity)
    have b3 : ‖D.Pa r‖ ≤ K * (h ^ 6 * ρ) := opb pa hr
    have b4 := congrArg norm ca
    rw [hνl, norm_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at b4
    have b5 : h ^ 5 / 2 * ‖D.Pa g‖ ≤ h ^ 5 / 2 * (24 * K ^ 3 * h * X) := by
      calc _ = h ^ 5 * (1 / 2) * ‖D.Pa g‖ := by ring
        _ ≤ h ^ 5 * ‖ν‖ * ‖D.Pa g‖ := by gcongr
        _ = _ := b4
        _ ≤ (12 * K ^ 3 * h ^ 7 * G + 2 * K ^ 3 * h ^ 6 * ρ) + K * (h ^ 6 * ρ) := (norm_add_le _ _).trans (add_le_add b2 b3)
        _ ≤ (12 * K ^ 3 * h ^ 7 * G + 2 * K ^ 3 * h ^ 6 * ρ) + K ^ 3 * (h ^ 6 * ρ) := by gcongr; exact le_self_pow₀ hK (by norm_num)
        _ ≤ 12 * K ^ 3 * h ^ 6 * (h * G + ρ) := by have : 0 ≤ K ^ 3 * h ^ 6 * ρ := by { positivity }
                                                   nlinarith
        _ = _ := by rw [← hX]; ring
    exact le_of_mul_le_mul_left b5 (by positivity)
  -- the common term
  set Y := (z : ℂ)⁻¹ • D.T2 (l • D.P1 g - D.T1 (D.P3 g) - D.P1 r) with hY
  have hYb : ∀ {m1 m3 : ℝ}, ‖D.P1 g‖ ≤ m1 → ‖D.P3 g‖ ≤ m3 → ‖Y‖ ≤ K * h ^ 2 * (‖l‖ * m1 + K * h ^ 2 * m3 + K * (h ^ 6 * ρ)) := fun {m1 m3} a1 a3 => by
    have b1 : ‖l • D.P1 g - D.T1 (D.P3 g) - D.P1 r‖ ≤ ‖l‖ * m1 + K * h ^ 2 * m3 + K * (h ^ 6 * ρ) := by
      refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ (opb n1 a3))) (opb p1 hr))
      rw [norm_smul]; gcongr
    rw [hY, norm_smul, _root_.norm_inv, hzc, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)]
    refine (opb n2 b1).trans (le_of_eq ?_); ring
  -- pairs in two blocks
  have hB : ‖D.Pd g‖ ≤ 107 * K ^ 4 * X := by
    have b1 : ‖(2 * (z : ℂ) ^ 2) • D.R (D.Pa g)‖ ≤ 2 * h ^ 4 * (K * (24 * K ^ 3 * h * X)) := by
      rw [norm_smul, hzc]
      have : ‖2 * (((h ^ 2 : ℝ) : ℂ)) ^ 2‖ = 2 * h ^ 4 := by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; simp; ring
      rw [this]; gcongr; exact opb D.nR hA
    have b2 := hYb g1 g3
    have b3 : ‖D.T2 (D.P3 g)‖ ≤ K * (h ^ 2) ^ 2 * (h ^ 2 * G) := opb n2 g3
    have b4 : ‖D.Pd (Y + D.T2 (D.P3 g) + r)‖ ≤ K * (K * h ^ 2 * (‖l‖ * (h * G) + K * h ^ 2 * (h ^ 2 * G) + K * (h ^ 6 * ρ)) + K * (h ^ 2) ^ 2 * (h ^ 2 * G) + h ^ 6 * ρ) :=
      opb pd ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add b2 b3)) hr))
    have b5 := congrArg norm cd
    rw [hνl, norm_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at b5
    have b6 : ‖l‖ ≤ h ^ 4 * (3 * ‖ν‖) := by rw [hln]; gcongr
    have b7 : h ^ 5 * ‖ν‖ * ‖D.Pd g‖ ≤ h ^ 5 * ‖ν‖ * (107 * K ^ 4 * X) := by
      have k3 : K ^ 3 ≤ K ^ 4 := pow_le_pow_right₀ hK (by norm_num)
      have k2 : K ^ 2 ≤ K ^ 4 := pow_le_pow_right₀ hK (by norm_num)
      have k1 : K ≤ K ^ 4 := le_self_pow₀ hK (by norm_num)
      have hp : h ^ 8 ≤ h ^ 5 := pow_le_pow_of_le_one h0.le h1 (by norm_num)
      have hp6 : h ^ 6 ≤ h ^ 5 := pow_le_pow_of_le_one h0.le h1 (by norm_num)
      have hν2 : (1 : ℝ) ≤ 2 * ‖ν‖ := by linarith
      calc _ = _ := b5
        _ ≤ 2 * h ^ 4 * (K * (24 * K ^ 3 * h * X)) + K * (K * h ^ 2 * (‖l‖ * (h * G) + K * h ^ 2 * (h ^ 2 * G) + K * (h ^ 6 * ρ)) + K * (h ^ 2) ^ 2 * (h ^ 2 * G) + h ^ 6 * ρ) :=
            (norm_add_le _ _).trans (add_le_add (by rw [norm_neg]; exact b1) b4)
        _ ≤ 2 * h ^ 4 * (K * (24 * K ^ 3 * h * X)) + K * (K * h ^ 2 * ((h ^ 4 * (3 * ‖ν‖)) * (h * G) + K * h ^ 2 * (h ^ 2 * G) + K * (h ^ 6 * ρ)) + K * (h ^ 2) ^ 2 * (h ^ 2 * G) + h ^ 6 * ρ) := by gcongr
        _ = 48 * K ^ 4 * h ^ 5 * X + 3 * K ^ 2 * h ^ 6 * ‖ν‖ * (h * G) + K ^ 3 * h ^ 5 * (h * G) + K ^ 3 * h ^ 8 * ρ + K ^ 2 * h ^ 5 * (h * G) + K * h ^ 6 * ρ := by ring
        _ ≤ 48 * K ^ 4 * h ^ 5 * X + 3 * K ^ 4 * h ^ 5 * ‖ν‖ * X + K ^ 4 * h ^ 5 * X + K ^ 4 * h ^ 5 * X + K ^ 4 * h ^ 5 * X + K ^ 4 * h ^ 5 * X := by gcongr
        _ = 52 * (K ^ 4 * h ^ 5 * X) * 1 + 3 * K ^ 4 * h ^ 5 * ‖ν‖ * X := by ring
        _ ≤ 52 * (K ^ 4 * h ^ 5 * X) * (2 * ‖ν‖) + 3 * K ^ 4 * h ^ 5 * ‖ν‖ * X := by gcongr
        _ = _ := by ring
    exact le_of_mul_le_mul_left b7 (by positivity)
  -- at least three cells
  have hC3 : ‖D.P3 g‖ ≤ 1284 * K ^ 7 * h ^ 2 * X := by
    have hgn : ‖g‖ ≤ 107 * K ^ 4 * X + 4 * X := by
      have a0 : ‖g‖ ≤ ‖D.P1 g‖ + ‖D.Pa g‖ + ‖D.Pb g‖ + ‖D.Pd g‖ + ‖D.P3 g‖ := by
        conv_lhs => rw [D.sm g]
        exact (norm_add_le _ _).trans (by gcongr; exact (norm_add_le _ _).trans (by gcongr; exact (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)))
      have a4 : h ^ 2 * G ≤ h * G := by gcongr; nlinarith
      linarith
    have b1 : ‖D.T3 g‖ ≤ K * (h ^ 2) ^ 3 * (107 * K ^ 4 * X + 4 * X) := opb n3 hgn
    have b2 : ‖D.e g • D.T3 D.d‖ ≤ (K * (107 * K ^ 4 * X)) * (K * (h ^ 2) ^ 3 * K) := by
      rw [norm_smul]; refine mul_le_mul ?_ (opb n3 D.nd.1) (norm_nonneg _) (by positivity)
      rw [← D.eP]; exact opb D.nd.2.2 hB
    have b3 : ‖D.P3 r‖ ≤ K * (h ^ 6 * ρ) := opb p3 hr
    have b4 := congrArg norm c3
    rw [norm_smul] at b4
    have k5 : K ^ 5 ≤ K ^ 7 := pow_le_pow_right₀ hK (by norm_num)
    have k1 : K ≤ K ^ 7 := le_self_pow₀ hK (by norm_num)
    have b5 : h ^ 4 / 2 * ‖D.P3 g‖ ≤ h ^ 4 / 2 * (1284 * K ^ 7 * h ^ 2 * X) := by
      calc _ ≤ ‖l‖ * ‖D.P3 g‖ := by gcongr
        _ = _ := b4
        _ ≤ (K * (h ^ 2) ^ 3 * (107 * K ^ 4 * X + 4 * X) + (K * (107 * K ^ 4 * X)) * (K * (h ^ 2) ^ 3 * K)) + K * (h ^ 6 * ρ) :=
            (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add b1 b2)) b3)
        _ = 107 * K ^ 5 * h ^ 6 * X + 4 * K * h ^ 6 * X + 107 * K ^ 7 * h ^ 6 * X + K * h ^ 6 * ρ := by ring
        _ ≤ 107 * K ^ 7 * h ^ 6 * X + 4 * K ^ 7 * h ^ 6 * X + 107 * K ^ 7 * h ^ 6 * X + K ^ 7 * h ^ 6 * X := by gcongr
        _ ≤ _ := by have : 0 ≤ K ^ 7 * h ^ 6 * X := by { positivity }
                    nlinarith
    exact le_of_mul_le_mul_left b5 (by positivity)
  -- one cell
  have hD1 : ‖D.P1 g‖ ≤ 2620 * K ^ 8 * h * X := by
    have b1 : ‖D.Pa g + D.Pb g‖ ≤ 24 * K ^ 3 * h * X + h * X := (norm_add_le _ _).trans (add_le_add hA (gb.trans (by calc h ^ 2 * G = h * (h * G) := by ring
                                                                                                                           _ ≤ _ := by gcongr)))
    have b2 : ‖(z : ℂ) • D.V (D.Pa g + D.Pb g)‖ ≤ h ^ 2 * (K * (24 * K ^ 3 * h * X + h * X)) := by
      rw [norm_smul, hzc, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; gcongr; exact opb D.nV b1
    have b3 : ‖D.T1 (D.P3 g)‖ ≤ K * h ^ 2 * (1284 * K ^ 7 * h ^ 2 * X) := opb n1 hC3
    have b4 : ‖D.P1 r‖ ≤ K * (h ^ 6 * ρ) := opb p1 hr
    have b5 := congrArg norm c1
    rw [norm_smul] at b5
    have s6' : h ^ 2 / 2 ≤ ‖l - (z : ℂ)‖ := by rw [hzc]; exact s6
    have k4 : K ^ 4 ≤ K ^ 8 := pow_le_pow_right₀ hK (by norm_num)
    have k1 : K ≤ K ^ 8 := le_self_pow₀ hK (by norm_num)
    have p4 : h ^ 4 ≤ h ^ 3 := pow_le_pow_of_le_one h0.le h1 (by norm_num)
    have p6 : h ^ 6 ≤ h ^ 3 := pow_le_pow_of_le_one h0.le h1 (by norm_num)
    have b6 : h ^ 2 / 2 * ‖D.P1 g‖ ≤ h ^ 2 / 2 * (2620 * K ^ 8 * h * X) := by
      calc _ ≤ ‖l - (z : ℂ)‖ * ‖D.P1 g‖ := by gcongr
        _ = _ := b5
        _ ≤ (h ^ 2 * (K * (24 * K ^ 3 * h * X + h * X)) + K * h ^ 2 * (1284 * K ^ 7 * h ^ 2 * X)) + K * (h ^ 6 * ρ) :=
            (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add b2 b3)) b4)
        _ = 24 * K ^ 4 * h ^ 3 * X + K * h ^ 3 * X + 1284 * K ^ 8 * h ^ 4 * X + K * h ^ 6 * ρ := by ring
        _ ≤ 24 * K ^ 8 * h ^ 3 * X + K ^ 8 * h ^ 3 * X + 1284 * K ^ 8 * h ^ 3 * X + K ^ 8 * h ^ 3 * X := by gcongr
        _ = _ := by ring
    exact le_of_mul_le_mul_left b6 (by positivity)
  -- adjacent pairs
  have hE : ‖D.Pb g‖ ≤ 5190 * K ^ 10 * h ^ 2 * X := by
    have b2 := hYb hD1 hC3
    have b3 : ‖D.T2 (D.P3 g)‖ ≤ K * (h ^ 2) ^ 2 * (1284 * K ^ 7 * h ^ 2 * X) := opb n2 hC3
    have b4 : ‖D.Pb (Y + D.T2 (D.P3 g) + r)‖ ≤ K * (K * h ^ 2 * (‖l‖ * (2620 * K ^ 8 * h * X) + K * h ^ 2 * (1284 * K ^ 7 * h ^ 2 * X) + K * (h ^ 6 * ρ)) + K * (h ^ 2) ^ 2 * (1284 * K ^ 7 * h ^ 2 * X) + h ^ 6 * ρ) :=
      opb pb ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add b2 b3)) hr))
    have b5 := congrArg norm cb
    set y := ‖2 + (h : ℂ) * ν‖ with hy
    rw [hνl2, norm_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at b5
    have b6 : ‖l‖ ≤ h ^ 4 * y := by rw [hln]; gcongr
    have k9 : K ^ 9 ≤ K ^ 10 := pow_le_pow_right₀ hK (by norm_num)
    have k3 : K ^ 3 ≤ K ^ 10 := pow_le_pow_right₀ hK (by norm_num)
    have k1 : K ≤ K ^ 10 := le_self_pow₀ hK (by norm_num)
    have p7 : h ^ 7 ≤ h ^ 6 := pow_le_pow_of_le_one h0.le h1 (by norm_num)
    have p8 : h ^ 8 ≤ h ^ 6 := pow_le_pow_of_le_one h0.le h1 (by norm_num)
    have b7 : h ^ 4 * y * ‖D.Pb g‖ ≤ h ^ 4 * y * (5190 * K ^ 10 * h ^ 2 * X) := by
      calc _ = _ := b5
        _ ≤ K * (K * h ^ 2 * (‖l‖ * (2620 * K ^ 8 * h * X) + K * h ^ 2 * (1284 * K ^ 7 * h ^ 2 * X) + K * (h ^ 6 * ρ)) + K * (h ^ 2) ^ 2 * (1284 * K ^ 7 * h ^ 2 * X) + h ^ 6 * ρ) := b4
        _ ≤ K * (K * h ^ 2 * ((h ^ 4 * y) * (2620 * K ^ 8 * h * X) + K * h ^ 2 * (1284 * K ^ 7 * h ^ 2 * X) + K * (h ^ 6 * ρ)) + K * (h ^ 2) ^ 2 * (1284 * K ^ 7 * h ^ 2 * X) + h ^ 6 * ρ) := by gcongr
        _ = 2620 * K ^ 10 * h ^ 7 * y * X + 1284 * K ^ 10 * h ^ 6 * X + K ^ 3 * h ^ 8 * ρ + 1284 * K ^ 9 * h ^ 6 * X + K * h ^ 6 * ρ := by ring
        _ ≤ 2620 * K ^ 10 * h ^ 6 * y * X + 1284 * K ^ 10 * h ^ 6 * X + K ^ 10 * h ^ 6 * X + 1284 * K ^ 10 * h ^ 6 * X + K ^ 10 * h ^ 6 * X := by gcongr
        _ = 2620 * K ^ 10 * h ^ 6 * y * X + 2570 * (K ^ 10 * h ^ 6 * X) * 1 := by ring
        _ ≤ 2620 * K ^ 10 * h ^ 6 * y * X + 2570 * (K ^ 10 * h ^ 6 * X) * y := by gcongr
        _ = _ := by ring
    exact le_of_mul_le_mul_left b7 (by positivity)
  -- the conclusion
  have hfin : G ≤ 10000 * K ^ 10 * X := by
    have r1 : ‖D.P1 g‖ / h ≤ 2620 * K ^ 10 * X := by
      rw [div_le_iff₀ h0]; refine hD1.trans ?_
      have : K ^ 8 ≤ K ^ 10 := pow_le_pow_right₀ hK (by norm_num)
      calc _ ≤ 2620 * K ^ 10 * h * X := by gcongr
        _ = _ := by ring
    have ra : ‖D.Pa g‖ / h ≤ 24 * K ^ 10 * X := by
      rw [div_le_iff₀ h0]; refine hA.trans ?_
      have : K ^ 3 ≤ K ^ 10 := pow_le_pow_right₀ hK (by norm_num)
      calc _ ≤ 24 * K ^ 10 * h * X := by gcongr
        _ = _ := by ring
    have rb : ‖D.Pb g‖ / h ^ 2 ≤ 5190 * K ^ 10 * X := by rw [div_le_iff₀ (by positivity)]; refine hE.trans (le_of_eq (by ring))
    have r3 : ‖D.P3 g‖ / h ^ 2 ≤ 1284 * K ^ 10 * X := by
      rw [div_le_iff₀ (by positivity)]; refine hC3.trans ?_
      have : K ^ 7 ≤ K ^ 10 := pow_le_pow_right₀ hK (by norm_num)
      calc _ ≤ 1284 * K ^ 10 * h ^ 2 * X := by gcongr
        _ = _ := by ring
    have rd : ‖D.Pd g‖ ≤ 107 * K ^ 10 * X := by
      refine hB.trans ?_
      have : K ^ 4 ≤ K ^ 10 := pow_le_pow_right₀ hK (by norm_num)
      gcongr
    have : 0 ≤ K ^ 10 * X := by positivity
    linarith
  have hG2 : G ≤ 20000 * K ^ 10 * ρ := by
    have e : 10000 * K ^ 10 * X = (h * (20000 * K ^ 10)) * (G / 2) + 10000 * K ^ 10 * ρ := by rw [hX]; ring
    have : (h * (20000 * K ^ 10)) * (G / 2) ≤ 1 * (G / 2) := by gcongr
    rw [e] at hfin; linarith
  refine ⟨?_, ?_, ?_, gd.trans hG2, ?_⟩
  · calc _ ≤ h * G := g1
      _ ≤ h * (20000 * K ^ 10 * ρ) := by gcongr
      _ = _ := by ring
  · calc _ ≤ h * G := ga
      _ ≤ h * (20000 * K ^ 10 * ρ) := by gcongr
      _ = _ := by ring
  · calc _ ≤ h ^ 2 * G := gb
      _ ≤ h ^ 2 * (20000 * K ^ 10 * ρ) := by gcongr
      _ = _ := by ring
  · calc _ ≤ h ^ 2 * G := g3
      _ ≤ h ^ 2 * (20000 * K ^ 10 * ρ) := by gcongr
      _ = _ := by ring

end Fences.LS

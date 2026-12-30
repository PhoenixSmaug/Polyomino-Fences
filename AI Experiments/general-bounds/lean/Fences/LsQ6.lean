import Fences.LsQ5

/-! Leading terms, and invertibility on the strips. (For [Theorem 27.1].) -/

namespace Fences.LS
open Filter Topology
open Complex (I)

variable {K z k : ℝ}

/-- the scalar `x ν²` stays away from 0 -/
theorem quot_bd {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1 / 4) {ν : ℂ} (hν : Strip ν) : lz h ν ≠ 0 ∧ ν ≠ 0 ∧ 1 + (h : ℂ) * ν ≠ 0 ∧ h ^ 4 / 2 ≤ ‖lz h ν‖ ∧ ‖lz h ν‖ ≤ h ^ 4 * (3 * ‖ν‖) := by
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := strip_bd h0 h1 hν
  have hn := lz_norm h0 ν
  have p := pow_pos h0 4
  have h2 : h ^ 4 / 2 ≤ ‖lz h ν‖ := by rw [hn]; nlinarith
  exact ⟨norm_pos_iff.1 (by linarith), norm_pos_iff.1 (by linarith), norm_pos_iff.1 (by linarith), h2, by rw [hn]; gcongr⟩

theorem scal_b3 {h M n L : ℝ} (hK : 1 ≤ K) (h0 : 0 < h) (h1 : h ≤ 1) (hM : 0 ≤ M) (hn : 1 / 2 ≤ n) (hL : L ≤ h ^ 4 * (3 * n)) :
    K * (K * h ^ 2 * (L * (h * M) + K * h ^ 2 * (h ^ 2 * M)) + K * (h ^ 2) ^ 2 * (h ^ 2 * M)) ≤ (3 * K ^ 3 * M + 2 * (K ^ 4 * M + K ^ 6 + K ^ 2 * M)) * h ^ 6 * n := by
  have hK0 : 0 < K := by linarith
  have hp7 : h ^ 7 ≤ h ^ 6 := pow_le_pow_of_le_one h0.le h1 (by norm_num)
  have k23 : K ^ 2 ≤ K ^ 3 := pow_le_pow_right₀ hK (by norm_num)
  have k34 : K ^ 3 ≤ K ^ 4 := pow_le_pow_right₀ hK (by norm_num)
  have hn1 : 1 ≤ 2 * n := by linarith
  have hn0 : 0 < n := by linarith
  calc _ ≤ K * (K * h ^ 2 * (h ^ 4 * (3 * n) * (h * M) + K * h ^ 2 * (h ^ 2 * M)) + K * (h ^ 2) ^ 2 * (h ^ 2 * M)) := by gcongr
    _ = 3 * K ^ 2 * M * h ^ 7 * n + (K ^ 3 * M + K ^ 2 * M) * h ^ 6 * 1 := by ring
    _ ≤ 3 * K ^ 3 * M * h ^ 6 * n + (K ^ 4 * M + K ^ 2 * M) * h ^ 6 * (2 * n) := by gcongr
    _ ≤ 3 * K ^ 3 * M * h ^ 6 * n + (K ^ 4 * M + K ^ 2 * M) * h ^ 6 * (2 * n) + 2 * (K ^ 6 * h ^ 6 * n) := le_add_of_nonneg_right (by positivity)
    _ = _ := by ring

theorem scal_f4 {h M : ℝ} (hK : 0 < K) (hM : 0 < M) (h0 : 0 < h) (h1 : h ≤ 1) : h ^ 2 * 2 * (K * M * h) + K * M * h ^ 2 + K * M * h ^ 2 ≤ (4 * K * M + 2 * K * M) * h ^ 2 := by
  have : h ^ 2 * 2 * (K * M * h) ≤ 2 * (K * M) * h ^ 2 := by
    calc _ = 2 * (K * M) * h ^ 2 * h := by ring
      _ ≤ 2 * (K * M) * h ^ 2 * 1 := by gcongr
      _ = _ := mul_one _
  have h2 : 0 < K * M * h ^ 2 := by positivity
  nlinarith
theorem scal_end {h M E1 E3 E4 E5 C₀ : ℝ} (hK : 1 ≤ K) (h0 : 0 < h) (hM : 0 < M) (p1 : 0 < E1) (p3 : 0 < E3) (p4 : 0 < E4) (p5 : 0 < E5) (hC : 0 ≤ C₀) :
    (K * E4 + K) * h ^ 5 + (2 * E5 * h ^ 5 + 8 * K * E1 * h ^ 5 + 4 * (K * M) * h ^ 5 + 2 * (3 * K ^ 2 * E4 + K) * h ^ 5 + 4 * h ^ 5) ≤
      (C₀ + K * E3 + (K * E4 + 2 * E5 + 8 * K * E1 + 6 * (K * M) + 12 * K ^ 2 * E4 + 2 * K + 4 + 8 * K ^ 2)) * h ^ 5 := by
  have hK0 : 0 < K := by linarith
  have hf : (K * E4 + K) * h ^ 5 + (2 * E5 * h ^ 5 + 8 * K * E1 * h ^ 5 + 4 * (K * M) * h ^ 5 + 2 * (3 * K ^ 2 * E4 + K) * h ^ 5 + 4 * h ^ 5) = (K * E4 + 3 * K + 2 * E5 + 8 * K * E1 + 4 * (K * M) + 6 * K ^ 2 * E4 + 4) * h ^ 5 := by ring
  rw [hf]
  refine mul_le_mul_of_nonneg_right ?_ (pow_pos h0 5).le
  have q1 : K ≤ 8 * K ^ 2 := by nlinarith
  have q2 : 0 < K * M := by positivity
  have q3 : 0 < K ^ 2 * E4 := by positivity
  have q4 : 0 < K * E3 := by positivity
  linarith
theorem scal_b6 {h E1 : ℝ} (h0 : 0 < h) : 16 / h ^ 10 * (K * (E1 * h ^ 11)) = 16 * K * E1 * h := by field_simp
theorem coef_b {h : ℝ} (h0 : 0 < h) {ν c : ℂ} (hν : 1 / 2 ≤ ‖ν‖) (hc : h ^ 9 / 4 ≤ ‖c‖) : ‖2 * ((h ^ 4 : ℝ) : ℂ) * (((h ^ 5 : ℝ) : ℂ) * ν)⁻¹ * c⁻¹‖ ≤ 16 / h ^ 10 := by
  have a1 : ‖ν‖⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) two_pos]; linarith
  have a2 : ‖c‖⁻¹ ≤ 4 / h ^ 9 := by rw [inv_le_comm₀ (lt_of_lt_of_le (by positivity) hc) (by positivity), inv_div]; exact hc
  rw [norm_mul, norm_mul, norm_mul, _root_.norm_inv, _root_.norm_inv, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), mul_inv]
  simp only [Complex.norm_ofNat]
  calc _ ≤ 2 * h ^ 4 * ((h ^ 5)⁻¹ * 2) * (4 / h ^ 9) := by gcongr
    _ = _ := by field_simp; ring

theorem Dat.close {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (D : Dat E K z k) {ψ : E} {h M E3 : ℝ} {q : ℂ} (h0 : 0 < h) (h1 : h ≤ 1) (hM : 0 ≤ M) (m1 : ‖D.P1 ψ‖ ≤ h * M) (ma : ‖D.Pa ψ‖ ≤ h * M) (mb : ‖D.Pb ψ‖ ≤ h ^ 2 * M) (_md : ‖D.Pd ψ‖ ≤ M) (m3 : ‖D.P3 ψ‖ ≤ h ^ 2 * M)
    (hd : ‖D.Pd ψ + q • D.d‖ ≤ E3 * h) (he : ‖1 + q‖ ≤ K * E3 * h) : ‖ψ - D.d‖ ≤ (4 * M + E3 + K ^ 2 * E3) * h := by
  have hK := D.hK
  have b1 : ‖(1 + q) • D.d‖ ≤ K * E3 * h * K := by
    rw [norm_smul]; exact mul_le_mul he D.nd.1 (norm_nonneg _) ((norm_nonneg _).trans he)
  have b2 : h ^ 2 * M ≤ h * M := by
    have : h ^ 2 ≤ h := by nlinarith
    gcongr
  have a1 := norm_add_le (D.P1 ψ + D.Pa ψ + D.Pb ψ) (D.P3 ψ)
  have a2 := norm_add_le (D.P1 ψ + D.Pa ψ) (D.Pb ψ)
  have a3 := norm_add_le (D.P1 ψ) (D.Pa ψ)
  have a4 := norm_sub_le (D.Pd ψ + q • D.d) ((1 + q) • D.d)
  have a5 := norm_add_le (D.P1 ψ + D.Pa ψ + D.Pb ψ + D.P3 ψ) ((D.Pd ψ + q • D.d) - (1 + q) • D.d)
  have e1 : ψ - D.d = D.P1 ψ + D.Pa ψ + D.Pb ψ + D.P3 ψ + ((D.Pd ψ + q • D.d) - (1 + q) • D.d) := by
    conv_lhs => rw [D.sm ψ]
    rw [add_smul, one_smul]; abel
  rw [e1]
  have e2 : (4 * M + E3 + K ^ 2 * E3) * h = 4 * (h * M) + E3 * h + K * E3 * h * K := by ring
  rw [e2]; linarith

set_option maxHeartbeats 4000000 in
/-- **the leading terms** of the solution of `(λ - T_c) ψ = T_3 d` -/
theorem asym (hK : 1 ≤ K) : ∃ C : ℝ, 4 ≤ C ∧ ∀ h : ℝ, 0 < h → h * C ≤ 1 → ∀ (z k : ℝ), z = h ^ 2 → ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (D : Dat E K z k), ∀ ν : ℂ, Strip ν → ∀ ψ : E,
    lz h ν • ψ - (D.T1 ψ + D.T2 ψ + D.T3 ψ) + D.e ψ • D.T3 D.d = D.T3 D.d →
    ‖D.e ψ + 2 / ((1 + h * ν) * ν ^ 2)‖ ≤ C * h ∧ (D.e ψ = 1 → ‖ν‖ ≤ 2 → ‖D.W ψ - h ^ 4 * fph k 1‖ ≤ C * h ^ 5) := by
  obtain ⟨C₀, hC₀, hap⟩ := apriori hK
  have hK0 : 0 < K := by linarith
  set M := C₀ * K ^ 2 with hM
  have hM0 : 0 < M := by positivity
  set E1 := 6 * K ^ 3 * M + K ^ 3 with hE1
  set E2 := 3 * K ^ 3 * M + 2 * (K ^ 4 * M + K ^ 6 + K ^ 2 * M) with hE2
  set E3 := 16 * K * E1 + E2 with hE3
  set E4 := 4 * M + E3 + K ^ 2 * E3 with hE4
  set E5 := 4 * K * M + 2 * K * M with hE5
  have p1 : 0 < E1 := by positivity
  have p2 : 0 < E2 := by positivity
  have p3 : 0 < E3 := by positivity
  have p4 : 0 < E4 := by positivity
  have p5 : 0 < E5 := by positivity
  set E6 := K * E4 + 2 * E5 + 8 * K * E1 + 6 * (K * M) + 12 * K ^ 2 * E4 + 2 * K + 4 + 8 * K ^ 2 with hE6
  refine ⟨C₀ + K * E3 + E6, by have : 0 < K * E3 + E6 := by { positivity }
                               linarith, fun h h0 hC z k hz E _ _ D ν hν ψ heq => ?_⟩
  have pE6 : 0 < E6 := by positivity
  have hC' : h * C₀ ≤ 1 := by
    have : h * C₀ ≤ h * (C₀ + K * E3 + E6) := by gcongr; linarith [mul_pos hK0 p3]
    linarith
  have h4 : h ≤ 1 / 4 := by nlinarith
  have h1 : h ≤ 1 := by linarith
  obtain ⟨hl, hν0, hx0, l1, l2⟩ := quot_bd h0 h4 hν
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := strip_bd h0 h4 hν
  set l := lz h ν with hldef
  set x := 1 + (h : ℂ) * ν with hx
  have hlx : l = ((h ^ 4 : ℝ) : ℂ) * x := by rw [hldef]; unfold lz; push_cast; ring
  have n1 : ‖D.T1‖ ≤ K * h ^ 2 := D.nT.1.trans (le_of_eq (by rw [hz]))
  have n2 : ‖D.T2‖ ≤ K * (h ^ 2) ^ 2 := D.nT.2.1.trans (le_of_eq (by rw [hz]))
  have n3 : ‖D.T3‖ ≤ K * (h ^ 2) ^ 3 := D.nT.2.2.trans (le_of_eq (by rw [hz]))
  have hzc : (z : ℂ) = ((h ^ 2 : ℝ) : ℂ) := by rw [hz]
  have hz6 : z ^ 6 = h ^ 12 := by rw [hz]; ring
  have hz5 : (z : ℂ) ^ 5 = ((h ^ 10 : ℝ) : ℂ) := by rw [hzc]; push_cast; ring
  have hz0 : (z : ℂ) ≠ 0 := by rw [hzc]; exact_mod_cast (by positivity : h ^ 2 ≠ 0)
  obtain ⟨pp1, ppa, ppb, ppd, pp3⟩ := D.nP
  have hb : ‖D.T3 D.d‖ ≤ h ^ 6 * K ^ 2 := (opb n3 D.nd.1).trans (le_of_eq (by ring))
  obtain ⟨m1, ma, mb, md, m3⟩ := hap h h0 hC' z k hz D ν hν ψ (D.T3 D.d) (K ^ 2) (by positivity) hb heq
  obtain ⟨c1, ca, cb, cd, c3⟩ := D.comp hz0 heq
  have m1 : ‖D.P1 ψ‖ ≤ h * M := m1.trans (le_of_eq (by rw [hM]; ring))
  have ma : ‖D.Pa ψ‖ ≤ h * M := ma.trans (le_of_eq (by rw [hM]; ring))
  have mb : ‖D.Pb ψ‖ ≤ h ^ 2 * M := mb.trans (le_of_eq (by rw [hM]; ring))
  have md : ‖D.Pd ψ‖ ≤ M := md.trans (le_of_eq (by rw [hM]))
  have m3 : ‖D.P3 ψ‖ ≤ h ^ 2 * M := m3.trans (le_of_eq (by rw [hM]; ring))
  obtain ⟨t1, ta, tb, td, t3⟩ := D.t3 D.d
  rw [t1, add_zero] at c1
  rw [ta, add_zero] at ca
  rw [t1, sub_zero, map_add, td, add_zero] at cd
  rw [t3] at c3
  have hνl : l - (z : ℂ) ^ 2 = ((h ^ 5 : ℝ) : ℂ) * ν := by rw [hldef, hzc]; unfold lz; push_cast; ring
  rw [hνl] at ca cd
  have hν2 : 0 < ‖ν‖ := by linarith
  -- the pairs in one block
  have ha : ‖(l * (((h ^ 5 : ℝ) : ℂ) * ν)) • D.Pa ψ - ((h ^ 10 : ℝ) : ℂ) • D.a‖ ≤ E1 * h ^ 11 := by
    have b1 := D.two (y := D.T3 ψ - D.e ψ • D.T3 D.d + D.P3 0) (r := 0) h0 h1 hz hM0.le le_rfl (by simp) m1 ma mb md m3 rfl
    simp only [map_zero, add_zero, mul_zero] at b1
    have b2 := D.key D.d
    rw [D.da.1, D.da.2.1, mul_one, hz5, hz6] at b2
    have e1 : (l * (((h ^ 5 : ℝ) : ℂ) * ν)) • D.Pa ψ - ((h ^ 10 : ℝ) : ℂ) • D.a = D.Pa (D.T2 (D.T3 ψ - D.e ψ • D.T3 D.d)) + (D.Pa (D.T2 (D.T3 D.d)) - ((h ^ 10 : ℝ) : ℂ) • D.a) := by
      rw [mul_smul, ca, ← map_smul, ← map_smul, c3, map_add, map_add]; abel
    rw [e1]
    refine (norm_add_le _ _).trans ((add_le_add b1 b2).trans ?_)
    have : K * h ^ 12 * ‖D.d‖ ≤ K ^ 3 * h ^ 11 := by
      have q1 : h ^ 12 ≤ h ^ 11 := pow_le_pow_of_le_one h0.le h1 (by norm_num)
      have q2 : K ^ 2 ≤ K ^ 3 := pow_le_pow_right₀ hK (by norm_num)
      calc _ ≤ K * h ^ 11 * K := by gcongr; exact D.nd.1
        _ = K ^ 2 * h ^ 11 := by ring
        _ ≤ _ := by gcongr
    calc _ ≤ 6 * K ^ 3 * h ^ 11 * M + K ^ 3 * h ^ 11 := by gcongr
      _ = _ := by rw [hE1]; ring
  have hl0 : 0 < ‖l‖ := norm_pos_iff.2 hl
  have hh5 : ((h ^ 5 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : h ^ 5 ≠ 0)
  have hhc : (h : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  set c := l * (((h ^ 5 : ℝ) : ℂ) * ν) with hc
  have hc0 : c ≠ 0 := mul_ne_zero hl (mul_ne_zero hh5 hν0)
  have hcn : h ^ 9 / 4 ≤ ‖c‖ := by
    rw [hc, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc h ^ 9 / 4 = h ^ 4 / 2 * (h ^ 5 * (1 / 2)) := by ring
      _ ≤ _ := by gcongr
  have ha2 : ‖D.Pa ψ - (h / (x * ν) : ℂ) • D.a‖ ≤ 4 * E1 * h ^ 2 := by
    have e1 : D.Pa ψ - (h / (x * ν) : ℂ) • D.a = c⁻¹ • (c • D.Pa ψ - ((h ^ 10 : ℝ) : ℂ) • D.a) := by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hc0, one_smul, smul_smul]; congr 2
      rw [hc, hlx]; push_cast; field_simp
    rw [e1, norm_smul, _root_.norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 hc0)]
    calc _ ≤ E1 * h ^ 11 := ha
      _ = h ^ 9 / 4 * (4 * E1 * h ^ 2) := by ring
      _ ≤ _ := by gcongr
  -- the pairs in two blocks
  have hd : ‖D.Pd ψ + (2 / (x * ν ^ 2) : ℂ) • D.d‖ ≤ E3 * h := by
    set Y := (z : ℂ)⁻¹ • D.T2 (l • D.P1 ψ - D.T1 (D.P3 ψ)) + D.T2 (D.P3 ψ) with hY
    have b1 : ‖l • D.P1 ψ - D.T1 (D.P3 ψ)‖ ≤ ‖l‖ * (h * M) + K * h ^ 2 * (h ^ 2 * M) := by
      refine (norm_sub_le _ _).trans (add_le_add ?_ (opb n1 m3)); rw [norm_smul]; gcongr
    have b2 : ‖Y‖ ≤ K * h ^ 2 * (‖l‖ * (h * M) + K * h ^ 2 * (h ^ 2 * M)) + K * (h ^ 2) ^ 2 * (h ^ 2 * M) := by
      refine (norm_add_le _ _).trans (add_le_add ?_ (opb n2 m3))
      rw [norm_smul, _root_.norm_inv, hzc, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)]
      exact (opb n2 b1).trans (le_of_eq (by ring))
    have b3 : ‖D.Pd Y‖ ≤ E2 * h ^ 6 * ‖ν‖ := by
      refine (opb ppd b2).trans ?_
      exact scal_b3 hK h0 h1 hM0.le s1 l2
    have b4 : ‖D.R (c • D.Pa ψ - ((h ^ 10 : ℝ) : ℂ) • D.a)‖ ≤ K * (E1 * h ^ 11) := opb D.nR ha
    have e1 : D.Pd ψ + (2 / (x * ν ^ 2) : ℂ) • D.d = (((h ^ 5 : ℝ) : ℂ) * ν)⁻¹ • D.Pd Y - (2 * ((h ^ 4 : ℝ) : ℂ) * (((h ^ 5 : ℝ) : ℂ) * ν)⁻¹ * c⁻¹) • D.R (c • D.Pa ψ - ((h ^ 10 : ℝ) : ℂ) • D.a) := by
      have hq : ((h ^ 5 : ℝ) : ℂ) * ν ≠ 0 := mul_ne_zero hh5 hν0
      have e2 : D.Pd ψ = (((h ^ 5 : ℝ) : ℂ) * ν)⁻¹ • (-((2 * (z : ℂ) ^ 2) • D.R (D.Pa ψ)) + D.Pd Y) := by rw [← cd, smul_smul, inv_mul_cancel₀ hq, one_smul]
      have e3 : (2 / (x * ν ^ 2) : ℂ) = 2 * ((h ^ 4 : ℝ) : ℂ) * (((h ^ 5 : ℝ) : ℂ) * ν)⁻¹ * c⁻¹ * ((h ^ 10 : ℝ) : ℂ) := by
        rw [hc, hlx]; push_cast; field_simp
      have e4 : 2 * (z : ℂ) ^ 2 = 2 * ((h ^ 4 : ℝ) : ℂ) := by rw [hzc]; push_cast; ring
      have e5 : 2 * ((h ^ 4 : ℝ) : ℂ) * (((h ^ 5 : ℝ) : ℂ) * ν)⁻¹ * c⁻¹ * c = (((h ^ 5 : ℝ) : ℂ) * ν)⁻¹ * (2 * ((h ^ 4 : ℝ) : ℂ)) := by field_simp
      rw [e2, e3, map_sub, map_smul, map_smul, D.da.2.2.1, smul_sub, smul_smul _ c, e5, smul_smul _ (((h ^ 10 : ℝ) : ℂ)), e4, smul_add, smul_neg, smul_smul]; abel
    rw [e1]
    refine (norm_sub_le _ _).trans ?_
    have b5 : ‖(((h ^ 5 : ℝ) : ℂ) * ν)⁻¹ • D.Pd Y‖ ≤ E2 * h := by
      rw [norm_smul, _root_.norm_inv, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)]
      exact b3.trans (le_of_eq (by ring))
    have b6 : ‖(2 * ((h ^ 4 : ℝ) : ℂ) * (((h ^ 5 : ℝ) : ℂ) * ν)⁻¹ * c⁻¹) • D.R (c • D.Pa ψ - ((h ^ 10 : ℝ) : ℂ) • D.a)‖ ≤ 16 * K * E1 * h := by
      have hq := coef_b h0 s1 hcn
      rw [norm_smul]
      calc _ ≤ 16 / h ^ 10 * (K * (E1 * h ^ 11)) := mul_le_mul hq b4 (norm_nonneg _) (by positivity)
        _ = _ := scal_b6 h0
    calc _ ≤ E2 * h + 16 * K * E1 * h := add_le_add b5 b6
      _ = _ := by rw [hE3]; ring
  have he : ‖D.e ψ + 2 / (x * ν ^ 2)‖ ≤ K * E3 * h := by
    have b1 := opb D.nd.2.2 hd
    rw [map_add, map_smul, D.da.2.1, D.eP, smul_eq_mul, mul_one] at b1
    exact b1.trans (le_of_eq (by ring))
  refine ⟨he.trans (by gcongr; linarith), fun he1 hν3 => ?_⟩
  -- the eigenvector is close to `d`
  rw [he1] at he
  rw [he1, one_smul] at c3
  have h2h : ∀ {n m : ℕ}, m ≤ n → h ^ n ≤ h ^ m := fun hnm => pow_le_pow_of_le_one h0.le h1 hnm
  have hψd : ‖ψ - D.d‖ ≤ E4 * h := D.close h0 h1 hM0.le m1 ma mb md m3 hd he
  obtain ⟨w1, w2, w3, w4⟩ := D.nW
  -- the scalars
  set u := D.ep ψ with hu
  set va := D.VV (D.Pa ψ) with hva
  set vb := D.VV (D.Pb ψ) with hvb
  set v3 := D.VV (D.P3 ψ) with hv3
  set y3 := D.V2 (D.P3 ψ) - 2 * D.VV (D.P3 ψ) with hy3
  have f1 : D.VV ψ = u + va + vb + v3 := by
    conv_lhs => rw [D.sm ψ]
    simp only [map_add]; rw [(D.v1 ψ).1, (D.va ψ).2.2.2, add_zero]
  have f2 : D.V2 ψ = u + 2 * va + 2 * vb + (y3 + 2 * v3) := by
    conv_lhs => rw [D.sm ψ]
    simp only [map_add]; rw [(D.v1 ψ).2, (D.va ψ).1, (D.va ψ).2.1, (D.va ψ).2.2.1, add_zero, hy3]; ring
  have f3 : D.VV ψ = ((h ^ 2 : ℝ) : ℂ) * x * u := by
    have b1 := congrArg D.P1 heq
    simp only [map_add, map_sub, map_smul, (D.t1 ψ).1, (D.t2 ψ).1, (D.t3 ψ).1, t1, smul_zero, add_zero] at b1
    have b2 := congrArg D.ep (sub_eq_zero.1 b1)
    rw [map_smul, (D.ept ψ).2, (D.ept ψ).1, smul_eq_mul, ← hu, hlx, hzc] at b2
    have hh2 : ((h ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : h ^ 2 ≠ 0)
    refine mul_left_cancel₀ hh2 ?_
    rw [← b2]; push_cast; ring
  have xb : ‖x‖ ≤ 2 := by
    rw [hx]; refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg h0.le]
    calc 1 + h * ‖ν‖ ≤ 1 + 1 / 4 * 2 := by gcongr
      _ ≤ 2 := by norm_num
  have hub : ‖u‖ ≤ K * M * h := by rw [hu, ← (D.ept ψ).2]; exact (opb w2 m1).trans (le_of_eq (by ring))
  have hvbb : ‖vb‖ ≤ K * M * h ^ 2 := (opb w3 mb).trans (le_of_eq (by ring))
  have hv3b : ‖v3‖ ≤ K * M * h ^ 2 := (opb w3 m3).trans (le_of_eq (by ring))
  have f4 : ‖u + va‖ ≤ E5 * h ^ 2 := by
    have e1 : u + va = ((h ^ 2 : ℝ) : ℂ) * x * u - vb - v3 := by rw [← f3, f1]; ring
    rw [e1]
    have b1 : ‖((h ^ 2 : ℝ) : ℂ) * x * u‖ ≤ h ^ 2 * 2 * (K * M * h) := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; gcongr
    refine (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add b1 hvbb)) hv3b).trans ?_)
    exact scal_f4 hK0 hM0 h0 h1
  have f5 : ‖va - (h / (x * ν) : ℂ) * D.VV D.a‖ ≤ 4 * K * E1 * h ^ 2 := by
    have b1 := opb w3 ha2
    rw [map_sub, map_smul, smul_eq_mul] at b1; exact b1.trans (le_of_eq (by ring))
  have hTd : ‖D.T3 (ψ - D.d)‖ ≤ K * E4 * h ^ 7 := (opb n3 hψd).trans (le_of_eq (by ring))
  have f6 : ‖l * y3 - ((h ^ 6 : ℝ) : ℂ) * (D.VV D.a + fph k 1)‖ ≤ (3 * K ^ 2 * E4 + K) * h ^ 7 := by
    have e0 : l • D.P3 ψ = D.T3 D.d + D.T3 (ψ - D.d) := by rw [c3, map_sub]; abel
    have e1 : l * y3 = (D.V2 (D.T3 D.d) - 2 * D.VV (D.T3 D.d)) + (D.V2 (D.T3 (ψ - D.d)) - 2 * D.VV (D.T3 (ψ - D.d))) := by
      have a1 := congrArg D.V2 e0; have a2 := congrArg D.VV e0
      rw [map_smul, map_add, smul_eq_mul] at a1 a2
      rw [hy3, mul_sub, a1, show l * (2 * D.VV (D.P3 ψ)) = 2 * (l * D.VV (D.P3 ψ)) by ring, a2]; ring
    have b1 := D.vv
    have e2 : (z : ℂ) ^ 3 = ((h ^ 6 : ℝ) : ℂ) := by rw [hzc]; push_cast; ring
    have e3 : z ^ 4 = h ^ 8 := by rw [hz]; ring
    rw [e2, e3] at b1
    have b2 := opb w4 hTd; have b3 := opb w3 hTd
    have b4 : ‖D.V2 (D.T3 (ψ - D.d)) - 2 * D.VV (D.T3 (ψ - D.d))‖ ≤ 3 * (K * (K * E4 * h ^ 7)) := by
      refine (norm_sub_le _ _).trans ?_; rw [norm_mul]; simp only [Complex.norm_ofNat]; linarith
    rw [e1, add_sub_right_comm]
    refine (norm_add_le _ _).trans ((add_le_add b1 b4).trans ?_)
    have := h2h (show 7 ≤ 8 by norm_num)
    calc _ ≤ K * h ^ 7 + 3 * (K * (K * E4 * h ^ 7)) := by gcongr
      _ = _ := by ring
  have f7 : ‖x⁻¹ - 1‖ ≤ 4 * h := by
    have e1 : x⁻¹ - 1 = -(h * ν) * x⁻¹ := by rw [hx] at hx0 ⊢; field_simp; ring
    rw [e1, norm_mul, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg h0.le, _root_.norm_inv]
    have : ‖x‖⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) two_pos]; linarith
    calc _ ≤ h * 2 * 2 := by gcongr
      _ = _ := by ring
  -- everything together
  have hW : ‖D.W ψ - (D.VV ψ + ((h ^ 2 : ℝ) : ℂ) * D.V2 ψ)‖ ≤ (K * E4 + K) * h ^ 5 := by
    have b1 := D.ww (ψ - D.d)
    have vd : D.VV D.d = 0 := by rw [← D.da.1, (D.va _).2.2.2]
    have v2d : D.V2 D.d = 0 := by rw [← D.da.1, (D.va _).2.2.1]
    rw [map_sub, map_sub, map_sub, vd, v2d, sub_zero, sub_zero, hzc] at b1
    have b2 := D.wd
    have e1 : z ^ 2 = h ^ 4 := by rw [hz]; ring
    have e2 : z ^ 3 = h ^ 6 := by rw [hz]; ring
    rw [e1] at b1; rw [e2] at b2
    have e3 : D.W ψ - (D.VV ψ + ((h ^ 2 : ℝ) : ℂ) * D.V2 ψ) = (D.W ψ - D.W D.d - D.VV ψ - ((h ^ 2 : ℝ) : ℂ) * D.V2 ψ) + D.W D.d := by ring
    rw [e3]
    refine (norm_add_le _ _).trans ((add_le_add b1 b2).trans ?_)
    have := h2h (show 5 ≤ 6 by norm_num)
    calc _ ≤ K * h ^ 4 * (E4 * h) + K * h ^ 5 := by gcongr
      _ = _ := by ring
  have hmain : D.VV ψ + ((h ^ 2 : ℝ) : ℂ) * D.V2 ψ - h ^ 4 * fph k 1 =
      ((h ^ 3 : ℝ) : ℂ) * ν * (u + va) - ((h ^ 3 : ℝ) : ℂ) * ν * (va - (h / (x * ν) : ℂ) * D.VV D.a) + 2 * ((h ^ 4 : ℝ) : ℂ) * x * u +
        ((h ^ 2 : ℝ) : ℂ) * (l⁻¹ * (l * y3 - ((h ^ 6 : ℝ) : ℂ) * (D.VV D.a + fph k 1))) + ((h ^ 4 : ℝ) : ℂ) * (x⁻¹ - 1) * fph k 1 := by
    have g1 : D.V2 ψ = 2 * D.VV ψ - u + y3 := by rw [f2, f1]; ring
    have g2 : l⁻¹ * (l * y3 - ((h ^ 6 : ℝ) : ℂ) * (D.VV D.a + fph k 1)) = y3 - ((h ^ 2 : ℝ) : ℂ) * x⁻¹ * (D.VV D.a + fph k 1) := by
      rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hl, one_mul, hlx]; push_cast; field_simp
    rw [g1, f3, g2]
    have g3 : ((h ^ 3 : ℝ) : ℂ) * ν * (va - (h / (x * ν) : ℂ) * D.VV D.a) = ((h ^ 3 : ℝ) : ℂ) * ν * va - ((h ^ 4 : ℝ) : ℂ) * x⁻¹ * D.VV D.a := by push_cast; field_simp
    rw [g3, hx]; push_cast; ring
  have r1 : ‖((h ^ 3 : ℝ) : ℂ) * ν * (u + va)‖ ≤ 2 * E5 * h ^ 5 := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc _ ≤ h ^ 3 * 2 * (E5 * h ^ 2) := by gcongr
      _ = _ := by ring
  have r2 : ‖((h ^ 3 : ℝ) : ℂ) * ν * (va - (h / (x * ν) : ℂ) * D.VV D.a)‖ ≤ 8 * K * E1 * h ^ 5 := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc _ ≤ h ^ 3 * 2 * (4 * K * E1 * h ^ 2) := by gcongr
      _ = _ := by ring
  have r3 : ‖2 * ((h ^ 4 : ℝ) : ℂ) * x * u‖ ≤ 4 * (K * M) * h ^ 5 := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; simp only [Complex.norm_ofNat]
    calc _ ≤ 2 * h ^ 4 * 2 * (K * M * h) := by gcongr
      _ = _ := by ring
  have r4 : ‖((h ^ 2 : ℝ) : ℂ) * (l⁻¹ * (l * y3 - ((h ^ 6 : ℝ) : ℂ) * (D.VV D.a + fph k 1)))‖ ≤ 2 * (3 * K ^ 2 * E4 + K) * h ^ 5 := by
    rw [norm_mul, norm_mul, _root_.norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have : ‖l‖⁻¹ ≤ 2 / h ^ 4 := by rw [inv_le_comm₀ hl0 (by positivity), inv_div]; exact l1
    calc _ ≤ h ^ 2 * (2 / h ^ 4 * ((3 * K ^ 2 * E4 + K) * h ^ 7)) := by gcongr
      _ = _ := by field_simp
  have r5 : ‖((h ^ 4 : ℝ) : ℂ) * (x⁻¹ - 1) * fph k 1‖ ≤ 4 * h ^ 5 := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), fph_norm, mul_one]
    calc _ ≤ h ^ 4 * (4 * h) := by gcongr
      _ = _ := by ring
  have e9 : D.W ψ - h ^ 4 * fph k 1 = (D.W ψ - (D.VV ψ + ((h ^ 2 : ℝ) : ℂ) * D.V2 ψ)) + (D.VV ψ + ((h ^ 2 : ℝ) : ℂ) * D.V2 ψ - h ^ 4 * fph k 1) := by ring
  rw [e9]
  refine (norm_add_le _ _).trans ?_
  have hsum : ‖D.VV ψ + ((h ^ 2 : ℝ) : ℂ) * D.V2 ψ - h ^ 4 * fph k 1‖ ≤ 2 * E5 * h ^ 5 + 8 * K * E1 * h ^ 5 + 4 * (K * M) * h ^ 5 + 2 * (3 * K ^ 2 * E4 + K) * h ^ 5 + 4 * h ^ 5 := by
    rw [hmain]
    exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add r1 r2)) r3)) r4)) r5)
  exact (add_le_add hW hsum).trans (scal_end hK h0 hM0 p1 p3 p4 p5 (by linarith only [hC₀]))

end Fences.LS

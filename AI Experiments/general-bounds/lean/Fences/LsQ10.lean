import Fences.LsQ9

/-! The transfer operator has the properties `Dat`. (For [Theorem 27.1].) -/

namespace Fences.LS
open Finset
open Complex (I)

/-! ### expansions of `F` -/

variable {η z k : ℝ}

open Classical in
theorem Fz_first (hη : 0 < η) (hzc : η < zc) (hz : 0 ≤ z) (hzη : z ≤ η) {R : Rel2} (hR : IsSt R) : (if One R then (1 : ℝ) else 0) ≤ Fz z R ∧ Fz z R ≤ (if One R then 1 else 0) + z / η * Fz η R := by
  obtain ⟨s1, e1⟩ := Fz_eq hη hzc hz hzη hR
  obtain ⟨s2, e2⟩ := Fz_eq hη hzc hη.le le_rfl hR
  have h0 : ∀ S, 0 ≤ (if Tc R S then z ^ S.card else 0) * Fz z (nx R S) := fun S => mul_nonneg (by split_ifs <;> positivity) (Fz_nn hz _)
  have hb : ∀ S, (if Tc R S then z ^ S.card else 0) * Fz z (nx R S) ≤ z / η * ((if Tc R S then η ^ S.card else 0) * Fz η (nx R S)) := fun S => by
    by_cases h : Tc R S
    · rw [ite_eq_left h, ite_eq_left h]
      have hS := h.ne hR
      have hc : 1 ≤ S.card := card_pos.2 hS
      have h1 : z ^ S.card ≤ z / η * η ^ S.card := by
        have : z ^ S.card = (z / η) ^ S.card * η ^ S.card := by rw [← mul_pow, div_mul_cancel₀ _ hη.ne']
        rw [this]; gcongr
        exact pow_le_of_le_one (by positivity) ((div_le_one hη).2 hzη) (by omega)
      have h2 := Fz_mono hη hzc hz hzη (st_nx hR.sy hS)
      calc _ ≤ (z / η * η ^ S.card) * Fz η (nx R S) := mul_le_mul h1 h2 (Fz_nn hz _) (by positivity)
        _ = _ := by ring
    · rw [ite_eq_right h, ite_eq_right h]; simp
  have h3 : ∑' S, (if Tc R S then η ^ S.card else 0) * Fz η (nx R S) ≤ Fz η R := by
    rw [e2]; have : (0 : ℝ) ≤ if One R then 1 else 0 := by { split_ifs <;> norm_num }
    linarith
  constructor
  · rw [e1]; exact le_add_of_nonneg_right (tsum_nonneg h0)
  · rw [e1]
    have h4 := s1.tsum_le_tsum hb (s2.mul_left (z / η))
    rw [tsum_mul_left] at h4
    have : z / η * ∑' S, (if Tc R S then η ^ S.card else 0) * Fz η (nx R S) ≤ z / η * Fz η R := by gcongr
    linarith

open Classical in
/-- up to the second order -/
theorem Fz_second (hη : 0 < η) (hzc : η < zc) (hz : 0 ≤ z) (hzη : z ≤ η) {R : Rel2} (hR : IsSt R) :
    |Fz z R - (if One R then 1 + z * (spp R).card * Fz z (sg 0) else 0)| ≤ (z / η) ^ 2 * Fz η R := by
  obtain ⟨s1, e1⟩ := Fz_eq hη hzc hz hzη hR
  obtain ⟨s2, e2⟩ := Fz_eq hη hzc hη.le le_rfl hR
  let f : Finset ℤ → ℝ := fun S => (if Tc R S then z ^ S.card else 0) * Fz z (nx R S)
  let f1 : Finset ℤ → ℝ := fun S => if S.card = 1 then f S else 0
  have hsF : ∀ x, Fz z (sg x) = Fz z (sg 0) := fun x => by rw [show sg x = sh x (sg 0) by rw [sh_sg, zero_add], Fz_sh]
  have h1 : HasSum f1 (if One R then z * (spp R).card * Fz z (sg 0) else 0) := by
    let s : Finset (Finset ℤ) := (spp R).image fun x => {x}
    have e : ∑ S ∈ s, f1 S = if One R then z * (spp R).card * Fz z (sg 0) else 0 := by
      simp only [s]; rw [sum_image fun x _ y _ h => singleton_injective h]
      by_cases ho : One R
      · rw [ite_eq_left ho]
        have : ∀ x ∈ spp R, f1 {x} = z * Fz z (sg 0) := fun x hx => by
          simp only [f1, f, card_singleton, if_true, pow_one]; rw [ite_eq_left ((tc_one hR x).2 ⟨ho, hx⟩), nx_one, hsF]
        rw [sum_congr rfl this, sum_const, nsmul_eq_mul]; ring
      · rw [ite_eq_right ho]
        refine sum_eq_zero fun x _ => ?_
        simp only [f1, f, card_singleton, if_true, pow_one]; rw [ite_eq_right fun h => ho ((tc_one hR x).1 h).1, zero_mul]
    rw [← e]
    refine hasSum_sum_of_ne_finset_zero fun S hS => ?_
    simp only [f1]; split_ifs with hc
    · obtain ⟨x, rfl⟩ := card_eq_one.1 hc
      simp only [f]; rw [ite_eq_right fun h => hS (mem_image.2 ⟨x, ((tc_one hR x).1 h).2, rfl⟩), zero_mul]
    · rfl
  have hb : ∀ S, ‖f S - f1 S‖ ≤ (z / η) ^ 2 * ((if Tc R S then η ^ S.card else 0) * Fz η (nx R S)) := fun S => by
    have hr : 0 ≤ (z / η) ^ 2 * ((if Tc R S then η ^ S.card else 0) * Fz η (nx R S)) := mul_nonneg (by positivity) (mul_nonneg (by split_ifs <;> positivity) (Fz_nn hη.le _))
    by_cases hc : S.card = 1
    · simp only [f1]; rw [ite_eq_left hc, sub_self, norm_zero]; exact hr
    · simp only [f1]; rw [ite_eq_right hc, sub_zero]
      by_cases h : Tc R S
      · have hS := h.ne hR
        have hc2 : 2 ≤ S.card := by have := card_pos.2 hS; omega
        have h2 := Fz_mono hη hzc hz hzη (st_nx hR.sy hS)
        have h3 : z ^ S.card ≤ (z / η) ^ 2 * η ^ S.card := by
          have h5 : z ^ S.card = (z / η) ^ S.card * η ^ S.card := by rw [← mul_pow, div_mul_cancel₀ _ hη.ne']
          have h6 : (z / η) ^ S.card ≤ (z / η) ^ 2 := pow_le_pow_of_le_one (by positivity) ((div_le_one hη).2 hzη) hc2
          rw [h5]; gcongr
        simp only [f]; rw [ite_eq_left h, ite_eq_left h]
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (Fz_nn hz _))]
        calc _ ≤ ((z / η) ^ 2 * η ^ S.card) * Fz η (nx R S) := mul_le_mul h3 h2 (Fz_nn hz _) (by positivity)
          _ = _ := by ring
      · simp only [f]; rw [ite_eq_right h, zero_mul, norm_zero]; exact hr
  have h2 := tsum_of_norm_bounded (s2.mul_left ((z / η) ^ 2)).hasSum hb
  rw [s1.tsum_sub h1.summable, h1.tsum_eq, tsum_mul_left, Real.norm_eq_abs] at h2
  have h3 : ∑' S, (if Tc R S then η ^ S.card else 0) * Fz η (nx R S) ≤ Fz η R := by
    rw [e2]; have : (0 : ℝ) ≤ if One R then 1 else 0 := by { split_ifs <;> norm_num }
    linarith
  have e3 : Fz z R - (if One R then 1 + z * (spp R).card * Fz z (sg 0) else 0) = ∑' S, f S - (if One R then z * (spp R).card * Fz z (sg 0) else 0) := by
    rw [e1]; split_ifs <;> ring
  rw [e3]
  exact h2.trans (by gcongr)

/-- the state `d` has only futures with at least three cells -/
theorem Fz_d (hη : 0 < η) (hzc : η < zc) (hz : 0 ≤ z) (hzη : 2 * z ≤ η) : Fz z (dg {0, 2}) ≤ 2 * (2 / η) ^ 3 * NN η (dg {0, 2}) * z ^ 3 := by
  classical
  have hR : IsSt (dg {0, 2}) := st_dg ⟨0, by simp⟩ (by simp)
  have hz1 : z ≤ 1 / 2 := by have := zc_lt; linarith
  obtain ⟨s1, e1⟩ := Fz_eq hη hzc hz (by linarith) hR
  obtain ⟨s2, e2⟩ := NN_tail hη hzc hz hzη hR 3
  have hc : ({0, 2} : Finset ℤ).card = 2 := rfl
  rw [ite_eq_right (one_dg hc), zero_add] at e1
  have hF := Fz_nn hz (dg {0, 2})
  have s3 : HasSum (fun S : Finset ℤ => if S = {0, 2} then z ^ 2 * Fz z (dg {0, 2}) else 0) (z ^ 2 * Fz z (dg {0, 2})) := hasSum_ite_eq _ _
  have hb : ∀ S, (if Tc (dg {0, 2}) S then z ^ S.card else 0) * Fz z (nx (dg {0, 2}) S) ≤ (if S = {0, 2} then z ^ 2 * Fz z (dg {0, 2}) else 0) + (if Tc (dg {0, 2}) S ∧ 3 ≤ S.card then z ^ S.card else 0) * NN η (nx (dg {0, 2}) S) := fun S => by
    have hN : 0 ≤ NN η (nx (dg {0, 2}) S) := mul_nonneg (by positivity) (Fz_nn hη.le _)
    by_cases h : Tc (dg {0, 2}) S
    · have hsub := tc_dg.1 h
      by_cases h1 : S = {0, 2}
      · have : nx (dg {0, 2}) S = dg {0, 2} := by rw [h1]; exact nx_diag (by rintro ⟨x, hx, hx1⟩; simp at hx hx1; omega) fun x _ y _ hp => (mem_dg.1 hp).2
        rw [ite_eq_left h, ite_eq_left h1, this, h1, hc]
        refine le_add_of_nonneg_right (mul_nonneg (by split_ifs <;> positivity) ?_)
        rw [← this]; exact hN
      · have h3 : 3 ≤ S.card := by
          have := card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hsub, fun h => h1 h.symm⟩); rw [hc] at this; omega
        rw [ite_eq_left h, ite_eq_right h1, ite_eq_left ⟨h, h3⟩, zero_add]
        gcongr
        exact (Fz_mono hη hzc hz (by linarith) (st_nx hR.sy (h.ne hR))).trans (F_le_NN hη _)
    · rw [ite_eq_right h, zero_mul]
      refine add_nonneg (by split_ifs <;> positivity) (mul_nonneg (by split_ifs <;> positivity) hN)
  have h4 := s1.tsum_le_tsum hb (s3.summable.add s2)
  rw [s3.summable.tsum_add s2, s3.tsum_eq, ← e1] at h4
  have h5 : z ^ 2 * Fz z (dg {0, 2}) ≤ 1 / 2 * Fz z (dg {0, 2}) := by gcongr; nlinarith
  have e5 : 2 * (2 / η) ^ 3 * NN η (dg {0, 2}) * z ^ 3 = 2 * ((2 * z / η) ^ 3 * NN η (dg {0, 2})) := by ring
  rw [e5]; linarith

/-! ### functionals -/

noncomputable def wk (k : ℝ) (S : Finset ℤ) : ℂ := ∑ x ∈ S, fph k x
theorem wk_norm (k : ℝ) (S : Finset ℤ) : ‖wk k S‖ ≤ S.card := by
  refine (norm_sum_le _ _).trans ?_; simp [fph_norm]
theorem wk_sh (k : ℝ) (a : ℤ) (S : Finset ℤ) : wk k (shS a S) = fph k a * wk k S := by
  unfold wk shS; rw [sum_image fun x _ y _ h => add_left_injective a h, mul_sum]
  exact sum_congr rfl fun x _ => by rw [fph_add, mul_comm]
theorem card_two (n : ℕ) : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast (Nat.lt_two_pow_self).le
theorem sq_two (n : ℕ) : (n : ℝ) * n ≤ 2 * 2 ^ n := by
  have : n * n ≤ 2 * 2 ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rcases Nat.lt_or_ge n 3 with h | h
      · interval_cases n <;> norm_num
      · rw [pow_succ]; nlinarith
  exact_mod_cast this

theorem eqg (hη : 0 < η) (hzc : η < zc) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {Φ Ψ : ES →L[ℂ] F} (h : ∀ R, IsSt R → Φ (br η k R) = Ψ (br η k R)) (g : ES) : Φ g = Ψ g := by rw [ES_ext hη hzc h]

open Classical in
/-- an operator after a transition -/
theorem opT (hη : 0 < η) (hzc : η < zc) (hz : 0 ≤ z) (hzη : 2 * z ≤ η) {q : Rel2 → Finset ℤ → Prop} {T : ES →L[ℂ] ES} (hT : ∀ R, IsSt R → T (br η k R) = ∑' S, ct η k z q R S) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] (Φ : ES →L[ℂ] F) {R : Rel2} (hR : IsSt R) :
    Φ (T (br η k R)) = ∑' S, (if Tc R S ∧ q R S then ((z ^ S.card : ℝ) : ℂ) else 0) • Φ (br η k (nx R S)) := by
  rw [hT R hR, Φ.map_tsum (ct_sum hη hzc hz hzη hR (m := 0) fun _ _ => Nat.zero_le _).1]
  exact tsum_congr fun S => by unfold ct; rw [map_smul]

end Fences.LS

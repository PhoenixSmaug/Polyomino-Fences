import Fences.LsQ10

/-! The transfer operator has the properties `Dat`, second part. (For [Theorem 27.1].) -/

namespace Fences.LS
open Finset
open Complex (I)

variable {η z k : ℝ}

/-! ### the types of the states -/

def ty1 (R : Rel2) : Prop := (spp R).card = 1
def tya (R : Rel2) : Prop := (spp R).card = 2 ∧ One R ∧ ¬ Adjp (spp R)
def tyb (R : Rel2) : Prop := (spp R).card = 2 ∧ One R ∧ Adjp (spp R)
def tyd (R : Rel2) : Prop := (spp R).card = 2 ∧ ¬ One R
def ty3 (R : Rel2) : Prop := 3 ≤ (spp R).card

theorem adj_sh (a : ℤ) (S : Finset ℤ) : Adjp (shS a S) ↔ Adjp S := by
  unfold Adjp; constructor
  · rintro ⟨x, h1, h2⟩; exact ⟨x - a, mem_shS.1 h1, by have := mem_shS.1 h2; rwa [show x + 1 - a = x - a + 1 by ring] at this⟩
  · rintro ⟨x, h1, h2⟩; exact ⟨x + a, mem_shS.2 (by simpa using h1), mem_shS.2 (by rw [show x + a + 1 - a = x + 1 by ring]; exact h2)⟩
theorem cd_sh (a : ℤ) (R : Rel2) : (spp (sh a R)).card = (spp R).card := by rw [spp_sh, shS_card]
theorem ty1_sh (a : ℤ) (R : Rel2) : ty1 (sh a R) ↔ ty1 R := by unfold ty1; rw [cd_sh]
theorem tya_sh (a : ℤ) (R : Rel2) : tya (sh a R) ↔ tya R := by unfold tya; rw [cd_sh, one_sh, spp_sh, adj_sh]
theorem tyb_sh (a : ℤ) (R : Rel2) : tyb (sh a R) ↔ tyb R := by unfold tyb; rw [cd_sh, one_sh, spp_sh, adj_sh]
theorem tyd_sh (a : ℤ) (R : Rel2) : tyd (sh a R) ↔ tyd R := by unfold tyd; rw [cd_sh, one_sh]
theorem ty3_sh (a : ℤ) (R : Rel2) : ty3 (sh a R) ↔ ty3 R := by unfold ty3; rw [cd_sh]

theorem ty1_ex {R : Rel2} (hR : IsSt R) (h : ty1 R) : ∃ x, R = sg x := by
  obtain ⟨x, hx⟩ := card_eq_one.1 h
  have h1 : One R := fun u hu v hv => by
    rw [hx, mem_singleton] at hu hv; subst hu; subst hv; exact (mem_spp hR).1 (by rw [hx]; simp)
  exact ⟨x, by rw [one_eq hR h1, hx, sg_fl]⟩
theorem one_sg (x : ℤ) : One (sg x) := by rw [sg_fl]; exact one_fl _

/-- every state has exactly one type -/
theorem ty_cases {R : Rel2} (hR : IsSt R) : (ty1 R ∧ ¬ tya R ∧ ¬ tyb R ∧ ¬ tyd R ∧ ¬ ty3 R) ∨ (¬ ty1 R ∧ tya R ∧ ¬ tyb R ∧ ¬ tyd R ∧ ¬ ty3 R) ∨ (¬ ty1 R ∧ ¬ tya R ∧ tyb R ∧ ¬ tyd R ∧ ¬ ty3 R) ∨
    (¬ ty1 R ∧ ¬ tya R ∧ ¬ tyb R ∧ tyd R ∧ ¬ ty3 R) ∨ (¬ ty1 R ∧ ¬ tya R ∧ ¬ tyb R ∧ ¬ tyd R ∧ ty3 R) := by
  have h0 : 0 < (spp R).card := card_pos.2 hR.spp_ne
  unfold ty1 tya tyb tyd ty3
  rcases (by omega : (spp R).card = 1 ∨ (spp R).card = 2 ∨ 3 ≤ (spp R).card) with h | h | h
  · left; simp [h]
  · by_cases h1 : One R <;> by_cases h2 : Adjp (spp R) <;> simp [h, h1, h2]
  · right; right; right; right
    have a1 : (spp R).card ≠ 1 := by omega
    have a2 : (spp R).card ≠ 2 := by omega
    simp [h, a1, a2]

/-! ### projections after a transition -/

theorem projT (hη : 0 < η) (hzc : η < zc) (hz : 0 ≤ z) (hzη : 2 * z ≤ η) {q : Rel2 → Finset ℤ → Prop} {T : ES →L[ℂ] ES} (hT : ∀ R, IsSt R → T (br η k R) = ∑' S, ct η k z q R S) {P : ES →L[ℂ] ES}
    (h : ∀ R S, IsSt R → Tc R S → q R S → P (br η k (nx R S)) = br η k (nx R S)) (g : ES) : P (T g) = T g := by
  refine eqg (k := k) hη hzc (Φ := P.comp T) (Ψ := T) (fun R hR => ?_) g
  rw [ContinuousLinearMap.comp_apply, opT hη hzc hz hzη hT P hR, hT R hR]
  refine tsum_congr fun S => ?_
  unfold ct; by_cases hc : Tc R S ∧ q R S
  · rw [h R S hR hc.1 hc.2]
  · rw [ite_eq_right hc]; simp
theorem proj0 (hη : 0 < η) (hzc : η < zc) (hz : 0 ≤ z) (hzη : 2 * z ≤ η) {q : Rel2 → Finset ℤ → Prop} {T : ES →L[ℂ] ES} (hT : ∀ R, IsSt R → T (br η k R) = ∑' S, ct η k z q R S) {P : ES →L[ℂ] ES}
    (h : ∀ R S, IsSt R → Tc R S → q R S → P (br η k (nx R S)) = 0) (g : ES) : P (T g) = 0 := by
  refine eqg (k := k) hη hzc (Φ := P.comp T) (Ψ := 0) (fun R hR => ?_) g
  rw [ContinuousLinearMap.comp_apply, opT hη hzc hz hzη hT P hR, ContinuousLinearMap.zero_apply]
  refine (tsum_congr fun S => ?_).trans tsum_zero
  by_cases hc : Tc R S ∧ q R S
  · rw [h R S hR hc.1 hc.2, smul_zero]
  · rw [ite_eq_right hc]; simp

/-! ### the operators on the states with at most two cells -/

section vals
variable (hη : 0 < η) (hzc : η < zc) (hz : 0 ≤ z) (hzη : 2 * z ≤ η) {T1 T2 : ES →L[ℂ] ES}
include hη hzc hz hzη

theorem T1_one (h1 : ∀ R, IsSt R → T1 (br η k R) = ∑' S, ct η k z (fun _ S => S.card = 1) R S) {R : Rel2} (hR : IsSt R) (ho : One R) : T1 (br η k R) = (z : ℂ) • ∑ x ∈ spp R, br η k (sg x) := by
  classical
  rw [h1 R hR, tsum_eq_sum (s := (spp R).image fun x => {x}) fun S hS => ?_, sum_image fun x _ y _ h => singleton_injective h, smul_sum]
  · refine sum_congr rfl fun x hx => ?_
    unfold ct; rw [ite_eq_left ⟨(tc_one hR x).2 ⟨ho, hx⟩, card_singleton x⟩, nx_one, card_singleton, pow_one]
  · unfold ct; rw [ite_eq_right, zero_smul]
    rintro ⟨h2, h3⟩
    obtain ⟨x, rfl⟩ := card_eq_one.1 h3
    exact hS (mem_image.2 ⟨x, ((tc_one hR x).1 h2).2, rfl⟩)
theorem T1_two (h1 : ∀ R, IsSt R → T1 (br η k R) = ∑' S, ct η k z (fun _ S => S.card = 1) R S) {R : Rel2} (hR : IsSt R) (ho : ¬ One R) : T1 (br η k R) = 0 := by
  rw [h1 R hR]
  refine (tsum_congr fun S => ?_).trans tsum_zero
  unfold ct; rw [ite_eq_right, zero_smul]
  rintro ⟨h2, h3⟩
  obtain ⟨x, rfl⟩ := card_eq_one.1 h3
  exact ho ((tc_one hR x).1 h2).1

theorem T2_sum (h2 : ∀ R, IsSt R → T2 (br η k R) = ∑' S, ct η k z (fun _ S => S.card = 2) R S) {R : Rel2} (hR : IsSt R) : HasSum (ct η k z (fun _ S => S.card = 2) R) (T2 (br η k R)) := by
  rw [h2 R hR]; exact (ct_sum hη hzc hz hzη hR (m := 0) fun _ _ => Nat.zero_le _).1.hasSum

/-- pairs in one block -/
theorem T2_one (h2 : ∀ R, IsSt R → T2 (br η k R) = ∑' S, ct η k z (fun _ S => S.card = 2) R S) {R : Rel2} (hR : IsSt R) (hc : (spp R).card = 2) (ho : One R) :
    T2 (br η k R) = ((z : ℂ) ^ 2) • br η k R - (2 * (z : ℂ) ^ 2) • br η k (ini (spp R)) + T2 (∑ x ∈ spp R, br η k (sg x)) := by
  classical
  obtain ⟨p, q, hpq, e⟩ := pair_ex hc
  have hR' := one_eq hR ho
  set S₀ := spp R with hS₀
  have hz2 : ((z ^ 2 : ℝ) : ℂ) = (z : ℂ) ^ 2 := by push_cast; ring
  rw [show ∑ x ∈ S₀, br η k (sg x) = br η k (sg p) + br η k (sg q) by rw [e, sum_pair hpq.ne], map_add]
  have s1 := T2_sum (k := k) hη hzc hz hzη h2 (st_sg p); have s2 := T2_sum (k := k) hη hzc hz hzη h2 (st_sg q)
  have s3 : HasSum (fun S : Finset ℤ => if S = S₀ then ((z : ℂ) ^ 2) • br η k R - (2 * (z : ℂ) ^ 2) • br η k (ini S₀) else 0) (((z : ℂ) ^ 2) • br η k R - (2 * (z : ℂ) ^ 2) • br η k (ini S₀)) := hasSum_ite_eq _ _
  refine (T2_sum (k := k) hη hzc hz hzη h2 hR).unique ((s3.add (s1.add s2)).congr_fun fun S => ?_)
  have tsg : ∀ x, Tc (sg x) S ↔ x ∈ S := fun x => by rw [sg_fl, tc_fl ⟨x, by simp⟩]; simp
  have tR : Tc R S ↔ p ∈ S ∨ q ∈ S := by rw [hR', tc_fl ⟨p, by rw [e]; simp⟩, e]; simp
  unfold ct
  by_cases hS : S.card = 2
  swap; · rw [ite_eq_right fun h => hS h.2, ite_eq_right fun h => hS (by rw [h]; exact hc), ite_eq_right fun h => hS h.2, ite_eq_right fun h => hS h.2]; simp
  have hsub : p ∈ S → q ∈ S → S = S₀ := fun hp hq => by
    symm; refine eq_of_subset_of_card_le (fun w hw => ?_) (by rw [hS, hc])
    rw [e] at hw; simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl <;> assumption
  by_cases hp : p ∈ S <;> by_cases hq : q ∈ S
  · have hSS := hsub hp hq
    rw [ite_eq_left ⟨tR.2 (Or.inl hp), hS⟩, ite_eq_left hSS, ite_eq_left ⟨(tsg p).2 hp, hS⟩, ite_eq_left ⟨(tsg q).2 hq, hS⟩, nx_sg hS, nx_sg hS, hS, hz2]
    have h3 : nx R S = R := by
      have hrel : (p, q) ∈ R := ho p (by rw [← hS₀, e]; simp) q (by rw [← hS₀, e]; simp)
      rw [hSS, e, nx_pair_rel hR.sy hrel, ← e]; exact hR'.symm
    rw [h3, hSS]; module
  · have h3 : nx R S = ini S := nx_pair_free hR.sy hS fun x hx y hy hxy => by
      rw [hR', mem_fl, e] at hxy; simp only [mem_insert, mem_singleton] at hxy
      rcases hxy.1 with rfl | rfl <;> rcases hxy.2 with rfl | rfl
      exacts [rfl, absurd hy hq, absurd hx hq, rfl]
    rw [ite_eq_left ⟨tR.2 (Or.inl hp), hS⟩, ite_eq_right fun h => hq (by rw [h, e]; simp), ite_eq_left ⟨(tsg p).2 hp, hS⟩, ite_eq_right fun h => hq ((tsg q).1 h.1), nx_sg hS, h3]; simp
  · have h3 : nx R S = ini S := nx_pair_free hR.sy hS fun x hx y hy hxy => by
      rw [hR', mem_fl, e] at hxy; simp only [mem_insert, mem_singleton] at hxy
      rcases hxy.1 with rfl | rfl <;> rcases hxy.2 with rfl | rfl
      exacts [rfl, absurd hx hp, absurd hy hp, rfl]
    rw [ite_eq_left ⟨tR.2 (Or.inr hq), hS⟩, ite_eq_right fun h => hp (by rw [h, e]; simp), ite_eq_right fun h => hp ((tsg p).1 h.1), ite_eq_left ⟨(tsg q).2 hq, hS⟩, nx_sg (x := q) hS, h3]; simp
  · rw [ite_eq_right fun h => (tR.1 h.1).elim hp hq, ite_eq_right fun h => hp (by rw [h, e]; simp), ite_eq_right fun h => hp ((tsg p).1 h.1), ite_eq_right fun h => hq ((tsg q).1 h.1)]; simp

/-- pairs in two blocks -/
theorem T2_two (h2 : ∀ R, IsSt R → T2 (br η k R) = ∑' S, ct η k z (fun _ S => S.card = 2) R S) {R : Rel2} (hR : IsSt R) (hc : (spp R).card = 2) (ho : ¬ One R) : T2 (br η k R) = ((z : ℂ) ^ 2) • br η k R := by
  obtain ⟨e1, hna⟩ := two_eq hR hc ho
  rw [h2 R hR, tsum_eq_single (spp R) fun S hS => ?_]
  · unfold ct
    have h3 : nx R (spp R) = R := by
      conv_rhs => rw [e1]
      exact nx_diag hna fun x _ y _ h => by rw [e1] at h; exact (mem_dg.1 h).2
    have h4 : Tc R (spp R) := by have := tc_dg.2 (Subset.refl (spp R)); rwa [← e1] at this
    rw [ite_eq_left ⟨h4, hc⟩, h3, hc]; push_cast; rfl
  · unfold ct; rw [ite_eq_right, zero_smul]
    rintro ⟨h3, h4⟩
    rw [e1] at h3
    exact hS (eq_of_subset_of_card_le (tc_dg.1 h3) (by rw [h4, hc])).symm

end vals

end Fences.LS

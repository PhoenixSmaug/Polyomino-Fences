import Fences.LsQ12

/-! The transfer operator has the properties `Dat`: the identities. (For [Theorem 27.1].) -/

namespace Fences.LS
open Finset
open Complex (I)

variable {η z k : ℝ}

theorem cd2 : (spp d2).card = 2 := by unfold d2; rw [spp_dg]; rfl
theorem ca2 : (spp a2).card = 2 := by unfold a2; rw [spp_fl]; rfl
theorem td2 : tyd d2 := ⟨cd2, one_dg rfl⟩
theorem ta2 : tya a2 := ⟨ca2, one_fl _, by unfold a2; rw [spp_fl]; exact not_adj⟩
theorem hnS {R : Rel2} {S : Finset ℤ} (hR : IsSt R) (h : Tc R S) : IsSt (nx R S) := st_nx hR.sy (h.ne hR)
theorem cases5 {R : Rel2} (hR : IsSt R) : ty1 R ∨ tya R ∨ tyb R ∨ tyd R ∨ ty3 R := by have := ty_cases hR; tauto
theorem iniP {S : Finset ℤ} (hc : S.card = 2) : ¬ tya (ini S) := fun h => by
  have h2 := h.2.2; rw [show spp (ini S) = S from spp_nx _ _] at h2; exact h2 ((one_ini hc).1 h.2.1)
theorem d1 (x : ℤ) : ty1 (sg x) := by unfold ty1; rw [spp_sg]; simp

/-- the powers of `2/η` in the constant -/
theorem KK_pow (hη : 0 < η) (hzc : η < zc) (n : ℕ) (hn : n ≤ 6) : (2 / η) ^ n ≤ KK η ∧ 5 * (2 / η) ^ n * NN η d2 ≤ KK η ∧ 3 ≤ KK η ∧ 2 * NN η (sg 0) ≤ KK η ∧ NN η d2 ≤ KK η ∧ NN η a2 ≤ KK η ∧ (NN η d2)⁻¹ ≤ KK η ∧ 2 * Fz η (sg 0) / η + 1 / η ^ 2 ≤ KK η := by
  have hη1 : η < 1 := hzc.trans zc_lt
  set q := 2 / η with hq
  have hq1 : 1 ≤ q := by rw [hq, le_div_iff₀ hη]; linarith
  have hNd := NN_pos hη hzc st_d2; have hNa := NN_pos hη hzc st_a2; have hN1 := NN_pos hη hzc (st_sg 0)
  have hF1 : 0 ≤ Fz η (sg 0) := Fz_nn hη.le _
  have q6 : q ^ n ≤ q ^ 6 := pow_le_pow_right₀ hq1 hn
  have hq60 : 0 < q ^ 6 := by positivity
  have hinv : 0 < (NN η d2)⁻¹ := by positivity
  have hfe : 0 ≤ 2 * Fz η (sg 0) / η := by positivity
  have hee : 0 < 1 / η ^ 2 := by positivity
  have hqN : 0 < q ^ 6 * NN η d2 := by positivity
  have hqN2 : q ^ n * NN η d2 ≤ q ^ 6 * NN η d2 := by gcongr
  have hKe : KK η = 3 + 2 * NN η (sg 0) + (5 * q ^ 6 + 5 * (q ^ 6 * NN η d2)) + NN η d2 + NN η a2 + (NN η d2)⁻¹ + 2 * Fz η (sg 0) / η + 1 / η ^ 2 := by unfold KK; ring
  rw [hKe]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

namespace Ops
variable (O : Ops η z k)
theorem hz (O : Ops η z k) : 0 ≤ z := O.hz0.le
theorem hz1 (O : Ops η z k) : z ≤ η := by linarith [O.hz0, O.hzη]
theorem v1 {R : Rel2} (hR : IsSt R) (h : ty1 R) : O.P1 (br η k R) = br η k R ∧ O.Pa (br η k R) = 0 ∧ O.Pb (br η k R) = 0 ∧ O.Pd (br η k R) = 0 ∧ O.P3 (br η k R) = 0 := by
  have hc := ty_cases hR
  rw [O.p1 R hR, O.pa R hR, O.pb R hR, O.pd R hR, O.p3 R hR, ite_eq_left h, ite_eq_right (by tauto), ite_eq_right (by tauto), ite_eq_right (by tauto), ite_eq_right (by tauto)]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem va {R : Rel2} (hR : IsSt R) (h : tya R) : O.P1 (br η k R) = 0 ∧ O.Pa (br η k R) = br η k R ∧ O.Pb (br η k R) = 0 ∧ O.Pd (br η k R) = 0 ∧ O.P3 (br η k R) = 0 := by
  have hc := ty_cases hR
  rw [O.p1 R hR, O.pa R hR, O.pb R hR, O.pd R hR, O.p3 R hR, ite_eq_left h, ite_eq_right (by tauto), ite_eq_right (by tauto), ite_eq_right (by tauto), ite_eq_right (by tauto)]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem vb {R : Rel2} (hR : IsSt R) (h : tyb R) : O.P1 (br η k R) = 0 ∧ O.Pa (br η k R) = 0 ∧ O.Pb (br η k R) = br η k R ∧ O.Pd (br η k R) = 0 ∧ O.P3 (br η k R) = 0 := by
  have hc := ty_cases hR
  rw [O.p1 R hR, O.pa R hR, O.pb R hR, O.pd R hR, O.p3 R hR, ite_eq_left h, ite_eq_right (by tauto), ite_eq_right (by tauto), ite_eq_right (by tauto), ite_eq_right (by tauto)]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem vd {R : Rel2} (hR : IsSt R) (h : tyd R) : O.P1 (br η k R) = 0 ∧ O.Pa (br η k R) = 0 ∧ O.Pb (br η k R) = 0 ∧ O.Pd (br η k R) = br η k R ∧ O.P3 (br η k R) = 0 := by
  have hc := ty_cases hR
  rw [O.p1 R hR, O.pa R hR, O.pb R hR, O.pd R hR, O.p3 R hR, ite_eq_left h, ite_eq_right (by tauto), ite_eq_right (by tauto), ite_eq_right (by tauto), ite_eq_right (by tauto)]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem v3 {R : Rel2} (hR : IsSt R) (h : ty3 R) : O.P1 (br η k R) = 0 ∧ O.Pa (br η k R) = 0 ∧ O.Pb (br η k R) = 0 ∧ O.Pd (br η k R) = 0 ∧ O.P3 (br η k R) = br η k R := by
  have hc := ty_cases hR
  rw [O.p1 R hR, O.pa R hR, O.pb R hR, O.pd R hR, O.p3 R hR, ite_eq_left h, ite_eq_right (by tauto), ite_eq_right (by tauto), ite_eq_right (by tauto), ite_eq_right (by tauto)]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem red {R : Rel2} (hR : IsSt R) (h : ¬ tyd R) : O.e (br η k R) = 0 := by
  rw [O.he R hR, ite_eq_right fun h' => h (by rw [h']; exact (tyd_sh _ _).2 td2)]
theorem n2c {R : Rel2} {S : Finset ℤ} (hR : IsSt R) (h : Tc R S) (hc : S.card = 2) : O.P1 (br η k (nx R S)) = 0 ∧ O.P3 (br η k (nx R S)) = 0 := by
  have hs := hnS hR h
  have hc' : (spp (nx R S)).card = 2 := by rw [spp_nx]; exact hc
  rw [O.p1 _ hs, O.p3 _ hs, ite_eq_right (by unfold ty1; omega), ite_eq_right (by unfold ty3; omega)]; exact ⟨rfl, rfl⟩
theorem eep (x : ℤ) : O.ep (br η k (sg x)) = fph k x := by
  rw [O.hep _ (st_sg x), ite_eq_left (d1 x), spp_sg]; simp [wk]
set_option maxHeartbeats 1000000 in
theorem key3 {R : Rel2} (hR : IsSt R) (h : tyd R) : O.Pa (O.T2 (O.Tt (br η k R))) = ((z : ℂ) ^ 5 * O.e (br η k R)) • br η k a2 := by
  classical
  obtain ⟨e1, hna⟩ := two_eq hR h.1 h.2
  obtain ⟨p, r, hpr, e2⟩ := pair_ex h.1
  have hpr2 : p + 2 ≤ r := by
    by_contra hc; have : r = p + 1 := by omega
    exact hna ⟨p, by rw [e2]; simp, by rw [e2, this]; simp⟩
  rw [e2] at e1
  -- the second step
  have hs2 : ∀ {S : Finset ℤ}, Tc R S → S.card = 3 → O.Pa (O.T2 (br η k (nx R S))) = if r = p + 2 ∧ S = {p, p + 1, p + 2} then ((z : ℂ) ^ 2) • br η k (fl {p, p + 2}) else 0 := fun {S} hS hc => by
    have hst := hnS hR hS
    have hsub := hS; rw [e1, tc_dg] at hsub
    have hpS : p ∈ S := hsub (by simp)
    have hrS : r ∈ S := hsub (by simp)
    rw [opT O.hη O.hzc O.hz O.hzη O.h2 O.Pa hst]
    have hz3 : ∀ S' : Finset ℤ, Tc (nx R S) S' → S'.card = 2 → tya (nx (nx R S) S') → r = p + 2 ∧ S = {p, p + 1, p + 2} ∧ S' = {p, p + 2} := fun S' h1 h2' h3' => by
      obtain ⟨u, v, huv, e3⟩ := pair_ex h2'
      have hna' := h3'.2.2; rw [spp_nx] at hna'
      have huv2 : u + 2 ≤ v := by
        by_contra hc'; have : v = u + 1 := by omega
        exact hna' ⟨u, by rw [e3]; simp, by rw [e3, this]; simp⟩
      have hrel : (u, v) ∈ nx R S := by
        by_contra hno
        have h4 : nx (nx R S) S' = dg S' := nx_diag hna' fun x hx y hy hxy => by
          rw [e3] at hx hy; simp only [mem_insert, mem_singleton] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          exacts [rfl, absurd hxy hno, absurd (hst.sy _ _ hxy) hno, rfl]
        have h5 := h3'.2.1; rw [h4] at h5; exact one_dg h2' h5
      rw [e1] at hrel
      obtain ⟨g1, g2, rfl, rfl⟩ := triple hpr2 hc hpS hrS huv2 hrel
      exact ⟨g1, g2, e3⟩
    by_cases hcase : r = p + 2 ∧ S = {p, p + 1, p + 2}
    · obtain ⟨rfl, rfl⟩ := hcase
      rw [ite_eq_left ⟨rfl, rfl⟩, tsum_eq_single {p, p + 2} fun S' hS' => ?_]
      · have g1 : nx R {p, p + 1, p + 2} = fl {p, p + 1, p + 2} := by rw [e1]; exact triple_one p
        have g2 : nx (fl {p, p + 1, p + 2}) {p, p + 2} = fl {p, p + 2} := nx_pair_rel (fun x y h => mem_fl.2 (mem_fl.1 h).symm) (mem_fl.2 ⟨by simp, by simp⟩)
        have g3 : ({p, p + 2} : Finset ℤ).card = 2 := card_pair (by omega)
        have g4 : tya (fl {p, p + 2}) := ⟨by rw [spp_fl]; exact g3, one_fl _, by rw [spp_fl]; rintro ⟨x, h1, h2⟩; simp at h1 h2; omega⟩
        rw [g1, g2, ite_eq_left ⟨(tc_fl ⟨p, by simp⟩).2 ⟨p, by simp, by simp⟩, g3⟩, (O.va (st_fl ⟨p, by simp⟩) g4).2.1, g3]; push_cast; rfl
      · by_cases hq' : Tc (nx R {p, p + 1, p + 2}) S' ∧ S'.card = 2
        · rw [O.pa _ (hnS hst hq'.1), ite_eq_right (fun h' => hS' (hz3 S' hq'.1 hq'.2 h').2.2), smul_zero]
        · rw [ite_eq_right hq', zero_smul]
    · rw [ite_eq_right hcase]
      refine (tsum_congr fun S' => ?_).trans tsum_zero
      by_cases hq' : Tc (nx R S) S' ∧ S'.card = 2
      · rw [O.pa _ (hnS hst hq'.1), ite_eq_right (fun h' => hcase ⟨(hz3 S' hq'.1 hq'.2 h').1, (hz3 S' hq'.1 hq'.2 h').2.1⟩), smul_zero]
      · rw [ite_eq_right hq', zero_smul]
  have hmn : mn R = p := mn_of hR (by rw [e2]; simp) (by rw [e2]; intro y hy; simp only [mem_insert, mem_singleton] at hy; omega)
  have hopT := opT O.hη O.hzc O.hz O.hzη O.ht (O.Pa.comp O.T2) hR
  simp only [ContinuousLinearMap.comp_apply] at hopT
  rw [hopT, O.he R hR, mn_d2, sub_zero, hmn]
  by_cases hr : r = p + 2
  · subst hr
    have g0 : sh p d2 = R := by rw [e1]; unfold d2; rw [sh_dg]; congr 1; ext x; rw [mem_shS]; simp; omega
    have g5 : br η k (fl {p, p + 2}) = fph k p • br η k a2 := by
      rw [← br_sh st_a2]; congr 1; unfold a2; rw [sh_fl]; congr 1; ext x; rw [mem_shS]; simp; omega
    have g6 : ({p, p + 1, p + 2} : Finset ℤ).card = 3 := by rw [card_insert_of_notMem (by simp), card_insert_of_notMem (by simp), card_singleton]
    have g7 : Tc R {p, p + 1, p + 2} := by rw [e1, tc_dg]; intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; omega
    rw [ite_eq_left g0.symm, tsum_eq_single {p, p + 1, p + 2} fun S hS => ?_]
    · rw [ite_eq_left ⟨g7, g6⟩, hs2 g7 g6, ite_eq_left ⟨rfl, rfl⟩, g5, g6, smul_smul, smul_smul]; congr 1; push_cast; ring
    · by_cases hq' : Tc R S ∧ S.card = 3
      · rw [ite_eq_left hq', hs2 hq'.1 hq'.2, ite_eq_right fun h' => hS h'.2, smul_zero]
      · rw [ite_eq_right hq', zero_smul]
  · have g0 : ¬ R = sh p d2 := fun h' => hr (by
      have g1 : r ∈ spp (sh p d2) := by rw [← h', e2]; simp
      rw [spp_sh, mem_shS] at g1; unfold d2 at g1; rw [spp_dg] at g1; simp only [mem_insert, mem_singleton] at g1; omega)
    rw [ite_eq_right g0, mul_zero, zero_smul]
    refine (tsum_congr fun S => ?_).trans tsum_zero
    by_cases hq' : Tc R S ∧ S.card = 3
    · rw [ite_eq_left hq', hs2 hq'.1 hq'.2, ite_eq_right fun h' => hr h'.1, smul_zero]
    · rw [ite_eq_right hq', zero_smul]

set_option maxHeartbeats 1000000 in
theorem f_sm : ∀ g, g = O.P1 g + O.Pa g + O.Pb g + O.Pd g + O.P3 g := fun g => by
      refine eqg (k := k) O.hη O.hzc (Φ := ContinuousLinearMap.id ℂ ES) (Ψ := O.P1 + O.Pa + O.Pb + O.Pd + O.P3) (fun R hR => ?_) g
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.id_apply]
      rcases cases5 hR with h | h | h | h | h
      · obtain ⟨a1, a2, a3, a4, a5⟩ := O.v1 hR h; rw [a1, a2, a3, a4, a5]; simp
      · obtain ⟨a1, a2, a3, a4, a5⟩ := O.va hR h; rw [a1, a2, a3, a4, a5]; simp
      · obtain ⟨a1, a2, a3, a4, a5⟩ := O.vb hR h; rw [a1, a2, a3, a4, a5]; simp
      · obtain ⟨a1, a2, a3, a4, a5⟩ := O.vd hR h; rw [a1, a2, a3, a4, a5]; simp
      · obtain ⟨a1, a2, a3, a4, a5⟩ := O.v3 hR h; rw [a1, a2, a3, a4, a5]; simp
set_option maxHeartbeats 1000000 in
theorem f_t1 : ∀ g, O.P1 (O.T1 g) = O.T1 g ∧ O.Pa (O.T1 g) = 0 ∧ O.Pb (O.T1 g) = 0 ∧ O.Pd (O.T1 g) = 0 ∧ O.P3 (O.T1 g) = 0 := fun g => by
      have h' : ∀ {R S}, IsSt R → Tc R S → S.card = 1 → ty1 (nx R S) := fun _ _ hc => by unfold ty1; rw [spp_nx]; exact hc
      exact ⟨projT O.hη O.hzc O.hz O.hzη O.h1 (fun R S hR h hc => (O.v1 (hnS hR h) (h' hR h hc)).1) g, proj0 O.hη O.hzc O.hz O.hzη O.h1 (fun R S hR h hc => (O.v1 (hnS hR h) (h' hR h hc)).2.1) g,
        proj0 O.hη O.hzc O.hz O.hzη O.h1 (fun R S hR h hc => (O.v1 (hnS hR h) (h' hR h hc)).2.2.1) g, proj0 O.hη O.hzc O.hz O.hzη O.h1 (fun R S hR h hc => (O.v1 (hnS hR h) (h' hR h hc)).2.2.2.1) g,
        proj0 O.hη O.hzc O.hz O.hzη O.h1 (fun R S hR h hc => (O.v1 (hnS hR h) (h' hR h hc)).2.2.2.2) g⟩
set_option maxHeartbeats 1000000 in
theorem f_t2 : ∀ g, O.P1 (O.T2 g) = 0 ∧ O.P3 (O.T2 g) = 0 := fun g => ⟨proj0 O.hη O.hzc O.hz O.hzη O.h2 (fun R S hR h hc => (O.n2c hR h hc).1) g, proj0 O.hη O.hzc O.hz O.hzη O.h2 (fun R S hR h hc => (O.n2c hR h hc).2) g⟩
set_option maxHeartbeats 1000000 in
theorem f_t3 : ∀ g, O.P1 (O.T3 g) = 0 ∧ O.Pa (O.T3 g) = 0 ∧ O.Pb (O.T3 g) = 0 ∧ O.Pd (O.T3 g) = 0 ∧ O.P3 (O.T3 g) = O.T3 g := fun g => by
      have h' : ∀ {R S}, IsSt R → Tc R S → 3 ≤ S.card → ty3 (nx R S) := fun _ _ hc => by unfold ty3; rw [spp_nx]; exact hc
      exact ⟨proj0 O.hη O.hzc O.hz O.hzη O.h3 (fun R S hR h hc => (O.v3 (hnS hR h) (h' hR h hc)).1) g, proj0 O.hη O.hzc O.hz O.hzη O.h3 (fun R S hR h hc => (O.v3 (hnS hR h) (h' hR h hc)).2.1) g,
        proj0 O.hη O.hzc O.hz O.hzη O.h3 (fun R S hR h hc => (O.v3 (hnS hR h) (h' hR h hc)).2.2.1) g, proj0 O.hη O.hzc O.hz O.hzη O.h3 (fun R S hR h hc => (O.v3 (hnS hR h) (h' hR h hc)).2.2.2.1) g,
        projT O.hη O.hzc O.hz O.hzη O.h3 (fun R S hR h hc => (O.v3 (hnS hR h) (h' hR h hc)).2.2.2.2) g⟩
set_option maxHeartbeats 1000000 in
theorem f_t11 : ∀ g, O.T1 (O.P1 g) = (z : ℂ) • O.P1 g := fun g => by
      refine eqg (k := k) O.hη O.hzc (Φ := O.T1.comp O.P1) (Ψ := (z : ℂ) • O.P1) (fun R hR => ?_) g
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply]
      by_cases h : ty1 R
      · obtain ⟨x, rfl⟩ := ty1_ex hR h
        rw [(O.v1 hR h).1, T1_one O.hη O.hzc O.hz O.hzη O.h1 hR (one_sg x), spp_sg, sum_singleton]
      · rw [O.p1 R hR, ite_eq_right h, map_zero, smul_zero]
set_option maxHeartbeats 1000000 in
theorem f_t1a : ∀ g, O.T1 (O.Pa g) = (z : ℂ) • O.V (O.Pa g) := fun g => by
      refine eqg (k := k) O.hη O.hzc (Φ := O.T1.comp O.Pa) (Ψ := (z : ℂ) • O.V.comp O.Pa) (fun R hR => ?_) g
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply]
      by_cases h : tya R
      · rw [(O.va hR h).2.1, T1_one O.hη O.hzc O.hz O.hzη O.h1 hR h.2.1, O.hV R hR, ite_eq_left ⟨h.2.1, h.1.le⟩]
      · rw [O.pa R hR, ite_eq_right h, map_zero, map_zero, smul_zero]
set_option maxHeartbeats 1000000 in
theorem f_t1b : ∀ g, O.T1 (O.Pb g) = (z : ℂ) • O.V (O.Pb g) := fun g => by
      refine eqg (k := k) O.hη O.hzc (Φ := O.T1.comp O.Pb) (Ψ := (z : ℂ) • O.V.comp O.Pb) (fun R hR => ?_) g
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply]
      by_cases h : tyb R
      · rw [(O.vb hR h).2.2.1, T1_one O.hη O.hzc O.hz O.hzη O.h1 hR h.2.1, O.hV R hR, ite_eq_left ⟨h.2.1, h.1.le⟩]
      · rw [O.pb R hR, ite_eq_right h, map_zero, map_zero, smul_zero]
set_option maxHeartbeats 1000000 in
theorem f_t1d : ∀ g, O.T1 (O.Pd g) = 0 := fun g => by
      refine eqg (k := k) O.hη O.hzc (Φ := O.T1.comp O.Pd) (Ψ := 0) (fun R hR => ?_) g
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.zero_apply]
      by_cases h : tyd R
      · rw [(O.vd hR h).2.2.2.1, T1_two O.hη O.hzc O.hz O.hzη O.h1 hR h.2]
      · rw [O.pd R hR, ite_eq_right h, map_zero]
set_option maxHeartbeats 1000000 in
theorem f_t2a : ∀ g, O.T2 (O.Pa g) = (z ^ 2 : ℂ) • O.Pa g - (2 * z ^ 2 : ℂ) • O.Q (O.Pa g) + O.T2 (O.V (O.Pa g)) := fun g => by
      refine eqg (k := k) O.hη O.hzc (Φ := O.T2.comp O.Pa) (Ψ := ((z : ℂ) ^ 2) • O.Pa - (2 * (z : ℂ) ^ 2) • O.Q.comp O.Pa + O.T2.comp (O.V.comp O.Pa)) (fun R hR => ?_) g
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply]
      by_cases h : tya R
      · rw [(O.va hR h).2.1, T2_one O.hη O.hzc O.hz O.hzη O.h2 hR h.1 h.2.1, O.hV R hR, ite_eq_left ⟨h.2.1, h.1.le⟩, O.hQ R hR, ite_eq_left ⟨h.2.1, h.1⟩]
      · rw [O.pa R hR, ite_eq_right h]; simp
set_option maxHeartbeats 1000000 in
theorem f_t2b : ∀ g, O.T2 (O.Pb g) = (z ^ 2 : ℂ) • O.Pb g - (2 * z ^ 2 : ℂ) • O.Q (O.Pb g) + O.T2 (O.V (O.Pb g)) := fun g => by
      refine eqg (k := k) O.hη O.hzc (Φ := O.T2.comp O.Pb) (Ψ := ((z : ℂ) ^ 2) • O.Pb - (2 * (z : ℂ) ^ 2) • O.Q.comp O.Pb + O.T2.comp (O.V.comp O.Pb)) (fun R hR => ?_) g
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply]
      by_cases h : tyb R
      · rw [(O.vb hR h).2.2.1, T2_one O.hη O.hzc O.hz O.hzη O.h2 hR h.1 h.2.1, O.hV R hR, ite_eq_left ⟨h.2.1, h.1.le⟩, O.hQ R hR, ite_eq_left ⟨h.2.1, h.1⟩]
      · rw [O.pb R hR, ite_eq_right h]; simp
set_option maxHeartbeats 1000000 in
theorem f_t2d : ∀ g, O.T2 (O.Pd g) = (z ^ 2 : ℂ) • O.Pd g := fun g => by
      refine eqg (k := k) O.hη O.hzc (Φ := O.T2.comp O.Pd) (Ψ := ((z : ℂ) ^ 2) • O.Pd) (fun R hR => ?_) g
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply]
      by_cases h : tyd R
      · rw [(O.vd hR h).2.2.2.1, T2_two O.hη O.hzc O.hz O.hzη O.h2 hR h.1 h.2]
      · rw [O.pd R hR, ite_eq_right h, map_zero, smul_zero]
set_option maxHeartbeats 1000000 in
theorem f_ta1 : ∀ g, O.Pa (O.T2 (O.P1 g)) = 0 := fun g => by
      refine eqg (k := k) O.hη O.hzc (Φ := O.Pa.comp (O.T2.comp O.P1)) (Ψ := 0) (fun R hR => ?_) g
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.zero_apply]
      by_cases h : ty1 R
      · obtain ⟨x, rfl⟩ := ty1_ex hR h
        rw [(O.v1 hR h).1, opT O.hη O.hzc O.hz O.hzη O.h2 O.Pa hR]
        refine (tsum_congr fun S => ?_).trans tsum_zero
        by_cases hc : Tc (sg x) S ∧ S.card = 2
        · rw [O.pa _ (hnS hR hc.1), nx_sg hc.2, ite_eq_right (iniP hc.2), smul_zero]
        · rw [ite_eq_right hc, zero_smul]
      · rw [O.p1 R hR, ite_eq_right h, map_zero, map_zero]
set_option maxHeartbeats 1000000 in
theorem f_vP : ∀ g, O.P1 (O.V g) = O.V g := fun g => by
      refine eqg (k := k) O.hη O.hzc (Φ := O.P1.comp O.V) (Ψ := O.V) (fun R hR => ?_) g
      simp only [ContinuousLinearMap.comp_apply]; rw [O.hV R hR]
      split_ifs
      · rw [map_sum]; exact sum_congr rfl fun x _ => (O.v1 (st_sg x) (d1 x)).1
      · exact map_zero _
set_option maxHeartbeats 1000000 in
theorem f_ra : ∀ g, O.Pd (O.Q (O.Pa g)) = O.Q (O.Pa g) ∧ O.Pa (O.Q (O.Pa g)) = 0 ∧ O.Pb (O.Q (O.Pa g)) = 0 := fun g => by
      have hi : ∀ {R}, IsSt R → tya R → tyd (ini (spp R)) := fun hR h => ⟨by rw [show spp (ini (spp _)) = _ from spp_nx _ _]; exact h.1, fun h' => h.2.2 ((one_ini h.1).1 h')⟩
      refine ⟨?_, ?_, ?_⟩
      · refine eqg (k := k) O.hη O.hzc (Φ := O.Pd.comp (O.Q.comp O.Pa)) (Ψ := O.Q.comp O.Pa) (fun R hR => ?_) g
        simp only [ContinuousLinearMap.comp_apply]
        by_cases h : tya R
        · rw [(O.va hR h).2.1, O.hQ R hR, ite_eq_left ⟨h.2.1, h.1⟩, (O.vd (st_ini hR.spp_ne) (hi hR h)).2.2.2.1]
        · rw [O.pa R hR, ite_eq_right h]; simp
      · refine eqg (k := k) O.hη O.hzc (Φ := O.Pa.comp (O.Q.comp O.Pa)) (Ψ := 0) (fun R hR => ?_) g
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.zero_apply]
        by_cases h : tya R
        · rw [(O.va hR h).2.1, O.hQ R hR, ite_eq_left ⟨h.2.1, h.1⟩, (O.vd (st_ini hR.spp_ne) (hi hR h)).2.1]
        · rw [O.pa R hR, ite_eq_right h]; simp
      · refine eqg (k := k) O.hη O.hzc (Φ := O.Pb.comp (O.Q.comp O.Pa)) (Ψ := 0) (fun R hR => ?_) g
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.zero_apply]
        by_cases h : tya R
        · rw [(O.va hR h).2.1, O.hQ R hR, ite_eq_left ⟨h.2.1, h.1⟩, (O.vd (st_ini hR.spp_ne) (hi hR h)).2.2.1]
        · rw [O.pa R hR, ite_eq_right h]; simp
set_option maxHeartbeats 1000000 in
theorem f_rb : ∀ g, O.Q (O.Pb g) = O.Pb g := fun g => by
      refine eqg (k := k) O.hη O.hzc (Φ := O.Q.comp O.Pb) (Ψ := O.Pb) (fun R hR => ?_) g
      simp only [ContinuousLinearMap.comp_apply]
      by_cases h : tyb R
      · rw [(O.vb hR h).2.2.1, O.hQ R hR, ite_eq_left ⟨h.2.1, h.1⟩, ini_pair h.1, ite_eq_left h.2.2, ← one_eq hR h.2.1]
      · rw [O.pb R hR, ite_eq_right h, map_zero]
set_option maxHeartbeats 1000000 in
theorem f_orx : ∀ g, O.Pa (O.Pa g) = O.Pa g ∧ O.Pa (O.Pb g) = 0 ∧ O.Pa (O.Pd g) = 0 ∧ O.Pb (O.Pa g) = 0 ∧ O.Pb (O.Pb g) = O.Pb g ∧ O.Pb (O.Pd g) = 0 ∧ O.Pd (O.Pa g) = 0 ∧ O.Pd (O.Pb g) = 0 ∧ O.Pd (O.Pd g) = O.Pd g := fun g => by
      have key : ∀ (A B : ES →L[ℂ] ES) (C : ES →L[ℂ] ES), (∀ R, IsSt R → A (B (br η k R)) = C (br η k R)) → A (B g) = C g := fun A B C h => eqg (k := k) O.hη O.hzc (Φ := A.comp B) (Ψ := C) h g
      have z0 : ∀ (A : ES →L[ℂ] ES), A 0 = 0 := fun A => map_zero A
      refine ⟨key O.Pa O.Pa O.Pa ?_, key O.Pa O.Pb 0 ?_, key O.Pa O.Pd 0 ?_, key O.Pb O.Pa 0 ?_, key O.Pb O.Pb O.Pb ?_, key O.Pb O.Pd 0 ?_, key O.Pd O.Pa 0 ?_, key O.Pd O.Pb 0 ?_, key O.Pd O.Pd O.Pd ?_⟩ <;> intro R hR
      · by_cases h : tya R
        · rw [(O.va hR h).2.1, (O.va hR h).2.1]
        · rw [O.pa R hR, ite_eq_right h, map_zero]
      · by_cases h : tyb R
        · rw [(O.vb hR h).2.2.1, (O.vb hR h).2.1]; rfl
        · rw [O.pb R hR, ite_eq_right h, map_zero]; rfl
      · by_cases h : tyd R
        · rw [(O.vd hR h).2.2.2.1, (O.vd hR h).2.1]; rfl
        · rw [O.pd R hR, ite_eq_right h, map_zero]; rfl
      · by_cases h : tya R
        · rw [(O.va hR h).2.1, (O.va hR h).2.2.1]; rfl
        · rw [O.pa R hR, ite_eq_right h, map_zero]; rfl
      · by_cases h : tyb R
        · rw [(O.vb hR h).2.2.1, (O.vb hR h).2.2.1]
        · rw [O.pb R hR, ite_eq_right h, map_zero]
      · by_cases h : tyd R
        · rw [(O.vd hR h).2.2.2.1, (O.vd hR h).2.2.1]; rfl
        · rw [O.pd R hR, ite_eq_right h, map_zero]; rfl
      · by_cases h : tya R
        · rw [(O.va hR h).2.1, (O.va hR h).2.2.2.1]; rfl
        · rw [O.pa R hR, ite_eq_right h, map_zero]; rfl
      · by_cases h : tyb R
        · rw [(O.vb hR h).2.2.1, (O.vb hR h).2.2.2.1]; rfl
        · rw [O.pb R hR, ite_eq_right h, map_zero]; rfl
      · by_cases h : tyd R
        · rw [(O.vd hR h).2.2.2.1, (O.vd hR h).2.2.2.1]
        · rw [O.pd R hR, ite_eq_right h, map_zero]
set_option maxHeartbeats 1000000 in
theorem f_key : ∀ g, ‖O.Pa (O.T2 (O.T3 (O.Pd g))) - (z ^ 5 * O.e g : ℂ) • br η k a2‖ ≤ KK η * z ^ 6 * ‖O.Pd g‖ := fun g => by
      have hz0 := O.hz0; have hη := O.hη
      let Φ : ES →L[ℂ] ES := O.Pa.comp (O.T2.comp (O.T3.comp O.Pd)) - ((z : ℂ) ^ 5) • O.e.smulRight (br η k a2)
      have hΦ : ‖Φ‖ ≤ (2 / η) ^ 6 * z ^ 6 := by
        refine ES_norm (k := k) O.hη O.hzc (by positivity) Φ fun R hR => ?_
        simp only [Φ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply]
        by_cases h : tyd R
        · rw [(O.vd hR h).2.2.2.1, O.h34, map_add, map_add, O.key3 hR h, smul_smul, add_sub_cancel_left]
          have b1 : ‖O.Pa (O.T2 (O.T4 (br η k R)))‖ ≤ 1 * ((2 / η) ^ 2 * z ^ 2 * ((2 / η) ^ 4 * z ^ 4 * NN η R)) := opb O.m.2.1 (opb O.n2 (opb O.n4 (br_norm O.hη O.hzc hR).le))
          exact b1.trans (le_of_eq (by ring))
        · rw [O.pd R hR, ite_eq_right h, O.red hR h]; simp; have := NN_pos O.hη O.hzc hR; positivity
      have hg : O.Pa (O.T2 (O.T3 (O.Pd g))) - ((z : ℂ) ^ 5 * O.e g) • br η k a2 = Φ (O.Pd g) := by
        have e1 : O.e (O.Pd g) = O.e g := by
          refine eqg (k := k) O.hη O.hzc (Φ := O.e.comp O.Pd) (Ψ := O.e) (fun R hR => ?_) g
          simp only [ContinuousLinearMap.comp_apply]
          by_cases h : tyd R
          · rw [(O.vd hR h).2.2.2.1]
          · rw [O.pd R hR, ite_eq_right h, map_zero, O.red hR h]
        have e2 : O.Pd (O.Pd g) = O.Pd g := by
          refine eqg (k := k) O.hη O.hzc (Φ := O.Pd.comp O.Pd) (Ψ := O.Pd) (fun R hR => ?_) g
          simp only [ContinuousLinearMap.comp_apply]
          by_cases h : tyd R
          · rw [(O.vd hR h).2.2.2.1, (O.vd hR h).2.2.2.1]
          · rw [O.pd R hR, ite_eq_right h, map_zero]
        simp only [Φ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply]
        rw [e1, e2, smul_smul]
      rw [hg]
      exact (Φ.le_of_opNorm_le hΦ _).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (KK_pow O.hη O.hzc 6 le_rfl).1 (by positivity)) (norm_nonneg _))
set_option maxHeartbeats 1000000 in
theorem f_da : O.Pd (br η k d2) = br η k d2 ∧ O.e (br η k d2) = 1 ∧ O.Q (br η k a2) = br η k d2 ∧ O.Pa (br η k a2) = br η k a2 := by
      refine ⟨(O.vd st_d2 td2).2.2.2.1, ?_, ?_, (O.va st_a2 ta2).2.1⟩
      · rw [O.he d2 st_d2, sub_self, sh_zero, ite_eq_left rfl, fph_zero]
      · rw [O.hQ a2 st_a2, ite_eq_left ⟨one_fl _, ca2⟩]; congr 1
        unfold a2; rw [spp_fl, ini_pair rfl, ite_eq_right not_adj]; rfl
set_option maxHeartbeats 1000000 in
theorem f_eP : ∀ g, O.e (O.Pd g) = O.e g := fun g => by
      refine eqg (k := k) O.hη O.hzc (Φ := O.e.comp O.Pd) (Ψ := O.e) (fun R hR => ?_) g
      simp only [ContinuousLinearMap.comp_apply]
      by_cases h : tyd R
      · rw [(O.vd hR h).2.2.2.1]
      · rw [O.pd R hR, ite_eq_right h, map_zero, O.red hR h]
set_option maxHeartbeats 1000000 in
theorem f_ept : ∀ g, O.ep (O.T1 g) = z * O.VV g ∧ O.ep (O.P1 g) = O.ep g := fun g => by
      constructor
      · refine eqg (k := k) O.hη O.hzc (Φ := O.ep.comp O.T1) (Ψ := (z : ℂ) • O.VV) (fun R hR => ?_) g
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply]
        rw [O.hVV R hR]
        by_cases h : One R
        · rw [T1_one O.hη O.hzc O.hz O.hzη O.h1 hR h, map_smul, map_sum, ite_eq_left h]; congr 1
          exact sum_congr rfl fun x _ => O.eep x
        · rw [T1_two O.hη O.hzc O.hz O.hzη O.h1 hR h, ite_eq_right h, map_zero, smul_zero]
      · refine eqg (k := k) O.hη O.hzc (Φ := O.ep.comp O.P1) (Ψ := O.ep) (fun R hR => ?_) g
        simp only [ContinuousLinearMap.comp_apply]
        by_cases h : ty1 R
        · rw [(O.v1 hR h).1]
        · rw [O.p1 R hR, ite_eq_right h, map_zero, O.hep R hR, ite_eq_right h]
set_option maxHeartbeats 1000000 in
theorem f_v1 : ∀ g, O.VV (O.P1 g) = O.ep g ∧ O.V2 (O.P1 g) = O.ep g := fun g => by
      constructor
      · refine eqg (k := k) O.hη O.hzc (Φ := O.VV.comp O.P1) (Ψ := O.ep) (fun R hR => ?_) g
        simp only [ContinuousLinearMap.comp_apply]; rw [O.hep R hR]
        by_cases h : ty1 R
        · rw [(O.v1 hR h).1, O.hVV R hR, ite_eq_left (hty1 hR h), ite_eq_left h]
        · rw [O.p1 R hR, ite_eq_right h, map_zero, ite_eq_right h]
      · refine eqg (k := k) O.hη O.hzc (Φ := O.V2.comp O.P1) (Ψ := O.ep) (fun R hR => ?_) g
        simp only [ContinuousLinearMap.comp_apply]; rw [O.hep R hR]
        by_cases h : ty1 R
        · rw [(O.v1 hR h).1, O.hV2 R hR, ite_eq_left (hty1 hR h), ite_eq_left h, show (spp R).card = 1 from h, Nat.cast_one, one_mul]
        · rw [O.p1 R hR, ite_eq_right h, map_zero, ite_eq_right h]
set_option maxHeartbeats 1000000 in
theorem f_va : ∀ g, O.V2 (O.Pa g) = 2 * O.VV (O.Pa g) ∧ O.V2 (O.Pb g) = 2 * O.VV (O.Pb g) ∧ O.V2 (O.Pd g) = 0 ∧ O.VV (O.Pd g) = 0 := fun g => by
      refine ⟨?_, ?_, ?_, ?_⟩
      · refine eqg (k := k) O.hη O.hzc (Φ := O.V2.comp O.Pa) (Ψ := (2 : ℂ) • O.VV.comp O.Pa) (fun R hR => ?_) g
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply]
        by_cases h : tya R
        · rw [(O.va hR h).2.1, O.hV2 R hR, O.hVV R hR, ite_eq_left h.2.1, ite_eq_left h.2.1, h.1]; push_cast; rfl
        · rw [O.pa R hR, ite_eq_right h]; simp
      · refine eqg (k := k) O.hη O.hzc (Φ := O.V2.comp O.Pb) (Ψ := (2 : ℂ) • O.VV.comp O.Pb) (fun R hR => ?_) g
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply]
        by_cases h : tyb R
        · rw [(O.vb hR h).2.2.1, O.hV2 R hR, O.hVV R hR, ite_eq_left h.2.1, ite_eq_left h.2.1, h.1]; push_cast; rfl
        · rw [O.pb R hR, ite_eq_right h]; simp
      · refine eqg (k := k) O.hη O.hzc (Φ := O.V2.comp O.Pd) (Ψ := 0) (fun R hR => ?_) g
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.zero_apply]
        by_cases h : tyd R
        · rw [(O.vd hR h).2.2.2.1, O.hV2 R hR, ite_eq_right h.2]
        · rw [O.pd R hR, ite_eq_right h, map_zero]
      · refine eqg (k := k) O.hη O.hzc (Φ := O.VV.comp O.Pd) (Ψ := 0) (fun R hR => ?_) g
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.zero_apply]
        by_cases h : tyd R
        · rw [(O.vd hR h).2.2.2.1, O.hVV R hR, ite_eq_right h.2]
        · rw [O.pd R hR, ite_eq_right h, map_zero]
set_option maxHeartbeats 1000000 in
theorem f_vv : ‖O.V2 (O.T3 (br η k d2)) - 2 * O.VV (O.T3 (br η k d2)) - z ^ 3 * (O.VV (br η k a2) + fph k 1)‖ ≤ KK η * z ^ 4 := by
      classical
      have hz0 := O.hz0; have hη := O.hη; have nV2 := O.nV2; have nVV := O.nVV; have hNd := NN_pos O.hη O.hzc st_d2
      let Φ : ES →L[ℂ] ℂ := O.V2 - (2 : ℂ) • O.VV
      have hΦ : ∀ R, IsSt R → Φ (br η k R) = if One R then (((spp R).card : ℂ) - 2) * wk k (spp R) else 0 := fun R hR => by
        simp only [Φ, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply]; rw [O.hV2 R hR, O.hVV R hR]
        split_ifs
        · rw [smul_eq_mul]; ring
        · simp
      have hΦn : ‖Φ‖ ≤ 4 := (norm_sub_le _ _).trans (by
        rw [norm_smul]; simp only [Complex.norm_ofNat]; linarith)
      have g6 : ({0, 1, 2} : Finset ℤ).card = 3 := rfl
      have g7 : Tc d2 {0, 1, 2} := by unfold d2; rw [tc_dg]; intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; omega
      have g1 : nx d2 {0, 1, 2} = fl {0, 1, 2} := by have := triple_one 0; simpa [d2] using this
      have b1 : Φ (O.Tt (br η k d2)) = (z : ℂ) ^ 3 * wk k {0, 1, 2} := by
        rw [opT O.hη O.hzc O.hz O.hzη O.ht Φ st_d2, tsum_eq_single {0, 1, 2} fun S hS => ?_]
        · rw [ite_eq_left ⟨g7, g6⟩, g1, hΦ _ (st_fl ⟨0, by simp⟩), ite_eq_left (one_fl _), spp_fl, g6, smul_eq_mul]; push_cast; ring
        · by_cases hc : Tc d2 S ∧ S.card = 3
          · have hsub : ({0, 2} : Finset ℤ) ⊆ S := tc_dg.1 hc.1
            rw [ite_eq_left hc, hΦ _ (hnS st_d2 hc.1), ite_eq_right fun ho => hS ?_, smul_zero]
            have h02 : ((0 : ℤ), (2 : ℤ)) ∈ nx (dg {0, 2}) S := ho 0 (by rw [spp_nx]; exact hsub (by simp)) 2 (by rw [spp_nx]; exact hsub (by simp))
            have := (triple (p := 0) (q := 2) (by norm_num) hc.2 (hsub (by simp)) (hsub (by simp)) (by norm_num) h02).2.1
            simpa using this
          · rw [ite_eq_right hc, zero_smul]
      have b2 : O.V2 (O.T3 (br η k d2)) - 2 * O.VV (O.T3 (br η k d2)) = Φ (O.Tt (br η k d2)) + Φ (O.T4 (br η k d2)) := by
        rw [← map_add, ← O.h34]; simp [Φ]
      have b3 : O.VV (br η k a2) + fph k 1 = wk k {0, 1, 2} := by
        rw [O.hVV a2 st_a2, ite_eq_left (show One a2 from one_fl _)]; unfold a2; rw [spp_fl]; unfold wk
        rw [sum_pair (by norm_num), sum_insert (by simp), sum_pair (by norm_num)]; ring
      rw [b2, b1, b3, add_sub_cancel_left]
      have b4 := opb hΦn (opb O.n4 (br_norm (k := k) O.hη O.hzc st_d2).le)
      refine b4.trans ?_
      calc 4 * ((2 / η) ^ 4 * z ^ 4 * NN η d2) = 4 * ((2 / η) ^ 4 * NN η d2) * z ^ 4 := by ring
        _ ≤ 5 * ((2 / η) ^ 4 * NN η d2) * z ^ 4 := by gcongr; norm_num
        _ = 5 * (2 / η) ^ 4 * NN η d2 * z ^ 4 := by ring
        _ ≤ _ := by gcongr; exact (KK_pow O.hη O.hzc 4 (by norm_num)).2.1
set_option maxHeartbeats 1000000 in
theorem f_ww : ∀ g, ‖O.W g - O.VV g - z * O.V2 g‖ ≤ KK η * z ^ 2 * ‖g‖ := fun g => by
      classical
      have hz0 := O.hz0; have hη := O.hη; have hF1 : 0 ≤ Fz η (sg 0) := Fz_nn O.hη.le _
      let Φ : ES →L[ℂ] ℂ := O.W - O.VV - (z : ℂ) • O.V2
      have hΦ : ‖Φ‖ ≤ (2 * Fz η (sg 0) / η + 1 / η ^ 2) * z ^ 2 := by
        refine ES_norm (k := k) O.hη O.hzc (by positivity) Φ fun R hR => ?_
        have e1 : Φ (br η k R) = wk k (spp R) * ((Fz z R - (if One R then 1 + z * (spp R).card * Fz z (sg 0) else 0) : ℝ) + ((if One R then z * (spp R).card * (Fz z (sg 0) - 1) else 0 : ℝ) : ℂ)) := by
          simp only [Φ, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply]; rw [O.hW R hR, O.hVV R hR, O.hV2 R hR]
          split_ifs
          · push_cast; rw [smul_eq_mul]; ring
          · push_cast; rw [smul_zero]; ring
        have b1 := Fz_second O.hη O.hzc O.hz O.hz1 hR
        have b2 := Fz_first O.hη O.hzc O.hz O.hz1 (st_sg 0)
        rw [ite_eq_left (one_sg 0)] at b2
        have hFR := Fz_nn O.hη.le R
        have w1 : ‖wk k (spp R)‖ ≤ 2 ^ (spp R).card := (wk_norm k _).trans (card_two _); have w2 := wk_norm k (spp R)
        have b3 : ‖wk k (spp R) * ((Fz z R - (if One R then 1 + z * (spp R).card * Fz z (sg 0) else 0) : ℝ) : ℂ)‖ ≤ 1 / η ^ 2 * z ^ 2 * NN η R := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          calc _ ≤ 2 ^ (spp R).card * ((z / η) ^ 2 * Fz η R) := by gcongr
            _ = _ := by unfold NN; ring
        have b4 : ‖wk k (spp R) * ((if One R then z * (spp R).card * (Fz z (sg 0) - 1) else 0 : ℝ) : ℂ)‖ ≤ 2 * Fz η (sg 0) / η * z ^ 2 * NN η R := by
          rw [norm_mul, Complex.norm_real]
          by_cases ho : One R
          · rw [ite_eq_left ho, Real.norm_of_nonneg (mul_nonneg (by positivity) (by linarith))]
            have c1 : Fz z (sg 0) - 1 ≤ z / η * Fz η (sg 0) := by linarith [b2.2]
            have c2 : ‖wk k (spp R)‖ * (z * (spp R).card * (Fz z (sg 0) - 1)) ≤ ((spp R).card : ℝ) * (z * (spp R).card * (z / η * Fz η (sg 0))) :=
              mul_le_mul w2 (mul_le_mul_of_nonneg_left c1 (by positivity)) (mul_nonneg (by positivity) (by linarith [b2.1])) (by positivity)
            calc _ ≤ _ := c2
              _ = ((spp R).card * (spp R).card) * (z ^ 2 / η * Fz η (sg 0)) := by ring
              _ ≤ (2 * 2 ^ (spp R).card) * (z ^ 2 / η * Fz η (sg 0)) := mul_le_mul_of_nonneg_right (sq_two _) (by positivity)
              _ ≤ (2 * NN η R) * (z ^ 2 / η * Fz η (sg 0)) := by gcongr; exact N1' O.hη O.hzc hR ho
              _ = _ := by ring
          · rw [ite_eq_right ho, norm_zero, mul_zero]; have := NN_pos O.hη O.hzc hR; positivity
        rw [e1, mul_add]
        refine (norm_add_le _ _).trans ((add_le_add b3 b4).trans (le_of_eq (by ring)))
      have e2 : O.W g - O.VV g - z * O.V2 g = Φ g := by simp [Φ]
      rw [e2]
      refine (Φ.le_of_opNorm_le hΦ g).trans ?_
      gcongr; exact (KK_pow O.hη O.hzc 0 (by norm_num)).2.2.2.2.2.2.2
set_option maxHeartbeats 1000000 in
theorem f_wd : ‖O.W (br η k d2)‖ ≤ KK η * z ^ 3 := by
      have hz0 := O.hz0; have hη := O.hη; have hNd := NN_pos O.hη O.hzc st_d2
      rw [O.hW d2 st_d2, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Fz_nn O.hz _)]
      have b1 := wk_norm k (spp d2); rw [cd2] at b1
      have b2 := Fz_d O.hη O.hzc O.hz O.hzη
      calc _ ≤ 2 * (2 * (2 / η) ^ 3 * NN η (dg {0, 2}) * z ^ 3) := mul_le_mul (by simpa using b1) b2 (Fz_nn O.hz _) zero_le_two
        _ = 4 * ((2 / η) ^ 3 * NN η d2) * z ^ 3 := by unfold d2; ring
        _ ≤ 5 * ((2 / η) ^ 3 * NN η d2) * z ^ 3 := by gcongr; norm_num
        _ = 5 * (2 / η) ^ 3 * NN η d2 * z ^ 3 := by ring
        _ ≤ _ := by gcongr; exact (KK_pow O.hη O.hzc 3 (by norm_num)).2.1

/-- the data for the abstract part -/
noncomputable def dat : Dat ES (KK η) z k where
  P1 := O.P1
  Pa := O.Pa
  Pb := O.Pb
  Pd := O.Pd
  P3 := O.P3
  V := O.V
  R := O.Q
  T1 := O.T1
  T2 := O.T2
  T3 := O.T3
  d := br η k d2
  a := br η k a2
  e := O.e
  W := O.W
  ep := O.ep
  VV := O.VV
  V2 := O.V2
  hK := by linarith [(KK_pow O.hη O.hzc 0 (by norm_num)).2.2.1]
  nP := by
    have h := (KK_pow O.hη O.hzc 0 (by norm_num)).2.2.1
    obtain ⟨a1, a2, a3, a4, a5⟩ := O.m
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  nV := O.nV.trans (KK_pow O.hη O.hzc 0 (by norm_num)).2.2.2.1
  nR := O.nQ.trans (by linarith [(KK_pow O.hη O.hzc 0 (by norm_num)).2.2.1])
  nT := by
    have hz0 := O.hz0
    refine ⟨O.n1.trans ?_, O.n2.trans ?_, O.n3.trans ?_⟩
    · have := (KK_pow O.hη O.hzc 1 (by norm_num)).1; rw [pow_one] at this; gcongr
    · have := (KK_pow O.hη O.hzc 2 (by norm_num)).1; gcongr
    · have := (KK_pow O.hη O.hzc 3 (by norm_num)).1; gcongr
  nd := by
    have h := (KK_pow O.hη O.hzc 0 (by norm_num)).2.2.2.2
    exact ⟨by rw [br_norm O.hη O.hzc st_d2]; exact h.1, by rw [br_norm O.hη O.hzc st_a2]; exact h.2.1, O.ne.trans h.2.2.1⟩
  nW := by
    have h := (KK_pow O.hη O.hzc 0 (by norm_num)).2.2.1
    exact ⟨O.nW.trans (by linarith), O.nep.trans (by linarith), O.nVV.trans (by linarith), O.nV2.trans (by linarith)⟩
  sm := O.f_sm
  t1 := O.f_t1
  t2 := O.f_t2
  t3 := O.f_t3
  t11 := O.f_t11
  t1a := O.f_t1a
  t1b := O.f_t1b
  t1d := O.f_t1d
  t2a := O.f_t2a
  t2b := O.f_t2b
  t2d := O.f_t2d
  ta1 := O.f_ta1
  vP := O.f_vP
  ra := O.f_ra
  rb := O.f_rb
  or' := O.f_orx
  key := O.f_key
  da := O.f_da
  eP := O.f_eP
  ept := O.f_ept
  v1 := O.f_v1
  va := O.f_va
  vv := O.f_vv
  ww := O.f_ww
  wd := O.f_wd

theorem dat_T (R : Rel2) (hR : IsSt R) : O.dat.T (br η k R) = ∑' S, ct η k z (fun _ _ => True) R S := by
  classical
  change (O.T1 + O.T2 + O.T3) (br η k R) = _
  simp only [ContinuousLinearMap.add_apply]
  have s0 := fun (q : Rel2 → Finset ℤ → Prop) => (ct_sum (k := k) (q := q) O.hη O.hzc O.hz O.hzη hR (m := 0) fun _ _ => Nat.zero_le _).1
  rw [O.h1 R hR, O.h2 R hR, O.h3 R hR, ← (s0 _).tsum_add (s0 _), ← ((s0 _).add (s0 _)).tsum_add (s0 _)]
  refine tsum_congr fun S => ?_
  unfold ct; rw [← add_smul, ← add_smul]; congr 1
  by_cases hc : Tc R S
  · have := card_pos.2 (hc.ne hR)
    rcases (by omega : S.card = 1 ∨ S.card = 2 ∨ 3 ≤ S.card) with h | h | h
    · rw [ite_eq_left ⟨hc, h⟩, ite_eq_right fun h' => by omega, ite_eq_right fun h' => by omega, ite_eq_left ⟨hc, trivial⟩, add_zero, add_zero]
    · rw [ite_eq_right fun h' => by omega, ite_eq_left ⟨hc, h⟩, ite_eq_right fun h' => by omega, ite_eq_left ⟨hc, trivial⟩, add_zero, zero_add]
    · rw [ite_eq_right fun h' => by omega, ite_eq_right fun h' => by omega, ite_eq_left ⟨hc, h⟩, ite_eq_left ⟨hc, trivial⟩, zero_add, zero_add]
  · rw [ite_eq_right fun h => hc h.1, ite_eq_right fun h => hc h.1, ite_eq_right fun h => hc h.1, ite_eq_right fun h => hc h.1, add_zero, add_zero]

end Ops

end Fences.LS

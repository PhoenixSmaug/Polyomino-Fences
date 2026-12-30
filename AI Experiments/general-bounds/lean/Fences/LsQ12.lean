import Fences.LsQ11

/-! The transfer operator has the properties `Dat`, the operators. (For [Theorem 27.1].) -/

namespace Fences.LS
open Finset
open Complex (I)

variable {η : ℝ}

/-- the states `d` and `a` -/
def d2 : Rel2 := dg {0, 2}
def a2 : Rel2 := fl {0, 2}
theorem st_d2 : IsSt d2 := st_dg ⟨0, by simp⟩ (by simp)
theorem st_a2 : IsSt a2 := st_fl ⟨0, by simp⟩
theorem mn_of {R : Rel2} (hR : IsSt R) {x : ℤ} (h1 : x ∈ spp R) (h2 : ∀ y ∈ spp R, x ≤ y) : mn R = x := by
  obtain ⟨a, b⟩ := mn_mem hR; exact le_antisymm (b x h1) (h2 _ a)
theorem mn_d2 : mn d2 = 0 := mn_of st_d2 (by unfold d2; rw [spp_dg]; simp) (by unfold d2; rw [spp_dg]; simp)
theorem mn_a2 : mn a2 = 0 := mn_of st_a2 (by unfold a2; rw [spp_fl]; simp) (by unfold a2; rw [spp_fl]; simp)
theorem not_adj : ¬ Adjp ({0, 2} : Finset ℤ) := by rintro ⟨x, h1, h2⟩; simp at h1 h2; omega

theorem ini_fut (hη : 0 < η) (hzc : η < zc) {R : Rel2} (hR : IsSt R) : NN η (ini (spp R)) ≤ NN η R := by
  have h1 : spp (ini (spp R)) = spp R := spp_nx _ _
  unfold NN; rw [h1]
  have h2 : Fz η (ini (spp R)) ≤ Fz η R := by
    refine (fw_sum hη hzc (st_ini hR.spp_ne)).tsum_le_tsum (fun L => ?_) (fw_sum hη hzc hR)
    unfold fw
    by_cases h : Ok (ini (spp R)) L ∧ One (rn (ini (spp R)) L)
    · rw [ite_eq_left h, ite_eq_left (mono_same (ini_sub hR) h1 h.1 h.2)]
    · rw [ite_eq_right h]; split_ifs <;> positivity
  gcongr
theorem ini_sh (a : ℤ) (S : Finset ℤ) : ini (shS a S) = sh a (ini S) := by
  have := nx_sh a ∅ S; rwa [show sh a ∅ = ∅ by simp [sh]] at this

/-- the constant -/
noncomputable def KK (η : ℝ) : ℝ := 3 + 2 * NN η (sg 0) + 5 * (2 / η) ^ 6 * (1 + NN η d2) + NN η d2 + NN η a2 + (NN η d2)⁻¹ + 2 * Fz η (sg 0) / η + 1 / η ^ 2

open Classical in
/-- the operators, with their values on the states -/
structure Ops (η z k : ℝ) where
  (T1 T2 T3 T4 Tt P1 Pa Pb Pd P3 V Q : ES →L[ℂ] ES)
  (W VV V2 ep e : ES →L[ℂ] ℂ)
  hη : 0 < η
  hzc : η < zc
  hz0 : 0 < z
  hzη : 2 * z ≤ η
  n1 : ‖T1‖ ≤ 2 / η * z
  n2 : ‖T2‖ ≤ (2 / η) ^ 2 * z ^ 2
  n3 : ‖T3‖ ≤ (2 / η) ^ 3 * z ^ 3
  n4 : ‖T4‖ ≤ (2 / η) ^ 4 * z ^ 4
  h1 : ∀ R, IsSt R → T1 (br η k R) = ∑' S, ct η k z (fun _ S => S.card = 1) R S
  h2 : ∀ R, IsSt R → T2 (br η k R) = ∑' S, ct η k z (fun _ S => S.card = 2) R S
  h3 : ∀ R, IsSt R → T3 (br η k R) = ∑' S, ct η k z (fun _ S => 3 ≤ S.card) R S
  h4 : ∀ R, IsSt R → T4 (br η k R) = ∑' S, ct η k z (fun _ S => 4 ≤ S.card) R S
  ht : ∀ R, IsSt R → Tt (br η k R) = ∑' S, ct η k z (fun _ S => S.card = 3) R S
  h34 : ∀ g, T3 g = Tt g + T4 g
  m : ‖P1‖ ≤ 1 ∧ ‖Pa‖ ≤ 1 ∧ ‖Pb‖ ≤ 1 ∧ ‖Pd‖ ≤ 1 ∧ ‖P3‖ ≤ 1
  p1 : ∀ R, IsSt R → P1 (br η k R) = if ty1 R then br η k R else 0
  pa : ∀ R, IsSt R → Pa (br η k R) = if tya R then br η k R else 0
  pb : ∀ R, IsSt R → Pb (br η k R) = if tyb R then br η k R else 0
  pd : ∀ R, IsSt R → Pd (br η k R) = if tyd R then br η k R else 0
  p3 : ∀ R, IsSt R → P3 (br η k R) = if ty3 R then br η k R else 0
  nV : ‖V‖ ≤ 2 * NN η (sg 0)
  hV : ∀ R, IsSt R → V (br η k R) = if One R ∧ (spp R).card ≤ 2 then ∑ x ∈ spp R, br η k (sg x) else 0
  nQ : ‖Q‖ ≤ 1
  hQ : ∀ R, IsSt R → Q (br η k R) = if One R ∧ (spp R).card = 2 then br η k (ini (spp R)) else 0
  nW : ‖W‖ ≤ 1
  hW : ∀ R, IsSt R → W (br η k R) = wk k (spp R) * Fz z R
  nVV : ‖VV‖ ≤ 1
  hVV : ∀ R, IsSt R → VV (br η k R) = if One R then wk k (spp R) else 0
  nV2 : ‖V2‖ ≤ 2
  hV2 : ∀ R, IsSt R → V2 (br η k R) = if One R then (spp R).card * wk k (spp R) else 0
  nep : ‖ep‖ ≤ 1
  hep : ∀ R, IsSt R → ep (br η k R) = if ty1 R then wk k (spp R) else 0
  ne : ‖e‖ ≤ (NN η d2)⁻¹
  he : ∀ R, IsSt R → e (br η k R) = if R = sh (mn R - mn d2) d2 then fph k (mn R - mn d2) else 0

theorem hty1 {R : Rel2} (hR : IsSt R) (h : ty1 R) : One R := by obtain ⟨x, rfl⟩ := ty1_ex hR h; exact one_sg x
theorem N1' (hη : 0 < η) (hzc : η < zc) {R : Rel2} (hR : IsSt R) (ho : One R) : (2 : ℝ) ^ (spp R).card ≤ NN η R := le_mul_of_one_le_right (by positivity) (Fz_one hη hzc hη.le le_rfl hR ho)

set_option maxHeartbeats 1000000 in
theorem ops_ex {z k : ℝ} (hη : 0 < η) (hzc : η < zc) (hz0 : 0 < z) (hzη : 2 * z ≤ η) : Nonempty (Ops η z k) := by
  classical
  have hz := hz0.le
  have hz' : z ≤ η := by linarith
  have hη1 : η < 1 := hzc.trans zc_lt
  have hz1 : z ≤ 1 := by linarith
  set q := 2 / η with hq
  have hq1 : 1 ≤ q := by rw [hq, le_div_iff₀ hη]; linarith
  have hqz : 2 * z / η = q * z := by rw [hq]; ring
  have Np : ∀ {R}, IsSt R → 0 < NN η R := fun hR => NN_pos hη hzc hR
  have hNd := Np st_d2; have hNa := Np st_a2; have hN1 := Np (st_sg 0)
  -- the operators
  obtain ⟨T1, n1, h1⟩ := op_ex (k := k) (q := fun _ S => S.card = 1) hη hzc hz hzη (fun a R S => by beta_reduce; rw [shS_card]) (m := 1) fun R S h => h.ge
  obtain ⟨T2, n2, h2⟩ := op_ex (k := k) (q := fun _ S => S.card = 2) hη hzc hz hzη (fun a R S => by beta_reduce; rw [shS_card]) (m := 2) fun R S h => h.ge
  obtain ⟨T3, n3, h3⟩ := op_ex (k := k) (q := fun _ S => 3 ≤ S.card) hη hzc hz hzη (fun a R S => by beta_reduce; rw [shS_card]) (m := 3) fun R S h => h
  obtain ⟨T4, n4, h4⟩ := op_ex (k := k) (q := fun _ S => 4 ≤ S.card) hη hzc hz hzη (fun a R S => by beta_reduce; rw [shS_card]) (m := 4) fun R S h => h
  obtain ⟨Tt, nt, ht⟩ := op_ex (k := k) (q := fun _ S => S.card = 3) hη hzc hz hzη (fun a R S => by beta_reduce; rw [shS_card]) (m := 3) fun R S h => h.ge
  rw [hqz, mul_pow] at n1 n2 n3 n4
  rw [pow_one, pow_one] at n1
  have h34 : ∀ g, T3 g = Tt g + T4 g := fun g => by
    refine eqg (k := k) hη hzc (Φ := T3) (Ψ := Tt + T4) (fun R hR => ?_) g
    rw [ContinuousLinearMap.add_apply, h3 R hR, ht R hR, h4 R hR, ← (ct_sum hη hzc hz hzη hR (m := 0) fun _ _ => Nat.zero_le _).1.tsum_add (ct_sum hη hzc hz hzη hR (m := 0) fun _ _ => Nat.zero_le _).1]
    refine tsum_congr fun S => ?_
    unfold ct; rw [← add_smul]; congr 1
    by_cases hc : Tc R S
    · rcases (by omega : S.card < 3 ∨ S.card = 3 ∨ 4 ≤ S.card) with h | h | h
      · rw [ite_eq_right fun h' => by omega, ite_eq_right fun h' => by omega, ite_eq_right fun h' => by omega, add_zero]
      · rw [ite_eq_left ⟨hc, by omega⟩, ite_eq_left ⟨hc, h⟩, ite_eq_right fun h' => by omega, add_zero]
      · rw [ite_eq_left ⟨hc, by omega⟩, ite_eq_right fun h' => by omega, ite_eq_left ⟨hc, h⟩, zero_add]
    · rw [ite_eq_right fun h => hc h.1, ite_eq_right fun h => hc h.1, ite_eq_right fun h => hc h.1, add_zero]
  -- the projections
  obtain ⟨P1, m1, p1⟩ := pr_ex (k := k) hη hzc (t := ty1) ty1_sh
  obtain ⟨Pa, ma, pa⟩ := pr_ex (k := k) hη hzc (t := tya) tya_sh
  obtain ⟨Pb, mb, pb⟩ := pr_ex (k := k) hη hzc (t := tyb) tyb_sh
  obtain ⟨Pd, md, pd⟩ := pr_ex (k := k) hη hzc (t := tyd) tyd_sh
  obtain ⟨P3, m3, p3⟩ := pr_ex (k := k) hη hzc (t := ty3) ty3_sh
  have F1 : ∀ {R}, IsSt R → One R → 1 ≤ Fz η R := fun hR ho => Fz_one hη hzc hη.le le_rfl hR ho
  have N1 : ∀ {R}, IsSt R → One R → (2 : ℝ) ^ (spp R).card ≤ NN η R := fun hR ho => le_mul_of_one_le_right (by positivity) (F1 hR ho)
  have Nsg : ∀ x, NN η (sg x) = NN η (sg 0) := fun x => by rw [show sg x = sh x (sg 0) by rw [sh_sg, zero_add], NN_sh]
  -- the cells of a block
  obtain ⟨V, nV, hV⟩ : ∃ Φ : ES →L[ℂ] ES, ‖Φ‖ ≤ 2 * NN η (sg 0) ∧ ∀ R, IsSt R → Φ (br η k R) = if One R ∧ (spp R).card ≤ 2 then ∑ x ∈ spp R, br η k (sg x) else 0 := by
    refine ES_lift hη hzc (by positivity) (fun R => if One R ∧ (spp R).card ≤ 2 then ∑ x ∈ spp R, br η k (sg x) else 0) (fun R hR => ?_) fun R a hR => ?_
    · by_cases h : One R ∧ (spp R).card ≤ 2
      · simp only [ite_eq_left h]
        have b1 : ‖∑ x ∈ spp R, br η k (sg x)‖ ≤ (spp R).card * NN η (sg 0) := by
          refine (norm_sum_le _ _).trans ?_
          rw [← nsmul_eq_mul]; exact sum_le_card_nsmul _ _ _ fun x _ => by rw [br_norm hη hzc (st_sg x), Nsg]
        have b2 : ((spp R).card : ℝ) ≤ 2 := by exact_mod_cast h.2
        have b3 : 1 ≤ NN η R := (one_le_pow₀ one_le_two).trans (N1 hR h.1)
        calc _ ≤ _ := b1
          _ ≤ 2 * NN η (sg 0) * 1 := by rw [mul_one]; gcongr
          _ ≤ _ := by gcongr
      · simp only [ite_eq_right h, norm_zero]; have := Np hR; positivity
    · by_cases h : One R ∧ (spp R).card ≤ 2
      · have h' : One (sh a R) ∧ (spp (sh a R)).card ≤ 2 := by rw [one_sh, cd_sh]; exact h
        simp only [ite_eq_left h, ite_eq_left h']
        rw [spp_sh]; unfold shS; rw [sum_image fun x _ y _ h => add_left_injective a h, smul_sum]
        exact sum_congr rfl fun x _ => by rw [← sh_sg, br_sh (st_sg x)]
      · have h' : ¬ (One (sh a R) ∧ (spp (sh a R)).card ≤ 2) := by rw [one_sh, cd_sh]; exact h
        simp only [ite_eq_right h, ite_eq_right h', smul_zero]
  -- separation of a pair
  obtain ⟨Q, nQ, hQ⟩ : ∃ Φ : ES →L[ℂ] ES, ‖Φ‖ ≤ 1 ∧ ∀ R, IsSt R → Φ (br η k R) = if One R ∧ (spp R).card = 2 then br η k (ini (spp R)) else 0 := by
    refine ES_lift hη hzc zero_le_one (fun R => if One R ∧ (spp R).card = 2 then br η k (ini (spp R)) else 0) (fun R hR => ?_) fun R a hR => ?_
    · rw [one_mul]; by_cases h : One R ∧ (spp R).card = 2
      · simp only [ite_eq_left h]; rw [br_norm hη hzc (st_ini hR.spp_ne)]; exact ini_fut hη hzc hR
      · simp only [ite_eq_right h, norm_zero]; exact (Np hR).le
    · by_cases h : One R ∧ (spp R).card = 2
      · have h' : One (sh a R) ∧ (spp (sh a R)).card = 2 := by rw [one_sh, cd_sh]; exact h
        simp only [ite_eq_left h, ite_eq_left h']; rw [spp_sh, ini_sh, br_sh (st_ini hR.spp_ne)]
      · have h' : ¬ (One (sh a R) ∧ (spp (sh a R)).card = 2) := by rw [one_sh, cd_sh]; exact h
        simp only [ite_eq_right h, ite_eq_right h', smul_zero]
  -- the functionals
  have wb : ∀ R : Rel2, ‖wk k (spp R)‖ ≤ 2 ^ (spp R).card := fun R => (wk_norm k _).trans (card_two _)
  obtain ⟨W, nW, hW⟩ : ∃ Φ : ES →L[ℂ] ℂ, ‖Φ‖ ≤ 1 ∧ ∀ R, IsSt R → Φ (br η k R) = wk k (spp R) * Fz z R := by
    refine ES_lift hη hzc zero_le_one (fun R => wk k (spp R) * (Fz z R : ℂ)) (fun R hR => ?_) fun R a hR => ?_
    · rw [one_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Fz_nn hz _)]
      exact mul_le_mul (wb R) (Fz_mono hη hzc hz hz' hR) (Fz_nn hz _) (by positivity)
    · beta_reduce; rw [spp_sh, wk_sh, Fz_sh, smul_eq_mul, mul_assoc]
  obtain ⟨VV, nVV, hVV⟩ : ∃ Φ : ES →L[ℂ] ℂ, ‖Φ‖ ≤ 1 ∧ ∀ R, IsSt R → Φ (br η k R) = if One R then wk k (spp R) else 0 := by
    refine ES_lift hη hzc zero_le_one (fun R => if One R then wk k (spp R) else 0) (fun R hR => ?_) fun R a hR => ?_
    · rw [one_mul]; by_cases h : One R
      · simp only [ite_eq_left h]; exact (wb R).trans (N1 hR h)
      · simp only [ite_eq_right h, norm_zero]; exact (Np hR).le
    · by_cases h : One R
      · simp only [ite_eq_left h, ite_eq_left ((one_sh a R).2 h)]; rw [spp_sh, wk_sh, smul_eq_mul]
      · simp only [ite_eq_right h, ite_eq_right fun h' => h ((one_sh a R).1 h'), smul_zero]
  obtain ⟨V2, nV2, hV2⟩ : ∃ Φ : ES →L[ℂ] ℂ, ‖Φ‖ ≤ 2 ∧ ∀ R, IsSt R → Φ (br η k R) = if One R then (spp R).card * wk k (spp R) else 0 := by
    refine ES_lift hη hzc zero_le_two (fun R => if One R then ((spp R).card : ℂ) * wk k (spp R) else 0) (fun R hR => ?_) fun R a hR => ?_
    · by_cases h : One R
      · simp only [ite_eq_left h]; rw [norm_mul, Complex.norm_natCast]
        calc _ ≤ ((spp R).card : ℝ) * (spp R).card := by gcongr; exact wk_norm k _
          _ ≤ 2 * 2 ^ (spp R).card := sq_two _
          _ ≤ _ := by gcongr; exact N1 hR h
      · simp only [ite_eq_right h, norm_zero]; have := Np hR; positivity
    · by_cases h : One R
      · simp only [ite_eq_left h, ite_eq_left ((one_sh a R).2 h)]; rw [cd_sh, spp_sh, wk_sh, smul_eq_mul]; ring
      · simp only [ite_eq_right h, ite_eq_right fun h' => h ((one_sh a R).1 h'), smul_zero]
  obtain ⟨ep, nep, hep⟩ : ∃ Φ : ES →L[ℂ] ℂ, ‖Φ‖ ≤ 1 ∧ ∀ R, IsSt R → Φ (br η k R) = if ty1 R then wk k (spp R) else 0 := by
    refine ES_lift hη hzc zero_le_one (fun R => if ty1 R then wk k (spp R) else 0) (fun R hR => ?_) fun R a hR => ?_
    · rw [one_mul]; by_cases h : ty1 R
      · simp only [ite_eq_left h]; exact (wb R).trans (N1 hR (hty1 hR h))
      · simp only [ite_eq_right h, norm_zero]; exact (Np hR).le
    · by_cases h : ty1 R
      · simp only [ite_eq_left h, ite_eq_left ((ty1_sh a R).2 h)]; rw [spp_sh, wk_sh, smul_eq_mul]
      · simp only [ite_eq_right h, ite_eq_right fun h' => h ((ty1_sh a R).1 h'), smul_zero]
  obtain ⟨e, ne, he⟩ := co_ex (k := k) hη hzc st_d2
  exact ⟨⟨T1, T2, T3, T4, Tt, P1, Pa, Pb, Pd, P3, V, Q, W, VV, V2, ep, e, hη, hzc, hz0, hzη, n1, n2, n3, n4, h1, h2, h3, h4, ht, h34, ⟨m1, ma, mb, md, m3⟩,
    p1, pa, pb, pd, p3, nV, hV, nQ, hQ, nW, hW, nVV, hVV, nV2, hV2, nep, hep, ne, he⟩⟩

end Fences.LS

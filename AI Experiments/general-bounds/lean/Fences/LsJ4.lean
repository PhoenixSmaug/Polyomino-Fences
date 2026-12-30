import Fences.LsJ3

/-! [Theorem 23.2]: the partition of scales and the pointwise bounds -/

namespace Fences.LS
open Filter Topology MeasureTheory Finset GS GE ComplexConjugate
open Complex (I)

noncomputable def th (x : ℝ) : ℝ := max 0 (min 1 (2 - x))
theorem th_nn (x : ℝ) : 0 ≤ th x := le_max_left _ _
theorem th_le (x : ℝ) : th x ≤ 1 := max_le zero_le_one (min_le_left _ _)
theorem th_one {x : ℝ} (h : x ≤ 1) : th x = 1 := by unfold th; rw [min_eq_left (by linarith)]; exact max_eq_right zero_le_one
theorem th_zero {x : ℝ} (h : 2 ≤ x) : th x = 0 := max_eq_left ((min_le_right _ _).trans (by linarith))
theorem th_anti {x y : ℝ} (h : x ≤ y) : th y ≤ th x := max_le_max le_rfl (min_le_min le_rfl (by linarith))
theorem th_cont : Continuous th := by unfold th; fun_prop
theorem th_lip (x y : ℝ) : |th x - th y| ≤ |x - y| := by
  unfold th
  have h := abs_max_sub_max_le_max (0 : ℝ) (min 1 (2 - x)) 0 (min 1 (2 - y))
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg (min 1 (2 - x) - min 1 (2 - y)))] at h
  refine h.trans ?_
  have h1 := abs_min_sub_min_le_max (1 : ℝ) (2 - x) 1 (2 - y)
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)] at h1
  refine h1.trans (le_of_eq ?_); rw [abs_sub_comm]; congr 1; ring

/-- the partition of scales -/
noncomputable def gam (j : ℕ) (x : ℝ) : ℝ := if j = 0 then th x else th x - th (2 * x)
theorem gam_cont (j : ℕ) : Continuous (gam j) := by unfold gam; have := th_cont; split_ifs <;> fun_prop
theorem gam_nn {j : ℕ} {x : ℝ} (hx : 0 ≤ x) : 0 ≤ gam j x := by unfold gam; split_ifs; exacts [th_nn x, sub_nonneg.2 (th_anti (by linarith))]
theorem gam_le (j : ℕ) (x : ℝ) : gam j x ≤ 1 := by unfold gam; split_ifs; exacts [th_le x, by linarith [th_le x, th_nn (2 * x)]]
theorem gam_big (j : ℕ) {x : ℝ} (h : 2 ≤ x) : gam j x = 0 := by unfold gam; rw [th_zero h, th_zero (by linarith)]; simp
theorem gam_small {j : ℕ} (hj : j ≠ 0) {x : ℝ} (h : x ≤ 1 / 2) : gam j x = 0 := by unfold gam; rw [ite_eq_right hj, th_one (by linarith), th_one (by linarith)]; simp
theorem gam_lip (j : ℕ) (x y : ℝ) : |gam j x - gam j y| ≤ 3 * |x - y| := by
  unfold gam; split_ifs
  · have := th_lip x y; have := abs_nonneg (x - y); linarith
  · have h1 := th_lip x y; have h2 := th_lip (2 * x) (2 * y)
    rw [← mul_sub, abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num)] at h2
    have e : th x - th (2 * x) - (th y - th (2 * y)) = (th x - th y) - (th (2 * x) - th (2 * y)) := by ring
    rw [e]; have := abs_sub (th x - th y) (th (2 * x) - th (2 * y)); linarith
theorem gam_sum (x : ℝ) (J : ℕ) : ∑ j ∈ range (J + 1), gam j (x / 2 ^ j) = th (x / 2 ^ J) := by
  induction J with
  | zero => simp [gam]
  | succ J ih =>
    rw [sum_range_succ, ih]; unfold gam; rw [ite_eq_right (Nat.succ_ne_zero J)]
    have : 2 * (x / 2 ^ (J + 1)) = x / 2 ^ J := by rw [pow_succ]; field_simp
    rw [this]; ring

variable {ε η : ℝ} {T p : ℕ} {P : Finset Cell} {o : Cell}

/-- the scales that matter -/
def Act (μ ℓ : ℝ) (j : ℕ) : Prop := ℓ / (2 ^ j * μ) ≤ 4 ∧ (j = 0 ∨ 1 / 4 ≤ ℓ / (2 ^ j * μ))

/-- bounds for `D_∘` in terms of `X = ℓ/s` -/
theorem D_disc (hp : Par ε η T p) {n : ℕ} (hP : IsPolyomino n P) (ho : o ∈ P) {s : ℝ} (hs : 0 < s) (hs1 : 1 / s ≤ η / 2) :
    DD s η T p disc P o ≤ (1 + ε) * (ell P / s + 3 * η) ∧ (ell P / s ≤ T - 2 → (1 - ε) * (ell P / s - 3 * η) ≤ DD s η T p disc P o) ∧ (T - 2 < ell P / s → 6 ≤ DD s η T p disc P o) := by
  have hT : (20 : ℝ) ≤ T := by exact_mod_cast hp.hT
  have he := hp.e1; have he0 := hp.e0
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · have := D_up (s := s) (o := o) hp hP hs disc_body fun u hu => by rwa [disc, mem_closedBall_zero_iff] at hu
    rwa [dW_disc] at this
  · by_cases h0 : 0 ≤ ell P / s - 3 * η
    · exact D_low1 hp hP ho hs hs1 h h0
    · exact (mul_nonpos_of_nonneg_of_nonpos (by linarith) (not_le.1 h0).le).trans (Real.rpow_nonneg (VV_nn disc_nn) _)
  · have := D_low2 hp hP ho hs hs1 h
    have h7 : (7 : ℝ) ≤ T / 2 - 3 := by linarith
    nlinarith

theorem gam_close (hp : Par ε η T p) {n : ℕ} (hP : IsPolyomino n P) (ho : o ∈ P) {μ : ℝ} (hμ : 0 < μ) (hμ1 : 1 / μ ≤ η / 2) (j : ℕ) :
    (Act μ (ell P) j → |gam j (DD (2 ^ j * μ) η T p disc P o) - gam j (ell P / (2 ^ j * μ))| ≤ 24 * ε) ∧ (¬ Act μ (ell P) j → gam j (DD (2 ^ j * μ) η T p disc P o) = 0 ∧ gam j (ell P / (2 ^ j * μ)) = 0) := by
  have hT : (20 : ℝ) ≤ T := by exact_mod_cast hp.hT
  have he := hp.e1; have he0 := hp.e0; have hη := hp.h1; have hη0 := hp.h0
  have h2j : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  set s := 2 ^ j * μ with hs
  have hs0 : 0 < s := by positivity
  have hs1 : 1 / s ≤ η / 2 := le_trans (by gcongr; nlinarith) hμ1
  obtain ⟨d1, d2, d3⟩ := D_disc hp hP ho hs0 hs1
  set X := ell P / s
  set y := DD s η T p disc P o
  have hX0 : 0 ≤ X := div_nonneg (by linarith [ell_pos hP]) hs0.le
  constructor
  · rintro ⟨h1, -⟩
    have h2 := d2 (by linarith)
    refine (gam_lip j _ _).trans ?_
    have : |y - X| ≤ 8 * ε := by
      rw [abs_le]; constructor <;> nlinarith [mul_nonneg he0.le hX0, mul_nonneg he0.le hη0.le]
    linarith
  · intro h
    by_cases h3 : X ≤ T - 2
    · have h4 := d2 h3
      by_cases h5 : X ≤ 4
      · have h6 : j ≠ 0 ∧ X < 1 / 4 := by
          unfold Act at h; rw [not_and_or, not_or, not_le] at h; have h' := h.resolve_left (not_lt.2 h5); exact ⟨h'.1, not_le.1 h'.2⟩
        refine ⟨gam_small h6.1 ?_, gam_small h6.1 (by linarith [h6.2])⟩
        refine d1.trans ?_
        calc (1 + ε) * (X + 3 * η) ≤ (1 + 1 / 30) * (1 / 4 + 3 * (1 / 30)) := by gcongr <;> linarith [h6.2]
          _ ≤ _ := by norm_num
      · push Not at h5
        refine ⟨gam_big j ?_, gam_big j (by linarith)⟩
        refine le_trans ?_ h4
        calc (2 : ℝ) ≤ (1 - 1 / 30) * (4 - 3 * (1 / 30)) := by norm_num
          _ ≤ _ := by gcongr <;> linarith
    · push Not at h3
      exact ⟨gam_big j (by linarith [d3 h3]), gam_big j (by linarith)⟩

theorem act_sums {μ ℓ : ℝ} (hμ : 0 < μ) (hℓ : 0 < ℓ) (J : ℕ) : ∃ A ⊆ range (J + 1), (∀ j ∈ range (J + 1), j ∈ A ↔ Act μ ℓ j) ∧ ∑ j ∈ A, 2 ^ j * μ ≤ μ + 8 * ℓ ∧ (A.card : ℝ) ≤ 33 := by
  classical
  set A := (range (J + 1)).filter (Act μ ℓ) with hA
  refine ⟨A, filter_subset _ _, fun j hj => by rw [hA, mem_filter]; exact and_iff_right hj, ?_⟩
  -- the positive scales
  have geo : ∀ M : ℕ, ∑ j ∈ (range M).filter (fun j => 2 ^ j * μ ≤ 4 * ℓ), 2 ^ j * μ ≤ 8 * ℓ := fun M => by
    induction M with
    | zero => simp; positivity
    | succ M ih =>
      rw [range_add_one, filter_insert]
      split_ifs with h
      · have h1 : ∑ j ∈ insert M ((range M).filter fun j => 2 ^ j * μ ≤ 4 * ℓ), 2 ^ j * μ ≤ ∑ j ∈ range (M + 1), 2 ^ j * μ :=
          sum_le_sum_of_subset_of_nonneg (by rw [range_add_one]; exact insert_subset_insert _ (filter_subset _ _)) fun _ _ _ => by positivity
        refine h1.trans ?_
        rw [← sum_mul]
        have h2 := geom_sum_eq (show (2 : ℝ) ≠ 1 by norm_num) (M + 1)
        rw [h2, pow_succ]; nlinarith
      · exact ih
  have h1 : A.erase 0 ⊆ (range (J + 1)).filter fun j => 2 ^ j * μ ≤ 4 * ℓ := fun j hj => by
    obtain ⟨h0, hj⟩ := mem_erase.1 hj
    obtain ⟨h2, h3, h4⟩ := mem_filter.1 hj
    refine mem_filter.2 ⟨h2, ?_⟩
    have h5 := h4.resolve_left h0
    rw [div_le_div_iff₀ (by norm_num) (by positivity)] at h5; linarith
  have h2 : ∑ j ∈ A.erase 0, 2 ^ j * μ ≤ 8 * ℓ := (sum_le_sum_of_subset_of_nonneg h1 fun _ _ _ => by positivity).trans (geo _)
  constructor
  · by_cases h0 : 0 ∈ A
    · rw [← add_sum_erase _ _ h0]; simp only [pow_zero, one_mul]; linarith
    · rw [erase_eq_of_notMem h0] at h2; linarith
  · have h3 : ((A.erase 0).card : ℝ) * (ℓ / 4) ≤ 8 * ℓ := by
      refine le_trans ?_ h2
      rw [← nsmul_eq_mul]
      refine card_nsmul_le_sum _ _ _ fun j hj => ?_
      obtain ⟨-, hj⟩ := mem_erase.1 hj
      have h4 := (mem_filter.1 hj).2.1
      rw [div_le_iff₀ (by positivity)] at h4; linarith
    have h4 : ((A.erase 0).card : ℝ) ≤ 32 := by
      by_contra hc; push Not at hc; nlinarith
    have h5 : A.card ≤ (A.erase 0).card + 1 := by have := pred_card_le_card_erase (s := A) (a := 0); omega
    have : (A.card : ℝ) ≤ (A.erase 0).card + 1 := by exact_mod_cast h5
    linarith

/-- **the pointwise bounds** for the sums over the scales -/
theorem scale_sums (hp : Par ε η T p) {n : ℕ} (hP : IsPolyomino n P) (ho : o ∈ P) {μ : ℝ} (hμ : 0 < μ) (hμ1 : 1 / μ ≤ η / 2) (J : ℕ) {W : Set ℂ} (hb : IsBody W) (hW1 : ∀ u ∈ W, ‖u‖ ≤ 1) :
    ∑ j ∈ range (J + 1), 2 ^ j * μ * (gam j (DD (2 ^ j * μ) η T p disc P o) * DD (2 ^ j * μ) η T p W P o) ≤ dW W P + 850 * ε * (ell P + μ) ∧
    (ell P ≤ 2 ^ J * μ → ell P - 850 * ε * (ell P + μ) ≤ ∑ j ∈ range (J + 1), 2 ^ j * μ * (gam j (DD (2 ^ j * μ) η T p disc P o) * DD (2 ^ j * μ) η T p disc P o)) := by
  classical
  have he := hp.e1; have he0 := hp.e0; have hη := hp.h1; have hη0 := hp.h0
  have hℓ : 0 < ell P := by linarith [ell_pos hP]
  obtain ⟨A, hAs, hA, hA1, hA2⟩ := act_sums hμ hℓ J
  have hT : 1 ≤ T := by have := hp.hT; omega
  have hs0 : ∀ j : ℕ, 0 < 2 ^ j * μ := fun j => by positivity
  have hs1 : ∀ j : ℕ, 1 / (2 ^ j * μ) ≤ η / 2 := fun j => le_trans (by gcongr; exact le_mul_of_one_le_left hμ.le (one_le_pow₀ (by norm_num))) hμ1
  let y : ℕ → ℝ := fun j => DD (2 ^ j * μ) η T p disc P o
  have hy0 : ∀ j, 0 ≤ y j := fun j => Real.rpow_nonneg (VV_nn disc_nn) _
  have hg0 : ∀ j, 0 ≤ gam j (y j) := fun j => gam_nn (hy0 j)
  have hgz : ∀ j ∈ range (J + 1), j ∉ A → gam j (y j) = 0 := fun j hj h => ((gam_close hp hP ho hμ hμ1 j).2 (fun h' => h ((hA j hj).2 h'))).1
  -- the sum of the cut-offs
  have hX : ∀ j : ℕ, ell P / (2 ^ j * μ) = (ell P / μ) / 2 ^ j := fun j => by rw [mul_comm, div_div]
  have hpart : ∑ j ∈ range (J + 1), gam j (ell P / (2 ^ j * μ)) = th ((ell P / μ) / 2 ^ J) := by simp only [hX]; exact gam_sum _ _
  have hdiff : |∑ j ∈ range (J + 1), gam j (y j) - ∑ j ∈ range (J + 1), gam j (ell P / (2 ^ j * μ))| ≤ 792 * ε := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [← sum_subset hAs fun j hj h => by
      have := (gam_close (o := o) hp hP ho hμ hμ1 j).2 fun h' => h ((hA j hj).2 h')
      show |gam j (DD (2 ^ j * μ) η T p disc P o) - _| = 0
      rw [this.1, this.2]; simp]
    refine (sum_le_card_nsmul _ _ (24 * ε) fun j hj => (gam_close hp hP ho hμ hμ1 j).1 ((hA j (hAs hj)).1 hj)).trans ?_
    rw [nsmul_eq_mul]; nlinarith
  rw [hpart] at hdiff
  have hs : ∑ j ∈ range (J + 1), 2 ^ j * μ * gam j (y j) ≤ μ + 8 * ell P := by
    rw [← sum_subset hAs fun j hj h => by rw [hgz j hj h, mul_zero]]
    refine (sum_le_sum fun j _ => ?_).trans hA1
    exact mul_le_of_le_one_right (hs0 j).le (gam_le _ _)
  have hsn : 0 ≤ ∑ j ∈ range (J + 1), 2 ^ j * μ * gam j (y j) := sum_nonneg fun j _ => mul_nonneg (hs0 j).le (hg0 j)
  set Sa := ∑ j ∈ range (J + 1), gam j (y j)
  set Sb := ∑ j ∈ range (J + 1), 2 ^ j * μ * gam j (y j)
  have hd := abs_le.1 hdiff
  have hdW0 : 0 ≤ dW W P := by obtain ⟨v, -, h⟩ := dN_attain hP (hW_inv hb); rw [dW_eq, h]; exact hW_nonneg hb v
  have hdW1 : dW W P ≤ ell P := by
    obtain ⟨v, hv, h⟩ := dN_attain hP (hW_inv hb)
    rw [dW_eq, h]; refine (hW_le hb fun u hu => (ip_leb u v).trans (mul_le_of_le_one_left (norm_nonneg _) (hW1 u hu))).trans (ell_ge hP hv)
  constructor
  · have h1 : ∑ j ∈ range (J + 1), 2 ^ j * μ * (gam j (y j) * DD (2 ^ j * μ) η T p W P o) ≤ (1 + ε) * (dW W P * Sa + 3 * η * Sb) := by
      simp only [Sa, Sb]
      rw [mul_sum, mul_sum, ← sum_add_distrib, mul_sum]
      refine sum_le_sum fun j _ => ?_
      have h2 := D_up (o := o) hp hP (hs0 j) hb hW1
      calc _ ≤ 2 ^ j * μ * (gam j (y j) * ((1 + ε) * (dW W P / (2 ^ j * μ) + 3 * η))) := by have := hg0 j; have := hs0 j; gcongr
        _ = _ := by have := (hs0 j).ne'; field_simp
    refine h1.trans ?_
    have h3 : Sa ≤ 1 + 792 * ε := by linarith [hd.2, th_le ((ell P / μ) / 2 ^ J)]
    have h4 : dW W P * Sa ≤ dW W P + 792 * ε * ell P := by
      calc _ ≤ dW W P * (1 + 792 * ε) := by gcongr
        _ = dW W P + 792 * ε * dW W P := by ring
        _ ≤ _ := by gcongr
    have h5 : 3 * η * Sb ≤ 3 * ε * (μ + 8 * ell P) := by gcongr
    have h6 : dW W P * Sa + 3 * η * Sb ≤ dW W P + 816 * ε * (ell P + μ) := by nlinarith [mul_pos he0 hμ, mul_pos he0 hℓ]
    calc _ ≤ (1 + ε) * (dW W P + 816 * ε * (ell P + μ)) := by gcongr
      _ = dW W P + ε * dW W P + 816 * ε * (ell P + μ) + ε * (816 * ε * (ell P + μ)) := by ring
      _ ≤ dW W P + ε * (ell P + μ) + 816 * ε * (ell P + μ) + 1 / 30 * (816 * ε * (ell P + μ)) := by gcongr; linarith
      _ ≤ _ := by nlinarith [mul_pos he0 hμ, mul_pos he0 hℓ]
  · intro hJ
    have h1 : (1 - ε) * (ell P * Sa - 3 * η * Sb) ≤ ∑ j ∈ range (J + 1), 2 ^ j * μ * (gam j (y j) * DD (2 ^ j * μ) η T p disc P o) := by
      simp only [Sa, Sb]
      rw [mul_sum, mul_sum, ← sum_sub_distrib, mul_sum]
      refine sum_le_sum fun j hj => ?_
      by_cases hjA : j ∈ A
      · have hact := (hA j hj).1 hjA
        have hT' : (20 : ℝ) ≤ T := by exact_mod_cast hp.hT
        have h2 := (D_disc (o := o) hp hP ho (hs0 j) (hs1 j)).2.1 (by linarith [hact.1])
        calc _ = 2 ^ j * μ * (gam j (y j) * ((1 - ε) * (ell P / (2 ^ j * μ) - 3 * η))) := by have := (hs0 j).ne'; field_simp
          _ ≤ _ := by have := hg0 j; have := hs0 j; gcongr
      · rw [hgz j hj hjA]; simp
    refine le_trans ?_ h1
    have hth : th ((ell P / μ) / 2 ^ J) = 1 := th_one (by rw [div_div, div_le_one (by positivity)]; linarith)
    rw [hth] at hd
    have h3 : 1 - 792 * ε ≤ Sa := by linarith [hd.1]
    have h4 : ell P * (1 - 792 * ε) ≤ ell P * Sa := by gcongr
    have h5 : 3 * η * Sb ≤ 3 * ε * (μ + 8 * ell P) := by gcongr
    have h6 : ell P - 816 * ε * (ell P + μ) ≤ ell P * Sa - 3 * η * Sb := by nlinarith [mul_pos he0 hμ, mul_pos he0 hℓ]
    have h7 : (1 - ε) * (ell P - 816 * ε * (ell P + μ)) ≤ (1 - ε) * (ell P * Sa - 3 * η * Sb) := by gcongr; linarith
    refine le_trans ?_ h7
    nlinarith [mul_pos he0 hμ, mul_pos he0 hℓ, mul_pos (mul_pos he0 he0) hμ, mul_pos (mul_pos he0 he0) hℓ]

end Fences.LS

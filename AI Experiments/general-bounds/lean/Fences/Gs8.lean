import Fences.Gs7

/-! At the critical speed the irreducible animals form a probability distribution with finite mean size (E7). -/

namespace Fences.GS
open Finset

theorem costly_mono {z δ δ' : ℝ} (hz : IsCrit z) (h : δ ≤ δ') (hc : Costly z δ) : Costly z δ' := by
  obtain ⟨c, c0, K, hK⟩ := hc
  refine ⟨c, c0, K, fun n => le_trans ?_ (hK n)⟩
  have h1 : (cnt n (δ' * n) : ℝ) ≤ cnt n (δ * n) := Nat.cast_le.2 (cnt_mono n (by gcongr))
  exact mul_le_mul_of_nonneg_right h1 (pow_nonneg hz.1.le _)

theorem costly_big {z δ : ℝ} (h : 1 < δ) : Costly z δ := by
  refine ⟨1, one_pos, 0, fun n => ?_⟩
  have : cnt n (δ * n) = 0 := by
    unfold cnt; rw [Set.ncard_eq_zero (cnt_finite _ _)]
    ext P; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨h1, rfl, h3⟩
    have h4 : (width P : ℝ) ≤ P.card := by exact_mod_cast width_le P
    have h5 : (1 : ℝ) ≤ P.card := by exact_mod_cast card_pos.2 h1.ne
    nlinarith
  rw [this]; simp

/-- the tilted weight -/
noncomputable def Ph (z β ε : ℝ) : ENNReal := ∑' P : Ir, ENNReal.ofReal (z ^ P.1.card * Real.exp (ε * (β * width P.1 - P.1.card)))

theorem Ph_ge {z β δ ε : ℝ} (hz : IsCrit z) (hδ : ¬ Costly z δ) (hβ : 0 < β) (h1 : 1 < β * δ) (hε : 0 < ε) : 1 ≤ Ph z β ε := by
  by_contra hlt
  push Not at hlt
  apply hδ
  let g : Finset Cell → ENNReal := fun P => ENNReal.ofReal (z ^ P.card * Real.exp (ε * (β * width P - P.card)))
  have hg : ∀ P Q, IsAn P → IsAn Q → g (glue P Q) = g P * g Q := fun P Q hP hQ => by
    simp only [g]
    rw [← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hz.1.le _) (Real.exp_pos _).le), glue_card hP hQ, glue_width hP hQ, pow_add]
    congr 1
    rw [mul_mul_mul_comm, ← Real.exp_add]; congr 2; push_cast; ring
  have hS : ∑' P : An, g P.1 < ⊤ := by
    rw [gen1 g hg]
    simp_rw [pow_succ]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
    refine ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (tsub_pos_of_lt hlt)) (lt_trans hlt ENNReal.one_lt_top)
  set S := ∑' P : An, g P.1 with hSd
  have hc : 0 < ε * (β * δ - 1) := mul_pos hε (by linarith)
  refine ⟨ε * (β * δ - 1), hc, S.toReal, fun n => ?_⟩
  let X : Finset Cell → Prop := fun P => IsAn P ∧ δ * P.card ≤ width P
  let h : ℕ → ENNReal := fun n => ENNReal.ofReal (z ^ n * Real.exp (ε * (β * δ - 1) * n))
  have h2 : ∑' P : {P // X P}, h P.1.card ≤ S := by
    refine le_trans (ENNReal.tsum_le_tsum fun P => ?_) (ENNReal.tsum_comp_le_tsum_of_injective (f := fun P : {P // X P} => (⟨P.1, P.2.1⟩ : An))
      (fun P Q h => Subtype.ext (congrArg (fun x : An => x.1) h)) fun P => g P.1)
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (pow_nonneg hz.1.le _))
    have := P.2.2
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hε.le
    nlinarith [mul_le_mul_of_nonneg_left this hβ.le]
  rw [by_size X (fun P h => h.1)] at h2
  have h3 := (ENNReal.le_tsum n).trans h2
  have h4 : {P | X P ∧ P.card = n}.ncard = cnt n (δ * n) := by
    unfold cnt; congr 1; ext P; simp only [X, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨a, b⟩, rfl⟩; exact ⟨a, rfl, b⟩
    · rintro ⟨a, rfl, b⟩; exact ⟨⟨a, b⟩, rfl⟩
  rw [h4, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at h3
  have h5 := (ENNReal.ofReal_le_iff_le_toReal hS.ne).1 h3
  rw [show -(ε * (β * δ - 1)) * n = -(ε * (β * δ - 1) * n) by ring, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  linarith

theorem exp_small {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : Real.exp (-x) ≤ 1 - x / 2 := by
  have h2 := Real.add_one_le_exp x
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by linarith)]
  refine le_trans ?_ h2
  rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith

theorem exp_big {x : ℝ} : Real.exp x ≤ 1 + x * Real.exp x := by
  have h2 := Real.add_one_le_exp (-x)
  have h3 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos x]

theorem mean_statement : MeanStatement := by
  classical
  intro z hz ⟨δ, δp, hδ⟩
  let D : Set ℝ := {δ | ¬ Costly z δ}
  have hbdd : BddAbove D := ⟨1, fun x hx => by by_contra h; exact hx (costly_big (not_le.1 h))⟩
  set d := sSup D with hd
  have d0 : 0 < d := lt_of_lt_of_le δp (le_csSup hbdd hδ)
  have d1 : d ≤ 1 := csSup_le ⟨δ, hδ⟩ fun x hx => by by_contra h; exact hx (costly_big (not_le.1 h))
  have hcost : Costly z (33 / 32 * d) := by
    by_contra h; have := le_csSup hbdd (show 33 / 32 * d ∈ D from h); rw [← hd] at this; linarith
  obtain ⟨δ', hδ', hlt⟩ := exists_lt_of_lt_csSup ⟨δ, hδ⟩ (show 32 / 33 * d < sSup D by rw [← hd]; linarith)
  set B := 17 / 16 / d with hB
  set β := 33 / 32 / d with hβ
  have B1 : 1 ≤ B := by rw [hB, le_div_iff₀ d0]; linarith
  have β0 : 0 < β := by positivity
  have hBβ : β = 33 / 34 * B := by rw [hB, hβ]; ring
  have hβδ : 1 < β * δ' := by rw [hβ, div_mul_eq_mul_div, lt_div_iff₀ d0]; linarith
  obtain ⟨c, c0, hU⟩ := thin_statement z B (33 / 32 * d) hz B1 hcost (by rw [hB, mul_assoc, mul_div_cancel₀ _ d0.ne']; norm_num)
  have hP := fun ε (h : 0 < ε) => Ph_ge hz hδ' β0 hβδ h
  have hq := irr_statement z hz
  unfold wt at hU hq ⊢
  simp only [mul_one] at hq ⊢
  set q := ∑' P : Ir, ENNReal.ofReal (z ^ P.1.card) with hqd
  let Vv : Finset Cell → ENNReal := Set.indicator {P | Irr P ∧ (P.card : ℝ) ≤ B * width P} fun P => ENNReal.ofReal (z ^ P.card * Real.exp (c * width P))
  have hV : ∑' P : Ir, Vv P.1 < ⊤ := by
    refine lt_of_le_of_lt (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective Vv) ?_
    rw [← _root_.tsum_subtype]; exact hU
  set U := ∑' P : Ir, Vv P.1 with hUd
  let W : ℕ → Ir → ENNReal := fun N P => if ¬ (P.1.card : ℝ) ≤ B * width P.1 ∧ P.1.card ≤ N then ENNReal.ofReal (z ^ P.1.card * P.1.card) else 0
  have hz0 : ∀ n, 0 ≤ z ^ n := fun n => pow_nonneg hz.1.le n
  -- `w ≤ (1/a) e^{a w}`
  have hw : ∀ a : ℝ, 0 < a → ∀ w : ℝ, w ≤ 1 / a * Real.exp (a * w) := fun a ha w => by
    have := Real.add_one_le_exp (a * w)
    rw [one_div, inv_mul_eq_div, le_div_iff₀ ha]; linarith
  -- the main pointwise inequality
  have key : ∀ (ε : ℝ) (N : ℕ), 0 < ε → ε * β ≤ c / 2 → ε / 34 * N ≤ 1 → 1 + ENNReal.ofReal (ε / 68) * ∑' P, W N P ≤ q + ENNReal.ofReal (ε * (2 * β / c)) * U := by
    intro ε N hε h1 h2
    refine (add_le_add_left (hP ε hε) _).trans ?_
    unfold Ph
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add, ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun P => ?_
    have hc0 : (0 : ℝ) ≤ P.1.card := Nat.cast_nonneg _
    have hw0 : (0 : ℝ) ≤ width P.1 := Nat.cast_nonneg _
    by_cases ht : (P.1.card : ℝ) ≤ B * width P.1
    · have e1 : W N P = 0 := ite_eq_right fun h => h.1 ht
      have e2 : Vv P.1 = ENNReal.ofReal (z ^ P.1.card * Real.exp (c * width P.1)) := Set.indicator_of_mem (show P.1 ∈ {P | Irr P ∧ (P.card : ℝ) ≤ B * width P} from ⟨P.2, ht⟩) _
      rw [e1, e2, mul_zero, add_zero, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (hz0 _) (by have := hz0 P.1.card; positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h3 : Real.exp (ε * (β * width P.1 - P.1.card)) ≤ 1 + ε * (2 * β / c) * Real.exp (c * width P.1) := by
        calc Real.exp (ε * (β * width P.1 - P.1.card)) ≤ Real.exp (ε * β * width P.1) := by
              rw [Real.exp_le_exp]; nlinarith
          _ ≤ 1 + ε * β * width P.1 * Real.exp (ε * β * width P.1) := exp_big
          _ ≤ 1 + ε * β * (1 / (c / 2) * Real.exp (c / 2 * width P.1)) * Real.exp (c / 2 * width P.1) := by
              gcongr
              exact hw (c / 2) (by linarith) _
          _ = 1 + ε * (2 * β / c) * (Real.exp (c / 2 * width P.1) * Real.exp (c / 2 * width P.1)) := by field_simp
          _ = _ := by rw [← Real.exp_add]; congr 3; ring
      nlinarith [mul_le_mul_of_nonneg_left h3 (hz0 P.1.card)]
    · refine le_trans ?_ le_self_add
      have ht' := not_le.1 ht
      have h3 : ε * (β * width P.1 - P.1.card) ≤ -(ε / 34 * P.1.card) := by
        rw [hBβ]; nlinarith
      by_cases hN : P.1.card ≤ N
      · have e1 : W N P = ENNReal.ofReal (z ^ P.1.card * P.1.card) := ite_eq_left ⟨ht, hN⟩
        rw [e1, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (mul_nonneg (hz0 _) (Real.exp_pos _).le) (by have := hz0 P.1.card; positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h4 : ε / 34 * P.1.card ≤ 1 := le_trans (by gcongr) h2
        have h5 := (Real.exp_le_exp.2 h3).trans (exp_small (by positivity) h4)
        nlinarith [mul_le_mul_of_nonneg_left h5 (hz0 P.1.card)]
      · have e1 : W N P = 0 := ite_eq_right fun h => hN h.2
        rw [e1, mul_zero, add_zero]
        refine ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (hz0 _) ?_)
        rw [Real.exp_le_one_iff]; refine h3.trans ?_
        rw [neg_nonpos]; positivity
  set A := ENNReal.ofReal (2 * β / c) * U with hA
  have hAt : A < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hV
  have key' : ∀ (ε : ℝ) (N : ℕ), 0 < ε → ε * β ≤ c / 2 → ε / 34 * N ≤ 1 → 1 + ENNReal.ofReal (ε / 68) * ∑' P, W N P ≤ q + ENNReal.ofReal ε * A := by
    intro ε N h1 h2 h3
    have := key ε N h1 h2 h3
    rwa [ENNReal.ofReal_mul h1.le, mul_assoc] at this
  constructor
  · refine le_antisymm hq ?_
    refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
    obtain ⟨ε, ε0, ε1, ε2⟩ : ∃ ε : ℝ, 0 < ε ∧ ε * β ≤ c / 2 ∧ ε * A.toReal ≤ η := by
      have hA0 := ENNReal.toReal_nonneg (a := A)
      have hη' : (0 : ℝ) < η := by exact_mod_cast hη
      refine ⟨min (c / 2 / β) (η / (A.toReal + 1)), lt_min (by positivity) (by positivity), ?_, ?_⟩
      · rw [← le_div_iff₀ β0]; exact min_le_left _ _
      · calc _ ≤ η / (A.toReal + 1) * A.toReal := by gcongr; exact min_le_right _ _
          _ ≤ η / (A.toReal + 1) * (A.toReal + 1) := by gcongr; linarith
          _ = η := by field_simp
    have h1 := key' ε 0 ε0 ε1 (by simp)
    refine (le_self_add.trans h1).trans (add_le_add_right ?_ _)
    rw [← ENNReal.ofReal_toReal hAt.ne, ← ENNReal.ofReal_mul ε0.le]
    exact (ENNReal.ofReal_le_ofReal ε2).trans (by simp)
  · -- the mean
    have hWN : ∀ N, ∑' P, W N P ≤ 68 * A := by
      intro N
      obtain ⟨ε, ε0, ε1, ε2⟩ : ∃ ε : ℝ, 0 < ε ∧ ε * β ≤ c / 2 ∧ ε / 34 * N ≤ 1 := by
        refine ⟨min (c / 2 / β) (34 / (N + 1)), lt_min (by positivity) (by positivity), ?_, ?_⟩
        · rw [← le_div_iff₀ β0]; exact min_le_left _ _
        · calc _ ≤ 34 / ((N : ℝ) + 1) / 34 * N := by gcongr; exact min_le_right _ _
            _ ≤ 34 / ((N : ℝ) + 1) / 34 * (N + 1) := by gcongr; linarith
            _ = 1 := by field_simp
      have h1 := (key' ε N ε0 ε1 ε2).trans (add_le_add_left hq _)
      have h2 := (ENNReal.add_le_add_iff_left ENNReal.one_ne_top).1 h1
      have h3 : ENNReal.ofReal ε * A = ENNReal.ofReal (ε / 68) * (68 * A) := by
        have : ENNReal.ofReal ε = ENNReal.ofReal (ε / 68) * 68 := by
          rw [show (68 : ENNReal) = ENNReal.ofReal 68 by simp, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
        rw [this, mul_assoc]
      rw [h3] at h2
      exact (ENNReal.mul_le_mul_iff_right (by simpa using ε0) ENNReal.ofReal_ne_top).1 h2
    let W' : Ir → ENNReal := fun P => if ¬ (P.1.card : ℝ) ≤ B * width P.1 then ENNReal.ofReal (z ^ P.1.card * P.1.card) else 0
    have hW' : ∑' P, W' P ≤ 68 * A := by
      rw [ENNReal.tsum_eq_iSup_sum]
      refine iSup_le fun s => ?_
      refine le_trans ?_ (hWN (s.sup fun P => P.1.card))
      refine le_trans (Finset.sum_le_sum fun P hP => ?_) (ENNReal.sum_le_tsum s)
      have : P.1.card ≤ s.sup fun P => P.1.card := le_sup (f := fun P : Ir => P.1.card) hP
      simp only [W, W', this, and_true]; exact le_rfl
    refine lt_of_le_of_lt (b := ∑' P : Ir, (W' P + ENNReal.ofReal (B * (1 / c)) * Vv P.1)) (ENNReal.tsum_le_tsum fun P => ?_) ?_
    · by_cases ht : (P.1.card : ℝ) ≤ B * width P.1
      · refine le_trans ?_ le_add_self
        have e2 : Vv P.1 = ENNReal.ofReal (z ^ P.1.card * Real.exp (c * width P.1)) := Set.indicator_of_mem (show P.1 ∈ {P | Irr P ∧ (P.card : ℝ) ≤ B * width P} from ⟨P.2, ht⟩) _
        rw [e2, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : (P.1.card : ℝ) ≤ B * (1 / c * Real.exp (c * width P.1)) := ht.trans (by gcongr; exact hw c c0 _)
        nlinarith [mul_le_mul_of_nonneg_left h1 (hz0 P.1.card)]
      · refine le_trans (le_of_eq ?_) le_self_add
        exact (ite_eq_left ht).symm
    · rw [ENNReal.tsum_add, ENNReal.tsum_mul_left]
      exact ENNReal.add_lt_top.2 ⟨lt_of_le_of_lt hW' (ENNReal.mul_lt_top (by norm_num) hAt), ENNReal.mul_lt_top ENNReal.ofReal_lt_top hV⟩

end Fences.GS

import Fences.LsE1

/-! [Lemma 21.6] -/

namespace Fences.LS
open Finset GS Filter Topology

/-- many holes are not fixed -/
theorem nonfixed {P : Finset Cell} {s x y : Bool} (h : (s, x, y) ≠ (false, false, false)) (t : Cell) :
    HH P ≤ ((SpF true P).filter fun p => sym s x y p + t ≠ p).card + max (width P) (height P) := by
  classical
  have h1 : (SpF true P).card = ((SpF true P).filter fun p => sym s x y p + t ≠ p).card + ((SpF true P).filter fun p => ¬ sym s x y p + t ≠ p).card := (card_filter_add_card_filter_not _).symm
  rw [HH_eq, h1]
  refine Nat.add_le_add_left ?_ _
  have hm : ∀ p ∈ (SpF true P).filter (fun p => ¬ sym s x y p + t ≠ p), sym s x y p + t = p ∧ IsHole P p := fun p hp => by
    rw [mem_filter, mem_SpF, sp_true] at hp; exact ⟨not_not.1 hp.2, hp.1⟩
  rcases fix_line h t with h2 | h2
  · refine le_trans ?_ (le_max_left _ _)
    refine card_le_card_of_injOn Prod.fst (fun p hp => ?_) fun p hp q hq e => h2 p q (hm p hp).1 (hm q hq).1 e
    exact mem_image.2 ⟨p + (0, 1), hole_nb (hm p hp).2 _ (by simp [rg]), by simp⟩
  · refine le_trans ?_ (le_max_right _ _)
    refine card_le_card_of_injOn Prod.snd (fun p hp => ?_) fun p hp q hq e => h2 p q (hm p hp).1 (hm q hq).1 e
    exact mem_image.2 ⟨p + (1, 0), hole_nb (hm p hp).2 _ (by simp [rg]), by simp⟩

theorem few_smt {c : ℝ} (hc : 0 < c) : ∃ η : ℝ, 0 < η ∧ ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ B : Finset (Finset Cell),
    (∀ P ∈ B, P ∈ Fixed n ∧ Smt P ∧ c * n ≤ HH P ∧ (width P : ℝ) ≤ c / 2 * n ∧ (height P : ℝ) ≤ c / 2 * n) → (B.card : ℝ) * zc ^ n ≤ C * Real.exp (-(η * n)) := by
  have hz := zc_pos; have hz1 := zc_lt
  have hR : 1 ≤ Real.exp 1 / zc := by rw [le_div_iff₀ hz]; linarith [Real.add_one_le_exp (1 : ℝ)]
  obtain ⟨η, hη, n₀, h⟩ := choose_big (show 0 < c / 6 by positivity) hR
  refine ⟨η / 2, by positivity, 200 * (2 / (η / 2) ^ 2), by positivity, n₀ + 1, fun n hn B hB => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  set m := (⌈c / 2 * n⌉₊ + 2) / 3 with hm
  have hm1 : c / 6 * n ≤ m := by
    have h1 : c / 2 * n ≤ ⌈c / 2 * n⌉₊ := Nat.le_ceil _
    have h2 : (⌈c / 2 * n⌉₊ : ℝ) ≤ 3 * m := by exact_mod_cast (by omega : ⌈c / 2 * n⌉₊ ≤ 3 * m)
    linarith
  obtain ⟨h1, -⟩ := h n (by omega) m hm1
  set i := ⌈η * n⌉₊ with hi
  have h2 := sym_count n i m B fun P hP => by
    obtain ⟨p1, p2, p3, p4, p5⟩ := hB P hP
    refine ⟨p1, p2, fun s x y t hne _ => ?_⟩
    have h3 := nonfixed (P := P) hne t
    have h4 : ((max (width P) (height P) : ℕ) : ℝ) ≤ c / 2 * n := by push_cast; exact max_le p4 p5
    have h5 : (HH P : ℝ) ≤ (((SpF true P).filter fun p => sym s x y p + t ≠ p).card : ℝ) + ((max (width P) (height P) : ℕ) : ℝ) := by exact_mod_cast h3
    have h6 : ⌈c / 2 * n⌉₊ ≤ ((SpF true P).filter fun p => sym s x y p + t ≠ p).card := Nat.ceil_le.2 (by linarith)
    omega
  have h2' : (B.card : ℝ) * m.choose i ≤ a (n + i) * (8 * (4 * n + 1) ^ 2) := by exact_mod_cast h2
  have h3 := bb_le (n + i)
  unfold bb at h3
  have h4 : (B.card : ℝ) * zc ^ n * Real.exp i ≤ 200 * n ^ 2 := by
    have e1 : Real.exp i = (Real.exp 1 / zc) ^ i * zc ^ i := by rw [← mul_pow, div_mul_cancel₀ _ hz.ne', ← Real.exp_nat_mul, mul_one]
    calc _ = (B.card : ℝ) * (Real.exp 1 / zc) ^ i * zc ^ (n + i) := by rw [e1, pow_add]; ring
      _ ≤ (B.card : ℝ) * m.choose i * zc ^ (n + i) := by gcongr
      _ ≤ a (n + i) * (8 * (4 * n + 1) ^ 2) * zc ^ (n + i) := by gcongr
      _ = (a (n + i) * zc ^ (n + i)) * (8 * (4 * n + 1) ^ 2) := by ring
      _ ≤ 1 * (8 * (4 * n + 1) ^ 2) := by gcongr
      _ ≤ _ := by nlinarith
  have h5 : (B.card : ℝ) * zc ^ n * Real.exp (η * n) ≤ 200 * n ^ 2 := le_trans (by gcongr; exact Nat.le_ceil _) h4
  have h6 := sq_exp (show 0 < η / 2 by positivity) n
  have h7 : Real.exp (-(η / 2 * n)) * Real.exp (η * n) = Real.exp (η / 2 * n) := by rw [← Real.exp_add]; congr 1; ring
  have h8 : Real.exp (-(η / 2 * n)) * Real.exp (η / 2 * n) = 1 := by rw [← Real.exp_add]; simp
  refine le_of_mul_le_mul_right (a := Real.exp (η * n)) ?_ (Real.exp_pos _)
  rw [mul_assoc (200 * (2 / (η / 2) ^ 2)), h7]
  refine h5.trans ?_
  calc 200 * (n : ℝ) ^ 2 = 200 * (n ^ 2 * Real.exp (-(η / 2 * n))) * Real.exp (η / 2 * n) := by rw [mul_assoc, mul_assoc, h8, mul_one]
    _ ≤ _ := by gcongr

theorem symm_statement : SymmStatement := by
  classical
  obtain ⟨c, hc, -, δ, hδ, C, hC, h⟩ := pat
  obtain ⟨η, hη, C', hC', n₁, h1⟩ := few_smt hc
  obtain ⟨c', hc', n₂, h2⟩ := subballistic (c / 2) (by positivity)
  set ε := min δ (min η c') / 2 with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨n₃, h3⟩ := bb_exp hε0
  have b1 : 2 * ε ≤ δ := by have : min δ (min η c') ≤ δ := min_le_left _ _
                            linarith
  have b2 : 2 * ε ≤ η := by have : min δ (min η c') ≤ η := (min_le_right _ _).trans (min_le_left _ _)
                            linarith
  have b3 : 2 * ε ≤ c' := by have : min δ (min η c') ≤ c' := (min_le_right _ _).trans (min_le_right _ _)
                             linarith
  set N := n₁ + n₂ + n₃ + 1 with hN
  refine ⟨ε, hε0, max (C + C' + 1) (Real.exp (ε * N)), fun n => ?_⟩
  have hz := zc_pos
  rcases lt_or_ge n N with hn | hn
  · refine (Pr_le_one _ _).trans ?_
    have h4 : (1 : ℝ) ≤ Real.exp (ε * N) * Real.exp (-ε * n) := by
      rw [← Real.exp_add]; refine Real.one_le_exp ?_
      have : (n : ℝ) ≤ N := by exact_mod_cast hn.le
      nlinarith
    exact h4.trans (by gcongr; exact le_max_right _ _)
  have hn1 : 1 ≤ n := by omega
  have hbn := bb_pos hn1
  have hbe := h3 n (by omega)
  set X : Finset Cell → Prop := fun P => ∃ s x y, (s, x, y) ≠ (false, false, false) ∧ ∃ t : Cell, P = P.image fun p => sym s x y p + t
  set B0 := (FA n).filter Smt
  set B1 := B0.filter fun P => (HH P : ℝ) < c * n
  set B2 := B0.filter fun P => c / 2 * (n : ℝ) ≤ width P ∨ c / 2 * (n : ℝ) ≤ height P
  set B3 := B0.filter fun P => c * n ≤ HH P ∧ (width P : ℝ) ≤ c / 2 * n ∧ (height P : ℝ) ≤ c / 2 * n
  have hB : {P ∈ Fixed n | X P}.ncard ≤ B1.card + B2.card + B3.card := by
    have : {P ∈ Fixed n | X P} = ↑B0 := by ext P; rw [mem_coe, mem_filter, mem_FA]; rfl
    rw [this, Set.ncard_coe_finset]
    refine (card_le_card (t := B1 ∪ B2 ∪ B3) fun P hP => ?_).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    simp only [B1, B2, B3, mem_union, mem_filter, hP, true_and]
    by_cases g1 : (HH P : ℝ) < c * n
    · exact Or.inl (Or.inl g1)
    by_cases g2 : c / 2 * (n : ℝ) ≤ width P ∨ c / 2 * (n : ℝ) ≤ height P
    · exact Or.inl (Or.inr g2)
    · push Not at g1 g2; exact Or.inr ⟨g1, g2.1.le, g2.2.le⟩
  have hE : ∀ d, 2 * ε ≤ d → Real.exp (-(d * n)) ≤ Real.exp (-(2 * ε * n)) := fun d hd => by gcongr
  have c1 : (B1.card : ℝ) * zc ^ n ≤ C * Real.exp (-(2 * ε * n)) := (h n B1 fun P hP => by
    rw [mem_filter, mem_filter, mem_FA] at hP; exact ⟨hP.1.1, Or.inl hP.2⟩).trans (by gcongr)
  have c3 : (B3.card : ℝ) * zc ^ n ≤ C' * Real.exp (-(2 * ε * n)) := (h1 n (by omega) B3 fun P hP => by
    rw [mem_filter, mem_filter, mem_FA] at hP; exact ⟨hP.1.1, hP.1.2, hP.2⟩).trans (by gcongr)
  have c2 : (B2.card : ℝ) * zc ^ n ≤ 1 * Real.exp (-(2 * ε * n)) := by
    have g1 : B2.card ≤ {P ∈ Fixed n | c / 2 * (n : ℝ) ≤ width P ∨ c / 2 * (n : ℝ) ≤ height P}.ncard := by
      rw [← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard (fun P hP => ?_) ((fixed_finite n).subset (Set.sep_subset _ _))
      rw [mem_coe, mem_filter, mem_filter, mem_FA] at hP; exact ⟨hP.1.1, hP.2⟩
    have g2 := h2 n (by omega)
    have g3 := bb_le n
    unfold bb at g3
    calc _ ≤ (Real.exp (-c' * n) * a n) * zc ^ n := by gcongr; exact (Nat.cast_le.2 g1).trans g2
      _ = (a n * zc ^ n) * Real.exp (-(c' * n)) := by rw [neg_mul]; ring
      _ ≤ 1 * Real.exp (-(2 * ε * n)) := by gcongr
  have key : bb n * Pr n X ≤ (C + C' + 1) * Real.exp (-(2 * ε * n)) := by
    rw [bb_Pr]
    calc _ ≤ ((B1.card + B2.card + B3.card : ℕ) : ℝ) * zc ^ n := by gcongr
      _ = B1.card * zc ^ n + B2.card * zc ^ n + B3.card * zc ^ n := by push_cast; ring
      _ ≤ _ := by linarith
  have h5 : Real.exp (-ε * n) * Pr n X ≤ (C + C' + 1) * Real.exp (-(2 * ε * n)) := (mul_le_mul_of_nonneg_right hbe (Pr_nonneg _ _)).trans key
  have h6 : Real.exp (-(2 * ε * n)) = Real.exp (-ε * n) * Real.exp (-ε * n) := by rw [← Real.exp_add]; congr 1; ring
  rw [h6, mul_left_comm] at h5
  exact (le_of_mul_le_mul_left h5 (Real.exp_pos _)).trans (by gcongr; exact le_max_left _ _)

end Fences.LS
#print axioms Fences.LS.symm_statement

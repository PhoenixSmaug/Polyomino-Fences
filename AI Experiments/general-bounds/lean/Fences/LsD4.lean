import Fences.LsD3

/-! [Lemma 21.3] -/

namespace Fences.LS
open Finset GS

theorem bb_Pr (n : ℕ) (X : Finset Cell → Prop) : bb n * Pr n X = ({P ∈ Fixed n | X P}.ncard : ℝ) * zc ^ n := by
  unfold bb Pr
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : {P ∈ Fixed 0 | X P}.ncard = 0 := by
      have h := a_zero
      have h1 := Set.ncard_le_ncard (Set.sep_subset (Fixed 0) X) (fixed_finite 0)
      unfold a at h; omega
    rw [this, a_zero]; simp
  · have : (a n : ℝ) ≠ 0 := by exact_mod_cast (a_pos hn).ne'
    field_simp

theorem Pr_nonneg (n : ℕ) (X : Finset Cell → Prop) : 0 ≤ Pr n X := by unfold Pr; positivity
theorem Pr_le_one (n : ℕ) (X : Finset Cell → Prop) : Pr n X ≤ 1 := by
  unfold Pr
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
  exact_mod_cast Set.ncard_le_ncard (Set.sep_subset (Fixed n) X) (fixed_finite n)

theorem hole_tr (P : Finset Cell) (t x : Cell) : IsHole (GS.tr t P) (x + t) ↔ IsHole P x := by
  unfold IsHole
  rw [GS.mem_tr, add_sub_cancel_right]
  refine and_congr Iff.rfl ⟨fun h y hy => ?_, fun h y hy => GS.mem_tr.2 (h _ ?_)⟩
  · have := h (y + t) ((adj8_tr t x y).2 hy); rwa [GS.mem_tr, add_sub_cancel_right] at this
  · rw [← adj8_tr t, sub_add_cancel]; exact hy
theorem full_tr (P : Finset Cell) (t x : Cell) : IsFull (GS.tr t P) (x + t) ↔ IsFull P x := by
  unfold IsFull
  rw [GS.mem_tr, add_sub_cancel_right]
  refine and_congr Iff.rfl ⟨fun h y hy => ?_, fun h y hy => GS.mem_tr.2 (h _ ?_)⟩
  · have := h (y + t) ((adj8_tr t x y).2 hy); rwa [GS.mem_tr, add_sub_cancel_right] at this
  · rw [← adj8_tr t, sub_add_cancel]; exact hy
theorem ncard_tr (t : Cell) (A B : Set Cell) (h : ∀ x, x + t ∈ A ↔ x ∈ B) : A.ncard = B.ncard := by
  symm
  refine Set.ncard_congr (fun x _ => x + t) (fun x hx => (h x).2 hx) (fun x y _ _ h => add_right_cancel h) fun y hy => ⟨y - t, (h _).1 (by rwa [sub_add_cancel]), by simp⟩
theorem HH_tr (t : Cell) (P : Finset Cell) : HH (GS.tr t P) = HH P := ncard_tr t _ _ (hole_tr P t)
theorem FF_tr (t : Cell) (P : Finset Cell) : FF (GS.tr t P) = FF P := ncard_tr t _ _ (full_tr P t)
theorem HH_le (P : Finset Cell) : HH P ≤ P.card := by rw [HH_eq]; exact SpF_le _ _
theorem FF_le (P : Finset Cell) : FF P ≤ P.card := by rw [FF_eq]; exact SpF_le _ _

/-- few special cells: exponentially rare -/
theorem few_sp (r : Bool) : ∃ c₀ > 0, ∀ c, 0 < c → c ≤ c₀ → ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (B : Finset (Finset Cell)), (∀ P ∈ B, P ∈ AS n ∧ ((SpF r P).card : ℝ) < c * n) →
    (B.card : ℝ) * zc ^ n ≤ C * Real.exp (-c * n) := by
  have hz := zc_pos; have hz1 := zc_lt
  set R : ℝ := 2 ^ 34 / zc ^ 8 with hR
  have hz8 : zc ^ 8 ≤ 1 := pow_le_one₀ hz.le hz1.le
  have hR1 : 1 ≤ R := by rw [hR, le_div_iff₀ (by positivity)]; linarith [show (1 : ℝ) ≤ 2 ^ 34 by norm_num]
  refine ⟨1 / (1000 * R), by positivity, fun c hc hc0 => ⟨max (Real.exp 1) (200 / c ^ 2), by positivity, fun n B hB => ?_⟩⟩
  have hc1 : c * R ≤ 1 / 1000 := by
    calc c * R ≤ 1 / (1000 * R) * R := by gcongr
      _ = _ := by field_simp
  have hc2 : c ≤ 1 / 1000 := by nlinarith
  have hBn : (B.card : ℝ) * zc ^ n ≤ 1 := by
    have h1 : B.card ≤ a n := by rw [← AS_card]; exact card_le_card fun P hP => (hB P hP).1
    have h2 := bb_le n
    unfold bb at h2
    refine le_trans ?_ h2
    gcongr
  rcases lt_or_ge (c * n) 1 with hs | hs
  · refine hBn.trans ?_
    calc (1 : ℝ) ≤ Real.exp 1 * Real.exp (-c * n) := by rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
      _ ≤ _ := by gcongr; exact le_max_left _ _
  have hn0 : (0 : ℝ) < n := by by_contra h; nlinarith
  have hn1 : 1 ≤ n := by exact_mod_cast hn0
  set k := ⌈c * n⌉₊ with hk
  have k1 : c * n ≤ k := Nat.le_ceil _
  have k2 : (k : ℝ) ≤ 2 * (c * n) := by have := Nat.ceil_lt_add_one (show 0 ≤ c * n by positivity); linarith
  have k0 : (1 : ℝ) ≤ k := hs.trans k1
  have k3 : (k : ℝ) ≤ n / 500 := by nlinarith
  set m := (n - 1) / 25 with hm
  have hcount := md_count r n k m (by omega) B fun P hP => ⟨(hB P hP).1, by exact_mod_cast ((hB P hP).2.le.trans k1)⟩
  have hm2 : (n : ℝ) / 25 ≤ m + 1 := by
    rw [div_le_iff₀ (by norm_num)]; exact_mod_cast (by omega : n ≤ (m + 1) * 25)
  have hkm : k ≤ m + 1 := by
    have : (k : ℝ) ≤ m + 1 := by linarith
    exact_mod_cast this
  -- the binomial coefficient
  have hch : (R * Real.exp 2) ^ k ≤ m.choose k := by
    have h1 := Nat.pow_le_choose (α := ℝ) k m
    refine le_trans ?_ h1
    rw [Nat.cast_sub hkm]
    have h2 : (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast Nat.factorial_le_pow k
    rw [le_div_iff₀ (by exact_mod_cast k.factorial_pos)]
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans ?_
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have h3 : Real.exp 2 ≤ 9 := by
      have h4 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h4]; have := Real.exp_one_lt_d9; nlinarith [Real.exp_pos 1]
    push_cast
    calc R * Real.exp 2 * k ≤ R * 9 * (2 * (c * n)) := by gcongr
      _ = 18 * (c * R) * n := by ring
      _ ≤ 18 * (1 / 1000) * n := by gcongr
      _ ≤ _ := by linarith
  -- the sum
  have hsum : ((∑ j ∈ range (n + 8 * k + 1), j * a j : ℕ) : ℝ) * zc ^ n ≤ (n + 8 * k + 1) ^ 2 * (1 / zc ^ 8) ^ k := by
    push_cast
    rw [sum_mul]
    have : ∀ j ∈ range (n + 8 * k + 1), (j : ℝ) * a j * zc ^ n ≤ (n + 8 * k + 1) * (1 / zc ^ 8) ^ k := fun j hj => by
      have hj' : j ≤ n + 8 * k := by rw [mem_range] at hj; omega
      have h1 := bb_le j
      unfold bb at h1
      have h2 : zc ^ n * zc ^ (8 * k) ≤ zc ^ j := by rw [← pow_add]; exact pow_le_pow_of_le_one hz.le hz1.le hj'
      have h3 : (a j : ℝ) * zc ^ n ≤ (1 / zc ^ 8) ^ k := by
        rw [div_pow, one_pow, ← pow_mul, le_div_iff₀ (by positivity)]
        refine le_trans ?_ h1
        rw [mul_assoc]; gcongr
      have h4 : (j : ℝ) ≤ n + 8 * k + 1 := by
        have : (j : ℝ) ≤ n + 8 * k := by exact_mod_cast hj'
        linarith
      rw [mul_assoc]; gcongr
    refine (sum_le_card_nsmul _ _ _ this).trans (le_of_eq ?_)
    rw [card_range, nsmul_eq_mul]; push_cast; ring
  have hcount' : (B.card : ℝ) * m.choose k ≤ ((∑ j ∈ range (n + 8 * k + 1), j * a j : ℕ) : ℝ) * 2 ^ (34 * k) := by exact_mod_cast hcount
  have h5 : (B.card : ℝ) * zc ^ n * (R * Real.exp 2) ^ k ≤ (n + 8 * k + 1) ^ 2 * R ^ k := by
    calc _ ≤ (B.card : ℝ) * zc ^ n * m.choose k := by gcongr
      _ = (B.card : ℝ) * m.choose k * zc ^ n := by ring
      _ ≤ ((∑ j ∈ range (n + 8 * k + 1), j * a j : ℕ) : ℝ) * 2 ^ (34 * k) * zc ^ n := by gcongr
      _ = (((∑ j ∈ range (n + 8 * k + 1), j * a j : ℕ) : ℝ) * zc ^ n) * 2 ^ (34 * k) := by ring
      _ ≤ ((n + 8 * k + 1) ^ 2 * (1 / zc ^ 8) ^ k) * 2 ^ (34 * k) := by gcongr
      _ = _ := by rw [hR, pow_mul, mul_assoc, ← mul_pow]; congr 2; ring
  have h6 : (B.card : ℝ) * zc ^ n * Real.exp (2 * k) ≤ (n + 8 * k + 1) ^ 2 := by
    have hRk : 0 < R ^ k := by positivity
    rw [mul_pow, ← Real.exp_nat_mul] at h5
    refine le_of_mul_le_mul_right (a := R ^ k) ?_ hRk
    calc _ = (B.card : ℝ) * zc ^ n * (R ^ k * Real.exp (k * 2)) := by rw [mul_comm (k : ℝ) 2]; ring
      _ ≤ _ := h5
  have h7 : ((n : ℝ) + 8 * k + 1) ^ 2 ≤ 100 * n ^ 2 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    calc _ ≤ (10 * (n : ℝ)) ^ 2 := by gcongr; linarith
      _ = _ := by ring
  have h8 : (c * n) ^ 2 ≤ 2 * Real.exp (c * n) := by
    have := Real.pow_div_factorial_le_exp (c * n) (by positivity) 2
    norm_num [Nat.factorial] at this; linarith
  have h9 : (B.card : ℝ) * zc ^ n * Real.exp (2 * (c * n)) ≤ 200 / c ^ 2 * Real.exp (c * n) := by
    calc _ ≤ (B.card : ℝ) * zc ^ n * Real.exp (2 * k) := by gcongr
      _ ≤ 100 * n ^ 2 := h6.trans h7
      _ = 100 / c ^ 2 * (c * n) ^ 2 := by field_simp
      _ ≤ 100 / c ^ 2 * (2 * Real.exp (c * n)) := by gcongr
      _ = _ := by ring
  have h10 : (B.card : ℝ) * zc ^ n ≤ 200 / c ^ 2 * Real.exp (-c * n) := by
    refine le_of_mul_le_mul_right (a := Real.exp (2 * (c * n))) ?_ (Real.exp_pos _)
    rw [mul_assoc (200 / c ^ 2), ← Real.exp_add, show -c * n + 2 * (c * n) = c * n by ring]; exact h9
  exact h10.trans (by gcongr; exact le_max_right _ _)

theorem pattern_statement : PatternStatement := by
  classical
  obtain ⟨c1, hc1, h1⟩ := few_sp true
  obtain ⟨c2, hc2, h2⟩ := few_sp false
  set c := min c1 c2 with hc
  have hc0 : 0 < c := lt_min hc1 hc2
  obtain ⟨C1, hC1, g1⟩ := h1 c hc0 (min_le_left _ _)
  obtain ⟨C2, hC2, g2⟩ := h2 c hc0 (min_le_right _ _)
  refine ⟨c, hc0, c, hc0, C1 + C2, fun n => ?_⟩
  rw [bb_Pr, fixed_count n _ fun P t _ => by rw [HH_tr, FF_tr]]
  set B1 := (AS n).filter fun P => ((SpF true P).card : ℝ) < c * n
  set B2 := (AS n).filter fun P => ((SpF false P).card : ℝ) < c * n
  have h3 : {P | IsAn P ∧ P.card = n ∧ ((HH P : ℝ) < c * n ∨ (FF P : ℝ) < c * n)}.ncard ≤ B1.card + B2.card := by
    refine le_trans ?_ (card_union_le B1 B2)
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard (fun P hP => ?_) (finite_toSet _)
    obtain ⟨p1, p2, p3⟩ := hP
    rw [HH_eq, FF_eq] at p3
    rw [mem_coe, mem_union, mem_filter, mem_filter, mem_AS]
    tauto
  have e1 := g1 n B1 fun P hP => mem_filter.1 hP
  have e2 := g2 n B2 fun P hP => mem_filter.1 hP
  have hz := zc_pos
  calc _ ≤ ((B1.card + B2.card : ℕ) : ℝ) * zc ^ n := by gcongr
    _ = B1.card * zc ^ n + B2.card * zc ^ n := by push_cast; ring
    _ ≤ _ := by rw [add_mul]; exact add_le_add e1 e2

end Fences.LS
#print axioms Fences.LS.pattern_statement

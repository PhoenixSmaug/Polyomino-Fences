import Fences.Gl7a

/-!
# Lemma 11.4, far pieces: a chain of the ring with at least `10 n²` vectors on both sides has a large sum
-/

namespace Fences.Win
open Finset

/-- the ring of vectors, unrolled: indices in `ℕ`, tags grow by 16 with every turn -/
structure Unr (n N : ℕ) (α : ℤ) (V : ℕ → Vec) (τ : ℕ → ℕ) : Prop where
  perV : ∀ l, V (l + N) = V l
  perT : ∀ l, τ (l + N) = τ l + 16
  mono : ∀ l l', l ≤ l' → τ l ≤ τ l'
  dr : ∀ l, Dr α (τ l) (V l)
  wide : ∀ l l', l ≤ l' → τ l = τ l' → τ l % 4 = 2 → 0 ≤ det (V l) (V l')
  blk : ∀ p r c, c % 2 = 1 → τ p < c → c < τ r → 10 * n ^ 2 < ((Ico p r).filter fun l => τ l = c).card
  zero : ∀ p, ∑ l ∈ Ico p (p + N), V l = 0
  sec : ∀ p, ∑ l ∈ Ico p (p + N), sec (cls (V l)) ≤ 1
  size : ∀ l, |(V l).1| + |(V l).2| ≤ 2 * n

section
variable {n N : ℕ} {α : ℤ} {V : ℕ → Vec} {τ : ℕ → ℕ}

def Small (n : ℕ) (Z : Vec) : Prop := |Z.1| ≤ 4 * n ∧ |Z.2| ≤ 4 * n

theorem Small.det {Z : Vec} (h : Small n Z) {w : Vec} (hw : |w.1| + |w.2| ≤ 2 * n) : |det w Z| ≤ 8 * (n : ℤ) ^ 2 ∧ |dot w Z| ≤ 8 * (n : ℤ) ^ 2 := by
  obtain ⟨h1, h2⟩ := h
  have a1 := abs_nonneg w.1; have a2 := abs_nonneg w.2
  have b : ∀ x y, |x| ≤ 4 * (n : ℤ) → |y| ≤ 4 * (n : ℤ) → |w.1| * |x| + |w.2| * |y| ≤ 8 * (n : ℤ) ^ 2 := by
    intro x y hx hy
    have := mul_le_mul_of_nonneg_left hx a1; have := mul_le_mul_of_nonneg_left hy a2
    have := mul_le_mul_of_nonneg_right hw (show 0 ≤ 4 * (n : ℤ) by positivity)
    linarith
  constructor
  · unfold Fences.det; refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_mul]; exact b _ _ h2 h1
  · unfold Fences.dot; refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]; exact b _ _ h1 h2

theorem dot_sum (w : Vec) (S : Finset ℕ) (V : ℕ → Vec) : dot w (∑ l ∈ S, V l) = ∑ l ∈ S, dot w (V l) := by
  simp only [dot, Prod.fst_sum, Prod.snd_sum, mul_sum, sum_add_distrib]
theorem det_sum (w : Vec) (S : Finset ℕ) (V : ℕ → Vec) : det w (∑ l ∈ S, V l) = ∑ l ∈ S, det w (V l) := by
  simp only [det, Prod.fst_sum, Prod.snd_sum, mul_sum, sum_sub_distrib]

/-- a chain in one closed sector -/
theorem Unr.sector (U : Unr n N α V τ) (hα : 25 ≤ α) (hn : 50 ≤ n) {p r : ℕ} (h : p + 10 * n ^ 2 ≤ r) (ht : τ (r - 1) ≤ τ p + 2) : ¬ Small n (∑ l ∈ Ico p r, V l) := by
  intro hZ
  have h1 := (hZ.det (U.size p)).2
  rw [dot_sum] at h1
  have h2 : ∑ l ∈ Ico p r, (1 : ℤ) ≤ ∑ l ∈ Ico p r, dot (V p) (V l) := by
    refine sum_le_sum fun l hl => ?_
    rw [mem_Ico] at hl
    exact (U.dr p).dot_pos hα (U.dr l) (U.mono _ _ hl.1) ((U.mono l (r - 1) (by omega)).trans ht)
  rw [sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one] at h2
  have h3 : ((10 * n ^ 2 : ℕ) : ℤ) ≤ ((r - p : ℕ) : ℤ) := by exact_mod_cast (by omega)
  push_cast at h3
  have h4 : (0 : ℤ) < (n : ℤ) ^ 2 := by positivity
  linarith [le_abs_self (∑ l ∈ Ico p r, dot (V p) (V l))]

/-- a chain that contains a complete steep block -/
theorem Unr.big (U : Unr n N α V τ) {p r c : ℕ} (hr : r ≤ p + N) (hc : c % 2 = 1) (h1 : τ p < c) (h2 : c < τ (r - 1)) (g : ℕ → ℤ)
    (hg : ∀ l ∈ Ico p r, -(2 * Win.sec (cls (V l))) ≤ g l) (hg' : ∀ l ∈ Ico p r, τ l = c → 1 ≤ g l) (hs : ∑ l ∈ Ico p r, Win.sec (cls (V l)) ≤ 1) :
    10 * (n : ℤ) ^ 2 - 2 ≤ ∑ l ∈ Ico p r, g l := by
  have h3 := U.blk p (r - 1) c hc h1 h2
  have h4 : ((Ico p (r - 1)).filter fun l => τ l = c).card ≤ ((Ico p r).filter fun l => τ l = c).card :=
    card_le_card (filter_subset_filter _ (Ico_subset_Ico_right (by omega)))
  have h5 : ∑ l ∈ Ico p r, ((if τ l = c then (1 : ℤ) else 0) - 2 * Win.sec (cls (V l))) ≤ ∑ l ∈ Ico p r, g l := by
    refine sum_le_sum fun l hl => ?_
    split_ifs with e
    · have := hg' l hl e; have := sec_nonneg (cls (V l)); linarith
    · have := hg l hl; linarith
  rw [sum_sub_distrib, ← mul_sum, sum_boole] at h5
  have h6 : ((10 * n ^ 2 : ℕ) : ℤ) ≤ (((Ico p r).filter fun l => τ l = c).card : ℤ) := by exact_mod_cast (h3.le.trans h4)
  push_cast at h6
  linarith

theorem Unr.far (U : Unr n N α V τ) (hα : 25 ≤ α) (hn : 50 ≤ n) {p r : ℕ} (h1 : p + 10 * n ^ 2 ≤ r) (h2 : r + 10 * n ^ 2 ≤ p + N) : ¬ Small n (∑ l ∈ Ico p r, V l) := by
  intro hZ
  have hn2 : 2500 ≤ n ^ 2 := by nlinarith
  have hn3 : (2500 : ℤ) ≤ (n : ℤ) ^ 2 := by exact_mod_cast hn2
  have hsum : ∑ l ∈ Ico p r, V l + ∑ l ∈ Ico r (p + N), V l = 0 := by rw [sum_Ico_consecutive _ (by omega) (by omega)]; exact U.zero p
  have hZ' : Small n (∑ l ∈ Ico r (p + N), V l) := by
    rw [eq_neg_of_add_eq_zero_right hsum]; unfold Small; rwa [Prod.fst_neg, Prod.snd_neg, abs_neg, abs_neg]
  have c1 : τ p + 2 < τ (r - 1) := by by_contra h; exact U.sector hα hn h1 (not_lt.mp h) hZ
  have c2 : τ r + 2 < τ (p + N - 1) := by by_contra h; exact U.sector hα hn h2 (not_lt.mp h) hZ'
  have c3 : τ (p + N - 1) ≤ τ p + 16 := by rw [← U.perT]; exact U.mono _ _ (by omega)
  have c4 : τ (r - 1) ≤ τ r := U.mono _ _ (by omega)
  have secs : ∀ a b, p ≤ a → b ≤ p + N → ∑ l ∈ Ico a b, Win.sec (cls (V l)) ≤ 1 := fun a b ha hb =>
    (sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico ha hb) fun _ _ _ => sec_nonneg _).trans (U.sec p)
  set s := τ p with hs
  -- the test vector
  obtain ⟨w, hw, hw1, hw2, hw3⟩ : ∃ w, Dr α s w ∧ |w.1| + |w.2| ≤ 2 * n ∧ (s % 4 = 0 → ∀ l, τ l = s ∨ τ l = s + 8 ∨ τ l = s + 16 → |det w (V l)| ≤ 2 * Win.sec (cls (V l))) ∧
      (s % 4 ≠ 0 → w = V p) := by
    by_cases h0 : s % 4 = 0
    · refine ⟨_, Dr.diag_self h0, ?_, fun _ l hl => Dr.diag hα h0 (U.dr l) hl, fun h => absurd h0 h⟩
      have : cA (rN (s / 4) (1, -1)) + cC (rN (s / 4) (1, -1)) = 2 := by unfold rN; rw [cA_rot, cC_rot]; simp [cA, cC]
      rw [cA_add_cC] at this; rw [this]; omega
    · exact ⟨V p, U.dr p, U.size p, fun h => absurd h h0, fun _ => rfl⟩
  have odd0 : s % 2 = 1 → ∀ l, τ l = s ∨ τ l = s + 8 ∨ τ l = s + 16 → det w (V l) = 0 := fun ho l hl => hw.odd hα (U.dr l) ho hl
  have sn : ∀ l, 0 ≤ Win.sec (cls (V l)) := fun l => sec_nonneg _
  have opp : ∀ l l', l ≤ l' → τ l = s + 8 → τ l' = s + 8 → s % 4 = 2 → 0 ≤ det w (V l') → 0 ≤ det w (V l) := by
    intro l l' h e e' hm hd
    have d1 := U.dr l; have d2 := U.dr l'; rw [e] at d1; rw [e'] at d2
    exact Dr.opp hw d1 d2 (U.wide l l' h (by omega) (by omega)) hd
  -- first case: the numbers `det w (V l)` in the chain are not negative
  have caseA : τ (r - 1) ≤ s + 8 → (τ (r - 1) = s + 8 → s % 4 = 2 → 0 ≤ det w (V (r - 1))) → False := by
    intro ht hopp
    have := U.big (p := p) (r := r) (c := if s % 2 = 0 then s + 1 else s + 2) (by omega) (by split_ifs <;> omega) (by split_ifs <;> omega) (by split_ifs <;> omega)
      (fun l => det w (V l)) (fun l hl => ?_) (fun l hl e => ?_) (secs _ _ le_rfl (by omega))
    · rw [← det_sum] at this
      have := (hZ.det hw1).1; have := le_abs_self (det w (∑ l ∈ Ico p r, V l)); linarith
    · rw [mem_Ico] at hl
      have k1 := U.mono p l hl.1; have k2 := U.mono l (r - 1) (by omega); rw [← hs] at k1
      have := sn l
      rcases (by omega : (s < τ l ∧ τ l < s + 8) ∨ τ l = s ∨ τ l = s + 8) with h | h | h
      · have := hw.det_pos hα (U.dr l) h.1 h.2; linarith
      all_goals rcases (by omega : s % 4 = 0 ∨ s % 2 = 1 ∨ s % 4 = 2) with m | m | m
      · have := neg_abs_le (det w (V l)); have := hw2 m l (by omega); linarith
      · rw [odd0 m l (by omega)]; linarith
      · rw [hw3 (by omega)]; have := U.wide p l hl.1 (by omega) (by omega); linarith
      · have := neg_abs_le (det w (V l)); have := hw2 m l (by omega); linarith
      · rw [odd0 m l (by omega)]; linarith
      · have := opp l (r - 1) (by omega) h (by omega) m (hopp (by omega) m); linarith
    · exact hw.det_pos hα (U.dr l) (by split_ifs at e <;> omega) (by split_ifs at e <;> omega)
  have caseB : s + 8 ≤ τ r → (τ r = s + 8 → s % 4 = 2 → det w (V r) < 0) → False := by
    intro ht hopp
    have := U.big (p := r) (r := p + N) (c := if τ r % 2 = 0 then τ r + 1 else τ r + 2) (by omega) (by split_ifs <;> omega) (by split_ifs <;> omega) (by split_ifs <;> omega)
      (fun l => - det w (V l)) (fun l hl => ?_) (fun l hl e => ?_) (secs _ _ (by omega) le_rfl)
    · rw [sum_neg_distrib, ← det_sum] at this
      have := (hZ'.det hw1).1; have := neg_abs_le (det w (∑ l ∈ Ico r (p + N), V l)); linarith
    · rw [mem_Ico] at hl
      have k1 := U.mono r l hl.1; have k2 := U.mono l (p + N - 1) (by omega)
      have := sn l
      rcases (by omega : (s + 8 < τ l ∧ τ l < s + 16) ∨ τ l = s + 16 ∨ τ l = s + 8) with h | h | h
      · have := hw.det_neg hα (U.dr l) h.1 h.2; linarith
      all_goals rcases (by omega : s % 4 = 0 ∨ s % 2 = 1 ∨ s % 4 = 2) with m | m | m
      · have := le_abs_self (det w (V l)); have := hw2 m l (by omega); linarith
      · rw [odd0 m l (by omega)]; linarith
      · rw [hw3 (by omega), det_swap]
        have b1 := U.wide l (p + N) (by omega) (by rw [U.perT]; omega) (by omega)
        rw [U.perV] at b1; linarith
      · have := le_abs_self (det w (V l)); have := hw2 m l (by omega); linarith
      · rw [odd0 m l (by omega)]; linarith
      · by_contra hc
        have := opp r l hl.1 (by omega) h m (by linarith)
        have := hopp (by omega) m; linarith
    · have := hw.det_neg hα (U.dr l) (by split_ifs at e <;> omega) (by split_ifs at e <;> omega); omega
  by_cases d1 : τ r ≤ s + 7
  · exact caseA (by omega) (fun h => by omega)
  · by_cases d2 : τ r = s + 8 ∧ s % 4 = 2 ∧ 0 ≤ det w (V r)
    · refine caseA (by omega) fun h m => opp (r - 1) r (by omega) h d2.1 m d2.2.2
    · by_cases d3 : τ r = s + 8 ∧ s % 4 ≠ 2
      · exact caseB (by omega) fun _ h => absurd h d3.2
      · refine caseB (by omega) fun h m => ?_
        by_contra hc; exact d2 ⟨h, m, not_lt.mp hc⟩
end

end Fences.Win

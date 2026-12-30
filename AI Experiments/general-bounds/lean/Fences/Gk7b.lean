import Fences.Gk7a

/-!
# Clean pieces, part 7b: the class `(n-2, 1)`

Jump at column `m = x + 1`, one more cell below the path in column `i ≠ m + 1`. These pieces are pairwise incongruent.
-/

namespace Fences
open Finset

/-- a half turn of such a piece has not the same form -/
theorem no_half {n a : ℕ} {u b u' b' : ℕ → ℤ} (_ : Cols n a 1 u b) (h' : Cols n a 1 u' b') {i : ℕ} (hi : 1 ≤ i) (hi' : i + 1 < a)
    (hh : ((i : ℤ), (-1 : ℤ)) ∈ colP a u b ∨ (((i : ℤ), (0 : ℤ)) ∈ colP a u b ∧ (((i - 1 : ℕ) : ℤ), (0 : ℤ)) ∉ colP a u b))
    (he : ∀ x y : ℤ, (x, y) ∈ colP a u b ↔ ((a : ℤ) - 1 - x, 1 - y) ∈ colP a u' b') : False := by
  have e1 : (a : ℤ) - 1 - i = ((a - 1 - i : ℕ) : ℤ) := by omega
  rcases hh with hh | ⟨h1, h2⟩
  · rw [he, e1, mem_colP'] at hh
    have := h'.top _ hh.1; omega
  · have e2 : (a : ℤ) - 1 - ((i - 1 : ℕ) : ℤ) = ((a - 1 - i + 1 : ℕ) : ℤ) := by omega
    rw [he, e1, mem_colP'] at h1; rw [he, e2, mem_colP'] at h2
    have s := h'.step (a - 1 - i) (by omega)
    have t := h'.top (a - 1 - i + 1) (by omega)
    exact h2 ⟨by omega, by omega, by omega⟩

theorem famOK1 {n : ℕ} (hn : 50 ≤ n) : FamOK n (n - 2) 1 1 1 1 0 0 0 :=
  ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, fun i _ _ => by omega⟩

/-- the parameters without `i = m + 1` -/
def Par1 (a : ℕ) : Finset (Sym (Fin (a - 2)) 1 × Finset ℕ) :=
  ((univ : Finset (Fin (a - 2))) ×ˢ (Ico 1 (a - 1))).filter (fun y => y.2 ≠ y.1.val + 2) |>.image fun y => (Sym.oneEquiv y.1, {y.2})

theorem Par1_sub (a : ℕ) : Par1 a ⊆ ParF a 1 1 1 0 := by
  intro z hz
  obtain ⟨⟨x, i⟩, hy, rfl⟩ := mem_image.mp hz
  have := (mem_product.mp (mem_filter.mp hy).1).2
  refine mem_product.mpr ⟨mem_univ _, mem_powersetCard.mpr ⟨?_, card_singleton _⟩⟩
  simp only [singleton_subset_iff, colsJ, mem_sdiff, mem_Ico] at this ⊢; omega

theorem Par1_card {a : ℕ} (ha : 3 ≤ a) : (a - 2) * (a - 3) ≤ (Par1 a).card := by
  unfold Par1
  rw [card_image_of_injective]
  · have h1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin (a - 2))) ×ˢ (Ico 1 (a - 1))) (fun y => y.2 ≠ y.1.val + 2)
    have h2 : (((univ : Finset (Fin (a - 2))) ×ˢ (Ico 1 (a - 1))).filter fun y => ¬ y.2 ≠ y.1.val + 2).card ≤ a - 2 := by
      refine (card_le_card_of_injOn (t := (univ : Finset (Fin (a - 2)))) Prod.fst (fun _ _ => mem_univ _) ?_).trans (by simp)
      intro y hy z hz h
      have a1 := (mem_filter.mp hy).2; have a2 := (mem_filter.mp hz).2
      simp only [ne_eq, not_not] at a1 a2
      exact Prod.ext h (by rw [a1, a2, h])
    rw [card_product, card_univ, Fintype.card_fin, Nat.card_Ico] at h1
    have h3 : (a - 2) * (a - 1 - 1) = (a - 2) * (a - 3) + (a - 2) := by
      rw [show a - 1 - 1 = a - 3 + 1 by omega]; ring
    omega
  · rintro ⟨x, i⟩ ⟨y, j⟩ h
    simp only [Prod.mk.injEq, singleton_inj, EmbeddingLike.apply_eq_iff_eq] at h
    exact Prod.ext h.1 h.2

def fam1 (a : ℕ) : Finset (Finset Cell) := (Par1 a).image (famP a 1 1 1 0 0 0)

theorem fam1_card {n : ℕ} (hn : 50 ≤ n) : (n - 4) * (n - 5) ≤ (fam1 (n - 2)).card := by
  unfold fam1
  rw [card_image_of_injOn ((famP_inj (famOK1 hn)).mono (coe_subset.mpr (Par1_sub _)))]
  have := Par1_card (a := n - 2) (by omega)
  exact (le_of_eq (by rw [show n - 2 - 2 = n - 4 by omega, show n - 2 - 3 = n - 5 by omega])).trans this

/-- the extra cell of such a piece -/
theorem fam1_cell {a : ℕ} (x : Fin (a - 2)) {i : ℕ} (h1 : 1 ≤ i) (h2 : i < a - 1) (h3 : i ≠ x.val + 2) :
    ((i : ℤ), (-1 : ℤ)) ∈ famP a 1 1 1 0 0 0 (Sym.oneEquiv x, {i}) ∨
      (((i : ℤ), (0 : ℤ)) ∈ famP a 1 1 1 0 0 0 (Sym.oneEquiv x, {i}) ∧ (((i - 1 : ℕ) : ℤ), (0 : ℤ)) ∉ famP a 1 1 1 0 0 0 (Sym.oneEquiv x, {i})) := by
  have ht : ∀ j, topF a 1 1 (Sym.oneEquiv x).1 j = if x.val + 1 ≤ j then 1 else 0 := by
    intro j
    have : (Sym.oneEquiv x).1 = {x} := rfl
    rw [this]; unfold topF
    rw [← Multiset.cons_zero, Multiset.countP_cons, Multiset.countP_zero]
    split_ifs <;> omega
  have hf : ∀ j, fillF 1 0 0 0 j = 0 := fun j => fillF_out (by omega)
  unfold famP
  rw [mem_colP', mem_colP', mem_colP']
  simp only [botF, ht, hf, mem_singleton]
  have e0 : i ≠ 0 := by omega
  have e1 : i - 1 ≠ i := by omega
  simp only [e0, e1, ite_false, ite_true]
  by_cases q1 : x.val + 1 ≤ i - 1
  · right
    have q2 : x.val + 1 ≤ i := by omega
    have q3 : x.val + 1 ≤ i - 1 - 1 := by omega
    have q4 : i - 1 ≠ 0 := by omega
    simp only [q1, q2, q3, q4, ite_true, ite_false]; norm_num; omega
  · left
    simp only [q1, ite_false]; split_ifs <;> norm_num <;> omega

theorem fam1_mem {n : ℕ} (hn : 50 ≤ n) {Q : Finset Cell} (hQ : Q ∈ fam1 (n - 2)) : Std (n - 2) 1 Q ∧ IsPolyomino n Q ∧
    ∃ u b, Cols n (n - 2) 1 u b ∧ Q = colP (n - 2) u b ∧ ∃ i : ℕ, 1 ≤ i ∧ i + 1 < n - 2 ∧
      (((i : ℤ), (-1 : ℤ)) ∈ Q ∨ (((i : ℤ), (0 : ℤ)) ∈ Q ∧ (((i - 1 : ℕ) : ℤ), (0 : ℤ)) ∉ Q)) := by
  obtain ⟨z, hz, rfl⟩ := mem_image.mp hQ
  have hc := famP_cols (famOK1 hn) (Par1_sub _ hz)
  refine ⟨hc.std (by omega), hc.poly (by omega), _, _, hc, rfl, ?_⟩
  obtain ⟨⟨x, i⟩, hy, rfl⟩ := mem_image.mp hz
  obtain ⟨h1, h2⟩ := mem_filter.mp hy
  have := mem_Ico.mp (mem_product.mp h1).2
  simp only at this h2
  exact ⟨i, this.1, by omega, fam1_cell x this.1 this.2 h2⟩

theorem fam1_incongruent {n : ℕ} (hn : 50 ≤ n) {Q Q' : Finset Cell} (hQ : Q ∈ fam1 (n - 2)) (hQ' : Q' ∈ fam1 (n - 2)) (h : Congruent Q Q') : Q = Q' := by
  obtain ⟨s1, -, u, b, c1, e1, i, i1, i2, i3⟩ := fam1_mem hn hQ
  obtain ⟨s2, -, u', b', c2, e2, -⟩ := fam1_mem hn hQ'
  obtain ⟨⟨x, y, z⟩, hs, he⟩ := fiber s1 s2 (by omega) (by omega) h
  have hs' : (x, y, z) = (false, false, false) ∨ (x, y, z) = (false, true, true) := by
    cases x <;> cases y <;> cases z <;> simp [sym] at hs ⊢ <;> omega
  rcases hs' with hs' | hs' <;> obtain ⟨rfl, rfl, rfl⟩ : _ ∧ _ ∧ _ := by simpa using hs'
  · rw [he]; unfold imS; simp [sym]
  · exfalso
    rw [e1] at i3
    refine no_half c1 c2 i1 i2 i3 fun p q => ?_
    rw [← e1, ← e2, he]; unfold imS
    have hne : ¬ sym false true true (((n - 2 : ℕ) : ℤ) - 1, ((1 : ℕ) : ℤ)) = (((n - 2 : ℕ) : ℤ) - 1, ((1 : ℕ) : ℤ)) := by simp [sym]
    simp only [hne, ite_false]
    constructor
    · intro hp; refine mem_image.mpr ⟨_, hp, ?_⟩; simp [sym]; ring_nf; try trivial
    · intro hp; obtain ⟨⟨p', q'⟩, hp', h⟩ := mem_image.mp hp
      simp [sym] at h
      have a1 : p' = p := by linarith [h.1]
      have a2 : q' = q := by linarith [h.2]
      rwa [a1, a2] at hp'

/-! ### Enough clean pieces -/

/-- number of clean pieces of the class `(a, c)` -/
noncomputable def cln (n : ℕ) (l : List (Finset Cell × Dart × ℕ)) (a c : ℕ) : ℕ := cnt l (2 * (a : ℤ), 2 * (c : ℤ)) fun z => IsCleanOpt n (vecs l) z.1 z.2.1 z.2.2

theorem IsGood.of_num {n a c : ℕ} {l : List (Finset Cell × Dart × ℕ)} {X : Finset Cell} (hG : IsGood n l X) (hn : 50 ≤ n) (hca : c < a)
    (hs : c * ((n + 1) / 2) < a * ((n - 1) / 2)) (hflat : c + 1 = a → ∃ b : ℕ, 0 < b ∧ 36 * n ^ 2 < 4 * b * (vecs l).countP fun v => cls v = (2 * (b : ℤ), 0))
    (h : Num n a c) : 36 * n ^ 2 < a * cln n l a c := by
  obtain ⟨κ, k, r, i0, len, H, q, hF, hκ, hnum⟩ := h
  have := hG.supply hn hF.ha hca hs hflat (fun Q hQ => fam_mem hF hQ) hκ
  rw [fam_card hF] at this
  change _ ≤ κ * (cln n l a c + 1) at this
  have h2 := Nat.mul_le_mul_left a this
  have h3 : κ * (36 * n ^ 2 + a) < κ * (a * cln n l a c + a) := by
    refine hnum.trans_le (h2.trans (le_of_eq (by ring)))
  have := Nat.lt_of_mul_lt_mul_left h3
  omega

open Classical in
theorem IsGood.n21 {n : ℕ} {l : List (Finset Cell × Dart × ℕ)} {X : Finset Cell} (hG : IsGood n l X) (hn : 50 ≤ n) : 36 * n ^ 2 < (n - 2) * cln n l (n - 2) 1 := by
  have hs : 1 * ((n + 1) / 2) < (n - 2) * ((n - 1) / 2) := by
    have : 48 * ((n - 1) / 2) ≤ (n - 2) * ((n - 1) / 2) := Nat.mul_le_mul_right _ (by omega)
    omega
  have h1 := clean_count (κ := 1) hG (F := fam1 (n - 2)) (V := (2 * ((n - 2 : ℕ) : ℤ), 2 * ((1 : ℕ) : ℤ)))
    (fun Q hQ => ⟨(fam1_mem hn hQ).2.1, (fam1_mem hn hQ).1.clean hn (by omega) (by omega) hG.steep hs (by omega)⟩) (fun Q hQ => by
      rw [card_le_one]
      intro Q1 h1 Q2 h2
      obtain ⟨a1, a2⟩ := mem_filter.mp h1; obtain ⟨b1, b2⟩ := mem_filter.mp h2
      rw [← fam1_incongruent hn hQ a1 a2, fam1_incongruent hn hQ b1 b2])
  have h2 := (fam1_card hn).trans h1
  rw [one_mul] at h2
  change _ ≤ cln n l (n - 2) 1 + 1 at h2
  generalize cln n l (n - 2) 1 = N at *
  obtain ⟨x, rfl⟩ : ∃ x, n = x + 50 := ⟨n - 50, by omega⟩
  rw [show x + 50 - 4 = x + 46 by omega, show x + 50 - 5 = x + 45 by omega] at h2
  rw [show x + 50 - 2 = x + 48 by omega]
  have h3 := Nat.mul_le_mul_left (x + 48) h2
  have : 36 * (x + 50) ^ 2 + (x + 48) < (x + 48) * ((x + 46) * (x + 45)) := by ring_nf; omega
  linarith

theorem cln_le {n : ℕ} (l : List (Finset Cell × Dart × ℕ)) (a c : ℕ) : cln n l a c ≤ (vecs l).countP fun v => cls v = (2 * (a : ℤ), 2 * (c : ℤ)) := by
  classical
  unfold cln cnt vecs
  rw [List.countP_map]
  exact List.countP_mono_left fun y _ h => by simp only [decide_eq_true_eq, Function.comp] at h ⊢; exact h.1

theorem IsGood.n40 {n : ℕ} {l : List (Finset Cell × Dart × ℕ)} {X : Finset Cell} (hG : IsGood n l X) (hn : 50 ≤ n) : 36 * n ^ 2 < (n - 4) * cln n l (n - 4) 0 :=
  hG.of_num hn (by omega) (by rw [zero_mul]; exact Nat.mul_pos (by omega) (by omega)) (by omega) (num_0 hn)

theorem IsGood.flat {n : ℕ} {l : List (Finset Cell × Dart × ℕ)} {X : Finset Cell} (hG : IsGood n l X) (hn : 50 ≤ n) :
    ∃ b : ℕ, 0 < b ∧ 36 * n ^ 2 < 4 * b * (vecs l).countP fun v => cls v = (2 * (b : ℤ), 0) := by
  refine ⟨n - 4, by omega, (hG.n40 hn).trans_le ?_⟩
  have := cln_le (n := n) l (n - 4) 0
  simp only [Nat.cast_zero, mul_zero] at this
  rw [mul_assoc]
  exact (Nat.mul_le_mul_left _ this).trans (Nat.le_mul_of_pos_left _ (by omega))

/-- **Lemma 10.5**: `μ > 36 n²` with clean pieces only -/
theorem IsGood.enough {n a c : ℕ} {l : List (Finset Cell × Dart × ℕ)} {X : Finset Cell} (hG : IsGood n l X) (hn : 50 ≤ n) (hc : 1 ≤ c) (hca : c < a) (h1 : a + c ≤ n)
    (h2 : n < 2 * (a + c) ∨ c = 1 ∧ n = 2 * a + 2) (hs : c * ((n + 1) / 2) < a * ((n - 1) / 2)) (e1 : ¬ (c = 1 ∧ a + 1 = n)) (e2 : ¬ (c = 2 ∧ a + 2 = n)) :
    36 * n ^ 2 < a * cln n l a c := by
  by_cases e3 : c = 1 ∧ a + 2 = n
  · obtain ⟨rfl, rfl⟩ := e3; exact hG.n21 hn
  · refine hG.of_num hn hca hs (fun _ => hG.flat hn) ?_
    rcases h2 with h2 | ⟨rfl, h2⟩
    · exact num_all hn hc hca h1 h2 (by omega) (by omega)
    · exact num_1 hn (by omega) (by omega)

end Fences

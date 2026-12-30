import Fences.Gk4
import Mathlib.Data.Sym.Card

/-!
# Clean pieces, part 5: the families

The tops are given by a multiset `T` of `k` columns (the jumps); `c - k` more jumps are at column 1. Below the path there is one cell in each column of the `r`-set `E`,
and `q ≤ H * len` cells in the columns `i0, …, i0 + len - 1`, at most `H` in each.
-/

namespace Fences
open Finset

section
variable (a c k : ℕ) (i0 len H q : ℕ)

def topF (T : Multiset (Fin (a - 2))) (i : ℕ) : ℤ := if i = 0 then 0 else ((c - k : ℕ) : ℤ) + (T.countP fun x => x.val + 1 ≤ i : ℕ)
def fillF (i : ℕ) : ℕ := if i0 ≤ i ∧ i < i0 + len then min H (q - H * (i - i0)) else 0
def botF (T : Multiset (Fin (a - 2))) (E : Finset ℕ) (i : ℕ) : ℤ :=
  if i = 0 then 0 else topF a c k T (i - 1) - (if i ∈ E then 1 else 0) - (fillF i0 len H q i : ℤ)
def colsJ : Finset ℕ := Ico 1 (a - 1) \ Ico i0 (i0 + len)
end

theorem fill_sum (H q : ℕ) : ∀ len, ∑ i ∈ range len, min H (q - H * i) = min q (H * len) := by
  intro len; induction len with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih, Nat.mul_succ]; omega

theorem fillF_sum {a i0 len H q : ℕ} (h : i0 + len ≤ a) (hq : q ≤ H * len) : ∑ i ∈ range a, fillF i0 len H q i = q := by
  unfold fillF
  rw [← sum_filter]
  have : (range a).filter (fun i => i0 ≤ i ∧ i < i0 + len) = Ico i0 (i0 + len) := by ext x; simp only [mem_filter, mem_range, mem_Ico]; omega
  rw [this, sum_Ico_eq_sum_range]
  rw [show i0 + len - i0 = len by omega]
  have := fill_sum H q len
  rw [min_eq_left hq] at this
  refine Eq.trans (sum_congr rfl fun i _ => ?_) this
  rw [Nat.add_sub_cancel_left]

/-- the numerical conditions for a family -/
structure FamOK (n a c k r i0 len H q : ℕ) : Prop where
  ha : 3 ≤ a
  hk : k ≤ c
  h0 : 1 ≤ i0
  h1 : i0 + len + 1 ≤ a
  hq : q ≤ H * len
  hn : n = a + c + r + q
  hr : 1 ≤ r → c + 3 ≤ a
  hc : c = 0 → H = 0
  cap : ∀ i, i0 ≤ i → i < i0 + len → (2 ≤ i ∧ H + k ≤ c) ∨ H ≤ min i (min (a - i) (a - 2 - c))

variable {n a c k r i0 len H q : ℕ}

theorem fillF_le (i : ℕ) : fillF i0 len H q i ≤ H := by unfold fillF; split_ifs <;> omega
theorem fillF_out {i : ℕ} (h : ¬ (i0 ≤ i ∧ i < i0 + len)) : fillF i0 len H q i = 0 := by unfold fillF; rw [ite_eq_right h]

theorem topF_succ_le (T : Multiset (Fin (a - 2))) (i : ℕ) : topF a c k T i ≤ topF a c k T (i + 1) := by
  unfold topF
  rw [ite_eq_right (Nat.succ_ne_zero i)]
  split_ifs
  · positivity
  · have : T.countP (fun x => x.val + 1 ≤ i) ≤ T.countP (fun x => x.val + 1 ≤ i + 1) :=
by
      rw [Multiset.countP_eq_card_filter, Multiset.countP_eq_card_filter]
      exact Multiset.card_le_card (Multiset.monotone_filter_right _ fun x h => by omega)
    omega

theorem topF_last {T : Multiset (Fin (a - 2))} (hT : T.card = k) (hk : k ≤ c) {i : ℕ} (h0 : 1 ≤ i) (hi : a - 2 ≤ i) : topF a c k T i = c := by
  unfold topF
  rw [ite_eq_right (by omega), Multiset.countP_eq_card.mpr fun x _ => by have := x.2; omega, hT]; omega

theorem topF_nonneg (T : Multiset (Fin (a - 2))) (i : ℕ) : 0 ≤ topF a c k T i := by
  unfold topF; split_ifs
  · exact le_rfl
  · positivity
theorem topF_ge (T : Multiset (Fin (a - 2))) {i : ℕ} (h : 1 ≤ i) : ((c - k : ℕ) : ℤ) ≤ topF a c k T i := by
  unfold topF; rw [ite_eq_right (by omega)]; exact le_add_of_nonneg_right (by positivity)
theorem topF_le {T : Multiset (Fin (a - 2))} (hT : T.card = k) (hk : k ≤ c) (i : ℕ) : topF a c k T i ≤ c := by
  unfold topF; split_ifs
  · positivity
  · have := T.countP_le_card (fun x => x.val + 1 ≤ i); omega

theorem famCols (h : FamOK n a c k r i0 len H q) {T : Multiset (Fin (a - 2))} (hT : T.card = k) {E : Finset ℕ} (hE : E ⊆ colsJ a i0 len) (hE' : E.card = r) :
    Cols n a c (topF a c k T) (botF a c k i0 len H q T E) := by
  obtain ⟨ha, hk, h0, h1, hq, hn, hr, hc, cap⟩ := h
  have hEm : ∀ i ∈ E, 1 ≤ i ∧ i < a - 1 ∧ ¬ (i0 ≤ i ∧ i < i0 + len) := by
    intro i hi; have := hE hi; simp only [colsJ, mem_sdiff, mem_Ico] at this; exact ⟨this.1.1, this.1.2, this.2⟩
  have low : ∀ i < a, 1 ≤ i → -((min i (min (a - i) (a - 2 - c)) : ℕ) : ℤ) ≤ topF a c k T (i - 1) - (if i ∈ E then 1 else 0) - (fillF i0 len H q i : ℤ) := by
    intro i hi hi1
    have t0 := topF_nonneg (c := c) (k := k) T (i - 1)
    split_ifs with he
    · obtain ⟨e1, e2, e3⟩ := hEm i he
      rw [fillF_out e3]
      have : 1 ≤ r := by rw [← hE']; exact card_pos.mpr ⟨i, he⟩
      have := hr this
      omega
    · by_cases hf : i0 ≤ i ∧ i < i0 + len
      · have f1 := fillF_le (i0 := i0) (len := len) (H := H) (q := q) i
        rcases cap i hf.1 hf.2 with ⟨c1, c2⟩ | c1
        · have t1 := topF_ge (c := c) (k := k) T (i := i - 1) (by omega)
          omega
        · omega
      · rw [fillF_out hf]; omega
  have hb : ∀ i, 1 ≤ i → botF a c k i0 len H q T E i = topF a c k T (i - 1) - (if i ∈ E then 1 else 0) - (fillF i0 len H q i : ℤ) := by
    intro i hi; unfold botF; rw [ite_eq_right (by omega)]
  have hb' : ∀ i, 1 ≤ i → botF a c k i0 len H q T E i ≤ topF a c k T (i - 1) := by
    intro i hi; rw [hb i hi]; split_ifs <;> omega
  constructor
  · simp [topF]
  · simp [botF]
  · exact topF_last hT hk (by omega) (by omega)
  · rw [hb _ (by omega), topF_last hT hk (by omega) (by omega), ite_eq_right (fun he => by have := hEm _ he; omega), fillF_out (by omega)]; simp
  · intro i hi; exact ⟨by have := hb' (i + 1) (by omega); rwa [Nat.add_sub_cancel] at this, topF_succ_le T i⟩
  · intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hi'
    · simp [topF, botF]
    · refine (hb' i hi').trans ?_
      have := topF_succ_le (c := c) (k := k) T (i - 1); rwa [Nat.sub_add_cancel hi'] at this
  · intro i _; exact topF_le hT hk i
  · intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hi'
    · simp [botF]
    · rw [hb i hi']; exact low i hi hi'
  · intro h0 i hi
    rcases Nat.eq_zero_or_pos i with rfl | hi'
    · simp [botF]
    · have hH := hc h0
      have f1 := fillF_le (i0 := i0) (len := len) (H := H) (q := q) i
      have t0 := topF_nonneg (c := c) (k := k) T (i - 1)
      rw [hb i hi']; split_ifs <;> omega
  · obtain ⟨m, rfl⟩ : ∃ m, a = m + 1 := ⟨a - 1, by omega⟩
    have s1 := fillF_sum (a := m + 1) (i0 := i0) (len := len) (H := H) (q := q) (by omega) hq
    have s2 : ∑ i ∈ range (m + 1), (if i ∈ E then 1 else 0 : ℤ) = r := by
      rw [sum_ite_mem, sum_const, inter_eq_right.mpr fun i hi => mem_range.mpr (by have := hEm i hi; omega), hE']; simp
    have s3 : ∑ i ∈ range m, (topF (m + 1) c k T (i + 1) - topF (m + 1) c k T i) = c := by
      rw [sum_range_sub, topF_last hT hk (by omega) (by omega)]; simp [topF]
    rw [sum_range_succ'] at s2 ⊢
    rw [sum_range_succ', fillF_out (by omega : ¬ (i0 ≤ 0 ∧ 0 < i0 + len))] at s1
    have e0 : (if 0 ∈ E then 1 else 0 : ℤ) = 0 := by rw [ite_eq_right]; intro he; have := hEm _ he; omega
    rw [e0] at s2
    have e : ∀ i ∈ range m, topF (m + 1) c k T (i + 1) - botF (m + 1) c k i0 len H q T E (i + 1) + 1 =
        (topF (m + 1) c k T (i + 1) - topF (m + 1) c k T i) + (if i + 1 ∈ E then 1 else 0) + ((fillF i0 len H q (i + 1) : ℕ) : ℤ) + 1 := by
      intro i _; rw [hb _ (by omega), Nat.add_sub_cancel]; ring
    rw [sum_congr rfl e, sum_add_distrib, sum_add_distrib, sum_add_distrib, s3]
    have s1' : ∑ i ∈ range m, ((fillF i0 len H q (i + 1) : ℕ) : ℤ) = q := by exact_mod_cast s1
    rw [s1']
    have s2' : ∑ i ∈ range m, (if i + 1 ∈ E then 1 else 0 : ℤ) = r := by linarith
    rw [s2']
    simp [topF, botF, hn]; ring

theorem countP_step {m : ℕ} (T : Multiset (Fin m)) (x : Fin m) : T.countP (fun y => y.val + 1 ≤ x.val + 1) = T.countP (fun y => y.val + 1 ≤ x.val) + T.count x := by
  induction T using Multiset.induction_on with
  | empty => simp
  | cons y T ih =>
    rw [Multiset.countP_cons, Multiset.countP_cons, Multiset.count_cons, ih]
    have : x = y ↔ x.val = y.val := Fin.ext_iff
    split_ifs <;> omega

/-- the parameters -/
abbrev ParF (a k r i0 len : ℕ) := (univ : Finset (Sym (Fin (a - 2)) k)) ×ˢ powersetCard r (colsJ a i0 len)

def famP (a c k i0 len H q : ℕ) (x : Sym (Fin (a - 2)) k × Finset ℕ) : Finset Cell := colP a (topF a c k x.1.1) (botF a c k i0 len H q x.1.1 x.2)

theorem famP_cols (h : FamOK n a c k r i0 len H q) {x : Sym (Fin (a - 2)) k × Finset ℕ} (hx : x ∈ ParF a k r i0 len) :
    Cols n a c (topF a c k x.1.1) (botF a c k i0 len H q x.1.1 x.2) := by
  have := (mem_product.mp hx).2; rw [mem_powersetCard] at this
  exact famCols h x.1.2 this.1 this.2

theorem famP_inj (h : FamOK n a c k r i0 len H q) : Set.InjOn (famP a c k i0 len H q) (ParF a k r i0 len : Finset _) := by
  rintro ⟨T, E⟩ hx ⟨T', E'⟩ hx' he
  have h1 := famP_cols h hx; have h2 := famP_cols h hx'
  have key := colP_inj h1.le h2.le he
  have ha := h.ha
  simp only at key
  have hT : T = T' := by
    refine Subtype.ext (Multiset.ext.mpr fun x => ?_)
    have x2 := x.2
    have a1 := countP_step T.1 x; have a2 := countP_step T'.1 x
    have b1 := (key (x.val + 1) (by omega)).1
    unfold topF at b1; rw [ite_eq_right (by omega), ite_eq_right (by omega)] at b1
    have b2 : T.1.countP (fun y => y.val + 1 ≤ x.val) = T'.1.countP (fun y => y.val + 1 ≤ x.val) := by
      rcases Nat.eq_zero_or_pos x.val with h0 | h0
      · rw [h0]; simp
      · have := (key x.val (by omega)).1
        unfold topF at this; rw [ite_eq_right (by omega), ite_eq_right (by omega)] at this
        omega
    omega
  subst hT
  refine Prod.ext rfl (Finset.ext fun i => ?_)
  have e1 := (mem_powersetCard.mp (mem_product.mp hx).2).1
  have e2 := (mem_powersetCard.mp (mem_product.mp hx').2).1
  simp only at e1 e2 ⊢
  by_cases hi : i ∈ colsJ a i0 len
  · have hi' := hi; simp only [colsJ, mem_sdiff, mem_Ico] at hi'
    have := (key i (by omega)).2
    have i0' : i ≠ 0 := by omega
    unfold botF at this; simp only [i0', ite_false] at this
    by_cases x1 : i ∈ E <;> by_cases x2 : i ∈ E' <;> simp only [x1, x2, ite_true, ite_false] at this ⊢ <;> omega
  · exact ⟨fun hh => absurd (e1 hh) hi, fun hh => absurd (e2 hh) hi⟩

theorem card_colsJ (h : FamOK n a c k r i0 len H q) : (colsJ a i0 len).card = a - 2 - len := by
  have h0 := h.h0; have h1 := h.h1
  unfold colsJ
  rw [card_sdiff_of_subset (fun i hi => by simp only [mem_Ico] at hi ⊢; omega), Nat.card_Ico, Nat.card_Ico]; omega

/-- the family -/
def fam (a c k r i0 len H q : ℕ) : Finset (Finset Cell) := (ParF a k r i0 len).image (famP a c k i0 len H q)

theorem fam_card (h : FamOK n a c k r i0 len H q) : (fam a c k r i0 len H q).card = (a - 3 + k).choose k * (a - 2 - len).choose r := by
  have ha := h.ha
  unfold fam
  rw [card_image_of_injOn (famP_inj h), card_product, card_powersetCard, card_colsJ h, card_univ, Sym.card_sym_eq_choose, Fintype.card_fin]
  rw [show a - 2 + k - 1 = a - 3 + k by omega]

theorem fam_mem (h : FamOK n a c k r i0 len H q) {Q : Finset Cell} (hQ : Q ∈ fam a c k r i0 len H q) : Std a c Q ∧ IsPolyomino n Q := by
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hQ
  have := famP_cols h hx
  exact ⟨this.std h.ha, this.poly h.ha⟩

end Fences

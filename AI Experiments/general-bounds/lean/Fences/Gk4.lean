import Fences.Gk3

/-!
# Clean pieces, part 4: pieces given by columns

`colP a u b`: the cells `(i, r)` with `0 ≤ i < a`, `b i ≤ r ≤ u i`.
-/

namespace Fences
open Finset

def colP (a : ℕ) (u b : ℕ → ℤ) : Finset Cell := (range a).biUnion fun i => (Icc (b i) (u i)).image fun r => ((i : ℤ), r)

theorem mem_colP {a : ℕ} {u b : ℕ → ℤ} {p : Cell} : p ∈ colP a u b ↔ ∃ i < a, p.1 = i ∧ b i ≤ p.2 ∧ p.2 ≤ u i := by
  unfold colP
  simp only [mem_biUnion, mem_range, mem_image, mem_Icc]
  constructor
  · rintro ⟨i, hi, r, hr, rfl⟩; exact ⟨i, hi, rfl, hr⟩
  · rintro ⟨i, hi, h1, h2⟩; exact ⟨i, hi, p.2, h2, Prod.ext h1.symm rfl⟩

theorem mem_colP' {a : ℕ} {u b : ℕ → ℤ} {i : ℕ} {r : ℤ} : ((i : ℤ), r) ∈ colP a u b ↔ i < a ∧ b i ≤ r ∧ r ≤ u i := by
  rw [mem_colP]
  constructor
  · rintro ⟨j, hj, h1, h2⟩; have : i = j := by simp only at h1; exact_mod_cast h1
    subst this; exact ⟨hj, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨i, h1, rfl, h2⟩

theorem card_colP {a : ℕ} {u b : ℕ → ℤ} (h : ∀ i < a, b i ≤ u i) : ((colP a u b).card : ℤ) = ∑ i ∈ range a, (u i - b i + 1) := by
  unfold colP
  rw [card_biUnion]
  · push_cast
    refine sum_congr rfl fun i hi => ?_
    rw [card_image_of_injective _ (fun r r' h => congrArg Prod.snd h), Int.card_Icc]
    have := h i (mem_range.mp hi); omega
  · intro i _ j _ hij
    rw [Function.onFun, disjoint_left]
    intro p hp hq
    obtain ⟨r, _, rfl⟩ := mem_image.mp hp
    obtain ⟨r', _, h⟩ := mem_image.mp hq
    have := congrArg Prod.fst h; simp only at this
    exact hij (by exact_mod_cast this.symm)

theorem colP_inj {a : ℕ} {u b u' b' : ℕ → ℤ} (h : ∀ i < a, b i ≤ u i) (h' : ∀ i < a, b' i ≤ u' i) (he : colP a u b = colP a u' b') : ∀ i < a, u i = u' i ∧ b i = b' i := by
  intro i hi
  have m1 : ((i : ℤ), u i) ∈ colP a u b := mem_colP'.mpr ⟨hi, h i hi, le_rfl⟩
  have m2 : ((i : ℤ), b i) ∈ colP a u b := mem_colP'.mpr ⟨hi, le_rfl, h i hi⟩
  have m3 : ((i : ℤ), u' i) ∈ colP a u' b' := mem_colP'.mpr ⟨hi, h' i hi, le_rfl⟩
  have m4 : ((i : ℤ), b' i) ∈ colP a u' b' := mem_colP'.mpr ⟨hi, le_rfl, h' i hi⟩
  rw [he] at m1 m2; rw [← he] at m3 m4
  have := mem_colP'.mp m1; have := mem_colP'.mp m2; have := mem_colP'.mp m3; have := mem_colP'.mp m4
  omega

/-- the conditions for a piece of the family; the number of cells below row 0 in column `i` is at most `min i (a-i) (a-2-c)` -/
structure Cols (n a c : ℕ) (u b : ℕ → ℤ) : Prop where
  u0 : u 0 = 0
  b0 : b 0 = 0
  u1 : u (a - 1) = c
  b1 : b (a - 1) = c
  step : ∀ i, i + 1 < a → b (i + 1) ≤ u i ∧ u i ≤ u (i + 1)
  le : ∀ i < a, b i ≤ u i
  top : ∀ i < a, u i ≤ c
  low : ∀ i < a, -((min i (min (a - i) (a - 2 - c)) : ℕ) : ℤ) ≤ b i
  zero : c = 0 → ∀ i < a, -1 ≤ b i
  sum : ∑ i ∈ range a, (u i - b i + 1) = n

theorem Cols.std {n a c : ℕ} {u b : ℕ → ℤ} (h : Cols n a c u b) (ha : 3 ≤ a) : Std a c (colP a u b) where
  s := by have := mem_colP' (a := a) (u := u) (b := b) (i := 0) (r := 0); rw [Nat.cast_zero] at this; rw [this, h.u0, h.b0]; exact ⟨by omega, le_rfl, le_rfl⟩
  t := by
    have := mem_colP' (a := a) (u := u) (b := b) (i := a - 1) (r := c)
    rw [Nat.cast_sub (by omega), Nat.cast_one] at this; rw [this, h.u1, h.b1]; exact ⟨by omega, le_rfl, le_rfl⟩
  col := by intro p hp; obtain ⟨i, hi, h1, -⟩ := mem_colP.mp hp; omega
  col0 := by
    intro p hp h0; obtain ⟨i, hi, h1, h2⟩ := mem_colP.mp hp
    have : i = 0 := by omega
    subst this; rw [h.u0, h.b0] at h2; omega
  col1 := by
    intro p hp h0; obtain ⟨i, hi, h1, h2⟩ := mem_colP.mp hp
    have : i = a - 1 := by omega
    subst this; rw [h.u1, h.b1] at h2; omega
  far := by
    intro hc p hp q hq hpq
    obtain ⟨i, hi, h1, h2, h3⟩ := mem_colP.mp hp
    obtain ⟨j, hj, k1, k2, k3⟩ := mem_colP.mp hq
    have l1 := h.low i hi; have l2 := h.low j hj; have t1 := h.top i hi; have t2 := h.top j hj
    have z2 := fun h0 => h.zero h0 j hj
    have hz : i = 0 → p.2 = 0 := by rintro rfl; rw [h.u0] at h3; rw [h.b0] at h2; omega
    have hz' : j = a - 1 → q.2 = c := by rintro rfl; rw [h.u1] at k3; rw [h.b1] at k2; omega
    refine ⟨by omega, by omega, by omega, ?_⟩
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · have := hz h0
      rcases Nat.eq_zero_or_pos c with hc0 | hc0
      · have := z2 hc0; omega
      · omega
    · omega
  far' := by
    intro hc p hp
    obtain ⟨i, hi, h1, h2, h3⟩ := mem_colP.mp hp
    have l1 := h.low i hi; have t1 := h.top i hi
    omega

theorem Cols.connected {n a c : ℕ} {u b : ℕ → ℤ} (h : Cols n a c u b) (ha : 3 ≤ a) : Connected Adj4 (colP a u b) := by
  have hs := (h.std ha).s
  have key : ∀ i : ℕ, ∀ m : ℕ, ∀ r : ℤ, ((i : ℤ), r) ∈ colP a u b → (r - (if i = 0 then 0 else u (i - 1))).natAbs = m →
      Relation.ReflTransGen (fun x y => x ∈ colP a u b ∧ y ∈ colP a u b ∧ Adj4 x y) ((i : ℤ), r) (0, 0) := by
    intro i
    induction i with
    | zero =>
      intro m r hr _
      obtain ⟨_, h1, h2⟩ := mem_colP'.mp hr
      rw [h.b0] at h1; rw [h.u0] at h2
      have : r = 0 := by omega
      subst this; exact .refl
    | succ i ih =>
      intro m
      induction m with
      | zero =>
        intro r hr h0
        obtain ⟨h1, h2, h3⟩ := mem_colP'.mp hr
        have e : r = u i := by simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel] at h0; omega
        have hm : ((i : ℤ), r) ∈ colP a u b := mem_colP'.mpr ⟨by omega, by rw [e]; exact h.le i (by omega), by rw [e]⟩
        refine .head ⟨hr, hm, ?_⟩ (ih _ r hm rfl)
        rw [adj4_iff]; push_cast; simp
      | succ m ihm =>
        intro r hr h0
        obtain ⟨h1, h2, h3⟩ := mem_colP'.mp hr
        have hst := h.step i h1
        simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel] at h0 ihm
        rcases lt_trichotomy r (u i) with hh | hh | hh
        · have hm : (((i + 1 : ℕ) : ℤ), r + 1) ∈ colP a u b := mem_colP'.mpr ⟨h1, by omega, by omega⟩
          refine .head ⟨hr, hm, ?_⟩ (ihm _ hm (by omega))
          rw [adj4_iff]; simp
        · omega
        · have hm : (((i + 1 : ℕ) : ℤ), r - 1) ∈ colP a u b := mem_colP'.mpr ⟨h1, by omega, by omega⟩
          refine .head ⟨hr, hm, ?_⟩ (ihm _ hm (by omega))
          rw [adj4_iff]; simp
  have key' : ∀ p ∈ colP a u b, Relation.ReflTransGen (fun x y => x ∈ colP a u b ∧ y ∈ colP a u b ∧ Adj4 x y) p (0, 0) := by
    rintro ⟨x, r⟩ hp
    obtain ⟨i, hi, h1, _⟩ := mem_colP.mp hp
    simp only at h1; subst h1; exact key i _ r hp rfl
  refine ⟨⟨_, hs⟩, fun p hp q hq => (key' p hp).trans ?_⟩
  have hq' := key' q hq
  clear hq hp
  induction hq' using Relation.ReflTransGen.head_induction_on with
  | refl => exact .refl
  | head h _ ih => exact ih.tail ⟨h.2.1, h.1, adj4_symm h.2.2⟩

theorem Cols.poly {n a c : ℕ} {u b : ℕ → ℤ} (h : Cols n a c u b) (ha : 3 ≤ a) : IsPolyomino n (colP a u b) :=
  ⟨by have := card_colP h.le; rw [h.sum] at this; exact_mod_cast this, h.connected ha⟩

end Fences

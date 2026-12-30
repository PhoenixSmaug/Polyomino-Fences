import Fences.Ring

/-!
# Crossing numbers of closed chains of darts

A chain is a multiset of darts. `Wn M c` = signed number of crossings of the ray from `c` to the right with `M`.
* `Wn_jump`: the change of `Wn` at an edge.
* `Wn_area`: the sum of `Wn` over all cells is the signed area of the chain.
-/

namespace Fences
open Finset

/-- crossing number -/
def Wn (M : Multiset Dart) (c : Cell) : ℤ := (M.map fun d => cr d c).sum
/-- twice the signed area -/
def ar (M : Multiset Dart) : ℤ := (M.map fun d => det d.1 (dest d)).sum
/-- a chain without boundary -/
def Closed (M : Multiset Dart) : Prop := ∀ f : Cell → ℤ, (M.map fun d => f (dest d) - f d.1).sum = 0

theorem Closed.add {M M' : Multiset Dart} (h : Closed M) (h' : Closed M') : Closed (M + M') := by
  intro f; rw [Multiset.map_add, Multiset.sum_add, h f, h' f, add_zero]

theorem ar_add (M M' : Multiset Dart) : ar (M + M') = ar M + ar M' := by
  unfold ar; rw [Multiset.map_add, Multiset.sum_add]

theorem sum_ite_count (M : Multiset Dart) (e : Dart) : (M.map fun d => if d = e then (1 : ℤ) else 0).sum = M.count e := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.count_cons]
      by_cases h : a = e
      · subst h; simp; ring
      · rw [ite_eq_right h, ite_eq_right (fun h' => h h'.symm)]; simp

theorem Wn_jump {M : Multiset Dart} (h : Closed M) (e : Dart) : Wn M (lc e) - Wn M (rc e) = (M.count e : ℤ) - M.count (rev e) := by
  unfold Wn
  rw [← Multiset.sum_map_sub]
  simp only [cr_rev]
  rw [Multiset.sum_map_add, Multiset.sum_map_sub, sum_ite_count, sum_ite_count]
  have : (M.map fun d => if e.2 = 1 ∨ e.2 = 3 then (0 : ℤ) else (if e.2 = 2 then 1 else -1) *
      ((if (dest d).2 = e.1.2 ∧ min e.1.1 (dest e).1 < (dest d).1 then 1 else 0) - (if d.1.2 = e.1.2 ∧ min e.1.1 (dest e).1 < d.1.1 then 1 else 0))).sum = 0 := by
    by_cases h1 : e.2 = 1 ∨ e.2 = 3
    · simp [h1]
    · simp only [h1, ite_false]
      rw [Multiset.sum_map_mul_left, h fun c => if c.2 = e.1.2 ∧ min e.1.1 (dest e).1 < c.1 then 1 else 0, mul_zero]
  rw [this, add_zero]

theorem exists_bound (M : Multiset Dart) : ∃ B : ℤ, 0 < B ∧ ∀ d ∈ M, |d.1.1| < B ∧ |d.1.2| < B := by
  induction M using Multiset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | cons a s ih =>
      obtain ⟨B, h1, h2⟩ := ih
      refine ⟨max B (max |a.1.1| |a.1.2| + 1), by omega, fun d hd => ?_⟩
      rcases Multiset.mem_cons.mp hd with rfl | hd
      · omega
      · have := h2 d hd; omega

theorem Wn_far {M : Multiset Dart} (h : Closed M) {B : ℤ} (hB : ∀ d ∈ M, |d.1.1| < B ∧ |d.1.2| < B) {c : Cell} (hc : c ∉ box B) : Wn M c = 0 := by
  obtain ⟨x, y⟩ := c
  by_cases hx : x < -B
  · rw [← h fun v => if y < v.2 then 1 else 0]
    unfold Wn; congr 1
    refine Multiset.map_congr rfl fun d hd => ?_
    have := (hB d hd).1; rw [abs_lt] at this
    obtain ⟨⟨a, b⟩, k⟩ := d
    fin_cases k <;> simp [cr, dest, dir] at * <;> split_ifs <;> omega
  · rw [mem_box] at hc
    refine Multiset.sum_eq_zero fun z hz => ?_
    obtain ⟨d, hd, rfl⟩ := Multiset.mem_map.mp hz
    have := hB d hd; rw [abs_lt, abs_lt] at this
    unfold cr; split_ifs <;> simp only at * <;> omega

theorem cr_box {B : ℤ} {d : Dart} (hB : |d.1.1| < B ∧ |d.1.2| < B) :
    2 * ∑ c ∈ box B, cr d c = det d.1 (dest d) + (((dest d).1 * (dest d).2 + 2 * B * (dest d).2) - (d.1.1 * d.1.2 + 2 * B * d.1.2)) := by
  obtain ⟨⟨a, b⟩, k⟩ := d
  simp only [abs_lt] at hB
  fin_cases k
  · simp [cr, det, dest, dir]; ring
  · have : ∑ c ∈ box B, cr ((a, b), 1) c = a + B := by
      have e : ∀ c : Cell, cr ((a, b), 1) c = if c ∈ Icc (-B) (a - 1) ×ˢ ({b} : Finset ℤ) then 1 else if c ∈ box B then 0 else cr ((a, b), 1) c := by
        rintro ⟨x, y⟩
        have e1 : cr ((a, b), 1) (x, y) = if y = b ∧ x < a then 1 else 0 := by
          have e2 : cr ((a, b), 1) (x, y) = if b = y ∧ x < a then 1 else 0 := rfl
          rw [e2]; split_ifs <;> first | rfl | omega
        rw [e1]
        simp only [mem_product, mem_Icc, mem_singleton, mem_box]
        clear e1
        split_ifs <;> first | rfl | omega
      have s : Icc (-B) (a - 1) ×ˢ ({b} : Finset ℤ) ⊆ box B := by
        rintro ⟨x, y⟩ h; rw [mem_box]; simp only [mem_product, mem_Icc, mem_singleton] at *; omega
      rw [← Finset.sum_subset s]
      · rw [Finset.sum_congr rfl fun c hc => (e c).trans (ite_eq_left hc)]
        simp; omega
      · intro c h1 h2; rw [e, ite_eq_right h2, ite_eq_left h1]
    show 2 * ∑ c ∈ box B, cr ((a, b), 1) c = _
    rw [this]; simp [det, dest, dir]; ring
  · simp [cr, det, dest, dir]; ring
  · have : ∑ c ∈ box B, cr ((a, b), 3) c = -(a + B) := by
      have e : ∀ c : Cell, cr ((a, b), 3) c = if c ∈ Icc (-B) (a - 1) ×ˢ ({b - 1} : Finset ℤ) then -1 else if c ∈ box B then 0 else cr ((a, b), 3) c := by
        rintro ⟨x, y⟩
        have e1 : cr ((a, b), 3) (x, y) = if y = b - 1 ∧ x < a then -1 else 0 := by
          have e2 : cr ((a, b), 3) (x, y) = if b = y + 1 ∧ x < a then -1 else 0 := rfl
          rw [e2]; split_ifs <;> first | rfl | omega
        rw [e1]
        simp only [mem_product, mem_Icc, mem_singleton, mem_box]
        clear e1
        split_ifs <;> first | rfl | omega
      have s : Icc (-B) (a - 1) ×ˢ ({b - 1} : Finset ℤ) ⊆ box B := by
        rintro ⟨x, y⟩ h; rw [mem_box]; simp only [mem_product, mem_Icc, mem_singleton] at *; omega
      rw [← Finset.sum_subset s]
      · rw [Finset.sum_congr rfl fun c hc => (e c).trans (ite_eq_left hc)]
        simp; omega
      · intro c h1 h2; rw [e, ite_eq_right h2, ite_eq_left h1]
    show 2 * ∑ c ∈ box B, cr ((a, b), 3) c = _
    rw [this]; simp [det, dest, dir]; ring

theorem Wn_area {M : Multiset Dart} (h : Closed M) {B : ℤ} (hB : ∀ d ∈ M, |d.1.1| < B ∧ |d.1.2| < B) :
    2 * ∑ c ∈ box B, Wn M c = ar M := by
  have h1 : ∑ c ∈ box B, Wn M c = (M.map fun d => ∑ c ∈ box B, cr d c).sum := by
    clear h hB
    unfold Wn
    induction M using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp only [Multiset.map_cons, Multiset.sum_cons, Finset.sum_add_distrib, ih]
  rw [h1, ← Multiset.sum_map_mul_left, Multiset.map_congr rfl fun d hd => cr_box (hB d hd), Multiset.sum_map_add,
    h fun v => v.1 * v.2 + 2 * B * v.2, add_zero]; rfl

end Fences

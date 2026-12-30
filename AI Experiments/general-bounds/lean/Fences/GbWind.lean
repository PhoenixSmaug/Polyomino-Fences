import Fences.Ring
import Fences.FastMirror

/-!
# Winding numbers of closed lists of darts, with Green's formula
-/

namespace Fences
open Finset

theorem lsum_sub {α : Type} (f g : α → ℤ) (L : List α) : (L.map fun o => f o - g o).sum = (L.map f).sum - (L.map g).sum := by
  induction L with
  | nil => rfl
  | cons o L ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem lsum_add {α : Type} (f g : α → ℤ) (L : List α) : (L.map fun o => f o + g o).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => rfl
  | cons o L ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem lsum_mul {α : Type} (c : ℤ) (f : α → ℤ) (L : List α) : (L.map fun o => c * f o).sum = c * (L.map f).sum := by
  induction L with
  | nil => simp
  | cons o L ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem lsum_count (e : Dart) (L : List Dart) : (L.map fun d => if d = e then (1 : ℤ) else 0).sum = L.count e := by
  induction L with
  | nil => rfl
  | cons o L ih => simp only [List.map_cons, List.sum_cons, ih, List.count_cons, beq_iff_eq]; split_ifs <;> push_cast <;> ring

/-- every vertex is left as often as it is entered -/
def ClosedL (C : List Dart) : Prop := ∀ f : Cell → ℤ, (C.map fun d => f (dest d) - f d.1).sum = 0

/-- winding number of `C` around the cell `q` -/
def wd (C : List Dart) (q : Cell) : ℤ := (C.map fun d => cr d q).sum

variable {C : List Dart}

/-- the change of the winding number at an edge -/
theorem wd_jump (hC : ClosedL C) (e : Dart) : wd C (lc e) - wd C (rc e) = C.count e - C.count (rev e) := by
  unfold wd
  rw [← lsum_sub]
  simp only [cr_rev]
  rw [lsum_add, lsum_sub, lsum_count, lsum_count]
  have : (C.map fun d => (if e.2 = 1 ∨ e.2 = 3 then (0 : ℤ) else (if e.2 = 2 then 1 else -1) *
      ((if (dest d).2 = e.1.2 ∧ min e.1.1 (dest e).1 < (dest d).1 then 1 else 0) - (if d.1.2 = e.1.2 ∧ min e.1.1 (dest e).1 < d.1.1 then 1 else 0)))).sum = 0 := by
    split_ifs
    · simp
    all_goals rw [lsum_mul, hC fun c => if c.2 = e.1.2 ∧ min e.1.1 (dest e).1 < c.1 then 1 else 0, mul_zero]
  rw [this, add_zero]

/-- the winding number is 0 outside a rectangle that contains the list -/
theorem wd_support (hC : ClosedL C) {X0 X1 Y0 Y1 : ℤ}
    (hb : ∀ d ∈ C, (X0 ≤ d.1.1 ∧ d.1.1 ≤ X1 ∧ Y0 ≤ d.1.2 ∧ d.1.2 ≤ Y1) ∧ (Y0 ≤ (dest d).2 ∧ (dest d).2 ≤ Y1)) {q : Cell} (h : wd C q ≠ 0) :
    X0 ≤ q.1 ∧ q.1 < X1 ∧ Y0 ≤ q.2 ∧ q.2 < Y1 := by
  by_contra hq
  refine h ?_
  by_cases hx : q.1 < X0
  · rw [← hC fun p => if q.2 < p.2 then 1 else 0]
    unfold wd; congr 1; refine List.map_congr_left fun d hd => ?_
    have h1 := hb d hd
    obtain ⟨⟨x, y⟩, k⟩ := d; obtain ⟨u, v⟩ := q
    fin_cases k <;> simp [cr, dest, dir] at * <;> split_ifs <;> omega
  · refine List.sum_eq_zero fun x hx' => ?_
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx'
    have h1 := hb d hd
    obtain ⟨⟨x, y⟩, k⟩ := d; obtain ⟨u, v⟩ := q
    fin_cases k <;> simp [cr, dest, dir] at * <;> omega

theorem dd2_rev (d : Dart) : dd2 (rev d) = - dd2 d := by
  unfold dd2; rw [dest_rev]; show det (dest d) d.1 = _; rw [det_swap]

/-- **Green's formula** with multiplicities -/
theorem wd_green (hC : ClosedL C) (B : Finset Cell) (hB : ∀ q, wd C q ≠ 0 → q ∈ B) : (C.map dd2).sum = 2 * ∑ q ∈ B, wd C q := by
  classical
  let A : Finset Dart := (B ×ˢ univ).image fun e : Cell × Fin 4 => ldart e.1 e.2
  have memA : ∀ d, d ∈ A ↔ lc d ∈ B := by
    intro d; simp only [A, mem_image, mem_product, mem_univ, and_true]
    exact ⟨by rintro ⟨e, he, rfl⟩; rw [lc_ldart]; exact he, fun h => ⟨(lc d, d.2), h, ldart_lc d⟩⟩
  have h1 : ∑ d ∈ A, wd C (lc d) * dd2 d = 2 * ∑ q ∈ B, wd C q := by
    rw [Finset.sum_image]
    · rw [Finset.sum_product, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp only [lc_ldart]
      rw [← Finset.mul_sum, mul_comm]; congr 1
      obtain ⟨x, y⟩ := c; rw [Fin.sum_univ_four]; simp [dd2, ldart, off, dest, dir, det]; ring
    · rintro ⟨c, h⟩ _ ⟨c', h'⟩ _ e
      have e1 : h = h' := congrArg Prod.snd e
      have e2 := congrArg lc e
      simp only [lc_ldart] at e2; rw [e1, e2]
  let E0 := A ∪ C.toFinset
  let E := E0 ∪ E0.image rev
  have hE : ∀ d, d ∈ E → rev d ∈ E := by
    intro d hd
    rcases mem_union.mp hd with h | h
    · exact mem_union_right _ (mem_image_of_mem _ h)
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp h; rw [rev_rev]; exact mem_union_left _ hx
  have hr : ∀ f : Dart → ℤ, ∑ d ∈ E, f (rev d) = ∑ d ∈ E, f d := fun f =>
    Finset.sum_nbij' rev rev hE hE (fun d _ => rev_rev d) (fun d _ => rev_rev d) (fun _ _ => rfl)
  have h2 : ∑ d ∈ E, wd C (lc d) * dd2 d = 2 * ∑ q ∈ B, wd C q := by
    rw [← h1]; symm
    refine Finset.sum_subset (fun d hd => mem_union_left _ (mem_union_left _ hd)) fun d _ hd => ?_
    rw [memA] at hd
    have : wd C (lc d) = 0 := by by_contra h; exact hd (hB _ h)
    rw [this, zero_mul]
  have h3 : ∑ d ∈ E, wd C (rc d) * dd2 d = - ∑ d ∈ E, wd C (lc d) * dd2 d := by
    rw [← hr fun d => wd C (rc d) * dd2 d, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [rc_rev, dd2_rev]; ring
  have h4 : ∑ d ∈ E, (C.count d : ℤ) * dd2 d = (C.map dd2).sum := by
    rw [Finset.sum_list_map_count]
    symm
    simp only [nsmul_eq_mul]
    refine Finset.sum_subset (fun d hd => mem_union_left _ (mem_union_right _ hd)) fun d _ hd => ?_
    rw [List.mem_toFinset] at hd
    rw [List.count_eq_zero_of_not_mem hd]; simp
  have h5 : ∑ d ∈ E, (C.count (rev d) : ℤ) * dd2 d = - (C.map dd2).sum := by
    rw [← h4, ← hr fun d => (C.count (rev d) : ℤ) * dd2 d, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [rev_rev, dd2_rev]; ring
  have h6 : ∑ d ∈ E, wd C (lc d) * dd2 d - ∑ d ∈ E, wd C (rc d) * dd2 d =
      ∑ d ∈ E, (C.count d : ℤ) * dd2 d - ∑ d ∈ E, (C.count (rev d) : ℤ) * dd2 d := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← sub_mul, ← sub_mul, wd_jump hC]
  rw [h3, h4, h5, h2] at h6; linarith

end Fences

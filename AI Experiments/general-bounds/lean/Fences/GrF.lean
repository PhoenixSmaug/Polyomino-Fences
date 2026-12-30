import Fences.GrE

/-!
# The kept walk and the area identity
-/

namespace Fences
open Finset

variable {n N : ℕ} {P : ℕ → Finset Cell} {a : ℕ → Dart} {k : ℕ → ℕ} {s t : ℕ → ℕ}

/-- the darts between the loops -/
def Kp (N : ℕ) (P : ℕ → Finset Cell) (a : ℕ → Dart) (s t : ℕ → ℕ) : Finset Dart := Ch N P a (fun i => t i + 1) s

theorem mem_cov {y : Cell} : y ∈ cover ((range N).image P) ↔ ∃ m < N, y ∈ P m := by simp [cover]

theorem Cut.next_start (c : Cut N P a k s t) {i : ℕ} (hi : i < N) :
    (It (P ((i + 1) % N)) (a ((i + 1) % N)) (t ((i + 1) % N) + 1)).1 = (It (P i) (a i) (s i)).1 := by
  rw [It_start, ← c.link i hi, dest_rev]

theorem Cut.loop_Kp (c : Cut N P a k s t) (h : IsRing n N P a k) : ∃ u, Loop (cover ((range N).image P)) (Kp N P a s t).val u := by
  have hk : ∀ i < N, s i ≤ k i + 1 := fun i hi => by have := c.sk i hi; omega
  have hcl : Closed (Kp N P a s t).val := by
    refine h.closed_Ch hk (fun i hi => c.cross h hi) fun f => ?_
    rw [← sum_cyc N fun i => f (It (P i) (a i) (t i + 1)).1]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [c.next_start (mem_range.mp hi)]
  obtain ⟨u, hu⟩ := h.const_Ch hcl fun i hi => by
    have h1 := c.sk i hi
    show _ ∈ Kp N P a s t ↔ It (P ((i + 1) % N)) (a ((i + 1) % N)) 0 ∈ Kp N P a s t
    unfold Kp
    rw [h.mem_Ch hk hi le_rfl, h.mem_Ch hk (h.lt i) (Nat.zero_le _)]; omega
  refine ⟨u, hcl, Finset.nodup _, ?_, ?_, ?_⟩
  · intro d hd
    obtain ⟨m, hm, j, _, _, rfl⟩ := Fences.mem_Ch.mp (Finset.mem_val.mp hd)
    exact mem_cov.mpr ⟨m, hm, (h.bd hm j).1⟩
  · intro p hp
    obtain ⟨m, hm, hp⟩ := mem_cov.mp hp
    exact hu m hm p hp
  · refine h.diag_Ch fun x hx => ?_
    obtain ⟨m, hm, hx⟩ := mem_cov.mp hx
    refine ⟨m, hm, hx, fun y hy => mem_cov.mpr ⟨m, hm, hy⟩, fun _ => ⟨.inr ⟨by omega, ?_⟩, .inr (mem_cov.mpr ⟨_, h.lt m, c.lc_s h hm⟩)⟩⟩
    obtain ⟨i, hi, rfl⟩ := h.pred hm
    exact mem_cov.mpr ⟨i, hi, c.lc_t h hi⟩

/-- area of a dart -/
def dd (d : Dart) : ℤ := det d.1 (dest d)

theorem dd_rev (d : Dart) : dd (rev d) = - dd d := by
  unfold dd; rw [dest_rev]; show det (dest d) d.1 = _; rw [det_swap]

theorem opt_area' (Q : Finset Cell) (b : Dart) (l : ℕ) (hl : 1 ≤ l) :
    det (mid b) (mid (It Q b l)) + optd Q b l = 4 * ∑ j ∈ range (l + 1), dd (It Q b j) - 2 * dd b - 2 * dd (It Q b l) := by
  rw [opt_area Q b l hl]
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
  rw [Finset.sum_range_succ, Finset.sum_range_succ', ← It_start, Nat.sub_add_cancel hl, Nat.add_sub_cancel, ← Finset.mul_sum]
  simp only [dd, It_zero, mid, det, Prod.fst_add, Prod.snd_add]; ring

/-- `8 (area(K') + ∑ Δ)` is eight times the signed area of all facing parts -/
theorem IsRing.area (h : IsRing n N P a k) : ringArea8 N P a k = 4 * ∑ i ∈ range N, ∑ j ∈ range (k i + 1), dd (It (P i) (a i) j) := by
  have e : ∀ i ∈ range N, det (mid (a i)) (mid (a ((i + 1) % N))) + optd (P i) (a i) (k i) =
      4 * ∑ j ∈ range (k i + 1), dd (It (P i) (a i) j) + 2 * (dd (a ((i + 1) % N)) - dd (a i)) := by
    intro i hi; rw [mem_range] at hi
    have h1 := opt_area' (P i) (a i) (k i) (h.opt i hi).1.pos
    rw [← h.link i hi, mid_rev, dd_rev, h1]; ring
  unfold ringArea8
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_cyc N fun i => dd (a i)]; ring

theorem Cut.ar_Lp (c : Cut N P a k s t) (h : IsRing n N P a k) {i : ℕ} (hi : i < N) : ar (Lp N P a k s t i).val =
    ∑ j ∈ Ico (s i) (k i + 1), dd (It (P i) (a i) j) + ∑ j ∈ range (t ((i + 1) % N) + 1), dd (It (P ((i + 1) % N)) (a ((i + 1) % N)) j) := by
  have hne := h.ne hi
  unfold ar Lp
  rw [h.sum_Ch (c.hiL_le i) fun d => det d.1 (dest d), Finset.sum_eq_add_of_mem i ((i + 1) % N) (mem_range.mpr hi) (mem_range.mpr (h.lt i)) hne]
  · simp only [loL, hiL, hne.symm, ite_true, ite_false, Finset.range_eq_Ico]; rfl
  · rintro j _ ⟨h1, h2⟩
    simp [loL, hiL, h1, h2]

/-- **The area identity**: ring = kept walk + loops. -/
theorem Cut.area (c : Cut N P a k s t) (h : IsRing n N P a k) :
    ringArea8 N P a k = 4 * (ar (Kp N P a s t).val + ∑ i ∈ range N, ar (Lp N P a k s t i).val) := by
  have hk : ∀ i < N, s i ≤ k i + 1 := fun i hi => by have := c.sk i hi; omega
  rw [h.area, Finset.sum_congr rfl fun i hi => c.ar_Lp h (mem_range.mp hi), Finset.sum_add_distrib]
  have e1 : ar (Kp N P a s t).val = ∑ i ∈ range N, ∑ j ∈ Ico (t i + 1) (s i), dd (It (P i) (a i) j) := h.sum_Ch hk fun d => det d.1 (dest d)
  have e2 := sum_cyc N fun i => ∑ j ∈ range (t i + 1), dd (It (P i) (a i) j)
  rw [Finset.sum_sub_distrib, sub_eq_zero] at e2
  rw [e1, e2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  have h1 := c.cross h hi
  simp only [Finset.range_eq_Ico]
  rw [← Finset.sum_Ico_consecutive _ (Nat.zero_le (t i + 1)) (show t i + 1 ≤ k i + 1 by have := c.tk i hi; omega),
    ← Finset.sum_Ico_consecutive _ (show t i + 1 ≤ s i from h1) (hk i hi)]
  ring

end Fences

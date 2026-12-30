import Fences.GrA

/-!
# The cells inside a closed chain along `F`

`F` = finite set of cells, `M` = closed chain of boundary darts of `F` or darts between cells of `F`, with `F` on the right; the crossing number
is constant on `F`. Then the cells with a larger crossing number form a finite set `D` of free cells, closed under free steps, with `ar M ≤ 2 |D|`.
-/

namespace Fences
open Finset

structure Loop (F : Finset Cell) (M : Multiset Dart) (u : ℤ) : Prop where
  cl : Closed M
  nd : M.Nodup
  rc : ∀ d ∈ M, rc d ∈ F
  const : ∀ p ∈ F, Wn M p = u
  diag : ∀ d : Dart, Fences.rc d ∈ F → lc d ∉ F → quad (dest d) (d.2 + 3) ∉ F → (d ∈ M ↔ ((dest d, d.2 + 3) : Dart) ∈ M)

theorem count_ite {M : Multiset Dart} (h : M.Nodup) (d : Dart) : (M.count d : ℤ) = open Classical in if d ∈ M then 1 else 0 := by
  classical
  split_ifs with h1
  · rw [Multiset.count_eq_one_of_mem h h1]; rfl
  · rw [Multiset.count_eq_zero_of_notMem h1]; rfl

variable {F : Finset Cell} {M : Multiset Dart} {u : ℤ}

/-- the jump at a boundary edge of `F` -/
theorem Loop.jump (h : Loop F M u) {d : Dart} (h1 : Fences.rc d ∈ F) (h2 : lc d ∉ F) :
    Wn M (lc d) = u + open Classical in if d ∈ M then 1 else 0 := by
  have := Wn_jump h.cl d
  rw [count_ite h.nd, count_ite h.nd (rev d), h.const _ h1, ite_eq_right (c := rev d ∈ M) (fun h' => h2 (by have := h.rc _ h'; rwa [rc_rev] at this))] at this
  omega

theorem Loop.free4 (h : Loop F M u) {a b : Cell} (hab : Adj4 a b) (ha : a ∉ F) (hb : b ∉ F) : Wn M a = Wn M b := by
  obtain ⟨e, rfl, rfl⟩ := exists_dart hab
  have := Wn_jump h.cl e
  rw [Multiset.count_eq_zero_of_notMem (fun h' => hb (h.rc _ h')),
    Multiset.count_eq_zero_of_notMem (fun h' => ha (by have := h.rc _ h'; rwa [rc_rev] at this))] at this
  push_cast at this; omega

theorem Loop.free8 (h : Loop F M u) {a b : Cell} (hab : Adj8 a b) (ha : a ∉ F) (hb : b ∉ F) : Wn M a = Wn M b := by
  rcases adj8_iff.mp hab with hab | ⟨v, k, rfl, rfl⟩
  · exact h.free4 hab ha hb
  have a1 := adj4_quad v k; have a2 := adj4_quad v (k + 1)
  rw [fin_a] at a2
  by_cases h1 : quad v (k + 1) ∈ F
  · let d : Dart := (v - dir (k + 3), k + 3)
    have hd : dest d = v := by simp [d, dest]
    have hl : lc d = quad v k := by rw [lc_dest, hd]; show quad v (k + 3 + 1) = _; rw [fin_c]
    have hr : Fences.rc d = quad v (k + 1) := by
      rw [rc_dest, hd]; show quad v (k + 3 + 2) = _; congr 1; clear * -; revert k; decide
    have e3 : quad (dest d) (d.2 + 3) = quad v (k + 2) := by rw [hd]; show quad v (k + 3 + 3) = _; rw [fin_33]
    have hr2 : Fences.rc ((dest d, d.2 + 3) : Dart) = quad v (k + 1) := by
      rw [hd]; show quad v (k + 3 + 3 + 3) = _; congr 1; clear * -; revert k; decide
    have hl2 : lc ((dest d, d.2 + 3) : Dart) = quad v (k + 2) := e3
    have j1 := h.jump (d := d) (by rw [hr]; exact h1) (by rw [hl]; exact ha)
    have j2 := h.jump (d := (dest d, d.2 + 3)) (by rw [hr2]; exact h1) (by rw [hl2]; exact hb)
    have hh := h.diag d (by rw [hr]; exact h1) (by rw [hl]; exact ha) (by rw [e3]; exact hb)
    rw [hl] at j1; rw [hl2] at j2; rw [j1, j2]; simp only [hh]
  · exact (h.free4 a1 ha h1).trans (h.free4 a2 h1 hb)

theorem Loop.values (h : Loop F M u) (hF : F.Nonempty) (c : Cell) : Wn M c = u ∨ (c ∉ F ∧ Wn M c = u + 1) := by
  obtain ⟨p0, hp0⟩ := hF
  refine grid_induct (J := fun c => Wn M c = u ∨ (c ∉ F ∧ Wn M c = u + 1)) ?_ (a := p0) (.inl (h.const _ hp0)) c
  intro a b hab ih
  by_cases hb : b ∈ F
  · exact .inl (h.const _ hb)
  by_cases ha : a ∈ F
  · obtain ⟨e, rfl, rfl⟩ := exists_dart (adj4_symm hab)
    have := h.jump ha hb
    split_ifs at this
    · exact .inr ⟨hb, this⟩
    · left; omega
  · rw [← h.free4 hab ha hb]; exact ih.imp_right fun h => ⟨hb, h.2⟩

/-- **The cells inside.** -/
theorem Loop.inside (h : Loop F M u) (hF : F.Nonempty) : ∃ D : Finset Cell, (∀ c ∈ D, c ∉ F ∧ Wn M c = u + 1) ∧
    (∀ c ∈ D, ∀ c', Adj8 c c' → c' ∉ F → c' ∈ D) ∧
    (∀ c ∈ D, ∃ d ∈ M, lc d ∈ D ∧ Fences.rc d ∈ F ∧ Relation.ReflTransGen (fun a b => a ∈ D ∧ b ∈ D ∧ Adj8 a b) c (lc d)) ∧
    ar M ≤ 2 * D.card ∧ (0 < ar M → ar M = 2 * D.card ∧ ∀ c, Wn M c = u + 1 → c ∈ D) := by
  classical
  obtain ⟨B, hB0, hB⟩ := exists_bound M
  have harea := Wn_area h.cl hB
  have hv := h.values hF
  have hfar : ∀ c, c ∉ box B → Wn M c = 0 := fun c hc => Wn_far h.cl hB hc
  have hu : u = 0 ∨ u = -1 := by
    have h1 := hfar (B + 1, 0) (by rw [mem_box]; simp only; omega)
    rcases hv (B + 1, 0) with h2 | ⟨_, h2⟩ <;> omega
  rcases hu with rfl | rfl
  · let D := (box B).filter fun c => Wn M c = 0 + 1
    have hD : ∀ c, c ∈ D ↔ Wn M c = 0 + 1 := by
      intro c; simp only [D, mem_filter, and_iff_right_iff_imp]
      intro hc; by_contra hb; rw [hfar c hb] at hc; omega
    have hDF : ∀ c ∈ D, c ∉ F := fun c hc hcF => by
      have := h.const c hcF; rw [(hD c).mp hc] at this; omega
    have hsum : ar M = 2 * D.card := by
      rw [← harea]; congr 1
      rw [Finset.card_filter]; push_cast
      refine Finset.sum_congr rfl fun c _ => ?_
      rcases hv c with h1 | ⟨_, h1⟩ <;> rw [h1] <;> simp
    refine ⟨D, fun c hc => ⟨hDF c hc, (hD c).mp hc⟩, ?_, ?_, hsum.le, fun _ => ⟨hsum, fun c hc => (hD c).mpr hc⟩⟩
    · intro c hc c' hcc hc'
      rw [hD, ← h.free8 hcc (hDF c hc) hc']; exact (hD c).mp hc
    · intro c hc
      -- go to the right until the set ends
      have key : ∀ (n : ℕ) (c : Cell), c ∈ D → (B - c.1).toNat ≤ n → ∃ d ∈ M, lc d ∈ D ∧ Fences.rc d ∈ F ∧
          Relation.ReflTransGen (fun a b => a ∈ D ∧ b ∈ D ∧ Adj8 a b) c (lc d) := by
        intro n
        induction n with
        | zero =>
          intro c hc hn
          have hab : Adj4 c (c.1 + 1, c.2) := by rw [adj4_iff]; simp
          obtain ⟨e, h1, h2⟩ := exists_dart hab
          by_cases hb : (c.1 + 1, c.2) ∈ F
          · have := h.jump (d := e) (by rw [h2]; exact hb) (by rw [h1]; exact hDF c hc)
            rw [h1, (hD c).mp hc] at this
            refine ⟨e, ?_, by rw [h1]; exact hc, by rw [h2]; exact hb, by rw [h1]⟩
            by_contra he; rw [ite_eq_right he] at this; omega
          · have h3 : (c.1 + 1, c.2) ∈ D := by rw [hD, ← h.free4 hab (hDF c hc) hb]; exact (hD c).mp hc
            have := mem_box.mp (mem_filter.mp h3).1; simp only at this; omega
        | succ n ih =>
          intro c hc hn
          have hab : Adj4 c (c.1 + 1, c.2) := by rw [adj4_iff]; simp
          obtain ⟨e, h1, h2⟩ := exists_dart hab
          by_cases hb : (c.1 + 1, c.2) ∈ F
          · have := h.jump (d := e) (by rw [h2]; exact hb) (by rw [h1]; exact hDF c hc)
            rw [h1, (hD c).mp hc] at this
            refine ⟨e, ?_, by rw [h1]; exact hc, by rw [h2]; exact hb, by rw [h1]⟩
            by_contra he; rw [ite_eq_right he] at this; omega
          · have h3 : (c.1 + 1, c.2) ∈ D := by rw [hD, ← h.free4 hab (hDF c hc) hb]; exact (hD c).mp hc
            obtain ⟨d, d1, d2, d3, d4⟩ := ih _ h3 (by simp only; omega)
            exact ⟨d, d1, d2, d3, d4.head ⟨hc, h3, adj8_of_adj4 hab⟩⟩
      exact key _ c hc le_rfl
  · have hneg : ar M ≤ 0 := by
      rw [← harea]
      have : ∑ c ∈ box B, Wn M c ≤ 0 := Finset.sum_nonpos fun c _ => by
        rcases hv c with h1 | ⟨_, h1⟩ <;> omega
      omega
    exact ⟨∅, by simp, by simp, by simp, by simpa using hneg, fun h => absurd h (by omega)⟩

end Fences

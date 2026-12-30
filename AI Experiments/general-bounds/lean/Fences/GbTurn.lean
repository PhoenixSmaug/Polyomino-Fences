import Fences.GbCurve

/-!
# The winding numbers of the curve are 0 and -1

The curve `C` runs from the midpoint of `a` along the outer boundary of `P` to the midpoint of `b = It P a k` and returns through the centres of different
cells of `P`. Its winding number is 0 on the cells outside the filled piece (they are connected to infinity). Along the path through the centres the
values 0 and -1 are passed on from cell to cell, and since the path has no closed part, no other value can occur anywhere.
-/

namespace Fences
open Finset

/-! ### The outer boundary is closed under steps -/

theorem outer_nxt {P : Finset Cell} {d : Dart} (h : OuterBd P d) : OuterBd P (nxt P d) := by
  refine ⟨h.1.nxt, fun hh => h.2 ?_⟩
  by_cases e : lc (nxt P d) = lc d
  · rwa [e] at hh
  refine holes_step hh ?_ h.1.2
  have h1 : lc (nxt P d) = quad (dest d) (nxt P d).2 := rfl
  rw [lc_dest d] at e ⊢; rw [h1] at e ⊢
  generalize dest d = v at *
  generalize d.2 + 1 = k at *; generalize (nxt P d).2 = k' at *
  refine ⟨e, ?_⟩
  clear * -
  obtain ⟨x, y⟩ := v
  fin_cases k <;> fin_cases k' <;> simp [quad]

theorem outer_It {P : Finset Cell} {d : Dart} (h : OuterBd P d) (j : ℕ) : OuterBd P (It P d j) := by
  induction j with
  | zero => exact h
  | succ j ih => rw [It_succ]; exact outer_nxt ih

/-- a cell outside the filled piece -/
def Out (P : Finset Cell) (c : Cell) : Prop := c ∉ P ∧ c ∉ holes P

/-- the closed curve -/
def curve (P : Finset Cell) (a : Dart) (k : ℕ) (gs : List (Fin 4)) : List Dart :=
  bet P a k ++ gam (rc (It P a k)) ((It P a k).2 + 3) gs (a.2 + 1)

/-- `gs` is a path of different cells of `P` from the last cell to the first one -/
structure IsPath (P : Finset Cell) (a : Dart) (k : ℕ) (gs : List (Fin 4)) : Prop where
  sub : ∀ y ∈ cells (rc (It P a k)) gs, y ∈ P
  nodup : (cells (rc (It P a k)) gs).Nodup
  fin : fin (rc (It P a k)) gs = rc a

variable {P : Finset Cell} {a : Dart} {k : ℕ} {gs : List (Fin 4)}

theorem curve_closed (hp : IsPath P a k gs) : ClosedL (curve P a k gs) := by
  intro f
  unfold curve
  rw [List.map_append, List.sum_append, bet_sum, gam_sum, hp.fin, ← (mid_ce a).1, ← (mid_ce (It P a k)).2]; ring

theorem half_mem {d e : Dart} (he : e = h1 d ∨ e = h2 d) : e ∈ curve P a k gs ↔ e ∈ bet P a k := by
  unfold curve; rw [List.mem_append, or_iff_left_iff_imp]
  intro h; obtain ⟨y, _, l, h⟩ := mem_gam _ _ _ h
  exact absurd h (not_or.mpr ⟨(half_ne_sp he y l).1, (half_ne_sp he y l).2⟩)

theorem half_count (ho : IsOuterOpt P a k) {d e : Dart} (he : e = h1 d ∨ e = h2 d) : (curve P a k gs).count e = if e ∈ bet P a k then 1 else 0 := by
  have : e ∉ gam (rc (It P a k)) ((It P a k).2 + 3) gs (a.2 + 1) := by
    intro h; obtain ⟨y, _, l, h⟩ := mem_gam _ _ _ h
    exact absurd h (not_or.mpr ⟨(half_ne_sp he y l).1, (half_ne_sp he y l).2⟩)
  unfold curve; rw [List.count_append, List.count_eq_zero_of_not_mem this, add_zero]
  split_ifs with h
  · exact List.count_eq_one_of_mem (bet_nodup ho.1) h
  · exact List.count_eq_zero_of_not_mem h

theorem half_outer (ho : IsOuterOpt P a k) {d e : Dart} (he : e = h1 d ∨ e = h2 d) (h : e ∈ bet P a k) : OuterBd P d := by
  obtain ⟨j, _, h⟩ := mem_bet.mp h
  rcases he with rfl | rfl <;> rcases h with h | h
  · exact absurd h (h1_ne_h2 _ _)
  · rw [h1_inj h]; exact outer_It ho.2 _
  · rw [h2_inj h]; exact outer_It ho.2 _
  · exact absurd h.symm (h1_ne_h2 _ _)

theorem half_rev {d e : Dart} (he : e = h1 d ∨ e = h2 d) : rev e = h1 (rev d) ∨ rev e = h2 (rev d) := by
  rcases he with rfl | rfl
  · exact .inr (rev_h1 d)
  · exact .inl (rev_h2 d)

theorem half_par {d e : Dart} (he : e = h1 d ∨ e = h2 d) : par (lc e) = lc d ∧ par (rc e) = rc d := by
  rcases he with rfl | rfl
  · exact par_h1 d
  · exact par_h2 d

/-- the jump at a half of an edge -/
theorem half_jump (ho : IsOuterOpt P a k) (hp : IsPath P a k gs) {d e : Dart} (he : e = h1 d ∨ e = h2 d) :
    wd (curve P a k gs) (lc e) - wd (curve P a k gs) (rc e) = (if e ∈ bet P a k then 1 else 0) - (if rev e ∈ bet P a k then 1 else 0) := by
  rw [wd_jump (curve_closed hp), half_count ho he, half_count ho (half_rev he)]; push_cast; rfl

/-- darts of the curve inside a cell -/
theorem sp_mem {y : Cell} {l : Fin 4} (h : sp y l ∈ curve P a k gs ∨ rev (sp y l) ∈ curve P a k gs) :
    (sp y l ∈ gam (rc (It P a k)) ((It P a k).2 + 3) gs (a.2 + 1) ∨ rev (sp y l) ∈ gam (rc (It P a k)) ((It P a k).2 + 3) gs (a.2 + 1)) ∧
      y ∈ cells (rc (It P a k)) gs := by
  have nb : ∀ e, (∃ l, e = sp y l ∨ e = ins y l) → e ∈ curve P a k gs → e ∈ gam (rc (It P a k)) ((It P a k).2 + 3) gs (a.2 + 1) := by
    rintro e ⟨l, hl⟩ h
    rcases List.mem_append.mp h with h | h
    · exfalso
      obtain ⟨j, _, h⟩ := mem_bet.mp h
      have : ∃ d, e = h1 d ∨ e = h2 d := by rcases h with h | h; exacts [⟨_, .inr h⟩, ⟨_, .inl h⟩]
      obtain ⟨d, hd⟩ := this
      exact absurd hl (not_or.mpr (half_ne_sp hd y l))
    · exact h
  have h' : sp y l ∈ gam (rc (It P a k)) ((It P a k).2 + 3) gs (a.2 + 1) ∨ rev (sp y l) ∈ gam (rc (It P a k)) ((It P a k).2 + 3) gs (a.2 + 1) :=
    h.imp (nb _ ⟨_, .inl rfl⟩) (nb _ ⟨_, .inr (rev_sp y l)⟩)
  refine ⟨h', ?_⟩
  rcases h' with h | h
  · obtain ⟨z, hz, m, h | h⟩ := mem_gam _ _ _ h
    · have := congrArg (fun e => par (lc e)) h; simp only [(par_sp _ _).1] at this; exact this ▸ hz
    · have := congrArg (fun e => par (lc e)) h; simp only [(par_sp _ _).1, (par_ins _ _).1] at this; exact this ▸ hz
  · rw [rev_sp] at h
    obtain ⟨z, hz, m, h | h⟩ := mem_gam _ _ _ h
    · have := congrArg (fun e => par (lc e)) h; simp only [(par_sp _ _).1, (par_ins _ _).1] at this; exact this ▸ hz
    · have := congrArg (fun e => par (lc e)) h; simp only [(par_ins _ _).1] at this; exact this ▸ hz

/-- inside a cell the winding number changes only at the curve -/
theorem sp_jump (hp : IsPath P a k gs) {y : Cell} {l : Fin 4} (h : ¬ (sp y l ∈ curve P a k gs ∨ rev (sp y l) ∈ curve P a k gs)) :
    wd (curve P a k gs) (lc (sp y l)) = wd (curve P a k gs) (rc (sp y l)) := by
  have := wd_jump (curve_closed hp) (sp y l)
  rw [not_or] at h
  rw [List.count_eq_zero_of_not_mem h.1, List.count_eq_zero_of_not_mem h.2] at this
  push_cast at this; linarith

/-- the winding number is constant on a cell that the curve does not enter -/
theorem cell_const (hp : IsPath P a k gs) {y : Cell} (hy : y ∉ P) {q q' : Cell} (h : par q = y) (h' : par q' = y) :
    wd (curve P a k gs) q = wd (curve P a k gs) q' := by
  have key : ∀ l : Fin 4, wd (curve P a k gs) (quad (ce y) l) = wd (curve P a k gs) (quad (ce y) (l + 3)) := fun l =>
    sp_jump hp (y := y) (l := l) fun h => hy (hp.sub y (sp_mem h).2)
  have all : ∀ i, wd (curve P a k gs) (quad (ce y) i) = wd (curve P a k gs) (quad (ce y) 0) := by
    have k3 := key 3; have k2 := key 2; have k1 := key 1; have k0 := key 0
    change _ = wd _ (quad (ce y) 2) at k3; change _ = wd _ (quad (ce y) 1) at k2; change _ = wd _ (quad (ce y) 0) at k1
    intro i; fin_cases i
    · rfl
    · exact k1
    · exact k2.trans k1
    · exact k3.trans (k2.trans k1)
  obtain ⟨i, hi⟩ := quarter q; obtain ⟨j, hj⟩ := quarter q'
  rw [h] at hi; rw [h'] at hj; rw [hi, hj, all i, all j]

end Fences

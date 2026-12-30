import Fences.Gd4

/-!
# The rays lemma (Lemma 2.6)

`P` is refined three times, so that a row of cells can be attached at the middle of an edge without touching anything else. A path of cells leads from the left
edge `a` around the piece to the right edge `b`. The last cell closes a ring; the total turning of its outer boundary is -4, which gives the turning from `a` to `b`.
-/

namespace Fences
open Finset

/-- **closing**: the edges `a` and `b` are opposite sides of the same free cell -/
theorem Arc.close {P : Finset Cell} {a b : Dart} {s : ℤ} {M : Set Dart} (H : Arc P a b s M) (hl : lc a = lc b) (h2 : b.2 = a.2 + 2)
    (f1 : lc a + dir a.2 ∉ P) (f2 : lc a + dir (a.2 + 2) ∉ P) {w : Dart} (hw : w ∈ M) (ho' : OuterBd (insert (lc a) P) w) : s = -6 := by
  obtain ⟨hP, k, ho, hb, hs, hM⟩ := H
  set z := lc a with hz
  have hl' : lc a = lc b := hl
  have hzP : z ∉ P := ho.bd.2
  let P' := insert z P
  let x : Dart := rdart z (a.2 + 3)
  have hbP : Bd P b := hb ▸ ho.bd.It k
  have hdx : dest x = dest a := by
    show dest (rdart (lc a) (a.2 + 3)) = _
    clear * -; obtain ⟨⟨x, y⟩, h⟩ := a; fin_cases h <;> simp [rdart, ldart, off, rev, dest, dir, lc, quad] <;> ring_nf
  have hxb : x = (b.1, b.2 + 1) := by
    have : a = ldart (lc b) (b.2 + 2) := by rw [← hl', h2, fin_d]; exact (ldart_lc a).symm
    show rdart (lc a) (a.2 + 3) = _
    have e : a.2 + 3 = b.2 + 1 := by rw [h2]; exact (fin_b a.2).symm
    rw [hl', e]
    clear * -; obtain ⟨⟨x, y⟩, h⟩ := b; fin_cases h <;> simp [rdart, ldart, off, rev, dest, dir, lc, quad] <;> ring_nf <;> simp
  have hk2 : 2 ≤ k := by
    by_contra h
    obtain rfl : k = 1 := by have := ho.pos; omega
    have e1 : b.1 = dest a := by rw [← hb]; rfl
    have e2 : dest x = x.1 := by rw [hdx, hxb, e1]
    exact add_dir_ne _ _ e2
  have hla : ∀ j, 1 ≤ j → j < k → lc (It P a j) ≠ z := by
    intro j hj1 hj2 e
    refine ho.ne j hj1 hj2.le (dart_of_lc (ho.bd.It j).1 e f1 f2 fun e2 => ?_)
    have : It P a j = It P a k := by rw [hb]; exact dart_eq_lc (e.trans hl) (e2.trans h2.symm)
    exact absurd (It_inj_gr ho hj2.le le_rfl this) (by omega)
  have s2 : nxt P' x = nxt P a ∧ tn P' x = tn P a + 1 := by
    have q3 : quad (dest a) (a.2 + 3) = rc a + dir a.2 := by
      clear * -; obtain ⟨⟨x, y⟩, h⟩ := a; fin_cases h <;> simp [rc, quad, dest, dir] <;> ring
    have q0 : quad (dest a) a.2 = z + dir a.2 := by
      show _ = lc a + _
      clear * -; obtain ⟨⟨x, y⟩, h⟩ := a; fin_cases h <;> simp [lc, quad, dest, dir] <;> ring
    have m1 : rc a ∈ P' := mem_insert_of_mem ho.bd.1
    have m2 : rc a + dir a.2 ∈ P' ↔ rc a + dir a.2 ∈ P := by
      rw [mem_insert, or_iff_right]; intro e
      rw [hz, lc_eq] at e
      exact dir_ne' a.2 (add_left_cancel e)
    constructor
    · unfold nxt nd; rw [hdx, rdart_dir, fin_33, fin_c, ← rc_dest, q3, q0]; simp only [m1, m2, f1, not_true_eq_false, not_false_eq_true, ite_false, ite_true]
    · unfold tn; rw [hdx, rdart_dir, fin_33, ← rc_dest, q3, q0]; simp only [m1, m2, f1, not_true_eq_false, not_false_eq_true, ite_false, ite_true]
      split_ifs <;> rfl
  have it : ∀ j, 1 ≤ j → j < k → It P' x j = It P a j := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => intro _; rw [It_succ, It_succ, It_zero, It_zero, s2.1]
    | succ j hj ih =>
      intro hjk
      rw [It_succ, ih (by omega), It_succ]
      exact (nxt_ins (by rw [← It_succ]; exact hla (j + 1) (by omega) hjk)).1
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  have hbn : nxt P (It P a (n + 1)) = b := by rw [← It_succ]; exact hb
  have s3 := nxt_ins2 (P := P) (c := z) (d := It P a (n + 1)) (by rw [hbn]; exact hl.symm) (hla _ (by omega) (by omega)) (by
    rw [hbn, h2, fin_b]
    have e : b.1 = dest (It P a (n + 1)) := by rw [← hbn]; rfl
    have : quad b.1 (a.2 + 3) = z + dir a.2 := by
      have e2 : a.2 = b.2 + 2 := by rw [h2, fin_d]
      rw [hz, hl', e2]
      clear * -; obtain ⟨⟨x, y⟩, h⟩ := b; fin_cases h <;> simp [lc, quad, dir] <;> ring
    rw [← e, this]; exact f1)
  have hper : IsPer P' x (n + 2) := by
    refine ⟨by omega, ?_, fun j h1 h2 e => ?_⟩
    · rw [It_succ, it (n + 1) (by omega) (by omega), s3.1, hbn, hxb]
      have : dest (It P a (n + 1)) = b.1 := by rw [← hbn]; rfl
      rw [this]
    · rw [it j h1 h2] at e
      have := (ho.bd.It j).1; rw [e, rc_rdart] at this; exact hzP this
  have hP' : Connected Adj4 P' := connected_insert hP ho.bd.1 (adj4_rl a)
  have hox : OuterBd P' x := by
    obtain ⟨i, h1, h3, h4⟩ := hM w hw
    have := outer_It ho' (n + 2 - i)
    rw [← h4, ← it i h1 h3, ← It_add, Nat.add_sub_cancel' h3.le, hper.ret] at this
    exact this
  have hsum := hper.sum hP' hox (tn P')
  rw [outer_turning hP', sum_range_succ, sum_range_succ', it (n + 1) (by omega) (by omega), s3.2, It_zero, s2.2] at hsum
  rw [sum_range_succ, sum_range_succ', It_zero] at hs
  have e : ∀ j ∈ range n, tn P' (It P' x (j + 1)) = tn P (It P a (j + 1)) := by
    intro j hj; rw [mem_range] at hj
    rw [it (j + 1) (by omega) (by omega)]
    exact (nxt_ins (by rw [← It_succ]; exact hla (j + 1 + 1) (by omega) (by omega))).2
  rw [Finset.sum_congr rfl e] at hsum
  linarith

/-! ### Refinement -/

def up (c : Cell) : Cell := (c.1 / 3, c.2 / 3)
def thr (P : Finset Cell) : Finset Cell := P.biUnion fun c => (Icc (3 * c.1) (3 * c.1 + 2)) ×ˢ (Icc (3 * c.2) (3 * c.2 + 2))
theorem mem_thr {P : Finset Cell} {c : Cell} : c ∈ thr P ↔ up c ∈ P := by
  obtain ⟨x, y⟩ := c
  simp only [thr, mem_biUnion, mem_product, mem_Icc, up]
  constructor
  · rintro ⟨⟨u, v⟩, h, h1, h2⟩; simp only at h1 h2
    have e1 : x / 3 = u := by omega
    have e2 : y / 3 = v := by omega
    rw [e1, e2]; exact h
  · intro h; exact ⟨_, h, by simp only; omega, by simp only; omega⟩

theorem thr_connected {P : Finset Cell} (hP : Connected Adj4 P) : Connected Adj4 (thr P) := by
  let r : Cell → Cell → Prop := fun a b => a ∈ thr P ∧ b ∈ thr P ∧ Adj4 a b
  let ct : Cell → Cell := fun p => (3 * p.1 + 1, 3 * p.2 + 1)
  have sy : ∀ a b, r a b → r b a := fun a b h => ⟨h.2.1, h.1, adj4_symm h.2.2⟩
  have st : ∀ a b, up a ∈ P → up b ∈ P → (a = b ∨ Adj4 a b) → Relation.ReflTransGen r a b := by
    rintro a b h1 h2 (rfl | h)
    · exact .refl
    · exact .single ⟨mem_thr.mpr h1, mem_thr.mpr h2, h⟩
  have toC : ∀ c, up c ∈ P → Relation.ReflTransGen r c (ct (up c)) := by
    rintro ⟨x, y⟩ h
    refine (st (x, y) (x, 3 * (y / 3) + 1) h ?_ ?_).trans (st _ _ ?_ ?_ ?_)
    · have : up (x, 3 * (y / 3) + 1) = up (x, y) := by simp only [up, Prod.mk.injEq, true_and]; omega
      rw [this]; exact h
    · rw [adj4_iff]; simp only [Prod.mk.injEq, true_and, and_true]; omega
    · have : up (x, 3 * (y / 3) + 1) = up (x, y) := by simp only [up, Prod.mk.injEq, true_and]; omega
      rw [this]; exact h
    · have : up (ct (up (x, y))) = up (x, y) := by simp only [up, ct, Prod.mk.injEq]; omega
      rw [this]; exact h
    · rw [adj4_iff]; simp only [up, ct, Prod.mk.injEq, true_and, and_true]; omega
  have cc : ∀ p q, p ∈ P → q ∈ P → Adj4 p q → Relation.ReflTransGen r (ct p) (ct q) := by
    rintro ⟨x, y⟩ ⟨u, v⟩ h1 h2 h
    have key : ∀ d : Cell, (d = (1, 0) ∨ d = (0, 1) ∨ d = (-1, 0) ∨ d = (0, -1)) → (u, v) = (x + d.1, y + d.2) → Relation.ReflTransGen r (ct (x, y)) (ct (u, v)) := by
      rintro d hd e
      have e1 : up (3 * x + 1 + d.1, 3 * y + 1 + d.2) = (x, y) := by
        rcases hd with rfl | rfl | rfl | rfl <;> simp only [up, Prod.mk.injEq] <;> omega
      have e2 : up (3 * x + 1 + 2 * d.1, 3 * y + 1 + 2 * d.2) = (u, v) := by
        rw [e]; rcases hd with rfl | rfl | rfl | rfl <;> simp only [up, Prod.mk.injEq] <;> omega
      have e0 : up (ct (x, y)) = (x, y) := by simp only [up, ct, Prod.mk.injEq]; omega
      have e3 : up (ct (u, v)) = (u, v) := by simp only [up, ct, Prod.mk.injEq]; omega
      have hd' : ∀ m n : ℤ, Adj4 (m, n) (m + d.1, n + d.2) := by
        intro m n; rw [adj4_iff]; rcases hd with rfl | rfl | rfl | rfl <;> simp
      refine ((st _ _ (by rw [e0]; exact h1) (by rw [e1]; exact h1) (.inr (hd' _ _))).trans (st _ _ (by rw [e1]; exact h1) (by rw [e2]; exact h2) (.inr ?_))).trans (st _ _ (by rw [e2]; exact h2) (by rw [e3]; exact h2) (.inr ?_))
      · have := hd' (3 * x + 1 + d.1) (3 * y + 1 + d.2)
        convert this using 2 <;> ring
      · have := hd' (3 * x + 1 + 2 * d.1) (3 * y + 1 + 2 * d.2)
        rw [Prod.mk.injEq] at e
        convert this using 2 <;> simp only [e.1, e.2] <;> ring
    rw [adj4_iff] at h; simp only [Prod.mk.injEq] at h
    rcases h with h | h | h | h
    · exact key (1, 0) (by simp) (by ext <;> simp <;> omega)
    · exact key (-1, 0) (by simp) (by ext <;> simp <;> omega)
    · exact key (0, 1) (by simp) (by ext <;> simp <;> omega)
    · exact key (0, -1) (by simp) (by ext <;> simp <;> omega)
  constructor
  · obtain ⟨p, hp⟩ := hP.1
    exact ⟨ct p, mem_thr.mpr (by have : up (ct p) = p := by { ext <;> simp only [up, ct] <;> omega }
                                 rw [this]; exact hp)⟩
  · intro p hp q hq
    have h1 := mem_thr.mp hp; have h2 := mem_thr.mp hq
    refine (toC p h1).trans (Relation.ReflTransGen.trans ?_ (rtg_symm sy (toC q h2)))
    have := hP.2 _ h1 _ h2
    clear h2 hq
    generalize up q = q' at *
    induction this with
    | refl => exact .refl
    | tail _ hs ih => exact ih.trans (cc _ _ hs.1 hs.2.1 hs.2.2)

/-- the three parts of an edge -/
def sub (i : ℤ) (d : Dart) : Dart := ((3 * d.1.1 + i * (dir d.2).1, 3 * d.1.2 + i * (dir d.2).2), d.2)
theorem up_sub {i : ℤ} (h0 : 0 ≤ i) (h2 : i ≤ 2) (d : Dart) : up (rc (sub i d)) = rc d ∧ up (lc (sub i d)) = lc d := by
  obtain ⟨⟨x, y⟩, h⟩ := d
  fin_cases h <;> simp [sub, up, rc, lc, quad, dir] <;> omega

theorem nxt_mid {P : Finset Cell} {d : Dart} (hd : Bd P d) {i : ℤ} (h0 : 0 ≤ i) (h1 : i ≤ 1) : nxt (thr P) (sub i d) = sub (i + 1) d ∧ tn (thr P) (sub i d) = 0 := by
  have hv : dest (sub i d) = (sub (i + 1) d).1 := by ext <;> simp [sub, dest] <;> ring
  have e1 : quad (dest (sub i d)) (d.2 + 3) ∈ thr P := by
    rw [hv, mem_thr]; show up (rc (sub (i + 1) d)) ∈ P; rw [(up_sub (by omega) (by omega) d).1]; exact hd.1
  have e2 : quad (dest (sub i d)) d.2 ∉ thr P := by
    rw [hv, mem_thr]; show up (lc (sub (i + 1) d)) ∉ P; rw [(up_sub (by omega) (by omega) d).2]; exact hd.2
  have e3 : (sub i d).2 = d.2 := rfl
  constructor
  · unfold nxt nd; rw [e3, ite_eq_right (not_not.mpr e1), ite_eq_left e2, hv]; rfl
  · unfold tn; rw [e3, ite_eq_right (not_not.mpr e1), ite_eq_left e2]

theorem nxt_end (P : Finset Cell) (d : Dart) : nxt (thr P) (sub 2 d) = sub 0 (nxt P d) ∧ tn (thr P) (sub 2 d) = tn P d := by
  have hv : dest (sub 2 d) = (3 * (dest d).1, 3 * (dest d).2) := by ext <;> simp [sub, dest] <;> ring
  have q : ∀ k, quad (dest (sub 2 d)) k ∈ thr P ↔ quad (dest d) k ∈ P := by
    intro k; rw [hv, mem_thr]
    have : up (quad (3 * (dest d).1, 3 * (dest d).2) k) = quad (dest d) k := by
      generalize dest d = v; obtain ⟨x, y⟩ := v
      fin_cases k <;> simp [up, quad] <;> omega
    rw [this]
  have e3 : (sub 2 d).2 = d.2 := rfl
  constructor
  · unfold nxt nd; simp only [q, e3]; ext
    · rw [hv]; simp [sub]
    · rw [hv]; simp [sub]
    · rfl
  · unfold tn; simp only [q, e3]

theorem It_thr {P : Finset Cell} {a : Dart} (ha : Bd P a) (k : ℕ) : It (thr P) (sub 1 a) (3 * k) = sub 1 (It P a k) ∧
    It (thr P) (sub 1 a) (3 * k + 1) = sub 2 (It P a k) ∧ It (thr P) (sub 1 a) (3 * k + 2) = sub 0 (It P a (k + 1)) ∧
    ∑ j ∈ range (3 * k), tn (thr P) (It (thr P) (sub 1 a) j) = ∑ j ∈ range k, tn P (It P a j) := by
  have step : ∀ k, It (thr P) (sub 1 a) (3 * k) = sub 1 (It P a k) → It (thr P) (sub 1 a) (3 * k + 1) = sub 2 (It P a k) ∧
      It (thr P) (sub 1 a) (3 * k + 2) = sub 0 (It P a (k + 1)) := by
    intro k h
    have h1 : It (thr P) (sub 1 a) (3 * k + 1) = sub 2 (It P a k) := by rw [It_succ, h]; exact (nxt_mid (ha.It k) (by omega) (by omega)).1
    exact ⟨h1, by rw [It_succ, h1, (nxt_end _ _).1, It_succ]⟩
  induction k with
  | zero => exact ⟨rfl, (step 0 rfl).1, (step 0 rfl).2, by simp⟩
  | succ k ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    have h5 : It (thr P) (sub 1 a) (3 * (k + 1)) = sub 1 (It P a (k + 1)) := by
      rw [show 3 * (k + 1) = 3 * k + 2 + 1 by ring, It_succ, h3]; exact (nxt_mid (ha.It _) (by omega) (by omega)).1
    refine ⟨h5, (step _ h5).1, (step _ h5).2, ?_⟩
    rw [show 3 * (k + 1) = 3 * k + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, sum_range_succ, h4, sum_range_succ, h1, h2, h3,
      (nxt_mid (ha.It _) (by omega) (by omega)).2, (nxt_end _ _).2, (nxt_mid (ha.It _) (by omega) (by omega)).2]; ring

theorem sub_inj {i j : ℤ} {d e : Dart} (h0 : 0 ≤ i) (h1 : i ≤ 2) (h2 : 0 ≤ j) (h3 : j ≤ 2) (h : sub i d = sub j e) : i = j ∧ d = e := by
  have h4 : (sub i d).2 = (sub j e).2 := by rw [h]
  change d.2 = e.2 at h4
  have h5 := congrArg (fun d => (Prod.fst d).1) h; have h6 := congrArg (fun d => (Prod.fst d).2) h
  obtain ⟨⟨x, y⟩, g⟩ := d; obtain ⟨⟨u, v⟩, g'⟩ := e
  simp only at h4; subst h4
  simp only [sub] at h5 h6
  have : i = j ∧ x = u ∧ y = v := by fin_cases g <;> simp [dir] at h5 h6 <;> omega
  obtain ⟨rfl, rfl, rfl⟩ := this; exact ⟨rfl, rfl⟩

theorem arc_thr {P : Finset Cell} {a : Dart} {k : ℕ} (hP : Connected Adj4 P) (ho : IsOpt P a k) :
    Arc (thr P) (sub 1 a) (sub 1 (It P a k)) (∑ j ∈ range k, tn P (It P a j)) ∅ := by
  refine ⟨thr_connected hP, 3 * k, ⟨⟨?_, ?_⟩, by have := ho.pos; omega, ?_⟩, (It_thr ho.bd k).1, (It_thr ho.bd k).2.2.2, by simp⟩
  · rw [mem_thr, (up_sub (by omega) (by omega) a).1]; exact ho.bd.1
  · rw [mem_thr, (up_sub (by omega) (by omega) a).2]; exact ho.bd.2
  · intro j h1 h2 e
    obtain ⟨t1, t2, t3, _⟩ := It_thr ho.bd (j / 3)
    have : j = 3 * (j / 3) ∨ j = 3 * (j / 3) + 1 ∨ j = 3 * (j / 3) + 2 := by omega
    rcases this with h | h | h
    · rw [h, t1] at e; exact ho.ne (j / 3) (by omega) (by omega) (sub_inj (by omega) (by omega) (by omega) (by omega) e).2
    · rw [h, t2] at e; exact absurd (sub_inj (by omega) (by omega) (by omega) (by omega) e).1 (by omega)
    · rw [h, t3] at e; exact absurd (sub_inj (by omega) (by omega) (by omega) (by omega) e).1 (by omega)

end Fences

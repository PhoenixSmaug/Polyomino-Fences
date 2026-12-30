import Fences.Gd3

/-!
# Arcs of the boundary while cells are attached

`Arc P a b s M`: the walk along `P` from `a` reaches `b` before it returns to `a`, the turns in between have the sum `s`, and all darts of `M` are visited in between.
Attaching a cell at `a` does not change `s`.
-/

namespace Fences
open Finset

theorem dir_ne : ∀ g : Fin 4, dir g ≠ 0 := by decide
theorem dir_ne' : ∀ h : Fin 4, dir h ≠ dir (h + 1) := by decide
theorem fin_23 : ∀ h : Fin 4, h + 2 + 3 = h + 1 := by decide
theorem fin_3ne : ∀ h : Fin 4, h + 3 ≠ h := by decide
theorem add_dir_ne (x : Cell) (g : Fin 4) : x + dir g ≠ x := fun e => dir_ne g (by simpa using e)
theorem quad_inj (v : Cell) (i j : Fin 4) (h : quad v i = quad v j) : i = j := by
  obtain ⟨x, y⟩ := v
  fin_cases i <;> fin_cases j <;> simp [quad] at h ⊢ <;> omega

def Arc (P : Finset Cell) (a b : Dart) (s : ℤ) (M : Set Dart) : Prop :=
  Connected Adj4 P ∧ ∃ k, IsOpt P a k ∧ It P a k = b ∧ ∑ j ∈ range k, tn P (It P a j) = s ∧ ∀ w ∈ M, ∃ i, 1 ≤ i ∧ i < k ∧ It P a i = w

theorem connected_insert {P : Finset Cell} (hP : Connected Adj4 P) {c p : Cell} (hp : p ∈ P) (h : Adj4 p c) : Connected Adj4 (insert c P) := by
  have up : ∀ x ∈ P, ∀ y ∈ P, Relation.ReflTransGen (fun a b => a ∈ insert c P ∧ b ∈ insert c P ∧ Adj4 a b) x y := fun x hx y hy =>
    rtg_mono (fun a b h => ⟨mem_insert_of_mem h.1, mem_insert_of_mem h.2.1, h.2.2⟩) (hP.2 x hx y hy)
  have e1 : (fun a b => a ∈ insert c P ∧ b ∈ insert c P ∧ Adj4 a b) p c := ⟨mem_insert_of_mem hp, mem_insert_self _ _, h⟩
  have e2 : (fun a b => a ∈ insert c P ∧ b ∈ insert c P ∧ Adj4 a b) c p := ⟨mem_insert_self _ _, mem_insert_of_mem hp, adj4_symm h⟩
  refine ⟨⟨c, mem_insert_self _ _⟩, fun x hx y hy => ?_⟩
  rcases mem_insert.mp hx with hx | hx <;> rcases mem_insert.mp hy with hy | hy
  · rw [hx, hy]
  · rw [hx]; exact (up p hp y hy).head e2
  · rw [hy]; exact (up x hx p hp).tail e1
  · exact up x hx y hy

/-! ### One step after the attachment of the cell `c` -/

theorem nxt_ins {P : Finset Cell} {c : Cell} {d : Dart} (h2 : lc (nxt P d) ≠ c) : nxt (insert c P) d = nxt P d ∧ tn (insert c P) d = tn P d := by
  unfold nxt nd tn lc at *; simp only at *
  simp only [mem_insert, not_or]
  split_ifs at h2 ⊢ <;> simp_all

theorem nxt_ins2 {P : Finset Cell} {c : Cell} {d : Dart} (h : lc (nxt P d) = c) (hd : lc d ≠ c) (h2 : quad (dest d) ((nxt P d).2 + 1) ∉ P) :
    nxt (insert c P) d = (dest d, (nxt P d).2 + 1) ∧ tn (insert c P) d = tn P d + 1 := by
  subst h
  have qi := quad_inj (dest d)
  rw [lc_dest] at hd
  have f1 := fin_c d.2; have g1 := fin_3ne d.2
  unfold nxt nd tn lc at *; simp only at *
  simp only [mem_insert]
  by_cases a : quad (dest d) (d.2 + 3) ∈ P
  · by_cases b : quad (dest d) d.2 ∈ P
    · simp [a, b] at hd
    · simp [a, b]
  · simp only [a, not_false_eq_true, ite_true] at *
    rw [f1] at h2 ⊢
    have : quad (dest d) d.2 ≠ quad (dest d) (d.2 + 3) := fun e => g1 (qi _ _ e).symm
    simp [h2, this]

/-! ### Darts by cell and direction -/

theorem lc_rdart (c : Cell) (h : Fin 4) : lc (rdart c h) = c + dir (h + 1) := by rw [lc_eq, rc_rdart]; unfold nrm; rw [rdart_dir]
theorem dart_eq {d e : Dart} (h : rc d = rc e) (h' : d.2 = e.2) : d = e := by rw [← rdart_rc d, ← rdart_rc e, h, h']
theorem dart_eq_lc {d e : Dart} (h : lc d = lc e) (h' : d.2 = e.2) : d = e := by rw [← ldart_lc d, ← ldart_lc e, h, h']

/-- the four cells around the end of `rdart c h` -/
theorem quad_rdart (c : Cell) (h : Fin 4) : quad (dest (rdart c h)) (h + 2) = c ∧ quad (dest (rdart c h)) (h + 1) = c + dir (h + 1) ∧
    quad (dest (rdart c h)) (h + 3) = c + dir h ∧ quad (dest (rdart c h)) h = c + dir (h + 1) + dir h := by
  obtain ⟨x, y⟩ := c; fin_cases h <;> simp [quad, rdart, ldart, off, rev, dest, dir] <;> ring_nf <;> simp

/-- around a free corner of `c` -/
theorem nxt_corner {P : Finset Cell} {c : Cell} {h : Fin 4} (hf : c + dir h ∉ P) : nxt P (rdart c h) = rdart c (h + 3) ∧ tn P (rdart c h) = -1 := by
  have q := (quad_rdart c h).2.2.1
  have hd := rdart_dir c h
  have e : quad (dest (rdart c h)) ((rdart c h).2 + 3) ∉ P := by rw [hd, q]; exact hf
  constructor
  · refine dart_eq ?_ ?_
    · rw [rc_rdart]; unfold nxt nd; rw [ite_eq_left e, hd]; unfold rc; simp only; rw [fin_33]; exact (quad_rdart c h).1
    · rw [rdart_dir]; unfold nxt nd; rw [ite_eq_left e, hd]
  · unfold tn; rw [ite_eq_left e]

/-- a boundary dart with the cell `c` on its left, if `c` has only the neighbour behind `a` -/
theorem dart_of_lc {P : Finset Cell} {a d : Dart} (hd : rc d ∈ P) (h : lc d = lc a) (h1 : lc a + dir a.2 ∉ P) (h2 : lc a + dir (a.2 + 2) ∉ P)
    (h3 : d.2 ≠ a.2 + 2) : d = a := by
  refine dart_eq_lc h ?_
  have e : rc d = lc d + dir (d.2 + 3) := by
    obtain ⟨⟨x, y⟩, g⟩ := d; fin_cases g <;> simp [lc, rc, quad, dir] <;> ring
  rw [e, h] at hd
  have : d.2 = a.2 ∨ d.2 = a.2 + 1 ∨ d.2 = a.2 + 2 ∨ d.2 = a.2 + 3 := fin_e _ _
  rcases this with h' | h' | h' | h'
  · exact h'
  · rw [h', fin_13] at hd; exact absurd hd h1
  · exact absurd h' h3
  · rw [h', fin_33] at hd; exact absurd hd h2

theorem It_succ_eq {P : Finset Cell} {a : Dart} {j : ℕ} (h : 1 ≤ j) : It P a j = It P (nxt P a) (j - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  rw [It_succ', Nat.add_sub_cancel]

/-- **attach a cell at the start** -/
theorem Arc.attach {P : Finset Cell} {c : Cell} {h : Fin 4} {b : Dart} {s : ℤ} {M : Set Dart} (H : Arc P (rdart c h) b s M)
    (h1 : c + dir (h + 1) + dir h ∉ P) (h2 : c + dir (h + 1) + dir (h + 2) ∉ P) (h3 : c + dir (h + 1) + dir (h + 1) ∉ P) :
    Arc (insert (c + dir (h + 1)) P) (rdart (c + dir (h + 1)) h) b s M := by
  obtain ⟨hP, k, ho, hb, hs, hM⟩ := H
  set a := rdart c h with ha
  set z := c + dir (h + 1) with hz
  have hla : lc a = z := lc_rdart c h
  have hra : rc a = c := rc_rdart c h
  have ha2 : a.2 = h := rdart_dir c h
  have hzP : z ∉ P := by rw [← hla]; exact ho.bd.2
  have hcP : c ∈ P := by rw [← hra]; exact ho.bd.1
  have hdir := add_dir_ne
  -- no other dart of the arc has `z` on its left
  have hl : ∀ j, 1 ≤ j → j ≤ k → lc (It P a j) ≠ z := by
    intro j hj1 hj2 e
    have hbj := ho.bd.It j
    refine ho.ne j hj1 hj2 (dart_of_lc hbj.1 (by rw [e, hla]) (by rw [hla, ha2]; exact h1) (by rw [hla, ha2]; exact h2) ?_)
    intro e2
    have : rc (It P a j) = lc (It P a j) + dir ((It P a j).2 + 3) := by
      generalize It P a j = d; obtain ⟨⟨x, y⟩, g⟩ := d; fin_cases g <;> simp [lc, rc, quad, dir] <;> ring
    rw [e, e2, ha2] at this
    rw [fin_23] at this; exact h3 (this ▸ hbj.1)
  let P' := insert z P
  let a' := rdart z h
  have s1 : nxt P' a' = rdart z (h + 3) ∧ tn P' a' = -1 := nxt_corner (by rw [mem_insert, not_or]; exact ⟨hdir _ _, h1⟩)
  have hd : dest (rdart z (h + 3)) = dest a := by
    rw [ha, hz]; clear * -; obtain ⟨x, y⟩ := c; fin_cases h <;> simp [rdart, ldart, off, rev, dest, dir] <;> ring_nf
  have s2 : nxt P' (rdart z (h + 3)) = nxt P a ∧ tn P' (rdart z (h + 3)) = tn P a + 1 := by
    obtain ⟨q2, q1, q3, q0⟩ := quad_rdart c h
    rw [← ha] at q2 q1 q3 q0
    have f1 : h + 3 + 3 = h + 2 := fin_33 h
    have f2 : h + 3 + 1 = h := fin_c h
    have m1 : c ∈ P' := mem_insert_of_mem hcP
    have m2 : c + dir h ∈ P' ↔ c + dir h ∈ P := by
      rw [mem_insert, or_iff_right]; intro e
      have : dir h = dir (h + 1) := by simpa [hz] using e
      exact dir_ne' h this
    have m3 : z + dir h ∉ P := h1
    constructor
    · unfold nxt nd; rw [hd, rdart_dir, ha2, f1, f2, q2, q3, q0, ← hz]; simp only [m1, m2, m3, not_true_eq_false, not_false_eq_true, ite_false, ite_true]
    · unfold tn; rw [hd, rdart_dir, ha2, f1, q2, q3, q0, ← hz]; simp only [m1, m2, m3, not_true_eq_false, not_false_eq_true, ite_false, ite_true]
      split_ifs <;> rfl
  have it : ∀ j, 1 ≤ j → j ≤ k → It P' a' (j + 1) = It P a j := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => intro _; rw [It_succ, It_succ, It_zero, s1.1, s2.1]; rfl
    | succ j hj ih =>
      intro hjk
      rw [It_succ, ih (by omega), It_succ]
      exact (nxt_ins (by rw [← It_succ]; exact hl (j + 1) (by omega) hjk)).1
  have ne : ∀ d, rc d ∈ P → d ≠ a' := by
    rintro d hd rfl; exact hzP (by rwa [rc_rdart] at hd)
  refine ⟨connected_insert hP hcP (by rw [← hra, ← hla]; exact adj4_rl a), k + 1, ⟨⟨?_, ?_⟩, by omega, ?_⟩, ?_, ?_, ?_⟩
  · rw [rc_rdart]; exact mem_insert_self _ _
  · rw [lc_rdart, mem_insert, not_or]; exact ⟨hdir _ _, h3⟩
  · intro j hj1 hj2
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [It_succ, It_zero]; show nxt P' a' ≠ _; rw [s1.1]; intro e
      have := congrArg Prod.snd e; rw [rdart_dir, rdart_dir] at this
      exact fin_3ne h this
    · exact it i hi (by omega) ▸ ne _ (ho.bd.It i).1
  · exact (it k ho.pos le_rfl).trans hb
  · obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by have := ho.pos; omega⟩
    rw [sum_range_succ'] at hs
    rw [sum_range_succ', sum_range_succ', ← hs]
    have e : ∀ j ∈ range n, tn P' (It P' a' (j + 1 + 1)) = tn P (It P a (j + 1)) := by
      intro j hj; rw [mem_range] at hj
      rw [it (j + 1) (by omega) (by omega)]
      exact (nxt_ins (by rw [← It_succ]; exact hl (j + 1 + 1) (by omega) (by omega))).2
    rw [Finset.sum_congr rfl e, It_succ]
    simp only [It_zero]
    show _ + tn P' (nxt P' a') + tn P' a' = _
    rw [s1.1, s1.2, s2.2]; ring
  · intro w hw; obtain ⟨i, h1, h2, h3⟩ := hM w hw
    exact ⟨i + 1, by omega, by omega, (it i h1 h2.le).trans h3⟩

/-- **turn left**: start at the side before the current one -/
theorem Arc.turn {P : Finset Cell} {c : Cell} {h : Fin 4} {b : Dart} {s : ℤ} {M : Set Dart} (H : Arc P (rdart c h) b s M)
    (h1 : c + dir (h + 2) ∉ P) (h2 : rdart c (h + 1) ≠ b) : Arc P (rdart c (h + 1)) b (s - 1) (insert (rdart c h) M) := by
  obtain ⟨hP, k, ho, hb, hs, hM⟩ := H
  have hc : c ∈ P := by have := ho.bd.1; rwa [rc_rdart] at this
  have s1 := nxt_corner (P := P) (c := c) (h := h + 1) (by have := ho.bd.2; rwa [lc_rdart] at this)
  rw [fin_13] at s1
  have it : ∀ j, It P (rdart c (h + 1)) (j + 1) = It P (rdart c h) j := fun j => by rw [It_succ', s1.1]
  refine ⟨hP, k + 1, ⟨⟨by rw [rc_rdart]; exact hc, by rw [lc_rdart, fin_a]; exact h1⟩, by omega, ?_⟩, by rw [it, hb], ?_, ?_⟩
  · intro j hj1 hj2 e
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [it] at e
    rcases Nat.lt_or_ge i k with hi | hi
    · refine ho.ne (i + 1) (by omega) hi ?_
      rw [It_succ, e, s1.1]
    · obtain rfl : i = k := by omega
      exact h2 (by rw [← e, hb])
  · rw [sum_range_succ', It_zero, s1.2, ← hs]; simp only [it]; ring
  · rintro w (rfl | hw)
    · exact ⟨1, le_rfl, by have := ho.pos; omega, it 0⟩
    · obtain ⟨i, h1, h2, h3⟩ := hM w hw
      exact ⟨i + 1, by omega, by omega, (it i).trans h3⟩

/-- **a straight row of cells** -/
theorem Arc.ray {h : Fin 4} {b : Dart} {s : ℤ} {M : Set Dart} {c : Cell} (f : ℤ → Cell) (hf : ∀ i, f i = c + (i * (dir (h + 1)).1, i * (dir (h + 1)).2)) :
    ∀ (t : ℕ) {P : Finset Cell}, Arc P (rdart c h) b s M →
    (∀ i : ℤ, 1 ≤ i → i ≤ t → f i + dir h ∉ P ∧ f i + dir (h + 2) ∉ P ∧ f (i + 1) ∉ P) →
    ∃ P', Arc P' (rdart (f t) h) b s M ∧ ∀ q, q ∈ P' ↔ q ∈ P ∨ ∃ i : ℤ, 1 ≤ i ∧ i ≤ t ∧ q = f i := by
  intro t
  induction t with
  | zero =>
    intro P H _
    refine ⟨P, ?_, fun q => ⟨.inl, ?_⟩⟩
    · have : f ((0 : ℕ) : ℤ) = c := by rw [hf]; ext <;> simp
      rw [this]; exact H
    · rintro (h | ⟨i, h1, h2, _⟩)
      · exact h
      · push_cast at h2; omega
  | succ t ih =>
    intro P H hP
    obtain ⟨P', H', hP'⟩ := ih H fun i h1 h2 => hP i h1 (by push_cast; omega)
    have e : f t + dir (h + 1) = f ((t : ℤ) + 1) := by rw [hf, hf]; ext <;> simp <;> ring
    have e2 : f ((t : ℤ) + 1) + dir (h + 1) = f ((t : ℤ) + 1 + 1) := by rw [hf, hf]; ext <;> simp <;> ring
    obtain ⟨p1, p2, p3⟩ := hP ((t : ℤ) + 1) (by omega) (by push_cast; omega)
    have hn : ∀ i : ℤ, i ≤ t → f ((t : ℤ) + 1) + dir h ≠ f i ∧ f ((t : ℤ) + 1) + dir (h + 2) ≠ f i ∧ f ((t : ℤ) + 1 + 1) ≠ f i := by
      intro i hi
      simp only [hf]; obtain ⟨x, y⟩ := c
      clear * - hi
      refine ⟨?_, ?_, ?_⟩ <;> intro e <;> have e1 := congrArg Prod.fst e <;> have e2 := congrArg Prod.snd e <;>
        clear e <;> fin_cases h <;> simp [dir] at e1 e2 <;> omega
    have := H'.attach (by rw [e, hP', not_or]; exact ⟨p1, fun ⟨i, _, h2, h3⟩ => (hn i h2).1 h3⟩)
      (by rw [e, hP', not_or]; exact ⟨p2, fun ⟨i, _, h2, h3⟩ => (hn i h2).2.1 h3⟩)
      (by rw [e, e2, hP', not_or]; exact ⟨p3, fun ⟨i, _, h2, h3⟩ => (hn i h2).2.2 h3⟩)
    rw [e] at this
    refine ⟨_, by push_cast; exact this, fun q => ?_⟩
    rw [mem_insert, hP']
    constructor
    · rintro (h | h | ⟨i, h1, h2, h3⟩)
      · exact .inr ⟨t + 1, by omega, by push_cast; omega, h⟩
      · exact .inl h
      · exact .inr ⟨i, h1, by push_cast; omega, h3⟩
    · rintro (h | ⟨i, h1, h2, h3⟩)
      · exact .inr (.inl h)
      · push_cast at h2
        by_cases hi : i = t + 1
        · exact .inl (by rw [h3, hi])
        · exact .inr (.inr ⟨i, h1, by omega, h3⟩)

end Fences

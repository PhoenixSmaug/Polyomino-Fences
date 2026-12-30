import Fences.GbTurn

/-!
# The winding numbers are 0 outside the filled piece, and 0 or -1 everywhere
-/

namespace Fences
open Finset

variable {P : Finset Cell} {a : Dart} {k : ℕ} {gs : List (Fin 4)}

theorem out_step {c c' : Cell} (h : Out P c) (h8 : Adj8 c c') (h' : c' ∉ P) : Out P c' :=
  ⟨h', fun hh => h.2 (holes_step hh (adj8_symm h8) h.1)⟩

theorem curve_bounded (C : List Dart) : ∃ M : ℤ, ∀ d ∈ C, ((-M ≤ d.1.1 ∧ d.1.1 ≤ M ∧ -M ≤ d.1.2 ∧ d.1.2 ≤ M) ∧ (-M ≤ (dest d).2 ∧ (dest d).2 ≤ M)) := by
  induction C with
  | nil => exact ⟨0, by simp⟩
  | cons e C ih =>
      obtain ⟨M, h⟩ := ih
      refine ⟨max M (max |e.1.1| (max |e.1.2| |(dest e).2|)), fun d hd => ?_⟩
      rcases List.mem_cons.mp hd with rfl | hd
      · have h1 := neg_abs_le d.1.1; have h2 := le_abs_self d.1.1
        have h3 := neg_abs_le d.1.2; have h4 := le_abs_self d.1.2
        have h5 := neg_abs_le (dest d).2; have h6 := le_abs_self (dest d).2
        omega
      · have := h d hd; omega

/-- neighbouring cells outside the filled piece -/
theorem out_adj (ho : IsOuterOpt P a k) (hp : IsPath P a k gs) {c c' : Cell} (hc : Out P c) (h8 : Adj8 c c') (hc' : c' ∉ P)
    {q q' : Cell} (hq : par q = c) (hq' : par q' = c') : wd (curve P a k gs) q = wd (curve P a k gs) q' := by
  have adj : ∀ c c' q q', c ∉ P → c' ∉ P → Adj4 c c' → par q = c → par q' = c' → wd (curve P a k gs) q = wd (curve P a k gs) q' := by
    intro c c' q q' hc hc' h4 hq hq'
    obtain ⟨d, hl, hr⟩ := exists_dart h4
    have hj := half_jump ho hp (d := d) (.inl rfl)
    rw [ite_eq_right, ite_eq_right] at hj
    · rw [cell_const hp hc hq (by rw [(par_h1 d).1, hl]), cell_const hp hc' hq' (by rw [(par_h1 d).2, hr])]; linarith
    · intro h; have := (half_outer ho (half_rev (.inl rfl)) h).1.1; rw [rc_rev, hl] at this; exact hc this
    · intro h; have := (half_outer ho (.inl rfl) h).1.1; rw [hr] at this; exact hc' this
  rcases adj8_iff.mp h8 with h4 | ⟨v, l, rfl, rfl⟩
  · exact adj _ _ _ _ hc.1 hc' h4 hq hq'
  have a1 := adj4_quad v l; have a2 := adj4_quad v (l + 1)
  rw [fin_a] at a2
  by_cases hm : quad v (l + 1) ∈ P
  swap
  · exact (adj _ _ q (lc (sp (quad v (l + 1)) 0)) hc.1 hm a1 hq (par_sp _ _).1).trans (adj _ _ _ _ hm hc' a2 (par_sp _ _).1 hq')
  let d : Dart := (v - dir (l + 3), l + 3)
  have hd : dest d = v := by simp [d, dest]
  have hl : lc d = quad v l := by rw [lc_dest, hd]; show quad v (l + 3 + 1) = _; rw [fin_c]
  have hr : rc d = quad v (l + 1) := by
    rw [rc_dest, hd]; show quad v (l + 3 + 2) = _; congr 1; clear * -; revert l; decide
  have hB : Bd P d := ⟨by rw [hr]; exact hm, by rw [hl]; exact hc.1⟩
  have hn : nxt P d = (v, l + 2) := by
    have e : l + 3 + 3 = l + 2 := fin_33 l
    unfold nxt nd; rw [hd]; show (v, if quad v (l + 3 + 3) ∉ P then l + 3 + 3 else _) = _
    rw [e, ite_eq_left hc']
  have hl2 : lc (nxt P d) = quad v (l + 2) := by rw [hn]; rfl
  have j1 := half_jump ho hp (d := d) (.inr rfl)
  have j2 := half_jump ho hp (d := nxt P d) (.inl rfl)
  have r1 : rev (h2 d) ∉ bet P a k := by
    intro h; have := (half_outer ho (half_rev (.inr rfl)) h).1.1; rw [rc_rev, hl] at this; exact hc.1 this
  have r2 : rev (h1 (nxt P d)) ∉ bet P a k := by
    intro h; have := (half_outer ho (half_rev (.inl rfl)) h).1.1; rw [rc_rev, hl2] at this; exact hc' this
  have hsame : h2 d ∈ bet P a k ↔ h1 (nxt P d) ∈ bet P a k := by
    rw [mem_bet, mem_bet]
    constructor
    · rintro ⟨j, hj, h | h⟩
      · exact ⟨j, hj, .inr (by rw [h2_inj h, It_succ])⟩
      · exact absurd h.symm (h1_ne_h2 _ _)
    · rintro ⟨j, hj, h | h⟩
      · exact absurd h (h1_ne_h2 _ _)
      · refine ⟨j, hj, .inl ?_⟩
        have := h1_inj h; rw [It_succ] at this
        rw [nxt_inj hB (ho.1.bd.It j) this]
  have hrr : rc (h2 d) = rc (h1 (nxt P d)) := by
    have e1 : rc (h2 d) = quad (2 * v.1, 2 * v.2) (l + 1) := by
      rw [rc_dest, dest_h2, hd]; show quad _ (l + 3 + 2) = _; congr 1; clear * -; revert l; decide
    rw [e1, hn]; show _ = quad _ (l + 2 + 3); congr 1; clear * -; revert l; decide
  rw [ite_eq_right r1] at j1; rw [ite_eq_right r2] at j2
  simp only [hsame, hrr] at j1
  rw [cell_const hp hc.1 hq (by rw [(par_h2 d).1, hl]), cell_const hp hc' hq' (by rw [(par_h1 _).1, hl2])]
  linarith

/-- the winding number is 0 outside the filled piece -/
theorem out_zero (ho : IsOuterOpt P a k) (hp : IsPath P a k gs) {q : Cell} (h : Out P (par q)) : wd (curve P a k gs) q = 0 := by
  classical
  by_contra h0
  obtain ⟨M, hM⟩ := curve_bounded (curve P a k gs)
  let Q : Finset Cell := Icc (-M) M ×ˢ Icc (-M) M
  have hQ : ∀ q, wd (curve P a k gs) q ≠ 0 → q ∈ Q := fun q hq => by
    have := wd_support (curve_closed hp) hM hq
    simp only [Q, mem_product, mem_Icc]; omega
  let B := (Q.filter fun q => wd (curve P a k gs) q ≠ 0 ∧ Out P (par q)).image par
  have cv : ∀ c, c ∈ cover {P} ↔ c ∈ P := by intro c; simp [cover]
  refine h.2 (encl_of_closed B (mem_image_of_mem _ (mem_filter.mpr ⟨hQ q h0, h0, h⟩)) (by rw [cv]; exact h.1) ?_)
  intro c hc c' h8 hc'
  rw [cv] at hc'
  obtain ⟨q1, hq1, rfl⟩ := mem_image.mp hc
  obtain ⟨_, h1, h2⟩ := mem_filter.mp hq1
  have e := out_adj ho hp h2 h8 hc' rfl (par_sp c' 0).1
  refine mem_image.mpr ⟨lc (sp c' 0), mem_filter.mpr ⟨hQ _ (e ▸ h1), e ▸ h1, ?_⟩, (par_sp c' 0).1⟩
  rw [(par_sp c' 0).1]; exact out_step h2 h8 hc'

def Gd (w : ℤ) : Prop := w = 0 ∨ w = -1

/-- next to the outer boundary -/
theorem outer_good (ho : IsOuterOpt P a k) (hp : IsPath P a k gs) {d e : Dart} (he : e = h1 d ∨ e = h2 d) (h : OuterBd P d) :
    Gd (wd (curve P a k gs) (lc e)) ∧ Gd (wd (curve P a k gs) (rc e)) := by
  have h0 := out_zero ho hp (q := lc e) (by rw [(half_par he).1]; exact ⟨h.1.2, h.2⟩)
  have j := half_jump ho hp he
  have r : rev e ∉ bet P a k := by
    intro hh; have := (half_outer ho (half_rev he) hh).1.1; rw [rc_rev] at this; exact h.1.2 this
  rw [ite_eq_right r, h0] at j
  refine ⟨.inl h0, ?_⟩
  unfold Gd; split_ifs at j <;> omega

theorem half_good (ho : IsOuterOpt P a k) (hp : IsPath P a k gs) {d e : Dart} (he : e = h1 d ∨ e = h2 d) :
    Gd (wd (curve P a k gs) (lc e)) ↔ Gd (wd (curve P a k gs) (rc e)) := by
  by_cases h : e ∈ bet P a k
  · have := outer_good ho hp he (half_outer ho he h); exact ⟨fun _ => this.2, fun _ => this.1⟩
  by_cases h' : rev e ∈ bet P a k
  · have := outer_good ho hp (half_rev he) (half_outer ho (half_rev he) h')
    rw [lc_rev, rc_rev] at this; exact ⟨fun _ => this.1, fun _ => this.2⟩
  have j := half_jump ho hp he
  rw [ite_eq_right h, ite_eq_right h'] at j
  rw [show wd (curve P a k gs) (lc e) = wd (curve P a k gs) (rc e) by linarith]

theorem arc_all : ∀ (g : Fin 4 → Bool) (h z : Fin 4), g (h + 1) = true → g (h + 2) = true →
    (∀ l, l ≠ h + 2 → l ≠ z → g l = g (l + 3)) → ∀ i, g i = true := by decide

theorem sp_inj {x y : Cell} {l m : Fin 4} (h : sp x l = sp y m) : l = m := congrArg Prod.snd h
theorem sp_ne_ins (x : Cell) (l m : Fin 4) : sp x l ≠ ins x m := by
  intro h; have := congrArg Prod.fst h
  change ce x = ce x - dir m at this
  have h1 := congrArg Prod.fst this; have h2 := congrArg Prod.snd this
  fin_cases m <;> simp [dir] at h1 h2 <;> omega

/-- the values 0 and -1 are passed on along the path -/
theorem path_good (ho : IsOuterOpt P a k) (hp : IsPath P a k gs) (z : Fin 4) : ∀ (gs' : List (Fin 4)) (x : Cell) (h : Fin 4),
    Gd (wd (curve P a k gs) (lc (ins x h))) → Gd (wd (curve P a k gs) (rc (ins x h))) → (cells x gs').Nodup →
    (∀ y ∈ cells x gs', ∀ l, (sp y l ∈ curve P a k gs ∨ rev (sp y l) ∈ curve P a k gs) → sp y l ∈ gam x h gs' z ∨ rev (sp y l) ∈ gam x h gs' z) →
    ∀ y ∈ cells x gs', ∀ i, Gd (wd (curve P a k gs) (quad (ce y) i)) := by
  classical
  -- one cell
  have one : ∀ (x : Cell) (h z : Fin 4), Gd (wd (curve P a k gs) (lc (ins x h))) → Gd (wd (curve P a k gs) (rc (ins x h))) →
      (∀ l, (sp x l ∈ curve P a k gs ∨ rev (sp x l) ∈ curve P a k gs) → l = h + 2 ∨ l = z) → ∀ i, Gd (wd (curve P a k gs) (quad (ce x) i)) := by
    intro x h z g1 g2 hh i
    rw [lc_dest, dest_ins] at g1; rw [rc_dest, dest_ins] at g2
    have := arc_all (fun i => decide (Gd (wd (curve P a k gs) (quad (ce x) i)))) h z (decide_eq_true g1) (decide_eq_true g2) (fun l h1 h2 => by
      have := sp_jump hp (y := x) (l := l) fun hc => by rcases hh l hc with e | e; exacts [h1 e, h2 e]
      change wd _ (quad (ce x) l) = wd _ (quad (ce x) (l + 3)) at this
      simp only [this]) i
    exact of_decide_eq_true this
  -- darts in the cell `x` itself
  have loc : ∀ (x : Cell) (h g l : Fin 4) (e : Dart), (e = sp x l ∨ e = rev (sp x l)) → (e = ins x h ∨ e = sp x g) → l = h + 2 ∨ l = g := by
    intro x h g l e he h'
    rcases he with rfl | rfl <;> rcases h' with h' | h'
    · exact absurd h' (sp_ne_ins _ _ _)
    · exact .inr (sp_inj h')
    · left; rw [rev_sp] at h'
      have : l + 2 = h := congrArg Prod.snd h'
      rw [← this, fin_d]
    · rw [rev_sp] at h'; exact absurd h'.symm (sp_ne_ins _ _ _)
  intro gs'
  induction gs' with
  | nil =>
      intro x h g1 g2 _ hc y hy
      simp only [cells, List.mem_singleton] at hy; subst hy
      refine one y h z g1 g2 fun l hl => ?_
      rcases hc y (by simp [cells]) l hl with h' | h'
      · exact loc y h z l _ (.inl rfl) (by simpa [gam] using h')
      · exact loc y h z l _ (.inr rfl) (by simpa [gam] using h')
  | cons g gs' ih =>
      intro x h g1 g2 hn hc
      simp only [cells, List.nodup_cons] at hn
      have notail : ∀ l, sp x l ∉ gam (x + dir g) g gs' z ∧ rev (sp x l) ∉ gam (x + dir g) g gs' z := by
        intro l
        have key : ∀ e, par (lc e) = x → e ∉ gam (x + dir g) g gs' z := by
          intro e he h'
          obtain ⟨y, hy, m, rfl | rfl⟩ := mem_gam _ _ _ h'
          · rw [(par_sp _ _).1] at he; exact hn.1 (he ▸ hy)
          · rw [(par_ins _ _).1] at he; exact hn.1 (he ▸ hy)
        exact ⟨key _ (par_sp _ _).1, key _ (by rw [rev_sp]; exact (par_ins _ _).1)⟩
      have hx := one x h g g1 g2 fun l hl => by
        rcases hc x (by simp [cells]) l hl with h' | h'
        · simp only [gam, List.mem_cons, (notail l).1, or_false] at h'; exact loc x h g l _ (.inl rfl) h'
        · simp only [gam, List.mem_cons, (notail l).2, or_false] at h'; exact loc x h g l _ (.inr rfl) h'
      obtain ⟨d, e, e', he, he', p1, p2, p3, p4⟩ := passage x g
      have q1 := (half_good ho hp he).mpr (by rw [p2]; exact hx _)
      have q2 := (half_good ho hp he').mpr (by rw [p4]; exact hx _)
      rw [p1] at q1; rw [p3] at q2
      have tl := ih (x + dir g) g q1 q2 hn.2 (by
        intro y hy l hl
        have hyx : y ≠ x := by rintro rfl; exact hn.1 hy
        have key : ∀ e, par (lc e) = y → e ∈ gam x h (g :: gs') z → e ∈ gam (x + dir g) g gs' z := by
          intro e he h'
          simp only [gam, List.mem_cons] at h'
          rcases h' with rfl | rfl | h'
          · rw [(par_ins _ _).1] at he; exact absurd he.symm hyx
          · rw [(par_sp _ _).1] at he; exact absurd he.symm hyx
          · exact h'
        exact (hc y (by simp [cells, hy]) l hl).imp (key _ (par_sp _ _).1) (key _ (by rw [rev_sp]; exact (par_ins _ _).1)))
      intro y hy
      simp only [cells, List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact hx
      · exact tl y hy

theorem all_good (ho : IsOuterOpt P a k) (hp : IsPath P a k gs) (q : Cell) : Gd (wd (curve P a k gs) q) := by
  -- the start of the path
  have hb := outer_It ho.2 k
  have start : ∃ e e' : Dart, (e = h1 (It P a k) ∨ e = h2 (It P a k)) ∧ (e' = h1 (It P a k) ∨ e' = h2 (It P a k)) ∧
      rc e = lc (ins (rc (It P a k)) ((It P a k).2 + 3)) ∧ rc e' = rc (ins (rc (It P a k)) ((It P a k).2 + 3)) := by
    generalize It P a k = b
    obtain ⟨⟨x, y⟩, h⟩ := b
    refine ⟨_, _, .inr rfl, .inl rfl, ?_⟩
    fin_cases h <;> simp [h1, h2, mid, dest, dir, ins, ce, lc, rc, quad] <;> omega
  obtain ⟨e, e', he, he', p1, p2⟩ := start
  have g1 := (outer_good ho hp he hb).2; have g2 := (outer_good ho hp he' hb).2
  rw [p1] at g1; rw [p2] at g2
  have path := path_good ho hp (a.2 + 1) gs _ _ g1 g2 hp.nodup fun y _ l hl => (sp_mem hl).1
  -- everywhere
  obtain ⟨M, hM⟩ := curve_bounded (curve P a k gs)
  refine grid_induct (J := fun q => Gd (wd (curve P a k gs) q)) ?_ (a := (M, 0)) ?_ q
  · intro q q' h4 hq
    obtain ⟨e, rfl, rfl⟩ := exists_dart h4
    rcases half_cases e with ⟨d, hd⟩ | ⟨x, l, hx⟩
    · exact (half_good ho hp hd).mp hq
    · by_cases hc : sp x l ∈ curve P a k gs ∨ rev (sp x l) ∈ curve P a k gs
      · obtain ⟨i, hi⟩ := quarter (rc e)
        have : par (rc e) = x := by
          rcases hx with rfl | rfl
          · exact (par_sp _ _).2
          · rw [rev_sp]; exact (par_ins _ _).2
        rw [this] at hi; rw [hi]; exact path x (sp_mem hc).2 i
      · have := sp_jump hp hc
        rcases hx with rfl | rfl
        · rw [← this]; exact hq
        · rw [lc_rev] at hq; rw [rc_rev, this]; exact hq
  · left; by_contra h
    have := wd_support (curve_closed hp) hM h; simp at this

end Fences

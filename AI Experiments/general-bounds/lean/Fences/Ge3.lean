import Fences.Ge1
import Fences.GbCurve

/-!
# Geometry of options: extreme edges, the axis move, the corner move, size and rotation

* `axis`: both edges are replaced by the extreme edges of the same lines in the directions `h + 2` and `h`.
* `corner_mv`: the outgoing edge moves to a neighbouring edge of the same cell.
-/

set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace Fences.GE
open Finset

/-- the cell `i` steps from `c` in direction `h` -/
def stp (c : Cell) (h : Fin 4) (i : ℕ) : Cell := c + ((i : ℤ) * (dir h).1, (i : ℤ) * (dir h).2)
theorem stp_zero (c : Cell) (h : Fin 4) : stp c h 0 = c := by simp [stp]
theorem stp_add (c : Cell) (h : Fin 4) (i j : ℕ) : stp (stp c h i) h j = stp c h (i + j) := by
  unfold stp; ext <;> simp <;> ring
theorem dir_dot (h : Fin 4) : dot (dir h) (dir h) = 1 ∧ dot (dir (h + 1)) (dir (h + 1)) = 1 ∧ dot (dir h) (dir (h + 1)) = 0 ∧ dot (dir (h + 1)) (dir h) = 0 ∧
    dot (dir (h + 2)) (dir h) = -1 ∧ dot (dir (h + 2)) (dir (h + 1)) = 0 ∧ dot (dir (h + 3)) (dir h) = 0 ∧ dot (dir (h + 3)) (dir (h + 1)) = -1 := by
  fin_cases h <;> simp [dot, dir]
theorem dot_add (u v w : Vec) : dot (u + v) w = dot u w + dot v w := by simp [dot]; ring
theorem dot_sub (u v w : Vec) : dot (u - v) w = dot u w - dot v w := by simp [dot]; ring
theorem dot_comm (u v : Vec) : dot u v = dot v u := by simp [dot]; ring

theorem rayC_stp (d : Dart) (i : ℕ) : rayC d i = stp (rc d) (d.2 + 1) (i + 1) := by rw [rayC_rc]; unfold stp nrm; push_cast; rfl

/-- the extreme cell in direction `h` -/
theorem exists_extreme {P : Finset Cell} {c : Cell} (hc : c ∈ P) (h : Fin 4) : ∃ i, stp c h i ∈ P ∧ ∀ j, stp c h (i + (j + 1)) ∉ P := by
  classical
  obtain ⟨M, hM, hb⟩ := exists_box P
  have fin : ∀ i, stp c h i ∈ P → i ≤ (2 * M).toNat + 1 := by
    intro i hi
    have a := hb hi; have b := hb hc
    simp only [box, mem_product, mem_Icc] at a b
    unfold stp at a
    clear hi hc
    fin_cases h <;> simp [dir] at a <;> omega
  let S := (range ((2 * M).toNat + 2)).filter fun i => stp c h i ∈ P
  have hS : S.Nonempty := ⟨0, mem_filter.mpr ⟨mem_range.mpr (by omega), by rwa [stp_zero]⟩⟩
  refine ⟨S.max' hS, (mem_filter.mp (S.max'_mem hS)).2, fun j hj => ?_⟩
  have := S.le_max' _ (mem_filter.mpr ⟨mem_range.mpr (by have := fin _ hj; omega), hj⟩)
  omega

theorem ray_of_extreme {P : Finset Cell} {c : Cell} {h : Fin 4} (H : ∀ j, stp c h (j + 1) ∉ P) {d : Dart} (h1 : rc d = c) (h2 : d.2 + 1 = h) : RayFree P d := by
  intro i; rw [rayC_stp, h1, h2]; exact H i

/-- the edge of the cell `c` with the outward normal `dir g` -/
def ed (c : Cell) (g : Fin 4) : Dart := rdart c (g + 3)
theorem f31 : ∀ g : Fin 4, g + 3 + 1 = g := by decide
theorem f13 : ∀ g : Fin 4, g + 1 + 3 = g := by decide
theorem f22 : ∀ g : Fin 4, g + 2 + 2 = g := by decide
theorem ed_rc (c : Cell) (g : Fin 4) : rc (ed c g) = c := rc_rdart _ _
theorem ed_nd (c : Cell) (g : Fin 4) : (ed c g).2 + 1 = g := by unfold ed; rw [rdart_dir, f31]
theorem ed_nrm (c : Cell) (g : Fin 4) : nrm (ed c g) = dir g := by unfold nrm; rw [ed_nd]
theorem ed_mid (c : Cell) (g : Fin 4) : mid (ed c g) = ce c + dir g := by rw [mid_eq, ed_rc, ed_nrm]
theorem ed_eq (d : Dart) : ed (rc d) (d.2 + 1) = d := by unfold ed; rw [f13]; exact rdart_rc d
theorem ed_ne {c d : Cell} {g h : Fin 4} (hg : g ≠ h) : ed c g ≠ ed d h := fun e => hg (by rw [← ed_nd c g, e, ed_nd])

theorem optV_nrm (P : Finset Cell) (a : Dart) (k : ℕ) : optV P a k = ce (rc (It P a k)) + nrm (It P a k) - (ce (rc a) + nrm a) := by
  unfold optV; rw [mid_eq, mid_eq]

theorem ce_stp (c : Cell) (h : Fin 4) (i : ℕ) (w : Vec) : dot (ce (stp c h i)) w = dot (ce c) w + 2 * i * dot (dir h) w := by
  simp [ce, stp, dot]; ring

/-- both edges are replaced by the extreme edges in the directions `h + 2` (incoming) and `h` (outgoing) -/
theorem axis {P : Finset Cell} (hP : Connected Adj4 P) {a : Dart} {k : ℕ} (ho : IsOuterOpt P a k) (h : Fin 4) :
    ∃ i i' k', IsOuterOpt P (ed (stp (rc a) (h + 2) i') (h + 2)) k' ∧
      It P (ed (stp (rc a) (h + 2) i') (h + 2)) k' = ed (stp (rc (It P a k)) h i) h ∧
      RayFree P (ed (stp (rc a) (h + 2) i') (h + 2)) ∧ RayFree P (ed (stp (rc (It P a k)) h i) h) ∧
      optD P (ed (stp (rc a) (h + 2) i') (h + 2)) k' = 0 ∧
      dot (optV P (ed (stp (rc a) (h + 2) i') (h + 2)) k') (dir h) =
        dot (optV P a k) (dir h) + 2 * i + 2 * i' + (1 - dot (nrm (It P a k)) (dir h)) + (1 + dot (nrm a) (dir h)) ∧
      dot (optV P (ed (stp (rc a) (h + 2) i') (h + 2)) k') (dir (h + 1)) =
        dot (optV P a k) (dir (h + 1)) - dot (nrm (It P a k)) (dir (h + 1)) + dot (nrm a) (dir (h + 1)) := by
  obtain ⟨i', m', e'⟩ := exists_extreme ho.1.bd.1 (h + 2)
  obtain ⟨i, m, e⟩ := exists_extreme (ho.1.bd.It k).1 h
  have r' : RayFree P (ed (stp (rc a) (h + 2) i') (h + 2)) := ray_of_extreme (c := stp (rc a) (h + 2) i') (fun j => by rw [stp_add]; exact e' j) (ed_rc _ _) (ed_nd _ _)
  have r : RayFree P (ed (stp (rc (It P a k)) h i) h) := ray_of_extreme (c := stp (rc (It P a k)) h i) (fun j => by rw [stp_add]; exact e j) (ed_rc _ _) (ed_nd _ _)
  have hne : ∀ g : Fin 4, g + 2 ≠ g := by decide
  have hnd : ∀ g : Fin 4, g + 3 = g + 2 + 3 + 2 := by decide
  obtain ⟨k', o', I'⟩ := outer_opt_exists hP (r'.outer (by rw [ed_rc]; exact m')) (r.outer (by rw [ed_rc]; exact m)) (ed_ne (hne h))
  have hD := rays_opposite P _ k' hP o'.1 r' (by rw [I']; exact r) (by rw [I']; unfold ed; rw [rdart_dir, rdart_dir]; exact hnd h)
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8⟩ := dir_dot h
  refine ⟨i, i', k', o', I', r', r, hD, ?_, ?_⟩
  · rw [optV_nrm, optV_nrm, I', ed_rc, ed_rc, ed_nrm, ed_nrm]
    simp only [dot_sub, dot_add, ce_stp, d1, d5]; ring
  · rw [optV_nrm, optV_nrm, I', ed_rc, ed_rc, ed_nrm, ed_nrm]
    simp only [dot_sub, dot_add, ce_stp, d3, d6]; ring

/-! ### Classes in a frame -/

theorem frame_cls (v : Vec) (h : Fin 4) : cA v = max |dot v (dir h)| |dot v (dir (h + 1))| ∧ cC v = min |dot v (dir h)| |dot v (dir (h + 1))| ∧
    |v.1| + |v.2| = |dot v (dir h)| + |dot v (dir (h + 1))| := by
  unfold cA cC
  fin_cases h <;> simp [dot, dir, max_comm, min_comm, add_comm]

/-- a direction with the largest coordinate -/
theorem exists_frame (v : Vec) : ∃ h, dot v (dir h) = cA v := by
  have a := abs_cases v.1; have b := abs_cases v.2
  unfold cA
  rcases le_total |v.1| |v.2| with h | h
  · rw [max_eq_right h]
    rcases b with b | b
    · exact ⟨1, by simp [dot, dir]; omega⟩
    · exact ⟨3, by simp [dot, dir]; omega⟩
  · rw [max_eq_left h]
    rcases a with b | b
    · exact ⟨0, by simp [dot, dir]; omega⟩
    · exact ⟨2, by simp [dot, dir]; omega⟩

/-! ### The corner move -/

/-- the outgoing edge `ed t g` is replaced by the edge `ed t g'` of the same cell, `g' = g ± 1`, both free -/
theorem corner_mv {P : Finset Cell} {a : Dart} {k : ℕ} (ho : IsOuterOpt P a k) {t : Cell} {g g' : Fin 4} (hb : It P a k = ed t g)
    (h1 : t + dir g ∉ P) (h2 : t + dir g' ∉ P) (hg : g' = g + 1 ∨ g' = g + 3) (hne : a ≠ ed t g') :
    ∃ k', IsOuterOpt P a k' ∧ It P a k' = ed t g' ∧ |optd P a k' - optd P a k| ≤ |det (optV P a k) (optV P a k')| + 1 := by
  have e0 : ∀ g : Fin 4, g + 3 + 3 = g + 3 + 3 := fun _ => rfl
  have kp := ho.1.pos
  rcases hg with rfl | rfl
  · -- the edge before
    have n := nxt_corner (P := P) (c := t) (h := g + 1 + 3) (by rw [f13]; exact h1)
    have n1 : nxt P (ed t (g + 1)) = ed t g := by
      unfold ed; rw [n.1]; congr 1; exact (by decide : ∀ g : Fin 4, g + 1 + 3 + 3 = g + 3) g
    have bt : t ∈ P := by have := (ho.1.bd.It k).1; rwa [hb, ed_rc] at this
    have bd1 : Bd P (ed t (g + 1)) := ⟨by rw [ed_rc]; exact bt, by rw [lc_eq, ed_rc, ed_nrm]; exact h2⟩
    have k2 : 2 ≤ k := by
      by_contra hk
      have : k = 1 := by omega
      subst this
      have : nxt P a = ed t g := hb
      exact hne (nxt_inj ho.1.bd bd1 (this.trans n1.symm))
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have I : It P a j = ed t (g + 1) := nxt_inj (ho.1.bd.It j) bd1 (by rw [← It_succ, hb, n1])
    have c := (corner_out P a j (by omega)).1
    refine ⟨j, ⟨⟨ho.1.bd, by omega, fun i i1 i2 => ho.1.ne i i1 (by omega)⟩, ho.2⟩, I, ?_⟩
    have t1 : tn P (It P a j) = -1 := by rw [I]; exact n.2
    have s : det (optV P a (j + 1)) (optV P a j) = - det (optV P a j) (optV P a (j + 1)) := by simp only [det]; ring
    rw [s, abs_neg, c, t1]
    rw [show optd P a j - (optd P a j + det (optV P a j) (optV P a (j + 1)) + -1) = -(det (optV P a j) (optV P a (j + 1))) + 1 by ring]
    exact (abs_add_le _ _).trans (by rw [abs_neg, abs_one])
  · have n := nxt_corner (P := P) (c := t) (h := g + 3) h2
    have I : It P a (k + 1) = ed t (g + 3) := by rw [It_succ, hb]; exact n.1
    have c := (corner_out P a k kp).1
    refine ⟨k + 1, ⟨⟨ho.1.bd, by omega, fun i i1 i2 => ?_⟩, ho.2⟩, I, ?_⟩
    · rcases Nat.lt_or_ge k i with hi | hi
      · have : i = k + 1 := by omega
        subst this; rw [I]; exact hne.symm
      · exact ho.1.ne i i1 hi
    have t1 : tn P (It P a k) = -1 := by rw [hb]; exact n.2
    rw [c, t1, show optd P a k + det (optV P a k) (optV P a (k + 1)) + -1 - optd P a k = det (optV P a k) (optV P a (k + 1)) + -1 by ring]
    exact (abs_add_le _ _).trans (by rw [abs_neg, abs_one])

/-! ### Moves of one edge to a perpendicular edge of the same cell -/

theorem ray_max {P : Finset Cell} {c : Cell} {g : Fin 4} (h : ∀ q ∈ P, dot (dir g) q ≤ dot (dir g) c) : RayFree P (ed c g) := by
  intro i hi; rw [rayC_stp, ed_rc, ed_nd] at hi
  have := h _ hi
  have e := (dir_dot g).1
  unfold stp at this
  simp only [dot, Prod.fst_add, Prod.snd_add] at this e
  push_cast at this
  nlinarith

theorem ray_adj {P : Finset Cell} {c : Cell} {g : Fin 4} (h : RayFree P (ed c g)) : c + dir g ∉ P := by
  have := h 0; rw [rayC_stp, ed_rc, ed_nd] at this
  simpa [stp] using this

theorem ce_dot_sub (s t : Cell) (h : Fin 4) : dot (ce t - ce s) (dir h) = 2 * dot (t - s) (dir h) := by simp [ce, dot]; ring

theorem optV_ed {P : Finset Cell} {a : Dart} {k : ℕ} {s t : Cell} {g h : Fin 4} (h1 : a = ed s g) (h2 : It P a k = ed t h) :
    optV P a k = ce t + dir h - (ce s + dir g) := by rw [optV_nrm, h2, ed_rc, ed_nrm, h1, ed_rc, ed_nrm]

/-- the rotation and the parity of a corner option with free rays -/
theorem corner_D {P : Finset Cell} (hP : Connected Adj4 P) {a : Dart} {k : ℕ} (ho : IsOuterOpt P a k) {s t : Cell} {g e : Fin 4} (h1 : a = ed s (g + 2)) (h2 : It P a k = ed t e)
    (he : e = g + 1 ∨ e = g + 3) (r1 : RayFree P (ed s (g + 2))) (r2 : RayFree P (ed t e)) (hd : 0 ≤ dot (t - s) (dir g)) :
    optD P a k = if e = g + 1 then 1 else -1 := by
  have a2 : a.2 = g + 2 + 3 := by rw [h1]; exact rdart_dir _ _
  have i2 : (It P a k).2 = e + 3 := by rw [h2]; exact rdart_dir _ _
  have dj : ∀ i j, rayC a i ≠ rayC (It P a k) j := by
    intro i j hh
    have ra : rc a = s := by rw [h1, ed_rc]
    have na : a.2 + 1 = g + 2 := by rw [h1, ed_nd]
    rw [h2, rayC_stp, rayC_stp, ed_rc, ed_nd, ra, na] at hh
    obtain ⟨x, y⟩ := s; obtain ⟨z, w⟩ := t
    unfold stp at hh
    have u1 := congrArg Prod.fst hh; have u2 := congrArg Prod.snd hh
    simp only [Prod.fst_add, Prod.snd_add] at u1 u2
    clear hh ho r1 r2 h1 h2 a2 i2 ra na
    rcases he with rfl | rfl <;> fin_cases g <;> simp [dir, dot] at u1 u2 hd <;> omega
  have R := rays_corner P a k hP ho.1 (by rw [h1]; exact r1) (by rw [h2]; exact r2) dj
  rcases he with rfl | rfl
  · rw [ite_eq_left rfl]; exact R.1 (by rw [i2, a2]; exact ((by decide : ∀ g : Fin 4, g + 1 + 3 = g + 2 + 3 + 3) g))
  · rw [ite_eq_right ((by decide : ∀ g : Fin 4, ¬ g + 3 = g + 1) g)]; exact R.2 (by rw [i2, a2]; exact ((by decide : ∀ g : Fin 4, g + 3 + 3 = g + 2 + 3 + 1) g))

/-- the outgoing edge `ed t g` is replaced by `ed t e` -/
theorem out_mv {P : Finset Cell} (hP : Connected Adj4 P) {a : Dart} {k : ℕ} (ho : IsOuterOpt P a k) {s t : Cell} {g e : Fin 4} (h1 : a = ed s (g + 2)) (h2 : It P a k = ed t g)
    (he : e = g + 1 ∨ e = g + 3) (r1 : RayFree P (ed s (g + 2))) (r0 : RayFree P (ed t g)) (r2 : RayFree P (ed t e)) (hd : 0 < dot (optV P a k) (dir g)) (hd' : 0 ≤ dot (optV P a k) (dir e)) :
    ∃ k', IsOuterOpt P a k' ∧ optV P a k' = optV P a k + (dir e - dir g) ∧ optD P a k' = (if e = g + 1 then 1 else -1) ∧ 4 ∣ absV P a k' + 2 - 2 * optB P a k' ∧
      |optd P a k' - optd P a k| ≤ |det (optV P a k) (dir e - dir g)| + 1 := by
  obtain ⟨k', o', I', d'⟩ := corner_mv ho h2 (ray_adj r0) (ray_adj r2) he (by rw [h1]; exact ed_ne ((by decide : ∀ g e : Fin 4, e = g + 1 ∨ e = g + 3 → g + 2 ≠ e) g e he))
  have v := optV_ed h1 h2; have v' := optV_ed h1 I'
  have vv : optV P a k' = optV P a k + (dir e - dir g) := by rw [v, v']; abel
  have hg : dot (optV P a k) (dir g) = 2 * dot (t - s) (dir g) + 2 := by
      rw [v, show ce t + dir g - (ce s + dir (g + 2)) = (ce t - ce s) + (dir g - dir (g + 2)) by abel, dot_add, ce_dot_sub, dot_sub (dir g), (dir_dot g).1, (dir_dot g).2.2.2.2.1]; ring
  refine ⟨k', o', vv, corner_D hP o' h1 I' he r1 r2 (by omega), ?_, ?_⟩
  · refine (parity_mixed P a k' o'.1.pos ?_).2.2.2.1 ?_
    · rw [I', h1]; unfold ed; rw [rdart_dir, rdart_dir]; exact (by decide : ∀ g e : Fin 4, e = g + 1 ∨ e = g + 3 → e + 3 = g + 2 + 3 + 1 ∨ e + 3 = g + 2 + 3 + 3) g e he
    · rw [vv, I', ed_nrm, h1, ed_nrm]
      have x1 : dot (dir (g + 2)) (optV P a k + (dir e - dir g)) = -(dot (optV P a k) (dir g)) + 1 := by
        clear hg vv v v' d' hd hd'
        rcases he with rfl | rfl <;> fin_cases g <;> simp [dot, dir] <;> ring
      have x2 : dot (dir e) (optV P a k + (dir e - dir g)) = dot (optV P a k) (dir e) + 1 := by
        clear hg vv v v' d' hd hd'
        rcases he with rfl | rfl <;> fin_cases g <;> simp [dot, dir] <;> ring
      rw [← h1, x1, x2]; constructor <;> intro <;> omega
  · rw [vv] at d'
    have : det (optV P a k) (optV P a k + (dir e - dir g)) = det (optV P a k) (dir e - dir g) := by simp only [det, Prod.fst_add, Prod.snd_add]; ring
    rwa [this] at d'

/-- an option with `D = 0` between opposite edges, whose cells are also extreme in the directions `e` and `e + 2`, has neighbours with `D = 1` and `D = -1` -/
theorem pm_mv {P : Finset Cell} (hP : Connected Adj4 P) {a : Dart} {k : ℕ} (ho : IsOuterOpt P a k) {s t : Cell} {g e : Fin 4} (h1 : a = ed s (g + 2)) (h2 : It P a k = ed t g)
    (he : e = g + 1 ∨ e = g + 3) (r1 : RayFree P (ed s (g + 2))) (r0 : RayFree P (ed t g)) (r2 : RayFree P (ed t e)) (r3 : RayFree P (ed s (e + 2)))
    (hd : 0 < dot (optV P a k) (dir g)) (hd' : 0 ≤ dot (optV P a k) (dir e)) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) :
    ∃ a' k', IsOuterOpt P a' k' ∧ (optV P a' k' = optV P a k + (dir e - dir g) ∨ optV P a' k' = -(optV P a k + (dir e - dir g))) ∧ optD P a' k' = σ ∧ 4 ∣ absV P a' k' + 2 - 2 * optB P a' k' ∧
      |optd P a' k' - optd P a k| ≤ |det (optV P a k) (dir e - dir g)| + 1 := by
  obtain ⟨k1, o1, v1, D1, b1, d1⟩ := out_mv hP ho h1 h2 he r1 r0 r2 hd hd'
  by_cases hs : σ = if e = g + 1 then 1 else -1
  · exact ⟨a, k1, o1, .inl v1, by rw [D1, hs], b1, d1⟩
  -- the same move for the sibling
  obtain ⟨j, oj, Ij, vj, Dj, _, dj⟩ := sibling P a k hP ho
  have he' : e + 2 = g + 2 + 1 ∨ e + 2 = g + 2 + 3 := he.imp (fun h => by rw [h]; exact ((by decide : ∀ g : Fin 4, g + 1 + 2 = g + 2 + 1) g)) fun h => by rw [h]; exact ((by decide : ∀ g : Fin 4, g + 3 + 2 = g + 2 + 3) g)
  have neg : ∀ h : Fin 4, dir (h + 2) = -dir h := by decide
  obtain ⟨k2, o2, v2, D2, b2, d2⟩ := out_mv hP oj (s := t) (t := s) (g := g + 2) (e := e + 2) (by rw [h2, f22]) (by rw [Ij, h1]) he' (by rw [f22]; exact r0) r1 r3
    (by rw [vj, neg]; simpa [dot] using hd) (by rw [vj, neg]; simpa [dot] using hd')
  obtain ⟨m, om, _, vm, Dm, bm, dm⟩ := sibling P _ k2 hP o2
  rw [vj, neg, neg] at v2 d2
  have q1 : (if e + 2 = g + 2 + 1 then (1 : ℤ) else -1) = if e = g + 1 then 1 else -1 := by
    have : e + 2 = g + 2 + 1 ↔ e = g + 1 := (by decide : ∀ e g : Fin 4, e + 2 = g + 2 + 1 ↔ e = g + 1) e g
    simp only [this]
  have q2 : det (-optV P a k) (-dir e - -dir g) = det (optV P a k) (dir e - dir g) := by simp only [det, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg]; ring
  rw [q2] at d2
  refine ⟨_, m, om, .inl (by rw [vm, v2]; abel), ?_, ?_, ?_⟩
  · rw [Dm, D2, q1]; rcases hσ with rfl | rfl <;> split_ifs at hs ⊢ <;> simp_all
  · have : absV P (It P (It P a k) k2) m = absV P (It P a k) k2 := by unfold absV; rw [vm]; simp
    rw [this]; rw [Int.even_iff] at bm; omega
  · rw [show optd P (It P (It P a k) k2) m - optd P a k = -(optd P (It P a k) k2 - optd P (It P a k) j) by linarith, abs_neg]; exact d2

/-! ### Size, rotation -/

theorem opt_size {n : ℕ} {P : Finset Cell} (hP : IsPolyomino n P) {a : Dart} {k : ℕ} (ho : IsOuterOpt P a k) :
    cA (optV P a k) + cC (optV P a k) ≤ 2 * n ∧ 0 < cA (optV P a k) := by
  obtain ⟨X0, X1, Y0, Y1, hX, hY, hs, hbox⟩ := exists_bbox n P hP
  have b1 := hbox _ ho.1.bd.1; have b2 := hbox _ (ho.1.bd.It k).1
  have p1 : Even (optD P a k) ∨ Odd (optD P a k) := Int.even_or_odd _
  constructor
  · rw [cA_add_cC, optV_cells]
    generalize rc a = c at *; generalize rc (It P a k) = d at *
    unfold nrm; generalize a.2 + 1 = g; generalize (It P a k).2 + 1 = g'
    have F : ∀ x y N : ℤ, x + y ≤ N → x - y ≤ N → -x + y ≤ N → -x - y ≤ N → |x| + |y| ≤ N := by
      intro x y N _ _ _ _; rcases abs_cases x with h | h <;> rcases abs_cases y with h' | h' <;> omega
    fin_cases g <;> fin_cases g' <;> simp only [dir] <;> apply F <;> omega
  · have a0 := cA_nonneg (optV P a k)
    rcases a0.lt_or_eq with h | h
    · exact h
    exfalso
    have c0 := cC_le_cA (optV P a k); have c1 := cC_nonneg (optV P a k)
    have s := cA_add_cC (optV P a k)
    have e1 : (optV P a k).1 = 0 := by have := abs_nonneg (optV P a k).2; have := abs_nonneg (optV P a k).1; exact abs_eq_zero.mp (by omega)
    have e2 : (optV P a k).2 = 0 := by have := abs_nonneg (optV P a k).2; have := abs_nonneg (optV P a k).1; exact abs_eq_zero.mp (by omega)
    have m1 := ho.1.bd; have m2 := ho.1.bd.It k
    have q1 : lc a = rc a + nrm a := lc_eq a
    have q2 : lc (It P a k) = rc (It P a k) + nrm (It P a k) := lc_eq _
    have r1 := ed_eq a; have r2 := ed_eq (It P a k)
    rw [optV_cells] at e1 e2
    have i1 := m1.1; have i2 := m1.2; have i3 := m2.1; have i4 := m2.2
    rw [q1] at i2; rw [q2] at i4
    have ne : ed (rc (It P a k)) ((It P a k).2 + 1) ≠ ed (rc a) (a.2 + 1) := by rw [r1, r2]; exact ho.1.ne k ho.1.pos le_rfl
    clear r1 r2 m1 m2 q1 q2
    unfold nrm at *
    generalize rc a = c at *; generalize rc (It P a k) = d at *
    generalize a.2 + 1 = g at *; generalize (It P a k).2 + 1 = g' at *
    obtain ⟨x, y⟩ := c; obtain ⟨z, w⟩ := d
    by_cases hg : g' = g
    · subst hg
      simp only at e1 e2
      exact ne (by congr 1; ext <;> simp only <;> omega)
    · have : ((z, w) : Cell) = (x, y) + dir g := by
        fin_cases g <;> fin_cases g' <;> simp [dir] at e1 e2 hg ⊢ <;> omega
      exact i2 (this ▸ i3)

theorem opt_D {n : ℕ} {P : Finset Cell} (hP : IsPolyomino n P) {a : Dart} {k : ℕ} (ho : IsOuterOpt P a k) : |optD P a k| ≤ 4 * n + 1 := by
  classical
  have h1 : (range (k + 1)).card ≤ (P ×ˢ (univ : Finset (Fin 4))).card := by
    refine card_le_card_of_injOn (fun j => (rc (It P a j), (It P a j).2)) (fun j _ => ?_) fun i hi j hj e => ?_
    · simp only [coe_product, Set.mem_prod, mem_coe, coe_univ, Set.mem_univ, and_true]; exact (ho.1.bd.It j).1
    · simp only [Prod.mk.injEq] at e
      have := mem_range.mp hi; have := mem_range.mp hj
      exact It_inj ho.1 i j (by omega) (by omega) (dart_eq e.1 e.2)
  rw [card_range, card_product, card_univ, Fintype.card_fin, hP.1] at h1
  have h2 : |∑ j ∈ range k, tn P (It P a j)| ≤ k := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ 1 fun j _ => ?_).trans (by simp))
    unfold tn; split_ifs <;> simp
  unfold optD
  have := abs_le.mp h2
  rw [abs_le]; constructor <;> omega

end Fences.GE

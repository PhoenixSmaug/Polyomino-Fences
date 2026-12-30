import Fences.Gd0
import Fences.GrP
import Fences.GbSym
import Fences.GbHalf

/-!
# Outer edges: existence of options, outermost edges
-/

namespace Fences
open Finset

/-- any two different outer edges give an option -/
theorem outer_opt_exists {P : Finset Cell} (hP : Connected Adj4 P) {a b : Dart} (ha : OuterBd P a) (hb : OuterBd P b) (hab : a ≠ b) :
    ∃ k, IsOuterOpt P a k ∧ It P a k = b := by
  classical
  have hex := outer_orbit hP ha.1 ha.2 b hb.1 hb.2
  have h1 := Nat.find_spec hex
  have hmin := fun j (h : j < Nat.find hex) => Nat.find_min hex h
  generalize Nat.find hex = k at *
  have hk : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · exact absurd h1 hab
    · exact h
  refine ⟨k, ⟨⟨ha.1, hk, fun j h2 h3 h4 => ?_⟩, ha⟩, h1⟩
  refine hmin (k - j) (by omega) ?_
  have : It P a k = It P (It P a j) (k - j) := by
    unfold It; rw [← Function.iterate_add_apply, Nat.sub_add_cancel h3]
  rw [← h1, this, h4]

/-- the dart with the cell `c` on its right and direction `h` -/
def rdart (c : Cell) (h : Fin 4) : Dart := rev (ldart c (h + 2))
theorem rc_rdart (c : Cell) (h : Fin 4) : rc (rdart c h) = c := by unfold rdart; rw [rc_rev, lc_ldart]
theorem rdart_dir (c : Cell) (h : Fin 4) : (rdart c h).2 = h := fin_d h
theorem rdart_rc (d : Dart) : rdart (rc d) d.2 = d := by
  have : ldart (rc d) (d.2 + 2) = rev d := by rw [← lc_rev]; exact ldart_lc (rev d)
  unfold rdart; rw [this, rev_rev]

theorem lc_eq (d : Dart) : lc d = rc d + nrm d := by
  obtain ⟨⟨x, y⟩, h⟩ := d; fin_cases h <;> simp [lc, rc, quad, nrm, dir] <;> ring
/-- the midpoint in terms of the cell -/
theorem mid_eq (d : Dart) : mid d = ce (rc d) + nrm d := (mid_ce d).1

theorem ray_zero (c : Cell) (h : Fin 4) : c + (((0 : ℕ) : ℤ) * (dir h).1, ((0 : ℕ) : ℤ) * (dir h).2) = c := by
  ext <;> simp

/-- a cell with a free ray is not in a hole -/
theorem not_hole_of_ray {P : Finset Cell} {c : Cell} (h : Fin 4) (hf : ∀ i : ℕ, c + ((i : ℤ) * (dir h).1, (i : ℤ) * (dir h).2) ∉ P) : c ∉ holes P := by
  intro hc
  have key : ∀ i : ℕ, c + ((i : ℤ) * (dir h).1, (i : ℤ) * (dir h).2) ∈ holes P := by
    intro i
    induction i with
    | zero => rw [ray_zero]; exact hc
    | succ i ih =>
      refine hole_step ih (adj8_of_adj4 ?_) (hf (i + 1))
      rw [adj4_iff]; obtain ⟨x, y⟩ := c
      fin_cases h <;> simp [dir] <;> omega
  have hinj : Function.Injective fun i : ℕ => c + ((i : ℤ) * (dir h).1, (i : ℤ) * (dir h).2) := by
    intro i j hij
    have h1 := congrArg Prod.fst hij; have h2 := congrArg Prod.snd hij
    fin_cases h <;> simp [dir] at h1 h2 <;> omega
  exact Set.infinite_of_injective_forall_mem hinj key (holes_finite P)

theorem RayFree.outer {P : Finset Cell} {d : Dart} (h : RayFree P d) (hr : rc d ∈ P) : OuterBd P d := by
  have h0 := h 0
  simp only [rayC, Nat.cast_zero, zero_mul] at h0
  rw [show ((0 : ℤ), (0 : ℤ)) = 0 from rfl, add_zero] at h0
  exact ⟨⟨hr, h0⟩, not_hole_of_ray (d.2 + 1) h⟩

/-- **outermost edges**: from every cell of `P`, in every direction `h`, one comes to a last cell of `P` in this line -/
theorem exists_outermost {P : Finset Cell} {c : Cell} (hc : c ∈ P) (h : Fin 4) :
    ∃ i : ℕ, ∃ d : Dart, d.2 + 1 = h ∧ rc d = c + ((i : ℤ) * (dir h).1, (i : ℤ) * (dir h).2) ∧ rc d ∈ P ∧ RayFree P d ∧ OuterBd P d := by
  classical
  let f : ℕ → Cell := fun i => c + ((i : ℤ) * (dir h).1, (i : ℤ) * (dir h).2)
  have hinj : Function.Injective f := by
    intro i j hij
    have h1 := congrArg Prod.fst hij; have h2 := congrArg Prod.snd hij
    fin_cases h <;> simp [f, dir] at h1 h2 <;> omega
  have hfin : (f ⁻¹' (P : Set Cell)).Finite := (P.finite_toSet).preimage hinj.injOn
  obtain ⟨i, hi, hmax⟩ := Set.exists_max_image _ id hfin ⟨0, by show f 0 ∈ P; simp only [f]; rw [ray_zero]; exact hc⟩
  have e1 : (h + 3) + 1 = h := fin_c h
  have hray : RayFree P (rdart (f i) (h + 3)) := by
    intro j hj
    have e : rayC (rdart (f i) (h + 3)) j = f (i + 1 + j) := by
      unfold rayC; rw [lc_eq, rc_rdart]; unfold nrm; rw [rdart_dir, e1]
      ext <;> simp [f] <;> ring
    rw [e] at hj
    have := hmax _ hj; simp only [id] at this; omega
  exact ⟨i, rdart (f i) (h + 3), by rw [rdart_dir, e1], rc_rdart _ _, by rw [rc_rdart]; exact hi, hray, hray.outer (by rw [rc_rdart]; exact hi)⟩

/-- **maximum of a linear function** over the midpoints of all edges of cells of `P` is attained on the outer boundary -/
theorem exists_outer_max {P : Finset Cell} (u : Vec) {e : Dart} (he : rc e ∈ P ∨ lc e ∈ P) : ∃ d, OuterBd P d ∧ dot u (mid e) ≤ dot u (mid d) := by
  wlog h : rc e ∈ P generalizing e
  · obtain ⟨d, h1, h2⟩ := this (e := rev e) (.inl (by rw [rc_rev]; exact he.resolve_left h)) (by rw [rc_rev]; exact he.resolve_left h)
    exact ⟨d, h1, by rwa [mid_rev] at h2⟩
  -- the direction, perpendicular to the edge, in which the function does not decrease
  obtain ⟨g, hu, hs⟩ : ∃ g, 0 ≤ dot u (dir g) ∧ dot u (nrm e) ≤ dot u (dir g) := by
    unfold nrm
    rcases le_total 0 (dot u (dir (e.2 + 1))) with h1 | h1
    · exact ⟨_, h1, le_rfl⟩
    · have : dot u (dir (e.2 + 3)) = - dot u (dir (e.2 + 1)) := by
        generalize e.2 = k; fin_cases k <;> simp [dot, dir]
      exact ⟨e.2 + 3, by omega, by omega⟩
  obtain ⟨i, d, h1, h2, _, _, h5⟩ := exists_outermost h g
  refine ⟨d, h5, ?_⟩
  have hn : nrm d = dir g := by unfold nrm; rw [h1]
  have hp := mul_nonneg (Int.natCast_nonneg i) hu
  rw [mid_eq, mid_eq, h2, hn]
  generalize dir g = w at *; generalize nrm e = w' at *
  simp only [dot, ce, Prod.fst_add, Prod.snd_add] at *
  linarith

end Fences

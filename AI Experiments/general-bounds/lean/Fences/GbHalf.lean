import Fences.GbWind
import Fences.GbSym

/-!
# The grid of half cells

Every cell is divided into four quarters; in this grid the midpoints of edges and the centres of cells are vertices. A dart `d` consists of the two
halves `h1 d`, `h2 d`; `sp x h` is the dart from the centre of the cell `x` to the midpoint of its side in direction `h`.
-/

namespace Fences
open Finset

def h1 (d : Dart) : Dart := ((2 * d.1.1, 2 * d.1.2), d.2)
def h2 (d : Dart) : Dart := (mid d, d.2)
def ce (x : Cell) : Cell := (2 * x.1 + 1, 2 * x.2 + 1)
def sp (x : Cell) (h : Fin 4) : Dart := (ce x, h)
/-- from the side to the centre, in direction `h` -/
def ins (x : Cell) (h : Fin 4) : Dart := (ce x - dir h, h)
/-- the cell that contains a quarter -/
def par (q : Cell) : Cell := (q.1 / 2, q.2 / 2)

theorem dest_h1 (d : Dart) : dest (h1 d) = mid d := by
  obtain ⟨⟨x, y⟩, h⟩ := d; fin_cases h <;> simp [h1, dest, dir, mid] <;> omega
theorem dest_h2 (d : Dart) : dest (h2 d) = (2 * (dest d).1, 2 * (dest d).2) := by
  obtain ⟨⟨x, y⟩, h⟩ := d; fin_cases h <;> simp [h2, dest, dir, mid] <;> omega
theorem rev_h1 (d : Dart) : rev (h1 d) = h2 (rev d) := by
  unfold rev h2; rw [dest_h1]; exact Prod.ext (mid_rev d).symm rfl
theorem rev_h2 (d : Dart) : rev (h2 d) = h1 (rev d) := by
  rw [← rev_rev (h1 (rev d)), rev_h1, rev_rev]
theorem dest_sp (x : Cell) (h : Fin 4) : dest (sp x h) = ce x + dir h := rfl
theorem dest_ins (x : Cell) (h : Fin 4) : dest (ins x h) = ce x := by simp [ins, dest]
theorem rev_sp (x : Cell) (h : Fin 4) : rev (sp x h) = ins x (h + 2) := by
  refine Prod.ext ?_ rfl
  have : dir (h + 2) = - dir h := by fin_cases h <;> simp [dir]
  show ce x + dir h = ce x - dir (h + 2)
  rw [this, sub_neg_eq_add]

theorem dd2_h1 (d : Dart) : dd2 (h1 d) = 2 * dd2 d := by
  unfold dd2; rw [dest_h1]; simp only [h1, mid, det, Prod.fst_add, Prod.snd_add]; ring
theorem dd2_h2 (d : Dart) : dd2 (h2 d) = 2 * dd2 d := by
  unfold dd2; rw [dest_h2]; simp only [h2, mid, det, Prod.fst_add, Prod.snd_add]; ring

theorem par_h1 (d : Dart) : par (lc (h1 d)) = lc d ∧ par (rc (h1 d)) = rc d := by
  obtain ⟨⟨x, y⟩, h⟩ := d; fin_cases h <;> simp [h1, lc, rc, quad, par] <;> omega
theorem par_h2 (d : Dart) : par (lc (h2 d)) = lc d ∧ par (rc (h2 d)) = rc d := by
  obtain ⟨⟨x, y⟩, h⟩ := d; fin_cases h <;> simp [h2, lc, rc, quad, par, mid, dest, dir] <;> omega
theorem par_quad (x : Cell) (k : Fin 4) : par (quad (ce x) k) = x := by
  obtain ⟨x, y⟩ := x; fin_cases k <;> simp [ce, quad, par] <;> omega
theorem par_sp (x : Cell) (h : Fin 4) : par (lc (sp x h)) = x ∧ par (rc (sp x h)) = x := ⟨par_quad x _, par_quad x _⟩
theorem par_ins (x : Cell) (h : Fin 4) : par (lc (ins x h)) = x ∧ par (rc (ins x h)) = x := by
  rw [lc_dest, rc_dest, dest_ins]; exact ⟨par_quad x _, par_quad x _⟩

theorem quarter (q : Cell) : ∃ k, q = quad (ce (par q)) k := by
  obtain ⟨x, y⟩ := q
  rcases Int.emod_two_eq_zero_or_one x with h | h <;> rcases Int.emod_two_eq_zero_or_one y with h' | h'
  · exact ⟨2, by simp [quad, ce, par]; omega⟩
  · exact ⟨1, by simp [quad, ce, par]; omega⟩
  · exact ⟨3, by simp [quad, ce, par]; omega⟩
  · exact ⟨0, by simp [quad, ce, par]; omega⟩

/-- the two kinds of darts of the half grid -/
theorem half_cases (e : Dart) : (∃ d, e = h1 d ∨ e = h2 d) ∨ ∃ x h, e = sp x h ∨ e = rev (sp x h) := by
  obtain ⟨⟨x, y⟩, h⟩ := e
  have hx := Int.emod_two_eq_zero_or_one x
  have hy := Int.emod_two_eq_zero_or_one y
  simp only [rev_sp]
  fin_cases h
  · rcases hy with hy | hy
    · refine .inl ⟨((x / 2, y / 2), 0), ?_⟩
      rcases hx with hx | hx
      · left; simp [h1]; omega
      · right; simp [h2, mid, dest, dir]; omega
    · refine .inr ⟨(x / 2, y / 2), ?_⟩
      rcases hx with hx | hx
      · exact ⟨2, .inr (by simp [ins, ce, dir]; omega)⟩
      · exact ⟨0, .inl (by simp [sp, ce]; omega)⟩
  · rcases hx with hx | hx
    · refine .inl ⟨((x / 2, y / 2), 1), ?_⟩
      rcases hy with hy | hy
      · left; simp [h1]; omega
      · right; simp [h2, mid, dest, dir]; omega
    · refine .inr ⟨(x / 2, y / 2), ?_⟩
      rcases hy with hy | hy
      · exact ⟨3, .inr (by simp [ins, ce, dir]; omega)⟩
      · exact ⟨1, .inl (by simp [sp, ce]; omega)⟩
  · rcases hy with hy | hy
    · refine .inl ⟨(((x + 1) / 2, y / 2), 2), ?_⟩
      rcases hx with hx | hx
      · left; simp [h1]; omega
      · right; simp [h2, mid, dest, dir]; omega
    · refine .inr ⟨((x - 1) / 2, y / 2), ?_⟩
      rcases hx with hx | hx
      · exact ⟨0, .inr (by simp [ins, ce, dir]; omega)⟩
      · exact ⟨2, .inl (by simp [sp, ce]; omega)⟩
  · rcases hx with hx | hx
    · refine .inl ⟨((x / 2, (y + 1) / 2), 3), ?_⟩
      rcases hy with hy | hy
      · left; simp [h1]; omega
      · right; simp [h2, mid, dest, dir]; omega
    · refine .inr ⟨(x / 2, (y - 1) / 2), ?_⟩
      rcases hy with hy | hy
      · exact ⟨1, .inr (by simp [ins, ce, dir]; omega)⟩
      · exact ⟨3, .inl (by simp [sp, ce]; omega)⟩

/-- the midpoint of an edge, from the centre of the cell on the right -/
theorem mid_ce (d : Dart) : mid d = ce (rc d) + dir (d.2 + 1) ∧ mid d = ce (rc d) - dir (d.2 + 3) := by
  obtain ⟨⟨x, y⟩, h⟩ := d; fin_cases h <;> simp [mid, dest, dir, ce, rc, quad] <;> omega

/-- the passage from the cell `x` to its neighbour in direction `g` -/
theorem passage (x : Cell) (g : Fin 4) : ∃ d e e' : Dart, (e = h1 d ∨ e = h2 d) ∧ (e' = h1 d ∨ e' = h2 d) ∧
    lc e = lc (ins (x + dir g) g) ∧ rc e = lc (sp x g) ∧ lc e' = rc (ins (x + dir g) g) ∧ rc e' = rc (sp x g) := by
  obtain ⟨x, y⟩ := x
  fin_cases g
  · refine ⟨((x + 1, y + 1), 3), _, _, .inl rfl, .inr rfl, ?_⟩
    simp [h1, h2, mid, dest, dir, ins, sp, ce, lc, rc, quad]; omega
  · refine ⟨((x, y + 1), 0), _, _, .inl rfl, .inr rfl, ?_⟩
    simp [h1, h2, mid, dest, dir, ins, sp, ce, lc, rc, quad]; omega
  · refine ⟨((x, y), 1), _, _, .inl rfl, .inr rfl, ?_⟩
    simp [h1, h2, mid, dest, dir, ins, sp, ce, lc, rc, quad]; omega
  · refine ⟨((x + 1, y), 2), _, _, .inl rfl, .inr rfl, ?_⟩
    simp [h1, h2, mid, dest, dir, ins, sp, ce, lc, rc, quad]; omega

end Fences

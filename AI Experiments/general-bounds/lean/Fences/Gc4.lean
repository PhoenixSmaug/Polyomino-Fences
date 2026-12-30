import Fences.Gc3

/-!
# Complete orbits and orbits with one exchanged vector
-/

set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace Fences

/-- the eight images of the class `z = (a, c)` (each of the four twice if `c = 0`) -/
def orb (z : Vec) : List Vec :=
  [rotV 0 (z.1, z.2), rotV 0 (z.1, -z.2), rotV 1 (z.1, z.2), rotV 1 (z.1, -z.2), rotV 2 (z.1, z.2), rotV 2 (z.1, -z.2), rotV 3 (z.1, z.2), rotV 3 (z.1, -z.2)]

/-- a class with `a > c ≥ 0` -/
def Cl (z : Vec) : Prop := 0 ≤ z.2 ∧ z.2 < z.1

theorem Cl.abs {z : Vec} (h : Cl z) : |z.2| < z.1 := by rw [abs_of_nonneg h.1]; exact h.2
theorem Cl.abs' {z : Vec} (h : Cl z) : |-z.2| < z.1 := by rw [abs_neg]; exact h.abs

theorem orb_cls {z : Vec} (h : Cl z) : (orb z).map cls = List.replicate 8 z := by
  simp [orb, cls_rot _ h.abs, cls_rot _ h.abs', abs_of_nonneg h.1, List.replicate]

theorem mem_orb {z v : Vec} (h : Cl z) : v ∈ orb z ↔ ∃ k y, |y| = z.2 ∧ v = rotV k (z.1, y) := by
  constructor
  · intro hv
    simp only [orb, List.mem_cons, List.not_mem_nil, or_false] at hv
    have e := abs_of_nonneg h.1
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, _, by first | exact e | (rw [abs_neg]; exact e), rfl⟩
  · rintro ⟨k, y, hy, rfl⟩
    rcases (abs_eq h.1).mp hy with rfl | rfl <;> match k with | 0 => simp [orb] | 1 => simp [orb] | 2 => simp [orb] | 3 => simp [orb]

theorem Xs_orb {z : Vec} (h : Cl z) (N τ : ℕ) (k : Fin 4) : Xs N τ (orb z) k = if z.2 * N ≤ τ * z.1 then 2 * z.1 else 0 := by
  have a := fun k => arc_rot k h.abs
  have b := fun k => arc_rot k h.abs'
  simp only [Xs, orb, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, (a _).1, (a _).2.1, (a _).2.2.2, (b _).1, (b _).2.1, (b _).2.2.2, abs_neg, abs_of_nonneg h.1]
  by_cases hi : z.2 * N ≤ τ * z.1 <;> match k with | 0 => simp [hi]; try ring | 1 => simp [hi]; try ring | 2 => simp [hi]; try ring | 3 => simp [hi]; try ring

theorem Ys_orb {z : Vec} (h : Cl z) (N τ : ℕ) (k : Fin 4) : Ys N τ (orb z) k = 0 := by
  have a := fun k => arc_rot k h.abs
  have b := fun k => arc_rot k h.abs'
  simp only [Ys, orb, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, (a _).1, (a _).2.1, (a _).2.2.1, (a _).2.2.2, (b _).1, (b _).2.1, (b _).2.2.1, (b _).2.2.2, abs_neg, abs_of_nonneg h.1]
  by_cases hi : z.2 * N ≤ τ * z.1 <;> match k with | 0 => simp [hi] | 1 => simp [hi] | 2 => simp [hi] | 3 => simp [hi]

theorem sum_orb (z : Vec) : (orb z).sum = 0 := by
  simp only [orb, rotV, List.sum_cons, List.sum_nil]; ext <;> simp

theorem Bd_orb {z : Vec} (h : Cl z) (N τ : ℕ) : GcBd N τ (orb z) 0 0 :=
  ⟨fun k k' => by rw [Xs_orb h, Xs_orb h]; simp, fun k => by rw [Ys_orb h]; simp⟩

theorem Wsum_orb {z : Vec} (h : Cl z) : Wsum (orb z) = 0 := by rw [Wsum_frames]; simp [Ys_orb h]

/-! ### An orbit with one exchanged vector -/

/-- an exchange `s → d` inside the class `z`: into another arc, with the same contribution to `Wsum` -/
structure Mv (z s d : Vec) : Prop where
  cl : Cl z
  ex : ∃ k1 k2 y1 y2, k1 ≠ k2 ∧ |y1| = z.2 ∧ |y2| = z.2 ∧ s = rotV k1 (z.1, y1) ∧ d = rotV k2 (z.1, y2)
  w : Wsum [s] = Wsum [d]

def modo (z s d : Vec) : List Vec := d :: (orb z).erase s

theorem Mv.mem {z s d : Vec} (h : Mv z s d) : s ∈ orb z := by
  obtain ⟨k1, _, y1, _, _, h1, _, h2, _⟩ := h.ex; exact (mem_orb h.cl).mpr ⟨k1, y1, h1, h2⟩
theorem Mv.perm {z s d : Vec} (h : Mv z s d) : (s :: modo z s d).Perm (d :: orb z) :=
  (List.Perm.swap _ _ _).trans ((List.perm_cons_erase h.mem).symm.cons d)

theorem modo_cls {z s d : Vec} (h : Mv z s d) : ((modo z s d).map cls).Perm (List.replicate 8 z) := by
  obtain ⟨k1, k2, y1, y2, _, h1, h2, e1, e2⟩ := h.ex
  have p := h.perm.map cls
  have c1 : cls s = z := by rw [e1, cls_rot _ (by rw [h1]; exact h.cl.2), h1]
  have c2 : cls d = z := by rw [e2, cls_rot _ (by rw [h2]; exact h.cl.2), h2]
  rw [List.map_cons, List.map_cons, c1, c2, orb_cls h.cl] at p
  exact List.Perm.cons_inv p

theorem modo_sum {z s d : Vec} (h : Mv z s d) : (modo z s d).sum = d - s := by
  have := h.perm.sum_eq; rw [List.sum_cons, List.sum_cons, sum_orb, add_zero] at this
  exact eq_sub_of_add_eq' this

theorem modo_Wsum {z s d : Vec} (h : Mv z s d) : Wsum (modo z s d) = 0 := by
  have e := Wsum_perm h.perm
  rw [show s :: modo z s d = [s] ++ modo z s d from rfl, show d :: orb z = [d] ++ orb z from rfl, Wsum_append, Wsum_append, Wsum_orb h.cl, h.w] at e
  linarith

theorem modo_Bd {z s d : Vec} (h : Mv z s d) (N τ : ℕ) :
    GcBd N τ (modo z s d) (if z.2 * N ≤ τ * z.1 then 2 * z.1 else 0) (if z.2 * N ≤ τ * z.1 then z.2 else 0) := by
  obtain ⟨k1, k2, y1, y2, hk, h1, h2, e1, e2⟩ := h.ex
  obtain ⟨a1, a2, a3, a4⟩ := arc_rot k1 (a := z.1) (y := y1) (by rw [h1]; exact h.cl.2)
  obtain ⟨b1, b2, b3, b4⟩ := arc_rot k2 (a := z.1) (y := y2) (by rw [h2]; exact h.cl.2)
  rw [← e1] at a1 a2 a3 a4; rw [← e2] at b1 b2 b3 b4
  have ex : ∀ k, Xs N τ [s] k + Xs N τ (modo z s d) k = Xs N τ [d] k + Xs N τ (orb z) k := fun k => by
    rw [← Xs_append, ← Xs_append]; exact Xs_perm h.perm _ _ _
  have ey : ∀ k, Ys N τ [s] k + Ys N τ (modo z s d) k = Ys N τ [d] k + Ys N τ (orb z) k := fun k => by
    rw [← Ys_append, ← Ys_append]; exact Ys_perm h.perm _ _ _
  simp only [Xs_single, Ys_single, Xs_orb h.cl, Ys_orb h.cl, a1, a2, a3, a4, b1, b2, b3, b4, h1, h2] at ex ey
  have z0 := h.cl.1; have z1 := h.cl.2
  by_cases hi : z.2 * N ≤ τ * z.1
  · simp only [hi, and_true, ite_true] at ex ey ⊢
    constructor
    · intro k k'; have := ex k; have := ex k'
      split_ifs at * <;> omega
    · intro k; have := ey k
      split_ifs at this with q1 q2 q2
      · exact absurd (q1.trans q2.symm) hk
      · rw [show Ys N τ (modo z s d) k = -y1 by linarith, abs_neg, h1]
      · rw [show Ys N τ (modo z s d) k = y2 by linarith, h2]
      · rw [show Ys N τ (modo z s d) k = 0 by linarith, abs_zero]; exact z0
  · simp only [hi, and_false, ite_false] at ex ey ⊢
    exact ⟨fun k k' => by have := ex k; have := ex k'; omega, fun k => by rw [show Ys N τ (modo z s d) k = 0 by have := ey k; omega]; simp⟩

/-- the same with Euclidean norms: `2.83 > √8`, `1.415 > √2` -/
theorem modo_Q {z s d : Vec} (h : Mv z s d) {N τ : ℕ} (hi : z.2 * N ≤ τ * z.1) : GcQ N τ (modo z s d) (2.83 * z.1) (1.415 * z.2) := by
  obtain ⟨k1, k2, y1, y2, hk, h1, h2, e1, e2⟩ := h.ex
  obtain ⟨a1, a2, a3, a4⟩ := arc_rot k1 (a := z.1) (y := y1) (by rw [h1]; exact h.cl.2)
  obtain ⟨b1, b2, b3, b4⟩ := arc_rot k2 (a := z.1) (y := y2) (by rw [h2]; exact h.cl.2)
  rw [← e1] at a1 a2 a3 a4; rw [← e2] at b1 b2 b3 b4
  have ex : ∀ k, Xs N τ [s] k + Xs N τ (modo z s d) k = Xs N τ [d] k + Xs N τ (orb z) k := fun k => by
    rw [← Xs_append, ← Xs_append]; exact Xs_perm h.perm _ _ _
  have ey : ∀ k, Ys N τ [s] k + Ys N τ (modo z s d) k = Ys N τ [d] k + Ys N τ (orb z) k := fun k => by
    rw [← Ys_append, ← Ys_append]; exact Ys_perm h.perm _ _ _
  simp only [Xs_single, Ys_single, Xs_orb h.cl, Ys_orb h.cl, a1, a2, a3, a4, b1, b2, b3, b4, h1, h2, hi, and_true, ite_true] at ex ey
  have z0 : (0 : ℚ) ≤ z.2 := by exact_mod_cast h.cl.1
  have z1 : (0 : ℚ) ≤ z.1 := by exact_mod_cast h.cl.1.trans h.cl.2.le
  have q1 : (y1 : ℚ) ^ 2 = z.2 ^ 2 := by have := sq_abs y1; rw [h1] at this; exact_mod_cast this.symm
  have q2 : (y2 : ℚ) ^ 2 = z.2 ^ 2 := by have := sq_abs y2; rw [h2] at this; exact_mod_cast this.symm
  have ex' : ∀ k, (Xs N τ (modo z s d) k : ℚ) = 2 * z.1 + (if k2 = k then (z.1 : ℚ) else 0) - (if k1 = k then (z.1 : ℚ) else 0) := fun k => by
    have := ex k; have h3 : Xs N τ (modo z s d) k = 2 * z.1 + (if k2 = k then z.1 else 0) - (if k1 = k then z.1 else 0) := by linarith
    rw [h3]; push_cast; rfl
  have ey' : ∀ k, (Ys N τ (modo z s d) k : ℚ) = (if k2 = k then (y2 : ℚ) else 0) - (if k1 = k then (y1 : ℚ) else 0) := fun k => by
    have := ey k; have h3 : Ys N τ (modo z s d) k = (if k2 = k then y2 else 0) - (if k1 = k then y1 else 0) := by linarith
    rw [h3]; push_cast; rfl
  refine ⟨by positivity, by positivity, ?_, ?_⟩
  · simp only [ex', Fin.sum_univ_four]
    fin_cases k1 <;> fin_cases k2 <;> first | exact absurd rfl hk | (simp; nlinarith [sq_nonneg (z.1 : ℚ)])
  · simp only [ey', Fin.sum_univ_four]
    fin_cases k1 <;> fin_cases k2 <;> first | exact absurd rfl hk | (simp; nlinarith [sq_nonneg (z.2 : ℚ)])

theorem modo_count {z s d : Vec} (h : Mv z s d) (v : Vec) : (orb z).count v ≤ (modo z s d).count v + if v = s then 1 else 0 := by
  have := h.perm.count_eq v
  rw [List.count_cons, List.count_cons] at this
  by_cases e : v = s
  · subst e; simp at this ⊢; omega
  · have e' : (s == v) = false := by simpa using fun h => e h.symm
    simp only [e', e] at this ⊢; simp at this ⊢; omega

theorem count_orb {v : Vec} (h : cC v < cA v) : 1 ≤ (orb (cls v)).count v ∧ (cC v = 0 → 2 ≤ (orb (cls v)).count v) := by
  have hz : Cl (cls v) := ⟨cC_nonneg v, h⟩
  constructor
  · refine List.one_le_count_iff.mpr ((mem_orb hz).mpr ?_)
    rcases arc_cases v with ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩
    · exact ⟨0, cB v, cB_abs v, e⟩
    · exact ⟨1, cB v, cB_abs v, e⟩
    · exact ⟨2, cB v, cB_abs v, e⟩
    · exact ⟨3, cB v, cB_abs v, e⟩
  · intro h0
    have hb : cB v = 0 := by rw [← abs_eq_zero, cB_abs, h0]
    rcases arc_cases v with ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;>
    · rw [hb] at e; simp only [orb, cls, h0, neg_zero, rotV]
      generalize cA v = a at e; subst e
      simp [List.count_cons]
      try omega

/-! ### The four kinds of exchanges -/

theorem mv_mk {z : Vec} (hz : Cl z) {k1 k2 : Fin 4} {y1 y2 : ℤ} (hk : k1 ≠ k2) (h1 : |y1| = z.2) (h2 : |y2| = z.2)
    (hw : (if k1 = 0 ∨ k1 = 2 then y1 else -y1) = (if k2 = 0 ∨ k2 = 2 then y2 else -y2)) : Mv z (rotV k1 (z.1, y1)) (rotV k2 (z.1, y2)) := by
  refine ⟨hz, ⟨k1, k2, y1, y2, hk, h1, h2, rfl, rfl⟩, ?_⟩
  obtain ⟨a1, _, a3, _⟩ := arc_rot k1 (a := z.1) (y := y1) (by rw [h1]; exact hz.2)
  obtain ⟨b1, _, b3, _⟩ := arc_rot k2 (a := z.1) (y := y2) (by rw [h2]; exact hz.2)
  simp only [Wsum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, a1, a3, b1, b3, add_zero]; exact hw

/-- the direction `(1, 1)` for `true`, `(1, -1)` for `false` -/
def dirV (b : Bool) : Vec := if b then (1, 1) else (1, -1)

/-- exchanges with the shift `±(a - c)` in both diagonal directions; the exchanged vector lies in the quadrant SE resp. NE -/
theorem small_mv {z : Vec} (hz : Cl z) (b p : Bool) : ∃ s d, Mv z s d ∧ d - s = ((if p then 1 else -1) * (z.1 - z.2)) • dirV b ∧
    s.2 * (dirV b).2 ≤ 0 ∧ (0 < z.2 → s.2 * (dirV b).2 < 0) := by
  obtain ⟨a, c⟩ := z
  have e : |c| = c := abs_of_nonneg hz.1
  have e' : |-c| = c := by rw [abs_neg, e]
  have h0 : 0 ≤ c := hz.1; have h1 : c < a := hz.2
  cases b <;> cases p
  · exact ⟨_, _, mv_mk hz (k1 := 0) (k2 := 1) (by decide) e e' (by simp), by ext <;> simp [rotV, dirV], by simp [rotV, dirV]; omega, by simp [rotV, dirV]⟩
  · exact ⟨_, _, mv_mk hz (k1 := 1) (k2 := 0) (by decide) e' e (by simp), by ext <;> simp [rotV, dirV], by simp [rotV, dirV]; omega, by simp [rotV, dirV]; omega⟩
  · exact ⟨_, _, mv_mk hz (k1 := 0) (k2 := 3) (by decide) e' e (by simp), by ext <;> simp [rotV, dirV] <;> ring, by simp [rotV, dirV]; omega, by simp [rotV, dirV]⟩
  · exact ⟨_, _, mv_mk hz (k1 := 3) (k2 := 0) (by decide) e e' (by simp), by ext <;> simp [rotV, dirV] <;> ring, by simp [rotV, dirV]; omega, by simp [rotV, dirV]; omega⟩

/-- exchanges with the shift `±(a + c)` -/
theorem big_mv {z : Vec} (hz : Cl z) (b p : Bool) : ∃ s d, Mv z s d ∧ d - s = ((if p then 1 else -1) * (z.1 + z.2)) • dirV b := by
  obtain ⟨a, c⟩ := z
  have e : |c| = c := abs_of_nonneg hz.1
  have e' : |-c| = c := by rw [abs_neg, e]
  cases b <;> cases p
  · exact ⟨_, _, mv_mk hz (k1 := 0) (k2 := 1) (by decide) e' e (by simp), by ext <;> simp [rotV, dirV] <;> ring⟩
  · exact ⟨_, _, mv_mk hz (k1 := 1) (k2 := 0) (by decide) e e' (by simp), by ext <;> simp [rotV, dirV] <;> ring⟩
  · exact ⟨_, _, mv_mk hz (k1 := 0) (k2 := 3) (by decide) e e' (by simp), by ext <;> simp [rotV, dirV] <;> ring⟩
  · exact ⟨_, _, mv_mk hz (k1 := 3) (k2 := 0) (by decide) e' e (by simp), by ext <;> simp [rotV, dirV] <;> ring⟩

end Fences

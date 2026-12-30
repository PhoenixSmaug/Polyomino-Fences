import Fences.Gl18
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Data.Rat.Defs

/-!
# OrderStatement, part 4: sorting an arc by direction and rank
-/

namespace Fences
open Finset Win Fences.Dist

theorem mu2_geL (L : List Vec) {e c : Vec} (h : cls e = c) : ((L.countP fun v => cls v = c : ℕ) : ℤ) * c.1 ≤ mu2 L e := by
  induction L with
  | nil => simp [mu2]
  | cons v L ih =>
    rw [mu2_cons, List.countP_cons]
    by_cases hv : cls v = c
    · have h1 : det (cls v) (cls e) = 0 := by rw [hv, h, det_self]
      have h2 : cA v = c.1 := congrArg Prod.fst hv
      rw [ite_eq_left h1, h2]; simp only [hv, decide_true, ite_true]; push_cast; linarith
    · have : (0 : ℤ) ≤ if det (cls v) (cls e) = 0 then cA v else 0 := by split_ifs; exacts [cA_nonneg v, le_rfl]
      simp only [hv, decide_false, Bool.false_eq_true, ite_false, add_zero]; linarith

/-- slope and rank -/
def key (q : Fin 4) (x : Itm) : ℚ ×ₗ ℕ := toLex (((ur q x.1).2 : ℚ) / ((ur q x.1).1 : ℚ), x.2.2)

section
variable {n : ℕ} {l : List Opt3} {X : Finset Cell} {E : Fin 4 → List Vec} {K : Fin 4 → List (Vec × ℤ)} {F : Vec → (Σ _ : Fin 4, Vec) → Multiset (Opt3 × ℕ)}

/-- in one arc the key compares directions first, then ranks -/
theorem key_cmp (hI : IsInput n (inputM l)) (hB : IsBalanced n (inputM l) E K) {q : Fin 4} {x y : Itm} (hx : x.1 ∈ E q) (hy : y.1 ∈ E q) :
    (key q x < key q y ↔ 0 < det x.1 y.1 ∨ (det x.1 y.1 = 0 ∧ x.2.2 < y.2.2)) ∧ (key q x ≤ key q y ↔ 0 < det x.1 y.1 ∨ (det x.1 y.1 = 0 ∧ x.2.2 ≤ y.2.2)) := by
  obtain ⟨a, b, e1, p1, _⟩ := frame_E hI hB hx
  obtain ⟨a', b', e2, p2, _⟩ := frame_E hI hB hy
  have q1 : (0 : ℚ) < a := by exact_mod_cast p1
  have q2 : (0 : ℚ) < a' := by exact_mod_cast p2
  have h1 : ((b : ℚ) / a < (b' : ℚ) / a') ↔ 0 < det x.1 y.1 := by
    rw [div_lt_div_iff₀ q1 q2, e1, e2, rot_det]; simp only [det]
    constructor
    · intro h; have : b * a' < b' * a := by exact_mod_cast h
      linarith
    · intro h; have : b * a' < b' * a := by linarith
      exact_mod_cast this
  have h2 : ((b : ℚ) / a = (b' : ℚ) / a') ↔ det x.1 y.1 = 0 := by
    rw [div_eq_div_iff q1.ne' q2.ne', e1, e2, rot_det]; simp only [det]
    constructor
    · intro h; have : b * a' = b' * a := by exact_mod_cast h
      linarith
    · intro h; have : b * a' = b' * a := by linarith
      exact_mod_cast this
  unfold key
  rw [Prod.Lex.toLex_lt_toLex, Prod.Lex.toLex_le_toLex]
  simp only
  have u1 : ur q x.1 = (a, b) := by rw [e1, ur_rot]
  have u2 : ur q y.1 = (a', b') := by rw [e2, ur_rot]
  rw [u1, u2]
  exact ⟨by rw [h1, h2], by rw [h1, h2]⟩

/-- the order condition for two neighbours -/
def Nxt (n : ℕ) (l : List Opt3) (v v' : Vec) (y y' : Opt3) : Prop :=
  cC v < cA v → cC v' < cA v' → (det v v' = 0 ∧ 72 * (n : ℤ) ^ 2 < mu2 (vecs l) v) ∨ Cln n l y ∨ Cln n l y'

theorem arc_sorted (hn : 50 ≤ n) (hG : IsGood n l X) (hC : HasClean n l) (hB : IsBalanced n (inputM l) E K) (hF : ∀ c, Dst n l E c (F c)) (q : Fin 4) :
    ∃ Z : List Itm, (Z : Multiset Itm) = Wq E F q ∧ (Z.map Prod.fst).Pairwise (fun v w => 0 ≤ det v w) ∧ Z.IsChain fun x x' => Nxt n l x.1 x'.1 x.2.1 x'.2.1 := by
  have hI := input n l X hn hG hC
  obtain ⟨α, hα, h1, h2, hst⟩ := steep_eq hn
  set le : Itm → Itm → Bool := fun x y => decide (key q x ≤ key q y) with hle
  set Z := (Wq E F q).toList.mergeSort le with hZ
  have hZW : (Z : Multiset Itm) = Wq E F q := by
    rw [hZ, Multiset.coe_eq_coe.mpr (List.mergeSort_perm _ _), Multiset.coe_toList]
  have hmem : ∀ x, x ∈ Z ↔ x ∈ Wq E F q := fun x => by rw [← hZW, Multiset.mem_coe]
  have hsort : Z.Pairwise fun x y => key q x ≤ key q y := by
    have := List.pairwise_mergeSort (le := le) (fun a b c h h' => by simp only [hle, decide_eq_true_eq] at *; exact h.trans h')
      (fun a b => by simp only [hle, Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _) (Wq E F q).toList
    exact this.imp fun h => by simpa [hle] using h
  have hE : ∀ x ∈ Wq E F q, x.1 ∈ E q := fun x h => (mem_Wq.mp h).1
  refine ⟨Z, hZW, ?_, ?_⟩
  · rw [List.pairwise_map]
    refine hsort.imp_of_mem fun hx hy h => ?_
    rcases (key_cmp hI hB (hE _ ((hmem _).mp hx)) (hE _ ((hmem _).mp hy))).2.mp h with h | h
    exacts [h.le, h.1.ge]
  · rw [List.isChain_iff_forall_rel_of_append_cons_cons]
    intro x x' A B hs p1 p2
    have mx : x ∈ Wq E F q := (hmem x).mp (by rw [hs]; simp)
    have mx' : x' ∈ Wq E F q := (hmem x').mp (by rw [hs]; simp)
    have hsort' := hsort
    rw [hs, List.pairwise_append] at hsort'
    obtain ⟨_, so2, so3⟩ := hsort'
    obtain ⟨so4, so5⟩ := List.pairwise_cons.mp so2
    have so6 := (List.pairwise_cons.mp so5).1
    have kle := so4 x' (by simp)
    have gap : ∀ z ∈ Wq E F q, key q x < key q z → key q z < key q x' → False := by
      intro z hz k1 k2
      have := (hmem z).mpr hz
      rw [hs] at this; simp only [List.mem_append, List.mem_cons] at this
      rcases this with h | rfl | rfl | h
      · exact absurd (so3 z h x (by simp)) (not_le.mpr k1)
      · exact lt_irrefl _ k1
      · exact lt_irrefl _ k2
      · exact absurd (so6 z h) (not_le.mpr k2)
    have cmp := fun {x y : Itm} (hx : x ∈ Wq E F q) (hy : y ∈ Wq E F q) => key_cmp (l := l) hI hB (hE x hx) (hE y hy)
    -- parallel vectors of the arc: signs of determinants with a third one
    have third : ∀ a b c : Itm, a ∈ Wq E F q → b ∈ Wq E F q → c ∈ Wq E F q → det a.1 b.1 = 0 → (0 < det a.1 c.1 ↔ 0 < det b.1 c.1) ∧ (0 < det c.1 a.1 ↔ 0 < det c.1 b.1) := by
      intro a b c ha hb hc hd
      obtain ⟨xa, ya, e1, r1, _⟩ := frame_E hI hB (hE a ha)
      obtain ⟨xb, yb, e2, r2, _⟩ := frame_E hI hB (hE b hb)
      obtain ⟨xc, yc, e3, r3, _⟩ := frame_E hI hB (hE c hc)
      rw [e1, e2, rot_det] at hd; rw [e1, e2, e3, rot_det, rot_det, rot_det, rot_det]
      simp only [det] at *
      have k1 : xb * (xa * yc - ya * xc) = xa * (xb * yc - yb * xc) := by linear_combination xc * hd
      have k2 : xb * (xc * ya - yc * xa) = xa * (xc * yb - yc * xb) := by linear_combination (-xc) * hd
      constructor
      · constructor <;> intro h
        · exact pos_of_mul_pos_right (by rw [← k1]; exact mul_pos r2 h) r1.le
        · exact pos_of_mul_pos_right (by rw [k1]; exact mul_pos r1 h) r2.le
      · constructor <;> intro h
        · exact pos_of_mul_pos_right (by rw [← k2]; exact mul_pos r2 h) r1.le
        · exact pos_of_mul_pos_right (by rw [k2]; exact mul_pos r1 h) r2.le
    rcases (cmp mx mx').2.mp kle with hd | ⟨hd, hr⟩
    · -- different directions
      right
      by_cases s1 : cls x.1 = steepC n
      · by_cases s2 : cls x'.1 = steepC n
        · -- a vector between the two steep ones
          exfalso
          obtain ⟨w, w0, w1, w2, w3⟩ : ∃ w : Vec, 0 ≤ w.2 ∧ w.2 < w.1 ∧ 16 ≤ (inputM l).count (w, 0) ∧ w.2 * (2 * α) < w.1 * (2 * α - 2) := by
            rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
            · refine ⟨((n : ℤ) + (2 : ℕ), (n : ℤ) - (2 : ℕ)), by push_cast; omega, by push_cast; omega, hI.long 2 le_rfl (by omega) (by omega), ?_⟩
              have : (n : ℤ) = 2 * α := by omega
              push_cast; rw [this]; nlinarith
            · refine ⟨((n : ℤ) + (3 : ℕ), (n : ℤ) - (3 : ℕ)), by push_cast; omega, by push_cast; omega, hI.long 3 (by norm_num) (by omega) (by omega), ?_⟩
              have : (n : ℤ) = 2 * α - 1 := by omega
              push_cast; rw [this]; nlinarith
          have hin := present hB w0 w1 (.inl w2) q (abs_of_nonneg w0)
          obtain ⟨z, hz, ez⟩ : ∃ z ∈ Wq E F q, z.1 = rotV q (w.1, w.2) := by
            have : rotV q (w.1, w.2) ∈ (Wq E F q).map Prod.fst := by rw [Wq_fst hF]; exact hin
            exact Multiset.mem_map.mp this
          obtain ⟨_, _, a, ea, ha, _⟩ := plC_frame hI hB (plC_mem (hE x mx))
          obtain ⟨_, _, b, eb, hb, _⟩ := plC_frame hI hB (plC_mem (hE x' mx'))
          rw [s1, hst] at ea ha; rw [s2, hst] at eb hb
          simp only at ea ha eb hb
          rw [ea, eb, rot_det] at hd
          simp only [det] at hd
          have hab : a < b := by
            by_contra hc
            have := mul_nonneg (show 0 ≤ 2 * α by omega) (sub_nonneg.mpr (not_lt.mp hc)); linarith
          have ea' : a = -(2 * α - 2) := by have := abs_cases a; have := abs_cases b; omega
          have eb' : b = 2 * α - 2 := by have := abs_cases a; have := abs_cases b; omega
          refine gap z hz ((cmp mx hz).1.mpr (.inl ?_)) ((cmp hz mx').1.mpr (.inl ?_))
          · rw [ea, ez, rot_det, ea']; simp only [det]
            have := mul_nonneg (show 0 ≤ 2 * α by omega) w0
            have := mul_pos (show 0 < 2 * α - 2 by omega) (show 0 < w.1 by omega); linarith
          · rw [eb, ez, rot_det, eb']; simp only [det]; linarith
        · obtain ⟨r, r1, r2, _⟩ := rank_arc hn hG hC hB hF mx' p2 s2
          obtain ⟨z, hz, dz, rz⟩ := r2 0 (Nat.zero_le _)
          have r0 : x'.2.2 = 0 := by
            by_contra hne
            refine gap z hz ((cmp mx hz).1.mpr (.inl (((third x' z x mx' hz mx dz).2).mp hd))) ((cmp hz mx').1.mpr (.inr ⟨par_symm dz, by omega⟩))
          exact .inr ((r1 x' mx' p2 (det_self _)).2 (by omega))
      · obtain ⟨r, r1, r2, _⟩ := rank_arc hn hG hC hB hF mx p1 s1
        obtain ⟨z, hz, dz, rz⟩ := r2 r le_rfl
        have r3 := r1 x mx p1 (det_self _)
        have r0 : x.2.2 = 2 * r := by
          by_contra hne
          refine gap z hz ((cmp mx hz).1.mpr (.inr ⟨dz, by omega⟩)) ((cmp hz mx').1.mpr (.inl (((third x z x' mx hz mx' dz).1).mp hd)))
        exact .inl (r3.2 (by omega))
    · -- the same direction
      by_cases s1 : cls x.1 = steepC n
      · refine .inl ⟨hd, ?_⟩
        have k1 := mu2_geL (vecs l) s1
        have k2 : (100 * (n : ℤ) ^ 2) ≤ ((vecs l).countP fun v => cls v = steepC n : ℕ) := by exact_mod_cast hG.steep
        have k3 : (steepC n).1 = 2 * α := by rw [hst]
        rw [k3] at k1
        have : 0 < (n : ℤ) ^ 2 := by positivity
        nlinarith
      · obtain ⟨r, r1, r2, r3⟩ := rank_arc hn hG hC hB hF mx p1 s1
        by_contra hcon
        push Not at hcon
        obtain ⟨n1, n2, n3⟩ := hcon
        have a1 := r1 x mx p1 (det_self _); have a2 := r1 x' mx' p2 hd
        have o1 : x.2.2 % 2 = 1 := by by_contra h; exact n2 (a1.2 (by omega))
        have o2 : x'.2.2 % 2 = 1 := by by_contra h; exact n3 (a2.2 (by omega))
        rcases Nat.lt_or_ge x.2.2 x'.2.2 with h | h
        · obtain ⟨z, hz, dz, rz⟩ := r2 ((x.2.2 + 1) / 2) (by omega)
          refine gap z hz ((cmp mx hz).1.mpr (.inr ⟨dz, by omega⟩)) ((cmp hz mx').1.mpr (.inr ⟨?_, by omega⟩))
          obtain ⟨t1, t2⟩ := third x z x' mx hz mx' dz
          have e1 : ¬ 0 < det z.1 x'.1 := fun h => by have := t1.mpr h; omega
          have e2 : ¬ 0 < det x'.1 z.1 := fun h => by have := t2.mpr h; rw [det_swap] at this; omega
          rw [det_swap] at e2; omega
        · rcases r3 with r3 | r3
          · exact absurd r3 (not_lt.mpr (n1 hd))
          · have := r3 x.2.2 o1
            rw [← hZW, hs, Multiset.coe_countP, List.countP_append, List.countP_cons, List.countP_cons] at this
            have e1 : det x.1 x.1 = 0 := det_self _
            have e2 : x'.2.2 = x.2.2 := by omega
            simp only [e1, hd, e2, true_and, decide_true, ite_true] at this; omega
end

end Fences

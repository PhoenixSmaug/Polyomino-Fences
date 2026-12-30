import Fences.Gd1
import Fences.GrF

/-!
# Parity (Lemma 2.7) and corner moves (Lemma 9.9)
-/

namespace Fences
open Finset

theorem nxt_turn (P : Finset Cell) (d : Dart) : (4 : ℤ) ∣ ((nxt P d).2.val : ℤ) - d.2.val - tn P d := by
  have h3 : ∀ h : Fin 4, (4 : ℤ) ∣ ((h + 3).val : ℤ) - h.val - (-1) := by decide
  have h1 : ∀ h : Fin 4, (4 : ℤ) ∣ ((h + 1).val : ℤ) - h.val - 1 := by decide
  unfold nxt nd tn; simp only
  split_ifs
  · exact h1 _
  · simp
  · exact h3 _

/-- the rotation modulo 4 is given by the directions of the two edges -/
theorem optD_mod (P : Finset Cell) (a : Dart) (k : ℕ) : (4 : ℤ) ∣ optD P a k - 2 - (((It P a k).2.val : ℤ) - a.2.val) := by
  unfold optD
  induction k with
  | zero => simp [It]
  | succ k ih =>
    rw [sum_range_succ, It_succ]
    have := nxt_turn P (It P a k); omega

/-- `v` and `B` in terms of the inner end points -/
theorem optV_inner (P : Finset Cell) (a : Dart) {k : ℕ} (hk : 1 ≤ k) : ∃ x y : ℤ, optB P a k = x + y ∧
    (optV P a k).1 = 2 * x + (dir a.2).1 + (dir (It P a k).2).1 ∧ (optV P a k).2 = 2 * y + (dir a.2).2 + (dir (It P a k).2).2 := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have h := It_start P a n
  refine ⟨(It P a (n + 1)).1.1 - (dest a).1, (It P a (n + 1)).1.2 - (dest a).2, ?_, ?_, ?_⟩
  · unfold optB; rw [Nat.add_sub_cancel, ← h]; ring
  · simp only [optV, mid, dest, Prod.fst_sub, Prod.fst_add]; ring
  · simp only [optV, mid, dest, Prod.snd_sub, Prod.snd_add]; ring

theorem parity_pure : ParityPureStatement := by
  intro P a k hk h
  obtain ⟨x, y, hB, h1, h2⟩ := optV_inner P a hk
  have hD := optD_mod P a k
  have e1 := abs_cases (optV P a k).1; have e2 := abs_cases (optV P a k).2
  unfold absV; rw [hB]
  generalize |(optV P a k).1| = u at *; generalize |(optV P a k).2| = w at *
  generalize (optV P a k).1 = X at *; generalize (optV P a k).2 = Y at *
  generalize (It P a k).2 = q at *; generalize a.2 = p at *; generalize optD P a k = D at *
  clear hB
  rcases h with rfl | rfl
  · fin_cases q <;> simp [dir, Int.even_iff] at * <;> omega
  · fin_cases p <;> simp [dir, Int.even_iff] at * <;> omega

theorem parity_mixed : ParityMixedStatement := by
  intro P a k hk h
  obtain ⟨x, y, hB, h1, h2⟩ := optV_inner P a hk
  have hD := optD_mod P a k
  have e1 := abs_cases (optV P a k).1; have e2 := abs_cases (optV P a k).2
  unfold absV dot nrm; rw [hB]
  generalize |(optV P a k).1| = u at *; generalize |(optV P a k).2| = w at *
  generalize (optV P a k).1 = X at *; generalize (optV P a k).2 = Y at *
  generalize (It P a k).2 = q at *; generalize a.2 = p at *; generalize optD P a k = D at *
  clear hB
  rcases h with rfl | rfl
  · fin_cases p <;> simp [dir, Int.odd_iff] at * <;> omega
  · fin_cases p <;> simp [dir, Int.odd_iff] at * <;> omega

theorem tn_det (P : Finset Cell) (d : Dart) : tn P d = det (dir d.2) (dir (nxt P d).2) := by
  unfold tn nxt nd; simp only
  have h1 : ∀ h : Fin 4, 1 = det (dir h) (dir (h + 1)) := by decide
  have h0 : ∀ h : Fin 4, 0 = det (dir h) (dir h) := by decide
  have h3 : ∀ h : Fin 4, -1 = det (dir h) (dir (h + 3)) := by decide
  split_ifs
  exacts [h1 _, h0 _, h3 _]

theorem corner_out : CornerOutStatement := by
  intro P a k hk
  refine ⟨?_, by unfold optD; rw [sum_range_succ]; ring⟩
  have e1 := opt_area' P a k hk; have e2 := opt_area' P a (k + 1) (by omega)
  rw [sum_range_succ] at e2
  rw [tn_det, ← It_succ]
  have h := It_start P a k
  unfold optV
  generalize optd P a k = u at *; generalize optd P a (k + 1) = u' at *
  generalize (∑ j ∈ range (k + 1), dd (It P a j)) = S at *
  generalize It P a k = b at *; generalize It P a (k + 1) = c at *
  obtain ⟨c1, c2⟩ := c; simp only at h; subst h
  simp only [dd, det, mid, dest, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at *; linarith

theorem corner_in : CornerInStatement := by
  intro P a k hk
  refine ⟨?_, by unfold optD; rw [sum_range_succ']; simp only [It_succ', It_zero]; ring⟩
  have e1 := opt_area' P (nxt P a) k hk; have e2 := opt_area' P a (k + 1) (by omega)
  rw [sum_range_succ'] at e2
  simp only [It_succ', It_zero] at e2
  rw [tn_det]
  unfold optV; simp only [It_succ', It_zero]
  have h : (nxt P a).1 = dest a := rfl
  generalize optd P a (k + 1) = u at *; generalize optd P (nxt P a) k = u' at *
  generalize (∑ j ∈ range (k + 1), dd (It P (nxt P a) j)) = S at *
  generalize It P (nxt P a) k = b at *; generalize nxt P a = c at *
  obtain ⟨c1, c2⟩ := c; simp only at h; subst h
  simp only [dd, det, mid, dest, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at *; linarith

theorem corner_next : CornerNextStatement := by
  intro P d h1 h2
  have e : quad (dest d) (d.2 + 3) = rc d + dir d.2 := by
    obtain ⟨⟨x, y⟩, h⟩ := d; fin_cases h <;> simp [rc, quad, dest, dir] <;> ring
  rw [← e] at h2
  have hn : nxt P d = (dest d, d.2 + 3) := by unfold nxt nd; rw [ite_eq_left h2]
  refine ⟨hn, by unfold tn; rw [ite_eq_left h2], ?_⟩
  rw [hn, rc_dest d]; unfold rc; simp only; rw [fin_33]

end Fences

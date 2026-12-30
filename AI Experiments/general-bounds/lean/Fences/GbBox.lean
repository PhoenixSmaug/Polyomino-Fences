import Fences.Reps

/-!
# The bounding box of a polyomino: width + height ≤ n + 1
-/

namespace Fences
open Finset

theorem exists_bbox : ∀ (n : ℕ) (P : Finset Cell), IsPolyomino n P → ∃ X0 X1 Y0 Y1 : ℤ, X0 < X1 ∧ Y0 < Y1 ∧ (X1 - X0) + (Y1 - Y0) ≤ n + 1 ∧
    ∀ c ∈ P, X0 ≤ c.1 ∧ c.1 < X1 ∧ Y0 ≤ c.2 ∧ c.2 < Y1 := by
  intro n
  induction n with
  | zero => rintro P ⟨h, h', _⟩; rw [card_eq_zero.mp h] at h'; simp at h'
  | succ n ih =>
      rintro P ⟨hn, hc⟩
      by_cases h2 : 2 ≤ P.card
      · obtain ⟨c, hcP, h1, p, hp, hpc⟩ := exists_erase hc h2
        obtain ⟨X0, X1, Y0, Y1, hX, hY, hs, hb⟩ := ih (P.erase c) ⟨by rw [card_erase_of_mem hcP, hn]; rfl, h1⟩
        have hp' := hb p hp
        have h3 := adj4_iff.mp hpc
        simp only [Prod.ext_iff] at h3
        refine ⟨min X0 c.1, max X1 (c.1 + 1), min Y0 c.2, max Y1 (c.2 + 1), by omega, by omega, by push_cast; omega, fun d hd => ?_⟩
        by_cases h : d = c
        · subst h; omega
        · have := hb d (mem_erase.mpr ⟨h, hd⟩); omega
      · obtain ⟨c, rfl⟩ := card_eq_one.mp (by omega : P.card = 1)
        refine ⟨c.1, c.1 + 1, c.2, c.2 + 1, by omega, by omega, ?_, by simp⟩
        push_cast; omega

end Fences

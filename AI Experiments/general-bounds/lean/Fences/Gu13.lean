import Fences.G5
import Fences.G6
import Fences.Gu5
import Fences.Gu6
import Fences.Gu11
import Fences.Gu12

/-! # The main statements -/

namespace Fences.GU
open Finset

example : OrbitStatement := orbit_statement
example : GlueStatement := glue_statement
example : LinearStatement := linear_statement
example : PathStatement := path_statement
example : DecStatement := dec_statement

/-- **Theorem 6.1** -/
theorem upper_statement : UpperStatement := by
  intro n F R h5 hF hR
  by_cases h : n ≤ 11
  · interval_cases n
    · have h1 := Nat.lt_succ_iff.mp (K5.upper hF hR); rw [card_5 hF]
      exact (Nat.mul_le_mul_left 25 h1).trans (by decide)
    · have h1 := Nat.lt_succ_iff.mp (K6.upper hF hR); rw [card_6 hF]
      exact (Nat.mul_le_mul_left 25 h1).trans (by decide)
    · exact upper_7 hF hR
    · exact upper_8 hF hR
    · exact upper_9 hF hR
    · exact upper_10 hF hR
    · exact upper_11 hF hR
  · by_cases h' : n ≤ 100
    · exact upper_mid (by omega) h' hF hR
    · exact upper_large (by omega) hF hR

/-- the number of pieces of a fence is the number of free `n`-ominoes -/
theorem fence_card {n : ℕ} {F : Finset (Finset Cell)} (hF : IsFence n F) : freeCount n = F.card := by
  classical
  have h : {C : Set (Finset Cell) | ∃ P, IsPolyomino n P ∧ C = {Q | Congruent P Q}} = (fun P => {Q | Congruent P Q}) '' (F : Set (Finset Cell)) := by
    ext C; constructor
    · rintro ⟨P, hP, rfl⟩
      obtain ⟨Q, h1, h2, _⟩ := fence_unique hF hP
      exact ⟨Q, h1, Set.ext fun X => ⟨fun h => h2.symm.trans h, fun h => h2.trans h⟩⟩
    · rintro ⟨P, hP, rfl⟩; exact ⟨P, hF.pieces P hP, rfl⟩
  unfold freeCount
  rw [h, Set.InjOn.ncard_image, Set.ncard_coe_finset]
  intro P hP Q hQ e
  have h1 : Q ∈ {X | Congruent Q X} := ⟨false, false, false, 0, by simp [sym]⟩
  exact fence_incongruent hF hP hQ ((Set.ext_iff.mp e Q).mpr h1)

theorem optimum_statement : OptimumStatement := by
  rintro n X h5 ⟨⟨F, hF, ⟨R, hR, hc⟩, _⟩, _⟩
  rw [fence_card hF, ← hc]; exact upper_statement n F R h5 hF hR

end Fences.GU
#print axioms Fences.GU.upper_statement
#print axioms Fences.GU.optimum_statement


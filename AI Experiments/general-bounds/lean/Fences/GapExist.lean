import Fences.GapAll
import Fences.GbAll

/-!
# `F_opt(n)` exists for every `n ≥ 50`

So `GapStatement` is not empty. Four steep pieces, each with a positive corner option, form a selection.
-/

namespace Fences
open Finset

theorem exists_selection {n : ℕ} (hn : 50 ≤ n) : ∃ l, IsSelection n l := by
  classical
  obtain ⟨I, _, hI⟩ := exists_reps n ∅ (by simp) (by simp)
  obtain ⟨J, hJ, hs, hc⟩ := GE.many_steep hn hI
  have hopt : ∀ P ∈ J, ∃ a k, IsOuterOpt P a k ∧ optD P a k = 1 := fun P hP => by
    obtain ⟨_, _, _, _, t3, ⟨a, k, ho, rfl⟩, _, _, _, _, h3, _⟩ := (hs P hP).ex
    exact ⟨a, k, ho, h3.2.2.1⟩
  choose! a k ho hD using hopt
  have h4 : 8 ≤ J.card := by
    have : 1 ≤ n ^ 4 := Nat.one_le_pow _ _ (by omega)
    omega
  -- four of the pieces have the same parity
  obtain ⟨S, hS, hS4, hp⟩ : ∃ S ⊆ J, S.card = 4 ∧ ((∀ P ∈ S, Even (optB P (a P) (k P))) ∨ ∀ P ∈ S, ¬ Even (optB P (a P) (k P))) := by
    have h := card_filter_add_card_filter_not (s := J) (fun P => Even (optB P (a P) (k P)))
    rcases le_or_gt 4 (J.filter fun P => Even (optB P (a P) (k P))).card with h1 | h1
    · obtain ⟨S, h2, h3⟩ := exists_subset_card_eq h1
      exact ⟨S, h2.trans (filter_subset _ _), h3, .inl fun P hP => (mem_filter.mp (h2 hP)).2⟩
    · obtain ⟨S, h2, h3⟩ := exists_subset_card_eq (show 4 ≤ (J.filter fun P => ¬ Even (optB P (a P) (k P))).card by omega)
      exact ⟨S, h2.trans (filter_subset _ _), h3, .inr fun P hP => (mem_filter.mp (h2 hP)).2⟩
  refine ⟨S.toList.map fun P => (P, a P, k P), ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hx
    have hP := hS (mem_toList.mp hP)
    exact ⟨hI.poly P (hJ hP), ho P hP⟩
  · refine List.pairwise_map.mpr ((nodup_toList S).imp_of_mem fun hP hQ hne hc => hne ?_)
    exact hI.uniq _ (hJ (hS (mem_toList.mp hP))) _ (hJ (hS (mem_toList.mp hQ))) hc
  · rw [List.map_map]
    refine (sum_map_toList S fun P => optD P (a P) (k P)).trans ?_
    rw [sum_congr rfl fun P hP => hD P (hS hP), sum_const, hS4]; rfl
  · have key : Even (∑ P ∈ S, optB P (a P) (k P)) := by
      rcases hp with hp | hp
      · exact Finset.sum_induction _ (fun z : ℤ => Even z) (fun _ _ => Even.add) Even.zero hp
      · have h1 : Even (∑ P ∈ S, (optB P (a P) (k P) + 1)) :=
          Finset.sum_induction _ (fun z : ℤ => Even z) (fun _ _ => Even.add) Even.zero fun P hP => (Int.not_even_iff_odd.mp (hp P hP)).add_one
        rw [sum_add_distrib, sum_const, hS4] at h1
        exact (Int.even_add.mp h1).mpr (by decide)
    have e : ((S.toList.map fun P => (P, a P, k P)).map fun x => optB x.1 x.2.1 x.2.2).sum = ∑ P ∈ S, optB P (a P) (k P) := by
      rw [List.map_map]; exact sum_map_toList S fun P => optB P (a P) (k P)
    rw [e]; exact key

theorem fopt_exists {n : ℕ} (hn : 50 ≤ n) : ∃ X, IsFopt64 n X := by
  classical
  obtain ⟨l, hl⟩ := exists_selection hn
  obtain ⟨C, hC⟩ := value_bounded n
  obtain ⟨X, hX, h⟩ := Int.exists_greatest_of_bdd (P := fun x => ∃ l, IsSelection n l ∧ value64 l = x) ⟨C, by rintro _ ⟨l, hl, rfl⟩; exact hC l hl⟩ ⟨_, l, hl, rfl⟩
  exact ⟨X, hX, fun x hx => h x hx⟩

/-- **`F_opt(n) - 29 n² ≤ f(n) ≤ F_opt(n)` for all `n ≥ 50`** (`X = 64 F_opt(n)`): there is a fence with a region of at least `F_opt(n) - 29 n²` cells, and no region of
more than `4 n²` cells in any fence has more than `F_opt(n)` cells. -/
theorem gap_theorem (n : ℕ) (hn : 50 ≤ n) : ∃ X, IsFopt64 n X ∧
    (∃ F R, IsFence n F ∧ IsRegion F R ∧ X ≤ 64 * (R.card : ℤ) + 64 * (29 * (n : ℤ) ^ 2)) ∧
    ∀ F R, IsFence n F → IsRegion F R → 4 * n ^ 2 < R.card → 64 * (R.card : ℤ) ≤ X := by
  obtain ⟨X, hX⟩ := fopt_exists hn
  refine ⟨X, hX, gap n X hn hX, fun F R hF hR hb => ?_⟩
  obtain ⟨Y, hY, h⟩ := fopt_statement n F R hF hR hb
  rwa [hX.unique hY]

end Fences
#print axioms Fences.gap_theorem

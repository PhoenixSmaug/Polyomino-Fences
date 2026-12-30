import Mathlib.Tactic
import Mathlib.Data.Multiset.Filter
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# OrderStatement, part 1: distribution of the pieces of one class over the directions (pure combinatorics)

A piece gets a rank: even ranks for clean pieces, odd ranks for the others; with all even ranks `0, 2, …, 2 r` present
a list sorted by the rank begins and ends with a clean piece, and between different odd ranks there is a clean piece.
-/

namespace Fences.Dist
open Finset

variable {α δ : Type} [DecidableEq δ]

theorem split (D : Finset δ) (m : δ → ℕ) : ∀ A : Multiset α, A.card = ∑ d ∈ D, m d → ∃ f : δ → Multiset α, (∀ d ∈ D, (f d).card = m d) ∧ ∑ d ∈ D, f d = A := by
  induction D using Finset.induction_on with
  | empty => intro A h; exact ⟨fun _ => 0, by simp, by rw [sum_empty] at h ⊢; exact (Multiset.card_eq_zero.mp h).symm⟩
  | insert d D hd ih =>
    intro A h
    rw [sum_insert hd] at h
    obtain ⟨L, rfl⟩ := Quot.exists_rep A
    have hL : L.length = m d + ∑ d ∈ D, m d := h
    obtain ⟨f, f1, f2⟩ := ih (L.drop (m d) : List α) (by rw [Multiset.coe_card, List.length_drop]; omega)
    refine ⟨fun x => if x = d then (L.take (m d) : List α) else f x, fun x hx => ?_, ?_⟩
    · by_cases e : x = d
      · subst e; simp; omega
      · simp only [e, ite_false]; exact f1 x ((mem_insert.mp hx).resolve_left e)
    · rw [sum_insert hd]
      have : ∑ x ∈ D, (if x = d then ((L.take (m d) : List α) : Multiset α) else f x) = ∑ x ∈ D, f x :=
        sum_congr rfl fun x hx => by rw [ite_eq_right_iff.mpr]; rintro rfl; exact absurd hx hd
      rw [this, f2]; simp only [ite_true]
      rw [Multiset.coe_add, List.take_append_drop]; rfl

theorem caps (D : Finset δ) (c : δ → ℕ) : ∀ O : ℕ, O ≤ ∑ d ∈ D, c d → ∃ r : δ → ℕ, (∀ d, r d ≤ c d) ∧ ∑ d ∈ D, r d = O := by
  induction D using Finset.induction_on with
  | empty => intro O h; exact ⟨fun _ => 0, by simp, by rw [sum_empty] at h ⊢; omega⟩
  | insert d D hd ih =>
    intro O h
    rw [sum_insert hd] at h
    obtain ⟨r, r1, r2⟩ := ih (O - min O (c d)) (by omega)
    refine ⟨fun x => if x = d then min O (c d) else r x, fun x => ?_, ?_⟩
    · by_cases e : x = d
      · subst e; simp
      · simp only [e, ite_false]; exact r1 x
    · rw [sum_insert hd]
      have : ∑ x ∈ D, (if x = d then min O (c d) else r x) = ∑ x ∈ D, r x :=
        sum_congr rfl fun x hx => by rw [ite_eq_right_iff.mpr]; rintro rfl; exact absurd hx hd
      rw [this, r2]; simp only [ite_true]; omega

/-- ranks along a list -/
def rk (g : ℕ → ℕ) (L : List α) : Multiset (α × ℕ) := (L.mapIdx fun i x => (x, g i) : List (α × ℕ))

theorem rk_fst (g : ℕ → ℕ) (L : List α) : (rk g L).map Prod.fst = L := by
  unfold rk; rw [Multiset.map_coe]; congr 1
  refine List.ext_getElem (by simp) fun i h1 h2 => by simp
theorem mem_rk {g : ℕ → ℕ} {L : List α} {x : α × ℕ} : x ∈ rk g L ↔ ∃ i, ∃ h : i < L.length, (L[i], g i) = x := by
  unfold rk; rw [Multiset.mem_coe, List.mem_mapIdx]
theorem rk_countP (g : ℕ → ℕ) (hg : Function.Injective g) (L : List α) (p : ℕ) : (rk g L).countP (fun x => x.2 = p) ≤ 1 := by
  unfold rk; rw [Multiset.coe_countP]
  induction L generalizing g with
  | nil => simp
  | cons x L ih =>
    rw [List.mapIdx_cons, List.countP_cons]
    by_cases h : g 0 = p
    · have : (L.mapIdx fun i x => (x, g (i + 1))).countP (fun x => decide (x.2 = p)) = 0 := by
        rw [List.countP_eq_zero]; intro y hy
        obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp hy
        simp only [decide_eq_true_eq]; intro e; rw [← h] at e; have := hg e; omega
      rw [this]; simp [h]
    · have := ih (fun i => g (i + 1)) (fun a b e => by have := hg e; omega)
      simpa [h] using this

/-- ranks at most `2 r`, even ranks only for clean pieces, all even ranks occur, and (if `u`) no odd rank occurs twice -/
structure Rk (cl : α → Prop) (r : ℕ) (u : Prop) (F : Multiset (α × ℕ)) : Prop where
  le : ∀ x ∈ F, x.2 ≤ 2 * r
  even : ∀ x ∈ F, x.2 % 2 = 0 → cl x.1
  all : ∀ s ≤ r, ∃ x ∈ F, x.2 = 2 * s
  uniq : u → ∀ p, p % 2 = 1 → F.countP (fun x => x.2 = p) ≤ 1

theorem triv (D : Finset δ) (m : δ → ℕ) (A : Multiset α) (h : A.card = ∑ d ∈ D, m d) :
    ∃ f : δ → Multiset (α × ℕ), (∀ d ∈ D, (f d).card = m d) ∧ ∑ d ∈ D, (f d).map Prod.fst = A ∧ ∀ d, ∀ x ∈ f d, x.2 = 1 := by
  obtain ⟨f, f1, f2⟩ := split D m A h
  refine ⟨fun d => (f d).map fun x => (x, 1), fun d hd => by rw [Multiset.card_map, f1 d hd], ?_, fun d x hx => ?_⟩
  · rw [← f2]; refine sum_congr rfl fun d _ => ?_
    rw [Multiset.map_map]; simp
  · obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp hx; rfl

/-- `L` clean, in the first places the ranks `0, 2, …, 2 r` -/
theorem rk_clean {cl : α → Prop} {L : List α} (h : ∀ x ∈ L, cl x) {r : ℕ} (hr : r < L.length) (O : Multiset (α × ℕ)) (hO : ∀ x ∈ O, x.2 ≤ 2 * r ∧ x.2 % 2 = 1) {u : Prop}
    (hu : u → ∀ p, O.countP (fun x => x.2 = p) ≤ 1) : Rk cl r u (rk (fun i => 2 * min i r) L + O) := by
  refine ⟨fun x hx => ?_, fun x hx e => ?_, fun s hs => ?_, fun hu' p hp => ?_⟩
  · rcases Multiset.mem_add.mp hx with h' | h'
    · obtain ⟨i, _, rfl⟩ := mem_rk.mp h'; simp
    · exact (hO x h').1
  · rcases Multiset.mem_add.mp hx with h' | h'
    · obtain ⟨i, hi, rfl⟩ := mem_rk.mp h'; exact h _ (List.getElem_mem hi)
    · have := (hO x h').2; omega
  · exact ⟨(L[s]'(by omega), 2 * s), Multiset.mem_add.mpr (.inl (mem_rk.mpr ⟨s, by omega, by simp only [min_eq_left hs]⟩)), rfl⟩
  · rw [Multiset.countP_add, Multiset.countP_eq_zero.mpr, zero_add]
    · exact hu hu' p
    · intro x hx e; obtain ⟨i, _, rfl⟩ := mem_rk.mp hx; simp only at e; omega

open Classical in
/-- many clean pieces and at least two places in each direction -/
theorem rich (cl : α → Prop) (D : Finset δ) (m : δ → ℕ) (A : Multiset α) (h : A.card = ∑ d ∈ D, m d) (h2 : ∀ d ∈ D, 2 ≤ m d) (hc : 2 * D.card ≤ A.countP cl) :
    ∃ f : δ → Multiset (α × ℕ), (∀ d ∈ D, (f d).card = m d) ∧ ∑ d ∈ D, (f d).map Prod.fst = A ∧ ∀ d ∈ D, Rk cl 1 False (f d) := by
  obtain ⟨L, hL⟩ := Quot.exists_rep (A.filter cl)
  have hL : (L : Multiset α) = A.filter cl := hL
  have hLl : 2 * D.card ≤ L.length := by rw [← Multiset.coe_card, hL, ← Multiset.countP_eq_card_filter]; exact hc
  have hA : ((L.take (2 * D.card) : List α) : Multiset α) + ((L.drop (2 * D.card) : List α) + A.filter fun x => ¬ cl x) = A := by
    rw [← add_assoc, Multiset.coe_add, List.take_append_drop, hL, Multiset.filter_add_not]
  have hcard := congrArg Multiset.card hA
  rw [Multiset.card_add, Multiset.coe_card, List.length_take, min_eq_left hLl, h] at hcard
  obtain ⟨f, f1, f2⟩ := split D (fun _ => 2) ((L.take (2 * D.card) : List α) : Multiset α) (by rw [Multiset.coe_card, List.length_take, min_eq_left hLl]; simp [mul_comm])
  obtain ⟨g, g1, g2⟩ := split D (fun d => m d - 2) (((L.drop (2 * D.card) : List α) : Multiset α) + A.filter fun x => ¬ cl x) (by
    have : ∑ d ∈ D, m d = ∑ d ∈ D, 2 + ∑ d ∈ D, (m d - 2) := by rw [← sum_add_distrib]; exact sum_congr rfl fun d hd => by have := h2 d hd; omega
    rw [this] at hcard; simp only [sum_const, smul_eq_mul] at hcard; omega)
  refine ⟨fun d => rk (fun i => 2 * min i 1) (f d).toList + (g d).map fun x => (x, 1), fun d hd => ?_, ?_, fun d hd => ?_⟩
  · have e := congrArg Multiset.card (rk_fst (fun i => 2 * min i 1) (f d).toList)
    rw [Multiset.card_map, Multiset.coe_toList, f1 d hd] at e
    rw [Multiset.card_add, Multiset.card_map, g1 d hd, e]; have := h2 d hd; omega
  · simp only [Multiset.map_add, rk_fst, Multiset.coe_toList, Multiset.map_map, Function.comp_def, Multiset.map_id']
    rw [sum_add_distrib, f2, g2, hA]
  · refine rk_clean (fun x hx => ?_) (by rw [Multiset.length_toList, f1 d hd]; norm_num) _ (fun x hx => ?_) (fun h => h.elim)
    · have h1 : x ∈ ∑ d ∈ D, f d := Multiset.mem_sum.mpr ⟨d, hd, Multiset.mem_toList.mp hx⟩
      rw [f2] at h1
      have h2 : x ∈ (L : Multiset α) := List.mem_of_mem_take h1
      rw [hL] at h2; exact (Multiset.mem_filter.mp h2).2
    · obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp hx; simp

open Classical in
/-- fewer other pieces than clean ones: each other piece stands between two clean ones -/
theorem lonely (cl : α → Prop) (D : Finset δ) (m : δ → ℕ) (A : Multiset α) (h : A.card = ∑ d ∈ D, m d) (h1 : ∀ d ∈ D, 1 ≤ m d)
    (hc : A.countP (fun x => ¬ cl x) ≤ ∑ d ∈ D, (m d - 1) / 2) :
    ∃ f : δ → Multiset (α × ℕ), (∀ d ∈ D, (f d).card = m d) ∧ ∑ d ∈ D, (f d).map Prod.fst = A ∧ ∀ d ∈ D, ∃ r, Rk cl r True (f d) := by
  obtain ⟨r, r1, r2⟩ := caps D _ _ hc
  obtain ⟨g, g1, g2⟩ := split D r (A.filter fun x => ¬ cl x) (by rw [← Multiset.countP_eq_card_filter, r2])
  have hcard : (A.filter cl).card + (A.filter fun x => ¬ cl x).card = ∑ d ∈ D, m d := by rw [← Multiset.card_add, Multiset.filter_add_not, h]
  rw [← Multiset.countP_eq_card_filter (fun x => ¬ cl x), ← r2] at hcard
  have hr : ∀ d ∈ D, r d + (m d - r d) = m d ∧ r d < m d - r d := fun d hd => by have := r1 d; have := h1 d hd; omega
  obtain ⟨f, f1, f2⟩ := split D (fun d => m d - r d) (A.filter cl) (by
    have : ∑ d ∈ D, m d = ∑ d ∈ D, r d + ∑ d ∈ D, (m d - r d) := by rw [← sum_add_distrib]; exact sum_congr rfl fun d hd => (hr d hd).1.symm
    omega)
  refine ⟨fun d => rk (fun i => 2 * min i (r d)) (f d).toList + rk (fun i => 2 * i + 1) (g d).toList, fun d hd => ?_, ?_, fun d hd => ⟨r d, ?_⟩⟩
  · have e := congrArg Multiset.card (rk_fst (fun i => 2 * min i (r d)) (f d).toList)
    have e' := congrArg Multiset.card (rk_fst (fun i => 2 * i + 1) (g d).toList)
    rw [Multiset.card_map, Multiset.coe_toList, f1 d hd] at e
    rw [Multiset.card_map, Multiset.coe_toList, g1 d hd] at e'
    rw [Multiset.card_add, e, e']; have := (hr d hd).1; omega
  · simp only [Multiset.map_add, rk_fst, Multiset.coe_toList]
    rw [sum_add_distrib, f2, g2, Multiset.filter_add_not]
  · refine rk_clean (fun x hx => ?_) (by rw [Multiset.length_toList, f1 d hd]; exact (hr d hd).2) _ (fun x hx => ?_) (fun _ p => ?_)
    · have h1 : x ∈ ∑ d ∈ D, f d := Multiset.mem_sum.mpr ⟨d, hd, Multiset.mem_toList.mp hx⟩
      rw [f2] at h1; exact (Multiset.mem_filter.mp h1).2
    · obtain ⟨i, hi, rfl⟩ := mem_rk.mp hx
      rw [Multiset.length_toList, g1 d hd] at hi; simp only; omega
    · exact rk_countP _ (fun a b e => by simpa using e) _ p

end Fences.Dist

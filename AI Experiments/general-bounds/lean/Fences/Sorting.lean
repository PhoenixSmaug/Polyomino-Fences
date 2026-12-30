import Mathlib.Tactic
import Mathlib.Data.List.Permutation

/-!
# The sorting lemma (Lemma 3), elementary version

`area2 l` is twice the signed area of the closed polygon with edge vectors `l`. For a closed sequence it is at most
the sum of `|det|` over the pairs of vectors in the upper half plane plus the same sum for the lower half plane.
Proof: take an order with the largest area; exchanging adjacent blocks shows that no lower vector stands before an
upper one, except for exchanges that do not change the area.
-/

namespace Fences

abbrev Vec := ℤ × ℤ

def det (v w : Vec) : ℤ := v.1 * w.2 - v.2 * w.1

theorem det_add_left (u v w : Vec) : det (u + v) w = det u w + det v w := by simp [det]; ring
theorem det_add_right (u v w : Vec) : det u (v + w) = det u v + det u w := by simp [det]; ring
theorem det_swap (u v : Vec) : det u v = - det v u := by simp [det]; ring
@[simp] theorem det_zero_left (v : Vec) : det 0 v = 0 := by simp [det]
@[simp] theorem det_zero_right (v : Vec) : det v 0 = 0 := by simp [det]
@[simp] theorem det_self (v : Vec) : det v v = 0 := by simp [det]; ring
theorem det_neg_right (u v : Vec) : det u (-v) = - det u v := by simp [det]; ring
theorem det_neg_left (u v : Vec) : det (-u) v = - det u v := by simp [det]; ring

/-- Twice the signed area: the sum of `det` over all ordered pairs. -/
def area2 : List Vec → ℤ
  | [] => 0
  | v :: l => det v l.sum + area2 l

theorem area2_append (l m : List Vec) : area2 (l ++ m) = area2 l + area2 m + det l.sum m.sum := by
  induction l with
  | nil => simp [area2]
  | cons v l ih => simp only [List.cons_append, area2, ih, List.sum_append, List.sum_cons, det_add_left, det_add_right]; ring

/-- lower half plane (open, plus the negative x-axis) -/
def Low (v : Vec) : Prop := v.2 < 0 ∨ (v.2 = 0 ∧ v.1 < 0)
instance : DecidablePred Low := fun v => by unfold Low; infer_instance

/-- sum of `|det|` over the unordered pairs of a list -/
def pairAbs : List Vec → ℤ
  | [] => 0
  | v :: l => (l.map fun w => |det v w|).sum + pairAbs l

theorem pairAbs_perm {l m : List Vec} (h : l.Perm m) : pairAbs l = pairAbs m := by
  induction h with
  | nil => rfl
  | cons v h ih => simp only [pairAbs, ih, (h.map _).sum_eq]
  | swap v w l =>
      have : |det v w| = |det w v| := by rw [det_swap, abs_neg]
      simp only [pairAbs, List.map_cons, List.sum_cons, this]; ring
  | trans _ _ h1 h2 => exact h1.trans h2

theorem det_sum_le (v : Vec) (l : List Vec) : det v l.sum ≤ (l.map fun w => |det v w|).sum := by
  induction l with
  | nil => simp
  | cons w l ih =>
      simp only [List.sum_cons, det_add_right, List.map_cons]; have := le_abs_self (det v w); linarith

theorem area2_le_pairAbs (l : List Vec) : area2 l ≤ pairAbs l := by
  induction l with
  | nil => simp [area2, pairAbs]
  | cons v l ih => simp only [area2, pairAbs]; have := det_sum_le v l; linarith

/-- number of pairs (lower vector, later upper vector) -/
def inv : List Vec → ℕ
  | [] => 0
  | v :: l => (if Low v then l.countP (fun w => ¬ Low w) else 0) + inv l

theorem inv_append (l m : List Vec) :
    inv (l ++ m) = inv l + inv m + l.countP (fun v => Low v) * m.countP (fun w => ¬ Low w) := by
  induction l with
  | nil => simp [inv]
  | cons v l ih =>
      simp only [List.cons_append, inv, ih, List.countP_append, List.countP_cons]
      by_cases h : Low v
      · simp [h]; ring
      · simp [h]

theorem inv_swap {A Z : List Vec} {d u : Vec} (hd : Low d) (hu : ¬ Low u) :
    inv (A ++ (u :: d :: Z)) < inv (A ++ (d :: u :: Z)) := by
  have e : (List.countP (fun w => decide ¬ Low w) (u :: d :: Z)) = List.countP (fun w => decide ¬ Low w) (d :: u :: Z) :=
    (List.Perm.swap _ _ _).countP_eq _
  rw [inv_append, inv_append, e]
  simp [inv, hd, hu]

/-- no lower vector stands before an upper one: the list is an upper block followed by a lower block -/
theorem split_or_adjacent (l : List Vec) :
    (∃ U D, l = U ++ D ∧ (∀ v ∈ U, ¬ Low v) ∧ ∀ v ∈ D, Low v) ∨
    ∃ A d u Z, l = A ++ (d :: u :: Z) ∧ Low d ∧ ¬ Low u := by
  induction l with
  | nil => exact .inl ⟨[], [], by simp⟩
  | cons v l ih =>
      rcases ih with ⟨U, D, rfl, hU, hD⟩ | ⟨A, d, u, Z, rfl, hd, hu⟩
      · by_cases hv : Low v
        · cases U with
          | nil => exact .inl ⟨[], v :: D, by simp, by simp, List.forall_mem_cons.mpr ⟨hv, hD⟩⟩
          | cons u U => exact .inr ⟨[], v, u, U ++ D, by simp, hv, hU u (by simp)⟩
        · exact .inl ⟨v :: U, D, by simp, List.forall_mem_cons.mpr ⟨hv, hU⟩, hD⟩
      · exact .inr ⟨v :: A, d, u, Z, by simp, hd, hu⟩

theorem prefix_append_cases {p l m : List Vec} (h : p <+: l ++ m) : p <+: l ∨ ∃ q, p = l ++ q ∧ q <+: m := by
  obtain ⟨r, hr⟩ := h
  rcases List.append_eq_append_iff.mp hr with ⟨a, rfl, _⟩ | ⟨a, rfl, rfl⟩
  · exact .inl ⟨a, rfl⟩
  · exact .inr ⟨a, rfl, ⟨r, rfl⟩⟩

theorem not_low_add {v w : Vec} (hv : ¬ Low v) (hw : ¬ Low w) : ¬ Low (v + w) := by
  simp only [Low, Prod.fst_add, Prod.snd_add] at *; omega

/-- a closed walk can be rotated such that all its vertices are above the first one -/
theorem exists_base (l : List Vec) : ∃ l₁ l₂, l = l₁ ++ l₂ ∧ ∀ p, p <+: l → ¬ Low (p.sum - l₁.sum) := by
  induction l with
  | nil => exact ⟨[], [], rfl, by intro p hp; simp [List.prefix_nil.mp hp, Low]⟩
  | cons v l ih =>
      obtain ⟨l₁, l₂, rfl, h⟩ := ih
      by_cases hv : Low (v + l₁.sum)
      · refine ⟨v :: l₁, l₂, rfl, ?_⟩
        intro p hp
        rcases List.prefix_cons_iff.mp hp with rfl | ⟨q, rfl, hq⟩
        · simp only [Low, List.sum_nil, List.sum_cons, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
            Prod.fst_zero, Prod.snd_zero] at *; omega
        · simpa using h q hq
      · refine ⟨[], v :: (l₁ ++ l₂), rfl, ?_⟩
        intro p hp
        rcases List.prefix_cons_iff.mp hp with rfl | ⟨q, rfl, hq⟩
        · simp [Low]
        · have := not_low_add (h q hq) hv
          have e : q.sum - l₁.sum + (v + l₁.sum) = (v :: q).sum - ([] : List Vec).sum := by simp; abel
          rwa [e] at this

theorem upper_trans {e b f : Vec} (he : ¬ Low e) (hb : ¬ Low b) (hf : ¬ Low f) (hb0 : b ≠ 0)
    (h1 : 0 ≤ det e b) (h2 : 0 ≤ det b f) : 0 ≤ det e f := by
  obtain ⟨e1, e2⟩ := e; obtain ⟨b1, b2⟩ := b; obtain ⟨f1, f2⟩ := f
  simp only [Low, det, ne_eq, Prod.mk_eq_zero] at *
  have he2 : 0 ≤ e2 := by omega
  have hf2 : 0 ≤ f2 := by omega
  rcases lt_or_eq_of_le (show 0 ≤ b2 by omega) with hb2 | rfl
  · have : 0 ≤ b2 * (e1 * f2 - e2 * f1) := by nlinarith [mul_nonneg he2 h2, mul_nonneg hf2 h1]
    exact nonneg_of_mul_nonneg_right this hb2
  · have hb1 : 0 < b1 := by omega
    have : e2 = 0 := by nlinarith
    subst this
    have : 0 ≤ e1 := by omega
    nlinarith [mul_nonneg this hf2]

/-- For a closed sequence the area is bounded by the pairs within the two half planes. -/
theorem area2_le_halves (l : List Vec) (h0 : l.sum = 0) :
    area2 l ≤ pairAbs (l.filter fun v => ¬ Low v) + pairAbs (l.filter fun v => Low v) := by
  classical
  -- an order with the largest area
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image l.permutations.toFinset area2 ⟨l, by simp⟩
  have hmax' : ∀ k : List Vec, k.Perm l → area2 k ≤ area2 m := fun k hk => hmax k (by simpa using hk)
  have hm : m.Perm l := by simpa using hm
  -- among the orders with this area that start at a lowest vertex, one with the fewest inversions
  let C := l.permutations.toFinset.filter fun k => area2 k = area2 m ∧ ∀ p, p <+: k → ¬ Low p.sum
  have hC : C.Nonempty := by
    obtain ⟨l₁, l₂, e, hb⟩ := exists_base m
    have hs : l₁.sum + l₂.sum = 0 := by rw [← List.sum_append, ← e, hm.sum_eq, h0]
    have hp : (l₂ ++ l₁).Perm l := (List.perm_append_comm.trans (by rw [← e])).trans hm
    refine ⟨l₂ ++ l₁, ?_⟩
    simp only [C, Finset.mem_filter, List.mem_toFinset, List.mem_permutations]
    refine ⟨hp, ?_, ?_⟩
    · have : l₂.sum = - l₁.sum := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact hs
      rw [e, area2_append, area2_append, this, det_neg_left, det_neg_right]; simp; ring
    · intro p hp
      rcases prefix_append_cases hp with h | ⟨q, rfl, hq⟩
      · obtain ⟨r, hr⟩ := h
        have := hb (l₁ ++ p) ⟨r, by rw [e, ← hr, List.append_assoc]⟩
        simpa using this
      · have := hb q (hq.trans ⟨l₂, e.symm⟩)
        have e2 : (l₂ ++ q).sum = q.sum - l₁.sum := by
          rw [List.sum_append, eq_neg_of_add_eq_zero_right hs]; abel
        rwa [e2]
  obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image C inv hC
  simp only [C, Finset.mem_filter, List.mem_toFinset, List.mem_permutations] at hk hmin
  obtain ⟨hkl, hka, hkp⟩ := hk
  have hk0 : k.sum = 0 := by rw [hkl.sum_eq, h0]
  rcases split_or_adjacent k with ⟨U, D, rfl, hU, hD⟩ | ⟨A, d, u, Z, rfl, hd, hu⟩
  · have hs : D.sum = - U.sum := by
      rw [List.sum_append] at hk0; exact eq_neg_of_add_eq_zero_right hk0
    have h1 : area2 l ≤ area2 U + area2 D := by
      have := hmax' l (List.Perm.refl l)
      rw [← hka, area2_append, hs, det_neg_right] at this; simpa using this
    have e1 : ((U ++ D).filter fun v => ¬ Low v) = U := by
      rw [List.filter_append, List.filter_eq_self.mpr (fun v hv => by simpa using hU v hv), List.filter_eq_nil_iff.mpr (fun v hv => by simpa using hD v hv)]; simp
    have e2 : ((U ++ D).filter fun v => Low v) = D := by
      rw [List.filter_append, List.filter_eq_nil_iff.mpr (fun v hv => by simpa using hU v hv), List.filter_eq_self.mpr (fun v hv => by simpa using hD v hv)]; simp
    have p1 := pairAbs_perm (hkl.filter fun v => ¬ Low v)
    have p2 := pairAbs_perm (hkl.filter fun v => Low v)
    rw [e1] at p1; rw [e2] at p2
    rw [← p1, ← p2]
    have := area2_le_pairAbs U; have := area2_le_pairAbs D; linarith
  · exfalso
    -- the three exchanges of adjacent blocks, and the exchange of the first and the last block
    have key : ∀ k' : List Vec, k'.Perm (A ++ (d :: u :: Z)) → area2 k' ≤ area2 (A ++ (d :: u :: Z)) := by
      intro k' hk'; rw [hka]; exact hmax' k' (hk'.trans hkl)
    have hz : Z.sum = -(A.sum + d + u) := by
      have : A.sum + d + u + Z.sum = 0 := by rw [← hk0]; simp; abel
      exact eq_neg_of_add_eq_zero_right this
    have hb : ¬ Low (A.sum + d) := by simpa using hkp (A ++ [d]) ⟨u :: Z, by simp⟩
    have ha : ¬ Low A.sum := hkp A ⟨_, rfl⟩
    have s1 := key (d :: (A ++ (u :: Z))) List.perm_middle.symm
    have s2 := key (A ++ (u :: d :: Z)) ((List.Perm.swap _ _ _).append_left A)
    have s3 := key (A ++ (d :: (Z ++ [u]))) (((List.perm_append_singleton u Z).cons d).append_left A)
    have s4 := key (Z ++ (d :: u :: A)) (by
      refine List.perm_append_comm.trans ?_
      have : (d :: u :: A ++ Z).Perm (A ++ [d, u] ++ Z) := by
        have := (List.perm_append_comm (l₁ := [d, u]) (l₂ := A)).append_right Z
        simpa using this
      simpa using this)
    simp only [area2_append, area2, List.sum_append, List.sum_cons, List.sum_nil, hz] at s1 s2 s3 s4
    have hdu : det d u = 0 := by
      by_cases hb0 : A.sum + d = 0
      · have e : A.sum = -d := eq_neg_of_add_eq_zero_left hb0
        rw [e] at s1 s2 s3 s4
        simp only [det, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg, Prod.fst_zero, Prod.snd_zero] at *
        nlinarith
      · have hd' : ¬ Low (-d) := by simp only [Low, Prod.fst_neg, Prod.snd_neg] at *; omega
        have := upper_trans hd' hb hu hb0
          (by simp only [det, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg, Prod.fst_zero, Prod.snd_zero] at *; nlinarith)
          (by simp only [det, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg, Prod.fst_zero, Prod.snd_zero] at *; nlinarith)
        simp only [det, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg, Prod.fst_zero, Prod.snd_zero] at *
        nlinarith
    -- now the exchange of `d` and `u` is neutral and reduces the number of inversions
    have := hmin (A ++ (u :: d :: Z)) ⟨((List.Perm.swap _ _ _).append_left A).trans hkl, ?_, ?_⟩
    · exact absurd (inv_swap (A := A) (Z := Z) hd hu) (not_lt.mpr this)
    · rw [← hka]; simp only [area2_append, area2, List.sum_cons, det_add_right]
      have := det_swap u d; have : A.sum + (u + (d + Z.sum)) = A.sum + (d + (u + Z.sum)) := by abel
      linarith
    · intro p hp
      rcases prefix_append_cases hp with h | ⟨q, rfl, hq⟩
      · exact hkp p (h.trans ⟨_, rfl⟩)
      · rcases List.prefix_cons_iff.mp hq with rfl | ⟨q', rfl, hq'⟩
        · simpa using ha
        · rcases List.prefix_cons_iff.mp hq' with rfl | ⟨q'', rfl, hq''⟩
          · simpa using not_low_add ha hu
          · have := hkp (A ++ (d :: u :: q'')) (by
              obtain ⟨r, rfl⟩ := hq''; exact ⟨r, by simp⟩)
            have e : (A ++ (u :: d :: q'')).sum = (A ++ (d :: u :: q'')).sum := by simp; abel
            rwa [e]

end Fences

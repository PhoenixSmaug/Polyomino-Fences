import Fences.Gl00
import Fences.Gk8a

/-!
# InputStatement: a good selection satisfies the hypotheses of the balancing lemma
-/

namespace Fences
open Finset

theorem TypeC.data {n : ℕ} {P : Finset Cell} {a : Dart} {k : ℕ} (h : TypeC n P a k) (hP : IsPolyomino n P) (ho : IsOuterOpt P a k) :
    Odd (cA (optV P a k)) ∧ cA (optV P a k) + cC (optV P a k) ≤ 2 * n ∧ 4 ∣ absV P a k + 2 - 2 * optB P a k := by
  obtain ⟨h1, h2, h3, _⟩ := h
  obtain ⟨p1, p2, _, p4, _⟩ := parity_mixed P a k ho.1.pos (by rcases h1 with h | h; exacts [.inr h.1, .inl h.1])
  refine ⟨?_, ?_, p4 ⟨fun _ => h3, fun _ => h2⟩⟩
  · unfold cA
    rcases max_choice |(optV P a k).1| |(optV P a k).2| with h | h <;> rw [h]
    exacts [odd_abs.mpr p1, odd_abs.mpr p2]
  · have hv := optV_cells P a k
    have h5 := poly_dist hP ho.1.bd.1 (ho.1.bd.It k).1
    rw [cAC, hv]
    simp only
    generalize (rc (It P a k)).1 - (rc a).1 = x at *
    generalize (rc (It P a k)).2 - (rc a).2 = y at *
    have ab1 := abs_cases x; have ab2 := abs_cases y
    rcases nrm_cases a with hn | hn | hn | hn <;> rcases nrm_cases (It P a k) with hm | hm | hm | hm <;> rw [hn, hm] <;> simp only <;>
      first
      | (have c1 := abs_cases (2 * x + 1 - 1); have c2 := abs_cases (2 * y + 0 - 0); omega)
      | (have c1 := abs_cases (2 * x + 0 - 1); have c2 := abs_cases (2 * y + 1 - 0); omega)
      | (have c1 := abs_cases (2 * x + -1 - 1); have c2 := abs_cases (2 * y + 0 - 0); omega)
      | (have c1 := abs_cases (2 * x + 0 - 1); have c2 := abs_cases (2 * y + -1 - 0); omega)
      | (have c1 := abs_cases (2 * x + 1 - 0); have c2 := abs_cases (2 * y + 0 - 1); omega)
      | (have c1 := abs_cases (2 * x + 0 - 0); have c2 := abs_cases (2 * y + 1 - 1); omega)
      | (have c1 := abs_cases (2 * x + -1 - 0); have c2 := abs_cases (2 * y + 0 - 1); omega)
      | (have c1 := abs_cases (2 * x + 0 - 0); have c2 := abs_cases (2 * y + -1 - 1); omega)
      | (have c1 := abs_cases (2 * x + 1 - -1); have c2 := abs_cases (2 * y + 0 - 0); omega)
      | (have c1 := abs_cases (2 * x + 0 - -1); have c2 := abs_cases (2 * y + 1 - 0); omega)
      | (have c1 := abs_cases (2 * x + -1 - -1); have c2 := abs_cases (2 * y + 0 - 0); omega)
      | (have c1 := abs_cases (2 * x + 0 - -1); have c2 := abs_cases (2 * y + -1 - 0); omega)
      | (have c1 := abs_cases (2 * x + 1 - 0); have c2 := abs_cases (2 * y + 0 - -1); omega)
      | (have c1 := abs_cases (2 * x + 0 - 0); have c2 := abs_cases (2 * y + 1 - -1); omega)
      | (have c1 := abs_cases (2 * x + -1 - 0); have c2 := abs_cases (2 * y + 0 - -1); omega)
      | (have c1 := abs_cases (2 * x + 0 - 0); have c2 := abs_cases (2 * y + -1 - -1); omega)

theorem input_count (l : List Opt3) (x : Vec × ℤ) : (inputM l).count x = l.countP fun y => decide (cls (optV y.1 y.2.1 y.2.2) = x.1 ∧ optD y.1 y.2.1 y.2.2 = x.2) := by
  unfold inputM; rw [Multiset.coe_count, List.count_eq_countP, List.countP_map]
  refine List.countP_congr fun y _ => ?_
  obtain ⟨a, b⟩ := x
  simp [tagOf]

theorem input : InputStatement := by
  intro n l X hn hG hC
  have hx : ∀ x ∈ inputM l, ∃ y ∈ l, tagOf y = x := fun x hx => by
    unfold inputM at hx; rw [Multiset.mem_coe] at hx; obtain ⟨y, h, e⟩ := List.mem_map.mp hx; exact ⟨y, h, e⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x h
    obtain ⟨y, hy, rfl⟩ := hx x h
    obtain ⟨o1, o2⟩ := hG.sel.options y hy
    refine ⟨cC_nonneg _, cC_le_cA _, ?_, ?_⟩
    · rcases hG.type y hy with h | h
      · exact h.2.2.2
      · obtain ⟨h1, _, _⟩ := h.data o1 o2
        exact lt_of_le_of_ne (cA_nonneg _) (fun e => by simp only [tagOf, cls] at e; rw [← e] at h1; simp at h1)
    · rcases hG.type y hy with h | h
      · obtain ⟨a, b, e, _, _, h3⟩ := h.class o1 o2
        simp only [tagOf]; rw [e]; simp only; omega
      · exact (h.data o1 o2).2.1
  · intro x h
    obtain ⟨y, hy, rfl⟩ := hx x h
    obtain ⟨o1, o2⟩ := hG.sel.options y hy
    rcases hG.type y hy with h | h
    · obtain ⟨a, b, e, _⟩ := h.class o1 o2
      refine .inl ⟨h.2.1, ?_, ?_⟩ <;> simp only [tagOf] <;> rw [e]
      exacts [even_two_mul _, even_two_mul _]
    · refine .inr ⟨?_, (h.data o1 o2).1, ?_⟩
      · rcases h.1 with h | h; exacts [.inl h.2, .inr h.2]
      · rcases h.2.2.2 with h | h; exacts [.inl h.symm, .inr h]
  · unfold inputM; rw [Multiset.coe_countP, List.countP_map, List.countP_eq_length_filter]
    by_contra hc
    generalize hf : l.filter _ = f at hc
    have h1 : ∀ y ∈ f, y.1 = X := by
      intro y hy; rw [← hf] at hy
      obtain ⟨h1, h2⟩ := List.mem_filter.mp hy
      simp only [Function.comp_apply, tagOf, cls] at h2
      have h2 := of_decide_eq_true h2
      exact hG.second y h1 h2.1 fun e => h2.2 e.symm
    have h2 : f.Pairwise fun x y => ¬ Congruent x.1 y.1 := by rw [← hf]; exact hG.sel.distinct.filter _
    match f, hc, h1, h2 with
    | [], hc, _, _ => simp at hc
    | [x], hc, _, _ => simp at hc
    | x :: y :: f, _, h1, h2 =>
      refine (List.pairwise_cons.mp h2).1 y (by simp) ?_
      rw [h1 x (by simp), h1 y (by simp)]; exact Congruent.refl X
  · unfold inputM; rw [Multiset.map_coe, Multiset.sum_coe, List.map_map]; exact hG.sel.rotation
  · unfold inputM; rw [Multiset.map_coe, Multiset.sum_coe, List.map_map]
    have key : ∀ y ∈ l, 4 ∣ absV y.1 y.2.1 y.2.2 - 2 * optB y.1 y.2.1 y.2.2 + 2 * optD y.1 y.2.1 y.2.2 := by
      intro y hy
      obtain ⟨o1, o2⟩ := hG.sel.options y hy
      rcases hG.type y hy with h | h
      · have := (parity_pure y.1 y.2.1 y.2.2 o2.1.pos (.inr h.1)).2.2.2.2
        have := h.2.1; omega
      · have := (h.data o1 o2).2.2
        rcases h.1 with h | h <;> have := h.2 <;> omega
    have hs : 4 ∣ (l.map fun y => absV y.1 y.2.1 y.2.2).sum - 2 * (l.map fun y => optB y.1 y.2.1 y.2.2).sum + 2 * (l.map fun y => optD y.1 y.2.1 y.2.2).sum := by
      clear hx hG hC
      induction l with
      | nil => simp
      | cons y l ih =>
        have h1 := ih fun z hz => key z (List.mem_cons_of_mem _ hz)
        have h2 := key y List.mem_cons_self
        simp only [List.map_cons, List.sum_cons]; omega
    have e : (l.map ((fun x : Vec × ℤ => x.1.1 + x.1.2) ∘ tagOf)) = l.map fun y => absV y.1 y.2.1 y.2.2 :=
      List.map_congr_left fun y _ => by simp only [Function.comp_apply, tagOf, cls, absV]; exact cAC _
    rw [e]
    have h1 := hG.sel.rotation; have h2 := hG.sel.parity
    obtain ⟨m, hm⟩ := h2; rw [h1, hm] at hs
    generalize (l.map fun y : Opt3 => absV y.1 y.2.1 y.2.2).sum = A at hs ⊢
    obtain ⟨c, hc⟩ := hs; exact ⟨c + m - 2, by linarith⟩
  · intro h h1 h2 h3
    refine (hC.long h h1 h2 h3).trans (le_of_eq ?_)
    rw [input_count]; unfold cnt
    exact List.countP_congr fun y _ => by simp
  · refine hG.steep.trans ?_
    rw [input_count]; unfold vecs; rw [List.countP_map]
    refine List.countP_mono_left fun y hy h => ?_
    simp only [Function.comp_apply, decide_eq_true_eq] at h ⊢
    refine ⟨h, ?_⟩
    obtain ⟨o1, o2⟩ := hG.sel.options y hy
    rcases hG.type y hy with h' | h'
    · exact h'.2.1
    · exfalso
      have h1 := (h'.data o1 o2).1
      rw [show cA (optV y.1 y.2.1 y.2.2) = _ from congrArg Prod.fst h] at h1
      simp only [steepC] at h1
      exact (Int.not_even_iff_odd.mpr h1) (even_two_mul _)

end Fences

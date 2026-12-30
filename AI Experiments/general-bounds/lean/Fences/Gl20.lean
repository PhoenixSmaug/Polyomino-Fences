import Fences.Gl19
import Fences.Gc1

/-!
# OrderStatement, part 5: assembly of the order claim
-/

namespace Fences
open Finset Win Fences.Dist

/-- a multiset whose image is a given list is a list with this image -/
theorem lift_list {α β : Type} (f : α → β) : ∀ (T : List β) (M : Multiset α), M.map f = (T : Multiset β) → ∃ S : List α, (S : Multiset α) = M ∧ S.map f = T := by
  intro T
  induction T with
  | nil => intro M h; exact ⟨[], (by simpa using h : M = 0).symm, rfl⟩
  | cons t T ih =>
    intro M h
    have ht : t ∈ M.map f := by rw [h]; simp
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp ht
    obtain ⟨M', rfl⟩ := Multiset.exists_cons_of_mem ha
    rw [Multiset.map_cons, ← Multiset.cons_coe] at h
    obtain ⟨S, s1, s2⟩ := ih M' ((Multiset.cons_inj_right _).mp h)
    exact ⟨a :: S, by rw [← Multiset.cons_coe, s1], by rw [List.map_cons, s2]⟩

/-- blocks `Eb q ++ Kb q`: a relation between neighbours holds everywhere if it holds in the `Eb q` and is trivial at the elements of `Kb q` -/
theorem chain_ring {β : Type} {R : β → β → Prop} (Eb Kb : Fin 4 → List β) (h1 : ∀ q, (Eb q).IsChain R) (h2 : ∀ q, ∀ x ∈ Kb q, ∀ y, R x y ∧ R y x) (h3 : ∀ q, Kb q ≠ []) :
    (Eb 0 ++ Kb 0 ++ (Eb 1 ++ Kb 1) ++ (Eb 2 ++ Kb 2) ++ (Eb 3 ++ Kb 3)).IsChain R := by
  have hK : ∀ q, (Kb q).IsChain R := by
    intro q
    have : ∀ l : List β, (∀ x ∈ l, ∀ y, R x y ∧ R y x) → l.IsChain R := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons v l ih =>
        intro h
        cases l with
        | nil => simp
        | cons v' l => exact List.isChain_cons_cons.mpr ⟨(h v List.mem_cons_self v').1, ih fun t ht => h t (List.mem_cons_of_mem _ ht)⟩
    exact this _ (h2 q)
  have hb : ∀ q, (Eb q ++ Kb q).IsChain R := fun q =>
    List.isChain_append.mpr ⟨h1 q, hK q, fun x _ y hy => (h2 q y (List.mem_of_mem_head? hy) x).2⟩
  have app : ∀ (l : List β) (q : Fin 4) (l' : List β), l.IsChain R → l'.IsChain R → (∃ m, l = m ++ Kb q) → (l ++ l').IsChain R := by
    rintro l q l' h h' ⟨m, rfl⟩
    refine List.isChain_append.mpr ⟨h, h', fun x hx y _ => ?_⟩
    rw [List.getLast?_append_of_ne_nil _ (h3 q)] at hx
    exact (h2 q x (List.mem_of_mem_getLast? hx) y).1
  exact app _ 2 _ (app _ 1 _ (app _ 0 _ (hb 0) (hb 1) ⟨_, rfl⟩) (hb 2) ⟨_, (List.append_assoc _ _ _).symm⟩) (hb 3) ⟨_, (List.append_assoc _ _ _).symm⟩

theorem Phi_permL {L L' : List Vec} (h : L.Perm L') : Phi L = Phi L' := by
  have e : ∀ L, Phi L = (L.map fun v => GG L v).sum := fun L => rfl
  have g : ∀ v, GG L v = GG L' v := fun v => (h.map _).sum_eq
  rw [e, e, (h.map _).sum_eq]; simp only [g]

section
variable {n : ℕ} {M : Multiset (Vec × ℤ)} {E E' : Fin 4 → List Vec} {K : Fin 4 → List (Vec × ℤ)}

/-- the order of parallel vectors does not matter -/
theorem IsBalanced.reorder (hB : IsBalanced n M E K) (hp : ∀ q, (E' q).Perm (E q)) (hs : ∀ q, (E' q).Pairwise fun v w => 0 ≤ det v w) : IsBalanced n M E' K := by
  have hall : (E' 0 ++ E' 1 ++ E' 2 ++ E' 3).Perm (E 0 ++ E 1 ++ E 2 ++ E 3) := (((hp 0).append (hp 1)).append (hp 2)).append (hp 3)
  have hring : (ringList E' K).Perm (ringList E K) := by
    unfold ringList
    exact (((((hp 0).append_right _)).append ((hp 1).append_right _)).append ((hp 2).append_right _)).append ((hp 3).append_right _)
  have harea : area2 (ringList E' K) = area2 (ringList E K) := by
    have a : ∀ q, area2 (E' q) = area2 (E q) := fun q => by rw [area2_sorted _ (hs q), area2_sorted _ (hB.sorted q), pairAbs_perm (hp q)]
    have s : ∀ q, (E' q).sum = (E q).sum := fun q => (hp q).sum_eq
    unfold ringList
    simp only [area2_append, List.sum_append, a, s]
  constructor
  · rw [Multiset.coe_eq_coe.mpr hall]; exact hB.classes
  · exact fun k v hv => hB.arcs k v ((hp k).mem_iff.mp hv)
  · exact hs
  · exact hB.alternating
  · exact hB.corner
  · exact fun k i h => ⟨(hB.exchange k i h).1, fun b hb => (hB.exchange k i h).2 b ((hp k).mem_iff.mp hb)⟩
  · rw [hring.sum_eq]; exact hB.closed
  · intro v h1 h2 h3; rw [hall.count_eq]; exact hB.count v h1 h2 h3
  · intro v h1 h2; rw [hall.count_eq]; exact hB.count_axis v h1 h2
  · intro v h; rw [hall.count_eq]; exact hB.count_steep v h
  · rw [Phi_permL hring, harea]; exact hB.area
end

theorem order : OrderStatement := by
  classical
  intro n l X E K hn hG hC hB
  choose F hF using fun c => distribute hn hG hC hB c
  choose Z z1 z2 z3 using fun q => arc_sorted hn hG hC hB hF q
  -- the pieces at the corners
  let g : Vec × ℤ → Vec × ℤ := fun x => (cls x.1, x.2)
  have hcor : ((l : Multiset Opt3).filter fun y => ¬ (tagOf y).2 = 0).map tagOf = (((K 0).map g ++ (K 1).map g ++ (K 2).map g ++ (K 3).map g : List (Vec × ℤ)) : Multiset (Vec × ℤ)) := by
    have h1 : ((l : Multiset Opt3).filter fun y => ¬ (tagOf y).2 = 0).map tagOf = (inputM l).filter fun x => ¬ x.2 = 0 := by
      unfold inputM; rw [← Multiset.map_coe, Multiset.filter_map]; rfl
    rw [h1, ← hB.classes, Multiset.filter_add, Multiset.filter_eq_nil.mpr, zero_add, Multiset.filter_eq_self.mpr]
    · rw [Multiset.map_coe]; simp [g]
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
      simp only [Multiset.mem_coe, List.mem_append] at hy
      rcases hy with ((h | h) | h) | h <;> have := K_D hB h <;> simp only <;> omega
    · intro x hx
      obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp hx; simp
  obtain ⟨C, c1, c2⟩ := lift_list tagOf _ _ hcor
  obtain ⟨C', C3, rfl, c3, k3⟩ := List.map_eq_append_iff.mp c2
  obtain ⟨C'', C2, rfl, c4, k2⟩ := List.map_eq_append_iff.mp c3
  obtain ⟨C0, C1, rfl, k0, k1⟩ := List.map_eq_append_iff.mp c4
  let Co : Fin 4 → List Opt3 := ![C0, C1, C2, C3]
  have hCo : ∀ q, (Co q).map tagOf = (K q).map g := by
    intro q; fin_cases q
    exacts [k0, k1, k2, k3]
  -- vectors and pieces together
  let Eb : Fin 4 → List (Tag × Opt3) := fun q => (Z q).map fun x => ((x.1, q, 0), x.2.1)
  let Kb : Fin 4 → List (Tag × Opt3) := fun q => ((K q).map fun x => ((x.1, q, x.2) : Tag)).zip (Co q)
  let J := Eb 0 ++ Kb 0 ++ (Eb 1 ++ Kb 1) ++ (Eb 2 ++ Kb 2) ++ (Eb 3 ++ Kb 3)
  let E' : Fin 4 → List Vec := fun q => (Z q).map Prod.fst
  have hlen : ∀ q, (Co q).length = (K q).length := fun q => by have := congrArg List.length (hCo q); simpa using this
  have hKf : ∀ q, (Kb q).map Prod.fst = (K q).map fun x => ((x.1, q, x.2) : Tag) := fun q => List.map_fst_zip (by simp [hlen])
  have hKs : ∀ q, (Kb q).map Prod.snd = Co q := fun q => List.map_snd_zip (by simp [hlen])
  have hEf : ∀ q, (Eb q).map Prod.fst = (E' q).map fun v => ((v, q, 0) : Tag) := fun q => by simp [Eb, E', Function.comp_def]
  have hEs : ∀ q, (Eb q).map Prod.snd = (Z q).map fun x => x.2.1 := fun q => by simp [Eb, Function.comp_def]
  have hJf : J.map Prod.fst = ringTag E' K := by simp only [J, List.map_append, hKf, hEf, ringTag]
  have hJs : ((J.map Prod.snd : List Opt3) : Multiset Opt3) = l := by
    simp only [J, List.map_append, hKs, hEs]
    have w : ∀ q, (((Z q).map fun x => x.2.1 : List Opt3) : Multiset Opt3) = (Wq E F q).map fun x => x.2.1 := fun q => by rw [← z1 q, Multiset.map_coe]
    have t := Wq_pieces hB hF
    rw [Fin.sum_univ_four] at t
    have c : (C0 : Multiset Opt3) + C1 + C2 + C3 = (l : Multiset Opt3).filter fun y => ¬ (tagOf y).2 = 0 := by rw [← c1]; simp only [Multiset.coe_add]
    rw [← Multiset.filter_add_not (fun y => (tagOf y).2 = 0) (l : Multiset Opt3), ← t, ← c]
    simp only [← Multiset.coe_add, w]
    show _ + (C0 : Multiset Opt3) + (_ + (C1 : Multiset Opt3)) + (_ + (C2 : Multiset Opt3)) + (_ + (C3 : Multiset Opt3)) = _
    abel
  have hB' : IsBalanced n (inputM l) E' K := by
    refine hB.reorder (fun q => ?_) z2
    rw [← Multiset.coe_eq_coe, ← Multiset.map_coe, z1 q]; exact Wq_fst hF q
  refine ⟨E', J.map Prod.snd, hB', ⟨Multiset.coe_eq_coe.mp hJs, ?_⟩, ?_⟩
  · rw [← hJf, List.map_map, List.map_map]
    refine List.map_congr_left fun x hx => ?_
    have hE : ∀ q, ∀ x ∈ Eb q, tagOf x.2 = (cls x.1.1, x.1.2.2) := by
      intro q x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact (Wq_tag hF (by rw [← z1 q, Multiset.mem_coe]; exact hy)).2
    have hK : ∀ q, ∀ x ∈ Kb q, tagOf x.2 = (cls x.1.1, x.1.2.2) := by
      intro q x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      have hi' : i < (K q).length := by simp only [Kb, List.length_zip, List.length_map] at hi; omega
      have := congrArg (fun L => L[i]?) (hCo q)
      simp only [List.getElem?_map, List.getElem?_eq_getElem (show i < (Co q).length by rw [hlen]; exact hi'), List.getElem?_eq_getElem hi', Option.map_some, Option.some.injEq] at this
      simp only [Kb, List.getElem_zip, List.getElem_map]; exact this
    simp only [J, List.mem_append] at hx
    simp only [Function.comp_apply]
    rcases hx with (((h | h) | (h | h)) | (h | h)) | (h | h)
    exacts [hE _ x h, hK _ x h, hE _ x h, hK _ x h, hE _ x h, hK _ x h, hE _ x h, hK _ x h]
  · have hch : J.IsChain fun x x' => Pure x.1 → Pure x'.1 → Nxt n l x.1.1 x'.1.1 x.2 x'.2 := by
      refine chain_ring Eb Kb (fun q => ?_) (fun q x hx y => ?_) (fun q h => ?_)
      · simp only [Eb]; rw [List.isChain_map]
        exact (z3 q).imp fun _ _ h _ _ => h
      · have np : ¬ Pure x.1 := by
          intro hp
          have h1 : x.1 ∈ (Kb q).map Prod.fst := List.mem_map_of_mem hx
          rw [hKf] at h1
          obtain ⟨y, hy, e⟩ := List.mem_map.mp h1
          have h2 := hp.1; rw [← e] at h2; simp only at h2
          rcases K_D hB hy with h | h <;> omega
        exact ⟨fun h => absurd h np, fun _ h => absurd h np⟩
      · have := hKf q; rw [h] at this; exact K_ne hB q (List.map_eq_nil_iff.mp this.symm)
    intro i h h' p1 p2
    have hJl : i + 1 < J.length := by rw [List.length_map] at h; exact h
    have e1 : ∀ j (hj : j < J.length) (hj' : j < (ringTag E' K).length), (ringTag E' K)[j] = J[j].1 := fun j hj hj' => by
      simp only [← hJf, List.getElem_map]
    rw [e1 i (by omega), e1 (i + 1) hJl] at *
    have := List.isChain_iff_getElem.mp hch i hJl p1 p2 p1.2 p2.2
    simp only [List.getElem_map]; exact this

end Fences

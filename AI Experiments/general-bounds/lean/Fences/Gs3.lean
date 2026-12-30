import Fences.Gs2

/-! Words, exponential growth (E1), partition into small connected pieces (E2). -/

namespace Fences.GS
open Finset

/-! ### words -/

/-- positions to steps -/
def enc {β : Type*} : Cell → List (Cell × β) → List (Cell × β)
  | _, [] => []
  | p, (x, b) :: l => (x - p, b) :: enc x l
/-- steps to positions -/
def dec {β : Type*} : Cell → List (Cell × β) → List (Cell × β)
  | _, [] => []
  | p, (u, b) :: l => (p + u, b) :: dec (p + u) l

theorem dec_enc {β : Type*} : ∀ (l : List (Cell × β)) (p : Cell), dec p (enc p l) = l
  | [], _ => rfl
  | (x, b) :: l, p => by simp only [enc, dec, add_sub_cancel]; rw [dec_enc l x]
theorem enc_length {β : Type*} : ∀ (l : List (Cell × β)) (p : Cell), (enc p l).length = l.length
  | [], _ => rfl
  | (x, b) :: l, p => by simp only [enc, List.length_cons]; rw [enc_length l x]

theorem enc_mem {β : Type*} (X : Cell × β → Prop) : ∀ (l : List (Cell × β)) (p : Cell),
    (∀ x ∈ l.head?, X (x.1 - p, x.2)) → l.IsChain (fun x y => X (y.1 - x.1, y.2)) → ∀ y ∈ enc p l, X y
  | [], _, _, _ => by simp [enc]
  | (x, b) :: l, p, h1, h2 => by
    intro y hy
    simp only [enc, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact h1 (x, b) (by simp)
    · rw [List.isChain_cons] at h2
      exact enc_mem X l x (fun z hz => h2.1 z hz) h2.2 y hy

theorem words {β : Type*} [DecidableEq β] (A : Finset β) (m : ℕ) : {w : List β | w.length = m ∧ ∀ x ∈ w, x ∈ A}.Finite ∧
    {w : List β | w.length = m ∧ ∀ x ∈ w, x ∈ A}.ncard ≤ A.card ^ m := by
  have h : {w : List β | w.length = m ∧ ∀ x ∈ w, x ∈ A} ⊆ Set.range (fun f : Fin m → A => List.ofFn fun i => (f i).1) := by
    rintro w ⟨rfl, hw⟩
    exact ⟨fun i => ⟨w.get i, hw _ (List.get_mem _ _)⟩, by simp⟩
  have hf := Set.finite_range (fun f : Fin m → A => List.ofFn fun i => (f i).1)
  refine ⟨hf.subset h, (Set.ncard_le_ncard h hf).trans ?_⟩
  rw [← Set.image_univ]
  refine (Set.ncard_image_le Set.finite_univ).trans ?_
  rw [Set.ncard_univ, Nat.card_eq_fintype_card]; simp

/-! ### growth -/

theorem an_conn {P : Finset Cell} (h : Connected Adj4 P) {c : Cell} (hc : c ∈ P) (φ : Cell → Prop) (h0 : φ c)
    (hs : ∀ x ∈ P, ∀ y ∈ P, Adj4 x y → φ x → φ y) : ∀ x ∈ P, φ x := con_ind h hc h0 hs

theorem cnt_growth (n : ℕ) : cnt n 0 ≤ 25 ^ n := by
  rw [cnt_zero]
  let A : Finset (Cell × Unit) := {((0, 0), ()), ((1, 0), ()), ((-1, 0), ()), ((0, 1), ()), ((0, -1), ())}
  obtain ⟨h1, h2⟩ := words A (2 * n - 1)
  have hsub : {P | IsAn P ∧ P.card = n} ⊆ (fun w => ((dec 0 w).map Prod.fst).toFinset) '' {w : List (Cell × Unit) | w.length = 2 * n - 1 ∧ ∀ x ∈ w, x ∈ A} := by
    rintro P ⟨hP, rfl⟩
    obtain ⟨l, ⟨t, ht⟩, l1, l2, l3, l4, hP'⟩ := cover_walk P Adj4 (fun _ _ => adj_symm) (0, 0) hP.2.1 (an_conn hP.1 hP.2.1)
    refine ⟨enc 0 (l.map fun x => (x.1, ())), ⟨by rw [enc_length, List.length_map]; omega, ?_⟩, ?_⟩
    · refine enc_mem (· ∈ A) _ _ ?_ ?_
      · rw [ht]; simp [A]
      · rw [List.isChain_map]
        refine l1.imp fun x y hxy => ?_
        rw [adj_iff] at hxy
        simp only [A, mem_insert, mem_singleton, and_true, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub]; omega
    · simp only [dec_enc]
      ext x; rw [List.mem_toFinset, ← l3 x]; simp only [List.map_map, List.mem_map, List.mem_filter]
      constructor
      · rintro ⟨y, hy, rfl⟩; have := (l3 _).2 (hP' y hy); simpa using this
      · rintro ⟨y, ⟨hy, _⟩, rfl⟩; exact ⟨y, hy, rfl⟩
  refine (Set.ncard_le_ncard hsub (h1.image _)).trans ((Set.ncard_image_le h1).trans (h2.trans ?_))
  have hA : A.card = 5 := by decide
  rw [hA, show 25 = 5 ^ 2 by rfl, ← pow_mul]
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

theorem growth_statement : GrowthStatement := ⟨cnt_mul, fun _ h => cnt_row h, cnt_growth, a_eq⟩

/-! ### partition -/

open Classical in
/-- the component of `c'` in `P` without `c` -/
noncomputable def comp (P : Finset Cell) (c c' : Cell) : Finset Cell :=
  {p ∈ P.erase c | Relation.ReflTransGen (fun a b => a ∈ P.erase c ∧ b ∈ P.erase c ∧ Adj4 a b) c' p}

theorem deg_le (P : Finset Cell) (c : Cell) : ({p ∈ P | |c.1 - p.1| + |c.2 - p.2| = 1} : Finset Cell).card ≤ 4 := by
  refine (card_le_card (t := {c + (1, 0), c + (-1, 0), c + (0, 1), c + (0, -1)}) fun p hp => ?_).trans card_le_four
  have := adj_iff.1 (show Adj4 c p from (mem_filter.1 hp).2)
  simp only [mem_insert, mem_singleton, Prod.ext_iff, Prod.fst_add, Prod.snd_add]; omega

theorem partition_aux (r : ℕ) (hr : 1 ≤ r) : ∀ (N : ℕ) (P : Finset Cell) (c : Cell), P.card = N → Connected Adj4 P → c ∈ P →
    ∃ (S : Finset (Finset Cell)) (C : Finset Cell), (∀ A ∈ S, Connected Adj4 A ∧ r ≤ A.card ∧ A.card ≤ 4 * r) ∧
      (∀ A ∈ S, ∀ B ∈ S, A ≠ B → Disjoint A B) ∧ Connected Adj4 C ∧ c ∈ C ∧
      C.card ≤ 1 + ({p ∈ P | |c.1 - p.1| + |c.2 - p.2| = 1} : Finset Cell).card * (r - 1) ∧ (∀ A ∈ S, Disjoint A C) ∧ S.biUnion id ∪ C = P := by
  classical
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro P c hN hP hc
  by_cases hd : ∃ c' ∈ P, Adj4 c c'
  · obtain ⟨c', hc', hcc⟩ := hd
    have hne : c' ≠ c := by rintro rfl; rw [adj_iff] at hcc; omega
    set P2 := comp P c c' with hP2
    have m2 : ∀ p, p ∈ P2 ↔ p ∈ P.erase c ∧ Relation.ReflTransGen (fun a b => a ∈ P.erase c ∧ b ∈ P.erase c ∧ Adj4 a b) c' p := by
      intro p; rw [hP2, comp, mem_filter]
    have s2 : P2 ⊆ P := fun p hp => mem_of_mem_erase ((m2 p).1 hp).1
    have c2 : c' ∈ P2 := (m2 _).2 ⟨mem_erase.2 ⟨hne, hc'⟩, .refl⟩
    have n2 : c ∉ P2 := fun h => by have := ((m2 _).1 h).1; simp at this
    have k2 : ∀ p ∈ P2, ∀ q ∈ P, Adj4 p q → q ≠ c → q ∈ P2 := fun p hp q hq hpq hqc => by
      have h := (m2 p).1 hp; have hq' := mem_erase.2 ⟨hqc, hq⟩
      exact (m2 q).2 ⟨hq', h.2.tail ⟨h.1, hq', hpq⟩⟩
    have con2 : Connected Adj4 P2 := by
      refine con_of c2 fun φ h0 hs p hp => ?_
      have h := ((m2 p).1 hp).2
      clear hp
      have : p ∈ P2 ∧ φ p := by
        induction h with
        | refl => exact ⟨c2, h0⟩
        | tail _ h ih =>
          have := k2 _ ih.1 _ (mem_of_mem_erase h.2.1) h.2.2 (ne_of_mem_erase h.2.1)
          exact ⟨this, hs _ ih.1 _ this h.2.2 ih.2⟩
      exact this.2
    have c1 : c ∈ P \ P2 := mem_sdiff.2 ⟨hc, n2⟩
    have con1 : Connected Adj4 (P \ P2) := by
      refine con_of c1 fun φ h0 hs p hp => ?_
      have := con_ind (φ := fun p => p ∈ P2 ∨ (p ∈ P \ P2 ∧ φ p)) hP hc (Or.inr ⟨c1, h0⟩) (fun p hp q hq hpq h => by
        by_cases hq2 : q ∈ P2
        · exact Or.inl hq2
        · have hq1 := mem_sdiff.2 ⟨hq, hq2⟩
          rcases h with h | h
          · by_cases hqc : q = c
            · subst hqc; exact Or.inr ⟨c1, h0⟩
            · exact absurd (k2 p h q hq hpq hqc) hq2
          · exact Or.inr ⟨hq1, hs p h.1 q hq1 hpq h.2⟩) p (mem_sdiff.1 hp).1
      exact (this.resolve_left (mem_sdiff.1 hp).2).2
    have hcard : (P \ P2).card + P2.card = P.card := card_sdiff_add_card_eq_card s2
    have p1 : 0 < (P \ P2).card := card_pos.2 ⟨c, c1⟩
    have p2 : 0 < P2.card := card_pos.2 ⟨c', c2⟩
    obtain ⟨S1, C1, a1, a2, a3, a4, a5, a6, a7⟩ := ih _ (by omega) (P \ P2) c rfl con1 c1
    obtain ⟨S2, C2, b1, b2, b3, b4, b5, b6, b7⟩ := ih _ (by omega) P2 c' rfl con2 c2
    have hdeg : ({p ∈ P \ P2 | |c.1 - p.1| + |c.2 - p.2| = 1} : Finset Cell).card + 1 ≤ ({p ∈ P | |c.1 - p.1| + |c.2 - p.2| = 1} : Finset Cell).card := by
      rw [← card_insert_of_notMem (a := c') (by simp [c2])]
      refine card_le_card (insert_subset (mem_filter.2 ⟨hc', hcc⟩) (filter_subset_filter _ sdiff_subset))
    have hdeg2 := deg_le P2 c'
    generalize ({p ∈ P \ P2 | |c.1 - p.1| + |c.2 - p.2| = 1} : Finset Cell).card = d1 at *
    generalize ({p ∈ P | |c.1 - p.1| + |c.2 - p.2| = 1} : Finset Cell).card = d at *
    generalize ({p ∈ P2 | |c'.1 - p.1| + |c'.2 - p.2| = 1} : Finset Cell).card = d2 at *
    have e1 : (d1 + 1) * (r - 1) ≤ d * (r - 1) := Nat.mul_le_mul_right _ hdeg
    have e2 : d2 * (r - 1) ≤ 4 * (r - 1) := Nat.mul_le_mul_right _ hdeg2
    rw [Nat.add_mul, one_mul] at e1
    have hdis : Disjoint (P \ P2) P2 := sdiff_disjoint
    have sub1 : ∀ A ∈ S1, A ⊆ P \ P2 := fun A hA => by rw [← a7]; exact (subset_biUnion_of_mem id hA).trans subset_union_left
    have sub2 : ∀ A ∈ S2, A ⊆ P2 := fun A hA => by rw [← b7]; exact (subset_biUnion_of_mem id hA).trans subset_union_left
    have sC1 : C1 ⊆ P \ P2 := by rw [← a7]; exact subset_union_right
    have sC2 : C2 ⊆ P2 := by rw [← b7]; exact subset_union_right
    have hun : P = (S1.biUnion id ∪ C1) ∪ (S2.biUnion id ∪ C2) := by rw [a7, b7, sdiff_union_of_subset s2]
    have hSS : ∀ A ∈ S1 ∪ S2, ∀ B ∈ S1 ∪ S2, A ≠ B → Disjoint A B := by
      intro A hA B hB hAB
      rcases mem_union.1 hA with hA | hA <;> rcases mem_union.1 hB with hB | hB
      · exact a2 A hA B hB hAB
      · exact hdis.mono (sub1 A hA) (sub2 B hB)
      · exact (hdis.mono (sub1 B hB) (sub2 A hA)).symm
      · exact b2 A hA B hB hAB
    by_cases hr2 : r ≤ C2.card
    · refine ⟨insert C2 (S1 ∪ S2), C1, ?_, ?_, a3, a4, by omega, ?_, ?_⟩
      · intro A hA
        rcases mem_insert.1 hA with rfl | hA
        · exact ⟨b3, hr2, by omega⟩
        · rcases mem_union.1 hA with hA | hA
          · exact a1 A hA
          · exact b1 A hA
      · have h2 : ∀ B ∈ S1 ∪ S2, Disjoint B C2 := fun B hB => by
          rcases mem_union.1 hB with hB | hB
          · exact hdis.mono (sub1 B hB) sC2
          · exact b6 B hB
        intro A hA B hB hAB
        rcases mem_insert.1 hA with h | h <;> rcases mem_insert.1 hB with h' | h'
        · exact absurd (h.trans h'.symm) hAB
        · rw [h]; exact (h2 B h').symm
        · rw [h']; exact h2 A h
        · exact hSS A h B h' hAB
      · intro A hA
        rcases mem_insert.1 hA with rfl | hA
        · exact (hdis.mono sC1 sC2).symm
        · rcases mem_union.1 hA with hA | hA
          · exact a6 A hA
          · exact (hdis.mono sC1 (sub2 A hA)).symm
      · rw [biUnion_insert, union_biUnion, id, hun]
        ext x; simp only [mem_union]; tauto
    · refine ⟨S1 ∪ S2, C1 ∪ C2, ?_, hSS, con_union a3 b3 a4 b4 hcc, mem_union_left _ a4, ?_, ?_, ?_⟩
      · intro A hA
        rcases mem_union.1 hA with hA | hA
        · exact a1 A hA
        · exact b1 A hA
      · have := card_union_le C1 C2; omega
      · intro A hA
        rw [disjoint_union_right]
        rcases mem_union.1 hA with hA | hA
        · exact ⟨a6 A hA, hdis.mono (sub1 A hA) sC2⟩
        · exact ⟨(hdis.mono sC1 (sub2 A hA)).symm, b6 A hA⟩
      · rw [union_biUnion, hun]
        ext x; simp only [mem_union]; tauto
  · push Not at hd
    have hPc : P = {c} := by
      ext p; rw [mem_singleton]
      refine ⟨fun hp => ?_, fun h => h ▸ hc⟩
      exact con_ind (φ := fun p => p = c) hP hc rfl (fun a _ b hb hab h => absurd (h ▸ hab) (hd b hb)) p hp
    refine ⟨∅, P, by simp, by simp, hP, hc, ?_, by simp, by simp⟩
    rw [hPc, card_singleton]; omega

theorem partition_statement : PartitionStatement := by
  classical
  intro r P hr hP
  obtain ⟨c, hc⟩ := hP.1
  obtain ⟨S, C, h1, h2, h3, h4, h5, h6, h7⟩ := partition_aux r hr _ P c rfl hP hc
  have h8 := deg_le P c
  have h9 := Nat.mul_le_mul_right (r - 1) h8
  refine ⟨insert C S, ?_, ?_, ?_, ?_⟩
  · intro A hA
    rcases mem_insert.1 hA with rfl | hA
    · exact ⟨h3, by omega⟩
    · exact ⟨(h1 A hA).1, (h1 A hA).2.2⟩
  · intro A hA B hB hAB
    rcases mem_insert.1 hA with h | h <;> rcases mem_insert.1 hB with h' | h'
    · exact absurd (h.trans h'.symm) hAB
    · rw [h]; exact (h6 B h').symm
    · rw [h']; exact h6 A h
    · exact h2 A h B h' hAB
  · rw [biUnion_insert, id, union_comm, h7]
  · have a1 : (S.biUnion id).card = ∑ A ∈ S, A.card := card_biUnion h2
    have a2 : S.card * r ≤ ∑ A ∈ S, A.card := by
      rw [← smul_eq_mul]; exact card_nsmul_le_sum _ _ _ fun A hA => (h1 A hA).2.1
    have a3 : (S.biUnion id).card ≤ P.card := card_le_card (by rw [← h7]; exact subset_union_left)
    have a4 := card_insert_le C S
    calc (insert C S).card * r ≤ (S.card + 1) * r := Nat.mul_le_mul_right _ a4
      _ = S.card * r + r := by ring
      _ ≤ _ := by omega

end Fences.GS

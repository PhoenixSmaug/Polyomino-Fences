import Fences.Gc6

/-!
# The corners: options of type (C) and pure diagonal vectors
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace Fences

def gcdd (b : ℤ) : Vec := (b, b)
def secC (n : ℕ) : Vec := ((n : ℤ) + 1, (n : ℤ) - 1)
def all4 {α : Type} (A : Fin 4 → List α) : List α := A 0 ++ A 1 ++ A 2 ++ A 3

theorem mem_all4 {α : Type} {A : Fin 4 → List α} {x : α} : x ∈ all4 A ↔ ∃ k, x ∈ A k := by
  simp only [all4, List.mem_append, Fin.exists_fin_succ]
  simp; tauto

theorem all4_append {α : Type} (A B : Fin 4 → List α) : ((all4 fun k => A k ++ B k : List α) : Multiset α) = (all4 A : Multiset α) + (all4 B : Multiset α) := by
  simp only [all4, ← Multiset.coe_add]; abel

theorem all4_flatMap {α β : Type} (A : Fin 4 → List α) (f : α → List β) : all4 (fun k => (A k).flatMap f) = (all4 A).flatMap f := by simp [all4]
theorem all4_map {α β : Type} (A : Fin 4 → List α) (f : α → β) : all4 (fun k => (A k).map f) = (all4 A).map f := by simp [all4]

/-- items are given to the corner with the smallest load -/
theorem greedyA {α : Type} (w : α → ℤ) (r : ℤ) (l : List α) (hw : ∀ x ∈ l, 0 ≤ w x ∧ w x ≤ r) (Z : Fin 4 → ℤ) (hZ : ∀ k k', Z k - Z k' ≤ r) :
    ∃ A : Fin 4 → List α, (all4 A).Perm l ∧ ∀ k k', (Z k + ((A k).map w).sum) - (Z k' + ((A k').map w).sum) ≤ r := by
  induction l generalizing Z with
  | nil => exact ⟨fun _ => [], by simp [all4], by simpa using hZ⟩
  | cons x l ih =>
      rw [List.forall_mem_cons] at hw
      obtain ⟨k0, hk⟩ := exists_min4 Z
      obtain ⟨A, h1, h2⟩ := ih hw.2 (fun k => Z k + if k0 = k then w x else 0) (fun k k' => range_step hZ hk hw.1.1 hw.1.2 k k')
      refine ⟨fun k => if k0 = k then x :: A k else A k, ?_, fun k k' => ?_⟩
      · refine List.Perm.trans ?_ (h1.cons x)
        classical
        rw [List.perm_iff_count]; intro a
        match k0 with
        | 0 => simp [all4, List.count_append, List.count_cons]; try omega
        | 1 => simp [all4, List.count_append, List.count_cons]; try omega
        | 2 => simp [all4, List.count_append, List.count_cons]; try omega
        | 3 => simp [all4, List.count_append, List.count_cons]; try omega
      · have := h2 k k'
        have e : ∀ k, Z k + ((if k0 = k then x :: A k else A k).map w).sum = Z k + (if k0 = k then w x else 0) + ((A k).map w).sum := by
          intro k; split_ifs <;> simp; ring
        rw [e, e]; exact this

def altD (j : ℕ) : List ℤ := 1 :: (List.replicate j [-1, 1]).flatten

/-- The corners. `K k`: classes with `D`; `σ k`: the second class, if it is at this corner; `dl k`: the diagonal classes of `K k`; `pd k`: the pure diagonal vectors. -/
structure Corner (n : ℕ) (K : Fin 4 → List (Vec × ℤ)) (dl pd : Fin 4 → List ℤ) (σ : Fin 4 → List Vec) : Prop where
  alt : ∀ k, ∃ j, (K k).map Prod.snd = altD j
  shape : ∀ k, (K k).map Prod.fst = σ k ++ (dl k).map gcdd ∨ ∃ b l, σ k = [secC n] ∧ dl k = b :: l ∧ (K k).map Prod.fst = gcdd b :: secC n :: l.map gcdd
  sig : (∀ k, σ k = []) ∨ ∃ k0, σ k0 = [secC n] ∧ ∀ k, k ≠ k0 → σ k = []
  pos : ∀ k, ∀ b ∈ dl k, 0 < b ∧ b ≤ n
  range : ∀ k k', ((dl k).sum + (pd k).sum + n * (σ k).length) - ((dl k').sum + (pd k').sum + n * (σ k').length) ≤ 2 * n

def pairK (x : ℤ × ℤ) : List (Vec × ℤ) := [(gcdd x.1, -1), (gcdd x.2, 1)]

theorem pairK_multiset (l : List (ℤ × ℤ)) : ((l.flatMap pairK : List (Vec × ℤ)) : Multiset (Vec × ℤ)) =
    (((l.map Prod.fst).map fun b => (gcdd b, (-1 : ℤ)) : List (Vec × ℤ)) : Multiset (Vec × ℤ)) + (((l.map Prod.snd).map fun b => (gcdd b, (1 : ℤ)) : List (Vec × ℤ)) : Multiset (Vec × ℤ)) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
      rw [List.flatMap_cons, ← Multiset.coe_add, ih]
      simp only [pairK, List.map_cons, ← Multiset.cons_coe, ← Multiset.singleton_add, Multiset.coe_nil, add_zero]; abel

/-- further pairs `(-, +)` and pure diagonal vectors -/
theorem Corner.extend {n : ℕ} {K : Fin 4 → List (Vec × ℤ)} {dl : Fin 4 → List ℤ} {σ : Fin 4 → List Vec} (h : Corner n K dl (fun _ => []) σ)
    (prs : List (ℤ × ℤ)) (hp : ∀ x ∈ prs, (0 < x.1 ∧ x.1 ≤ n) ∧ (0 < x.2 ∧ x.2 ≤ n)) (D : List ℤ) (hD : ∀ b ∈ D, 0 < b ∧ b ≤ n) :
    ∃ K' dl' pd, Corner n K' dl' pd σ ∧ (all4 pd).Perm D ∧
      ((all4 K' : List (Vec × ℤ)) : Multiset (Vec × ℤ)) = (all4 K : List (Vec × ℤ)) + ((prs.flatMap pairK : List (Vec × ℤ)) : Multiset (Vec × ℤ)) := by
  obtain ⟨A, a1, a2⟩ := greedyA (fun x : ℤ × ℤ => x.1 + x.2) (2 * n) prs (fun x hx => by have := hp x hx; constructor <;> omega)
    (fun k => (dl k).sum + n * (σ k).length) (fun k k' => by have := h.range k k'; simpa using this)
  obtain ⟨B, b1, b2⟩ := greedyA (fun x : ℤ => x) (2 * n) D (fun x hx => by have := hD x hx; constructor <;> omega) _ a2
  have hA : ∀ k, ∀ x ∈ A k, (0 < x.1 ∧ x.1 ≤ n) ∧ (0 < x.2 ∧ x.2 ≤ n) := fun k x hx => hp x (a1.mem_iff.mp (mem_all4.mpr ⟨k, hx⟩))
  have es : ∀ l : List (ℤ × ℤ), (l.flatMap fun x => [x.1, x.2]).sum = (l.map fun x => x.1 + x.2).sum := by
    intro l; induction l with
    | nil => rfl
    | cons x l ih => rw [List.flatMap_cons, List.sum_append, ih]; simp
  have ef : ∀ l : List (ℤ × ℤ), (l.flatMap pairK).map Prod.fst = (l.flatMap fun x => [x.1, x.2]).map gcdd := by
    intro l; induction l with
    | nil => rfl
    | cons x l ih => rw [List.flatMap_cons, List.map_append, ih, List.flatMap_cons, List.map_append]; simp [pairK]
  have ed : ∀ l : List (ℤ × ℤ), (l.flatMap pairK).map Prod.snd = (List.replicate l.length [-1, 1]).flatten := by
    intro l; induction l with
    | nil => rfl
    | cons x l ih => rw [List.flatMap_cons, List.map_append, ih, List.length_cons, List.replicate_succ, List.flatten_cons]; simp [pairK]
  refine ⟨fun k => K k ++ (A k).flatMap pairK, fun k => dl k ++ (A k).flatMap fun x => [x.1, x.2], B, ⟨?_, ?_, h.sig, ?_, ?_⟩, b1, ?_⟩
  · intro k; obtain ⟨j, hj⟩ := h.alt k
    refine ⟨j + (A k).length, ?_⟩
    rw [List.map_append, hj, ed]; simp only [altD, List.cons_append]; rw [List.replicate_add, List.flatten_append]
  · intro k
    rcases h.shape k with e | ⟨b, l, e1, e2, e3⟩
    · left; rw [List.map_append, e, ef, List.map_append, List.append_assoc]
    · right; exact ⟨b, l ++ (A k).flatMap fun x => [x.1, x.2], e1, by rw [e2, List.cons_append], by rw [List.map_append, e3, ef, List.map_append]; rfl⟩
  · intro k b hb
    rcases List.mem_append.mp hb with hb | hb
    · exact h.pos k b hb
    · obtain ⟨x, hx, hb⟩ := List.mem_flatMap.mp hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact (hA k x hx).1
      · exact (hA k x hx).2
  · intro k k'; have := b2 k k'
    simp only [List.map_id'] at this
    rw [List.sum_append, List.sum_append, es, es]; linarith
  · rw [all4_append, all4_flatMap]; congr 1
    exact Multiset.coe_eq_coe.mpr (a1.flatMap_right _)

/-- the multiset of the options of type (C) -/
def Cset (n : ℕ) (P N : List ℤ) (i j : ℕ) : Multiset (Vec × ℤ) :=
  ((P.map fun b => (gcdd b, (1 : ℤ)) : List (Vec × ℤ)) : Multiset (Vec × ℤ)) + ((N.map fun b => (gcdd b, (-1 : ℤ)) : List (Vec × ℤ)) : Multiset (Vec × ℤ))
    + i • {(secC n, 1)} + j • {(secC n, -1)}

theorem zip_ok {N P : List ℤ} (h : N.length = P.length) : (N.zip P).map Prod.fst = N ∧ (N.zip P).map Prod.snd = P :=
  ⟨List.map_fst_zip h.le, List.map_snd_zip h.ge⟩

theorem corners (n : ℕ) (P N D : List ℤ) (i j : ℕ) (hij : i + j ≤ 1) (hl : P.length + i = N.length + j + 4) (hP : ∀ b ∈ P, 0 < b ∧ b ≤ n)
    (hN : ∀ b ∈ N, 0 < b ∧ b ≤ n) (hD : ∀ b ∈ D, 0 < b ∧ b ≤ n) :
    ∃ K dl pd σ, Corner n K dl pd σ ∧ (all4 pd).Perm D ∧ ((all4 K : List (Vec × ℤ)) : Multiset (Vec × ℤ)) = Cset n P N i j := by
  have zp : ∀ P' : List ℤ, (∀ b ∈ P', 0 < b ∧ b ≤ (n : ℤ)) → ∀ x ∈ N.zip P', (0 < x.1 ∧ x.1 ≤ n) ∧ (0 < x.2 ∧ x.2 ≤ n) := fun P' h x hx =>
    ⟨hN _ (List.of_mem_zip hx).1, h _ (List.of_mem_zip hx).2⟩
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1) := by omega
  · -- no second class
    match P, hP, hl with
    | p0 :: p1 :: p2 :: p3 :: P', hP, hl =>
      simp only [List.length_cons] at hl
      simp only [List.forall_mem_cons] at hP
      obtain ⟨h0, h1, h2, h3, h4⟩ := hP
      obtain ⟨z1, z2⟩ := zip_ok (N := N) (P := P') (by omega)
      have base : Corner n (fun k => [(gcdd (![p0, p1, p2, p3] k), 1)]) (fun k => [![p0, p1, p2, p3] k]) (fun _ => []) (fun _ => []) := by
        refine ⟨fun k => ⟨0, by simp [altD]⟩, fun k => .inl (by simp), .inl fun _ => rfl, ?_, ?_⟩
        · intro k b hb; rw [List.mem_singleton] at hb; subst hb; fin_cases k <;> simp <;> omega
        · intro k k'; fin_cases k <;> fin_cases k' <;> simp <;> omega
      obtain ⟨K, dl, pd, c1, c2, c3⟩ := base.extend _ (zp P' h4) D hD
      refine ⟨K, dl, pd, _, c1, c2, ?_⟩
      rw [c3, pairK_multiset, z1, z2]
      simp only [Cset, all4, List.map_cons, ← Multiset.cons_coe, ← Multiset.singleton_add, ← Multiset.coe_add, Multiset.coe_nil, zero_smul]
      simp [-Multiset.coe_add, ← Multiset.singleton_add, ← Multiset.cons_coe]; abel
  · match P, hP, hl with
    | p1 :: p2 :: p3 :: P', hP, hl =>
      simp only [List.length_cons] at hl
      simp only [List.forall_mem_cons] at hP
      obtain ⟨h1, h2, h3, h4⟩ := hP
      obtain ⟨z1, z2⟩ := zip_ok (N := N) (P := P') (by omega)
      have base : Corner n (![[(secC n, 1)], [(gcdd p1, 1)], [(gcdd p2, 1)], [(gcdd p3, 1)]]) (![[], [p1], [p2], [p3]]) (fun _ => []) (![[secC n], [], [], []]) := by
        refine ⟨?_, ?_, .inr ⟨0, rfl, ?_⟩, ?_, ?_⟩
        · intro k; refine ⟨0, ?_⟩; fin_cases k <;> simp [altD]
        · intro k; left; fin_cases k <;> simp
        · intro k hk; fin_cases k <;> simp at hk ⊢
        · intro k b hb; fin_cases k <;> simp at hb <;> subst hb <;> assumption
        · intro k k'; fin_cases k <;> fin_cases k' <;> simp <;> omega
      obtain ⟨K, dl, pd, c1, c2, c3⟩ := base.extend _ (zp P' h4) D hD
      refine ⟨K, dl, pd, _, c1, c2, ?_⟩
      rw [c3, pairK_multiset, z1, z2]
      simp only [Cset, all4, List.map_cons, ← Multiset.cons_coe, ← Multiset.singleton_add, ← Multiset.coe_add, Multiset.coe_nil, zero_smul]
      simp [-Multiset.coe_add, ← Multiset.singleton_add, ← Multiset.cons_coe]; abel
  · match P, hP, hl with
    | p0 :: p1 :: p2 :: p3 :: p4 :: P', hP, hl =>
      simp only [List.length_cons] at hl
      simp only [List.forall_mem_cons] at hP
      obtain ⟨h0, h1, h2, h3, h5, h4⟩ := hP
      obtain ⟨z1, z2⟩ := zip_ok (N := N) (P := P') (by omega)
      set f := ![p0, p1, p2, p3] with hf
      have f1 : ∀ k, 0 < f k ∧ f k ≤ n := by intro k; fin_cases k <;> simpa [hf]
      obtain ⟨k0, hk⟩ := exists_min4 f
      have base : Corner n (fun k => if k0 = k then [(gcdd (f k), 1), (secC n, -1), (gcdd p4, 1)] else [(gcdd (f k), 1)]) (fun k => if k0 = k then [f k, p4] else [f k]) (fun _ => [])
          (fun k => if k0 = k then [secC n] else []) := by
        refine ⟨?_, ?_, .inr ⟨k0, by simp, ?_⟩, ?_, ?_⟩
        · intro k; by_cases e : k0 = k
          · exact ⟨1, by simp [altD, e]⟩
          · exact ⟨0, by simp [altD, e]⟩
        · intro k; by_cases e : k0 = k
          · right; exact ⟨f k, [p4], by simp [e]⟩
          · left; simp [e]
        · intro k hk'; simp [Ne.symm hk']
        · intro k b hb; by_cases e : k0 = k
          · simp only [e, ite_true, List.mem_cons, List.not_mem_nil, or_false] at hb
            rcases hb with rfl | rfl
            · exact f1 k
            · exact h5
          · simp only [e, ite_false, List.mem_singleton] at hb; subst hb; exact f1 k
        · intro k k'
          have a := hk k'; have b := f1 k; have c := f1 k'
          by_cases e : k0 = k <;> by_cases e' : k0 = k'
          · subst e; subst e'; simp
          · subst e; simp [e']; omega
          · subst e'; simp [e]; omega
          · simp [e, e']; omega
      obtain ⟨K, dl, pd, c1, c2, c3⟩ := base.extend _ (zp P' h4) D hD
      refine ⟨K, dl, pd, _, c1, c2, ?_⟩
      rw [c3, pairK_multiset, z1, z2]
      match k0 with
      | 0 => simp [-Multiset.coe_add, -Multiset.cons_coe, Cset, all4, hf, ← Multiset.singleton_add, ← Multiset.cons_coe, ← Multiset.coe_add]; abel
      | 1 => simp [-Multiset.coe_add, -Multiset.cons_coe, Cset, all4, hf, ← Multiset.singleton_add, ← Multiset.cons_coe, ← Multiset.coe_add]; abel
      | 2 => simp [-Multiset.coe_add, -Multiset.cons_coe, Cset, all4, hf, ← Multiset.singleton_add, ← Multiset.cons_coe, ← Multiset.coe_add]; abel
      | 3 => simp [-Multiset.coe_add, -Multiset.cons_coe, Cset, all4, hf, ← Multiset.singleton_add, ← Multiset.cons_coe, ← Multiset.coe_add]; abel

/-- the parts of the input -/
theorem split_input (n : ℕ) (M : Multiset (Vec × ℤ)) (h : ∀ x ∈ M, (0 ≤ x.1.2 ∧ x.1.2 ≤ x.1.1 ∧ 0 < x.1.1 ∧ x.1.1 + x.1.2 ≤ 2 * n) ∧
      ((x.2 = 0 ∧ Even x.1.1 ∧ Even x.1.2) ∨ ((x.2 = 1 ∨ x.2 = -1) ∧ Odd x.1.1 ∧ (x.1.2 = x.1.1 ∨ x.1 = ((n : ℤ) + 1, (n : ℤ) - 1))))) :
    ∃ (E : Multiset Vec) (D P N : List ℤ) (i j : ℕ), M = E.map (fun z => (z, (0 : ℤ))) + ((D.map fun b => (gcdd b, (0 : ℤ)) : List (Vec × ℤ)) : Multiset (Vec × ℤ)) + Cset n P N i j ∧
      (∀ z ∈ E, (Cl z ∧ z.1 + z.2 ≤ 2 * n) ∧ Even z.1 ∧ Even z.2) ∧ (∀ b ∈ D, (0 < b ∧ b ≤ n) ∧ Even b) ∧ (∀ b ∈ P, (0 < b ∧ b ≤ n) ∧ Odd b) ∧ (∀ b ∈ N, (0 < b ∧ b ≤ n) ∧ Odd b) ∧
      (0 < i + j → Odd ((n : ℤ) + 1)) := by
  induction M using Multiset.induction_on with
  | empty => exact ⟨0, [], [], [], 0, 0, by simp [Cset], by simp⟩
  | cons x M ih =>
      obtain ⟨E, D, P, N, i, j, e, h1, h2, h3, h4, h5⟩ := ih fun y hy => h y (Multiset.mem_cons_of_mem hy)
      obtain ⟨⟨s1, s2, s3, s4⟩, t⟩ := h x (Multiset.mem_cons_self x M)
      obtain ⟨⟨a, c⟩, d⟩ := x
      simp only at s1 s2 s3 s4 t
      rcases t with ⟨rfl, ha, hc⟩ | ⟨hd, ha, hc⟩
      · by_cases q : c = a
        · subst q
          refine ⟨E, c :: D, P, N, i, j, ?_, h1, List.forall_mem_cons.mpr ⟨⟨⟨s3, by omega⟩, ha⟩, h2⟩, h3, h4, h5⟩
          rw [e, List.map_cons, ← Multiset.cons_coe, ← Multiset.singleton_add, ← Multiset.singleton_add]; simp only [gcdd]; abel
        · refine ⟨(a, c) ::ₘ E, D, P, N, i, j, ?_, ?_, h2, h3, h4, h5⟩
          · rw [e, Multiset.map_cons, ← Multiset.singleton_add, ← Multiset.singleton_add]; abel
          · intro z hz; rcases Multiset.mem_cons.mp hz with rfl | hz
            · exact ⟨⟨⟨s1, by simp only; omega⟩, s4⟩, ha, hc⟩
            · exact h1 z hz
      · by_cases q : c = a
        · subst q
          rcases hd with rfl | rfl
          · refine ⟨E, D, c :: P, N, i, j, ?_, h1, h2, List.forall_mem_cons.mpr ⟨⟨⟨s3, by omega⟩, ha⟩, h3⟩, h4, h5⟩
            rw [e, Cset, Cset, List.map_cons, ← Multiset.cons_coe, ← Multiset.singleton_add, ← Multiset.singleton_add]; simp only [gcdd]; abel
          · refine ⟨E, D, P, c :: N, i, j, ?_, h1, h2, h3, List.forall_mem_cons.mpr ⟨⟨⟨s3, by omega⟩, ha⟩, h4⟩, h5⟩
            rw [e, Cset, Cset, List.map_cons, ← Multiset.cons_coe, ← Multiset.singleton_add, ← Multiset.singleton_add]; simp only [gcdd]; abel
        · have q' := hc.resolve_left q
          rw [Prod.mk.injEq] at q'
          rcases hd with rfl | rfl
          · refine ⟨E, D, P, N, i + 1, j, ?_, h1, h2, h3, h4, fun _ => q'.1 ▸ ha⟩
            rw [e, Cset, Cset, ← Multiset.singleton_add, succ_nsmul, q'.1, q'.2]; simp only [secC]; abel
          · refine ⟨E, D, P, N, i, j + 1, ?_, h1, h2, h3, h4, fun _ => q'.1 ▸ ha⟩
            rw [e, Cset, Cset, ← Multiset.singleton_add, succ_nsmul, q'.1, q'.2]; simp only [secC]; abel

end Fences

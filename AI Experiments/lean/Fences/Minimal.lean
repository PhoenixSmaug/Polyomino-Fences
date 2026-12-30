import Fences.Euler

/-!
# A minimal enclosing set of pieces

`S` is a set of pieces (connected through edges, pairwise disjoint) such that the region of `r0` is finite, and no
subset of `S` with fewer pieces has this property.
* `compl_connected`: the complement of the region `R` is connected through edges; hence `T R = 4`.
* `in_out_le`: the walk around `R` enters and leaves each piece at most twice in total.
-/

namespace Fences
open Finset

theorem rtg_symm {α : Type} {r : α → α → Prop} (h : ∀ a b, r a b → r b a) {a b : α} (hab : Relation.ReflTransGen r a b) :
    Relation.ReflTransGen r b a := by
  induction hab with
  | refl => exact .refl
  | tail _ hs ih => exact ih.head (h _ _ hs)

theorem rtg_mono {α : Type} {r r' : α → α → Prop} (h : ∀ a b, r a b → r' a b) {a b : α} (hab : Relation.ReflTransGen r a b) :
    Relation.ReflTransGen r' a b := by
  induction hab with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail (h _ _ hs)

theorem fin_a : ∀ k : Fin 4, k + 1 + 1 = k + 2 := by decide
theorem fin_b : ∀ k : Fin 4, k + 2 + 1 = k + 3 := by decide
theorem fin_c : ∀ k : Fin 4, k + 3 + 1 = k := by decide
theorem fin_d : ∀ k : Fin 4, k + 2 + 2 = k := by decide
theorem fin_e : ∀ j k : Fin 4, j = k ∨ j = k + 1 ∨ j = k + 2 ∨ j = k + 3 := by decide
theorem fin_f : ∀ j k : Fin 4, j ≠ k → k = j + 1 ∨ k = j + 2 ∨ j = k + 1 := by decide

/-- the region of `r0` with respect to the pieces `S` is finite -/
def Encl (S : Finset (Finset Cell)) (r0 : Cell) : Prop := ∃ R, IsRegion S R ∧ r0 ∈ R

theorem mem_cover {S : Finset (Finset Cell)} {c : Cell} : c ∈ cover S ↔ ∃ Q ∈ S, c ∈ Q := by simp [cover]

theorem adj8_symm {a b : Cell} (h : Adj8 a b) : Adj8 b a := by
  refine ⟨h.1.symm, ?_, ?_⟩
  · rw [abs_sub_comm]; exact h.2.1
  · rw [abs_sub_comm]; exact h.2.2

theorem adj8_of_adj4 {a b : Cell} (h : Adj4 a b) : Adj8 a b := by
  rcases adj4_iff.mp h with rfl | rfl | rfl | rfl <;> refine ⟨fun e => ?_, by simp, by simp⟩ <;>
  · have h1 := congrArg Prod.fst e; have h2 := congrArg Prod.snd e; simp at h1 h2

theorem adj8_diag (v : Cell) (k : Fin 4) : Adj8 (quad v k) (quad v (k + 2)) := by
  fin_cases k <;> refine ⟨fun e => ?_, by simp [quad], by simp [quad]⟩ <;>
  · have h1 := congrArg Prod.fst e; simp [quad] at h1; try omega

theorem adj4_quad (v : Cell) (k : Fin 4) : Adj4 (quad v k) (quad v (k + 1)) := by
  rw [adj4_iff]; fin_cases k <;> simp [quad]

theorem adj8_iff {a b : Cell} : Adj8 a b ↔ Adj4 a b ∨ ∃ v k, a = quad v k ∧ b = quad v (k + 2) := by
  constructor
  · rintro ⟨hne, h1, h2⟩
    obtain ⟨x, y⟩ := a; obtain ⟨z, w⟩ := b
    simp only [abs_le, ne_eq, Prod.mk.injEq] at *
    rw [adj4_iff]; simp only [Prod.mk.injEq]
    by_cases e1 : x = z
    · left; omega
    by_cases e2 : y = w
    · left; omega
    right
    rcases lt_or_gt_of_ne e1 with e1 | e1 <;> rcases lt_or_gt_of_ne e2 with e2 | e2
    · exact ⟨(z, w), 2, by simp [quad]; omega, by simp [quad]⟩
    · exact ⟨(z, y), 1, by simp [quad]; omega, by simp [quad]; omega⟩
    · exact ⟨(x, w), 3, by simp [quad]; omega, by simp [quad]; omega⟩
    · exact ⟨(x, y), 0, by simp [quad], by simp [quad]; omega⟩
  · rintro (h | ⟨v, k, rfl, rfl⟩)
    · exact adj8_of_adj4 h
    · exact adj8_diag v k

/-- a finite set that is closed under free steps contains the region of each of its free cells -/
theorem encl_of_closed {S : Finset (Finset Cell)} {r0 : Cell} (B : Finset Cell) (h0 : r0 ∈ B) (hf : r0 ∉ cover S)
    (h : ∀ c ∈ B, ∀ c', Adj8 c c' → c' ∉ cover S → c' ∈ B) : Encl S r0 := by
  classical
  let rel : Cell → Cell → Prop := fun a b => a ∉ cover S ∧ b ∉ cover S ∧ Adj8 a b
  let R := B.filter fun c => Relation.ReflTransGen rel r0 c
  have free : ∀ c, Relation.ReflTransGen rel r0 c → c ∉ cover S := by
    intro c hc
    rcases Relation.ReflTransGen.cases_tail hc with rfl | ⟨_, _, h⟩
    · exact hf
    · exact h.2.1
  have inB : ∀ c, Relation.ReflTransGen rel r0 c → c ∈ B := by
    intro c hc
    induction hc with
    | refl => exact h0
    | tail _ hs ih => exact h _ ih _ hs.2.2 hs.2.1
  have memR : ∀ c, c ∈ R ↔ Relation.ReflTransGen rel r0 c := fun c => by
    simp only [R, mem_filter]; exact ⟨fun h => h.2, fun h => ⟨inB c h, h⟩⟩
  have fromr : ∀ c, c ∈ R → Relation.ReflTransGen (fun a b => a ∈ R ∧ b ∈ R ∧ Adj8 a b) r0 c := by
    intro c hc
    have := (memR c).mp hc
    clear hc
    induction this with
    | refl => exact .refl
    | tail h1 h2 ih => exact ih.tail ⟨(memR _).mpr h1, (memR _).mpr (h1.tail h2), h2.2.2⟩
  refine ⟨R, ⟨fun p hp => free p ((memR p).mp hp), ⟨⟨r0, (memR r0).mpr .refl⟩, fun p hp q hq => ?_⟩, ?_⟩, (memR r0).mpr .refl⟩
  · refine Relation.ReflTransGen.trans ?_ (fromr q hq)
    have := fromr p hp
    refine rtg_symm ?_ this
    intro a b h; exact ⟨h.2.1, h.1, adj8_symm h.2.2⟩
  · intro p hp q hpq hq
    exact (memR q).mpr (((memR p).mp hp).tail ⟨free p ((memR p).mp hp), hq, hpq⟩)

/-- all cells outside a box are connected through edges outside the box -/
theorem far_connected {M : ℤ} {X : Finset Cell} (hX : X ⊆ box M) {rel : Cell → Cell → Prop}
    (hr : ∀ a b, a ∉ X → b ∉ X → Adj4 a b → rel a b) {p : Cell} (hp : p ∉ box M) :
    Relation.ReflTransGen rel p (M + 1, M + 1) ∧ Relation.ReflTransGen rel (M + 1, M + 1) p := by
  have out : ∀ c : Cell, c ∉ box M → c ∉ X := fun c h h' => h (hX h')
  have vert : ∀ x (n : ℕ) a, (∀ y, (x, y) ∉ box M) →
      Relation.ReflTransGen rel (x, a) (x, a + n) ∧ Relation.ReflTransGen rel (x, a + n) (x, a) := by
    intro x n a h
    induction n with
    | zero => simp; exact .refl
    | succ n ih =>
        have e : Adj4 (x, a + n) (x, a + (n + 1 : ℕ)) := by rw [adj4_iff]; simp; omega
        exact ⟨ih.1.tail (hr _ _ (out _ (h _)) (out _ (h _)) e), ih.2.head (hr _ _ (out _ (h _)) (out _ (h _)) (adj4_symm e))⟩
  have horz : ∀ y (n : ℕ) a, (∀ x, (x, y) ∉ box M) →
      Relation.ReflTransGen rel (a, y) (a + n, y) ∧ Relation.ReflTransGen rel (a + n, y) (a, y) := by
    intro y n a h
    induction n with
    | zero => simp; exact .refl
    | succ n ih =>
        have e : Adj4 (a + n, y) (a + (n + 1 : ℕ), y) := by rw [adj4_iff]; simp; omega
        exact ⟨ih.1.tail (hr _ _ (out _ (h _)) (out _ (h _)) e), ih.2.head (hr _ _ (out _ (h _)) (out _ (h _)) (adj4_symm e))⟩
  have vert' : ∀ x a b, (∀ y, (x, y) ∉ box M) → Relation.ReflTransGen rel (x, a) (x, b) := by
    intro x a b h
    rcases le_total a b with hab | hab
    · obtain ⟨n, rfl⟩ := Int.le.dest hab; exact (vert x n a h).1
    · obtain ⟨n, rfl⟩ := Int.le.dest hab; exact (vert x n b h).2
  have horz' : ∀ y a b, (∀ x, (x, y) ∉ box M) → Relation.ReflTransGen rel (a, y) (b, y) := by
    intro x a b h
    rcases le_total a b with hab | hab
    · obtain ⟨n, rfl⟩ := Int.le.dest hab; exact (horz x n a h).1
    · obtain ⟨n, rfl⟩ := Int.le.dest hab; exact (horz x n b h).2
  obtain ⟨x, y⟩ := p
  have t1 : ∀ x, (x, M + 1) ∉ box M := fun x h => by have := mem_box.mp h; simp only at this; omega
  have t2 : ∀ y, (M + 1, y) ∉ box M := fun x h => by have := mem_box.mp h; simp only at this; omega
  rw [mem_box] at hp
  by_cases h1 : x < -M ∨ M < x
  · have t3 : ∀ y, (x, y) ∉ box M := fun y h => by have := mem_box.mp h; simp only at this; omega
    exact ⟨(vert' x y (M + 1) t3).trans (horz' _ _ _ t1), (horz' _ _ _ t1).trans (vert' x (M + 1) y t3)⟩
  · have t3 : ∀ x, (x, y) ∉ box M := fun x' h => by have := mem_box.mp h; simp only at this hp; omega
    exact ⟨(horz' y x (M + 1) t3).trans (vert' _ _ _ t2), (vert' _ _ _ t2).trans (horz' y (M + 1) x t3)⟩

theorem exists_box (X : Finset Cell) : ∃ M : ℤ, 0 < M ∧ X ⊆ box M := by
  refine ⟨∑ c ∈ X, (|c.1| + |c.2|) + 1, by positivity, fun c hc => ?_⟩
  have := Finset.single_le_sum (f := fun c : Cell => |c.1| + |c.2|) (fun i _ => by positivity) hc
  have h1 := abs_nonneg c.1; have h2 := abs_nonneg c.2
  have h3 := neg_abs_le c.1; have h4 := neg_abs_le c.2; have h5 := le_abs_self c.1; have h6 := le_abs_self c.2
  rw [mem_box]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- if no finite set is closed under steps that avoid `X`, the complement of `X` is connected -/
theorem connected_of_no_closed {X : Finset Cell} {J : Cell → Bool}
    (h : ∀ B : Finset Cell, B.Nonempty → (∀ c ∈ B, c ∉ X) → (∀ c ∈ B, ∀ c', c' ∉ X → Step J c c' → c' ∈ B) → False) :
    ∀ p, p ∉ X → ∀ q, q ∉ X → Relation.ReflTransGen (fun a b => a ∉ X ∧ b ∉ X ∧ Step J a b) p q := by
  classical
  obtain ⟨M, hM, hX⟩ := exists_box X
  have hr : ∀ a b, a ∉ X → b ∉ X → Adj4 a b → (fun a b => a ∉ X ∧ b ∉ X ∧ Step J a b) a b := fun a b h1 h2 h3 => ⟨h1, h2, .inl h3⟩
  have sy : ∀ a b, (fun a b => a ∉ X ∧ b ∉ X ∧ Step J a b) a b → (fun a b => a ∉ X ∧ b ∉ X ∧ Step J a b) b a := by
    rintro a b ⟨h1, h2, h3 | ⟨v, k, h4, rfl, rfl⟩⟩
    · exact ⟨h2, h1, .inl (adj4_symm h3)⟩
    · refine ⟨h2, h1, .inr ⟨v, k + 2, h4, rfl, ?_⟩⟩
      rw [fin_d]
  have reach : ∀ p, p ∉ X → Relation.ReflTransGen (fun a b => a ∉ X ∧ b ∉ X ∧ Step J a b) p (M + 1, M + 1) := by
    intro p hp
    by_contra hcon
    have hin : ∀ c, Relation.ReflTransGen (fun a b => a ∉ X ∧ b ∉ X ∧ Step J a b) p c → c ∈ box M := by
      intro c hc; by_contra hb
      exact hcon (hc.trans (far_connected hX hr hb).1)
    refine h ((box M).filter fun c => Relation.ReflTransGen (fun a b => a ∉ X ∧ b ∉ X ∧ Step J a b) p c)
      ⟨p, mem_filter.mpr ⟨hin p .refl, .refl⟩⟩ ?_ ?_
    · intro c hc
      rcases Relation.ReflTransGen.cases_tail (mem_filter.mp hc).2 with rfl | ⟨_, _, h⟩
      · exact hp
      · exact h.2.1
    · intro c hc c' hc' hs
      have hcX : c ∉ X := by
        rcases Relation.ReflTransGen.cases_tail (mem_filter.mp hc).2 with rfl | ⟨_, _, h⟩
        · exact hp
        · exact h.2.1
      have := (mem_filter.mp hc).2.tail (⟨hcX, hc', hs⟩ : (fun a b => a ∉ X ∧ b ∉ X ∧ Step J a b) c c')
      exact mem_filter.mpr ⟨hin c' this, this⟩
  intro p hp q hq
  exact (reach p hp).trans (rtg_symm sy (reach q hq))

/-- the situation studied in this file -/
structure MinEncl (S : Finset (Finset Cell)) (r0 : Cell) (R : Finset Cell) : Prop where
  conn : ∀ Q ∈ S, Connected Adj4 Q
  disj : ∀ P ∈ S, ∀ Q ∈ S, P ≠ Q → Disjoint P Q
  region : IsRegion S R
  mem : r0 ∈ R
  min : ∀ S' ⊆ S, Encl S' r0 → S' = S

variable {S : Finset (Finset Cell)} {r0 : Cell} {R : Finset Cell}

theorem conn_subset {Q B : Finset Cell} (hQ : Connected Adj4 Q) {c : Cell} (hc : c ∈ Q) (hB : c ∈ B)
    (h : ∀ a ∈ B, ∀ b ∈ Q, Adj4 a b → b ∈ B) : ∀ b ∈ Q, b ∈ B := by
  intro b hb
  have := hQ.2 c hc b hb
  clear hb
  induction this with
  | refl => exact hB
  | tail _ hs ih => exact h _ ih _ hs.2.1 hs.2.2

theorem MinEncl.nbr (m : MinEncl S r0 R) {c c' : Cell} (hc : c ∈ R) (h : Adj8 c c') (hc' : c' ∉ R) :
    ∃ Q ∈ S, c' ∈ Q := by
  by_contra hcon
  exact hc' (m.region.maximal c hc c' h (fun h => hcon (mem_cover.mp h)))

theorem MinEncl.not_mem_R (m : MinEncl S r0 R) {Q : Finset Cell} (hQ : Q ∈ S) {c : Cell} (hc : c ∈ Q) : c ∉ R :=
  fun h => m.region.free c h (mem_cover.mpr ⟨Q, hQ, hc⟩)

theorem MinEncl.compl_connected (m : MinEncl S r0 R) :
    ∀ p, p ∉ R → ∀ q, q ∉ R → Relation.ReflTransGen (fun a b => a ∉ R ∧ b ∉ R ∧ Step (neg fun _ => true) a b) p q := by
  classical
  apply connected_of_no_closed
  intro B hBne hBR hBc
  have hBc4 : ∀ c ∈ B, ∀ c', c' ∉ R → Adj4 c c' → c' ∈ B := fun c hc c' h h' => hBc c hc c' h (.inl h')
  have absorb : ∀ Q ∈ S, ∀ c ∈ Q, c ∈ B → ∀ b ∈ Q, b ∈ B := fun Q hQ c hc hB =>
    conn_subset (m.conn Q hQ) hc hB fun a ha b hb hab => hBc4 a ha b (m.not_mem_R hQ hb) hab
  let S' := S.filter fun Q => ∀ c ∈ Q, c ∉ B
  have fromR : ∀ c ∈ R, ∀ c', Adj8 c c' → c' ∉ cover S' → c' ∉ R → c' ∈ B := by
    intro c hc c' h h1 h2
    obtain ⟨Q, hQ, hcQ⟩ := m.nbr hc h h2
    have : Q ∉ S' := fun hQ' => h1 (mem_cover.mpr ⟨Q, hQ', hcQ⟩)
    simp only [S', mem_filter, not_and, not_forall, not_not] at this
    obtain ⟨d, hd, hdB⟩ := this hQ
    exact absorb Q hQ d hd hdB c' hcQ
  have he : Encl S' r0 := by
    refine encl_of_closed (R ∪ B) (mem_union_left _ m.mem) ?_ ?_
    · intro h; obtain ⟨Q, hQ, h⟩ := mem_cover.mp h
      exact m.not_mem_R (mem_filter.mp hQ).1 h m.mem
    · intro c hc c' h h1
      by_cases h2 : c' ∈ R
      · exact mem_union_left _ h2
      refine mem_union_right _ ?_
      rcases mem_union.mp hc with hc | hc
      · exact fromR c hc c' h h1 h2
      · rcases adj8_iff.mp h with h | ⟨v, k, rfl, rfl⟩
        · exact hBc4 c hc c' h2 h
        · have a1 := adj4_quad v k
          have a2 : Adj4 (quad v (k + 1)) (quad v (k + 2)) := by
            have := adj4_quad v (k + 1); rwa [fin_a] at this
          by_cases hx : quad v (k + 1) ∈ R
          · exact fromR _ hx _ (adj8_of_adj4 a2) h1 h2
          · exact hBc4 _ (hBc4 _ hc _ hx a1) _ h2 a2
  have hS := m.min S' (filter_subset _ _) he
  have hfree : ∀ c ∈ B, c ∉ cover S := by
    intro c hc h; obtain ⟨Q, hQ, h⟩ := mem_cover.mp h
    rw [← hS] at hQ; exact (mem_filter.mp hQ).2 c h hc
  obtain ⟨c, hc, hmax⟩ := B.exists_max_image Prod.snd hBne
  have a : Adj4 c (c.1, c.2 + 1) := by rw [adj4_iff]; simp
  by_cases h : (c.1, c.2 + 1) ∈ R
  · exact hBR c hc (m.region.maximal _ h c (adj8_symm (adj8_of_adj4 a)) (hfree c hc))
  · have := hmax _ (hBc4 c hc _ h a); simp at this

theorem connectedJ_R (h : IsRegion S R) : ConnectedJ (fun _ => true) R := by
  intro p hp q hq
  refine rtg_mono ?_ (h.connected.2 p hp q hq)
  rintro a b ⟨h1, h2, h3⟩
  refine ⟨h1, h2, ?_⟩
  rcases adj8_iff.mp h3 with h | ⟨v, k, rfl, rfl⟩
  · exact .inl h
  · exact .inr ⟨v, k, rfl, rfl, rfl⟩

/-- **The total turning of the boundary of the region is exactly 4.** -/
theorem MinEncl.T_R (m : MinEncl S r0 R) : T R (fun _ => true) = 4 :=
  le_antisymm (T_le ⟨r0, m.mem⟩ (connectedJ_R m.region)) (le_T ⟨r0, m.mem⟩ m.compl_connected)

/-- the piece `P` with its holes filled -/
theorem MinEncl.exists_filled (m : MinEncl S r0 R) {P : Finset Cell} (hP : P ∈ S) (hS : 2 ≤ S.card) :
    ∃ H : Finset Cell, P ⊆ H ∧ (∀ c ∈ R, c ∉ H) ∧ (∀ c, c ∉ H → ∀ c', Adj8 c c' → c' ∉ P → c' ∉ H) ∧
      (∀ B : Finset Cell, B.Nonempty → (∀ c ∈ B, c ∉ H) → (∀ c ∈ B, ∀ c', Adj8 c c' → c' ∉ P → c' ∈ B) → r0 ∈ B) := by
  classical
  let rel : Cell → Cell → Prop := fun a b => a ∉ P ∧ b ∉ P ∧ Adj8 a b
  have hr0 : r0 ∉ P := fun h => m.not_mem_R hP h m.mem
  have sy : ∀ a b, rel a b → rel b a := fun a b h => ⟨h.2.1, h.1, adj8_symm h.2.2⟩
  have hnP : ∀ c, Relation.ReflTransGen rel r0 c → c ∉ P := by
    intro c hc
    rcases Relation.ReflTransGen.cases_tail hc with rfl | ⟨_, _, h⟩
    · exact hr0
    · exact h.2.1
  obtain ⟨M, hM, hPM⟩ := exists_box P
  have hfar : ∀ c, c ∉ box M → Relation.ReflTransGen rel r0 c := by
    have hr : ∀ a b, a ∉ P → b ∉ P → Adj4 a b → rel a b := fun a b h1 h2 h3 => ⟨h1, h2, adj8_of_adj4 h3⟩
    have : ∃ d, d ∉ box M ∧ Relation.ReflTransGen rel r0 d := by
      by_contra hcon; push Not at hcon
      have he : Encl {P} r0 := by
        refine encl_of_closed ((box M).filter fun c => Relation.ReflTransGen rel r0 c) ?_ ?_ ?_
        · refine mem_filter.mpr ⟨?_, .refl⟩
          by_contra h; exact hcon r0 h .refl
        · simpa [cover] using hr0
        · intro c hc c' h h'
          have h' : c' ∉ P := by simpa [cover] using h'
          have := (mem_filter.mp hc).2.tail (⟨hnP c (mem_filter.mp hc).2, h', h⟩ : rel c c')
          refine mem_filter.mpr ⟨?_, this⟩
          by_contra hb; exact hcon c' hb this
      have := m.min {P} (by simpa using hP) he
      rw [← this] at hS; simp at hS
    obtain ⟨d, hd, hd'⟩ := this
    intro c hc
    exact (hd'.trans (far_connected hPM hr hd).1).trans (far_connected hPM hr hc).2
  let H := (box M).filter fun c => ¬ Relation.ReflTransGen rel r0 c
  have memH : ∀ c, c ∉ H ↔ Relation.ReflTransGen rel r0 c := by
    intro c
    simp only [H, mem_filter, not_and, not_not]
    exact ⟨fun h => by by_cases hb : c ∈ box M; exacts [h hb, hfar c hb], fun h _ => h⟩
  refine ⟨H, ?_, ?_, ?_, ?_⟩
  · intro c hc; by_contra h; exact hnP c ((memH c).mp h) hc
  · intro c hc
    rw [memH]
    refine rtg_mono ?_ (m.region.connected.2 r0 m.mem c hc)
    rintro a b ⟨h1, h2, h3⟩
    exact ⟨fun h => m.not_mem_R hP h h1, fun h => m.not_mem_R hP h h2, h3⟩
  · intro c hc c' h h'
    rw [memH] at *
    exact hc.tail ⟨hnP c hc, h', h⟩
  · rintro B ⟨c, hc⟩ hB hcl
    have aux : ∀ d, Relation.ReflTransGen rel c d → d ∈ B := by
      intro d h
      induction h with
      | refl => exact hc
      | tail _ hs ih => exact hcl _ ih _ hs.2.2 hs.2.1
    exact aux _ (rtg_symm sy ((memH c).mp (hB c hc)))

theorem filled_connected {P H : Finset Cell} (hP : Connected Adj4 P) (hPH : P ⊆ H)
    (hH : ∀ c, c ∉ H → ∀ c', Adj8 c c' → c' ∉ P → c' ∉ H) : ConnectedJ (fun _ => false) H := by
  have sy : ∀ a b, (fun a b => a ∈ H ∧ b ∈ H ∧ Step (fun _ => false) a b) a b → (fun a b => a ∈ H ∧ b ∈ H ∧ Step (fun _ => false) a b) b a := by
    rintro a b ⟨h1, h2, h3 | ⟨_, _, h, _⟩⟩
    · exact ⟨h2, h1, .inl (adj4_symm h3)⟩
    · simp at h
  obtain ⟨M, _, hM⟩ := exists_box H
  have up : ∀ (n : ℕ) (c : Cell), c ∈ H → (M - c.2).toNat ≤ n →
      ∃ d ∈ P, Relation.ReflTransGen (fun a b => a ∈ H ∧ b ∈ H ∧ Step (fun _ => false) a b) c d := by
    intro n
    induction n with
    | zero =>
        intro c hc hn
        by_cases hcP : c ∈ P
        · exact ⟨c, hcP, .refl⟩
        exfalso
        have h1 := mem_box.mp (hM hc)
        have a : Adj4 c (c.1, c.2 + 1) := by rw [adj4_iff]; simp
        have h2 : (c.1, c.2 + 1) ∉ H := fun h => by have := mem_box.mp (hM h); simp only at this; omega
        exact hH _ h2 c (adj8_symm (adj8_of_adj4 a)) hcP hc
    | succ n ih =>
        intro c hc hn
        by_cases hcP : c ∈ P
        · exact ⟨c, hcP, .refl⟩
        have a : Adj4 c (c.1, c.2 + 1) := by rw [adj4_iff]; simp
        have h2 : (c.1, c.2 + 1) ∈ H := by
          by_contra h; exact hH _ h c (adj8_symm (adj8_of_adj4 a)) hcP hc
        obtain ⟨d, hd, hr⟩ := ih _ h2 (by simp only; omega)
        exact ⟨d, hd, hr.head ⟨hc, h2, .inl a⟩⟩
  intro p hp q hq
  obtain ⟨d, hd, h1⟩ := up _ p hp le_rfl
  obtain ⟨e, he, h2⟩ := up _ q hq le_rfl
  refine (h1.trans ?_).trans (rtg_symm sy h2)
  refine rtg_mono ?_ (hP.2 d hd e he)
  rintro a b ⟨h1, h2, h3⟩; exact ⟨hPH h1, hPH h2, .inl h3⟩

/-- `R` surrounds the vertex `v` at least partly -/
def JR (R : Finset Cell) (v : Cell) : Bool := decide (∃ k, quad v k ∈ R)

theorem MinEncl.outer_connected (m : MinEncl S r0 R) {P H : Finset Cell} (hP : P ∈ S) (hPH : P ⊆ H)
    (h2 : ∀ c, c ∉ H → ∀ c', Adj8 c c' → c' ∉ P → c' ∉ H)
    (h3 : ∀ B : Finset Cell, B.Nonempty → (∀ c ∈ B, c ∉ H) → (∀ c ∈ B, ∀ c', Adj8 c c' → c' ∉ P → c' ∈ B) → r0 ∈ B) :
    ∀ p, p ∉ R ∪ H → ∀ q, q ∉ R ∪ H →
      Relation.ReflTransGen (fun a b => a ∉ R ∪ H ∧ b ∉ R ∪ H ∧ Step (neg (JR R)) a b) p q := by
  classical
  apply connected_of_no_closed
  intro B hBne hBU hBc
  have hBR : ∀ c ∈ B, c ∉ R := fun c hc h => hBU c hc (mem_union_left _ h)
  have hBH : ∀ c ∈ B, c ∉ H := fun c hc h => hBU c hc (mem_union_right _ h)
  have nU : ∀ {c}, c ∉ R → c ∉ H → c ∉ R ∪ H := fun h1 h2 h => (mem_union.mp h).elim h1 h2
  have absorb : ∀ Q ∈ S, Q ≠ P → ∀ c ∈ Q, c ∈ B → ∀ b ∈ Q, b ∈ B := fun Q hQ hne c hc hB =>
    conn_subset (m.conn Q hQ) hc hB fun a ha b hb hab =>
      hBc a ha b (nU (m.not_mem_R hQ hb) (h2 a (hBH a ha) b (adj8_of_adj4 hab)
        (fun h => (disjoint_left.mp (m.disj Q hQ P hP hne)) hb h))) (.inl hab)
  let S' := S.filter fun Q => Q = P ∨ ∀ c ∈ Q, c ∉ B
  have hPS' : P ∈ S' := mem_filter.mpr ⟨hP, .inl rfl⟩
  have fromR : ∀ c ∈ R, ∀ c', Adj8 c c' → c' ∉ cover S' → c' ∉ R → c' ∈ B := by
    intro c hc c' h h1 h4
    obtain ⟨Q, hQ, hcQ⟩ := m.nbr hc h h4
    have : Q ∉ S' := fun hQ' => h1 (mem_cover.mpr ⟨Q, hQ', hcQ⟩)
    simp only [S', mem_filter, not_and, not_or, not_forall, not_not] at this
    obtain ⟨hne, d, hd, hdB⟩ := this hQ
    exact absorb Q hQ hne d hd hdB c' hcQ
  -- a vertex around a diagonal step that is touched by `R`
  have diagR : ∀ v k, quad v k ∉ R → quad v (k + 2) ∉ R → JR R v = true →
      ∃ x ∈ R, Adj8 x (quad v k) ∧ Adj8 x (quad v (k + 2)) := by
    intro v k h1 h4 h5
    obtain ⟨j, hj⟩ := of_decide_eq_true h5
    have a1 := adj4_quad v k
    have a2 : Adj4 (quad v (k + 1)) (quad v (k + 2)) := by
      have := adj4_quad v (k + 1); rwa [fin_a] at this
    have a3 : Adj4 (quad v (k + 2)) (quad v (k + 3)) := by
      have := adj4_quad v (k + 2); rwa [fin_b] at this
    have a4 : Adj4 (quad v (k + 3)) (quad v k) := by
      have := adj4_quad v (k + 3); rwa [fin_c] at this
    have := fin_e j k
    rcases this with rfl | rfl | rfl | rfl
    · exact absurd hj h1
    · exact ⟨_, hj, adj8_of_adj4 (adj4_symm a1), adj8_of_adj4 a2⟩
    · exact absurd hj h4
    · exact ⟨_, hj, adj8_of_adj4 a4, adj8_of_adj4 (adj4_symm a3)⟩
  have he : Encl S' r0 := by
    refine encl_of_closed (R ∪ B) (mem_union_left _ m.mem) ?_ ?_
    · intro h; obtain ⟨Q, hQ, h⟩ := mem_cover.mp h
      exact m.not_mem_R (mem_filter.mp hQ).1 h m.mem
    · intro c hc c' h h1
      by_cases h4 : c' ∈ R
      · exact mem_union_left _ h4
      refine mem_union_right _ ?_
      rcases mem_union.mp hc with hc | hc
      · exact fromR c hc c' h h1 h4
      · have hc'H : c' ∉ H := h2 c (hBH c hc) c' h fun h' => h1 (mem_cover.mpr ⟨P, hPS', h'⟩)
        rcases adj8_iff.mp h with h | ⟨v, k, rfl, rfl⟩
        · exact hBc c hc c' (nU h4 hc'H) (.inl h)
        · by_cases hj : JR R v = true
          · obtain ⟨x, hx, _, hx2⟩ := diagR v k (hBR _ hc) h4 hj
            exact fromR x hx _ hx2 h1 h4
          · exact hBc _ hc _ (nU h4 hc'H) (.inr ⟨v, k, by simpa [neg] using hj, rfl, rfl⟩)
  have hS := m.min S' (filter_subset _ _) he
  have hfree : ∀ c ∈ B, c ∉ cover S := by
    intro c hc h; obtain ⟨Q, hQ, h⟩ := mem_cover.mp h
    rw [← hS] at hQ
    rcases (mem_filter.mp hQ).2 with rfl | h'
    · exact hBH c hc (hPH h)
    · exact h' c h hc
  have := h3 B hBne hBH ?_
  · exact hBR _ this m.mem
  · intro c hc c' h h1
    have hc'H : c' ∉ H := h2 c (hBH c hc) c' h h1
    have hc'R : c' ∉ R := fun h' => hBR c hc (m.region.maximal c' h' c (adj8_symm h) (hfree c hc))
    rcases adj8_iff.mp h with h | ⟨v, k, rfl, rfl⟩
    · exact hBc c hc c' (nU hc'R hc'H) (.inl h)
    · by_cases hj : JR R v = true
      · obtain ⟨x, hx, hx1, _⟩ := diagR v k (hBR _ hc) hc'R hj
        exact absurd (m.region.maximal x hx _ hx1 (hfree _ hc)) (hBR _ hc)
      · exact hBc _ hc _ (nU hc'R hc'H) (.inr ⟨v, k, by simpa [neg] using hj, rfl, rfl⟩)

/-- places where the walk around `R` (with `R` on the left) enters `P`: at the vertex `v`, from cell `k` to cell `k+1` -/
def inP (R P : Finset Cell) : Finset (Cell × Fin 4) :=
  (verts R ×ˢ univ).filter fun e => quad e.1 e.2 ∉ R ∧ quad e.1 e.2 ∉ P ∧ quad e.1 (e.2 + 1) ∈ P
def outP (R P : Finset Cell) : Finset (Cell × Fin 4) :=
  (verts R ×ˢ univ).filter fun e => quad e.1 e.2 ∈ P ∧ quad e.1 (e.2 + 1) ∉ R ∧ quad e.1 (e.2 + 1) ∉ P

theorem corner_identity : ∀ a b c d : Fin 3, (a = 0 ∨ b = 0 ∨ c = 0 ∨ d = 0) →
    corner (a = 0) (b = 0) (c = 0) (d = 0) true + corner (a = 1) (b = 1) (c = 1) (d = 1) false
      - corner (a ≠ 2) (b ≠ 2) (c ≠ 2) (d ≠ 2) true =
    2 * (((if a = 2 ∧ b = 1 then 1 else 0) + (if b = 2 ∧ c = 1 then 1 else 0) + (if c = 2 ∧ d = 1 then 1 else 0) + (if d = 2 ∧ a = 1 then 1 else 0))
      + ((if a = 1 ∧ b = 2 then 1 else 0) + (if b = 1 ∧ c = 2 then 1 else 0) + (if c = 1 ∧ d = 2 then 1 else 0) + (if d = 1 ∧ a = 2 then 1 else 0))) := by
  decide

/-- **The walk around the region enters and leaves each piece at most twice in total.** -/
theorem MinEncl.in_out_le (m : MinEncl S r0 R) {P : Finset Cell} (hP : P ∈ S) (hS : 2 ≤ S.card) :
    (inP R P).card + (outP R P).card ≤ 2 := by
  classical
  obtain ⟨H, hPH, h1, h2, h3⟩ := m.exists_filled hP hS
  have tR := m.T_R
  have tH : T H (fun _ => false) ≤ 4 := T_le (by obtain ⟨c, hc⟩ := (m.conn P hP).1; exact ⟨c, hPH hc⟩)
    (filled_connected (m.conn P hP) hPH h2)
  have tU : 4 ≤ T (R ∪ H) (JR R) := le_T ⟨r0, mem_union_left _ m.mem⟩ (m.outer_connected hP hPH h2 h3)
  have vm : ∀ {A B : Finset Cell}, A ⊆ B → verts A ⊆ verts B := fun h v hv => by
    rw [mem_verts] at *; exact hv.imp fun k hk => h hk
  have near : ∀ v k, (∃ j, quad v j ∈ R) → (quad v k ∈ H ↔ quad v k ∈ P) := by
    rintro v k ⟨j, hj⟩
    refine ⟨fun h => ?_, fun h => hPH h⟩
    by_contra hcon
    have hne : j ≠ k := by rintro rfl; exact h1 _ hj h
    have a : Adj8 (quad v j) (quad v k) := by
      have := fin_f j k hne
      rcases this with rfl | rfl | rfl
      · exact adj8_of_adj4 (adj4_quad v j)
      · exact adj8_diag v j
      · exact adj8_symm (adj8_of_adj4 (adj4_quad v k))
    exact h2 _ (h1 _ hj) _ a hcon h
  let W := verts (R ∪ H)
  have e1 := T_eq (fun _ => true) (vm (subset_union_left : R ⊆ R ∪ H))
  have e2 := T_eq (fun _ => false) (vm (subset_union_right : H ⊆ R ∪ H))
  have hin : ∀ (A : Finset (Cell × Fin 4)) (p : Cell × Fin 4 → Prop) [DecidablePred p], A = (verts R ×ˢ univ).filter p →
      (A.card : ℤ) = ∑ v ∈ W, if v ∈ verts R then ∑ k, (if p (v, k) then (1 : ℤ) else 0) else 0 := by
    intro A p _ hA
    rw [hA, ← Finset.sum_filter, Finset.filter_mem_eq_inter, inter_eq_right.mpr (vm (subset_union_left : R ⊆ R ∪ H)),
      ← Finset.sum_product', Finset.sum_boole]
  have key : T R (fun _ => true) + T H (fun _ => false) - T (R ∪ H) (JR R) = 2 * ((inP R P).card + (outP R P).card) := by
    rw [hin (inP R P) _ rfl, hin (outP R P) _ rfl, e1, e2, T, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : v ∈ verts R
    · have hv' := mem_verts.mp hv
      have hJ : JR R v = true := decide_eq_true hv'
      simp only [hv, ite_true, ct, hJ, mem_union, near v _ hv']
      -- label the four cells
      let lab : Fin 4 → Fin 3 := fun k => if quad v k ∈ R then 0 else if quad v k ∈ P then 1 else 2
      have l0 : ∀ k, (quad v k ∈ R) = (lab k = 0) := by
        intro k; simp only [lab]; split_ifs <;> simp_all
      have l1 : ∀ k, (quad v k ∈ P) = (lab k = 1) := by
        intro k; have := fun h => m.not_mem_R hP (c := quad v k) h
        simp only [lab]; split_ifs with ha hb
        · simp; exact fun h => this h ha
        · simp [hb]
        · simp [hb]
      have l2 : ∀ k, (lab k = 0 ∨ lab k = 1) = (lab k ≠ 2) := by intro k; generalize lab k = x; revert x; decide
      have l3 : ∀ k, (¬ lab k = 0 ∧ ¬ lab k = 1) = (lab k = 2) := by intro k; generalize lab k = x; revert x; decide
      have hex : lab 0 = 0 ∨ lab 1 = 0 ∨ lab 2 = 0 ∨ lab 3 = 0 := by
        obtain ⟨k, hk⟩ := hv'; rw [l0] at hk; fin_cases k <;> simp_all
      have := corner_identity (lab 0) (lab 1) (lab 2) (lab 3) hex
      simp only [l0, l1, l2, ← and_assoc, l3, Fin.sum_univ_four]
      exact this
    · have hv' : ∀ k, quad v k ∉ R := by rw [mem_verts] at hv; push Not at hv; exact hv
      have hJ : JR R v = false := by simp [JR, hv']
      simp only [hv, ite_false, ct, hJ, mem_union, hv', false_or]
      simp [corner]
  have : (2 : ℤ) * ((inP R P).card + (outP R P).card) ≤ 4 := by rw [← key]; linarith
  omega

end Fences

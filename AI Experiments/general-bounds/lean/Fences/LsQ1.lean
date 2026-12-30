import Fences.LsK2

/-! The states of the row transfer operator and their meaning. (For [Theorem 27.1].) -/

namespace Fences.LS
open Finset

abbrev Rel2 := Finset (ℤ × ℤ)

/-- the cells of a state -/
def spp (R : Rel2) : Finset ℤ := R.image Prod.fst

/-- a state: a relation on a finite set of integers, symmetric, transitive, neighbours are related -/
structure IsSt (R : Rel2) : Prop where
  ne : R.Nonempty
  sy : ∀ x y, (x, y) ∈ R → (y, x) ∈ R
  tr : ∀ x y z, (x, y) ∈ R → (y, z) ∈ R → (x, z) ∈ R
  nb : ∀ x, (x, x) ∈ R → (x + 1, x + 1) ∈ R → (x, x + 1) ∈ R

theorem mem_spp {R : Rel2} (h : IsSt R) {x : ℤ} : x ∈ spp R ↔ (x, x) ∈ R := by
  unfold spp; rw [mem_image]; constructor
  · rintro ⟨⟨a, b⟩, hp, rfl⟩; exact h.tr _ _ _ hp (h.sy _ _ hp)
  · exact fun h => ⟨_, h, rfl⟩
theorem IsSt.mem {R : Rel2} (h : IsSt R) {x y : ℤ} (hp : (x, y) ∈ R) : x ∈ spp R ∧ y ∈ spp R :=
  ⟨mem_image.2 ⟨_, hp, rfl⟩, mem_image.2 ⟨_, h.sy _ _ hp, rfl⟩⟩

/-- two cells of the new row that are directly connected -/
def Lk (R : Rel2) (S : Finset ℤ) (x y : ℤ) : Prop := x ∈ S ∧ y ∈ S ∧ (x = y + 1 ∨ y = x + 1 ∨ (x, y) ∈ R)
def LkT (R : Rel2) (S : Finset ℤ) (x y : ℤ) : Prop := Relation.ReflTransGen (Lk R S) x y

/-- the next state, if the new row is `S` -/
noncomputable def nx (R : Rel2) (S : Finset ℤ) : Rel2 := @Finset.filter _ (fun p : ℤ × ℤ => LkT R S p.1 p.2) (Classical.decPred _) (S ×ˢ S)
theorem mem_nx {R : Rel2} {S : Finset ℤ} {x y : ℤ} : (x, y) ∈ nx R S ↔ x ∈ S ∧ y ∈ S ∧ LkT R S x y := by
  unfold nx; rw [@Finset.mem_filter _ _ (Classical.decPred _) _ _, mem_product]; simp only [and_assoc]
theorem spp_nx (R : Rel2) (S : Finset ℤ) : spp (nx R S) = S := by
  ext x; unfold spp; rw [mem_image]; constructor
  · rintro ⟨⟨a, b⟩, hp, rfl⟩; exact (mem_nx.1 hp).1
  · exact fun h => ⟨(x, x), mem_nx.2 ⟨h, h, .refl⟩, rfl⟩

/-- the new row touches all blocks -/
def Tc (R : Rel2) (S : Finset ℤ) : Prop := ∀ x ∈ spp R, ∃ y ∈ S, (x, y) ∈ R
def One (R : Rel2) : Prop := ∀ x ∈ spp R, ∀ y ∈ spp R, (x, y) ∈ R

theorem Lk.symm {R : Rel2} (h : ∀ x y, (x, y) ∈ R → (y, x) ∈ R) {S : Finset ℤ} {x y : ℤ} (hl : Lk R S x y) : Lk R S y x :=
  ⟨hl.2.1, hl.1, by rcases hl.2.2 with h1 | h1 | h1; exacts [Or.inr (Or.inl h1), Or.inl h1, Or.inr (Or.inr (h _ _ h1))]⟩
theorem LkT.symm {R : Rel2} (h : ∀ x y, (x, y) ∈ R → (y, x) ∈ R) {S : Finset ℤ} {x y : ℤ} (hl : LkT R S x y) : LkT R S y x := by
  induction hl with
  | refl => exact .refl
  | tail _ h1 ih => exact (Relation.ReflTransGen.single (h1.symm h)).trans ih

theorem st_nx {R : Rel2} (h : ∀ x y, (x, y) ∈ R → (y, x) ∈ R) {S : Finset ℤ} (hS : S.Nonempty) : IsSt (nx R S) where
  ne := by obtain ⟨x, hx⟩ := hS; exact ⟨(x, x), mem_nx.2 ⟨hx, hx, .refl⟩⟩
  sy x y hp := by have := mem_nx.1 hp; exact mem_nx.2 ⟨this.2.1, this.1, this.2.2.symm h⟩
  tr x y z h1 h2 := by have a := mem_nx.1 h1; have b := mem_nx.1 h2; exact mem_nx.2 ⟨a.1, b.2.1, a.2.2.trans b.2.2⟩
  nb x h1 h2 := by have a := mem_nx.1 h1; have b := mem_nx.1 h2; exact mem_nx.2 ⟨a.1, b.1, .single ⟨a.1, b.1, Or.inr (Or.inl rfl)⟩⟩

/-- the state of a first row -/
noncomputable def ini (S : Finset ℤ) : Rel2 := nx ∅ S
theorem st_ini {S : Finset ℤ} (hS : S.Nonempty) : IsSt (ini S) := st_nx (fun _ _ h => by simp at h) hS

theorem Tc.ne {R : Rel2} (h : IsSt R) {S : Finset ℤ} (ht : Tc R S) : S.Nonempty := by
  obtain ⟨⟨x, y⟩, hp⟩ := h.ne; obtain ⟨z, hz, -⟩ := ht x (h.mem hp).1; exact ⟨z, hz⟩

/-! ### lists of rows -/

noncomputable def rn (R : Rel2) (L : List (Finset ℤ)) : Rel2 := L.foldl nx R
/-- every row touches all blocks of the state below it -/
def Ok : Rel2 → List (Finset ℤ) → Prop
  | _, [] => True
  | R, S :: L => Tc R S ∧ Ok (nx R S) L

theorem rn_cons (R : Rel2) (S : Finset ℤ) (L : List (Finset ℤ)) : rn R (S :: L) = rn (nx R S) L := rfl
theorem rn_append (R : Rel2) (L L' : List (Finset ℤ)) : rn R (L ++ L') = rn (rn R L) L' := List.foldl_append
theorem ok_append (R : Rel2) (L L' : List (Finset ℤ)) : Ok R (L ++ L') ↔ Ok R L ∧ Ok (rn R L) L' := by
  induction L generalizing R with
  | nil => simp [Ok, rn]
  | cons S L ih => rw [List.cons_append, Ok, Ok, ih, rn_cons, and_assoc]
theorem st_rn {R : Rel2} (h : IsSt R) {L : List (Finset ℤ)} (ho : Ok R L) : IsSt (rn R L) := by
  induction L generalizing R with
  | nil => exact h
  | cons S L ih => exact ih (st_nx h.sy (ho.1.ne h)) ho.2

/-- the cells of a list of rows, the first row has the height `b` -/
def cel : ℤ → List (Finset ℤ) → Finset Cell
  | _, [] => ∅
  | b, S :: L => S.image (fun x => (x, b)) ∪ cel (b + 1) L

theorem mem_cel {L : List (Finset ℤ)} {b : ℤ} {c : Cell} : c ∈ cel b L ↔ ∃ i : ℕ, ∃ h : i < L.length, c.2 = b + i ∧ c.1 ∈ L[i] := by
  induction L generalizing b with
  | nil => simp [cel]
  | cons S L ih =>
    rw [cel, mem_union, mem_image, ih]
    constructor
    · rintro (⟨x, hx, rfl⟩ | ⟨i, hi, h1, h2⟩)
      · exact ⟨0, by simp, by simp, by simpa using hx⟩
      · exact ⟨i + 1, by simpa using hi, by rw [h1]; push_cast; ring, by simpa using h2⟩
    · rintro ⟨i, hi, h1, h2⟩
      cases i with
      | zero => left; exact ⟨c.1, by simpa using h2, by ext <;> simp [h1]⟩
      | succ i => right; exact ⟨i, by simpa using hi, by rw [h1]; push_cast; ring, by simpa using h2⟩

theorem cel_card (L : List (Finset ℤ)) (b : ℤ) : (cel b L).card = (L.map Finset.card).sum := by
  induction L generalizing b with
  | nil => rfl
  | cons S L ih =>
    rw [cel, card_union_of_disjoint, card_image_of_injective _ fun x y h => by simpa using h, ih, List.map_cons, List.sum_cons]
    rw [Finset.disjoint_left]; intro c h1 h2
    obtain ⟨x, -, rfl⟩ := mem_image.1 h1; obtain ⟨i, -, h3, -⟩ := mem_cel.1 h2; simp only at h3; omega

/-! ### the meaning of the states -/

/-- connected inside `P` -/
def Cn (P : Finset Cell) (c d : Cell) : Prop := Relation.ReflTransGen (fun p q => p ∈ P ∧ q ∈ P ∧ Adj4 p q) c d
theorem Cn.symm {P : Finset Cell} {c d : Cell} (h : Cn P c d) : Cn P d c := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact (Relation.ReflTransGen.single ⟨h.2.1, h.1, GS.adj_symm h.2.2⟩).trans ih
theorem Cn.mono {P Q : Finset Cell} (hPQ : P ⊆ Q) {c d : Cell} (h : Cn P c d) : Cn Q c d := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail ⟨hPQ h.1, hPQ h.2.1, h.2.2⟩
theorem Cn.mem {P : Finset Cell} {c d : Cell} (h : Cn P c d) (hc : c ∈ P) : d ∈ P := by
  induction h with
  | refl => exact hc
  | tail _ h _ => exact h.2.1

/-- one more row on top of `P`, whose cells have the heights at most `t`; `R` is the state of the row `t` -/
theorem step_sem {P : Finset Cell} {t : ℤ} (hP : ∀ c ∈ P, c.2 ≤ t) {R : Rel2} (hR : ∀ x y, (x, y) ∈ R ↔ (x, t) ∈ P ∧ (y, t) ∈ P ∧ Cn P (x, t) (y, t)) (S : Finset ℤ) (x y : ℤ) :
    (x, y) ∈ nx R S ↔ (x, t + 1) ∈ P ∪ S.image (fun x => (x, t + 1)) ∧ (y, t + 1) ∈ P ∪ S.image (fun x => (x, t + 1)) ∧ Cn (P ∪ S.image fun x => (x, t + 1)) (x, t + 1) (y, t + 1) := by
  set Q := P ∪ S.image fun x => (x, t + 1) with hQ
  have mS : ∀ v : ℤ, (v, t + 1) ∈ Q ↔ v ∈ S := fun v => by
    rw [hQ, mem_union, mem_image]; constructor
    · rintro (h | ⟨u, hu, h⟩)
      · have := hP _ h; simp only at this; omega
      · simp only [Prod.mk.injEq, and_true] at h; exact h ▸ hu
    · exact fun h => Or.inr ⟨v, h, rfl⟩
  have mP : ∀ c : Cell, c ∈ Q → c.2 ≠ t + 1 → c ∈ P := fun c hc h => by
    rcases mem_union.1 hc with h1 | h1
    · exact h1
    · obtain ⟨u, -, rfl⟩ := mem_image.1 h1; exact absurd rfl h
  rw [mem_nx, mS, mS]
  refine and_congr_right fun hx => and_congr_right fun hy => ⟨fun h => ?_, fun h => ?_⟩
  · -- links are connections
    induction h with
    | refl => exact .refl
    | tail _ h1 ih =>
      rename_i u v _
      refine (ih h1.1).trans ?_
      obtain ⟨h2, h3, h4⟩ := h1
      rcases h4 with h4 | h4 | h4
      · exact .single ⟨(mS _).2 h2, (mS _).2 h3, by rw [GS.adj_iff]; right; simp; omega⟩
      · exact .single ⟨(mS _).2 h2, (mS _).2 h3, by rw [GS.adj_iff]; right; simp; omega⟩
      · obtain ⟨p1, p2, p3⟩ := (hR _ _).1 h4
        have q1 : Cn Q (u, t + 1) (u, t) := .single ⟨(mS _).2 h2, mem_union_left _ p1, by rw [GS.adj_iff]; left; simp⟩
        have q2 : Cn Q (v, t) (v, t + 1) := .single ⟨mem_union_left _ p2, (mS _).2 h3, by rw [GS.adj_iff]; left; simp⟩
        exact (q1.trans (p3.mono subset_union_left)).trans q2
  · -- the invariant along a path
    have key : ∀ c, Cn Q (x, t + 1) c → (c.2 = t + 1 → LkT R S x c.1) ∧ (c.2 ≠ t + 1 → ∃ u ∈ S, LkT R S x u ∧ (u, t) ∈ P ∧ Cn P (u, t) c) := fun c hc => by
      induction hc with
      | refl => exact ⟨fun _ => .refl, fun h => absurd rfl h⟩
      | tail _ h1 ih =>
        rename_i c d _
        obtain ⟨hc, hd, had⟩ := h1
        have had' := GS.adj_iff.1 had
        by_cases h2 : c.2 = t + 1 <;> by_cases h3 : d.2 = t + 1
        · refine ⟨fun _ => (ih.1 h2).tail ⟨(mS _).1 (by rw [← h2]; exact hc), (mS _).1 (by rw [← h3]; exact hd), by omega⟩, fun h => absurd h3 h⟩
        · refine ⟨fun h => absurd h h3, fun _ => ⟨c.1, (mS _).1 (by rw [← h2]; exact hc), ih.1 h2, ?_⟩⟩
          have hdP := mP d hd h3
          have hdt := hP d hdP
          have e : d = (c.1, t) := by ext <;> simp only <;> omega
          rw [← e]; exact ⟨hdP, .refl⟩
        · refine ⟨fun _ => ?_, fun h => absurd h3 h⟩
          obtain ⟨u, hu, h4, h5, h6⟩ := ih.2 h2
          have hcP := mP c hc h2
          have hct := hP c hcP
          have e : c = (d.1, t) := by ext <;> simp only <;> omega
          rw [e] at h6 hcP
          exact h4.tail ⟨hu, (mS _).1 (by rw [← h3]; exact hd), Or.inr (Or.inr ((hR _ _).2 ⟨h5, hcP, h6⟩))⟩
        · refine ⟨fun h => absurd h h3, fun _ => ?_⟩
          obtain ⟨u, hu, h4, h5, h6⟩ := ih.2 h2
          exact ⟨u, hu, h4, h5, h6.tail ⟨mP c hc h2, mP d hd h3, had⟩⟩
    exact (key _ h).1 rfl

theorem cel_snoc (L : List (Finset ℤ)) (S : Finset ℤ) (b : ℤ) : cel b (L ++ [S]) = cel b L ∪ S.image fun x => (x, b + L.length) := by
  induction L generalizing b with
  | nil => simp [cel]
  | cons S' L ih =>
    rw [List.cons_append, cel, cel, ih, union_assoc]; congr 3
    funext x; simp; ring

/-- the state of a list of rows describes the connections of its top row -/
theorem rn_sem (S₀ : Finset ℤ) (L : List (Finset ℤ)) (b : ℤ) : (∀ c ∈ cel b (S₀ :: L), c.2 ≤ b + L.length) ∧
    ∀ x y, (x, y) ∈ rn (ini S₀) L ↔ (x, b + L.length) ∈ cel b (S₀ :: L) ∧ (y, b + L.length) ∈ cel b (S₀ :: L) ∧ Cn (cel b (S₀ :: L)) (x, b + L.length) (y, b + L.length) := by
  induction L using List.reverseRecOn with
  | nil =>
    refine ⟨fun c hc => ?_, fun x y => ?_⟩
    · obtain ⟨i, hi, h1, -⟩ := mem_cel.1 hc; simp at hi; simp; omega
    · have := step_sem (P := ∅) (t := b - 1) (R := ∅) (by simp) (by simp) S₀ x y
      rw [show b - 1 + 1 = b by ring] at this
      simpa [rn, ini, cel] using this
  | append_singleton L S ih =>
    obtain ⟨h1, h2⟩ := ih
    have e : cel b (S₀ :: (L ++ [S])) = cel b (S₀ :: L) ∪ S.image fun x => (x, b + L.length + 1) := by
      rw [← List.cons_append, cel_snoc]; congr 3; funext x; simp; ring
    refine ⟨fun c hc => ?_, fun x y => ?_⟩
    · rw [e, mem_union, mem_image] at hc
      rcases hc with hc | ⟨u, -, rfl⟩
      · have := h1 c hc; simp; omega
      · simp
    · have := step_sem h1 h2 S x y
      rw [rn_append, e, show b + ((L ++ [S]).length : ℤ) = b + L.length + 1 by simp; ring]; exact this

/-- in an admissible list every cell is connected with the top row -/
theorem to_top (S₀ : Finset ℤ) (L : List (Finset ℤ)) (b : ℤ) (ho : Ok (ini S₀) L) : ∀ c ∈ cel b (S₀ :: L), ∃ x, (x, b + L.length) ∈ cel b (S₀ :: L) ∧ Cn (cel b (S₀ :: L)) c (x, b + L.length) := by
  induction L using List.reverseRecOn with
  | nil =>
    intro c hc
    obtain ⟨i, hi, h1, -⟩ := mem_cel.1 hc
    simp at hi; subst hi
    have : c = (c.1, b + (([] : List (Finset ℤ)).length : ℤ)) := by ext <;> simp; simpa using h1
    exact ⟨c.1, by rw [← this]; exact hc, by rw [← this]; exact .refl⟩
  | append_singleton L S ih =>
    obtain ⟨ho1, ho2⟩ := (ok_append _ _ _).1 ho
    have ht : Tc (rn (ini S₀) L) S := ho2.1
    obtain ⟨h1, h2⟩ := rn_sem S₀ L b
    have e : cel b (S₀ :: (L ++ [S])) = cel b (S₀ :: L) ∪ S.image fun x => (x, b + L.length + 1) := by
      rw [← List.cons_append, cel_snoc]; congr 3; funext x; simp; ring
    have e2 : b + ((L ++ [S]).length : ℤ) = b + L.length + 1 := by simp; ring
    rw [e, e2]
    intro c hc
    rcases mem_union.1 hc with hc | hc
    · obtain ⟨x, hx, hcx⟩ := ih ho1 c hc
      have hxR : x ∈ spp (rn (ini S₀) L) := mem_image.2 ⟨(x, x), (h2 x x).2 ⟨hx, hx, .refl⟩, rfl⟩
      obtain ⟨y, hy, hxy⟩ := ht x hxR
      obtain ⟨-, p2, p3⟩ := (h2 x y).1 hxy
      have hyT : (y, b + (L.length : ℤ) + 1) ∈ cel b (S₀ :: L) ∪ S.image fun x => (x, b + L.length + 1) := mem_union_right _ (mem_image.2 ⟨y, hy, rfl⟩)
      exact ⟨y, hyT, (Cn.mono subset_union_left (hcx.trans p3)).tail ⟨mem_union_left _ p2, hyT, by rw [GS.adj_iff]; left; simp⟩⟩
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 hc; exact ⟨x, mem_union_right _ hc, .refl⟩

theorem pre_get {α : Type*} {A C : List α} (B : List α) (e : C = A ++ B) (i : ℕ) (h : i < A.length) (h' : i < C.length) : C[i] = A[i] := by
  subst e; exact List.getElem_append_left h

/-- **the semantic lemma**: a list of rows is an animal if and only if all rows touch all blocks and the last state has one block -/
theorem sem {S₀ : Finset ℤ} (h0 : S₀.Nonempty) {L : List (Finset ℤ)} (hL : ∀ S ∈ L, S.Nonempty) (b : ℤ) : Connected Adj4 (cel b (S₀ :: L)) ↔ Ok (ini S₀) L ∧ One (rn (ini S₀) L) := by
  obtain ⟨x₀, hx₀⟩ := h0
  have hne : (x₀, b) ∈ cel b (S₀ :: L) := mem_union_left _ (mem_image.2 ⟨x₀, hx₀, rfl⟩)
  constructor
  · intro hc
    constructor
    · -- admissible: by induction over the prefixes
      have key : ∀ L₁ L₂ : List (Finset ℤ), L = L₁ ++ L₂ → Ok (ini S₀) L₁ := fun L₁ => by
        induction L₁ using List.reverseRecOn with
        | nil => exact fun _ _ => trivial
        | append_singleton L₁ S ih =>
          intro L₂ e
          have ho := ih (S :: L₂) (by rw [e]; simp)
          subst e
          refine (ok_append _ _ _).2 ⟨ho, ?_, trivial⟩
          intro x hx
          by_contra hcon; push Not at hcon
          obtain ⟨h1, h2⟩ := rn_sem S₀ L₁ b
          set P₁ := cel b (S₀ :: L₁) with hP₁
          have hxx : (x, b + (L₁.length : ℤ)) ∈ P₁ := by
            obtain ⟨⟨u, v⟩, hp, rfl⟩ := mem_image.1 hx; exact ((h2 u v).1 hp).1
          -- the cells of the whole set
          have hsplit : ∀ c, c ∈ cel b (S₀ :: (L₁ ++ [S] ++ L₂)) → c.2 ≤ b + L₁.length → c ∈ P₁ := fun c hc hle => by
            obtain ⟨i, hi, g1, g2⟩ := mem_cel.1 hc
            have hi' : i < (S₀ :: L₁).length := by simp; omega
            refine mem_cel.2 ⟨i, hi', g1, ?_⟩
            have : (S₀ :: (L₁ ++ [S] ++ L₂))[i] = (S₀ :: L₁)[i] := pre_get (S :: L₂) (by simp) i hi' _
            rw [← this]; exact g2
          have hup : ∀ v, (v, b + (L₁.length : ℤ) + 1) ∈ cel b (S₀ :: (L₁ ++ [S] ++ L₂)) ↔ v ∈ S := fun v => by
            have hlen : L₁.length + 1 < (S₀ :: (L₁ ++ [S] ++ L₂)).length := by simp
            have hS : (S₀ :: (L₁ ++ [S] ++ L₂))[L₁.length + 1] = S := by simp
            constructor
            · intro hc
              obtain ⟨i, hi, g1, g2⟩ := mem_cel.1 hc
              have : i = L₁.length + 1 := by simp only at g1; omega
              subst this; rwa [hS] at g2
            · exact fun hv => mem_cel.2 ⟨L₁.length + 1, hlen, by push_cast; ring, by rw [hS]; exact hv⟩
          -- the component of `x` is closed
          have hcl : ∀ c, Cn (cel b (S₀ :: (L₁ ++ [S] ++ L₂))) (x, b + (L₁.length : ℤ)) c → c ∈ P₁ ∧ Cn P₁ (x, b + (L₁.length : ℤ)) c := fun c hcn => by
            induction hcn with
            | refl => exact ⟨hxx, .refl⟩
            | tail _ hs ih2 =>
              rename_i c d _
              obtain ⟨hcP, hcc⟩ := ih2
              have hct := h1 c hcP
              have had := GS.adj_iff.1 hs.2.2
              by_cases hd : d.2 ≤ b + L₁.length
              · have hdP := hsplit d hs.2.1 hd
                exact ⟨hdP, hcc.tail ⟨hcP, hdP, hs.2.2⟩⟩
              · exfalso
                have e1 : c = (d.1, b + (L₁.length : ℤ)) := by ext <;> simp only <;> omega
                have e2 : d = (d.1, b + (L₁.length : ℤ) + 1) := by ext <;> simp only; omega
                have hdS : d.1 ∈ S := (hup _).1 (by rw [← e2]; exact hs.2.1)
                rw [e1] at hcP hcc
                exact hcon d.1 hdS ((h2 _ _).2 ⟨hxx, hcP, hcc⟩)
          obtain ⟨v, hv⟩ := hL S (by simp)
          have hvP := (hup v).2 hv
          have hxT : (x, b + (L₁.length : ℤ)) ∈ cel b (S₀ :: (L₁ ++ [S] ++ L₂)) := by
            obtain ⟨i, hi, g1, g2⟩ := mem_cel.1 hxx
            refine mem_cel.2 ⟨i, by simp at hi ⊢; omega, g1, ?_⟩
            have : (S₀ :: (L₁ ++ [S] ++ L₂))[i]'(by simp at hi ⊢; omega) = (S₀ :: L₁)[i] := pre_get (S :: L₂) (by simp) i hi _
            rw [this]; exact g2
          have := h1 _ (hcl _ (hc.2 _ hxT _ hvP)).1
          simp only at this; omega
      exact key L [] (by simp)
    · obtain ⟨-, h2⟩ := rn_sem S₀ L b
      intro x hx y hy
      obtain ⟨⟨u, v⟩, hp, rfl⟩ := mem_image.1 hx; obtain ⟨⟨u', v'⟩, hp', rfl⟩ := mem_image.1 hy
      have a := ((h2 _ _).1 hp).1; have a' := ((h2 _ _).1 hp').1
      exact (h2 _ _).2 ⟨a, a', hc.2 _ a _ a'⟩
  · rintro ⟨ho, h1⟩
    obtain ⟨-, h2⟩ := rn_sem S₀ L b
    refine ⟨⟨_, hne⟩, fun p hp q hq => ?_⟩
    obtain ⟨x, hx, hpx⟩ := to_top S₀ L b ho p hp; obtain ⟨y, hy, hqy⟩ := to_top S₀ L b ho q hq
    have hxy := h1 x (mem_image.2 ⟨(x, x), (h2 _ _).2 ⟨hx, hx, .refl⟩, rfl⟩) y (mem_image.2 ⟨(y, y), (h2 _ _).2 ⟨hy, hy, .refl⟩, rfl⟩)
    exact (hpx.trans ((h2 _ _).1 hxy).2.2).trans hqy.symm

end Fences.LS

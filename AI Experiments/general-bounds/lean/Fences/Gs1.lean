import Fences.Gs0
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Data.Int.Interval

/-! Connected sets, normal form, gluing. -/

namespace Fences.GS
open Finset

theorem adj_iff {p q : Cell} : Adj4 p q ↔ (p.1 = q.1 ∧ (p.2 = q.2 + 1 ∨ q.2 = p.2 + 1)) ∨ (p.2 = q.2 ∧ (p.1 = q.1 + 1 ∨ q.1 = p.1 + 1)) := by
  unfold Adj4
  rcases abs_cases (p.1 - q.1) with ⟨h, _⟩ | ⟨h, _⟩ <;> rcases abs_cases (p.2 - q.2) with ⟨h', _⟩ | ⟨h', _⟩ <;> rw [h, h'] <;> omega

theorem adj_symm {p q : Cell} (h : Adj4 p q) : Adj4 q p := by rw [adj_iff] at *; omega

theorem con_ind {P : Finset Cell} (h : Connected Adj4 P) {φ : Cell → Prop} {c : Cell} (hc : c ∈ P) (h0 : φ c)
    (hs : ∀ p ∈ P, ∀ q ∈ P, Adj4 p q → φ p → φ q) : ∀ p ∈ P, φ p := by
  intro p hp
  have := h.2 c hc p hp
  induction this with
  | refl => exact h0
  | tail _ h2 ih => exact hs _ h2.1 _ h2.2.1 h2.2.2 (ih h2.1)

theorem con_of {P : Finset Cell} {c : Cell} (hc : c ∈ P)
    (h : ∀ φ : Cell → Prop, φ c → (∀ p ∈ P, ∀ q ∈ P, Adj4 p q → φ p → φ q) → ∀ p ∈ P, φ p) : Connected Adj4 P := by
  refine ⟨⟨c, hc⟩, fun p hp q hq => ?_⟩
  have h1 : ∀ p ∈ P, Relation.ReflTransGen (fun a b => a ∈ P ∧ b ∈ P ∧ Adj4 a b) c p :=
    h _ .refl fun p hp q hq ha h => h.tail ⟨hp, hq, ha⟩
  have h2 : ∀ p ∈ P, Relation.ReflTransGen (fun a b => a ∈ P ∧ b ∈ P ∧ Adj4 a b) p c :=
    h _ .refl fun p hp q hq ha h => h.head ⟨hq, hp, adj_symm ha⟩
  exact (h2 p hp).trans (h1 q hq)

theorem con_union {P Q : Finset Cell} (hP : Connected Adj4 P) (hQ : Connected Adj4 Q) {p q : Cell} (hp : p ∈ P) (hq : q ∈ Q)
    (h : Adj4 p q) : Connected Adj4 (P ∪ Q) := by
  refine con_of (mem_union_left _ hp) fun φ h0 hs => ?_
  have h1 := con_ind hP hp h0 fun a ha b hb => hs a (mem_union_left _ ha) b (mem_union_left _ hb)
  have h2 := con_ind hQ hq (hs p (mem_union_left _ hp) q (mem_union_right _ hq) h h0) fun a ha b hb =>
    hs a (mem_union_right _ ha) b (mem_union_right _ hb)
  intro x hx
  rcases mem_union.1 hx with h | h
  · exact h1 x h
  · exact h2 x h

theorem con_image {P : Finset Cell} (hP : Connected Adj4 P) (f : Cell → Cell)
    (hf : ∀ p ∈ P, ∀ q ∈ P, Adj4 p q → f p = f q ∨ Adj4 (f p) (f q)) : Connected Adj4 (P.image f) := by
  obtain ⟨c, hc⟩ := hP.1
  refine con_of (mem_image_of_mem f hc) fun φ h0 hs => ?_
  have h1 := con_ind (φ := fun x => φ (f x)) hP hc h0 fun a ha b hb hab h => by
    rcases hf a ha b hb hab with h' | h'
    · exact h' ▸ h
    · exact hs _ (mem_image_of_mem f ha) _ (mem_image_of_mem f hb) h' h
  intro x hx
  obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
  exact h1 y hy

theorem con_single (c : Cell) : Connected Adj4 {c} :=
  con_of (mem_singleton_self c) fun φ h0 _ p hp => by rw [mem_singleton.1 hp]; exact h0

/-- translation -/
def tr (v : Cell) (P : Finset Cell) : Finset Cell := P.image (· + v)

theorem mem_tr {v : Cell} {P : Finset Cell} {p : Cell} : p ∈ tr v P ↔ p - v ∈ P := by
  constructor
  · intro h; obtain ⟨q, hq, rfl⟩ := mem_image.1 h; simpa using hq
  · intro h; exact mem_image.2 ⟨_, h, by simp⟩

theorem tr_con {P : Finset Cell} (h : Connected Adj4 P) (v : Cell) : Connected Adj4 (tr v P) :=
  con_image h _ fun p _ q _ hpq => Or.inr (by rw [adj_iff] at *; simp only [Prod.fst_add, Prod.snd_add]; omega)

theorem tr_card (v : Cell) (P : Finset Cell) : (tr v P).card = P.card := card_image_of_injective _ (add_left_injective v)
theorem tr_tr (u v : Cell) (P : Finset Cell) : tr u (tr v P) = tr (v + u) P := by
  ext p; rw [mem_tr, mem_tr, mem_tr, sub_sub, add_comm u v]
theorem tr_zero (P : Finset Cell) : tr 0 P = P := by ext p; rw [mem_tr, sub_zero]
theorem tr_inj {v : Cell} {P Q : Finset Cell} (h : tr v P = tr v Q) : P = Q := by
  have := congrArg (tr (-v)) h
  simpa [tr_tr, tr_zero] using this
theorem tr_union (v : Cell) (P Q : Finset Cell) : tr v (P ∪ Q) = tr v P ∪ tr v Q := image_union _ _
theorem tr_width (v : Cell) (P : Finset Cell) : width (tr v P) = width P := by
  unfold width tr
  rw [image_image, ← card_image_of_injective (P.image Prod.fst) (add_left_injective v.1), image_image]; rfl

theorem width_le (P : Finset Cell) : width P ≤ P.card := card_image_le

/-- columns are consecutive -/
theorem con_cols {P : Finset Cell} (h : Connected Adj4 P) {p q : Cell} (hp : p ∈ P) (hq : q ∈ P) {x : ℤ} (h1 : p.1 ≤ x) (h2 : x ≤ q.1) :
    ∃ c ∈ P, c.1 = x := by
  by_contra hc
  push Not at hc
  have := con_ind (φ := fun c => c.1 < x) h hp (lt_of_le_of_ne h1 (hc p hp)) (fun a ha b hb hab h => by
    have := hc b hb; rw [adj_iff] at hab; show b.1 < x; have h' : a.1 < x := h; omega) q hq
  have h' : q.1 < x := this
  omega

/-! ### normal form -/

theorem lx_refl (p : Cell) : Lx p p := Or.inr ⟨rfl, le_rfl⟩
theorem lx_antisymm {p q : Cell} (h : Lx p q) (h' : Lx q p) : p = q := by unfold Lx at *; ext <;> omega

theorem exists_top {P : Finset Cell} (h : P.Nonempty) : ∃ t ∈ P, ∀ p ∈ P, Lx p t := by
  obtain ⟨t, ht, h1⟩ := P.exists_max_image (fun p => toLex p) h
  exact ⟨t, ht, fun p hp => by simpa [Prod.Lex.toLex_le_toLex, Lx] using h1 p hp⟩
theorem exists_bot {P : Finset Cell} (h : P.Nonempty) : ∃ t ∈ P, ∀ p ∈ P, Lx t p := by
  obtain ⟨t, ht, h1⟩ := P.exists_min_image (fun p => toLex p) h
  exact ⟨t, ht, fun p hp => by simpa [Prod.Lex.toLex_le_toLex, Lx] using h1 p hp⟩

open Classical in
/-- the top cell of the last column -/
noncomputable def tp (P : Finset Cell) : Cell := if h : P.Nonempty then (exists_top h).choose else 0
open Classical in
/-- the bottom cell of the first column -/
noncomputable def bt (P : Finset Cell) : Cell := if h : P.Nonempty then (exists_bot h).choose else 0

theorem tp_spec {P : Finset Cell} (h : P.Nonempty) : tp P ∈ P ∧ ∀ p ∈ P, Lx p (tp P) := by
  unfold tp; rw [dite_eq_left h]; exact (exists_top h).choose_spec
theorem bt_spec {P : Finset Cell} (h : P.Nonempty) : bt P ∈ P ∧ ∀ p ∈ P, Lx (bt P) p := by
  unfold bt; rw [dite_eq_left h]; exact (exists_bot h).choose_spec
theorem tp_eq {P : Finset Cell} {t : Cell} (h : t ∈ P) (h' : ∀ p ∈ P, Lx p t) : tp P = t :=
  lx_antisymm (h' _ (tp_spec ⟨t, h⟩).1) ((tp_spec ⟨t, h⟩).2 _ h)
theorem bt_eq {P : Finset Cell} {t : Cell} (h : t ∈ P) (h' : ∀ p ∈ P, Lx t p) : bt P = t :=
  lx_antisymm ((bt_spec ⟨t, h⟩).2 _ h) (h' _ (bt_spec ⟨t, h⟩).1)

theorem IsAn.ne {P : Finset Cell} (h : IsAn P) : P.Nonempty := h.1.1
theorem an_bt {P : Finset Cell} (h : IsAn P) : bt P = 0 := bt_eq h.2.1 h.2.2

theorem lx_tr {p q v : Cell} : Lx (p + v) (q + v) ↔ Lx p q := by unfold Lx; simp

/-- the normal form of a connected set -/
noncomputable def nf (P : Finset Cell) : Finset Cell := tr (-bt P) P
theorem nf_an {P : Finset Cell} (h : Connected Adj4 P) : IsAn (nf P) := by
  refine ⟨tr_con h _, mem_tr.2 ?_, fun p hp => ?_⟩
  · rw [show ((0, 0) : Cell) - -bt P = bt P by ext <;> simp]; exact (bt_spec h.1).1
  · have h1 := (bt_spec h.1).2 _ (mem_tr.1 hp)
    rw [← lx_tr (v := -bt P)] at h1; rw [show ((0, 0) : Cell) = bt P + -bt P by simp [Prod.ext_iff]]; simpa using h1
theorem tr_nf (P : Finset Cell) : tr (bt P) (nf P) = P := by unfold nf; rw [tr_tr]; simp [tr_zero]
theorem nf_card (P : Finset Cell) : (nf P).card = P.card := tr_card _ _
theorem nf_width (P : Finset Cell) : width (nf P) = width P := tr_width _ _
theorem tr_bt {P : Finset Cell} (h : P.Nonempty) (v : Cell) : bt (tr v P) = bt P + v :=
  bt_eq (mem_tr.2 (by simpa using (bt_spec h).1)) fun p hp => by
    have := (bt_spec h).2 _ (mem_tr.1 hp); rw [← lx_tr (v := v)] at this; simpa using this
theorem nf_tr {P : Finset Cell} (h : P.Nonempty) (v : Cell) : nf (tr v P) = nf P := by
  unfold nf; rw [tr_bt h, tr_tr]; congr 1; ext <;> simp
theorem nf_of_an {P : Finset Cell} (h : IsAn P) : nf P = P := by unfold nf; rw [an_bt h, neg_zero, tr_zero]

/-! ### columns of an animal -/

theorem an_cols {P : Finset Cell} (h : IsAn P) : P.image Prod.fst = Finset.Ico 0 ((tp P).1 + 1) := by
  have ht := tp_spec h.ne
  ext x
  simp only [mem_image, mem_Ico]
  constructor
  · rintro ⟨p, hp, rfl⟩
    have h1 := ht.2 p hp; have h2 := h.2.2 p hp
    unfold Lx at *; simp only at *; omega
  · rintro ⟨h1, h2⟩
    exact con_cols h.1 h.2.1 ht.1 h1 (by omega)

theorem an_width {P : Finset Cell} (h : IsAn P) : (width P : ℤ) = (tp P).1 + 1 := by
  have h1 := h.2.2 _ (tp_spec h.ne).1
  unfold width; rw [an_cols h, Int.card_Ico]; unfold Lx at h1; simp only at h1; omega

theorem an_col_lt {P : Finset Cell} (h : IsAn P) {p : Cell} (hp : p ∈ P) : 0 ≤ p.1 ∧ p.1 < width P := by
  have := mem_image_of_mem Prod.fst hp
  rw [an_cols h, mem_Ico] at this; rw [an_width h]; exact this

theorem an_col_ex {P : Finset Cell} (h : IsAn P) {x : ℤ} (h0 : 0 ≤ x) (h1 : x < width P) : ∃ p ∈ P, p.1 = x := by
  have : x ∈ P.image Prod.fst := by rw [an_cols h, mem_Ico, ← an_width h]; exact ⟨h0, h1⟩
  simpa using this

theorem width_pos {P : Finset Cell} (h : P.Nonempty) : 1 ≤ width P := card_pos.2 (h.image _)

/-! ### gluing -/

/-- the step from `P` to the next part -/
noncomputable def st (P : Finset Cell) : Cell := tp P + (1, 0)
noncomputable def glue (P Q : Finset Cell) : Finset Cell := P ∪ tr (st P) Q

theorem isGlue_iff {P Q R : Finset Cell} (h : P.Nonempty) : IsGlue P Q R ↔ R = glue P Q := by
  constructor
  · rintro ⟨t, ht, h1, rfl⟩; unfold glue st tr; rw [tp_eq ht h1]
  · rintro rfl; exact ⟨tp P, (tp_spec h).1, (tp_spec h).2, rfl⟩

section
variable {P Q : Finset Cell} (hP : IsAn P) (hQ : IsAn Q)
include hP
theorem st_fst : (st P).1 = width P := by rw [an_width hP]; rfl
include hQ
theorem mem_glue {p : Cell} : p ∈ glue P Q ↔ (p.1 < width P ∧ p ∈ P) ∨ (width P ≤ p.1 ∧ p - st P ∈ Q) := by
  unfold glue
  rw [mem_union, mem_tr]
  constructor
  · rintro (h | h)
    · exact Or.inl ⟨(an_col_lt hP h).2, h⟩
    · have := (an_col_lt hQ h).1; rw [Prod.fst_sub, st_fst hP] at this; exact Or.inr ⟨by omega, h⟩
  · rintro (h | h)
    · exact Or.inl h.2
    · exact Or.inr h.2

theorem glue_disj : Disjoint P (tr (st P) Q) := by
  rw [disjoint_left]; intro p h h'
  have h1 := (an_col_lt hP h).2; have := (an_col_lt hQ (mem_tr.1 h')).1
  rw [Prod.fst_sub, st_fst hP] at this; omega

theorem glue_card : (glue P Q).card = P.card + Q.card := by
  unfold glue; rw [card_union_of_disjoint (glue_disj hP hQ), tr_card]

theorem glue_tp : tp (glue P Q) = tp Q + st P := by
  have hq := tp_spec hQ.ne
  refine tp_eq ((mem_union_right _ (mem_tr.2 (by simpa using hq.1)))) fun p hp => ?_
  have h2 := (an_col_lt hQ hq.1).1; have h3 := st_fst hP
  rcases (mem_glue hP hQ).1 hp with h | h
  · left; rw [Prod.fst_add]; omega
  · have := hq.2 _ h.2; rw [← lx_tr (v := st P)] at this; simpa using this

theorem glue_an : IsAn (glue P Q) := by
  refine ⟨con_union hP.1 (tr_con hQ.1 _) (tp_spec hP.ne).1 (q := st P) (mem_tr.2 (by rw [sub_self]; exact hQ.2.1)) ?_,
    mem_union_left _ hP.2.1, fun p hp => ?_⟩
  · rw [adj_iff]; right; simp [st]
  · rcases (mem_glue hP hQ).1 hp with h | h
    · exact hP.2.2 p h.2
    · left; have := width_pos hP.ne; show 0 < p.1; omega

theorem glue_width : width (glue P Q) = width P + width Q := by
  have h1 := an_width (glue_an hP hQ); have h2 := an_width hP; have h3 := an_width hQ
  rw [glue_tp hP hQ, Prod.fst_add, st_fst hP] at h1; omega

theorem glue_st : st (glue P Q) = st Q + st P := by
  unfold st; rw [glue_tp hP hQ]; unfold st; abel
end

theorem glue_assoc {P Q R : Finset Cell} (hP : IsAn P) (hQ : IsAn Q) : glue (glue P Q) R = glue P (glue Q R) := by
  conv_lhs => rw [glue, glue_st hP hQ, glue]
  conv_rhs => rw [glue, glue, tr_union, tr_tr]
  rw [union_assoc]

theorem glue_left {P Q : Finset Cell} (hP : IsAn P) (hQ : IsAn Q) : P = {p ∈ glue P Q | p.1 < (width P : ℤ)} := by
  ext p; rw [mem_filter, mem_glue hP hQ]
  constructor
  · intro h; have := (an_col_lt hP h).2; exact ⟨Or.inl ⟨this, h⟩, this⟩
  · rintro ⟨h | h, h'⟩
    · exact h.2
    · omega

theorem glue_cancel_left {P Q Q' : Finset Cell} (hP : IsAn P) (hQ : IsAn Q) (hQ' : IsAn Q') (h : glue P Q = glue P Q') : Q = Q' := by
  apply tr_inj (v := st P)
  ext p
  have h1 := mem_glue hP hQ (p := p); have h2 := mem_glue hP hQ' (p := p); rw [h] at h1
  rw [mem_tr, mem_tr]
  constructor <;> intro hq
  · have := (an_col_lt hQ hq).1; rw [Prod.fst_sub, st_fst hP] at this
    rcases h2.1 (h1.2 (Or.inr ⟨by omega, hq⟩)) with h | h
    · omega
    · exact h.2
  · have := (an_col_lt hQ' hq).1; rw [Prod.fst_sub, st_fst hP] at this
    rcases h1.1 (h2.2 (Or.inr ⟨by omega, hq⟩)) with h | h
    · omega
    · exact h.2

theorem glue_cancel {P Q P' Q' : Finset Cell} (hP : IsAn P) (hQ : IsAn Q) (hP' : IsAn P') (hQ' : IsAn Q') (h : glue P Q = glue P' Q')
    (hw : width P = width P') : P = P' ∧ Q = Q' := by
  have h1 : P = P' := by rw [glue_left hP hQ, h, hw, ← glue_left hP' hQ']
  subst h1
  exact ⟨rfl, glue_cancel_left hP hQ hQ' h⟩

theorem glue_mono {P Q P' Q' : Finset Cell} (hP : IsAn P) (_hQ : IsAn Q) (hP' : IsAn P') (hQ' : IsAn Q') (h : glue P Q = glue P' Q')
    (hw : width P ≤ width P') : P ⊆ P' := by
  intro p hp
  have h1 := (an_col_lt hP hp).2
  have h2 : p ∈ glue P' Q' := h ▸ mem_union_left _ hp
  rcases (mem_glue hP' hQ').1 h2 with h3 | h3
  · exact h3.2
  · omega

theorem glue_cancel_card {P Q P' Q' : Finset Cell} (hP : IsAn P) (hQ : IsAn Q) (hP' : IsAn P') (hQ' : IsAn Q') (h : glue P Q = glue P' Q')
    (hw : P.card = P'.card) : P = P' ∧ Q = Q' := by
  have h1 : P = P' := by
    rcases le_total (width P) (width P') with h2 | h2
    · exact eq_of_subset_of_card_le (glue_mono hP hQ hP' hQ' h h2) hw.ge
    · exact (eq_of_subset_of_card_le (glue_mono hP' hQ' hP hQ h.symm h2) hw.le).symm
  exact glue_cancel hP hQ hP' hQ' h (by rw [h1])

/-- the part of a cut animal between two cuts -/
theorem glue_levi {P Q P' Q' : Finset Cell} (hP : IsAn P) (hQ : IsAn Q) (hP' : IsAn P') (hQ' : IsAn Q') (h : glue P Q = glue P' Q')
    (hw : width P < width P') : ∃ S, IsAn S ∧ P' = glue P S ∧ Q = glue S Q' := by
  have hsub := glue_mono hP hQ hP' hQ' h hw.le
  have hst := st_fst hP
  have key : ∀ p ∈ P', width P ≤ p.1 → p - st P ∈ Q := fun p hp h1 => by
    have : p ∈ glue P Q := h ▸ mem_union_left _ hp
    rcases (mem_glue hP hQ).1 this with h2 | h2
    · omega
    · exact h2.2
  have hlow : ∀ p ∈ P', p.1 < width P → p ∈ P := fun p hp h1 => by
    have : p ∈ glue P Q := h ▸ mem_union_left _ hp
    rcases (mem_glue hP hQ).1 this with h2 | h2
    · exact h2.2
    · omega
  have hv : st P ∈ P' := by
    have : st P ∈ glue P Q := (mem_glue hP hQ).2 (Or.inr ⟨hst.ge, by rw [sub_self]; exact hQ.2.1⟩)
    rw [h] at this
    rcases (mem_glue hP' hQ').1 this with h2 | h2
    · exact h2.2
    · omega
  let f : Cell → Cell := fun p => if p.1 < width P then st P else p
  have hS : Connected Adj4 (P'.image f) := by
    refine con_image hP'.1 f fun p hp q hq hpq => ?_
    have aux : ∀ p ∈ P', ∀ q ∈ P', Adj4 p q → p.1 < width P → ¬ q.1 < width P → q = st P := by
      intro p hp q hq hpq h1 h2
      have a1 := (tp_spec hP.ne).2 p (hlow p hp h1)
      have a2 := hQ.2.2 _ (key q hq (by omega))
      have a3 : (st P).2 = (tp P).2 := by simp [st]
      have a4 : (st P).1 = (tp P).1 + 1 := by simp [st]
      rw [adj_iff] at hpq; unfold Lx at a1 a2; simp only [Prod.fst_sub, Prod.snd_sub] at a2
      ext <;> omega
    by_cases h1 : p.1 < width P <;> by_cases h2 : q.1 < width P <;> simp only [f, h1, h2, ite_true, ite_false]
    · left; trivial
    · left; exact (aux p hp q hq hpq h1 h2).symm
    · left; exact aux q hq p hp (adj_symm hpq) h2 h1
    · right; exact hpq
  have hm : ∀ p, p ∈ P'.image f ↔ p ∈ P' ∧ width P ≤ p.1 := by
    intro p; rw [mem_image]
    constructor
    · rintro ⟨q, hq, rfl⟩
      by_cases h1 : q.1 < width P <;> simp only [f, h1, ite_true, ite_false]
      · exact ⟨hv, hst.ge⟩
      · exact ⟨hq, by omega⟩
    · rintro ⟨h1, h2⟩; exact ⟨p, h1, by simp only [f]; rw [ite_eq_right (by omega)]⟩
  have hSA : IsAn (tr (-st P) (P'.image f)) := by
    refine ⟨tr_con hS _, mem_tr.2 ?_, fun p hp => ?_⟩
    · rw [show ((0, 0) : Cell) - -st P = st P by ext <;> simp, hm]; exact ⟨hv, hst.ge⟩
    · obtain ⟨h1, h2⟩ := (hm _).1 (mem_tr.1 hp)
      have := hQ.2.2 _ (key _ h1 h2); simpa using this
  have h1 : P' = glue P (tr (-st P) (P'.image f)) := by
    unfold glue; rw [tr_tr, neg_add_cancel, tr_zero]
    ext p; rw [mem_union, hm]
    constructor
    · intro hp; by_cases h1 : p.1 < width P
      · exact Or.inl (hlow p hp h1)
      · exact Or.inr ⟨hp, by omega⟩
    · rintro (hp | hp)
      · exact hsub hp
      · exact hp.1
  refine ⟨_, hSA, h1, glue_cancel_left hP hQ (glue_an hSA hQ') ?_⟩
  rw [h, ← glue_assoc hP hSA, ← h1]

end Fences.GS

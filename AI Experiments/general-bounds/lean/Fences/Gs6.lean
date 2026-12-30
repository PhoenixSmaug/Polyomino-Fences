import Fences.Gs5

/-! Cuts, narrow lines, insertion of a pair of bars. -/

namespace Fences.GS
open Finset

/-! ### cuts -/

/-- line `i` (between the columns `i-1` and `i`) is a renewal line -/
def Loc (P : Finset Cell) (i : ℤ) : Prop := ∃ y, (i - 1, y) ∈ P ∧ (i, y) ∈ P ∧ ∀ p ∈ P, (p.1 = i - 1 → p.2 ≤ y) ∧ (p.1 = i → y ≤ p.2)

theorem loc_glue {Q R : Finset Cell} (hQ : IsAn Q) (hR : IsAn R) : Loc (glue Q R) (width Q) := by
  have h1 := st_fst hQ; have h2 := tp_spec hQ.ne
  have h3 : (st Q).2 = (tp Q).2 := by simp [st]
  have h4 : (st Q).1 = (tp Q).1 + 1 := by simp [st]
  refine ⟨(tp Q).2, ?_, ?_, fun p hp => ?_⟩
  · refine (mem_glue hQ hR).2 (Or.inl ⟨by simp, ?_⟩)
    rw [show ((width Q : ℤ) - 1, (tp Q).2) = tp Q by ext <;> simp; omega]; exact h2.1
  · refine (mem_glue hQ hR).2 (Or.inr ⟨le_rfl, ?_⟩)
    rw [show ((width Q : ℤ), (tp Q).2) - st Q = (0, 0) by ext <;> simp <;> omega]; exact hR.2.1
  · rcases (mem_glue hQ hR).1 hp with ⟨h, h'⟩ | ⟨h, h'⟩
    · have := h2.2 p h'; unfold Lx at this; constructor <;> intro <;> omega
    · have := hR.2.2 _ h'; unfold Lx at this; simp only [Prod.fst_sub, Prod.snd_sub] at this; constructor <;> intro <;> omega

theorem loc_ex {P : Finset Cell} (hP : IsAn P) {i : ℤ} (h : Loc P i) : ∃ Q R, IsAn Q ∧ IsAn R ∧ P = glue Q R := by
  obtain ⟨y, h1, h2, h3⟩ := h
  have i1 := (an_col_lt hP h1).1; simp only at i1
  have cross : ∀ p ∈ P, ∀ q ∈ P, Adj4 p q → p.1 < i → ¬ q.1 < i → p = (i - 1, y) ∧ q = (i, y) := by
    intro p hp q hq hpq a b
    have a1 := h3 p hp; have a2 := h3 q hq
    rw [adj_iff] at hpq
    constructor <;> ext <;> simp only <;> omega
  let f : Cell → Cell := fun p => if p.1 < i then p else (i - 1, y)
  let g : Cell → Cell := fun p => if p.1 < i then (i, y) else p
  have hf : Connected Adj4 (P.image f) := con_image hP.1 f fun p hp q hq hpq => by
    by_cases a : p.1 < i <;> by_cases b : q.1 < i <;> simp only [f, a, b, ite_true, ite_false]
    · exact Or.inr hpq
    · exact Or.inl (cross p hp q hq hpq a b).1
    · exact Or.inl (cross q hq p hp (adj_symm hpq) b a).1.symm
    · exact Or.inl trivial
  have hg : Connected Adj4 (P.image g) := con_image hP.1 g fun p hp q hq hpq => by
    by_cases a : p.1 < i <;> by_cases b : q.1 < i <;> simp only [g, a, b, ite_true, ite_false]
    · exact Or.inl trivial
    · exact Or.inl (cross p hp q hq hpq a b).2.symm
    · exact Or.inl (cross q hq p hp (adj_symm hpq) b a).2
    · exact Or.inr hpq
  have mf : ∀ p, p ∈ P.image f ↔ p ∈ P ∧ p.1 < i := fun p => by
    rw [mem_image]; constructor
    · rintro ⟨q, hq, rfl⟩
      by_cases a : q.1 < i <;> simp only [f, a, ite_true, ite_false]
      · exact ⟨hq, trivial⟩
      · exact ⟨h1, by omega⟩
    · rintro ⟨a, b⟩; exact ⟨p, a, by simp only [f, b, ite_true]⟩
  have mg : ∀ p, p ∈ P.image g ↔ p ∈ P ∧ i ≤ p.1 := fun p => by
    rw [mem_image]; constructor
    · rintro ⟨q, hq, rfl⟩
      by_cases a : q.1 < i <;> simp only [g, a, ite_true, ite_false]
      · exact ⟨h2, le_rfl⟩
      · exact ⟨hq, by omega⟩
    · rintro ⟨a, b⟩; exact ⟨p, a, by simp only [g]; rw [ite_eq_right (by omega)]⟩
  have hQ : IsAn (P.image f) := ⟨hf, (mf _).2 ⟨hP.2.1, by simp only; omega⟩, fun p hp => hP.2.2 p ((mf p).1 hp).1⟩
  have ht : tp (P.image f) = (i - 1, y) := tp_eq ((mf _).2 ⟨h1, by simp⟩) fun p hp => by
    have := (mf p).1 hp; have := (h3 p this.1).1; unfold Lx; simp only; omega
  have hs : st (P.image f) = (i, y) := by unfold st; rw [ht]; ext <;> simp
  refine ⟨P.image f, tr (-(i, y)) (P.image g), hQ, ⟨tr_con hg _, mem_tr.2 ?_, fun p hp => ?_⟩, ?_⟩
  · rw [show ((0, 0) : Cell) - -(i, y) = (i, y) by ext <;> simp]; exact (mg _).2 ⟨h2, le_rfl⟩
  · have := (mg _).1 (mem_tr.1 hp); have h4 := (h3 _ this.1).2; have := this.2
    simp only [sub_neg_eq_add, Prod.fst_add, Prod.snd_add] at this h4; unfold Lx; simp only; omega
  · unfold glue; rw [hs, tr_tr, neg_add_cancel, tr_zero]
    ext p; rw [mem_union, mf, mg]
    constructor
    · intro h; by_cases a : p.1 < i
      · exact Or.inl ⟨h, a⟩
      · exact Or.inr ⟨h, by omega⟩
    · rintro (h | h) <;> exact h.1

/-- the only possible cut is line 1 -/
def J1 (P : Finset Cell) : Prop := ∀ i, 2 ≤ i → ¬ Loc P i
/-- the only possible cuts are line 1 and the last line -/
def J2 (P : Finset Cell) : Prop := ∀ i : ℤ, 2 ≤ i → i + 2 ≤ width P → ¬ Loc P i

theorem irr_J1 {P : Finset Cell} (h : Irr P) : J1 P := fun i _ hl => by
  obtain ⟨Q, R, hQ, hR, he⟩ := loc_ex h.1 hl
  exact (irr_iff.1 h).2 Q R hQ hR he

theorem gl_three {k : ℕ} (f : Fin (k + 1) → Ir) (hk : 2 ≤ k) : ∃ i : ℤ, 2 ≤ i ∧ i + (k - 1 : ℕ) ≤ width (gl (List.ofFn fun i => (f i).1)) ∧
    Loc (gl (List.ofFn fun i => (f i).1)) i := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
  have ha : ∀ i, IsAn (f i).1 := fun i => (f i).2.1
  set l := List.ofFn fun i : Fin (k + 1) => (f i.succ.succ).1 with hl
  have h1 : (List.ofFn fun i => (f i).1) = (f 0).1 :: (f 1).1 :: l := by rw [List.ofFn_succ, List.ofFn_succ]; rfl
  have hne : l ≠ [] := by simp [hl]
  have hl' : ∀ X ∈ l, IsAn X := fun X hX => by obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hX; exact ha _
  obtain ⟨b1, b2, b3⟩ := gl_spec l hne hl'
  have hw : k + 1 ≤ (l.map width).sum := by
    have := List.length_nsmul_le_sum (l.map width) 1 fun x hx => by
      obtain ⟨X, hX, rfl⟩ := List.mem_map.1 hx; exact width_pos (hl' X hX).ne
    simpa [hl] using this
  have hw' : (k : ℤ) + 1 ≤ width (gl l) := by rw [b3]; exact_mod_cast hw
  have e : gl (List.ofFn fun i => (f i).1) = glue (glue (f 0).1 (f 1).1) (gl l) := by
    rw [h1, gl_cons _ (by simp), gl_cons _ hne, glue_assoc (ha 0) (ha 1)]
  have g := glue_an (ha 0) (ha 1)
  have w0 := width_pos (ha 0).ne; have w1 := width_pos (ha 1).ne
  refine ⟨width (glue (f 0).1 (f 1).1), ?_, ?_, ?_⟩
  · rw [glue_width (ha 0) (ha 1)]; omega
  · rw [e, glue_width g b1]; push_cast; omega
  · rw [e]; exact loc_glue g b1

open Classical in
theorem class_sum {z : ℝ} (hz : IsCrit z) (C : Finset Cell → Prop) (m : ℕ)
    (hC : ∀ (k : ℕ) (f : Fin (k + 1) → Ir), C (gl (List.ofFn fun i => (f i).1)) → k < m) :
    ∑' P : An, (if C P.1 then ENNReal.ofReal (z ^ P.1.card) else 0) ≤ m := by
  have hq : ∑' P : Ir, ENNReal.ofReal (z ^ P.1.card) ≤ 1 := by simpa [wt] using irr_statement z hz
  rw [gen0 fun P => if C P then ENNReal.ofReal (z ^ P.card) else 0]
  have h1 : ∑' k : ℕ, ∑' f : Fin (k + 1) → Ir, (if C (gl (List.ofFn fun i => (f i).1)) then ENNReal.ofReal (z ^ (gl (List.ofFn fun i => (f i).1)).card) else 0) ≤
      ∑' k : ℕ, ∑' f : Fin (k + 1) → Ir, (if k < m then 1 else 0) * ENNReal.ofReal (z ^ (gl (List.ofFn fun i => (f i).1)).card) := by
    refine ENNReal.tsum_le_tsum fun k => ENNReal.tsum_le_tsum fun f => ?_
    by_cases h : C (gl (List.ofFn fun i => (f i).1))
    · rw [ite_eq_left h, ite_eq_left (hC k f h), one_mul]
    · rw [ite_eq_right h]; exact bot_le
  refine h1.trans ?_
  rw [gen (fun P => ENNReal.ofReal (z ^ P.card)) (ofReal_mult z hz.1) fun k => if k < m then 1 else 0]
  have h2 : ∑' k : ℕ, (if k < m then (1 : ENNReal) else 0) * (∑' P : Ir, ENNReal.ofReal (z ^ P.1.card)) ^ (k + 1) ≤ ∑' k : ℕ, (if k < m then (1 : ENNReal) else 0) :=
    ENNReal.tsum_le_tsum fun k => mul_le_of_le_one_right' (pow_le_one' hq _)
  refine h2.trans ?_
  rw [tsum_eq_sum (s := range m) fun k hk => by rw [ite_eq_right (by simpa using hk)], Finset.sum_congr rfl fun k hk => ite_eq_left (mem_range.1 hk)]
  simp

theorem J1_len (k : ℕ) (f : Fin (k + 1) → Ir) (h : J1 (gl (List.ofFn fun i => (f i).1))) : k < 2 := by
  by_contra hk
  obtain ⟨i, h1, -, h3⟩ := gl_three f (by omega)
  exact h i h1 h3
theorem J2_len (k : ℕ) (f : Fin (k + 1) → Ir) (h : J2 (gl (List.ofFn fun i => (f i).1))) : k < 3 := by
  by_contra hk
  obtain ⟨i, h1, h2, h3⟩ := gl_three f (by omega)
  exact h i h1 (by omega) h3

/-! ### narrow lines -/

def Nar (M : ℕ) (P : Finset Cell) (x : ℤ) : Prop :=
  ∀ p ∈ P, ∀ q ∈ P, (p.1 = x - 1 ∨ p.1 = x) → (q.1 = x - 1 ∨ q.1 = x) → p.2 - q.2 < M

open Classical in
/-- the narrow lines -/
noncomputable def nar (M : ℕ) (P : Finset Cell) : Finset ℤ := {x ∈ Finset.Ico 1 (width P : ℤ) | Nar M P x}

open Classical in
theorem mem_nar {M : ℕ} {P : Finset Cell} {x : ℤ} : x ∈ nar M P ↔ (1 ≤ x ∧ x < width P) ∧ Nar M P x := by unfold nar; rw [mem_filter, mem_Ico]

/-! ### bars -/

/-- a vertical bar -/
def bar (x a b : ℤ) : Finset Cell := {x} ×ˢ Finset.Icc a b
theorem mem_bar {x a b : ℤ} {p : Cell} : p ∈ bar x a b ↔ p.1 = x ∧ a ≤ p.2 ∧ p.2 ≤ b := by unfold bar; rw [mem_product, mem_singleton, mem_Icc]
theorem bar_card (x a b : ℤ) : (bar x a b).card = (b + 1 - a).toNat := by unfold bar; rw [card_product, card_singleton, one_mul, Int.card_Icc]

/-- a property that is closed under steps inside a bar and holds at its lowest cell holds in the whole bar -/
theorem bar_ind {x a b : ℤ} {φ : Cell → Prop} (h0 : φ (x, a)) (hs : ∀ p ∈ bar x a b, ∀ q ∈ bar x a b, Adj4 p q → φ p → φ q) :
    ∀ p ∈ bar x a b, φ p := by
  have h' : ∀ n : ℕ, a + n ≤ b → φ (x, a + n) := by
    intro n
    induction n with
    | zero => intro _; simpa using h0
    | succ n ih =>
      intro h; push_cast at h ⊢
      exact hs (x, a + n) (mem_bar.2 ⟨rfl, by simp only; omega, by simp only; omega⟩) _ (mem_bar.2 ⟨rfl, by simp only; omega, h⟩)
        (by rw [adj_iff]; dsimp only; omega) (ih (by omega))
  have : ∀ y, a ≤ y → y ≤ b → φ (x, y) := fun y h1 h2 => by
    have := h' (y - a).toNat (by omega); rwa [show a + ((y - a).toNat : ℤ) = y by omega] at this
  rintro ⟨u, v⟩ hp
  obtain ⟨h1, h2, h3⟩ := mem_bar.1 hp
  simp only at h1 h2 h3; subst h1; exact this v h2 h3

/-- the left part with a bar in column `x` -/
def Lb (P : Finset Cell) (x a b : ℤ) : Finset Cell := {p ∈ P | p.1 < x} ∪ bar x a b
/-- the right part with a bar in column 0 -/
def Rb (P : Finset Cell) (x a b : ℤ) : Finset Cell := bar 0 0 (b - a) ∪ tr (1 - x, -a) {p ∈ P | x ≤ p.1}

theorem mem_Lb {P : Finset Cell} {x a b : ℤ} {p : Cell} : p ∈ Lb P x a b ↔ (p.1 < x ∧ p ∈ P) ∨ (p.1 = x ∧ a ≤ p.2 ∧ p.2 ≤ b) := by
  unfold Lb; rw [mem_union, mem_filter, mem_bar, and_comm (a := p ∈ P)]
theorem mem_Rb {P : Finset Cell} {x a b : ℤ} {p : Cell} : p ∈ Rb P x a b ↔ (p.1 = 0 ∧ 0 ≤ p.2 ∧ p.2 ≤ b - a) ∨ (1 ≤ p.1 ∧ (p.1 + x - 1, p.2 + a) ∈ P) := by
  unfold Rb; rw [mem_union, mem_tr, mem_filter, mem_bar]
  rw [show p - (1 - x, -a) = (p.1 + x - 1, p.2 + a) from Prod.ext (by simp only [Prod.fst_sub]; ring) (by simp only [Prod.snd_sub]; ring)]
  refine or_congr Iff.rfl ⟨fun h => ⟨?_, h.1⟩, fun h => ⟨h.2, ?_⟩⟩ <;> simp only at * <;> omega

/-- `[a, b]` is the range of heights in the columns `x-1` and `x` -/
def Rng (P : Finset Cell) (x a b : ℤ) : Prop := (∀ p ∈ P, (p.1 = x - 1 ∨ p.1 = x) → a ≤ p.2 ∧ p.2 ≤ b) ∧
  (∃ p ∈ P, (p.1 = x - 1 ∨ p.1 = x) ∧ p.2 = a) ∧ ∃ p ∈ P, (p.1 = x - 1 ∨ p.1 = x) ∧ p.2 = b

theorem rng_ex {P : Finset Cell} (hP : IsAn P) {x : ℤ} (h1 : 1 ≤ x) (h2 : x < width P) : ∃ a b, Rng P x a b := by
  obtain ⟨c, hc, hx⟩ := an_col_ex hP (by omega : 0 ≤ x) h2
  have hne : ({p ∈ P | p.1 = x - 1 ∨ p.1 = x} : Finset Cell).Nonempty := ⟨c, mem_filter.2 ⟨hc, Or.inr hx⟩⟩
  obtain ⟨p, hp, h3⟩ := exists_min_image _ Prod.snd hne
  obtain ⟨q, hq, h4⟩ := exists_max_image _ Prod.snd hne
  rw [mem_filter] at hp hq
  exact ⟨p.2, q.2, fun r hr hr' => ⟨h3 r (mem_filter.2 ⟨hr, hr'⟩), h4 r (mem_filter.2 ⟨hr, hr'⟩)⟩, ⟨p, hp.1, hp.2, rfl⟩, ⟨q, hq.1, hq.2, rfl⟩⟩

section
variable {P : Finset Cell} {x a b : ℤ} (hP : IsAn P) (h1 : 1 ≤ x) (h2 : x < width P) (hr : Rng P x a b)
include hP h1 h2 hr

omit hP h1 h2 in
theorem rng_le : a ≤ b := by
  obtain ⟨p, hp, hp', rfl⟩ := hr.2.1; exact (hr.1 p hp hp').2

theorem Lb_an : IsAn (Lb P x a b) := by
  have hab := rng_le hr
  have hb : ∀ p ∈ bar x a b, p ∈ Lb P x a b := fun p hp => mem_union_right _ hp
  refine ⟨con_of (c := (x, a)) (mem_Lb.2 (Or.inr ⟨rfl, le_rfl, hab⟩)) fun φ h0 hs => ?_, mem_Lb.2 (Or.inl ⟨by simp only; omega, hP.2.1⟩), fun p hp => ?_⟩
  · have hbar := bar_ind h0 fun p hp q hq => hs p (hb p hp) q (hb q hq)
    obtain ⟨c, hc, hcx⟩ := an_col_ex hP (by omega : 0 ≤ x) h2
    have key := con_ind (φ := fun p => p.1 < x → φ p) hP.1 hc (fun h => by omega) fun p hp q hq hpq h hqx => by
      have hq' : q ∈ Lb P x a b := mem_Lb.2 (Or.inl ⟨hqx, hq⟩)
      have hqx' : q.1 < x := hqx
      by_cases hpx : p.1 < x
      · exact hs p (mem_Lb.2 (Or.inl ⟨hpx, hp⟩)) q hq' hpq (h hpx)
      · rw [adj_iff] at hpq
        have h3 := hr.1 q hq (by omega)
        have h4 : (x, q.2) ∈ bar x a b := mem_bar.2 ⟨rfl, h3⟩
        exact hs _ (hb _ h4) q hq' (by rw [adj_iff]; dsimp only; omega) (hbar _ h4)
    intro p hp
    rcases mem_Lb.1 hp with h | h
    · exact key p h.2 h.1
    · exact hbar p (mem_bar.2 h)
  · rcases mem_Lb.1 hp with h | h
    · exact hP.2.2 p h.2
    · left; simp only; omega

theorem Rb_an : IsAn (Rb P x a b) := by
  have hab := rng_le hr
  have hb : ∀ p ∈ bar 0 0 (b - a), p ∈ Rb P x a b := fun p hp => mem_union_left _ hp
  have h00 : ((0, 0) : Cell) ∈ Rb P x a b := mem_Rb.2 (Or.inl ⟨rfl, le_rfl, by simp only; omega⟩)
  refine ⟨con_of h00 fun φ h0 hs => ?_, h00, fun p hp => ?_⟩
  · have hbar := bar_ind h0 fun p hp q hq => hs p (hb p hp) q (hb q hq)
    obtain ⟨c, hc, hcx⟩ := an_col_ex hP (by omega : 0 ≤ x - 1) (by omega)
    have hm : ∀ p ∈ P, x ≤ p.1 → (p.1 - x + 1, p.2 - a) ∈ Rb P x a b := fun p hp h => mem_Rb.2 (Or.inr ⟨by simp only; omega, by
      rw [show (p.1 - x + 1 + x - 1, p.2 - a + a) = p from Prod.ext (by simp only; ring) (by simp only; ring)]; exact hp⟩)
    have key := con_ind (φ := fun p => x ≤ p.1 → φ (p.1 - x + 1, p.2 - a)) hP.1 hc (fun h => by omega) fun p hp q hq hpq h hqx => by
      have hqx' : x ≤ q.1 := hqx
      by_cases hpx : x ≤ p.1
      · exact hs _ (hm p hp hpx) _ (hm q hq hqx) (by rw [adj_iff] at *; simp only; omega) (h hpx)
      · rw [adj_iff] at hpq
        have h3 := hr.1 q hq (by omega)
        have h4 : (0, q.2 - a) ∈ bar 0 0 (b - a) := mem_bar.2 ⟨rfl, by simp only; omega, by simp only; omega⟩
        exact hs _ (hb _ h4) _ (hm q hq hqx) (by rw [adj_iff]; dsimp only; omega) (hbar _ h4)
    intro p hp
    rcases mem_Rb.1 hp with h | h
    · exact hbar p (mem_bar.2 h)
    · have := key _ h.2 (by simp only; omega)
      simp only at this
      rwa [show (p.1 + x - 1 - x + 1, p.2 + a - a) = p from Prod.ext (by simp only; ring) (by simp only; ring)] at this
  · unfold Lx; rcases mem_Rb.1 hp with h | h <;> simp only <;> omega

omit hP h1 h2 hr in
theorem bars_card : (Lb P x a b).card + (Rb P x a b).card = P.card + 2 * (b + 1 - a).toNat := by
  unfold Lb Rb
  rw [card_union_of_disjoint, card_union_of_disjoint, bar_card, bar_card, tr_card, show b - a + 1 - 0 = b + 1 - a by ring]
  · have := card_filter_add_card_filter_not (s := P) (fun p => p.1 < x)
    simp only [not_lt] at this; omega
  · rw [disjoint_left]; intro p hp hq
    have := (mem_bar.1 hp).1; have := (mem_filter.1 (mem_tr.1 hq)).2; simp only [Prod.fst_sub] at this; omega
  · rw [disjoint_left]; intro p hp hq
    have := (mem_bar.1 hq).1; have := (mem_filter.1 hp).2; omega

theorem Lb_width : (width (Lb P x a b) : ℤ) = x + 1 := by
  have hL := Lb_an hP h1 h2 hr
  have hab := rng_le hr
  have h3 := an_col_lt hL (p := (x, a)) (mem_Lb.2 (Or.inr ⟨rfl, le_rfl, hab⟩))
  have h4 := mem_Lb.1 (tp_spec hL.ne).1; have h5 := an_width hL
  simp only at h3; omega

theorem Rb_width : (width P : ℤ) - x + 1 ≤ width (Rb P x a b) := by
  have hR := Rb_an hP h1 h2 hr
  obtain ⟨p, hp, h3⟩ := an_col_ex hP (x := width P - 1) (by omega) (by omega)
  have := an_col_lt hR (p := (p.1 - x + 1, p.2 - a)) (mem_Rb.2 (Or.inr ⟨by simp only; omega, by
      rw [show (p.1 - x + 1 + x - 1, p.2 - a + a) = p from Prod.ext (by simp only; ring) (by simp only; ring)]; exact hp⟩))
  simp only at this; omega

theorem Lb_J2 (hJ : J1 P) : J2 (Lb P x a b) := by
  intro i i1 i2 ⟨y, y1, y2, y3⟩
  rw [Lb_width hP h1 h2 hr] at i2
  refine hJ i i1 ⟨y, ?_, ?_, fun p hp => ?_⟩
  · rcases mem_Lb.1 y1 with h | h
    · exact h.2
    · simp only at h; omega
  · rcases mem_Lb.1 y2 with h | h
    · exact h.2
    · simp only at h; omega
  · constructor <;> intro h
    · exact (y3 p (mem_Lb.2 (Or.inl ⟨by omega, hp⟩))).1 h
    · exact (y3 p (mem_Lb.2 (Or.inl ⟨by omega, hp⟩))).2 h

omit hP h2 hr in
theorem Rb_J1 (hJ : J1 P) : J1 (Rb P x a b) := by
  intro i i1 ⟨y, y1, y2, y3⟩
  refine hJ (i + x - 1) (by omega) ⟨y + a, ?_, ?_, fun p hp => ?_⟩
  · rcases mem_Rb.1 y1 with h | h
    · simp only at h; omega
    · have := h.2; simp only at this; rwa [show i - 1 + x - 1 = i + x - 1 - 1 by ring] at this
  · rcases mem_Rb.1 y2 with h | h
    · simp only at h; omega
    · exact h.2
  · have hm : x ≤ p.1 → (p.1 - x + 1, p.2 - a) ∈ Rb P x a b := fun h => mem_Rb.2 (Or.inr ⟨by simp only; omega, by
      rw [show (p.1 - x + 1 + x - 1, p.2 - a + a) = p from Prod.ext (by simp only; ring) (by simp only; ring)]; exact hp⟩)
    constructor <;> intro h
    · have := (y3 _ (hm (by omega))).1 (by simp only; omega); simp only at this; omega
    · have := (y3 _ (hm (by omega))).2 (by simp only; omega); simp only at this; omega

theorem Rb_nar (M : ℕ) : ({y ∈ nar M P | x < y} : Finset ℤ).card ≤ (nar M (Rb P x a b)).card := by
  refine card_le_card_of_injOn (fun y => y - x + 1) (fun y hy => ?_) fun y _ y' _ h => by simpa using h
  rw [mem_coe, mem_filter, mem_nar] at hy
  obtain ⟨⟨⟨y1, y2⟩, y3⟩, y4⟩ := hy
  have := Rb_width hP h1 h2 hr
  rw [mem_coe, mem_nar]
  simp only
  refine ⟨⟨by omega, by omega⟩, fun p hp q hq hp' hq' => ?_⟩
  rcases mem_Rb.1 hp with h | h
  · omega
  rcases mem_Rb.1 hq with h' | h'
  · omega
  have := y3 _ h.2 _ h'.2 (by simp only; omega) (by simp only; omega)
  simp only at this; omega
end

theorem bars_inj {P P' : Finset Cell} {x x' a a' b b' : ℤ} (hP : IsAn P) (h1 : 1 ≤ x) (h2 : x < width P) (hr : Rng P x a b)
    (hP' : IsAn P') (h1' : 1 ≤ x') (h2' : x' < width P') (hr' : Rng P' x' a' b')
    (hL : Lb P x a b = Lb P' x' a' b') (hR : Rb P x a b = Rb P' x' a' b') : P = P' ∧ x = x' := by
  have hx : x = x' := by have := Lb_width hP h1 h2 hr; rw [hL, Lb_width hP' h1' h2' hr'] at this; omega
  subst hx
  have hab := rng_le hr; have hab' := rng_le hr'
  have ha : a = a' := by
    have a1 : (x, a) ∈ Lb P' x a' b' := hL ▸ mem_Lb.2 (Or.inr ⟨rfl, le_rfl, hab⟩)
    have a2 : (x, a') ∈ Lb P x a b := hL ▸ mem_Lb.2 (Or.inr ⟨rfl, le_rfl, hab'⟩)
    rw [mem_Lb] at a1 a2; simp only at a1 a2; omega
  subst ha
  refine ⟨?_, rfl⟩
  ext p
  by_cases h : p.1 < x
  · have := (mem_Lb (P := P) (x := x) (a := a) (b := b) (p := p)); rw [hL, mem_Lb] at this
    constructor <;> intro hp
    · rcases this.2 (Or.inl ⟨h, hp⟩) with h' | h'
      · exact h'.2
      · omega
    · rcases this.1 (Or.inl ⟨h, hp⟩) with h' | h'
      · exact h'.2
      · omega
  · have := (mem_Rb (P := P) (x := x) (a := a) (b := b) (p := (p.1 - x + 1, p.2 - a))); rw [hR, mem_Rb] at this
    simp only [show (p.1 - x + 1 + x - 1, p.2 - a + a) = p from Prod.ext (by simp only; ring) (by simp only; ring)] at this
    constructor <;> intro hp
    · rcases this.2 (Or.inr ⟨by omega, hp⟩) with h' | h'
      · omega
      · exact h'.2
    · rcases this.1 (Or.inr ⟨by omega, hp⟩) with h' | h'
      · omega
      · exact h'.2

end Fences.GS

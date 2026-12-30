import Fences.LsH4

/-! Perimeter and hole-free polyominoes; the gluing lemma [Lemma 22.1] -/

namespace Fences.LS
open Finset GS

/-! ### the perimeter -/

theorem lc_rc (d : Dart) : lc d = rc d + dir (d.2 + 1) := by
  obtain ⟨⟨x, y⟩, k⟩ := d; fin_cases k <;> simp [lc, rc, quad, dir] <;> omega

/-- the pairs (cell of `P`, direction out of `P`) -/
def pB (P : Finset Cell) : Finset (Cell × Fin 4) := (P ×ˢ univ).filter fun x => x.1 + dir x.2 ∉ P
theorem mem_pB {P : Finset Cell} {x : Cell × Fin 4} : x ∈ pB P ↔ x.1 ∈ P ∧ x.1 + dir x.2 ∉ P := by unfold pB; simp

def dc (d : Dart) : Cell × Fin 4 := (rc d, d.2 + 1)
theorem dc_bij : Function.Bijective dc := by
  constructor
  · rintro ⟨⟨x, y⟩, k⟩ ⟨⟨x', y'⟩, k'⟩ h
    have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
    simp only [dc] at h1 h2
    have h3 : k = k' := add_right_cancel h2
    subst h3
    fin_cases k <;> simp [rc, quad, Prod.ext_iff] at h1 ⊢ <;> omega
  · rintro ⟨⟨x, y⟩, k⟩
    fin_cases k
    · exact ⟨((x + 1, y + 1), 3), by simp [dc, rc, quad]⟩
    · exact ⟨((x, y + 1), 0), by simp [dc, rc, quad]⟩
    · exact ⟨((x, y), 1), by simp [dc, rc, quad]⟩
    · exact ⟨((x + 1, y), 2), by simp [dc, rc, quad]⟩
theorem bd_dc (P : Finset Cell) (d : Dart) : Bd P d ↔ dc d ∈ pB P := by rw [mem_pB]; unfold Bd dc; simp only; rw [← lc_rc]
theorem per_eq (P : Finset Cell) : per P = (pB P).card := by
  unfold per; rw [← Set.ncard_coe_finset]
  refine Set.ncard_congr (fun d _ => dc d) (fun d hd => (bd_dc P d).1 hd) (fun _ _ _ _ h => dc_bij.1 h) fun x hx => ?_
  obtain ⟨d, rfl⟩ := dc_bij.2 x; exact ⟨d, (bd_dc P d).2 hx, rfl⟩

theorem per_tr (t : Cell) (P : Finset Cell) : per (GS.tr t P) = per P := by
  rw [per_eq, per_eq]; symm
  refine card_bij (fun x _ => (x.1 + t, x.2)) (fun x hx => ?_) (fun x _ y _ h => ?_) fun x hx => ⟨(x.1 - t, x.2), ?_, by simp⟩
  · rw [mem_pB] at *; simp only [GS.mem_tr]
    exact ⟨by simpa using hx.1, fun h => hx.2 (by convert h using 1; abel)⟩
  · simp only [Prod.mk.injEq] at h; exact Prod.ext (add_right_cancel h.1) h.2
  · rw [mem_pB] at *; simp only [GS.mem_tr] at hx
    exact ⟨hx.1, fun h => hx.2 (by rw [add_sub_right_comm]; exact h)⟩

/-- perimeter of a disjoint union -/
theorem per_union {A B : Finset Cell} (h : Disjoint A B) : (pB (A ∪ B)).card + ((A ×ˢ univ).filter fun x : Cell × Fin 4 => x.1 + dir x.2 ∈ B).card + ((B ×ˢ univ).filter fun x : Cell × Fin 4 => x.1 + dir x.2 ∈ A).card = (pB A).card + (pB B).card := by
  classical
  have hd := Finset.disjoint_left.1 h
  have e1 : pB A = ((A ×ˢ univ).filter fun x : Cell × Fin 4 => x.1 + dir x.2 ∈ B) ∪ ((A ×ˢ univ).filter fun x : Cell × Fin 4 => x.1 + dir x.2 ∉ A ∪ B) := by
    ext x; rw [mem_pB, mem_union, mem_filter, mem_filter, mem_product, mem_union]
    have := @hd (x.1 + dir x.2); simp only [mem_univ, and_true]; tauto
  have e2 : pB B = ((B ×ˢ univ).filter fun x : Cell × Fin 4 => x.1 + dir x.2 ∈ A) ∪ ((B ×ˢ univ).filter fun x : Cell × Fin 4 => x.1 + dir x.2 ∉ A ∪ B) := by
    ext x; rw [mem_pB, mem_union, mem_filter, mem_filter, mem_product, mem_union]
    have := @hd (x.1 + dir x.2); simp only [mem_univ, and_true]; tauto
  have e3 : pB (A ∪ B) = ((A ×ˢ univ).filter fun x : Cell × Fin 4 => x.1 + dir x.2 ∉ A ∪ B) ∪ ((B ×ˢ univ).filter fun x : Cell × Fin 4 => x.1 + dir x.2 ∉ A ∪ B) := by
    ext x; simp only [mem_pB, mem_union, mem_filter, mem_product, mem_univ, and_true]; tauto
  rw [e1, e2, e3, card_union_of_disjoint, card_union_of_disjoint, card_union_of_disjoint]
  · ring
  · rw [Finset.disjoint_left]; intro x h1 h2; exact (mem_filter.1 h2).2 (mem_union_left _ (mem_filter.1 h1).2)
  · rw [Finset.disjoint_left]; intro x h1 h2; exact (mem_filter.1 h2).2 (mem_union_right _ (mem_filter.1 h1).2)
  · rw [Finset.disjoint_left]; intro x h1 h2; exact hd (mem_product.1 (mem_filter.1 h1).1).1 (mem_product.1 (mem_filter.1 h2).1).1

variable {P Q : Finset Cell}

/-- heights at the gluing line -/
theorem glue_line (hP : IsAn P) (hQ : IsAn Q) {p q : Cell} (hp : p ∈ P) (hq : q - st P ∈ Q) (h : Adj4 p q) : p = tp P ∧ q = tp P + (1, 0) := by
  have h1 := an_col_lt hP hp
  have h2 := an_col_lt hQ hq
  have h3 : (st P).1 = width P := st_fst hP
  have h4 := (tp_spec hP.ne).2 p hp
  have h5 := hQ.2.2 _ hq
  have h6 : st P = tp P + (1, 0) := rfl
  have h7 := an_width hP
  rw [adj_iff] at h
  unfold Lx at h4 h5
  rw [h6] at h2 h5
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at h2 h5
  constructor <;> ext <;> (try simp only [Prod.fst_add, Prod.snd_add]) <;> omega

theorem per_glue (hP : IsAn P) (hQ : IsAn Q) : per (glue P Q) + 2 = per P + per Q := by
  classical
  rw [← per_tr (st P) Q, per_eq, per_eq, per_eq, ← per_union (glue_disj hP hQ)]
  have hT := (tp_spec hP.ne).1
  have hT' : tp P + (1, 0) ∈ GS.tr (st P) Q := by
    rw [GS.mem_tr]; show tp P + (1, 0) - (tp P + (1, 0)) ∈ Q; rw [sub_self]; exact hQ.2.1
  have hdir : ∀ (x : Cell) (k : Fin 4), Adj4 x (x + dir k) := fun x k => by rw [adj_iff]; fin_cases k <;> simp [dir]
  have e1 : ((P ×ˢ univ).filter fun x : Cell × Fin 4 => x.1 + dir x.2 ∈ GS.tr (st P) Q) = {(tp P, 0)} := by
    ext ⟨x, k⟩; rw [mem_filter, mem_product, mem_singleton]; constructor
    · rintro ⟨⟨h1, -⟩, h2⟩
      obtain ⟨a, b⟩ := glue_line hP hQ h1 (GS.mem_tr.1 h2) (hdir x k)
      simp only at a b; subst a
      have : dir k = (1, 0) := add_left_cancel b
      fin_cases k <;> simp [dir] at this ⊢
    · rintro h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact ⟨⟨hT, mem_univ _⟩, hT'⟩
  have e2 : ((GS.tr (st P) Q ×ˢ univ).filter fun x : Cell × Fin 4 => x.1 + dir x.2 ∈ P) = {(tp P + (1, 0), 2)} := by
    ext ⟨x, k⟩; rw [mem_filter, mem_product, mem_singleton]; constructor
    · rintro ⟨⟨h1, -⟩, h2⟩
      obtain ⟨a, b⟩ := glue_line hP hQ h2 (GS.mem_tr.1 h1) (adj_symm (hdir x k))
      simp only at a b; subst b
      have : (1, 0) + dir k = 0 := by have := a; rw [add_assoc] at this; exact add_eq_left.1 this
      fin_cases k <;> simp [dir, Prod.ext_iff] at this ⊢
    · rintro h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact ⟨⟨hT', mem_univ _⟩, by
        have e : tp P + (1, 0) + dir 2 = tp P := by ext <;> simp [dir]
        simp only; rw [e]; exact hT⟩
  rw [e1, e2]; rfl

/-! ### connected complements -/

/-- connection in the complement -/
def Cc (P : Finset Cell) (c d : Cell) : Prop := Relation.ReflTransGen (fun p q => p ∉ P ∧ q ∉ P ∧ Adj4 p q) c d
theorem Cc.symm {P : Finset Cell} {c d : Cell} (h : Cc P c d) : Cc P d c := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact (Relation.ReflTransGen.single ⟨h.2.1, h.1, adj_symm h.2.2⟩).trans ih

/-- straight connections -/
theorem Cc.line {P : Finset Cell} (c v : Cell) (hv : v = (1, 0) ∨ v = (0, 1) ∨ v = (-1, 0) ∨ v = (0, -1)) (m : ℕ) (h : ∀ i ≤ m, c + ((i : ℤ) * v.1, (i : ℤ) * v.2) ∉ P) : Cc P c (c + ((m : ℤ) * v.1, (m : ℤ) * v.2)) := by
  induction m with
  | zero =>
    have e : c + (((0 : ℕ) : ℤ) * v.1, ((0 : ℕ) : ℤ) * v.2) = c := by ext <;> simp
    rw [e]; exact .refl
  | succ m ih =>
    refine (ih fun i hi => h i (by omega)).tail ⟨h m (by omega), h (m + 1) le_rfl, ?_⟩
    rw [adj_iff]; rcases hv with rfl | rfl | rfl | rfl <;> simp only [Prod.fst_add, Prod.snd_add] <;> push_cast <;> omega

theorem simp_iff (P : Finset Cell) : Simp P ↔ ∀ c, c ∉ P → ∀ d, d ∉ P → Cc P c d := Iff.rfl

theorem simp_tr {t : Cell} (h : Simp P) : Simp (GS.tr t P) := by
  intro c hc d hd
  rw [GS.mem_tr] at hc hd
  have h1 := h _ hc _ hd
  have key : ∀ d', Cc P (c - t) d' → Cc (GS.tr t P) c (d' + t) := fun d' h => by
    induction h with
    | refl => rw [sub_add_cancel]; exact .refl
    | tail _ h ih =>
      refine ih.tail ⟨by rw [GS.mem_tr, add_sub_cancel_right]; exact h.1, by rw [GS.mem_tr, add_sub_cancel_right]; exact h.2.1, ?_⟩
      have := h.2.2; rw [adj_iff] at *; simp only [Prod.fst_add, Prod.snd_add]; omega
  have := key _ h1; rwa [sub_add_cancel] at this

theorem simp_glue (hP : IsAn P) (hQ : IsAn Q) (sP : Simp P) (sQ : Simp Q) : Simp (glue P Q) := by
  classical
  set R := glue P Q with hR
  set Q' := GS.tr (st P) Q with hQ'
  have sQ' : Simp Q' := simp_tr sQ
  set w : ℤ := (width P : ℤ) with hw
  set t := (tp P).2 with ht
  have htp : tp P = (w - 1, t) := by have := an_width hP; ext <;> simp [ht]; omega
  -- a bound for all cells
  obtain ⟨H, hH⟩ : ∃ H : ℕ, ∀ p ∈ R, |p.1| < H ∧ |p.2| < H := by
    refine ⟨R.sup (fun p => p.1.natAbs + p.2.natAbs) + 1, fun p hp => ?_⟩
    have := le_sup (f := fun p : Cell => p.1.natAbs + p.2.natAbs) hp
    beta_reduce at this
    constructor <;> rw [Int.abs_eq_natAbs]
    · exact_mod_cast Nat.lt_succ_of_le ((Nat.le_add_right _ _).trans this)
    · exact_mod_cast Nat.lt_succ_of_le ((Nat.le_add_left _ _).trans this)
  have hHR : ∀ p : Cell, ((H : ℤ) ≤ |p.1| ∨ (H : ℤ) ≤ |p.2|) → p ∉ R := fun p h hp => by have := hH p hp; omega
  have mR : ∀ p, p ∈ R ↔ (p.1 < w ∧ p ∈ P) ∨ (w ≤ p.1 ∧ p ∈ Q') := fun p => by rw [hR, mem_glue hP hQ, hQ', GS.mem_tr]
  have hPw : ∀ p ∈ P, p.1 < w := fun p hp => (an_col_lt hP hp).2
  have hQw : ∀ p ∈ Q', w ≤ p.1 := fun p hp => by
    rw [hQ', GS.mem_tr] at hp; have := (an_col_lt hQ hp).1; have h3 : (st P).1 = width P := st_fst hP
    simp only [Prod.fst_sub] at this; omega
  have hPR : ∀ p ∈ P, p ∈ R := fun p hp => (mR p).2 (Or.inl ⟨hPw p hp, hp⟩)
  have hQR : ∀ p ∈ Q', p ∈ R := fun p hp => (mR p).2 (Or.inr ⟨hQw p hp, hp⟩)
  -- the last column of `P`, the first column of `Q'`
  have colP : ∀ y, t < y → (w - 1, y) ∉ R := fun y hy hp => by
    have h1 := ((mR _).1 hp).resolve_right (by simp)
    have := (tp_spec hP.ne).2 _ h1.2; rw [htp] at this; unfold Lx at this; simp at this; omega
  have colQ : ∀ y, y < t → (w, y) ∉ R := fun y hy hp => by
    have h1 := ((mR _).1 hp).resolve_left (by simp)
    have h2 := h1.2; rw [hQ', GS.mem_tr] at h2
    have h3 := hQ.2.2 _ h2
    have h4 : st P = (w, t) := by show tp P + (1, 0) = _; rw [htp]; ext <;> simp
    rw [h4] at h3; unfold Lx at h3; simp at h3; omega
  have tH : |t| < H := (hH _ (hPR _ (tp_spec hP.ne).1)).2
  have wH : |w - 1| < H := by have := (hH _ (hPR _ (tp_spec hP.ne).1)).1; rwa [htp] at this
  have tH' := abs_lt.1 tH; have wH' := abs_lt.1 wH
  -- the two base cells
  let U : Cell := (w - 1, H); let D : Cell := (w, -H)
  have up : ∀ y, t < y → y ≤ H → Cc R (w - 1, y) U := fun y h1 h2 => by
    have := Cc.line (P := R) (w - 1, y) (0, 1) (by simp) (H - y).toNat fun i hi => by
      have : ((w - 1, y) : Cell) + ((i : ℤ) * 0, (i : ℤ) * 1) = (w - 1, y + i) := by ext <;> simp
      rw [this]; exact colP _ (by omega)
    convert this using 1; ext <;> simp [U]; omega
  have down : ∀ y, y < t → -H ≤ y → Cc R (w, y) D := fun y h1 h2 => by
    have := Cc.line (P := R) (w, y) (0, -1) (by simp) (y + H).toNat fun i hi => by
      have : ((w, y) : Cell) + ((i : ℤ) * 0, (i : ℤ) * -1) = (w, y - i) := by ext <;> simp; ring
      rw [this]; exact colQ _ (by omega)
    convert this using 1; ext <;> simp [D]; omega
  have UD : Cc R U D := by
    -- around the left side
    have a1 := Cc.line (P := R) U (-1, 0) (by simp) (w - 1 + H).toNat fun i _ => hHR _ (Or.inr (by simp [U]))
    have a2 := Cc.line (P := R) (-H, H) (0, -1) (by simp) (2 * H) fun i _ => hHR _ (Or.inl (by simp))
    have a3 := Cc.line (P := R) (-H, -H) (1, 0) (by simp) (w + H).toNat fun i _ => hHR _ (Or.inr (by simp))
    have e1 : U + ((((w - 1 + H).toNat : ℕ) : ℤ) * (-1 : ℤ), (((w - 1 + H).toNat : ℕ) : ℤ) * 0) = ((-H, H) : Cell) := by ext <;> simp [U]; omega
    have e2 : ((-H, H) : Cell) + (((2 * H : ℕ) : ℤ) * 0, ((2 * H : ℕ) : ℤ) * (-1 : ℤ)) = ((-H, -H) : Cell) := by ext <;> simp; ring
    have e3 : ((-H, -H) : Cell) + ((((w + H).toNat : ℕ) : ℤ) * 1, (((w + H).toNat : ℕ) : ℤ) * 0) = D := by ext <;> simp [D]; omega
    simp only at a1 a2 a3
    rw [e1] at a1; rw [e2] at a2; rw [e3] at a3
    exact (a1.trans a2).trans a3
  have UP : U ∉ P := fun h => hHR U (Or.inr (by simp [U])) (hPR _ h)
  have DQ : D ∉ Q' := fun h => hHR D (Or.inr (by simp [D])) (hQR _ h)
  -- heights beyond the bound
  have upA : ∀ y, t < y → Cc R (w - 1, y) U := fun y h1 => by
    rcases le_total y H with h2 | h2
    · exact up y h1 h2
    · have := Cc.line (P := R) U (0, 1) (by simp) (y - H).toNat fun i _ => by
        have : U + ((i : ℤ) * 0, (i : ℤ) * 1) = ((w - 1, (H : ℤ) + i) : Cell) := by ext <;> simp [U]
        rw [this]; exact colP _ (by omega)
      refine Cc.symm ?_
      convert this using 1; ext <;> simp [U]; omega
  have downA : ∀ y, y < t → Cc R (w, y) D := fun y h1 => by
    rcases le_total (-(H : ℤ)) y with h2 | h2
    · exact down y h1 h2
    · have := Cc.line (P := R) D (0, -1) (by simp) (-H - y).toNat fun i _ => by
        have : D + ((i : ℤ) * 0, (i : ℤ) * -1) = ((w, -(H : ℤ) - i) : Cell) := by ext <;> simp [D]; ring
        rw [this]; exact colQ _ (by omega)
      refine Cc.symm ?_
      convert this using 1; ext <;> simp [D]; omega
  -- cells on the left
  have left : ∀ c, Cc P c U → c ∉ P → c.1 < w → Cc R c U := fun c hc => by
    induction hc using Relation.ReflTransGen.head_induction_on with
    | refl => exact fun _ _ => .refl
    | head h _ ih =>
      rename_i c c' _
      intro hcP hcw
      have hcR : c ∉ R := fun h' => by rcases (mR c).1 h' with h' | h'; exacts [hcP h'.2, by omega]
      by_cases h1 : c'.1 < w
      · have hcR' : c' ∉ R := fun h' => by rcases (mR c').1 h' with h' | h'; exacts [h.2.1 h'.2, by omega]
        exact (Relation.ReflTransGen.single ⟨hcR, hcR', h.2.2⟩).trans (ih h.2.1 h1)
      · have h2 := adj_iff.1 h.2.2
        have e : c = (w - 1, c.2) := by ext <;> simp; omega
        have hne : c.2 ≠ t := fun h' => hcP (by rw [e, h', ← htp]; exact (tp_spec hP.ne).1)
        rcases lt_or_gt_of_ne hne with h3 | h3
        · have hstep : Cc R c (w, c.2) := Relation.ReflTransGen.single ⟨hcR, colQ _ h3, by rw [adj_iff]; right; simp; omega⟩
          exact (hstep.trans (downA _ h3)).trans UD.symm
        · rw [e]; exact upA _ h3
  have right : ∀ c, Cc Q' c D → c ∉ Q' → w ≤ c.1 → Cc R c D := fun c hc => by
    induction hc using Relation.ReflTransGen.head_induction_on with
    | refl => exact fun _ _ => .refl
    | head h _ ih =>
      rename_i c c' _
      intro hcP hcw
      have hcR : c ∉ R := fun h' => by rcases (mR c).1 h' with h' | h'; exacts [by omega, hcP h'.2]
      by_cases h1 : w ≤ c'.1
      · have hcR' : c' ∉ R := fun h' => by rcases (mR c').1 h' with h' | h'; exacts [by omega, h.2.1 h'.2]
        exact (Relation.ReflTransGen.single ⟨hcR, hcR', h.2.2⟩).trans (ih h.2.1 h1)
      · have h2 := adj_iff.1 h.2.2
        have e : c = (w, c.2) := by ext <;> simp; omega
        have hne : c.2 ≠ t := fun h' => hcP (by
          rw [e, h', hQ', GS.mem_tr]
          have h4 : st P = (w, t) := by show tp P + (1, 0) = _; rw [htp]; ext <;> simp
          rw [h4, sub_self]; exact hQ.2.1)
        rcases lt_or_gt_of_ne hne with h3 | h3
        · rw [e]; exact downA _ h3
        · have hstep : Cc R c (w - 1, c.2) := Relation.ReflTransGen.single ⟨hcR, colP _ h3, by rw [adj_iff]; right; simp; omega⟩
          exact (hstep.trans (upA _ h3)).trans UD
  have all : ∀ c, c ∉ R → Cc R c U := fun c hc => by
    by_cases h : c.1 < w
    · exact left c (sP c (fun h' => hc (hPR _ h')) U UP) (fun h' => hc (hPR _ h')) h
    · exact (right c (sQ' c (fun h' => hc (hQR _ h')) D DQ) (fun h' => hc (hQR _ h')) (not_lt.1 h)).trans UD.symm
  exact fun c hc d hd => (all c hc).trans (all d hd).symm

theorem glue_statement : GlueStatement := fun _ _ hP hQ sP sQ => ⟨simp_glue hP hQ sP sQ, per_glue hP hQ⟩

/-! ### perimeter and bounding box -/

theorem per_box (P : Finset Cell) : 2 * (width P + height P) ≤ per P := by
  classical
  rw [per_eq]
  -- four disjoint families
  have fam : ∀ k : Fin 4, (if k = 0 ∨ k = 2 then height P else width P) ≤ ((pB P).filter fun x => x.2 = k).card := fun k => by
    -- the last cell of every row or column in direction `k`
    let f : Cell → ℤ := fun c => if k = 0 ∨ k = 2 then c.2 else c.1
    let m : Cell → ℤ := fun c => (dir k).1 * c.1 + (dir k).2 * c.2
    have e : (if k = 0 ∨ k = 2 then height P else width P) = (P.image f).card := by
      unfold height width; simp only [f]; split_ifs <;> rfl
    rw [e]
    refine card_le_card_of_surjOn (fun x => f x.1) ?_
    intro v hv
    obtain ⟨c, hc, rfl⟩ := mem_image.1 (mem_coe.1 hv)
    obtain ⟨c', hc', hmax⟩ := (P.filter fun c' => f c' = f c).exists_max_image m ⟨c, mem_filter.2 ⟨hc, rfl⟩⟩
    obtain ⟨h1, h2⟩ := mem_filter.1 hc'
    refine ⟨(c', k), mem_coe.2 (mem_filter.2 ⟨mem_pB.2 ⟨h1, fun h => ?_⟩, rfl⟩), h2⟩
    have h3 : f (c' + dir k) = f c' := by simp only [f]; fin_cases k <;> simp [dir]
    have h4 := hmax _ (mem_filter.2 ⟨h, h3.trans h2⟩)
    simp only [m] at h4; fin_cases k <;> simp [dir] at h4 <;> omega
  have hsum : ∑ k : Fin 4, ((pB P).filter fun x => x.2 = k).card = (pB P).card := (card_eq_sum_card_fiberwise fun _ _ => mem_coe.2 (mem_univ _)).symm
  rw [← hsum, Fin.sum_univ_four]
  have f0 := fam 0; have f1 := fam 1; have f2 := fam 2; have f3 := fam 3
  simp at f0 f1 f2 f3; omega

/-- equality for pieces whose rows and columns are intervals (upper bound) -/
theorem per_convex {P : Finset Cell} (h1 : ∀ c ∈ P, ∀ c' ∈ P, c.2 = c'.2 → c.1 < c'.1 → c + (1, 0) ∈ P ∧ c' + (-1, 0) ∈ P) (h2 : ∀ c ∈ P, ∀ c' ∈ P, c.1 = c'.1 → c.2 < c'.2 → c + (0, 1) ∈ P ∧ c' + (0, -1) ∈ P) :
    per P ≤ 2 * (width P + height P) := by
  classical
  rw [per_eq]
  have fam : ∀ k : Fin 4, ((pB P).filter fun x => x.2 = k).card ≤ (if k = 0 ∨ k = 2 then height P else width P) := fun k => by
    let f : Cell → ℤ := fun c => if k = 0 ∨ k = 2 then c.2 else c.1
    have e : (if k = 0 ∨ k = 2 then height P else width P) = (P.image f).card := by
      unfold height width; simp only [f]; split_ifs <;> rfl
    rw [e]
    refine card_le_card_of_injOn (fun x => f x.1) (fun x hx => mem_coe.2 (mem_image_of_mem _ (mem_pB.1 (mem_filter.1 (mem_coe.1 hx)).1).1)) ?_
    rintro ⟨c, k1⟩ hx ⟨c', k2⟩ hy hxy
    obtain ⟨hx1, hx2⟩ := mem_filter.1 (mem_coe.1 hx); obtain ⟨hy1, hy2⟩ := mem_filter.1 (mem_coe.1 hy)
    obtain ⟨a1, a2⟩ := mem_pB.1 hx1; obtain ⟨b1, b2⟩ := mem_pB.1 hy1
    simp only at hx2 hy2 a1 a2 b1 b2 hxy; subst hx2; subst hy2
    simp only [f] at hxy
    refine Prod.ext ?_ rfl
    by_contra hne
    fin_cases k2 <;> simp [dir] at hxy a2 b2
    · rcases lt_trichotomy c.1 c'.1 with h | h | h
      · exact a2 (h1 c a1 c' b1 hxy h).1
      · exact hne (Prod.ext h hxy)
      · exact b2 (h1 c' b1 c a1 hxy.symm h).1
    · rcases lt_trichotomy c.2 c'.2 with h | h | h
      · exact a2 (h2 c a1 c' b1 hxy h).1
      · exact hne (Prod.ext hxy h)
      · exact b2 (h2 c' b1 c a1 hxy.symm h).1
    · rcases lt_trichotomy c.1 c'.1 with h | h | h
      · exact b2 (h1 c a1 c' b1 hxy h).2
      · exact hne (Prod.ext h hxy)
      · exact a2 (h1 c' b1 c a1 hxy.symm h).2
    · rcases lt_trichotomy c.2 c'.2 with h | h | h
      · exact b2 (h2 c a1 c' b1 hxy h).2
      · exact hne (Prod.ext hxy h)
      · exact a2 (h2 c' b1 c a1 hxy.symm h).2
  have hsum : ∑ k : Fin 4, ((pB P).filter fun x => x.2 = k).card = (pB P).card := (card_eq_sum_card_fiberwise fun _ _ => mem_coe.2 (mem_univ _)).symm
  rw [← hsum, Fin.sum_univ_four]
  have f0 := fam 0; have f1 := fam 1; have f2 := fam 2; have f3 := fam 3
  simp at f0 f1 f2 f3; omega

end Fences.LS
#print axioms Fences.LS.glue_statement

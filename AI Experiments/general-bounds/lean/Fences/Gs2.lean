import Fences.Gs1

/-! Finiteness, counting, the two normal forms, covering walks, exponential growth (E1). -/

namespace Fences.GS
open Finset

/-! ### transposition, boxes, finiteness -/

/-- transposition -/
def sw (P : Finset Cell) : Finset Cell := P.image Prod.swap
theorem mem_sw {P : Finset Cell} {p : Cell} : p ∈ sw P ↔ p.swap ∈ P := by
  constructor
  · intro h; obtain ⟨q, hq, rfl⟩ := mem_image.1 h; simpa using hq
  · intro h; exact mem_image.2 ⟨_, h, by simp⟩
theorem sw_sw (P : Finset Cell) : sw (sw P) = P := by ext p; rw [mem_sw, mem_sw, Prod.swap_swap]
theorem sw_con {P : Finset Cell} (h : Connected Adj4 P) : Connected Adj4 (sw P) :=
  con_image h _ fun p _ q _ hpq => Or.inr (by rw [adj_iff] at *; simp only [Prod.fst_swap, Prod.snd_swap]; omega)
theorem sw_card (P : Finset Cell) : (sw P).card = P.card := card_image_of_injective _ Prod.swap_injective
theorem width_sw (P : Finset Cell) : width (sw P) = height P := by unfold width height sw; rw [image_image]; rfl
theorem height_sw (P : Finset Cell) : height (sw P) = width P := by unfold width height sw; rw [image_image]; rfl

theorem con_dist {P : Finset Cell} (h : Connected Adj4 P) {p q : Cell} (hp : p ∈ P) (hq : q ∈ P) : q.1 - p.1 < width P := by
  by_cases h0 : p.1 ≤ q.1
  · have h1 : Finset.Icc p.1 q.1 ⊆ P.image Prod.fst := fun x hx => by
      rw [mem_Icc] at hx; obtain ⟨c, hc, h2⟩ := con_cols h hp hq hx.1 hx.2; exact mem_image.2 ⟨c, hc, h2⟩
    have := card_le_card h1; rw [Int.card_Icc] at this; unfold width; omega
  · have := width_pos h.1; omega
theorem con_dist' {P : Finset Cell} (h : Connected Adj4 P) {p q : Cell} (hp : p ∈ P) (hq : q ∈ P) : q.2 - p.2 < height P := by
  have := con_dist (sw_con h) (p := p.swap) (q := q.swap) (mem_sw.2 (by simpa)) (mem_sw.2 (by simpa))
  rw [width_sw] at this; simpa using this
theorem height_le (P : Finset Cell) : height P ≤ P.card := card_image_le

/-- all connected sets of `n` cells that contain the origin are finitely many -/
theorem con_finite (n : ℕ) : {P : Finset Cell | Connected Adj4 P ∧ (0, 0) ∈ P ∧ P.card = n}.Finite := by
  refine ((Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n).powerset.finite_toSet).subset fun P hP => ?_
  obtain ⟨h1, h2, h3⟩ := hP
  rw [mem_coe, mem_powerset]
  intro p hp
  have a1 := con_dist h1 h2 hp; have a2 := con_dist h1 hp h2
  have a3 := con_dist' h1 h2 hp; have a4 := con_dist' h1 hp h2
  have := width_le P; have := height_le P
  simp only at a1 a2 a3 a4
  rw [mem_product, mem_Icc, mem_Icc]; omega

theorem an_finite (n : ℕ) : {P : Finset Cell | IsAn P ∧ P.card = n}.Finite :=
  (con_finite n).subset fun _ hP => ⟨hP.1.1, hP.1.2.1, hP.2⟩

theorem cnt_finite (n : ℕ) (u : ℝ) : {P | IsAn P ∧ P.card = n ∧ u ≤ width P}.Finite :=
  (an_finite n).subset fun _ hP => ⟨hP.1, hP.2.1⟩

theorem cnt_mono (n : ℕ) {u v : ℝ} (h : u ≤ v) : cnt n v ≤ cnt n u :=
  Set.ncard_le_ncard (fun _ hP => ⟨hP.1, hP.2.1, h.trans hP.2.2⟩) (cnt_finite n u)

theorem cnt_zero (n : ℕ) : cnt n 0 = {P | IsAn P ∧ P.card = n}.ncard := by
  unfold cnt; congr 1; ext P; simp

theorem cnt_mul (m n : ℕ) (u v : ℝ) : cnt m u * cnt n v ≤ cnt (m + n) (u + v) := by
  unfold cnt; rw [← Set.ncard_prod]
  refine Set.ncard_le_ncard_of_injOn (fun x => glue x.1 x.2) ?_ ?_ (cnt_finite _ _)
  · rintro ⟨P, Q⟩ ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩
    simp only at *
    exact ⟨glue_an h1 h4, by rw [glue_card h1 h4, h2, h5], by rw [glue_width h1 h4]; push_cast; linarith⟩
  · rintro ⟨P, Q⟩ ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ ⟨P', Q'⟩ ⟨⟨h1', h2', h3'⟩, h4', h5', h6'⟩ h
    simp only at *
    have := glue_cancel_card h1 h4 h1' h4' h (by omega)
    rw [this.1, this.2]

/-- a row of `n` cells -/
theorem row_an {n : ℕ} (h : 1 ≤ n) : ∃ P, IsAn P ∧ P.card = n ∧ width P = n := by
  induction n, h using Nat.le_induction with
  | base =>
    refine ⟨{(0, 0)}, ⟨con_single _, mem_singleton_self _, fun p hp => ?_⟩, by simp, by simp [width]⟩
    rw [mem_singleton.1 hp]; exact lx_refl _
  | succ n _ ih =>
    obtain ⟨P, h1, h2, h3⟩ := ih
    have h0 : IsAn {(0, 0)} := ⟨con_single _, mem_singleton_self _, fun p hp => by rw [mem_singleton.1 hp]; exact lx_refl _⟩
    exact ⟨glue P {(0, 0)}, glue_an h1 h0, by rw [glue_card h1 h0, h2]; simp, by rw [glue_width h1 h0, h3]; simp [width]⟩

theorem cnt_row {n : ℕ} (h : 1 ≤ n) : 1 ≤ cnt n n := by
  obtain ⟨P, h1, h2, h3⟩ := row_an h
  exact (Set.ncard_pos (cnt_finite _ _)).2 ⟨P, h1, h2, by rw [h3]⟩

/-! ### the corner normal form -/

theorem fixed_ex {P : Finset Cell} (h : Connected Adj4 P) : ∃! Q, Q ∈ Fixed P.card ∧ ∃ t : Cell, Q = tr t P := by
  obtain ⟨p, hp, h1⟩ := P.exists_min_image Prod.fst h.1
  obtain ⟨q, hq, h2⟩ := P.exists_min_image Prod.snd h.1
  refine ⟨tr (-(p.1, q.2)) P, ⟨⟨⟨tr_card _ _, tr_con h _⟩, fun x hx => ?_, ⟨p + -(p.1, q.2), mem_tr.2 (by simpa using hp), by simp⟩,
    ⟨q + -(p.1, q.2), mem_tr.2 (by simpa using hq), by simp⟩⟩, _, rfl⟩, ?_⟩
  · have a := h1 _ (mem_tr.1 hx); have b := h2 _ (mem_tr.1 hx)
    simp at a b; exact ⟨a, b⟩
  · rintro Q ⟨⟨_, a, ⟨x, hx, a1⟩, y, hy, a2⟩, t, rfl⟩
    have b1 := a (p + t) (mem_tr.2 (by simpa using hp)); have b2 := a (q + t) (mem_tr.2 (by simpa using hq))
    have c1 := h1 _ (mem_tr.1 hx); have c2 := h2 _ (mem_tr.1 hy)
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at b1 b2 c1 c2
    congr 1; ext <;> simp <;> omega

theorem fixed_eq {P Q : Finset Cell} {n : ℕ} (hP : P ∈ Fixed n) (hQ : Q ∈ Fixed n) (t : Cell) (h : Q = tr t P) : P = Q := by
  obtain rfl := hP.1.1
  exact (fixed_ex hP.1.2).unique ⟨hP, 0, (tr_zero P).symm⟩ ⟨hQ, t, h⟩

theorem nf_tr_bt (P : Finset Cell) : P = tr (bt P) (nf P) := (tr_nf P).symm

/-- counting fixed polyominoes with a translation invariant property in both normal forms -/
theorem fixed_count (n : ℕ) (X : Finset Cell → Prop) (hX : ∀ P t, Connected Adj4 P → (X (tr t P) ↔ X P)) :
    {P ∈ Fixed n | X P}.ncard = {P | IsAn P ∧ P.card = n ∧ X P}.ncard := by
  refine Set.ncard_congr (fun P _ => nf P) ?_ ?_ ?_
  · intro P hP; exact ⟨nf_an hP.1.1.2, by rw [nf_card]; exact hP.1.1.1, (hX _ _ hP.1.1.2).2 hP.2⟩
  · intro P Q hP hQ h
    refine fixed_eq hP.1 hQ.1 (-bt P + bt Q) ?_
    conv_lhs => rw [nf_tr_bt Q, ← show nf P = nf Q from h, nf, tr_tr]
  · rintro P ⟨hP, rfl, hx⟩
    obtain ⟨Q, ⟨hQ, t, rfl⟩, -⟩ := fixed_ex hP.1
    exact ⟨tr t P, ⟨hQ, (hX _ _ hP.1).2 hx⟩, by rw [nf_tr hP.ne, nf_of_an hP]⟩

theorem a_eq (n : ℕ) : a n = cnt n 0 := by
  have := fixed_count n (fun _ => True) (fun _ _ _ => Iff.rfl)
  rw [cnt_zero]; simpa [a] using this

theorem fixed_finite (n : ℕ) : (Fixed n).Finite := by
  refine Set.Finite.subset ((an_finite n).biUnion fun P _ => ((Finset.Icc (0 : ℤ) n ×ˢ Finset.Icc (-n : ℤ) n).image fun t => tr t P).finite_toSet) ?_
  intro P hP
  refine Set.mem_iUnion₂.2 ⟨nf P, ⟨nf_an hP.1.2, by rw [nf_card]; exact hP.1.1⟩, ?_⟩
  rw [mem_coe, mem_image]
  refine ⟨bt P, ?_, tr_nf P⟩
  have h0 := (bt_spec hP.1.2.1).1
  obtain ⟨x, hx, h1⟩ := hP.2.2.1; obtain ⟨y, hy, h2⟩ := hP.2.2.2
  have := hP.2.1 _ h0
  have h3 := con_dist hP.1.2 hx h0; have h4 := con_dist' hP.1.2 hy h0
  have := width_le P; have := height_le P; have := hP.1.1
  rw [mem_product, mem_Icc, mem_Icc]; omega

theorem fixed_statement : FixedStatement := fun n => ⟨fixed_finite n, fun P hP => by
  obtain ⟨rfl, h⟩ := hP; exact fixed_ex h⟩

/-! ### covering walks -/

/-- A connected finite graph has a walk of `2 |S| - 1` entries that starts in `a` and in which every vertex is marked exactly once. -/
theorem cover_walk {α : Type*} [DecidableEq α] (S : Finset α) (E : α → α → Prop) (hE : ∀ x y, E x y → E y x) (a : α) (ha : a ∈ S)
    (hS : ∀ φ : α → Prop, φ a → (∀ x ∈ S, ∀ y ∈ S, E x y → φ x → φ y) → ∀ x ∈ S, φ x) :
    ∃ l : List (α × Bool), (∃ t, l = (a, true) :: t) ∧ l.IsChain (fun x y => E x.1 y.1) ∧ ((l.filter (·.2)).map Prod.fst).Nodup ∧
      (∀ x, x ∈ (l.filter (·.2)).map Prod.fst ↔ x ∈ S) ∧ l.length + 1 = 2 * S.card ∧ ∀ x ∈ l, x.1 ∈ S := by
  have key : ∀ k, 1 ≤ k → k ≤ S.card → ∃ T ⊆ S, T.card = k ∧ ∃ l : List (α × Bool), (∃ t, l = (a, true) :: t) ∧ l.IsChain (fun x y => E x.1 y.1) ∧
      ((l.filter (·.2)).map Prod.fst).Nodup ∧ (∀ x, x ∈ (l.filter (·.2)).map Prod.fst ↔ x ∈ T) ∧ l.length + 1 = 2 * k ∧ ∀ x ∈ l, x.1 ∈ T := by
    intro k h1
    induction k, h1 using Nat.le_induction with
    | base => exact fun _ => ⟨{a}, by simpa using ha, by simp, [(a, true)], ⟨[], rfl⟩, by simp, by simp, by simp, by simp, by simp⟩
    | succ k hk ih =>
      intro h2
      obtain ⟨T, hT, hc, l, ⟨t, ht⟩, l1, l2, l3, l4, l5⟩ := ih (by omega)
      have hmem : a ∈ T := (l3 a).1 (by rw [ht]; simp)
      have : ∃ x ∈ T, ∃ y ∈ S, y ∉ T ∧ E x y := by
        by_contra hcon
        push Not at hcon
        have := hS (· ∈ T) hmem fun x _ y hy hxy hx => by
          by_contra hy'; exact hcon x hx y hy hy' hxy
        have := card_le_card (show S ⊆ T from this); omega
      obtain ⟨x, hx, y, hy, hyT, hxy⟩ := this
      refine ⟨insert y T, insert_subset hy hT, by rw [card_insert_of_notMem hyT, hc], ?_⟩
      have hxl := (l3 x).2 hx
      obtain ⟨⟨x', b⟩, hxb, rfl⟩ := List.mem_map.1 hxl
      obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem (List.mem_filter.1 hxb).1
      simp only at *
      have hperm : ((l₁ ++ (x', b) :: (y, true) :: (x', false) :: l₂).filter (·.2)).Perm ((y, true) :: (l₁ ++ (x', b) :: l₂).filter (·.2)) := by
        have h1 : (l₁ ++ (x', b) :: (y, true) :: (x', false) :: l₂).Perm ((y, true) :: (x', false) :: (l₁ ++ (x', b) :: l₂)) := by
          rw [List.perm_iff_count]; intro z; simp only [List.count_append, List.count_cons]; omega
        simpa using h1.filter (·.2)
      refine ⟨l₁ ++ (x', b) :: (y, true) :: (x', false) :: l₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · cases l₁ with
        | nil => simp at ht; exact ⟨(y, true) :: (x', false) :: l₂, by simp [ht.1]⟩
        | cons z l₁ => simp at ht; exact ⟨l₁ ++ (x', b) :: (y, true) :: (x', false) :: l₂, by simp [ht.1]⟩
      · rw [List.isChain_append] at l1 ⊢
        refine ⟨l1.1, ?_, by simpa using l1.2.2⟩
        rw [List.isChain_cons_cons, List.isChain_cons_cons]
        refine ⟨hxy, hE _ _ hxy, ?_⟩
        have := l1.2.1
        rw [List.isChain_cons] at this ⊢; exact this
      · rw [(hperm.map _).nodup_iff, List.map_cons, List.nodup_cons]
        exact ⟨fun h => hyT ((l3 y).1 h), l2⟩
      · intro z; rw [(hperm.map _).mem_iff, List.map_cons, List.mem_cons, l3 z, mem_insert]
      · simp at l4 ⊢; omega
      · intro z hz
        rw [mem_insert]
        simp only [List.mem_append, List.mem_cons] at hz
        rcases hz with h | rfl | rfl | rfl | h
        · exact Or.inr (l5 z (by simp [h]))
        · exact Or.inr hx
        · exact Or.inl rfl
        · exact Or.inr hx
        · exact Or.inr (l5 z (by simp [h]))
  obtain ⟨T, hT, hc, h⟩ := key S.card (card_pos.2 ⟨a, ha⟩) le_rfl
  rwa [eq_of_subset_of_card_le hT hc.ge] at h

end Fences.GS

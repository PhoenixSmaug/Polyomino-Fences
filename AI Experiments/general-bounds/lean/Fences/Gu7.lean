import Fences.Gu1

/-! # Gluing two polyominoes (`GlueStatement`), and attached polyominoes (the numbers `dec`) -/

namespace Fences.GU
open Finset

theorem low_add {c d : Cell} (h : Low c) (h' : Low d) : Low (c + d) := by
  unfold Low at *; simp only [Prod.fst_add, Prod.snd_add]; omega
theorem low_or (c : Cell) : Low c ∨ Low (-c) := by
  unfold Low; simp only [Prod.fst_neg, Prod.snd_neg]; omega
theorem low_antisymm {c d : Cell} (h : Low (c - d)) (h' : Low (d - c)) : c = d := by
  have := low_total h (by rwa [neg_sub]); exact sub_eq_zero.mp this

/-- connected sets with a common cell -/
theorem conn_union {P Q : Finset Cell} (hP : Connected Adj4 P) (hQ : Connected Adj4 Q) {c : Cell} (h : c ∈ P) (h' : c ∈ Q) : Connected Adj4 (P ∪ Q) := by
  have m1 : ∀ {a b : Cell}, Relation.ReflTransGen (fun a b => a ∈ P ∧ b ∈ P ∧ Adj4 a b) a b → Relation.ReflTransGen (fun a b => a ∈ P ∪ Q ∧ b ∈ P ∪ Q ∧ Adj4 a b) a b :=
    fun h => rtg_mono (fun a b h => ⟨mem_union_left _ h.1, mem_union_left _ h.2.1, h.2.2⟩) h
  have m2 : ∀ {a b : Cell}, Relation.ReflTransGen (fun a b => a ∈ Q ∧ b ∈ Q ∧ Adj4 a b) a b → Relation.ReflTransGen (fun a b => a ∈ P ∪ Q ∧ b ∈ P ∪ Q ∧ Adj4 a b) a b :=
    fun h => rtg_mono (fun a b h => ⟨mem_union_right _ h.1, mem_union_right _ h.2.1, h.2.2⟩) h
  refine ⟨⟨c, mem_union_left _ h⟩, fun x hx y hy => ?_⟩
  have e1 : Relation.ReflTransGen (fun a b => a ∈ P ∪ Q ∧ b ∈ P ∪ Q ∧ Adj4 a b) x c := by
    rcases mem_union.mp hx with hx | hx
    exacts [m1 (hP.2 x hx c h), m2 (hQ.2 x hx c h')]
  have e2 : Relation.ReflTransGen (fun a b => a ∈ P ∪ Q ∧ b ∈ P ∪ Q ∧ Adj4 a b) c y := by
    rcases mem_union.mp hy with hy | hy
    exacts [m1 (hP.2 c h y hy), m2 (hQ.2 c h' y hy)]
  exact e1.trans e2

theorem poly_tr {n : ℕ} {P : Finset Cell} (t : Cell) (h : IsPolyomino n P) : IsPolyomino n (tr t P) := h.congr (congr_tr t P)

/-- `l` is the last cell of `P` -/
def IsLast (P : Finset Cell) (l : Cell) : Prop := l ∈ P ∧ ∀ c ∈ P, Low (l - c)

/-- the first polyomino can be recovered -/
theorem glue_sub {P P' Q Q' : Finset Cell} {l l' : Cell} (h : IsLast P l) (h' : IsLast P' l') (hQ' : Nm Q') (hc : P.card = P'.card)
    (e : P ∪ tr l Q = P' ∪ tr l' Q') (hl : Low (l' - l)) : P = P' := by
  refine eq_of_subset_of_card_le (fun c hcP => ?_) hc.ge
  have h1 : c ∈ P' ∪ tr l' Q' := e ▸ mem_union_left _ hcP
  rcases mem_union.mp h1 with h2 | h2
  · exact h2
  · have h3 := hQ'.2 _ (mem_tr'.mp h2)
    have h4 : Low (l' - c) := by have := low_add hl (h.2 c hcP); rwa [sub_add_sub_cancel] at this
    rw [low_antisymm h3 h4]; exact h'.1

theorem glue_statement : GlueStatement := by
  classical
  intro i j hi hj
  have hl : ∀ P ∈ fx i, ∃ l, IsLast P l := fun P hP => by
    obtain ⟨l, h1, h2⟩ := exists_last (mem_fx.mp hP).1.2.1; exact ⟨l, h1, h2⟩
  choose! l hl using hl
  rw [a_eq, a_eq, a_eq, ← card_product]
  refine card_le_card_of_injOn (fun x => x.1 ∪ tr (l x.1) x.2) ?_ ?_
  · rintro ⟨P, Q⟩ hx
    obtain ⟨h1, h2⟩ := mem_product.mp (mem_coe.mp hx)
    simp only at h1 h2
    have hL := hl P h1
    rw [mem_fx] at h1 h2
    have hlQ : l P ∈ tr (l P) Q := by rw [mem_tr', sub_self]; exact h2.2.1
    refine mem_coe.mpr (mem_fx.mpr ⟨⟨?_, conn_union h1.1.2 (poly_tr _ h2.1).2 hL.1 hlQ⟩, mem_union_left _ h1.2.1, fun c hc => ?_⟩)
    · have hint : P ∩ tr (l P) Q = {l P} := by
        ext c; rw [mem_inter, mem_singleton]; constructor
        · rintro ⟨k1, k2⟩; exact low_antisymm (h2.2.2 _ (mem_tr'.mp k2)) (hL.2 c k1)
        · rintro rfl; exact ⟨hL.1, hlQ⟩
      have := card_union_add_card_inter P (tr (l P) Q)
      rw [hint, card_singleton, h1.1.1, (poly_tr (l P) h2.1).1] at this
      simp only; omega
    · rcases mem_union.mp hc with hc | hc
      · exact h1.2.2 c hc
      · have := low_add (h2.2.2 _ (mem_tr'.mp hc)) (h1.2.2 _ hL.1); rwa [sub_add_cancel] at this
  · rintro ⟨P, Q⟩ hx ⟨P', Q'⟩ hy e
    obtain ⟨h1, h2⟩ := mem_product.mp (mem_coe.mp hx); obtain ⟨h1', h2'⟩ := mem_product.mp (mem_coe.mp hy)
    simp only at h1 h2 h1' h2' e
    have hL := hl P h1; have hL' := hl P' h1'
    rw [mem_fx] at h1 h2 h1' h2'
    have hPP : P = P' := by
      rcases low_or (l P' - l P) with h | h
      · exact glue_sub hL hL' h2'.2 (h1.1.1.trans h1'.1.1.symm) e h
      · rw [neg_sub] at h; exact (glue_sub hL' hL h2.2 (h1'.1.1.trans h1.1.1.symm) e.symm h).symm
    subst hPP
    have key : ∀ Q, Nm Q → tr (l P) Q = (P ∪ tr (l P) Q).filter fun c => Low (c - l P) := fun Q hQ => by
      ext c; rw [mem_filter, mem_union]; constructor
      · exact fun h => ⟨.inr h, hQ.2 _ (mem_tr'.mp h)⟩
      · rintro ⟨h | h, h'⟩
        · rw [low_antisymm h' (hL.2 c h), mem_tr', sub_self]; exact hQ.1
        · exact h
    have : tr (l P) Q = tr (l P) Q' := by rw [key Q h2.2, key Q' h2'.2, e]
    have := congrArg (tr (-l P)) this
    rw [tr_tr, tr_tr, add_neg_cancel, tr_zero, tr_zero] at this
    rw [this]

/-! ### Attached polyominoes -/

/-- the polyominoes with `j` cells through a given cell -/
theorem through_card {j : ℕ} {q : Cell} (A : Finset (Finset Cell)) (h : ∀ Q ∈ A, IsPolyomino j Q ∧ q ∈ Q) : A.card ≤ j * a j := by
  classical
  have key : ∀ Q ∈ A, ∃ x : Finset Cell × Cell, x.1 ∈ fx j ∧ x.2 ∈ x.1 ∧ Q = tr (q - x.2) x.1 := fun Q hQ => by
    obtain ⟨h1, h2⟩ := h Q hQ
    obtain ⟨t, ht⟩ := nf_eq Q
    refine ⟨(nf Q, q + t), mem_fx.mpr (nf_fixed h1), by simp only; rw [ht]; exact (mem_tr t).mpr h2, ?_⟩
    simp only; rw [ht, tr_tr, show t + (q - (q + t)) = 0 by abel, tr_zero]
  choose! f h1 h2 h3 using key
  calc A.card ≤ ((fx j).sigma fun N => N).card := by
        refine card_le_card_of_injOn (fun Q => (⟨(f Q).1, (f Q).2⟩ : Σ _ : Finset Cell, Cell)) (fun Q hQ => mem_coe.mpr (mem_sigma.mpr ⟨h1 Q hQ, h2 Q hQ⟩)) ?_
        intro Q hQ Q' hQ' e
        simp only [Sigma.mk.injEq, heq_eq_eq] at e
        rw [h3 Q hQ, h3 Q' hQ', e.1, e.2]
    _ = j * a j := by
        rw [card_sigma, sum_congr rfl (g := fun _ => j) fun N hN => (mem_fx.mp hN).1.1, sum_const, smul_eq_mul, a_eq, mul_comm]

open Classical in
/-- the part of `X` connected with `q` -/
noncomputable def cmpt (X : Finset Cell) (q : Cell) : Finset Cell := X.filter fun c => Relation.ReflTransGen (fun a b => a ∈ X ∧ b ∈ X ∧ Adj4 a b) q c

theorem cmpt_sub (X : Finset Cell) (q : Cell) : cmpt X q ⊆ X := by classical exact filter_subset _ _
theorem mem_cmpt {X : Finset Cell} {q c : Cell} : c ∈ cmpt X q ↔ c ∈ X ∧ Relation.ReflTransGen (fun a b => a ∈ X ∧ b ∈ X ∧ Adj4 a b) q c := by classical exact mem_filter
theorem self_cmpt {X : Finset Cell} {q : Cell} (h : q ∈ X) : q ∈ cmpt X q := mem_cmpt.mpr ⟨h, .refl⟩
theorem cmpt_step {X : Finset Cell} {q c d : Cell} (h : c ∈ cmpt X q) (hd : d ∈ X) (ha : Adj4 c d) : d ∈ cmpt X q :=
  mem_cmpt.mpr ⟨hd, (mem_cmpt.mp h).2.tail ⟨(mem_cmpt.mp h).1, hd, ha⟩⟩
theorem rtg_symm {X : Finset Cell} {c d : Cell} (h : Relation.ReflTransGen (fun a b => a ∈ X ∧ b ∈ X ∧ Adj4 a b) c d) :
    Relation.ReflTransGen (fun a b => a ∈ X ∧ b ∈ X ∧ Adj4 a b) d c := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact Relation.ReflTransGen.head ⟨h.2.1, h.1, adj4_symm h.2.2⟩ ih

theorem cmpt_conn {X : Finset Cell} {q : Cell} (h : q ∈ X) : Connected Adj4 (cmpt X q) := by
  have key : ∀ c, Relation.ReflTransGen (fun a b => a ∈ X ∧ b ∈ X ∧ Adj4 a b) q c →
      Relation.ReflTransGen (fun a b => a ∈ cmpt X q ∧ b ∈ cmpt X q ∧ Adj4 a b) q c := by
    intro c hc
    induction hc with
    | refl => exact .refl
    | tail h1 h2 ih => exact ih.tail ⟨mem_cmpt.mpr ⟨h2.1, h1⟩, mem_cmpt.mpr ⟨h2.2.1, h1.tail h2⟩, h2.2.2⟩
  exact ⟨⟨q, self_cmpt h⟩, fun c hc d hd => (rtg_symm (key c (mem_cmpt.mp hc).2)).trans (key d (mem_cmpt.mp hd).2)⟩

/-- removing the part attached at `q` leaves a connected set -/
theorem remove_conn {I P : Finset Cell} (hI : Connected Adj4 I) (hP : Connected Adj4 P) (hs : I ⊆ P) (q : Cell) : Connected Adj4 (P \ cmpt (P \ I) q) := by
  classical
  set P1 := P \ cmpt (P \ I) q with hP1
  have hI1 : I ⊆ P1 := fun c hc => mem_sdiff.mpr ⟨hs hc, fun h => (mem_sdiff.mp (cmpt_sub _ _ h)).2 hc⟩
  obtain ⟨i0, hi0⟩ := hI.1
  have mono : ∀ {X : Finset Cell} {a b : Cell}, X ⊆ P1 → Relation.ReflTransGen (fun a b => a ∈ X ∧ b ∈ X ∧ Adj4 a b) a b →
      Relation.ReflTransGen (fun a b => a ∈ P1 ∧ b ∈ P1 ∧ Adj4 a b) a b := fun hX h =>
    rtg_mono (fun a b h => ⟨hX h.1, hX h.2.1, h.2.2⟩) h
  have key : ∀ c ∈ P1, Relation.ReflTransGen (fun a b => a ∈ P1 ∧ b ∈ P1 ∧ Adj4 a b) i0 c := by
    intro c hc
    by_cases hcI : c ∈ I
    · exact mono hI1 (hI.2 i0 hi0 c hcI)
    obtain ⟨h1, h2⟩ := mem_sdiff.mp hc
    have hcX : c ∈ P \ I := mem_sdiff.mpr ⟨h1, hcI⟩
    -- the component of `c` outside of `I` has a neighbour in `I`
    have hne : cmpt (P \ I) c ≠ P := fun h => by
      have := cmpt_sub (P \ I) c (h.symm ▸ hs hi0); exact (mem_sdiff.mp this).2 hi0
    obtain ⟨d, hd, e, he, hed, hadj⟩ := by
      have := hP; exact (show ∃ d ∈ cmpt (P \ I) c, ∃ e ∈ P, e ∉ cmpt (P \ I) c ∧ Adj4 d e from by
        by_contra hcon; push Not at hcon
        refine hne (Subset.antisymm ((cmpt_sub _ _).trans sdiff_subset) fun x hx => ?_)
        have hr := hP.2 c h1 x hx
        clear hx
        induction hr with
        | refl => exact self_cmpt hcX
        | tail _ hs ih => by_contra h; exact hcon _ ih _ hs.2.1 h hs.2.2)
    have heI : e ∈ I := by
      by_contra h; exact hed (cmpt_step hd (mem_sdiff.mpr ⟨he, h⟩) hadj)
    have hsub : cmpt (P \ I) c ⊆ P1 := fun x hx => by
      refine mem_sdiff.mpr ⟨(mem_sdiff.mp (cmpt_sub _ _ hx)).1, fun h => h2 (mem_cmpt.mpr ⟨hcX, ?_⟩)⟩
      exact (mem_cmpt.mp h).2.trans (rtg_symm (mem_cmpt.mp hx).2)
    refine (mono hI1 (hI.2 i0 hi0 e heI)).trans (.head ⟨hI1 heI, hsub hd, adj4_symm hadj⟩ ?_)
    exact mono hsub ((cmpt_conn hcX).2 d hd c (self_cmpt hcX))
  exact ⟨⟨i0, hI1 hi0⟩, fun x hx y hy => (rtg_symm (key x hx)).trans (key y hy)⟩

/-- `P` arises from `I` by attaching `m` cells, only at places in the list `S` -/
def Att (I : Finset Cell) (S : List Cell) (m : ℕ) (P : Finset Cell) : Prop :=
  Connected Adj4 P ∧ I ⊆ P ∧ P.card = I.card + m ∧ ∀ c ∈ I, ∀ d ∈ P, d ∉ I → Adj4 c d → d ∈ S

theorem att_card {I : Finset Cell} (hI : Connected Adj4 I) : ∀ (S : List Cell) (m : ℕ) (A : Finset (Finset Cell)), (∀ P ∈ A, Att I S m P) → A.card ≤ dec S.length m := by
  classical
  intro S
  induction S with
  | nil =>
      intro m A hA
      have : ∀ P ∈ A, P = I := fun P hP => by
        obtain ⟨h1, h2, h3, h4⟩ := hA P hP
        by_contra hne
        obtain ⟨i0, hi0⟩ := hI.1
        obtain ⟨y, hy, hyI⟩ : ∃ y ∈ P, y ∉ I := by
          by_contra h; push Not at h; exact hne (Subset.antisymm h h2)
        have hr := h1.2 i0 (h2 hi0) y hy
        refine hyI ?_; clear hy hyI
        induction hr with
        | refl => exact hi0
        | tail _ hs ih => by_contra h; exact absurd (h4 _ ih _ hs.2.1 h hs.2.2) List.not_mem_nil
      rcases A.eq_empty_or_nonempty with rfl | ⟨P, hP⟩
      · simp
      · have h3 := (hA P hP).2.2.1; rw [this P hP] at h3
        have : m = 0 := by omega
        subst this
        rw [List.length_nil, dec, ite_eq_left rfl]
        exact card_le_one.mpr fun P hP Q hQ => (this P hP).trans (this Q hQ).symm
  | cons q S ih =>
      intro m A hA
      rw [List.length_cons, dec, ← card_filter_add_card_filter_not (s := A) fun P => ¬ (q ∈ P ∧ q ∉ I)]
      refine Nat.add_le_add (ih m _ fun P hP => ?_) ?_
      · obtain ⟨hP, hq⟩ := mem_filter.mp hP
        obtain ⟨h1, h2, h3, h4⟩ := hA P hP
        refine ⟨h1, h2, h3, fun c hc d hd hd' ha => (List.mem_cons.mp (h4 c hc d hd hd' ha)).resolve_left ?_⟩
        rintro rfl; exact hq ⟨hd, hd'⟩
      · set B := A.filter fun P => ¬ ¬ (q ∈ P ∧ q ∉ I) with hB
        have hBm : ∀ P ∈ B, P ∈ A ∧ q ∈ P ∧ q ∉ I := fun P hP => by
          obtain ⟨h1, h2⟩ := mem_filter.mp hP; exact ⟨h1, not_not.mp h2⟩
        -- `Q P`: the attached part, `P \ Q P`: the rest
        let Q : Finset Cell → Finset Cell := fun P => cmpt (P \ I) q
        have hQ : ∀ P ∈ B, q ∈ Q P := fun P hP => self_cmpt (mem_sdiff.mpr (hBm P hP).2)
        have hQs : ∀ P, Q P ⊆ P := fun P => (cmpt_sub _ _).trans sdiff_subset
        have hIs : ∀ P ∈ B, I ⊆ P \ Q P := fun P hP c hc =>
          mem_sdiff.mpr ⟨(hA P (hBm P hP).1).2.1 hc, fun h => (mem_sdiff.mp (cmpt_sub _ _ h)).2 hc⟩
        have hcard : ∀ P ∈ B, (P \ Q P).card + (Q P).card = I.card + m := fun P hP => by
          rw [card_sdiff_add_card_eq_card (hQs P)]; exact (hA P (hBm P hP).1).2.2.1
        have hj : ∀ P ∈ B, (Q P).card ∈ Icc 1 m := fun P hP => by
          have h1 : 0 < (Q P).card := card_pos.mpr ⟨q, hQ P hP⟩
          have h2 := card_le_card (hIs P hP)
          have := hcard P hP
          rw [mem_Icc]; omega
        rw [card_eq_sum_card_fiberwise (f := fun P => (Q P).card) (t := Icc 1 m) fun P hP => hj P hP]
        refine sum_le_sum fun j hjm => ?_
        set C := B.filter fun P => (Q P).card = j with hC
        have hCm : ∀ P ∈ C, P ∈ B ∧ (Q P).card = j := fun P hP => mem_filter.mp hP
        calc C.card ≤ (C.image Q ×ˢ C.image fun P => P \ Q P).card := by
              refine card_le_card_of_injOn (fun P => (Q P, P \ Q P)) (fun P hP => mem_coe.mpr (mem_product.mpr ⟨mem_image_of_mem _ hP, mem_image_of_mem (fun P => P \ Q P) hP⟩)) ?_
              intro P _ P' _ e
              obtain ⟨e1, e2⟩ := Prod.mk.inj e
              rw [← sdiff_union_of_subset (hQs P), ← sdiff_union_of_subset (hQs P'), e2, e1]
          _ = (C.image Q).card * (C.image fun P => P \ Q P).card := card_product _ _
          _ ≤ j * a j * dec S.length (m - j) := by
              refine Nat.mul_le_mul (through_card (q := q) _ fun X hX => ?_) (ih (m - j) _ fun X hX => ?_)
              · obtain ⟨P, hP, rfl⟩ := mem_image.mp hX
                obtain ⟨h1, h2⟩ := hCm P hP
                exact ⟨⟨h2, cmpt_conn (mem_sdiff.mpr (hBm P h1).2)⟩, hQ P h1⟩
              · obtain ⟨P, hP, rfl⟩ := mem_image.mp hX
                obtain ⟨h1, h2⟩ := hCm P hP
                obtain ⟨k1, k2, k3, k4⟩ := hA P (hBm P h1).1
                refine ⟨remove_conn hI k1 k2 q, hIs P h1, ?_, fun c hc d hd hd' ha => ?_⟩
                · have := hcard P h1; have := mem_Icc.mp hjm; omega
                · obtain ⟨hd1, hd2⟩ := mem_sdiff.mp hd
                  refine (List.mem_cons.mp (k4 c hc d hd1 hd' ha)).resolve_left ?_
                  rintro rfl; exact hd2 (hQ P h1)

theorem dec_mono {r r' : ℕ} (h : r ≤ r') (m : ℕ) : dec r m ≤ dec r' m := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (by rw [dec]; exact Nat.le_add_right _ _)

/-- the cells next to `I` -/
def nbs (c : Cell) : Finset Cell := {(c.1 + 1, c.2), (c.1 - 1, c.2), (c.1, c.2 + 1), (c.1, c.2 - 1)}
theorem mem_nbs {c d : Cell} : d ∈ nbs c ↔ Adj4 c d := by
  obtain ⟨x, y⟩ := c; obtain ⟨z, w⟩ := d
  rw [adj4_iff]; simp only [nbs, mem_insert, mem_singleton, Prod.mk.injEq]; omega
def site (I : Finset Cell) : Finset Cell := I.biUnion nbs \ I

theorem site_card : ∀ (n : ℕ) (I : Finset Cell), I.card = n → Connected Adj4 I → (site I).card ≤ 2 * n + 2 := by
  classical
  have h4 : ∀ c, (nbs c).card ≤ 4 := fun c => card_le_four
  intro n
  induction n with
  | zero => intro I h hI; have := hI.1; rw [card_eq_zero.mp h] at this; simp at this
  | succ n ih =>
      intro I h hI
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · obtain ⟨c, rfl⟩ := card_eq_one.mp h
        refine (card_le_card sdiff_subset).trans ?_
        rw [singleton_biUnion]; exact h4 c
      · obtain ⟨c, hc, hJ, p, hp, hpc⟩ := exists_erase hI (by omega)
        have h1 := ih (I.erase c) (by rw [card_erase_of_mem hc, h]; rfl) hJ
        have hcs : c ∈ site (I.erase c) := mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨p, hp, mem_nbs.mpr hpc⟩, notMem_erase c I⟩
        have hsub : site I ⊆ (site (I.erase c)).erase c ∪ (nbs c).erase p := by
          intro d hd
          obtain ⟨hd1, hd2⟩ := mem_sdiff.mp hd
          obtain ⟨e, he, hde⟩ := mem_biUnion.mp hd1
          have hdc : d ≠ c := by rintro rfl; exact hd2 hc
          by_cases hec : e = c
          · subst hec; exact mem_union_right _ (mem_erase.mpr ⟨by rintro rfl; exact hd2 (mem_of_mem_erase hp), hde⟩)
          · exact mem_union_left _ (mem_erase.mpr ⟨hdc, mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨e, mem_erase.mpr ⟨hec, he⟩, hde⟩, fun h => hd2 (mem_of_mem_erase h)⟩⟩)
        have h2 := (card_le_card hsub).trans (card_union_le _ _)
        rw [card_erase_of_mem hcs, card_erase_of_mem (mem_nbs.mpr (adj4_symm hpc))] at h2
        have := h4 c; have : 0 < (site (I.erase c)).card := card_pos.mpr ⟨c, hcs⟩
        omega

/-- **attached polyominoes**: the number of polyominoes with `ℓ + m` cells that contain a given connected set of `ℓ` cells -/
theorem contain_card {ℓ m : ℕ} {I : Finset Cell} (hI : IsPolyomino ℓ I) (A : Finset (Finset Cell)) (hA : ∀ P ∈ A, IsPolyomino (ℓ + m) P ∧ I ⊆ P) :
    A.card ≤ dec (2 * ℓ + 2) m := by
  refine (att_card hI.2 (site I).toList m A fun P hP => ⟨(hA P hP).1.2, (hA P hP).2, by rw [(hA P hP).1.1, hI.1], fun c hc d _ hd ha => ?_⟩).trans
    (dec_mono (by rw [length_toList]; exact site_card ℓ I hI.1 hI.2) m)
  exact mem_toList.mpr (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨c, hc, mem_nbs.mpr ha⟩, hd⟩)

end Fences.GU

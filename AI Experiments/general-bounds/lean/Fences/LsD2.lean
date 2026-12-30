import Fences.LsD1

/-! Splitting of animals, [(21.1)] -/

namespace Fences.LS
open Finset GS

/-- the animals with `n` cells in normal form -/
noncomputable def AS (n : ℕ) : Finset (Finset Cell) := (an_finite n).toFinset
theorem mem_AS {n : ℕ} {P : Finset Cell} : P ∈ AS n ↔ IsAn P ∧ P.card = n := by unfold AS; simp
theorem AS_card (n : ℕ) : (AS n).card = a n := by
  rw [a_eq0, cnt_zero, AS, Set.ncard_eq_toFinset_card _ (an_finite n)]

/-- cutting off a component at `c` -/
theorem comp_split {P : Finset Cell} {c c' : Cell} (hP : Connected Adj4 P) (hc : c ∈ P) (hc' : c' ∈ P) (hcc : Adj4 c c') :
    Connected Adj4 (GS.comp P c c') ∧ Connected Adj4 (P \ GS.comp P c c') ∧ c' ∈ GS.comp P c c' ∧ c ∉ GS.comp P c c' ∧ GS.comp P c c' ⊆ P := by
  classical
  have hne : c' ≠ c := by rintro rfl; rw [adj_iff] at hcc; omega
  set P2 := GS.comp P c c' with hP2
  have m2 : ∀ p, p ∈ P2 ↔ p ∈ P.erase c ∧ Relation.ReflTransGen (fun a b => a ∈ P.erase c ∧ b ∈ P.erase c ∧ Adj4 a b) c' p := by
    intro p; rw [hP2, GS.comp, mem_filter]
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
  refine ⟨con2, ?_, c2, n2, s2⟩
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

/-- the neighbours -/
def nb (P : Finset Cell) (c : Cell) : Finset Cell := {p ∈ P | |c.1 - p.1| + |c.2 - p.2| = 1}
theorem mem_nb {P : Finset Cell} {c p : Cell} : p ∈ nb P c ↔ p ∈ P ∧ Adj4 c p := by unfold nb; rw [mem_filter]; rfl

/-- the components cover the rest -/
theorem comp_cover {P : Finset Cell} {c : Cell} (hP : Connected Adj4 P) (hc : c ∈ P) : P ⊆ insert c ((nb P c).biUnion fun c' => GS.comp P c c') := by
  classical
  intro p hp
  refine con_ind (φ := fun p => p ∈ insert c ((nb P c).biUnion fun c' => GS.comp P c c')) hP hc (mem_insert_self _ _) (fun p hp q hq hpq h => ?_) p hp
  by_cases hqc : q = c
  · subst hqc; exact mem_insert_self _ _
  refine mem_insert_of_mem (mem_biUnion.2 ?_)
  by_cases hpc : p = c
  · subst hpc
    exact ⟨q, mem_nb.2 ⟨hq, hpq⟩, (comp_split hP hc hq hpq).2.2.1⟩
  · obtain ⟨c', h1, h2⟩ := mem_biUnion.1 ((mem_insert.1 h).resolve_left hpc)
    refine ⟨c', h1, ?_⟩
    unfold GS.comp at h2 ⊢
    rw [mem_filter] at h2 ⊢
    have hq' := mem_erase.2 ⟨hqc, hq⟩
    exact ⟨hq', h2.2.tail ⟨h2.1, hq', hpq⟩⟩

/-- two complementary connected parts are joined by an edge -/
theorem join_edge {P A : Finset Cell} (hP : Connected Adj4 P) (hA : A ⊆ P) (h1 : A.Nonempty) (h2 : (P \ A).Nonempty) : ∃ p ∈ A, ∃ q ∈ P \ A, Adj4 p q := by
  by_contra h
  push Not at h
  obtain ⟨x, hx⟩ := h1; obtain ⟨y, hy⟩ := h2
  have := con_ind (φ := (· ∈ A)) hP (hA hx) hx (fun p _ q hq hpq hp => by
    by_contra h'; exact h p hp q (mem_sdiff.2 ⟨hq, h'⟩) hpq) y (mem_sdiff.1 hy).1
  exact (mem_sdiff.1 hy).2 this

/-- a balanced splitting -/
theorem split {P : Finset Cell} (hP : Connected Adj4 P) (h5 : 5 ≤ P.card) : ∃ A ⊆ P, Connected Adj4 A ∧ Connected Adj4 (P \ A) ∧ P.card ≤ 4 * A.card + 1 ∧ 2 * A.card ≤ P.card := by
  classical
  let S := P.powerset.filter fun A => Connected Adj4 A ∧ Connected Adj4 (P \ A)
  have mS : ∀ A, A ∈ S ↔ A ⊆ P ∧ Connected Adj4 A ∧ Connected Adj4 (P \ A) := fun A => by simp [S]
  have hS : S.Nonempty := by
    obtain ⟨c, hc⟩ := hP.1
    obtain ⟨c', hc', hne⟩ : ∃ c' ∈ P, Adj4 c c' := by
      by_contra h
      push Not at h
      have := comp_cover hP hc
      rw [show nb P c = ∅ from by ext p; rw [mem_nb]; simp; exact fun hp => h p hp] at this
      have := card_le_card this; simp at this; omega
    have := comp_split hP hc hc' hne
    exact ⟨_, (mS _).2 ⟨this.2.2.2.2, this.1, this.2.1⟩⟩
  obtain ⟨A, hA, hmax⟩ := S.exists_max_image (fun A => min A.card (P \ A).card) hS
  -- the smaller part
  obtain ⟨A, hA, hmax, hle⟩ : ∃ A ∈ S, (∀ D ∈ S, min D.card (P \ D).card ≤ A.card) ∧ A.card ≤ (P \ A).card := by
    rcases le_total A.card (P \ A).card with h | h
    · exact ⟨A, hA, fun D hD => (hmax D hD).trans (min_le_left _ _), h⟩
    · have hA' := (mS A).1 hA
      have e : P \ (P \ A) = A := by rw [sdiff_sdiff_right_self]; exact inf_eq_right.2 hA'.1
      exact ⟨P \ A, (mS _).2 ⟨sdiff_subset, hA'.2.2, by rw [e]; exact hA'.2.1⟩, fun D hD => (hmax D hD).trans (min_le_right _ _), by rw [e]; exact h⟩
  obtain ⟨sA, cA, cB⟩ := (mS A).1 hA
  have hsum : (P \ A).card + A.card = P.card := card_sdiff_add_card_eq_card sA
  refine ⟨A, sA, cA, cB, ?_, by omega⟩
  obtain ⟨x, hx, c, hc, hxc⟩ := join_edge hP sA cA.1 cB.1
  set B := P \ A with hB
  have hcomp : ∀ c' ∈ nb B c, (GS.comp B c c').card ≤ A.card := fun c' hc' => by
    obtain ⟨h1, h2⟩ := mem_nb.1 hc'
    obtain ⟨d1, d2, d3, d4, d5⟩ := comp_split cB hc h1 h2
    set D := GS.comp B c c'
    have sD : D ⊆ P := d5.trans sdiff_subset
    have e : P \ D = A ∪ (B \ D) := by
      ext p; simp only [hB, mem_sdiff, mem_union]
      constructor
      · rintro ⟨h, h'⟩; by_cases hp : p ∈ A
        · exact Or.inl hp
        · exact Or.inr ⟨⟨h, hp⟩, h'⟩
      · rintro (h | h)
        · exact ⟨sA h, fun h' => (mem_sdiff.1 (d5 h')).2 h⟩
        · exact ⟨h.1.1, h.2⟩
    have hcD : c ∈ B \ D := mem_sdiff.2 ⟨hc, d4⟩
    have hD : D ∈ S := (mS D).2 ⟨sD, d1, by rw [e]; exact con_union cA d2 hx hcD hxc⟩
    have h3 := hmax D hD
    have h4 : A.card + 1 ≤ (P \ D).card := by
      rw [e, card_union_of_disjoint (by rw [disjoint_left]; intro p hp hp'; exact (mem_sdiff.1 (mem_sdiff.1 hp').1).2 hp)]
      exact Nat.add_le_add_left (card_pos.2 ⟨c, hcD⟩) _
    rcases min_le_iff.1 h3 with h | h
    · exact h
    · omega
  have hdeg : (nb B c).card + 1 ≤ 4 := by
    have h1 : insert x (nb B c) ⊆ nb P c := insert_subset (mem_nb.2 ⟨sA hx, adj_symm hxc⟩) fun p hp => mem_nb.2 ⟨sdiff_subset (mem_nb.1 hp).1, (mem_nb.1 hp).2⟩
    rw [← card_insert_of_notMem (a := x) (s := nb B c) fun h => (mem_sdiff.1 (mem_nb.1 h).1).2 hx]
    exact (card_le_card h1).trans (deg_le P c)
  have h1 := card_le_card (comp_cover cB hc)
  have h2 := (h1.trans (card_insert_le _ _)).trans (Nat.add_le_add_right (card_biUnion_le_card_mul _ _ _ hcomp) 1)
  have h3 : (nb B c).card * A.card ≤ 3 * A.card := Nat.mul_le_mul_right _ (by omega)
  omega

theorem split_count {n : ℕ} (hn : 5 ≤ n) : a n ≤ ∑ l ∈ (range (n + 1)).filter (fun l => n ≤ 4 * l + 1 ∧ 2 * l ≤ n), 4 * l * (n - l) * (a l * a (n - l)) := by
  classical
  let T : Finset ((_ : ℕ) × (((Finset Cell × Finset Cell) × (Cell × Cell)) × Cell)) :=
    ((range (n + 1)).filter fun l => n ≤ 4 * l + 1 ∧ 2 * l ≤ n).sigma fun l =>
      ((AS l ×ˢ AS (n - l)).biUnion fun AB => (AB.1 ×ˢ AB.2).image fun x => (AB, x)) ×ˢ {(1, 0), (-1, 0), (0, 1), (0, -1)}
  have hT : T.card ≤ ∑ l ∈ (range (n + 1)).filter (fun l => n ≤ 4 * l + 1 ∧ 2 * l ≤ n), 4 * l * (n - l) * (a l * a (n - l)) := by
    rw [card_sigma]
    refine sum_le_sum fun l _ => ?_
    rw [card_product]
    have h1 : ((AS l ×ˢ AS (n - l)).biUnion fun AB => (AB.1 ×ˢ AB.2).image fun x => (AB, x)).card ≤ (AS l ×ˢ AS (n - l)).card * (l * (n - l)) := by
      refine card_biUnion_le_card_mul _ _ _ fun AB h => card_image_le.trans ?_
      rw [card_product, (mem_AS.1 (mem_product.1 h).1).2, (mem_AS.1 (mem_product.1 h).2).2]
    rw [card_product, AS_card, AS_card] at h1
    refine (Nat.mul_le_mul h1 card_le_four).trans (le_of_eq ?_); ring
  refine le_trans ?_ hT
  rw [← AS_card]
  have hex : ∀ P ∈ AS n, ∃ A ⊆ P, ∃ x ∈ A, ∃ y ∈ P \ A, Connected Adj4 A ∧ Connected Adj4 (P \ A) ∧ P.card ≤ 4 * A.card + 1 ∧ 2 * A.card ≤ P.card ∧ Adj4 x y := fun P hP => by
    obtain ⟨h1, h2⟩ := mem_AS.1 hP
    obtain ⟨A, s, c1, c2, c3, c4⟩ := split h1.1 (by omega)
    obtain ⟨x, hx, y, hy, h⟩ := join_edge h1.1 s c1.1 c2.1
    exact ⟨A, s, x, hx, y, hy, c1, c2, c3, c4, h⟩
  choose! A hA x hx y hy c1 c2 c3 c4 hxy using hex
  have hcard : ∀ P ∈ AS n, (P \ A P).card = n - (A P).card := fun P hP => by rw [card_sdiff_of_subset (hA P hP), (mem_AS.1 hP).2]
  refine card_le_card_of_injOn (fun P => ⟨(A P).card, (((nf (A P), nf (P \ A P)), (x P - bt (A P), y P - bt (P \ A P))), y P - x P)⟩) ?_ ?_
  · intro P hP
    have hP : P ∈ AS n := hP
    have hPn := (mem_AS.1 hP).2
    have m1 := c3 P hP; have m2 := c4 P hP
    rw [hPn] at m1 m2
    simp only [T, coe_sigma, Set.mem_sigma_iff, mem_coe, mem_filter, mem_range, mem_product, mem_biUnion, mem_image, Prod.exists, mem_AS]
    refine ⟨⟨by omega, m1, m2⟩, ⟨nf (A P), nf (P \ A P), ⟨⟨nf_an (c1 P hP), nf_card _⟩, nf_an (c2 P hP), by rw [nf_card, hcard P hP]⟩, _, _, _, _, ⟨?_, ?_⟩, rfl⟩, ?_⟩
    · refine GS.mem_tr.2 ?_; convert hx P hP using 1; ext <;> simp
    · refine GS.mem_tr.2 ?_; convert hy P hP using 1; ext <;> simp
    · have := adj_iff.1 (hxy P hP)
      simp only [mem_insert, mem_singleton, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub]; omega
  · intro P hP Q hQ h
    have hP : P ∈ AS n := hP
    have hQ : Q ∈ AS n := hQ
    simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq] at h
    obtain ⟨-, ⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ := h
    have key : ∀ R ∈ AS n, R = GS.tr (bt (A R)) (nf (A R) ∪ GS.tr ((x R - bt (A R)) + (y R - x R) - (y R - bt (R \ A R))) (nf (R \ A R))) := fun R hR => by
      rw [GS.tr_union, GS.tr_nf, GS.tr_tr, show (x R - bt (A R)) + (y R - x R) - (y R - bt (R \ A R)) + bt (A R) = bt (R \ A R) by abel, GS.tr_nf, union_sdiff_of_subset (hA R hR)]
    have hP' := key P hP
    rw [h1, h2, h3, h4, h5] at hP'
    have h6 : P = GS.tr (bt (A P) - bt (A Q)) Q := by
      have hQ' := congrArg (GS.tr (bt (A P) - bt (A Q))) (key Q hQ)
      rw [GS.tr_tr, add_sub_cancel] at hQ'
      exact hP'.trans hQ'.symm
    have e1 := an_bt (mem_AS.1 hP).1
    rw [h6, GS.tr_bt (mem_AS.1 hQ).1.ne, an_bt (mem_AS.1 hQ).1, zero_add] at e1
    rw [h6, e1, GS.tr_zero]

theorem two_statement : TwoStatement := by
  refine ⟨bb_le, ?_⟩
  set w : ℕ → ℝ := fun n => -Real.log (bb n) with hw
  have h0 : ∀ n, 0 ≤ w n := fun n => neg_nonneg.2 (Real.log_nonpos (bb_nonneg n) (bb_le n))
  have g1 : ∀ m n, 1 ≤ m → 1 ≤ n → w (m + n) ≤ w m + w n := by
    intro m n hm hn
    simp only [hw]
    rw [← neg_add, neg_le_neg_iff, ← Real.log_mul (bb_pos hm).ne' (bb_pos hn).ne']
    exact Real.log_le_log (mul_pos (bb_pos hm) (bb_pos hn)) (bb_mul m n)
  have g2 : ∀ n, 5 ≤ n → ∃ l, n ≤ 5 * l ∧ 2 * l ≤ n ∧ w l + w (n - l) ≤ w n + 3 * Real.log n := by
    intro n hn
    set S := (range (n + 1)).filter (fun l => n ≤ 4 * l + 1 ∧ 2 * l ≤ n) with hS
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hz := zc_pos
    have h1 : bb n ≤ ∑ l ∈ S, (n : ℝ) ^ 2 * (bb l * bb (n - l)) := by
      have h2 : (a n : ℝ) ≤ ∑ l ∈ S, 4 * (l : ℝ) * ((n - l : ℕ) : ℝ) * ((a l : ℝ) * a (n - l)) := by exact_mod_cast split_count hn
      calc bb n ≤ (∑ l ∈ S, 4 * (l : ℝ) * ((n - l : ℕ) : ℝ) * ((a l : ℝ) * a (n - l))) * zc ^ n := by unfold bb; gcongr
        _ = ∑ l ∈ S, 4 * (l : ℝ) * ((n - l : ℕ) : ℝ) * (bb l * bb (n - l)) := by
          rw [sum_mul]; refine sum_congr rfl fun l hl => ?_
          have : l ≤ n := by have := (mem_filter.1 hl).1; rw [mem_range] at this; omega
          have e : zc ^ n = zc ^ l * zc ^ (n - l) := by rw [← pow_add, Nat.add_sub_cancel' this]
          unfold bb; rw [e]; ring
        _ ≤ _ := by
          refine sum_le_sum fun l hl => ?_
          have : l ≤ n := by have := (mem_filter.1 hl).1; rw [mem_range] at this; omega
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (bb_nonneg _) (bb_nonneg _))
          rw [Nat.cast_sub this]; nlinarith [sq_nonneg ((n : ℝ) - 2 * l)]
    have hScard : S.card ≤ n := by
      have : S ⊆ Icc 1 n := fun l hl => by rw [hS, mem_filter, mem_range] at hl; rw [mem_Icc]; omega
      simpa using card_le_card this
    have hSne : S.Nonempty := ⟨n / 2, by rw [hS, mem_filter, mem_range]; omega⟩
    obtain ⟨l, hl, hmax⟩ := S.exists_max_image (fun l => bb l * bb (n - l)) hSne
    have hl' := hl
    rw [hS, mem_filter, mem_range] at hl'
    refine ⟨l, by omega, hl'.2.2, ?_⟩
    have b1 := bb_pos (n := l) (by omega); have b2 := bb_pos (n := n - l) (by omega)
    have h3 : bb n ≤ (n : ℝ) ^ 3 * (bb l * bb (n - l)) := by
      refine (h1.trans (sum_le_card_nsmul S _ ((n : ℝ) ^ 2 * (bb l * bb (n - l))) fun k hk => mul_le_mul_of_nonneg_left (hmax k hk) (by positivity))).trans ?_
      rw [nsmul_eq_mul]
      have : (S.card : ℝ) ≤ n := by exact_mod_cast hScard
      calc _ ≤ (n : ℝ) * ((n : ℝ) ^ 2 * (bb l * bb (n - l))) := by gcongr
        _ = _ := by ring
    have h4 := Real.log_le_log (bb_pos (n := n) (by omega)) h3
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul b1.ne' b2.ne', Real.log_pow] at h4
    simp only [hw]; push_cast at h4; linarith
  have g3 : ∀ ε > 0, ∃ n₀ : ℕ, ∀ n : ℕ, n ≥ n₀ → w n ≤ ε * n := by
    intro ε hε
    obtain ⟨n₀, h⟩ := bb_exp hε
    refine ⟨max n₀ 1, fun n hn => ?_⟩
    have h1 := Real.log_le_log (Real.exp_pos _) (h n ((le_max_left _ _).trans hn))
    rw [Real.log_exp] at h1
    simp only [hw]; linarith
  obtain ⟨C, hC, h⟩ := bui_abs w h0 g1 g2 g3
  refine ⟨C, fun n hn => ?_⟩
  have := h n hn
  rw [← Real.exp_log (bb_pos hn), Real.exp_le_exp]
  simp only [hw] at this; linarith

end Fences.LS
#print axioms Fences.LS.two_statement

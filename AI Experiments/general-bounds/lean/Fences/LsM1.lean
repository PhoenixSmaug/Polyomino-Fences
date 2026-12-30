import Fences.LsJ1
import Fences.LsH4

/-! Long polyominoes are not too rare: chains of animals of equal width [Corollary 22.3, Proposition 22.4] -/

namespace Fences.LS
open Finset GS

/-- pieces with `m` cells in the columns `0..w-1`, in the rows `-H..H`, which contain `(0,0)` and `(w-1,d)` -/
def Cl (m w H : ℕ) (d : ℤ) : Set (Finset Cell) :=
  {P | P.card = m ∧ Connected Adj4 P ∧ (∀ p ∈ P, 0 ≤ p.1 ∧ p.1 < w ∧ |p.2| ≤ H) ∧ ((0, 0) : Cell) ∈ P ∧ ((w : ℤ) - 1, d) ∈ P}

theorem Cl_fin (m w H : ℕ) (d : ℤ) : (Cl m w H d).Finite := by
  refine ((Ico (0 : ℤ) w ×ˢ Icc (-(H : ℤ)) H).powerset).finite_toSet.subset fun P hP => ?_
  refine mem_coe.2 (mem_powerset.2 fun p hp => ?_)
  have := hP.2.2.1 p hp; have h2 := abs_le.1 this.2.2
  rw [mem_product, mem_Ico, mem_Icc]; omega

theorem Cl_mono {m w H H' : ℕ} {d : ℤ} (h : H ≤ H') : Cl m w H d ⊆ Cl m w H' d := fun P hP =>
  ⟨hP.1, hP.2.1, fun p hp => by have := hP.2.2.1 p hp; exact ⟨this.1, this.2.1, this.2.2.trans (by exact_mod_cast h)⟩, hP.2.2.2⟩

/-- joining -/
def jn (w : ℕ) (d : ℤ) (P Q : Finset Cell) : Finset Cell := P ∪ GS.tr ((w : ℤ), d) Q

theorem jn_mem {m m' w w' H H' H'' : ℕ} {d d' : ℤ} (h1 : H ≤ H'') (h2 : |d| + H' ≤ H'') {P Q : Finset Cell} (hP : P ∈ Cl m w H d) (hQ : Q ∈ Cl m' w' H' d') : jn w d P Q ∈ Cl (m + m') (w + w') H'' (d + d') := by
  obtain ⟨p1, p2, p3, p4, p5⟩ := hP; obtain ⟨q1, q2, q3, q4, q5⟩ := hQ
  refine ⟨?_, ?_, ?_, mem_union_left _ p4, mem_union_right _ ?_⟩
  · unfold jn; rw [card_union_of_disjoint, GS.tr_card, p1, q1]
    rw [Finset.disjoint_left]; intro p hp hq
    rw [GS.mem_tr] at hq
    have a1 := p3 p hp; have a2 := q3 _ hq; simp only [Prod.fst_sub] at a2; omega
  · refine con_union p2 (tr_con q2 _) p5 (q := ((w : ℤ), d)) (by rw [GS.mem_tr, sub_self]; exact q4) ?_
    rw [adj_iff]; right; simp
  · intro p hp
    rcases mem_union.1 hp with hp | hp
    · have := p3 p hp; exact ⟨this.1, by push_cast; omega, this.2.2.trans (by exact_mod_cast h1)⟩
    · rw [GS.mem_tr] at hp; have := q3 _ hp
      simp only [Prod.fst_sub, Prod.snd_sub] at this
      refine ⟨by omega, by push_cast; omega, ?_⟩
      have h3 := abs_add_le (p.2 - d) d; rw [sub_add_cancel] at h3; linarith [this.2.2]
  · rw [GS.mem_tr]
    have : ((((w + w' : ℕ) : ℤ) - 1, d + d') : Cell) - ((w : ℤ), d) = ((w' : ℤ) - 1, d') := by ext <;> simp; ring
    rw [this]; exact q5

theorem jn_inj {m m' w w' H H' : ℕ} {d d' : ℤ} {P Q P' Q' : Finset Cell} (hP : P ∈ Cl m w H d) (hQ : Q ∈ Cl m' w' H' d') (hP' : P' ∈ Cl m w H d) (hQ' : Q' ∈ Cl m' w' H' d')
    (h : jn w d P Q = jn w d P' Q') : P = P' ∧ Q = Q' := by
  have k1 : ∀ {P Q : Finset Cell}, P ∈ Cl m w H d → Q ∈ Cl m' w' H' d' → ∀ p, (p ∈ P ↔ p ∈ jn w d P Q ∧ p.1 < w) := fun {P Q} hP hQ p => by
    unfold jn; rw [mem_union, GS.mem_tr]
    constructor
    · exact fun h => ⟨Or.inl h, (hP.2.2.1 p h).2.1⟩
    · rintro ⟨h | h, h'⟩
      · exact h
      · have := (hQ.2.2.1 _ h).1; simp only [Prod.fst_sub] at this; omega
  have k2 : ∀ {P Q : Finset Cell}, P ∈ Cl m w H d → Q ∈ Cl m' w' H' d' → ∀ p, (p ∈ Q ↔ p + ((w : ℤ), d) ∈ jn w d P Q ∧ 0 ≤ p.1) := fun {P Q} hP hQ p => by
    unfold jn; rw [mem_union, GS.mem_tr, add_sub_cancel_right]
    constructor
    · exact fun h => ⟨Or.inr h, (hQ.2.2.1 p h).1⟩
    · rintro ⟨h | h, h'⟩
      · have := (hP.2.2.1 _ h).2.1; simp only [Prod.fst_add] at this; omega
      · exact h
  constructor
  · ext p; rw [k1 hP hQ, k1 hP' hQ', h]
  · ext p; rw [k2 hP hQ, k2 hP' hQ', h]

theorem jn_card {m m' w w' H H' H'' : ℕ} {d d' : ℤ} (h1 : H ≤ H'') (h2 : |d| + H' ≤ H'') : (Cl m w H d).ncard * (Cl m' w' H' d').ncard ≤ (Cl (m + m') (w + w') H'' (d + d')).ncard := by
  rw [← Set.ncard_prod]
  refine Set.ncard_le_ncard_of_injOn (fun x => jn w d x.1 x.2) (fun x hx => jn_mem h1 h2 hx.1 hx.2) (fun x hx y hy h => ?_) (Cl_fin _ _ _ _)
  have := jn_inj hx.1 hx.2 hy.1 hy.2 h; exact Prod.ext this.1 this.2

/-- reflection of the heights -/
theorem mir_card (m w H : ℕ) (d : ℤ) : (Cl m w H d).ncard ≤ (Cl m w H (-d)).ncard := by
  let f : Cell → Cell := fun p => (p.1, -p.2)
  have hf : Function.Injective f := fun p q h => by simp only [f, Prod.mk.injEq, neg_inj] at h; exact Prod.ext h.1 h.2
  refine Set.ncard_le_ncard_of_injOn (fun P => P.image f) (fun P hP => ?_) (fun P _ Q _ h => image_injective hf h) (Cl_fin _ _ _ _)
  obtain ⟨p1, p2, p3, p4, p5⟩ := hP
  refine ⟨by rw [card_image_of_injective _ hf, p1], con_image p2 _ fun p _ q _ h => Or.inr (by rw [adj_iff] at *; simp only [f]; omega), fun p hp => ?_, mem_image.2 ⟨_, p4, by simp [f]⟩, mem_image.2 ⟨_, p5, rfl⟩⟩
  obtain ⟨q, hq, rfl⟩ := mem_image.1 hp
  have := p3 q hq; simp only [f, abs_neg]; exact this

/-- doubling: `2^k` copies with end height 0 -/
theorem Cl_pow (m w H : ℕ) : ∀ k : ℕ, (Cl m w H 0).ncard ^ 2 ^ k ≤ (Cl (2 ^ k * m) (2 ^ k * w) H 0).ncard
  | 0 => by simp
  | k + 1 => by
    have h1 := Cl_pow m w H k
    have h2 := jn_card (m := 2 ^ k * m) (m' := 2 ^ k * m) (w := 2 ^ k * w) (w' := 2 ^ k * w) (H := H) (H' := H) (H'' := H) (d := 0) (d' := 0) le_rfl (by simp)
    rw [show 2 ^ (k + 1) * m = 2 ^ k * m + 2 ^ k * m by ring, show 2 ^ (k + 1) * w = 2 ^ k * w + 2 ^ k * w by ring, pow_succ 2 k, pow_mul, sq]
    rw [add_zero] at h2
    exact (Nat.mul_le_mul h1 h1).trans h2

theorem Cl_row {r : ℕ} (hr : 1 ≤ r) (H : ℕ) : 1 ≤ (Cl r r H 0).ncard := by
  let f : ℕ → Cell := fun i => ((i : ℤ), 0)
  have hf : Function.Injective f := fun i j h => by simpa [f] using h
  have h0 : ((0, 0) : Cell) ∈ (range r).image f := mem_image.2 ⟨0, mem_range.2 hr, by simp [f]⟩
  have : (range r).image f ∈ Cl r r H 0 := by
    refine ⟨by rw [card_image_of_injective _ hf, card_range], con_of h0 fun φ h1 hs p hp => ?_, fun p hp => ?_, h0, mem_image.2 ⟨r - 1, mem_range.2 (by omega), by simp [f]; omega⟩⟩
    · obtain ⟨i, hi, rfl⟩ := mem_image.1 hp
      induction i with
      | zero => simpa [f] using h1
      | succ i ih =>
        have hi := mem_range.1 hi
        have h2 : f i ∈ (range r).image f := mem_image_of_mem _ (mem_range.2 (by omega))
        exact hs _ h2 _ hp (by rw [adj_iff]; right; simp [f]) (ih (mem_range.2 (by omega)) h2)
    · obtain ⟨i, hi, rfl⟩ := mem_image.1 hp; have hi := mem_range.1 hi; simp [f]; omega
  exact (Set.ncard_pos (Cl_fin _ _ _ _)).2 ⟨_, this⟩

theorem width_box {P : Finset Cell} {a b : ℤ} (h : ∀ p ∈ P, a ≤ p.1 ∧ p.1 < b) : width P ≤ (b - a).toNat := by
  have h1 : P.image Prod.fst ⊆ Ico a b := fun x hx => by obtain ⟨p, hp, rfl⟩ := mem_image.1 hx; exact mem_Ico.2 (h p hp)
  have h2 := card_le_card h1; rw [Int.card_Ico] at h2; exact h2
theorem height_box {P : Finset Cell} {a b : ℤ} (h : ∀ p ∈ P, a ≤ p.2 ∧ p.2 < b) : height P ≤ (b - a).toNat := by
  have h1 : P.image Prod.snd ⊆ Ico a b := fun x hx => by obtain ⟨p, hp, rfl⟩ := mem_image.1 hx; exact mem_Ico.2 (h p hp)
  have h2 := card_le_card h1; rw [Int.card_Ico] at h2; exact h2

/-- a popular class of animals which are not higher than wide -/
theorem Cl_big {m : ℕ} (hm : 1 ≤ m) : ∃ w : ℕ, ∃ d : ℤ, m ≤ w * w ∧ |d| ≤ w ∧ a m ≤ 2 * (m + 1) ^ 3 * (Cl m w w d).ncard := by
  classical
  -- at least half of the animals are not higher than wide
  set A := (FA m).filter fun P => height P ≤ width P with hA
  have h1 : a m ≤ 2 * A.card := by
    have h2 : ((FA m).filter fun P => ¬ height P ≤ width P).card ≤ A.card := by
      refine card_le_card_of_injOn GS.sw (fun P hP => ?_) fun P _ Q _ h => image_injective Prod.swap_injective h
      obtain ⟨h3, h4⟩ := mem_filter.1 (mem_coe.1 hP)
      obtain ⟨⟨c1, c2⟩, c3, ⟨p, hp, hp0⟩, q, hq, hq0⟩ := mem_FA.1 h3
      refine mem_coe.2 (mem_filter.2 ⟨mem_FA.2 ⟨⟨by rw [GS.sw_card, c1], sw_con c2⟩, fun r hr => ?_, ⟨q.swap, GS.mem_sw.2 (by simpa using hq), hq0⟩, p.swap, GS.mem_sw.2 (by simpa using hp), hp0⟩, ?_⟩)
      · have := c3 _ (GS.mem_sw.1 hr); exact ⟨this.2, this.1⟩
      · rw [width_sw, height_sw]; omega
    have h3 : A.card + ((FA m).filter fun P => ¬ height P ≤ width P).card = (FA m).card := by rw [hA]; convert card_filter_add_card_filter_not (s := FA m) (fun P => height P ≤ width P)
    rw [FA_card] at h3; omega
  -- marks
  have hex : ∀ P : Finset Cell, ∃ x : ℤ × ℤ, P ∈ FA m → (0, x.1) ∈ P ∧ ((width P : ℤ) - 1, x.2) ∈ P := fun P => by
    by_cases hP : P ∈ FA m
    · obtain ⟨⟨c1, c2⟩, c3, ⟨p, hp, hp0⟩, -⟩ := mem_FA.1 hP
      obtain ⟨q, hq, hmax⟩ := P.exists_max_image Prod.fst c2.1
      have e : width P = q.1 + 1 := by
        have a1 : P.image Prod.fst = Icc 0 q.1 := by
          ext x; rw [mem_image, mem_Icc]; constructor
          · rintro ⟨r, hr, rfl⟩; exact ⟨(c3 r hr).1, hmax r hr⟩
          · rintro ⟨h1, h2⟩; obtain ⟨c, hc, h⟩ := con_cols c2 hp hq (by omega) h2; exact ⟨c, hc, h⟩
        have := (c3 q hq).1
        unfold width; rw [a1, Int.card_Icc]; omega
      refine ⟨(p.2, q.2), fun _ => ⟨by rw [← hp0]; exact hp, ?_⟩⟩
      rw [e, add_sub_cancel_right]; exact hq
    · exact ⟨0, fun h => absurd h hP⟩
  choose x hx using hex
  let T : Finset (ℕ × ℤ × ℤ) := range (m + 1) ×ˢ (Icc (0 : ℤ) m ×ˢ Icc (0 : ℤ) m)
  have hT : T.card = (m + 1) ^ 3 := by
    simp only [T, card_product, Int.card_Icc, card_range]; rw [show ((m : ℤ) + 1 - 0).toNat = m + 1 by omega]; ring
  have hmaps : ∀ P ∈ A, (width P, x P) ∈ T := fun P hP => by
    have hP' := (mem_filter.1 hP).1
    have h3 := box (mem_FA.1 hP') (hx P hP').1; have h4 := box (mem_FA.1 hP') (hx P hP').2
    have h5 := width_le P; rw [(mem_FA.1 hP').1.1] at h5
    simp only [T, mem_product, mem_range, mem_Icc]; simp only at h3 h4; omega
  have hA0 : 0 < A.card := by have := a_pos hm; omega
  obtain ⟨⟨w, y1, y2⟩, ht, hcard⟩ : ∃ t ∈ T, A.card ≤ T.card * (A.filter fun P => (width P, x P) = t).card := by
    have h3 := card_eq_sum_card_fiberwise hmaps
    by_contra hcon; push Not at hcon
    have hT0 : T.Nonempty := by obtain ⟨P, hP⟩ := card_pos.1 hA0; exact ⟨_, hmaps P hP⟩
    have h4 : T.card * A.card < T.card * A.card := by
      calc T.card * A.card = ∑ t ∈ T, T.card * (A.filter fun P => (width P, x P) = t).card := by rw [← mul_sum, ← h3]
        _ < ∑ _t ∈ T, A.card := sum_lt_sum_of_nonempty hT0 hcon
        _ = _ := by rw [sum_const, smul_eq_mul]
    exact lt_irrefl _ h4
  have hne : (A.filter fun P => (width P, x P) = (w, y1, y2)).Nonempty := by
    rw [← card_pos]; by_contra h0; rw [Nat.eq_zero_of_not_pos h0] at hcard; omega
  have key : ∀ P ∈ A.filter (fun P => (width P, x P) = (w, y1, y2)), GS.tr (0, -y1) P ∈ Cl m w w (y2 - y1) ∧ m ≤ w * w ∧ |y2 - y1| ≤ w := fun P hP => by
    obtain ⟨h3, h4⟩ := mem_filter.1 hP
    obtain ⟨h5, h6⟩ := mem_filter.1 h3
    obtain ⟨h7, h8⟩ := Prod.mk.inj h4
    obtain ⟨h9, h10⟩ := hx P h5
    rw [h8] at h9 h10; simp only at h9 h10; rw [h7] at h10 h6
    obtain ⟨⟨c1, c2⟩, c3, -, -⟩ := mem_FA.1 h5
    have hd : ∀ p ∈ P, |p.2 - y1| ≤ w := fun p hp => by
      have a1 := con_dist' c2 h9 hp; have a2 := con_dist' c2 hp h9; simp only at a1 a2
      rw [abs_le]; omega
    refine ⟨⟨by rw [GS.tr_card, c1], tr_con c2 _, fun p hp => ?_, ?_, ?_⟩, ?_, hd _ h10⟩
    · rw [GS.mem_tr] at hp
      have a1 := con_dist c2 h9 hp; have a2 := c3 _ hp; have a3 := hd _ hp
      simp only [Prod.fst_sub, Prod.snd_sub, sub_zero, sub_neg_eq_add, add_sub_cancel_right] at a1 a2 a3
      exact ⟨a2.1, by omega, a3⟩
    · rw [GS.mem_tr]; simpa using h9
    · rw [GS.mem_tr]; simpa using h10
    · rw [← c1]
      have a1 : P ⊆ P.image Prod.fst ×ˢ P.image Prod.snd := fun p hp => mem_product.2 ⟨mem_image_of_mem _ hp, mem_image_of_mem _ hp⟩
      have a2 := card_le_card a1; rw [card_product] at a2
      calc _ ≤ width P * height P := a2
        _ ≤ w * w := by rw [h7]; exact Nat.mul_le_mul_left _ h6
  refine ⟨w, y2 - y1, ?_, ?_, ?_⟩
  · obtain ⟨P, hP⟩ := hne; exact (key P hP).2.1
  · obtain ⟨P, hP⟩ := hne; exact (key P hP).2.2
  · have h3 : (A.filter fun P => (width P, x P) = (w, y1, y2)).card ≤ (Cl m w w (y2 - y1)).ncard := by
      rw [← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard_of_injOn (fun P => GS.tr (0, -y1) P) (fun P hP => (key P (mem_coe.1 hP)).1) (fun P _ Q _ h => image_injective (add_left_injective _) h) (Cl_fin _ _ _ _)
    rw [hT] at hcard
    calc a m ≤ 2 * A.card := h1
      _ ≤ 2 * ((m + 1) ^ 3 * (Cl m w w (y2 - y1)).ncard) := by gcongr; exact hcard.trans (Nat.mul_le_mul_left _ h3)
      _ = _ := by ring

/-- many long pieces: with `L = 2^(k+1)` parts -/
theorem Cl_long {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) (k : ℕ) : ∃ w : ℕ, m ≤ w * w ∧
    a m ^ 2 ^ (k + 1) ≤ (2 * (m + 1) ^ 3) ^ 2 ^ (k + 1) * (Cl (2 ^ (k + 1) * m + r) (2 ^ (k + 1) * w + r) (2 * w) 0).ncard := by
  obtain ⟨w, d, h1, h2, h3⟩ := Cl_big hm
  refine ⟨w, h1, ?_⟩
  set N := (Cl m w w d).ncard with hN
  have h4 : N ^ 2 ≤ (Cl (2 * m) (2 * w) (2 * w) 0).ncard := by
    have := jn_card (m := m) (m' := m) (w := w) (w' := w) (H := w) (H' := w) (H'' := 2 * w) (d := d) (d' := -d) (by omega) (by push_cast; linarith)
    rw [add_neg_cancel, ← two_mul, ← two_mul] at this
    rw [sq]; exact (Nat.mul_le_mul_left _ (mir_card m w w d)).trans this
  have h5 : N ^ 2 ^ (k + 1) ≤ (Cl (2 ^ (k + 1) * m) (2 ^ (k + 1) * w) (2 * w) 0).ncard := by
    have := Cl_pow (2 * m) (2 * w) (2 * w) k
    rw [show 2 ^ (k + 1) * m = 2 ^ k * (2 * m) by ring, show 2 ^ (k + 1) * w = 2 ^ k * (2 * w) by ring, show N ^ 2 ^ (k + 1) = (N ^ 2) ^ 2 ^ k by rw [← pow_mul]; congr 1; ring]
    exact (Nat.pow_le_pow_left h4 _).trans this
  have h6 : (Cl (2 ^ (k + 1) * m) (2 ^ (k + 1) * w) (2 * w) 0).ncard ≤ (Cl (2 ^ (k + 1) * m + r) (2 ^ (k + 1) * w + r) (2 * w) 0).ncard := by
    have := jn_card (m := 2 ^ (k + 1) * m) (m' := r) (w := 2 ^ (k + 1) * w) (w' := r) (H := 2 * w) (H' := 2 * w) (H'' := 2 * w) (d := 0) (d' := 0) le_rfl (by simp)
    rw [add_zero] at this
    exact (Nat.le_mul_of_pos_right _ (Cl_row hr _)).trans this
  calc _ ≤ (2 * (m + 1) ^ 3 * N) ^ 2 ^ (k + 1) := Nat.pow_le_pow_left h3 _
    _ = (2 * (m + 1) ^ 3) ^ 2 ^ (k + 1) * N ^ 2 ^ (k + 1) := mul_pow _ _ _
    _ ≤ _ := Nat.mul_le_mul_left _ (h5.trans h6)

/-- back to the fixed pieces -/
theorem Cl_fixed {n w H : ℕ} : ∃ S ⊆ FA n, (Cl n w H 0).ncard ≤ (2 * H + 1) * S.card ∧ ∀ P ∈ S, width P ≤ w ∧ height P ≤ 2 * H + 1 ∧ ∃ p ∈ P, ∃ q ∈ P, (w : ℤ) - 1 = p.1 - q.1 := by
  classical
  let S := (FA n).filter fun P => width P ≤ w ∧ height P ≤ 2 * H + 1 ∧ ∃ p ∈ P, ∃ q ∈ P, (w : ℤ) - 1 = p.1 - q.1
  refine ⟨S, filter_subset _ _, ?_, fun P hP => (mem_filter.1 hP).2⟩
  have hex : ∀ P ∈ Cl n w H 0, ∃ x : ℤ × Finset Cell, x ∈ Icc (-(H : ℤ)) H ×ˢ S ∧ P = GS.tr (0, x.1) x.2 := fun P hP => by
    obtain ⟨p1, p2, p3, p4, p5⟩ := hP
    obtain ⟨c, hc, hmin⟩ := P.exists_min_image Prod.snd p2.1
    refine ⟨(c.2, GS.tr (0, -c.2) P), mem_product.2 ⟨?_, mem_filter.2 ⟨mem_FA.2 ⟨⟨by rw [GS.tr_card, p1], tr_con p2 _⟩, fun p hp => ?_, ⟨(0, -c.2), ?_, rfl⟩, (c.1, 0), ?_, rfl⟩, ?_, ?_, ((w : ℤ) - 1, -c.2), ?_, (0, -c.2), ?_, by simp⟩⟩, ?_⟩
    · have := abs_le.1 (p3 c hc).2.2; rw [mem_Icc]; exact this
    · rw [GS.mem_tr] at hp; have a1 := p3 _ hp; have a2 := hmin _ hp
      simp only [Prod.fst_sub, Prod.snd_sub] at a1 a2; omega
    · rw [GS.mem_tr, sub_self]; exact p4
    · rw [GS.mem_tr]; simpa using hc
    · refine (width_box (a := 0) (b := w) fun p hp => ?_).trans (by omega)
      rw [GS.mem_tr] at hp; have a1 := p3 _ hp; simp only [Prod.fst_sub] at a1; omega
    · refine (height_box (a := -H - c.2) (b := H - c.2 + 1) fun p hp => ?_).trans (by omega)
      rw [GS.mem_tr] at hp; have a1 := abs_le.1 (p3 _ hp).2.2; simp only [Prod.snd_sub] at a1; omega
    · rw [GS.mem_tr]; simpa using p5
    · rw [GS.mem_tr, sub_self]; exact p4
    · simp only; rw [GS.tr_tr]; ext p; rw [GS.mem_tr]
      have : p - ((0, -c.2) + (0, c.2) : Cell) = p := by ext <;> simp
      rw [this]
  have h1 : (Cl n w H 0).ncard ≤ ((Icc (-(H : ℤ)) H ×ˢ S).image fun x => GS.tr (0, x.1) x.2).card := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard (fun P hP => by obtain ⟨x, hx, rfl⟩ := hex P hP; exact mem_coe.2 (mem_image_of_mem _ hx)) (finite_toSet _)
  refine h1.trans (card_image_le.trans ?_)
  rw [card_product, Int.card_Icc]; exact Nat.mul_le_mul_right _ (by omega)

end Fences.LS

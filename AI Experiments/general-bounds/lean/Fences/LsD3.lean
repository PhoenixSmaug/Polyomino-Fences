import Fences.LsD2

/-! Rings of eight cells: exchange of patterns (for the pattern lemma [Lemma 21.3]) -/

namespace Fences.LS
open Finset GS

/-- the eight neighbours -/
def rg (x : Cell) : Finset Cell := {x + (1, 0), x + (1, 1), x + (0, 1), x + (-1, 1), x + (-1, 0), x + (-1, -1), x + (0, -1), x + (1, -1)}
theorem mem_rg {x p : Cell} : p ∈ rg x ↔ Adj8 x p := by
  unfold rg Adj8
  simp only [mem_insert, mem_singleton, Prod.ext_iff, ne_eq, abs_le, Prod.fst_add, Prod.snd_add]; omega
theorem rg_card (x : Cell) : (rg x).card ≤ 8 := by
  have e : rg x = ({(1, 0), (1, 1), (0, 1), (-1, 1), (-1, 0), (-1, -1), (0, -1), (1, -1)} : Finset Cell).image (x + ·) := by simp [rg, image_insert]
  rw [e]; exact card_image_le.trans (by decide)
theorem adj8_symm {p q : Cell} (h : Adj8 p q) : Adj8 q p := by unfold Adj8 at *; rw [abs_le, abs_le] at *; exact ⟨h.1.symm, by omega, by omega⟩
theorem adj8_of {p q : Cell} (h : Adj4 p q) : Adj8 p q := by
  rw [adj_iff] at h; unfold Adj8; rw [abs_le, abs_le, ne_eq, Prod.ext_iff]; omega

/-- the ring is connected -/
theorem rg_all {x : Cell} {φ : Cell → Prop} (h : ∀ p ∈ rg x, ∀ q ∈ rg x, Adj4 p q → φ p → φ q) {p : Cell} (hp : p ∈ rg x) (h0 : φ p) : ∀ q ∈ rg x, φ q := by
  have st : ∀ u v : Cell, x + u ∈ rg x → x + v ∈ rg x → Adj4 u v → (φ (x + u) ↔ φ (x + v)) := fun u v hu hv huv => by
    have e : Adj4 (x + u) (x + v) := by rw [adj_iff] at huv ⊢; simp only [Prod.fst_add, Prod.snd_add]; omega
    exact ⟨h _ hu _ hv e, h _ hv _ hu (adj_symm e)⟩
  have h1 := st (1, 0) (1, 1) (by simp [rg]) (by simp [rg]) (by rw [adj_iff]; simp)
  have h2 := st (1, 1) (0, 1) (by simp [rg]) (by simp [rg]) (by rw [adj_iff]; simp)
  have h3 := st (0, 1) (-1, 1) (by simp [rg]) (by simp [rg]) (by rw [adj_iff]; simp)
  have h4 := st (-1, 1) (-1, 0) (by simp [rg]) (by simp [rg]) (by rw [adj_iff]; simp)
  have h5 := st (-1, 0) (-1, -1) (by simp [rg]) (by simp [rg]) (by rw [adj_iff]; simp)
  have h6 := st (-1, -1) (0, -1) (by simp [rg]) (by simp [rg]) (by rw [adj_iff]; simp)
  have h7 := st (0, -1) (1, -1) (by simp [rg]) (by simp [rg]) (by rw [adj_iff]; simp)
  have c2 := h1.trans h2; have c3 := c2.trans h3; have c4 := c3.trans h4; have c5 := c4.trans h5; have c6 := c5.trans h6; have c7 := c6.trans h7
  clear h st h2 h3 h4 h5 h6 h7
  have a : φ (x + (1, 0)) := by
    simp only [rg, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [h0, h1.2 h0, c2.2 h0, c3.2 h0, c4.2 h0, c5.2 h0, c6.2 h0, c7.2 h0]
  intro q hq
  simp only [rg, mem_insert, mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [a, h1.1 a, c2.1 a, c3.1 a, c4.1 a, c5.1 a, c6.1 a, c7.1 a]

def Sep (X : Finset Cell) : Prop := ∀ x ∈ X, ∀ y ∈ X, |x.1 - y.1| ≤ 2 → |x.2 - y.2| ≤ 2 → x = y

/-- the exchange: the rings around the cells of `X` are added; the cells of `X` are removed (`r = true`) or not -/
def md (r : Bool) (P X : Finset Cell) : Finset Cell := (P ∪ X.biUnion rg) \ (if r then X else ∅)
theorem mem_md {r : Bool} {P X : Finset Cell} {p : Cell} : p ∈ md r P X ↔ (p ∈ P ∨ ∃ x ∈ X, p ∈ rg x) ∧ (r = true → p ∉ X) := by
  unfold md; cases r <;> simp

theorem sep_rg {X : Finset Cell} (hX : Sep X) {x y p : Cell} (hx : x ∈ X) (hy : y ∈ X) (hp : p ∈ rg x) (h : p = y ∨ p ∈ rg y) : x = y := by
  rw [mem_rg] at hp
  refine hX x hx y hy ?_ ?_ <;> rcases h with rfl | h <;> (try rw [mem_rg] at h) <;> unfold Adj8 at * <;> rw [abs_le] at * <;> simp only [abs_le] at * <;> omega

theorem rg_md {r : Bool} {P X : Finset Cell} (hX : Sep X) {x p : Cell} (hx : x ∈ X) (hp : p ∈ rg x) : p ∈ md r P X := by
  refine mem_md.2 ⟨Or.inr ⟨x, hx, hp⟩, fun _ h => ?_⟩
  have := sep_rg hX hx h hp (Or.inl rfl)
  subst this; rw [mem_rg] at hp; exact hp.1 rfl

theorem md_con (r : Bool) {P X : Finset Cell} (hP : Connected Adj4 P) {c : Cell} (hc : c ∈ P) (hcX : c ∉ X) (hXP : X ⊆ P) (hX : Sep X) :
    Connected Adj4 (md r P X) ∧ c ∈ md r P X := by
  have hcm : c ∈ md r P X := mem_md.2 ⟨Or.inl hc, fun _ => hcX⟩
  refine ⟨con_of hcm fun φ h0 hs => ?_, hcm⟩
  have mP : ∀ p ∈ P, p ∉ X → p ∈ md r P X := fun p hp h => mem_md.2 ⟨Or.inl hp, fun _ => h⟩
  have ring : ∀ x ∈ X, ∀ p ∈ rg x, φ p → ∀ q ∈ rg x, φ q := fun x hx p hp h => rg_all (fun p hp q hq => hs p (rg_md hX hx hp) q (rg_md hX hx hq)) hp h
  have key : ∀ p ∈ P, (p ∉ X → φ p) ∧ (p ∈ X → ∀ q ∈ rg p, φ q) := by
    refine con_ind (φ := fun p => (p ∉ X → φ p) ∧ (p ∈ X → ∀ q ∈ rg p, φ q)) hP hc ⟨fun _ => h0, fun h => absurd h hcX⟩ fun p hp q hq hpq h => ?_
    have h8 := adj8_of hpq
    refine ⟨fun hqX => ?_, fun hqX => ?_⟩
    · by_cases hpX : p ∈ X
      · exact h.2 hpX q (mem_rg.2 h8)
      · exact hs p (mP p hp hpX) q (mP q hq hqX) hpq (h.1 hpX)
    · by_cases hpX : p ∈ X
      · exact absurd (sep_rg hX hpX hqX (mem_rg.2 h8) (Or.inl rfl)) h8.1
      · exact ring q hqX p (mem_rg.2 (adj8_symm h8)) (h.1 hpX)
  intro p hp
  obtain ⟨h1, h2⟩ := mem_md.1 hp
  by_cases hpX : p ∈ X
  · have hq : p + (1, 0) ∈ rg p := by simp [rg]
    exact hs _ (rg_md hX hpX hq) p hp (by rw [adj_iff]; simp) ((key p (hXP hpX)).2 hpX _ hq)
  · rcases h1 with h1 | ⟨x, hx, h1⟩
    · exact (key p h1).1 hpX
    · exact (key x (hXP hx)).2 hx p h1

/-! ### special cells: holes (`true`) and full cells (`false`) -/

def Sp (r : Bool) (Q : Finset Cell) (x : Cell) : Prop := (x ∈ Q ↔ r = false) ∧ ∀ y, Adj8 x y → y ∈ Q
open Classical in
noncomputable def SpF (r : Bool) (Q : Finset Cell) : Finset Cell := (Q.image (· - (1, 0))).filter (Sp r Q)
theorem mem_SpF {r : Bool} {Q : Finset Cell} {x : Cell} : x ∈ SpF r Q ↔ Sp r Q x := by
  classical
  unfold SpF; rw [mem_filter, and_iff_right_iff_imp]
  intro h
  exact mem_image.2 ⟨x + (1, 0), h.2 _ (mem_rg.1 (by simp [rg])), by simp⟩
theorem sp_true {P : Finset Cell} {x : Cell} : Sp true P x ↔ IsHole P x := by unfold Sp IsHole; simp
theorem sp_false {P : Finset Cell} {x : Cell} : Sp false P x ↔ IsFull P x := by unfold Sp IsFull; simp
theorem HH_eq (P : Finset Cell) : HH P = (SpF true P).card := by
  unfold HH; rw [← Set.ncard_coe_finset]; congr 1; ext x; rw [mem_coe, mem_SpF, sp_true]; rfl
theorem FF_eq (P : Finset Cell) : FF P = (SpF false P).card := by
  unfold FF; rw [← Set.ncard_coe_finset]; congr 1; ext x; rw [mem_coe, mem_SpF, sp_false]; rfl
theorem SpF_le (r : Bool) (P : Finset Cell) : (SpF r P).card ≤ P.card := by
  classical
  exact (card_filter_le _ _).trans card_image_le

/-- the cells at distance at most 2 -/
def bx (x : Cell) : Finset Cell := Icc (x.1 - 2) (x.1 + 2) ×ˢ Icc (x.2 - 2) (x.2 + 2)
theorem bx_card (x : Cell) : (bx x).card = 25 := by
  unfold bx; rw [card_product, Int.card_Icc, Int.card_Icc, show x.1 + 2 + 1 - (x.1 - 2) = 5 by ring, show x.2 + 2 + 1 - (x.2 - 2) = 5 by ring]; rfl
theorem mem_bx {x y : Cell} : y ∈ bx x ↔ |x.1 - y.1| ≤ 2 ∧ |x.2 - y.2| ≤ 2 := by
  unfold bx; rw [mem_product, mem_Icc, mem_Icc, abs_le, abs_le]; omega

theorem md_sp (r : Bool) {P X : Finset Cell} (hXP : X ⊆ P) (hX : Sep X) : X ⊆ SpF r (md r P X) ∧ SpF r (md r P X) ⊆ SpF r P ∪ X.biUnion bx := by
  constructor
  · intro x hx
    refine mem_SpF.2 ⟨?_, fun y hy => rg_md hX hx (mem_rg.2 hy)⟩
    cases r
    · simp only [iff_true]; exact mem_md.2 ⟨Or.inl (hXP hx), by simp⟩
    · simp only [Bool.true_eq_false, iff_false]; exact fun h => (mem_md.1 h).2 rfl hx
  · intro y hy
    by_contra h
    simp only [mem_union, mem_biUnion, not_or, not_exists, not_and] at h
    obtain ⟨h1, h2⟩ := h
    -- cells near `y` are unchanged
    have key : ∀ z, |y.1 - z.1| ≤ 1 → |y.2 - z.2| ≤ 1 → (z ∈ md r P X ↔ z ∈ P) := fun z z1 z2 => by
      have n1 : z ∉ X := fun hz => h2 z hz (mem_bx.2 (by simp only [abs_le] at *; omega))
      have n2 : ∀ x ∈ X, z ∉ rg x := fun x hx hz => h2 x hx (mem_bx.2 (by rw [mem_rg] at hz; unfold Adj8 at hz; simp only [abs_le] at *; omega))
      rw [mem_md]; constructor
      · rintro ⟨h | ⟨x, hx, h⟩, -⟩
        · exact h
        · exact absurd h (n2 x hx)
      · exact fun h => ⟨Or.inl h, fun _ => n1⟩
    have hs := mem_SpF.1 hy
    refine h1 (mem_SpF.2 ⟨by rw [← key y (by simp) (by simp)]; exact hs.1, fun z hz => (key z hz.2.1 hz.2.2).1 (hs.2 z hz)⟩)

theorem md_card (r : Bool) (P X : Finset Cell) : (md r P X).card ≤ P.card + 8 * X.card := by
  unfold md
  refine (card_le_card sdiff_subset).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  rw [mul_comm]; exact card_biUnion_le_card_mul _ _ _ fun x _ => rg_card x

theorem md_rec (r : Bool) {P X : Finset Cell} (hXP : X ⊆ P) : P = (md r P X \ (md r P X \ P)) ∪ X := by
  ext p; simp only [mem_union, mem_sdiff, mem_md]
  constructor
  · intro h; by_cases hp : p ∈ X
    · exact Or.inr hp
    · exact Or.inl ⟨⟨Or.inl h, fun _ => hp⟩, fun h' => h'.2 h⟩
  · rintro (⟨h, h'⟩ | h)
    · by_contra hp; exact h' ⟨h, hp⟩
    · exact hXP h
theorem md_diff (r : Bool) (P X : Finset Cell) : md r P X \ P ⊆ X.biUnion rg := by
  intro p hp
  obtain ⟨h1, h2⟩ := mem_sdiff.1 hp
  obtain ⟨x, hx, h⟩ := (mem_md.1 h1).1.resolve_left h2
  exact mem_biUnion.2 ⟨x, hx, h⟩

/-- a separated subset without the origin -/
theorem sep_ex (P : Finset Cell) : ∃ Y ⊆ P.erase 0, Sep Y ∧ P.card ≤ 25 * Y.card + 1 := by
  classical
  obtain ⟨Y, hY, hmax⟩ := ((P.erase 0).powerset.filter Sep).exists_max_image card ⟨∅, by simp [Sep]⟩
  rw [mem_filter, mem_powerset] at hY
  refine ⟨Y, hY.1, hY.2, ?_⟩
  have h : P.erase 0 ⊆ Y.biUnion bx := by
    intro p hp
    by_contra h
    have h' : ∀ y ∈ Y, p ∉ bx y := fun y hy hp => h (mem_biUnion.2 ⟨y, hy, hp⟩)
    have hpY : p ∉ Y := fun hp => h' p hp (mem_bx.2 (by simp))
    have h3 := hmax (insert p Y) (mem_filter.2 ⟨mem_powerset.2 (insert_subset hp hY.1), fun x hx y hy h1 h2 => by
      rcases mem_insert.1 hx with rfl | hx' <;> rcases mem_insert.1 hy with rfl | hy'
      · rfl
      · exact absurd (mem_bx.2 ⟨by rwa [abs_sub_comm], by rwa [abs_sub_comm]⟩) (h' y hy')
      · exact absurd (mem_bx.2 ⟨h1, h2⟩) (h' x hx')
      · exact hY.2 x hx' y hy' h1 h2⟩)
    rw [card_insert_of_notMem hpY] at h3; omega
  have h1 := (card_le_card h).trans (card_biUnion_le_card_mul _ _ 25 fun x _ => (bx_card x).le)
  have h2 := pred_card_le_card_erase (s := P) (a := 0)
  omega

/-- connected sets that contain the origin -/
noncomputable def C0 (n : ℕ) : Finset (Finset Cell) := (con_finite n).toFinset
theorem mem_C0 {n : ℕ} {P : Finset Cell} : P ∈ C0 n ↔ Connected Adj4 P ∧ (0, 0) ∈ P ∧ P.card = n := by unfold C0; simp
theorem C0_card (n : ℕ) : (C0 n).card ≤ n * a n := by
  classical
  have : ((AS n).biUnion fun Q => Q.image fun c => (Q, c)).card ≤ (AS n).card * n :=
    card_biUnion_le_card_mul _ _ _ fun Q hQ => card_image_le.trans (mem_AS.1 hQ).2.le
  rw [AS_card, mul_comm] at this
  refine le_trans ?_ this
  refine card_le_card_of_injOn (fun P => (nf P, -bt P)) ?_ ?_
  · intro P hP
    obtain ⟨h1, h2, h3⟩ := mem_C0.1 hP
    simp only [coe_biUnion, Set.mem_iUnion, mem_coe, mem_image]
    refine ⟨nf P, mem_AS.2 ⟨nf_an h1, by rw [nf_card, h3]⟩, -bt P, ?_, rfl⟩
    refine GS.mem_tr.2 ?_
    rw [sub_self]; exact h2
  · intro P _ Q _ h
    simp only [Prod.mk.injEq, neg_inj] at h
    rw [← GS.tr_nf P, ← GS.tr_nf Q, h.1, h.2]

/-- the double count -/
theorem md_count (r : Bool) (n k m : ℕ) (hm : 25 * m + 1 ≤ n) (B : Finset (Finset Cell)) (hB : ∀ P ∈ B, P ∈ AS n ∧ (SpF r P).card ≤ k) :
    B.card * m.choose k ≤ (∑ j ∈ range (n + 8 * k + 1), j * a j) * 2 ^ (34 * k) := by
  classical
  choose Y hY1 hY2 hY3 using sep_ex
  let T : Finset ((Finset Cell × Finset Cell) × Finset Cell) :=
    ((range (n + 8 * k + 1)).biUnion C0).biUnion fun Q => if (SpF r Q).card ≤ 26 * k then (powersetCard k (SpF r Q)).biUnion fun X => (X.biUnion rg).powerset.image fun D => ((Q, X), D) else ∅
  have hT : T.card ≤ (∑ j ∈ range (n + 8 * k + 1), j * a j) * 2 ^ (34 * k) := by
    refine (card_biUnion_le_card_mul _ _ (2 ^ (34 * k)) fun Q _ => ?_).trans (Nat.mul_le_mul_right _ (card_biUnion_le.trans (sum_le_sum fun j _ => C0_card j)))
    split_ifs with h
    · refine (card_biUnion_le_card_mul _ _ (2 ^ (8 * k)) fun X hX => card_image_le.trans ?_).trans ?_
      · rw [card_powerset]
        refine Nat.pow_le_pow_right (by norm_num) ((card_biUnion_le_card_mul _ _ 8 fun x _ => rg_card x).trans ?_)
        rw [(mem_powersetCard.1 hX).2, mul_comm]
      · have : (powersetCard k (SpF r Q)).card ≤ 2 ^ (26 * k) := by
          rw [card_powersetCard]; exact (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) h)
        rw [show 34 * k = 26 * k + 8 * k by ring, pow_add]; exact Nat.mul_le_mul_right _ this
    · simp
  refine le_trans ?_ hT
  have h1 : B.card * m.choose k ≤ (B.sigma fun P => powersetCard k (Y P)).card := by
    rw [card_sigma, ← smul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun P hP => ?_
    rw [card_powersetCard]
    refine Nat.choose_le_choose _ ?_
    have := hY3 P; rw [(mem_AS.1 (hB P hP).1).2] at this; omega
  refine h1.trans (card_le_card_of_injOn (fun x => ((md r x.1 x.2, x.2), md r x.1 x.2 \ x.1)) ?_ ?_)
  · rintro ⟨P, X⟩ hx
    obtain ⟨hP, hX⟩ := mem_sigma.1 (mem_coe.1 hx)
    obtain ⟨hXY, hXk⟩ := mem_powersetCard.1 hX
    simp only at hP hXY hXk
    obtain ⟨hPA, hPk⟩ := hB P hP
    obtain ⟨hPc, hPn⟩ := mem_AS.1 hPA
    have hXP : X ⊆ P := (hXY.trans (hY1 P)).trans (erase_subset _ _)
    have hXS : Sep X := fun x hx y hy => hY2 P x (hXY hx) y (hXY hy)
    have h0X : (0 : Cell) ∉ X := fun h => by have := hY1 P (hXY h); simp at this
    have hc := md_con r hPc.1 hPc.2.1 h0X hXP hXS
    have hs := md_sp r hXP hXS
    have hsc : (SpF r (md r P X)).card ≤ 26 * k := by
      refine (card_le_card hs.2).trans ((card_union_le _ _).trans ?_)
      have := card_biUnion_le_card_mul X bx 25 fun x _ => (bx_card x).le
      rw [hXk] at this; omega
    have hcard := md_card r P X
    rw [hPn, hXk] at hcard
    refine mem_coe.2 (mem_biUnion.2 ⟨md r P X, mem_biUnion.2 ⟨(md r P X).card, mem_range.2 (by omega), mem_C0.2 ⟨hc.1, hc.2, rfl⟩⟩, ?_⟩)
    rw [ite_eq_left hsc]
    exact mem_biUnion.2 ⟨X, mem_powersetCard.2 ⟨hs.1, hXk⟩, mem_image.2 ⟨_, mem_powerset.2 (md_diff r P X), rfl⟩⟩
  · rintro ⟨P, X⟩ hx ⟨P', X'⟩ hx' h
    have sub : ∀ P X, (⟨P, X⟩ : (_ : Finset Cell) × Finset Cell) ∈ B.sigma (fun P => powersetCard k (Y P)) → X ⊆ P := fun P X h =>
      ((mem_powersetCard.1 (mem_sigma.1 h).2).1.trans (hY1 P)).trans (erase_subset _ _)
    simp only [Prod.mk.injEq] at h
    obtain ⟨⟨h1, rfl⟩, h2⟩ := h
    have e1 := md_rec r (sub _ _ (mem_coe.1 hx)); have e2 := md_rec r (sub _ _ (mem_coe.1 hx'))
    rw [h2, h1, ← e2] at e1
    rw [e1]

end Fences.LS

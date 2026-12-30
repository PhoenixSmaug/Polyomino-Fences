import Fences.GrE

/-!
# The size of the pockets
-/

namespace Fences
open Finset

/-- a connected set of `m` cells meets at most `m + 1` rows and columns -/
theorem rows_cols {X : Finset Cell} (hX : Connected Adj4 X) : (X.image Prod.fst).card + (X.image Prod.snd).card ≤ X.card + 1 := by
  classical
  have key : ∀ m, m + 1 ≤ X.card → ∃ Y ⊆ X, Y.card = m + 1 ∧ (Y.image Prod.fst).card + (Y.image Prod.snd).card ≤ m + 2 := by
    intro m
    induction m with
    | zero =>
      intro _; obtain ⟨x, hx⟩ := hX.1
      exact ⟨{x}, by simpa using hx, by simp, by simp⟩
    | succ m ih =>
      intro hm
      obtain ⟨Y, h1, h2, h3⟩ := ih (by omega)
      have : ∃ a ∈ Y, ∃ b ∈ X, Adj4 a b ∧ b ∉ Y := by
        by_contra hcon; push Not at hcon
        obtain ⟨y, hy⟩ : Y.Nonempty := by rw [← Finset.card_pos]; omega
        have := Finset.card_le_card (fun b hb => conn_subset hX (h1 hy) hy hcon b hb : X ⊆ Y)
        omega
      obtain ⟨p, hp, b, hb, hab, hbY⟩ := this
      refine ⟨insert b Y, insert_subset hb h1, by rw [card_insert_of_notMem hbY, h2], ?_⟩
      rw [image_insert, image_insert]
      have i1 := card_insert_le b.1 (Y.image Prod.fst)
      have i2 := card_insert_le b.2 (Y.image Prod.snd)
      have hor : b.1 = p.1 ∨ b.2 = p.2 := by rcases adj4_iff.mp hab with rfl | rfl | rfl | rfl <;> simp
      rcases hor with e | e
      · rw [insert_eq_of_mem (show b.1 ∈ Y.image Prod.fst from mem_image.mpr ⟨p, hp, e.symm⟩)]; omega
      · rw [insert_eq_of_mem (show b.2 ∈ Y.image Prod.snd from mem_image.mpr ⟨p, hp, e.symm⟩)]; omega
  have hpos := Finset.card_pos.mpr hX.1
  obtain ⟨Y, h1, h2, h3⟩ := key (X.card - 1) (by omega)
  rw [Finset.eq_of_subset_of_card_le h1 (by omega)] at h3; omega

theorem holes_card {X : Finset Cell} {n : ℕ} (hX : Connected Adj4 X) (hc : X.card = 2 * n) : (holes X).ncard ≤ n ^ 2 := by
  have h1 := rows_cols hX
  have h2 := Set.ncard_le_ncard (holes_sub X) (Finset.finite_toSet _)
  have h3 : X ⊆ X.image Prod.fst ×ˢ X.image Prod.snd := fun c hc => mem_product.mpr ⟨mem_image_of_mem _ hc, mem_image_of_mem _ hc⟩
  rw [Set.ncard_coe_finset, card_sdiff_of_subset h3, card_product, hc] at h2
  rw [hc] at h1
  generalize (X.image Prod.fst).card = x at *
  generalize (X.image Prod.snd).card = y at *
  have h4 : x * y ≤ n ^ 2 + n := by
    have : (x : ℤ) * y ≤ (n : ℤ) ^ 2 + n := by
      have e : (x : ℤ) + y ≤ 2 * n + 1 := by exact_mod_cast h1
      have h0 : (0 : ℤ) ≤ x + y := by positivity
      have : 4 * ((x : ℤ) * y) ≤ (2 * n + 1) ^ 2 := by nlinarith [sq_nonneg ((x : ℤ) - y)]
      have : 4 * ((x : ℤ) * y) ≤ 4 * ((n : ℤ) ^ 2 + n) + 1 := by linarith [this, show ((2 : ℤ) * n + 1) ^ 2 = 4 * ((n : ℤ) ^ 2 + n) + 1 by ring]
      omega
    exact_mod_cast this
  omega

/-! ### The outer boundary is one orbit -/

theorem Bd_finite (A : Finset Cell) : {d | Bd A d}.Finite := by
  classical
  refine (Finset.finite_toSet ((A ×ˢ univ).image fun e : Cell × Fin 4 => ((e.1 - quad 0 (e.2 + 3), e.2) : Dart))).subset fun d hd => ?_
  rw [Finset.mem_coe, mem_image]
  refine ⟨(rc d, d.2), mem_product.mpr ⟨hd.1, mem_univ _⟩, Prod.ext ?_ rfl⟩
  obtain ⟨⟨x, y⟩, h⟩ := d
  fin_cases h <;> simp [rc, quad]

theorem outer_orbit {A : Finset Cell} (hA : Connected Adj4 A) {e : Dart} (he : Bd A e) (ho : lc e ∉ holes A) :
    ∀ d, Bd A d → lc d ∉ holes A → ∃ j, It A e j = d := by
  classical
  have hex : ∃ m, 1 ≤ m ∧ It A e m = e := by
    have : ¬ Function.Injective (It A e) := fun hi =>
      Set.infinite_of_injective_forall_mem hi (fun j => he.It j) (Bd_finite A)
    simp only [Function.Injective, not_forall] at this
    obtain ⟨i, j, h1, h2⟩ := this
    rcases lt_or_gt_of_ne h2 with h | h
    · exact ⟨j - i, by omega, It_inj_gr.It_cancel he _ i (by rw [Nat.sub_add_cancel h.le]; exact h1.symm)⟩
    · exact ⟨i - j, by omega, It_inj_gr.It_cancel he _ j (by rw [Nat.sub_add_cancel h.le]; exact h1)⟩
  obtain ⟨hm1, hm2⟩ := Nat.find_spec hex
  have hmin : ∀ j, 1 ≤ j → j < Nat.find hex → It A e j ≠ e := fun j h1 h2 h3 => Nat.find_min hex h2 ⟨h1, h3⟩
  generalize Nat.find hex = m at *
  have hinj : Set.InjOn (It A e) (Ico 0 m : Finset ℕ) := by
    have key : ∀ x y, x < y → y < m → It A e x ≠ It A e y := by
      intro x y h1 h2 h3
      exact hmin (y - x) (by omega) (by omega) (It_inj_gr.It_cancel he _ x (by rw [Nat.sub_add_cancel h1.le]; exact h3.symm))
    intro x hx y hy h
    simp only [coe_Ico, Set.mem_Ico] at hx hy
    rcases lt_trichotomy x y with hl | hl | hl
    · exact absurd h (key x y hl hy.2)
    · exact hl
    · exact absurd h.symm (key y x hl hx.2)
  let Z : Finset Dart := (Ico 0 m).image (It A e)
  have hZ : ∀ d, d ∈ Z ↔ ∃ j < m, It A e j = d := by intro d; simp [Z]
  have hcl : Closed Z.val := by
    intro f
    show ∑ d ∈ Z, (f (dest d) - f d.1) = 0
    rw [Finset.sum_image hinj, tele A e f (Nat.zero_le m), hm2, It_zero, sub_self]
  have hbd : ∀ d ∈ Z, Bd A d := by intro d hd; obtain ⟨j, _, rfl⟩ := (hZ d).mp hd; exact he.It j
  obtain ⟨p0, hp0⟩ := hA.1
  have hL : Loop A Z.val (Wn Z.val p0) := by
    refine ⟨hcl, Z.nodup, fun d hd => (hbd d hd).1, fun p hp => Wn_const hcl hA (fun d hd _ => (hbd d hd).2) p hp p0 hp0, ?_⟩
    intro d h1 h2 h3
    have hd : Bd A d := ⟨h1, h2⟩
    have hn : nxt A d = (dest d, d.2 + 3) := by unfold nxt nd; rw [ite_eq_left h3]
    rw [← hn, Finset.mem_val, Finset.mem_val, hZ, hZ]
    constructor
    · rintro ⟨j, hj, rfl⟩
      by_cases h : j + 1 = m
      · exact ⟨0, by omega, by rw [← It_succ, h, hm2]; rfl⟩
      · exact ⟨j + 1, by omega, It_succ _ _ _⟩
    · rintro ⟨j, hj, h⟩
      cases j with
      | zero =>
        refine ⟨m - 1, by omega, nxt_inj (he.It _) hd ?_⟩
        rw [← It_succ, Nat.sub_add_cancel hm1, hm2]; exact h
      | succ j => exact ⟨j, by omega, nxt_inj (he.It _) hd (by rw [← It_succ]; exact h)⟩
  -- outside, the crossing number is 0
  obtain ⟨B, _, hB⟩ := exists_bound Z.val
  have zero : ∀ c, c ∉ A → c ∉ holes A → Wn Z.val c = 0 := by
    intro c h1 h2
    by_contra h3
    have mem : ∀ x, x ∈ (box B).filter (fun x => x ∉ A ∧ Wn Z.val x ≠ 0) ↔ x ∉ A ∧ Wn Z.val x ≠ 0 := by
      intro x; rw [mem_filter, and_iff_right_iff_imp]
      intro h; by_contra hx; exact h.2 (Wn_far hcl hB hx)
    refine h2 (hole_of_closed (D := (box B).filter fun x => x ∉ A ∧ Wn Z.val x ≠ 0) (fun x hx => ((mem x).mp hx).1) ?_ ((mem c).mpr ⟨h1, h3⟩))
    intro x hx y hxy hy
    have := (mem x).mp hx
    exact (mem y).mpr ⟨hy, by rw [← hL.free8 hxy this.1 hy]; exact this.2⟩
  intro d hd hdo
  have j1 := hL.jump he.1 he.2
  have j2 := hL.jump hd.1 hd.2
  rw [zero _ he.2 ho, ite_eq_left (Finset.mem_val.mpr ((hZ e).mpr ⟨0, by omega, rfl⟩))] at j1
  rw [zero _ hd.2 hdo] at j2
  have : d ∈ Z := by
    by_contra h
    rw [ite_eq_right (fun h' => h (Finset.mem_val.mp h'))] at j2; omega
  obtain ⟨j, _, h⟩ := (hZ d).mp this
  exact ⟨j, h⟩

/-! ### One common edge -/

/-- if `e` is the only common edge, all free cells along the outer boundary of `A` belong to the same component -/
theorem one_side {A B R : Finset Cell} (hA : Connected Adj4 A) {e : Dart} (he : Bd A e) (ho : lc e ∉ holes A)
    (hone : ∀ d, rc d ∈ A → lc d ∈ B → d = e) (hR : IsRegion {A ∪ B} R) {d d' : Dart} (hd : Bd A d) (hdo : lc d ∉ holes A) (hdR : lc d ∈ R)
    (hd' : Bd A d') (hdo' : lc d' ∉ holes A) (hdB' : lc d' ∉ B) (heB : lc e ∈ B) : lc d' ∈ R := by
  have free : ∀ x ∈ R, x ∉ A ∪ B := fun x hx => by have := hR.free x hx; rwa [cover_single] at this
  -- positions between two returns to `e`
  have hstep : ∀ j, It A e j ≠ e → It A e (j + 1) ≠ e → (lc (It A e j) ∈ R ↔ lc (It A e (j + 1)) ∈ R) := by
    intro j h1 h2
    have b1 := he.It j; have b2 := he.It (j + 1)
    have f1 : lc (It A e j) ∉ A ∪ B := fun h => (mem_union.mp h).elim b1.2 fun h => h1 (hone _ b1.1 h)
    have f2 : lc (It A e (j + 1)) ∉ A ∪ B := fun h => (mem_union.mp h).elim b2.2 fun h => h2 (hone _ b2.1 h)
    have hq : lc (It A e j) = lc (It A e (j + 1)) ∨ Adj8 (lc (It A e j)) (lc (It A e (j + 1))) := by
      rw [It_succ, lc_nxt, lc_dest]; exact adj8_vertex' _ _ _
    rcases hq with h | h
    · rw [h]
    · exact ⟨fun hh => hR.maximal _ hh _ h (by rw [cover_single]; exact f2), fun hh => hR.maximal _ hh _ (adj8_symm h) (by rw [cover_single]; exact f1)⟩
  have all : ∀ j, It A e j ≠ e → (lc (It A e j) ∈ R ↔ lc (It A e 1) ∈ R) := by
    intro j
    induction j with
    | zero => exact fun h => absurd rfl h
    | succ j ih =>
      intro h
      by_cases h1 : It A e j = e
      · have : It A e (j + 1) = It A e 1 := by rw [It_succ, h1]; rfl
        rw [this]
      · rw [← hstep j h1 h]; exact ih h1
  have ne : ∀ x : Dart, lc x ∉ B → x ≠ e := by rintro x h rfl; exact h heB
  obtain ⟨j, rfl⟩ := outer_orbit hA he ho d hd hdo
  obtain ⟨j', rfl⟩ := outer_orbit hA he ho d' hd' hdo'
  exact (all j' (ne _ hdB')).mpr ((all j (ne _ fun h => free _ hdR (mem_union_right _ h))).mp hdR)

/-- a region of the union that is not a hole of `B` touches `A` -/
theorem touches {A B R : Finset Cell} (hone : ∀ d d' : Dart, rc d ∈ A → lc d ∈ B → rc d' ∈ A → lc d' ∈ B → d = d')
    (hR : IsRegion {A ∪ B} R) {c : Cell} (hc : c ∈ R) (hcB : c ∉ holes B) : ∃ d, rc d ∈ A ∧ lc d ∈ R := by
  have free : ∀ x ∈ R, x ∉ A ∪ B := fun x hx => by have := hR.free x hx; rwa [cover_single] at this
  by_contra hcon; push Not at hcon
  have no4 : ∀ x ∈ R, ∀ y ∈ A, ¬ Adj4 x y := by
    intro x hx y hy h
    obtain ⟨d, rfl, rfl⟩ := exists_dart h
    exact hcon d hy hx
  refine hcB (hole_of_closed (D := R) (fun x hx h => free x hx (mem_union_right _ h)) ?_ hc)
  intro x hx y hxy hy
  by_cases hyA : y ∈ A
  · exfalso
    rcases adj8_iff.mp hxy with h | ⟨v, q, rfl, rfl⟩
    · exact no4 x hx y hyA h
    have a1 := adj4_quad v q; have a2 := adj4_quad v (q + 1); have a3 := adj4_quad v (q + 2); have a4 := adj4_quad v (q + 3)
    rw [fin_a] at a2; rw [fin_b] at a3; rw [fin_c] at a4
    have mid : ∀ z, Adj4 (quad v q) z → Adj4 z (quad v (q + 2)) → z ∈ B := by
      intro z h1 h2
      by_contra hz
      by_cases hzA : z ∈ A
      · exact no4 _ hx _ hzA h1
      · exact no4 _ (hR.maximal _ hx _ (adj8_of_adj4 h1) (by rw [cover_single]; exact fun h => (mem_union.mp h).elim hzA hz)) _ hyA h2
    have b1 := mid _ a1 a2
    have b2 := mid _ (adj4_symm a4) (adj4_symm a3)
    obtain ⟨d, e1, e2⟩ := exists_dart (adj4_symm (adj4_symm a2))
    obtain ⟨d', e1', e2'⟩ := exists_dart (adj4_symm a3)
    have := hone d d' (by rw [e2]; exact hyA) (by rw [e1]; exact b1) (by rw [e2']; exact hyA) (by rw [e1']; exact b2)
    rw [← this, e1] at e1'
    have h1 := congrArg Prod.fst e1'; have h2 := congrArg Prod.snd e1'
    clear * - h1 h2
    fin_cases q <;> simp [quad] at h1 h2; omega
  · exact hR.maximal x hx y hxy (by rw [cover_single]; exact fun h => (mem_union.mp h).elim hyA hy)

theorem one_edge {A B : Finset Cell} (hA : Connected Adj4 A) (hB : Connected Adj4 B) {e : Dart}
    (he : Bd A e) (ho : lc e ∉ holes A) (he' : Bd B (rev e)) (ho' : lc (rev e) ∉ holes B)
    (hone : ∀ d d' : Dart, rc d ∈ A → lc d ∈ B → rc d' ∈ A → lc d' ∈ B → d = d') : pocket A B = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro c ⟨⟨R, hR, hc⟩, hcn⟩
  have hcA : c ∉ holes A := fun h => hcn (.inl h)
  have hcB : c ∉ holes B := fun h => hcn (.inr h)
  have free : ∀ x ∈ R, x ∉ A ∪ B := fun x hx => by have := hR.free x hx; rwa [cover_single] at this
  have heB : lc e ∈ B := by rw [← rc_rev]; exact he'.1
  have heA : lc (rev e) ∈ A := by rw [lc_rev]; exact he.1
  have hone' : ∀ d d' : Dart, rc d ∈ B → lc d ∈ A → rc d' ∈ B → lc d' ∈ A → d = d' := by
    intro d d' h1 h2 h3 h4
    have := hone (rev d) (rev d') (by rwa [rc_rev]) (by rwa [lc_rev]) (by rwa [rc_rev]) (by rwa [lc_rev])
    rw [← rev_rev d, this, rev_rev]
  have hR' : IsRegion {B ∪ A} R := by rw [union_comm]; exact hR
  -- a region in a hole of `A` everywhere
  have walk : ∀ X, X ⊆ A ∪ B → ∀ x ∈ R, x ∈ holes X → c ∈ holes X := by
    intro X hX x hx h
    have := hR.connected.2 x hx c hc
    clear hcA hcB hcn
    induction this with
    | refl => exact h
    | tail _ hs ih => exact hole_step (ih hs.1) hs.2.2 fun h' => free _ hs.2.1 (hX h')
  obtain ⟨d1, r1, l1⟩ := touches hone hR hc hcB
  obtain ⟨d2, r2, l2⟩ := touches hone' hR' hc hcA
  -- the top cell
  obtain ⟨x, hx, hmax⟩ := (A ∪ B).exists_max_image Prod.snd ⟨rc d1, mem_union_left _ r1⟩
  obtain ⟨d, e1, e2⟩ := exists_dart (show Adj4 (x.1, x.2 + 1) x by rw [adj4_iff]; simp)
  have up : ∀ X, X ⊆ A ∪ B → lc d ∉ holes X := by
    intro X hX h
    obtain ⟨y, h1, h2⟩ := hole_below h
    have := hmax _ (hX h2); rw [e1] at h1; simp only at this h1; omega
  have hf : lc d ∉ A ∪ B := fun h => by have := hmax _ h; rw [e1] at this; simp at this
  refine up (A ∪ B) subset_rfl ⟨R, hR, ?_⟩
  rcases mem_union.mp hx with hx | hx
  · exact one_side hA he ho (fun d h1 h2 => hone d e h1 h2 he.1 heB) hR ⟨r1, fun h => free _ l1 (mem_union_left _ h)⟩
      (fun h => hcA (walk A subset_union_left _ l1 h)) l1 ⟨by rw [e2]; exact hx, fun h => hf (mem_union_left _ h)⟩ (up A subset_union_left)
      (fun h => hf (mem_union_right _ h)) heB
  · exact one_side hB he' ho' (fun d h1 h2 => hone' d (rev e) h1 h2 he'.1 heA) hR' ⟨r2, fun h => free _ l2 (mem_union_right _ h)⟩
      (fun h => hcB (walk B subset_union_right _ l2 h)) l2 ⟨by rw [e2]; exact hx, fun h => hf (mem_union_right _ h)⟩ (up B subset_union_right)
      (fun h => hf (mem_union_left _ h)) heA

theorem connected_union {A B : Finset Cell} (hA : Connected Adj4 A) (hB : Connected Adj4 B) {e : Dart} (h1 : rc e ∈ A) (h2 : lc e ∈ B) :
    Connected Adj4 (A ∪ B) := by
  let rel : Cell → Cell → Prop := fun a b => a ∈ A ∪ B ∧ b ∈ A ∪ B ∧ Adj4 a b
  have rA : ∀ p ∈ A, ∀ q ∈ A, Relation.ReflTransGen rel p q := fun p hp q hq =>
    rtg_mono (fun a b h => ⟨mem_union_left _ h.1, mem_union_left _ h.2.1, h.2.2⟩) (hA.2 p hp q hq)
  have rB : ∀ p ∈ B, ∀ q ∈ B, Relation.ReflTransGen rel p q := fun p hp q hq =>
    rtg_mono (fun a b h => ⟨mem_union_right _ h.1, mem_union_right _ h.2.1, h.2.2⟩) (hB.2 p hp q hq)
  have all : ∀ q ∈ A ∪ B, Relation.ReflTransGen rel (rc e) q := by
    intro q hq
    rcases mem_union.mp hq with hq | hq
    · exact rA _ h1 _ hq
    · exact (rB _ h2 _ hq).head ⟨mem_union_left _ h1, mem_union_right _ h2, adj4_rl _⟩
  exact ⟨⟨_, mem_union_left _ h1⟩, fun p hp q hq => (rtg_symm (fun a b h => ⟨h.2.1, h.1, adj4_symm h.2.2⟩) (all p hp)).trans (all q hq)⟩

/-- **The size of the pockets.** -/
theorem pocket_statement_proof : PocketStatement := by
  intro n N P a k h i hi
  have h1 := h.piece i hi; have h2 := h.piece _ (h.lt i)
  have hb := h.bd hi (k i); have hl := h.lc_out hi
  refine ⟨pocket_finite _ _, ?_, fun hone => ?_⟩
  · refine (Set.ncard_le_ncard Set.sdiff_subset (holes_finite _)).trans (holes_card (connected_union h1.2 h2.2 hb.1 hl) ?_)
    rw [card_union_of_disjoint (h.disjoint i hi _ (h.lt i) (h.ne hi)), h1.1, h2.1]; ring
  · refine one_edge h1.2 h2.2 hb (by rw [hole_It (h.opt i hi).1.bd]; exact (h.opt i hi).2.2) ?_ ?_ fun d d' e1 e2 e3 e4 => hone d d' e1 e2 e3 e4
    · rw [h.link i hi]; exact (h.opt _ (h.lt i)).1.bd
    · rw [h.link i hi]; exact (h.opt _ (h.lt i)).2.2

end Fences

import Fences.Model

/-!
# A region from a closed walk

`region_of_orbit`: `P` = connected set of fence cells, `O` = orbit of a boundary dart of `P` under `nxt P` (`P` on the right, free cells
on the left). If the signed area of `O` is positive, the 8-connected component of free cells next to `O` is finite and its area is the
signed area of `O`. The proof uses the winding number `w` of `O`: it is constant on `P` and on every component of free cells.
-/

namespace Fences
open Finset

theorem cr_rev (d e : Dart) : cr d (lc e) - cr d (rc e) =
    (if d = e then 1 else 0) - (if d = rev e then 1 else 0) + (if e.2 = 1 ∨ e.2 = 3 then 0 else
      (if e.2 = 2 then 1 else -1) * ((if (dest d).2 = e.1.2 ∧ min e.1.1 (dest e).1 < (dest d).1 then 1 else 0) - (if d.1.2 = e.1.2 ∧ min e.1.1 (dest e).1 < d.1.1 then 1 else 0))) := by
  obtain ⟨⟨a, b⟩, h⟩ := d
  obtain ⟨⟨x, y⟩, k⟩ := e
  fin_cases h <;> fin_cases k <;> simp [cr, lc, rc, quad, dest, dir, rev] <;> split_ifs <;> omega

theorem grid_induct {J : Cell → Prop} (h : ∀ a b, Adj4 a b → J a → J b) {a : Cell} (ha : J a) (b : Cell) : J b := by
  have h1 : ∀ (n : ℕ) (x y : ℤ), J (x, y) → J (x + n, y) ∧ J (x - n, y) ∧ J (x, y + n) ∧ J (x, y - n) := by
    intro n x y h0
    induction n with
    | zero => simpa using h0
    | succ n ih =>
        obtain ⟨a1, a2, a3, a4⟩ := ih
        refine ⟨h _ _ ?_ a1, h _ _ ?_ a2, h _ _ ?_ a3, h _ _ ?_ a4⟩ <;> (unfold Adj4; simp only; push_cast) <;>
          first
          | (rw [show x + (n : ℤ) - (x + (n + 1)) = -1 by ring, sub_self]; norm_num)
          | (rw [show x - (n : ℤ) - (x - (n + 1)) = 1 by ring, sub_self]; norm_num)
          | (rw [show y + (n : ℤ) - (y + (n + 1)) = -1 by ring, sub_self]; norm_num)
          | (rw [show y - (n : ℤ) - (y - (n + 1)) = 1 by ring, sub_self]; norm_num)
  obtain ⟨x, y⟩ := a; obtain ⟨z, t⟩ := b
  have h2 : J (z, y) := by
    rcases le_total x z with hl | hl
    · have := (h1 (z - x).toNat x y ha).1; rwa [show x + ((z - x).toNat : ℤ) = z by omega] at this
    · have := (h1 (x - z).toNat x y ha).2.1; rwa [show x - ((x - z).toNat : ℤ) = z by omega] at this
  rcases le_total y t with hl | hl
  · have := (h1 (t - y).toNat z y h2).2.2.1; rwa [show y + ((t - y).toNat : ℤ) = t by omega] at this
  · have := (h1 (y - t).toNat z y h2).2.2.2; rwa [show y - ((y - t).toNat : ℤ) = t by omega] at this

/-- the edge between two neighbouring cells -/
theorem exists_dart {a b : Cell} (h : Adj4 a b) : ∃ d : Dart, lc d = a ∧ rc d = b := by
  obtain ⟨x, y⟩ := a; obtain ⟨z, t⟩ := b
  have := adj4_iff.mp h
  simp only [Prod.mk.injEq] at this
  rcases this with h | h | h | h
  all_goals first
    | (refine ⟨((x + 1, y), 1), ?_, ?_⟩ <;> simp [lc, rc, quad] <;> omega)
    | (refine ⟨((x, y + 1), 3), ?_, ?_⟩ <;> simp [lc, rc, quad] <;> omega)
    | (refine ⟨((x + 1, y + 1), 2), ?_, ?_⟩ <;> simp [lc, rc, quad] <;> omega)
    | (refine ⟨((x, y), 0), ?_, ?_⟩ <;> simp [lc, rc, quad] <;> omega)

theorem region_of_orbit {P : Finset Cell} (hP : Connected Adj4 P) {O : Finset Dart} (hbd : ∀ d ∈ O, Bd P d) (hcl : ∀ d ∈ O, nxt P d ∈ O)
    {z : Dart} (hz : z ∈ O) (horb : ∀ d ∈ O, ∃ j, It P z j = d) (hpos : 0 < ∑ d ∈ O, det d.1 (dest d)) :
    ∃ R : Finset Cell, (∀ p ∈ R, p ∉ P) ∧ Connected Adj8 R ∧ (∀ p ∈ R, ∀ q, Adj8 p q → q ∉ P → q ∈ R) ∧ 2 * (R.card : ℤ) = ∑ d ∈ O, det d.1 (dest d) := by
  classical
  have hinj : Set.InjOn (nxt P) O := fun a ha b hb h => nxt_inj (hbd a ha) (hbd b hb) h
  have himg : O.image (nxt P) = O :=
    Finset.eq_of_subset_of_card_le (by intro x hx; obtain ⟨a, ha, rfl⟩ := mem_image.mp hx; exact hcl a ha) (by rw [card_image_of_injOn hinj])
  have hback : ∀ d, Bd P d → nxt P d ∈ O → d ∈ O := by
    intro d hd h
    rw [← himg] at h
    obtain ⟨a, ha, e⟩ := mem_image.mp h
    rwa [← nxt_inj (hbd a ha) hd e]
  have cons : ∀ f : Cell → ℤ, ∑ d ∈ O, (f (dest d) - f d.1) = 0 := by
    intro f
    have h1 : ∑ d ∈ O, f (nxt P d).1 = ∑ d ∈ O, f d.1 := by
      conv_rhs => rw [← himg]
      rw [Finset.sum_image hinj]
    rw [Finset.sum_sub_distrib, ← h1]; exact sub_self _
  set w : Cell → ℤ := fun c => ∑ d ∈ O, cr d c with hw
  -- the change of the winding number at an edge
  have hD : ∀ e : Dart, w (lc e) - w (rc e) = (if e ∈ O then 1 else 0) - (if rev e ∈ O then 1 else 0) := by
    intro e
    simp only [hw]
    rw [← Finset.sum_sub_distrib]
    simp only [cr_rev]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    have : ∑ d ∈ O, (if e.2 = 1 ∨ e.2 = 3 then (0 : ℤ) else (if e.2 = 2 then 1 else -1) *
        ((if (dest d).2 = e.1.2 ∧ min e.1.1 (dest e).1 < (dest d).1 then 1 else 0) - (if d.1.2 = e.1.2 ∧ min e.1.1 (dest e).1 < d.1.1 then 1 else 0))) = 0 := by
      split_ifs
      · simp
      · rw [← Finset.mul_sum, cons fun c => if c.2 = e.1.2 ∧ min e.1.1 (dest e).1 < c.1 then 1 else 0, mul_zero]
      · rw [← Finset.mul_sum, cons fun c => if c.2 = e.1.2 ∧ min e.1.1 (dest e).1 < c.1 then 1 else 0, mul_zero]
    rw [this, add_zero]
  have nO : ∀ {e : Dart}, lc e ∈ P → e ∉ O := fun h h' => (hbd _ h').2 h
  have nO' : ∀ {e : Dart}, rc e ∉ P → e ∉ O := fun h h' => h (hbd _ h').1
  have eqP : ∀ a b, Adj4 a b → a ∈ P → b ∈ P → w a = w b := by
    intro a b h ha hb
    obtain ⟨e, rfl, rfl⟩ := exists_dart h
    have := hD e
    rw [ite_eq_right (nO ha), ite_eq_right (nO (by rw [lc_rev]; exact hb))] at this; omega
  have eqF4 : ∀ a b, Adj4 a b → a ∉ P → b ∉ P → w a = w b := by
    intro a b h ha hb
    obtain ⟨e, rfl, rfl⟩ := exists_dart h
    have := hD e
    rw [ite_eq_right (nO' hb), ite_eq_right (nO' (by rw [rc_rev]; exact ha))] at this; omega
  have eqF : ∀ a b, Adj8 a b → a ∉ P → b ∉ P → w a = w b := by
    intro a b h ha hb
    rcases adj8_iff.mp h with h | ⟨v, k, rfl, rfl⟩
    · exact eqF4 a b h ha hb
    · have a1 := adj4_quad v k; have a2 := adj4_quad v (k + 1)
      rw [fin_a] at a2
      by_cases h1 : quad v (k + 1) ∈ P
      · -- the walk passes from one edge of the cell to the other one
        let d : Dart := (v - dir (k + 3), k + 3)
        have hd : dest d = v := by simp [d, dest]
        have hl : lc d = quad v k := by rw [lc_dest, hd]; show quad v (k + 3 + 1) = _; rw [fin_c]
        have hr : rc d = quad v (k + 1) := by
          rw [rc_dest, hd]; show quad v (k + 3 + 2) = _; congr 1; clear * -; revert k; decide
        have hB : Bd P d := ⟨by rw [hr]; exact h1, by rw [hl]; exact ha⟩
        have hn : nxt P d = (v, k + 2) := by
          have e : k + 3 + 3 = k + 2 := fin_33 k
          unfold nxt nd; rw [hd]; show (v, if quad v (k + 3 + 3) ∉ P then k + 3 + 3 else _) = _
          rw [e, ite_eq_left hb]
        have hl2 : lc (nxt P d) = quad v (k + 2) := by rw [hn]; rfl
        have hr2 : rc (nxt P d) = quad v (k + 1) := by rw [hn]; show quad v (k + 2 + 3) = _; congr 1; clear * -; revert k; decide
        have e1 := hD d; have e2 := hD (nxt P d)
        rw [hl, hr] at e1; rw [hl2, hr2] at e2
        rw [ite_eq_right (nO' (by rw [rc_rev, hl]; exact ha) : rev d ∉ O)] at e1
        rw [ite_eq_right (nO' (by rw [rc_rev, hl2]; exact hb) : rev (nxt P d) ∉ O)] at e2
        by_cases hdO : d ∈ O
        · rw [ite_eq_left hdO] at e1; rw [ite_eq_left (hcl d hdO)] at e2; omega
        · rw [ite_eq_right hdO] at e1; rw [ite_eq_right (fun h => hdO (hback d hB h))] at e2; omega
      · exact (eqF4 _ _ a1 ha h1).trans (eqF4 _ _ a2 h1 hb)
  -- the component
  set c0 := lc z with hc0
  let Rch : Cell → Prop := Relation.ReflTransGen (fun a b => a ∉ P ∧ b ∉ P ∧ Adj8 a b) c0
  have hc0P : c0 ∉ P := (hbd z hz).2
  have rchF : ∀ c, Rch c → c ∉ P := by
    intro c h; cases h with
    | refl => exact hc0P
    | tail _ h => exact h.2.1
  have rchw : ∀ c, Rch c → w c = w c0 := by
    intro c h; induction h with
    | refl => rfl
    | tail _ h ih => rw [← ih]; exact (eqF _ _ h.2.2 h.1 h.2.1).symm
  have hOR : ∀ d ∈ O, Rch (lc d) := by
    intro d hd
    obtain ⟨j, rfl⟩ := horb d hd
    clear hd
    have hj : ∀ j, It P z j ∈ O := by
      intro j; induction j with
      | zero => exact hz
      | succ j ih => rw [It_succ]; exact hcl _ ih
    induction j with
    | zero => exact .refl
    | succ j ih =>
        have b1 := hbd _ (hj j); have b2 := hbd _ (hj (j + 1))
        by_cases e : lc (It P z j) = lc (It P z (j + 1))
        · rw [← e]; exact ih
        · refine ih.tail ⟨b1.2, b2.2, ?_⟩
          have h1 : lc (It P z (j + 1)) = quad (dest (It P z j)) (It P z (j + 1)).2 := by unfold lc; rw [It_start]
          rw [lc_dest] at e ⊢; rw [h1] at e ⊢
          generalize dest (It P z j) = v at *
          generalize (It P z j).2 + 1 = k at *; generalize (It P z (j + 1)).2 = k' at *
          refine ⟨e, ?_⟩
          clear * -
          obtain ⟨x, y⟩ := v
          fin_cases k <;> fin_cases k' <;> simp [quad]
  -- the three kinds of cells
  obtain ⟨p0, hp0⟩ := hP.1
  have wP : ∀ p ∈ P, w p = w p0 := by
    intro p hp
    have := hP.2 p0 hp0 p hp
    clear hp
    induction this with
    | refl => rfl
    | tail _ h ih => rw [← ih]; exact (eqP _ _ h.2.2 h.1 h.2.1).symm
  have hw0 : w c0 = w p0 + 1 := by
    have := hD z
    rw [ite_eq_left hz, ite_eq_right (nO (by rw [lc_rev]; exact (hbd z hz).1)), wP _ (hbd z hz).1] at this; rw [hc0]; omega
  have hJ : ∀ c, (c ∈ P ∧ w c = w p0) ∨ (c ∉ P ∧ Rch c ∧ w c = w p0 + 1) ∨ (c ∉ P ∧ ¬ Rch c ∧ w c = w p0) := by
    refine grid_induct ?_ (a := p0) (.inl ⟨hp0, rfl⟩)
    intro a b hab h
    by_cases hb : b ∈ P
    · exact .inl ⟨hb, wP b hb⟩
    right
    by_cases hbR : Rch b
    · exact .inl ⟨hb, hbR, by rw [rchw b hbR, hw0]⟩
    right
    refine ⟨hb, hbR, ?_⟩
    rcases h with ⟨ha, h⟩ | ⟨ha, haR, h⟩ | ⟨ha, haR, h⟩
    · obtain ⟨e, h1, h2⟩ := exists_dart (adj4_symm hab)
      have := hD e
      rw [h1, h2, ite_eq_right (fun he => hbR (by rw [← h1]; exact hOR e he)), ite_eq_right (nO' (by rw [rc_rev, h1]; exact hb)), h] at this; omega
    · exact absurd (haR.tail ⟨ha, hb, adj8_of_adj4 hab⟩) hbR
    · rw [← eqF4 a b hab ha hb]; exact h
  -- far away the winding number is 0
  obtain ⟨M, hM, hbox⟩ : ∃ M : ℤ, 0 < M ∧ ∀ d ∈ O, |d.1.1| < M ∧ |d.1.2| < M := by
    have : ∀ s : Finset Dart, ∃ M : ℤ, 0 < M ∧ ∀ d ∈ s, |d.1.1| < M ∧ |d.1.2| < M := by
      intro s; induction s using Finset.induction_on with
      | empty => exact ⟨1, one_pos, by simp⟩
      | insert a s _ ih =>
          obtain ⟨M, h1, h2⟩ := ih
          refine ⟨max M (max |a.1.1| |a.1.2| + 1), by omega, fun d hd => ?_⟩
          rcases mem_insert.mp hd with rfl | hd
          · omega
          · have := h2 d hd; omega
    exact this O
  have wfar : ∀ c : Cell, w c ≠ 0 → c ∈ box (M + 1) := by
    intro c hc
    have hr : ∀ x y : ℤ, (M ≤ x ∨ y < -M - 1 ∨ M < y) → w (x, y) = 0 := by
      intro x y h
      refine Finset.sum_eq_zero fun d hd => ?_
      have := hbox d hd; rw [abs_lt, abs_lt] at this
      unfold cr; split_ifs <;> simp only at * <;> omega
    have hl : ∀ x y : ℤ, x < -M - 1 → w (x, y) = 0 := by
      intro x y hx
      have up : ∀ y, w (x, y) = w (x, y + 1) := by
        intro y
        have := hD ((x + 1, y + 1), 2)
        have e1 : lc ((x + 1, y + 1), 2) = ((x, y) : Cell) := by simp [lc, quad]
        have e2 : rc ((x + 1, y + 1), 2) = ((x, y + 1) : Cell) := by simp [rc, quad]
        rw [e1, e2, ite_eq_right, ite_eq_right] at this
        · omega
        · intro h; have := (hbox _ h).1; rw [abs_lt] at this; simp only [rev, dest, dir] at this; simp at this; omega
        · intro h; have := (hbox _ h).1; rw [abs_lt] at this; simp only at this; omega
      have up2 : ∀ n : ℕ, w (x, y) = w (x, y + n) := by
        intro n; induction n with
        | zero => simp
        | succ n ih => rw [ih, up]; congr 2; push_cast; ring
      rw [up2 (M + 1 - y).toNat]; exact hr _ _ (by omega)
    by_contra hcb
    refine hc ?_
    obtain ⟨x, y⟩ := c
    by_cases h1 : x < -M - 1
    · exact hl x y h1
    · refine hr x y ?_
      by_contra h2; push Not at h2
      exact hcb (by simp only [box, mem_product, mem_Icc]; omega)
  have h00 : w (M + 5, 0) = 0 := by
    by_contra h
    have := wfar _ h
    simp only [box, mem_product, mem_Icc] at this; omega
  have hval : w p0 = 0 ∨ w p0 = -1 := by
    rcases hJ (M + 5, 0) with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> omega
  rcases hval with h0 | h0
  · -- the region
    refine ⟨(box (M + 1)).filter fun c => Rch c, ?_, ?_, ?_, ?_⟩
    all_goals
      have hmem : ∀ c, c ∈ (box (M + 1)).filter (fun c => Rch c) ↔ Rch c := by
        intro c; rw [mem_filter, and_iff_right_iff_imp]
        intro h; refine wfar c ?_; rw [rchw c h, hw0, h0]; norm_num
    · intro p hp; exact rchF p ((hmem p).mp hp)
    · have hc : ∀ c, Rch c → Relation.ReflTransGen (fun a b => a ∈ (box (M + 1)).filter (fun c => Rch c) ∧ b ∈ (box (M + 1)).filter (fun c => Rch c) ∧ Adj8 a b) c0 c := by
        intro c h
        induction h with
        | refl => exact .refl
        | @tail b c h1 h2 ih => exact ih.tail ⟨(hmem b).mpr h1, (hmem c).mpr (h1.tail h2), h2.2.2⟩
      refine ⟨⟨c0, (hmem c0).mpr .refl⟩, fun a ha b hb => ?_⟩
      exact (rtg_symm (fun a b h => ⟨h.2.1, h.1, adj8_symm h.2.2⟩) (hc a ((hmem a).mp ha))).trans (hc b ((hmem b).mp hb))
    · intro p hp q hpq hq
      have := (hmem p).mp hp
      exact (hmem q).mpr (this.tail ⟨rchF p this, hq, hpq⟩)
    · rw [← green _ O fun d => ?_]
      rw [hmem, hmem]
      constructor
      · intro hd; exact ⟨hOR d hd, fun h => rchF _ h (hbd d hd).1⟩
      · rintro ⟨h1, h2⟩
        have hrP : rc d ∈ P := by
          by_contra h
          refine h2 (h1.tail ⟨rchF _ h1, h, adj8_of_adj4 ?_⟩)
          rw [lc_dest, rc_dest]; have := adj4_quad (dest d) (d.2 + 1); rwa [fin_a] at this
        have := hD d
        rw [rchw _ h1, wP _ hrP, ite_eq_right (nO (by rw [lc_rev]; exact hrP) : rev d ∉ O), hw0] at this
        by_contra hd; rw [ite_eq_right hd] at this; omega
  · -- the walk goes around the outside: the signed area is negative
    exfalso
    let R' := (box (M + 1)).filter fun c => w c ≠ 0
    have hmem : ∀ c, c ∈ R' ↔ ¬ Rch c := by
      intro c; rw [mem_filter]
      constructor
      · rintro ⟨_, h⟩ hR; exact h (by rw [rchw c hR, hw0, h0]; norm_num)
      · intro h
        have : w c ≠ 0 := by
          rcases hJ c with ⟨_, h'⟩ | ⟨_, h', _⟩ | ⟨_, _, h'⟩
          · rw [h', h0]; norm_num
          · exact absurd h' h
          · rw [h', h0]; norm_num
        exact ⟨wfar c this, this⟩
    have hg := green R' (O.image rev) (fun d => by
      rw [hmem, hmem, mem_image, not_not]
      constructor
      · rintro ⟨e, he, rfl⟩
        rw [lc_rev, rc_rev]; exact ⟨fun h => rchF _ h (hbd e he).1, hOR e he⟩
      · rintro ⟨h1, h2⟩
        refine ⟨rev d, ?_, rev_rev d⟩
        have hlP : lc d ∈ P := by
          by_contra h
          refine h1 (h2.tail ⟨rchF _ h2, h, adj8_symm (adj8_of_adj4 ?_)⟩)
          rw [lc_dest, rc_dest]; have := adj4_quad (dest d) (d.2 + 1); rwa [fin_a] at this
        have := hD d
        rw [rchw _ h2, wP _ hlP, ite_eq_right (nO hlP), hw0] at this
        by_contra hd; rw [ite_eq_right hd] at this; omega)
    rw [Finset.sum_image (fun a _ b _ h => by rw [← rev_rev a, h, rev_rev])] at hg
    have : ∑ d ∈ O, det (rev d).1 (dest (rev d)) = -∑ d ∈ O, det d.1 (dest d) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun d _ => ?_
      rw [dest_rev]; show det (dest d) d.1 = _; rw [det_swap]
    rw [this] at hg
    have : (0 : ℤ) ≤ 2 * R'.card := by positivity
    omega

end Fences

import Fences.Gd2
import Fences.GbTurn

/-!
# The total turning of the outer boundary is -4, its area is that of the filled piece; siblings (Lemma 2.4)
-/

namespace Fences
open Finset

/-- the filled piece -/
noncomputable def fill (P : Finset Cell) : Finset Cell := open Classical in P ∪ (holes_finite P).toFinset

theorem mem_fill {P : Finset Cell} {c : Cell} : c ∈ fill P ↔ c ∈ P ∨ c ∈ holes P := by
  classical
  simp [fill]

theorem fill_card (P : Finset Cell) : (fill P).card = P.card + (holes P).ncard := by
  classical
  unfold fill
  rw [card_union_of_disjoint, Set.ncard_eq_toFinset_card _ (holes_finite P)]
  rw [disjoint_left]; intro c h h'
  exact hole_free ((Set.Finite.mem_toFinset _).mp h') h

theorem outer_iff {P : Finset Cell} {d : Dart} : OuterBd P d ↔ rc d ∈ fill P ∧ lc d ∉ fill P := by
  rw [mem_fill, mem_fill, not_or]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨.inl h1, h2, h3⟩
  · rintro ⟨h1 | h1, h2, h3⟩
    · exact ⟨⟨h1, h2⟩, h3⟩
    · exact absurd (hole_step h1 (adj8_of_adj4 (adj4_rl d)) h2) h3

theorem T_fill {P : Finset Cell} (hP : Connected Adj4 P) : T (fill P) (fun _ => false) = 4 := by
  have hsub : P ⊆ fill P := fun c h => mem_fill.mpr (.inl h)
  have hstep : ∀ c, c ∉ fill P → ∀ c', Adj8 c c' → c' ∉ P → c' ∉ fill P := by
    intro c h1 c' h2 h3 h4
    rw [mem_fill, not_or] at h1
    exact h1.2 (hole_step ((mem_fill.mp h4).resolve_left h3) (adj8_symm h2) h1.1)
  have hne : (fill P).Nonempty := hP.1.mono hsub
  refine le_antisymm (T_le hne (filled_connected hP hsub hstep)) (le_T hne ?_)
  refine connected_of_no_closed fun B hB h1 h2 => ?_
  obtain ⟨b, hb⟩ := hB
  refine h1 b hb (mem_fill.mpr (.inr (hole_of_closed (D := B) (fun c hc h => h1 c hc (hsub h)) ?_ hb)))
  intro c hc c' h h'
  refine h2 c hc c' (hstep c (h1 c hc) c' h h') ?_
  rcases adj8_iff.mp h with h | ⟨v, k, e1, e2⟩
  · exact .inl h
  · exact .inr ⟨v, k, rfl, e1, e2⟩

/-- the darts of the outer boundary -/
noncomputable def outS (P : Finset Cell) : Finset Dart := ((Bd_finite P).subset (fun _ h => h.1) : {d | OuterBd P d}.Finite).toFinset
theorem mem_outS {P : Finset Cell} {d : Dart} : d ∈ outS P ↔ OuterBd P d := by simp [outS]

theorem turn_local : ∀ g : Fin 4 → Bool, (∑ h : Fin 4, if g (h + 2) = true ∧ g (h + 1) = false then
    (if g (h + 3) = false then (-1 : ℤ) else if g h = false then 0 else 1) else 0) = - corner (g 0) (g 1) (g 2) (g 3) false := by decide

theorem outer_turning {P : Finset Cell} (hP : Connected Adj4 P) : ∑ d ∈ outS P, tn P d = -4 := by
  classical
  rw [← T_fill hP, T, ← Finset.sum_neg_distrib]
  rw [← Finset.sum_fiberwise_of_maps_to (g := dest) (t := verts (fill P))
    (fun d hd => mem_verts.mpr ⟨d.2 + 2, by rw [← rc_dest]; exact (outer_iff.mp (mem_outS.mp hd)).1⟩)]
  refine Finset.sum_congr rfl fun v _ => ?_
  let dv : Fin 4 → Dart := fun h => (v - dir h, h)
  have hdv : ∀ h, dest (dv h) = v := fun h => by simp [dv, dest]
  have e1 : ∑ d ∈ outS P with dest d = v, tn P d = ∑ h, if dv h ∈ outS P then tn P (dv h) else 0 := by
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_nbij dv ?_ ?_ ?_ ?_
    · intro h hh; exact mem_filter.mpr ⟨(mem_filter.mp hh).2, hdv h⟩
    · intro h _ h' _ e; exact congrArg Prod.snd e
    · intro d hd
      obtain ⟨hd1, hd2⟩ := mem_filter.mp (mem_coe.mp hd)
      have : dv d.2 = d := dart_ext (by rw [hdv, hd2]) rfl
      exact ⟨d.2, mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, by rw [this]; exact hd1⟩), this⟩
    · intro h _; rfl
  have := turn_local fun k => decide (quad v k ∈ fill P)
  simp only [decide_eq_true_eq, decide_eq_false_iff_not] at this
  rw [e1]; unfold ct; rw [← this]
  refine Finset.sum_congr rfl fun h _ => ?_
  have hr : rc (dv h) = quad v (h + 2) := by rw [rc_dest, hdv]
  have hl : lc (dv h) = quad v (h + 1) := by rw [lc_dest, hdv]
  by_cases hd : dv h ∈ outS P
  · have hd' := outer_iff.mp (mem_outS.mp hd)
    rw [ite_eq_left hd, ite_eq_left (by rw [← hr, ← hl]; exact hd')]
    have hq : ∀ k, quad v k ∉ P ↔ quad v k ∉ fill P := by
      intro k
      rw [mem_fill, not_or]
      refine ⟨fun h1 => ⟨h1, fun h2 => ?_⟩, fun h1 => h1.1⟩
      rw [hl] at hd'
      rcases adj8_vertex' v k (h + 1) with e | e
      · exact hd'.2 (mem_fill.mpr (.inr (e ▸ h2)))
      · have h3 := hd'.2; rw [mem_fill, not_or] at h3
        exact h3.2 (hole_step h2 e h3.1)
    unfold tn; rw [hdv]; simp only [hq]; rfl
  · rw [ite_eq_right hd, ite_eq_right]
    intro h'; rw [← hr, ← hl] at h'; exact hd (mem_outS.mpr (outer_iff.mpr h'))

theorem outer_area (P : Finset Cell) : ∑ d ∈ outS P, dd d = -2 * ((P.card : ℤ) + (holes P).ncard) := by
  classical
  have h := green (fill P) ((outS P).image rev) (by
    intro d; rw [mem_image]
    constructor
    · rintro ⟨e, he, rfl⟩; rw [lc_rev, rc_rev]; exact outer_iff.mp (mem_outS.mp he)
    · intro h; exact ⟨rev d, mem_outS.mpr (outer_iff.mpr (by rw [lc_rev, rc_rev]; exact h)), rev_rev d⟩)
  rw [Finset.sum_image (fun x _ y _ h => by rw [← rev_rev x, h, rev_rev]), fill_card] at h
  have e : ∑ d ∈ outS P, det (rev d).1 (dest (rev d)) = - ∑ d ∈ outS P, dd d := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun d _ => dd_rev d
  rw [e] at h; push_cast at h; linarith

/-! ### The orbit -/

theorem It_add (P : Finset Cell) (a : Dart) (i j : ℕ) : It P a (i + j) = It P (It P a i) j := by
  rw [add_comm]; unfold It; rw [← Function.iterate_add_apply]

/-- the period of a boundary dart -/
structure IsPer (P : Finset Cell) (a : Dart) (m : ℕ) : Prop where
  pos : 1 ≤ m
  ret : It P a m = a
  min : ∀ j, 1 ≤ j → j < m → It P a j ≠ a

theorem exists_per {P : Finset Cell} {a : Dart} (h : Bd P a) : ∃ m, IsPer P a m := by
  classical
  have hex : ∃ m, 1 ≤ m ∧ It P a m = a := by
    have : ¬ Function.Injective (It P a) := fun hi =>
      Set.infinite_of_injective_forall_mem hi (fun j => h.It j) (Bd_finite P)
    simp only [Function.Injective, not_forall] at this
    obtain ⟨i, j, h1, h2⟩ := this
    rcases lt_or_gt_of_ne h2 with h' | h'
    · exact ⟨j - i, by omega, It_inj_gr.It_cancel h _ i (by rw [Nat.sub_add_cancel h'.le]; exact h1.symm)⟩
    · exact ⟨i - j, by omega, It_inj_gr.It_cancel h _ j (by rw [Nat.sub_add_cancel h'.le]; exact h1)⟩
  obtain ⟨h1, h2⟩ := Nat.find_spec hex
  exact ⟨_, h1, h2, fun j h3 h4 h5 => Nat.find_min hex h4 ⟨h3, h5⟩⟩

theorem IsPer.sum {P : Finset Cell} {a : Dart} {m : ℕ} (hm : IsPer P a m) (hP : Connected Adj4 P) (ha : OuterBd P a) (f : Dart → ℤ) :
    ∑ j ∈ range m, f (It P a j) = ∑ d ∈ outS P, f d := by
  classical
  refine Finset.sum_nbij (It P a) (fun j _ => mem_outS.mpr (outer_It ha j)) ?_ ?_ (fun _ _ => rfl)
  · have key : ∀ x y, x < y → y < m → It P a x ≠ It P a y := by
      intro x y h1 h2 h3
      exact hm.min (y - x) (by omega) (by omega) (It_inj_gr.It_cancel ha.1 _ x (by rw [Nat.sub_add_cancel h1.le]; exact h3.symm))
    intro x hx y hy h
    simp only [coe_range, Set.mem_Iio] at hx hy
    rcases lt_trichotomy x y with hl | hl | hl
    · exact absurd h (key x y hl hy)
    · exact hl
    · exact absurd h.symm (key y x hl hx)
  · intro d hd
    have hd := mem_outS.mp (mem_coe.mp hd)
    obtain ⟨j, hj⟩ := outer_orbit hP ha.1 ha.2 d hd.1 hd.2
    have hq : ∀ q, It P a (m * q) = a := by
      intro q; induction q with
      | zero => rfl
      | succ q ih => rw [Nat.mul_succ, It_add, ih, hm.ret]
    refine ⟨j % m, by simpa using Nat.mod_lt _ hm.pos, ?_⟩
    rw [← hj]; conv_rhs => rw [← Nat.div_add_mod j m, It_add, hq]

theorem sibling : SiblingStatement := by
  intro P a k hP ho
  obtain ⟨m, hm⟩ := exists_per ho.1.bd
  have hk := ho.1.pos
  have hkm : k < m := by by_contra h; exact ho.1.ne m hm.pos (by omega) hm.ret
  have hret : It P (It P a k) (m - k) = a := by rw [← It_add, Nat.add_sub_cancel' hkm.le]; exact hm.ret
  have hbk := outer_It ho.2 k
  have hinner : ∀ (b : Dart) (l : ℕ), 1 ≤ l → optB P b l = (It P b l).1.1 + (It P b l).1.2 - ((dest b).1 + (dest b).2) := by
    intro b l hl; obtain ⟨n, rfl⟩ : ∃ n, l = n + 1 := ⟨l - 1, by omega⟩
    unfold optB; rw [Nat.add_sub_cancel, It_start]
  have hodd : ∀ d : Dart, ∃ c : ℤ, (dest d).1 + (dest d).2 = d.1.1 + d.1.2 + 2 * c + 1 := by
    rintro ⟨⟨x, y⟩, h⟩; fin_cases h
    exacts [⟨0, by simp [dest, dir]; ring⟩, ⟨0, by simp [dest, dir]; ring⟩, ⟨-1, by simp [dest, dir]; ring⟩, ⟨-1, by simp [dest, dir]; ring⟩]
  refine ⟨m - k, ⟨⟨hbk.1, by omega, fun j h1 h2 h3 => ?_⟩, hbk⟩, hret, ?_, ?_, ?_, ?_⟩
  · rw [← It_add, add_comm] at h3
    exact hm.min j h1 (by omega) (It_inj_gr.It_cancel ho.1.bd _ k h3)
  · unfold optV; rw [hret]; abel
  · have h1 := hm.sum hP ho.2 (tn P)
    rw [outer_turning hP, ← Nat.add_sub_cancel' hkm.le, sum_range_add] at h1
    simp only [It_add] at h1
    unfold optD; linarith
  · rw [hinner _ _ (by omega), hinner _ _ hk, hret]
    obtain ⟨c, hc⟩ := hodd a; obtain ⟨c', hc'⟩ := hodd (It P a k)
    rw [hc, hc']; exact ⟨-c' - (It P a k).1.1 - (It P a k).1.2 + a.1.1 + a.1.2 + c, by ring⟩
  · have h1 := hm.sum hP ho.2 dd
    rw [outer_area, ← Nat.add_sub_cancel' hkm.le, sum_range_add] at h1
    simp only [It_add] at h1
    have e1 := opt_area' P a k hk; have e2 := opt_area' P (It P a k) (m - k) (by omega)
    rw [sum_range_succ] at e1 e2; rw [hret] at e2
    rw [det_swap] at e2; linarith

end Fences

import Fences.GbSym

/-!
# The options of the model lie on the outer boundary
-/

namespace Fences
open Finset

variable {S : Finset (Finset Cell)} {r0 : Cell} {R : Finset Cell}

/-- the walk around the region uses only outer boundaries: otherwise one piece alone would enclose the region -/
theorem MinEncl.outer (m : MinEncl S r0 R) (hS : 2 ≤ S.card) {a : Dart} (ha : a ∈ Om S R) (hl : lc a ∉ R) :
    OuterBd (pc S (rc a)) a := by
  classical
  have ho := mem_Om.mp ha
  obtain ⟨hP, hb⟩ := m.bd ho
  refine ⟨hb, ?_⟩
  rintro ⟨X, hX, hcX⟩
  obtain ⟨H, hPH, h1, h2, h3⟩ := m.exists_filled hP hS
  have cv : ∀ c, c ∈ cover {pc S (rc a)} ↔ c ∈ pc S (rc a) := by intro c; simp [cover]
  -- the cell on the left is not in the filled piece
  have hlH : lc a ∉ H := by
    obtain ⟨j, hj⟩ := mem_verts.mp ho.dv
    rw [lc_dest] at hl ⊢
    have hne : j ≠ a.2 + 1 := by rintro rfl; exact hl hj
    refine h2 _ (h1 _ hj) _ ?_ (by rw [← lc_dest]; exact hb.2)
    rcases fin_f j _ hne with e | e | e
    · rw [e]; exact adj8_of_adj4 (adj4_quad _ j)
    · rw [e]; exact adj8_diag _ j
    · rw [e]; exact adj8_symm (adj8_of_adj4 (adj4_quad _ _))
  have hr := h3 (X.filter fun c => c ∉ H) ⟨_, mem_filter.mpr ⟨hcX, hlH⟩⟩ (fun c hc => (mem_filter.mp hc).2) (by
    intro c hc c' h h'
    obtain ⟨hc1, hc2⟩ := mem_filter.mp hc
    exact mem_filter.mpr ⟨hX.maximal c hc1 c' h (fun h => h' ((cv _).mp h)), h2 c hc2 c' h h'⟩)
  have := m.min {pc S (rc a)} (by simpa using hP) ⟨X, hX, (mem_filter.mp hr).1⟩
  rw [← this] at hS; simp at hS

/-- `model` with options on the outer boundary; the proof is that of `model`, with `MinEncl.outer` in addition -/
theorem model_outer {F : Finset (Finset Cell)} {n : ℕ} (hconn : ∀ Q ∈ F, Connected Adj4 Q)
    (hdisj : ∀ P ∈ F, ∀ Q ∈ F, P ≠ Q → Disjoint P Q) (hn : ∀ Q ∈ F, Q.card = n)
    {R0 : Finset Cell} (hR0 : IsRegion F R0) (hbig : 4 * n ^ 2 < R0.card) :
    ∃ l : List (Finset Cell × Dart × ℕ), (l.map fun x => x.1).Nodup ∧ (∀ x ∈ l, x.1 ∈ F ∧ IsOuterOpt x.1 x.2.1 x.2.2) ∧
      (l.map fun x => optV x.1 x.2.1 x.2.2).sum = 0 ∧ (l.map fun x => optD x.1 x.2.1 x.2.2).sum = 4 ∧
      (l.map fun x => optB x.1 x.2.1 x.2.2).sum = 0 ∧
      8 * (R0.card : ℤ) ≤ area2 (l.map fun x => optV x.1 x.2.1 x.2.2) + (l.map fun x => optd x.1 x.2.1 x.2.2).sum := by
  classical
  obtain ⟨r0, hr0⟩ := hR0.connected.1
  -- a smallest enclosing set of pieces
  obtain ⟨S, hS, hSmin⟩ := (F.powerset.filter fun S => Encl S r0).exists_min_image card
    ⟨F, mem_filter.mpr ⟨by simp, R0, hR0, hr0⟩⟩
  obtain ⟨hSF, R, hR, hrR⟩ := mem_filter.mp hS
  rw [mem_powerset] at hSF
  have m : MinEncl S r0 R := by
    refine ⟨fun Q hQ => hconn Q (hSF hQ), fun P hP Q hQ => hdisj P (hSF hP) Q (hSF hQ), hR, hrR, fun S' hS' he => ?_⟩
    exact Finset.eq_of_subset_of_card_le hS' (hSmin S' (mem_filter.mpr ⟨mem_powerset.mpr (hS'.trans hSF), he⟩))
  have hsub : R0 ⊆ R := by
    intro c hc
    have := hR0.connected.2 r0 hr0 c hc
    clear hc
    induction this with
    | refl => exact hrR
    | tail _ hs ih =>
        refine hR.maximal _ ih _ hs.2.2 fun h => hR0.free _ hs.2.1 ?_
        obtain ⟨Q, hQ, h⟩ := mem_cover.mp h; exact mem_cover.mpr ⟨Q, hSF hQ, h⟩
  have hcard : R0.card ≤ R.card := card_le_card hsub
  have hS3 : 3 ≤ S.card := by
    by_contra h
    have := small_region (fun Q hQ => hn Q (hSF hQ)) hR (by omega); omega
  -- an entering dart
  obtain ⟨e0, he0, hl0⟩ : ∃ e ∈ Om S R, lc e ∉ R := by
    by_contra hcon; push Not at hcon
    obtain ⟨P, hP⟩ : S.Nonempty := card_pos.mp (by omega)
    obtain ⟨d0, hd0, hp0⟩ := m.visit hP
    have := m.single_orbit ((Om S R).filter fun d => pc S (rc d) = P) (filter_subset _ _) (by
      intro d hd
      obtain ⟨hd1, hd2⟩ := mem_filter.mp hd
      have hs := mem_Om.mpr (m.sg_mem (mem_Om.mp hd1))
      refine mem_filter.mpr ⟨hs, ?_⟩
      obtain ⟨hD, hb⟩ := m.bd (mem_Om.mp hd1)
      have := hcon _ hs
      unfold sg at this ⊢
      split_ifs at this ⊢ with h
      · rw [m.pc_eq hD hb.nxt.1]; exact hd2
      · rw [lc_rev] at this; exact absurd this (m.not_mem_R hD hb.nxt.1)) ⟨d0, mem_filter.mpr ⟨hd0, hp0⟩⟩
    have : S ⊆ {P} := by
      intro X hX
      obtain ⟨d, hd, rfl⟩ := m.visit hX
      rw [← this] at hd; simpa using (mem_filter.mp hd).2
    have := card_le_card this; simp at this; omega
  obtain ⟨t, hnd, hmem, hchain⟩ := m.exists_list he0
  obtain ⟨k0, ops, hdec, hg0, hgs, hlink⟩ := m.blocks e0 hl0 t e0 (fun d hd => (hmem d).mp hd) hchain
  let os : List (Dart × ℕ) := (e0, k0) :: ops
  have hos : ∀ o ∈ os, Good S R o ∧ lc o.1 ∉ R := by
    intro o ho; rcases List.mem_cons.mp ho with rfl | h
    exacts [⟨hg0, hl0⟩, hgs o h]
  have hflat : e0 :: t = os.flatMap (blk S) := by rw [hdec]; rfl
  have hbd : ∀ o ∈ os, pd S o.1 ∈ S ∧ Bd (pd S o.1) o.1 := fun o ho => m.bd (mem_Om.mp (hos o ho).1.om)
  have hsum : ∀ g : Dart → ℤ, ∑ d ∈ Om S R, g d = (os.map fun o => ∑ j ∈ range o.2, g (It (pd S o.1) o.1 j)).sum := by
    intro g
    rw [← sum_flatMap, ← hflat, ← List.sum_toFinset g hnd]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext d; rw [List.mem_toFinset, hmem]
  have hpd : ∀ o ∈ os, ∀ j, pd S (It (pd S o.1) o.1 j) = pd S o.1 := fun o ho j =>
    m.pc_eq (hbd o ho).1 ((hbd o ho).2.It j).1
  have hlast : ∀ o ∈ os, It (pd S o.1) o.1 (o.2 - 1) ∈ Om S R := by
    intro o ho
    rw [← hmem, hflat, List.mem_flatMap]
    exact ⟨o, ho, List.mem_map.mpr ⟨o.2 - 1, by have := (hos o ho).1.pos; rw [List.mem_range]; omega, rfl⟩⟩
  have hend : ∀ o ∈ os, (It (pd S o.1) o.1 o.2).1 = dest (It (pd S o.1) o.1 (o.2 - 1)) := by
    intro o ho
    have := (hos o ho).1.pos
    rw [← It_start, Nat.sub_add_cancel this]
  have hnext : ∀ o ∈ os, dest (nextIn S o) = dest (It (pd S o.1) o.1 (o.2 - 1)) := by
    intro o ho; unfold nextIn; rw [dest_rev, hend o ho]
  -- the options are the sums over the blocks
  have hfirst : ∀ o ∈ os, ∀ (f g : Dart → ℤ), ∑ j ∈ range o.2, (if lc (It (pd S o.1) o.1 j) ∈ R then f (It (pd S o.1) o.1 j)
      else g (It (pd S o.1) o.1 j)) = g o.1 + ∑ j ∈ range (o.2 - 1), f (It (pd S o.1) o.1 (j + 1)) := by
    intro o ho f g
    obtain ⟨hg, hl⟩ := hos o ho
    obtain ⟨n, hn⟩ : ∃ n, o.2 = n + 1 := ⟨o.2 - 1, by have := hg.pos; omega⟩
    rw [hn, sum_range_succ', It_zero, ite_eq_right hl, Nat.add_sub_cancel, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [ite_eq_left (hg.mid (j + 1) (by omega) (by rw [mem_range] at hj; omega))]
  refine ⟨os.map fun o => (pd S o.1, o.1, o.2), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- different pieces
    rw [List.map_map]
    have h1 : (os.map Prod.fst).Nodup := by
      have : (os.map Prod.fst).Sublist (e0 :: t) := by
        rw [hflat]
        have : ∀ os' : List (Dart × ℕ), (∀ o ∈ os', 1 ≤ o.2) → (os'.map Prod.fst).Sublist (os'.flatMap (blk S)) := by
          intro os'; induction os' with
          | nil => intro _; simp
          | cons o os' ih =>
              intro h
              rw [List.map_cons, List.flatMap_cons]
              have h2 : [o.1].Sublist (blk S o) := by
                rw [List.singleton_sublist]
                exact List.mem_map.mpr ⟨0, List.mem_range.mpr (h o (by simp)), rfl⟩
              exact h2.append (ih fun o' ho' => h o' (List.mem_cons_of_mem _ ho'))
        exact this os fun o ho => (hos o ho).1.pos
      exact hnd.sublist this
    have h2 : (os.map Prod.fst).map (pd S) = os.map ((fun x : Finset Cell × Dart × ℕ => x.1) ∘ fun o => (pd S o.1, o.1, o.2)) := by
      rw [List.map_map]; rfl
    rw [← h2]
    refine List.Nodup.map_on ?_ h1
    intro x hx y hy hxy
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hx
    obtain ⟨o', ho', rfl⟩ := List.mem_map.mp hy
    exact card_le_one.mp (m.once (hbd o ho).1 (by omega)).1 _ (mem_filter.mpr ⟨(hos o ho).1.om, (hos o ho).2, rfl⟩) _
      (mem_filter.mpr ⟨(hos o' ho').1.om, (hos o' ho').2, hxy.symm⟩)
  · intro x hx
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hx
    obtain ⟨hg, hl⟩ := hos o ho
    refine ⟨hSF (hbd o ho).1, ⟨(hbd o ho).2, hg.pos, fun j h1 h2 h => ?_⟩, m.outer (by omega) hg.om hl⟩
    simp only at h h2
    rcases Nat.lt_or_ge j o.2 with h3 | h3
    · exact hl (h ▸ hg.mid j h1 h3)
    · obtain rfl : j = o.2 := by omega
      refine m.not_back hS3 hg.om hl ?_
      rw [← h, hend o ho]; exact (mem_Om.mp (hlast o ho)).dv
  · rw [List.map_map]
    exact (linked_polygon ops (e0, k0) e0 hlink).1.trans (sub_self _)
  · rw [List.map_map, ← m.turning, hsum]
    refine congrArg List.sum (List.map_congr_left fun o ho => ?_)
    show optD _ _ _ = _
    rw [Finset.sum_add_distrib, hfirst o ho (fun _ => 0) (fun _ => 2)]
    unfold optD
    rw [Finset.sum_const_zero, add_zero, add_comm]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [hpd o ho]
  · rw [List.map_map]
    have h1 := linked_sum (fun d => (dest d).1 + (dest d).2) ops (e0, k0) e0 hlink
    have h2 : (os.map fun o => (dest (nextIn S o)).1 + (dest (nextIn S o)).2).sum = (os.map fun o => (dest o.1).1 + (dest o.1).2).sum := by
      rw [h1]; simp only [os, List.map_cons, List.sum_cons]; ring
    have h3 : (os.map ((fun x : Finset Cell × Dart × ℕ => optB x.1 x.2.1 x.2.2) ∘ fun o => (pd S o.1, o.1, o.2))) =
        os.map fun o => ((dest (nextIn S o)).1 + (dest (nextIn S o)).2) - ((dest o.1).1 + (dest o.1).2) := by
      refine List.map_congr_left fun o ho => ?_
      show optB _ _ _ = _
      unfold optB; rw [hnext o ho]
    rw [h3]
    have h4 : ∀ (L : List (Dart × ℕ)) (f g : Dart × ℕ → ℤ), (L.map fun o => f o - g o).sum = (L.map f).sum - (L.map g).sum := by
      intro L f g; induction L with
      | nil => rfl
      | cons o L ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    rw [h4, h2, sub_self]
  · rw [List.map_map, List.map_map]
    have hpoly := (linked_polygon ops (e0, k0) e0 hlink).2
    rw [det_self, add_zero] at hpoly
    have harea : ∑ d ∈ Om S R, (if lc d ∈ R then 4 * det d.1 (dest d) else 0) = 8 * R.card := by
      rw [← Finset.sum_filter, ← Finset.mul_sum, green R]
      · ring
      · intro d; rw [mem_filter, mem_Om]
        exact ⟨fun h => ⟨h.2, h.1.r⟩, fun h => ⟨⟨mem_verts.mpr ⟨_, by rw [← lc_dest]; exact h.1⟩, h.2, .inl h.1⟩, h.1⟩⟩
    have h1 := linked_sum (fun a => det (dest a + dest a) (mid a)) ops (e0, k0) e0 hlink
    have key : (os.map fun o => det (mid o.1) (mid (nextIn S o))).sum + (os.map fun o => optd (pd S o.1) o.1 o.2).sum = 8 * R.card := by
      rw [← harea, hsum, ← List.sum_map_add]
      have e : ∀ o ∈ os, det (mid o.1) (mid (nextIn S o)) + optd (pd S o.1) o.1 o.2 =
          (∑ j ∈ range o.2, (if lc (It (pd S o.1) o.1 j) ∈ R then 4 * det (It (pd S o.1) o.1 j).1 (dest (It (pd S o.1) o.1 j)) else 0))
          + (det (dest (nextIn S o) + dest (nextIn S o)) (mid (nextIn S o)) - det (dest o.1 + dest o.1) (mid o.1)) := by
        intro o ho
        rw [hfirst o ho (fun d => 4 * det d.1 (dest d)) (fun _ => 0), mid_nextIn, opt_area _ _ _ (hos o ho).1.pos, hnext o ho,
          det_swap (mid o.1)]; ring
      rw [List.map_congr_left e, List.sum_map_add]
      have h4 : ∀ (L : List (Dart × ℕ)) (f g : Dart × ℕ → ℤ), (L.map fun o => f o - g o).sum = (L.map f).sum - (L.map g).sum := by
        intro L f g; induction L with
        | nil => rfl
        | cons o L ih => simp only [List.map_cons, List.sum_cons, ih]; ring
      rw [h4, h1]; simp only [os, List.map_cons, List.sum_cons]; ring
    have : (8 * R0.card : ℤ) ≤ 8 * R.card := by exact_mod_cast Nat.mul_le_mul_left 8 hcard
    refine this.trans (le_of_eq ?_)
    rw [← key, ← hpoly]; rfl

end Fences

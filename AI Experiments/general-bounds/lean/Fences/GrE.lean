import Fences.GrD

/-!
# Holes and pockets; the loop at a junction lies in the pocket
-/

namespace Fences
open Finset

theorem cover_single (X : Finset Cell) : cover {X} = X := by simp [cover]

theorem hole_free {X : Finset Cell} {c : Cell} (h : c ∈ holes X) : c ∉ X := by
  obtain ⟨R, hR, hc⟩ := h; have := hR.free c hc; rwa [cover_single] at this

theorem hole_step {X : Finset Cell} {c c' : Cell} (h : c ∈ holes X) (hcc : Adj8 c c') (hc' : c' ∉ X) : c' ∈ holes X := by
  obtain ⟨R, hR, hc⟩ := h
  exact ⟨R, hR, hR.maximal c hc c' hcc (by rwa [cover_single])⟩

theorem hole_of_closed {X D : Finset Cell} (h1 : ∀ c ∈ D, c ∉ X) (h2 : ∀ c ∈ D, ∀ c', Adj8 c c' → c' ∉ X → c' ∈ D) {c : Cell} (hc : c ∈ D) :
    c ∈ holes X := by
  obtain ⟨R, hR, h⟩ := encl_of_closed (S := {X}) (r0 := c) D hc (by rw [cover_single]; exact h1 c hc) (by rw [cover_single]; exact h2)
  exact ⟨R, hR, h⟩

/-- a hole is left neither upwards nor to the right without meeting the set -/
theorem hole_below {X : Finset Cell} {c : Cell} (h : c ∈ holes X) : ∃ y > c.2, (c.1, y) ∈ X := by
  by_contra hcon; push Not at hcon
  obtain ⟨R, hR, hc⟩ := h
  have key : ∀ n : ℕ, (c.1, c.2 + n) ∈ R := by
    intro n; induction n with
    | zero => simpa using hc
    | succ n ih =>
      refine hR.maximal _ ih _ (adj8_of_adj4 (by rw [adj4_iff]; right; right; left; push_cast; simp [add_assoc])) ?_
      rw [cover_single]; exact hcon _ (by push_cast; omega)
  obtain ⟨M, _, hM⟩ := exists_box R
  have h1 := mem_box.mp (hM (key 0)); have h2 := mem_box.mp (hM (key (2 * M + 1).toNat))
  simp only at h1 h2; omega

theorem hole_left {X : Finset Cell} {c : Cell} (h : c ∈ holes X) : ∃ x > c.1, (x, c.2) ∈ X := by
  by_contra hcon; push Not at hcon
  obtain ⟨R, hR, hc⟩ := h
  have key : ∀ n : ℕ, (c.1 + n, c.2) ∈ R := by
    intro n; induction n with
    | zero => simpa using hc
    | succ n ih =>
      refine hR.maximal _ ih _ (adj8_of_adj4 (by rw [adj4_iff]; left; push_cast; simp [add_assoc])) ?_
      rw [cover_single]; exact hcon _ (by push_cast; omega)
  obtain ⟨M, _, hM⟩ := exists_box R
  have h1 := mem_box.mp (hM (key 0)); have h2 := mem_box.mp (hM (key (2 * M + 1).toNat))
  simp only at h1 h2; omega

theorem holes_sub (X : Finset Cell) : holes X ⊆ ((X.image Prod.fst ×ˢ X.image Prod.snd) \ X : Finset Cell) := by
  intro c hc
  obtain ⟨y, _, h1⟩ := hole_below hc
  obtain ⟨x, _, h2⟩ := hole_left hc
  rw [Finset.mem_coe, mem_sdiff, mem_product, mem_image, mem_image]
  exact ⟨⟨⟨_, h1, rfl⟩, ⟨_, h2, rfl⟩⟩, hole_free hc⟩

theorem holes_finite (X : Finset Cell) : (holes X).Finite := (Finset.finite_toSet _).subset (holes_sub X)

theorem adj8_vertex' (v : Cell) (i j : Fin 4) : quad v i = quad v j ∨ Adj8 (quad v i) (quad v j) := by
  by_cases h : quad v i = quad v j
  · exact .inl h
  refine .inr ⟨h, ?_⟩
  obtain ⟨x, y⟩ := v
  fin_cases i <;> fin_cases j <;> simp [quad]

theorem lc_nxt (Q : Finset Cell) (d : Dart) : lc (nxt Q d) = quad (dest d) (nxt Q d).2 := rfl

/-- the outer boundary component stays outside the holes -/
theorem hole_nxt {Q : Finset Cell} {d : Dart} (h : Bd Q d) : lc (nxt Q d) ∈ holes Q ↔ lc d ∈ holes Q := by
  rw [lc_nxt, lc_dest]
  have h1 := h.2; have h2 := h.nxt.2
  rw [lc_nxt] at h2; rw [lc_dest] at h1
  rcases adj8_vertex' (dest d) (nxt Q d).2 (d.2 + 1) with e | e
  · rw [e]
  · exact ⟨fun hh => hole_step hh e h1, fun hh => hole_step hh (adj8_symm e) h2⟩

theorem hole_It {Q : Finset Cell} {d : Dart} (h : Bd Q d) (j : ℕ) : lc (It Q d j) ∈ holes Q ↔ lc d ∈ holes Q := by
  induction j with
  | zero => rfl
  | succ j ih => rw [It_succ, hole_nxt (h.It j), ih]

/-- a connected set that touches the outer boundary of `A` from outside is not in a hole of `A` -/
theorem not_hole {A B : Finset Cell} (hB : Connected Adj4 B) (hAB : Disjoint A B) {x : Cell} (hx : x ∈ B) (hx' : x ∉ holes A) : ∀ y ∈ B, y ∉ holes A := by
  intro y hy hh
  have := hB.2 y hy x hx
  refine hx' ?_
  clear hx hx'
  induction this with
  | refl => exact hh
  | tail _ hs ih => exact hole_step ih (adj8_of_adj4 hs.2.2) (fun h => Finset.disjoint_left.mp hAB h hs.2.1)

variable {n N : ℕ} {P : ℕ → Finset Cell} {a : ℕ → Dart} {k : ℕ → ℕ} {s t : ℕ → ℕ}

/-- free cells on both sides of a corner of a piece: the chain contains both darts or none -/
theorem IsRing.diag_Ch (h : IsRing n N P a k) {lo hi : ℕ → ℕ} {F : Finset Cell}
    (hF : ∀ c ∈ F, ∃ m < N, c ∈ P m ∧ P m ⊆ F ∧ (lo m < hi m →
      (lc (It (P m) (a m) (lo m)) ∈ F ∨ (1 ≤ lo m ∧ lc (It (P m) (a m) (lo m - 1)) ∈ F)) ∧
      (lc (It (P m) (a m) (hi m - 1)) ∈ F ∨ lc (It (P m) (a m) (hi m)) ∈ F)))
    (d : Dart) (h1 : rc d ∈ F) (h2 : lc d ∉ F) (h3 : quad (dest d) (d.2 + 3) ∉ F) :
    d ∈ (Ch N P a lo hi).val ↔ ((dest d, d.2 + 3) : Dart) ∈ (Ch N P a lo hi).val := by
  obtain ⟨m, hm, hd, hsub, hends⟩ := hF _ h1
  have hbd : Bd (P m) d := ⟨hd, fun h => h2 (hsub h)⟩
  have hn : nxt (P m) d = (dest d, d.2 + 3) := by
    unfold nxt nd; rw [ite_eq_left (fun h => h3 (hsub h))]
  have hln : lc (nxt (P m) d) ∉ F := by rw [hn]; exact h3
  rw [← hn, Finset.mem_val, Finset.mem_val, Fences.mem_Ch, Fences.mem_Ch]
  constructor
  · rintro ⟨m', hm', j, j1, j2, rfl⟩
    obtain rfl := h.eq_of hm' hm (h.bd hm' j).1 hd
    refine ⟨m', hm', j + 1, by omega, ?_, It_succ _ _ _⟩
    by_contra hcon
    have e : hi m' = j + 1 := by omega
    rcases (hends (by omega)).2 with h4 | h4
    · rw [e] at h4; exact h2 h4
    · rw [e, It_succ] at h4; exact hln h4
  · rintro ⟨m', hm', j, j1, j2, e⟩
    have := (h.bd hm' j).1; rw [e] at this
    obtain rfl := h.eq_of hm' hm this hbd.nxt.1
    have back : ∀ x, x + 1 = j → d = It (P m') (a m') x := by
      rintro x rfl; rw [It_succ] at e; exact (nxt_inj (h.bd hm x) hbd e).symm
    rcases Nat.lt_or_ge (lo m') j with h5 | h5
    · exact ⟨m', hm, j - 1, by omega, by omega, (back _ (by omega)).symm⟩
    · have e5 : lo m' = j := by omega
      rcases (hends (by omega)).1 with h4 | ⟨h4, h6⟩
      · rw [e5, e] at h4; exact absurd h4 hln
      · rw [e5] at h4 h6; rw [← back _ (by omega)] at h6; exact absurd h6 h2

theorem Cut.lc_t (c : Cut N P a k s t) (h : IsRing n N P a k) {i : ℕ} (hi : i < N) :
    lc (It (P ((i + 1) % N)) (a ((i + 1) % N)) (t ((i + 1) % N))) ∈ P i := by
  rw [← c.link i hi, lc_rev]; exact (h.bd hi _).1
theorem Cut.lc_s (c : Cut N P a k s t) (h : IsRing n N P a k) {i : ℕ} (hi : i < N) : lc (It (P i) (a i) (s i)) ∈ P ((i + 1) % N) := by
  rw [← rc_rev, c.link i hi]; exact (h.bd (h.lt i) _).1

theorem Cut.loop_Lp (c : Cut N P a k s t) (h : IsRing n N P a k) {i : ℕ} (hi : i < N) :
    ∃ u, Loop (P i ∪ P ((i + 1) % N)) (Lp N P a k s t i).val u ∧ ∀ m < N, ∀ p ∈ P m, Wn (Lp N P a k s t i).val p = u := by
  obtain ⟨u, hu⟩ := c.const_Lp h hi
  have hne := h.ne hi
  refine ⟨u, ⟨c.closed_Lp h hi, Finset.nodup _, ?_, ?_, ?_⟩, hu⟩
  · intro d hd
    obtain ⟨m, hm, j, _, h2, rfl⟩ := Fences.mem_Ch.mp (Finset.mem_val.mp hd)
    unfold hiL at h2
    split_ifs at h2 with e1 e2
    · subst e1; exact mem_union_left _ (h.bd hm j).1
    · subst e2; exact mem_union_right _ (h.bd hm j).1
    · omega
  · intro p hp
    rcases mem_union.mp hp with hp | hp
    · exact hu i hi p hp
    · exact hu _ (h.lt i) p hp
  · refine h.diag_Ch fun x hx => ?_
    rcases mem_union.mp hx with hx | hx
    · refine ⟨i, hi, hx, subset_union_left, fun _ => ⟨.inl ?_, .inl ?_⟩⟩
      · simp only [loL, ite_true]; exact mem_union_right _ (c.lc_s h hi)
      · simp only [hiL, ite_true, Nat.add_sub_cancel]; exact mem_union_right _ (h.lc_out hi)
    · refine ⟨_, h.lt i, hx, subset_union_right, fun _ => ⟨.inl ?_, .inl ?_⟩⟩
      · simp only [loL, hne.symm, ite_false]; exact mem_union_left _ (h.lc_in hi)
      · simp only [hiL, hne.symm, ite_true, ite_false, Nat.add_sub_cancel]; exact mem_union_left _ (c.lc_t h hi)

theorem pocket_finite (A B : Finset Cell) : (pocket A B).Finite := (holes_finite _).subset Set.sdiff_subset

/-- **The area of the loop at a junction is at most the size of the pocket**; if it is positive, the ring encloses a region. -/
theorem Cut.loop_area (c : Cut N P a k s t) (h : IsRing n N P a k) {i : ℕ} (hi : i < N) :
    ar (Lp N P a k s t i).val ≤ 2 * ((pocket (P i) (P ((i + 1) % N))).ncard : ℤ) ∧
      (0 < ar (Lp N P a k s t i).val → ∃ R, IsRegion ((range N).image P) R) := by
  classical
  obtain ⟨u, hL, hu⟩ := c.loop_Lp h hi
  obtain ⟨D, d1, d2, d3, d4, -⟩ := hL.inside (by obtain ⟨x, hx⟩ := (h.piece i hi).2.1; exact ⟨x, mem_union_left _ hx⟩)
  have hdis := h.disjoint i hi _ (h.lt i) (h.ne hi)
  have oi : ∀ j, lc (It (P i) (a i) j) ∉ holes (P i) := fun j => by rw [hole_It (h.opt i hi).1.bd]; exact (h.opt i hi).2.2
  have oj : ∀ j, lc (It (P ((i + 1) % N)) (a ((i + 1) % N)) j) ∉ holes (P ((i + 1) % N)) := fun j => by
    rw [hole_It (h.opt _ (h.lt i)).1.bd]; exact (h.opt _ (h.lt i)).2.2
  have ni := not_hole (h.piece _ (h.lt i)).2 hdis (h.lc_out hi) (oi _)
  have nj := not_hole (h.piece i hi).2 hdis.symm (h.lc_in hi) (oj 0)
  have hsub : (D : Set Cell) ⊆ pocket (P i) (P ((i + 1) % N)) := by
    intro x hx
    refine ⟨hole_of_closed (fun c hc => (d1 c hc).1) d2 hx, ?_⟩
    obtain ⟨d, hd, _, _, hr⟩ := d3 x hx
    have walk : ∀ m, P m ⊆ P i ∪ P ((i + 1) % N) → x ∈ holes (P m) → lc d ∈ holes (P m) := by
      intro m hm hx
      clear hd
      generalize lc d = y at hr
      induction hr with
      | refl => exact hx
      | tail _ hs ih => exact hole_step ih hs.2.2 fun h' => (d1 _ hs.2.1).1 (hm h')
    obtain ⟨m, hm, j, _, h2, rfl⟩ := Fences.mem_Ch.mp (Finset.mem_val.mp hd)
    unfold hiL at h2
    rintro (hh | hh)
    · have h3 := walk i subset_union_left hh
      split_ifs at h2 with e1 e2
      · subst e1; exact oi j h3
      · subst e2
        have h4 := (h.bd hm j).1
        exact ni _ h4 (hole_step h3 (adj8_symm (adj8_of_adj4 (adj4_rl _))) (Finset.disjoint_right.mp hdis h4))
      · omega
    · have h3 := walk _ subset_union_right hh
      split_ifs at h2 with e1 e2
      · subst e1
        have h4 := (h.bd hm j).1
        exact nj _ h4 (hole_step h3 (adj8_symm (adj8_of_adj4 (adj4_rl _))) (Finset.disjoint_left.mp hdis h4))
      · subst e2; exact oj j h3
      · omega
  have hcard : D.card ≤ (pocket (P i) (P ((i + 1) % N))).ncard := by
    rw [← Set.ncard_coe_finset]; exact Set.ncard_le_ncard hsub (pocket_finite _ _)
  refine ⟨by omega, fun hpos => ?_⟩
  obtain ⟨x, hx⟩ : D.Nonempty := by rw [← Finset.card_pos]; omega
  have hcov : ∀ y, y ∈ cover ((range N).image P) ↔ ∃ m < N, y ∈ P m := by intro y; simp [cover]
  have hxc : x ∉ cover ((range N).image P) := by
    rw [hcov]; rintro ⟨m, hm, hy⟩
    have := hu m hm x hy; rw [(d1 x hx).2] at this; omega
  have hcl : ∀ y ∈ D, ∀ y', Adj8 y y' → y' ∉ cover ((range N).image P) → y' ∈ D := by
    intro y hy y' hyy hy'
    refine d2 y hy y' hyy fun h' => hy' ((hcov _).mpr ?_)
    rcases mem_union.mp h' with h' | h'
    · exact ⟨i, hi, h'⟩
    · exact ⟨_, h.lt i, h'⟩
  obtain ⟨R, hR, _⟩ := encl_of_closed D hx hxc hcl
  exact ⟨R, hR⟩

end Fences

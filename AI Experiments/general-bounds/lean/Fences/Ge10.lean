import Fences.Ge9

/-!
# StructureStatement (Sections 9.1, 9.2, Lemma 9.10)
-/

namespace Fences.GE
open Finset

variable {n : ℕ} {I : Finset (Finset Cell)} {f : Finset Cell → Tup}

theorem IsE.typeE {P : Finset Cell} {a : Dart} {k : ℕ} (h : IsE P a k) (h0 : 0 < cA (optV P a k)) : TypeE P a k := by
  obtain ⟨s, t, g, h1, h2, _, _, D, v⟩ := h
  refine ⟨?_, D, by rw [h2, ed_nrm, dot_comm]; exact v, h0⟩
  rw [h2, h1]; unfold ed; rw [rdart_dir, rdart_dir]; exact (by decide : ∀ g : Fin 4, g + 3 = g + 2 + 3 + 2) g

theorem IsC.typeC (hn : 50 ≤ n) {P : Finset Cell} {a : Dart} {k : ℕ} (hs : Shape n (tupOf P a k)) (h : IsC n P a k) : TypeC n P a k := by
  obtain ⟨s, t, g, e, h1, h2, he, _, _, D, v1, v2, c, _⟩ := h
  have ta := tup_ac P a k
  refine ⟨?_, ?_, by rw [h2, ed_nrm, dot_comm]; exact v2, ?_⟩
  · have a2 : a.2 = g + 2 + 3 := by rw [h1]; exact rdart_dir _ _
    have i2 : (It P a k).2 = e + 3 := by rw [h2]; exact rdart_dir _ _
    rcases he with rfl | rfl
    · left; rw [ite_eq_left rfl] at D
      exact ⟨by rw [i2, a2]; exact (by decide : ∀ g : Fin 4, g + 1 + 3 = g + 2 + 3 + 3) g, D⟩
    · right; rw [ite_eq_right ((by decide : ∀ g : Fin 4, ¬ g + 3 = g + 1) g)] at D
      exact ⟨by rw [i2, a2]; exact (by decide : ∀ g : Fin 4, g + 3 + 3 = g + 2 + 3 + 1) g, D⟩
  · rw [show nrm a = dir (g + 2) by rw [h1, ed_nrm], (by decide : ∀ h : Fin 4, dir (h + 2) = -dir h) g, dot_comm]
    have : dot (optV P a k) (-dir g) = - dot (optV P a k) (dir g) := by simp [dot]; ring
    rw [this]; exact neg_lt_zero.mpr v1
  · rcases c with c | c
    · left; rw [← ta.1, ← ta.2, c]
    · right
      obtain ⟨p1, p2, p3, p4, p5⟩ := pp_spec hn
      have c1 := c.1; have c2 := c.2; have z := hs.size
      have : pp n = n := by clear * - c1 c2 z p1; omega
      unfold cls; rw [← ta.1, ← ta.2, c1, c2, this]

theorem steepC_eq (hn : 50 ≤ n) : steepC n = (pp n, pp n - 2) := by
  unfold steepC; rw [(pp_spec hn).2.2.2.1]; rfl

end Fences.GE

namespace Fences
open Finset _root_.Fences.GE

theorem structure_thm : StructureStatement := by
  classical
  intro n X l hn hX hl hv
  obtain ⟨I, f, hB, h1, h2, h3⟩ := exists_best hX hl hv
  -- every piece is used
  have mem : ∀ P ∈ I, ∃ y ∈ l, y.1 = P := by
    intro P hP
    by_contra h; push Not at h
    have := (opts_shape (hB.reps.poly P hP) (used hn hB hP)).2
    rw [h2 P hP h] at this; simp [nul] at this
  have ty : ∀ y ∈ l, IsOuterOpt y.1 y.2.1 y.2.2 := fun y hy => (hl.options y hy).2
  have GGe : ∀ (P : Finset Cell) (a : Dart) (k : ℕ), GG (vecs l) (optV P a k) = gW I f (tupOf P a k) := by
    intro P a k
    unfold GG vecs gW
    rw [h3 (fun t => pT (tupOf P a k) t) (pT_nul _).2, List.map_map]
    congr 1; exact List.map_congr_left fun y _ => pT_phi _ _ _ _ _ _
  have T2e : T2 (vecs l) = TT I f := by
    unfold T2 vecs TT
    rw [h3 (fun t => (t.a : ℤ)) (by simp [nul]), List.map_map]
    congr 1; exact List.map_congr_left fun y _ => (tup_ac _ _ _).1.symm
  have cl : ∀ y ∈ l, IsE y.1 y.2.1 y.2.2 ∨ IsC n y.1 y.2.1 y.2.2 := fun y hy => by
    have na := noalt_used hn hB (h1 y hy).1
    rw [(h1 y hy).2] at na
    exact classify hn hB (h1 y hy).1 (ty y hy) na
  obtain ⟨x, hx⟩ := deficits hn hB
  have hk := kap_rough hn hB
  have hT := TT_big hn hB
  have n5 := n5pos hn
  obtain ⟨b1, b2, b3, b4⟩ := pow_big hn
  have n45 : 50 * (n : ℤ) ^ 4 ≤ (n : ℤ) ^ 5 := by
    have hn' : (50 : ℤ) ≤ n := by exact_mod_cast hn
    calc 50 * (n : ℤ) ^ 4 ≤ n * (n : ℤ) ^ 4 := by gcongr
      _ = _ := by ring
  have def36 : ∀ y ∈ l, y.1 ≠ x → DefLe (vecs l) y.1 y.2.1 y.2.2 (36 * (n : ℤ) ^ 2) := by
    intro y hy hne a k ho
    rw [GGe, GGe]
    have := hx y.1 (h1 y hy).1 hne _ (.inr ⟨a, k, ho, rfl⟩)
    rw [(h1 y hy).2] at this; exact this
  refine ⟨x, hl, ?_, ?_, ?_, def36, ⟨2 * TT I f - 16000 * (n : ℤ) ^ 5, ?_, ?_⟩, ?_, ?_, ?_⟩
  · -- all
    intro Q hQ
    obtain ⟨P, hP, h⟩ := hB.reps.ex Q hQ
    obtain ⟨y, hy, rfl⟩ := mem P hP
    exact ⟨y, hy, h.symm⟩
  · -- type
    intro y hy
    have hO : tupOf y.1 y.2.1 y.2.2 ∈ Opts y.1 := ⟨_, _, ty y hy, rfl⟩
    obtain ⟨sh, a0⟩ := opts_shape (hB.reps.poly _ (h1 y hy).1) hO
    refine (cl y hy).imp (fun h => h.typeE ?_) fun h => h.typeC hn sh
    rw [← (tup_ac _ _ _).1]; exact_mod_cast a0
  · -- second class
    intro y hy hD hne
    by_contra hyx
    have c : IsC n y.1 y.2.1 y.2.2 := (cl y hy).resolve_left fun h => hD h.D
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, c, _⟩ := c
    have ta := tup_ac y.1 y.2.1 y.2.2
    have hs : Sec n (f y.1) := by
      rw [(h1 y hy).2]
      exact c.resolve_left fun e => hne (by rw [← ta.1, ← ta.2, e])
    obtain ⟨t, t1, t2⟩ := sec_deficit hn hB (h1 y hy).1 hs
    have := hx y.1 (h1 y hy).1 hyx t (.inr t1)
    linarith
  · intro y hy a k ho
    rw [GGe, GGe]
    have := one_any hn hB (h1 y hy).1 (.inr ⟨a, k, ho, rfl⟩ : tupOf y.1 a k ∈ Op y.1)
    rw [(h1 y hy).2] at this
    unfold tE at this; linarith
  · rw [T2e]; linarith
  · -- t₀
    have e : diag2 (vecs l) = dgS I f := by
      have gen : ∀ m : List Vec, diag2 m = (m.map fun v => if cA v = cC v then cA v else 0).sum := by
        intro m; unfold diag2
        induction m with
        | nil => rfl
        | cons v m ih =>
            rw [List.map_cons, List.sum_cons, ← ih]
            by_cases h : cA v = cC v
            · rw [List.filter_cons_of_pos (by simpa using h), ite_eq_left h]; simp
            · rw [List.filter_cons_of_neg (by simpa using h), ite_eq_right h, zero_add]
      rw [gen]; unfold dgS vecs
      rw [sum_filter, h3 (fun t => if t.c = t.a then (t.a : ℤ) else 0) (by simp [nul]), List.map_map]
      congr 1; refine List.map_congr_left fun y _ => ?_
      have ta : ((tE y).a : ℤ) = cA (optV y.1 y.2.1 y.2.2) ∧ ((tE y).c : ℤ) = cC (optV y.1 y.2.1 y.2.2) := tup_ac y.1 y.2.1 y.2.2
      simp only [Function.comp]
      rw [← ta.1, ← ta.2]
      by_cases h : (tE y).c = (tE y).a
      · rw [ite_eq_left h, ite_eq_left (by rw [h])]
      · rw [ite_eq_right h, ite_eq_right (fun e => h (by exact_mod_cast e.symm))]
    rw [e]; have := dg_small hn hB; linarith
  · -- steep pieces
    have e : (stdS n I f).card ≤ (vecs l).countP fun v => cls v = steepC n := by
      have s1 : stdS n I f ⊆ ((l.filter fun y => cls (optV y.1 y.2.1 y.2.2) = steepC n).map fun y => y.1).toFinset := by
        intro P hP
        obtain ⟨hI, st⟩ := std_mem.mp hP
        obtain ⟨y, hy, rfl⟩ := mem P hI
        rw [List.mem_toFinset, List.mem_map]
        refine ⟨y, List.mem_filter.mpr ⟨hy, ?_⟩, rfl⟩
        have ta := tup_ac y.1 y.2.1 y.2.2
        have a1 := st.a; have a2 := st.c
        rw [(h1 y hy).2] at a1 a2; unfold tE at a1 a2
        rw [decide_eq_true_eq, steepC_eq hn]; unfold cls; rw [← ta.1, ← ta.2, a1, a2]
      refine (card_le_card s1).trans ((List.toFinset_card_le _).trans ?_)
      rw [List.length_map, ← List.countP_eq_length_filter]; unfold vecs; rw [List.countP_map]
      exact le_of_eq (List.countP_congr fun y _ => by simp)
    have m := many_std hn hB
    have q : ((100 * n ^ 2 : ℕ) : ℤ) ≤ (stdS n I f).card := by push_cast; linarith [show (0 : ℤ) ≤ (n : ℤ) ^ 2 by positivity]
    exact (by exact_mod_cast q : 100 * n ^ 2 ≤ (stdS n I f).card).trans e
  · -- the value is large
    have hP : T2 (vecs l) * T2 (vecs l) ≤ Phi (vecs l) := by
      unfold Phi T2
      rw [← List.sum_map_mul_right]
      refine List.sum_le_sum fun v _ => ?_
      rw [← List.sum_map_mul_left]
      refine List.sum_le_sum fun w _ => ?_
      rw [phi_eq]
      have : 0 ≤ max (cA v * cC w) (cC v * cA w) := le_max_of_le_left (mul_nonneg (cA_nonneg _) (cC_nonneg _))
      linarith
    have hL : (l.length : ℤ) ≤ T2 (vecs l) := by
      have : ∀ m : List (Finset Cell × Dart × ℕ), (∀ y ∈ m, y ∈ l) → (m.length : ℤ) ≤ T2 (vecs m) := by
        intro m; induction m with
        | nil => intro _; simp [T2, vecs]
        | cons y m ih =>
            intro hm
            have := ih fun z hz => hm z (List.mem_cons_of_mem _ hz)
            have p := (opt_size (hl.options y (hm y List.mem_cons_self)).1 (ty y (hm y List.mem_cons_self))).2
            have e : T2 (vecs (y :: m)) = cA (optV y.1 y.2.1 y.2.2) + T2 (vecs m) := by simp [T2, vecs]
            rw [e, List.length_cons]; push_cast; linarith
      exact this l fun _ h => h
    rw [← T2e] at hT
    have n2 : (0 : ℤ) < (n : ℤ) ^ 2 := by have : 0 < n := by omega
                                          positivity
    set T := T2 (vecs l)
    have T1 : 2000 * (n : ℤ) ^ 2 ≤ T := by linarith
    have T0 : (1 : ℤ) ≤ T := by linarith
    have q1 : 64 * (l.length : ℤ) * (n : ℤ) ^ 2 ≤ 64 * T * (n : ℤ) ^ 2 := by gcongr
    have q2 : T * (2000 * (n : ℤ) ^ 2) ≤ T * T := by gcongr
    have q3 : 1 * (n : ℤ) ^ 2 ≤ T * (n : ℤ) ^ 2 := by gcongr
    linarith

end Fences

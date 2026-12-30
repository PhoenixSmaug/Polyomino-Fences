import Fences.Gl14

/-!
# PocketSumStatement, part 3: the sum of the pockets
-/

namespace Fences
open Finset Win

/-- sums over the shifted index -/
theorem sum_shift {N : ℕ} (_hN : 0 < N) (f : ℕ → ℤ) : ∑ i ∈ range N, f ((i + 1) % N) = ∑ i ∈ range N, f i := by
  have h := sum_period (N := N) (fun l => f (l % N)) (fun l => by simp only [Nat.add_mod_right]) 1
  rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left] at h
  have e1 : ∑ i ∈ range N, f ((i + 1) % N) = ∑ i ∈ range N, f ((1 + i) % N) := sum_congr rfl fun i _ => by rw [add_comm]
  rw [e1, h]; exact sum_congr rfl fun i hi => by rw [Nat.mod_eq_of_lt (mem_range.mp hi)]

open Classical in
/-- position in the arc: 0 first diagonal, 1 pure, 2 last diagonal or corner -/
noncomputable def kap (t : Tag) : ℕ := if Pure t then 1 else if t.2.2 = 0 ∧ (ur t.2.1 t.1).2 < 0 then 0 else 2

theorem kap_one (t : Tag) : kap t = 1 ↔ Pure t := by unfold kap; split_ifs <;> simp_all

section
variable {n : ℕ} {M : Multiset (Vec × ℤ)} {E : Fin 4 → List Vec} {K : Fin 4 → List (Vec × ℤ)}

theorem kap_K (hB : IsBalanced n M E K) (q : Fin 4) : ∀ x ∈ ((K q).map fun x => ((x.1, q, x.2) : Tag)).map kap, x = 2 := by
  intro x hx
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ht
  have hD : y.2 ≠ 0 := by rcases K_D hB hy with h | h <;> rw [h] <;> norm_num
  unfold kap; rw [ite_eq_right (fun h => hD h.1), ite_eq_right (fun h => hD h.1)]

theorem kap_block (hI : IsInput n M) (hB : IsBalanced n M E K) (q : Fin 4) :
    (((E q).map (fun v => ((v, q, (0 : ℤ)) : Tag)) ++ (K q).map fun x => ((x.1, q, x.2) : Tag)).map kap).Pairwise (· ≤ ·) := by
  have h2 : ∀ t, kap t ≤ 2 := fun t => by unfold kap; split_ifs <;> omega
  rw [List.map_append, List.pairwise_append]
  refine ⟨?_, ?_, fun x hx y hy => ?_⟩
  · rw [List.map_map, List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (hB.sorted q)
    intro v w hv hw h
    obtain ⟨x, y, rfl, p1, p2, _⟩ := frame_E hI hB hv; obtain ⟨x', y', rfl, p1', p2', _⟩ := frame_E hI hB hw
    rw [rot_det] at h; simp only [det] at h
    obtain ⟨c1, c2⟩ := cls_wide p2; obtain ⟨c3, c4⟩ := cls_wide p2'
    have a := abs_cases y; have b := abs_cases y'
    simp only [Function.comp_apply, kap, Pure, cA_rot, cC_rot, c1, c2, c3, c4, ur_rot, true_and]
    split_ifs with h1 h3 h4 h5 h6 h7 <;> try omega
    · -- pure before the first diagonal
      exfalso
      have : y' = -x' := by omega
      subst this
      have := mul_pos p1' (show 0 < x + y by omega); linarith
    · exfalso
      have : y = x := by omega
      subst this
      have := mul_pos p1 (show 0 < x' - y' by omega); linarith
    · exfalso
      have : y = x := by omega
      subst this
      have := mul_pos p1 (show 0 < x' - y' by omega); linarith
  · refine List.pairwise_of_forall_mem_list fun a ha b hb => ?_
    rw [kap_K hB q a ha, kap_K hB q b hb]
  · rw [kap_K hB q y hy]
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx; exact h2 t

theorem lst_K (hB : IsBalanced n M E K) (q : Fin 4) (s : Bool) : lst s (((K q).map fun x => ((x.1, q, x.2) : Tag)).map kap) = false := by
  have key : ∀ l : List ℕ, (∀ x ∈ l, x = 2) → ∀ s, l ≠ [] → lst s l = false := by
    intro l
    induction l with
    | nil => intro _ _ h; exact absurd rfl h
    | cons x l ih =>
      intro h s _
      cases l with
      | nil => simp [lst, h x (by simp)]
      | cons y l => exact ih (fun z hz => h z (List.mem_cons_of_mem _ hz)) (decide (x = 1)) (by simp)
  exact key _ (kap_K hB q) s (by simpa using K_ne hB q)

theorem chg_ring (hI : IsInput n M) (hB : IsBalanced n M E K) : chg false ((ringTag E K).map kap) ≤ 8 ∧ 0 < (ringTag E K).length ∧
    ((ringTag E K).map kap).getD ((ringTag E K).length - 1) 0 ≠ 1 := by
  have b := fun q => chg_sorted _ (kap_block hI hB q)
  have s := fun q s => lst_K hB q s
  refine ⟨?_, ?_, ?_⟩
  · unfold ringTag
    simp only [List.map_append] at b ⊢
    simp only [chg_append, lst_append, s] at b ⊢
    have := b 0; have := b 1; have := b 2; have := b 3; omega
  · unfold ringTag
    have := List.length_pos_iff.mpr (K_ne hB 3)
    simp only [List.length_append, List.length_map]; omega
  · have hne : (ringTag E K) ≠ [] := by
      unfold ringTag; simp [K_ne hB 3]
    have hl : ((ringTag E K).map kap).getD ((ringTag E K).length - 1) 0 = ((ringTag E K).map kap).getLast (by simpa using hne) := by
      rw [List.getLast_eq_getElem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by have := List.length_pos_iff.mpr hne; simp; omega), Option.getD_some]
      simp only [List.length_map]
    rw [hl]
    have : ((ringTag E K).map kap).getLast (by simpa using hne) ∈ ((K 3).map fun x => ((x.1, 3, x.2) : Tag)).map kap := by
      have e : (ringTag E K).map kap = ((((E 0).map (fun v => ((v, 0, (0 : ℤ)) : Tag)) ++ (K 0).map (fun x => ((x.1, 0, x.2) : Tag))) ++
          ((E 1).map (fun v => ((v, 1, (0 : ℤ)) : Tag)) ++ (K 1).map (fun x => ((x.1, 1, x.2) : Tag))) ++
          ((E 2).map (fun v => ((v, 2, (0 : ℤ)) : Tag)) ++ (K 2).map (fun x => ((x.1, 2, x.2) : Tag))) ++ (E 3).map (fun v => ((v, 3, (0 : ℤ)) : Tag))).map kap) ++
          ((K 3).map fun x => ((x.1, 3, x.2) : Tag)).map kap := by
        rw [← List.map_append]; simp [ringTag]
      simp only [e]
      rw [List.getLast_append_of_ne_nil _ (by simpa using K_ne hB 3)]; exact List.getLast_mem _
    rw [kap_K hB 3 _ this]; norm_num
end

theorem pocket_sum : PocketSumStatement := by
  classical
  intro n l S X E K P a k q hn hG hC hB hF hO hL hS hdis
  have hI := input n l X hn hG hC
  obtain ⟨hperm, htag⟩ := hF
  obtain ⟨g1, g2, g3⟩ := chg_ring hI hB
  set T := ringTag E K with hT
  have hST : S.length = T.length := by have := congrArg List.length htag; simpa using this
  have hSl : S.length = l.length := hperm.length_eq
  set N := l.length with hN
  have hNT : T.length = N := by omega
  rw [hNT] at g2 g3
  have hmod : ∀ i, (i + 1) % N < N := fun i => Nat.mod_lt _ g2
  have hn' : (50 : ℤ) ≤ n := by exact_mod_cast hn
  -- the size of the ring
  have hN4 : 100 * n ^ 2 ≤ N := by
    have h3 := hI.steep.trans (Multiset.count_le_card _ _)
    unfold inputM at h3; rw [Multiset.coe_card, List.length_map] at h3; exact h3
  have hn2 : 50 * n ≤ n ^ 2 := by nlinarith
  have hR : IsRing n N P a k := ⟨by omega, hL.piece, hL.opt, hL.link, hdis⟩
  have hpk := pocket_statement_proof n N P a k hR
  -- vectors
  have hv : ∀ i (h : i < N), optV (P i) (a i) (k i) = (T[i]'(by omega)).1 := by
    intro i h
    have := congrArg (fun L => L[i]?) hL.vec
    simp only [List.getElem?_map, List.getElem?_range h, Option.map_some] at this
    rw [List.getElem?_eq_getElem (show i < (ringTag E K).length by rw [← hT]; omega), Option.some.injEq] at this
    exact congrArg Prod.fst this
  have hty : ∀ i (h : i < N), tagOf (S[i]'(by omega)) = (cls (T[i]'(by omega)).1, (T[i]'(by omega)).2.2) := by
    intro i h
    have := congrArg (fun L => L[i]?) htag
    simp only [List.getElem?_map, List.getElem?_eq_getElem (show i < S.length by omega), List.getElem?_eq_getElem (show i < T.length by omega), Option.map_some, Option.some.injEq] at this
    exact this
  have hmem : ∀ i (h : i < N), S[i]'(by omega) ∈ l := fun i h => hperm.mem_iff.mp (List.getElem_mem _)
  obtain ⟨Dx, hD1, hD2⟩ := hG.large
  have hT2 : 36 * (n : ℤ) ^ 2 < T2 (vecs l) := by
    have hDx : 0 ≤ Dx := by
      have h0 := hmem 0 g2
      have := hD1 _ h0 _ _ (hG.sel.options _ h0).2; linarith
    have : (n : ℤ) ^ 2 ≤ (n : ℤ) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have : 0 < (n : ℤ) ^ 2 := by positivity
    linarith
  -- the exceptional piece
  let ex : ℕ → Prop := fun i => ∃ h : i < S.length, S[i].1 = X
  let wd : Tag → ℤ := fun t => if cA t.1 = cC t.1 then cA t.1 else 0
  let W : ℕ → ℤ := fun i => wd (T.getD i (0, 0, 0))
  let pr : ℕ → Prop := fun i => (T.map kap).getD i 0 = 1
  have gd : ∀ i (h : i < N), T.getD i (0, 0, 0) = T[i]'(by omega) := fun i h => by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  have hpr : ∀ i (h : i < N), pr i ↔ Pure (T[i]'(by omega)) := by
    intro i h
    simp only [pr]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by omega), Option.map_some, Option.getD_some]; exact kap_one _
  have wd0 : ∀ i, 0 ≤ W i := fun i => by simp only [W, wd]; split_ifs; exacts [cA_nonneg _, le_rfl]
  -- one pair
  have pair : ∀ i ∈ range N, ((pocket (P i) (P ((i + 1) % N))).ncard : ℤ) ≤
      (n : ℤ) ^ 2 * ((if ex i then 1 else 0) + if ex ((i + 1) % N) then 1 else 0) + (n : ℤ) ^ 2 * (if decide (pr i) = decide (pr ((i + 1) % N)) then 0 else 1) +
        (W i ^ 2 + W ((i + 1) % N) ^ 2) := by
    intro i hi
    have hi := mem_range.mp hi
    have hj := hmod i
    obtain ⟨_, p2, p3⟩ := hpk i hi
    have p2' : ((pocket (P i) (P ((i + 1) % N))).ncard : ℤ) ≤ (n : ℤ) ^ 2 := by exact_mod_cast p2
    have sq1 := sq_nonneg (W i); have sq2 := sq_nonneg (W ((i + 1) % N)); have sq3 := sq_nonneg (n : ℤ)
    by_cases x1 : ex i
    · rw [ite_eq_left x1]
      have : (0 : ℤ) ≤ (if ex ((i + 1) % N) then 1 else 0) := by split_ifs <;> norm_num
      have : (0 : ℤ) ≤ (if decide (pr i) = decide (pr ((i + 1) % N)) then 0 else 1) := by split_ifs <;> norm_num
      nlinarith
    by_cases x2 : ex ((i + 1) % N)
    · rw [ite_eq_right x1, ite_eq_left x2]
      have : (0 : ℤ) ≤ (if decide (pr i) = decide (pr ((i + 1) % N)) then 0 else 1) := by split_ifs <;> norm_num
      nlinarith
    rw [ite_eq_right x1, ite_eq_right x2]
    by_cases x3 : decide (pr i) = decide (pr ((i + 1) % N))
    swap
    · rw [ite_eq_right x3]; linarith
    rw [ite_eq_left x3]
    have hne : i ≠ (i + 1) % N := by
      intro h
      rcases Nat.lt_or_ge (i + 1) N with h' | h'
      · rw [Nat.mod_eq_of_lt h'] at h; omega
      · rw [show i + 1 = N by omega, Nat.mod_self] at h; omega
    have hpair : Pr n (P i) (P ((i + 1) % N)) (a i) (a ((i + 1) % N)) (k i) (k ((i + 1) % N)) :=
      ⟨hL.piece i hi, hL.piece _ hj, hdis i hi _ hj hne, hL.opt i hi, hL.opt _ hj, hL.link i hi⟩
    have d1 := (hS i (by omega)).defi _ _ (hG.small _ (hmem i hi) fun h => x1 ⟨by omega, h⟩)
    have d2 := (hS _ (by omega)).defi _ _ (hG.small _ (hmem _ hj) fun h => x2 ⟨by omega, h⟩)
    simp only at d1 d2
    by_cases x4 : pr i
    · -- two pure vectors
      have x5 : pr ((i + 1) % N) := by rw [decide_eq_true x4] at x3; exact of_decide_eq_true x3.symm
      have hlt : i + 1 < N := by
        by_contra h
        have : i = N - 1 := by omega
        rw [this] at x4; exact g3 x4
      have hone : ∀ e, rc e ∈ P i → lc e ∈ P ((i + 1) % N) → e = It (P i) (a i) (k i) := by
        rw [Nat.mod_eq_of_lt hlt] at x5 hpair d2 ⊢
        have y4 := (hpr i hi).mp x4; have y5 := (hpr _ hlt).mp x5
        have hnb := List.isChain_iff_getElem.mp (nb_chain hB) i (by rw [← hT]; omega) y4 y5
        obtain ⟨hdot, u, u1, u2, u3⟩ := common_support hn hG hC hB y4 y5 hnb
        have o := hO i (by omega) (by rw [← hT]; omega) y4 y5
        have v1 := hv i hi; have v2 := hv _ hlt
        rcases o with ⟨o1, o2⟩ | o
        · refine same_direction (vecs l) _ _ _ _ _ _ (36 * (n : ℤ) ^ 2) hpair.hP.2 hpair.hQ.2 hpair.dis hpair.ho hpair.ho' hpair.link (by positivity) d1 d2 ?_ ?_ ?_
          · rw [v1, v2]; exact o1
          · rw [v1, v2]; exact hdot
          · rw [v1]; refine lt_of_le_of_lt (le_of_eq (by ring)) o2
        · have big : ∀ j (h : j < N), 36 * (n : ℤ) ^ 2 < GG (vecs l) (optV (P j) (a j) (k j)) := by
            intro j h
            have b1 := GG_lower (vecs l) (optV (P j) (a j) (k j))
            have b2 : 1 ≤ cA (optV (P j) (a j) (k j)) + cC (optV (P j) (a j) (k j)) := by
              have b3 := (hS j (by omega)).tag
              have b4 := (hI.shape _ (show tagOf S[j] ∈ inputM l by unfold inputM; rw [Multiset.mem_coe]; exact List.mem_map_of_mem (hmem j h))).2.2.1
              rw [← b3] at b4
              have b5 : 0 < cA (optV (P j) (a j) (k j)) := b4
              have := cC_nonneg (optV (P j) (a j) (k j)); omega
            have b6 := mul_le_mul_of_nonneg_right b2 (show 0 ≤ T2 (vecs l) by linarith [show 0 ≤ 36 * (n : ℤ) ^ 2 by positivity])
            linarith
          refine hpair.no_contact u1 (by rw [v1]; exact u2) (by rw [v2]; exact u3) d1 d2 (big i hi) (big _ hlt) ?_
          rcases o with o | o
          · exact .inl ((hS i (by omega)).clean _ o)
          · exact .inr ((hS (i + 1) (by omega)).clean _ o)
      rw [p3 fun d e h1 h2 h3 h4 => (hone d h1 h2).trans (hone e h3 h4).symm]
      simp; linarith
    · -- two diagonal vectors
      have x5 : ¬ pr ((i + 1) % N) := by rw [decide_eq_false x4] at x3; exact of_decide_eq_false x3.symm
      have dg : ∀ j (h : j < N), ¬ pr j → ¬ ex j → cA (optV (P j) (a j) (k j)) = cC (optV (P j) (a j) (k j)) := by
        intro j h h1 h2
        rw [hpr j h] at h1
        rw [hv j h]
        by_contra hc
        by_cases hD : (T[j]'(by omega)).2.2 = 0
        · exact h1 ⟨hD, lt_of_le_of_ne (cC_le_cA _) (Ne.symm hc)⟩
        · refine h2 ⟨by omega, hG.second _ (hmem j h) ?_ ?_⟩
          · rw [show optD _ _ _ = _ from congrArg Prod.snd (hty j h)]; exact hD
          · have e1 : cA (optV S[j].1 S[j].2.1 S[j].2.2) = _ := congrArg (fun x => x.1.1) (hty j h)
            have e2 : cC (optV S[j].1 S[j].2.1 S[j].2.2) = _ := congrArg (fun x => x.1.2) (hty j h)
            rw [e1, e2]; exact hc
      have c1 := dg i hi x4 x1; have c2 := dg _ hj x5 x2
      have h := hpair.diag d1 d2 hT2 c1 c2
      have w : ∀ j (h : j < N), cA (optV (P j) (a j) (k j)) = cC (optV (P j) (a j) (k j)) → W j = cA (optV (P j) (a j) (k j)) := by
        intro j h h1
        simp only [W, wd]; rw [gd j h]; rw [hv j h] at h1 ⊢; rw [ite_eq_left h1]
      rw [w i hi c1, w _ hj c2]; linarith
  refine (sum_le_sum pair).trans ?_
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib, sum_add_distrib, sum_shift g2 (fun i => if ex i then 1 else 0), sum_shift g2 (fun i => W i ^ 2)]
  -- at most one exceptional index
  have s1 : ∑ i ∈ range N, (if ex i then (1 : ℤ) else 0) ≤ 1 := by
    rw [sum_boole]
    have : ((range N).filter ex).card ≤ 1 := by
      refine card_le_one.mpr fun i hi j hj => ?_
      obtain ⟨i1, i2, i3⟩ := mem_filter.mp hi; obtain ⟨j1, j2, j3⟩ := mem_filter.mp hj
      have hpw : S.Pairwise fun x y => ¬ Congruent x.1 y.1 := (hperm.pairwise_iff fun h h' => h h'.symm).mpr hG.sel.distinct
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · exact List.pairwise_iff_getElem.mp hpw i j i2 j2 h (by rw [i3, j3]; exact Congruent.refl X)
      · exact List.pairwise_iff_getElem.mp hpw j i j2 i2 h (by rw [i3, j3]; exact Congruent.refl X)
    exact_mod_cast this
  have s2 : ∑ i ∈ range N, (if decide (pr i) = decide (pr ((i + 1) % N)) then (0 : ℤ) else 1) ≤ 8 := by
    have hl : (T.map kap).length = N := by rw [List.length_map]; exact hNT
    have := chg_cycle (T.map kap) (by omega) (by rw [hl]; exact g3)
    rw [hl] at this
    have h8 : ∑ i ∈ range N, (if decide (pr i) = decide (pr ((i + 1) % N)) then 0 else 1) ≤ 8 := by
      refine le_trans (le_of_eq ?_) g1
      rw [← this]
    exact_mod_cast h8
  have s3 : ∑ i ∈ range N, W i ^ 2 ≤ n * (6 * n + 3) := by
    have h1 : ∑ i ∈ range N, W i ^ 2 ≤ ∑ i ∈ range N, (n : ℤ) * W i := by
      refine sum_le_sum fun i hi => ?_
      have hi := mem_range.mp hi
      have : W i ≤ n := by
        simp only [W, wd]; rw [gd i hi]; split_ifs with h
        · have := (hI.shape _ (show tagOf S[i] ∈ inputM l by unfold inputM; rw [Multiset.mem_coe]; exact List.mem_map_of_mem (hmem i hi))).2.2.2
          rw [hty i hi] at this; simp only [cls] at this; omega
        · linarith
      have := mul_le_mul_of_nonneg_right this (wd0 i); rw [sq]; exact this
    refine h1.trans ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    have h2 := sum_range_getD T (0, 0, 0) wd
    rw [hNT] at h2
    rw [show ∑ i ∈ range N, W i = _ from h2]
    refine le_trans (le_of_eq ?_) hG.diag
    rw [← ring_diag hB]; unfold diag2
    rw [filter_sum, ← tag_fst, List.map_map]; rfl
  have k0 := sq_nonneg (n : ℤ)
  have k1 := mul_le_mul_of_nonneg_left (add_le_add s1 s1) k0
  have k2 := mul_le_mul_of_nonneg_left s2 k0
  nlinarith

end Fences

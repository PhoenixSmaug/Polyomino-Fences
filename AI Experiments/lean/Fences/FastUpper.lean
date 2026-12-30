import Fences.FastPass

/-!
# The upper bound from the parts of the fast pass
-/

namespace Fences.Fast
open Finset

/-- the first `q` states are treated, with the results `rs` -/
def Done (B : BigData) (δ n k0 q : ℕ) (rs : List Res) : Prop :=
  ∃ Cs, List.Forall₂ (fun L C => candL (wTab B.P.L) B.A δ L = some C) ((vis (n - k0) ((genS k0 start).take q)).filter (accept n)) Cs ∧
    Counts Cs (rs.flatMap (·.1)) (rs.map (·.2)).sum

theorem done_zero (B : BigData) (δ n k0 : ℕ) : Done B δ n k0 0 [] := ⟨[], by simp [vis], by simp [expand], rfl⟩

theorem Done.step {B : BigData} {δ n k0 p q : ℕ} {rs : List Res} {r : Res} (h : Done B δ n k0 p rs) (hpq : p ≤ q)
    (hr : partF B.P.L B.A δ n k0 p q r = true) : Done B δ n k0 q (rs ++ [r]) := by
  obtain ⟨Cs, h1, h2⟩ := h
  obtain ⟨Cs', h3, h4⟩ := partF_spec hr
  have e : (genS k0 start).take q = (genS k0 start).take p ++ ((genS k0 start).take q).drop p := by
    conv_lhs => rw [← List.take_append_drop p ((genS k0 start).take q)]
    rw [List.take_take, min_eq_left hpq]
  refine ⟨Cs ++ Cs', ?_, ?_, ?_⟩
  · rw [e, vis, List.flatMap_append, List.filter_append]; exact List.rel_append h1 h3
  · rw [List.map_append, List.flatMap_append]
    have : ∀ T T' : List (List Tup × ℕ), expand (T ++ T') = expand T ++ expand T' := fun T T' => List.flatMap_append
    rw [this]; exact h2.perm.append (by simpa using h4.perm)
  · rw [List.map_append, List.sum_append, h2.dd, h4.dd]; simp

/-! ### The complete list of options of a piece: the list of the program and all omitted options -/

/-- all tuples within the bounds -/
def tbL (A : ℕ) : List Tup := (List.range (A + 1)).flatMap fun a => (List.range (A + 1)).flatMap fun c => (irange (-302) 302).flatMap fun D =>
  [0, 1].flatMap fun B => (irange (-110000) 110000).map fun d => ⟨a, c, D, B, d⟩

theorem mem_tbL {Lr : List Cls} {A : ℕ} {t : Tup} (h : Tb Lr A t) (hB : t.B < 2) : t ∈ tbL A := by
  obtain ⟨a, c, D, B, d⟩ := t
  have h1 := h.c; have h2 := h.a; have h3 := h.D; have h4 := h.d
  rw [abs_le] at h3 h4
  simp only at h1 h2 h3 h4 hB
  unfold tbL
  refine List.mem_flatMap.mpr ⟨a, List.mem_range.mpr (by omega), List.mem_flatMap.mpr ⟨c, List.mem_range.mpr (by omega), List.mem_flatMap.mpr ⟨D, mem_irange.mpr h3,
    List.mem_flatMap.mpr ⟨B, by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega, List.mem_map.mpr ⟨d, mem_irange.mpr h4, rfl⟩⟩⟩⟩⟩

noncomputable def full (Lr : List Cls) (A δ : ℕ) (C : List Tup) : List Tup :=
  C ++ (tbL A).filter fun t => @decide (Tb Lr A t ∧ ∃ c ∈ C, gOf Lr t.a t.c + δ < gOf Lr c.a c.c) (Classical.propDecidable _)

theorem mem_full {Lr : List Cls} {A δ : ℕ} {C : List Tup} {t : Tup} (h : t ∈ full Lr A δ C) :
    t ∈ C ∨ (Tb Lr A t ∧ ∃ c ∈ C, gOf Lr t.a t.c + δ < gOf Lr c.a c.c) := by
  unfold full at h
  rcases List.mem_append.mp h with h | h
  · exact .inl h
  · exact .inr (@of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp h).2)

theorem full_of {Lr : List Cls} {A δ : ℕ} {C : List Tup} {t : Tup} (h : Dom Lr δ C t) (ht : Tb Lr A t) (hB : t.B < 2) : CovT (full Lr A δ C) t := by
  rcases h with ⟨u, hu, h⟩ | h
  · exact ⟨u, List.mem_append_left _ hu, h⟩
  · exact CovT_self (List.mem_append_right _ (List.mem_filter.mpr ⟨mem_tbL ht hB, @decide_eq_true _ (Classical.propDecidable _) ⟨ht, h⟩⟩))

theorem gOf_zero (Lr : List Cls) : gOf Lr 0 0 = 0 := by
  unfold gOf; refine List.sum_eq_zero ?_
  intro x hx; obtain ⟨w, _, rfl⟩ := List.mem_map.mp hx; simp [phiC]

theorem zipWith_maps {α β γ δ : Type} (f : β → γ → δ) (g : α → β) (h : α → γ) : ∀ l : List α, List.zipWith f (l.map g) (l.map h) = l.map fun a => f (g a) (h a)
  | [] => rfl
  | a :: l => by simp only [List.map_cons, List.zipWith_cons_cons, zipWith_maps f g h l]

theorem perm_map_exists {α β : Type} (f : α → β) {l : List α} {l' : List β} (h : (l.map f).Perm l') : ∃ m : List α, m.Perm l ∧ m.map f = l' := by
  have h2 : List.Forall₂ (fun b a => b = f a) (l.map f) l := by
    rw [List.forall₂_map_left_iff]; exact List.forall₂_same.mpr fun _ _ => rfl
  obtain ⟨m, h3, h4⟩ := List.perm_comp_forall₂ h.symm h2
  refine ⟨m, h4, ?_⟩
  clear h4 h2 h
  induction h3 with
  | nil => rfl
  | cons h _ ih => rw [List.map_cons, ← h, ih]

theorem sum_range_list {M : Type} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) : ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

/-- **Upper bound from the fast pass.** -/
theorem upper_bound_fast {n k0 q δ : ℕ} (hn : 1 ≤ n) (hn31 : n ≤ 31) (hk0 : k0 ≤ n) {B : BigData} {rs : List Res} {a : Acc} (h : Done B δ n k0 q rs)
    (hq : (genS k0 start).length ≤ q) (hf : finF B n δ rs a = true) {ord : ℕ → List (ℕ × List Tup)}
    (hc : ∀ i < (pairs B.core).length, coreF B a (ord i) i = true)
    {F : Finset (Finset Cell)} (hF : IsFence n F) {R : Finset Cell} (hR : IsRegion F R) : R.card < B.P.T := by
  classical
  obtain ⟨Cs, hCs, hcnt⟩ := h
  rw [List.take_of_length_le hq] at hCs
  set Ls := (vis (n - k0) (genS k0 start)).filter (accept n) with hLs
  -- the checks
  simp only [finF, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true'] at hf
  obtain ⟨⟨⟨⟨⟨heq, hfin⟩, hmar⟩, hA⟩, hcount⟩, hne⟩ := hf
  have ha : accOf B rs = a := by
    simp only [Acc.eqb, Bool.and_eq_true, decide_eq_true_eq] at heq
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := heq
    cases hx : accOf B rs; cases a; rw [hx] at h1 h2 h3 h4; simp only at h1 h2 h3 h4; subst h1 h2 h3 h4; rfl
  simp only [finOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hfin
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hH, hHL⟩, hLc⟩, hT4⟩, htab⟩, _⟩, hlow⟩, hjoin1⟩, hjoin2⟩, hgmax⟩, hasc⟩, hdrop⟩, houter⟩ := hfin
  have hc' : ∀ e ∈ pairs B.core, ∃ srt : List (ℕ × List Tup), a.tys.Perm srt ∧ budOf B.P (srt.map fun ty => (ty.1, ty.2.map B.P.so)) a.dd e.1 e.2 ≤ B.drop ∧
      (interval B.P B.A B.R B.cert (srt.map fun ty => (ty.1, ty.2.map B.P.so)) a.dd e.1 e.2).1 = true := by
    intro e he
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    have := hc i hi
    simp only [coreF, List.getElem?_eq_getElem hi, Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨ord i, (List.isPerm_iff.mp this.1).symm, this.2.1, this.2.2⟩
  simp only [marginOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hmar
  obtain ⟨⟨⟨⟨hl1, hl12⟩, _⟩, hmc⟩, hmo⟩ := hmar
  have hlen : Ls.length = Cs.length := hCs.length_eq
  have hcand : ∀ i (hi : i < Ls.length), candL (wTab B.P.L) B.A δ Ls[i] = some (Cs[i]'(hlen ▸ hi)) := fun i hi => hCs.get hi (hlen ▸ hi)
  have hNcount : Cs.length < 2 ^ B.P.bits := by
    refine lt_of_eq_of_lt ?_ hcount
    have h1 := hcnt.perm.length_eq
    rw [List.length_map] at h1; rw [h1]
    unfold expand; rw [List.length_flatMap]; simp
  -- the number of the piece for each representative
  have hidx : ∀ k ∈ repsN n, ∃ i, ∃ hi : i < Ls.length, Congruent Ls[i].toFinset (decodeN n k).toFinset := by
    intro k hk
    obtain ⟨L, hL, h1, h2⟩ := piece_complete hn hn31 (rep_spec n hn (by omega) k hk).poly (j := k0) (k := n - k0) (by omega)
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem (List.mem_filter.mpr ⟨hL, h1⟩ : L ∈ Ls)
    exact ⟨i, hi, by rw [e]; exact h2⟩
  choose! ix hix hixc using hidx
  have hinj : ∀ k ∈ repsN n, ∀ k' ∈ repsN n, ix k = ix k' → k = k' := by
    intro k hk k' hk' e
    have h1 := hixc k hk; have h2 := hixc k' hk'
    simp only [← e] at h2
    have r1 := rep_spec n hn (by omega) k hk; have r2 := rep_spec n hn (by omega) k' hk'
    have := canon_congr r1.nd r2.nd (by intro h; have := decodeN_length n k; rw [h] at this; simp at this; omega)
      (box_small (by omega) r1.box) (box_small (by omega) r2.box) (h1.symm.trans h2)
    rw [r1.can, r2.can] at this; exact this
  let opt : ℕ → List Tup := fun k => full B.P.L B.A δ (Cs.getD (ix k) [])
  have hget : ∀ k ∈ repsN n, ∃ hi : ix k < Ls.length, Cs.getD (ix k) [] = Cs[ix k]'(hlen ▸ hi) := fun k hk => ⟨hix k hk, by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlen ▸ hix k hk)]; rfl⟩
  have hspec := fun i (hi : i < Ls.length) => candL_spec hA (hcand i hi)
  have hnullTb : Tb B.P.L B.A null := ⟨le_rfl, Nat.zero_le _, by simp [null], by simp [null]⟩
  have hnullF : ∀ i (hi : i < Ls.length), null ∈ full B.P.L B.A δ (Cs[i]'(hlen ▸ hi)) := by
    intro i hi
    obtain ⟨c, hc, h⟩ := (hspec i hi).2.1
    refine List.mem_append_right _ (List.mem_filter.mpr ⟨mem_tbL hnullTb (by simp [null]), @decide_eq_true _ (Classical.propDecidable _) ⟨hnullTb, c, hc, ?_⟩⟩)
    show gOf B.P.L 0 0 + δ < _; rw [gOf_zero, zero_add]; exact h
  have hfullTb : ∀ i (hi : i < Ls.length), ∀ t ∈ full B.P.L B.A δ (Cs[i]'(hlen ▸ hi)), Tb B.P.L B.A t := by
    intro i hi t ht
    rcases mem_full ht with h | h; exacts [(hspec i hi).2.2 t h, h.1]
  have hRlen : (repsN n).length ≤ Cs.length := by
    rw [← hlen, ← List.length_map (f := ix), ← List.length_range (n := Ls.length)]
    refine (List.Nodup.subperm (List.Nodup.map_on hinj (repsN_nodup n)) ?_).length_le
    intro i hi; obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hi; exact List.mem_range.mpr (hix k hk)
  refine core' hn (by omega) (P := B.P) (A := B.A) (opt := opt) (fun k hk => ?_) hH hHL hLc (fun k hk t ht => ?_) (by omega) hT4 ?_ hF hR
  · obtain ⟨hi, e⟩ := hget k hk
    simp only [opt, e]
    refine ⟨.inl (hnullF _ hi), fun Q hQ d j ho => ?_⟩
    obtain ⟨h1, h2⟩ := (hspec _ hi).1 Q ((hixc k hk).trans hQ) d j ho
    exact full_of h1 h2 (Nat.mod_lt _ (by norm_num))
  · obtain ⟨hi, e⟩ := hget k hk
    simp only [opt, e] at ht
    exact (hfullTb _ hi t ht).a
  -- step 1
  intro ch0 hch0 hD0 hB0 hT0
  rw [List.forall₂_map_left_iff] at hch0
  have hl0 := hch0.length_eq
  -- one option for each number
  let t : ℕ → Tup := fun i => if h : ∃ j, ∃ hj : j < (repsN n).length, ix (repsN n)[j] = i then ch0[h.choose]'(by rw [← hl0]; exact h.choose_spec.choose) else null
  have ht1 : ∀ j (hj : j < (repsN n).length), t (ix (repsN n)[j]) = ch0[j]'(hl0 ▸ hj) := by
    intro j hj
    have hex : ∃ j', ∃ hj' : j' < (repsN n).length, ix (repsN n)[j'] = ix (repsN n)[j] := ⟨j, hj, rfl⟩
    have e1 : t (ix (repsN n)[j]) = ch0[hex.choose]'(by rw [← hl0]; exact hex.choose_spec.choose) := dite_eq_left hex
    have e2 : hex.choose = j := by
      have h1 := hex.choose_spec.choose_spec
      have h2 := hinj _ (List.getElem_mem _) _ (List.getElem_mem _) h1
      exact (List.Nodup.getElem_inj_iff (repsN_nodup n)).mp h2
    rw [e1]; congr 1
  have ht2 : ∀ i, (¬ ∃ j, ∃ hj : j < (repsN n).length, ix (repsN n)[j] = i) → t i = null := fun i h => dite_eq_right h
  have htF : ∀ i (hi : i < Ls.length), t i ∈ full B.P.L B.A δ (Cs[i]'(hlen ▸ hi)) := by
    intro i hi
    by_cases h : ∃ j, ∃ hj : j < (repsN n).length, ix (repsN n)[j] = i
    · obtain ⟨j, hj, rfl⟩ := h
      rw [ht1 j hj]
      have := hch0.get hj (hl0 ▸ hj)
      obtain ⟨_, e⟩ := hget (repsN n)[j] (List.getElem_mem _)
      simp only [opt, List.get_eq_getElem, e] at this
      exact this
    · rw [ht2 i h]; exact hnullF i hi
  have hsum : ∀ {M : Type} [AddCommMonoid M] (f : Tup → M), f null = 0 → (((List.range Cs.length).map t).map f).sum = (ch0.map f).sum := by
    intro M _ f h0
    have e1 : (((List.range Cs.length).map t).map f).sum = ∑ i ∈ Finset.range Cs.length, f (t i) := by
      rw [List.map_map]; exact sum_range_list _ _
    have e2 : (ch0.map f).sum = ∑ j : Fin (repsN n).length, f (ch0[j.1]'(hl0 ▸ j.2)) := by
      rw [← Fin.sum_univ_fun_getElem ch0 f]
      exact (Fintype.sum_equiv (finCongr hl0) _ _ fun _ => rfl).symm
    rw [e1, e2]
    symm
    refine Finset.sum_of_injOn (fun j : Fin (repsN n).length => ix (repsN n)[j.1]) ?_ ?_ ?_ ?_
    · intro j _ j' _ e
      have := hinj _ (List.getElem_mem _) _ (List.getElem_mem _) e
      exact Fin.ext ((List.Nodup.getElem_inj_iff (repsN_nodup n)).mp this)
    · intro j _
      simp only [Finset.coe_range, Set.mem_Iio]; rw [← hlen]; exact hix _ (List.getElem_mem _)
    · intro i _ hi
      rw [ht2 i ?_, h0]
      rintro ⟨j, hj, e⟩
      exact hi ⟨⟨j, hj⟩, by simp, e⟩
    · intro j _; exact (congrArg f (ht1 j.1 j.2)).symm
  -- the pairs (list of options, choice), in the order of the types
  let Z := Cs.zip ((List.range Cs.length).map t)
  have hZ1 : Z.map (·.1) = Cs := List.map_fst_zip (by simp)
  have hZ2 : Z.map (·.2) = (List.range Cs.length).map t := List.map_snd_zip (by simp)
  have hZ : ∀ z ∈ Z, (∀ c ∈ z.1, Tb B.P.L B.A c) ∧ z.2 ∈ full B.P.L B.A δ z.1 := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
    have hi' : i < Cs.length := by
      have h1 : Z.length = Cs.length := by show (Cs.zip ((List.range Cs.length).map t)).length = _; rw [List.length_zip]; simp
      omega
    have e : Z[i] = (Cs[i], t i) := by
      show (Cs.zip ((List.range Cs.length).map t))[i] = _
      rw [List.getElem_zip, List.getElem_map, List.getElem_range]
    rw [e]
    exact ⟨(hspec i (hlen ▸ hi')).2.2, htF i (hlen ▸ hi')⟩
  obtain ⟨Z', hp, hZ'⟩ := perm_map_exists (fun z : List Tup × Tup => norm z.1) (l := Z) (l' := expand (rs.flatMap (·.1))) (by
    have : Z.map (fun z => norm z.1) = Cs.map norm := by rw [← hZ1, List.map_map]; rfl
    rw [this]; exact hcnt.perm)
  set g : ℕ → ℕ → ℕ := fun a c => (gTab B.P.L B.A).getD (idx a c) 0 with hg
  have hgT : ∀ {t}, Tb B.P.L B.A t → g t.a t.c = gOf B.P.L t.a t.c := fun h => gTab_eq htab h.a h.c
  -- omitted options are far from the best ones
  have hweak : ∀ {c t : Tup} (b : ℤ), Tb B.P.L B.A c → Tb B.P.L B.A t → gOf B.P.L t.a t.c + δ < gOf B.P.L c.a c.c →
      Weak (8 * B.P.H) B.P.mu g B.K (c.shift b) (t.shift b) := by
    intro c t b h1 h2 h3
    have g1 : g (c.shift b).a (c.shift b).c = gOf B.P.L c.a c.c := by show g c.a c.c = _; exact hgT h1
    have g2 : g (t.shift b).a (t.shift b).c = gOf B.P.L t.a t.c := by show g t.a t.c = _; exact hgT h2
    have h3' : (gOf B.P.L t.a t.c : ℤ) + δ + 1 ≤ gOf B.P.L c.a c.c := by exact_mod_cast h3
    have hH' : (0 : ℤ) < B.P.H := by exact_mod_cast hH
    have y1 : -(16 * (B.P.H : ℤ) * (110001 + 302 * B.P.mu.natAbs)) < 8 * B.P.H * ((c.d - B.P.mu * c.D) - (t.d - B.P.mu * t.D)) := by
      have k1 := h1.d; have k2 := h2.d; have k3 := h1.D; have k4 := h2.D
      have m1 : ∀ D : ℤ, |D| ≤ 302 → |B.P.mu * D| ≤ 302 * B.P.mu.natAbs := by
        intro D hD; rw [abs_mul, ← Int.abs_eq_natAbs, mul_comm]; exact mul_le_mul_of_nonneg_right hD (abs_nonneg _)
      have m2 := m1 _ k3; have m3 := m1 _ k4
      rw [abs_le] at k1 k2 m2 m3
      nlinarith
    have hdiff : ∀ lam : ℤ, scT (8 * B.P.H) B.P.mu g lam (c.shift b) - scT (8 * B.P.H) B.P.mu g lam (t.shift b) =
        lam * ((gOf B.P.L c.a c.c : ℤ) - gOf B.P.L t.a t.c) + 8 * B.P.H * ((c.d - B.P.mu * c.D) - (t.d - B.P.mu * t.D)) := by
      intro lam
      rw [scT_shift, scT_shift]; unfold scT; rw [hgT h1, hgT h2]; ring
    have hlam : ∀ lam : ℤ, 0 ≤ lam → lam * (δ + 1) ≤ lam * ((gOf B.P.L c.a c.c : ℤ) - gOf B.P.L t.a t.c) := fun lam h0 =>
      mul_le_mul_of_nonneg_left (by linarith) h0
    refine ⟨by rw [g1, g2]; omega, fun lam hlm => ?_, fun lam hlm1 hlm2 => ?_⟩
    · obtain ⟨p1, p2⟩ := hmo lam hlm
      have := hdiff lam; have := hlam lam p1; linarith
    · have p1 : 0 ≤ lam := hl1.trans hlm1
      have p2 : B.K.lam1 * (δ + 1) ≤ lam * (δ + 1) := mul_le_mul_of_nonneg_right hlm1 (by positivity)
      have p3 : B.K.drop = B.drop := rfl
      have := hdiff lam; have := hlam lam p1; rw [p3]; linarith
  let Zs := Z'.map fun z => (norm z.1, z.2.shift (base z.1))
  have hinit : Inv (8 * B.P.H) B.P.mu g B.K B.A B.init [] := by
    refine ⟨by simp [BigData.init], by simp [BigData.init], ?_, ?_⟩
    · have z : ∀ es : List (ℤ × ℤ), List.Forall₂ (fun s lam => (([] : List Tup).map (scT (8 * B.P.H) B.P.mu g lam)).sum ≤ s)
          (es.map fun _ => 0) (es.map fun e => e.1 + e.2) := by
        intro es; induction es with
        | nil => exact .nil
        | cons e es ih => exact .cons (by simp) ih
      exact z _
    · intro lam _ _ tops h; cases h
      exact ⟨by simp [total, BigData.init], .inl ⟨[], .nil, [], rfl, by simp, rfl⟩⟩
  have hinv := foldK_inv (K := B.K) hdrop Zs B.init [] (by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
    obtain ⟨h1, h2⟩ := hZ y (hp.mem_iff.mp hy)
    refine ⟨fun u hu => ?_, ?_⟩
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hu; exact ⟨(h1 c hc).a, (h1 c hc).c⟩
    · rcases mem_full h2 with h3 | ⟨h3, c, hc, h4⟩
      · exact .inl (List.mem_map_of_mem h3)
      · exact .inr ⟨c.shift (base y.1), List.mem_map_of_mem hc, hweak _ (h1 c hc) h3 h4⟩) hinit
  have e1 : Zs.map (·.1) = expand (rs.flatMap (·.1)) := by rw [← hZ', List.map_map]; rfl
  have e2 : (Zs.map (·.2)).reverse ++ [] = List.zipWith (fun t b => t.shift b) (Z'.map (·.2)).reverse (Z'.map fun z => base z.1).reverse := by
    rw [List.append_nil]; simp only [← List.map_reverse]; rw [zipWith_maps]; simp only [Zs, ← List.map_reverse, List.map_map]; rfl
  rw [e1, e2, ← accT_eq _ _ _ _ _ _ (fun e he => (hne e he).1)] at hinv
  have hinv2 := inv_shift (by simp) hinv
  have e3 : ((Z'.map fun z => base z.1).reverse).sum = (rs.map (·.2)).sum := by
    rw [(List.reverse_perm _).sum_eq, (hp.map _).sum_eq, ← hcnt.dd]
    conv_rhs => rw [← hZ1, List.map_map]
    rfl
  rw [e3] at hinv2
  have e4 : (⟨(accT (8 * B.P.H) B.P.mu g B.K (rs.flatMap (·.1)) B.init).tys, (accT (8 * B.P.H) B.P.mu g B.K (rs.flatMap (·.1)) B.init).dd + (rs.map (·.2)).sum,
      (accT (8 * B.P.H) B.P.mu g B.K (rs.flatMap (·.1)) B.init).outer.map (· + 8 * B.P.H * (rs.map (·.2)).sum),
      (accT (8 * B.P.H) B.P.mu g B.K (rs.flatMap (·.1)) B.init).gmax⟩ : Acc) = a := ha
  rw [e4] at hinv2
  -- the sums over the choices
  have hZp : (Z'.map (·.2)).Perm ((List.range Cs.length).map t) := by rw [← hZ2]; exact hp.map _
  have hs : ∀ {M : Type} [AddCommMonoid M] (f : Tup → M), f null = 0 → ((Z'.map (·.2)).map f).sum = (ch0.map f).sum := by
    intro M _ f h0; rw [(hZp.map f).sum_eq, hsum f h0]
  have hTb' : ∀ t ∈ Z'.map (·.2), t.a ≤ B.A ∧ t.c ≤ t.a := by
    intro u hu
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hu
    obtain ⟨h1, h2⟩ := hZ z (hp.mem_iff.mp hz)
    rcases mem_full h2 with h3 | h3
    · exact ⟨(h1 _ h3).a, (h1 _ h3).c⟩
    · exact ⟨h3.1.a, h3.1.c⟩
  obtain ⟨d, hd, lam, hex⟩ := finish hg hinv2 hTb' (by rw [hs _ rfl]; exact hD0) (by rw [hs _ rfl]; exact hB0)
    (by rw [hs (fun t => (gOf B.P.L t.a t.c : ℤ)) (by show ((gOf B.P.L 0 0 : ℕ) : ℤ) = 0; rw [gOf_zero]; rfl), hs (·.d) rfl]; exact hT0)
    htab hlow hjoin1 hjoin2 hgmax hasc houter hc'
  refine ⟨d, by rw [hs (·.d) rfl] at hd; exact hd, lam, ?_⟩
  have e5 : codeSum B.P.bits ((Z'.map (·.2)).map fun t => (t.a, t.c)) = codeSum B.P.bits (ch0.map fun t => (t.a, t.c)) := by
    have := hs (fun t : Tup => if t.a = 0 then 0 else 2 ^ (B.P.bits * idx t.a t.c)) (by simp [null])
    unfold codeSum; rw [List.map_map, List.map_map (l := ch0)]; exact this
  rw [e5] at hex; exact hex

/-- the same with all core intervals in one check -/
theorem upper_bound_fast_core {n k0 q δ : ℕ} (hn : 1 ≤ n) (hn31 : n ≤ 31) (hk0 : k0 ≤ n) {B : BigData} {rs : List Res} {a : Acc} (h : Done B δ n k0 q rs)
    (hq : (genS k0 start).length ≤ q) (hf : finF B n δ rs a = true) (hc : coreOK B a = true)
    {F : Finset (Finset Cell)} (hF : IsFence n F) {R : Finset Cell} (hR : IsRegion F R) : R.card < B.P.T := by
  refine upper_bound_fast hn hn31 hk0 h hq hf (ord := fun _ => a.tys.mergeSort fun x y => Nat.ble x.2.length y.2.length) (fun i hi => ?_) hF hR
  simp only [coreOK, List.all_eq_true] at hc
  have h1 := hc _ (List.getElem_mem hi)
  simp only [coreF, List.getElem?_eq_getElem hi, Bool.and_eq_true]
  refine ⟨List.isPerm_iff.mpr (List.mergeSort_perm _ _), ?_⟩
  simp only [finalTys, Bool.and_eq_true] at h1
  exact h1

end Fences.Fast

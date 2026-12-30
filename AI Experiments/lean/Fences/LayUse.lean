import Fences.LayPlace
import Fences.FastCand

/-!
# Correctness of the search for placements (`placeP`, `usesP`)
-/

namespace Fences.Lay
open Finset Fast

theorem dart_eq_of_rc {d e : Dart} (h1 : d.2 = e.2) (h2 : rc d = rc e) : d = e := by
  obtain ⟨⟨x, y⟩, h⟩ := d; obtain ⟨⟨z, w⟩, k⟩ := e
  simp only at h1; subst h1
  refine Prod.ext ?_ rfl
  fin_cases h <;> simp [rc, quad] at h2 ⊢ <;> omega

theorem rc_trd (t : Cell) (d : Dart) : rc (trd t d) = rc d + t := by unfold rc trd; exact quad_add t _ _
theorem rc_rd (d : Dart) : rc (rd d) = rcell (rc d) := by unfold rc rd; simp only; rw [fin_g]; exact quad_rv _ _
theorem rc_rdN (r : ℕ) (d : Dart) : rc (rd^[r] d) = rcell^[r] (rc d) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply', rc_rd, ih, Function.iterate_succ_apply']
theorem lc_rdN' (r : ℕ) (d : Dart) : lc (rd^[r] d) = rcell^[r] (lc d) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply', lc_rd, ih, Function.iterate_succ_apply']

theorem lin_eq (r : Fin 4) (c o : Cell) : lin r (c.1 - o.1, c.2 - o.2) = rcell^[r.val] c - rcell^[r.val] o := by
  obtain ⟨x, y⟩ := c; obtain ⟨z, w⟩ := o
  fin_cases r <;> ext <;> simp [lin, rcell] <;> ring

theorem rdN_dir (r : Fin 4) (d : Dart) : (rd^[r.val] d).2 = d.2 + r := by
  obtain ⟨v, h⟩ := d
  fin_cases r <;> simp [rd] <;> (revert h; decide)

/-- transport of a placement to the local frame -/
theorem to_frame {P : Finset Cell} {a : Dart} {k : ℕ} (h : IsOpt P a k) (r : Fin 4) (hr : a.2 + r = 1) :
    ∃ C, Congruent P C ∧ IsOpt C a0 k ∧ optd C a0 k = optd P a k ∧ (rc (It C a0 k) = lin r ((rc (It P a k)).1 - (rc a).1, (rc (It P a k)).2 - (rc a).2)) ∧
      (It C a0 k).2 = (It P a k).2 + r ∧ (∀ c ∈ C, ∃ x ∈ P, lin r (x.1 - (rc a).1, x.2 - (rc a).2) = c) ∧
      ∀ j, lc (It C a0 j) = lin r ((lc (It P a j)).1 - (rc a).1, (lc (It P a j)).2 - (rc a).2) := by
  set t : Cell := -(rcell^[r.val] (rc a)) with ht
  have h1 : ∀ m, IsOpt (ro^[m] P) (rd^[m] a) k ∧ optd (ro^[m] P) (rd^[m] a) k = optd P a k ∧ Congruent P (ro^[m] P) ∧ ∀ j, It (ro^[m] P) (rd^[m] a) j = rd^[m] (It P a j) := by
    intro m; induction m with
    | zero => exact ⟨h, rfl, ⟨false, false, false, 0, by simp [sym]⟩, fun _ => rfl⟩
    | succ m ih =>
        obtain ⟨i1, i2, i3, i4⟩ := ih
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        obtain ⟨g1, g2⟩ := opt_ro i1
        exact ⟨g1, g2.trans i2, Congruent.trans i3 (congr_ro _), fun j => by rw [It_rd, i4, Function.iterate_succ_apply']⟩
  obtain ⟨i1, i2, i3, i4⟩ := h1 r.val
  obtain ⟨g1, g2⟩ := opt_tr t i1
  have ha : trd t (rd^[r.val] a) = a0 := by
    refine dart_eq_of_rc ?_ ?_
    · show (rd^[r.val] a).2 = 1; rw [rdN_dir, hr]
    · rw [rc_trd, rc_rdN, ht, add_neg_cancel]; rfl
  rw [ha] at g1 g2
  have hIt : ∀ j, It (tr t (ro^[r.val] P)) a0 j = trd t (rd^[r.val] (It P a j)) := by intro j; rw [← ha, It_trd, i4]
  refine ⟨tr t (ro^[r.val] P), Congruent.trans i3 (congr_tr t _), g1, g2.trans i2, ?_, ?_, ?_, ?_⟩
  · rw [hIt, rc_trd, rc_rdN, lin_eq, ht, sub_eq_add_neg]
  · rw [hIt]; show (rd^[r.val] (It P a k)).2 = _; rw [rdN_dir]
  · intro c hc
    rw [mem_tr'] at hc
    have key : ∀ (m : ℕ) (P : Finset Cell) (c : Cell), c ∈ ro^[m] P → ∃ x ∈ P, rcell^[m] x = c := by
      intro m P; induction m with
      | zero => intro c hc; exact ⟨c, hc, rfl⟩
      | succ m ih =>
          intro c hc; rw [Function.iterate_succ_apply'] at hc
          obtain ⟨y, hy, rfl⟩ := mem_image.mp hc
          obtain ⟨x, hx, rfl⟩ := ih y hy
          exact ⟨x, hx, Function.iterate_succ_apply' _ _ _⟩
    obtain ⟨x, hx, e⟩ := key _ _ _ hc
    refine ⟨x, hx, ?_⟩
    rw [lin_eq, e, ht]; abel
  · intro j; rw [hIt, lc_trd, lc_rdN', lin_eq, ht, sub_eq_add_neg]

/-- a falling placement seen in the mirror -/
theorem mirror_frame {P C : Finset Cell} {k : ℕ} (hc : Congruent P C) (h : IsOpt C a0 k) {W q : ℤ} (ho : It C a0 k = ((W, q + 1), 3)) :
    ∃ C', Congruent P C' ∧ IsOpt C' a0 k ∧ optd C' a0 k = optd C a0 k ∧ It C' a0 k = ((W, -q + 1), 3) ∧ (∀ c ∈ C', ∃ z ∈ C, (W - 1 - z.1, z.2 - q) = c) ∧
      ∀ c, Fac C' a0 k c → ∃ z, Fac C a0 k z ∧ (W - 1 - z.1, z.2 - q) = c := by
  have hsw : IsOpt (sw (sw C)) a0 k := by rw [sw_sw]; exact h
  obtain ⟨m1, m2, m3⟩ := mirror_spec hsw
  rw [sw_sw] at m1 m2 m3
  rw [ho] at m1 m2 m3
  obtain ⟨r1, r2⟩ := opt_ro m1
  set t : Cell := (W, -q) with ht
  obtain ⟨s1, s2⟩ := opt_tr t r1
  have ha : trd t (rd (md ((W, q + 1), 3))) = a0 := by
    simp only [md, rd, trd, rv, sv, dest, dir, a0, ht]
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · simp
    · simp
    · rfl
  rw [ha] at s1 s2
  have hIt : ∀ j, j ≤ k → It (tr t (ro (sw C))) a0 j = trd t (rd (md (It C a0 (k - j)))) := by
    intro j hj
    have h1 := It_trd t (ro (sw C)) (rd (md ((W, q + 1), 3))) j
    rw [ha, It_rd, m3 j hj] at h1; exact h1
  refine ⟨tr t (ro (sw C)), Congruent.trans (Congruent.trans hc (congr_sw C)) (Congruent.trans (congr_ro _) (congr_tr t _)), s1, ?_, ?_, ?_, ?_⟩
  · rw [s2, r2, ← tupOf_d m2]
  · rw [hIt k le_rfl, Nat.sub_self, It_zero]
    simp only [md, rd, trd, rv, sv, dest, dir, a0, ht]
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · simp
    · simp; ring
    · rfl
  · intro c hc
    rw [mem_tr'] at hc
    unfold ro at hc; obtain ⟨y, hy, e1⟩ := mem_image.mp hc
    unfold sw at hy; obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
    refine ⟨z, hz, ?_⟩
    simp only [rcell, sv, ht, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub] at e1 ⊢; omega
  · rintro c ⟨j, h1, h2, rfl⟩
    refine ⟨_, ⟨k - j, by omega, by omega, rfl⟩, ?_⟩
    rw [hIt j h2.le, lc_trd, lc_rd, lc_md]
    ext <;> simp only [rcell, sv, ht, Prod.fst_add, Prod.snd_add] <;> ring

theorem rcL_eq (d : Dart) : rcL d = rc d := cquad_eq _ _
theorem lcL_eq (d : Dart) : lcL d = lc d := cquad_eq _ _

theorem fits_ok {n : ℕ} {κ : Cl} {C E : List Cell} (h : fits n κ C E = true) : (∀ c ∈ C, okCell n κ c) ∧ ∀ c ∈ E, okFace n κ c := by
  cases κ with
  | st W H p =>
      simp only [fits, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨_, h1⟩, h2⟩, h3⟩ := h
      refine ⟨fun c hc => ⟨h1 c hc, fun h0 => ?_⟩, fun c hc => ⟨h2 c hc, fun h0 => ?_⟩⟩
      · rcases h3 with h3 | h3
        · exact absurd h0 h3
        · exact ⟨h3.1.1.1, h3.1.1.2, h3.1.2 c hc⟩
      · rcases h3 with h3 | h3
        · exact absurd h0 h3
        · exact h3.2 c hc
  | co W H =>
      simp only [fits, Bool.and_eq_true, List.all_eq_true] at h
      exact h

theorem placeP_spec {n : ℕ} {L : List Cell} {a : Dart} {fc : List Dart} {κ : Cl} {k : ℕ} (hk : k = fc.length + 1) (hbd : Bd L.toFinset a)
    (hfc : ∀ i (hi : i < fc.length), fc[i] = It L.toFinset a (i + 1)) (h : placeP n L a (It L.toFinset a k) fc = some κ) :
    ∃ C, LocP n L.toFinset κ (optd L.toFinset a k) C k := by
  unfold placeP at h
  by_cases h0 : (fc.isEmpty || fc.contains a || It L.toFinset a k == a) = true
  · rw [ite_eq_left h0] at h; exact absurd h (by simp)
  rw [ite_eq_right h0] at h
  simp only [Bool.or_eq_true, List.isEmpty_iff, List.contains_iff_mem, beq_iff_eq, not_or] at h0
  obtain ⟨⟨h1, h2⟩, h3⟩ := h0
  have hlen : 0 < fc.length := List.length_pos_iff.mpr h1
  have hopt : IsOpt L.toFinset a k := by
    refine ⟨hbd, by omega, fun j j1 j2 e => ?_⟩
    by_cases hj : j = k
    · subst hj; exact h3 e
    · refine h2 (List.mem_iff_getElem.mpr ⟨j - 1, by omega, ?_⟩)
      rw [hfc _ (by omega), show j - 1 + 1 = j by omega, e]
  have hr : a.2 + (1 - a.2) = 1 := by generalize a.2 = x; revert x; decide
  obtain ⟨C, c1, c2, c3, c4, c5, c6, c7⟩ := to_frame hopt (1 - a.2) hr
  simp only [rcL_eq] at h
  set b := It L.toFinset a k with hb
  set q : Cell := lin (1 - a.2) ((rc b).1 - (rc a).1, (rc b).2 - (rc a).2) with hq
  -- facing cells are among the listed ones
  have hfac : ∀ c, Fac C a0 k c → ∃ d ∈ fc, c = lin (1 - a.2) ((lcL d).1 - (rc a).1, (lcL d).2 - (rc a).2) := by
    rintro c ⟨j, j1, j2, rfl⟩
    refine ⟨fc[j - 1]'(by omega), List.getElem_mem _, ?_⟩
    rw [c7, lcL_eq, hfc _ (by omega), show j - 1 + 1 = j by omega]
  by_cases hd : b.2 = a.2 + 2
  · rw [ite_eq_left hd] at h
    by_cases hW : q.1 + 1 < 2
    · rw [ite_eq_left hW] at h; exact absurd h (by simp)
    rw [ite_eq_right hW] at h
    split at h
    · exact absurd h (by simp)
    next p hp =>
    have ho : It C a0 k = ((q.1 + 1, q.2 + 1), 3) := by
      refine dart_eq_of_rc ?_ ?_
      · show (It C a0 k).2 = (3 : Fin 4); rw [c5, hd]; generalize a.2 = x; revert x; decide
      · rw [c4]; show q = _; ext <;> simp [rc, quad]
    by_cases hs : 0 ≤ q.2
    · simp only [hs, ite_true] at h
      split_ifs at h with hf
      simp only [Option.some.injEq] at h
      obtain ⟨f1, f2⟩ := fits_ok hf
      refine ⟨C, ⟨c1, c2, by omega, ?_, c3, fun c hc => ?_, fun c hc => ?_⟩⟩
      · rw [ho, ← h]; simp only [outD]
        refine Prod.ext (Prod.ext ?_ ?_) rfl <;> simp only <;> omega
      · obtain ⟨x, hx, e⟩ := c6 c hc
        rw [← h]; exact f1 c (List.mem_map.mpr ⟨x, List.mem_toFinset.mp hx, e⟩)
      · obtain ⟨d, hd, e⟩ := hfac c hc
        rw [← h]; exact f2 c (List.mem_map.mpr ⟨d, hd, e.symm⟩)
    · simp only [hs, ite_false] at h
      split_ifs at h with hf
      simp only [Option.some.injEq] at h
      obtain ⟨f1, f2⟩ := fits_ok hf
      obtain ⟨C', g1, g2, g3, g4, g5, g6⟩ := mirror_frame c1 c2 ho
      refine ⟨C', ⟨g1, g2, by omega, ?_, g3.trans c3, fun c hc => ?_, fun c hc => ?_⟩⟩
      · rw [g4, ← h]; simp only [outD]
        refine Prod.ext (Prod.ext ?_ ?_) rfl <;> simp only <;> omega
      · obtain ⟨z, hz, e⟩ := g5 c hc
        obtain ⟨x, hx, e'⟩ := c6 z hz
        rw [← h]; exact f1 c (List.mem_map.mpr ⟨x, List.mem_toFinset.mp hx, by rw [e']; exact e⟩)
      · obtain ⟨z, hz, e⟩ := g6 c hc
        obtain ⟨d, hd, e'⟩ := hfac z hz
        rw [← h]; exact f2 c (List.mem_map.mpr ⟨d, hd, by rw [← e']; exact e⟩)
  · rw [ite_eq_right hd] at h
    by_cases hd2 : b.2 = a.2 + 3
    · rw [ite_eq_left hd2] at h
      split_ifs at h with hq0 hf
      simp only [Option.some.injEq] at h
      have ho : It C a0 k = ((q.1, q.2 + 1), 0) := by
        refine dart_eq_of_rc ?_ ?_
        · show (It C a0 k).2 = (0 : Fin 4); rw [c5, hd2]; generalize a.2 = x; revert x; decide
        · rw [c4]; show q = _; ext <;> simp [rc, quad]
      obtain ⟨f1, f2⟩ := fits_ok hf
      refine ⟨C, ⟨c1, c2, by omega, ?_, c3, fun c hc => ?_, fun c hc => ?_⟩⟩
      · rw [ho, ← h]; simp only [outD]
        refine Prod.ext (Prod.ext ?_ ?_) rfl <;> simp only <;> omega
      · obtain ⟨x, hx, e⟩ := c6 c hc
        rw [← h]; exact f1 c (List.mem_map.mpr ⟨x, List.mem_toFinset.mp hx, e⟩)
      · obtain ⟨d, hd, e⟩ := hfac c hc
        rw [← h]; exact f2 c (List.mem_map.mpr ⟨d, hd, e.symm⟩)
    · rw [ite_eq_right hd2] at h; exact absurd h (by simp)

/-! ### All pairs of darts -/

/-- every listed use is a placement -/
def UOK (n : ℕ) (P : Finset Cell) (l : List (Tup × Option Cl)) : Prop := ∀ e ∈ l, ∀ κ, e.2 = some κ → ∃ C k, LocP n P κ e.1.d C k

theorem addUse_ok {n : ℕ} {P : Finset Cell} {t : Tup} {κ : Cl} (h : ∃ C k, LocP n P κ t.d C k) : ∀ {l : List (Tup × Option Cl)}, UOK n P l →
    UOK n P (addUse t κ l) ∧ (addUse t κ l).map (·.1) = l.map (·.1) := by
  intro l; induction l with
  | nil => intro hl; exact ⟨hl, rfl⟩
  | cons e l ih =>
      intro hl
      obtain ⟨u, c⟩ := e
      unfold addUse
      by_cases hu : u = t
      · rw [ite_eq_left hu]
        refine ⟨fun e he κ' hκ => ?_, rfl⟩
        rcases List.mem_cons.mp he with rfl | he
        · simp only at hκ ⊢
          cases c with
          | none => simp only [Option.some.injEq] at hκ; rw [← hκ, hu]; exact h
          | some k' =>
              simp only at hκ
              split_ifs at hκ
              · simp only [Option.some.injEq] at hκ; rw [← hκ, hu]; exact h
              · exact hl (u, some k') (by simp) κ' hκ
        · exact hl e (List.mem_cons_of_mem _ he) κ' hκ
      · rw [ite_eq_right hu]
        obtain ⟨h1, h2⟩ := ih fun e he => hl e (List.mem_cons_of_mem _ he)
        refine ⟨fun e he κ' hκ => ?_, by simp [h2]⟩
        rcases List.mem_cons.mp he with rfl | he
        · exact hl _ (by simp) κ' hκ
        · exact h1 e he κ' hκ

section
variable {n : ℕ} {L : List Cell} {w : Array ℕ} {thr : ℕ} {z : Dart} {l : ℕ}

theorem usesV_ok (hz : It L.toFinset z l = z) (hbd : Bd L.toFinset z) {i : ℕ} (hi : i < l) : ∀ (m j : ℕ), i < j → j + m = l →
    ∀ acc, UOK n L.toFinset acc →
    UOK n L.toFinset (usesV n L w thr (KK L.toFinset z l) (SS L.toFinset z l) ((List.range' 0 i).map (It L.toFinset z)) (It L.toFinset z i) (data L.toFinset z i)
      ((List.range' (i + 1) (j - i - 1)).map (It L.toFinset z)).reverse ((List.range' j m).map (It L.toFinset z)) ((List.range' j m).map (data L.toFinset z)) acc) ∧
    (usesV n L w thr (KK L.toFinset z l) (SS L.toFinset z l) ((List.range' 0 i).map (It L.toFinset z)) (It L.toFinset z i) (data L.toFinset z i)
      ((List.range' (i + 1) (j - i - 1)).map (It L.toFinset z)).reverse ((List.range' j m).map (It L.toFinset z)) ((List.range' j m).map (data L.toFinset z)) acc).map (·.1) = acc.map (·.1) := by
  intro m; induction m with
  | zero => intro j _ _ acc h; simp [usesV, h]
  | succ m ih =>
      intro j hij hjm acc hacc
      rw [List.range'_succ, List.map_cons, List.map_cons, usesV]
      have hmid : (It L.toFinset z j :: ((List.range' (i + 1) (j - i - 1)).map (It L.toFinset z)).reverse) =
          ((List.range' (i + 1) (j + 1 - i - 1)).map (It L.toFinset z)).reverse := by
        rw [show j + 1 - i - 1 = (j - i - 1) + 1 by omega, List.range'_1_concat, List.map_append, List.reverse_append]
        simp only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]
        congr 2; omega
      rw [hmid]
      set tt := pairT (KK L.toFinset z l) (SS L.toFinset z l) (data L.toFinset z i) (data L.toFinset z j) with htt
      -- the two options of the pair
      have t1 : tt.1.d = optd L.toFinset (It L.toFinset z i) (j - i) := by
        have h := congrArg Tup.d (tupOf_shift L.toFinset z i (k := j - i) (by omega))
        rw [show i + (j - i) = j by omega] at h
        rw [htt, pairT_eq]; simp only [data, tupOf] at h ⊢; rw [h]; simp only [det]
      have t2 : tt.2.d = optd L.toFinset (It L.toFinset z j) (i + l - j) := by
        have h := congrArg Tup.d (tupOf_shift L.toFinset z j (k := i + l - j) (by omega))
        rw [show j + (i + l - j) = i + l by omega, per hz, QQ_per hz] at h
        rw [htt, pairT_eq]; simp only [data, tupOf] at h ⊢; rw [h]; simp only [det]; ring
      have p1 : ∀ κ, placeP n L (It L.toFinset z i) (It L.toFinset z j) ((List.range' (i + 1) (j - i - 1)).map (It L.toFinset z)).reverse.reverse = some κ →
          ∃ C k, LocP n L.toFinset κ tt.1.d C k := by
        intro κ h
        rw [List.reverse_reverse] at h
        have e : It L.toFinset z j = It L.toFinset (It L.toFinset z i) (j - i) := by rw [It_add]; congr 1; omega
        rw [e] at h
        obtain ⟨C, hC⟩ := placeP_spec (k := j - i) (by simp; omega) (hbd.It i) (fun x hx => by
          rw [List.getElem_map, List.getElem_range', It_add]; congr 1; ring) h
        exact ⟨C, _, by rw [t1]; exact hC⟩
      have p2 : ∀ κ, placeP n L (It L.toFinset z j) (It L.toFinset z i) ((List.range' (j + 1) m).map (It L.toFinset z) ++ (List.range' 0 i).map (It L.toFinset z)) = some κ →
          ∃ C k, LocP n L.toFinset κ tt.2.d C k := by
        intro κ h
        have e : It L.toFinset z i = It L.toFinset (It L.toFinset z j) (i + l - j) := by rw [It_add, show j + (i + l - j) = i + l by omega, per hz]
        rw [e] at h
        obtain ⟨C, hC⟩ := placeP_spec (k := i + l - j) (by simp; omega) (hbd.It j) (fun x hx => by
          rw [It_add]
          by_cases hx2 : x < m
          · rw [List.getElem_append_left (by simpa using hx2), List.getElem_map, List.getElem_range']; congr 1; ring
          · rw [List.getElem_append_right (by simp; omega), List.getElem_map, List.getElem_range']
            simp only [List.length_map, List.length_range']
            rw [show j + (x + 1) = (0 + 1 * (x - m)) + l by omega, per hz]) h
        exact ⟨C, _, by rw [t2]; exact hC⟩
      -- one step
      have step : ∀ acc, UOK n L.toFinset acc → ∀ (o : Option Cl) (t : Tup) (q : Prop) [Decidable q], (∀ κ, o = some κ → ∃ C k, LocP n L.toFinset κ t.d C k) →
          UOK n L.toFinset (if q then match o with | none => acc | some k => addUse t k acc else acc) ∧
          (if q then match o with | none => acc | some k => addUse t k acc else acc).map (·.1) = acc.map (·.1) := by
        intro acc h o t q _ ho
        split_ifs
        · cases o with
          | none => exact ⟨h, rfl⟩
          | some k => exact addUse_ok (ho k rfl) h
        · exact ⟨h, rfl⟩
      simp only
      by_cases hthr : thr ≤ wAt w ((data L.toFinset z j).x - (data L.toFinset z i).x) ((data L.toFinset z j).y - (data L.toFinset z i).y)
      · rw [ite_eq_left hthr]
        obtain ⟨a1, a2⟩ := step acc hacc _ tt.1 (tt.1.D = 0 ∨ tt.1.D = 1) p1
        obtain ⟨b1, b2⟩ := step _ a1 _ tt.2 (tt.2.D = 0 ∨ tt.2.D = 1) p2
        obtain ⟨c1, c2⟩ := ih (j + 1) (by omega) (by omega) _ b1
        exact ⟨c1, c2.trans (b2.trans a2)⟩
      · rw [ite_eq_right hthr]
        exact ih (j + 1) (by omega) (by omega) _ hacc

theorem usesU_ok (hz : It L.toFinset z l = z) (hbd : Bd L.toFinset z) : ∀ (m i : ℕ), i + m = l → ∀ acc, UOK n L.toFinset acc →
    UOK n L.toFinset (usesU n L w thr (KK L.toFinset z l) (SS L.toFinset z l) ((List.range' 0 i).map (It L.toFinset z))
      ((List.range' i m).map (It L.toFinset z)) ((List.range' i m).map (data L.toFinset z)) acc) ∧
    (usesU n L w thr (KK L.toFinset z l) (SS L.toFinset z l) ((List.range' 0 i).map (It L.toFinset z))
      ((List.range' i m).map (It L.toFinset z)) ((List.range' i m).map (data L.toFinset z)) acc).map (·.1) = acc.map (·.1) := by
  intro m; induction m with
  | zero => intro i _ acc h; simp [usesU, h]
  | succ m ih =>
      intro i him acc hacc
      rw [List.range'_succ, List.map_cons, List.map_cons, usesU]
      have h1 := usesV_ok (n := n) (w := w) (thr := thr) hz hbd (i := i) (by omega) m (i + 1) (by omega) (by omega) acc hacc
      rw [show i + 1 - i - 1 = 0 by omega] at h1
      simp only [List.range'_zero, List.map_nil, List.reverse_nil] at h1
      have e : (List.range' 0 i).map (It L.toFinset z) ++ [It L.toFinset z i] = (List.range' 0 (i + 1)).map (It L.toFinset z) := by
        rw [List.range'_1_concat, List.map_append]; simp
      rw [e]
      obtain ⟨c1, c2⟩ := ih (i + 1) (by omega) _ h1.1
      exact ⟨c1, c2.trans h1.2⟩
end

theorem usesO_ok {n : ℕ} {w : Array ℕ} {thr : ℕ} {L : List Cell} {o : List Dart} (hw : o = [] ∨ Walk L.toFinset o) {acc : List (Tup × Option Cl)} (h : UOK n L.toFinset acc) :
    UOK n L.toFinset (usesO n w thr L acc o) ∧ (usesO n w thr L acc o).map (·.1) = acc.map (·.1) := by
  unfold usesO
  simp only
  split_ifs with hb
  · rcases hw with rfl | ⟨z, l, hl, ho1, hz⟩
    · simpa [usesU, walkD] using h
    · have hh : o.headD ((0, 0), 0) = z := by
        rw [ho1]; obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
        rw [List.range_succ_eq_map]; rfl
      rw [hh] at hb ⊢
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hb
      have hbd : Bd L.toFinset z := by
        refine ⟨by rw [← rcL_eq]; exact List.mem_toFinset.mpr ((memL_iff _ _).mp hb.1), fun hm => ?_⟩
        have := (memL_iff L (lcL z)).mpr (by rw [lcL_eq]; exact List.mem_toFinset.mp hm)
        rw [hb.2] at this; exact absurd this (by simp)
      have hdata : walkD z o 0 0 = ((List.range' 0 l).map (data L.toFinset z), KK L.toFinset z l, SS L.toFinset z l) := by
        have := walkD_spec L.toFinset z z l 0 (by rw [Nat.zero_add, hz])
        rw [Nat.zero_add] at this
        rw [ho1, List.range_eq_range']
        simpa [KK, SS] using this
      rw [hdata]
      have ho2 : o = (List.range' 0 l).map (It L.toFinset z) := by rw [ho1, List.range_eq_range']
      have := usesU_ok (n := n) (w := w) (thr := thr) hz hbd l 0 (by omega) _ h
      rw [← ho2] at this
      exact this
  · exact ⟨h, rfl⟩

theorem usesP_spec {n : ℕ} {w : Array ℕ} {δ : ℕ} {L : List Cell} {C : List Tup} : UOK n L.toFinset (usesP n w δ L C) ∧ (usesP n w δ L C).map (·.1) = C := by
  have h0 : UOK n L.toFinset (C.map fun t => ((t, none) : Tup × Option Cl)) ∧ (C.map fun t => ((t, none) : Tup × Option Cl)).map (·.1) = C := by
    refine ⟨fun e he κ hκ => ?_, by rw [List.map_map]; exact List.map_id C⟩
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp he; simp at hκ
  unfold usesP
  split
  · next os ho =>
    obtain ⟨_, hw⟩ := orbsF_spec ho
    have gen : ∀ (os : List (List Dart)) (acc : List (Tup × Option Cl)), (∀ o ∈ os, o = [] ∨ Walk L.toFinset o) → UOK n L.toFinset acc ∧ acc.map (·.1) = C →
        UOK n L.toFinset (os.foldl (usesO n w (C.foldl (fun m t => Nat.max m (wAt w t.a t.c)) 0 - δ) L) acc) ∧
        (os.foldl (usesO n w (C.foldl (fun m t => Nat.max m (wAt w t.a t.c)) 0 - δ) L) acc).map (·.1) = C := by
      intro os; induction os with
      | nil => intro acc _ h; exact h
      | cons o os ih =>
          intro acc hw h
          rw [List.foldl_cons]
          obtain ⟨h1, h2⟩ := usesO_ok (n := n) (w := w) (thr := C.foldl (fun m t => Nat.max m (wAt w t.a t.c)) 0 - δ) (hw o (by simp)) h.1
          exact ih _ (fun o' ho' => hw o' (List.mem_cons_of_mem _ ho')) ⟨h1, h2.trans h.2⟩
    exact gen os _ hw h0
  · exact h0

end Fences.Lay

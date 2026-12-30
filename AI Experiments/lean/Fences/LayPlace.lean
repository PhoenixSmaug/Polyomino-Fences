import Fences.LayGeo
import Fences.FastMirror
import Fences.Reps

/-!
# Placements in the frame of a run

`LocP n P0 κ d`: the piece `P0` has a placement of the class `κ` (as checked by `fits`) with the number `d`. `place_st`, `place_co`: the placement at a vertex `u`
of a run satisfies the conditions of `LayGeo.lean`.
-/

namespace Fences.Lay
open Finset

def a0 : Dart := ((0, 0), 1)

def outD : Cl → Dart
  | .st W H _ => ((W, H + 1), 3)
  | .co W H => ((W, H), 0)

def okCell (n : ℕ) : Cl → Cell → Prop
  | .st W H p, c => okC W H p (extE n W H) c = true ∧ (H = 0 → p.s = 0 ∧ p.s' = 0 ∧ okC0 W c = true)
  | .co W H, c => okCc W H (2 * n) c = true

def okFace (n : ℕ) : Cl → Cell → Prop
  | .st W H p, c => okE W H p (extE n W H) c = true ∧ (H = 0 → okE0 W c = true)
  | .co W H, c => okEc W H (2 * n) c = true

/-- facing cells of an option -/
def Fac (Q : Finset Cell) (a : Dart) (k : ℕ) : CS := fun c => ∃ j, 1 ≤ j ∧ j < k ∧ lc (It Q a j) = c

structure LocP (n : ℕ) (P0 : Finset Cell) (κ : Cl) (d : ℤ) (C : Finset Cell) (k : ℕ) : Prop where
  cong : Congruent P0 C
  opt : IsOpt C a0 k
  two : 2 ≤ k
  out : It C a0 k = outD κ
  d : optd C a0 k = d
  cell : ∀ c ∈ C, okCell n κ c
  face : ∀ c, Fac C a0 k c → okFace n κ c

/-! ### Transport -/

theorem lc_trd (t : Cell) (d : Dart) : lc (trd t d) = lc d + t := by unfold lc trd; exact quad_add t _ _
theorem lc_rd (d : Dart) : lc (rd d) = rcell (lc d) := by unfold lc rd; exact quad_rv _ _
theorem rev_trd (t : Cell) (d : Dart) : rev (trd t d) = trd t (rev d) := by unfold rev; rw [dest_trd]; rfl
theorem rev_rd (d : Dart) : rev (rd d) = rd (rev d) := by
  unfold rev; rw [dest_rd]; unfold rd; simp only [Prod.mk.injEq, true_and]; generalize d.2 = h; revert h; decide
theorem lc_md (d : Dart) : lc (md d) = sv (lc d) := by
  rw [lc_dest d]; unfold lc md; simp only; rw [quad_sv]
  congr 1; congr 1; generalize d.2 = h; revert h; decide

theorem tupOf_d {P Q : Finset Cell} {a b : Dart} {k : ℕ} (h : tupOf P a k = tupOf Q b k) : optd P a k = optd Q b k := by
  have := congrArg Tup.d h; exact this

theorem trd_inj {t : Cell} {d e : Dart} (h : trd t d = trd t e) : d = e := by
  unfold trd at h; simp only [Prod.mk.injEq, add_left_inj] at h; exact Prod.ext h.1 h.2
theorem rd_inj {d e : Dart} (h : rd d = rd e) : d = e := by
  unfold rd at h; simp only [Prod.mk.injEq, add_left_inj, rv, neg_inj] at h
  exact Prod.ext (Prod.ext h.1.2 h.1.1) h.2

theorem opt_tr (t : Cell) {P : Finset Cell} {a : Dart} {k : ℕ} (h : IsOpt P a k) : IsOpt (tr t P) (trd t a) k ∧ optd (tr t P) (trd t a) k = optd P a k := by
  refine ⟨⟨?_, h.pos, fun j h1 h2 e => h.ne j h1 h2 (trd_inj (by rw [← It_trd]; exact e))⟩, tupOf_d (tupOf_trd t P a k)⟩
  have := h.bd; unfold Bd rc lc trd at *; simp only [quad_add, mem_tr]; exact this

theorem opt_ro {P : Finset Cell} {a : Dart} {k : ℕ} (h : IsOpt P a k) : IsOpt (ro P) (rd a) k ∧ optd (ro P) (rd a) k = optd P a k := by
  refine ⟨⟨?_, h.pos, fun j h1 h2 e => h.ne j h1 h2 (rd_inj (by rw [← It_rd]; exact e))⟩, tupOf_d (tupOf_rd P a k)⟩
  have := h.bd; unfold Bd rc lc rd at *; simp only
  rw [fin_g]; simp only [quad_rv, mem_ro]; exact this

theorem congr_tr (t : Cell) (P : Finset Cell) : Congruent P (tr t P) := ⟨false, false, false, t, by unfold tr; refine Finset.image_congr fun c _ => ?_; simp [sym]⟩
theorem congr_ro (P : Finset Cell) : Congruent P (ro P) := ⟨true, true, false, (-1, 0), by
  unfold ro; refine Finset.image_congr fun c _ => ?_; ext <;> simp [sym, rcell]; ring⟩
theorem congr_sw (P : Finset Cell) : Congruent P (sw P) := ⟨true, false, false, 0, by
  unfold sw; refine Finset.image_congr fun c _ => ?_; ext <;> simp [sym, sv]⟩

theorem fac_tr (t : Cell) (P : Finset Cell) (a : Dart) (k : ℕ) (c : Cell) : Fac (tr t P) (trd t a) k c ↔ Fac P a k (c - t) := by
  unfold Fac; refine exists_congr fun j => and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [It_trd, lc_trd]; exact ⟨fun h => by rw [← h]; abel, fun h => by rw [h]; abel⟩

theorem mem_tr' {t : Cell} {P : Finset Cell} {c : Cell} : c ∈ tr t P ↔ c - t ∈ P := by
  conv_lhs => rw [← sub_add_cancel c t]
  exact mem_tr t

/-- box in the frame -/
def InBox (r : Rect) (C E : CS) : Prop := ∀ c, C c ∨ E c → r.x0 ≤ c.1 ∧ c.1 ≤ r.x1 ∧ r.y0 ≤ c.2 ∧ c.2 ≤ r.y1

def boxS (n S : ℕ) (x : Sl) (u : CC) : Rect := ⟨u.1 - S - 1, (nx x u).1 + S, min u.2 (nx x u).2 - extE n x.W x.H, max u.2 (nx x u).2 + extE n x.W x.H⟩

/-- a placed piece in the frame: incoming edge at the vertex `u` -/
structure FrP (P0 : Finset Cell) (u : CC) (e : Dart) (d : ℤ) (Q : Finset Cell) (k : ℕ) : Prop where
  cong : Congruent P0 Q
  opt : IsOpt Q (trd u a0) k
  two : 2 ≤ k
  out : It Q (trd u a0) k = e
  d : optd Q (trd u a0) k = d

theorem place_st {n S : ℕ} {P0 : Finset Cell} {x : Sl} {d : ℤ} {C : Finset Cell} {k : ℕ} (h : LocP n P0 x.cl d C k) (hw : Wide S x) (u : CC) :
    ∃ Q, FrP P0 u (trd (nx x u) (rev a0)) d Q k ∧ Fit x u (· ∈ Q) (Fac Q (trd u a0) k) ∧ InBox (boxS n S x u) (· ∈ Q) (Fac Q (trd u a0) k) := by
  obtain ⟨w1, w2, w3⟩ := hw
  have hcell := h.cell; have hface := h.face
  simp only [Sl.cl, okCell, okFace] at hcell hface
  set e := extE n x.W x.H with he
  by_cases hup : x.up = true
  · -- rising or flat: translation
    refine ⟨tr u C, ⟨Congruent.trans h.cong (congr_tr u C), (opt_tr u h.opt).1, h.two, ?_, by rw [(opt_tr u h.opt).2, h.d]⟩, ?_, ?_⟩
    · rw [It_trd, h.out]
      simp only [Sl.cl, outD, trd, nx, Sl.dy, hup, ite_true, a0, rev, dest, dir]
      ext <;> simp <;> ring
    · have h1 : ∀ c, c ∈ tr u C → _ := fun c hc => hcell _ (mem_tr'.mp hc)
      have h2 : ∀ c, Fac (tr u C) (trd u a0) k c → _ := fun c hc => hface _ ((fac_tr u C a0 k c).mp hc)
      simp only [okC, okE, okC0, okE0, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Prod.fst_sub, Prod.snd_sub] at h1 h2
      unfold Fit
      simp only [nx, Sl.dy, hup, ite_true]
      split_ifs with h0
      · refine ⟨⟨fun c hc => ?_, fun c hc => ?_⟩, ⟨fun c hc => ?_, fun c hc => ?_⟩, ⟨fun c hc => ?_, fun c hc => ?_⟩, ⟨fun c hc => ?_, fun c hc => ?_⟩⟩
        all_goals first
          | (have h3 := h1 c hc; have h4 := h3.2 h0; clear h3; push_cast; omega)
          | (have h3 := h2 c hc; have h4 := h3.2 h0; have h5 := h3.1; push_cast; omega)
      · refine ⟨⟨fun c hc => ?_, fun c hc => ?_⟩, ⟨fun c hc => ?_, fun c hc => ?_⟩⟩
        all_goals first
          | (have h3 := (h1 c hc).1; omega)
          | (have h3 := (h2 c hc).1; omega)
    · intro c hc
      simp only [boxS, nx, Sl.dy, hup, ite_true]
      rcases hc with hc | hc
      · have h3 := (hcell _ (mem_tr'.mp hc)).1
        simp only [okC, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Prod.fst_sub, Prod.snd_sub] at h3; omega
      · have h3 := (hface _ ((fac_tr u C a0 k c).mp hc)).1
        simp only [okE, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Prod.fst_sub, Prod.snd_sub] at h3; omega
  · -- falling: mirror image in the other direction
    have hup' : x.up = false := by simpa using hup
    have hsw : IsOpt (sw (sw C)) a0 k := by rw [sw_sw]; exact h.opt
    obtain ⟨m1, m2, m3⟩ := mirror_spec hsw
    rw [sw_sw] at m1 m2 m3
    rw [h.out] at m1 m2 m3
    obtain ⟨r1, r2⟩ := opt_ro m1
    set t : Cell := (u.1 + x.W, u.2 - x.H) with ht
    obtain ⟨s1, s2⟩ := opt_tr t r1
    have ha : trd t (rd (md (outD x.cl))) = trd u a0 := by
      simp only [Sl.cl, outD, md, rd, trd, rv, sv, dest, dir, a0, ht]
      refine Prod.ext (Prod.ext ?_ ?_) ?_
      · simp
      · simp
      · rfl
    rw [ha] at s1 s2
    have hIt : ∀ j, j ≤ k → It (tr t (ro (sw C))) (trd u a0) j = trd t (rd (md (It C a0 (k - j)))) := by
      intro j hj; rw [← ha, It_trd, It_rd, m3 j hj]
    have hmem : ∀ c, c ∈ tr t (ro (sw C)) → (u.1 + x.W - 1 - c.1, c.2 - u.2 + x.H) ∈ C := by
      intro c hc
      rw [mem_tr'] at hc
      unfold ro at hc; obtain ⟨y, hy, e1⟩ := mem_image.mp hc
      unfold sw at hy; obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
      have : z = (u.1 + x.W - 1 - c.1, c.2 - u.2 + x.H) := by
        simp only [rcell, sv, ht, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub] at e1 ⊢; omega
      rw [← this]; exact hz
    have hfac : ∀ c, Fac (tr t (ro (sw C))) (trd u a0) k c → Fac C a0 k (u.1 + x.W - 1 - c.1, c.2 - u.2 + x.H) := by
      rintro c ⟨j, h1, h2, rfl⟩
      refine ⟨k - j, by omega, by omega, ?_⟩
      rw [hIt j h2.le, lc_trd, lc_rd, lc_md]
      ext <;> simp only [rcell, sv, ht, Prod.fst_add, Prod.snd_add] <;> ring
    refine ⟨tr t (ro (sw C)), ⟨Congruent.trans (Congruent.trans h.cong (congr_sw C)) (Congruent.trans (congr_ro _) (congr_tr t _)), s1, h.two, ?_, ?_⟩, ?_, ?_⟩
    · rw [hIt k le_rfl, Nat.sub_self, It_zero]
      simp only [md, rd, trd, rv, sv, dest, dir, a0, ht, nx, Sl.dy, hup', rev, Bool.false_eq_true, ite_false]
      refine Prod.ext (Prod.ext ?_ ?_) ?_
      · simp
      · simp; ring
      · rfl
    · rw [s2, r2, ← tupOf_d m2, h.d]
    · have h1 : ∀ c, c ∈ tr t (ro (sw C)) → _ := fun c hc => hcell _ (hmem c hc)
      have h2 : ∀ c, Fac (tr t (ro (sw C))) (trd u a0) k c → _ := fun c hc => hface _ (hfac c hc)
      simp only [okC, okE, okC0, okE0, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h1 h2
      unfold Fit
      simp only [nx, Sl.dy, hup', Bool.false_eq_true, ite_false]
      split_ifs with h0
      · refine ⟨⟨fun c hc => ?_, fun c hc => ?_⟩, ⟨fun c hc => ?_, fun c hc => ?_⟩, ⟨fun c hc => ?_, fun c hc => ?_⟩, ⟨fun c hc => ?_, fun c hc => ?_⟩⟩
        all_goals first
          | (have h3 := h1 c hc; have h4 := h3.2 h0; clear h3; push_cast; omega)
          | (have h3 := h2 c hc; have h4 := h3.2 h0; have h5 := h3.1; push_cast; omega)
      · refine ⟨⟨fun c hc => ?_, fun c hc => ?_⟩, ⟨fun c hc => ?_, fun c hc => ?_⟩⟩
        all_goals first
          | (have h3 := (h1 c hc).1; omega)
          | (have h3 := (h2 c hc).1; omega)
    · intro c hc
      simp only [boxS, nx, Sl.dy, hup', Bool.false_eq_true, ite_false]
      rcases hc with hc | hc
      · have h3 := (hcell _ (hmem c hc)).1
        simp only [okC, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h3; omega
      · have h3 := (hface _ (hfac c hc)).1
        simp only [okE, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h3; omega

/-- start vertex of the next run, in its own frame -/
def cnx (W H : ℕ) (u : CC) : CC := (u.2 + H, -(u.1 + W + 1))

def boxC (n H : ℕ) (u : CC) : Rect := ⟨u.1 - 1, u.1 + 2 * n, u.2 + H - 2 * n, u.2 + H⟩

theorem place_co {n : ℕ} {P0 : Finset Cell} {W H : ℕ} {d : ℤ} {C : Finset Cell} {k : ℕ} (h : LocP n P0 (.co W H) d C k) (u : CC) :
    ∃ Q, FrP P0 u (rev (rd (trd (cnx W H u) a0))) d Q k ∧ FitCi u (· ∈ Q) (Fac Q (trd u a0) k) ∧
      FitCo (cnx W H u) (fun c => rcell c ∈ Q) (fun c => Fac Q (trd u a0) k (rcell c)) ∧ InBox (boxC n H u) (· ∈ Q) (Fac Q (trd u a0) k) := by
  have hcell := h.cell; have hface := h.face
  simp only [okCell, okFace] at hcell hface
  have h1 : ∀ c, c ∈ tr u C → _ := fun c hc => hcell _ (mem_tr'.mp hc)
  have h2 : ∀ c, Fac (tr u C) (trd u a0) k c → _ := fun c hc => hface _ ((fac_tr u C a0 k c).mp hc)
  simp only [okCc, okEc, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Prod.fst_sub, Prod.snd_sub] at h1 h2
  refine ⟨tr u C, ⟨Congruent.trans h.cong (congr_tr u C), (opt_tr u h.opt).1, h.two, ?_, by rw [(opt_tr u h.opt).2, h.d]⟩, ?_, ?_, ?_⟩
  · rw [It_trd, h.out]
    simp only [outD, trd, a0, rev, dest, dir, rd, rv, cnx]
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · simp; ring
    · simp; ring
    · rfl
  · refine ⟨fun c hc => ?_, fun c hc => ?_⟩
    · have := h1 c hc; push_cast; omega
    · have := h2 c hc; push_cast; omega
  · refine ⟨fun c hc => ?_, fun c hc => ?_⟩
    · have := h1 _ hc; simp only [rcell, cnx] at *; push_cast; omega
    · have := h2 _ hc; simp only [rcell, cnx] at *; push_cast; omega
  · intro c hc
    simp only [boxC]
    rcases hc with hc | hc
    · have := h1 c hc; omega
    · have := h2 c hc; omega

end Fences.Lay

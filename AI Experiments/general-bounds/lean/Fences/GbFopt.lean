import Fences.GbModel
import Fences.GbCorr
import Fences.GbIso

/-!
# `f ≤ F_opt` and the isoperimetric bound
-/

namespace Fences
open Finset

theorem mid_near (d : Dart) : 2 * (rc d).1 ≤ (mid d).1 ∧ (mid d).1 ≤ 2 * (rc d).1 + 2 ∧ 2 * (rc d).2 ≤ (mid d).2 ∧ (mid d).2 ≤ 2 * (rc d).2 + 2 := by
  obtain ⟨⟨x, y⟩, h⟩ := d; fin_cases h <;> simp [rc, quad, mid, dest, dir] <;> omega

theorem len_le (v : Vec) : len v ≤ |(v.1 : ℝ)| + |(v.2 : ℝ)| := by
  unfold len
  rw [Real.sqrt_le_left (by positivity), ← sq_abs (v.1 : ℝ), ← sq_abs (v.2 : ℝ)]
  nlinarith [mul_nonneg (abs_nonneg (v.1 : ℝ)) (abs_nonneg (v.2 : ℝ))]
theorem len_nonneg (v : Vec) : 0 ≤ len v := Real.sqrt_nonneg _

/-- all distances between midpoints of edges of an `n`-omino are bounded -/
theorem len_mid {n : ℕ} {P : Finset Cell} (hP : IsPolyomino n P) {a b : Dart} (ha : Bd P a) (hb : Bd P b) : len (mid a - mid b) ≤ 4 * (n + 1) := by
  obtain ⟨X0, X1, Y0, Y1, hX, hY, hs, hbox⟩ := exists_bbox n P hP
  have h1 := hbox _ ha.1; have h2 := hbox _ hb.1
  have h3 := mid_near a; have h4 := mid_near b
  refine (len_le _).trans ?_
  have : |(mid a - mid b).1| + |(mid a - mid b).2| ≤ 4 * (n + 1) := by
    have e1 : |(mid a - mid b).1| ≤ 2 * (n + 1) := by rw [Prod.fst_sub, abs_le]; omega
    have e2 : |(mid a - mid b).2| ≤ 2 * (n + 1) := by rw [Prod.snd_sub, abs_le]; omega
    linarith
  exact_mod_cast this

theorem len_optV {n : ℕ} {P : Finset Cell} (hP : IsPolyomino n P) {a : Dart} {k : ℕ} (h : IsOpt P a k) : len (optV P a k) ≤ 4 * (n + 1) :=
  len_mid hP (h.bd.It k) h.bd

/-- pairwise incongruent `n`-ominoes: bounded number -/
theorem selection_length {n : ℕ} (L : List (Finset Cell)) (hL : ∀ P ∈ L, IsPolyomino n P) (hd : L.Pairwise fun P Q => ¬ Congruent P Q) :
    L.length ≤ (Ico (0 : ℤ) (n + 1) ×ˢ Ico (0 : ℤ) (n + 1)).powerset.card := by
  classical
  have key : ∀ P : Finset Cell, ∃ t : Cell, IsPolyomino n P → tr t P ⊆ Ico (0 : ℤ) (n + 1) ×ˢ Ico (0 : ℤ) (n + 1) := by
    intro P
    by_cases hP : IsPolyomino n P
    · obtain ⟨X0, X1, Y0, Y1, hX, hY, hs, hbox⟩ := exists_bbox n P hP
      refine ⟨(-X0, -Y0), fun _ c hc => ?_⟩
      obtain ⟨d, hd, rfl⟩ := mem_image.mp hc
      have := hbox d hd
      simp only [mem_product, mem_Ico, Prod.fst_add, Prod.snd_add]; omega
    · exact ⟨0, fun h => absurd h hP⟩
  choose t ht using key
  have hnd : (L.map fun P => tr (t P) P).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    refine hd.imp fun {P Q} h e => h ⟨false, false, false, t P - t Q, ?_⟩
    have e1 : Q = tr (-t Q) (tr (t P) P) := by rw [e, tr_tr, add_neg_cancel, tr_zero]
    rw [tr_tr, ← sub_eq_add_neg] at e1
    exact e1.trans (by simp [tr, sym])
  rw [← List.length_map (as := L) fun P => tr (t P) P, ← List.toFinset_card_of_nodup hnd]
  refine card_le_card fun Q hQ => ?_
  obtain ⟨P, hP, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hQ)
  exact mem_powerset.mpr (ht P (hL P hP))

theorem lsum_le {α : Type} (l : List α) (f : α → ℝ) (c : ℝ) (h : ∀ x ∈ l, f x ≤ c) : (l.map f).sum ≤ l.length * c := by
  have := List.sum_le_length_nsmul (l.map f) c (by simpa using h)
  simpa using this

theorem optd_sum_le {n : ℕ} (l : List (Finset Cell × Dart × ℕ)) (h : ∀ x ∈ l, IsPolyomino n x.1 ∧ IsOuterOpt x.1 x.2.1 x.2.2) :
    (l.map fun x => optd x.1 x.2.1 x.2.2).sum ≤ l.length * (n : ℤ) ^ 2 := by
  have := List.sum_le_length_nsmul (l.map fun x => optd x.1 x.2.1 x.2.2) ((n : ℤ) ^ 2) (by
    intro y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact (correction_bounds n x.1 x.2.1 x.2.2 (h x hx).1 (h x hx).2).1)
  simpa using this

theorem value_bounded (n : ℕ) : ∃ C : ℤ, ∀ l, IsSelection n l → value64 l ≤ C := by
  set N := (Ico (0 : ℤ) (n + 1) ×ˢ Ico (0 : ℤ) (n + 1)).powerset.card with hN
  refine ⟨⌈4 / Real.pi * (N * (4 * (n + 1))) ^ 2 + 8 * (N * (n : ℝ) ^ 2)⌉, fun l hl => ?_⟩
  have hlen : l.length ≤ N := by
    have := selection_length (l.map Prod.fst) (by
      intro P hP; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hP; exact (hl.options x hx).1) (List.pairwise_map.mpr hl.distinct)
    rw [List.length_map] at this; exact this
  have hlen' : (l.length : ℝ) ≤ N := by exact_mod_cast hlen
  have h1 := Phi_le_sq (l.map fun x => optV x.1 x.2.1 x.2.2)
  have h2 := optd_sum_le l hl.options
  rw [List.map_map] at h1
  have h3 := lsum_le l (len ∘ fun x => optV x.1 x.2.1 x.2.2) (4 * (n + 1)) fun x hx => len_optV (hl.options x hx).1 (hl.options x hx).2.1
  have h4 : 0 ≤ (l.map (len ∘ fun x => optV x.1 x.2.1 x.2.2)).sum := List.sum_nonneg (by
    intro y hy; obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy; exact len_nonneg _)
  have h5 : (l.map (len ∘ fun x => optV x.1 x.2.1 x.2.2)).sum ≤ N * (4 * (n + 1)) := h3.trans (by gcongr)
  have h6 : (((l.map fun x => optd x.1 x.2.1 x.2.2).sum : ℤ) : ℝ) ≤ N * (n : ℝ) ^ 2 := by
    refine le_trans (by exact_mod_cast h2 : _ ≤ (l.length : ℝ) * (n : ℝ) ^ 2) (by gcongr)
  have h7 : (Phi (l.map fun x => optV x.1 x.2.1 x.2.2) : ℝ) ≤ 4 / Real.pi * (N * (4 * (n + 1))) ^ 2 :=
    h1.trans (by have := Real.pi_pos; gcongr)
  rw [← Int.cast_le (R := ℝ)]
  refine le_trans ?_ (Int.le_ceil _)
  unfold value64; push_cast at h6 ⊢; linarith

theorem fence_incongruent {n : ℕ} {F : Finset (Finset Cell)} (hF : IsFence n F) {P Q : Finset Cell} (hP : P ∈ F) (hQ : Q ∈ F) (h : Congruent P Q) : P = Q := by
  obtain ⟨_, _, hu⟩ := hF.each_once P (hF.pieces P hP)
  have hr : Congruent P P := ⟨false, false, false, 0, by simp [sym]⟩
  exact (hu P ⟨hP, hr⟩).trans (hu Q ⟨hQ, h⟩).symm

/-- the selection of a fence -/
theorem fence_selection {n : ℕ} {F : Finset (Finset Cell)} {R : Finset Cell} (hF : IsFence n F) (hR : IsRegion F R) (hbig : 4 * n ^ 2 < R.card) :
    ∃ l, IsSelection n l ∧ (l.map fun x => x.1).Nodup ∧ (∀ x ∈ l, x.1 ∈ F) ∧ (l.map fun x => optV x.1 x.2.1 x.2.2).sum = 0 ∧
      8 * (R.card : ℤ) ≤ area2 (l.map fun x => optV x.1 x.2.1 x.2.2) + (l.map fun x => optd x.1 x.2.1 x.2.2).sum := by
  obtain ⟨l, h1, h2, h3, h4, h5, h6⟩ := model_outer (fun Q hQ => (hF.pieces Q hQ).2) hF.disjoint (fun Q hQ => (hF.pieces Q hQ).1) hR hbig
  refine ⟨l, ⟨fun x hx => ⟨hF.pieces _ (h2 x hx).1, (h2 x hx).2⟩, ?_, h4, by rw [h5]; exact Even.zero⟩, h1, fun x hx => (h2 x hx).1, h3, h6⟩
  have : l.Pairwise fun x y => x.1 ≠ y.1 := List.pairwise_map.mp h1
  exact this.imp_of_mem fun hx hy hne hc => hne (fence_incongruent hF (h2 _ hx).1 (h2 _ hy).1 hc)

theorem fopt_bound : FoptStatement := by
  classical
  intro n F R hF hR hbig
  obtain ⟨l, hl, _, _, h0, h8⟩ := fence_selection hF hR hbig
  obtain ⟨C, hC⟩ := value_bounded n
  obtain ⟨X, ⟨l', hl', e⟩, hX⟩ := Int.exists_greatest_of_bdd (P := fun x => ∃ l, IsSelection n l ∧ value64 l = x)
    ⟨C, by rintro _ ⟨l, hl, rfl⟩; exact hC l hl⟩ ⟨_, l, hl, rfl⟩
  refine ⟨X, ⟨⟨l', hl', e⟩, fun x hx => hX x hx⟩, le_trans ?_ (hX _ ⟨l, hl, rfl⟩)⟩
  have := area2_le_Phi _ h0
  unfold value64; linarith

theorem ellSet_bdd {n : ℕ} {P : Finset Cell} (hP : IsPolyomino n P) : BddAbove (ellSet P) := by
  refine ⟨4 * (n + 1) / 2, ?_⟩
  rintro r ⟨a, b, ha, hb, rfl⟩
  have := len_mid hP ha.1 hb.1
  unfold len at this; simp only [Prod.fst_sub, Prod.snd_sub] at this; linarith

theorem ell_nonneg (P : Finset Cell) : 0 ≤ ell P := by
  refine Real.sSup_nonneg ?_
  rintro r ⟨a, b, _, _, rfl⟩; positivity

theorem len_le_ell {n : ℕ} {P : Finset Cell} (hP : IsPolyomino n P) {a : Dart} {k : ℕ} (h : IsOuterOpt P a k) : len (optV P a k) ≤ 2 * ell P := by
  have : len (optV P a k) / 2 ≤ ell P := le_csSup (ellSet_bdd hP) ⟨_, _, outer_It h.2 k, h.2, rfl⟩
  linarith

theorem disc_bound : DiscStatement := by
  classical
  intro n F R hF hR hbig
  obtain ⟨l, hl, hnd, hsub, h0, h8⟩ := fence_selection hF hR hbig
  have h1 := Phi_le_sq (l.map fun x => optV x.1 x.2.1 x.2.2)
  have h2 := area2_le_Phi _ h0
  have h3 := optd_sum_le l hl.options
  rw [List.map_map] at h1
  have hF' : (l.map fun x => x.1).toFinset ⊆ F := fun P hP => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hP); exact hsub x hx
  have hlen : l.length ≤ F.card := by
    have := card_le_card hF'; rwa [List.toFinset_card_of_nodup hnd, List.length_map] at this
  have hell : (l.map fun x => ell x.1).sum ≤ ∑ P ∈ F, ell P := by
    have e : (l.map fun x => ell x.1).sum = ∑ P ∈ (l.map fun x => x.1).toFinset, ell P := by
      rw [List.sum_toFinset _ hnd, List.map_map]; rfl
    rw [e]; exact Finset.sum_le_sum_of_subset_of_nonneg hF' fun P _ _ => ell_nonneg P
  have h4 : (l.map (len ∘ fun x => optV x.1 x.2.1 x.2.2)).sum ≤ 2 * ∑ P ∈ F, ell P := by
    have : (l.map (len ∘ fun x => optV x.1 x.2.1 x.2.2)).sum ≤ (l.map fun x => 2 * ell x.1).sum :=
      List.sum_le_sum fun x hx => len_le_ell (hl.options x hx).1 (hl.options x hx).2
    rw [List.sum_map_mul_left] at this; linarith
  have h5 : 0 ≤ (l.map (len ∘ fun x => optV x.1 x.2.1 x.2.2)).sum := List.sum_nonneg (by
    intro y hy; obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy; exact len_nonneg _)
  have hpi := Real.pi_pos
  have h6 : (Phi (l.map fun x => optV x.1 x.2.1 x.2.2) : ℝ) ≤ 4 / Real.pi * (2 * ∑ P ∈ F, ell P) ^ 2 := h1.trans (by gcongr)
  have h7 : 64 * (R.card : ℝ) ≤ Phi (l.map fun x => optV x.1 x.2.1 x.2.2) + 8 * (F.card * (n : ℝ) ^ 2) := by
    have h9 : (l.length : ℤ) * (n : ℤ) ^ 2 ≤ F.card * (n : ℤ) ^ 2 := by gcongr
    have : 64 * (R.card : ℤ) ≤ Phi (l.map fun x => optV x.1 x.2.1 x.2.2) + 8 * (F.card * (n : ℤ) ^ 2) := by linarith
    exact_mod_cast this
  have h10 : 4 / Real.pi * (2 * ∑ P ∈ F, ell P) ^ 2 = 64 * ((∑ P ∈ F, ell P) ^ 2 / (4 * Real.pi)) := by field_simp; ring
  rw [h10] at h6; linarith

end Fences

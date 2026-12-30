import Fences.Gk7b
import Fences.GbBox

/-!
# Clean pieces, part 8a: a piece with two cells at distance `n - 1` is a monotone path
-/

namespace Fences
open Finset

theorem Connected.cross {P : Finset Cell} (h : Connected Adj4 P) (A : Cell → Prop) {p q : Cell} (hp : p ∈ P) (hq : q ∈ P) (h1 : A p) (h2 : ¬ A q) :
    ∃ x ∈ P, ∃ y ∈ P, A x ∧ ¬ A y ∧ Adj4 x y := by
  by_contra hcon; push Not at hcon
  have : ∀ z, Relation.ReflTransGen (fun a b => a ∈ P ∧ b ∈ P ∧ Adj4 a b) p z → A z := by
    intro z hz
    induction hz with
    | refl => exact h1
    | tail _ hs ih =>
      by_contra hc; exact hcon _ hs.1 _ hs.2.1 ih hc hs.2.2
  exact h2 (this q (h.2 p hp q hq))

theorem path_of_far {n c a : ℕ} {Q : Finset Cell} (hQ : IsPolyomino n Q) (h0 : ((0, 0) : Cell) ∈ Q) (h1 : (((a : ℤ) - 1, (c : ℤ)) : Cell) ∈ Q) (ha : 1 ≤ a) (hn : a + c = n) :
    ∃ S ⊆ range (n - 1), S.card = c ∧ Q = pathP (0, 0) S (n - 1) := by
  have key : ∀ i : ℕ, i + 1 < n → ∃ x ∈ Q, ∃ y ∈ Q, x.1 + x.2 = i ∧ y.1 + y.2 = i + 1 ∧ Adj4 x y := by
    intro i hi
    obtain ⟨x, hx, y, hy, h2, h3, h4⟩ := hQ.2.cross (fun z => z.1 + z.2 ≤ i) h0 h1 (by simp) (by simp only; omega)
    refine ⟨x, hx, y, hy, ?_, ?_, h4⟩ <;> rcases adj4_iff.mp h4 with h | h | h | h <;> have e1 := congrArg Prod.fst h <;> have e2 := congrArg Prod.snd h <;>
      simp only at e1 e2 h2 h3 <;> omega
  have hf : ∀ i : ℕ, ∃ x : Cell, i < n → x ∈ Q ∧ x.1 + x.2 = i := by
    intro i
    by_cases hi : i + 1 < n
    · obtain ⟨x, hx, _, _, h, _⟩ := key i hi; exact ⟨x, fun _ => ⟨hx, h⟩⟩
    · exact ⟨_, fun h => ⟨h1, by simp only; omega⟩⟩
  choose f hf using hf
  have him : (range n).image f = Q := by
    refine eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp hx; exact (hf i (mem_range.mp hi)).1
    · rw [card_image_of_injOn, card_range, hQ.1]
      intro i hi j hj h
      have a1 := (hf i (mem_range.mp hi)).2; have a2 := (hf j (mem_range.mp hj)).2
      rw [h] at a1; omega
  have huniq : ∀ x ∈ Q, ∀ i : ℕ, x.1 + x.2 = i → x = f i := by
    intro x hx i hi
    rw [← him] at hx; obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
    have := (hf j (mem_range.mp hj)).2
    rw [show j = i by omega]
  set S := (range (n - 1)).filter fun i => f (i + 1) = ((f i).1, (f i).2 + 1) with hS
  have hstep : ∀ i, i + 1 < n → f (i + 1) = ((f i).1 + 1, (f i).2) ∨ f (i + 1) = ((f i).1, (f i).2 + 1) := by
    intro i hi
    obtain ⟨x, hx, y, hy, h2, h3, h4⟩ := key i hi
    have ex := huniq x hx i h2; have ey := huniq y hy (i + 1) (by push_cast; exact h3)
    rw [← ex, ← ey]
    rcases adj4_iff.mp h4 with h | h | h | h
    · exact .inl h
    · exfalso; have e1 := congrArg Prod.fst h; have e2 := congrArg Prod.snd h; simp only at e1 e2; omega
    · exact .inr h
    · exfalso; have e1 := congrArg Prod.fst h; have e2 := congrArg Prod.snd h; simp only at e1 e2; omega
  have hpc : ∀ i, i < n → f i = pc4 (0, 0) S i := by
    intro i
    induction i with
    | zero => intro _; rw [pc4_zero]; exact (huniq _ h0 0 (by simp)).symm
    | succ i ih =>
      intro hi
      have ih := ih (by omega)
      have h5 : i ∈ S ↔ f (i + 1) = ((f i).1, (f i).2 + 1) := by rw [hS, mem_filter, mem_range]; exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
      by_cases hs : i ∈ S
      · rw [h5.mp hs, ih]; unfold pc4; rw [hgt_succ, ite_eq_left hs]; ext <;> simp
      · have := (hstep i hi).resolve_right fun h => hs (h5.mpr h)
        rw [this, ih]; unfold pc4; rw [hgt_succ, ite_eq_right hs]; ext <;> simp; ring
  have hsub : S ⊆ range (n - 1) := filter_subset _ _
  refine ⟨S, hsub, ?_, ?_⟩
  · have e := huniq _ h1 (n - 1) (by simp only; omega)
    rw [hpc _ (by omega), pc4_last _ hsub] at e
    have := congrArg Prod.snd e; simp only at this; omega
  · rw [← him]; unfold pathP; rw [show n - 1 + 1 = n by omega]
    exact image_congr fun i hi => hpc i (mem_range.mp hi)

/-- such a path is in standard position, unless the first or the last step goes up -/
theorem path_std {n c : ℕ} (hn : 2 * c + 2 ≤ n) (hc : 1 ≤ c) {S : Finset ℕ} (hS : S ⊆ range (n - 1)) (hc' : S.card = c) (h0 : 0 ∉ S) (h1 : n - 2 ∉ S) :
    Std (n - c) c (pathP (0, 0) S (n - 1)) := by
  have hl : hgt S (n - 1) = c := by rw [hgt_last hS, hc']
  have hl' : hgt S (n - 2) = c := by
    have := hgt_succ S (n - 2); rw [ite_eq_right h1, show n - 2 + 1 = n - 1 by omega] at this; omega
  have h01 : hgt S 1 = 0 := by rw [hgt_succ, hgt_zero, ite_eq_right h0]
  refine ⟨mem_pathP.mpr ⟨0, by omega, pc4_zero _ _⟩, mem_pathP.mpr ⟨n - 1, le_rfl, ?_⟩, ?_, ?_, ?_, ?_, fun h => by omega⟩
  · unfold pc4; rw [hl]; ext <;> simp; omega
  · intro p hp; have := pathP_box hS hp; rw [hc'] at this; simp only at this; omega
  · intro p hp hx
    obtain ⟨i, hi, rfl⟩ := mem_pathP.mp hp
    simp only [pc4] at hx ⊢
    rcases Nat.eq_zero_or_pos i with rfl | h
    · simp [hgt_zero]
    · have := (hgt_mono S (i := 1) (j := i) h).2; omega
  · intro p hp hx
    obtain ⟨i, hi, rfl⟩ := mem_pathP.mp hp
    simp only [pc4] at hx ⊢
    rcases Nat.lt_or_ge (n - 2) i with h | h
    · rw [show i = n - 1 by omega, hl]; simp
    · have := hgt_mono S h; omega
  · intro _ p hp q hq hpq
    have b1 := pathP_box hS hp; have b2 := pathP_box hS hq; rw [hc'] at b1 b2
    obtain ⟨i, hi, rfl⟩ := mem_pathP.mp hp; obtain ⟨j, hj, rfl⟩ := mem_pathP.mp hq
    rcases le_total i j with h | h
    · have := pc4_mono (0, 0) S h; simp only at b1 b2; omega
    · have := pc4_mono (0, 0) S h; simp only at b1 b2; omega

/-- distance of two cells -/
theorem poly_dist {n : ℕ} {P : Finset Cell} (hP : IsPolyomino n P) {p q : Cell} (hp : p ∈ P) (hq : q ∈ P) : |q.1 - p.1| + |q.2 - p.2| ≤ (n : ℤ) - 1 := by
  obtain ⟨X0, X1, Y0, Y1, hX, hY, hs, hb⟩ := exists_bbox n P hP
  have b1 := hb p hp; have b2 := hb q hq
  have h1 : |q.1 - p.1| ≤ X1 - X0 - 1 := abs_le.mpr ⟨by omega, by omega⟩
  have h2 : |q.2 - p.2| ≤ Y1 - Y0 - 1 := abs_le.mpr ⟨by omega, by omega⟩
  omega

/-- type (E): the vector in terms of the two cells -/
theorem TypeE.cells {P : Finset Cell} {a : Dart} {k : ℕ} (h : TypeE P a k) : ∃ x y z : Bool,
    sym x y z (rc (It P a k) - rc a) = (cA (optV P a k) / 2 - 1, cC (optV P a k) / 2) ∧ 2 ∣ cA (optV P a k) ∧ 2 ∣ cC (optV P a k) ∧
      cA (optV P a k) + cC (optV P a k) ≤ 2 * (|(rc (It P a k)).1 - (rc a).1| + |(rc (It P a k)).2 - (rc a).2|) + 2 := by
  obtain ⟨h1, -, h2, h3⟩ := h
  have hv := optV_cells P a k
  have hs := cAC (optV P a k)
  have hle := cC_le_cA (optV P a k); have h0 := cC_nonneg (optV P a k)
  have hnn : nrm (It P a k) = - nrm a := by
    unfold nrm; rw [h1]; have : ∀ x : Fin 4, dir (x + 2 + 1) = - dir (x + 1) := by decide
    exact this _
  rw [hnn] at hv h2
  generalize optV P a k = v at *
  generalize rc (It P a k) = q at *
  generalize rc a = p at *
  obtain ⟨p1, p2⟩ := p; obtain ⟨q1, q2⟩ := q; obtain ⟨v1, v2⟩ := v
  have hv1 := congrArg Prod.fst hv; have hv2 := congrArg Prod.snd hv
  clear hv
  generalize cA (v1, v2) = A at *; generalize cC (v1, v2) = C at *
  have ab1 := abs_cases v1; have ab2 := abs_cases v2
  have ac1 := abs_cases (q1 - p1); have ac2 := abs_cases (q2 - p2)
  dsimp only at h3 ⊢
  rcases nrm_cases a with hn | hn | hn | hn <;> rw [hn] at h2 hv1 hv2 <;> simp [dot] at h2 hv1 hv2 hs
  · rcases le_total 0 v2 with hh | hh
    · exact ⟨false, true, false, by simp [sym]; omega, by omega, by omega, by omega⟩
    · exact ⟨false, true, true, by simp [sym]; omega, by omega, by omega, by omega⟩
  · rcases le_total 0 v1 with hh | hh
    · exact ⟨true, true, false, by simp [sym]; omega, by omega, by omega, by omega⟩
    · exact ⟨true, true, true, by simp [sym]; omega, by omega, by omega, by omega⟩
  · rcases le_total 0 v2 with hh | hh
    · exact ⟨false, false, false, by simp [sym]; omega, by omega, by omega, by omega⟩
    · exact ⟨false, false, true, by simp [sym]; omega, by omega, by omega, by omega⟩
  · rcases le_total 0 v1 with hh | hh
    · exact ⟨true, false, false, by simp [sym]; omega, by omega, by omega, by omega⟩
    · exact ⟨true, false, true, by simp [sym]; omega, by omega, by omega, by omega⟩

/-- the class of an option of type (E) -/
theorem TypeE.class {n : ℕ} {P : Finset Cell} {a : Dart} {k : ℕ} (h : TypeE P a k) (hP : IsPolyomino n P) (ho : IsOuterOpt P a k) :
    ∃ x z : ℕ, cls (optV P a k) = (2 * (x : ℤ), 2 * (z : ℤ)) ∧ z ≤ x ∧ 1 ≤ x ∧ x + z ≤ n := by
  obtain ⟨_, _, _, -, h2, h3, h4⟩ := h.cells
  have h5 := poly_dist hP ho.1.bd.1 (ho.1.bd.It k).1
  have := cC_nonneg (optV P a k); have := cC_le_cA (optV P a k); have := h.2.2.2
  refine ⟨(cA (optV P a k) / 2).toNat, (cC (optV P a k) / 2).toNat, Prod.ext ?_ ?_, by omega, by omega, by omega⟩ <;> simp only [cls] <;> omega

/-- a piece with a class `(a, c)`, `a + c = n`, is a path -/
theorem TypeE.path {n x z : ℕ} {P : Finset Cell} {a : Dart} {k : ℕ} (h : TypeE P a k) (hP : IsPolyomino n P) (ho : IsOuterOpt P a k)
    (hc : cls (optV P a k) = (2 * (x : ℤ), 2 * (z : ℤ))) (hn : x + z = n) :
    ∃ S ⊆ range (n - 1), S.card = z ∧ Congruent P (pathP (0, 0) S (n - 1)) := by
  obtain ⟨s1, s2, s3, h1, -⟩ := h.cells
  have e1 : cA (optV P a k) = 2 * x := congrArg Prod.fst hc
  have e2 : cC (optV P a k) = 2 * z := congrArg Prod.snd hc
  have := h.2.2.2
  have hcon : Congruent P (P.image fun p => sym s1 s2 s3 p + -(sym s1 s2 s3 (rc a))) := ⟨s1, s2, s3, _, rfl⟩
  obtain ⟨S, hS, hS', e⟩ := path_of_far (a := x) (c := z) (hP.congr hcon)
    (mem_image.mpr ⟨rc a, ho.1.bd.1, add_neg_cancel _⟩)
    (mem_image.mpr ⟨rc (It P a k), (ho.1.bd.It k).1, by
      rw [← sub_eq_add_neg, ← sym_sub, h1, e1, e2]; ext <;> simp⟩) (by omega) hn
  exact ⟨S, hS, hS', e ▸ hcon⟩

end Fences

import Fences.LsF4

/-! The body that belongs to a multiset of classes: lower bound for its area -/

namespace Fences.LS
open Filter Topology MeasureTheory ComplexConjugate Finset
open Complex (I)

def dt (u v : ℂ) : ℝ := u.re * v.im - u.im * v.re

/-- the open sector-triangle `{x p + y (q - p) : 0 < y < x ≤ 1}` -/
noncomputable def triL (p q : ℂ) : ℂ →ₗ[ℝ] ℂ := Matrix.toLin Complex.basisOneI Complex.basisOneI !![p.re, q.re - p.re; p.im, q.im - p.im]
theorem triL_apply (p q u : ℂ) : triL p q u = ((u.re - u.im : ℝ) : ℂ) * p + (u.im : ℂ) * q := by
  unfold triL
  rw [Matrix.toLin_apply]
  simp only [Fin.sum_univ_two, Matrix.mulVec, dotProduct, Complex.coe_basisOneI_repr, Complex.coe_basisOneI, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  apply Complex.ext <;> simp <;> ring

def T0 : Set ℂ := {u | u.re ∈ Set.Ioc (0 : ℝ) 1 ∧ 0 < u.im ∧ u.im < u.re}

theorem vol_T0 : volume T0 = ENNReal.ofReal (1 / 2) := by
  have e : T0 = Complex.measurableEquivRealProd ⁻¹' (regionBetween (fun _ => (0 : ℝ)) (fun x => x) (Set.Ioc 0 1)) := by
    ext u; simp [T0, regionBetween, Complex.measurableEquivRealProd_apply]
  have hm : MeasurableSet (regionBetween (fun _ => (0 : ℝ)) (fun x => x) (Set.Ioc 0 1)) := measurableSet_regionBetween measurable_const measurable_id measurableSet_Ioc
  rw [e, Complex.volume_preserving_equiv_real_prod.measure_preimage hm.nullMeasurableSet, Measure.volume_eq_prod,
    volume_regionBetween_eq_integral (f := fun _ => (0 : ℝ)) (g := fun x => x) (by simp) ((Continuous.integrableOn_Icc continuous_id).mono_set Set.Ioc_subset_Icc_self) measurableSet_Ioc fun x hx => hx.1.le]
  congr 1
  simp only [Pi.sub_apply, sub_zero]
  rw [← intervalIntegral.integral_of_le zero_le_one, integral_id]; norm_num

theorem vol_triL (p q : ℂ) (h : 0 ≤ dt p q) : volume (triL p q '' T0) = ENNReal.ofReal (dt p q / 2) := by
  rw [Measure.addHaar_image_linearMap, vol_T0, ← ENNReal.ofReal_mul (abs_nonneg _)]
  have : LinearMap.det (triL p q) = dt p q := by
    unfold triL; rw [LinearMap.det_toLin, Matrix.det_fin_two_of]; unfold dt; ring
  rw [this, abs_of_nonneg h]; congr 1; ring

theorem T0_meas : MeasurableSet T0 := by unfold T0; measurability

variable {W : Set ℂ}

theorem oct_disj (p q : Fin 4 × Bool) (hpq : p ≠ q) (u : ℂ)
    (h1 : 0 < (I ^ (p.1 : ℕ) * (if p.2 then conj u else u)).im ∧ (I ^ (p.1 : ℕ) * (if p.2 then conj u else u)).im < (I ^ (p.1 : ℕ) * (if p.2 then conj u else u)).re)
    (h2 : 0 < (I ^ (q.1 : ℕ) * (if q.2 then conj u else u)).im ∧ (I ^ (q.1 : ℕ) * (if q.2 then conj u else u)).im < (I ^ (q.1 : ℕ) * (if q.2 then conj u else u)).re) : False := by
  obtain ⟨x, y⟩ := u
  have e2 : I ^ 2 = -1 := Complex.I_sq
  have e3 : I ^ 3 = -I := Complex.I_pow_three
  obtain ⟨k, b⟩ := p; obtain ⟨k', b'⟩ := q
  fin_cases k <;> cases b <;> fin_cases k' <;> cases b' <;> simp [e2, e3] at h1 h2 hpq <;> linarith

/-- the area of a body that contains the polygon of the classes `a_i (1, s_i)`, sorted by slope -/
theorem area_low (hb : IsBody W) (N : ℕ) (a s : ℕ → ℝ) (ha : ∀ i < N, 0 ≤ a i) (hs : ∀ i < N, 0 ≤ s i ∧ s i ≤ 1) (hm : ∀ i j, i ≤ j → j < N → s i ≤ s j)
    (hx : ∀ k ≤ N, (⟨∑ j ∈ range N, a j + ∑ j ∈ Ico k N, a j * s j, ∑ j ∈ range k, a j⟩ : ℂ) ∈ W) :
    4 * ∑ i ∈ range N, ∑ j ∈ range N, a i * a j * (1 + max (s i) (s j)) ≤ area W := by
  set x : ℕ → ℂ := fun k => ⟨∑ j ∈ range N, a j + ∑ j ∈ Ico k N, a j * s j, ∑ j ∈ range k, a j⟩ with hxd
  -- monotonicity of the coordinates
  have hY : ∀ k l, k ≤ l → l ≤ N → (x k).im ≤ (x l).im := fun k l h1 h2 => by
    simp only [hxd]
    exact sum_le_sum_of_subset_of_nonneg (range_mono h1) fun i hi _ => ha i (by have := mem_range.1 hi; omega)
  have hX : ∀ k l, k ≤ l → l ≤ N → (x l).re ≤ (x k).re := fun k l h1 h2 => by
    simp only [hxd]
    refine add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_left h1) fun i hi _ => ?_)
    have := (mem_Ico.1 hi).2; exact mul_nonneg (ha i this) (hs i this).1
  have hY0 : ∀ k ≤ N, 0 ≤ (x k).im := fun k hk => by
    simp only [hxd]; exact sum_nonneg fun i hi => ha i (by have := mem_range.1 hi; omega)
  have hYX : ∀ k ≤ N, (x k).im ≤ (x k).re := fun k hk => by
    refine (hY k N hk le_rfl).trans ?_
    simp only [hxd]
    exact le_add_of_nonneg_right (sum_nonneg fun i hi => mul_nonneg (ha i (mem_Ico.1 hi).2) (hs i (mem_Ico.1 hi).2).1)
  have hdet : ∀ k l, k ≤ l → l ≤ N → 0 ≤ dt (x k) (x l) := fun k l h1 h2 => by
    unfold dt
    have a1 := hY k l h1 h2; have a2 := hX k l h1 h2; have a3 := hY0 k (h1.trans h2); have a4 := hYX k (h1.trans h2)
    nlinarith
  -- the determinants
  have hd : ∀ k < N, dt (x k) (x (k + 1)) = ∑ j ∈ range N, a k * a j * (1 + max (s k) (s j)) := fun k hk => by
    have e1 : ∑ j ∈ range N, a j * max (s k) (s j) = s k * ∑ j ∈ range k, a j + ∑ j ∈ Ico k N, a j * s j := by
      rw [← sum_range_add_sum_Ico (fun j => a j * max (s k) (s j)) hk.le]
      congr 1
      · rw [mul_sum]; exact sum_congr rfl fun j hj => by rw [max_eq_left (hm j k (mem_range.1 hj).le hk)]; ring
      · exact sum_congr rfl fun j hj => by rw [max_eq_right (hm k j (mem_Ico.1 hj).1 (mem_Ico.1 hj).2)]
    have e2 : ∑ j ∈ range N, a k * a j * (1 + max (s k) (s j)) = a k * (∑ j ∈ range N, a j + ∑ j ∈ range N, a j * max (s k) (s j)) := by
      rw [mul_add, mul_sum, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun j _ => by ring
    rw [e2, e1]
    unfold dt
    have e3 : ∑ j ∈ Ico k N, a j * s j = a k * s k + ∑ j ∈ Ico (k + 1) N, a j * s j := (sum_eq_sum_Ico_succ_bot hk _)
    simp only [hxd]; rw [sum_range_succ, e3]; ring
  -- the triangles
  have hsub : ∀ k < N, triL (x k) (x (k + 1)) '' T0 ⊆ W := by
    rintro k hk _ ⟨u, ⟨h1, h2, h3⟩, rfl⟩
    rw [triL_apply]
    have hu := h1.1
    have h4 := hb.comb (hx k hk.le) (hx (k + 1) hk) (r := (u.re - u.im) / u.re) (s := u.im / u.re) (div_nonneg (by linarith) hu.le) (by positivity) (by field_simp; ring)
    have h5 := hb.scale h4 hu.le h1.2
    convert h5 using 1
    have : (u.re : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
    push_cast; field_simp; rfl
  -- position of the triangles
  have hpos : ∀ k < N, ∀ w ∈ triL (x k) (x (k + 1)) '' T0, 0 < dt (x k) (x (k + 1)) → 0 < dt (x k) w ∧ 0 < dt w (x (k + 1)) ∧ 0 < w.im ∧ w.im < w.re := by
    rintro k hk _ ⟨u, ⟨h1, h2, h3⟩, rfl⟩ hd0
    rw [triL_apply]
    have c1 : dt (x k) (((u.re - u.im : ℝ) : ℂ) * x k + (u.im : ℂ) * x (k + 1)) = u.im * dt (x k) (x (k + 1)) := by unfold dt; simp; ring
    have c2 : dt (((u.re - u.im : ℝ) : ℂ) * x k + (u.im : ℂ) * x (k + 1)) (x (k + 1)) = (u.re - u.im) * dt (x k) (x (k + 1)) := by unfold dt; simp; ring
    have y0 := hY0 k hk.le; have y1 := hY0 (k + 1) hk; have z0 := hYX k hk.le; have z1 := hYX (k + 1) hk
    refine ⟨by rw [c1]; exact mul_pos h2 hd0, by rw [c2]; exact mul_pos (by linarith) hd0, ?_, ?_⟩
    · simp
      have : 0 < (x (k + 1)).im := by
        rcases y1.eq_or_lt with h | h
        · have h' := hY k (k + 1) (by omega) hk
          have : (x k).im = 0 := by linarith
          unfold dt at hd0; rw [← h, this] at hd0; simp at hd0
        · exact h
      have := mul_pos h2 this; have := mul_nonneg (show 0 ≤ u.re - u.im by linarith) y0; linarith
    · simp
      have : (x k).im < (x k).re := by
        rcases z0.eq_or_lt with h | h
        · have a1 := hX k (k + 1) (by omega) hk; have a2 := hY k (k + 1) (by omega) hk
          unfold dt at hd0; exfalso; nlinarith
        · exact h
      have := mul_lt_mul_of_pos_left this (show 0 < u.re - u.im by linarith); have := mul_le_mul_of_nonneg_left z1 h2.le
      linarith
  -- all copies
  let g : Fin 4 × Bool → ℂ → ℂ := fun p u => I ^ (p.1 : ℕ) * (if p.2 then conj u else u)
  let S : Finset ((Fin 4 × Bool) × ℕ) := univ ×ˢ (range N).filter fun k => 0 < dt (x k) (x (k + 1))
  have hTm : ∀ k, MeasurableSet (triL (x k) (x (k + 1)) '' T0) ∨ ¬ 0 < dt (x k) (x (k + 1)) := fun k => by
    by_cases h : 0 < dt (x k) (x (k + 1))
    · left
      have hdet : LinearMap.det (triL (x k) (x (k + 1))) ≠ 0 := by
        unfold triL; rw [LinearMap.det_toLin, Matrix.det_fin_two_of]; unfold dt at h; intro h'; nlinarith
      let e := LinearEquiv.ofIsUnitDet (f := triL (x k) (x (k + 1))) (v := Complex.basisOneI) (v' := Complex.basisOneI) (by
        rw [LinearMap.det_toMatrix]; exact isUnit_iff_ne_zero.2 hdet)
      have : triL (x k) (x (k + 1)) '' T0 = e.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv '' T0 := rfl
      rw [this]; exact (MeasurableEquiv.measurableSet_image _).2 T0_meas
    · exact Or.inr h
  have hgW : ∀ p u, g p u ∈ W → u ∈ W := by
    rintro ⟨k, b⟩ u h
    have h1 : ∀ m : ℕ, ∀ v, I ^ m * v ∈ W → v ∈ W := by
      intro m; induction m with
      | zero => intro v h; simpa using h
      | succ m ih =>
        intro v h
        rw [pow_succ, mul_assoc] at h
        have h2 := hb.neg (hb.rot _ (ih _ h))
        rwa [← mul_assoc, Complex.I_mul_I, neg_one_mul, neg_neg] at h2
    have h2 := h1 _ _ h
    cases b
    · exact h2
    · have := hb.refl _ h2; simpa using this
  have hdis : (S : Set ((Fin 4 × Bool) × ℕ)).PairwiseDisjoint fun i => g i.1 ⁻¹' (triL (x i.2) (x (i.2 + 1)) '' T0) := by
    rintro ⟨p, k⟩ hk ⟨q, l⟩ hl hne
    simp only [S, coe_product, Set.mem_prod, mem_coe, mem_filter, mem_range, mem_univ, true_and] at hk hl
    rw [Function.onFun, Set.disjoint_left]
    intro u h1 h2
    have a1 := hpos k hk.1 _ h1 hk.2
    have a2 := hpos l hl.1 _ h2 hl.2
    by_cases hpq : p = q
    · subst hpq
      have hkl : k ≠ l := fun h => hne (by rw [h])
      -- different sectors
      have sec : ∀ k l, k < l → l < N → ∀ w : ℂ, 0 < dt w (x (k + 1)) → 0 < dt (x l) w → 0 < w.im → w.im < w.re → False := fun k l hkl hlN w b1 b2 b3 b4 => by
        have c := hdet (k + 1) l hkl hlN.le
        have d1 := hY0 l hlN.le; have d2 := hYX l hlN.le; have d3 := hY0 (k + 1) (by omega); have d4 := hYX (k + 1) (by omega)
        unfold dt at b1 b2 c
        have hw : 0 < w.re := by linarith
        have hl0 : 0 < (x l).re := by by_contra h'; have : (x l).re = 0 := by { linarith }
                                      have h5 : (x l).im = 0 := by { linarith }
                                      rw [this, h5] at b2; linarith
        nlinarith [mul_pos hl0 (sub_pos.2 (sub_pos.1 b1)), mul_nonneg hw.le c, mul_nonneg d3 b2.le, mul_nonneg (d3.trans d4) b2.le]
      rcases lt_or_gt_of_ne hkl with h | h
      · exact sec k l h hl.1 _ a1.2.1 a2.1 a1.2.2.1 a1.2.2.2
      · exact sec l k h hk.1 _ a2.2.1 a1.1 a1.2.2.1 a1.2.2.2
    · exact oct_disj p q hpq u a1.2.2 a2.2.2
  have hmp : ∀ i ∈ S, volume (g i.1 ⁻¹' (triL (x i.2) (x (i.2 + 1)) '' T0)) = ENNReal.ofReal (dt (x i.2) (x (i.2 + 1)) / 2) := fun i hi => by
    simp only [S, mem_product, mem_filter, mem_range, mem_univ, true_and] at hi
    rw [(sym_mp i.1).measure_preimage ((hTm i.2).resolve_right (not_not.2 hi.2)).nullMeasurableSet, vol_triL _ _ hi.2.le]
  have hvol : ENNReal.ofReal (4 * ∑ i ∈ range N, ∑ j ∈ range N, a i * a j * (1 + max (s i) (s j))) ≤ volume W := by
    calc _ = ∑ i ∈ S, volume (g i.1 ⁻¹' (triL (x i.2) (x (i.2 + 1)) '' T0)) := by
          rw [sum_congr rfl hmp, ← ENNReal.ofReal_sum_of_nonneg fun i hi => ?_]
          · congr 1
            simp only [S]; rw [sum_product]; simp only [sum_const, card_univ]
            rw [sum_filter_of_ne fun k hk h => ?_, ← sum_congr rfl fun k hk => hd k (mem_range.1 hk), ← sum_div]
            · simp; ring
            · have hk := mem_range.1 hk
              have h0 := hdet k (k + 1) (by omega) hk
              exact lt_of_le_of_ne h0 fun h' => h (by rw [← h']; simp)
          · simp only [S, mem_product, mem_filter, mem_range, mem_univ, true_and] at hi
            have := hi.2; positivity
      _ = volume (⋃ i ∈ S, g i.1 ⁻¹' (triL (x i.2) (x (i.2 + 1)) '' T0)) := by
          refine (measure_biUnion_finset hdis fun i hi => ?_).symm
          simp only [S, mem_product, mem_filter, mem_range, mem_univ, true_and] at hi
          exact (sym_mp i.1).measurable ((hTm i.2).resolve_right (not_not.2 hi.2))
      _ ≤ _ := by
          refine measure_mono (Set.iUnion₂_subset fun i hi u hu => hgW i.1 u ?_)
          simp only [S, mem_product, mem_filter, mem_range, mem_univ, true_and] at hi
          exact hsub i.2 hi.1 hu
  exact (ENNReal.ofReal_le_iff_le_toReal (body_vol hb)).1 hvol

end Fences.LS

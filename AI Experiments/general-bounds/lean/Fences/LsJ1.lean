import Fences.LsI3
import Fences.LsG9

/-! Hitting functions: geometry of cells, bounds for `V` [(23.3)] -/

namespace Fences.LS
open Filter Topology MeasureTheory Finset GS GE
open Complex (I)

/-! ### cells and reference vectors -/

/-- an outer edge beyond the cell `c` in the direction `u` -/
theorem beyond {P : Finset Cell} {c : Cell} (hc : c ∈ P) (u : ℂ) : ∃ d, OuterBd P d ∧ ip u (pt c) + (u.re + u.im) / 2 ≤ ip u ⟨((mid d).1 : ℝ) / 2, ((mid d).2 : ℝ) / 2⟩ := by
  rcases le_total 0 u.re with h | h
  · obtain ⟨i, d, h1, h2, -, -, h3⟩ := exists_outermost hc 0
    refine ⟨d, h3, ?_⟩
    obtain ⟨⟨x, y⟩, k⟩ := d
    have key : ∀ k : Fin 4, k + 1 = 0 → k = 3 := by decide
    have hk : k = 3 := key k h1
    subst hk
    simp only [rc, quad, dir] at h2
    have a1 := congrArg Prod.fst h2; have a2 := congrArg Prod.snd h2
    simp at a1 a2
    unfold ip pt mid dest dir; simp
    have b1 : ((x : ℤ) : ℝ) = c.1 + i + 1 := by exact_mod_cast (by omega : x = c.1 + i + 1)
    have b2 : ((y : ℤ) : ℝ) = c.2 + 1 := by exact_mod_cast (by omega : y = c.2 + 1)
    rw [b1, b2]
    have : 0 ≤ u.re * i := by positivity
    nlinarith
  · obtain ⟨i, d, h1, h2, -, -, h3⟩ := exists_outermost hc 2
    refine ⟨d, h3, ?_⟩
    obtain ⟨⟨x, y⟩, k⟩ := d
    have key : ∀ k : Fin 4, k + 1 = 2 → k = 1 := by decide
    have hk : k = 1 := key k h1
    subst hk
    simp only [rc, quad, dir] at h2
    have a1 := congrArg Prod.fst h2; have a2 := congrArg Prod.snd h2
    simp at a1 a2
    unfold ip pt mid dest dir; simp
    have b1 : ((x : ℤ) : ℝ) = c.1 - i := by exact_mod_cast (by omega : x = c.1 - i)
    have b2 : ((y : ℤ) : ℝ) = c.2 := by exact_mod_cast (by omega : y = c.2)
    rw [b1, b2]
    have : 0 ≤ -u.re * i := mul_nonneg (by linarith) (Nat.cast_nonneg _)
    nlinarith

theorem cell_dist {n : ℕ} {P : Finset Cell} (hP : IsPolyomino n P) {W : Set ℂ} (hb : IsBody W) {c c' : Cell} (hc : c ∈ P) (hc' : c' ∈ P) : hW W (pt c - pt c') ≤ dW W P := by
  obtain ⟨u, hu, h⟩ := hW_attain hb (pt c - pt c')
  obtain ⟨d, hd, h1⟩ := beyond hc u; obtain ⟨e, he, h2⟩ := beyond hc' (-u)
  have hv : (⟨(((mid d).1 - (mid e).1 : ℤ) : ℝ) / 2, (((mid d).2 - (mid e).2 : ℤ) : ℝ) / 2⟩ : ℂ) ∈ refs P := ⟨d, e, hd, he, rfl⟩
  have h3 := (le_hW hb hu _).trans (le_dN hP (hW_inv hb) hv)
  rw [h]
  refine le_trans ?_ h3
  unfold ip at *; simp only [Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im] at *; push_cast; linarith

theorem cell_norm {n : ℕ} {P : Finset Cell} (hP : IsPolyomino n P) {c c' : Cell} (hc : c ∈ P) (hc' : c' ∈ P) : ‖pt c - pt c'‖ ≤ ell P := by
  have := cell_dist hP disc_body hc hc'; rwa [disc_hW, dW_disc] at this

theorem mid_cell (d : Dart) : ‖(⟨((mid d).1 : ℝ) / 2, ((mid d).2 : ℝ) / 2⟩ : ℂ) - pt (rc d) - ⟨1 / 2, 1 / 2⟩‖ ≤ 1 / 2 := by
  obtain ⟨⟨x, y⟩, k⟩ := d
  rw [Complex.norm_def]
  refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
  fin_cases k <;> simp [mid, dest, dir, rc, quad, pt, Complex.normSq_apply] <;> ring_nf <;> norm_num

theorem far_cells {n : ℕ} {P : Finset Cell} (hP : IsPolyomino n P) : ∃ c ∈ P, ∃ c' ∈ P, ell P - 1 ≤ ‖pt c - pt c'‖ := by
  obtain ⟨v, ⟨d, e, hd, he, rfl⟩, h⟩ := ell_attain hP
  refine ⟨rc d, hd.1.1, rc e, he.1.1, ?_⟩
  have h1 := mid_cell d; have h2 := mid_cell e
  rw [h]
  set a : ℂ := ⟨((mid d).1 : ℝ) / 2, ((mid d).2 : ℝ) / 2⟩
  set b : ℂ := ⟨((mid e).1 : ℝ) / 2, ((mid e).2 : ℝ) / 2⟩
  have e1 : (⟨(((mid d).1 - (mid e).1 : ℤ) : ℝ) / 2, (((mid d).2 - (mid e).2 : ℤ) : ℝ) / 2⟩ : ℂ) = (pt (rc d) - pt (rc e)) + ((a - pt (rc d) - ⟨1 / 2, 1 / 2⟩) - (b - pt (rc e) - ⟨1 / 2, 1 / 2⟩)) := by
    have : (⟨(((mid d).1 - (mid e).1 : ℤ) : ℝ) / 2, (((mid d).2 - (mid e).2 : ℤ) : ℝ) / 2⟩ : ℂ) = a - b := by apply Complex.ext <;> simp [a, b] <;> ring
    rw [this]; ring
  rw [e1]
  have h3 := norm_add_le (pt (rc d) - pt (rc e)) ((a - pt (rc d) - ⟨1 / 2, 1 / 2⟩) - (b - pt (rc e) - ⟨1 / 2, 1 / 2⟩))
  have h4 := norm_sub_le (a - pt (rc d) - ⟨1 / 2, 1 / 2⟩) (b - pt (rc e) - ⟨1 / 2, 1 / 2⟩)
  linarith

theorem ell_card {n : ℕ} {P : Finset Cell} (hP : IsPolyomino n P) : ell P ≤ n := by
  rw [ell_dN]
  obtain ⟨t, ht, h⟩ := dN_attain_op hP norm_inv
  rw [h]
  have h1 := (op_shape hP ht).size
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have := tv_nn t
  rw [abs_of_nonneg this.1, abs_of_nonneg this.2]; unfold tv; simp only
  have : ((t.a + t.c : ℕ) : ℝ) ≤ (2 * n : ℕ) := by exact_mod_cast h1
  push_cast at this; linarith

theorem ell_sqrt {n : ℕ} {P : Finset Cell} (hP : IsPolyomino n P) : Real.sqrt n - 1 ≤ ell P := by
  -- the bounding box
  have h1 : P ⊆ (P.image Prod.fst) ×ˢ (P.image Prod.snd) := fun p hp => mem_product.2 ⟨mem_image_of_mem _ hp, mem_image_of_mem _ hp⟩
  have h2 := card_le_card h1
  rw [card_product, hP.1] at h2
  change n ≤ width P * height P at h2
  have ex1 : (width P : ℝ) - 1 ≤ ell P := by
    obtain ⟨a, ha, h3⟩ := P.exists_min_image Prod.fst hP.2.1; obtain ⟨b, hb, h4⟩ := P.exists_max_image Prod.fst hP.2.1
    have h5 : width P ≤ (b.1 - a.1 + 1).toNat := by
      have : P.image Prod.fst ⊆ Icc a.1 b.1 := fun x hx => by obtain ⟨p, hp, rfl⟩ := mem_image.1 hx; exact mem_Icc.2 ⟨h3 p hp, h4 p hp⟩
      have := card_le_card this; rw [Int.card_Icc] at this; unfold width; convert this using 1; congr 1; ring
    have h6 := h3 b hb
    have h7 : (width P : ℤ) ≤ b.1 - a.1 + 1 := by omega
    have h8 : (width P : ℝ) ≤ b.1 - a.1 + 1 := by exact_mod_cast h7
    refine le_trans ?_ (cell_norm hP hb ha)
    refine le_trans ?_ ((le_abs_self _).trans (Complex.abs_re_le_norm _))
    simp [pt]; linarith
  have ex2 : (height P : ℝ) - 1 ≤ ell P := by
    obtain ⟨a, ha, h3⟩ := P.exists_min_image Prod.snd hP.2.1; obtain ⟨b, hb, h4⟩ := P.exists_max_image Prod.snd hP.2.1
    have h5 : height P ≤ (b.2 - a.2 + 1).toNat := by
      have : P.image Prod.snd ⊆ Icc a.2 b.2 := fun x hx => by obtain ⟨p, hp, rfl⟩ := mem_image.1 hx; exact mem_Icc.2 ⟨h3 p hp, h4 p hp⟩
      have := card_le_card this; rw [Int.card_Icc] at this; unfold height; convert this using 1; congr 1; ring
    have h6 := h3 b hb
    have h7 : (height P : ℤ) ≤ b.2 - a.2 + 1 := by omega
    have h8 : (height P : ℝ) ≤ b.2 - a.2 + 1 := by exact_mod_cast h7
    refine le_trans ?_ (cell_norm hP hb ha)
    refine le_trans ?_ ((le_abs_self _).trans (Complex.abs_im_le_norm _))
    simp [pt]; linarith
  have h3 : Real.sqrt n ≤ ell P + 1 := by
    have hl := ell_pos hP
    refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
    have : (n : ℝ) ≤ width P * height P := by exact_mod_cast h2
    calc (n : ℝ) ≤ width P * height P := this
      _ ≤ (ell P + 1) * (ell P + 1) := by gcongr <;> linarith
      _ = _ := by ring
  linarith

/-- a cell at a given distance -/
theorem reach {P : Finset Cell} (hP : Connected Adj4 P) {o c : Cell} (ho : o ∈ P) (hc : c ∈ P) {ρ : ℝ} (h0 : 0 ≤ ρ) (h : ρ ≤ ‖pt c - pt o‖) : ∃ c' ∈ P, ρ ≤ ‖pt c' - pt o‖ ∧ ‖pt c' - pt o‖ ≤ ρ + 1 := by
  by_contra hcon
  push Not at hcon
  have := con_ind (φ := fun x => ‖pt x - pt o‖ < ρ ∨ (ρ = 0 ∧ x = o)) hP ho (by
    rcases h0.eq_or_lt with h1 | h1
    · exact Or.inr ⟨h1.symm, rfl⟩
    · left; simpa using h1) (fun p hp q hq hpq hx => by
      have hstep : ‖pt q - pt p‖ ≤ 1 := by
        have h2 := adj_iff.1 hpq
        have e : pt q - pt p = ⟨((q.1 - p.1 : ℤ) : ℝ), ((q.2 - p.2 : ℤ) : ℝ)⟩ := by apply Complex.ext <;> simp [pt]
        rw [e, Complex.norm_def, Complex.normSq_mk]
        refine Real.sqrt_le_one.2 (le_of_eq ?_)
        have h3 : (q.1 - p.1) * (q.1 - p.1) + (q.2 - p.2) * (q.2 - p.2) = 1 := by
          rcases h2 with ⟨h2, h3 | h3⟩ | ⟨h2, h3 | h3⟩ <;> rw [h2, h3] <;> ring
        exact_mod_cast h3
      have htri : ‖pt q - pt o‖ ≤ ‖pt p - pt o‖ + 1 := by
        have := norm_add_le (pt q - pt p) (pt p - pt o); rw [sub_add_sub_cancel] at this; linarith
      have hle : ‖pt p - pt o‖ ≤ ρ := by rcases hx with hx | ⟨hx, rfl⟩; exacts [hx.le, by simp [hx]]
      by_contra h4
      rw [not_or] at h4
      have := hcon q hq (not_lt.1 h4.1); linarith) c hc
  rcases this with h1 | ⟨h1, h2⟩
  · linarith
  · subst h2; have := hcon c hc h; simp [h1] at this; linarith

/-! ### the cut-off times the hitting indicator -/

noncomputable def bh (s η : ℝ) (T : ℕ) (P : Finset Cell) (o : Cell) (x : ℂ) : ℝ := chi T x * hit s η P o x

variable {s η : ℝ} {T : ℕ} {P : Finset Cell} {o : Cell}

theorem chi_nn (T : ℝ) (x : ℂ) : 0 ≤ chi T x := le_max_left _ _
theorem chi_le (T : ℝ) (x : ℂ) : chi T x ≤ 1 := max_le zero_le_one (min_le_left _ _)
theorem chi_one {T : ℝ} (hT : 0 < T) {x : ℂ} (h : ‖x‖ ≤ T) : chi T x = 1 := by
  have : 1 ≤ 2 - ‖x‖ / T := by have : ‖x‖ / T ≤ 1 := (div_le_one hT).2 h
                               linarith
  unfold chi; rw [min_eq_left this]; exact max_eq_right zero_le_one
theorem chi_zero {T : ℝ} (hT : 0 < T) {x : ℂ} (h : 2 * T ≤ ‖x‖) : chi T x = 0 := by
  have : 2 ≤ ‖x‖ / T := (le_div_iff₀ hT).2 h
  unfold chi; exact max_eq_left ((min_le_right _ _).trans (by linarith))
theorem hit_nn (x : ℂ) : 0 ≤ hit s η P o x := by unfold hit; split_ifs <;> norm_num
theorem hit_le (x : ℂ) : hit s η P o x ≤ 1 := by unfold hit; split_ifs <;> norm_num
theorem bh_nn (x : ℂ) : 0 ≤ bh s η T P o x := mul_nonneg (chi_nn _ _) (hit_nn _)
theorem bh_le (x : ℂ) : bh s η T P o x ≤ 1 := mul_le_one₀ (chi_le _ _) (hit_nn _) (hit_le _)
theorem bh_meas : Measurable (bh s η T P o) := by
  classical
  unfold bh
  refine Measurable.mul (by unfold chi; fun_prop) ?_
  unfold hit
  refine Measurable.ite ?_ measurable_const measurable_const
  have : {x : ℂ | ∃ c ∈ P, ‖pt c - (pt o + s * x)‖ ≤ η * s} = ⋃ c ∈ P, {x : ℂ | ‖pt c - (pt o + s * x)‖ ≤ η * s} := by ext x; simp
  rw [this]
  exact Finset.measurableSet_biUnion _ fun c _ => (isClosed_le (by fun_prop) continuous_const).measurableSet
theorem bh_supp (hT : 1 ≤ T) {x : ℂ} (h : x ∉ Metric.closedBall (0 : ℂ) (2 * T)) : bh s η T P o x = 0 := by
  rw [mem_closedBall_zero_iff, not_le] at h
  unfold bh; rw [chi_zero (by exact_mod_cast hT) h.le, zero_mul]
theorem bh_dom (hT : 1 ≤ T) (x : ℂ) : bh s η T P o x ≤ (Metric.closedBall (0 : ℂ) (2 * T)).indicator 1 x := by
  by_cases h : x ∈ Metric.closedBall (0 : ℂ) (2 * T)
  · rw [Set.indicator_of_mem h]; exact bh_le x
  · rw [Set.indicator_of_notMem h, bh_supp hT h]
theorem ball_ind (r : ℝ) : Integrable ((Metric.closedBall (0 : ℂ) r).indicator (1 : ℂ → ℝ)) :=
  (integrable_indicator_iff measurableSet_closedBall).2 (integrableOn_const measure_closedBall_lt_top.ne)
theorem bh_int (hT : 1 ≤ T) : Integrable (bh s η T P o) ∧ ∫ x, bh s η T P o x ≤ 4 * Real.pi * T ^ 2 := by
  have hi : Integrable (bh s η T P o) := (ball_ind (2 * T)).mono' bh_meas.aestronglyMeasurable (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (bh_nn x)]; exact bh_dom hT x)
  refine ⟨hi, (integral_mono hi (ball_ind _) (bh_dom hT)).trans (le_of_eq ?_)⟩
  rw [integral_indicator_one measurableSet_closedBall]
  have := area_ball 0 (show (0 : ℝ) ≤ 2 * T by positivity)
  unfold area at this; rw [Measure.real, this]; ring

/-- the finite measure behind `V` -/
noncomputable def nuV (s η : ℝ) (T : ℕ) (P : Finset Cell) (o : Cell) : Measure (ℂ × ℂ) := volume.withDensity fun z => ENNReal.ofReal (bh s η T P o z.1 * bh s η T P o z.2)

theorem bb_int (hT : 1 ≤ T) : Integrable fun z : ℂ × ℂ => bh s η T P o z.1 * bh s η T P o z.2 := (bh_int hT).1.mul_prod (bh_int hT).1

theorem bhF_int (hT : 1 ≤ T) {h : ℂ → ℝ} (hh : Continuous h) (p : ℕ) : Integrable fun z : ℂ × ℂ => bh s η T P o z.1 * bh s η T P o z.2 * h (z.1 - z.2) ^ p := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) (4 * T)).exists_bound_of_continuousOn hh.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp))
  refine ((bb_int (s := s) (η := η) (P := P) (o := o) hT).mul_const (M ^ p)).mono' ?_ (Eventually.of_forall fun z => ?_)
  · have := bh_meas (s := s) (η := η) (T := T) (P := P) (o := o)
    exact ((this.comp measurable_fst).mul (this.comp measurable_snd)).aestronglyMeasurable.mul (by apply Continuous.aestronglyMeasurable; fun_prop)
  · have b1 := bh_nn (s := s) (η := η) (T := T) (P := P) (o := o) z.1; have b2 := bh_nn (s := s) (η := η) (T := T) (P := P) (o := o) z.2
    rw [norm_mul, Real.norm_of_nonneg (mul_nonneg b1 b2), norm_pow]
    by_cases h1 : z.1 ∈ Metric.closedBall (0 : ℂ) (2 * T)
    · by_cases h2 : z.2 ∈ Metric.closedBall (0 : ℂ) (2 * T)
      · rw [mem_closedBall_zero_iff] at h1 h2
        have h3 : ‖h (z.1 - z.2)‖ ≤ M := hM _ (by rw [mem_closedBall_zero_iff]; exact (norm_sub_le _ _).trans (by linarith))
        gcongr
      · rw [bh_supp hT h2]; simp
    · rw [bh_supp hT h1]; simp

theorem VV_eq2 (hT : 1 ≤ T) {W : Set ℂ} (hc : Continuous (hW W)) (p : ℕ) : VV s η T p W P o = ∫ z : ℂ × ℂ, bh s η T P o z.1 * bh s η T P o z.2 * hW W (z.1 - z.2) ^ p := by
  rw [Measure.volume_eq_prod, integral_prod _ (bhF_int hT hc p)]
  unfold VV bh
  refine integral_congr_ae (Eventually.of_forall fun x => integral_congr_ae (Eventually.of_forall fun y => ?_))
  simp only; ring

end Fences.LS

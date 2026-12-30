import Fences.LsG1

/-! [Theorem 14.6], (iii) => (v): bodies close to the disc -/

namespace Fences.LS
open Filter Topology MeasureTheory ComplexConjugate Finset GS GE
open Complex (I)

/-- the body with the support function at most `1 + t p` -/
def Wt (J : ℕ) (c : ℕ → ℝ) (t : ℝ) : Set ℂ := {u | ∀ θ : ℝ, ip u (Complex.exp (θ * I)) ≤ 1 + t * trig J c θ}

theorem trig_even (J : ℕ) (c : ℕ → ℝ) (θ : ℝ) : trig J c (-θ) = trig J c θ := by
  unfold trig; exact sum_congr rfl fun j _ => by rw [mul_neg, Real.cos_neg]
theorem trig_per (J : ℕ) (c : ℕ → ℝ) (θ : ℝ) : trig J c (θ + Real.pi / 2) = trig J c θ := by
  unfold trig; refine sum_congr rfl fun j _ => ?_
  rw [show 4 * (j : ℝ) * (θ + Real.pi / 2) = 4 * j * θ + j * (2 * Real.pi) by ring, Real.cos_add_nat_mul_two_pi]
theorem trig_cont (J : ℕ) (c : ℕ → ℝ) : Continuous (trig J c) := by unfold trig; fun_prop
theorem trig_bound (J : ℕ) (c : ℕ → ℝ) (θ : ℝ) : |trig J c θ| ≤ ∑ j ∈ Icc 1 J, |c j| := by
  unfold trig; refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
theorem trig_lip (J : ℕ) (c : ℕ → ℝ) (θ φ : ℝ) : |trig J c θ - trig J c φ| ≤ (∑ j ∈ Icc 1 J, |c j| * (4 * j)) * |θ - φ| := by
  unfold trig; rw [← sum_sub_distrib, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [← mul_sub, abs_mul, mul_assoc (|c j|)]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg (c j))
  have h1 : |Real.cos (4 * j * θ) - Real.cos (4 * j * φ)| ≤ |4 * j * θ - 4 * j * φ| := by
    have := Real.abs_cos_sub_cos_le (4 * j * θ) (4 * j * φ); exact this
  refine h1.trans (le_of_eq ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 4 * j by positivity)]

theorem ip_exp (u : ℂ) (θ : ℝ) : ip u (Complex.exp (θ * I)) = u.re * Real.cos θ + u.im * Real.sin θ := by
  unfold ip; rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

theorem Wt_body (J : ℕ) (c : ℕ → ℝ) {t : ℝ} (ht : 0 ≤ t) (hts : t * ∑ j ∈ Icc 1 J, |c j| ≤ 1 / 2) : IsBody (Wt J c t) := by
  have hb : ∀ θ, |t * trig J c θ| ≤ 1 / 2 := fun θ => by
    rw [abs_mul, abs_of_nonneg ht]; exact (mul_le_mul_of_nonneg_left (trig_bound J c θ) ht).trans hts
  refine ⟨?_, ?_, ⟨0, ?_⟩, ?_, ?_⟩
  · intro u hu w hw r s hr hs hrs θ
    have : ip (r • u + s • w) (Complex.exp (θ * I)) = r * ip u (Complex.exp (θ * I)) + s * ip w (Complex.exp (θ * I)) := by simp [ip]; ring
    rw [this]
    have h1 := mul_le_mul_of_nonneg_left (hu θ) hr; have h2 := mul_le_mul_of_nonneg_left (hw θ) hs
    have : 1 + t * trig J c θ = r * (1 + t * trig J c θ) + s * (1 + t * trig J c θ) := by rw [← add_mul, hrs, one_mul]
    linarith
  · refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · have : Wt J c t = ⋂ θ : ℝ, {u | ip u (Complex.exp (θ * I)) ≤ 1 + t * trig J c θ} := by ext u; simp [Wt]
      rw [this]; exact isClosed_iInter fun θ => isClosed_le (ip_cont _) continuous_const
    · refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨3 / 2, fun u hu => ?_⟩
      rw [mem_closedBall_zero_iff]
      have h1 := hu u.arg
      have h2 : ip u (Complex.exp (u.arg * I)) = ‖u‖ := by
        rw [ip_exp]
        have a1 := Complex.norm_mul_cos_arg u; have a2 := Complex.norm_mul_sin_arg u
        rw [← a1, ← a2]
        have := Real.sin_sq_add_cos_sq u.arg
        linear_combination ‖u‖ * this
      rw [h2] at h1; have := (abs_le.1 (hb u.arg)).2; linarith
  · refine mem_interior_iff_mem_nhds.2 (mem_of_superset (Metric.ball_mem_nhds 0 (show (0 : ℝ) < 1 / 2 by norm_num)) fun u hu θ => ?_)
    rw [mem_ball_zero_iff] at hu
    have h1 := ip_leb u (Complex.exp (θ * I))
    rw [Complex.norm_exp_ofReal_mul_I, mul_one] at h1
    have := (abs_le.1 (hb θ)).1; linarith
  · intro u hu θ
    have h1 := hu (θ - Real.pi / 2)
    have h2 := trig_per J c (θ - Real.pi / 2)
    rw [sub_add_cancel] at h2
    rw [← h2] at h1
    refine le_trans (le_of_eq ?_) h1
    rw [ip_exp, ip_exp, Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two]; simp; ring
  · intro u hu θ
    have h1 := hu (-θ)
    rw [trig_even] at h1
    refine le_trans (le_of_eq ?_) h1
    rw [ip_exp, ip_exp, Real.cos_neg, Real.sin_neg]; simp

theorem trig_int_full (J : ℕ) (c : ℕ → ℝ) : ∫ θ in (-Real.pi)..Real.pi, trig J c θ = 0 := by
  unfold trig
  rw [intervalIntegral.integral_finset_sum fun j _ => by apply Continuous.intervalIntegrable; fun_prop]
  refine sum_eq_zero fun j hj => ?_
  have hj0 : (4 * (j : ℝ)) ≠ 0 := by have := (mem_Icc.1 hj).1; positivity
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left (fun x => Real.cos x) hj0, integral_cos]
  have e : Real.sin (4 * j * Real.pi) = 0 := by have := Real.sin_nat_mul_pi (4 * j); push_cast at this; exact this
  rw [mul_neg, Real.sin_neg, e]; simp

/-- the area of a set that contains a star-shaped region -/
theorem area_star {W : Set ℂ} (hb : IsBody W) {q : ℝ → ℝ} (hq : Continuous q) (h0 : ∀ φ, 0 ≤ q φ) (h : ∀ φ r : ℝ, 0 ≤ r → r ≤ q φ → (r : ℂ) * Complex.exp (φ * I) ∈ W) :
    ∫ φ in (-Real.pi)..Real.pi, q φ ^ 2 / 2 ≤ area W := by
  have hpi := Real.pi_pos
  refine (ENNReal.ofReal_le_iff_le_toReal (body_vol hb)).1 ?_
  have hWm := hb.compact.measurableSet
  have h1 : volume W = ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 * W.indicator 1 (Complex.polarCoord.symm p) := by
    have := Complex.lintegral_comp_polarCoord_symm (W.indicator (1 : ℂ → ENNReal))
    simp only [smul_eq_mul] at this
    rw [this, lintegral_indicator_one hWm]
  rw [h1]
  -- the inner integrals
  let S : Set (ℝ × ℝ) := {p | p.2 ∈ Set.Ioo (-Real.pi) Real.pi ∧ 0 < p.1 ∧ p.1 ≤ q p.2}
  have hS : MeasurableSet S := by
    refine (measurable_snd measurableSet_Ioo).inter ((measurable_fst measurableSet_Ioi).inter (measurableSet_le measurable_fst (hq.measurable.comp measurable_snd)))
  have hST : S ⊆ polarCoord.target := fun p hp => ⟨hp.2.1, hp.1⟩
  have h2 : ∫⁻ p in S, ENNReal.ofReal p.1 ≤ ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 * W.indicator 1 (Complex.polarCoord.symm p) := by
    refine le_trans (setLIntegral_mono_ae' hS (Eventually.of_forall fun p hp => ?_)) (lintegral_mono_set hST)
    have : Complex.polarCoord.symm p ∈ W := by
      have := h p.2 p.1 hp.2.1.le hp.2.2
      convert this using 1
      rw [Complex.polarCoord_symm_apply, Complex.exp_mul_I]; simp
    rw [Set.indicator_of_mem this]; simp
  refine le_trans (le_of_eq ?_) h2
  rw [← lintegral_indicator hS, Measure.volume_eq_prod, lintegral_prod_symm' _ ((measurable_fst.ennreal_ofReal).indicator hS)]
  have h3 : ∀ φ : ℝ, ∫⁻ r, S.indicator (fun p : ℝ × ℝ => ENNReal.ofReal p.1) (r, φ) = (Set.Ioo (-Real.pi) Real.pi).indicator (fun φ => ENNReal.ofReal (q φ ^ 2 / 2)) φ := fun φ => by
    by_cases hφ : φ ∈ Set.Ioo (-Real.pi) Real.pi
    · rw [Set.indicator_of_mem hφ]
      have e : (fun r => S.indicator (fun p : ℝ × ℝ => ENNReal.ofReal p.1) (r, φ)) = (Set.Ioc 0 (q φ)).indicator fun r => ENNReal.ofReal r := by
        funext r
        by_cases hr : r ∈ Set.Ioc 0 (q φ)
        · rw [Set.indicator_of_mem hr, Set.indicator_of_mem (show (r, φ) ∈ S from ⟨hφ, hr.1, hr.2⟩)]
        · rw [Set.indicator_of_notMem hr, Set.indicator_of_notMem (show (r, φ) ∉ S from fun h => hr ⟨h.2.1, h.2.2⟩)]
      have hi : IntegrableOn (fun r : ℝ => r) (Set.Ioc 0 (q φ)) := (Continuous.integrableOn_Icc continuous_id).mono_set Set.Ioc_subset_Icc_self
      rw [e, lintegral_indicator measurableSet_Ioc, ← ofReal_integral_eq_lintegral_ofReal hi
        ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun x hx => hx.1.le)), ← intervalIntegral.integral_of_le (h0 φ)]
      congr 1
      have := integral_id (a := 0) (b := q φ); rw [this]; ring
    · rw [Set.indicator_of_notMem hφ]
      have e : (fun r => S.indicator (fun p : ℝ × ℝ => ENNReal.ofReal p.1) (r, φ)) = fun _ => 0 := by
        funext r; exact Set.indicator_of_notMem (fun h => hφ h.1) _
      rw [e]; simp
  simp only [h3]
  rw [lintegral_indicator measurableSet_Ioo, ← ofReal_integral_eq_lintegral_ofReal, intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
  · exact ((Continuous.integrableOn_Icc (by fun_prop)).mono_set Set.Ioo_subset_Icc_self)
  · exact Eventually.of_forall fun φ => by positivity

theorem Wt_area (J : ℕ) (c : ℕ → ℝ) : ∃ K > 0, ∀ t, 0 ≤ t → t * ∑ j ∈ Icc 1 J, |c j| ≤ 1 / 4 → K * t ^ 2 ≤ 1 / 4 → Real.pi * (1 - 2 * K * t ^ 2) ≤ area (Wt J c t) := by
  have hpi := Real.pi_pos
  set L := ∑ j ∈ Icc 1 J, |c j| * (4 * j) with hL
  have hL0 : 0 ≤ L := sum_nonneg fun j _ => by positivity
  refine ⟨Real.pi ^ 2 * L ^ 2 / 4 + 1, by positivity, fun t ht hts hK => ?_⟩
  set K := Real.pi ^ 2 * L ^ 2 / 4 + 1 with hKd
  have hb := Wt_body J c ht (hts.trans (by norm_num))
  have hbd : ∀ θ, |t * trig J c θ| ≤ 1 / 4 := fun θ => by
    rw [abs_mul, abs_of_nonneg ht]; exact (mul_le_mul_of_nonneg_left (trig_bound J c θ) ht).trans hts
  set q : ℝ → ℝ := fun φ => 1 + t * trig J c φ - K * t ^ 2 with hq
  have hqc : Continuous q := by have := trig_cont J c; fun_prop
  have hq0 : ∀ φ, 1 / 2 ≤ q φ := fun φ => by have := (abs_le.1 (hbd φ)).1; simp only [hq]; linarith
  have h1 := area_star hb hqc (fun φ => by linarith [hq0 φ]) fun φ r hr hrq θ => ?_
  · refine le_trans ?_ h1
    have h2 : ∫ φ in (-Real.pi)..Real.pi, ((1 / 2 - K * t ^ 2) + t * trig J c φ) ≤ ∫ φ in (-Real.pi)..Real.pi, q φ ^ 2 / 2 := by
      refine intervalIntegral.integral_mono_on (by linarith) (by apply Continuous.intervalIntegrable; have := trig_cont J c; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop) fun φ _ => ?_
      simp only [hq]; nlinarith [sq_nonneg (t * trig J c φ - K * t ^ 2)]
    refine le_trans (le_of_eq ?_) h2
    rw [intervalIntegral.integral_add (by simp) (by apply Continuous.intervalIntegrable; have := trig_cont J c; fun_prop), intervalIntegral.integral_const, intervalIntegral.integral_const_mul, trig_int_full, smul_eq_mul]; ring
  · -- the star is contained in the body
    obtain ⟨d, k, hd1, hd2⟩ : ∃ (d : ℝ) (k : ℤ), |d| ≤ Real.pi ∧ θ = φ + d + k * (2 * Real.pi) := by
      refine ⟨toIocMod Real.two_pi_pos (-Real.pi) (θ - φ), toIocDiv Real.two_pi_pos (-Real.pi) (θ - φ), ?_, ?_⟩
      · have := toIocMod_mem_Ioc Real.two_pi_pos (-Real.pi) (θ - φ)
        rw [abs_le]; constructor <;> linarith [this.1, this.2]
      · have := toIocMod_add_toIocDiv_zsmul Real.two_pi_pos (-Real.pi) (θ - φ)
        rw [zsmul_eq_mul] at this; linarith
    have e1 : ip ((r : ℂ) * Complex.exp (φ * I)) (Complex.exp (θ * I)) = r * Real.cos d := by
      rw [ip_smul, ip_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, ← Real.cos_sub]
      congr 1
      rw [← Real.cos_neg, hd2, show -(φ - (φ + d + k * (2 * Real.pi))) = d + k * (2 * Real.pi) by ring, Real.cos_add_int_mul_two_pi]
    have e2 : trig J c θ = trig J c (φ + d) := by
      have hper : Function.Periodic (trig J c) (2 * Real.pi) := fun x => by
        have := trig_per J c
        rw [show x + 2 * Real.pi = x + Real.pi / 2 + Real.pi / 2 + Real.pi / 2 + Real.pi / 2 by ring, this, this, this, this]
      rw [hd2]; exact hper.int_mul k _
    rw [e1, e2]
    have h3 : Real.cos d ≤ 1 - 2 / Real.pi ^ 2 * d ^ 2 := Real.cos_le_one_sub_mul_cos_sq hd1
    have h4 := (abs_le.1 (trig_lip J c (φ + d) φ)).1
    rw [add_sub_cancel_left] at h4
    have h5 : t * trig J c φ - t * L * |d| ≤ t * trig J c (φ + d) := by nlinarith
    have h6 := (abs_le.1 (hbd (φ + d))).1
    rcases le_total (Real.cos d) 0 with hc | hc
    · have := mul_nonpos_of_nonneg_of_nonpos hr hc; linarith
    · have h7 : r * Real.cos d ≤ q φ * (1 - 2 / Real.pi ^ 2 * d ^ 2) := by
        have hq1 := hq0 φ
        exact mul_le_mul hrq h3 hc (by linarith)
      have h8 : q φ * (1 - 2 / Real.pi ^ 2 * d ^ 2) ≤ q φ - 1 / Real.pi ^ 2 * d ^ 2 := by
        have : 0 ≤ (q φ - 1 / 2) * (2 / Real.pi ^ 2 * d ^ 2) := mul_nonneg (by linarith [hq0 φ]) (by positivity)
        have e : 1 / Real.pi ^ 2 * d ^ 2 = 1 / 2 * (2 / Real.pi ^ 2 * d ^ 2) := by ring
        rw [e]; linarith
      have h9 : t * L * |d| ≤ 1 / Real.pi ^ 2 * d ^ 2 + Real.pi ^ 2 * L ^ 2 / 4 * t ^ 2 := by
        have : 0 ≤ (1 / Real.pi * |d| - Real.pi * L / 2 * t) ^ 2 := sq_nonneg _
        have e : (1 / Real.pi * |d| - Real.pi * L / 2 * t) ^ 2 = 1 / Real.pi ^ 2 * d ^ 2 - t * L * |d| + Real.pi ^ 2 * L ^ 2 / 4 * t ^ 2 := by
          rw [← sq_abs d]; field_simp; ring
        rw [e] at this; linarith
      have h10 : 0 ≤ t ^ 2 := sq_nonneg t
      simp only [hq] at h8 h7
      nlinarith

theorem iso_first (h : Isotropic) : FirstOrder := by
  intro J c δ hδ hδ1 ε hε
  have hpi := Real.pi_pos
  obtain ⟨K, hK, hKa⟩ := Wt_area J c
  set s := ∑ j ∈ Icc 1 J, |c j| with hs
  have hs0 : 0 ≤ s := sum_nonneg fun j _ => abs_nonneg _
  -- choice of `t`
  set t := min (min (1 / (4 * (s + 1))) (1 / (4 * (K + 1)))) (min (δ / (4 * (s + 1))) (ε / (2 * K + 1))) with ht
  have ht0 : 0 < t := by positivity
  have t1 : t * (s + 1) ≤ 1 / 4 := by
    have : t ≤ 1 / (4 * (s + 1)) := (min_le_left _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have t2 : t * (K + 1) ≤ 1 / 4 := by
    have : t ≤ 1 / (4 * (K + 1)) := (min_le_left _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have t3 : 4 * t * (s + 1) ≤ δ := by
    have : t ≤ δ / (4 * (s + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have t4 : (2 * K + 1) * t ≤ ε := by
    have : t ≤ ε / (2 * K + 1) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have hts : t * s ≤ 1 / 4 := by nlinarith
  have ht14 : t ≤ 1 / 4 := by nlinarith
  have hKt : K * t ^ 2 ≤ 1 / 4 := by nlinarith
  have hb := Wt_body J c ht0.le (hts.trans (by norm_num))
  have har := hKa t ht0.le hts hKt
  have hsq : 1 - 2 * K * t ^ 2 ≤ Real.sqrt (area (Wt J c t) / Real.pi) := by
    refine Real.le_sqrt_of_sq_le ?_
    have h1 : 1 - 2 * K * t ^ 2 ≤ area (Wt J c t) / Real.pi := by rw [le_div_iff₀ hpi]; linarith
    refine le_trans ?_ h1
    have : 0 ≤ K * t ^ 2 := by positivity
    nlinarith
  filter_upwards [h _ hb (t ^ 2) (by positivity), eventually_ge_atTop 1] with n hn hn1
  have hmu := mu_ge hn1
  rw [le_div_iff₀ (by linarith)]
  -- the upper bound for the norm
  have hup : Ef n (dW (Wt J c t)) ≤ mu n + t * Ef n (fun P => ell P * sSup ((fun v : ℂ => trig J c v.arg) '' Mdel δ P)) := by
    have e : mu n + t * Ef n (fun P => ell P * sSup ((fun v : ℂ => trig J c v.arg) '' Mdel δ P)) = Ef n fun P => ell P + t * (ell P * sSup ((fun v : ℂ => trig J c v.arg) '' Mdel δ P)) := by
      rw [Ef_add, Ef_mul]; rfl
    rw [e]
    refine Ef_mono fun P hP => ?_
    have hP' := fs_poly hP
    obtain ⟨v, hv, h1⟩ := dN_attain hP' (hW_inv hb)
    rw [dW_eq, h1, polar_hW hb]
    have h2 : hW (Wt J c t) (Complex.exp (v.arg * I)) ≤ 1 + t * trig J c v.arg := hW_le hb fun u hu => hu v.arg
    have hl := ell_pos hP'
    have hvl := ell_ge hP' hv
    obtain ⟨⟨w, hw, h3⟩, h4⟩ := Mdel_attain hP' hδ.le fun v : ℂ => trig J c v.arg
    set M := sSup ((fun v : ℂ => trig J c v.arg) '' Mdel δ P)
    have hM : -s ≤ M := by rw [h3]; exact (abs_le.1 (trig_bound J c _)).1
    have hbv := abs_le.1 (trig_bound J c v.arg)
    have h5 : 0 ≤ 1 + t * trig J c v.arg := by nlinarith [hbv.1]
    refine (mul_le_mul_of_nonneg_left h2 (norm_nonneg v)).trans ?_
    by_cases hvM : v ∈ Mdel δ P
    · have h6 := h4 v hvM
      calc ‖v‖ * (1 + t * trig J c v.arg) ≤ ell P * (1 + t * trig J c v.arg) := by gcongr
        _ ≤ ell P * (1 + t * M) := by gcongr
        _ = _ := by ring
    · have h6 : ‖v‖ < (1 - δ) * ell P := by by_contra h'; exact hvM ⟨hv, not_lt.1 h'⟩
      calc ‖v‖ * (1 + t * trig J c v.arg) ≤ ((1 - δ) * ell P) * (1 + t * s) := by gcongr; exact hbv.2
        _ = ell P * ((1 - δ) * (1 + t * s)) := by ring
        _ ≤ ell P * (1 + t * M) := by
          gcongr
          have : t * (-s) ≤ t * M := by gcongr
          nlinarith [mul_nonneg ht0.le hs0]
        _ = _ := by ring
  have h7 := hn.trans hup
  have h8 : (1 - t ^ 2) * (mu n * (1 - 2 * K * t ^ 2)) ≤ (1 - t ^ 2) * (mu n * Real.sqrt (area (Wt J c t) / Real.pi)) := by
    have : 0 ≤ 1 - t ^ 2 := by nlinarith
    gcongr
  have h9 : (1 - (2 * K + 1) * t ^ 2) * mu n ≤ (1 - t ^ 2) * (mu n * (1 - 2 * K * t ^ 2)) := by
    have : 0 ≤ t ^ 2 * (2 * K * t ^ 2) * mu n := by positivity
    nlinarith
  have h10 : t * (-((2 * K + 1) * t) * mu n) ≤ t * Ef n (fun P => ell P * sSup ((fun v : ℂ => trig J c v.arg) '' Mdel δ P)) := by nlinarith
  have h11 := le_of_mul_le_mul_left h10 ht0
  refine le_trans ?_ h11
  gcongr

theorem local_statement : LocalStatement := ⟨iso_first, fun h => mean_iso (first_mean h)⟩

end Fences.LS
#print axioms Fences.LS.local_statement

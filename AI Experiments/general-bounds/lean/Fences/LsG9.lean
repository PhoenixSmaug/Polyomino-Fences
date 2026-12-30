import Fences.LsG8

/-! [Theorem 14.2], (i) => (ii), conclusion -/

namespace Fences.LS
open Filter Topology MeasureTheory ComplexConjugate Finset GS GE
open Complex (I)

theorem shrink_pt {c x : ℂ} {r ε : ℝ} (hr : 0 ≤ r) (hε : 0 ≤ ε) (h : ‖x - c‖ ≤ r + ε) : ∃ y ∈ Metric.closedBall c r, dist x y ≤ ε := by
  by_cases h1 : ‖x - c‖ ≤ r
  · exact ⟨x, by rwa [Metric.mem_closedBall, dist_eq_norm], by rw [dist_self]; exact hε⟩
  · push Not at h1
    have h0 : 0 < ‖x - c‖ := hr.trans_lt h1
    refine ⟨c + (r / ‖x - c‖ : ℝ) * (x - c), ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ h0.ne']
    · rw [dist_eq_norm]
      have e : x - (c + (r / ‖x - c‖ : ℝ) * (x - c)) = ((1 - r / ‖x - c‖ : ℝ) : ℂ) * (x - c) := by push_cast; ring
      have h2 : 0 ≤ 1 - r / ‖x - c‖ := by rw [sub_nonneg, div_le_one h0]; exact h1.le
      rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg h2, sub_mul, one_mul, div_mul_cancel₀ _ h0.ne']; linarith

theorem haus_ball {S : Set ℂ} {c : ℂ} {r₁ r₂ R ε : ℝ} (hr : 0 ≤ r₁) (hR : 0 ≤ R) (hε : 0 ≤ ε) (h1 : Metric.closedBall c r₁ ⊆ S) (h2 : S ⊆ Metric.closedBall c r₂) (h3 : R - ε ≤ r₁) (h4 : r₂ ≤ R + ε) :
    Metric.hausdorffDist S (Metric.closedBall c R) ≤ ε := by
  refine Metric.hausdorffDist_le_of_mem_dist hε (fun x hx => ?_) fun y hy => ?_
  · have := h2 hx; rw [Metric.mem_closedBall, dist_eq_norm] at this
    exact shrink_pt hR hε (this.trans h4)
  · rw [Metric.mem_closedBall, dist_eq_norm] at hy
    obtain ⟨z, hz, hd⟩ := shrink_pt hr hε (show ‖y - c‖ ≤ r₁ + ε by linarith)
    exact ⟨z, h1 hz, hd⟩

theorem area_ball (c : ℂ) {r : ℝ} (hr : 0 ≤ r) : area (Metric.closedBall c r) = Real.pi * r ^ 2 := by
  unfold area; rw [Complex.volume_closedBall]; simp [ENNReal.toReal_mul, ENNReal.toReal_ofReal hr]; ring

theorem split_idx {N : ℕ} (θ : Fin N → ℝ) (hs : ∀ i j, i < j → θ i ≤ θ j) (τ : ℝ) : ∃ j ≤ N, (∀ i : Fin N, (i : ℕ) < j → θ i ≤ τ) ∧ ∀ i : Fin N, j ≤ (i : ℕ) → τ ≤ θ i := by
  classical
  by_cases h : ∃ j, ∃ hj : j < N, τ < θ ⟨j, hj⟩
  · have h1 := Nat.find_spec h
    obtain ⟨h2, h3⟩ := h1
    refine ⟨Nat.find h, h2.le, fun i hi => ?_, fun i hi => ?_⟩
    · by_contra hc; exact Nat.find_min h hi ⟨i.2, not_le.1 hc⟩
    · rcases hi.eq_or_lt with h4 | h4
      · have : (⟨Nat.find h, h2⟩ : Fin N) = i := Fin.ext h4
        rw [← this]; exact h3.le
      · exact h3.le.trans (hs _ _ h4)
  · push Not at h
    exact ⟨N, le_rfl, fun i _ => h i i.2, fun i hi => absurd i.2 (by omega)⟩

/-- the reference polygon lies between two discs -/
theorem between (h : Asymp) {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1 / 1000) : ∀ᶠ d in 𝓕, 1 ≤ d.n ∧ ∃ C : ℂ, Metric.closedBall C (XX d * (1 / (2 * Real.pi) - 9 * w)) ⊆ d.K ∧ d.K ⊆ Metric.closedBall C (XX d * (1 / (2 * Real.pi) + 8 * w)) := by
  have hpi := Real.pi_pos
  filter_upwards [vert h hw (by linarith)] with d ⟨hn1, hv⟩
  refine ⟨hn1, ?_⟩
  have hX := XX_pos hn1
  obtain ⟨c, hK⟩ := d.h.hull
  set z₀ : ℂ := (1 / (2 * Real.pi) : ℝ) * -I with hz0
  have hZ : ∀ τ, Zc τ = z₀ + (1 / (2 * Real.pi) : ℝ) * (-I * Complex.exp (τ * I)) := fun τ => by unfold Zc; rw [hz0]; ring
  set C : ℂ := c + XX d * z₀ with hC
  have hX' : (XX d : ℂ) ≠ 0 := by exact_mod_cast hX.ne'
  -- the distance of a vertex
  have hvd : ∀ τ, -Real.pi ≤ τ → τ ≤ Real.pi → ∀ j : ℕ, (∀ i : Fin d.N, (i : ℕ) < j → (d.v i).arg ≤ τ) → (∀ i : Fin d.N, j ≤ (i : ℕ) → τ ≤ (d.v i).arg) →
      ‖(c + ps d.v j) - (C + XX d * ((1 / (2 * Real.pi) : ℝ) * (-I * Complex.exp (τ * I))))‖ ≤ XX d * (8 * w) := fun τ h1 h2 j h3 h4 => by
    have h5 := hv τ h1 h2 j h3 h4
    have e : (c + ps d.v j) - (C + XX d * ((1 / (2 * Real.pi) : ℝ) * (-I * Complex.exp (τ * I)))) = XX d * (ps d.v j / XX d - Zc τ) := by rw [hZ, hC]; field_simp; ring
    rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hX.le]; gcongr
  have hunit : ∀ τ : ℝ, ‖-I * Complex.exp (τ * I)‖ = 1 := fun τ => by rw [norm_mul, norm_neg, Complex.norm_I, Complex.norm_exp_ofReal_mul_I, one_mul]
  refine ⟨C, ?_, ?_⟩
  · intro p hp
    rw [Metric.mem_closedBall, dist_eq_norm] at hp
    by_contra hpK
    have hfin : {x | ∃ j ≤ d.N, x = c + ps d.v j}.Finite := by
      refine ((range (d.N + 1)).image fun j => c + ps d.v j).finite_toSet.subset ?_
      rintro x ⟨j, hj, rfl⟩; exact mem_coe.2 (mem_image.2 ⟨j, mem_range.2 (by omega), rfl⟩)
    have hcl : IsClosed d.K := by rw [hK]; exact (hfin.isCompact_convexHull (𝕜 := ℝ)).isClosed
    have hcv : Convex ℝ d.K := by rw [hK]; exact convex_convexHull _ _
    obtain ⟨φ, u, h1, h2⟩ := geometric_hahn_banach_point_closed hcv hcl hpK
    -- the functional as a scalar product
    set e : ℂ := ⟨φ 1, φ I⟩ with he
    have hφ : ∀ z, φ z = ip z e := fun z => by
      have : z = z.re • (1 : ℂ) + z.im • I := by simp
      conv_lhs => rw [this, map_add, map_smul, map_smul]
      simp [ip, he]
    obtain ⟨y₀, hy₀⟩ : d.K.Nonempty := by rw [hK]; exact ⟨_, subset_convexHull ℝ _ ⟨0, Nat.zero_le _, rfl⟩⟩
    have hne : e ≠ 0 := fun h0 => by have a := h2 y₀ hy₀; rw [hφ, h0] at a h1; simp [ip] at a h1; linarith
    have hn : 0 < ‖e‖ := norm_pos_iff.2 hne
    set τ := (I * -e).arg with hτ
    have hτe : -I * Complex.exp (τ * I) = ((‖e‖⁻¹ : ℝ) : ℂ) * -e := by
      have := Complex.norm_mul_exp_arg_mul_I (I * -e)
      rw [norm_mul, Complex.norm_I, one_mul, norm_neg] at this
      have hn' : (‖e‖ : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
      have h3 : Complex.exp (τ * I) = I * -e / ‖e‖ := by rw [eq_div_iff hn', mul_comm]; exact this
      rw [h3]; push_cast; field_simp; rw [Complex.I_sq]
    obtain ⟨j, hj, h3, h4⟩ := split_idx (fun i => (d.v i).arg) d.h.sorted τ
    have h5 := hvd τ (Complex.neg_pi_lt_arg _).le (Complex.arg_le_pi _) j h3 h4
    have h6 : c + ps d.v j ∈ d.K := by rw [hK]; exact subset_convexHull ℝ _ ⟨j, hj, rfl⟩
    have h7 := h1.trans (h2 _ h6)
    rw [hφ, hφ, hτe] at *
    -- compare in the direction `-e`
    set y := c + ps d.v j
    set q := C + XX d * ((1 / (2 * Real.pi) : ℝ) * (((‖e‖⁻¹ : ℝ) : ℂ) * -e)) with hq
    have a1 := ip_leb (y - q) e
    have a2 := ip_leb (C - p) e
    rw [← norm_neg (C - p), neg_sub] at a2
    have a3 : ip q e = ip C e - XX d * (1 / (2 * Real.pi)) * ‖e‖ := by
      have : ip e e = ‖e‖ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; rfl
      rw [hq, ip_add, ip_smul, ip_smul, ip_smul, show ip (-e) e = -ip e e by simp [ip]; ring, this]; field_simp; ring
    have s1 : ip (y - q) e = ip y e - ip q e := by simp [ip]; ring
    have s2 : ip (C - p) e = ip C e - ip p e := by simp [ip]; ring
    rw [s1] at a1; rw [s2] at a2
    have b1 : ‖y - q‖ * ‖e‖ ≤ XX d * (8 * w) * ‖e‖ := by gcongr
    have b2 : ‖p - C‖ * ‖e‖ ≤ XX d * (1 / (2 * Real.pi) - 9 * w) * ‖e‖ := by gcongr
    have b3 : 0 < XX d * w * ‖e‖ := by positivity
    nlinarith
  · rw [hK]
    refine convexHull_min ?_ (convex_closedBall _ _)
    rintro x ⟨j, hj, rfl⟩
    obtain ⟨τ, t1, t2, t3, t4⟩ : ∃ τ, -Real.pi ≤ τ ∧ τ ≤ Real.pi ∧ (∀ i : Fin d.N, (i : ℕ) < j → (d.v i).arg ≤ τ) ∧ ∀ i : Fin d.N, j ≤ (i : ℕ) → τ ≤ (d.v i).arg := by
      rcases hj.eq_or_lt with h1 | h1
      · exact ⟨Real.pi, by linarith, le_rfl, fun i _ => Complex.arg_le_pi _, fun i hi => absurd i.2 (by omega)⟩
      · refine ⟨(d.v ⟨j, h1⟩).arg, (Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _, fun i hi => d.h.sorted _ _ hi, fun i hi => ?_⟩
        rcases hi.eq_or_lt with h2 | h2
        · rw [show (⟨j, h1⟩ : Fin d.N) = i from Fin.ext h2]
        · exact d.h.sorted _ _ h2
    have h5 := hvd τ t1 t2 j t3 t4
    rw [Metric.mem_closedBall, dist_eq_norm]
    have h6 := norm_add_le ((c + ps d.v j) - (C + XX d * ((1 / (2 * Real.pi) : ℝ) * (-I * Complex.exp (τ * I))))) (XX d * ((1 / (2 * Real.pi) : ℝ) * (-I * Complex.exp (τ * I))))
    rw [show (c + ps d.v j) - (C + XX d * ((1 / (2 * Real.pi) : ℝ) * (-I * Complex.exp (τ * I)))) + XX d * ((1 / (2 * Real.pi) : ℝ) * (-I * Complex.exp (τ * I))) = c + ps d.v j - C by ring, norm_mul (XX d : ℂ), norm_mul (((1 / (2 * Real.pi) : ℝ) : ℂ)), hunit, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hX.le, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / (2 * Real.pi))] at h6
    linarith

theorem asymp_circ (h : Asymp) : CircularLimit := by
  intro ε hε
  have hpi := Real.pi_pos; have hpi3 := Real.pi_gt_three
  set w := min (1 / 1000) (ε / 200) with hw
  have hw0 : 0 < w := by positivity
  have hw1 : w ≤ 1 / 1000 := min_le_left _ _
  have hwε : 200 * w ≤ ε := by have : w ≤ ε / 200 := min_le_right _ _
                               linarith
  have h1 := between h hw0 hw1
  rw [𝓕, Filter.eventually_comap] at h1
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 h1
  refine ⟨n₀, fun n hn K hK => ?_⟩
  obtain ⟨N, v, f, hd⟩ := refd hK
  obtain ⟨hn1, C, hin, hout⟩ := hn₀ n hn ⟨n, K, N, v, f, hd⟩ rfl
  set X := XX ⟨n, K, N, v, f, hd⟩ with hXd
  have hX : 0 < X := XX_pos hn1
  change Metric.closedBall C (X * (1 / (2 * Real.pi) - 9 * w)) ⊆ K at hin
  change K ⊆ Metric.closedBall C (X * (1 / (2 * Real.pi) + 8 * w)) at hout
  set ρ := 1 / (2 * Real.pi) with hρ
  have hρ1 : 3 / 20 ≤ ρ := by rw [hρ, div_le_div_iff₀ (by norm_num) (by positivity)]; have := Real.pi_lt_d2; linarith
  have r1 : 0 < X * (ρ - 9 * w) := mul_pos hX (by linarith)
  have r2 : 0 < X * (ρ + 8 * w) := by positivity
  -- the area
  have fin2 : volume (Metric.closedBall C (X * (ρ + 8 * w))) ≠ ⊤ := measure_closedBall_lt_top.ne
  have a1 : Real.pi * (X * (ρ - 9 * w)) ^ 2 ≤ area K := by
    rw [← area_ball C r1.le]; exact ENNReal.toReal_mono (measure_ne_top_of_subset hout fin2) (measure_mono hin)
  have a2 : area K ≤ Real.pi * (X * (ρ + 8 * w)) ^ 2 := by
    rw [← area_ball C r2.le]; exact ENNReal.toReal_mono fin2 (measure_mono hout)
  set s := Real.sqrt (area K) with hs
  set q := Real.sqrt Real.pi with hq
  have hq1 : 1 ≤ q := Real.one_le_sqrt.2 (by linarith)
  have hq2 : q ^ 2 = Real.pi := Real.sq_sqrt hpi.le
  have s1 : q * (X * (ρ - 9 * w)) ≤ s := by
    refine Real.le_sqrt_of_sq_le ?_; rw [mul_pow, hq2]; exact a1
  have s2 : s ≤ q * (X * (ρ + 8 * w)) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩; rw [mul_pow, hq2]; exact a2
  have s0 : 0 < s := lt_of_lt_of_le (by positivity) s1
  refine ⟨((s⁻¹ : ℝ) : ℂ) * C, ?_⟩
  have himg : (fun u : ℂ => ((s⁻¹ : ℂ)) * u) '' K = (fun u : ℂ => ((s⁻¹ : ℝ) : ℂ) * u) '' K := by congr 1; funext u; push_cast; rfl
  rw [himg]
  have hsn : ‖((s⁻¹ : ℝ) : ℂ)‖ = s⁻¹ := by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hq1' : 1 / q ≤ 1 := by rw [div_le_one (by linarith)]; exact hq1
  refine haus_ball (r₁ := s⁻¹ * (X * (ρ - 9 * w))) (r₂ := s⁻¹ * (X * (ρ + 8 * w))) (by positivity) (by positivity) hε.le ?_ ?_ ?_ ?_
  · intro y hy
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    have hs' : ((s : ℝ) : ℂ) ≠ 0 := by exact_mod_cast s0.ne'
    refine ⟨s * y, hin ?_, by push_cast; field_simp⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    have e : (s : ℂ) * y - C = s * (y - ((s⁻¹ : ℝ) : ℂ) * C) := by push_cast; field_simp
    rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg s0.le]
    calc s * _ ≤ s * (s⁻¹ * (X * (ρ - 9 * w))) := by gcongr
      _ = _ := by field_simp
  · rintro _ ⟨y, hy, rfl⟩
    have := hout hy
    rw [Metric.mem_closedBall, dist_eq_norm] at this ⊢
    simp only
    rw [← mul_sub, norm_mul, hsn]; gcongr
  · -- `r₁ ≥ 1/√π - ε`
    have h3 : 1 / q * ((ρ - 9 * w) / (ρ + 8 * w)) ≤ s⁻¹ * (X * (ρ - 9 * w)) := by
      rw [inv_mul_eq_div, one_div_mul_eq_div, div_div, div_le_div_iff₀ (by positivity) s0]
      calc (ρ - 9 * w) * s ≤ (ρ - 9 * w) * (q * (X * (ρ + 8 * w))) := by gcongr; linarith
        _ = _ := by ring
    have h4 : 1 - 200 * w ≤ (ρ - 9 * w) / (ρ + 8 * w) := by rw [le_div_iff₀ (by positivity)]; nlinarith
    have h5 : 1 / q * (1 - 200 * w) ≤ 1 / q * ((ρ - 9 * w) / (ρ + 8 * w)) := by gcongr
    have h6 : 1 / q * (200 * w) ≤ 1 * (200 * w) := by gcongr
    linarith
  · have h3 : s⁻¹ * (X * (ρ + 8 * w)) ≤ 1 / q * ((ρ + 8 * w) / (ρ - 9 * w)) := by
      have hp : 0 < ρ - 9 * w := by linarith
      rw [inv_mul_eq_div, one_div_mul_eq_div, div_div, div_le_div_iff₀ s0 (by positivity)]
      calc X * (ρ + 8 * w) * ((ρ - 9 * w) * q) = (ρ + 8 * w) * (q * (X * (ρ - 9 * w))) := by ring
        _ ≤ _ := by gcongr
    have h4 : (ρ + 8 * w) / (ρ - 9 * w) ≤ 1 + 200 * w := by rw [div_le_iff₀ (by linarith)]; nlinarith
    have h5 : 1 / q * ((ρ + 8 * w) / (ρ - 9 * w)) ≤ 1 / q * (1 + 200 * w) := by gcongr
    have h6 : 1 / q * (200 * w) ≤ 1 * (200 * w) := by gcongr
    linarith

end Fences.LS
#print axioms Fences.LS.asymp_circ

import Fences.LsN2

/-! [Proposition 24.1] -/

namespace Fences.LS
open Filter Topology MeasureTheory Finset ComplexConjugate
open Complex (I)
open scoped ENNReal

theorem difs_compact (e : ℂ) : IsCompact (kS e ×ˢ kS e) := (kS_compact e).prod (kS_compact e)

theorem kM_near {e : ℂ} (he : ‖e‖ = 1) {u ε : ℝ} (hu : 1 / 4 ≤ u) (h0 : 0 < ε) (h1 : ε ≤ 1) {σ : ℝ} (hσ : σ = 4 ∨ σ = -4) :
    ε / 32 ≤ (kM e u {x | ‖x - e * σ‖ ≤ ε}).toReal ∧ kM e u {x | ‖x - e * σ‖ ≤ ε} ≠ ⊤ := by
  have hm : MeasurableSet {x : ℂ | ‖x - e * σ‖ ≤ ε} := measurableSet_le (by fun_prop) measurable_const
  have h2 : ENNReal.ofReal (ε / 8) ≤ kT e {x | ‖x - e * σ‖ ≤ ε} := by
    rw [kT_apply e hm, kT0_apply, Real.volume_Icc]
    obtain ⟨l, hl1, hl2, hl3⟩ : ∃ l : ℝ, -4 ≤ l ∧ l + ε ≤ 4 ∧ ∀ r, l ≤ r → r ≤ l + ε → |r - σ| ≤ ε := by
      rcases hσ with rfl | rfl
      · exact ⟨4 - ε, by linarith, by linarith, fun r h h' => by rw [abs_le]; constructor <;> linarith⟩
      · exact ⟨-4, by linarith, by linarith, fun r h h' => by rw [abs_le]; constructor <;> linarith⟩
    have h3 : Set.Icc l (l + ε) ⊆ Set.Icc (-4) 4 ∩ (fun r : ℝ => e * r) ⁻¹' {x | ‖x - e * σ‖ ≤ ε} := fun r hr => by
      refine ⟨⟨by linarith [hr.1], by linarith [hr.2]⟩, ?_⟩
      show ‖e * (r : ℂ) - e * σ‖ ≤ ε
      rw [← mul_sub, norm_mul, he, one_mul, ← Complex.ofReal_sub, Complex.norm_real]; exact hl3 r hr.1 hr.2
    calc ENNReal.ofReal (ε / 8) = (ENNReal.ofReal (4 - -4))⁻¹ * ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
      _ = (ENNReal.ofReal (4 - -4))⁻¹ * volume (Set.Icc l (l + ε)) := by rw [Real.volume_Icc]; congr 2; ring
      _ ≤ _ := by gcongr
  have h3 := (kM_ge e u {x | ‖x - e * σ‖ ≤ ε}).2
  have h4 : ENNReal.ofReal (ε / 32) ≤ kM e u {x | ‖x - e * σ‖ ≤ ε} := by
    refine le_trans ?_ h3
    calc ENNReal.ofReal (ε / 32) = ENNReal.ofReal (1 / 4) * ENNReal.ofReal (ε / 8) := by rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
      _ ≤ _ := mul_le_mul' (ENNReal.ofReal_le_ofReal hu) h2
  have h5 : kM e u {x | ‖x - e * σ‖ ≤ ε} ≠ ⊤ := by
    unfold kM; rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
    exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _), ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)⟩
  exact ⟨(ENNReal.ofReal_le_iff_le_toReal h5).1 h4, h5⟩

/-- the power means of the distance -/
theorem kM_power {e : ℂ} (he : ‖e‖ = 1) {u ε : ℝ} (hu : 1 / 4 ≤ u) (hu1 : u ≤ 1 / 2) (h0 : 0 < ε) (h1 : ε ≤ 1) (p : ℕ) :
    (8 - 2 * ε) ^ p * (ε / 32) ^ 2 ≤ ∫ x, ∫ y, ‖x - y‖ ^ p ∂(kM e u) ∂(kM e u) ∧ ∫ x, ∫ y, ‖x - y‖ ^ p ∂(kM e u) ∂(kM e u) ≤ 8 ^ p := by
  haveI := kM_prob e (show 0 ≤ u by linarith) (show u ≤ 1 by linarith)
  set M := kM e u with hM
  have hsupp : M.support = kS e := kM_support (by linarith) (by linarith)
  have hS : M (kS e)ᶜ = 0 := by rw [← hsupp]; exact Measure.measure_compl_support
  have hMr : M.restrict (kS e) = M := Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; exact hS)
  have hMM : (M.prod M).restrict (kS e ×ˢ kS e) = M.prod M := by rw [← Measure.prod_restrict, hMr]
  have hc : Continuous fun z : ℂ × ℂ => ‖z.1 - z.2‖ ^ p := by fun_prop
  have hint : Integrable (fun z : ℂ × ℂ => ‖z.1 - z.2‖ ^ p) (M.prod M) := by
    rw [← hMM]; exact hc.continuousOn.integrableOn_compact (difs_compact e)
  have hJ : ∫ x, ∫ y, ‖x - y‖ ^ p ∂M ∂M = ∫ z, ‖z.1 - z.2‖ ^ p ∂(M.prod M) := (integral_prod _ hint).symm
  rw [hJ]
  constructor
  · set A : Set ℂ := {x | ‖x - e * (4 : ℝ)‖ ≤ ε}
    set B : Set ℂ := {x | ‖x - e * (-4 : ℝ)‖ ≤ ε}
    obtain ⟨a1, a2⟩ := kM_near he hu h0 h1 (Or.inl rfl)
    obtain ⟨b1, b2⟩ := kM_near he hu h0 h1 (Or.inr rfl)
    have hAm : MeasurableSet A := measurableSet_le (by fun_prop) measurable_const
    have hBm : MeasurableSet B := measurableSet_le (by fun_prop) measurable_const
    have h2 : ∀ z ∈ A ×ˢ B, (8 - 2 * ε) ^ p ≤ ‖z.1 - z.2‖ ^ p := fun z hz => by
      have c1 : ‖z.1 - e * (4 : ℝ)‖ ≤ ε := hz.1
      have c2 : ‖z.2 - e * (-4 : ℝ)‖ ≤ ε := hz.2
      refine pow_le_pow_left₀ (by linarith) ?_ p
      have c3 : e * ((8 : ℝ) : ℂ) = (z.1 - z.2) - (z.1 - e * (4 : ℝ)) + (z.2 - e * (-4 : ℝ)) := by push_cast; ring
      have c4 : ‖e * ((8 : ℝ) : ℂ)‖ = 8 := by rw [norm_mul, he, Complex.norm_real]; norm_num
      have c5 := norm_add_le ((z.1 - z.2) - (z.1 - e * (4 : ℝ))) (z.2 - e * (-4 : ℝ))
      have c6 := norm_sub_le (z.1 - z.2) (z.1 - e * (4 : ℝ))
      rw [← c3, c4] at c5; linarith
    calc (8 - 2 * ε) ^ p * (ε / 32) ^ 2 ≤ (8 - 2 * ε) ^ p * ((M A).toReal * (M B).toReal) := by
          have : 0 ≤ (8 - 2 * ε) ^ p := pow_nonneg (by linarith) _
          rw [sq]; gcongr
      _ = ∫ _z in A ×ˢ B, (8 - 2 * ε) ^ p ∂(M.prod M) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real, Measure.prod_prod, ENNReal.toReal_mul]
      _ ≤ ∫ z in A ×ˢ B, ‖z.1 - z.2‖ ^ p ∂(M.prod M) := setIntegral_mono_on (integrable_const _).integrableOn hint.integrableOn (hAm.prod hBm) h2
      _ ≤ _ := setIntegral_le_integral hint (ae_of_all _ fun z => by positivity)
  · calc ∫ z, ‖z.1 - z.2‖ ^ p ∂(M.prod M) ≤ ∫ _z, (8 : ℝ) ^ p ∂(M.prod M) := by
          refine integral_mono_ae hint (integrable_const _) ?_
          rw [← hMM]
          refine (ae_restrict_iff' ((kS_compact e).isClosed.measurableSet.prod (kS_compact e).isClosed.measurableSet)).2 (ae_of_all _ fun z hz => ?_)
          refine pow_le_pow_left₀ (norm_nonneg _) ?_ p
          exact (kS_great he).2 ⟨_, ⟨z.1, hz.1, z.2, hz.2, rfl⟩, rfl⟩
      _ = 8 ^ p := by simp

theorem kM_lim {ε : ℝ} (hε : 0 < ε) : ∃ p₀ : ℕ, ∀ p ≥ p₀, ∀ e : ℂ, ‖e‖ = 1 → ∀ u, 1 / 4 ≤ u → u ≤ 1 / 2 → |(∫ x, ∫ y, ‖x - y‖ ^ p ∂(kM e u) ∂(kM e u)) ^ (1 / (p : ℝ)) - 8| ≤ ε := by
  set δ := min 1 (ε / 4) with hδ
  have h0 : 0 < δ := by positivity
  have h1 : δ ≤ 1 := min_le_left _ _
  have h2 : δ ≤ ε / 4 := min_le_right _ _
  set k := (δ / 32) ^ 2 with hk
  have hk0 : 0 < k := by positivity
  have hlim : Tendsto (fun p : ℕ => (8 - 2 * δ) * k ^ (1 / (p : ℝ))) atTop (𝓝 ((8 - 2 * δ) * 1)) := by
    refine Tendsto.const_mul _ ?_
    have := (tendsto_const_nhds (x := k)).rpow tendsto_one_div_atTop_nhds_zero_nat (Or.inl hk0.ne')
    rwa [Real.rpow_zero] at this
  obtain ⟨p₀, hp₀⟩ := eventually_atTop.1 (hlim.eventually_const_lt (show 8 - ε < (8 - 2 * δ) * 1 by linarith))
  refine ⟨max p₀ 1, fun p hp e he u hu hu1 => ?_⟩
  have hp1 : p ≠ 0 := by have := (le_max_right _ _).trans hp; omega
  have h3 := hp₀ p ((le_max_left _ _).trans hp)
  obtain ⟨a1, a2⟩ := kM_power he hu hu1 h0 h1 p
  set J := ∫ x, ∫ y, ‖x - y‖ ^ p ∂(kM e u) ∂(kM e u)
  have h8 : 0 ≤ 8 - 2 * δ := by linarith
  have a0 : 0 ≤ (8 - 2 * δ) ^ p * k := by positivity
  have b1 : (8 - 2 * δ) * k ^ (1 / (p : ℝ)) ≤ J ^ (1 / (p : ℝ)) := by
    have := Real.rpow_le_rpow a0 a1 (show (0 : ℝ) ≤ 1 / p by positivity)
    rwa [Real.mul_rpow (by positivity) hk0.le, one_div, Real.pow_rpow_inv_natCast h8 hp1, ← one_div] at this
  have b2 : J ^ (1 / (p : ℝ)) ≤ 8 := by
    have := Real.rpow_le_rpow (a0.trans a1) a2 (show (0 : ℝ) ≤ 1 / p by positivity)
    rwa [one_div, Real.pow_rpow_inv_natCast (by norm_num) hp1, ← one_div] at this
  rw [abs_le]; constructor <;> linarith

/-! ### the angles -/

theorem kR_arg {e : Circle} {r : ℝ} (hr : r ≠ 0) : Real.cos (4 * ((e : ℂ) * r).arg) = kR e := by
  set v : ℂ := (e : ℂ) * r with hv
  have hn : ‖v‖ = |r| := by rw [hv, norm_mul, Circle.norm_coe, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have h1 : v ^ 4 = (|r| : ℝ) ^ 4 * Complex.exp ((4 * v.arg : ℝ) * I) := by
    nth_rw 1 [← Complex.norm_mul_exp_arg_mul_I v]
    rw [mul_pow, hn, ← Complex.exp_nat_mul]; congr 2; push_cast; ring
  have h2 : ((|r| : ℝ) : ℂ) ^ 4 = (r : ℂ) ^ 4 := by
    have : |r| ^ 4 = r ^ 4 := by rw [show 4 = 2 * 2 by norm_num, pow_mul, sq_abs, ← pow_mul]
    exact_mod_cast this
  have h3 : (e : ℂ) ^ 4 = Complex.exp ((4 * v.arg : ℝ) * I) := by
    have h4 : (r : ℂ) ^ 4 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hr)
    refine mul_left_cancel₀ h4 ?_
    rw [← h2, ← h1, hv, h2]; ring
  unfold kR; rw [h3, Complex.exp_ofReal_mul_I_re]

/-- the body close to the disc -/
theorem Wt_h (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1 / 4) : IsBody (Wt 1 (fun _ => -1) t) ∧ (∀ e : Circle, 1 - t ≤ hW (Wt 1 (fun _ => -1) t) e ∧ hW (Wt 1 (fun _ => -1) t) e ≤ 1 - t * kR e) ∧
    ∀ v : ℂ, hW (Wt 1 (fun _ => -1) t) v ≤ ‖v‖ * (1 + t) := by
  have hsum : ∑ j ∈ Icc 1 1, |((fun _ => -1 : ℕ → ℝ) j)| = 1 := by simp
  have hb : IsBody (Wt 1 (fun _ => -1) t) := Wt_body 1 _ ht (by rw [hsum]; linarith)
  have htr : ∀ θ : ℝ, trig 1 (fun _ => -1) θ = -Real.cos (4 * θ) := fun θ => by simp [trig]
  have h1 : ∀ θ : ℝ, hW (Wt 1 (fun _ => -1) t) (Complex.exp (θ * I)) ≤ 1 - t * Real.cos (4 * θ) := fun θ => by
    refine hW_le hb fun u hu => (hu θ).trans (le_of_eq ?_); rw [htr]; ring
  refine ⟨hb, fun e => ⟨?_, ?_⟩, fun v => ?_⟩
  · have hu : ((1 - t : ℝ) : ℂ) * e ∈ Wt 1 (fun _ => -1) t := fun θ => by
      refine (ip_leb _ _).trans ?_
      rw [Complex.norm_exp_ofReal_mul_I, norm_mul, Circle.norm_coe, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith), htr]
      nlinarith [Real.cos_le_one (4 * θ)]
    refine le_trans (le_of_eq ?_) (le_hW hb hu _)
    rw [ip_smul]
    have : ip (e : ℂ) e = 1 := by have := Complex.normSq_apply (e : ℂ); rw [Circle.normSq_coe] at this; unfold ip; linarith
    rw [this]; ring
  · have h2 := h1 (e : ℂ).arg
    have h3 := kR_arg (e := e) (r := 1) one_ne_zero
    rw [Complex.ofReal_one, mul_one] at h3
    rw [h3] at h2
    have h4 := Complex.norm_mul_exp_arg_mul_I (e : ℂ); rw [Circle.norm_coe, Complex.ofReal_one, one_mul] at h4
    rwa [h4] at h2
  · rw [polar_hW hb v]; gcongr
    refine (h1 _).trans ?_; nlinarith [Real.neg_one_le_cos (4 * v.arg)]

theorem K_statement : KStatement := by
  intro K
  obtain ⟨c, hc, hp⟩ := kcf_ex K
  set s := ∑ i, |c i| with hs
  have hs0 : 0 ≤ s := sum_nonneg fun _ _ => abs_nonneg _
  set β := 1 / (1 + s) with hβd
  have hβ0 : 0 < β := by positivity
  have hβ : ∀ i, |β * c i| ≤ 1 := fun i => by
    rw [abs_mul, abs_of_pos hβ0, hβd, one_div, inv_mul_le_iff₀ (by positivity), mul_one]
    have := single_le_sum (f := fun i => |c i|) (fun _ _ => abs_nonneg _) (mem_univ i); linarith
  set b := β / (K + 1) with hbd
  have hb0 : 0 < b := by positivity
  have hb1' : b ≤ 1 := by
    have h1 : β ≤ 1 := by rw [hβd, div_le_one (by positivity)]; linarith
    have h2 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
    rw [hbd, div_le_one (by positivity)]; linarith
  have hk1 := kno_mem K
  have hsup : ∀ ω : Circle × Fin (K + 1), (kM ω.1 (kno K ω.2)).support = kS ω.1 := fun ω => kM_support (by linarith [(hk1 ω.2).1]) (by linarith [(hk1 ω.2).2])
  have hmM : Measurable fun ω : Circle × Fin (K + 1) => kM ω.1 (kno K ω.2) := kM_meas (by fun_prop) ((measurable_of_countable (kno K)).comp measurable_snd)
  have hn : ∀ e : Circle, ‖(e : ℂ)‖ = 1 := Circle.norm_coe
  -- symmetries
  have hsym : ∀ {φ : Circle → Circle} {f : ℂ → ℂ}, MeasurePreserving φ hC hC → (∀ e, kR (φ e) = kR e) → (∀ (e : Circle) (u : ℝ), (kM e u).map f = kM (φ e) u) →
      (kP β c).map (fun ω => (kM ω.1 (kno K ω.2)).map f) = (kP β c).map fun ω => kM ω.1 (kno K ω.2) := fun {φ f} h1 h2 h3 => by
    have hφ := h1.measurable
    nth_rw 2 [← kP_sym (β := β) (c := c) h1 h2]
    rw [Measure.map_map hmM (by fun_prop)]
    congr 1; funext ω; exact h3 _ _
  refine ⟨Circle × Fin (K + 1), inferInstance, kP β c, fun ω => kM ω.1 (kno K ω.2), kP_prob hβ hc, hmM, fun ω => ⟨inferInstance, ?_, ?_⟩, ?_, ?_, ?_, fun ω => ?_, fun ε hε => ?_, ?_, ?_⟩
  · rw [hsup]; exact kS_compact _
  · rw [hsup]; exact kS_conn _
  · have hI : ((Circle.exp (Real.pi / 2) : Circle) : ℂ) = I := by rw [Circle.coe_exp]; push_cast; exact Complex.exp_pi_div_two_mul_I
    refine hsym (hC_rot (Circle.exp (Real.pi / 2))) (fun e => ?_) fun e u => ?_
    · unfold kR; rw [Circle.coe_mul, hI, mul_pow, Complex.I_pow_four, one_mul]
    · have := kM_rot (Circle.exp (Real.pi / 2)) e u; rw [Circle.coe_mul, hI]; rwa [hI] at this
  · refine hsym hC_inv (fun e => ?_) fun e u => ?_
    · unfold kR; rw [Circle.coe_inv_eq_conj, ← map_pow, Complex.conj_re]
    · rw [Circle.coe_inv_eq_conj]; exact kM_conj e u
  · intro j hj d hd A hA
    exact kP_moment hβ hp hj ⟨d, by simpa [Submonoid.unitSphere] using hd⟩ hA
  · rw [hsup]; exact kS_great (hn _)
  · obtain ⟨p₀, h⟩ := kM_lim hε
    exact ⟨p₀, fun p hp ω => h p hp _ (hn _) _ (hk1 _).1 (hk1 _).2⟩
  · refine ⟨1 / 4, by norm_num, by norm_num, 4 * b, by positivity, ?_⟩
    have h1 : ∀ ω : Circle × Fin (K + 1), 8 * sSup ((fun v : ℂ => -Real.cos (4 * v.arg)) '' {v ∈ difs (kM ω.1 (kno K ω.2)).support | (1 - 1 / 4) * 8 ≤ ‖v‖}) = -8 * kR ω.1 := fun ω => by
      have h2 : (fun v : ℂ => -Real.cos (4 * v.arg)) '' {v ∈ difs (kM ω.1 (kno K ω.2)).support | (1 - 1 / 4) * 8 ≤ ‖v‖} = {-kR ω.1} := by
        rw [hsup]; ext x; simp only [Set.mem_image, Set.mem_singleton_iff]
        constructor
        · rintro ⟨v, ⟨h3, h4⟩, rfl⟩
          rcases difs_kS (hn _) h3 with h5 | ⟨r, hr, rfl⟩
          · linarith
          · have hr0 : r ≠ 0 := by rintro rfl; simp at h4; linarith
            rw [kR_arg hr0]
        · rintro rfl
          refine ⟨(ω.1 : ℂ) * (8 : ℝ), ⟨difs_mem _ (by norm_num), ?_⟩, by rw [kR_arg (by norm_num)]⟩
          rw [norm_mul, hn, Complex.norm_real]; norm_num
      rw [h2, csSup_singleton]; ring
    simp_rw [h1]
    rw [kP_marg hβ hc (g := fun e => -8 * kR e) (by have := kR_cont; fun_prop)]
    have h3 : ∀ e, (1 + β / (K + 1) * kR e) * (-8 * kR e) = -8 * kR e + -8 * b * kR e ^ 2 := fun e => by rw [hbd]; ring
    simp_rw [h3]
    rw [integral_add ((cint kR_cont).const_mul _) ((cint (f := fun e => kR e ^ 2) (kR_cont.pow 2)).const_mul _), integral_const_mul, integral_const_mul, kR_mean, kR_sq]
    linarith
  · obtain ⟨C, hC0, hAr⟩ := Wt_area 1 fun _ => -1
    have hsum : ∑ j ∈ Icc 1 1, |((fun _ => -1 : ℕ → ℝ) j)| = 1 := by simp
    obtain ⟨t, ht0, ht1, ht2, ht3⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ 1 / 5 ∧ C * t ^ 2 ≤ 1 / 4 ∧ 2 * C * t ^ 2 ≤ t * b / 4 := by
      refine ⟨min (1 / 5) (min (1 / (4 * C)) (b / (8 * C))), by positivity, min_le_left _ _, ?_, ?_⟩
      all_goals
        set t := min (1 / 5) (min (1 / (4 * C)) (b / (8 * C)))
        have h0 : 0 < t := by positivity
        have h1 : t ≤ 1 / 5 := min_le_left _ _
        have h2 : t ≤ 1 / (4 * C) := (min_le_right _ _).trans (min_le_left _ _)
        have h3 : t ≤ b / (8 * C) := (min_le_right _ _).trans (min_le_right _ _)
        rw [le_div_iff₀ (by positivity)] at h2 h3
      · nlinarith
      · nlinarith
    obtain ⟨hb, h1, h2⟩ := Wt_h t ht0.le (by linarith)
    have hA := hAr t ht0.le (by rw [hsum]; linarith) ht2
    set W := Wt 1 (fun _ => -1) t with hWd
    refine ⟨W, hb, 2 * (t * b), by positivity, ?_⟩
    have h3 : ∀ ω : Circle × Fin (K + 1), sSup (hW W '' difs (kM ω.1 (kno K ω.2)).support) = 8 * hW W ω.1 := fun ω => by
      rw [hsup]
      have h8 : ∀ r : ℝ, 0 ≤ r → hW W ((ω.1 : ℂ) * r) = r * hW W ω.1 := fun r hr => by rw [mul_comm]; exact hW_smul hb hr _
      refine IsGreatest.csSup_eq ⟨⟨_, difs_mem ω.1 (r := 8) (by norm_num), h8 8 (by norm_num)⟩, ?_⟩
      rintro _ ⟨v, hv, rfl⟩
      have h4 := (h1 ω.1).1
      rcases difs_kS (hn _) hv with h5 | ⟨r, hr, rfl⟩
      · calc hW W v ≤ ‖v‖ * (1 + t) := h2 v
          _ ≤ 5 * (1 + t) := by gcongr
          _ ≤ _ := by linarith
      · have h6 : hW W ((ω.1 : ℂ) * r) = |r| * hW W ω.1 := by
          rcases le_total 0 r with h | h
          · rw [h8 r h, abs_of_nonneg h]
          · rw [abs_of_nonpos h, ← h8 (-r) (by linarith), ← hW_neg hb]; congr 1; push_cast; ring
        rw [h6]; have : 0 ≤ hW W ω.1 := by linarith
        gcongr
    simp_rw [h3]
    have hcont : Continuous fun e : Circle => hW W e := (hW_cont hb).comp continuous_subtype_val
    rw [kP_marg hβ hc (g := fun e => 8 * hW W e) (hcont.const_mul 8), ← hbd]
    have hb1 : ∀ e, 0 ≤ 1 + b * kR e := fun e => by
      have := kd_sum (β := β) hc e; rw [← hbd] at this; rw [← this]; exact sum_nonneg fun i _ => kd_nn hβ i e
    have h4 : ∫ e, (1 + b * kR e) * (8 * hW W e) ∂hC ≤ ∫ e, (8 + 8 * (b - t) * kR e + -(8 * b * t) * kR e ^ 2) ∂hC := by
      have hk := kR_cont
      refine integral_mono (cint (by fun_prop)) (cint (by fun_prop)) fun e => ?_
      have := mul_le_mul_of_nonneg_left (h1 e).2 (hb1 e)
      simp only; nlinarith
    have h5 : ∫ e, (8 + 8 * (b - t) * kR e + -(8 * b * t) * kR e ^ 2) ∂hC = 8 - 4 * (t * b) := by
      have i1 : Integrable (fun e => 8 * (b - t) * kR e) hC := (cint kR_cont).const_mul _
      have i2 : Integrable (fun e => -(8 * b * t) * kR e ^ 2) hC := (cint (f := fun e => kR e ^ 2) (kR_cont.pow 2)).const_mul _
      have i3 : Integrable (fun e => 8 + 8 * (b - t) * kR e) hC := (integrable_const _).add i1
      rw [integral_add i3 i2, integral_add (integrable_const _) i1, integral_const_mul, integral_const_mul, kR_mean, kR_sq, integral_const]
      simp; ring
    have h6 : 1 - t * b / 4 ≤ Real.sqrt (area W / Real.pi) := by
      have h7 : 1 - 2 * C * t ^ 2 ≤ area W / Real.pi := by rw [le_div_iff₀ Real.pi_pos]; linarith
      have h8 : 0 ≤ 1 - 2 * C * t ^ 2 := by linarith
      refine Real.le_sqrt_of_sq_le (le_trans ?_ h7)
      have h9 : 0 ≤ t * b / 4 := by positivity
      have h10 : t * b / 4 ≤ 1 := by nlinarith
      nlinarith
    linarith

end Fences.LS
#print axioms Fences.LS.K_statement

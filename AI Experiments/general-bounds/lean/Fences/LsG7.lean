import Fences.LsG6

/-! [Theorem 14.2], (i) => (iv) -/

namespace Fences.LS
open Filter Topology MeasureTheory ComplexConjugate Finset GS GE
open Complex (I)

theorem sang_srt (z : ℂ) : sang (srt z) = sang z := by
  have h := srt_ge z
  unfold sang; rw [abs_of_nonneg h.1, abs_of_nonneg (h.1.trans h.2), min_eq_right h.2, max_eq_left h.2]; rfl
theorem sang_smul {r : ℝ} (hr : 0 < r) (z : ℂ) : sang (r * z) = sang z := by
  unfold sang; rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul, abs_mul, abs_mul, abs_of_pos hr, ← mul_min_of_nonneg _ _ hr.le, ← mul_max_of_nonneg _ _ hr.le, mul_div_mul_left _ _ hr.ne']
theorem sang_cont : Continuous fun θ : ℝ => sang (Complex.exp (θ * I)) := by
  unfold sang
  have h1 : Continuous fun θ : ℝ => Complex.exp (θ * I) := by fun_prop
  refine Real.continuous_arctan.comp (Continuous.div ?_ ?_ fun θ => ?_)
  · exact ((Complex.continuous_re.comp h1).abs).min ((Complex.continuous_im.comp h1).abs)
  · exact ((Complex.continuous_re.comp h1).abs).max ((Complex.continuous_im.comp h1).abs)
  · intro h
    have h2 := (srt_norm (Complex.exp (θ * I))).2
    rw [Complex.norm_exp_ofReal_mul_I] at h2
    unfold srt at h2; simp only at h2; rw [h] at h2; norm_num at h2
theorem sang_exp {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi / 4) : sang (Complex.exp (θ * I)) = θ := by
  have hpi := Real.pi_pos
  have hs : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsc : Real.sin θ ≤ Real.cos θ := by
    rw [← Real.sin_pi_div_two_sub]; exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  unfold sang; rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, abs_of_nonneg hs, abs_of_pos hc, min_eq_right hsc, max_eq_left hsc, ← Real.tan_eq_sin_div_cos]
  exact Real.arctan_tan (by linarith) (by linarith)

/-- the mean over the circle of a function of the sorted angle -/
theorem circ_mean {f : ℝ → ℝ} (hf : Continuous f) : 1 / (2 * Real.pi) * ∫ θ in (-Real.pi)..Real.pi, f (sang (Complex.exp (θ * I))) = (∫ t in (0 : ℝ)..Real.pi / 4, f t) / (Real.pi / 4) := by
  have hpi := Real.pi_pos
  set φ : ℝ → ℝ := fun θ => f (sang (Complex.exp (θ * I))) with hφ
  have hc : Continuous φ := hf.comp sang_cont
  have h1 : ∀ θ, φ (-θ) = φ θ := fun θ => by
    simp only [hφ]; rw [← sang_srt, ← sang_srt (Complex.exp (θ * I)), ← srt_conj (Complex.exp (θ * I)), ← Complex.exp_conj]; congr 4; simp
  have h2 : ∀ θ, φ (θ + Real.pi / 2) = φ θ := fun θ => by
    simp only [hφ]; rw [← sang_srt, ← sang_srt (Complex.exp (θ * I)), ← srt_I (Complex.exp (θ * I))]; congr 3
    push_cast; rw [add_mul, Complex.exp_add, Complex.exp_pi_div_two_mul_I]; ring
  have e : ∫ t in (0 : ℝ)..Real.pi / 4, f t = ∫ t in (0 : ℝ)..Real.pi / 4, φ t :=
    intervalIntegral.integral_congr fun t ht => by rw [Set.uIcc_of_le (by positivity)] at ht; simp only [hφ]; rw [sang_exp ht.1 ht.2]
  rw [e]
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨J, c, c₀, happ⟩ := approx hc h1 h2 (show 0 < ε / 2 by positivity)
  have ht := trig_cont J c
  have b : ∀ a b : ℝ, a < b → ∫ θ in a..b, trig J c θ = 0 → |(∫ θ in a..b, φ θ) / (b - a) - c₀| ≤ ε / 2 := fun a b hab h0 => by
    have h3 : (∫ θ in a..b, φ θ) - (b - a) * c₀ = ∫ θ in a..b, (φ θ - (c₀ + trig J c θ)) := by
      have hi : IntervalIntegrable (fun θ => c₀ + trig J c θ) volume a b := (continuous_const.add ht).intervalIntegrable _ _
      rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) hi, intervalIntegral.integral_add (by simp) (ht.intervalIntegrable _ _), h0, intervalIntegral.integral_const, smul_eq_mul, add_zero]
    have h4 := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (f := fun θ => φ θ - (c₀ + trig J c θ)) (C := ε / 2) fun θ _ => happ θ
    rw [← h3, Real.norm_eq_abs, abs_of_pos (sub_pos.2 hab)] at h4
    have hba : 0 < b - a := sub_pos.2 hab
    have e2 : (∫ θ in a..b, φ θ) / (b - a) - c₀ = ((∫ θ in a..b, φ θ) - (b - a) * c₀) / (b - a) := by field_simp
    rw [e2, abs_div, abs_of_pos hba, div_le_iff₀ hba]; exact h4
  have b1 := b (-Real.pi) Real.pi (by linarith) (trig_int_full J c)
  have b2 := b 0 (Real.pi / 4) (by positivity) (trig_int J c)
  rw [sub_zero] at b2
  have e3 : (∫ θ in (-Real.pi)..Real.pi, φ θ) / (Real.pi - -Real.pi) = 1 / (2 * Real.pi) * ∫ θ in (-Real.pi)..Real.pi, φ θ := by rw [show Real.pi - -Real.pi = 2 * Real.pi by ring]; ring
  rw [e3] at b1
  rw [Real.dist_eq]
  have := abs_sub_le (1 / (2 * Real.pi) * ∫ θ in (-Real.pi)..Real.pi, φ θ) c₀ ((∫ t in (0 : ℝ)..Real.pi / 4, φ t) / (Real.pi / 4))
  rw [abs_sub_comm c₀] at this; linarith

theorem Lam_real {d : RD} (g : ℝ → ℝ) : Lam d (fun θ => (g θ : ℂ)) = (((∑ i, ‖d.v i‖ * g (d.v i).arg) / XX d : ℝ) : ℂ) := by unfold Lam; push_cast; rfl

theorem asymp_angles (h : Asymp) : UniformAngles := by
  classical
  have hpi := Real.pi_pos
  -- a reference polygon for every `n`
  have hex : ∀ n : ℕ, ∃ d : RD, d.n = max n 50 := fun n => by
    obtain ⟨K, hK⟩ := ref_exists (le_max_right n 50)
    obtain ⟨N, v, f, hd⟩ := refd hK
    exact ⟨⟨_, K, N, v, f, hd⟩, rfl⟩
  choose d hd using hex
  have hdt : Tendsto d atTop 𝓕 := tendsto_comap_iff.2 (tendsto_atTop_mono (fun n => (le_max_left n 50).trans (hd n).ge) tendsto_id)
  -- the vectors
  have hw : ∀ (n : ℕ) (P : Finset Cell), ∃ w : ℂ, (P ∈ freeSys n → 0 < n → w ∈ refs P) ∧ (P ∈ freeSys n → 50 ≤ n → srt w = tv ((d n).f P)) := fun n P => by
    by_cases hP : P ∈ freeSys n
    · by_cases hn : 50 ≤ n
      · have e : (d n).n = n := by rw [hd, max_eq_left hn]
        obtain ⟨w, hw, hs⟩ := op_refs (fs_poly hP).2.1 ((d n).h.op P (by rw [e]; exact hP))
        exact ⟨w, fun _ _ => hw, fun _ _ => hs⟩
      · obtain ⟨w, hw, -⟩ := ell_attain (fs_poly hP)
        exact ⟨w, fun _ _ => hw, fun _ h => absurd h hn⟩
    · exact ⟨0, fun h => absurd h hP, fun h => absurd h hP⟩
  choose w hw1 hw2 using hw
  -- transport of the means
  have tr : ∀ f : ℝ → ℝ, Continuous f → Tendsto (fun n => Ef n (fun P => ‖w n P‖ * f (sang (w n P))) / mu n) atTop (𝓝 ((∫ t in (0 : ℝ)..Real.pi / 4, f t) / (Real.pi / 4))) := fun f hf => by
    have hc : Continuous fun θ : ℝ => ((f (sang (Complex.exp (θ * I))) : ℝ) : ℂ) := Complex.continuous_ofReal.comp (hf.comp sang_cont)
    have h1 := (equi h hc.continuousOn (by congr 3; push_cast; rw [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num)).comp hdt
    rw [intervalIntegral.integral_ofReal, show (1 / (2 * (Real.pi : ℂ)) * ((∫ θ in (-Real.pi)..Real.pi, f (sang (Complex.exp (θ * I))) : ℝ) : ℂ)) = ((1 / (2 * Real.pi) * ∫ θ in (-Real.pi)..Real.pi, f (sang (Complex.exp (θ * I))) : ℝ) : ℂ) by push_cast; rfl, circ_mean hf] at h1
    have h2 := (Complex.continuous_re.tendsto _).comp h1
    rw [Complex.ofReal_re] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 50] with n hn
    have e : (d n).n = n := by rw [hd, max_eq_left hn]
    simp only [Function.comp]; rw [Lam_real, Complex.ofReal_re]
    let G : ℂ → ℝ := fun z => ‖z‖ * f (sang z)
    have hG : Inv4 G := fun z => by simp only [G]; rw [sang_srt]; congr 1; exact norm_inv z
    have h3 := (d n).h.link G hG (by simp [G])
    have h4 : ∑ i, ‖(d n).v i‖ * f (sang (Complex.exp ((((d n).v i).arg : ℝ) * I))) = ∑ i, G ((d n).v i) := sum_congr rfl fun i _ => by
      simp only [G]; congr 2
      have hp : 0 < ‖(d n).v i‖ := norm_pos_iff.2 ((d n).h.ne i)
      conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I ((d n).v i), sang_smul hp]
    have h5 : ∑ P ∈ freeSys (d n).n, G (tv ((d n).f P)) = ∑ P ∈ freeSys n, ‖w n P‖ * f (sang (w n P)) := by
      rw [e]; refine sum_congr rfl fun P hP => ?_
      rw [← hw2 n P hP hn, ← hG]
    have hX : XX (d n) = mu n * Afree n := by unfold XX; rw [e]
    rw [h4, ← h3, h5, hX, ← Ef_sum (by omega)]
    have : (Afree n : ℝ) ≠ 0 := by exact_mod_cast (Afree_pos (n := n) (by omega)).ne'
    have := mu_ge (n := n) (by omega)
    field_simp
  have t1 : Tendsto (fun n => Ef n (fun P => ‖w n P‖) / mu n) atTop (𝓝 1) := by
    have := tr (fun _ => 1) continuous_const
    simp only [mul_one] at this
    rwa [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero, div_self (by positivity)] at this
  refine ⟨w, fun n P hP hn => hw1 n P hP hn, t1, fun f hf => ?_⟩
  have h3 := (tr f hf).div t1 one_ne_zero
  rw [div_one] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have := mu_ge hn
  simp only [Pi.div_apply]; rw [div_div_div_cancel_right₀ (by linarith)]

end Fences.LS
#print axioms Fences.LS.asymp_angles

import Fences.LsG5

/-! [Theorem 14.2], (i) => (iv): the edges of the reference polygons are uniformly distributed -/

namespace Fences.LS
open Filter Topology MeasureTheory ComplexConjugate Finset GS GE
open Complex (I)

/-- a reference polygon with its data -/
structure RD where
  n : ℕ
  K : Set ℂ
  N : ℕ
  v : Fin N → ℂ
  f : Finset Cell → Tup
  h : RefD n K N v f

/-- "for all reference polygons with `n → ∞`" -/
noncomputable def 𝓕 : Filter RD := comap RD.n atTop
theorem ev_n {p : ℕ → Prop} (h : ∀ᶠ n in atTop, p n) : ∀ᶠ d in 𝓕, p d.n := h.comap _

/-- `μ A` -/
noncomputable def XX (d : RD) : ℝ := mu d.n * Afree d.n
theorem XX_pos {d : RD} (h : 1 ≤ d.n) : 0 < XX d := by
  have := mu_ge h; have : (0 : ℝ) < Afree d.n := by exact_mod_cast Afree_pos h
  unfold XX; positivity

theorem len_le_XX {d : RD} (h : 1 ≤ d.n) : len1 d.v ≤ XX d := by
  have e := d.h.link (fun v => ‖v‖) norm_inv norm_zero
  unfold len1; rw [← e]
  have : XX d = ∑ P ∈ freeSys d.n, ell P := by unfold XX mu; rw [mul_comm, Ef_sum h]
  rw [this]
  exact sum_le_sum fun P hP => by rw [ell_dN]; exact le_dN_op (fs_poly hP) norm_inv (d.h.op P hP)

/-- the normalised area tends to that of the disc -/
theorem ar_lim (h : Asymp) : Tendsto (fun d : RD => 2 * Real.pi * (2 * (ff d.n : ℝ) - d.n ^ 2 * Afree d.n / 4) / XX d ^ 2) 𝓕 (𝓝 1) := by
  have hpi := Real.pi_pos
  have h1 : Tendsto (fun n : ℕ => 2 * Real.pi * (2 * (ff n : ℝ) - n ^ 2 * Afree n / 4) / (mu n * Afree n) ^ 2) atTop (𝓝 1) := by
    have a1 := h.const_mul (4 * Real.pi)
    rw [mul_one_div_cancel (by positivity)] at a1
    have a2 : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 / (mu n ^ 2 * Afree n)) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ tendsto_one_div_atTop_nhds_zero_nat
      filter_upwards [eventually_ge_atTop 50] with n hn
      have hA := A_big hn; have hmu := mu_ge (n := n) (by omega)
      have hn0 : (50 : ℝ) ≤ n := by exact_mod_cast hn
      have hA0 : (0 : ℝ) < Afree n := lt_of_lt_of_le (by positivity) hA
      rw [div_le_div_iff₀ (by positivity) (by linarith), one_mul]
      have : 1 ≤ mu n ^ 2 := one_le_pow₀ hmu
      have h3 : (n : ℝ) ^ 2 * n ≤ n ^ 4 := by rw [← pow_succ]; exact pow_le_pow_right₀ (by linarith) (by norm_num)
      nlinarith
    have a3 := a1.sub (a2.const_mul (Real.pi / 2))
    rw [mul_zero, sub_zero] at a3
    refine a3.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hmu := mu_ge hn
    have : (Afree n : ℝ) ≠ 0 := by exact_mod_cast (Afree_pos hn).ne'
    field_simp; ring
  exact h1.comp tendsto_comap

theorem sig_neg {N : ℕ} (v : Fin N → ℂ) (k : ℤ) : sig v (-k) = conj (sig v k) := by
  unfold sig; rw [map_sum]; refine sum_congr rfl fun i _ => ?_
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]; congr 2; simp

theorem sig_one {N : ℕ} (v : Fin N → ℂ) (h0 : ∑ i, v i = 0) : sig v 1 = 0 := by
  unfold sig; rw [← h0]; refine sum_congr rfl fun i _ => ?_
  have := Complex.norm_mul_exp_arg_mul_I (v i)
  conv_rhs => rw [← this]
  congr 2; push_cast; ring

/-- the lengths and the Fourier coefficients -/
theorem sig_lim (h : Asymp) (k : ℤ) : Tendsto (fun d : RD => sig d.v k / XX d) 𝓕 (𝓝 (if k = 0 then 1 else 0)) := by
  have hpi := Real.pi_pos
  have h1 := ar_lim h
  have hn1 : ∀ᶠ d in 𝓕, 1 ≤ d.n := ev_n (eventually_ge_atTop 1)
  have hd : ∀ d : RD, 1 ≤ d.n → ∀ k : ℤ, 2 ≤ k → 2 * Real.pi * (2 * (ff d.n : ℝ) - d.n ^ 2 * Afree d.n / 4) / XX d ^ 2 + (‖sig d.v k‖ / XX d) ^ 2 / ((k : ℝ) ^ 2 - 1) ≤ (len1 d.v / XX d) ^ 2 := fun d hd k hk => by
    have h2 := deficit d.v d.h.closed d.h.sorted hk
    have h3 := d.h.area
    have hX := XX_pos hd
    have hk1 : (0 : ℝ) < (k : ℝ) ^ 2 - 1 := by have : (2 : ℝ) ≤ k := by { exact_mod_cast hk }
                                               nlinarith
    have h4 : 2 * Real.pi * (2 * (ff d.n : ℝ) - d.n ^ 2 * Afree d.n / 4) ≤ 2 * Real.pi * ar2 d.v := by gcongr
    have e : 2 * Real.pi * (2 * (ff d.n : ℝ) - d.n ^ 2 * Afree d.n / 4) / XX d ^ 2 + (‖sig d.v k‖ / XX d) ^ 2 / ((k : ℝ) ^ 2 - 1) = (2 * Real.pi * (2 * (ff d.n : ℝ) - d.n ^ 2 * Afree d.n / 4) + ‖sig d.v k‖ ^ 2 / ((k : ℝ) ^ 2 - 1)) / XX d ^ 2 := by
      field_simp
    rw [e, div_pow]; gcongr; linarith
  have hl1 : ∀ d : RD, 1 ≤ d.n → 0 ≤ len1 d.v / XX d ∧ len1 d.v / XX d ≤ 1 := fun d hd => by
    have hX := XX_pos hd
    exact ⟨div_nonneg (sum_nonneg fun _ _ => norm_nonneg _) hX.le, (div_le_one hX).2 (len_le_XX hd)⟩
  have big : ∀ k : ℤ, 2 ≤ k → Tendsto (fun d : RD => sig d.v k / XX d) 𝓕 (𝓝 0) := fun k hk => by
    have hk1 : (0 : ℝ) < (k : ℝ) ^ 2 - 1 := by have : (2 : ℝ) ≤ k := by { exact_mod_cast hk }
                                               nlinarith
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h2 : Tendsto (fun d : RD => Real.sqrt (((k : ℝ) ^ 2 - 1) * (1 - 2 * Real.pi * (2 * (ff d.n : ℝ) - d.n ^ 2 * Afree d.n / 4) / XX d ^ 2))) 𝓕 (𝓝 0) := by
      have := ((h1.const_sub 1).const_mul ((k : ℝ) ^ 2 - 1)).sqrt
      rwa [sub_self, mul_zero, Real.sqrt_zero] at this
    refine squeeze_zero' (Eventually.of_forall fun d => norm_nonneg _) ?_ h2
    filter_upwards [hn1] with d hd1
    have hX := XX_pos hd1
    have h3 := hd d hd1 k hk; have h4 := hl1 d hd1
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hX.le]
    refine Real.le_sqrt_of_sq_le ?_
    have h5 : (‖sig d.v k‖ / XX d) ^ 2 / ((k : ℝ) ^ 2 - 1) ≤ 1 - 2 * Real.pi * (2 * (ff d.n : ℝ) - d.n ^ 2 * Afree d.n / 4) / XX d ^ 2 := by nlinarith
    rw [div_le_iff₀ hk1] at h5; linarith
  rcases lt_trichotomy k 0 with hk | hk | hk
  · rw [ite_eq_right hk.ne]
    by_cases h' : k = -1
    · subst h'
      refine tendsto_const_nhds.congr fun d => ?_
      rw [show (-1 : ℤ) = -(1 : ℤ) from rfl, sig_neg, sig_one d.v d.h.closed]; simp
    · have h2 := (Complex.continuous_conj.tendsto _).comp (big (-k) (by omega))
      rw [map_zero] at h2
      refine h2.congr fun d => ?_
      simp only [Function.comp]; rw [map_div₀, ← sig_neg, neg_neg, Complex.conj_ofReal]
  · subst hk; rw [ite_eq_left rfl]
    have h2 : Tendsto (fun d : RD => len1 d.v / XX d) 𝓕 (𝓝 1) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
      · filter_upwards [hn1] with d hd1
        have h3 := hd d hd1 2 le_rfl; have h4 := hl1 d hd1
        have : 0 ≤ (‖sig d.v 2‖ / XX d) ^ 2 / (((2 : ℤ) : ℝ) ^ 2 - 1) := by norm_num; positivity
        nlinarith
      · filter_upwards [hn1] with d hd1; exact (hl1 d hd1).2
    have h3 := (Complex.continuous_ofReal.tendsto _).comp h2
    rw [Complex.ofReal_one] at h3
    refine h3.congr fun d => ?_
    simp only [Function.comp]; unfold sig len1; simp
  · rw [ite_eq_right hk.ne']
    by_cases h' : k = 1
    · subst h'; exact tendsto_const_nhds.congr fun d => by rw [sig_one d.v d.h.closed]; simp
    · exact big k (by omega)

/-- the normalised sum over the edges -/
noncomputable def Lam (d : RD) (g : ℝ → ℂ) : ℂ := (∑ i, (‖d.v i‖ : ℂ) * g (d.v i).arg) / XX d

theorem Lam_le {d : RD} (hd : 1 ≤ d.n) {g : ℝ → ℂ} {b : ℝ} (hb : 0 ≤ b) (h : ∀ θ, -Real.pi < θ → θ ≤ Real.pi → ‖g θ‖ ≤ b) : ‖Lam d g‖ ≤ b := by
  have hX := XX_pos hd
  unfold Lam
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hX.le, div_le_iff₀ hX]
  calc _ ≤ ∑ i, ‖d.v i‖ * b := (norm_sum_le _ _).trans (sum_le_sum fun i _ => by
        rw [norm_mul, Complex.norm_real, norm_norm]; gcongr; exact h _ (Complex.neg_pi_lt_arg _) (Complex.arg_le_pi _))
    _ = len1 d.v * b := by unfold len1; rw [sum_mul]
    _ ≤ XX d * b := by gcongr; exact len_le_XX hd
    _ = _ := mul_comm _ _

/-- **equidistribution of the directions** -/
theorem equi (h : Asymp) {g : ℝ → ℂ} (hg : ContinuousOn g (Set.Icc (-Real.pi) Real.pi)) (hp : g (-Real.pi) = g Real.pi) :
    Tendsto (fun d : RD => Lam d g) 𝓕 (𝓝 (1 / (2 * Real.pi) * ∫ θ in (-Real.pi)..Real.pi, g θ)) := by
  have hpi := Real.pi_pos
  haveI : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hend : -Real.pi + 2 * Real.pi = Real.pi := by ring
  -- continuous functions on the circle
  let M : C(AddCircle (2 * Real.pi), ℂ) → ℂ := fun F => fourierCoeff F 0
  have hMint : ∀ F : C(AddCircle (2 * Real.pi), ℂ), M F = ∫ x, F x ∂AddCircle.haarAddCircle := fun F => by simp [M, fourierCoeff]
  have hMi : ∀ F : C(AddCircle (2 * Real.pi), ℂ), Integrable F (AddCircle.haarAddCircle (T := 2 * Real.pi)) := fun F => F.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hMle : ∀ F, ‖M F‖ ≤ ‖F‖ := fun F => by
    rw [hMint]
    refine (norm_integral_le_of_norm_le_const (Eventually.of_forall fun x => F.norm_coe_le_norm x)).trans (le_of_eq ?_)
    simp
  have hMadd : ∀ F G, M (F + G) = M F + M G := fun F G => by simp only [hMint]; exact integral_add (hMi F) (hMi G)
  have hMsmul : ∀ (c : ℂ) F, M (c • F) = c * M F := fun c F => by simp only [hMint]; exact integral_const_mul c _
  let S : Submodule ℂ C(AddCircle (2 * Real.pi), ℂ) :=
    { carrier := {F | Tendsto (fun d : RD => Lam d fun θ => F θ) 𝓕 (𝓝 (M F))}
      add_mem' := fun {F G} hF hG => by
        have := Tendsto.add hF hG
        rw [← hMadd] at this
        refine this.congr fun d => ?_
        unfold Lam; rw [← add_div, ← sum_add_distrib]; congr 1; exact sum_congr rfl fun i _ => by simp; ring
      zero_mem' := by
        have : M 0 = 0 := by simp [hMint]
        simp only [Set.mem_setOf_eq, this]
        exact tendsto_const_nhds.congr fun d => by simp [Lam]
      smul_mem' := fun c F hF => by
        have := Tendsto.const_mul c hF
        rw [← hMsmul] at this
        refine this.congr fun d => ?_
        unfold Lam; rw [mul_div_assoc', mul_sum]; congr 1; exact sum_congr rfl fun i _ => by simp; ring }
  have hS1 : Set.range (fourier (T := 2 * Real.pi)) ⊆ S := by
    rintro _ ⟨k, rfl⟩
    show Tendsto _ 𝓕 (𝓝 (M _))
    have e : M (fourier k) = if k = 0 then 1 else 0 := by
      simp only [M]
      have := fourierCoeff_fourier (T := 2 * Real.pi) k
      rw [show (fourierCoeff (fourier k : C(AddCircle (2 * Real.pi), ℂ)) 0) = (Pi.single k 1 : ℤ → ℂ) 0 from congrFun this 0, Pi.single_apply]
      simp only [eq_comm]
    rw [e]
    refine (sig_lim h k).congr fun d => ?_
    unfold Lam sig; congr 1; refine sum_congr rfl fun i _ => ?_
    beta_reduce; rw [fourier_coe_apply]; congr 2
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
    push_cast; field_simp
  have hS2 : IsClosed (S : Set C(AddCircle (2 * Real.pi), ℂ)) := by
    refine isClosed_of_closure_subset fun F hF => ?_
    show Tendsto _ 𝓕 (𝓝 (M F))
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨G, hG, hFG⟩ := Metric.mem_closure_iff.1 hF (ε / 3) (by positivity)
    rw [dist_eq_norm] at hFG
    have h1 : ∀ᶠ d in 𝓕, dist (Lam d fun θ => G θ) (M G) < ε / 3 := (Metric.tendsto_nhds.1 (show Tendsto _ 𝓕 (𝓝 (M G)) from hG)) _ (by positivity)
    filter_upwards [h1, ev_n (eventually_ge_atTop 1)] with d hd hd1
    have a1 : ‖(Lam d fun θ => F θ) - Lam d fun θ => G θ‖ ≤ ‖F - G‖ := by
      have e : (Lam d fun θ => F θ) - (Lam d fun θ => G θ) = Lam d fun θ => (F - G) θ := by
        unfold Lam; rw [← sub_div, ← sum_sub_distrib]; congr 1; exact sum_congr rfl fun i _ => by simp; ring
      rw [e]; exact Lam_le hd1 (norm_nonneg _) fun θ _ _ => (F - G).norm_coe_le_norm _
    have a2 : ‖M G - M F‖ ≤ ‖F - G‖ := by
      have e : M G - M F = M (G - F) := by have := hMadd (G - F) F; rw [sub_add_cancel] at this; rw [this]; ring
      rw [e, ← norm_neg (F - G), neg_sub]; exact hMle _
    rw [dist_eq_norm] at hd ⊢
    have := norm_add₃_le (a := (Lam d fun θ => F θ) - Lam d fun θ => G θ) (b := (Lam d fun θ => G θ) - M G) (c := M G - M F)
    rw [show (Lam d fun θ => F θ) - (Lam d fun θ => G θ) + ((Lam d fun θ => G θ) - M G) + (M G - M F) = (Lam d fun θ => F θ) - M F by ring] at this
    linarith
  have hStop : S = ⊤ := by
    have h1 := Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 hS1) hS2
    rw [span_fourier_closure_eq_top] at h1; exact top_le_iff.1 h1
  -- the given function
  let F : C(AddCircle (2 * Real.pi), ℂ) := ⟨AddCircle.liftIco (2 * Real.pi) (-Real.pi) g, AddCircle.liftIco_continuous (by rw [hend]; exact hp) (by rw [hend]; exact hg)⟩
  have hF : ∀ θ, -Real.pi < θ → θ ≤ Real.pi → F θ = g θ := fun θ h1 h2 => by
    show AddCircle.liftIco (2 * Real.pi) (-Real.pi) g θ = g θ
    rcases h2.eq_or_lt with h | h
    · have e : (θ : AddCircle (2 * Real.pi)) = ((-Real.pi : ℝ) : AddCircle (2 * Real.pi)) := by
        have := AddCircle.coe_add_period (2 * Real.pi) (-Real.pi)
        rw [hend] at this; rw [h]; exact this
      rw [e, AddCircle.liftIco_coe_apply ⟨le_rfl, by linarith⟩, h, hp]
    · exact AddCircle.liftIco_coe_apply ⟨h1.le, by linarith⟩
  have hmem : F ∈ S := by rw [hStop]; trivial
  have h1 : Tendsto (fun d : RD => Lam d fun θ => F θ) 𝓕 (𝓝 (M F)) := hmem
  have h2 : M F = 1 / (2 * Real.pi) * ∫ θ in (-Real.pi)..Real.pi, g θ := by
    simp only [M]
    rw [fourierCoeff_eq_intervalIntegral _ _ (-Real.pi), hend, Complex.real_smul]
    congr 1
    · push_cast; ring
    · rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith)]
      refine setIntegral_congr_fun measurableSet_Ioc fun θ hθ => ?_
      simp only [neg_zero, fourier_zero, one_smul]; exact hF θ hθ.1 hθ.2
  rw [← h2]
  refine h1.congr fun d => ?_
  unfold Lam; congr 1; exact sum_congr rfl fun i _ => by beta_reduce; rw [hF _ (Complex.neg_pi_lt_arg _) (Complex.arg_le_pi _)]

end Fences.LS

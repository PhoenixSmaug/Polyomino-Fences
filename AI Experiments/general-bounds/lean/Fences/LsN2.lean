import Fences.LsN1
import Fences.LsG2

/-! The law of the random measure of [Proposition 24.1] and its moments -/

namespace Fences.LS
open Filter Topology MeasureTheory Finset ComplexConjugate
open Complex (I)
open scoped ENNReal

/-! ### the circle -/

noncomputable def hC : Measure Circle := Measure.haarMeasure ⊤
instance : IsProbabilityMeasure hC := ⟨by have := Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts Circle)); simpa [hC] using this⟩
instance : hC.IsHaarMeasure := by unfold hC; infer_instance
theorem hC_rot (c : Circle) : MeasurePreserving (fun e => c * e) hC hC := measurePreserving_mul_left hC c
theorem hC_inv : MeasurePreserving (fun e : Circle => e⁻¹) hC hC := Measure.measurePreserving_inv hC

noncomputable def kR (e : Circle) : ℝ := ((e : ℂ) ^ 4).re
theorem kR_cont : Continuous kR := by unfold kR; fun_prop
theorem kR_abs (e : Circle) : |kR e| ≤ 1 := by
  refine (Complex.abs_re_le_norm _).trans (le_of_eq ?_); simp
theorem cint {f : Circle → ℝ} (hf : Continuous f) : Integrable f hC := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

theorem exp_four {x : ℝ} : ((Circle.exp x : Circle) : ℂ) ^ 4 = Complex.exp ((4 * x : ℝ) * I) := by
  rw [Circle.coe_exp, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
theorem kR_mean : ∫ e, kR e ∂hC = 0 := by
  have h1 := (hC_rot (Circle.exp (Real.pi / 4))).integral_comp' (f := MeasurableEquiv.mulLeft _) kR
  have h2 : ∀ e, kR (Circle.exp (Real.pi / 4) * e) = -kR e := fun e => by
    unfold kR; rw [Circle.coe_mul, mul_pow, exp_four, show 4 * (Real.pi / 4) = Real.pi by ring, Complex.exp_pi_mul_I]; simp
  have h3 : ∫ e, kR (Circle.exp (Real.pi / 4) * e) ∂hC = ∫ e, kR e ∂hC := h1
  simp_rw [h2] at h3; rw [integral_neg] at h3; linarith
theorem kR_sq : ∫ e, kR e ^ 2 ∂hC = 1 / 2 := by
  have h2 : ∀ e, kR (Circle.exp (Real.pi / 8) * e) ^ 2 = 1 - kR e ^ 2 := fun e => by
    have hn : Complex.normSq ((e : ℂ) ^ 4) = 1 := by simp
    rw [Complex.normSq_apply] at hn
    unfold kR; rw [Circle.coe_mul, mul_pow, exp_four, show 4 * (Real.pi / 8) = Real.pi / 2 by ring, show ((Real.pi / 2 : ℝ) : ℂ) * I = Real.pi / 2 * I by push_cast; ring, Complex.exp_pi_div_two_mul_I]
    simp; nlinarith
  have h3 : ∫ e, kR (Circle.exp (Real.pi / 8) * e) ^ 2 ∂hC = ∫ e, kR e ^ 2 ∂hC := (hC_rot (Circle.exp (Real.pi / 8))).integral_comp' (f := MeasurableEquiv.mulLeft _) fun e => kR e ^ 2
  simp_rw [h2] at h3
  have hi : Integrable (fun e => kR e ^ 2) hC := cint (kR_cont.pow 2)
  rw [integral_sub (integrable_const _) hi, integral_const] at h3
  simp at h3; linarith

/-! ### the law -/

section law
variable {K : ℕ}

/-- the density -/
noncomputable def kd (β : ℝ) (c : Fin (K + 1) → ℝ) (i : Fin (K + 1)) (e : Circle) : ℝ := (1 + β * c i * kR e) / (K + 1)
noncomputable def kP (β : ℝ) (c : Fin (K + 1) → ℝ) : Measure (Circle × Fin (K + 1)) :=
  ∑ i, (hC.withDensity fun e => ENNReal.ofReal (kd β c i e)).map fun e => (e, i)

variable {β : ℝ} {c : Fin (K + 1) → ℝ}
theorem kd_cont (i : Fin (K + 1)) : Continuous (kd β c i) := by have := kR_cont; unfold kd; fun_prop
theorem kd_nn (hβ : ∀ i, |β * c i| ≤ 1) (i : Fin (K + 1)) (e : Circle) : 0 ≤ kd β c i e := by
  have h1 : |β * c i * kR e| ≤ 1 := by rw [abs_mul]; exact mul_le_one₀ (hβ i) (abs_nonneg _) (kR_abs e)
  have := (abs_le.1 h1).1
  unfold kd; exact div_nonneg (by linarith) (by positivity)

theorem kP_lint {f : Circle × Fin (K + 1) → ℝ≥0∞} (hf : Measurable f) : ∫⁻ ω, f ω ∂(kP β c) = ∑ i, ∫⁻ e, ENNReal.ofReal (kd β c i e) * f (e, i) ∂hC := by
  unfold kP; rw [lintegral_finsetSum_measure]
  refine sum_congr rfl fun i _ => ?_
  have hm : Measurable fun e : Circle => ENNReal.ofReal (kd β c i e) := (kd_cont i).measurable.ennreal_ofReal
  rw [lintegral_map hf (by fun_prop), lintegral_withDensity_eq_lintegral_mul _ hm (by fun_prop)]; rfl

/-- bounded functions -/
theorem kP_real (hβ : ∀ i, |β * c i| ≤ 1) {g : Circle × Fin (K + 1) → ℝ} (hg : Measurable g) {B : ℝ} (h : ∀ ω, 0 ≤ g ω ∧ g ω ≤ B) :
    ∫⁻ ω, ENNReal.ofReal (g ω) ∂(kP β c) = ENNReal.ofReal (∫ e, ∑ i, kd β c i e * g (e, i) ∂hC) := by
  have hint : ∀ i, Integrable (fun e => kd β c i e * g (e, i)) hC := fun i =>
    (cint (kd_cont i)).mul_bdd (c := B) (by fun_prop : Measurable fun e => g (e, i)).aestronglyMeasurable (ae_of_all _ fun e => by rw [Real.norm_eq_abs, abs_of_nonneg (h _).1]; exact (h _).2)
  rw [kP_lint (by fun_prop), integral_finset_sum _ fun i _ => hint i, ENNReal.ofReal_sum_of_nonneg fun i _ => integral_nonneg fun e => mul_nonneg (kd_nn hβ i e) (h _).1]
  refine sum_congr rfl fun i _ => ?_
  rw [ofReal_integral_eq_lintegral_ofReal (hint i) (ae_of_all _ fun e => mul_nonneg (kd_nn hβ i e) (h _).1)]
  exact lintegral_congr fun e => (ENNReal.ofReal_mul (kd_nn hβ i e)).symm

theorem kd_sum (hc : ∑ i, c i = 1) (e : Circle) : ∑ i, kd β c i e = 1 + β / (K + 1) * kR e := by
  unfold kd; rw [← sum_div, sum_add_distrib, ← sum_mul, ← mul_sum, hc]
  have : (K : ℝ) + 1 ≠ 0 := by positivity
  simp; field_simp

theorem kP_prob (hβ : ∀ i, |β * c i| ≤ 1) (hc : ∑ i, c i = 1) : IsProbabilityMeasure (kP β c) := ⟨by
  have := kP_real hβ (g := fun _ => 1) measurable_const (B := 1) fun _ => ⟨zero_le_one, le_rfl⟩
  simp only [mul_one, kd_sum hc, ENNReal.ofReal_one, lintegral_one] at this
  rw [this, integral_add (integrable_const _) ((cint kR_cont).const_mul _), integral_const_mul, kR_mean]; simp⟩

/-- functions of the angle -/
theorem kP_marg (hβ : ∀ i, |β * c i| ≤ 1) (hc : ∑ i, c i = 1) {g : Circle → ℝ} (hg : Continuous g) :
    ∫ ω, g ω.1 ∂(kP β c) = ∫ e, (1 + β / (K + 1) * kR e) * g e ∂hC := by
  have hm : ∀ i : Fin (K + 1), Measurable fun e : Circle => ENNReal.ofReal (kd β c i e) := fun i => (kd_cont i).measurable.ennreal_ofReal
  have h1 : ∀ i : Fin (K + 1), Integrable g (hC.withDensity fun e => ENNReal.ofReal (kd β c i e)) := fun i => by
    rw [integrable_withDensity_iff_integrable_smul' (hm i) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine (cint ((kd_cont (β := β) (c := c) i).mul hg)).congr (ae_of_all _ fun e => ?_)
    simp [ENNReal.toReal_ofReal (kd_nn hβ i e)]
  unfold kP
  rw [integral_finsetSum_measure fun i _ => ?_]
  · simp_rw [← kd_sum hc, sum_mul]
    have hi : ∀ i, Integrable (fun e => kd β c i e * g e) hC := fun i => cint ((kd_cont i).mul hg)
    rw [integral_finset_sum _ fun i _ => hi i]
    refine sum_congr rfl fun i _ => ?_
    have hf : Measurable fun e : Circle => (e, i) := by fun_prop
    have hgm : AEStronglyMeasurable (fun ω : Circle × Fin (K + 1) => g ω.1) ((hC.withDensity fun e => ENNReal.ofReal (kd β c i e)).map fun e => (e, i)) := (hg.comp continuous_fst).aestronglyMeasurable
    rw [integral_map hf.aemeasurable hgm, integral_withDensity_eq_integral_toReal_smul (hm i) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun e => ?_)
    simp [ENNReal.toReal_ofReal (kd_nn hβ i e)]
  · have hf : Measurable fun e : Circle => (e, i) := by fun_prop
    have hgm : AEStronglyMeasurable (fun ω : Circle × Fin (K + 1) => g ω.1) ((hC.withDensity fun e => ENNReal.ofReal (kd β c i e)).map fun e => (e, i)) := (hg.comp continuous_fst).aestronglyMeasurable
    rw [integrable_map_measure hgm hf.aemeasurable]; exact h1 i

/-- symmetries of the law -/
theorem kP_sym {φ : Circle → Circle} (hφ : MeasurePreserving φ hC hC) (h : ∀ e, kR (φ e) = kR e) : (kP β c).map (fun ω => (φ ω.1, ω.2)) = kP β c := by
  have hm := hφ.measurable
  ext A hA
  have hs : Measurable fun ω : Circle × Fin (K + 1) => (φ ω.1, ω.2) := by fun_prop
  rw [Measure.map_apply hs hA, ← lintegral_indicator_one (hs hA), ← lintegral_indicator_one hA, kP_lint (measurable_one.indicator (hs hA)), kP_lint (measurable_one.indicator hA)]
  refine sum_congr rfl fun i _ => ?_
  have hf : Measurable fun e : Circle => ENNReal.ofReal (kd β c i e) * A.indicator 1 (e, i) :=
    (kd_cont i).measurable.ennreal_ofReal.mul ((measurable_one.indicator hA).comp (by fun_prop))
  rw [← hφ.lintegral_comp hf]
  refine lintegral_congr fun e => ?_
  have : kd β c i (φ e) = kd β c i e := by unfold kd; rw [h]
  rw [this]; rfl

/-! ### the moments -/

noncomputable def kG (j : ℕ) (A : Set (Fin j → ℂ)) (ω : Circle × Fin (K + 1)) : ℝ := (Measure.pi (fun _ : Fin j => kM ω.1 (kno K ω.2)) A).toReal

instance kM_inst (e : ℂ) (i : Fin (K + 1)) : IsProbabilityMeasure (kM e (kno K i)) := kM_prob e (by linarith [(kno_mem K i).1]) (by linarith [(kno_mem K i).2])

theorem pi_rot (j : ℕ) (c : Circle) (e : ℂ) (i : Fin (K + 1)) {A : Set (Fin j → ℂ)} (hA : MeasurableSet A) :
    Measure.pi (fun _ : Fin j => kM e (kno K i)) ((fun x k => (c : ℂ) * x k) ⁻¹' A) = Measure.pi (fun _ : Fin j => kM (c * e) (kno K i)) A := by
  have hm : Measurable fun x : ℂ => (c : ℂ) * x := by fun_prop
  haveI : ∀ _ : Fin j, SigmaFinite ((kM e (kno K i)).map fun x => (c : ℂ) * x) := fun _ => by rw [kM_rot]; infer_instance
  have h1 := Measure.pi_map_pi (μ := fun _ : Fin j => kM e (kno K i)) (f := fun _ x => (c : ℂ) * x) fun _ => hm.aemeasurable
  rw [← Measure.map_apply (by fun_prop) hA, h1]; simp_rw [kM_rot]

theorem kG_meas (j : ℕ) {A : Set (Fin j → ℂ)} (hA : MeasurableSet A) : Measurable (kG (K := K) j A) := by
  refine measurable_from_prod_countable_left fun i => ?_
  have h1 : ∀ e : Circle, kG j A (e, i) = (Measure.pi (fun _ : Fin j => kM 1 (kno K i)) (Prod.mk e ⁻¹' {x : Circle × (Fin j → ℂ) | (fun k => (x.1 : ℂ) * x.2 k) ∈ A})).toReal := fun e => by
    unfold kG; have := pi_rot j e 1 i hA; rw [mul_one] at this; simp only; rw [← this]; rfl
  simp_rw [h1]
  refine (measurable_measure_prodMk_left ?_).ennreal_toReal
  exact (show Measurable fun x : Circle × (Fin j → ℂ) => fun k => (x.1 : ℂ) * x.2 k by fun_prop) hA
theorem kG_bd (j : ℕ) (A : Set (Fin j → ℂ)) (ω : Circle × Fin (K + 1)) : 0 ≤ kG j A ω ∧ kG j A ω ≤ 1 := by
  unfold kG; exact ⟨ENNReal.toReal_nonneg, by have := prob_le_one (μ := Measure.pi (fun _ : Fin j => kM ω.1 (kno K ω.2))) (s := A); exact ENNReal.toReal_mono ENNReal.one_ne_top this⟩

/-- the weighted sum does not depend on the angle -/
theorem kG_const (hp : ∀ p : Polynomial ℝ, p.natDegree < K → ∑ i, c i * (kno K i * p.eval (kno K i)) = 0) {j : ℕ} (hj : j ≤ K) (A : Set (Fin j → ℂ)) :
    ∃ Q : ℝ, ∀ e : Circle, ∑ i, c i * kG j A (e, i) = Q := by
  classical
  refine ⟨∑ i, c i * ((1 - kno K i) ^ j * (Measure.pi (fun _ : Fin j => kU) A).toReal), fun e => ?_⟩
  have h1 : ∀ i, kG j A (e, i) = ∑ s : Finset (Fin j), kno K i ^ s.card * (1 - kno K i) ^ (j - s.card) * (Measure.pi (fun k : Fin j => if k ∈ s then kT e else kU) A).toReal := fun i =>
    pi_mix kU (kT e) (by linarith [(kno_mem K i).1]) (by linarith [(kno_mem K i).2]) A
  simp_rw [h1, mul_sum]
  rw [sum_comm, sum_eq_single ∅]
  · simp
  · intro s _ hs
    have hs1 : 1 ≤ s.card := card_pos.2 (nonempty_iff_ne_empty.2 hs)
    have hs2 : s.card ≤ j := by simpa using card_le_univ s
    have h2 := hp (Polynomial.X ^ (s.card - 1) * (1 - Polynomial.X) ^ (j - s.card)) (by
      have h3 : (Polynomial.X ^ (s.card - 1) * (1 - Polynomial.X) ^ (j - s.card) : Polynomial ℝ).natDegree ≤ (s.card - 1) + (j - s.card) * 1 := by
        refine Polynomial.natDegree_mul_le.trans (add_le_add (Polynomial.natDegree_X_pow_le _) (Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ ?_)))
        exact (Polynomial.natDegree_sub_le _ _).trans (by simp)
      omega)
    set F := (Measure.pi (fun k : Fin j => if k ∈ s then kT e else kU) A).toReal
    calc _ = F * ∑ i, c i * (kno K i * (Polynomial.X ^ (s.card - 1) * (1 - Polynomial.X) ^ (j - s.card) : Polynomial ℝ).eval (kno K i)) := by
          rw [mul_sum]; refine sum_congr rfl fun i _ => ?_
          simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one]
          have h4 : kno K i ^ s.card = kno K i * kno K i ^ (s.card - 1) := by rw [← pow_succ', Nat.sub_add_cancel hs1]
          rw [h4]; ring
      _ = 0 := by rw [h2, mul_zero]
  · simp

theorem kP_moment (hβ : ∀ i, |β * c i| ≤ 1) (hp : ∀ p : Polynomial ℝ, p.natDegree < K → ∑ i, c i * (kno K i * p.eval (kno K i)) = 0) {j : ℕ} (hj : j ≤ K) (d : Circle)
    {A : Set (Fin j → ℂ)} (hA : MeasurableSet A) :
    ∫⁻ ω, Measure.pi (fun _ : Fin j => kM ω.1 (kno K ω.2)) ((fun x k => (d : ℂ) * x k) ⁻¹' A) ∂(kP β c) = ∫⁻ ω, Measure.pi (fun _ : Fin j => kM ω.1 (kno K ω.2)) A ∂(kP β c) := by
  obtain ⟨Q, hQ⟩ := kG_const hp hj A
  have hm := kG_meas (K := K) j hA
  have h1 : ∀ ω : Circle × Fin (K + 1), Measure.pi (fun _ : Fin j => kM ω.1 (kno K ω.2)) A = ENNReal.ofReal (kG j A ω) := fun ω => (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have h2 : ∀ ω : Circle × Fin (K + 1), Measure.pi (fun _ : Fin j => kM ω.1 (kno K ω.2)) ((fun x k => (d : ℂ) * x k) ⁻¹' A) = ENNReal.ofReal (kG j A (d * ω.1, ω.2)) := fun ω => by
    rw [pi_rot j d _ _ hA, ← h1 (d * ω.1, ω.2)]; simp
  simp_rw [h1, h2]
  rw [kP_real hβ (by fun_prop) fun ω => kG_bd j A _, kP_real hβ hm fun ω => kG_bd j A ω]
  congr 1
  have key : ∀ e' : Circle → Circle, Measurable e' → ∫ e, ∑ i, kd β c i e * kG j A (e' e, i) ∂hC = ∫ e, (∑ i, kG (K := K) j A (e' e, i)) / (K + 1) ∂hC := fun e' he' => by
    have h3 : ∀ e, ∑ i, kd β c i e * kG j A (e' e, i) = (∑ i, kG (K := K) j A (e' e, i)) / (K + 1) + β * Q / (K + 1) * kR e := fun e => by
      rw [← hQ (e' e), sum_div, mul_sum, sum_div, sum_mul, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      unfold kd; ring
    simp_rw [h3]
    have hi : Integrable (fun e => (∑ i, kG (K := K) j A (e' e, i)) / (K + 1)) hC := by
      refine (integrable_finset_sum _ fun i _ => ?_).div_const _
      refine Integrable.of_bound (C := 1) (by fun_prop : Measurable fun e => kG (K := K) j A (e' e, i)).aestronglyMeasurable (ae_of_all _ fun e => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (kG_bd j A _).1]; exact (kG_bd j A _).2
    rw [integral_add hi ((cint kR_cont).const_mul _), integral_const_mul, kR_mean, mul_zero, add_zero]
  have k1 := key (fun e => d * e) (by fun_prop); have k2 := key id measurable_id
  simp only [id] at k2
  rw [k1, k2]
  exact (hC_rot d).integral_comp' (f := MeasurableEquiv.mulLeft _) fun e => (∑ i, kG (K := K) j A (e, i)) / (K + 1)

end law
end Fences.LS

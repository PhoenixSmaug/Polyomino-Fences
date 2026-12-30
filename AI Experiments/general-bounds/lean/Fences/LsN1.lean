import Fences.LsG3

/-! The random measure of [Proposition 24.1]: definition, support, rotations -/

namespace Fences.LS
open Filter Topology MeasureTheory Finset ComplexConjugate
open Complex (I)
open scoped ENNReal

noncomputable def kU : Measure ℂ := ProbabilityTheory.cond volume (Metric.closedBall (0 : ℂ) 1)
noncomputable def kT0 : Measure ℝ := ProbabilityTheory.cond volume (Set.Icc (-4 : ℝ) 4)
/-- the segment from `-4e` to `4e` -/
noncomputable def kT (e : ℂ) : Measure ℂ := kT0.map fun r : ℝ => e * r
noncomputable def kM (e : ℂ) (u : ℝ) : Measure ℂ := ENNReal.ofReal (1 - u) • kU + ENNReal.ofReal u • kT e

instance : IsProbabilityMeasure kU := by
  refine ProbabilityTheory.cond_isProbabilityMeasure_of_finite ?_ ?_
  · exact (Metric.measure_closedBall_pos volume _ one_pos).ne'
  · exact (isCompact_closedBall _ _).measure_lt_top.ne
instance : IsProbabilityMeasure kT0 := by
  refine ProbabilityTheory.cond_isProbabilityMeasure_of_finite ?_ ?_ <;> rw [Real.volume_Icc] <;> norm_num
instance (e : ℂ) : IsProbabilityMeasure (kT e) := ⟨by unfold kT; rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
theorem kM_prob (e : ℂ) {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : IsProbabilityMeasure (kM e u) := ⟨by
  unfold kM; rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, measure_univ, measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← ENNReal.ofReal_add (by linarith) h0]; norm_num⟩

theorem kU_apply {A : Set ℂ} : kU A = (volume (Metric.closedBall (0 : ℂ) 1))⁻¹ * volume (Metric.closedBall (0 : ℂ) 1 ∩ A) := ProbabilityTheory.cond_apply measurableSet_closedBall _ _
theorem kT0_apply {A : Set ℝ} : kT0 A = (volume (Set.Icc (-4 : ℝ) 4))⁻¹ * volume (Set.Icc (-4 : ℝ) 4 ∩ A) := ProbabilityTheory.cond_apply measurableSet_Icc _ _
theorem kT_apply (e : ℂ) {A : Set ℂ} (hA : MeasurableSet A) : kT e A = kT0 ((fun r : ℝ => e * r) ⁻¹' A) := Measure.map_apply (by fun_prop) hA

/-! ### isometries -/

theorem kU_iso {f : ℂ → ℂ} (hf : MeasurePreserving f volume volume) (hn : ∀ x, ‖f x‖ = ‖x‖) : kU.map f = kU := by
  ext A hA
  rw [Measure.map_apply hf.measurable hA, kU_apply, kU_apply]
  congr 1
  rw [← hf.measure_preimage (measurableSet_closedBall.inter hA).nullMeasurableSet]
  congr 1; ext x; simp [hn]
theorem kM_map {f : ℂ → ℂ} (hf : MeasurePreserving f volume volume) (hn : ∀ x, ‖f x‖ = ‖x‖) {e e' : ℂ} (h : ∀ r : ℝ, f (e * r) = e' * r) (u : ℝ) : (kM e u).map f = kM e' u := by
  unfold kM
  rw [Measure.map_add _ _ hf.measurable, Measure.map_smul, Measure.map_smul, kU_iso hf hn]
  all_goals try exact hf.measurable.aemeasurable
  congr 2
  unfold kT; rw [Measure.map_map hf.measurable (by fun_prop)]; congr 1; funext r; exact h r
theorem rot_mp (c : Circle) : MeasurePreserving (fun x : ℂ => (c : ℂ) * x) volume volume := by
  exact (rotation c).measurePreserving
theorem conj_mp : MeasurePreserving (fun x : ℂ => conj x) volume volume := by
  have := Complex.conjLIE.measurePreserving; exact this
theorem kM_rot (c : Circle) (e : ℂ) (u : ℝ) : (kM e u).map (fun x => (c : ℂ) * x) = kM (c * e) u :=
  kM_map (rot_mp c) (fun x => by simp) (fun r => by ring) u
theorem kM_conj (e : ℂ) (u : ℝ) : (kM e u).map (fun x => conj x) = kM (conj e) u :=
  kM_map conj_mp (fun x => by simp) (fun r => by simp) u

/-! ### the support -/

def kS (e : ℂ) : Set ℂ := Metric.closedBall 0 1 ∪ (fun r : ℝ => e * r) '' Set.Icc (-4) 4
theorem kS_seg (e : ℂ) : IsCompact ((fun r : ℝ => e * r) '' Set.Icc (-4 : ℝ) 4) := isCompact_Icc.image (by fun_prop)
theorem kS_compact (e : ℂ) : IsCompact (kS e) := (isCompact_closedBall _ _).union (kS_seg e)
theorem kS_conn (e : ℂ) : IsConnected (kS e) := by
  refine IsConnected.union ⟨0, by simp, 0, by norm_num, by simp⟩ ?_ ?_
  · exact (convex_closedBall (0 : ℂ) 1).isConnected ⟨0, by simp⟩
  · exact (isConnected_Icc (by norm_num)).image _ (by fun_prop)

theorem kM_ge (e : ℂ) (u : ℝ) (A : Set ℂ) : ENNReal.ofReal (1 - u) * kU A ≤ kM e u A ∧ ENNReal.ofReal u * kT e A ≤ kM e u A := by
  unfold kM; rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
  exact ⟨le_self_add, le_add_self⟩

theorem kM_support {e : ℂ} {u : ℝ} (h0 : 0 < u) (h1 : u < 1) : (kM e u).support = kS e := by
  refine Set.Subset.antisymm (Measure.support_subset_of_isClosed (kS_compact e).isClosed ?_) ?_
  · rw [mem_ae_iff]; unfold kM
    rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, kU_apply, kT_apply e (kS_compact e).isClosed.measurableSet.compl, kT0_apply]
    have e1 : Metric.closedBall (0 : ℂ) 1 ∩ (kS e)ᶜ = ∅ := by ext x; simp only [kS, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_union, Set.mem_empty_iff_false]; tauto
    have e2 : Set.Icc (-4 : ℝ) 4 ∩ (fun r : ℝ => e * r) ⁻¹' (kS e)ᶜ = ∅ := by
      ext r; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_and, not_not]
      exact fun hr => Or.inr ⟨r, hr, rfl⟩
    rw [e1, e2]; simp
  · intro x hx
    rw [Measure.mem_support_iff_forall]
    intro V hV
    obtain ⟨O, hO, hOo, hxO⟩ := mem_nhds_iff.1 hV
    refine lt_of_lt_of_le ?_ (measure_mono hO)
    rcases hx with hx | ⟨r, hr, rfl⟩
    · refine lt_of_lt_of_le ?_ (kM_ge e u O).1
      refine ENNReal.mul_pos (by simpa using h1) ?_
      rw [kU_apply]
      refine mul_ne_zero (ENNReal.inv_ne_zero.2 (isCompact_closedBall _ _).measure_lt_top.ne) ?_
      have h2 : x ∈ closure (Metric.ball (0 : ℂ) 1) := by rw [closure_ball _ one_ne_zero]; exact hx
      have h3 : (O ∩ Metric.ball (0 : ℂ) 1).Nonempty := mem_closure_iff.1 h2 O hOo hxO
      have h4 := (hOo.inter Metric.isOpen_ball).measure_pos volume h3
      exact (h4.trans_le (measure_mono (show O ∩ Metric.ball 0 1 ⊆ Metric.closedBall 0 1 ∩ O from fun y hy => ⟨Metric.ball_subset_closedBall hy.2, hy.1⟩))).ne'
    · refine lt_of_lt_of_le ?_ (kM_ge e u O).2
      refine ENNReal.mul_pos (by simpa using h0) ?_
      rw [kT_apply e hOo.measurableSet, kT0_apply]
      refine mul_ne_zero (ENNReal.inv_ne_zero.2 isCompact_Icc.measure_lt_top.ne) ?_
      have hO' : IsOpen ((fun r : ℝ => e * r) ⁻¹' O) := hOo.preimage (by fun_prop)
      have h2 : r ∈ closure (Set.Ioo (-4 : ℝ) 4) := by rw [closure_Ioo (by norm_num)]; exact hr
      have h3 := mem_closure_iff.1 h2 _ hO' hxO
      have h4 := (hO'.inter isOpen_Ioo).measure_pos volume h3
      exact (h4.trans_le (measure_mono (show (fun r : ℝ => e * r) ⁻¹' O ∩ Set.Ioo (-4) 4 ⊆ Set.Icc (-4) 4 ∩ (fun r : ℝ => e * r) ⁻¹' O from fun y hy => ⟨Set.Ioo_subset_Icc_self hy.2, hy.1⟩))).ne'

/-- the difference vectors -/
theorem difs_kS {e v : ℂ} (he : ‖e‖ = 1) (h : v ∈ difs (kS e)) : ‖v‖ ≤ 5 ∨ ∃ r : ℝ, |r| ≤ 8 ∧ v = e * r := by
  have hn : ∀ r : ℝ, ‖e * r‖ = |r| := fun r => by rw [norm_mul, he, one_mul, Complex.norm_real, Real.norm_eq_abs]
  obtain ⟨x, hx, y, hy, rfl⟩ := h
  rcases hx with hx | ⟨r, hr, rfl⟩ <;> rcases hy with hy | ⟨s, hs, rfl⟩
  · left; rw [mem_closedBall_zero_iff] at hx hy; linarith [norm_sub_le x y]
  · left; rw [mem_closedBall_zero_iff] at hx; have := hn s; have h2 := abs_le.2 hs; linarith [norm_sub_le x (e * s)]
  · left; rw [mem_closedBall_zero_iff] at hy; have := hn r; have h2 := abs_le.2 hr; linarith [norm_sub_le (e * r) y]
  · right; refine ⟨r - s, abs_le.2 ⟨by linarith [hr.1, hs.2], by linarith [hr.2, hs.1]⟩, by push_cast; ring⟩
theorem difs_mem (e : ℂ) {r : ℝ} (h : |r| ≤ 8) : e * r ∈ difs (kS e) := by
  have h := abs_le.1 h
  refine ⟨_, Or.inr ⟨r / 2, ⟨by linarith, by linarith⟩, rfl⟩, _, Or.inr ⟨-(r / 2), ⟨by linarith, by linarith⟩, rfl⟩, ?_⟩
  push_cast; ring

theorem kS_great {e : ℂ} (he : ‖e‖ = 1) : IsGreatest (norm '' difs (kS e)) 8 := by
  refine ⟨⟨_, difs_mem e (r := 8) (by norm_num), by simp [he]⟩, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  rcases difs_kS he hv with h | ⟨r, hr, rfl⟩
  · linarith
  · rw [norm_mul, he, one_mul, Complex.norm_real]; exact hr

/-! ### measurability -/

theorem kM_meas {α : Type*} [MeasurableSpace α] {e : α → ℂ} {u : α → ℝ} (he : Measurable e) (hu : Measurable u) : Measurable fun a => kM (e a) (u a) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  have h1 : Measurable fun a => kT (e a) A := by
    have h2 : ∀ a, kT (e a) A = kT0 (Prod.mk a ⁻¹' {x : α × ℝ | e x.1 * x.2 ∈ A}) := fun a => kT_apply _ hA
    simp_rw [h2]
    refine measurable_measure_prodMk_left ?_
    exact (show Measurable fun x : α × ℝ => e x.1 * (x.2 : ℂ) by fun_prop) hA
  have h3 : ∀ a, kM (e a) (u a) A = ENNReal.ofReal (1 - u a) * kU A + ENNReal.ofReal (u a) * kT (e a) A := fun a => by
    unfold kM; rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
  simp_rw [h3]; fun_prop

/-! ### the products -/

theorem pi_mix {j : ℕ} (μ ν : Measure ℂ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) (A : Set (Fin j → ℂ)) :
    (Measure.pi (fun _ : Fin j => ENNReal.ofReal (1 - u) • μ + ENNReal.ofReal u • ν) A).toReal =
      ∑ s : Finset (Fin j), u ^ s.card * (1 - u) ^ (j - s.card) * (Measure.pi (fun i : Fin j => if i ∈ s then ν else μ) A).toReal := by
  classical
  haveI : ∀ (s : Finset (Fin j)) (i : Fin j), IsProbabilityMeasure (if i ∈ s then ν else μ) := fun s i => by split_ifs <;> infer_instance
  haveI hfin : IsFiniteMeasure (ENNReal.ofReal (1 - u) • μ + ENNReal.ofReal u • ν) := ⟨by
    rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, measure_univ, measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one]; exact ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩⟩
  have key : Measure.pi (fun _ : Fin j => ENNReal.ofReal (1 - u) • μ + ENNReal.ofReal u • ν) =
      ∑ s : Finset (Fin j), (ENNReal.ofReal u ^ s.card * ENNReal.ofReal (1 - u) ^ (j - s.card)) • Measure.pi (fun i : Fin j => if i ∈ s then ν else μ) := by
    refine Measure.pi_eq fun B hB => ?_
    rw [Measure.finsetSum_apply]
    simp only [Measure.smul_apply, Measure.add_apply, smul_eq_mul, Measure.pi_pi]
    simp_rw [add_comm (ENNReal.ofReal (1 - u) * _)]
    rw [prod_add, powerset_univ]
    refine sum_congr rfl fun s _ => ?_
    rw [prod_mul_distrib, prod_mul_distrib, prod_const, prod_const, card_sdiff_of_subset (subset_univ s), card_univ, Fintype.card_fin]
    have e : ∏ i, (if i ∈ s then ν else μ) (B i) = (∏ i ∈ s, ν (B i)) * ∏ i ∈ univ \ s, μ (B i) := by
      rw [← prod_sdiff (subset_univ s), mul_comm]
      congr 1
      · exact prod_congr rfl fun i hi => by rw [ite_eq_left hi]
      · exact prod_congr rfl fun i hi => by rw [ite_eq_right (mem_sdiff.1 hi).2]
    rw [e]; ring
  rw [key, Measure.finsetSum_apply, ENNReal.toReal_sum fun s _ => by
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)) (measure_ne_top _ _)]
  · refine sum_congr rfl fun s _ => ?_
    rw [Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.toReal_ofReal h0, ENNReal.toReal_ofReal (by linarith)]

/-! ### the nodes and the coefficients -/

noncomputable def kno (K : ℕ) (i : Fin (K + 1)) : ℝ := 1 / 4 + i / (4 * (K + 1))
theorem kno_mem (K : ℕ) (i : Fin (K + 1)) : 1 / 4 ≤ kno K i ∧ kno K i ≤ 1 / 2 := by
  have h1 : (i : ℝ) ≤ K + 1 := by exact_mod_cast i.2.le
  have h2 : (i : ℝ) / (4 * (K + 1)) ≤ 1 / 4 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have h3 : 0 ≤ (i : ℝ) / (4 * (K + 1)) := by positivity
  unfold kno; constructor <;> linarith
theorem kno_inj (K : ℕ) : Function.Injective (kno K) := fun i j h => by
  unfold kno at h
  have h1 : (i : ℝ) / (4 * (K + 1)) = j / (4 * (K + 1)) := by linarith
  rw [div_left_inj' (by positivity)] at h1
  exact Fin.ext (by exact_mod_cast h1)
theorem kcf_ex (K : ℕ) : ∃ c : Fin (K + 1) → ℝ, ∑ i, c i = 1 ∧ ∀ p : Polynomial ℝ, p.natDegree < K → ∑ i, c i * (kno K i * p.eval (kno K i)) = 0 := by
  have h1 : IsUnit (Matrix.vandermonde (kno K)) := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (Matrix.det_vandermonde_ne_zero_iff.2 (kno_inj K)))
  obtain ⟨c, hc⟩ := (Matrix.vecMul_surjective_iff_isUnit.2 h1) (Pi.single 0 1)
  have h2 : ∀ l : Fin (K + 1), ∑ i, c i * kno K i ^ (l : ℕ) = if l = 0 then 1 else 0 := fun l => by
    have h3 : Matrix.vecMul c (Matrix.vandermonde (kno K)) l = ∑ i, c i * kno K i ^ (l : ℕ) := rfl
    have h4 : Matrix.vecMul c (Matrix.vandermonde (kno K)) = Pi.single 0 1 := hc
    rw [← h3, h4, Pi.single_apply]
  refine ⟨c, by simpa using h2 0, fun p hp => ?_⟩
  simp_rw [Polynomial.eval_eq_sum_range, mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun l hl => ?_
  have h3 := h2 ⟨l + 1, by have := mem_range.1 hl; omega⟩
  rw [ite_eq_right (by simp [Fin.ext_iff])] at h3
  calc _ = p.coeff l * ∑ i, c i * kno K i ^ (l + 1) := by rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
    _ = 0 := by rw [show ∑ i, c i * kno K i ^ (l + 1) = 0 from h3, mul_zero]

end Fences.LS

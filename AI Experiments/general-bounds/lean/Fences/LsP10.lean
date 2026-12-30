import Fences.LsP9

/-! [Theorem 25.1] -/

namespace Fences.LS
open Filter Topology MeasureTheory Finset ComplexConjugate
open Complex (I)
open scoped ENNReal ContDiff

/-! ### the boundary of the square is a null set -/

theorem null_of_disj {μ : Measure ℂ} [IsLocallyFiniteMeasure μ] {E : ℕ → Set ℂ} {m : ℝ≥0∞} (hE : ∀ n, MeasurableSet (E n)) (hm : ∀ n, μ (E n) = m) (hd : Pairwise (Function.onFun (AEDisjoint μ) E)) {r : ℝ} (hr : ∀ n, E n ⊆ Metric.closedBall 0 r) : m = 0 := by
  have h1 : μ (⋃ n, E n) = ∑' n, μ (E n) := measure_iUnion₀ hd fun n => (hE n).nullMeasurableSet
  have h2 : μ (⋃ n, E n) < ⊤ := (measure_mono (Set.iUnion_subset hr)).trans_lt (isCompact_closedBall _ _).measure_lt_top
  by_contra h
  simp_rw [hm] at h1; rw [ENNReal.tsum_const_eq_top_of_ne_zero h] at h1; exact h2.ne h1

noncomputable def an (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
theorem an_sin {n m : ℕ} (h : n ≠ m) : Real.sin (an n - an m) ≠ 0 := by
  have h1 : ∀ n, 0 < an n ∧ an n ≤ 1 := fun n => by unfold an; exact ⟨by positivity, by rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]⟩
  have h2 : an n - an m ≠ 0 := fun h' => h (by
    have : an n = an m := by linarith
    unfold an at this; rw [div_eq_div_iff (by positivity) (by positivity)] at this
    exact_mod_cast (by linarith : (n : ℝ) = m))
  have hpi := Real.pi_gt_three
  rcases lt_or_gt_of_ne h2 with h3 | h3
  · exact (Real.sin_neg_of_neg_of_neg_pi_lt h3 (by linarith [(h1 n).1, (h1 m).2])).ne
  · exact (Real.sin_pos_of_pos_of_lt_pi h3 (by linarith [(h1 n).2, (h1 m).1])).ne'

theorem exp_re (θ : ℝ) (x : ℂ) : (Complex.exp ((-θ : ℝ) * I) * x).re = Real.cos θ * x.re + Real.sin θ * x.im := by
  rw [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg]; ring

theorem rot_pre {μ : Measure ℂ} (h : ∀ c : ℂ, ‖c‖ = 1 → μ.map (c * ·) = μ) {E : Set ℂ} (hE : MeasurableSet E) (θ : ℝ) : μ ((fun x => Complex.exp ((-θ : ℝ) * I) * x) ⁻¹' E) = μ E := by
  conv_rhs => rw [← h _ (Complex.norm_exp_ofReal_mul_I (-θ))]
  rw [Measure.map_apply (by fun_prop) hE]

theorem point_null {μ : Measure ℂ} [IsLocallyFiniteMeasure μ] (h : ∀ c : ℂ, ‖c‖ = 1 → μ.map (c * ·) = μ) {p : ℂ} (hp : p ≠ 0) : μ {p} = 0 := by
  refine null_of_disj (μ := μ) (E := fun n => (fun x => Complex.exp ((-an n : ℝ) * I) * x) ⁻¹' {p}) (r := ‖p‖) (fun n => (by fun_prop : Measurable fun x : ℂ => Complex.exp ((-an n : ℝ) * I) * x) (measurableSet_singleton p)) (fun n => rot_pre h (measurableSet_singleton p) _) (fun n m hnm => ?_) fun n x hx => ?_
  · refine Disjoint.aedisjoint (Set.disjoint_left.2 fun x hx hy => ?_)
    have hx : Complex.exp ((-an n : ℝ) * I) * x = p := hx; have hy : Complex.exp ((-an m : ℝ) * I) * x = p := hy
    have hx0 : x ≠ 0 := by rintro rfl; rw [mul_zero] at hx; exact hp hx.symm
    have h1 := mul_right_cancel₀ hx0 (hx.trans hy.symm)
    have h2 := congrArg Complex.re h1; have h3 := congrArg Complex.im h1
    rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg, Real.cos_neg] at h2
    rw [Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg, Real.sin_neg] at h3
    refine an_sin hnm ?_
    rw [Real.sin_sub, h2, neg_inj.1 h3]; ring
  · have hx : Complex.exp ((-an n : ℝ) * I) * x = p := hx
    rw [mem_closedBall_zero_iff, ← hx, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

theorem line_null {μ : Measure ℂ} [IsLocallyFiniteMeasure μ] (h : ∀ c : ℂ, ‖c‖ = 1 → μ.map (c * ·) = μ) : μ {x : ℂ | x.re = 1 ∧ ‖x‖ ≤ 2} = 0 := by
  have hE : MeasurableSet {x : ℂ | x.re = 1 ∧ ‖x‖ ≤ 2} := (measurableSet_eq_fun (f := fun x : ℂ => x.re) (by fun_prop) measurable_const).inter (measurableSet_le (f := fun x : ℂ => ‖x‖) (by fun_prop) measurable_const)
  refine null_of_disj (μ := μ) (E := fun n => (fun x => Complex.exp ((-an n : ℝ) * I) * x) ⁻¹' {x : ℂ | x.re = 1 ∧ ‖x‖ ≤ 2}) (r := 2) (fun n => (by fun_prop : Measurable fun x : ℂ => Complex.exp ((-an n : ℝ) * I) * x) hE) (fun n => rot_pre h hE _) (fun n m hnm => ?_) fun n x hx => ?_
  · -- at most one common point
    have hs : Set.Subsingleton (((fun x => Complex.exp ((-an n : ℝ) * I) * x) ⁻¹' {x : ℂ | x.re = 1 ∧ ‖x‖ ≤ 2}) ∩ ((fun x => Complex.exp ((-an m : ℝ) * I) * x) ⁻¹' {x : ℂ | x.re = 1 ∧ ‖x‖ ≤ 2})) := by
      rintro x ⟨⟨hx, -⟩, hx', -⟩ y ⟨⟨hy, -⟩, hy', -⟩
      rw [exp_re] at hx hx' hy hy'
      have hsn := an_sin hnm
      have e := Real.sin_sub (an n) (an m)
      have a1 : Real.sin (an n - an m) * (x.re - y.re) = 0 := by rw [e]; linear_combination Real.sin (an n) * (hx' - hy') - Real.sin (an m) * (hx - hy)
      have a2 : Real.sin (an n - an m) * (x.im - y.im) = 0 := by rw [e]; linear_combination Real.cos (an m) * (hx - hy) - Real.cos (an n) * (hx' - hy')
      exact Complex.ext (sub_eq_zero.1 ((mul_eq_zero.1 a1).resolve_left hsn)) (sub_eq_zero.1 ((mul_eq_zero.1 a2).resolve_left hsn))
    rcases hs.eq_empty_or_singleton with h1 | ⟨p, h1⟩
    · change μ _ = 0; rw [h1, measure_empty]
    · change μ _ = 0; rw [h1]
      refine point_null h ?_
      rintro rfl
      have : (0 : ℂ) ∈ ({0} : Set ℂ) := rfl
      rw [← h1] at this; have := this.1.1; simp at this
  · have := hx.2; simp only at this
    rwa [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, ← mem_closedBall_zero_iff] at this

/-- the norm of the square -/
noncomputable def sn (x : ℂ) : ℝ := max |x.re| |x.im|
theorem sn_cont : Continuous sn := by unfold sn; fun_prop
theorem sn_norm (x : ℂ) : ‖x‖ ≤ 2 * sn x := by
  have := Complex.norm_le_abs_re_add_abs_im x; have := le_max_left |x.re| |x.im|; have := le_max_right |x.re| |x.im|; unfold sn; linarith
theorem sq_eq : {x : ℂ | |x.re| ≤ 1 ∧ |x.im| ≤ 1} = {x | sn x ≤ 1} := by ext x; simp [sn]

theorem bdry_null {μ : Measure ℂ} [IsLocallyFiniteMeasure μ] (h : ∀ c : ℂ, ‖c‖ = 1 → μ.map (c * ·) = μ) : μ {x : ℂ | sn x = 1} = 0 := by
  have hE : MeasurableSet {x : ℂ | x.re = 1 ∧ ‖x‖ ≤ 2} := (measurableSet_eq_fun (f := fun x : ℂ => x.re) (by fun_prop) measurable_const).inter (measurableSet_le (f := fun x : ℂ => ‖x‖) (by fun_prop) measurable_const)
  have h1 : ∀ θ : ℝ, μ ((fun x => Complex.exp ((-θ : ℝ) * I) * x) ⁻¹' {x : ℂ | x.re = 1 ∧ ‖x‖ ≤ 2}) = 0 := fun θ => (rot_pre h hE θ).trans (line_null h)
  refine measure_mono_null (t := ⋃ k : Fin 4, (fun x => Complex.exp ((-((k : ℕ) * (Real.pi / 2)) : ℝ) * I) * x) ⁻¹' {x : ℂ | x.re = 1 ∧ ‖x‖ ≤ 2}) (fun x hx => ?_) (measure_iUnion_null fun k => h1 _)
  have hx : sn x = 1 := hx
  have hn : ‖x‖ ≤ 2 := by have := sn_norm x; linarith
  have key : ∀ k : Fin 4, Real.cos ((k : ℕ) * (Real.pi / 2)) * x.re + Real.sin ((k : ℕ) * (Real.pi / 2)) * x.im = 1 → x ∈ ⋃ k : Fin 4, (fun x => Complex.exp ((-((k : ℕ) * (Real.pi / 2)) : ℝ) * I) * x) ⁻¹' {x : ℂ | x.re = 1 ∧ ‖x‖ ≤ 2} := fun k hk => by
    refine Set.mem_iUnion.2 ⟨k, ?_, ?_⟩
    · rw [exp_re]; exact hk
    · simp only; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]; exact hn
  have e2 : (2 : ℝ) * (Real.pi / 2) = Real.pi := by ring
  have e3 : (3 : ℝ) * (Real.pi / 2) = Real.pi / 2 + Real.pi := by ring
  unfold sn at hx
  rcases max_choice |x.re| |x.im| with h2 | h2 <;> rw [h2] at hx
  · rcases (abs_eq zero_le_one).1 hx with h3 | h3
    · exact key 0 (by simp [h3])
    · refine key 2 ?_; simp only [Fin.val_two, Nat.cast_ofNat]; rw [e2]; simp [h3]
  · rcases (abs_eq zero_le_one).1 hx with h3 | h3
    · exact key 1 (by simp [h3])
    · refine key 3 ?_; rw [show ((3 : Fin 4) : ℕ) = 3 from rfl]; push_cast; rw [e3, Real.cos_add_pi, Real.sin_add_pi]; simp [h3]

/-- the mass of the square in the limit -/
theorem sq_mass {ν : ℕ → Measure ℂ} {μ : Measure ℂ} [IsLocallyFiniteMeasure μ] (hf : ∀ i, IsFiniteMeasure (ν i) ∨ IsLocallyFiniteMeasure (ν i)) (hv : Vague ν μ) (h1 : ∀ i, ν i {x | sn x ≤ 1} = 1) (h0 : μ {x : ℂ | sn x = 1} = 0) : μ {x | sn x ≤ 1} = 1 := by
  haveI : ∀ i, IsLocallyFiniteMeasure (ν i) := fun i => by rcases hf i with h | h <;> infer_instance
  -- the test functions: 1 for `sn ≤ a`, 0 for `sn ≥ a + η`
  let g : ℝ → ℝ → ℂ → ℝ := fun a η x => max 0 (min 1 ((a + η - sn x) / η))
  have gc : ∀ a η, Continuous (g a η) := fun a η => by have := sn_cont; simp only [g]; fun_prop
  have g0 : ∀ a η x, 0 ≤ g a η x ∧ g a η x ≤ 1 := fun a η x => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have g1 : ∀ {a η x}, 0 < η → sn x ≤ a → g a η x = 1 := fun {a η x} hη hx => by
    have : 1 ≤ (a + η - sn x) / η := by rw [le_div_iff₀ hη]; linarith
    simp only [g]; rw [min_eq_left this]; norm_num
  have g2 : ∀ {a η x}, 0 < η → a + η ≤ sn x → g a η x = 0 := fun {a η x} hη hx => by
    have : (a + η - sn x) / η ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le
    simp only [g]; exact max_eq_left ((min_le_right _ _).trans this)
  have gs : ∀ {a η}, 0 < η → HasCompactSupport (g a η) := fun {a η} hη => by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) (2 * (a + η))) fun x hx => g2 hη ?_
    rw [mem_closedBall_zero_iff, not_le] at hx; have := sn_norm x; linarith
  have hm : ∀ a, MeasurableSet {x : ℂ | sn x ≤ a} := fun a => measurableSet_le sn_cont.measurable measurable_const
  have hfin : ∀ (ρ : Measure ℂ) [IsLocallyFiniteMeasure ρ] a, ρ {x : ℂ | sn x ≤ a} ≠ ⊤ := fun ρ _ a =>
    ((measure_mono (fun x hx => by rw [mem_closedBall_zero_iff]; have := sn_norm x; have hx : sn x ≤ a := hx; linarith : {x : ℂ | sn x ≤ a} ⊆ Metric.closedBall 0 (2 * a))).trans_lt (isCompact_closedBall _ _).measure_lt_top).ne
  have lo : ∀ (ρ : Measure ℂ) [IsLocallyFiniteMeasure ρ] a η, 0 < η → ρ.real {x : ℂ | sn x ≤ a} ≤ ∫ x, g a η x ∂ρ ∧ ∫ x, g a η x ∂ρ ≤ ρ.real {x : ℂ | sn x ≤ a + η} := fun ρ _ a η hη => by
    have i1 : Integrable (g a η) ρ := (gc a η).integrable_of_hasCompactSupport (gs hη)
    constructor
    · rw [← integral_indicator_one (hm a)]
      refine integral_mono ((integrableOn_const (C := (1 : ℝ)) (hfin ρ a)).integrable_indicator (hm a)) i1 fun x => ?_
      by_cases hx : x ∈ {x : ℂ | sn x ≤ a}
      · rw [Set.indicator_of_mem hx, g1 hη hx]; rfl
      · rw [Set.indicator_of_notMem hx]; exact (g0 _ _ _).1
    · rw [← integral_indicator_one (hm (a + η))]
      refine integral_mono i1 ((integrableOn_const (C := (1 : ℝ)) (hfin ρ (a + η))).integrable_indicator (hm (a + η))) fun x => ?_
      by_cases hx : x ∈ {x : ℂ | sn x ≤ a + η}
      · rw [Set.indicator_of_mem hx]; exact (g0 _ _ _).2
      · rw [Set.indicator_of_notMem hx, g2 hη (not_le.1 hx).le]
  have h1r : ∀ i, (ν i).real {x | sn x ≤ 1} = 1 := fun i => by rw [Measure.real, h1 i]; rfl
  -- from above
  have up : ∀ n : ℕ, 1 ≤ μ.real {x : ℂ | sn x ≤ 1 + 1 / ((n : ℝ) + 1)} := fun n => by
    have hη : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    refine le_trans ?_ (lo μ 1 _ hη).2
    exact ge_of_tendsto' (hv _ (gc _ _) (gs hη)) fun i => by have := (lo (ν i) 1 _ hη).1; rwa [h1r i] at this
  have dn : ∀ n : ℕ, μ.real {x : ℂ | sn x ≤ 1 - 1 / ((n : ℝ) + 1)} ≤ 1 := fun n => by
    have hη : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    refine (lo μ _ _ hη).1.trans ?_
    exact le_of_tendsto' (hv _ (gc _ _) (gs hη)) fun i => by have := (lo (ν i) (1 - 1 / ((n : ℝ) + 1)) _ hη).2; rwa [sub_add_cancel, h1r i] at this
  have hlim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hanti : Antitone fun n : ℕ => 1 / ((n : ℝ) + 1) := fun n m h => by
    have : (n : ℝ) ≤ m := by exact_mod_cast h
    simp only; gcongr
  have conv : ∀ {a : ℝ≥0∞} {b : ℝ}, a ≠ ⊤ → (1 ≤ a.toReal → 1 ≤ a) ∧ (a.toReal ≤ 1 → a ≤ 1) := fun {a b} ha =>
    ⟨fun h => by rw [← ENNReal.ofReal_toReal ha, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h, fun h => by rw [← ENNReal.ofReal_toReal ha, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h⟩
  refine le_antisymm ?_ ?_
  · -- the interior
    have e1 : {x : ℂ | sn x ≤ 1} = (⋃ n : ℕ, {x : ℂ | sn x ≤ 1 - 1 / ((n : ℝ) + 1)}) ∪ {x | sn x = 1} := by
      ext x; simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_iUnion]
      constructor
      · intro h
        rcases h.eq_or_lt with h | h
        · exact Or.inr h
        · obtain ⟨n, hn⟩ := (hlim.eventually_lt_const (sub_pos.2 h)).exists
          exact Or.inl ⟨n, by linarith⟩
      · rintro (⟨n, h⟩ | h)
        · have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          linarith
        · exact h.le
    rw [e1]; refine (measure_union_le _ _).trans ?_
    rw [h0, add_zero]
    have hmono : Monotone fun n : ℕ => {x : ℂ | sn x ≤ 1 - 1 / ((n : ℝ) + 1)} := fun n m h x hx => by
      have := hanti h; simp only [Set.mem_setOf_eq] at *; linarith
    rw [hmono.measure_iUnion]
    exact iSup_le fun n => (conv (b := 0) (hfin μ _)).2 (dn n)
  · have e2 : {x : ℂ | sn x ≤ 1} = ⋂ n : ℕ, {x : ℂ | sn x ≤ 1 + 1 / ((n : ℝ) + 1)} := by
      ext x; simp only [Set.mem_setOf_eq, Set.mem_iInter]
      constructor
      · intro h n; have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      · intro h
        have := hlim.const_sub (sn x); rw [sub_zero] at this
        exact le_of_tendsto' this fun n => by linarith [h n]
    have hanti2 : Antitone fun n : ℕ => {x : ℂ | sn x ≤ 1 + 1 / ((n : ℝ) + 1)} := fun n m h x hx => by
      have := hanti h; simp only [Set.mem_setOf_eq] at *; linarith
    rw [e2, hanti2.measure_iInter (fun n => (hm _).nullMeasurableSet) ⟨0, hfin μ _⟩]
    exact le_iInf fun n => (conv (b := 0) (hfin μ _)).1 (up n)

end Fences.LS

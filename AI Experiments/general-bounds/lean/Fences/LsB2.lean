import Fences.LsB1

/-! [Theorem 26.3] -/

namespace Fences.LS
open Filter Topology MeasureTheory ComplexConjugate
open Complex (I)

/-- a density that is given on sets gives the oscillating integrals -/
theorem dens_int {μ : Measure ℂ} [IsFiniteMeasure μ] {X : ℂ → ℝ} (hX : Measurable X) {E : ℂ → ℂ} (hE : Integrable E μ) {g : ℝ → ℂ} (hg : IntegrableOn g (Set.Ioi 0))
    (h : ∀ B : Set ℝ, MeasurableSet B → B ⊆ Set.Ioi 0 → ∫ x in {x : ℂ | X x ∈ B}, E x ∂μ = ∫ t in B, g t) (ω : ℝ) :
    ∫ x in {x : ℂ | X x ∈ Set.Ioi 0}, Complex.exp (-(ω * X x) * I) * E x ∂μ = ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-(ω * t) * I) * g t := by
  -- step functions
  let fl : ℕ → ℝ → ℝ := fun n t => (⌊(n + 1 : ℝ) * t⌋₊ : ℝ) / (n + 1)
  let e : ℝ → ℂ := fun t => Complex.exp (-(ω * t) * I)
  have hec : Continuous e := by simp only [e]; fun_prop
  have hen : ∀ t, ‖e t‖ = 1 := fun t => by
    simp only [e]; rw [show (-(ω * t) * I : ℂ) = ((-(ω * t) : ℝ) : ℂ) * I by push_cast; ring]; exact Complex.norm_exp_ofReal_mul_I _
  have hfm : ∀ n, Measurable (fl n) := fun n => by
    simp only [fl]; exact ((measurable_from_top (f := fun m : ℕ => (m : ℝ))).comp (Nat.measurable_floor.comp (measurable_const.mul measurable_id))).div_const _
  have hfl : ∀ t, 0 ≤ t → Tendsto (fun n => fl n t) atTop (𝓝 t) := fun t ht => by
    have a1 : Tendsto (fun n : ℕ => t - 1 / ((n : ℝ) + 1)) atTop (𝓝 t) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub t
      rwa [sub_zero] at this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le a1 tendsto_const_nhds (fun n => ?_) fun n => ?_
    · have hn : (0 : ℝ) < n + 1 := by positivity
      simp only [fl]; rw [le_div_iff₀ hn, sub_mul, one_div, inv_mul_cancel₀ hn.ne']
      have := (Nat.lt_floor_add_one ((n + 1 : ℝ) * t)).le; linarith
    · have hn : (0 : ℝ) < n + 1 := by positivity
      simp only [fl]; rw [div_le_iff₀ hn]
      have := Nat.floor_le (show 0 ≤ (n + 1 : ℝ) * t by positivity); linarith
  -- equality for step functions
  have key : ∀ n, ∫ x in {x : ℂ | X x ∈ Set.Ioi 0}, e (fl n (X x)) * E x ∂μ = ∫ t in Set.Ioi (0 : ℝ), e (fl n t) * g t := by
    intro n
    let B : ℕ → Set ℝ := fun j => Set.Ioi 0 ∩ {t | ⌊(n + 1 : ℝ) * t⌋₊ = j}
    have hB : ∀ j, MeasurableSet (B j) := fun j =>
      measurableSet_Ioi.inter ((Nat.measurable_floor.comp (measurable_const.mul measurable_id)) (measurableSet_singleton j))
    have hd : Pairwise (Function.onFun Disjoint B) := fun i j hij => Set.disjoint_left.2 fun t h1 h2 => hij (h1.2.symm.trans h2.2)
    have hU : ⋃ j, B j = Set.Ioi 0 := by
      ext t; simp only [Set.mem_iUnion]; exact ⟨fun ⟨j, hj⟩ => hj.1, fun ht => ⟨_, ht, rfl⟩⟩
    have hU' : {x : ℂ | X x ∈ Set.Ioi 0} = ⋃ j, {x : ℂ | X x ∈ B j} := by rw [← hU]; ext x; simp
    have hd' : Pairwise (Function.onFun Disjoint fun j => {x : ℂ | X x ∈ B j}) := fun i j hij => Set.disjoint_left.2 fun x h1 h2 => Set.disjoint_left.1 (hd hij) h1 h2
    have i1 : Integrable (fun x => e (fl n (X x)) * E x) μ := hE.bdd_mul (hec.measurable.comp ((hfm n).comp hX)).aestronglyMeasurable (Eventually.of_forall fun x => (hen _).le)
    have i2 : IntegrableOn (fun t => e (fl n t) * g t) (Set.Ioi 0) := Integrable.bdd_mul hg (hec.measurable.comp (hfm n)).aestronglyMeasurable (Eventually.of_forall fun x => (hen _).le)
    have s1 := hasSum_integral_iUnion (μ := μ) (f := fun x => e (fl n (X x)) * E x) (s := fun j => {x : ℂ | X x ∈ B j}) (fun j => hX (hB j)) hd' (by rw [← hU']; exact i1.integrableOn)
    have s2 := hasSum_integral_iUnion (μ := volume) (f := fun t => e (fl n t) * g t) (s := B) hB hd (by rw [hU]; exact i2)
    rw [← hU'] at s1; rw [hU] at s2
    refine s1.unique ?_
    convert s2 using 2 with j
    have c1 : ∀ t ∈ B j, e (fl n t) = e ((j : ℝ) / (n + 1)) := fun t ht => by simp only [fl]; rw [ht.2]
    have t1 : ∫ x in {x : ℂ | X x ∈ B j}, e (fl n (X x)) * E x ∂μ = ∫ x in {x : ℂ | X x ∈ B j}, e ((j : ℝ) / (n + 1)) * E x ∂μ :=
      setIntegral_congr_fun (hX (hB j)) fun x hx => congrArg (· * E x) (c1 (X x) hx)
    have t2 : ∫ t in B j, e (fl n t) * g t = ∫ t in B j, e ((j : ℝ) / (n + 1)) * g t := setIntegral_congr_fun (hB j) fun t ht => congrArg (· * g t) (c1 t ht)
    rw [t1, t2, integral_const_mul, integral_const_mul, h _ (hB j) Set.inter_subset_left]
  have l1 : Tendsto (fun n => ∫ x in {x : ℂ | X x ∈ Set.Ioi 0}, e (fl n (X x)) * E x ∂μ) atTop (𝓝 (∫ x in {x : ℂ | X x ∈ Set.Ioi 0}, e (X x) * E x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖E x‖) (fun n => ?_) hE.norm.integrableOn (fun n => Eventually.of_forall fun x => by rw [norm_mul, hen, one_mul]) ?_
    · exact ((hec.measurable.comp ((hfm n).comp hX)).aestronglyMeasurable).mul hE.aestronglyMeasurable.restrict
    · refine (ae_restrict_iff' (hX measurableSet_Ioi)).2 (Eventually.of_forall fun x hx => ?_)
      exact ((hec.tendsto _).comp (hfl _ (le_of_lt hx))).mul_const _
  have l2 : Tendsto (fun n => ∫ t in Set.Ioi (0 : ℝ), e (fl n t) * g t) atTop (𝓝 (∫ t in Set.Ioi (0 : ℝ), e t * g t)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖g x‖) (fun n => ?_) hg.norm (fun n => Eventually.of_forall fun x => by rw [norm_mul, hen, one_mul]) ?_
    · exact ((hec.measurable.comp (hfm n)).aestronglyMeasurable).mul hg.aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx => ?_)
      exact ((hec.tendsto _).comp (hfl _ (le_of_lt hx))).mul_const _
  simp only [key] at l1
  exact tendsto_nhds_unique l1 l2

/-! ### the reflection that changes the sign of the coordinate along `n` -/

noncomputable def flip (b : Bool) (x : ℂ) : ℂ := if b then I * conj x else -conj x

theorem flip_ip (b : Bool) (x : ℂ) : ip (flip b x) (fn b) = -ip x (fn b) ∧ ip (flip b x) (fe b) = ip x (fe b) := by
  cases b
  · simp [flip, fn, fe, ip]
  · have hs : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
    simp only [flip, fn, fe, ip, ite_true, Complex.div_ofReal_re, Complex.div_ofReal_im]
    constructor <;> (simp; field_simp; try ring)

theorem flip_cont (b : Bool) : Continuous (flip b) := by
  cases b
  · exact Complex.continuous_conj.neg
  · exact (continuous_const (y := I)).mul Complex.continuous_conj

theorem flip_map {μ : Measure ℂ} (h1 : μ.map (I * ·) = μ) (h2 : μ.map conj = μ) (b : Bool) : μ.map (flip b) = μ := by
  have mc := Complex.continuous_conj.measurable
  have mi : Measurable (I * · : ℂ → ℂ) := by fun_prop
  cases b
  · have : flip false = (I * ·) ∘ (I * ·) ∘ conj := by
      funext x; simp only [flip, Function.comp]; rw [← mul_assoc, Complex.I_mul_I]; simp
    rw [this, ← Measure.map_map mi (mi.comp mc), ← Measure.map_map mi mc, h2, h1, h1]
  · have : flip true = (I * ·) ∘ conj := by funext x; simp [flip]
    rw [this, ← Measure.map_map mi mc, h2, h1]

theorem ip_add_smul (k w : ℝ) (n e x : ℂ) : ip (k * (w * n + e)) x = k * w * ip x n + k * ip x e := by simp [ip]; ring

/-- the Fourier transform as a sum of two one-sided integrals -/
theorem FT_split {μ : Measure ℂ} [IsFiniteMeasure μ] (h1 : μ.map (I * ·) = μ) (h2 : μ.map conj = μ) (b : Bool) (k w : ℝ) {g : ℝ → ℂ} (hg : IntegrableOn g (Set.Ioi 0))
    (h : ∀ B : Set ℝ, MeasurableSet B → B ⊆ Set.Ioi 0 → ∫ x in {x : ℂ | ip x (fn b) ∈ B}, Complex.exp (-(I * (k * ip x (fe b)))) ∂μ = ∫ t in B, g t)
    (h0 : ∫ x in {x : ℂ | ip x (fn b) = 0}, Complex.exp (-(I * (k * ip x (fe b)))) ∂μ = 0) :
    FT μ (k * (w * fn b + fe b)) = (∫ t in Set.Ioi (0 : ℝ), Complex.exp (-(((k * w : ℝ) : ℂ) * t) * I) * g t) + ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-(((-(k * w) : ℝ) : ℂ) * t) * I) * g t := by
  let X : ℂ → ℝ := fun x => ip x (fn b)
  have hXc : Continuous X := by simp only [X, ip]; fun_prop
  let E : ℂ → ℂ := fun x => Complex.exp (-(I * (k * ip x (fe b))))
  have hEc : Continuous E := by simp only [E, ip]; fun_prop
  have hEn : ∀ x, ‖E x‖ = 1 := fun x => by
    simp only [E]; rw [show (-(I * (k * ip x (fe b))) : ℂ) = ((-(k * ip x (fe b)) : ℝ) : ℂ) * I by push_cast; ring]; exact Complex.norm_exp_ofReal_mul_I _
  have hE : Integrable E μ := (integrable_const (1 : ℝ)).mono' hEc.aestronglyMeasurable (Eventually.of_forall fun x => (hEn x).le)
  let e : ℝ → ℝ → ℂ := fun ω t => Complex.exp (-(ω * t) * I)
  have hen : ∀ ω t, ‖e ω t‖ = 1 := fun ω t => by
    simp only [e]; rw [show (-(ω * t) * I : ℂ) = ((-(ω * t) : ℝ) : ℂ) * I by push_cast; ring]; exact Complex.norm_exp_ofReal_mul_I _
  have hec : ∀ ω, Continuous fun x => e ω (X x) := fun ω => by simp only [e]; fun_prop
  have hi : ∀ ω, Integrable (fun x => e ω (X x) * E x) μ := fun ω => hE.bdd_mul (hec ω).aestronglyMeasurable (Eventually.of_forall fun x => (hen _ _).le)
  have d1 := dens_int hXc.measurable hE hg h (k * w)
  have d2 := dens_int hXc.measurable hE hg h (-(k * w))
  have eF : FT μ (k * (w * fn b + fe b)) = ∫ x, e (k * w) (X x) * E x ∂μ := by
    unfold FT; refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [e, E, X]; rw [ip_add_smul, ← Complex.exp_add]; congr 1; push_cast; ring
  -- the three parts
  have mP : MeasurableSet {x : ℂ | X x ∈ Set.Ioi 0} := hXc.measurable measurableSet_Ioi
  have mN : MeasurableSet {x : ℂ | X x ∈ Set.Iio 0} := hXc.measurable measurableSet_Iio
  have mZ : MeasurableSet {x : ℂ | X x = 0} := hXc.measurable (measurableSet_singleton 0)
  have s1 := integral_add_compl mP (hi (k * w))
  have hcomp : {x : ℂ | X x ∈ Set.Ioi 0}ᶜ = {x : ℂ | X x = 0} ∪ {x : ℂ | X x ∈ Set.Iio 0} := by
    ext x
    show ¬ (0 < X x) ↔ (X x = 0 ∨ X x < 0)
    rw [not_lt, le_iff_eq_or_lt]
  have s2 : ∫ x in {x : ℂ | X x ∈ Set.Ioi 0}ᶜ, e (k * w) (X x) * E x ∂μ = ∫ x in {x : ℂ | X x ∈ Set.Iio 0}, e (k * w) (X x) * E x ∂μ := by
    rw [hcomp, setIntegral_union (Set.disjoint_left.2 fun x a1 a2 => by
      have a1 : X x = 0 := a1
      have a2 : X x < 0 := a2
      linarith) mN (hi _).integrableOn (hi _).integrableOn]
    have : ∫ x in {x : ℂ | X x = 0}, e (k * w) (X x) * E x ∂μ = 0 := by
      rw [← h0]; refine setIntegral_congr_fun mZ fun x hx => ?_
      have hx : X x = 0 := hx
      simp only [e, E, hx]; simp
    rw [this, zero_add]
  have s3 : ∫ x in {x : ℂ | X x ∈ Set.Iio 0}, e (k * w) (X x) * E x ∂μ = ∫ x in {x : ℂ | X x ∈ Set.Ioi 0}, e (-(k * w)) (X x) * E x ∂μ := by
    conv_lhs => rw [← flip_map h1 h2 b]
    rw [setIntegral_map (f := fun x => e (k * w) (X x) * E x) mN (Continuous.aestronglyMeasurable ((hec _).mul hEc)) (flip_cont b).measurable.aemeasurable]
    have : flip b ⁻¹' {x : ℂ | X x ∈ Set.Iio 0} = {x : ℂ | X x ∈ Set.Ioi 0} := by
      ext x
      show X (flip b x) < 0 ↔ 0 < X x
      simp only [X, (flip_ip b x).1]; exact neg_lt_zero
    rw [this]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [e, E, X, (flip_ip b x).1, (flip_ip b x).2]
    congr 2; push_cast; ring
  rw [eF, ← s1, s2, s3, ← d1, ← d2]

end Fences.LS

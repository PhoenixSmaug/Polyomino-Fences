import Fences.LsP10

/-! [Theorem 25.1]: the lattice measures satisfy the hypotheses -/

namespace Fences.LS
open Filter Topology MeasureTheory Finset ComplexConjugate GS
open Complex (I)
open scoped ENNReal

variable {g : Cell → ℝ}

theorem RP.smul (h : RP g) {a : ℝ} (ha : 0 ≤ a) : RP fun x => g x * a := fun S c => by
  obtain ⟨h1, h2, h3⟩ := h S c
  have key : ∀ K : Cell → Cell → ℝ, ∑ x ∈ S, ∑ y ∈ S, c x * c y * (K x y * a) = (∑ x ∈ S, ∑ y ∈ S, c x * c y * K x y) * a := fun K => by
    rw [sum_mul]; refine sum_congr rfl fun x _ => ?_
    rw [sum_mul]; exact sum_congr rfl fun y _ => by ring
  refine ⟨?_, fun hS => ?_, fun hS => ?_⟩
  · rw [key fun x y => g (x - y)]; exact mul_nonneg h1 ha
  · rw [key fun x y => g (x - (-y.1, y.2))]; exact mul_nonneg (h2 hS) ha
  · rw [key fun x y => g (x - (y.2, y.1))]; exact mul_nonneg (h3 hS) ha

theorem chi_pos (h : RP g) (hD : D4l g) (hg : ∀ x, 0 ≤ g x) (hne : ∃ x, g x ≠ 0) (R : ℕ) : 0 < chiR g R := by
  obtain ⟨x, hx⟩ := hne
  have h0 : 0 < g 0 := lt_of_lt_of_le (abs_pos.2 hx) (g_le_zero h hD x)
  refine lt_of_lt_of_le h0 (single_le_sum (f := g) (fun y _ => hg y) ?_)
  rw [mem_product, mem_Icc, mem_Icc]; simp

/-- the lattice measure of a set -/
theorem lm_set (w : Cell → ℝ) (R : ℝ) {E : Set ℂ} (hE : MeasurableSet E) (S : Finset Cell) (hS : ∀ x, pt x / R ∈ E ↔ x ∈ S) (hw : ∀ x, 0 ≤ w x) : lm w R E = ENNReal.ofReal (∑ x ∈ S, w x) := by
  unfold lm; rw [Measure.sum_apply _ hE, tsum_eq_sum (s := S) fun x hx => ?_, ENNReal.ofReal_sum_of_nonneg fun x _ => hw x]
  · refine sum_congr rfl fun x hx => ?_
    rw [Measure.smul_apply, Measure.dirac_apply_of_mem ((hS x).2 hx), smul_eq_mul, mul_one]
  · rw [Measure.smul_apply, Measure.dirac_apply' _ hE, Set.indicator_of_notMem fun h => hx ((hS x).1 h), smul_zero]

theorem pt_div (x : Cell) (R : ℝ) : (pt x / R).re = x.1 / R ∧ (pt x / R).im = x.2 / R := by simp [pt, Complex.div_ofReal_re, Complex.div_ofReal_im]

theorem lm_box {w : Cell → ℝ} (hw : ∀ x, 0 ≤ w x) {R : ℕ} (hR : 1 ≤ R) (n : ℤ × ℤ) : lm w R (Bx n) = ENNReal.ofReal (∑ x ∈ Win R n, w x) := by
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have hm : MeasurableSet (Bx n) := (measurableSet_le (f := fun x : ℂ => |x.re - n.1|) (by fun_prop) measurable_const).inter (measurableSet_le (f := fun x : ℂ => |x.im - n.2|) (by fun_prop) measurable_const)
  refine lm_set w R hm _ (fun x => ?_) hw
  rw [mem_Win]; unfold Bx; rw [Set.mem_setOf_eq, (pt_div x R).1, (pt_div x R).2]
  have key : ∀ a k : ℤ, |(a : ℝ) / R - k| ≤ 1 / 2 ↔ 2 * |a - R * k| ≤ R := fun a k => by
    have e : (a : ℝ) / R - k = ((a - R * k : ℤ) : ℝ) / R := by push_cast; field_simp
    rw [e, abs_div, abs_of_pos hR0, div_le_div_iff₀ hR0 two_pos, ← Int.cast_abs, one_mul]
    constructor
    · intro h; have : ((|a - R * k| * 2 : ℤ) : ℝ) ≤ ((R : ℤ) : ℝ) := by push_cast at h ⊢; exact h
      have := Int.cast_le.1 this; linarith
    · intro h; have : ((2 * |a - R * k| : ℤ) : ℝ) ≤ ((R : ℤ) : ℝ) := by exact_mod_cast h
      push_cast at this ⊢; linarith
  exact and_congr (key _ _) (key _ _)

theorem lm_square {R : ℕ} (hR : 1 ≤ R) (hg : ∀ x, 0 ≤ g x) (hχ : 0 < chiR g R) : lm (fun x => g x / chiR g R) R {x | sn x ≤ 1} = 1 := by
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  rw [lm_set _ R (measurableSet_le sn_cont.measurable measurable_const) (Icc (-(R : ℤ)) R ×ˢ Icc (-(R : ℤ)) R) (fun x => ?_) fun x => div_nonneg (hg x) hχ.le, ← sum_div]
  · change ENNReal.ofReal (chiR g R / chiR g R) = 1; rw [div_self hχ.ne', ENNReal.ofReal_one]
  · rw [← sq_eq, Set.mem_setOf_eq, (pt_div x R).1, (pt_div x R).2, mem_product, mem_Icc, mem_Icc, ← abs_le, ← abs_le]
    have key : ∀ a : ℤ, |(a : ℝ) / R| ≤ 1 ↔ |a| ≤ R := fun a => by
      rw [abs_div, abs_of_pos hR0, div_le_one hR0, ← Int.cast_abs]
      constructor
      · intro h; exact_mod_cast (show ((|a| : ℤ) : ℝ) ≤ ((R : ℤ) : ℝ) by push_cast at h ⊢; exact h)
      · intro h; have : ((|a| : ℤ) : ℝ) ≤ ((R : ℤ) : ℝ) := by exact_mod_cast h
        push_cast at this ⊢; exact this
    exact and_congr (key _) (key _)

/-- moderate growth for both, the damped and the undamped measures -/
theorem lm_wb (C₁ : ℝ) (hbox : ∀ (ν : Measure ℂ) (A : ℝ), 0 ≤ A → (∀ n, ν (Bx n) ≤ ENNReal.ofReal A) → ∫⁻ x, ENNReal.ofReal (wQ x) ∂ν ≤ ENNReal.ofReal (C₁ * A))
    {w : Cell → ℝ} (h0 : ∀ x, 0 ≤ w x) (he : ∀ x, w (-x) = w x) (hp : ∀ S : Finset Cell, PosF S fun x y => w (x - y)) {R : ℕ} (hR : 1 ≤ R) (hχ : chiR w R ≤ 1) : WB (C₁ * 4) (lm w R) := by
  refine hbox _ 4 (by norm_num) fun n => ?_
  rw [lm_box h0 hR n]
  exact ENNReal.ofReal_le_ofReal ((box_mass h0 he hp hR n).trans (by linarith))

/-- the damping parameter -/
noncomputable def rr (R : ℕ) : ℝ := Real.exp (-(1 / (R : ℝ) ^ 2))
theorem rr_mem {R : ℕ} (hR : 1 ≤ R) : 0 < rr R ∧ rr R < 1 := by
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  have h1 : 0 < 1 / (R : ℝ) ^ 2 := by positivity
  refine ⟨Real.exp_pos _, ?_⟩
  have h2 : rr R < Real.exp 0 := Real.exp_lt_exp.2 (by linarith)
  rwa [Real.exp_zero] at h2

/-- the integral of a function with compact support -/
theorem lm_cs {w : Cell → ℝ} (hw : ∀ x, 0 ≤ w x) {R : ℕ} (hR : 1 ≤ R) {f : ℂ → ℝ} (hfs : HasCompactSupport f) : (Summable fun x => w x * f (pt x / R)) ∧ ∫ x, f x ∂lm w R = ∑' x, w x * f (pt x / R) := by
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  obtain ⟨M, hM⟩ := hfs.isBounded.exists_norm_le
  have hfin : ∀ x : Cell, x ∉ Icc (-(⌈M * R⌉ : ℤ)) ⌈M * R⌉ ×ˢ Icc (-(⌈M * R⌉ : ℤ)) ⌈M * R⌉ → f (pt x / R) = 0 := fun x hx => by
    by_contra h
    have h1 := hM _ (subset_tsupport f h)
    refine hx ?_
    have a1 := (Complex.abs_re_le_norm (pt x / R)).trans h1; have a2 := (Complex.abs_im_le_norm (pt x / R)).trans h1
    have p1 := (pt_div x (R : ℝ)).1; have p2 := (pt_div x (R : ℝ)).2
    rw [Complex.ofReal_natCast] at p1 p2
    rw [p1, abs_div, abs_of_pos hR0, div_le_iff₀ hR0, ← Int.cast_abs] at a1
    rw [p2, abs_div, abs_of_pos hR0, div_le_iff₀ hR0, ← Int.cast_abs] at a2
    rw [mem_product, mem_Icc, mem_Icc, ← abs_le, ← abs_le]
    exact ⟨by exact_mod_cast a1.trans (Int.le_ceil _), by exact_mod_cast a2.trans (Int.le_ceil _)⟩
  have hs1 : Summable fun x => w x * f (pt x / R) := summable_of_ne_finset_zero (s := Icc (-(⌈M * R⌉ : ℤ)) ⌈M * R⌉ ×ˢ Icc (-(⌈M * R⌉ : ℤ)) ⌈M * R⌉) fun x hx => by rw [hfin x hx, mul_zero]
  have hs2 : Summable fun x => w x * ‖f (pt x / (R : ℝ))‖ := summable_of_ne_finset_zero (s := Icc (-(⌈M * R⌉ : ℤ)) ⌈M * R⌉ ×ˢ Icc (-(⌈M * R⌉ : ℤ)) ⌈M * R⌉) fun x hx => by
    have := hfin x hx; rw [Complex.ofReal_natCast, this, norm_zero, mul_zero]
  refine ⟨hs1, ?_⟩
  have := (lm_int hw (R : ℝ) (f := f) hs2).2.tsum_eq
  rw [← this]; simp [smul_eq_mul]

/-- the damped measures have the same vague limit -/
theorem damp_vague (hg : ∀ x, 0 ≤ g x) {χ : ℕ → ℝ} (hχ : ∀ i, 0 < χ i) {R : ℕ → ℕ} (hR : ∀ i, 1 ≤ R i) (hRl : Tendsto R atTop atTop) {μ : Measure ℂ} (hv : Vague (fun i => lm (fun x => g x / χ i) (R i)) μ) (b : Bool) :
    Vague (fun i => lm (dG b (rr (R i)) fun x => g x / χ i) (R i)) μ := by
  intro f hf hfs
  have hw : ∀ i x, 0 ≤ g x / χ i := fun i x => div_nonneg (hg x) (hχ i).le
  have h1 := hv f hf hfs
  have h2 := hv (fun x => |f x|) hf.abs hfs.norm
  obtain ⟨M, hM⟩ := hfs.isBounded.exists_norm_le
  have hM' : ∀ y, f y ≠ 0 → ‖y‖ ≤ max M 0 := fun y hy => (hM y (subset_tsupport f hy)).trans (le_max_left _ _)
  set M' := max M 0
  have hM0 : 0 ≤ M' := le_max_right _ _
  have hd : Tendsto (fun i => ∫ x, f x ∂lm (fun x => g x / χ i) (R i) - ∫ x, f x ∂lm (dG b (rr (R i)) fun x => g x / χ i) (R i)) atTop (𝓝 0) := by
    have h3 : Tendsto (fun i => 4 * M' / (R i : ℝ) * ∫ x, |f x| ∂lm (fun x => g x / χ i) (R i)) atTop (𝓝 0) := by
      have h4 : Tendsto (fun i => 4 * M' / (R i : ℝ)) atTop (𝓝 0) := (tendsto_const_div_atTop_nhds_zero_nat (4 * M')).comp hRl
      have := h4.mul h2; rwa [zero_mul] at this
    refine squeeze_zero_norm (fun i => ?_) h3
    have hR0 : (0 : ℝ) < R i := by exact_mod_cast hR i
    obtain ⟨r0, r1⟩ := rr_mem (hR i)
    have hdn := dG_nn (hw i) r0 b
    obtain ⟨s1, e1⟩ := lm_cs (hw i) (hR i) hfs
    obtain ⟨s2, e2⟩ := lm_cs hdn (hR i) hfs
    obtain ⟨s3, e3⟩ := lm_cs (hw i) (hR i) (f := fun x => |f x|) hfs.norm
    have key : ∀ x : Cell, ‖(g x / χ i) * f (pt x / R i) - dG b (rr (R i)) (fun x => g x / χ i) x * f (pt x / R i)‖ ≤ 4 * M' / (R i : ℝ) * ((g x / χ i) * |f (pt x / R i)|) := fun x => by
      rw [← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      by_cases hx : f (pt x / R i) = 0
      · rw [hx]; simp
      · have hn := hM' _ hx
        have a1 := (Complex.abs_re_le_norm (pt x / (R i : ℝ))); have a2 := (Complex.abs_im_le_norm (pt x / (R i : ℝ)))
        rw [Complex.ofReal_natCast] at a1 a2
        have a1 := a1.trans hn; have a2 := a2.trans hn
        have p1 := (pt_div x (R i : ℝ)).1; have p2 := (pt_div x (R i : ℝ)).2
        rw [Complex.ofReal_natCast] at p1 p2
        rw [p1, abs_div, abs_of_pos hR0, div_le_iff₀ hR0] at a1
        rw [p2, abs_div, abs_of_pos hR0, div_le_iff₀ hR0] at a2
        set m := (fA b x).natAbs + (fB b x).natAbs with hm
        have hmb : (m : ℝ) ≤ 4 * M' * R i := by
          have h5 : ((m : ℤ) : ℝ) ≤ ((2 * (|x.1| + |x.2|) : ℤ) : ℝ) := by
            have : (m : ℤ) ≤ 2 * (|x.1| + |x.2|) := by
              rw [hm]; push_cast
              cases b <;> simp only [fA, fB, if_true, Bool.false_eq_true, if_false]
              · linarith [abs_nonneg x.1, abs_nonneg x.2]
              · linarith [abs_sub x.1 x.2, abs_add_le x.1 x.2]
            exact_mod_cast this
          push_cast at h5; linarith
        have h6 : 1 - rr (R i) ^ m ≤ 4 * M' / R i := by
          unfold rr; rw [← Real.exp_nat_mul]
          have := Real.add_one_le_exp ((m : ℝ) * -(1 / (R i : ℝ) ^ 2))
          have h7 : (m : ℝ) * (1 / (R i : ℝ) ^ 2) ≤ 4 * M' / R i := by
            calc _ ≤ 4 * M' * R i * (1 / (R i : ℝ) ^ 2) := by gcongr
              _ = _ := by field_simp
          linarith
        have h8 : rr (R i) ^ m ≤ 1 := pow_le_one₀ r0.le r1.le
        have e : g x / χ i - dG b (rr (R i)) (fun x => g x / χ i) x = g x / χ i * (1 - rr (R i) ^ m) := by unfold dG; ring
        rw [e, abs_of_nonneg (mul_nonneg (hw i x) (by linarith))]
        calc _ ≤ g x / χ i * (4 * M' / R i) * |f (pt x / R i)| := by have := hw i x; gcongr
          _ = _ := by ring
    rw [e1, e2, e3, ← s1.tsum_sub s2, ← tsum_mul_left]
    exact tsum_of_norm_bounded (s3.mul_left _).hasSum key
  have := h1.sub hd
  rw [sub_zero] at this
  exact this.congr fun i => by ring

theorem Fk_nn {H : ℤ × ℤ → ℝ} (hH : Ker H) (w k : ℝ) : 0 ≤ Fk H w k := by
  obtain ⟨ρ, -, hl, hF⟩ := hH.rep k
  rw [hF]
  refine integral_nonneg_of_ae (hl.mono fun l hl => div_nonneg (by nlinarith [hl.1, hl.2]) ?_)
  have h1 := Real.cos_le_one w; have h2 := Real.neg_one_le_cos w
  rcases le_total 0 l with h | h
  · have : 0 ≤ l * (2 - 2 * Real.cos w) := mul_nonneg h (by linarith)
    positivity
  · nlinarith [sq_nonneg (1 + l)]

theorem rp_statement : RPStatement := by
  intro g hg hne hD hRP
  have hχ : ∀ R, 0 < chiR g R := chi_pos hRP hD hg hne
  obtain ⟨C₁, hC₁, hbox⟩ := box_sum
  -- the normalised functions
  have n1 : ∀ R x, 0 ≤ g x / chiR g R := fun R x => div_nonneg (hg x) (hχ R).le
  have n2 : ∀ R, RP fun x => g x / chiR g R := fun R => by have := hRP.smul (a := (chiR g R)⁻¹) (inv_nonneg.2 (hχ R).le); simpa only [div_eq_mul_inv] using this
  have n3 : ∀ R, D4l fun x => g x / chiR g R := fun R x => ⟨by simp only [(hD x).1], by simp only [(hD x).2]⟩
  have n4 : ∀ R, chiR (fun x => g x / chiR g R) R = 1 := fun R => by unfold chiR; rw [← sum_div]; exact div_self (hχ R).ne'
  have hwb : ∀ R, 1 ≤ R → WB (C₁ * 4) (lm (fun x => g x / chiR g R) R) := fun R hR => lm_wb C₁ hbox (n1 R) (n3 R).neg (fun S => (n2 R).p1 S) hR (n4 R).le
  have ev : ∀ R : ℕ → ℕ, Tendsto R atTop atTop → ∃ i₀, ∀ i ≥ i₀, 1 ≤ R i := fun R hR => eventually_atTop.1 (hR.eventually_ge_atTop 1)
  constructor
  · intro R hR
    obtain ⟨i₀, hi₀⟩ := ev R hR
    obtain ⟨φ, hφ, μ, hμ, hv⟩ := vague_compact (A := C₁ * 4) (ν := fun i => lm (fun x => g x / chiR g (R (i + i₀))) (R (i + i₀))) (by positivity) (fun i => hwb _ (hi₀ _ (by omega))) fun i => by
      rw [sq_eq]; exact (lm_square (hi₀ _ (by omega)) hg (hχ _)).ge
    exact ⟨fun i => φ i + i₀, fun a b hab => by simpa using hφ hab, μ, hμ, hv⟩
  · intro R μ hR hμ hv
    obtain ⟨i₀, hi₀⟩ := ev R hR
    set Q : ℕ → ℕ := fun i => R (i + i₀) with hQ
    have hQ1 : ∀ i, 1 ≤ Q i := fun i => hi₀ _ (by omega)
    have hQl : Tendsto Q atTop atTop := hR.comp (tendsto_add_atTop_nat i₀)
    have hv' : Vague (fun i => lm (fun x => g x / chiR g (Q i)) (Q i)) μ := fun f a b => (hv f a b).comp (tendsto_add_atTop_nat i₀)
    -- the data
    set w : Bool → ℕ → Cell → ℝ := fun b i => dG b (rr (Q i)) fun x => g x / chiR g (Q i) with hw
    have w0 : ∀ b i x, 0 ≤ w b i x := fun b i => dG_nn (n1 _) (rr_mem (hQ1 i)).1 b
    have ws : ∀ b i, Summable (w b i) := fun b i => dG_sum (n2 _) (n3 _) (n1 _) (rr_mem (hQ1 i)).1 (rr_mem (hQ1 i)).2 b
    have wD : ∀ b i, D4l (w b i) := fun b i => dG_D4 (n3 _) b
    have wK : ∀ b i, Ker (Hk b (w b i)) := fun b i => Hk_ker (n2 _) (n3 _) (n1 _) (rr_mem (hQ1 i)).1 (rr_mem (hQ1 i)).2 b
    set ν : Bool → ℕ → Measure ℂ := fun b i => lm (w b i) (Q i : ℝ) with hν
    have hfr : ∀ b i (x y : ℝ), FT (ν b i) (x * fn b + y * fe b) = (Fk (Hk b (w b i)) (sc b / Q i * x) (sc b / Q i * y) : ℝ) := fun b i x y => FT_frame (w0 b i) (ws b i) (wD b i) _ b x y
    have hreal : ∀ b i p, FT (ν b i) p = ((FT (ν b i) p).re : ℂ) := fun b i p => by rw [cwk b p, hfr, Complex.ofReal_re]
    have hfin : ∀ b i, IsFiniteMeasure (ν b i) := fun b i => ⟨by
      simp only [hν, lm]; rw [Measure.sum_apply _ MeasurableSet.univ]
      simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_tsum_of_nonneg (w0 b i) (ws b i)]; exact ENNReal.ofReal_lt_top⟩
    have hs : SeqD ν (fun b i p => (FT (ν b i) p).re) (fun b i => sc b / Q i) μ (C₁ * 4) := {
      lf := hμ
      A0 := by positivity
      fin := hfin
      wb := fun b i => lm_wb C₁ hbox (w0 b i) (wD b i).neg (fun S => dG_p1 (n2 _) (rr_mem (hQ1 i)).1 (rr_mem (hQ1 i)).2.le b S) (hQ1 i) (by
        rw [← n4 (Q i)]; exact sum_le_sum fun x _ => dG_le (n1 _) (rr_mem (hQ1 i)).1 (rr_mem (hQ1 i)).2.le b x)
      vag := fun b => damp_vague hg (fun i => hχ _) hQ1 hQl hv' b
      nn := fun b i p => by rw [cwk b p, hfr, Complex.ofReal_re]; exact Fk_nn (wK b i) _ _
      ft := hreal
      d4 := fun b i p => by
        have h1 := lm_D4 (wD b i) (Q i : ℝ)
        have h2 := D4_FT h1.1 h1.2 p
        exact ⟨congrArg Complex.re h2.1, congrArg Complex.re h2.2⟩
      s0 := fun b i => div_pos (sc_pos b) (by exact_mod_cast hQ1 i)
      sl := fun b => (tendsto_const_div_atTop_nhds_zero_nat (sc b)).comp hQl
      fr := fun b i => ⟨_, wK b i, fun x y => by rw [hfr, Complex.ofReal_re]⟩ }
    have hrot : ∀ c : ℂ, ‖c‖ = 1 → μ.map (c * ·) = μ := fun c hc => hs.rotM ⟨c, by simpa [Submonoid.unitSphere] using hc⟩
    refine ⟨⟨hrot, ?_⟩, ?_⟩
    · haveI := lf_map (μ := μ) (f := fun x => conj x) Complex.continuous_conj.measurable fun x => by simp
      refine smooth_ext fun f hf hfs => ?_
      have hcm : Measurable fun x : ℂ => conj x := Complex.continuous_conj.measurable
      rw [integral_map hcm.aemeasurable hf.continuous.aestronglyMeasurable]
      have v1 := hv' f hf.continuous hfs
      have v2 := hv' (fun x => f (conj x)) (hf.continuous.comp Complex.continuous_conj) (hfs.comp_homeomorph Complex.conjLIE.toHomeomorph)
      refine tendsto_nhds_unique (v2.congr fun i => ?_) v1
      have h1 := (lm_D4 (n3 (Q i)) (Q i : ℝ)).2
      change _ = ∫ x, f x ∂lm (fun x => g x / chiR g (Q i)) (Q i : ℝ)
      conv_rhs => rw [← h1]
      exact (integral_map hcm.aemeasurable hf.continuous.aestronglyMeasurable).symm
    · rw [sq_eq]
      refine sq_mass (ν := fun i => lm (fun x => g x / chiR g (Q i)) (Q i)) (fun i => Or.inr ?_) hv' (fun i => lm_square (hQ1 i) hg (hχ _)) (bdry_null hrot)
      -- local finiteness of the lattice measures
      have h1 := (hwb (Q i) (hQ1 i))
      refine ⟨fun x => ⟨Metric.ball x 1, Metric.ball_mem_nhds _ one_pos, ?_⟩⟩
      obtain ⟨m, hm, hmin⟩ := (isCompact_closedBall x 1).exists_isMinOn ⟨x, by simp⟩ wQ_cont.continuousOn
      have h2 := (h1.int (by positivity)).1.measure_ge_lt_top (wQ_pos m)
      exact (measure_mono fun y hy => hmin (Metric.ball_subset_closedBall hy)).trans_lt h2

end Fences.LS
#print axioms Fences.LS.rp_statement

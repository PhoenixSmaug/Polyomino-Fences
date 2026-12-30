import Fences.LsJ1

/-! Bounds for `D = V^{1/p}`; Minkowski's inequality; averages over rotations -/

namespace Fences.LS
open Filter Topology MeasureTheory Finset GS GE ComplexConjugate
open Complex (I)

noncomputable def DD (s η : ℝ) (T p : ℕ) (W : Set ℂ) (P : Finset Cell) (o : Cell) : ℝ := VV s η T p W P o ^ (1 / (p : ℝ))

variable {s η : ℝ} {T p : ℕ} {P : Finset Cell} {o : Cell}

theorem VV_nn {W : Set ℂ} (hn : ∀ v, 0 ≤ hW W v) : 0 ≤ VV s η T p W P o := by
  unfold VV; refine integral_nonneg fun x => integral_nonneg fun y => ?_
  have := chi_nn T x; have := chi_nn T y; have := hit_nn (s := s) (η := η) (P := P) (o := o) x; have := hit_nn (s := s) (η := η) (P := P) (o := o) y; have := hn (x - y)
  simp only; positivity

theorem VV_up (hT : 1 ≤ T) {W : Set ℂ} (hc : Continuous (hW W)) (hn : ∀ v, 0 ≤ hW W v) {M : ℝ} (hM : 0 ≤ M) (h : ∀ x y, bh s η T P o x ≠ 0 → bh s η T P o y ≠ 0 → hW W (x - y) ≤ M) :
    VV s η T p W P o ≤ (4 * Real.pi * T ^ 2) ^ 2 * M ^ p := by
  rw [VV_eq2 hT hc]
  have h1 : ∫ z : ℂ × ℂ, bh s η T P o z.1 * bh s η T P o z.2 * hW W (z.1 - z.2) ^ p ≤ ∫ z : ℂ × ℂ, bh s η T P o z.1 * bh s η T P o z.2 * M ^ p := by
    refine integral_mono (bhF_int hT hc p) ((bb_int hT).mul_const _) fun z => ?_
    have b1 := bh_nn (s := s) (η := η) (T := T) (P := P) (o := o) z.1; have b2 := bh_nn (s := s) (η := η) (T := T) (P := P) (o := o) z.2
    simp only
    by_cases h1 : bh s η T P o z.1 = 0
    · rw [h1]; simp
    by_cases h2 : bh s η T P o z.2 = 0
    · rw [h2]; simp
    have := h _ _ h1 h2; have := hn (z.1 - z.2); gcongr
  refine h1.trans ?_
  rw [integral_mul_const, Measure.volume_eq_prod, integral_prod_mul]
  obtain ⟨-, h2⟩ := bh_int (s := s) (η := η) (P := P) (o := o) hT
  have h3 : 0 ≤ ∫ x, bh s η T P o x := integral_nonneg fun x => bh_nn x
  rw [sq]; gcongr

theorem VV_low (hT : 1 ≤ T) {W : Set ℂ} (hc : Continuous (hW W)) (hn : ∀ v, 0 ≤ hW W v) (hη : 0 ≤ η) {m : ℝ} (hm : 0 ≤ m) {x₀ y₀ : ℂ} (h1 : ∀ x, ‖x - x₀‖ ≤ η → bh s η T P o x = 1) (h2 : ∀ x, ‖x - y₀‖ ≤ η → bh s η T P o x = 1)
    (h : ∀ x y, ‖x - x₀‖ ≤ η → ‖y - y₀‖ ≤ η → m ≤ hW W (x - y)) : (Real.pi * η ^ 2) ^ 2 * m ^ p ≤ VV s η T p W P o := by
  rw [VV_eq2 hT hc]
  have hi : ∀ x₀ : ℂ, Integrable ((Metric.closedBall x₀ η).indicator (1 : ℂ → ℝ)) := fun x₀ => (integrable_indicator_iff measurableSet_closedBall).2 (integrableOn_const measure_closedBall_lt_top.ne)
  have hv : ∀ x₀ : ℂ, ∫ x, (Metric.closedBall x₀ η).indicator (1 : ℂ → ℝ) x = Real.pi * η ^ 2 := fun x₀ => by
    rw [integral_indicator_one measurableSet_closedBall]; have := area_ball x₀ hη; unfold area at this; exact this
  have e : (Real.pi * η ^ 2) ^ 2 * m ^ p = ∫ z : ℂ × ℂ, (Metric.closedBall x₀ η).indicator (1 : ℂ → ℝ) z.1 * (Metric.closedBall y₀ η).indicator (1 : ℂ → ℝ) z.2 * m ^ p := by
    rw [integral_mul_const, Measure.volume_eq_prod, integral_prod_mul, hv, hv]; ring
  rw [e]
  refine integral_mono (((hi x₀).mul_prod (hi y₀)).mul_const _) (bhF_int hT hc p) fun z => ?_
  simp only
  have b1 := bh_nn (s := s) (η := η) (T := T) (P := P) (o := o) z.1; have b2 := bh_nn (s := s) (η := η) (T := T) (P := P) (o := o) z.2
  have b3 := hn (z.1 - z.2)
  by_cases c1 : z.1 ∈ Metric.closedBall x₀ η
  · by_cases c2 : z.2 ∈ Metric.closedBall y₀ η
    · rw [Set.indicator_of_mem c1, Set.indicator_of_mem c2]
      rw [Metric.mem_closedBall, dist_eq_norm] at c1 c2
      rw [h1 _ c1, h2 _ c2]; simp only [Pi.one_apply, one_mul]
      exact pow_le_pow_left₀ hm (h _ _ c1 c2) _
    · rw [Set.indicator_of_notMem c2]; simp; positivity
  · rw [Set.indicator_of_notMem c1]; simp; positivity

theorem root_mul (hp : 1 ≤ p) {a m : ℝ} (ha : 0 ≤ a) (hm : 0 ≤ m) : (a * m ^ p) ^ (1 / (p : ℝ)) = a ^ (1 / (p : ℝ)) * m := by
  have : (p : ℝ) ≠ 0 := by positivity
  rw [Real.mul_rpow ha (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hm, mul_one_div_cancel this, Real.rpow_one]

/-- choice of `p` -/
theorem p_ex (T : ℕ) (hT : 1 ≤ T) {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) : ∃ p : ℕ, 1 ≤ p ∧ ((4 * Real.pi * (T : ℝ) ^ 2) ^ 2) ^ (1 / (p : ℝ)) ≤ 1 + ε ∧ 1 - ε ≤ ((Real.pi * η ^ 2) ^ 2) ^ (1 / (p : ℝ)) := by
  have hpi := Real.pi_pos
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have key : ∀ a : ℝ, 0 < a → Tendsto (fun p : ℕ => a ^ (1 / (p : ℝ))) atTop (𝓝 1) := fun a ha => by
    have := (Real.continuousAt_const_rpow (a := a) (b := 0) ha.ne').tendsto.comp tendsto_one_div_atTop_nhds_zero_nat
    rwa [Real.rpow_zero] at this
  obtain ⟨p, h1, h2, h3⟩ := (((key ((4 * Real.pi * (T : ℝ) ^ 2) ^ 2) (by positivity)).eventually_le_const (show 1 < 1 + ε by linarith)).and
    (((key ((Real.pi * η ^ 2) ^ 2) (by positivity)).eventually_const_le (show 1 - ε < 1 by linarith)).and (eventually_ge_atTop 1))).exists
  exact ⟨p, h3, h1, h2⟩

/-- the parameters -/
structure Par (ε η : ℝ) (T p : ℕ) : Prop where
  e0 : 0 < ε
  e1 : ε ≤ 1 / 30
  h0 : 0 < η
  h1 : η ≤ ε
  hT : 20 ≤ T
  hp : 1 ≤ p
  up : ((4 * Real.pi * (T : ℝ) ^ 2) ^ 2) ^ (1 / (p : ℝ)) ≤ 1 + ε
  low : 1 - ε ≤ ((Real.pi * η ^ 2) ^ 2) ^ (1 / (p : ℝ))

theorem hit_of {c : Cell} (hc : c ∈ P) {x : ℂ} (h : ‖pt c - (pt o + s * x)‖ ≤ η * s) : hit s η P o x = 1 := by unfold hit; rw [ite_eq_left ⟨c, hc, h⟩]
theorem of_bh {x : ℂ} (h : bh s η T P o x ≠ 0) : ∃ c ∈ P, ‖pt c - (pt o + s * x)‖ ≤ η * s := by
  by_contra hc; exact h (by unfold bh hit; rw [ite_eq_right hc, mul_zero])

/-- [(23.3)], upper bound -/
theorem D_up {ε : ℝ} (hp : Par ε η T p) {n : ℕ} (hP : IsPolyomino n P) (hs : 0 < s) {W : Set ℂ} (hb : IsBody W) (hW1 : ∀ u ∈ W, ‖u‖ ≤ 1) : DD s η T p W P o ≤ (1 + ε) * (dW W P / s + 3 * η) := by
  have hT : 1 ≤ T := by have := hp.hT; omega
  have hd : 0 ≤ dW W P := by obtain ⟨v, -, h⟩ := dN_attain hP (hW_inv hb); rw [dW_eq, h]; exact hW_nonneg hb v
  have hη := hp.h0
  have hM : 0 ≤ dW W P / s + 3 * η := by positivity
  have h1 := VV_up (s := s) (η := η) (p := p) (P := P) (o := o) hT (hW_cont hb) (hW_nonneg hb) hM fun x y hx hy => by
    obtain ⟨c, hc, h1⟩ := of_bh hx; obtain ⟨c', hc', h2⟩ := of_bh hy
    have e : (s : ℂ) * (x - y) = (pt c - pt c') + ((pt c' - (pt o + s * y)) - (pt c - (pt o + s * x))) := by ring
    have h3 := hW_add hb (pt c - pt c') ((pt c' - (pt o + s * y)) - (pt c - (pt o + s * x)))
    rw [← e, hW_smul hb hs.le] at h3
    have h4 := cell_dist hP hb hc hc'
    have h5 : hW W ((pt c' - (pt o + s * y)) - (pt c - (pt o + s * x))) ≤ 2 * η * s := hW_le hb fun u hu => by
      refine (ip_leb u _).trans ?_
      have a := norm_sub_le (pt c' - (pt o + s * y)) (pt c - (pt o + s * x))
      calc _ ≤ 1 * (η * s + η * s) := by gcongr; exacts [hW1 u hu, by linarith]
        _ = _ := by ring
    have h6 : hW W (x - y) ≤ (dW W P + 2 * η * s) / s := by rw [le_div_iff₀ hs]; linarith
    refine h6.trans ?_
    rw [add_div, mul_div_assoc, div_self hs.ne']; linarith
  have hpi := Real.pi_pos
  unfold DD
  calc _ ≤ ((4 * Real.pi * (T : ℝ) ^ 2) ^ 2 * (dW W P / s + 3 * η) ^ p) ^ (1 / (p : ℝ)) := Real.rpow_le_rpow (VV_nn (hW_nonneg hb)) h1 (by positivity)
    _ = ((4 * Real.pi * (T : ℝ) ^ 2) ^ 2) ^ (1 / (p : ℝ)) * (dW W P / s + 3 * η) := root_mul hp.hp (by positivity) hM
    _ ≤ _ := by gcongr; exact hp.up

theorem disc_nn (v : ℂ) : 0 ≤ hW disc v := by rw [disc_hW]; exact norm_nonneg v
theorem disc_cont : Continuous (hW disc) := by rw [show hW disc = fun v => ‖v‖ from funext disc_hW]; exact continuous_norm

/-- lower bound from two places -/
theorem D_low {ε : ℝ} (hp : Par ε η T p) (hs : 0 < s) {c c' : Cell} (hc : c ∈ P) (hc' : c' ∈ P) (h1 : ‖pt c - pt o‖ ≤ (T - 1) * s) (h2 : ‖pt c' - pt o‖ ≤ (T - 1) * s) {m : ℝ} (hm : 0 ≤ m)
    (h : m + 2 * η ≤ ‖pt c - pt c'‖ / s) : (1 - ε) * m ≤ DD s η T p disc P o := by
  have hT : 1 ≤ T := by have := hp.hT; omega
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have hη := hp.h0
  have hη1 : η ≤ 1 := by have := hp.h1; have := hp.e1; linarith
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have key : ∀ c ∈ P, ‖pt c - pt o‖ ≤ (T - 1) * s → ∀ x : ℂ, ‖x - (pt c - pt o) / s‖ ≤ η → bh s η T P o x = 1 := fun c hc h1 x hx => by
    have a1 : hit s η P o x = 1 := hit_of hc (by
      have e : pt c - (pt o + s * x) = -(s * (x - (pt c - pt o) / s)) := by field_simp; ring
      rw [e, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le, mul_comm]; gcongr)
    have a2 : ‖x‖ ≤ T := by
      have := norm_add_le (x - (pt c - pt o) / s) ((pt c - pt o) / s)
      rw [sub_add_cancel] at this
      have h3 : ‖(pt c - pt o) / (s : ℂ)‖ ≤ T - 1 := by rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hs.le, div_le_iff₀ hs]; exact h1
      linarith
    unfold bh; rw [a1, chi_one hT0 a2, one_mul]
  have h3 := VV_low (s := s) (η := η) (p := p) (P := P) (o := o) hT disc_cont disc_nn hη.le hm (key c hc h1) (key c' hc' h2) fun x y hx hy => by
    rw [disc_hW]
    have e : (pt c - pt c') / (s : ℂ) = (x - y) + ((y - (pt c' - pt o) / s) - (x - (pt c - pt o) / s)) := by field_simp; ring
    have h4 := norm_add_le (x - y) ((y - (pt c' - pt o) / s) - (x - (pt c - pt o) / s))
    have h5 := norm_sub_le (y - (pt c' - pt o) / s) (x - (pt c - pt o) / s)
    rw [← e, norm_div, Complex.norm_real, Real.norm_of_nonneg hs.le] at h4
    linarith
  have hpi := Real.pi_pos
  unfold DD
  calc _ ≤ ((Real.pi * η ^ 2) ^ 2) ^ (1 / (p : ℝ)) * m := by gcongr; exact hp.low
    _ = ((Real.pi * η ^ 2) ^ 2 * m ^ p) ^ (1 / (p : ℝ)) := (root_mul hp.hp (by positivity) hm).symm
    _ ≤ _ := Real.rpow_le_rpow (by positivity) h3 (by positivity)

/-- [(23.3)], lower bound for short pieces -/
theorem D_low1 {ε : ℝ} (hp : Par ε η T p) {n : ℕ} (hP : IsPolyomino n P) (ho : o ∈ P) (hs : 0 < s) (hs1 : 1 / s ≤ η / 2) (hX : ell P / s ≤ T - 2) (hX0 : 0 ≤ ell P / s - 3 * η) :
    (1 - ε) * (ell P / s - 3 * η) ≤ DD s η T p disc P o := by
  obtain ⟨c, hc, c', hc', h⟩ := far_cells hP
  have hl : ell P ≤ (T - 1) * s := by rw [div_le_iff₀ hs] at hX; nlinarith
  refine D_low hp hs hc hc' ((cell_norm hP hc ho).trans hl) ((cell_norm hP hc' ho).trans hl) hX0 ?_
  have h1 : (ell P - 1) / s ≤ ‖pt c - pt c'‖ / s := by gcongr
  rw [sub_div] at h1; have := hp.h0; linarith

/-- lower bound for long pieces -/
theorem D_low2 {ε : ℝ} (hp : Par ε η T p) {n : ℕ} (hP : IsPolyomino n P) (ho : o ∈ P) (hs : 0 < s) (hs1 : 1 / s ≤ η / 2) (hX : T - 2 < ell P / s) : (1 - ε) * ((T : ℝ) / 2 - 3) ≤ DD s η T p disc P o := by
  have hT : (20 : ℝ) ≤ T := by exact_mod_cast hp.hT
  have hη := hp.h0
  have hη1 : η ≤ 1 / 30 := by have := hp.h1; have := hp.e1; linarith
  have hs2 : 1 ≤ s := by
    have : 1 / s ≤ 1 := by linarith
    rwa [div_le_one hs] at this
  obtain ⟨c, hc, c', hc', h⟩ := far_cells hP
  rw [lt_div_iff₀ hs] at hX
  have hfar : ∃ c ∈ P, ((T : ℝ) / 2 - 2) * s ≤ ‖pt c - pt o‖ := by
    by_contra hcon
    push Not at hcon
    have h1 := hcon c hc; have h2 := hcon c' hc'
    have h3 := norm_sub_le (pt c - pt o) (pt c' - pt o)
    rw [sub_sub_sub_cancel_right] at h3; nlinarith
  obtain ⟨d, hd, h1⟩ := hfar
  obtain ⟨d', hd', h2, h3⟩ := reach hP.2 ho hd (by nlinarith) h1
  refine D_low hp hs hd' ho (h3.trans (by nlinarith)) (by simp; nlinarith) (by linarith) ?_
  rw [le_div_iff₀ hs]; nlinarith

/-! ### rotated bodies -/

noncomputable def rot (c : ℂ) (W : Set ℂ) : Set ℂ := (c * ·) '' W
theorem rot_hW {c : ℂ} (_hc : ‖c‖ = 1) (W : Set ℂ) (v : ℂ) : hW (rot c W) v = hW W (conj c * v) := by
  unfold hW rot; rw [Set.image_image]; congr 1; refine Set.image_congr fun u _ => ?_
  simp [ip]; ring
theorem rot_cont {c : ℂ} (hc : ‖c‖ = 1) {W : Set ℂ} (hb : IsBody W) : Continuous (hW (rot c W)) := by
  rw [show hW (rot c W) = fun v => hW W (conj c * v) from funext (rot_hW hc W)]; exact (hW_cont hb).comp (by fun_prop)

/-- Minkowski's inequality for `D` -/
theorem D_mink (hT : 1 ≤ T) (hp : 1 ≤ p) {K : ℕ} (W : ℕ → Set ℂ) (hc : ∀ k < K, Continuous (hW (W k))) (hn : ∀ k < K, ∀ v, 0 ≤ hW (W k) v) {κ : ℝ} (hκ : 0 ≤ κ) (h : ∀ v : ℂ, κ * ‖v‖ ≤ ∑ k ∈ range K, hW (W k) v) :
    κ * DD s η T p disc P o ≤ ∑ k ∈ range K, DD s η T p (W k) P o := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hpe : ((p : ENNReal)).toReal = p := by simp
  have hp1 : (p : ENNReal) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have hp2 : (p : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top p
  let b : ℂ × ℂ → ℝ := fun z => (bh s η T P o z.1 * bh s η T P o z.2) ^ (1 / (p : ℝ))
  have hbb : ∀ z : ℂ × ℂ, 0 ≤ bh s η T P o z.1 * bh s η T P o z.2 := fun z => mul_nonneg (bh_nn _) (bh_nn _)
  have hbn : ∀ z, 0 ≤ b z := fun z => Real.rpow_nonneg (hbb z) _
  have hbp : ∀ z, b z ^ p = bh s η T P o z.1 * bh s η T P o z.2 := fun z => by simp only [b]; rw [← Real.rpow_natCast, ← Real.rpow_mul (hbb z), one_div_mul_cancel hp0.ne', Real.rpow_one]
  have hbm : Measurable b := by
    have := bh_meas (s := s) (η := η) (T := T) (P := P) (o := o)
    exact ((this.comp measurable_fst).mul (this.comp measurable_snd)).pow_const _
  -- the functions
  have fac : ∀ {g : ℂ → ℝ}, Continuous g → (∀ v, 0 ≤ g v) → MemLp (fun z : ℂ × ℂ => b z * g (z.1 - z.2)) p volume ∧
      eLpNorm (fun z : ℂ × ℂ => b z * g (z.1 - z.2)) p volume = ENNReal.ofReal ((∫ z : ℂ × ℂ, bh s η T P o z.1 * bh s η T P o z.2 * g (z.1 - z.2) ^ p) ^ (1 / (p : ℝ))) := fun {g} hg hg0 => by
    have hm : AEStronglyMeasurable (fun z : ℂ × ℂ => b z * g (z.1 - z.2)) volume := hbm.aestronglyMeasurable.mul (by apply Continuous.aestronglyMeasurable; fun_prop)
    have e : ∀ z : ℂ × ℂ, ‖b z * g (z.1 - z.2)‖ ^ ((p : ENNReal)).toReal = bh s η T P o z.1 * bh s η T P o z.2 * g (z.1 - z.2) ^ p := fun z => by
      rw [hpe, Real.norm_of_nonneg (mul_nonneg (hbn z) (hg0 _)), Real.rpow_natCast, mul_pow, hbp]
    have h1 : MemLp (fun z : ℂ × ℂ => b z * g (z.1 - z.2)) p volume := by
      rw [← integrable_norm_rpow_iff hm hp1 hp2]; simp only [e]; exact bhF_int hT hg p
    refine ⟨h1, ?_⟩
    rw [h1.eLpNorm_eq_integral_rpow_norm hp1 hp2]; simp only [e]; rw [hpe, one_div]
  have f0 := fac (g := fun v => κ * ‖v‖) (by fun_prop) (fun v => by positivity)
  have fk := fun k (hk : k < K) => fac (hc k hk) (hn k hk)
  have h1 : eLpNorm (fun z : ℂ × ℂ => b z * (κ * ‖z.1 - z.2‖)) p volume ≤ ∑ k ∈ range K, eLpNorm (fun z : ℂ × ℂ => b z * hW (W k) (z.1 - z.2)) p volume := by
    refine le_trans (eLpNorm_mono_real (g := fun z => ∑ k ∈ range K, b z * hW (W k) (z.1 - z.2)) f0.1.aestronglyMeasurable fun z => ?_) ?_
    · rw [Real.norm_of_nonneg (mul_nonneg (hbn z) (by positivity)), ← mul_sum]; exact mul_le_mul_of_nonneg_left (h _) (hbn z)
    · have := eLpNorm_sum_le (μ := (volume : Measure (ℂ × ℂ))) (s := range K) (f := fun k (z : ℂ × ℂ) => b z * hW (W k) (z.1 - z.2)) (p := p) (by exact_mod_cast hp)
      refine le_trans (le_of_eq ?_) this
      congr 1; funext z; simp
  rw [f0.2, sum_congr rfl fun k hk => (fk k (mem_range.1 hk)).2, ← ENNReal.ofReal_sum_of_nonneg fun k hk => Real.rpow_nonneg (integral_nonneg fun z => mul_nonneg (hbb z) (pow_nonneg (hn k (mem_range.1 hk) _) _)) _] at h1
  have h2 := (ENNReal.ofReal_le_ofReal_iff (sum_nonneg fun k hk => Real.rpow_nonneg (integral_nonneg fun z => mul_nonneg (hbb z) (pow_nonneg (hn k (mem_range.1 hk) _) _)) _)).1 h1
  have e1 : ∀ k ∈ range K, DD s η T p (W k) P o = (∫ z : ℂ × ℂ, bh s η T P o z.1 * bh s η T P o z.2 * hW (W k) (z.1 - z.2) ^ p) ^ (1 / (p : ℝ)) := fun k hk => by unfold DD; rw [VV_eq2 hT (hc k (mem_range.1 hk))]
  rw [sum_congr rfl e1]
  refine le_trans (le_of_eq ?_) h2
  have e2 : ∀ z : ℂ × ℂ, bh s η T P o z.1 * bh s η T P o z.2 * (κ * ‖z.1 - z.2‖) ^ p = bh s η T P o z.1 * bh s η T P o z.2 * hW disc (z.1 - z.2) ^ p * κ ^ p := fun z => by rw [disc_hW, mul_pow]; ring
  simp only [e2]
  rw [integral_mul_const, ← VV_eq2 hT disc_cont, root_mul hp (VV_nn disc_nn) hκ]; unfold DD; ring

/-- finitely many rotations give almost the mean -/
theorem rot_mean {W : Set ℂ} (hb : IsBody W) (hW1 : ∀ u ∈ W, ‖u‖ ≤ 1) {ε : ℝ} (hε : 0 < ε) : ∃ K : ℕ, 1 ≤ K ∧ ∀ v : ℂ, K * (hbar W - ε) * ‖v‖ ≤ ∑ k ∈ range K, hW (rot (Complex.exp ((-(2 * Real.pi * k / K) : ℝ) * I)) W) v := by
  have hpi := Real.pi_pos
  obtain ⟨K, hK⟩ := exists_nat_ge (max 1 (2 * Real.pi / ε))
  have hK1 : (1 : ℝ) ≤ K := (le_max_left _ _).trans hK
  have hKe : 2 * Real.pi / K ≤ ε := by
    have := (le_max_right _ _).trans hK; rw [div_le_iff₀ hε] at this; rw [div_le_iff₀ (by linarith)]; linarith
  refine ⟨K, by exact_mod_cast hK1, fun v => ?_⟩
  set f : ℝ → ℝ := fun θ => hW W (Complex.exp (θ * I)) with hf
  have hfc : Continuous f := (hW_cont hb).comp (by fun_prop)
  have hlip : ∀ x y, f x ≤ f y + |x - y| := fun x y => by
    have h1 := hW_lip hb hW1 (Complex.exp (x * I)) (Complex.exp (y * I))
    have := exp_dist x y; simp only [hf]; linarith
  have hper : Function.Periodic f (2 * Real.pi) := fun x => by
    simp only [hf]; congr 1; push_cast; rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  set φ := v.arg
  have hterm : ∀ k ∈ range K, hW (rot (Complex.exp ((-(2 * Real.pi * k / K) : ℝ) * I)) W) v = ‖v‖ * f (φ + 2 * Real.pi * k / K) := fun k _ => by
    rw [rot_hW (Complex.norm_exp_ofReal_mul_I _)]
    have e : conj (Complex.exp ((-(2 * Real.pi * k / K) : ℝ) * I)) * v = (‖v‖ : ℂ) * Complex.exp ((φ + 2 * Real.pi * k / K : ℝ) * I) := by
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I v]
      rw [← Complex.exp_conj, mul_left_comm, ← Complex.exp_add]; congr 2
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
    rw [e, hW_smul hb (norm_nonneg _)]
  rw [sum_congr rfl hterm, ← mul_sum, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg v)
  -- the integral over the circle
  have hmean : ∫ θ in φ..(φ + 2 * Real.pi), f θ = 2 * Real.pi * hbar W := by
    rw [hper.intervalIntegral_add_eq φ (-Real.pi), show -Real.pi + 2 * Real.pi = Real.pi by ring]
    have h1 := circ_mean hfc
    have h2 : ∀ θ : ℝ, f (sang (Complex.exp (θ * I))) = f θ := fun θ => by
      simp only [hf]; rw [hW_inv hb (Complex.exp (θ * I)), hW_inv hb]
      set u := Complex.exp (θ * I)
      have hs := srt_ge u
      have hun : ‖srt u‖ = 1 := (norm_inv u).symm.trans (Complex.norm_exp_ofReal_mul_I θ)
      have h0 : 0 < (srt u).re := by have := (srt_norm (srt u)).2; rw [srt_of hs.1 hs.2, hun] at this; linarith
      have e1 : sang u = (srt u).arg := by
        rw [Complex.arg_of_re_nonneg h0.le, hun, div_one]
        have : (srt u).re ^ 2 + (srt u).im ^ 2 = 1 := by have := Complex.sq_norm (srt u); rw [hun, Complex.normSq_apply] at this; linarith
        show Real.arctan ((srt u).im / (srt u).re) = _
        rw [Real.arctan_eq_arcsin]; congr 1
        have e2 : 1 + ((srt u).im / (srt u).re) ^ 2 = (1 / (srt u).re) ^ 2 := by field_simp; linarith
        rw [e2, Real.sqrt_sq (by positivity)]; field_simp
      have e3 : Complex.exp ((sang u : ℝ) * I) = srt u := by
        rw [e1]; have := Complex.norm_mul_exp_arg_mul_I (srt u); rwa [hun, Complex.ofReal_one, one_mul] at this
      rw [e3, srt_of hs.1 hs.2]
    simp only [h2] at h1
    have h3 : (∫ t in (0 : ℝ)..Real.pi / 4, f t) / (Real.pi / 4) = hbar W := by unfold hbar; generalize (∫ t in (0 : ℝ)..Real.pi / 4, hW W (Complex.exp (t * I))) = X at *; field_simp
    rw [h3] at h1; rw [← h1]; field_simp
  -- comparison on the arcs
  have hsum : ∫ θ in φ..(φ + 2 * Real.pi), f θ = ∑ k ∈ range K, ∫ θ in (φ + 2 * Real.pi * k / K)..(φ + 2 * Real.pi * (k + 1 : ℕ) / K), f θ := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ => φ + 2 * Real.pi * k / K) fun k _ => hfc.intervalIntegrable _ _]
    congr 1
    · simp
    · field_simp
  have hle : ∀ k ∈ range K, ∫ θ in (φ + 2 * Real.pi * k / K)..(φ + 2 * Real.pi * (k + 1 : ℕ) / K), f θ ≤ 2 * Real.pi / K * (f (φ + 2 * Real.pi * k / K) + ε) := fun k _ => by
    have hlen : (φ + 2 * Real.pi * (k + 1 : ℕ) / K) - (φ + 2 * Real.pi * k / K) = 2 * Real.pi / K := by push_cast; ring
    have hpos : 0 < 2 * Real.pi / K := by positivity
    have h1 : ∫ θ in (φ + 2 * Real.pi * k / K)..(φ + 2 * Real.pi * (k + 1 : ℕ) / K), f θ ≤ ∫ θ in (φ + 2 * Real.pi * k / K)..(φ + 2 * Real.pi * (k + 1 : ℕ) / K), (f (φ + 2 * Real.pi * k / K) + ε) :=
      intervalIntegral.integral_mono_on (by linarith) (hfc.intervalIntegrable _ _) (by simp) fun θ hθ => by
        have h2 := hlip θ (φ + 2 * Real.pi * k / K)
        rw [abs_of_nonneg (by linarith [hθ.1])] at h2; linarith [hθ.2]
    rwa [intervalIntegral.integral_const, hlen, smul_eq_mul] at h1
  have h4 := sum_le_sum hle
  rw [← hsum, hmean, ← mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at h4
  have h5 : (K : ℝ) * hbar W ≤ ∑ k ∈ range K, f (φ + 2 * Real.pi * k / K) + K * ε := by
    have e : 2 * Real.pi * hbar W = 2 * Real.pi / K * (K * hbar W) := by field_simp
    rw [e] at h4; exact le_of_mul_le_mul_left h4 (by positivity)
  linarith

end Fences.LS

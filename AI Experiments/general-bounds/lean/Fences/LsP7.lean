import Fences.LsP6

/-! The limit is radial. (For [Theorem 25.1].) -/

namespace Fences.LS
open Filter Topology MeasureTheory ComplexConjugate
open Complex (I)
open scoped ENNReal ContDiff

section
variable {δ N : ℝ} {m : ℝ → ℝ}

/-- extensions on growing domains with the same bound pass to a pointwise limit -/
theorem limit_ext2 (h0 : 0 < δ) (h1 : δ < Real.pi / 8) (hN : 0 ≤ N) (hm : LocBdd m) {Ci : Bool → ℕ → ℂ → ℂ} {C : ℂ → ℂ} (hC : ∀ (b : Bool) (k x : ℝ), 0 < k → 0 < x → Tendsto (fun i => Ci b i (k * (x * fn b + fe b))) atTop (𝓝 (C (k * (x * fn b + fe b)))))
    (hE : ∀ (b : Bool) (k : ℝ), 0 < k → ∀ R : ℕ, ∀ᶠ i in atTop, ∃ T : ℂ → ℂ, DifferentiableOn ℂ T (Rec δ R) ∧
      (∀ x : ℝ, (x : ℂ) ∈ Rec δ R → T x = Ci b i (k * (Real.cot x * fn b + fe b))) ∧ ∀ u ∈ Rec δ R, Bound2 N m k u (T u)) : ExtT δ N m C := by
  intro b k hk
  have key : ∀ R : ℕ, ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (Rec δ R) ∧ (∀ x : ℝ, (x : ℂ) ∈ Rec δ R → g x = C (k * (Real.cot x * fn b + fe b))) ∧ ∀ u ∈ Rec δ R, Bound2 N m k u (g u) := by
    intro R
    obtain ⟨i₀, hi⟩ := eventually_atTop.1 (hE b k hk R)
    choose! T t1 t2 t3 using hi
    have hreal : ∀ x : ℝ, (x : ℂ) ∈ Rec δ R → Tendsto (fun n => T (n + i₀) x) atTop (𝓝 (C (k * (Real.cot x * fn b + fe b)))) := fun x hx =>
      (((hC b k _ hk (cot_pos h1 (rec_sub h0 R hx))).comp (tendsto_add_atTop_nat i₀))).congr fun n => (t2 (n + i₀) (by omega) x hx).symm
    have hnear : ∀ᶠ y : ℝ in 𝓝 (Real.pi / 4), (y : ℂ) ∈ Rec δ R := Complex.continuous_ofReal.continuousAt.eventually_mem ((rec_open δ R).mem_nhds (rec_pi4 h0 R))
    obtain ⟨g, hg, hT⟩ := vitali (rec_open δ R) (rec_conv δ R).isPreconnected (f := fun n => T (n + i₀)) (fun n => t1 _ (by omega)) (fun z hz => by
        obtain ⟨r, hr, M, hM⟩ := bound_loc h0 h1 hN hm hk (rec_sub h0 R hz)
        obtain ⟨s, hs, hsU⟩ := Metric.isOpen_iff.1 (rec_open δ R) z hz
        refine ⟨min r s, by positivity, M, fun n w hw => ?_⟩
        have hwR := hsU (Metric.ball_subset_ball (min_le_right _ _) hw)
        exact hM w (Metric.ball_subset_ball (min_le_left _ _) hw) (rec_sub h0 R hwR) _ (t3 _ (by omega) w hwR))
      (rec_pi4 h0 R) ((real_nhds' _).frequently (Filter.Eventually.filter_mono nhdsWithin_le_nhds (hnear.mono fun x hx => (hreal x hx).cauchySeq)).frequently)
    refine ⟨g, hg, fun x hx => tendsto_nhds_unique (hT.tendsto_at hx) (hreal x hx), fun u hu => ?_⟩
    exact le_of_tendsto (hT.tendsto_at hu).norm (Eventually.of_forall fun n => t3 _ (by omega) u hu)
  choose G g1 g2 g3 using key
  have hG : ∀ R S u, u ∈ Rec δ R → u ∈ Rec δ S → G R u = G S u := by
    have : ∀ R S, R ≤ S → ∀ u ∈ Rec δ R, G R u = G S u := fun R S hRS u hu =>
      eq_of_real (rec_open δ R) (rec_conv δ R).isPreconnected (g1 R) ((g1 S).mono (rec_mono h0 hRS)) (rec_pi4 h0 R)
        ((Complex.continuous_ofReal.continuousAt.eventually_mem ((rec_open δ R).mem_nhds (rec_pi4 h0 R))).mono fun x hx => by rw [g2 R x hx, g2 S x (rec_mono h0 hRS hx)]) hu
    intro R S u hR hS
    rcases le_total R S with h | h
    · exact this R S h u hR
    · exact (this S R h u hS).symm
  choose! ρ hρ using fun u (hu : u ∈ Sig δ) => rec_union h0 hu
  refine ⟨fun u => G (ρ u) u, fun u hu => ?_, fun x hx => g2 _ x (hρ _ hx), fun u hu => g3 _ u (hρ _ hu)⟩
  have hn := (rec_open δ (ρ u)).mem_nhds (hρ u hu)
  refine ((((g1 (ρ u)).differentiableAt hn).congr_of_eventuallyEq ?_)).differentiableWithinAt
  filter_upwards [hn] with v hv
  exact hG _ _ v (hρ v (rec_sub h0 _ hv)) hv

end

variable {ν : Bool → ℕ → Measure ℂ} {F : Bool → ℕ → ℂ → ℝ} {s : Bool → ℕ → ℝ} {μ : Measure ℂ} {A : ℝ}

theorem ratio_lim {J : Bool → Prop} {x : Bool → ℕ → ℝ} (h0 : ∀ b i, 0 ≤ x b i) (h : ∀ θ > 1, ∃ L : ℝ, ∀ b, J b → ∀ ε > 0, ∀ᶠ i in atTop, x b i ≤ θ * (L + ε) ∧ L ≤ θ * x b i + ε) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ b, J b → Tendsto (x b) atTop (𝓝 c) := by
  by_cases hJ : ∃ b, J b
  swap; · exact ⟨0, le_rfl, fun b hb => absurd ⟨b, hb⟩ hJ⟩
  obtain ⟨b₀, hb₀⟩ := hJ
  obtain ⟨L₂, hL₂⟩ := h 2 (by norm_num)
  set B := 2 * (L₂ + 1) with hB
  have hB0 : 0 ≤ B := by obtain ⟨i, hi⟩ := (hL₂ b₀ hb₀ 1 one_pos).exists; exact (h0 b₀ i).trans hi.1
  have key : ∀ ε > 0, ∀ b b', J b → J b' → ∃ n : ℕ, ∀ i ≥ n, ∀ i' ≥ n, x b i ≤ x b' i' + ε := fun ε hε b b' hb hb' => by
    set η := min 1 (ε / (6 * (B + 1))) with hη
    have hη0 : 0 < η := by positivity
    have hη1 : η ≤ 1 := min_le_left _ _
    have hη2 : η * (6 * (B + 1)) ≤ ε := by rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
    obtain ⟨L, hL⟩ := h (1 + η) (by linarith)
    obtain ⟨n, hn⟩ := eventually_atTop.1 (((hL b hb (ε / 8) (by positivity)).and (hL b' hb' (ε / 8) (by positivity))).and (hL₂ b' hb' 1 one_pos))
    refine ⟨n, fun i hi i' hi' => ?_⟩
    have a1 := (hn i hi).1.1.1; have a2 := (hn i' hi').1.2.2; have a3 := (hn i' hi').2.1
    have hx := h0 b' i'
    have a4 : (1 + η) * (L + ε / 8) ≤ (1 + η) * ((1 + η) * x b' i' + ε / 8 + ε / 8) := by gcongr
    have a5 : η * x b' i' ≤ η * B := by gcongr
    have a6 : η * η * x b' i' ≤ 1 * (η * B) := by
      calc η * η * x b' i' = η * (η * x b' i') := by ring
        _ ≤ 1 * (η * B) := by gcongr
    have a7 : η * ε ≤ 1 * ε := by gcongr
    nlinarith
  have hc : CauchySeq (x b₀) := by
    refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
    obtain ⟨n, hn⟩ := key (ε / 2) (by positivity) b₀ b₀ hb₀ hb₀
    refine ⟨n, fun i hi => ?_⟩
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hn i hi n le_rfl, hn n le_rfl i hi]
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨c, ge_of_tendsto' hc (h0 b₀), fun b hb => ?_⟩
  have hd : Tendsto (fun i => x b i - x b₀ i) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨n, hn⟩ := key (ε / 2) (by positivity) b b₀ hb hb₀; obtain ⟨n', hn'⟩ := key (ε / 2) (by positivity) b₀ b hb₀ hb
    refine ⟨max n n', fun i hi => ?_⟩
    have h1 := (le_max_left _ _).trans hi; have h2 := (le_max_right _ _).trans hi
    rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [hn i h1 i h1, hn' i h2 i h2]
  have := hd.add hc; rw [zero_add] at this
  exact this.congr fun i => by ring

theorem SeqD.har_ev (h : SeqD ν F s μ A) {b : Bool} {p : ℂ} (hp : Good b p) {θ : ℝ} (hθ : 1 < θ) :
    ∃ ρ > 0, (∀ q, ‖q - p‖ ≤ ρ → Good b q) ∧ ∀ᶠ i in atTop, ∀ q, ‖q - p‖ ≤ ρ → F b i p ≤ θ ^ 4 * F b i q ∧ F b i q ≤ θ ^ 4 * F b i p := by
  set t := min |cw b p| |ck b p| with ht
  have ht0 : 0 < t := lt_min (abs_pos.2 hp.1) (abs_pos.2 hp.2)
  have hθ0 : 0 < θ := by linarith
  have h1 : 0 < 1 - 1 / θ := by rw [sub_pos, div_lt_one hθ0]; exact hθ
  set M := θ * (|cw b p| + |ck b p|) with hM
  have hM0 : 0 ≤ M := by positivity
  refine ⟨t * (1 - 1 / θ), by positivity, fun q hq => (ball_good hθ ht0 (min_le_left _ _) (min_le_right _ _) hq).1, ?_⟩
  have hsm : ∀ᶠ i in atTop, s b i * M ≤ 1 := by
    have := (h.sl b).mul_const M; rw [zero_mul] at this; exact this.eventually_le_const one_pos
  filter_upwards [hsm] with i hi q hq
  obtain ⟨g, g1, g2⟩ := ball_good hθ ht0 (min_le_left _ _) (min_le_right _ _) hq
  have a := abs_nonneg (cw b p); have a' := abs_nonneg (ck b p)
  have m1 : |cw b p| ≤ M := by rw [hM]; nlinarith
  have m2 : |cw b q| ≤ M := g1.2.trans (by rw [hM]; gcongr; linarith)
  have m3 : |ck b p| ≤ M := by rw [hM]; nlinarith
  have m4 : |ck b q| ≤ M := g2.2.trans (by rw [hM]; gcongr; linarith)
  exact ⟨h.har b i hθ.le hp g g1.1 g1.2 g2.1 g2.2 m1 m2 m3 m4 hi, h.har b i hθ.le g hp g1.2 g1.1 g2.2 g2.1 m2 m1 m4 m3 hi⟩

theorem root4 {θ : ℝ} (h : 1 < θ) : ∃ τ : ℝ, 1 < τ ∧ τ ^ 4 ≤ θ := by
  set u := min 1 ((θ - 1) / 15) with hu
  have h0 : 0 < u := by have : 0 < θ - 1 := by { linarith }
                        positivity
  have h1 : u ≤ 1 := min_le_left _ _
  have h2 : u ≤ (θ - 1) / 15 := min_le_right _ _
  refine ⟨1 + u, by linarith, ?_⟩
  have h3 : u ^ 2 ≤ u := by nlinarith
  have h4 : u ^ 3 ≤ u := by nlinarith [mul_nonneg h0.le h0.le]
  have h5 : u ^ 4 ≤ u := by nlinarith [mul_nonneg h0.le h0.le]
  nlinarith

/-- **pointwise convergence**, with the same limit in both frames -/
theorem SeqD.lim (h : SeqD ν F s μ A) : ∃ C : ℂ → ℝ, (∀ p, 0 ≤ C p) ∧ ∀ b p, Good b p → Tendsto (F b · p) atTop (𝓝 (C p)) := by
  have key : ∀ p : ℂ, ∃ c : ℝ, 0 ≤ c ∧ ∀ b, Good b p → Tendsto (F b · p) atTop (𝓝 c) := fun p => by
    refine ratio_lim (J := fun b => Good b p) (x := fun b i => F b i p) (fun b i => h.nn b i p) fun θ hθ => ?_
    obtain ⟨τ, hτ, hτθ⟩ := root4 hθ
    have hex : ∀ b, ∃ ρ > 0, Good b p → ∀ᶠ i in atTop, ∀ q, ‖q - p‖ ≤ ρ → F b i p ≤ τ ^ 4 * F b i q ∧ F b i q ≤ τ ^ 4 * F b i p := fun b => by
      by_cases hb : Good b p
      · obtain ⟨ρ, h1, -, h2⟩ := h.har_ev hb hτ; exact ⟨ρ, h1, fun _ => h2⟩
      · exact ⟨1, one_pos, fun h' => absurd h' hb⟩
    choose ρ hρ hρ2 using hex
    set r := min (ρ false) (ρ true) with hr
    have hr0 : 0 < r := lt_min (hρ _) (hρ _)
    have hrb : ∀ b, r ≤ ρ b := fun b => by cases b; exacts [min_le_left _ _, min_le_right _ _]
    let φ : ContDiffBump p := ⟨r / 2, r, by positivity, by linarith⟩
    let g : ℂ → ℝ := φ.normed volume
    obtain ⟨L, hL⟩ := h.test (φ := g) φ.contDiff_normed φ.hasCompactSupport_normed
    have hg0 : ∀ q, 0 ≤ g q := fun q => φ.nonneg_normed q
    have hg1 : ∫ q, g q = 1 := φ.integral_normed
    have hgi : Integrable g := φ.integrable_normed
    have hgs : ∀ q, ¬ ‖q - p‖ ≤ r → g q = 0 := fun q hq => by
      by_contra h3
      have : q ∈ Function.support g := h3
      rw [φ.support_normed_eq, Metric.mem_ball, dist_eq_norm] at this; exact hq this.le
    refine ⟨L, fun b hb ε hε => ?_⟩
    filter_upwards [hρ2 b hb, (hL b).eventually (Metric.ball_mem_nhds L (show 0 < ε by exact hε))] with i h1 h2
    rw [Real.dist_eq, abs_lt] at h2
    have hFi : Integrable fun q => g q * F b i q := ((φ.contDiff_normed (n := 0)).continuous.mul (h.cont b i)).integrable_of_hasCompactSupport φ.hasCompactSupport_normed.mul_right
    have a0 := h.nn b i p
    have a1 : F b i p ≤ τ ^ 4 * ∫ q, g q * F b i q := by
      calc F b i p = ∫ q, g q * F b i p := by rw [integral_mul_const, hg1, one_mul]
        _ ≤ ∫ q, τ ^ 4 * (g q * F b i q) := integral_mono (hgi.mul_const _) (hFi.const_mul _) fun q => by
            by_cases hq : ‖q - p‖ ≤ r
            · have := (h1 q (hq.trans (hrb b))).1; have := hg0 q
              calc g q * F b i p ≤ g q * (τ ^ 4 * F b i q) := by gcongr
                _ = _ := by ring
            · simp only; rw [hgs q hq]; simp
        _ = _ := integral_const_mul _ _
    have a2 : ∫ q, g q * F b i q ≤ τ ^ 4 * F b i p := by
      calc _ ≤ ∫ q, g q * (τ ^ 4 * F b i p) := integral_mono hFi (hgi.mul_const _) fun q => by
            by_cases hq : ‖q - p‖ ≤ r
            · exact mul_le_mul_of_nonneg_left (h1 q (hq.trans (hrb b))).2 (hg0 q)
            · simp only; rw [hgs q hq]; simp
        _ = _ := by rw [integral_mul_const, hg1, one_mul]
    have a3 : 0 ≤ ∫ q, g q * F b i q := integral_nonneg fun q => mul_nonneg (hg0 q) (h.nn b i q)
    constructor
    · calc _ ≤ _ := a1
        _ ≤ θ * ∫ q, g q * F b i q := by gcongr
        _ ≤ _ := by gcongr; linarith
    · have : τ ^ 4 * F b i p ≤ θ * F b i p := by gcongr
      linarith
  choose C h1 h2 using key
  exact ⟨C, h1, fun b p => h2 p b⟩

theorem good_D4 {b : Bool} {p : ℂ} (h : Good b p) : Good b (I * p) ∧ Good b (conj p) := by
  have h2 : (Real.sqrt 2) ≠ 0 := by positivity
  cases b
  · have e : cw false (I * p) = -ck false p ∧ ck false (I * p) = cw false p ∧ cw false (conj p) = cw false p ∧ ck false (conj p) = -ck false p := by simp [cw, ck, ip, fn, fe]
    unfold Good; rw [e.1, e.2.1, e.2.2.1, e.2.2.2]; exact ⟨⟨neg_ne_zero.2 h.2, h.1⟩, h.1, neg_ne_zero.2 h.2⟩
  · have e : cw true (I * p) = -ck true p ∧ ck true (I * p) = cw true p ∧ cw true (conj p) = ck true p ∧ ck true (conj p) = cw true p := by
      simp [cw, ck, ip, fn, fe, Complex.div_ofReal_re, Complex.div_ofReal_im] <;> ring_nf <;> simp
    unfold Good; rw [e.1, e.2.1, e.2.2.1, e.2.2.2]; exact ⟨⟨neg_ne_zero.2 h.2, h.1⟩, h.2, h.1⟩

theorem cwk_at (b : Bool) (x y : ℝ) : cw b (x * fn b + y * fe b) = x ∧ ck b (x * fn b + y * fe b) = y := by
  have h2 : (Real.sqrt 2) ≠ 0 := by positivity
  have h3 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  cases b
  · simp [cw, ck, ip, fn, fe]
  · constructor <;> simp [cw, ck, ip, fn, fe, Complex.div_ofReal_re, Complex.div_ofReal_im] <;> field_simp <;> rw [h3] <;> ring

/-- **the limit is radial** -/
theorem SeqD.radial (h : SeqD ν F s μ A) {C : ℂ → ℝ} (h0 : ∀ p, 0 ≤ C p) (hC : ∀ b p, Good b p → Tendsto (F b · p) atTop (𝓝 (C p))) :
    ContinuousOn C {0}ᶜ ∧ ∀ p q : ℂ, p ≠ 0 → ‖p‖ = ‖q‖ → C p = C q := by
  have hcont : ContinuousOn C {0}ᶜ := by
    intro p hp
    refine ContinuousAt.continuousWithinAt ?_
    obtain ⟨b, hb⟩ := good_ex hp
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨τ, hτ, hτθ⟩ := root4 (θ := 1 + ε / (2 * (C p + 1))) (by have := h0 p; have : 0 < ε / (2 * (C p + 1)) := by { positivity }
                                                                    linarith)
    obtain ⟨ρ, hρ, g1, g2⟩ := h.har_ev hb hτ
    refine ⟨ρ, hρ, fun {q} hq => ?_⟩
    rw [dist_eq_norm] at hq
    have l1 := hC b p hb; have l2 := hC b q (g1 q hq.le)
    have a1 : C p ≤ τ ^ 4 * C q := le_of_tendsto_of_tendsto l1 (l2.const_mul _) (g2.mono fun i hi => (hi q hq.le).1)
    have a2 : C q ≤ τ ^ 4 * C p := le_of_tendsto_of_tendsto l2 (l1.const_mul _) (g2.mono fun i hi => (hi q hq.le).2)
    have b0 := h0 p; have b1 := h0 q
    have c1 : (τ ^ 4 - 1) * C p ≤ ε / 2 := by
      calc _ ≤ ε / (2 * (C p + 1)) * C p := by gcongr; linarith
        _ = ε / 2 * (C p / (C p + 1)) := by field_simp
        _ ≤ ε / 2 * 1 := by gcongr; rw [div_le_one (by positivity)]; linarith
        _ = _ := mul_one _
    have c2 : 1 ≤ τ ^ 4 := one_le_pow₀ hτ.le
    rw [Real.dist_eq, abs_lt]
    refine ⟨?_, by linarith⟩
    -- the lower estimate
    rcases le_total (C p) (C q) with hc | hc
    · linarith
    · have : (τ ^ 4 - 1) * C q ≤ (τ ^ 4 - 1) * C p := by gcongr
      linarith
  refine ⟨hcont, ?_⟩
  -- the hypotheses of the rigidity theorem
  set δ := Real.pi / 16 with hδ
  have hpi := Real.pi_pos
  have d0 : 0 < δ := by positivity
  have d1 : δ < Real.pi / 8 := by rw [hδ]; linarith
  obtain ⟨p1, p2⟩ := s0_pos d0 d1
  set s₁ := Real.sin (Real.pi / 8 - δ) with hs₁
  have hs1 : 0 < s₁ := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsin : ∀ u ∈ Sig δ, s₁ ≤ ‖Complex.sin u‖ := fun u hu => by
    have hx := abs_lt.1 (mem_sig.1 hu)
    refine le_trans ?_ (Complex.re_le_norm _)
    have e : (Complex.sin u).re = Real.sin u.re * Real.cosh u.im := by
      rw [Complex.sin_eq, Complex.add_re, ← Complex.ofReal_sin, ← Complex.ofReal_cosh, ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_mul, Complex.ofReal_re]
      rw [← Complex.ofReal_mul, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]
    rw [e]
    have h1 : s₁ ≤ Real.sin u.re := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith [hx.2]) (by linarith [hx.1])
    have h2 := Real.one_le_cosh u.im
    nlinarith
  have hA := h.A0
  set K := 1 + 49152 * A * (1 + 1 / s₁ ^ 2) / LS.s0 δ ^ 2 with hK
  have hK1 : 1 ≤ K := by have : 0 ≤ 49152 * A * (1 + 1 / s₁ ^ 2) / LS.s0 δ ^ 2 := by { positivity }
                         linarith
  let m : ℝ → ℝ := fun Y => K * Real.exp (2 * Y)
  have hm : LocBdd m := ⟨fun y hy => by have := Real.one_le_exp (show 0 ≤ 2 * y by linarith); simp only [m]; nlinarith, fun Y => ⟨K * Real.exp (2 * Y), fun y _ hy => by simp only [m]; gcongr⟩⟩
  have hsl : Slow 4 m := by
    refine ⟨fun i => i, tendsto_natCast_atTop_atTop, ?_⟩
    have h1 : Tendsto (fun i : ℕ => K * Real.exp (-(2 * (i : ℝ)))) atTop (𝓝 (K * 0)) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)).const_mul K
    rw [mul_zero] at h1
    refine h1.congr fun i => ?_
    simp only [m]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hD : D4 fun p => (C p : ℂ) := fun p => by
    by_cases hp : p = 0
    · rw [hp, mul_zero, map_zero]; exact ⟨rfl, rfl⟩
    · obtain ⟨b, hb⟩ := good_ex hp
      obtain ⟨g1, g2⟩ := good_D4 hb
      have l := hC b p hb
      constructor
      · exact congrArg Complex.ofReal (tendsto_nhds_unique ((hC b _ g1).congr fun i => (h.d4 b i p).1) l)
      · exact congrArg Complex.ofReal (tendsto_nhds_unique ((hC b _ g2).congr fun i => (h.d4 b i p).2) l)
  have hE : ExtT δ 2 m fun p => (C p : ℂ) := by
    refine limit_ext2 d0 d1 (by norm_num) hm (Ci := fun b i p => (F b i p : ℂ)) (fun b k x hk hx => ?_) fun b k hk R => ?_
    · refine (Complex.continuous_ofReal.tendsto _).comp (hC b _ ?_)
      have e : (k : ℂ) * (x * fn b + fe b) = ((k * x : ℝ) : ℂ) * fn b + k * fe b := by push_cast; ring
      rw [e]; unfold Good; rw [(cwk_at b _ _).1, (cwk_at b _ _).2]; exact ⟨by positivity, hk.ne'⟩
    · obtain ⟨κ₀, hκ₀, hcon⟩ := Ker.cont d0 d1 R
      have e1 : ∀ᶠ i in atTop, s b i * k ≤ κ₀ := by
        have := (h.sl b).mul_const k; rw [zero_mul] at this; exact this.eventually_le_const hκ₀
      have e2 : ∀ᶠ i in atTop, s b i * (2 * k) ≤ 1 := by
        have := (h.sl b).mul_const (2 * k); rw [zero_mul] at this; exact this.eventually_le_const one_pos
      filter_upwards [e1, e2] with i hi hi2
      have hs0 := h.s0 b i
      obtain ⟨H, hH, hF⟩ := h.fr b i
      obtain ⟨T, t1, t2, t3⟩ := hcon (s b i * k) (by positivity) hi hH (s b i * k)
      refine ⟨T, t1, fun x hx => ?_, fun u hu => ?_⟩
      · rw [t2 x hx]
        have e : (k : ℂ) * (Real.cot x * fn b + fe b) = ((k * Real.cot x : ℝ) : ℂ) * fn b + k * fe b := by push_cast; ring
        rw [e, hF, mul_assoc]
      · have huS := rec_sub d0 R hu
        have hsu := hsin u huS
        have hsu0 : 0 < ‖Complex.sin u‖ := hs1.trans_le hsu
        rw [← hF] at t3
        have hup := h.up b i (t := min 1 k) (M := k) (p := k * fn b + k * fe b) (by positivity) (min_le_left _ _)
          (by rw [(cwk_at b _ _).1, abs_of_pos hk]; exact min_le_right _ _) (by rw [(cwk_at b _ _).2, abs_of_pos hk]; exact min_le_right _ _)
          (by rw [(cwk_at b _ _).1, abs_of_pos hk]) (by rw [(cwk_at b _ _).2, abs_of_pos hk]) hi2
        set q := k / ‖Complex.sin u‖ with hq
        have hq0 : 0 < q := by positivity
        have ht : 1 / (min 1 k) ^ 2 ≤ (q ^ 2 + (q ^ 2)⁻¹) * (1 + 1 / s₁ ^ 2) := by
          have b1 : 1 ≤ q ^ 2 + (q ^ 2)⁻¹ := by
            rcases le_total 1 (q ^ 2) with h' | h'
            · have : 0 ≤ (q ^ 2)⁻¹ := by { positivity }
              linarith
            · have := (one_le_inv₀ (by positivity : 0 < q ^ 2)).2 h'; nlinarith
          have b2 : 1 / (min 1 k) ^ 2 ≤ 1 + 1 / k ^ 2 := by
            rcases min_choice 1 k with h' | h' <;> rw [h']
            · have : 0 ≤ 1 / k ^ 2 := by { positivity }
              norm_num; positivity
            · linarith
          have b3 : 1 / k ^ 2 ≤ (q ^ 2)⁻¹ * (1 / s₁ ^ 2) := by
            have : (q ^ 2)⁻¹ = ‖Complex.sin u‖ ^ 2 / k ^ 2 := by rw [hq]; field_simp
            rw [this, div_mul_div_comm, mul_one, div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
            gcongr
          have b4 : (q ^ 2)⁻¹ * (1 / s₁ ^ 2) ≤ (q ^ 2 + (q ^ 2)⁻¹) * (1 / s₁ ^ 2) := by gcongr; nlinarith [sq_nonneg q]
          nlinarith
        unfold Bound2
        have e3 : (k / ‖Complex.sin u‖) ^ (2 : ℝ) + (k / ‖Complex.sin u‖) ^ (-2 : ℝ) = q ^ 2 + (q ^ 2)⁻¹ := by
          rw [Real.rpow_neg hq0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        rw [e3]
        have hBs0 : 0 ≤ Bs δ |u.im| := by unfold Bs; positivity
        calc ‖T u‖ ≤ 2 * Bs δ |u.im| * F b i (k * fn b + k * fe b) := t3 u hu
          _ ≤ 2 * Bs δ |u.im| * (3072 * A / (min 1 k) ^ 2) := by gcongr
          _ = 49152 * A / LS.s0 δ ^ 2 * (1 / (min 1 k) ^ 2) * Real.exp (2 * |u.im|) := by unfold Bs; ring
          _ ≤ 49152 * A / LS.s0 δ ^ 2 * ((q ^ 2 + (q ^ 2)⁻¹) * (1 + 1 / s₁ ^ 2)) * Real.exp (2 * |u.im|) := by gcongr
          _ = (q ^ 2 + (q ^ 2)⁻¹) * ((K - 1) * Real.exp (2 * |u.im|)) := by rw [hK]; ring
          _ ≤ (q ^ 2 + (q ^ 2)⁻¹) * m |u.im| := by simp only [m]; gcongr; linarith
  have hr := (rigidT d0 d1 (by norm_num) hm (Complex.continuous_ofReal.comp_continuousOn hcont) hD hE).1 hsl
  intro p q hp hpq
  exact Complex.ofReal_injective (hr p q hp hpq)

end Fences.LS

import Fences.LsP5

/-! The limit of the Fourier transforms. (For [Theorem 25.1].) -/

namespace Fences.LS
open Filter Topology MeasureTheory ComplexConjugate
open Complex (I)
open scoped ENNReal ContDiff FourierTransform

/-! ### Schwartz functions -/

theorem schw_wQ (s : SchwartzMap ℂ ℂ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖s x‖ ≤ C * wQ x / (1 + ‖x‖) := by
  set M := 2 ^ 5 * (Finset.Iic ((5, 0) : ℕ × ℕ)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) s
  have h' : ∀ x, (1 + ‖x‖) ^ 5 * ‖s x‖ ≤ M := fun x => by
    have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (5, 0)) (k := 5) (n := 0) le_rfl le_rfl s x
    rwa [norm_iteratedFDeriv_zero] at h
  refine ⟨M, le_trans (by positivity) (h' 0), fun x => ?_⟩
  · have h := h' x
    have hn := norm_nonneg x
    have hM : 0 ≤ M := le_trans (by positivity) h
    rw [le_div_iff₀ (by positivity)]
    have h2 : ((1 + ‖x‖) ^ 4)⁻¹ ≤ wQ x := by
      refine le_trans ?_ (wQ_ge x)
      have : (1 + ‖x‖ ^ 2) ^ 2 ≤ (1 + ‖x‖) ^ 4 := by
        rw [show (1 + ‖x‖) ^ 4 = ((1 + ‖x‖) ^ 2) ^ 2 by ring]; gcongr; nlinarith
      gcongr
    calc ‖s x‖ * (1 + ‖x‖) = ((1 + ‖x‖) ^ 5 * ‖s x‖) * ((1 + ‖x‖) ^ 4)⁻¹ := by field_simp
      _ ≤ M * wQ x := by gcongr

theorem FT_schw (s : SchwartzMap ℂ ℂ) (ν : Measure ℂ) [IsFiniteMeasure ν] : ∫ p, s p * FT ν p = ∫ x, 𝓕 s ((2 * Real.pi)⁻¹ • x) ∂ν := by
  have h1 : ∀ x : ℂ, 𝓕 s ((2 * Real.pi)⁻¹ • x) = ∫ p, s p * Complex.exp (-(I * ip p x)) := fun x => by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq']
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [smul_eq_mul]; rw [mul_comm]; congr 2
    have : (inner ℝ p ((2 * Real.pi)⁻¹ • x) : ℝ) = (2 * Real.pi)⁻¹ * ip p x := by rw [inner_smul_right, Complex.inner]; simp [ip]; ring
    rw [this, show -2 * Real.pi * ((2 * Real.pi)⁻¹ * ip p x) = -ip p x by field_simp]; push_cast; ring
  simp_rw [h1]
  have h2 : ∀ p : ℂ, s p * FT ν p = ∫ x, s p * Complex.exp (-(I * ip p x)) ∂ν := fun p => by rw [integral_const_mul]; rfl
  simp_rw [h2]
  refine integral_integral_swap ?_
  refine (((s.integrable (μ := volume)).norm.comp_fst ν).mono' ?_ (ae_of_all _ fun z => ?_))
  · refine Continuous.aestronglyMeasurable ?_
    have : Continuous fun z : ℂ × ℂ => ip z.1 z.2 := by unfold ip; fun_prop
    have h3 := s.continuous
    change Continuous fun z : ℂ × ℂ => s z.1 * Complex.exp (-(I * ip z.1 z.2)); fun_prop
  · change ‖s z.1 * Complex.exp (-(I * ip z.1 z.2))‖ ≤ _
    rw [norm_mul, show -(I * ((ip z.1 z.2 : ℝ) : ℂ)) = ((-ip z.1 z.2 : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]

/-! ### the data -/

structure SeqD (ν : Bool → ℕ → Measure ℂ) (F : Bool → ℕ → ℂ → ℝ) (s : Bool → ℕ → ℝ) (μ : Measure ℂ) (A : ℝ) : Prop where
  lf : IsLocallyFiniteMeasure μ
  A0 : 0 ≤ A
  fin : ∀ b i, IsFiniteMeasure (ν b i)
  wb : ∀ b i, WB A (ν b i)
  vag : ∀ b, Vague (ν b) μ
  nn : ∀ b i p, 0 ≤ F b i p
  ft : ∀ b i p, FT (ν b i) p = F b i p
  d4 : ∀ b i, D4 (F b i)
  s0 : ∀ b i, 0 < s b i
  sl : ∀ b, Tendsto (s b) atTop (𝓝 0)
  fr : ∀ b i, ∃ H, Ker H ∧ ∀ w k : ℝ, F b i (w * fn b + k * fe b) = Fk H (s b i * w) (s b i * k)

/-- the coordinates in the frame -/
noncomputable def cw (b : Bool) (p : ℂ) : ℝ := ip p (fn b)
noncomputable def ck (b : Bool) (p : ℂ) : ℝ := ip p (fe b)
theorem sq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
theorem cwk (b : Bool) (p : ℂ) : p = cw b p * fn b + ck b p * fe b := by
  have h2 : (Real.sqrt 2) ≠ 0 := by positivity
  have h3 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  cases b
  · apply Complex.ext <;> simp [cw, ck, ip, fn, fe]
  · apply Complex.ext <;> simp [cw, ck, ip, fn, fe, Complex.div_ofReal_re, Complex.div_ofReal_im] <;> field_simp <;> rw [h3] <;> ring
theorem cw_sub (b : Bool) (p q : ℂ) : |cw b p - cw b q| ≤ ‖p - q‖ ∧ |ck b p - ck b q| ≤ ‖p - q‖ := by
  have h1 : cw b p - cw b q = ip (p - q) (fn b) := by simp [cw, ip]; ring
  have h2 : ck b p - ck b q = ip (p - q) (fe b) := by simp [ck, ip]; ring
  have h3 : ‖fe b‖ = 1 := by
    cases b
    · simp [fe]
    · have : fe true = conj (fn true) := by simp [fe, fn]
      rw [this, Complex.norm_conj, (fn_ne true).1]
  rw [h1, h2]
  exact ⟨(ip_le _ _).trans (by rw [(fn_ne b).1, mul_one]), (ip_le _ _).trans (by rw [h3, mul_one])⟩

def Good (b : Bool) (p : ℂ) : Prop := cw b p ≠ 0 ∧ ck b p ≠ 0
theorem good_ex {p : ℂ} (hp : p ≠ 0) : ∃ b, Good b p := by
  by_contra hc; rw [not_exists] at hc
  have h2 : (Real.sqrt 2) ≠ 0 := by positivity
  have a : p.re ≠ 0 → p.im = 0 := fun h => by
    by_contra h3; exact hc false ⟨by simpa [cw, ip, fn] using h, by simpa [ck, ip, fe] using h3⟩
  have b : p.re - p.im ≠ 0 → p.re + p.im = 0 := fun h => by
    by_contra h3
    refine hc true ⟨?_, ?_⟩
    · have : cw true p = (p.re - p.im) / Real.sqrt 2 := by simp [cw, ip, fn, Complex.div_ofReal_re, Complex.div_ofReal_im]; ring
      rw [this]; positivity
    · have : ck true p = (p.re + p.im) / Real.sqrt 2 := by simp [ck, ip, fe, Complex.div_ofReal_re, Complex.div_ofReal_im]; ring
      rw [this]; positivity
  by_cases h : p.re = 0
  · refine hp (Complex.ext h ?_)
    by_contra h3
    have h3 : p.im ≠ 0 := h3
    have := b (by rw [h, zero_sub]; exact neg_ne_zero.2 h3); rw [h, zero_add] at this; exact h3 this
  · have h4 := a h; have := b (by rw [h4, sub_zero]; exact h); rw [h4, add_zero] at this; exact h this

/-- the values of a D4 function depend on the absolute values of the coordinates -/
theorem D4.abs {α : Type*} {F : ℂ → α} (h : D4 F) (b : Bool) (x y : ℝ) : F (x * fn b + y * fe b) = F (|x| * fn b + |y| * fe b) ∧ F (x * fn b + y * fe b) = F (y * fn b + x * fe b) := by
  have h2 : (Real.sqrt 2) ≠ 0 := by positivity
  have hI := fun p => (h p).1; have hc := fun p => (h p).2
  have h3 : ∀ p, F (I * conj p) = F p := fun p => by rw [hI, hc]
  have h4 : ∀ p, F (-conj p) = F p := fun p => by rw [show -conj p = I * (I * conj p) by rw [← mul_assoc, Complex.I_mul_I]; ring, hI, hI, hc]
  have h5 : ∀ p, F (-(I * conj p)) = F p := fun p => by rw [show -(I * conj p) = I * (I * (I * conj p)) by rw [← mul_assoc I I, Complex.I_mul_I]; ring, hI, hI, h3]
  have s1 : ∀ x y : ℝ, F (((-x : ℝ) : ℂ) * fn b + y * fe b) = F (x * fn b + y * fe b) := fun x y => by
    cases b
    · rw [← h4 (x * fn false + y * fe false)]; congr 1; apply Complex.ext <;> simp [fn, fe]
    · rw [← h3 (x * fn true + y * fe true)]; congr 1; apply Complex.ext <;> simp [fn, fe, Complex.div_ofReal_re, Complex.div_ofReal_im] <;> ring
  have s2 : ∀ x y : ℝ, F ((x : ℂ) * fn b + ((-y : ℝ) : ℂ) * fe b) = F (x * fn b + y * fe b) := fun x y => by
    cases b
    · rw [← hc (x * fn false + y * fe false)]; congr 1; apply Complex.ext <;> simp [fn, fe]
    · rw [← h5 (x * fn true + y * fe true)]; congr 1; apply Complex.ext <;> simp [fn, fe, Complex.div_ofReal_re, Complex.div_ofReal_im] <;> ring
  constructor
  · rcases abs_cases x with ⟨e, -⟩ | ⟨e, -⟩ <;> rcases abs_cases y with ⟨e', -⟩ | ⟨e', -⟩ <;> rw [e, e']
    · rw [s2]
    · rw [s1]
    · rw [s1, s2]
  · cases b
    · rw [← h3 (x * fn false + y * fe false)]; congr 1; apply Complex.ext <;> simp [fn, fe]
    · rw [← hc (x * fn true + y * fe true)]; congr 1; apply Complex.ext <;> simp [fn, fe, Complex.div_ofReal_re, Complex.div_ofReal_im] <;> ring

variable {ν : Bool → ℕ → Measure ℂ} {F : Bool → ℕ → ℂ → ℝ} {s : Bool → ℕ → ℝ} {μ : Measure ℂ} {A : ℝ}

theorem SeqD.cont (h : SeqD ν F s μ A) (b : Bool) (i : ℕ) : Continuous (F b i) := by
  have := h.fin b i
  have e : F b i = fun p => (FT (ν b i) p).re := by funext p; rw [h.ft, Complex.ofReal_re]
  rw [e]; exact Complex.continuous_re.comp (FT_cont _)

theorem SeqD.har1 (h : SeqD ν F s μ A) (b : Bool) (i : ℕ) {θ x x' y M : ℝ} (hθ : 1 ≤ θ) (hx : 0 < x) (hx' : 0 < x') (h1 : x ≤ θ * x') (h2 : x' ≤ θ * x) (hM : x ≤ M) (hM' : x' ≤ M) (hs : s b i * M ≤ 1) :
    F b i (x * fn b + y * fe b) ≤ θ ^ 2 * F b i (x' * fn b + y * fe b) := by
  obtain ⟨H, hH, hF⟩ := h.fr b i
  have hs0 := h.s0 b i
  rw [hF, hF]
  rcases le_total x x' with hc | hc
  · obtain ⟨a1, a2, a3⟩ := hH.har (s b i * y) (w := s b i * x) (w' := s b i * x') (by positivity) (by gcongr) ((by gcongr : s b i * x' ≤ s b i * M).trans hs)
    have n' : 0 ≤ Fk H (s b i * x') (s b i * y) := by rw [← hF]; exact h.nn _ _ _
    refine a2.trans (mul_le_mul_of_nonneg_right ?_ n')
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    rw [mul_div_mul_left _ _ hs0.ne', div_le_iff₀ hx]; exact h2
  · obtain ⟨a1, a2, a3⟩ := hH.har (s b i * y) (w := s b i * x') (w' := s b i * x) (by positivity) (by gcongr) ((by gcongr : s b i * x ≤ s b i * M).trans hs)
    refine a3.trans (mul_le_mul_of_nonneg_right ?_ a1)
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    rw [mul_div_mul_left _ _ hs0.ne', div_le_iff₀ hx']; exact h1

/-- the Harnack inequality in both coordinates -/
theorem SeqD.har (h : SeqD ν F s μ A) (b : Bool) (i : ℕ) {θ M : ℝ} {p q : ℂ} (hθ : 1 ≤ θ) (hp : Good b p) (hq : Good b q) (h1 : |cw b p| ≤ θ * |cw b q|) (h2 : |cw b q| ≤ θ * |cw b p|) (h3 : |ck b p| ≤ θ * |ck b q|) (h4 : |ck b q| ≤ θ * |ck b p|)
    (m1 : |cw b p| ≤ M) (m2 : |cw b q| ≤ M) (m3 : |ck b p| ≤ M) (m4 : |ck b q| ≤ M) (hs : s b i * M ≤ 1) : F b i p ≤ θ ^ 4 * F b i q := by
  have hD := h.d4 b i
  have e : ∀ p, F b i p = F b i ((|cw b p| : ℝ) * fn b + (|ck b p| : ℝ) * fe b) := fun p => by
    have := (hD.abs b (cw b p) (ck b p)).1; rwa [← cwk b p] at this
  rw [e p, e q]
  have a := h.har1 b i (y := |ck b p|) hθ (abs_pos.2 hp.1) (abs_pos.2 hq.1) h1 h2 m1 m2 hs
  have c := h.har1 b i (y := |cw b q|) hθ (abs_pos.2 hp.2) (abs_pos.2 hq.2) h3 h4 m3 m4 hs
  rw [← (hD.abs b |cw b q| |ck b p|).2, ← (hD.abs b |cw b q| |ck b q|).2] at c
  calc _ ≤ _ := a
    _ ≤ θ ^ 2 * (θ ^ 2 * _) := by gcongr
    _ = _ := by ring

/-- the ball around a good point -/
theorem ball_good {b : Bool} {p : ℂ} {θ t : ℝ} (hθ : 1 < θ) (ht : 0 < t) (h1 : t ≤ |cw b p|) (h2 : t ≤ |ck b p|) {q : ℂ} (hq : ‖q - p‖ ≤ t * (1 - 1 / θ)) :
    Good b q ∧ (|cw b p| ≤ θ * |cw b q| ∧ |cw b q| ≤ θ * |cw b p|) ∧ |ck b p| ≤ θ * |ck b q| ∧ |ck b q| ≤ θ * |ck b p| := by
  have hθ0 : 0 < θ := by linarith
  have key : ∀ x y : ℝ, t ≤ |x| → |y - x| ≤ t * (1 - 1 / θ) → y ≠ 0 ∧ |x| ≤ θ * |y| ∧ |y| ≤ θ * |x| := fun x y hx hy => by
    have a1 : 0 ≤ 1 - 1 / θ := by rw [sub_nonneg, div_le_one hθ0]; exact hθ.le
    have a2 : |y - x| ≤ |x| * (1 - 1 / θ) := hy.trans (by gcongr)
    have a3 := abs_sub_abs_le_abs_sub x y; rw [abs_sub_comm] at a3
    have a4 := abs_sub_abs_le_abs_sub y x
    have a5 : |x| / θ ≤ |y| := by have : |x| * (1 - 1 / θ) = |x| - |x| / θ := by { ring }
                                  linarith
    have hx0 : 0 < |x| := ht.trans_le hx
    refine ⟨abs_pos.1 (lt_of_lt_of_le (by positivity) a5), by rw [div_le_iff₀ hθ0] at a5; linarith, ?_⟩
    have a6 : 2 ≤ θ + 1 / θ := by rw [← sub_nonneg, show θ + 1 / θ - 2 = (θ - 1) ^ 2 / θ by field_simp; ring]; positivity
    calc |y| ≤ |x| * (2 - 1 / θ) := by linarith
      _ ≤ |x| * θ := by gcongr; linarith
      _ = _ := mul_comm _ _
  have hs := cw_sub b q p
  obtain ⟨a1, a2, a3⟩ := key _ _ h1 (hs.1.trans hq); obtain ⟨b1, b2, b3⟩ := key _ _ h2 (hs.2.trans hq)
  exact ⟨⟨a1, b1⟩, ⟨a2, a3⟩, b2, b3⟩

/-- an explicit bound -/
theorem SeqD.up (h : SeqD ν F s μ A) (b : Bool) (i : ℕ) {t M : ℝ} {p : ℂ} (ht : 0 < t) (ht1 : t ≤ 1) (h1 : t ≤ |cw b p|) (h2 : t ≤ |ck b p|) (m1 : |cw b p| ≤ M) (m2 : |ck b p| ≤ M) (hs : s b i * (2 * M) ≤ 1) :
    F b i p ≤ 3072 * A / t ^ 2 := by
  have := h.fin b i
  obtain ⟨g1, g2⟩ := FT_ball h.A0 (h.wb b i) (h.nn b i) (h.ft b i) p
  have hsub : ∀ q ∈ Metric.closedBall p (t / 2), F b i p ≤ 48 * (Real.exp (-‖q - p‖ ^ 2) * F b i q) := fun q hq => by
    rw [mem_closedBall_iff_norm] at hq
    obtain ⟨c1, c2, c3⟩ := ball_good (θ := 2) (by norm_num) ht h1 h2 (q := q) (by linarith)
    have hp : Good b p := ⟨abs_pos.1 (ht.trans_le h1), abs_pos.1 (ht.trans_le h2)⟩
    have h3 := h.har b i (θ := 2) (M := 2 * M) (by norm_num) hp c1 c2.1 c2.2 c3.1 c3.2 (by linarith [abs_nonneg (cw b p)]) (by linarith [c2.2]) (by linarith [abs_nonneg (ck b p)]) (by linarith [c3.2]) hs
    have h4 : (1 : ℝ) ≤ 3 * Real.exp (-‖q - p‖ ^ 2) := by
      have h5 : ‖q - p‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (by linarith)
      have h6 : Real.exp (-1) ≤ Real.exp (-‖q - p‖ ^ 2) := Real.exp_le_exp.2 (by linarith)
      have h7 : (1 : ℝ) / 3 ≤ Real.exp (-1) := by rw [Real.exp_neg, ← one_div]; exact one_div_le_one_div_of_le (Real.exp_pos _) (by linarith [Real.exp_one_lt_d9])
      linarith
    have := h.nn b i q
    calc _ ≤ 16 * F b i q * 1 := by linarith
      _ ≤ 16 * F b i q * (3 * Real.exp (-‖q - p‖ ^ 2)) := by gcongr
      _ = _ := by ring
  have hvol : volume.real (Metric.closedBall p (t / 2)) = Real.pi * t ^ 2 / 4 := by
    rw [Measure.real, Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity)]; simp; ring
  have h3 : Real.pi * t ^ 2 / 4 * F b i p ≤ 48 * (16 * Real.pi * A) := by
    calc _ = ∫ _q in Metric.closedBall p (t / 2), F b i p := by rw [setIntegral_const, hvol, smul_eq_mul]
      _ ≤ ∫ q in Metric.closedBall p (t / 2), 48 * (Real.exp (-‖q - p‖ ^ 2) * F b i q) :=
          setIntegral_mono_on (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne) (g1.const_mul 48).integrableOn measurableSet_closedBall hsub
      _ ≤ ∫ q, 48 * (Real.exp (-‖q - p‖ ^ 2) * F b i q) := setIntegral_le_integral (g1.const_mul 48) (ae_of_all _ fun q => by have := h.nn b i q; positivity)
      _ ≤ _ := by rw [integral_const_mul]; gcongr
  rw [le_div_iff₀ (by positivity)]
  have hpi := Real.pi_pos
  have h4 : Real.pi * (F b i p * t ^ 2) ≤ Real.pi * (3072 * A) := by linarith
  exact le_of_mul_le_mul_left h4 hpi

/-- smooth test functions: the same limit for both sequences -/
theorem SeqD.test (h : SeqD ν F s μ A) {φ : ℂ → ℝ} (h1 : ContDiff ℝ ∞ φ) (h2 : HasCompactSupport φ) : ∃ L : ℝ, ∀ b, Tendsto (fun i => ∫ p, φ p * F b i p) atTop (𝓝 L) := by
  have h2' : HasCompactSupport fun p => (φ p : ℂ) := h2.comp_left Complex.ofReal_zero
  let S : SchwartzMap ℂ ℂ := h2'.toSchwartzMap (Complex.ofRealCLM.contDiff.comp h1)
  have hS : ∀ p, S p = φ p := fun p => rfl
  obtain ⟨C, hC, hb⟩ := schw_wQ (𝓕 S)
  let T : ℂ → ℝ := fun x => (𝓕 S ((2 * Real.pi)⁻¹ • x)).re
  have hTc : Continuous T := Complex.continuous_re.comp ((𝓕 S).continuous.comp (continuous_const_smul _))
  have hpi := Real.pi_gt_three
  -- the decay with the scaled argument
  have hT : ∀ x, |T x| ≤ (C * (2 * Real.pi) ^ 5) * wQ x / (1 + ‖x‖) := fun x => by
    refine (Complex.abs_re_le_norm _).trans ((hb _).trans ?_)
    set a := (2 * Real.pi)⁻¹ with ha
    have ha0 : 0 < a := by positivity
    have ha1 : a ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have e1 : wQ (a • x) ≤ (2 * Real.pi) ^ 4 * wQ x := by
      have k : ∀ y : ℝ, 1 + y ^ 2 ≤ (2 * Real.pi) ^ 2 * (1 + (a * y) ^ 2) := fun y => by
        have : (2 * Real.pi) * a = 1 := by rw [ha]; field_simp
        rw [mul_add, mul_pow a, ← mul_assoc, ← mul_pow, this]; nlinarith
      unfold wQ
      rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have k1 := k x.re; have k2 := k x.im
      simp only [Complex.real_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
      calc _ = (1 + x.re ^ 2) * (1 + x.im ^ 2) := one_mul _
        _ ≤ ((2 * Real.pi) ^ 2 * (1 + (a * x.re) ^ 2)) * ((2 * Real.pi) ^ 2 * (1 + (a * x.im) ^ 2)) := by gcongr
        _ = _ := by ring
    have e2 : 1 + ‖x‖ ≤ (2 * Real.pi) * (1 + ‖a • x‖) := by
      rw [norm_smul, Real.norm_of_nonneg ha0.le, mul_add, ← mul_assoc, show 2 * Real.pi * a = 1 by rw [ha]; field_simp]; linarith
    have := (wQ_pos x).le; have := (wQ_pos (a • x)).le
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc C * wQ (a • x) * (1 + ‖x‖) ≤ C * ((2 * Real.pi) ^ 4 * wQ x) * ((2 * Real.pi) * (1 + ‖a • x‖)) := by gcongr
      _ = _ := by ring
  haveI := h.lf
  refine ⟨∫ x, T x ∂μ, fun b => ?_⟩
  refine ((h.vag b).lim h.A0 (Eventually.of_forall fun i => h.wb b i) hTc (by positivity) hT).congr fun i => ?_
  haveI := h.fin b i
  have e1 := FT_schw S (ν b i)
  simp_rw [h.ft, hS] at e1
  have e2 : ∫ p, (φ p : ℂ) * (F b i p : ℂ) = ((∫ p, φ p * F b i p : ℝ) : ℂ) := by rw [← integral_complex_ofReal]; simp
  rw [e2] at e1
  have hint : Integrable (fun x => 𝓕 S ((2 * Real.pi)⁻¹ • x)) (ν b i) :=
    Integrable.of_bound ((𝓕 S).continuous.comp (continuous_const_smul _)).aestronglyMeasurable (C := C) (ae_of_all _ fun x => (hb _).trans (by
      have := wQ_le ((2 * Real.pi)⁻¹ • x); have := (wQ_pos ((2 * Real.pi)⁻¹ • x)).le
      rw [div_le_iff₀ (by positivity)]
      calc _ ≤ C * 1 := by gcongr
        _ ≤ _ := by gcongr; linarith [norm_nonneg ((2 * Real.pi)⁻¹ • x)]))
  have e3 := congrArg Complex.re e1
  rw [Complex.ofReal_re] at e3; rw [e3]
  exact (integral_re hint)

end Fences.LS

import Fences.LsC3

/-! [Theorem 25.4] -/

namespace Fences.LS
open Filter Topology MeasureTheory ComplexConjugate
open Complex (I)

variable {δ : ℝ}

theorem H4_D4 (p : ℂ) : H4 (I * p) = H4 p ∧ H4 (conj p) = H4 p := by
  constructor <;> simp [H4] <;> ring

/-- the Fourier transform of `H₄` times the second density -/
theorem FT_H4 (p : ℂ) : Integrable (fun x : ℂ => Complex.exp (-(I * ip p x)) * (H4 x * sup W4 x : ℝ)) ∧
    ∫ x : ℂ, Complex.exp (-(I * ip p x)) * (H4 x * sup W4 x : ℝ) = ((H4 p * (4 + ‖p‖ ^ 2) ^ (-5 : ℝ) : ℝ) : ℂ) := by
  obtain ⟨i1, v1⟩ := FT_4 p
  obtain ⟨i2, v2⟩ := FT_4 (-p)
  have hre : ∀ z : ℂ, ((z.re : ℝ) : ℂ) = (z + conj z) / 2 := fun z => Complex.re_eq_add_conj z
  have e : ∀ x : ℂ, Complex.exp (-(I * ip p x)) * (H4 x * sup W4 x : ℝ) = (x ^ 4 * (Complex.exp (-(I * ip p x)) * sup W4 x) + conj (x ^ 4 * (Complex.exp (-(I * ip (-p) x)) * sup W4 x))) / 2 := fun x => by
    have e1 : conj (Complex.exp (-(I * ip (-p) x))) = Complex.exp (-(I * ip p x)) := by
      rw [← Complex.exp_conj]; congr 1; simp [ip]; ring
    rw [map_mul, map_mul, e1, Complex.conj_ofReal, Complex.ofReal_mul, H4_eq, hre]; ring
  have i3 : Integrable (fun x : ℂ => conj (x ^ 4 * (Complex.exp (-(I * ip (-p) x)) * sup W4 x))) := Complex.conjCLE.toContinuousLinearMap.integrable_comp i2
  constructor
  · rw [show (fun x : ℂ => Complex.exp (-(I * ip p x)) * (H4 x * sup W4 x : ℝ)) = _ from funext e]
    exact (i1.add i3).div_const 2
  · rw [integral_congr_ae (Eventually.of_forall e), integral_div, integral_add i1 i3, integral_conj, v1, v2]
    rw [norm_neg, map_mul, Complex.conj_ofReal, Complex.ofReal_mul, H4_eq, hre]
    simp only [map_pow, map_neg]; ring

/-- the positive density -/
noncomputable def gsh (a ε : ℝ) (x : ℂ) : ℝ := sup (Wa a) x + ε * (H4 x * sup W4 x)

theorem gsh_FT {a : ℝ} (ha : 0 < a) (ε : ℝ) (p : ℂ) : Integrable (fun x : ℂ => Complex.exp (-(I * ip p x)) * gsh a ε x) ∧
    ((Csh a ε p : ℝ) : ℂ) = ∫ x : ℂ, Complex.exp (-(I * ip p x)) * gsh a ε x := by
  obtain ⟨i1, v1⟩ := FT_a ha p
  obtain ⟨i2, v2⟩ := FT_H4 p
  have e : ∀ x : ℂ, Complex.exp (-(I * ip p x)) * gsh a ε x = Complex.exp (-(I * ip p x)) * sup (Wa a) x + ε * (Complex.exp (-(I * ip p x)) * (H4 x * sup W4 x : ℝ)) := fun x => by
    unfold gsh; push_cast; ring
  constructor
  · rw [show (fun x : ℂ => Complex.exp (-(I * ip p x)) * gsh a ε x) = _ from funext e]
    exact i1.add (i2.const_mul _)
  · rw [integral_congr_ae (Eventually.of_forall e), integral_add i1 (i2.const_mul _), integral_const_mul, v1, v2]
    unfold Csh; push_cast; ring

theorem gsh_int {a : ℝ} (ha : 0 < a) (ε : ℝ) : Integrable (gsh a ε) := by
  have := (gsh_FT ha ε 0).1
  simp only [ip, Complex.zero_re, zero_mul, Complex.zero_im, add_zero, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, one_mul] at this
  exact this.re.congr (Eventually.of_forall fun x => by simp)

/-! ### the continuation -/

noncomputable def sgb (b : Bool) : ℝ := if b then -1 else 1

noncomputable def Ssh (a ε : ℝ) (b : Bool) (k : ℝ) (Z : ℂ) : ℂ :=
  (1 + k ^ 2 * (Z + 1)) ^ (-a : ℂ) + ε * sgb b * k ^ 4 * (Z ^ 2 - 6 * Z + 1) * (4 + k ^ 2 * (Z + 1)) ^ (-5 : ℂ)

theorem pt_norm (b : Bool) (k : ℝ) {x : ℝ} (hx : 0 < x) : ‖(k * (Real.sqrt x * fn b + fe b) : ℂ)‖ ^ 2 = k ^ 2 * (x + 1) ∧
    H4 (k * (Real.sqrt x * fn b + fe b)) = sgb b * k ^ 4 * (x ^ 2 - 6 * x + 1) := by
  have h1 := Real.sq_sqrt hx.le
  have h3 : Real.sqrt x ^ 4 = x ^ 2 := by rw [show Real.sqrt x ^ 4 = (Real.sqrt x ^ 2) ^ 2 by ring, h1]
  cases b
  · constructor
    · rw [Complex.sq_norm, Complex.normSq_apply]; simp [fn, fe]; linear_combination k ^ 2 * h1
    · simp [H4, fn, fe, sgb]; linear_combination k ^ 4 * h3 - 6 * k ^ 4 * h1
  · have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h4 : (Real.sqrt 2) ^ 4 = 4 := by rw [show Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 by ring, h2]; norm_num
    have hs : Real.sqrt 2 ≠ 0 := by positivity
    have hre : (k * (Real.sqrt x * fn true + fe true) : ℂ).re = k * (Real.sqrt x + 1) / Real.sqrt 2 := by
      simp only [fn, fe, ite_true, Complex.re_ofReal_mul, Complex.add_re, Complex.div_ofReal_re]; simp; ring
    have him : (k * (Real.sqrt x * fn true + fe true) : ℂ).im = k * (1 - Real.sqrt x) / Real.sqrt 2 := by
      simp only [fn, fe, ite_true, Complex.im_ofReal_mul, Complex.add_im, Complex.div_ofReal_im]; simp; ring
    constructor
    · rw [Complex.sq_norm, Complex.normSq_apply, hre, him]; field_simp; rw [h2]; linear_combination (2 * k ^ 2) * h1
    · rw [H4, hre, him]; simp only [sgb, ite_true, div_pow, h4, h2]; field_simp; linear_combination (-16 * k ^ 4) * h3 + 96 * k ^ 4 * h1

theorem slit_add {k M : ℝ} (hk : 0 < k) (hM : 0 < M) {Z : ℂ} (hZ : Z ∈ Complex.slitPlane) : (M + k ^ 2 * (Z + 1) : ℂ) ∈ Complex.slitPlane := by
  rw [show (M + k ^ 2 * (Z + 1) : ℂ) = ((M + k ^ 2 : ℝ) : ℂ) + ((k ^ 2 : ℝ) : ℂ) * Z by push_cast; ring]
  rcases hZ with h | h
  · left; rw [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul]; positivity
  · right; rw [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, zero_add]; exact mul_ne_zero (by positivity) h

theorem Ssh_diff (a ε : ℝ) (b : Bool) {k : ℝ} (hk : 0 < k) : DifferentiableOn ℂ (Ssh a ε b k) Complex.slitPlane := by
  intro Z hZ
  have h1 := slit_add hk one_pos hZ
  have h4 := slit_add hk (show (0 : ℝ) < 4 by norm_num) hZ
  push_cast at h1 h4
  unfold Ssh
  refine DifferentiableAt.differentiableWithinAt (DifferentiableAt.add ?_ (DifferentiableAt.mul (by fun_prop) ?_))
  · exact DifferentiableAt.cpow_const (by fun_prop) h1
  · exact DifferentiableAt.cpow_const (by fun_prop) h4

theorem Ssh_real (a ε : ℝ) (b : Bool) {k : ℝ} (x : ℝ) (hx : 0 < x) : Ssh a ε b k x = Csh a ε (k * (Real.sqrt x * fn b + fe b)) := by
  obtain ⟨h1, h2⟩ := pt_norm b k hx
  unfold Ssh Csh
  rw [h1, h2]
  have p1 : 0 ≤ 1 + k ^ 2 * (x + 1) := by positivity
  have p4 : 0 ≤ 4 + k ^ 2 * (x + 1) := by positivity
  push_cast [Complex.ofReal_cpow p1, Complex.ofReal_cpow p4]; ring

/-- `|M + ζ|` is comparable with `M + |ζ|` in the strip -/
theorem away (h0 : 0 < δ) (h : δ < Real.pi / 8) {k M : ℝ} (hM : 0 < M) {u : ℂ} (hu : u ∈ Sig δ) :
    (1 - Real.cos (Real.pi / 4 - 2 * δ)) / 2 * (M + k ^ 2 / ‖Complex.sin u‖ ^ 2) ≤ ‖(M + k ^ 2 * (Complex.cot u ^ 2 + 1) : ℂ)‖ := by
  have hpi := Real.pi_pos
  have hs := sin_ne h hu
  have hn : 0 < ‖Complex.sin u‖ := norm_pos_iff.2 hs
  have hx := abs_lt.1 (mem_sig.1 hu)
  set κ := Real.cos (Real.pi / 4 - 2 * δ) with hκ
  have k1 : κ ≤ 1 := Real.cos_le_one _
  have k0 : 0 ≤ κ := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  set q := k ^ 2 / ‖Complex.sin u‖ ^ 2 with hq
  have hq0 : 0 ≤ q := by positivity
  rw [cot_add_one hs]
  -- real part of `sin² u`
  have h2 : -κ * ‖Complex.sin u‖ ^ 2 ≤ (Complex.sin u ^ 2).re := by
    rw [Complex.sq_norm, Complex.normSq_apply, sin_parts, pow_two, Complex.mul_re]
    simp only
    have a1 := Real.sin_sq_add_cos_sq u.re
    have a2 := Real.cosh_sq u.im
    have a3 : Real.cos (2 * u.re) ≤ κ := by
      rw [hκ, ← Real.cos_abs (2 * u.re)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by rw [abs_le]; constructor <;> linarith [hx.1, hx.2]) (by linarith [le_abs_self (2 * u.re), hx.1])
    rw [Real.cos_two_mul'] at a3
    have e1 : Real.sin u.re * Real.cosh u.im * (Real.sin u.re * Real.cosh u.im) - Real.cos u.re * Real.sinh u.im * (Real.cos u.re * Real.sinh u.im) =
        Real.sin u.re ^ 2 - Real.sinh u.im ^ 2 * (Real.cos u.re ^ 2 - Real.sin u.re ^ 2) := by linear_combination Real.sin u.re ^ 2 * a2
    have e2 : Real.sin u.re * Real.cosh u.im * (Real.sin u.re * Real.cosh u.im) + Real.cos u.re * Real.sinh u.im * (Real.cos u.re * Real.sinh u.im) =
        Real.sin u.re ^ 2 + Real.sinh u.im ^ 2 := by linear_combination Real.sin u.re ^ 2 * a2 + Real.sinh u.im ^ 2 * a1
    rw [e1, e2]
    nlinarith [sq_nonneg (Real.sinh u.im), sq_nonneg (Real.sin u.re), mul_nonneg k0 (sq_nonneg (Real.sin u.re)), mul_le_mul_of_nonneg_left a3 (sq_nonneg (Real.sinh u.im))]
  set ζ : ℂ := k ^ 2 * (1 / Complex.sin u ^ 2) with hζ
  have h3 : ‖ζ‖ = q := by rw [hζ, norm_mul, norm_div, norm_one, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, hq]; ring
  have h4 : -κ * q ≤ ζ.re := by
    have : ζ.re = q * ((Complex.sin u ^ 2).re / ‖Complex.sin u‖ ^ 2) := by
      rw [hζ, ← Complex.ofReal_pow, Complex.re_ofReal_mul, one_div, Complex.inv_re, ← Complex.sq_norm, norm_pow, hq]; field_simp
    rw [this]
    have : -κ ≤ (Complex.sin u ^ 2).re / ‖Complex.sin u‖ ^ 2 := by rw [le_div_iff₀ (by positivity)]; exact h2
    nlinarith
  have h5 : ‖(M + ζ : ℂ)‖ ^ 2 = M ^ 2 + 2 * M * ζ.re + q ^ 2 := by
    rw [← h3, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]; simp; ring
  refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
  rw [h5]
  have h6 : (1 - κ) * (M ^ 2 + q ^ 2) ≤ M ^ 2 + 2 * M * ζ.re + q ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left h4 hM.le, mul_nonneg k0 (sq_nonneg (M - q))]
  refine le_trans ?_ h6
  have h7 : ((1 - κ) / 2 * (M + q)) ^ 2 = (1 - κ) * ((1 - κ) / 4 * (M + q) ^ 2) := by ring
  rw [h7]
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  nlinarith [sq_nonneg (M - q), mul_nonneg k0 (sq_nonneg (M + q))]

theorem norm_cpow_neg {z : ℂ} (hz : z ≠ 0) (a : ℝ) : ‖z ^ (-a : ℂ)‖ = ‖z‖ ^ (-a) := by
  rw [Complex.norm_cpow_of_ne_zero hz]; simp

/-- the main estimate -/
theorem Ssh_le (h0 : 0 < δ) (h : δ < Real.pi / 8) {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) : ∃ A > 0, ∀ (b : Bool) (k : ℝ), 0 < k → ∀ u ∈ Sig δ,
    ‖Ssh a ε b k (Complex.cot u ^ 2)‖ ≤ A * (1 + ‖Complex.sin u‖ ^ 4) := by
  have hpi := Real.pi_pos
  set c := (1 - Real.cos (Real.pi / 4 - 2 * δ)) / 2 with hc
  have hc0 : 0 < c := by
    have : Real.cos (Real.pi / 4 - 2 * δ) < Real.cos 0 := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) (by linarith)
    rw [Real.cos_zero] at this; linarith
  refine ⟨c ^ (-a) + 12 * ε * c ^ (-5 : ℝ), by positivity, fun b k hk u hu => ?_⟩
  have hs := sin_ne h hu
  have hn : 0 < ‖Complex.sin u‖ := norm_pos_iff.2 hs
  set t := ‖Complex.sin u‖ with ht
  set Q := k ^ 2 / t ^ 2 with hQ
  have hQ0 : 0 < Q := by positivity
  have a1 := away h0 h (k := k) one_pos hu
  have a4 := away h0 h (k := k) (show (0 : ℝ) < 4 by norm_num) hu
  rw [← hc, ← ht, ← hQ] at a1 a4
  push_cast at a1 a4
  have l1 : c ≤ ‖(1 + k ^ 2 * (Complex.cot u ^ 2 + 1) : ℂ)‖ := le_trans (by nlinarith) a1
  have n1 : (1 + k ^ 2 * (Complex.cot u ^ 2 + 1) : ℂ) ≠ 0 := norm_pos_iff.1 (hc0.trans_le l1)
  have n4 : (4 + k ^ 2 * (Complex.cot u ^ 2 + 1) : ℂ) ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by positivity) a4)
  have b1 : ‖(1 + k ^ 2 * (Complex.cot u ^ 2 + 1) : ℂ) ^ (-a : ℂ)‖ ≤ c ^ (-a) := by
    rw [norm_cpow_neg n1]; exact Real.rpow_le_rpow_of_nonpos hc0 l1 (by linarith)
  have b4 : ‖(4 + k ^ 2 * (Complex.cot u ^ 2 + 1) : ℂ) ^ (-5 : ℂ)‖ ≤ c ^ (-5 : ℝ) * (4 + Q) ^ (-5 : ℝ) := by
    have := norm_cpow_neg n4 5
    push_cast at this
    rw [this, ← Real.mul_rpow hc0.le (by positivity)]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) a4 (by norm_num)
  have b2 : ‖(k ^ 4 * ((Complex.cot u ^ 2) ^ 2 - 6 * Complex.cot u ^ 2 + 1) : ℂ)‖ ≤ 12 * Q ^ 2 * (1 + t ^ 4) := by
    have e : (Complex.cot u ^ 2) ^ 2 - 6 * Complex.cot u ^ 2 + 1 = (1 / Complex.sin u ^ 2) ^ 2 - 8 * (1 / Complex.sin u ^ 2) + 8 := by rw [← cot_add_one hs]; ring
    have n0 : ‖1 / Complex.sin u ^ 2‖ = 1 / t ^ 2 := by rw [norm_div, norm_one, norm_pow]
    have e3 : ‖(1 / Complex.sin u ^ 2) ^ 2 - 8 * (1 / Complex.sin u ^ 2) + 8‖ ≤ (1 / t ^ 2) ^ 2 + 8 * (1 / t ^ 2) + 8 := by
      refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (le_of_eq ?_)) (le_of_eq (by simp)))
      rw [norm_pow, norm_mul, n0]; simp
    have e4 : ‖(k : ℂ) ^ 4‖ = Q ^ 2 * t ^ 4 := by rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hk.le, hQ]; field_simp
    rw [norm_mul, e, e4]
    calc _ ≤ Q ^ 2 * t ^ 4 * ((1 / t ^ 2) ^ 2 + 8 * (1 / t ^ 2) + 8) := by gcongr
      _ = Q ^ 2 * (1 + 8 * t ^ 2 + 8 * t ^ 4) := by field_simp
      _ ≤ Q ^ 2 * (12 * (1 + t ^ 4)) := by gcongr; nlinarith [sq_nonneg (t ^ 2 - 1)]
      _ = _ := by ring
  have b5 : Q ^ 2 * (4 + Q) ^ (-5 : ℝ) ≤ 1 := by
    rw [Real.rpow_neg (by positivity), show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← div_eq_mul_inv, div_le_one (by positivity)]
    calc Q ^ 2 ≤ (4 + Q) ^ 2 := by gcongr; linarith
      _ ≤ (4 + Q) ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hsg : ‖(sgb b : ℂ)‖ = 1 := by cases b <;> simp [sgb]
  have hc5 : 0 < c ^ (-5 : ℝ) := by positivity
  have hca : 0 < c ^ (-a) := by positivity
  have hq5 : 0 < (4 + Q) ^ (-5 : ℝ) := by positivity
  unfold Ssh
  calc _ ≤ c ^ (-a) + ε * (12 * Q ^ 2 * (1 + t ^ 4)) * (c ^ (-5 : ℝ) * (4 + Q) ^ (-5 : ℝ)) := by
        refine (norm_add_le _ _).trans (add_le_add b1 ?_)
        rw [show (ε * sgb b * k ^ 4 * ((Complex.cot u ^ 2) ^ 2 - 6 * Complex.cot u ^ 2 + 1) : ℂ) = ε * sgb b * (k ^ 4 * ((Complex.cot u ^ 2) ^ 2 - 6 * Complex.cot u ^ 2 + 1)) by ring,
          norm_mul, norm_mul, norm_mul, hsg, mul_one, Complex.norm_real, Real.norm_of_nonneg hε.le]
        gcongr
    _ = c ^ (-a) + 12 * ε * c ^ (-5 : ℝ) * (1 + t ^ 4) * (Q ^ 2 * (4 + Q) ^ (-5 : ℝ)) := by ring
    _ ≤ c ^ (-a) * (1 + t ^ 4) + 12 * ε * c ^ (-5 : ℝ) * (1 + t ^ 4) * 1 := by
        gcongr
        exact le_mul_of_one_le_right hca.le (by linarith [pow_pos hn 4])
    _ = _ := by ring

theorem Om_slit (h : δ < Real.pi / 8) : Om δ ⊆ Complex.slitPlane := by
  rintro _ ⟨u, hu, rfl⟩; exact (sqrt_cot h hu).2

/-- **[Theorem 25.4]** -/
theorem sharp_statement : SharpStatement := by
  intro a ha
  obtain ⟨C, hC, hle⟩ := W4_le ha
  obtain ⟨c, hc0, hlow⟩ := Wa_lower ha
  refine ⟨1 / C, by positivity, fun ε hε hεC => ⟨⟨gsh a ε, gsh_int ha ε, fun x hx => ?_, fun x => ?_, fun p => (gsh_FT ha ε p).2⟩,
    fun b k hk => ⟨Ssh a ε b k, Ssh_diff a ε b hk, fun x hx => Ssh_real a ε b x hx⟩, fun δ h0 h => ?_, fun hr => ?_⟩⟩
  · have h1 := hle x hx
    have h2 : 0 < sup (Wa a) x := lt_of_lt_of_le (by positivity) (hlow x hx)
    have h3 : 0 ≤ sup W4 x := setIntegral_nonneg measurableSet_Ioi fun s hs => by
      have hs : 0 < s := hs
      have := hk_pos s x; have := Real.pi_pos; unfold W4; positivity
    have h4 : |H4 x * sup W4 x| ≤ C * sup (Wa a) x := by
      rw [abs_mul, abs_of_nonneg h3]; exact (mul_le_mul_of_nonneg_right (H4_le x) h3).trans h1
    have h5 : ε * |H4 x * sup W4 x| < sup (Wa a) x := by
      calc _ ≤ ε * (C * sup (Wa a) x) := by gcongr
        _ = (ε * C) * sup (Wa a) x := by ring
        _ < 1 * sup (Wa a) x := by
          refine mul_lt_mul_of_pos_right ?_ h2
          rwa [lt_div_iff₀ hC] at hεC
        _ = _ := one_mul _
    unfold gsh
    have := neg_abs_le (H4 x * sup W4 x)
    nlinarith
  · unfold gsh
    rw [(H4_D4 x).1, (H4_D4 x).2, sup_norm (Wa a) (show ‖I * x‖ = ‖x‖ by simp), sup_norm W4 (show ‖I * x‖ = ‖x‖ by simp), sup_norm (Wa a) (Complex.norm_conj x), sup_norm W4 (Complex.norm_conj x)]
    exact ⟨rfl, rfl⟩
  · obtain ⟨A, hA, hb⟩ := Ssh_le h0 h ha hε
    constructor
    · refine ⟨0, le_rfl, A + 1, by linarith, fun b k hk => ⟨Ssh a ε b k, (Ssh_diff a ε b hk).mono (Om_slit h), fun x hx _ => Ssh_real a ε b x hx, fun u hu => ?_⟩⟩
      unfold Bound2
      rw [neg_zero, Real.rpow_zero]
      refine (hb b k hk u hu).trans ?_
      have e1 : ‖Complex.sin u‖ ^ 4 ≤ Real.exp (4 * |u.im|) := by
        have := pow_le_pow_left₀ (norm_nonneg _) (norm_sin_le u) 4
        rwa [← Real.exp_nat_mul] at this
      have e2 : 1 ≤ Real.exp (4 * |u.im|) := Real.one_le_exp (by positivity)
      show _ ≤ (1 + 1) * ((A + 1) * Real.exp (4 * |u.im|))
      nlinarith
    · refine ⟨A, fun b k hk => ⟨Ssh a ε b k, (Ssh_diff a ε b hk).mono (Om_slit h), fun x hx _ => Ssh_real a ε b x hx, ?_⟩⟩
      rintro _ ⟨u, hu, rfl⟩
      refine (hb b k hk u hu).trans (le_of_eq ?_)
      have hn : 0 < ‖Complex.sin u‖ := norm_pos_iff.2 (sin_ne h hu)
      simp only
      rw [cot_add_one (sin_ne h hu), neg_zero, Real.rpow_zero, mul_one, norm_div, norm_one, norm_pow, Real.rpow_neg (by positivity), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      congr 2; field_simp
  · -- not radial
    have h1 := hr 1 (Complex.exp ((Real.pi / 4 : ℝ) * I)) one_ne_zero (by rw [Complex.norm_exp_ofReal_mul_I, norm_one])
    have h2 : Csh a ε 1 = Csh a ε (Complex.exp ((Real.pi / 4 : ℝ) * I)) := Complex.ofReal_injective h1
    unfold Csh at h2
    have h3 : H4 (Complex.exp ((Real.pi / 4 : ℝ) * I)) = -1 := by
      rw [H4_eq, ← Complex.exp_nat_mul, show ((4 : ℕ) : ℂ) * ((Real.pi / 4 : ℝ) * I) = Real.pi * I by push_cast; ring, Complex.exp_pi_mul_I]; simp
    have h4 : H4 1 = 1 := by simp [H4]
    rw [Complex.norm_exp_ofReal_mul_I, norm_one, h3, h4] at h2
    have h5 : (0 : ℝ) < (4 + 1 ^ 2) ^ (-5 : ℝ) := by positivity
    nlinarith [mul_pos hε h5]

end Fences.LS
#print axioms Fences.LS.sharp_statement

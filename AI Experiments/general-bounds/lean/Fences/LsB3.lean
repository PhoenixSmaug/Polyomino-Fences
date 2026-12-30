import Fences.LsB2

/-! [Theorem 26.3], conclusion -/

namespace Fences.LS
open Filter Topology MeasureTheory ComplexConjugate
open Complex (I)

variable {δ : ℝ}

theorem sin_parts (u : ℂ) : Complex.sin u = ⟨Real.sin u.re * Real.cosh u.im, Real.cos u.re * Real.sinh u.im⟩ := by
  rw [Complex.sin_eq]
  apply Complex.ext <;> simp [Complex.sin_ofReal_re, Complex.cos_ofReal_re, Complex.sinh_ofReal_re, Complex.cosh_ofReal_re, Complex.sin_ofReal_im, Complex.cos_ofReal_im,
    Complex.sinh_ofReal_im, Complex.cosh_ofReal_im]
theorem cos_parts (u : ℂ) : Complex.cos u = ⟨Real.cos u.re * Real.cosh u.im, -(Real.sin u.re * Real.sinh u.im)⟩ := by
  rw [Complex.cos_eq]
  apply Complex.ext <;> simp [Complex.sin_ofReal_re, Complex.cos_ofReal_re, Complex.sinh_ofReal_re, Complex.cosh_ofReal_re, Complex.sin_ofReal_im, Complex.cos_ofReal_im,
    Complex.sinh_ofReal_im, Complex.cosh_ofReal_im]

theorem R_formula (β : ℝ) {u : ℂ} (hs : Complex.sin u ≠ 0) :
    ((1 + I * Complex.cot u) * Complex.exp ((-β : ℝ) * I)).re = (Real.exp (2 * u.im) * Real.cos β - Real.cos (2 * u.re + β)) / 2 / ‖Complex.sin u‖ ^ 2 := by
  have hn : Complex.normSq (Complex.sin u) ≠ 0 := by simpa [Complex.normSq_eq_zero] using hs
  have e1 : (1 + I * Complex.cot u) * Complex.exp ((-β : ℝ) * I) = ((Complex.normSq (Complex.sin u))⁻¹ : ℝ) * ((Complex.sin u + I * Complex.cos u) * conj (Complex.sin u) * Complex.exp ((-β : ℝ) * I)) := by
    have h2 : (Complex.normSq (Complex.sin u) : ℂ) = Complex.sin u * conj (Complex.sin u) := (Complex.mul_conj _).symm
    have h3 : conj (Complex.sin u) ≠ 0 := by simpa using hs
    rw [Complex.cot_eq_cos_div_sin]; push_cast; rw [h2]; field_simp
  rw [e1, Complex.re_ofReal_mul, Complex.sq_norm]
  have h1 := Real.sin_sq_add_cos_sq u.re
  have h2 := Real.cosh_sq u.im
  have h3 : Real.exp (2 * u.im) = (Real.cosh u.im + Real.sinh u.im) ^ 2 := by rw [Real.cosh_add_sinh, ← Real.exp_nat_mul]; norm_num
  have e2 : ((Complex.sin u + I * Complex.cos u) * conj (Complex.sin u) * Complex.exp ((-β : ℝ) * I)).re = (Real.exp (2 * u.im) * Real.cos β - Real.cos (2 * u.re + β)) / 2 := by
    rw [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg, sin_parts, cos_parts, h3, Real.cos_add, Real.cos_two_mul', Real.sin_two_mul]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im]
    set s := Real.sin u.re; set c := Real.cos u.re; set p := Real.cosh u.im; set q := Real.sinh u.im
    linear_combination ((p + q) ^ 2 / 2 * Real.cos β) * h1 + ((s ^ 2 - c ^ 2) * Real.cos β / 2 + s * c * Real.sin β) * h2
  rw [e2]; field_simp

/-- the estimate for the rotated exponent -/
theorem R_lower (h0 : 0 < δ) (h1 : δ < Real.pi / 12) {u : ℂ} (hu : u ∈ Sig δ) :
    Real.sin (δ / 2) / 2 * Real.exp (-2 * |u.im|) ≤ ((1 + I * Complex.cot u) * Complex.exp ((-(Real.pi / 4 + 5 * δ / 2) : ℝ) * I)).re := by
  have hpi := Real.pi_pos
  have h8 : δ < Real.pi / 8 := by linarith
  have hs := sin_ne h8 hu
  have hn : 0 < ‖Complex.sin u‖ := norm_pos_iff.2 hs
  have hx := abs_lt.1 (mem_sig.1 hu)
  set β := Real.pi / 4 + 5 * δ / 2 with hβ
  have hs0 : 0 < Real.sin (δ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have c1 : Real.sin (δ / 2) ≤ Real.cos β := by
    rw [← Real.cos_pi_div_two_sub]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  have c2 : Real.sin (δ / 2) ≤ -Real.cos (2 * u.re + β) := by
    rw [← Real.cos_pi_sub, ← Real.cos_abs (Real.pi - (2 * u.re + β)), ← Real.cos_pi_div_two_sub]
    refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) (abs_le.2 ⟨by linarith [hx.2], by linarith [hx.1]⟩)
  rw [R_formula β hs, le_div_iff₀ (by positivity)]
  have hE := norm_sin_le u
  have h2 : ‖Complex.sin u‖ ^ 2 * Real.exp (-2 * |u.im|) ≤ 1 := by
    calc _ ≤ Real.exp |u.im| ^ 2 * Real.exp (-2 * |u.im|) := by gcongr
      _ = 1 := by rw [← Real.exp_nat_mul, ← Real.exp_add]; simp
  have h3 := Real.exp_pos (2 * u.im)
  nlinarith

theorem cot_conj' (u : ℂ) : Complex.cot (conj u) = conj (Complex.cot u) := by
  rw [Complex.cot_eq_cos_div_sin, Complex.cot_eq_cos_div_sin, map_div₀, Complex.sin_conj, Complex.cos_conj]

theorem R_lower' (h0 : 0 < δ) (h1 : δ < Real.pi / 12) {u : ℂ} (hu : u ∈ Sig δ) :
    Real.sin (δ / 2) / 2 * Real.exp (-2 * |u.im|) ≤ ((1 - I * Complex.cot u) * Complex.exp ((Real.pi / 4 + 5 * δ / 2 : ℝ) * I)).re := by
  have := R_lower h0 h1 (u := conj u) (by rw [mem_sig] at hu ⊢; simpa using hu)
  rw [Complex.conj_im, abs_neg, cot_conj'] at this
  refine this.trans (le_of_eq ?_)
  rw [← Complex.conj_re]
  congr 1
  simp only [map_mul, map_add, map_one, Complex.conj_I, Complex.conj_conj, ← Complex.exp_conj, Complex.conj_ofReal]
  congr 1
  · ring
  · congr 1; push_cast; ring

/-- `√(cot² u) = cot u` in the strip -/
theorem sqrt_cot (h : δ < Real.pi / 8) {u : ℂ} (hu : u ∈ Sig δ) : (Complex.cot u ^ 2) ^ (1 / 2 : ℂ) = Complex.cot u ∧ Complex.cot u ^ 2 ∈ Complex.slitPlane := by
  have hre := sig_re h hu
  have hs := sin_ne h hu
  have hn : 0 < Complex.normSq (Complex.sin u) := Complex.normSq_pos.2 hs
  have h1 : 0 < (Complex.cot u).re := by
    rw [Complex.cot_eq_cos_div_sin, Complex.div_re, sin_parts, cos_parts]
    rw [sin_parts] at hn
    simp only
    rw [← add_div]
    refine div_pos ?_ hn
    have p1 := Real.sin_pos_of_pos_of_lt_pi hre.1 (by linarith [Real.pi_pos])
    have p2 : 0 < Real.cos u.re := Real.cos_pos_of_mem_Ioo ⟨by linarith, hre.2⟩
    have := Real.cosh_sq u.im
    have e : Real.cos u.re * Real.cosh u.im * (Real.sin u.re * Real.cosh u.im) + -(Real.sin u.re * Real.sinh u.im) * (Real.cos u.re * Real.sinh u.im) = Real.cos u.re * Real.sin u.re := by
      linear_combination (Real.cos u.re * Real.sin u.re) * this
    rw [e]; positivity
  have h2 : |(Complex.cot u).arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl h1)
  have h3 := abs_lt.1 h2
  have hc : Complex.cot u ≠ 0 := fun h0 => by rw [h0] at h1; simp at h1
  constructor
  · have := Complex.pow_cpow_nat_inv (x := Complex.cot u) (n := 2) two_ne_zero (by push_cast; linarith) (by push_cast; linarith)
    simpa using this
  · rw [Complex.mem_slitPlane_iff_arg]
    refine ⟨?_, pow_ne_zero 2 hc⟩
    rw [pow_two, Complex.arg_mul hc hc ⟨by linarith, by linarith⟩]; linarith

/-- powers between two extreme ones -/
theorem rpow_mid {q e M : ℝ} (hq : 0 < q) (h : |e| ≤ M) : q ^ e ≤ q ^ M + q ^ (-M) := by
  have h' := abs_le.1 h
  rcases le_total 1 q with h1 | h1
  · linarith [Real.rpow_le_rpow_of_exponent_le h1 h'.2, Real.rpow_pos_of_pos hq (-M)]
  · linarith [Real.rpow_le_rpow_of_exponent_ge hq h1 h'.1, Real.rpow_pos_of_pos hq M]

theorem sector_alg1 {N s c q E n k : ℝ} (hN : 0 ≤ N) (hs0 : 0 ≤ s) (hc0 : 0 < c) (hq0 : 0 < q) (hE1 : 1 ≤ E) (hn : 0 < n) (b2 : n ≤ E) (hkq : k = q * n) (hcn : c ≤ n) :
    k ^ (-N) + k ^ s ≤ (c ^ (-N) + 1) * (q ^ (-N) + q ^ s) * E ^ s := by
  have p1 : k ^ (-N) ≤ c ^ (-N) * q ^ (-N) := by
    rw [hkq, Real.mul_rpow hq0.le hn.le, mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hc0 hcn (by linarith)) (by positivity)
  have p2 : k ^ s ≤ q ^ s * E ^ s := by
    rw [hkq, Real.mul_rpow hq0.le hn.le]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hn.le b2 hs0) (by positivity)
  have hEs : 1 ≤ E ^ s := Real.one_le_rpow hE1 hs0
  have a1 : 0 < c ^ (-N) := by positivity
  have a2 : 0 < q ^ (-N) := by positivity
  have a3 : 0 < q ^ s := by positivity
  generalize c ^ (-N) = x at *
  generalize q ^ (-N) = y at *
  generalize q ^ s = w at *
  generalize E ^ s = e at *
  have h1 : x * y ≤ x * y * e := le_mul_of_one_le_right (by positivity) hEs
  have h2 : 0 ≤ (x * w + y) * e := by positivity
  calc _ ≤ x * y * e + w * e := by linarith
    _ ≤ (x * y + w) * e + (x * w + y) * e := by linarith
    _ = _ := by ring

theorem sector_alg2 {c q E : ℝ} (hc0 : 0 < c) (hq0 : 0 < q) (hE1 : 1 ≤ E) :
    (c * (q / E))⁻¹ + Real.sqrt Real.pi * (c * (q / E)) ^ (-(1 / 2) : ℝ) ≤ (c⁻¹ + Real.sqrt Real.pi * c ^ (-(1 / 2) : ℝ)) * (q ^ (-1 : ℝ) + q ^ (-(1 / 2) : ℝ)) * E := by
  have hE0 : 0 < E := by linarith
  have e1 : (c * (q / E))⁻¹ = c⁻¹ * q ^ (-1 : ℝ) * E := by rw [Real.rpow_neg_one]; field_simp
  have e2 : (c * (q / E)) ^ (-(1 / 2) : ℝ) = c ^ (-(1 / 2) : ℝ) * q ^ (-(1 / 2) : ℝ) * E ^ (1 / 2 : ℝ) := by
    rw [Real.mul_rpow (by positivity) (by positivity), Real.div_rpow hq0.le (by positivity), Real.rpow_neg (by positivity : 0 ≤ E), div_inv_eq_mul]; ring
  have e3 : E ^ (1 / 2 : ℝ) ≤ E := by
    conv_rhs => rw [← Real.rpow_one E]
    exact Real.rpow_le_rpow_of_exponent_le hE1 (by norm_num)
  rw [e1, e2]
  have ha : 0 < c⁻¹ := by positivity
  have hd : 0 < Real.sqrt Real.pi := by positivity
  have hf : 0 < c ^ (-(1 / 2) : ℝ) := by positivity
  have hp : 0 < q ^ (-1 : ℝ) := by positivity
  have hr : 0 < q ^ (-(1 / 2) : ℝ) := by positivity
  generalize c⁻¹ = a at *
  generalize Real.sqrt Real.pi = d at *
  generalize c ^ (-(1 / 2) : ℝ) = f at *
  generalize q ^ (-1 : ℝ) = p at *
  generalize q ^ (-(1 / 2) : ℝ) = r at *
  have h0 : 0 ≤ a * r * E + d * f * p * E := by positivity
  have h1 : d * (f * r * E ^ (1 / 2 : ℝ)) ≤ d * (f * r * E) := by gcongr
  calc _ ≤ a * p * E + d * (f * r * E) + (a * r * E + d * f * p * E) := by linarith
    _ = _ := by ring

theorem sector_alg (A : ℝ) (hA : 0 ≤ A) {N s c s0 q E n k : ℝ} (hN : 0 ≤ N) (hs0 : 0 ≤ s) (hc0 : 0 < c) (hs00 : 0 < s0) (hq0 : 0 < q) (hE1 : 1 ≤ E) (hn : 0 < n)
    (_b1 : c * E ≤ n) (b2 : n ≤ E) (hkq : k = q * n) (hcn : c ≤ n) :
    2 * A * ((k ^ (-N) + k ^ s) * ((c * s0 * (q / E))⁻¹ + Real.sqrt Real.pi * (c * s0 * (q / E)) ^ (-(1 / 2) : ℝ))) ≤
      (q ^ (N + s + 1) + q ^ (-(N + s + 1))) * (2 * A * (c ^ (-N) + 1) * ((c * s0)⁻¹ + Real.sqrt Real.pi * (c * s0) ^ (-(1 / 2) : ℝ)) * 4 * (E ^ s * E)) := by
  have p3 := sector_alg1 hN hs0 hc0 hq0 hE1 hn b2 hkq hcn
  have p4 := sector_alg2 (c := c * s0) (by positivity) hq0 hE1
  have hE0 : 0 < E := by linarith
  have hmid : ∀ e1 e2 : ℝ, |e1 + e2| ≤ N + s + 1 → q ^ e1 * q ^ e2 ≤ q ^ (N + s + 1) + q ^ (-(N + s + 1)) := fun e1 e2 h => by rw [← Real.rpow_add hq0]; exact rpow_mid hq0 h
  have p5 : (q ^ (-N) + q ^ s) * (q ^ (-1 : ℝ) + q ^ (-(1 / 2) : ℝ)) ≤ 4 * (q ^ (N + s + 1) + q ^ (-(N + s + 1))) := by
    have m1 := hmid (-N) (-1) (abs_le.2 ⟨by linarith, by linarith⟩)
    have m2 := hmid (-N) (-(1 / 2)) (abs_le.2 ⟨by linarith, by linarith⟩)
    have m3 := hmid s (-1) (abs_le.2 ⟨by linarith, by linarith⟩)
    have m4 := hmid s (-(1 / 2)) (abs_le.2 ⟨by linarith, by linarith⟩)
    rw [add_mul, mul_add, mul_add]; linarith
  have g0 : 0 ≤ (c * s0 * (q / E))⁻¹ + Real.sqrt Real.pi * (c * s0 * (q / E)) ^ (-(1 / 2) : ℝ) := by positivity
  have g1 : 0 ≤ (c ^ (-N) + 1) * (q ^ (-N) + q ^ s) * E ^ s := by positivity
  have g2 : 0 ≤ (c ^ (-N) + 1) * ((c * s0)⁻¹ + Real.sqrt Real.pi * (c * s0) ^ (-(1 / 2) : ℝ)) * (E ^ s * E) := by positivity
  have g3 := mul_le_mul p3 p4 g0 g1
  have g4 := mul_le_mul_of_nonneg_left p5 g2
  have g5 := mul_le_mul_of_nonneg_left (g3.trans (le_trans (le_of_eq (by ring)) g4)) (show 0 ≤ 2 * A by positivity)
  refine g5.trans (le_of_eq (by ring))

/-- **[Theorem 26.3]** -/
theorem sector_statement : SectorStatement := by
  intro μ δ A N s hfin hI hJ h0 h1 hN hs0 hs3 hg
  have hpi := Real.pi_pos
  have h8 : δ < Real.pi / 8 := by linarith
  set β := Real.pi / 4 + 5 * δ / 2 with hβ
  set α := Real.pi / 4 + 3 * δ with hα
  have hβ0 : 0 < β := by positivity
  have hβα : β < α := by linarith
  have hsd : 0 < Real.sin (δ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  obtain ⟨c0, c1⟩ := sin_const_pos h0 h8
  set c := Real.sin (Real.pi / 8 - δ) / 2 with hc
  have hc0 : 0 < c := by positivity
  set s0 := Real.sin (δ / 2) / 2 with hs0'
  have hs00 : 0 < s0 := by positivity
  set M := N + s + 1 with hM
  have hM0 : 0 ≤ M := by positivity
  set B := 2 * |A| * (c ^ (-N) + 1) * ((c * s0)⁻¹ + Real.sqrt Real.pi * (c * s0) ^ (-(1 / 2) : ℝ)) * 4 with hB
  have hB0 : 0 ≤ B := by positivity
  have hExt : Ext δ M (fun Y => (B + 1) * Real.exp ((1 + s) * Y)) (FT μ) := by
    intro b k hk
    obtain ⟨g, g1, g2, g3, g4, g5⟩ := hg b k hk
    have hF : SecFun α (|A| * (k ^ (-N) + k ^ s)) k g := by
      refine ⟨by positivity, by linarith, hk, by positivity, g2, fun t ht ht' => (g3 t ht ht'.le).trans ?_⟩
      gcongr; exact le_abs_self A
    have hβ' : |(-β)| < α := by rw [abs_neg, abs_of_pos hβ0]; exact hβα
    have hβ'' : |β| < α := by rw [abs_of_pos hβ0]; exact hβα
    -- the exponents
    have x1 : ∀ w : ℂ, k * Real.cos (-β) + (I * (k * w) * Complex.exp ((-β : ℝ) * I)).re = k * ((1 + I * w) * Complex.exp ((-β : ℝ) * I)).re := fun w => by
      rw [show I * (k * w) * Complex.exp ((-β : ℝ) * I) = (k : ℂ) * (I * w * Complex.exp ((-β : ℝ) * I)) by ring, Complex.re_ofReal_mul, add_mul, one_mul, Complex.add_re, Complex.exp_ofReal_mul_I_re]; ring
    have x2 : ∀ w : ℂ, k * Real.cos β + (I * (-(k * w)) * Complex.exp ((β : ℝ) * I)).re = k * ((1 - I * w) * Complex.exp ((β : ℝ) * I)).re := fun w => by
      rw [show I * (-(k * w)) * Complex.exp ((β : ℝ) * I) = -((k : ℂ) * (I * w * Complex.exp ((β : ℝ) * I))) by ring, Complex.neg_re, Complex.re_ofReal_mul, sub_mul, one_mul, Complex.sub_re, Complex.exp_ofReal_mul_I_re]; ring
    refine ⟨fun Z => ray g (-β) (k * Z ^ (1 / 2 : ℂ)) + ray g β (-(k * Z ^ (1 / 2 : ℂ))), ?_, ?_, ?_⟩
    · have hsq : DifferentiableOn ℂ (fun Z : ℂ => Z ^ (1 / 2 : ℂ)) (Om δ) := by
        rintro _ ⟨u, hu, rfl⟩
        exact (DifferentiableAt.cpow_const differentiableAt_id (sqrt_cot h8 hu).2).differentiableWithinAt
      refine DifferentiableOn.add ((hF.ray_diff hβ').comp (hsq.const_mul _) ?_) ((hF.ray_diff hβ'').comp (hsq.const_mul _).neg ?_)
      · rintro _ ⟨u, hu, rfl⟩
        show 0 < k * Real.cos (-β) + (I * (k * (Complex.cot u ^ 2) ^ (1 / 2 : ℂ)) * Complex.exp ((-β : ℝ) * I)).re
        rw [(sqrt_cot h8 hu).1, x1]; exact mul_pos hk ((by positivity : 0 < s0 * Real.exp (-2 * |u.im|)).trans_le (R_lower h0 h1 hu))
      · rintro _ ⟨u, hu, rfl⟩
        show 0 < k * Real.cos β + (I * (-(k * (Complex.cot u ^ 2) ^ (1 / 2 : ℂ))) * Complex.exp ((β : ℝ) * I)).re
        rw [(sqrt_cot h8 hu).1, x2]; exact mul_pos hk ((by positivity : 0 < s0 * Real.exp (-2 * |u.im|)).trans_le (R_lower' h0 h1 hu))
    · intro x hx hxO
      have hsx : ((x : ℂ) ^ (1 / 2 : ℂ)) = ((Real.sqrt x : ℝ) : ℂ) := by
        rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hx.le]; push_cast; rfl
      simp only [hsx]
      have hsx0 : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
      have hα0 : (0 : ℝ) < α := by positivity
      have hgi : IntegrableOn (fun t : ℝ => g t) (Set.Ioi 0) := by
        have := (hF.ray_le (φ := 0) (by simpa using hα0) 0 (X := k) hk (by simp)).1
        simpa using this
      have r1 := hF.rotate (ψ := -β) (w := k * Real.sqrt x) hβ' fun y hy => by
        rw [Set.uIcc_of_ge (by linarith)] at hy
        have : Real.sin y ≤ 0 := Real.sin_nonpos_of_nonpos_of_neg_pi_le hy.2 (by linarith [hy.1])
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) this
      have r2 := hF.rotate (ψ := β) (w := -(k * Real.sqrt x)) hβ'' fun y hy => by
        rw [Set.uIcc_of_le (by linarith)] at hy
        have : 0 ≤ Real.sin y := Real.sin_nonneg_of_nonneg_of_le_pi hy.1 (by linarith [hy.2])
        have : 0 < k * Real.sqrt x := by positivity
        nlinarith
      have := FT_split hI hJ b k (Real.sqrt x) hgi g4 g5
      rw [this]
      have r0 : ∀ w : ℝ, ray g 0 w = ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-((w : ℂ) * t) * I) * g t := fun w => by
        unfold ray; refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
        rw [mul_comm]; congr 2; ring
      rw [← r0, ← r0, r1, r2]
      push_cast; rfl
    · intro u hu
      have hn : 0 < ‖Complex.sin u‖ := norm_pos_iff.2 (sin_ne h8 hu)
      set q := k / ‖Complex.sin u‖ with hq
      have hq0 : 0 < q := by positivity
      have hkq : k = q * ‖Complex.sin u‖ := by rw [hq]; field_simp
      set E := Real.exp |u.im| with hE
      have hE1 : 1 ≤ E := Real.one_le_exp (abs_nonneg _)
      have b1 : c * E ≤ ‖Complex.sin u‖ := by have := sin_ge h0 h8 hu; rw [hc]; linarith
      have b2 : ‖Complex.sin u‖ ≤ E := norm_sin_le u
      have hE2 : Real.exp (-2 * |u.im|) = (E ^ 2)⁻¹ := by rw [hE, ← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; push_cast; ring
      set X := c * s0 * (q / E) with hX
      have hX0 : 0 < X := by positivity
      have hXk : X ≤ k * (s0 * Real.exp (-2 * |u.im|)) := by
        rw [hE2, hkq, hX]
        calc _ = q * (c * E) * (s0 * (E ^ 2)⁻¹) := by field_simp
          _ ≤ _ := by gcongr
      have i1 := (hF.ray_le hβ' (k * Complex.cot u) hX0 (by
        rw [x1]; exact hXk.trans (mul_le_mul_of_nonneg_left (R_lower h0 h1 hu) hk.le))).2
      have i2 := (hF.ray_le hβ'' (-(k * Complex.cot u)) hX0 (by
        rw [x2]; exact hXk.trans (mul_le_mul_of_nonneg_left (R_lower' h0 h1 hu) hk.le))).2
      unfold Bound2
      simp only [(sqrt_cot h8 hu).1]
      refine (norm_add_le _ _).trans ((add_le_add i1 i2).trans ?_)
      rw [← hq]
      have hEE : Real.exp ((1 + s) * |u.im|) = E ^ s * E := by
        rw [hE, ← Real.exp_mul, ← Real.exp_add]; congr 1; ring
      show _ ≤ (q ^ M + q ^ (-M)) * ((B + 1) * Real.exp ((1 + s) * |u.im|))
      rw [hEE]
      have := sector_alg (|A|) (abs_nonneg A) hN hs0 hc0 hs00 hq0 hE1 hn b1 b2 hkq ((le_mul_of_one_le_right hc0.le hE1).trans b1)
      rw [← hM, ← hX, ← hB] at this
      refine le_trans (le_of_eq ?_) (this.trans ?_)
      · ring
      · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity)
  refine ⟨⟨B + 1, by linarith, M, hM0, hExt⟩, ?_⟩
  exact rigidM h0 h8 hM0 (locBdd_exp (by linarith) (by linarith)) (slow_exp (by linarith)) (D4_FT hI hJ) (ext_extT h8 hExt)

end Fences.LS
#print axioms Fences.LS.sector_statement

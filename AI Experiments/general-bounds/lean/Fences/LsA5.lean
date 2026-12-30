import Fences.LsA4

/-! [Corollary 25.3] and [Lemma 26.1] -/

namespace Fences.LS
open Filter Topology MeasureTheory ComplexConjugate
open Complex (I)

variable {δ : ℝ}

theorem norm_sin_le (u : ℂ) : ‖Complex.sin u‖ ≤ Real.exp |u.im| := by
  rw [Complex.sin]
  rw [norm_div, norm_mul, Complex.norm_I, mul_one]
  have h1 : ‖Complex.exp (-u * I) - Complex.exp (u * I)‖ ≤ Real.exp |u.im| + Real.exp |u.im| := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_) <;> rw [Complex.norm_exp] <;> refine Real.exp_le_exp.2 ?_
    · rw [show (-u * I).re = u.im by simp]; exact le_abs_self _
    · rw [show (u * I).re = -u.im by simp]; exact neg_le_abs _
  rw [Complex.norm_ofNat]; linarith

theorem sin_lower (h : δ < Real.pi / 8) {u : ℂ} (hu : u ∈ Sig δ) : Real.sin (Real.pi / 8 - δ) * Real.cosh u.im ≤ ‖Complex.sin u‖ := by
  have h1 := abs_lt.1 (mem_sig.1 hu)
  have h2 := sig_re h hu
  have hpi := Real.pi_pos
  have e : (Complex.sin u).re = Real.sin u.re * Real.cosh u.im := by
    rw [Complex.sin_eq, Complex.add_re, ← Complex.ofReal_sin, ← Complex.ofReal_cosh, ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [← Complex.ofReal_mul, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]
  refine le_trans ?_ (Complex.re_le_norm _)
  rw [e]
  refine mul_le_mul_of_nonneg_right ?_ (Real.cosh_pos _).le
  refine Real.sin_le_sin_of_le_of_le_pi_div_two ?_ h2.2.le ?_ <;> linarith [h1.1]

theorem sin_const_pos (h0 : 0 < δ) (h : δ < Real.pi / 8) : 0 < Real.sin (Real.pi / 8 - δ) ∧ Real.sin (Real.pi / 8 - δ) ≤ 1 :=
  ⟨Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos]), Real.sin_le_one _⟩

theorem sin_ge (h0 : 0 < δ) (h : δ < Real.pi / 8) {u : ℂ} (hu : u ∈ Sig δ) : Real.sin (Real.pi / 8 - δ) * Real.exp |u.im| / 2 ≤ ‖Complex.sin u‖ := by
  refine le_trans ?_ (sin_lower h hu)
  have h1 := (sin_const_pos h0 h).1
  have h2 : Real.exp |u.im| / 2 ≤ Real.cosh u.im := by
    rw [← Real.cosh_abs, Real.cosh_eq]; linarith [Real.exp_pos (-|u.im|)]
  nlinarith

theorem cot_add_one {u : ℂ} (hu : Complex.sin u ≠ 0) : Complex.cot u ^ 2 + 1 = 1 / Complex.sin u ^ 2 := by
  rw [Complex.cot_eq_cos_div_sin]; field_simp; linear_combination Complex.sin_sq_add_cos_sq u

/-- a real power of a number between two bounds -/
theorem rpow_two {x lo hi : ℝ} (hlo : 0 < lo) (h1 : lo ≤ x) (h2 : x ≤ hi) (e : ℝ) : x ^ e ≤ lo ^ e + hi ^ e := by
  have hx : 0 < x := hlo.trans_le h1
  have hh : 0 < hi := hx.trans_le h2
  rcases le_total 0 e with h | h
  · linarith [Real.rpow_le_rpow hx.le h2 h, Real.rpow_pos_of_pos hlo e]
  · linarith [Real.rpow_le_rpow_of_nonpos hlo h1 h, Real.rpow_pos_of_pos hh e]

theorem rpow_abs (q : ℝ) (hq : 0 < q) (b : ℝ) : q ^ b ≤ q ^ |b| + q ^ (-|b|) := by
  rcases abs_cases b with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e]
  · linarith [Real.rpow_pos_of_pos hq (-b)]
  · rw [neg_neg]; linarith [Real.rpow_pos_of_pos hq (-b)]

/-- the bound of [Corollary 25.3] gives (H2) with `m(Y) = A' e^{γ Y}`, `γ = max(-b, 2κ - b, 0)` -/
theorem kappa_ext (h0 : 0 < δ) (h : δ < Real.pi / 8) {A b κ : ℝ} (hκ : 0 ≤ κ) {C : ℂ → ℂ} (hK : KappaBound δ A b κ C) :
    ∃ A' ≥ 1, Ext δ |b| (fun Y => A' * Real.exp (max (max (-b) (2 * κ - b)) 0 * Y)) C := by
  obtain ⟨s0, s1⟩ := sin_const_pos h0 h
  set s := Real.sin (Real.pi / 8 - δ) / 2 with hs
  have hs0 : 0 < s := by positivity
  set γ := max (max (-b) (2 * κ - b)) 0 with hγ
  -- powers of `|sin u|`
  have hp : ∀ e : ℝ, e ≤ γ → ∀ u ∈ Sig δ, ‖Complex.sin u‖ ^ e ≤ (s ^ e + 1) * Real.exp (γ * |u.im|) := by
    intro e he u hu
    have a1 : s * Real.exp |u.im| ≤ ‖Complex.sin u‖ := by have := sin_ge h0 h hu; rw [hs]; linarith
    refine (rpow_two (by positivity) a1 (norm_sin_le u) e).trans ?_
    rw [Real.mul_rpow hs0.le (Real.exp_pos _).le, ← Real.exp_mul]
    have : Real.exp (|u.im| * e) ≤ Real.exp (γ * |u.im|) := Real.exp_le_exp.2 (by nlinarith [abs_nonneg u.im])
    have := Real.rpow_pos_of_pos hs0 e
    nlinarith
  have hA : ∀ e : ℝ, 0 ≤ s ^ e + 1 := fun e => by positivity
  refine ⟨|A| * ((s ^ (-b) + 1) + (s ^ (2 * κ - b) + 1)) + 1, by have := abs_nonneg A; have := hA (-b); have := hA (2 * κ - b); nlinarith [mul_nonneg (abs_nonneg A) (add_nonneg (hA (-b)) (hA (2 * κ - b)))], fun fr k hk => ?_⟩
  obtain ⟨S, h1, h2, h3⟩ := hK fr k hk
  refine ⟨S, h1, h2, fun u hu => ?_⟩
  have hn : 0 < ‖Complex.sin u‖ := norm_pos_iff.2 (sin_ne h hu)
  refine (h3 _ ⟨u, hu, rfl⟩).trans ?_
  set q := k / ‖Complex.sin u‖ with hq
  have hq0 : 0 < q := by positivity
  have hkq : k = q * ‖Complex.sin u‖ := by rw [hq]; field_simp
  have e1 : ‖Complex.cot u ^ 2 + 1‖ ^ (-κ) = ‖Complex.sin u‖ ^ (2 * κ) := by
    rw [cot_add_one (sin_ne h hu), norm_div, norm_one, norm_pow, one_div, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv, ← Real.rpow_natCast,
      ← Real.rpow_mul hn.le]; norm_num
  rw [e1, hkq, Real.mul_rpow hq0.le hn.le]
  have e2 : A * (q ^ (-b) * ‖Complex.sin u‖ ^ (-b)) * (1 + ‖Complex.sin u‖ ^ (2 * κ)) = A * q ^ (-b) * (‖Complex.sin u‖ ^ (-b) + ‖Complex.sin u‖ ^ (2 * κ - b)) := by
    rw [show 2 * κ - b = -b + 2 * κ by ring, Real.rpow_add hn]; ring
  rw [e2]
  have b1 := hp (-b) ((le_max_left _ _).trans (le_max_left _ _)) u hu
  have b2 := hp (2 * κ - b) ((le_max_right _ _).trans (le_max_left _ _)) u hu
  have b3 := rpow_abs q hq0 (-b)
  rw [abs_neg] at b3
  have hE := Real.exp_pos (γ * |u.im|)
  calc _ ≤ |A| * (q ^ |b| + q ^ (-|b|)) * (((s ^ (-b) + 1) + (s ^ (2 * κ - b) + 1)) * Real.exp (γ * |u.im|)) := by
        have : 0 < q ^ (-b) := by positivity
        have : 0 < ‖Complex.sin u‖ ^ (-b) := by positivity
        have : 0 < ‖Complex.sin u‖ ^ (2 * κ - b) := by positivity
        refine mul_le_mul (mul_le_mul (le_abs_self A) b3 (by positivity) (abs_nonneg _)) (by linarith) (by positivity) (by positivity)
    _ ≤ (q ^ |b| + q ^ (-|b|)) * ((|A| * ((s ^ (-b) + 1) + (s ^ (2 * κ - b) + 1)) + 1) * Real.exp (γ * |u.im|)) := by
        have : 0 ≤ (q ^ |b| + q ^ (-|b|)) * Real.exp (γ * |u.im|) := by positivity
        nlinarith

theorem locBdd_exp {A γ : ℝ} (hA : 1 ≤ A) (hγ : 0 ≤ γ) : LocBdd fun Y => A * Real.exp (γ * Y) :=
  ⟨fun y hy => by have := Real.one_le_exp (mul_nonneg hγ hy); nlinarith, fun Y => ⟨A * Real.exp (γ * Y), fun y _ hy => by show A * Real.exp (γ * y) ≤ _; gcongr⟩⟩

theorem slow_exp {A γ κ : ℝ} (h : γ < κ) : Slow κ fun Y => A * Real.exp (γ * Y) := by
  refine ⟨fun i => i, tendsto_natCast_atTop_atTop, ?_⟩
  have h1 : Tendsto (fun i : ℕ => (κ - γ) * (i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.const_mul_atTop (by linarith)
  have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul A
  rw [mul_zero] at h2
  refine h2.congr fun i => ?_
  simp only [Function.comp]
  rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- **[Corollary 25.3]** -/
theorem kappa_statement : KappaStatement := by
  intro δ A b κ C h0 h hκ hb hkb hc hs hK
  obtain ⟨A', hA', hE⟩ := kappa_ext h0 h hκ hK
  have h4 : max (max (-b) (2 * κ - b)) 0 < 4 := max_lt (max_lt (by linarith) hkb) (by norm_num)
  refine ⟨⟨|b|, _, abs_nonneg _, locBdd_exp hA' (le_max_right _ _), slow_exp h4, hE⟩, ?_⟩
  exact (rigid_statement δ |b| _ C h0 h (abs_nonneg _) (locBdd_exp hA' (le_max_right _ _)) hc hs hE).1 (slow_exp h4)

/-- **[Lemma 26.1]** -/
theorem sector_lemma : SectorLemma := by
  intro δ k E h0 h hk hM hc
  rintro ⟨u, hu, hZ⟩
  have hpi := Real.pi_pos
  have hsn := sin_ne h hu
  have hre := sig_re h hu
  have hsig := abs_lt.1 (mem_sig.1 hu)
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  set M := E ^ 2 - (k : ℂ) ^ 2 with hMd
  have h1 := cot_add_one hsn
  simp only at hZ
  rw [hZ] at h1
  -- `W = k²/M² = - sin² u`
  have hW : (k : ℂ) ^ 2 / M = -Complex.sin u ^ 2 := by
    have h2 : (-E ^ 2 / (k : ℂ) ^ 2 + 1) = -M / k ^ 2 := by rw [hMd]; field_simp; ring
    rw [h2] at h1
    rw [div_eq_iff hM]
    field_simp at h1
    linear_combination -h1
  set x := u.re
  set y := u.im
  have hsx : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hre.1 (by linarith)
  have hcx : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith, hre.2⟩
  have hsu : Complex.sin u = ⟨Real.sin x * Real.cosh y, Real.cos x * Real.sinh y⟩ := by
    rw [Complex.sin_eq]
    apply Complex.ext <;> simp [x, y, Complex.sin_ofReal_re, Complex.cos_ofReal_re, Complex.sinh_ofReal_re, Complex.cosh_ofReal_re, Complex.sin_ofReal_im, Complex.cos_ofReal_im,
      Complex.sinh_ofReal_im, Complex.cosh_ofReal_im]
  have hn : 0 < Complex.normSq M := Complex.normSq_pos.2 hM
  have hWr : k ^ 2 * M.re / Complex.normSq M = Real.cos x ^ 2 * Real.sinh y ^ 2 - Real.sin x ^ 2 * Real.cosh y ^ 2 := by
    have := congrArg Complex.re hW
    rw [← Complex.ofReal_pow, div_eq_mul_inv, Complex.re_ofReal_mul, Complex.inv_re, hsu] at this
    rw [mul_div_assoc, this]; simp [pow_two]; ring
  have hWi : -(k ^ 2 * M.im / Complex.normSq M) = -(2 * Real.sin x * Real.cos x * Real.sinh y * Real.cosh y) := by
    have := congrArg Complex.im hW
    rw [← Complex.ofReal_pow, div_eq_mul_inv, Complex.im_ofReal_mul, Complex.inv_im, hsu] at this
    rw [mul_div_assoc, ← mul_neg, ← neg_div, this]; simp [pow_two]; ring
  have hch := Real.cosh_sq y
  have hch0 := Real.cosh_pos y
  clear hsu hW h1 hZ
  rcases hc with hc | ⟨e, he, hE⟩
  · set α := Real.pi / 4 - 2 * δ with hα
    set φ := M.arg
    have hα0 : 0 ≤ α := (abs_nonneg _).trans hc
    have hnM : 0 < ‖M‖ := norm_pos_iff.2 hM
    have hMr : M.re = ‖M‖ * Real.cos φ := (Complex.norm_mul_cos_arg M).symm
    have hMi : M.im = ‖M‖ * Real.sin φ := (Complex.norm_mul_sin_arg M).symm
    have hcα : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have hcφ : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_le.1 hc).1], by linarith [(abs_le.1 hc).2]⟩
    have key : |M.im| * Real.cos α ≤ M.re * Real.sin α := by
      have h3 : 0 ≤ Real.sin (α - |φ|) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [abs_nonneg φ])
      rw [Real.sin_sub, Real.cos_abs] at h3
      have h4 : |Real.sin φ| = Real.sin |φ| := by
        rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi (by linarith)]
      rw [hMr, hMi, abs_mul, abs_of_pos hnM, h4]
      nlinarith
    have hR : 0 < k ^ 2 * M.re / Complex.normSq M := by rw [hMr]; positivity
    have key2 : |k ^ 2 * M.im / Complex.normSq M| * Real.cos α ≤ k ^ 2 * M.re / Complex.normSq M * Real.sin α := by
      rw [abs_div, abs_mul, abs_of_pos hn, abs_of_pos (by positivity : (0 : ℝ) < k ^ 2)]
      calc _ = k ^ 2 / Complex.normSq M * (|M.im| * Real.cos α) := by ring
        _ ≤ k ^ 2 / Complex.normSq M * (M.re * Real.sin α) := by gcongr
        _ = _ := by ring
    rw [neg_inj] at hWi
    rw [hWr] at hR key2
    rw [hWi] at key2
    -- `sin 2x · sinh² y · cos α ≤ cos 2x · sinh² y · sin α`
    have hsh : 0 < Real.sinh y ^ 2 := by
      by_contra h0
      have : Real.sinh y ^ 2 = 0 := le_antisymm (not_lt.1 h0) (sq_nonneg _)
      rw [this] at hR; nlinarith [sq_nonneg (Real.sin x * Real.cosh y)]
    have habs : 2 * Real.sin x * Real.cos x * Real.sinh y ^ 2 ≤ |2 * Real.sin x * Real.cos x * Real.sinh y * Real.cosh y| := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.sin x * Real.cos x), abs_of_pos hch0]
      have : |Real.sinh y| ≤ Real.cosh y := abs_le_of_sq_le_sq (by rw [hch]; linarith) hch0.le
      calc _ = 2 * Real.sin x * Real.cos x * |Real.sinh y| * |Real.sinh y| := by rw [← sq_abs]; ring
        _ ≤ _ := by gcongr
    have hsα : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi hα0 (by linarith)
    have h2x : 2 * Real.sin x * Real.cos x = Real.sin (2 * x) := (Real.sin_two_mul x).symm
    have h2c : Real.cos x ^ 2 = Real.cos (2 * x) + Real.sin x ^ 2 := by rw [Real.cos_two_mul, ← Real.sin_sq_add_cos_sq x]; ring_nf
    have f1 : Real.sin (2 * x) * Real.sinh y ^ 2 * Real.cos α ≤ (Real.cos (2 * x) * Real.sinh y ^ 2 - Real.sin x ^ 2) * Real.sin α := by
      rw [← h2x]
      calc _ ≤ _ := mul_le_mul_of_nonneg_right habs hcα.le
        _ ≤ _ := key2
        _ = _ := by rw [hch, h2c]; ring
    have f2 : Real.sinh y ^ 2 * Real.sin (2 * x - α) ≤ 0 := by 
      rw [Real.sin_sub]
      have h5 := mul_nonneg (sq_nonneg (Real.sin x)) hsα
      linarith [f1, h5]
    have f3 : 0 < Real.sin (2 * x - α) := Real.sin_pos_of_pos_of_lt_pi (by linarith [hsig.1]) (by linarith)
    linarith [mul_pos hsh f3]
  · have hMe : M = ((e - k ^ 2 : ℝ) : ℂ) := by rw [hMd, hE]; push_cast; ring
    rw [hMe, Complex.ofReal_im, mul_zero, zero_div, neg_zero] at hWi
    have hy : Real.sinh y = 0 := by
      have : 2 * Real.sin x * Real.cos x * Real.sinh y * Real.cosh y = 0 := by linarith
      rcases mul_eq_zero.1 this with h5 | h5
      · rcases mul_eq_zero.1 h5 with h6 | h6
        · exact absurd h6 (by positivity)
        · exact h6
      · exact absurd h5 hch0.ne'
    rw [hy] at hch
    rw [hy, hch, hMe, Complex.ofReal_re, Complex.normSq_ofReal] at hWr
    have hne : e - k ^ 2 ≠ 0 := by intro h6; rw [hMe, h6] at hM; simp at hM
    have h7 : k ^ 2 = -(Real.sin x ^ 2) * (e - k ^ 2) := by
      field_simp at hWr; linear_combination hWr
    have h8 : k ^ 2 * Real.cos x ^ 2 = -(Real.sin x ^ 2 * e) := by rw [Real.cos_sq']; linear_combination h7
    have h9 : 0 < Real.sin x ^ 2 * e := by positivity
    have h10 : 0 ≤ k ^ 2 * Real.cos x ^ 2 := by positivity
    linarith

end Fences.LS
#print axioms Fences.LS.sector_lemma

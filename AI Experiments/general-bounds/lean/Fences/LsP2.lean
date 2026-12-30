import Fences.LsP1

/-! One reflection positive summable kernel on `ℤ × ℤ`: spectral representation of the Fourier transform, Harnack inequality, continuation. (For [Theorem 25.1].) -/

namespace Fences.LS
open Filter Topology MeasureTheory Finset
open Complex (I)

/-! ### the kernel `(1-λ²)/((1-λ)²+λy)` -/

noncomputable def Dk (l : ℝ) (y : ℂ) : ℂ := (1 - l) ^ 2 + l * y
noncomputable def Pk (l y : ℝ) : ℝ := (1 - l ^ 2) / ((1 - l) ^ 2 + l * y)

theorem Dk_pos {l y : ℝ} (h0 : -1 ≤ l) (h1 : l ≤ 1) (hy : 0 < y) (hy1 : y ≤ 1) : 0 < (1 - l) ^ 2 + l * y := by
  rcases le_or_gt 0 l with h | h
  · rcases h1.eq_or_lt with rfl | h2
    · simpa using hy
    · have : 0 < (1 - l) ^ 2 := by have : 0 < 1 - l := by { linarith }
                                   positivity
      positivity
  · nlinarith
theorem Pk_nn {l y : ℝ} (h0 : -1 ≤ l) (h1 : l ≤ 1) (hy : 0 < y) (hy1 : y ≤ 1) : 0 ≤ Pk l y :=
  div_nonneg (by nlinarith) (Dk_pos h0 h1 hy hy1).le
theorem Pk_har {l y y' : ℝ} (h0 : -1 ≤ l) (h1 : l ≤ 1) (hy : 0 < y) (hyy : y ≤ y') (hy1 : y' ≤ 1) : Pk l y ≤ y' / y * Pk l y' ∧ Pk l y' ≤ y' / y * Pk l y := by
  have d := Dk_pos h0 h1 hy (hyy.trans hy1); have d' := Dk_pos h0 h1 (hy.trans_le hyy) hy1
  have hn : 0 ≤ 1 - l ^ 2 := by nlinarith
  unfold Pk
  constructor
  · rw [div_mul_div_comm, div_le_div_iff₀ d (by positivity)]
    have : y * ((1 - l) ^ 2 + l * y') ≤ y' * ((1 - l) ^ 2 + l * y) := by nlinarith [sq_nonneg (1 - l)]
    nlinarith
  · rw [div_mul_div_comm, div_le_div_iff₀ d' (by positivity)]
    have : y * ((1 - l) ^ 2 + l * y) ≤ y' * ((1 - l) ^ 2 + l * y') := by
      have h2 : 0 ≤ (1 - l) ^ 2 + l * (y + y') := by nlinarith [sq_nonneg (1 + l), sq_nonneg (1 - l)]
      nlinarith [mul_nonneg (sub_nonneg.2 hyy) h2]
    nlinarith

/-- the Poisson kernel -/
theorem poisson {l : ℝ} (hl : |l| < 1) (ω : ℝ) : HasSum (fun a : ℤ => l ^ a.natAbs * Real.cos (ω * a)) (Pk l (2 - 2 * Real.cos ω)) := by
  set w : ℂ := l * Complex.exp (ω * I) with hw
  have hn : ‖w‖ < 1 := by rw [hw, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real]; exact hl
  have hre : ∀ n : ℕ, (w ^ n).re = l ^ n * Real.cos (ω * n) := fun n => by
    rw [hw, mul_pow, ← Complex.exp_nat_mul, ← Complex.ofReal_pow, Complex.re_ofReal_mul, show (n : ℂ) * (ω * I) = ((ω * n : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_ofReal_mul_I_re]
  have hg := hasSum_geometric_of_norm_lt_one hn
  have h1 : HasSum (fun n : ℕ => l ^ (n : ℤ).natAbs * Real.cos (ω * (n : ℤ))) ((1 - w)⁻¹).re := by
    refine (Complex.hasSum_re hg).congr_fun fun n => ?_
    rw [hre]; simp
  have h2 : HasSum (fun n : ℕ => l ^ (-((n : ℤ) + 1)).natAbs * Real.cos (ω * (-((n : ℤ) + 1) : ℤ))) (w * (1 - w)⁻¹).re := by
    refine (Complex.hasSum_re (hg.mul_left w)).congr_fun fun n => ?_
    rw [← pow_succ', hre, show (-((n : ℤ) + 1)).natAbs = n + 1 by omega]
    congr 1; rw [← Real.cos_neg]; congr 1; push_cast; ring
  have h3 := HasSum.of_nat_of_neg_add_one (f := fun a : ℤ => l ^ a.natAbs * Real.cos (ω * a)) h1 h2
  clear h1 h2
  have key : Pk l (2 - 2 * Real.cos ω) = ((1 - w)⁻¹).re + (w * (1 - w)⁻¹).re := ?_
  · rw [key]; exact h3
  clear h3 hg
  have hne : (1 - w) ≠ 0 := fun h => by rw [sub_eq_zero] at h; rw [← h, norm_one] at hn; exact lt_irrefl _ hn
  rw [← Complex.add_re, show (1 - w)⁻¹ + w * (1 - w)⁻¹ = (1 + w) / (1 - w) by field_simp, Complex.div_re]
  have e1 : w.re = l * Real.cos ω := by have := hre 1; simpa using this
  have e2 : w.im = l * Real.sin ω := by rw [hw, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  have hsc := Real.sin_sq_add_cos_sq ω
  have hN : Complex.normSq (1 - w) = (1 - l) ^ 2 + l * (2 - 2 * Real.cos ω) := by
    rw [Complex.normSq_apply]; simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, e1, e2]; linear_combination l ^ 2 * hsc
  rw [hN, ← add_div]; unfold Pk; congr 1
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, e1, e2]; linear_combination l ^ 2 * hsc

/-! ### the kernels -/

structure Ker (H : ℤ × ℤ → ℝ) : Prop where
  nn : ∀ x, 0 ≤ H x
  sum : Summable H
  ea : ∀ a b, H (-a, b) = H (a, b)
  rp : ∀ (S : Finset (ℤ × ℤ)) (c : ℤ × ℤ → ℝ), (∀ x ∈ S, 0 ≤ x.1) → 0 ≤ ∑ x ∈ S, ∑ y ∈ S, c x * c y * H (x.1 + y.1, x.2 - y.2)

noncomputable def Fk (H : ℤ × ℤ → ℝ) (ω k : ℝ) : ℝ := ∑' x, H x * (Real.cos (ω * x.1) * Real.cos (k * x.2))
noncomputable def Mk (H : ℤ × ℤ → ℝ) (k : ℝ) (a : ℤ) : ℝ := ∑' b, H (a, b) * Real.cos (k * b)

variable {H : ℤ × ℤ → ℝ}

theorem Ker.cs (hH : Ker H) (f : ℤ × ℤ → ℝ) (hf : ∀ x, |f x| ≤ 1) : Summable fun x => H x * f x := by
  refine Summable.of_norm_bounded hH.sum fun x => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hH.nn x)]; exact mul_le_of_le_one_right (hH.nn x) (hf x)

/-- counting differences -/
theorem dif_count {f : ℤ → ℝ} (hf : Summable f) : Tendsto (fun n : ℕ => (∑ b ∈ range n, ∑ b' ∈ range n, f ((b : ℤ) - b')) / n) atTop (𝓝 (∑' d, f d)) := by
  classical
  let N : ℕ → ℤ → ℕ := fun n d => ((range n ×ˢ range n).filter fun p => ((p.1 : ℤ) - p.2) = d).card
  have h1 : ∀ n : ℕ, (∑ b ∈ range n, ∑ b' ∈ range n, f ((b : ℤ) - b')) / n = ∑' d, (N n d : ℝ) / n * f d := fun n => by
    rw [← sum_product']
    have h2 := sum_comp (s := range n ×ˢ range n) f (fun p : ℕ × ℕ => ((p.1 : ℤ) - p.2))
    rw [h2, tsum_eq_sum (s := (range n ×ˢ range n).image fun p : ℕ × ℕ => ((p.1 : ℤ) - p.2)) fun d hd => ?_, sum_div]
    · refine sum_congr rfl fun d _ => ?_; rw [nsmul_eq_mul]; ring
    · have : N n d = 0 := card_eq_zero.2 (filter_eq_empty_iff.2 fun p hp h => hd (mem_image.2 ⟨p, hp, h⟩))
      rw [this]; simp
  simp_rw [h1]
  have hNle : ∀ n d, N n d ≤ n := fun n d => by
    refine (card_le_card_of_injOn (t := range n) Prod.fst (fun p hp => ?_) fun p hp q hq h => ?_).trans (card_range n).le
    · exact mem_coe.2 (mem_product.1 (mem_filter.1 (mem_coe.1 hp)).1).1
    · have a := (mem_filter.1 (mem_coe.1 hp)).2; have b := (mem_filter.1 (mem_coe.1 hq)).2
      exact Prod.ext h (by omega)
  have hNge : ∀ n d, n ≤ N n d + d.natAbs := fun n d => by
    have h3 : (range (n - d.natAbs)).card ≤ N n d := by
      refine card_le_card_of_injOn (fun i => if 0 ≤ d then (i + d.natAbs, i) else (i, i + d.natAbs)) (fun i hi => ?_) fun i _ j _ h => ?_
      · have hi := mem_range.1 (mem_coe.1 hi)
        refine mem_coe.2 (mem_filter.2 ?_)
        split_ifs <;> simp only [mem_product, mem_range] <;> omega
      · simp only at h; split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> omega
    rw [card_range] at h3; omega
  refine tendsto_tsum_of_dominated_convergence (bound := fun d => |f d|) hf.abs (fun d => ?_) (Eventually.of_forall fun n d => ?_)
  · have h4 : Tendsto (fun n : ℕ => (N n d : ℝ) / n) atTop (𝓝 1) := by
      have h5 : Tendsto (fun n : ℕ => 1 - (d.natAbs : ℝ) / n) atTop (𝓝 1) := by
        have := (tendsto_const_div_atTop_nhds_zero_nat (d.natAbs : ℝ)).const_sub 1; rwa [sub_zero] at this
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h5 tendsto_const_nhds ?_ ?_
      · filter_upwards [eventually_gt_atTop 0] with n hn
        have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
        have : (n : ℝ) ≤ N n d + d.natAbs := by exact_mod_cast hNge n d
        rw [le_div_iff₀ hn0, sub_mul, div_mul_cancel₀ _ hn0.ne']; linarith
      · exact Eventually.of_forall fun n => div_le_one_of_le₀ (by exact_mod_cast hNle n d) (Nat.cast_nonneg _)
    have := h4.mul_const (f d); rwa [one_mul] at this
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (abs_nonneg _) (div_le_one_of_le₀ (by exact_mod_cast hNle n d) (Nat.cast_nonneg _))

/-- the Hankel forms of `Mk` -/
theorem Ker.hankel (hH : Ker H) (k : ℝ) (N : ℕ) (c : ℕ → ℝ) : 0 ≤ ∑ s ∈ range N, ∑ t ∈ range N, c s * c t * Mk H k (s + t) := by
  classical
  have hs : ∀ a : ℤ, Summable fun b : ℤ => H (a, b) * Real.cos (k * b) := fun a =>
    (hH.cs (fun x => Real.cos (k * x.2)) fun x => Real.abs_cos_le_one _).comp_injective (Prod.mk_right_injective a)
  have hlim : Tendsto (fun n : ℕ => ∑ s ∈ range N, ∑ t ∈ range N, c s * c t * ((∑ b ∈ range n, ∑ b' ∈ range n, H ((s : ℤ) + t, (b : ℤ) - b') * Real.cos (k * ((b : ℤ) - b' : ℤ))) / n)) atTop
      (𝓝 (∑ s ∈ range N, ∑ t ∈ range N, c s * c t * Mk H k (s + t))) :=
    tendsto_finset_sum _ fun s _ => tendsto_finset_sum _ fun t _ => (dif_count (hs ((s : ℤ) + t))).const_mul _
  refine ge_of_tendsto' hlim fun n => ?_
  let S : Finset (ℤ × ℤ) := (range N ×ˢ range n).image fun p => ((p.1 : ℤ), (p.2 : ℤ))
  have hinj : Function.Injective fun p : ℕ × ℕ => ((p.1 : ℤ), (p.2 : ℤ)) := fun p q h => by simpa [Prod.ext_iff] using h
  have key : ∀ g : ℤ → ℝ, 0 ≤ ∑ s ∈ range N, ∑ b ∈ range n, ∑ t ∈ range N, ∑ b' ∈ range n, (c s * g b) * (c t * g b') * H ((s : ℤ) + t, (b : ℤ) - b') := fun g => by
    have h1 := hH.rp S (fun x => c x.1.toNat * g x.2) fun x hx => by obtain ⟨p, -, rfl⟩ := mem_image.1 hx; simp
    simp only [S] at h1
    rw [sum_image fun p _ q _ h => hinj h, sum_product] at h1
    simp_rw [sum_image (s := range N ×ˢ range n) (g := fun p : ℕ × ℕ => ((p.1 : ℤ), (p.2 : ℤ))) (fun p _ q _ h => hinj h), sum_product] at h1
    simpa using h1
  have h2 : ∑ s ∈ range N, ∑ t ∈ range N, c s * c t * ((∑ b ∈ range n, ∑ b' ∈ range n, H ((s : ℤ) + t, (b : ℤ) - b') * Real.cos (k * ((b : ℤ) - b' : ℤ))) / n) =
      (∑ s ∈ range N, ∑ b ∈ range n, ∑ t ∈ range N, ∑ b' ∈ range n, (c s * Real.cos (k * (b : ℤ))) * (c t * Real.cos (k * (b' : ℤ))) * H ((s : ℤ) + t, (b : ℤ) - b') +
        ∑ s ∈ range N, ∑ b ∈ range n, ∑ t ∈ range N, ∑ b' ∈ range n, (c s * Real.sin (k * (b : ℤ))) * (c t * Real.sin (k * (b' : ℤ))) * H ((s : ℤ) + t, (b : ℤ) - b')) / n := by
    rw [← sum_add_distrib, sum_div]
    refine sum_congr rfl fun s _ => ?_
    rw [← sum_add_distrib, sum_div]
    simp_rw [← sum_add_distrib]
    rw [← sum_div, sum_comm, sum_div]
    refine sum_congr rfl fun t _ => ?_
    rw [← mul_div_assoc, mul_sum]; congr 1
    refine sum_congr rfl fun b _ => ?_
    rw [mul_sum]; refine sum_congr rfl fun b' _ => ?_
    rw [show k * ((b : ℤ) - b' : ℤ) = k * (b : ℤ) - k * (b' : ℤ) by push_cast; ring, Real.cos_sub]; ring
  rw [h2]
  exact div_nonneg (add_nonneg (key fun b => Real.cos (k * b)) (key fun b => Real.sin (k * b))) (Nat.cast_nonneg _)

/-- **the spectral representation** -/
theorem Ker.rep (hH : Ker H) (k : ℝ) : ∃ ρ : Measure ℝ, IsFiniteMeasure ρ ∧ (∀ᵐ l ∂ρ, -1 < l ∧ l < 1) ∧ ∀ ω, Fk H ω k = ∫ l, Pk l (2 - 2 * Real.cos ω) ∂ρ := by
  have hs : Summable fun x : ℤ × ℤ => H x * Real.cos (k * x.2) := hH.cs (fun x => Real.cos (k * x.2)) fun x => Real.abs_cos_le_one _
  have hMs : Summable (Mk H k) := hs.prod
  have hMb : ∀ t : ℕ, |Mk H k t| ≤ ∑' a, |Mk H k a| := fun t => hMs.abs.le_tsum (t : ℤ) fun _ _ => abs_nonneg _
  obtain ⟨ρ, hf, hsupp, hρ⟩ := hausdorff (m := fun t : ℕ => Mk H k t) hMb fun N c => by have := hH.hankel k N c; push_cast; exact this
  have hae : ∀ᵐ l ∂ρ, -1 ≤ l ∧ l ≤ 1 := by rw [ae_iff]; exact hsupp
  have hint : ∀ t : ℕ, Integrable (fun l : ℝ => |l| ^ t) ρ := fun t => by
    refine Integrable.of_bound (C := 1) (by fun_prop) (hae.mono fun l hl => ?_)
    rw [Real.norm_eq_abs, abs_pow, abs_abs]; exact pow_le_one₀ (abs_nonneg _) (abs_le.2 hl)
  have hMn : Summable fun t : ℕ => Mk H k t := hMs.comp_injective Nat.cast_injective
  -- the absolute moments are summable
  have h2 : ∀ s : ℕ, ∫ l, |l| ^ (2 * s) ∂ρ = Mk H k ((2 * s : ℕ) : ℤ) := fun s => by
    rw [← hρ]; refine integral_congr_ae (ae_of_all _ fun l => ?_); simp only; rw [pow_mul, sq_abs, ← pow_mul]
  have heven : Summable fun s : ℕ => ∫ l, |l| ^ (2 * s) ∂ρ := by
    simp_rw [h2]; exact hMn.comp_injective (fun a b h => by simpa using h : Function.Injective fun s : ℕ => 2 * s)
  have hodd : Summable fun s : ℕ => ∫ l, |l| ^ (2 * s + 1) ∂ρ := by
    refine Summable.of_nonneg_of_le (fun s => integral_nonneg fun l => by positivity) (fun s => ?_) heven
    refine integral_mono_ae (hint _) (hint _) (hae.mono fun l hl => ?_)
    exact pow_le_pow_of_le_one (abs_nonneg _) (abs_le.2 hl) (by omega)
  have habs : Summable fun t : ℕ => ∫ l, |l| ^ t ∂ρ := (heven.hasSum.even_add_odd hodd.hasSum).summable
  -- no mass at the ends
  have hlt : ∀ᵐ l ∂ρ, -1 < l ∧ l < 1 := by
    have h3 : ρ.real {l | |l| = 1} = 0 := by
      refine le_antisymm (ge_of_tendsto' habs.tendsto_atTop_zero fun t => ?_) measureReal_nonneg
      have hm : MeasurableSet {l : ℝ | |l| = 1} := measurableSet_eq_fun (by fun_prop) measurable_const
      rw [← integral_indicator_one hm]
      refine integral_mono ((integrable_const 1).indicator hm) (hint t) fun l => ?_
      by_cases hl : l ∈ {l : ℝ | |l| = 1}
      · rw [Set.indicator_of_mem hl]; simp only [Set.mem_setOf_eq] at hl; simp [hl]
      · rw [Set.indicator_of_notMem hl]; positivity
    have h4 : ∀ᵐ l ∂ρ, ¬ |l| = 1 := by
      rw [ae_iff]; simp only [not_not]; exact (measureReal_eq_zero_iff).1 h3
    filter_upwards [hae, h4] with l h5 h6
    refine ⟨lt_of_le_of_ne h5.1 fun h => h6 (by rw [← h]; norm_num), lt_of_le_of_ne h5.2 fun h => h6 (by rw [h]; norm_num)⟩
  refine ⟨ρ, hf, hlt, fun ω => ?_⟩
  have hneg : ∀ a : ℤ, Mk H k a = Mk H k (a.natAbs : ℤ) := fun a => by
    rcases Int.natAbs_eq a with h | h
    · rw [← h]
    · conv_lhs => rw [h]
      unfold Mk; simp_rw [hH.ea]
  have e1 : Fk H ω k = ∑' a : ℤ, Real.cos (ω * a) * Mk H k a := by
    unfold Fk
    have hs2 : Summable fun x : ℤ × ℤ => H x * (Real.cos (ω * x.1) * Real.cos (k * x.2)) := hH.cs (fun x => Real.cos (ω * x.1) * Real.cos (k * x.2)) fun x => by
      rw [abs_mul]; exact mul_le_one₀ (Real.abs_cos_le_one _) (abs_nonneg _) (Real.abs_cos_le_one _)
    rw [hs2.tsum_prod]
    refine tsum_congr fun a => ?_
    unfold Mk; rw [← tsum_mul_left]; exact tsum_congr fun b => by ring
  rw [e1]
  have hi : ∀ a : ℤ, Integrable (fun l : ℝ => l ^ a.natAbs * Real.cos (ω * a)) ρ := fun a => by
    refine Integrable.mul_const ?_ _
    exact (hint a.natAbs).mono (by fun_prop) (ae_of_all _ fun l => by simp)
  have e2 : ∀ a : ℤ, Real.cos (ω * a) * Mk H k a = ∫ l, l ^ a.natAbs * Real.cos (ω * a) ∂ρ := fun a => by
    rw [integral_mul_const, hρ, ← hneg, mul_comm]
  simp_rw [e2]
  have hsumZ : Summable fun a : ℤ => ∫ l, |l| ^ a.natAbs ∂ρ := by
    refine Summable.of_nat_of_neg ?_ ?_ <;> simpa using habs
  rw [integral_tsum_of_summable_integral_norm hi (Summable.of_nonneg_of_le (fun a => integral_nonneg fun l => norm_nonneg _) (fun a => ?_) hsumZ)]
  · refine integral_congr_ae (hlt.mono fun l hl => ?_)
    exact (poisson (abs_lt.2 hl) ω).tsum_eq
  · refine integral_mono (hi a).norm (hint _) fun l => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow]; exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)

end Fences.LS

import Fences.LsF6

/-! [Theorem 14.6], (v) => (iii) in the form with the mean of the support function -/

namespace Fences.LS
open Filter Topology MeasureTheory ComplexConjugate Finset GS GE
open Complex (I)

/-! ### trigonometric approximation -/

def IsT (g : ℝ → ℝ) : Prop := ∃ (K : ℕ) (c : ℕ → ℝ), ∀ θ, g θ = ∑ j ∈ range K, c j * Real.cos (4 * j * θ)

theorem IsT.add {g h : ℝ → ℝ} (hg : IsT g) (hh : IsT h) : IsT fun θ => g θ + h θ := by
  obtain ⟨K, c, hc⟩ := hg; obtain ⟨L, d, hd⟩ := hh
  refine ⟨max K L, fun j => (if j < K then c j else 0) + if j < L then d j else 0, fun θ => ?_⟩
  have e : ∀ (M N : ℕ) (b : ℕ → ℝ), M ≤ N → ∑ j ∈ range N, (if j < M then b j else 0) * Real.cos (4 * j * θ) = ∑ j ∈ range M, b j * Real.cos (4 * j * θ) := fun M N b h => by
    rw [← sum_subset (range_mono h) fun j _ hj => by rw [ite_eq_right (by simpa using hj), zero_mul]]
    exact sum_congr rfl fun j hj => by rw [ite_eq_left (mem_range.1 hj)]
  simp only [add_mul, sum_add_distrib]
  rw [e K _ c (le_max_left _ _), e L _ d (le_max_right _ _), hc, hd]
theorem IsT.smul {g : ℝ → ℝ} (hg : IsT g) (r : ℝ) : IsT fun θ => r * g θ := by
  obtain ⟨K, c, hc⟩ := hg
  exact ⟨K, fun j => r * c j, fun θ => by simp only [hc, mul_sum]; exact sum_congr rfl fun j _ => by ring⟩
theorem isT_cos (m : ℕ) : IsT fun θ => Real.cos (4 * m * θ) :=
  ⟨m + 1, fun j => if j = m then 1 else 0, fun θ => by simp⟩
theorem isT_sum (S : Finset ℕ) (g : ℕ → ℝ → ℝ) (h : ∀ j ∈ S, IsT (g j)) : IsT fun θ => ∑ j ∈ S, g j θ := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, 0, fun θ => by simp⟩
  | insert a S ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))
theorem IsT.cos_mul {g : ℝ → ℝ} (hg : IsT g) : IsT fun θ => Real.cos (4 * θ) * g θ := by
  obtain ⟨K, c, hc⟩ := hg
  have e : (fun θ => Real.cos (4 * θ) * g θ) = fun θ => ∑ j ∈ range K, c j * (Real.cos (4 * θ) * Real.cos (4 * j * θ)) := by
    funext θ; rw [hc, mul_sum]; exact sum_congr rfl fun j _ => by ring
  rw [e]
  refine isT_sum _ _ fun j _ => IsT.smul ?_ _
  rcases j with _ | j
  · have := isT_cos 1; simpa using this
  · have h := ((isT_cos (j + 2)).add (isT_cos j)).smul (1 / 2)
    convert h using 2 with θ
    have h1 := Real.cos_add (4 * ((j + 1 : ℕ) : ℝ) * θ) (4 * θ)
    have h2 := Real.cos_sub (4 * ((j + 1 : ℕ) : ℝ) * θ) (4 * θ)
    have e1 : 4 * ((j + 2 : ℕ) : ℝ) * θ = 4 * ((j + 1 : ℕ) : ℝ) * θ + 4 * θ := by push_cast; ring
    have e2 : 4 * (j : ℝ) * θ = 4 * ((j + 1 : ℕ) : ℝ) * θ - 4 * θ := by push_cast; ring
    rw [e1, e2, h1, h2]; ring
theorem isT_poly (p : Polynomial ℝ) : IsT fun θ => p.eval (Real.cos (4 * θ)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa using hp.add hq
  | monomial n a =>
    have : IsT fun θ => Real.cos (4 * θ) ^ n := by
      induction n with
      | zero => have := isT_cos 0; simpa using this
      | succ n ih => have := ih.cos_mul; simpa [pow_succ, mul_comm] using this
    simpa using this.smul a

theorem trig_int (J : ℕ) (c : ℕ → ℝ) : ∫ θ in (0 : ℝ)..Real.pi / 4, trig J c θ = 0 := by
  unfold trig
  rw [intervalIntegral.integral_finset_sum fun j _ => by apply Continuous.intervalIntegrable; fun_prop]
  refine sum_eq_zero fun j hj => ?_
  have hj0 : (4 * (j : ℝ)) ≠ 0 := by have := (mem_Icc.1 hj).1; positivity
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left (fun x => Real.cos x) hj0, integral_cos]
  rw [show 4 * (j : ℝ) * (Real.pi / 4) = j * Real.pi by ring, Real.sin_nat_mul_pi]; simp

/-- approximation of an even function with period `π/2` -/
theorem approx {f : ℝ → ℝ} (hf : Continuous f) (h1 : ∀ θ, f (-θ) = f θ) (h2 : ∀ θ, f (θ + Real.pi / 2) = f θ) {η : ℝ} (hη : 0 < η) :
    ∃ (J : ℕ) (c : ℕ → ℝ) (c₀ : ℝ), ∀ θ, |f θ - (c₀ + trig J c θ)| ≤ η := by
  have hH : ContinuousOn (fun x => f (Real.arccos x / 4)) (Set.Icc (-1) 1) := (hf.comp (by fun_prop)).continuousOn
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-1) 1 _ hH η hη
  obtain ⟨K, c, hc⟩ := isT_poly p
  have hz : ∀ (k : ℤ) θ, f (θ + k * (Real.pi / 2)) = f θ := by
    have hper : Function.Periodic f (Real.pi / 2) := h2
    exact fun k θ => hper.int_mul k θ
  have key : ∀ θ, f (Real.arccos (Real.cos (4 * θ)) / 4) = f θ := fun θ => by
    have h3 : Real.cos (Real.arccos (Real.cos (4 * θ))) = Real.cos (4 * θ) := Real.cos_arccos (Real.neg_one_le_cos _) (Real.cos_le_one _)
    obtain ⟨k, hk | hk⟩ := Real.cos_eq_cos_iff.1 h3
    · have : Real.arccos (Real.cos (4 * θ)) / 4 = θ + (-k : ℤ) * (Real.pi / 2) := by push_cast; linarith
      rw [this, hz]
    · have : Real.arccos (Real.cos (4 * θ)) / 4 = -θ + (k : ℤ) * (Real.pi / 2) := by linarith
      rw [this, hz, h1]
  refine ⟨K, fun j => if j < K then c j else 0, if 0 < K then c 0 else 0, fun θ => ?_⟩
  have h3 := hp (Real.cos (4 * θ)) ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  rw [key] at h3
  have h4 : (if 0 < K then c 0 else 0) + trig K (fun j => if j < K then c j else 0) θ = p.eval (Real.cos (4 * θ)) := by
    rw [show p.eval (Real.cos (4 * θ)) = _ from hc θ]; unfold trig
    have e : ∑ j ∈ range (K + 1), (if j < K then c j else 0) * Real.cos (4 * j * θ) = ∑ j ∈ range K, c j * Real.cos (4 * j * θ) := by
      rw [sum_range_succ]; simp only [lt_irrefl, ite_false, zero_mul, add_zero]
      exact sum_congr rfl fun j hj => by rw [ite_eq_left (mem_range.1 hj)]
    rw [← e, range_eq_Ico, sum_eq_sum_Ico_succ_bot (Nat.succ_pos K)]
    simp only [Nat.cast_zero, mul_zero, zero_mul, Real.cos_zero, mul_one, zero_add]
    rfl
  rw [h4, abs_sub_comm]; exact h3.le

/-! ### (v) => mean isotropy -/

/-- (iii) with the mean of the support function instead of `√(area/π)` -/
def MeanIso : Prop := ∀ W, IsBody W → ∀ ε > 0, ∀ᶠ n in atTop, (1 - ε) * (mu n * hbar W) ≤ Ef n (dW W)

theorem refs_fin {n : ℕ} {P : Finset Cell} (hP : IsPolyomino n P) : (refs P).Finite := by
  have h : (outS P : Set Dart).Finite := finite_toSet _
  refine ((h.prod h).image fun x : Dart × Dart => (⟨(((mid x.1).1 - (mid x.2).1 : ℤ) : ℝ) / 2, (((mid x.1).2 - (mid x.2).2 : ℤ) : ℝ) / 2⟩ : ℂ)).subset ?_
  rintro v ⟨d, e, hd, he, rfl⟩
  exact ⟨(d, e), ⟨mem_outS.2 hd, mem_outS.2 he⟩, rfl⟩

/-- the largest value of `p` on `M_δ(P)` is attained -/
theorem Mdel_attain {n : ℕ} {P : Finset Cell} (hP : IsPolyomino n P) {δ : ℝ} (hδ : 0 ≤ δ) (g : ℂ → ℝ) :
    (∃ v ∈ Mdel δ P, sSup (g '' Mdel δ P) = g v) ∧ ∀ v ∈ Mdel δ P, g v ≤ sSup (g '' Mdel δ P) := by
  have hf : (Mdel δ P).Finite := (refs_fin hP).subset (Set.sep_subset _ _)
  have hne : (Mdel δ P).Nonempty := by
    obtain ⟨v, hv, h⟩ := ell_attain hP
    refine ⟨v, hv, ?_⟩; have := ell_pos hP; rw [← h]; nlinarith
  constructor
  · obtain ⟨v, hv, h⟩ := (hne.image g).csSup_mem (hf.image g); exact ⟨v, hv, h.symm⟩
  · exact fun v hv => le_csSup (hf.image g).bddAbove ⟨v, hv, rfl⟩

theorem polar_hW {W : Set ℂ} (hb : IsBody W) (v : ℂ) : hW W v = ‖v‖ * hW W (Complex.exp (v.arg * I)) := by
  rw [← hW_smul hb (norm_nonneg _), Complex.norm_mul_exp_arg_mul_I]

theorem hW_even {W : Set ℂ} (hb : IsBody W) (θ : ℝ) : hW W (Complex.exp ((-θ : ℝ) * I)) = hW W (Complex.exp (θ * I)) := by
  rw [← hW_conj hb, ← Complex.exp_conj]; congr 2; simp
theorem hW_per {W : Set ℂ} (hb : IsBody W) (θ : ℝ) : hW W (Complex.exp ((θ + Real.pi / 2 : ℝ) * I)) = hW W (Complex.exp (θ * I)) := by
  rw [← hW_I hb (Complex.exp (θ * I))]; congr 1
  push_cast; rw [add_mul, Complex.exp_add, Complex.exp_pi_div_two_mul_I]; ring

theorem first_mean (h : FirstOrder) : MeanIso := by
  intro W hb ε hε
  have hpi := Real.pi_pos
  have hc : Continuous fun θ : ℝ => hW W (Complex.exp (θ * I)) := (hW_cont hb).comp (by fun_prop)
  -- positivity of the mean
  have hm : 0 < hbar W := by
    have h1 := isoper hb; have h2 := area_pos hb
    have h3 : 0 ≤ hbar W := by
      unfold hbar; refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by positivity) fun θ _ => hW_nonneg hb _)
    rcases h3.eq_or_lt with h4 | h4
    · rw [← h4] at h1; simp at h1; linarith
    · exact h4
  set m := hbar W with hmd
  set η := min (ε * m / 8) (m / 8) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨J, c, c₀, happ⟩ := approx hc (hW_even hb) (hW_per hb) hη0
  -- the constant is close to the mean
  have hc0 : m - η ≤ c₀ := by
    have h1 : ∫ θ in (0 : ℝ)..Real.pi / 4, hW W (Complex.exp (θ * I)) ≤ ∫ θ in (0 : ℝ)..Real.pi / 4, ((c₀ + η) + trig J c θ) := by
      refine intervalIntegral.integral_mono_on (by positivity) (hc.intervalIntegrable _ _) (by apply Continuous.intervalIntegrable; unfold trig; fun_prop) fun θ _ => ?_
      have := (abs_le.1 (happ θ)).2; linarith
    rw [intervalIntegral.integral_add (by simp) (by apply Continuous.intervalIntegrable; unfold trig; fun_prop), trig_int, intervalIntegral.integral_const, smul_eq_mul, sub_zero, add_zero] at h1
    have h2 : m ≤ 4 / Real.pi * (Real.pi / 4 * (c₀ + η)) := by rw [hmd]; unfold hbar; gcongr
    have h3 : 4 / Real.pi * (Real.pi / 4 * (c₀ + η)) = c₀ + η := by field_simp
    rw [h3] at h2; linarith
  set δ := min (ε / 8) (1 / 2) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 2 := min_le_right _ _
  have hδe : δ ≤ ε / 8 := min_le_left _ _
  have hηe : η ≤ ε * m / 8 := min_le_left _ _
  have hηm : η ≤ m / 8 := min_le_right _ _
  filter_upwards [h J c δ hδ0 (by linarith) η hη0, eventually_ge_atTop 1] with n hn hn1
  have hmu := mu_ge hn1
  rw [le_div_iff₀ (by linarith)] at hn
  have key : (1 - δ) * ((c₀ - η) * mu n + Ef n (fun P => ell P * sSup ((fun v : ℂ => trig J c v.arg) '' Mdel δ P))) ≤ Ef n (dW W) := by
    have e : (1 - δ) * ((c₀ - η) * mu n + Ef n (fun P => ell P * sSup ((fun v : ℂ => trig J c v.arg) '' Mdel δ P))) =
        Ef n fun P => (1 - δ) * ((c₀ - η) * ell P + ell P * sSup ((fun v : ℂ => trig J c v.arg) '' Mdel δ P)) := by
      rw [Ef_mul, Ef_add, Ef_mul]; rfl
    rw [e]
    refine Ef_mono fun P hP => ?_
    have hP' := fs_poly hP
    obtain ⟨⟨v, hv, h1⟩, -⟩ := Mdel_attain hP' hδ0.le fun v : ℂ => trig J c v.arg
    rw [h1]
    refine le_trans ?_ (le_dN hP' (hW_inv hb) hv.1)
    rw [polar_hW hb]
    have h2 := (abs_le.1 (happ v.arg)).1
    have h3 := hW_nonneg hb (Complex.exp (v.arg * I))
    have h4 := ell_pos hP'
    calc _ = (1 - δ) * ell P * (c₀ - η + trig J c v.arg) := by ring
      _ ≤ (1 - δ) * ell P * hW W (Complex.exp (v.arg * I)) := by
        have : 0 ≤ (1 - δ) * ell P := mul_nonneg (by linarith) (by linarith)
        gcongr; linarith
      _ ≤ _ := by gcongr; exact hv.2
  refine le_trans ?_ key
  have h5 : (m - 3 * η) * mu n ≤ (c₀ - η) * mu n + Ef n (fun P => ell P * sSup ((fun v : ℂ => trig J c v.arg) '' Mdel δ P)) := by nlinarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h5 (show 0 ≤ 1 - δ by linarith))
  have h6 : (1 - ε) * m ≤ (1 - δ) * (m - 3 * η) := by nlinarith
  calc (1 - ε) * (mu n * m) = ((1 - ε) * m) * mu n := by ring
    _ ≤ ((1 - δ) * (m - 3 * η)) * mu n := by gcongr
    _ = _ := by ring

theorem hbar_nonneg {W : Set ℂ} (hb : IsBody W) : 0 ≤ hbar W := by
  have hpi := Real.pi_pos
  unfold hbar; exact mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by positivity) fun θ _ => hW_nonneg hb _)

theorem sqrt_area_le {W : Set ℂ} (hb : IsBody W) : Real.sqrt (area W / Real.pi) ≤ hbar W := by
  refine Real.sqrt_le_iff.2 ⟨hbar_nonneg hb, ?_⟩
  rw [div_le_iff₀ Real.pi_pos, mul_comm]; exact isoper hb

theorem mean_iso (h : MeanIso) : Isotropic := by
  intro W hb ε hε
  filter_upwards [h W hb (min ε 1) (by positivity), eventually_ge_atTop 1] with n hn hn1
  have hmu := mu_ge hn1
  refine le_trans ?_ hn
  have h1 := sqrt_area_le hb
  have h2 := Real.sqrt_nonneg (area W / Real.pi)
  have h3 : min ε 1 ≤ ε := min_le_left _ _
  have h4 : min ε 1 ≤ 1 := min_le_right _ _
  calc (1 - ε) * (mu n * Real.sqrt (area W / Real.pi)) ≤ (1 - min ε 1) * (mu n * Real.sqrt (area W / Real.pi)) := by gcongr
    _ ≤ _ := by have : 0 ≤ 1 - min ε 1 := by linarith
                gcongr

end Fences.LS

import Fences.LsG9

/-! [Theorem 14.2], (ii) => (i): widths of a convex polygon -/

namespace Fences.LS
open Filter Topology MeasureTheory ComplexConjugate Finset GS GE
open Complex (I)

variable {N : ℕ} {v : Fin N → ℂ}

theorem ip_ps (v : Fin N → ℂ) (j : ℕ) (u : ℂ) : ip (ps v j) u = ∑ i : Fin N, if (i : ℕ) < j then ip (v i) u else 0 := by
  unfold ps ip; rw [Complex.re_sum, Complex.im_sum, sum_mul, sum_mul, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by split_ifs <;> simp
theorem ip_closed (h0 : ∑ i, v i = 0) (u : ℂ) : ∑ i, ip (v i) u = 0 := by
  have r0 : ∑ i, (v i).re = 0 := by have := congrArg Complex.re h0; simpa using this
  have r1 : ∑ i, (v i).im = 0 := by have := congrArg Complex.im h0; simpa using this
  unfold ip; rw [sum_add_distrib, ← sum_mul, ← sum_mul, r0, r1]; ring

/-- the total variation in a direction is at least twice the width -/
theorem tv_ge (h0 : ∑ i, v i = 0) (u : ℂ) (j k : ℕ) : 2 * (ip (ps v j) u - ip (ps v k) u) ≤ ∑ i, |ip (v i) u| := by
  have h1 := ip_closed h0 u
  rcases le_total k j with h | h
  · have e : 2 * (ip (ps v j) u - ip (ps v k) u) = ∑ i : Fin N, (2 * ((if (i : ℕ) < j then ip (v i) u else 0) - if (i : ℕ) < k then ip (v i) u else 0) - ip (v i) u) := by
      rw [sum_sub_distrib, h1, ← mul_sum, sum_sub_distrib, ip_ps, ip_ps]; ring
    rw [e]; refine sum_le_sum fun i _ => ?_
    have a := le_abs_self (ip (v i) u); have b := neg_abs_le (ip (v i) u)
    split_ifs <;> first | omega | linarith
  · have e : 2 * (ip (ps v j) u - ip (ps v k) u) = ∑ i : Fin N, (2 * ((if (i : ℕ) < j then ip (v i) u else 0) - if (i : ℕ) < k then ip (v i) u else 0) + ip (v i) u) := by
      rw [sum_add_distrib, h1, ← mul_sum, sum_sub_distrib, ip_ps, ip_ps]; ring
    rw [e]; refine sum_le_sum fun i _ => ?_
    have a := le_abs_self (ip (v i) u); have b := neg_abs_le (ip (v i) u)
    split_ifs <;> first | omega | linarith

/-- for edges sorted by direction it is at most twice the width -/
theorem tv_le (h0 : ∑ i, v i = 0) (hs : ∀ i j, i < j → (v i).arg ≤ (v j).arg) (φ : ℝ) :
    ∃ j ≤ N, ∃ k ≤ N, ∑ i, |ip (v i) (Complex.exp (φ * I))| ≤ 2 * (ip (ps v j) (Complex.exp (φ * I)) - ip (ps v k) (Complex.exp (φ * I))) := by
  have hpi := Real.pi_pos
  have pol : ∀ (φ : ℝ) i, ip (v i) (Complex.exp (φ * I)) = ‖v i‖ * Real.cos ((v i).arg - φ) := fun φ i => by
    rw [ip_exp, Real.cos_sub, mul_add, ← mul_assoc, ← mul_assoc, Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]
  -- directions in the right half plane
  have key : ∀ φ : ℝ, -(Real.pi / 2) ≤ φ → φ ≤ Real.pi / 2 → ∃ j ≤ N, ∃ k ≤ N, ∑ i, |ip (v i) (Complex.exp (φ * I))| ≤ 2 * (ip (ps v j) (Complex.exp (φ * I)) - ip (ps v k) (Complex.exp (φ * I))) := by
    intro φ h1 h2
    obtain ⟨k, hk, k1, k2⟩ := split_idx (fun i => (v i).arg) hs (φ - Real.pi / 2)
    obtain ⟨j, hj, j1, j2⟩ := split_idx (fun i => (v i).arg) hs (φ + Real.pi / 2)
    refine ⟨j, hj, k, hk, ?_⟩
    have e : 2 * (ip (ps v j) (Complex.exp (φ * I)) - ip (ps v k) (Complex.exp (φ * I))) = ∑ i : Fin N, (2 * ((if (i : ℕ) < j then ip (v i) (Complex.exp (φ * I)) else 0) - if (i : ℕ) < k then ip (v i) (Complex.exp (φ * I)) else 0) - ip (v i) (Complex.exp (φ * I))) := by
      rw [sum_sub_distrib, ip_closed h0, ← mul_sum, sum_sub_distrib, ip_ps, ip_ps]; ring
    rw [e]; refine sum_le_sum fun i _ => ?_
    have hn := norm_nonneg (v i)
    have t1 := Complex.neg_pi_lt_arg (v i); have t2 := Complex.arg_le_pi (v i)
    by_cases c1 : (i : ℕ) < k
    · have h3 := k1 i c1
      have h4 : ip (v i) (Complex.exp (φ * I)) ≤ 0 := by
        rw [pol]; refine mul_nonpos_of_nonneg_of_nonpos hn ?_
        rw [← Real.cos_neg]; exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
      have c2 : (i : ℕ) < j := by by_contra h; have := j2 i (not_lt.1 h); linarith
      simp only [c1, c2, ite_true]; rw [abs_of_nonpos h4]; linarith
    · by_cases c2 : (i : ℕ) < j
      · have h3 := k2 i (not_lt.1 c1); have h5 := j1 i c2
        have h4 : 0 ≤ ip (v i) (Complex.exp (φ * I)) := by
          rw [pol]; exact mul_nonneg hn (Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith))
        simp only [c1, c2, ite_true, ite_false]; rw [abs_of_nonneg h4]; linarith
      · have h5 := j2 i (not_lt.1 c2)
        have h4 : ip (v i) (Complex.exp (φ * I)) ≤ 0 := by
          rw [pol]; refine mul_nonpos_of_nonneg_of_nonpos hn ?_
          exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
        simp only [c1, c2, ite_false]; rw [abs_of_nonpos h4]; linarith
  -- reduction to them
  have hneg : ∀ ψ : ℝ, ∀ u, Complex.exp (ψ * I) = u → ∀ z, ip z (-u) = -ip z u := fun _ u _ z => by simp [ip]; ring
  obtain ⟨ψ, h1, h2, h3⟩ : ∃ ψ : ℝ, -(Real.pi / 2) ≤ ψ ∧ ψ ≤ Real.pi / 2 ∧ (Complex.exp (φ * I) = Complex.exp (ψ * I) ∨ Complex.exp (φ * I) = -Complex.exp (ψ * I)) := by
    set u := Complex.exp (φ * I) with hu
    have hun : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I φ
    have hex : ∀ u : ℂ, ‖u‖ = 1 → u = Complex.exp (u.arg * I) := fun u h => by
      have := Complex.norm_mul_exp_arg_mul_I u; rw [h] at this; simpa using this.symm
    by_cases hr : 0 ≤ u.re
    · have := Complex.abs_arg_le_pi_div_two_iff.2 hr
      exact ⟨u.arg, (abs_le.1 this).1, (abs_le.1 this).2, Or.inl (hex u hun)⟩
    · have := Complex.abs_arg_le_pi_div_two_iff.2 (show 0 ≤ (-u).re by simp; linarith)
      exact ⟨(-u).arg, (abs_le.1 this).1, (abs_le.1 this).2, Or.inr (by rw [← hex (-u) (by rwa [norm_neg])]; simp)⟩
  obtain ⟨j, hj, k, hk, h4⟩ := key ψ h1 h2
  rcases h3 with h3 | h3
  · exact ⟨j, hj, k, hk, by rw [h3]; exact h4⟩
  · refine ⟨k, hk, j, hj, ?_⟩
    rw [h3]; simp only [hneg ψ _ rfl, abs_neg]; linarith

theorem abs_cos_int (θ : ℝ) : ∫ φ in (-Real.pi)..Real.pi, |Real.cos (θ - φ)| = 4 := by
  have hpi := Real.pi_pos
  have hc : Continuous fun x => |Real.cos x| := Real.continuous_cos.abs
  have hper : Function.Periodic (fun x => |Real.cos x|) (2 * Real.pi) := fun x => by simp only; rw [Real.cos_add_two_pi]
  rw [intervalIntegral.integral_comp_sub_left (fun x => |Real.cos x|) θ]
  have h1 := hper.intervalIntegral_add_eq (θ - Real.pi) (-(Real.pi / 2))
  rw [show θ - -Real.pi = θ - Real.pi + 2 * Real.pi by ring, h1, ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ (Real.pi / 2)) (hc.intervalIntegrable _ _)]
  have e1 : ∫ x in (-(Real.pi / 2))..Real.pi / 2, |Real.cos x| = ∫ x in (-(Real.pi / 2))..Real.pi / 2, Real.cos x := intervalIntegral.integral_congr fun x hx => by
    rw [Set.uIcc_of_le (by linarith)] at hx; exact abs_of_nonneg (Real.cos_nonneg_of_neg_pi_div_two_le_of_le hx.1 hx.2)
  have e2 : ∫ x in (Real.pi / 2)..(-(Real.pi / 2) + 2 * Real.pi), |Real.cos x| = ∫ x in (Real.pi / 2)..(-(Real.pi / 2) + 2 * Real.pi), -Real.cos x := intervalIntegral.integral_congr fun x hx => by
    rw [Set.uIcc_of_le (by linarith)] at hx; exact abs_of_nonpos (Real.cos_nonpos_of_pi_div_two_le_of_le hx.1 (by linarith [hx.2]))
  rw [e1, e2, intervalIntegral.integral_neg, integral_cos, integral_cos, Real.sin_neg, Real.sin_pi_div_two, show -(Real.pi / 2) + 2 * Real.pi = -(Real.pi / 2) + 2 * Real.pi from rfl, Real.sin_add_two_pi, Real.sin_neg, Real.sin_pi_div_two]
  norm_num

/-- the length is bounded by the largest width -/
theorem len_width (h0 : ∑ i, v i = 0) (hs : ∀ i j, i < j → (v i).arg ≤ (v j).arg) {D : ℝ}
    (hD : ∀ φ : ℝ, ∀ j ≤ N, ∀ k ≤ N, ip (ps v j) (Complex.exp (φ * I)) - ip (ps v k) (Complex.exp (φ * I)) ≤ D) : len1 v ≤ Real.pi * D := by
  have hpi := Real.pi_pos
  have h1 : ∫ φ in (-Real.pi)..Real.pi, ∑ i, ‖v i‖ * |Real.cos ((v i).arg - φ)| ≤ ∫ φ in (-Real.pi)..Real.pi, 2 * D := by
    refine intervalIntegral.integral_mono_on (by linarith) (by apply Continuous.intervalIntegrable; fun_prop) (by simp) fun φ _ => ?_
    obtain ⟨j, hj, k, hk, h⟩ := tv_le h0 hs φ
    have e : ∑ i, |ip (v i) (Complex.exp (φ * I))| = ∑ i, ‖v i‖ * |Real.cos ((v i).arg - φ)| := sum_congr rfl fun i _ => by
      rw [ip_exp, Real.cos_sub, ← abs_of_nonneg (norm_nonneg (v i)), ← abs_mul, mul_add, ← mul_assoc, ← mul_assoc, Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]
    rw [← e]; have := hD φ j hj k hk; linarith
  rw [intervalIntegral.integral_finset_sum fun i _ => by apply Continuous.intervalIntegrable; fun_prop] at h1
  simp only [intervalIntegral.integral_const_mul, abs_cos_int] at h1
  rw [intervalIntegral.integral_const, smul_eq_mul, ← sum_mul] at h1
  unfold len1; linarith

/-- `φ` as a sum of determinants [Lemma 3.2] -/
theorem ph_dt (z w : ℂ) : ph (srt z) (srt w) = (|ip w z| + |ip w (I * z)| + |ip w (conj z)| + |ip w (I * conj z)|) / 2 := by
  have e : |ip w z| + |ip w (I * z)| + |ip w (conj z)| + |ip w (I * conj z)| = 2 * (max (|w.re| * |z.re|) (|w.im| * |z.im|) + max (|w.re| * |z.im|) (|w.im| * |z.re|)) := by
    have key : ∀ a b : ℝ, |a + b| + |a - b| = 2 * max |a| |b| := fun a b => by
      rcases abs_cases (a + b) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rcases abs_cases (a - b) with ⟨h2, _⟩ | ⟨h2, _⟩ <;> rcases abs_cases a with ⟨h3, _⟩ | ⟨h3, _⟩ <;> rcases abs_cases b with ⟨h4, _⟩ | ⟨h4, _⟩ <;>
        rcases max_cases |a| |b| with ⟨h5, _⟩ | ⟨h5, _⟩ <;> linarith
    have k1 := key (w.re * z.re) (w.im * z.im); have k2 := key (w.im * z.re) (w.re * z.im)
    rw [abs_mul, abs_mul] at k1 k2
    have e1 : ip w z = w.re * z.re + w.im * z.im := rfl
    have e2 : ip w (I * z) = w.im * z.re - w.re * z.im := by simp [ip]; ring
    have e3 : ip w (conj z) = w.re * z.re - w.im * z.im := by simp [ip]; ring
    have e4 : ip w (I * conj z) = w.im * z.re + w.re * z.im := by simp [ip]; ring
    rw [e1, e2, e3, e4, max_comm (|w.re| * |z.im|)]; linarith
  rw [e]; unfold ph srt; simp only
  set a := |z.re|; set b := |z.im|; set c := |w.re|; set d := |w.im|
  have ha : 0 ≤ a := abs_nonneg _; have hb : 0 ≤ b := abs_nonneg _; have hc : 0 ≤ c := abs_nonneg _; have hd : 0 ≤ d := abs_nonneg _
  rcases le_total a b with h | h <;> rcases le_total c d with h' | h' <;>
    simp only [max_eq_left, max_eq_right, min_eq_left, min_eq_right, h, h'] <;>
    [(rw [max_eq_right (show c * a ≤ d * b by gcongr)]); (rw [max_eq_left (show d * a ≤ c * b by gcongr)]); (rw [max_eq_right (show c * b ≤ d * a by gcongr)]); (rw [max_eq_left (show d * b ≤ c * a by gcongr)])] <;>
    [(rcases le_total (c * b) (d * a) with h3 | h3); (rcases le_total (c * a) (d * b) with h3 | h3); (rcases le_total (c * a) (d * b) with h3 | h3); (rcases le_total (c * b) (d * a) with h3 | h3)] <;>
    simp only [max_eq_left, max_eq_right, h3] <;>
    first
    | (rw [max_eq_left (by nlinarith)]; ring)
    | (rw [max_eq_right (by nlinarith)]; ring)

end Fences.LS

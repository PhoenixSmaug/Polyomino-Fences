import Fences.Ls0

/-! The critical point, and the abstract form of [Lemma 5.5] -/

namespace Fences.LS
open Filter Topology GS

theorem a_eq0 (n : ℕ) : a n = GS.cnt n 0 := GS.a_eq n
theorem a_zero : a 0 = 0 := by
  rw [a, Set.ncard_eq_zero (fixed_finite 0)]
  ext P; simp only [Set.mem_empty_iff_false, iff_false]
  intro h; have := h.1.2.1; rw [Finset.card_eq_zero.1 h.1.1] at this; simp at this
theorem a_pos {n : ℕ} (hn : 1 ≤ n) : 0 < a n := by rw [a_eq0]; exact cnt_pos hn

theorem zc_lim : ∃ z, IsCrit z ∧ Tendsto (fun n : ℕ => (a n : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 z⁻¹) := by
  obtain ⟨z, hz⟩ := crit_statement
  refine ⟨z, hz, ?_⟩
  obtain ⟨h0, h1, h2, h3⟩ := hz
  have key : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, Real.exp (-ε) * z⁻¹ ≤ (a n : ℝ) ^ (1 / (n : ℝ)) ∧ (a n : ℝ) ^ (1 / (n : ℝ)) ≤ z⁻¹ := by
    intro ε hε
    obtain ⟨n₀, hn⟩ := h3 ε hε
    filter_upwards [eventually_ge_atTop (max n₀ 1)] with n h
    have hn1 : 1 ≤ n := (le_max_right _ _).trans h
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have e1 : ∀ x : ℝ, 0 ≤ x → (x ^ n) ^ (1 / (n : ℝ)) = x := fun x hx => by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx, mul_one_div_cancel hn0.ne', Real.rpow_one]
    have e2 := h2 n
    have e3 := hn n ((le_max_left _ _).trans h)
    rw [← a_eq0] at e2 e3
    constructor
    · rw [← e1 (Real.exp (-ε) * z⁻¹) (by positivity)]
      refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
      rw [mul_pow, ← Real.exp_nat_mul, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      convert e3 using 2; ring
    · rw [← e1 z⁻¹ (by positivity)]
      refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
      rw [inv_pow, ← one_div, le_div_iff₀ (by positivity)]; exact e2
  rw [tendsto_order]
  constructor
  · intro b hb
    have hc : Tendsto (fun ε : ℝ => Real.exp (-ε) * z⁻¹) (𝓝[>] 0) (𝓝 z⁻¹) := by
      have : Tendsto (fun ε : ℝ => Real.exp (-ε) * z⁻¹) (𝓝 0) (𝓝 (Real.exp (-0) * z⁻¹)) := Continuous.tendsto (by fun_prop) 0
      rw [neg_zero, Real.exp_zero, one_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    obtain ⟨ε, h, hε⟩ := ((hc.eventually_const_lt hb).and self_mem_nhdsWithin).exists
    exact (key ε hε).mono fun n hn => h.trans_le hn.1
  · intro b hb
    exact (key 1 one_pos).mono fun n hn => hn.2.trans_lt hb

theorem zc_statement : ZcStatement := by
  obtain ⟨z, hz, h⟩ := zc_lim
  have h1 : lam = z⁻¹ := h.limUnder_eq
  have h2 : zc = z := by rw [zc, h1, inv_inv]
  exact ⟨h1 ▸ h, h2 ▸ hz⟩
theorem zcrit : IsCrit zc := zc_statement.2
theorem zc_pos : 0 < zc := zcrit.1
theorem zc_lt : zc < 1 := zcrit.2.1
theorem bb_le (n : ℕ) : bb n ≤ 1 := by unfold bb; rw [a_eq0]; exact zcrit.2.2.1 n
theorem bb_nonneg (n : ℕ) : 0 ≤ bb n := by have := zc_pos; unfold bb; positivity
theorem bb_pos {n : ℕ} (hn : 1 ≤ n) : 0 < bb n := by have := zc_pos; have : (0 : ℝ) < a n := by { exact_mod_cast a_pos hn }; unfold bb; positivity
theorem bb_mul (m n : ℕ) : bb m * bb n ≤ bb (m + n) := by
  have h := cnt_mul m n 0 0
  rw [add_zero, ← a_eq0, ← a_eq0, ← a_eq0] at h
  have h' : (a m : ℝ) * a n ≤ a (m + n) := by exact_mod_cast h
  have := zc_pos
  unfold bb; rw [pow_add]
  calc _ = (a m : ℝ) * a n * (zc ^ m * zc ^ n) := by ring
    _ ≤ _ := by gcongr
theorem bb_exp {ε : ℝ} (h : 0 < ε) : ∃ n₀ : ℕ, ∀ n ≥ n₀, Real.exp (-ε * n) ≤ bb n := by
  unfold bb; simp_rw [a_eq0]; exact zcrit.2.2.2 ε h

/-- the abstract form of [Lemma 5.5], for `w = -log b` -/
theorem bui_abs (w : ℕ → ℝ) (h0 : ∀ n, 0 ≤ w n) (hs : ∀ m n, 1 ≤ m → 1 ≤ n → w (m + n) ≤ w m + w n)
    (hp : ∀ n, 5 ≤ n → ∃ l, n ≤ 5 * l ∧ 2 * l ≤ n ∧ w l + w (n - l) ≤ w n + 3 * Real.log n) (he : ∀ ε > 0, ∃ n₀ : ℕ, ∀ n : ℕ, n ≥ n₀ → w n ≤ ε * n) :
    ∃ C, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → w n ≤ C * (1 + Real.log n) ^ 2 := by
  have h10 := Real.log_pos (show (1 : ℝ) < 10 by norm_num)
  have h52 : Real.log 5 + Real.log 2 = Real.log 10 := by rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  -- some small value
  have some : ∀ N : ℕ, 5 ≤ N → ∃ l, N ≤ 5 * l ∧ l ≤ N ∧ w l ≤ 15 * Real.log (10 * N) := by
    intro N hN
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hLN : Real.log (10 * N) = Real.log 10 + Real.log N := Real.log_mul (by norm_num) hN0.ne'
    have hLN0 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
    obtain ⟨l, hl, hmin⟩ := (Finset.Icc 1 N |>.filter fun l => N ≤ 5 * l).exists_min_image w ⟨N, by simp; omega⟩
    simp only [Finset.mem_filter, Finset.mem_Icc] at hl hmin
    refine ⟨l, hl.2, hl.1.2, ?_⟩
    by_contra hcon
    push Not at hcon
    set κ := 15 * Real.log (10 * N) / N with hκ
    have hκN : κ * N = 15 * Real.log (10 * N) := by rw [hκ]; field_simp
    have hκ0 : 0 ≤ κ := by rw [hκ, hLN]; positivity
    have claim : ∀ n : ℕ, N ≤ 5 * n → n / N * w l - κ * n + 3 * Real.log n + 3 * Real.log 10 ≤ w n := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
      intro hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      rcases le_or_gt n N with h | h
      · have h1 := hmin n ⟨⟨by omega, h⟩, hn⟩
        have h2 : (n : ℝ) / N ≤ 1 := by rw [div_le_one hN0]; exact_mod_cast h
        have h3 : (N : ℝ) ≤ 5 * n := by exact_mod_cast hn
        have h4 : 3 * Real.log (10 * N) ≤ κ * n := by nlinarith
        have h5 : Real.log n ≤ Real.log N := Real.log_le_log hn0 (by exact_mod_cast h)
        have h6 : n / N * w l ≤ w l := mul_le_of_le_one_left (h0 _) h2
        rw [hLN] at h4; linarith
      · obtain ⟨k, k1, k2, k3⟩ := hp n (by omega)
        have i1 := ih k (by omega) (by omega)
        have i2 := ih (n - k) (by omega) (by omega)
        have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
        have c1 : Real.log n - Real.log 5 ≤ Real.log k := by
          rw [← Real.log_div hn0.ne' (by norm_num)]
          refine Real.log_le_log (by positivity) ?_
          rw [div_le_iff₀ (by norm_num)]; exact_mod_cast (by omega : n ≤ k * 5)
        have c2 : Real.log n - Real.log 2 ≤ Real.log (n - k : ℕ) := by
          rw [← Real.log_div hn0.ne' (by norm_num)]
          refine Real.log_le_log (by positivity) ?_
          rw [div_le_iff₀ (by norm_num)]; exact_mod_cast (by omega : n ≤ (n - k) * 2)
        have hcast : ((n - k : ℕ) : ℝ) = n - k := by rw [Nat.cast_sub (by omega)]
        have e : (n : ℝ) / N * w l - κ * n = (k / N * w l - κ * k) + (((n - k : ℕ) : ℝ) / N * w l - κ * ((n - k : ℕ) : ℝ)) := by rw [hcast]; ring
        linarith
    -- contradiction for large n
    have hpos : 0 < w l / N - κ := by rw [hκ, ← sub_div]; exact div_pos (by linarith) hN0
    obtain ⟨n₀, hn⟩ := he ((w l / N - κ) / 2) (by positivity)
    have g1 := hn (max n₀ N) (le_max_left _ _)
    have hmN : N ≤ max n₀ N := le_max_right _ _
    have g2 := claim (max n₀ N) (by omega)
    set m := max n₀ N
    have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
    have g3 := Real.log_nonneg hm0
    have e : (m : ℝ) / N * w l - κ * m = (w l / N - κ) * m := by ring
    rw [e] at g2; nlinarith
  obtain ⟨M, hM0, hM⟩ : ∃ M, 0 ≤ M ∧ ∀ n < 5, w n ≤ M := ⟨∑ i ∈ Finset.range 5, w i, Finset.sum_nonneg fun i _ => h0 i, fun n hn => Finset.single_le_sum (f := w) (fun i _ => h0 i) (Finset.mem_range.2 hn)⟩
  refine ⟨M + 225, by linarith, fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn
  have hL : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hL1 : 1 ≤ (1 + Real.log n) ^ 2 := one_le_pow₀ (by linarith)
  rcases lt_or_ge n 5 with h | h
  · have := hM n h; nlinarith
  · obtain ⟨l, l1, l2, l3⟩ := some n h
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    rw [Real.log_mul (by norm_num) hn0.ne'] at l3
    have h10b : Real.log 10 ≤ 3 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have : (2 : ℝ) ^ 3 = 8 := by norm_num
      have h3 := Real.add_one_le_exp (1 : ℝ)
      have h4 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      have h5 := Real.exp_one_gt_d9
      rw [h4]
      calc (10 : ℝ) ≤ 2.7 ^ 3 := by norm_num
        _ ≤ _ := by gcongr; linarith
    rcases l2.eq_or_lt with rfl | hlt
    · nlinarith
    · have i1 := ih (n - l) (by omega) (by omega)
      have i2 := hs l (n - l) (by omega) (by omega)
      rw [Nat.add_sub_cancel' l2] at i2
      have hr0 : (0 : ℝ) < ((n - l : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - l)
      have c1 : Real.log (n - l : ℕ) ≤ Real.log n - 1 / 5 := by
        have h1 : Real.log (((n - l : ℕ) : ℝ) / n) ≤ ((n - l : ℕ) : ℝ) / n - 1 := Real.log_le_sub_one_of_pos (by positivity)
        rw [Real.log_div hr0.ne' hn0.ne'] at h1
        have h2 : ((n - l : ℕ) : ℝ) / n ≤ 4 / 5 := by
          rw [div_le_div_iff₀ hn0 (by norm_num)]; exact_mod_cast (by omega : (n - l) * 5 ≤ 4 * n)
        linarith
      have c0 : 0 ≤ Real.log (n - l : ℕ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n - l))
      have c2 : (1 + Real.log (n - l : ℕ)) ^ 2 ≤ (1 + Real.log n) ^ 2 - 1 / 5 * (1 + Real.log n) := by nlinarith
      nlinarith

end Fences.LS

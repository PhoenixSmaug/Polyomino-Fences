import Fences.LsI1

/-! [Lemma 23.1] -/

namespace Fences.LS
open Filter Topology MeasureTheory Finset GS
open Complex (I)

theorem bb_win : ∃ C > 0, ∃ n₁ : ℕ, ∀ n ≥ n₁, ∀ k : ℕ, (k : ℝ) ≤ Real.sqrt n / Real.log n → |Real.log (bb (n + k)) - Real.log (bb n)| ≤ C * k * Real.log n / Real.sqrt n := by
  obtain ⟨n₀, δ, K, hδ, hK, hreg⟩ := reg
  obtain ⟨C2, hC2⟩ := two_statement.2
  obtain ⟨C, hC, n₁, h⟩ := win_abs n₀ hδ hK (show 0 < max C2 1 by positivity)
  refine ⟨C, hC, max n₁ 1, fun n hn k hk => ?_⟩
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have h1 := h _ (hreg Set.univ) n ((le_max_left _ _).trans hn) k hk (Or.inl ?_)
  · rw [fil_univ, fil_univ] at h1; exact h1.2.2
  · rw [fil_univ]; refine le_trans (Real.exp_le_exp.2 ?_) (hC2 n hn1)
    rw [neg_mul, neg_le_neg_iff]; gcongr; exact le_max_left _ _

noncomputable def mm (n : ℕ) : ℕ := ⌈Real.log n ^ 3⌉₊
/-- the weights before normalisation -/
noncomputable def w0 (n N : ℕ) : ℝ := bb N * Real.exp (-(N / n)) * krn (mm n) ((N - n) / kn n)
noncomputable def Zn (n : ℕ) : ℝ := ∑' N, w0 n N
noncomputable def wn (n N : ℕ) : ℝ := w0 n N / Zn n

theorem w0_nn (n N : ℕ) : 0 ≤ w0 n N := by unfold w0; have := bb_nonneg N; have := krn_nn (mm n) ((N - n) / kn n); positivity

/-- moments of the exponential weights -/
theorem mom_exp {n : ℕ} (hn : 1 ≤ n) : Summable (fun N : ℕ => (N : ℝ) ^ 3 * Real.exp (-(N / n))) ∧ ∑' N : ℕ, (N : ℝ) ^ 3 * Real.exp (-(N / n)) ≤ 192 * (n : ℝ) ^ 4 := by
  have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set q := Real.exp (-(1 / (2 * n) : ℝ)) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hx : 0 < 1 / (2 * (n : ℝ)) := by positivity
  have hx1 : 1 / (2 * (n : ℝ)) ≤ 1 / 2 := by gcongr; linarith
  have hq1 : 1 - q ≥ 1 / (4 * n) := by
    -- `e^{-x} ≤ 1/(1+x) ≤ 1 - x/2`
    have h1 : q ≤ 1 / (1 + 1 / (2 * n)) := by
      rw [hq, Real.exp_neg, ← one_div]; gcongr
      have := Real.add_one_le_exp (1 / (2 * (n : ℝ))); linarith
    have h2 : 1 / (1 + 1 / (2 * (n : ℝ))) ≤ 1 - 1 / (2 * n) / 2 := by rw [div_le_iff₀ (by positivity)]; nlinarith
    have h3 : 1 / (2 * (n : ℝ)) / 2 = 1 / (4 * n) := by field_simp; norm_num
    rw [h3] at h2; linarith
  have hqlt : q < 1 := by have : 0 < 1 / (4 * (n : ℝ)) := by positivity
                          linarith
  have hle : ∀ N : ℕ, (N : ℝ) ^ 3 * Real.exp (-(N / n)) ≤ 48 * (n : ℝ) ^ 3 * q ^ N := fun N => by
    have h1 := Real.pow_div_factorial_le_exp ((N : ℝ) / (2 * n)) (by positivity) 3
    have h2 : (N : ℝ) ^ 3 ≤ 48 * n ^ 3 * Real.exp (N / (2 * n)) := by
      have e : ((N : ℝ) / (2 * n)) ^ 3 / (Nat.factorial 3 : ℕ) = N ^ 3 / (48 * n ^ 3) := by norm_num [Nat.factorial]; field_simp; ring
      rw [e, div_le_iff₀ (by positivity)] at h1; linarith
    have h3 : q ^ N = Real.exp (-(N / (2 * n))) := by rw [hq, ← Real.exp_nat_mul]; congr 1; ring
    have h4 : Real.exp (N / (2 * n)) * Real.exp (-(N / n)) = Real.exp (-(N / (2 * n))) := by rw [← Real.exp_add]; congr 1; field_simp; ring
    calc _ ≤ 48 * n ^ 3 * Real.exp (N / (2 * n)) * Real.exp (-(N / n)) := by gcongr
      _ = _ := by rw [mul_assoc, h4, h3]
  have hg := (summable_geometric_of_lt_one hq0.le hqlt).mul_left (48 * (n : ℝ) ^ 3)
  have hs := Summable.of_nonneg_of_le (fun N => by positivity) hle hg
  refine ⟨hs, (hs.tsum_le_tsum hle hg).trans ?_⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one hq0.le hqlt]
  have h5 : (1 - q)⁻¹ ≤ 4 * n := by rw [inv_le_comm₀ (by linarith) (by positivity)]; rw [← one_div]; exact hq1
  calc 48 * (n : ℝ) ^ 3 * (1 - q)⁻¹ ≤ 48 * (n : ℝ) ^ 3 * (4 * n) := by gcongr
    _ = _ := by ring

theorem w0_le (n N : ℕ) : w0 n N ≤ (N : ℝ) ^ 3 * Real.exp (-(N / n)) := by
  unfold w0
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h; simp [bb, a_zero]
  have h1 := krn_le (mm n) ((N - n) / kn n); have h2 := krn_nn (mm n) ((N - n) / kn n)
  have h3 := bb_le N; have h4 := bb_nonneg N
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast h
  have h5 : 1 ≤ (N : ℝ) ^ 3 := one_le_pow₀ hN
  calc _ ≤ 1 * Real.exp (-(N / n)) * 1 := by gcongr
    _ ≤ _ := by rw [one_mul, mul_one]; exact le_mul_of_one_le_left (Real.exp_pos _).le h5
theorem w0_sum {n : ℕ} (hn : 1 ≤ n) : Summable (w0 n) := Summable.of_nonneg_of_le (w0_nn n) (w0_le n) (mom_exp hn).1

/-- the facts for large `n` -/
theorem Zn_low : ∃ c > 0, ∃ n₁ : ℕ, 3 ≤ n₁ ∧ ∀ n ≥ n₁, 1 ≤ kn n ∧ kn n * Real.log n ^ 5 ≤ Real.sqrt n / Real.log n ∧ c * (kn n * bb n) ≤ Zn n := by
  obtain ⟨C, hC, n₁, h⟩ := bb_win
  have e1 : ∀ᶠ n : ℕ in atTop, max 2 C ≤ Real.log n := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  -- `√n / log⁷ n → ∞`
  have e2 : ∀ᶠ n : ℕ in atTop, 2 ≤ kn n := by
    have h1 : Tendsto (fun x : ℝ => Real.log x ^ 14 / x) atTop (𝓝 0) := by
      have := Real.tendsto_pow_log_div_mul_add_atTop 1 0 14 one_ne_zero
      refine this.congr fun x => by rw [one_mul, add_zero]
    have h2 := (h1.comp tendsto_natCast_atTop_atTop).eventually_le_const (show (0 : ℝ) < 1 / 4 by norm_num)
    filter_upwards [h2, e1, eventually_ge_atTop 1] with n h3 h4 h5
    have hn0 : (0 : ℝ) < n := by exact_mod_cast h5
    have hl : 0 < Real.log n := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans h4)
    simp only [Function.comp] at h3
    rw [div_le_iff₀ hn0] at h3
    unfold kn; rw [le_div_iff₀ (by positivity)]
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, ← pow_mul]; norm_num; linarith
  obtain ⟨n₂, hn₂⟩ := eventually_atTop.1 (e1.and (e2.and (eventually_ge_atTop (max n₁ 3))))
  refine ⟨Real.exp (-3) / 4, by positivity, max n₂ 3, le_max_right _ _, fun n hn => ?_⟩
  obtain ⟨f1, f2, f3⟩ := hn₂ n ((le_max_left _ _).trans hn)
  have hn3 : 3 ≤ n := (le_max_right _ _).trans hn
  have hn0 : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  set l := Real.log n with hl
  have l2 : 2 ≤ l := (le_max_left _ _).trans f1
  have lC : C ≤ l := (le_max_right _ _).trans f1
  have hk : kn n = Real.sqrt n / l ^ 7 := rfl
  have hq0 : 0 < Real.sqrt n := Real.sqrt_pos.2 (by linarith)
  have hk5 : kn n * l ^ 5 ≤ Real.sqrt n / l := by
    rw [hk, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : l ^ 6 ≤ l ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
    calc Real.sqrt n * l ^ 5 * l = Real.sqrt n * l ^ 6 := by ring
      _ ≤ _ := by gcongr
  refine ⟨by linarith, hk5, ?_⟩
  have hkn0 : 0 < kn n := by linarith
  -- the terms `n ≤ N ≤ n + k_n`
  set M := ⌊kn n⌋₊ with hM
  have hM1 : (M : ℝ) ≤ kn n := Nat.floor_le hkn0.le
  have hM2 : kn n / 2 ≤ M := by have := Nat.lt_floor_add_one (kn n); linarith
  have hterm : ∀ j ∈ range M, bb n * (Real.exp (-3) / 2) ≤ w0 n (n + j) := fun j hj => by
    have hj' : (j : ℝ) ≤ kn n := le_trans (by exact_mod_cast (mem_range.1 hj).le) hM1
    have hkl : kn n ≤ Real.sqrt n / l := le_trans (le_mul_of_one_le_right hkn0.le (one_le_pow₀ (by linarith))) hk5
    have h1 := h n ((le_max_left _ _).trans f3) j (hj'.trans hkl)
    have h2 : C * j * l / Real.sqrt n ≤ 1 := by
      rw [div_le_one hq0]
      calc C * j * l ≤ l * (Real.sqrt n / l ^ 7) * l := by rw [← hk]; gcongr
        _ = Real.sqrt n / l ^ 5 := by field_simp
        _ ≤ _ := div_le_self hq0.le (one_le_pow₀ (by linarith))
    have bn := bb_pos (n := n) (by omega); have bj := bb_pos (n := n + j) (by omega)
    have h3 : bb n * Real.exp (-1) ≤ bb (n + j) := by
      rw [← Real.exp_log bn, ← Real.exp_log bj, ← Real.exp_add, Real.exp_le_exp]; have := (abs_le.1 (h1.trans h2)).1; linarith
    have h4 : Real.exp (-2) ≤ Real.exp (-(((n + j : ℕ) : ℝ) / n)) := by
      apply Real.exp_le_exp.2; rw [neg_le_neg_iff, div_le_iff₀ (by linarith)]
      have : (j : ℝ) ≤ n := by
        refine hj'.trans (hkl.trans ((div_le_self hq0.le (by linarith)).trans ?_))
        have : 1 ≤ Real.sqrt n := Real.one_le_sqrt.2 (by linarith)
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ n by linarith)]
      push_cast; linarith
    have hmm : 1 ≤ mm n := Nat.one_le_ceil_iff.2 (by positivity)
    have h5 : 1 / 2 ≤ krn (mm n) ((((n + j : ℕ) : ℝ) - n) / kn n) := krn_low hmm (by
      push_cast; rw [add_sub_cancel_left, abs_of_nonneg (by positivity), div_le_one hkn0]; exact hj')
    unfold w0
    calc _ = bb n * Real.exp (-1) * Real.exp (-2) * (1 / 2) := by rw [mul_assoc (bb n), ← Real.exp_add]; norm_num; ring
      _ ≤ _ := by gcongr
  have hs := w0_sum (n := n) (by omega)
  have h6 : ∑ j ∈ range M, w0 n (n + j) ≤ Zn n := by
    have := hs.sum_le_tsum ((range M).image fun j => n + j) fun N _ => w0_nn n N
    rwa [sum_image fun a _ b _ h => Nat.add_left_cancel h] at this
  refine le_trans ?_ h6
  have h7 := card_nsmul_le_sum _ _ _ hterm
  rw [card_range, nsmul_eq_mul] at h7
  refine le_trans ?_ h7
  have bn := bb_nonneg n
  calc Real.exp (-3) / 4 * (kn n * bb n) = kn n / 2 * (bb n * (Real.exp (-3) / 2)) := by ring
    _ ≤ _ := by gcongr

/-- the far sizes -/
theorem far_small : Tendsto (fun n : ℕ => 192 * (n : ℝ) ^ 4 * Real.exp (-(2 * Real.log n ^ 3)) / bb n) atTop (𝓝 0) := by
  obtain ⟨C2, hC2⟩ := two_statement.2
  set B := max C2 1
  refine squeeze_zero' (Eventually.of_forall fun n => div_nonneg (by positivity) (bb_nonneg n)) ?_ ((tendsto_one_div_atTop_nhds_zero_nat.const_mul 192).trans (by rw [mul_zero]))
  have e1 : ∀ᶠ n : ℕ in atTop, 4 * B + 5 ≤ Real.log n := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  filter_upwards [e1, eventually_ge_atTop 1] with n h1 h2
  have hn0 : (0 : ℝ) < n := by exact_mod_cast h2
  have hb := bb_pos h2
  have hB1 : 1 ≤ B := le_max_right _ _
  set l := Real.log n with hl
  have h3 : Real.exp (-(B * (1 + l) ^ 2)) ≤ bb n := le_trans (Real.exp_le_exp.2 (by rw [neg_mul, neg_le_neg_iff]; gcongr; exact le_max_left _ _)) (hC2 n h2)
  have h4 : (n : ℝ) = Real.exp l := (Real.exp_log hn0).symm
  rw [div_le_iff₀ hb]
  have h5 : (n : ℝ) ^ 4 * Real.exp (-(2 * l ^ 3)) ≤ 1 / n * Real.exp (-(B * (1 + l) ^ 2)) := by
    rw [h4, ← Real.exp_nat_mul, ← Real.exp_add, one_div, ← Real.exp_neg, ← Real.exp_add, Real.exp_le_exp]
    push_cast
    have a1 : (1 + l) ^ 2 ≤ 4 * l ^ 2 := by nlinarith
    have a2 : B * (1 + l) ^ 2 ≤ B * (4 * l ^ 2) := by gcongr
    have a3 : (4 * B + 5) * l ^ 2 ≤ l * l ^ 2 := by gcongr
    nlinarith [pow_pos (show 0 < l by linarith) 3]
  calc 192 * (n : ℝ) ^ 4 * Real.exp (-(2 * l ^ 3)) = 192 * ((n : ℝ) ^ 4 * Real.exp (-(2 * l ^ 3))) := by ring
    _ ≤ 192 * (1 / n * Real.exp (-(B * (1 + l) ^ 2))) := by gcongr
    _ ≤ 192 * (1 / n * bb n) := by gcongr
    _ = _ := by ring

theorem far_sum : ∀ ε > 0, ∃ n₂ : ℕ, ∀ n ≥ n₂, Summable (fun N : ℕ => wn n N * (N : ℝ) ^ 3) ∧ ∑' N : ℕ, (if |(N : ℝ) - n| ≤ kn n * Real.log n ^ 5 then 0 else wn n N * (N : ℝ) ^ 3) ≤ ε := by
  intro ε hε
  obtain ⟨c, hc, n₁, hn₁, h⟩ := Zn_low
  have e1 : ∀ᶠ n : ℕ in atTop, 5 ≤ Real.log n := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  obtain ⟨n₂, hn₂⟩ := eventually_atTop.1 (e1.and ((far_small.eventually_le_const (show 0 < ε * c by positivity)).and (eventually_ge_atTop n₁)))
  refine ⟨n₂, fun n hn => ?_⟩
  obtain ⟨f1, f2, f3⟩ := hn₂ n hn
  obtain ⟨g1, g2, g3⟩ := h n f3
  have hn1 : 1 ≤ n := by omega
  have hb := bb_pos hn1
  set l := Real.log n with hl
  have hk0 : 0 < kn n := by linarith
  have hZ : 0 < Zn n := lt_of_lt_of_le (by positivity) g3
  obtain ⟨m1, m2⟩ := mom_exp hn1
  have hs3 : Summable fun N : ℕ => w0 n N * (N : ℝ) ^ 3 := by
    refine Summable.of_nonneg_of_le (fun N => mul_nonneg (w0_nn n N) (by positivity)) (fun N => ?_) m1
    unfold w0
    have h1 := krn_le (mm n) ((N - n) / kn n); have h2 := krn_nn (mm n) ((N - n) / kn n)
    have h3 := bb_le N; have h4 := bb_nonneg N
    calc _ ≤ 1 * Real.exp (-(N / n)) * 1 * (N : ℝ) ^ 3 := by gcongr
      _ = _ := by ring
  have hsw : Summable fun N : ℕ => wn n N * (N : ℝ) ^ 3 := (hs3.div_const (Zn n)).congr fun N => by unfold wn; ring
  refine ⟨hsw, ?_⟩
  have hfar : ∀ N : ℕ, (if |(N : ℝ) - n| ≤ kn n * l ^ 5 then 0 else wn n N * (N : ℝ) ^ 3) ≤ Real.exp (-(2 * l ^ 3)) / Zn n * ((N : ℝ) ^ 3 * Real.exp (-(N / n))) := fun N => by
    split_ifs with hN
    · positivity
    push Not at hN
    have hmm : 1 ≤ mm n := Nat.one_le_ceil_iff.2 (by positivity)
    have hmu : (mm n : ℝ) ≤ l ^ 3 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have hml : l ^ 3 ≤ mm n := Nat.le_ceil _
    have h1 : krn (mm n) ((N - n) / kn n) ≤ Real.exp (-(2 * l ^ 3)) := by
      refine (krn_far hmm ?_).trans (Real.exp_le_exp.2 (by linarith))
      rw [abs_div, abs_of_pos hk0, le_div_iff₀ hk0]
      refine le_trans ?_ hN.le
      rw [mul_comm]; gcongr
      have he : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
      calc 4 * (mm n : ℝ) * Real.exp 1 ≤ 4 * (l ^ 3 + 1) * 3 := by gcongr
        _ ≤ 24 * l ^ 3 := by nlinarith [one_le_pow₀ (show 1 ≤ l by linarith) (n := 3)]
        _ ≤ l ^ 2 * l ^ 3 := by gcongr; nlinarith
        _ = _ := by ring
    have h2 := krn_nn (mm n) ((N - n) / kn n)
    have h3 := bb_le N; have h4 := bb_nonneg N
    unfold wn w0
    calc _ ≤ 1 * Real.exp (-(N / n)) * Real.exp (-(2 * l ^ 3)) / Zn n * (N : ℝ) ^ 3 := by gcongr
      _ = _ := by ring
  have hs4 : Summable fun N : ℕ => (if |(N : ℝ) - n| ≤ kn n * l ^ 5 then 0 else wn n N * (N : ℝ) ^ 3) :=
    Summable.of_nonneg_of_le (fun N => by split_ifs; exacts [le_rfl, mul_nonneg (div_nonneg (w0_nn n N) hZ.le) (by positivity)]) hfar (m1.mul_left _)
  refine (hs4.tsum_le_tsum hfar (m1.mul_left _)).trans ?_
  rw [tsum_mul_left]
  calc _ ≤ Real.exp (-(2 * l ^ 3)) / Zn n * (192 * (n : ℝ) ^ 4) := by gcongr
    _ ≤ Real.exp (-(2 * l ^ 3)) / (c * (1 * bb n)) * (192 * (n : ℝ) ^ 4) := by gcongr; exact le_trans (by gcongr) g3
    _ = 1 / c * (192 * (n : ℝ) ^ 4 * Real.exp (-(2 * l ^ 3)) / bb n) := by field_simp
    _ ≤ 1 / c * (ε * c) := by gcongr
    _ = ε := by field_simp

/-- part (a) -/
theorem avg_a : ∃ C : ℝ, ∃ n₁ : ℕ, 3 ≤ n₁ ∧ ∀ n ≥ n₁, 0 < Zn n ∧ ∀ f : Finset Cell → Cell → ℝ, (∃ B : ℝ, ∀ P o, |f P o| ≤ B) →
    |∑' N, wn n N * Ex N (fun P => (∑ o ∈ P, f P o) / n)| ≤ C * nG n f := by
  classical
  obtain ⟨c₀, hc₀, n₁, hn₁, h⟩ := Zn_low
  refine ⟨2 / c₀, n₁, hn₁, fun n hn => ?_⟩
  obtain ⟨g1, g2, g3⟩ := h n hn
  have hn1 : 1 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hb := bb_pos hn1
  have hk0 : 0 < kn n := by linarith
  have hZ : 0 < Zn n := lt_of_lt_of_le (by positivity) g3
  have hz := zc_pos
  refine ⟨hZ, fun f ⟨B, hB⟩ => ?_⟩
  set k := kn n
  let S : ℕ → ℝ := fun N => ∑ P ∈ FA N, ∑ o ∈ P, f P o
  have hS : ∀ N, |S N| ≤ a N * (N * B) := fun N => by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (N * B) fun P hP => ?_).trans (by rw [FA_card, nsmul_eq_mul]))
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ B fun o _ => hB P o).trans (by rw [(mem_FA.1 hP).1.1, nsmul_eq_mul]))
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB ∅ 0)
  -- the coefficients
  let c : ℕ → ℂ := fun N => ((S N * zc ^ N * Real.exp (-(N / n)) : ℝ) : ℂ)
  let u : ℕ → ℝ := fun N => ((N : ℝ) - n) / k
  have hcn : ∀ N, ‖c N‖ ≤ B * ((N : ℝ) ^ 3 * Real.exp (-(N / n))) := fun N => by
    simp only [c]; rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (pow_pos hz N)]
    have h1 := hS N; have h2 := bb_le N
    unfold bb at h2
    have h3 : |S N| * zc ^ N ≤ N * B := by
      calc _ ≤ a N * (N * B) * zc ^ N := by gcongr
        _ = (a N * zc ^ N) * (N * B) := by ring
        _ ≤ 1 * (N * B) := by gcongr
        _ = _ := one_mul _
    have h4 : (N : ℝ) ≤ (N : ℝ) ^ 3 := by
      rcases Nat.eq_zero_or_pos N with h | h
      · subst h; simp
      · exact le_self_pow₀ (by exact_mod_cast h) (by norm_num)
    calc _ ≤ (N * B) * Real.exp (-(N / n)) := by gcongr
      _ ≤ ((N : ℝ) ^ 3 * B) * Real.exp (-(N / n)) := by gcongr
      _ = _ := by ring
  have hcs : Summable fun N => ‖c N‖ := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hcn ((mom_exp hn1).1.mul_left B)
  have hE : ∀ x : ℝ, ‖Complex.exp (I * (x : ℂ))‖ = 1 := fun x => by rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I x
  let F : ℝ → ℂ := fun s => ∑' N, c N * Complex.exp (I * (u N * s : ℝ))
  have hFs : ∀ s, HasSum (fun N => c N * Complex.exp (I * (u N * s : ℝ))) (F s) := fun s => by
    refine (Summable.of_norm ?_).hasSum
    refine hcs.congr fun N => ?_
    rw [norm_mul, hE, mul_one]
  have hFc : Continuous F := continuous_tsum (fun N => by fun_prop) hcs fun N s => by rw [norm_mul, hE, mul_one]
  have hmm : 1 ≤ mm n := Nat.one_le_ceil_iff.2 (by have : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n)); positivity)
  have key := arc_bound hcs hFs hFc hmm
  -- `F` on the arc
  have hFD : ∀ s : ℝ, ‖F s‖ = ‖Dl f (zc * Complex.exp (-(1 / n : ℝ) + I * (s / k : ℝ)))‖ := fun s => by
    have e : Dl f (zc * Complex.exp (-(1 / n : ℝ) + I * (s / k : ℝ))) = Complex.exp (I * (n * (s / k) : ℝ)) * F s := by
      simp only [F]; unfold Dl; rw [← tsum_mul_left]; refine tsum_congr fun N => ?_
      have h1 : (∑ᶠ P ∈ Fixed N, ∑ o ∈ P, f P o) = S N := by simp only [S, FA]; rw [finsum_mem_eq_finite_toFinset_sum _ (fixed_finite N)]
      rw [h1, mul_pow, ← Complex.exp_nat_mul]
      simp only [c, u]
      have h2 : Complex.exp ((N : ℂ) * (-((1 / n : ℝ) : ℂ) + I * ((s / k : ℝ) : ℂ))) = ((Real.exp (-(N / n)) : ℝ) : ℂ) * (Complex.exp (I * (n * (s / k) : ℝ)) * Complex.exp (I * (((N : ℝ) - n) / k * s : ℝ))) := by
        rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
      rw [h2]; push_cast; ring
    rw [e, norm_mul, hE, one_mul]
  have hint : ∫ t in (-1 : ℝ)..1, ‖F t‖ = k * (n * bb n * nG n f) := by
    unfold nG
    rw [mul_div_cancel₀ _ (by positivity)]
    simp only [hFD]
    have := intervalIntegral.integral_comp_div (a := -1) (b := 1) (fun θ => ‖Dl f (zc * Complex.exp (-(1 / n : ℝ) + I * (θ : ℝ)))‖) hk0.ne'
    rw [this, smul_eq_mul, neg_div]
  rw [hint] at key
  -- the sum with the weights
  have hsum : ∑' N, wn n N * Ex N (fun P => (∑ o ∈ P, f P o) / n) = (∑' N, S N * zc ^ N * Real.exp (-(N / n)) * krn (mm n) (u N)) / (n * Zn n) := by
    rw [← tsum_div_const]; refine tsum_congr fun N => ?_
    unfold wn w0
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h
      have : S 0 = 0 := by have := hS 0; rw [a_zero] at this; simpa using this
      rw [this]; simp [bb, a_zero]
    · have ha : (a N : ℝ) ≠ 0 := by exact_mod_cast (a_pos h).ne'
      rw [Ex_eq, ← sum_div]; unfold bb; simp only [S, u, k]; field_simp
  have hsum2 : |∑' N, S N * zc ^ N * Real.exp (-(N / n)) * krn (mm n) (u N)| ≤ 2 * (k * (n * bb n * nG n f)) := by
    refine le_trans (le_of_eq ?_) key
    rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_tsum]; congr 1
    exact tsum_congr fun N => by simp only [c]; push_cast; ring
  rw [hsum, abs_div, abs_of_pos (show 0 < (n : ℝ) * Zn n by positivity), div_le_iff₀ (by positivity)]
  refine hsum2.trans ?_
  have hG0 : 0 ≤ nG n f := div_nonneg (intervalIntegral.integral_nonneg (by have : 0 < 1 / k := by { positivity }
                                                                            linarith) fun _ _ => norm_nonneg _) (by positivity)
  calc 2 * (k * (n * bb n * nG n f)) = 2 / c₀ * nG n f * (n * (c₀ * (k * bb n))) := by field_simp
    _ ≤ _ := by gcongr

end Fences.LS

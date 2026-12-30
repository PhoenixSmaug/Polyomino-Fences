import Fences.LsI2

/-! [Lemma 23.1], part (c), and the complete statement -/

namespace Fences.LS
open Filter Topology MeasureTheory Finset GS
open Complex (I)

theorem wn_sum : ∃ n₁ : ℕ, 3 ≤ n₁ ∧ ∀ n ≥ n₁, (∀ N, 0 ≤ wn n N) ∧ HasSum (wn n) 1 := by
  obtain ⟨C, n₁, h1, h⟩ := avg_a
  refine ⟨n₁, h1, fun n hn => ?_⟩
  have hZ := (h n hn).1
  refine ⟨fun N => div_nonneg (w0_nn n N) hZ.le, ?_⟩
  have := (w0_sum (n := n) (by omega)).hasSum.div_const (Zn n)
  rwa [show ∑' N, w0 n N = Zn n from rfl, div_self hZ.ne'] at this

set_option maxHeartbeats 4000000 in
/-- near sizes -/
theorem near_mean : ∀ δ > 0, ∃ n₂ : ℕ, 3 ≤ n₂ ∧ ∀ n ≥ n₂, ∀ N : ℕ, |(N : ℝ) - n| ≤ kn n * Real.log n ^ 5 → ∀ φ : Set Cell → ℝ, (∀ S, 0 ≤ φ S) → (∀ N, ∀ P ∈ Fixed N, φ (fil P) ≤ (N : ℝ) ^ 2) →
    |(N : ℝ) / n * Ex N (fun P => φ (fil P)) - Ex n (fun P => φ (fil P))| ≤ δ * Ex n (fun P => φ (fil P)) + δ := by
  intro δ hδ
  obtain ⟨C, hC, n₁, hn₁, hsh⟩ := shape_mean
  set δ' := min (δ / 16) (1 / 4) with hδ'
  have hd0 : 0 < δ' := by positivity
  have hd1 : δ' ≤ 1 / 4 := min_le_right _ _
  have hd2 : 16 * δ' ≤ δ := by have : δ' ≤ δ / 16 := min_le_left _ _
                               linarith
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have e1 : ∀ᶠ n : ℕ in atTop, max (max 9 (2 * C / δ')) (1 / δ') ≤ Real.log n := hlog.eventually_ge_atTop _
  have e2 : ∀ᶠ n : ℕ in atTop, 4 * (n : ℝ) ^ 2 * Real.exp (-(Real.log n - 1) ^ 2) ≤ δ' := by
    have h1 : Tendsto (fun n : ℕ => 4 * (1 / (n : ℝ))) atTop (𝓝 0) := by have := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ) |>.const_mul 4; rwa [mul_zero] at this
    filter_upwards [e1, h1.eventually_le_const hd0, eventually_ge_atTop 1] with n h2 h3 h4
    have hl : 9 ≤ Real.log n := (le_max_left _ _).trans ((le_max_left _ _).trans h2)
    have hn0 : (0 : ℝ) < n := by exact_mod_cast h4
    refine le_trans ?_ h3
    have h5 : (n : ℝ) = Real.exp (Real.log n) := (Real.exp_log hn0).symm
    have h6 : (n : ℝ) ^ 2 * Real.exp (-(Real.log n - 1) ^ 2) ≤ 1 / n := by
      conv_lhs => rw [h5]
      rw [Real.log_exp, one_div]
      conv_rhs => rw [h5, ← Real.exp_neg]
      rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]; push_cast; nlinarith
    linarith
  obtain ⟨n₂, hn₂⟩ := eventually_atTop.1 (e1.and (e2.and (eventually_ge_atTop (4 * n₁ + 4))))
  refine ⟨n₂ + 3, by omega, fun n hn N hN φ h0 h1 => ?_⟩
  obtain ⟨f1, f2, f3⟩ := hn₂ n (by omega)
  set l := Real.log n with hl
  have hl9 : 9 ≤ l := (le_max_left _ _).trans ((le_max_left _ _).trans f1)
  have hlC : 2 * C / δ' ≤ l := (le_max_right _ _).trans ((le_max_left _ _).trans f1)
  have hld : 1 / δ' ≤ l := (le_max_right _ _).trans f1
  rw [div_le_iff₀ hd0] at hlC hld
  have hn1 : 1 ≤ n := by omega
  have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  set q := Real.sqrt n with hq
  have hq1 : 1 ≤ q := Real.one_le_sqrt.2 hn0
  have hq2 : q ^ 2 = n := Real.sq_sqrt (by linarith)
  -- the window
  have hw : kn n * l ^ 5 = q / l ^ 2 := by unfold kn; rw [← hl, ← hq]; field_simp
  rw [hw] at hN
  have hwq : q / l ^ 2 ≤ q / 81 := by gcongr; nlinarith
  have hqn : q ≤ n := by nlinarith
  have hN' := abs_le.1 hN
  -- `l ≤ q`
  have hlq : l ≤ q := by
    have h2 := Real.add_one_le_exp (l / 2 - 1)
    have h3 : Real.exp (l / 2) = q := by
      rw [hq, ← Real.exp_log (show (0 : ℝ) < Real.sqrt n by positivity), Real.log_sqrt (by linarith)]
    have h4 : Real.exp (l / 2 - 1) = q * Real.exp (-1) := by rw [sub_eq_add_neg, Real.exp_add, h3]
    have h5 : Real.exp (-1) ≤ 1 / 2 := by rw [Real.exp_neg, ← one_div]; gcongr; have := Real.add_one_le_exp (1 : ℝ); linarith
    rw [h4] at h2; nlinarith
  have hratio : |(N : ℝ) / n - 1| ≤ δ' := by
    have e : (N : ℝ) / n - 1 = (N - n) / n := by field_simp
    rw [e, abs_div, abs_of_pos (show (0 : ℝ) < n by linarith), div_le_iff₀ (by linarith)]
    refine hN.trans ?_
    rw [div_le_iff₀ (by positivity)]
    calc q ≤ q * (δ' * l) := le_mul_of_one_le_right (by linarith) (by linarith)
      _ ≤ q * (δ' * l) * (q * l) := le_mul_of_one_le_right (by positivity) (by nlinarith)
      _ = δ' * n * l ^ 2 := by rw [← hq2]; ring
  set A := Ex N (fun P => φ (fil P)) with hA
  set A₀ := Ex n (fun P => φ (fil P)) with hA₀
  set σ := 4 * (n : ℝ) ^ 2 * Real.exp (-(l - 1) ^ 2)
  have hσ0 : 0 ≤ σ := by positivity
  have hexp : ∀ x, x ≤ 2 * C / l → Real.exp x ≤ 1 + 2 * δ' := fun x hx => by
    have h2 : 2 * C / l ≤ δ' := by rw [div_le_iff₀ (by linarith)]; linarith
    have h3 : Real.exp x ≤ Real.exp δ' := Real.exp_le_exp.2 (hx.trans h2)
    have h4 := Real.abs_exp_sub_one_le (x := δ') (by rw [abs_of_pos hd0]; linarith)
    rw [abs_of_pos hd0] at h4; have := (abs_le.1 h4).2; linarith
  have both : A ≤ (1 + 2 * δ') * A₀ + σ ∧ A₀ ≤ (1 + 2 * δ') * A + σ := by
    have nnA : ∀ m, 0 ≤ Ex m (fun P => φ (fil P)) := fun m => by rw [Ex_eq]; exact div_nonneg (sum_nonneg fun _ _ => h0 _) (Nat.cast_nonneg _)
    have hbd : ∀ m M : ℕ, m ≤ M → ∀ P ∈ FA m, 0 ≤ φ (fil P) ∧ φ (fil P) ≤ (M : ℝ) ^ 2 := fun m M hmM P hP => ⟨h0 _, (h1 m P (mem_FA.1 hP)).trans (by gcongr)⟩
    rcases le_total n N with hc | hc
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hc
      push_cast at hN'
      have hj : (j : ℝ) ≤ q / l ^ 2 := by linarith [hN'.2]
      have hjl : (j : ℝ) ≤ q / l := hj.trans (by gcongr; nlinarith)
      have hjn : (j : ℝ) ≤ n := by linarith
      obtain ⟨s1, s2⟩ := hsh n (by omega) j hjl φ ((n + j : ℕ) ^ 2) (by positivity) (hbd n _ (by omega)) (hbd _ _ le_rfl)
      have hη : C * j * l / q ≤ 2 * C / l := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        calc C * j * l * l ≤ C * (q / l ^ 2) * l * l := by gcongr
          _ = C * q := by field_simp
          _ ≤ _ := by nlinarith
      have hσ : (((n + j : ℕ) : ℝ)) ^ 2 * Real.exp (-l ^ 2) ≤ σ := by
        have h3 : (((n + j : ℕ) : ℝ)) ^ 2 ≤ 4 * (n : ℝ) ^ 2 := by push_cast; nlinarith
        have h4 : Real.exp (-l ^ 2) ≤ Real.exp (-(l - 1) ^ 2) := Real.exp_le_exp.2 (by nlinarith)
        exact mul_le_mul h3 h4 (Real.exp_pos _).le (by positivity)
      have a1 := mul_le_mul_of_nonneg_right (hexp _ hη) (nnA n); have a2 := mul_le_mul_of_nonneg_right (hexp _ hη) (nnA (n + j))
      constructor <;> linarith
    · obtain ⟨j, hj'⟩ := Nat.exists_eq_add_of_le hc
      have hnj : (n : ℝ) = N + j := by exact_mod_cast hj'
      have hj : (j : ℝ) ≤ q / l ^ 2 := by linarith [hN'.1]
      have hNn : (n : ℝ) / 2 ≤ N := by linarith
      have hN4 : n₁ ≤ N := by have : (n : ℝ) ≤ 2 * N := by { linarith }
                              have : n ≤ 2 * N := by { exact_mod_cast this }
                              omega
      have hNpos : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
      set lN := Real.log N with hlN
      have hlN1 : lN ≤ l := Real.log_le_log (by linarith) (by linarith)
      have hlN2 : l - 1 ≤ lN := by
        have h3 : Real.log (n / 2) ≤ lN := Real.log_le_log (by linarith) hNn
        rw [Real.log_div (by linarith) (by norm_num)] at h3
        have := Real.log_two_lt_d9; linarith
      have hqN : q / 2 ≤ Real.sqrt N := by
        refine Real.le_sqrt_of_sq_le ?_
        rw [div_pow, hq2]; linarith
      have hjl : (j : ℝ) ≤ Real.sqrt N / lN := by
        refine hj.trans ?_
        rw [div_le_div_iff₀ (by positivity) (by linarith)]
        calc q * lN ≤ q * l := by gcongr
          _ ≤ q / 2 * l ^ 2 := by nlinarith [mul_pos (show 0 < q by linarith) (show 0 < l by linarith)]
          _ ≤ _ := by gcongr
      obtain ⟨s1, s2⟩ := hsh N hN4 j hjl φ ((n : ℝ) ^ 2) (by positivity) (hbd N _ hc) (by rw [← hj']; exact hbd _ _ le_rfl)
      rw [← hj'] at s1 s2
      have hη : C * j * lN / Real.sqrt N ≤ 2 * C / l := by
        have : 0 < Real.sqrt N := by linarith
        rw [div_le_div_iff₀ this (by linarith)]
        calc C * j * lN * l ≤ C * (q / l ^ 2) * l * l := by gcongr
          _ = 2 * C * (q / 2) := by field_simp
          _ ≤ _ := by gcongr
      have hσ : (n : ℝ) ^ 2 * Real.exp (-lN ^ 2) ≤ σ := by
        have h3 : (n : ℝ) ^ 2 ≤ 4 * (n : ℝ) ^ 2 := by nlinarith
        have h4 : Real.exp (-lN ^ 2) ≤ Real.exp (-(l - 1) ^ 2) := Real.exp_le_exp.2 (by nlinarith)
        exact mul_le_mul h3 h4 (Real.exp_pos _).le (by positivity)
      have a1 := mul_le_mul_of_nonneg_right (hexp _ hη) (nnA n); have a2 := mul_le_mul_of_nonneg_right (hexp _ hη) (nnA N)
      constructor <;> linarith
  have nnA : 0 ≤ A := by rw [hA, Ex_eq]; exact div_nonneg (sum_nonneg fun _ _ => h0 _) (Nat.cast_nonneg _)
  have nnA₀ : 0 ≤ A₀ := by rw [hA₀, Ex_eq]; exact div_nonneg (sum_nonneg fun _ _ => h0 _) (Nat.cast_nonneg _)
  obtain ⟨b1, b2⟩ := both
  obtain ⟨r1, r2⟩ := abs_le.1 hratio
  set ρ := (N : ℝ) / n
  have hAb : A ≤ 2 * A₀ + δ' := by nlinarith
  have p1 := mul_nonneg hd0.le nnA; have p2 := mul_nonneg hd0.le nnA₀
  have p3 : δ' * A ≤ δ' * (2 * A₀ + δ') := by gcongr
  have p4 : δ' * δ' ≤ δ' * (1 / 4) := by gcongr
  have p5 : 16 * δ' * A₀ ≤ δ * A₀ := by gcongr
  have q1 : ρ * A ≤ A + δ' * A := by nlinarith
  have q2 : A - δ' * A ≤ ρ * A := by nlinarith
  rw [abs_le]; constructor <;> nlinarith

theorem avg_c : ∀ ε > 0, ∃ n₂ : ℕ, ∀ n ≥ n₂, ∀ φ : Set Cell → ℝ, (∀ S, 0 ≤ φ S) → (∀ N, ∀ P ∈ Fixed N, φ (fil P) ≤ (N : ℝ) ^ 2) →
    |∑' N, wn n N * Ex N (fun P => (∑ _o ∈ P, φ (fil P)) / n) - Ex n (fun P => φ (fil P))| ≤ ε * Ex n (fun P => φ (fil P)) + ε := by
  intro ε hε
  obtain ⟨n₁, hn₁, hw⟩ := wn_sum
  obtain ⟨n₂, hn₂, hnear⟩ := near_mean (ε / 2) (by positivity)
  obtain ⟨n₃, hfar⟩ := far_sum (ε / 2) (by positivity)
  refine ⟨max n₁ (max n₂ n₃), fun n hn φ h0 h1 => ?_⟩
  have g1 : n₁ ≤ n := (le_max_left _ _).trans hn
  have g2 : n₂ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have g3 : n₃ ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  obtain ⟨w1, w2⟩ := hw n g1
  obtain ⟨s1, s2⟩ := hfar n g3
  have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  set A₀ := Ex n (fun P => φ (fil P)) with hA₀
  have nnA : ∀ m, 0 ≤ Ex m (fun P => φ (fil P)) := fun m => by rw [Ex_eq]; exact div_nonneg (sum_nonneg fun _ _ => h0 _) (Nat.cast_nonneg _)
  have hterm : ∀ N, Ex N (fun P => (∑ _o ∈ P, φ (fil P)) / n) = N / n * Ex N (fun P => φ (fil P)) := fun N => by
    rw [Ex_eq, Ex_eq, mul_div_assoc', mul_sum]; congr 1
    refine sum_congr rfl fun P hP => ?_
    rw [sum_const, (mem_FA.1 hP).1.1, nsmul_eq_mul]; ring
  have hsize : ∀ N : ℕ, Ex N (fun P => φ (fil P)) ≤ (N : ℝ) ^ 2 := fun N => by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; rw [Ex_eq, a_zero]; simp
    · have ha : (0 : ℝ) < a N := by exact_mod_cast a_pos h
      rw [Ex_eq, div_le_iff₀ ha]
      have := sum_le_card_nsmul (FA N) (fun P => φ (fil P)) ((N : ℝ) ^ 2) fun P hP => h1 N P (mem_FA.1 hP)
      rw [FA_card, nsmul_eq_mul] at this; linarith
  simp only [hterm]
  set fr : ℕ → ℝ := fun N => if |(N : ℝ) - n| ≤ kn n * Real.log n ^ 5 then 0 else wn n N * (N : ℝ) ^ 3 with hfr
  have hfr0 : ∀ N, 0 ≤ fr N := fun N => by simp only [hfr]; split_ifs; exacts [le_rfl, mul_nonneg (w1 N) (by positivity)]
  have hfrs : Summable fr := Summable.of_nonneg_of_le hfr0 (fun N => by simp only [hfr]; split_ifs; exacts [mul_nonneg (w1 N) (by positivity), le_rfl]) s1
  have hb : ∀ N, |wn n N * (N / n * Ex N (fun P => φ (fil P))) - wn n N * A₀| ≤ wn n N * (ε / 2 * A₀ + ε / 2) + (1 + A₀) * fr N := fun N => by
    rw [← mul_sub, abs_mul, abs_of_nonneg (w1 N)]
    by_cases hN : |(N : ℝ) - n| ≤ kn n * Real.log n ^ 5
    · have h2 := hnear n g2 N hN φ h0 h1
      have h3 := mul_nonneg (add_nonneg zero_le_one (nnA n)) (hfr0 N)
      have h4 := mul_le_mul_of_nonneg_left h2 (w1 N)
      linarith
    · have e : fr N = wn n N * (N : ℝ) ^ 3 := by simp only [hfr, hN, ite_false]
      have h5 : 0 ≤ wn n N * (ε / 2 * A₀ + ε / 2) := mul_nonneg (w1 N) (by have := nnA n; positivity)
      have h6 : wn n N * |(N : ℝ) / n * Ex N (fun P => φ (fil P)) - A₀| ≤ (1 + A₀) * (wn n N * (N : ℝ) ^ 3) := by
        rcases Nat.eq_zero_or_pos N with h | h
        · subst h
          have : wn n 0 = 0 := by unfold wn w0; simp [bb, a_zero]
          rw [this]; simp
        · have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast h
          have h7 : (N : ℝ) / n * Ex N (fun P => φ (fil P)) ≤ (N : ℝ) ^ 3 := by
            calc _ ≤ (N : ℝ) / 1 * (N : ℝ) ^ 2 := mul_le_mul (div_le_div_of_nonneg_left (by positivity) one_pos hn0) (hsize N) (nnA N) (by positivity)
              _ = _ := by ring
          have h8 : 0 ≤ (N : ℝ) / n * Ex N (fun P => φ (fil P)) := mul_nonneg (by positivity) (nnA N)
          have h9 : A₀ ≤ A₀ * (N : ℝ) ^ 3 := le_mul_of_one_le_right (nnA n) (one_le_pow₀ hN1)
          have h10 : |(N : ℝ) / n * Ex N (fun P => φ (fil P)) - A₀| ≤ (1 + A₀) * (N : ℝ) ^ 3 := by
            have := nnA n
            rw [abs_le]; constructor <;> nlinarith [pow_pos (show (0 : ℝ) < N by linarith) 3]
          have := mul_le_mul_of_nonneg_left h10 (w1 N); linarith
      rw [e]; linarith
  have t1 : HasSum (fun N => wn n N * (ε / 2 * A₀ + ε / 2) + (1 + A₀) * fr N) (1 * (ε / 2 * A₀ + ε / 2) + (1 + A₀) * ∑' N, fr N) := (w2.mul_right _).add (hfrs.hasSum.mul_left _)
  have t2 : Summable fun N => |wn n N * (N / n * Ex N (fun P => φ (fil P))) - wn n N * A₀| := Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hb t1.summable
  have t3 : HasSum (fun N => wn n N * A₀) (1 * A₀) := w2.mul_right _
  have t4 : Summable fun N => wn n N * (N / n * Ex N (fun P => φ (fil P))) := by
    have := t2.of_abs.add t3.summable; simpa using this
  have t5 : ∑' N, wn n N * (N / n * Ex N (fun P => φ (fil P))) - A₀ = ∑' N, (wn n N * (N / n * Ex N (fun P => φ (fil P))) - wn n N * A₀) := by
    rw [t4.tsum_sub t3.summable, t3.tsum_eq, one_mul]
  rw [t5]
  have t6 : |∑' N, (wn n N * (N / n * Ex N (fun P => φ (fil P))) - wn n N * A₀)| ≤ ∑' N, |wn n N * (N / n * Ex N (fun P => φ (fil P))) - wn n N * A₀| := by
    have := norm_tsum_le_tsum_norm (f := fun N => wn n N * (N / n * Ex N (fun P => φ (fil P))) - wn n N * A₀) (by simpa only [Real.norm_eq_abs] using t2)
    simpa only [Real.norm_eq_abs] using this
  refine t6.trans ((t2.tsum_le_tsum hb t1.summable).trans ?_)
  rw [t1.tsum_eq]
  have := nnA n
  have : (1 + A₀) * ∑' N, fr N ≤ (1 + A₀) * (ε / 2) := by gcongr
  linarith

theorem avg_statement : AvgStatement := by
  obtain ⟨n₁, hn₁, hw⟩ := wn_sum
  obtain ⟨C, n₁', hn₁', ha⟩ := avg_a
  exact ⟨wn, C, max n₁ n₁', fun n hn => hw n ((le_max_left _ _).trans hn), fun n hn f hf => (ha n ((le_max_right _ _).trans hn)).2 f hf, fun ε hε => (avg_c ε hε).imp fun n₂ h n hn φ h0 h1 => h n hn φ h0 fun N P hP => by rw [← hP.1.1]; exact h1 P, far_sum⟩

end Fences.LS
#print axioms Fences.LS.avg_statement

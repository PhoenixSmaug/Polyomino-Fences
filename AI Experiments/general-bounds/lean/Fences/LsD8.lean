import Fences.LsD7

/-! [Proposition 21.8] -/

namespace Fences.LS
open Finset GS Filter Topology

/-- the fixed `n`-ominoes as a finite set -/
noncomputable def FA (n : ℕ) : Finset (Finset Cell) := (fixed_finite n).toFinset
theorem mem_FA {n : ℕ} {P : Finset Cell} : P ∈ FA n ↔ P ∈ Fixed n := by unfold FA; simp
theorem FA_card (n : ℕ) : (FA n).card = a n := by rw [a, Set.ncard_eq_toFinset_card _ (fixed_finite n)]; rfl
theorem Ex_eq (n : ℕ) (f : Finset Cell → ℝ) : Ex n f = (∑ P ∈ FA n, f P) / a n := by
  unfold Ex FA; rw [finsum_mem_eq_finite_toFinset_sum _ (fixed_finite n)]
theorem FV_univ (n : ℕ) : FV Set.univ n = FA n := by ext P; rw [mem_FV, mem_FA]; simp
theorem Pr_eq (n : ℕ) (𝒞 : Set (Set Cell)) : Pr n (fun P => fil P ∈ 𝒞) = (FV 𝒞 n).card / a n := by
  unfold Pr; rw [← Set.ncard_coe_finset]; congr 3; ext P; rw [mem_coe, mem_FV]; rfl

/-- `∑ φ` over the class, normalised -/
noncomputable def Phs (𝒞 : Set (Set Cell)) (n : ℕ) : ℝ := (∑ P ∈ FV 𝒞 n, phiH P) * zc ^ (n + 1)

theorem ExC_eq {n : ℕ} (hn : 1 ≤ n) (𝒞 : Set (Set Cell)) (h : 0 < Pr n (fun P => fil P ∈ 𝒞)) :
    ExC n (fun P => fil P ∈ 𝒞) phiH / Ex n phiH = (Phs 𝒞 n / Pr n (fun P => fil P ∈ 𝒞)) / Phs Set.univ n := by
  classical
  have ha : (0 : ℝ) < a n := by exact_mod_cast a_pos hn
  have hz := zc_pos
  unfold ExC Phs
  rw [Ex_eq, Ex_eq, FV_univ]
  have e : ∑ P ∈ FA n, (if fil P ∈ 𝒞 then phiH P else 0) = ∑ P ∈ FV 𝒞 n, phiH P := by
    rw [← sum_filter]; refine sum_congr ?_ fun _ _ => rfl
    ext P; rw [mem_filter, mem_FA, mem_FV]
  have e' : ∑ P ∈ FA n, (@ite ℝ (fil P ∈ 𝒞) (Classical.propDecidable _) (phiH P) 0) = ∑ P ∈ FV 𝒞 n, phiH P := by rw [← e]
  rw [e']
  have hz' : zc ^ (n + 1) ≠ 0 := by positivity
  by_cases h0 : ∑ P ∈ FA n, phiH P = 0
  · rw [h0]; simp
  · field_simp

theorem Phs_bound : ∃ (δ K : ℝ) (n₀ : ℕ), 0 < δ ∧ 0 ≤ K ∧ 1 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ 𝒞, Real.exp (-(δ * n)) ≤ pp 𝒞 (n + 1) → |Phs 𝒞 n - pp 𝒞 (n + 1)| ≤ K / n * pp 𝒞 (n + 1) := by
  classical
  obtain ⟨c, hc, hc1, δ, hδ, C, hC, h⟩ := pat
  have hz := zc_pos; have hz1 := zc_lt
  set D := 2 * C * (2 / (δ / 2) ^ 2) with hD
  have hD0 : 0 < D := by positivity
  refine ⟨δ / 2, D + 16 / c * (1 + D), ⌈16 / c + 1⌉₊ + 1, by positivity, by positivity, by omega, fun n hn 𝒞 hp => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hnc : 16 / c + 1 ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈16 / c + 1⌉₊ ≤ n))
  have hcn : 16 ≤ c * n := by
    have : 16 / c ≤ n := by linarith
    rwa [div_le_iff₀ hc, mul_comm] at this
  have hp0 := (Real.exp_pos _).trans_le hp
  have err : C * (n + 1) * Real.exp (-(δ * n)) ≤ D / n * pp 𝒞 (n + 1) := by
    have h1 := sq_exp (show 0 < δ / 2 by positivity) n
    have h2 : Real.exp (-(δ * n)) = Real.exp (-(δ / 2 * n)) * Real.exp (-(δ / 2 * n)) := by rw [← Real.exp_add]; congr 1; ring
    have hE := Real.exp_pos (-(δ / 2 * n))
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    calc C * (n + 1) * Real.exp (-(δ * n)) * n ≤ C * (2 * n) * Real.exp (-(δ * n)) * n := by gcongr; linarith
      _ = 2 * C * (n ^ 2 * Real.exp (-(δ / 2 * n))) * Real.exp (-(δ / 2 * n)) := by rw [h2]; ring
      _ ≤ 2 * C * (2 / (δ / 2) ^ 2) * pp 𝒞 (n + 1) := by gcongr
  set S := ∑ P ∈ Gd c 𝒞 n, phiH P with hS
  have h1 := phi_sum hc hc1 hC h hδ 𝒞 n
  have hSz : zc * S * zc ^ n = S * zc ^ (n + 1) := by rw [pow_succ]; ring
  rw [hSz] at h1
  have hGF : Gd c 𝒞 n ⊆ FV 𝒞 n := filter_subset _ _
  have hS0 : 0 ≤ S := sum_nonneg fun P hP => (phi_le (mem_FV.1 (hGF hP)).1).1
  have hSP : S * zc ^ (n + 1) ≤ Phs 𝒞 n := by
    unfold Phs; gcongr
    exact sum_le_sum_of_subset_of_nonneg hGF fun P hP _ => (phi_le (mem_FV.1 hP).1).1
  -- the other direction
  have h2 : Phs 𝒞 n ≤ S * zc ^ (n + 1) + C * (n + 1) * Real.exp (-(δ * n)) := by
    unfold Phs
    rw [show ∑ P ∈ FV 𝒞 n, phiH P = S + ∑ P ∈ (FV 𝒞 n).filter (fun P => ¬ (c * n ≤ HH P ∧ c * n ≤ FF P)), phiH P from (sum_filter_add_sum_filter_not _ _ _).symm, add_mul]
    set B := (FV 𝒞 n).filter (fun P => ¬ (c * n ≤ HH P ∧ c * n ≤ FF P)) with hB
    have h5 := h n B fun P hP => by
      rw [hB, mem_filter, mem_FV] at hP
      refine ⟨hP.1.1, ?_⟩
      have := hP.2; rw [not_and_or, not_le, not_le] at this; exact this
    have h6 : ∑ P ∈ B, phiH P ≤ B.card * n := by
      rw [← nsmul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun P hP => (phi_le (mem_FV.1 (mem_filter.1 hP).1).1).2
    refine add_le_add le_rfl ?_
    have hE := Real.exp_pos (-(δ * n))
    calc _ ≤ (B.card * n) * zc ^ (n + 1) := by gcongr
      _ = n * (B.card * zc ^ n) * zc := by rw [pow_succ]; ring
      _ ≤ n * (C * Real.exp (-(δ * n))) * 1 := by gcongr
      _ ≤ _ := by nlinarith [mul_pos (show 0 < C by linarith) hE]
  have h3 : S * zc ^ (n + 1) ≤ (1 + 16 / (c * n)) * pp 𝒞 (n + 1) := by
    have h4 : S ≤ (1 + 16 / (c * n)) * (FV 𝒞 (n + 1)).card := by
      have h5 := (swap_low 𝒞 n).trans (Nat.cast_le.2 (card_filter_le _ _))
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h5 (by positivity))
      rw [mul_sum]
      refine (sum_le_sum fun P hP => ?_).trans (sum_le_sum_of_subset_of_nonneg hGF fun P _ _ => by positivity)
      obtain ⟨-, -, g2⟩ := mem_filter.1 hP
      have hF : (0 : ℝ) < FF P := by linarith
      have : 8 / (FF P + 1) ≤ 16 / (c * n) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
      unfold phiH
      calc (HH P : ℝ) / (FF P + 1) = (1 + 8 / (FF P + 1)) * (HH P / (FF P + 9)) := by field_simp; ring
        _ ≤ _ := by gcongr
    unfold pp
    calc S * zc ^ (n + 1) ≤ ((1 + 16 / (c * n)) * (FV 𝒞 (n + 1)).card) * zc ^ (n + 1) := by gcongr
      _ = _ := by ring
  have e1 : (D + 16 / c * (1 + D)) / n = D / n + 16 / (c * n) + D * (16 / (c * n)) := by field_simp; ring
  have y0 : 0 ≤ 16 / (c * n) := by positivity
  have y1 : 0 ≤ D * (16 / (c * n)) * pp 𝒞 (n + 1) := by positivity
  rw [e1, abs_le]; constructor <;> nlinarith

theorem log_le_sqrt_ev (C : ℝ) : ∀ᶠ n : ℕ in atTop, C * (1 + Real.log n) ≤ Real.sqrt n := by
  filter_upwards [log_sq_small (C ^ 2) one_pos, eventually_ge_atTop 1] with n hn hn1
  refine Real.le_sqrt_of_sq_le ?_
  rw [mul_pow]; linarith

set_option maxHeartbeats 1000000 in
theorem phi_statement : PhiStatement := by
  obtain ⟨δ, K, n₀, hδ, hK, hn₀, hP⟩ := Phs_bound
  obtain ⟨C, n₁, hW⟩ := window_statement
  obtain ⟨C2, hC2⟩ := two_statement.2
  have hC2' : ∀ᶠ n : ℕ in atTop, Real.exp (-(δ * n)) * 2 ≤ Real.exp (-(Real.log n) ^ 2) * bb (n + 1) * 1 := by
    filter_upwards [log_sq_small (4 * |C2| + 2) hδ, eventually_ge_atTop 1] with n hn hn1
    have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hl := Real.log_nonneg hn0
    have h1 := hC2 (n + 1) (by omega)
    have h2 : Real.log ((n + 1 : ℕ) : ℝ) ≤ 1 + Real.log n := by
      have : Real.log ((n + 1 : ℕ) : ℝ) ≤ Real.log (2 * n) := Real.log_le_log (by positivity) (by push_cast; linarith)
      rw [Real.log_mul (by norm_num) (by linarith)] at this
      have := Real.log_two_lt_d9; linarith
    have h2' : 0 ≤ Real.log ((n + 1 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n + 1))
    have h3 : (1 + Real.log ((n + 1 : ℕ) : ℝ)) ^ 2 ≤ 4 * (1 + Real.log n) ^ 2 := by nlinarith
    have h4 : -(|C2| * (4 * (1 + Real.log n) ^ 2)) ≤ -C2 * (1 + Real.log ((n + 1 : ℕ) : ℝ)) ^ 2 := by
      have := neg_abs_le C2; have := le_abs_self C2
      nlinarith [mul_le_mul_of_nonneg_left h3 (abs_nonneg C2), sq_nonneg (1 + Real.log ((n + 1 : ℕ) : ℝ)), mul_le_mul_of_nonneg_right (le_abs_self C2) (sq_nonneg (1 + Real.log ((n + 1 : ℕ) : ℝ)))]
    have h5 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
    calc Real.exp (-(δ * n)) * 2 ≤ Real.exp (-(δ * n)) * Real.exp 1 := by gcongr
      _ = Real.exp (-(δ * n) + 1) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-(Real.log n) ^ 2 + -C2 * (1 + Real.log ((n + 1 : ℕ) : ℝ)) ^ 2) := Real.exp_le_exp.2 (by nlinarith)
      _ ≤ _ := by rw [Real.exp_add, mul_one]; gcongr
  have ev := (hC2'.and ((log_le_sqrt_ev (2 * |C| + 1)).and (eventually_ge_atTop (n₀ + n₁ + 3 + ⌈16 * K⌉₊))))
  obtain ⟨n₂, hn₂⟩ := eventually_atTop.1 ev
  refine ⟨8 * K + 4 * |C| + 16 * K, n₂, fun n hn 𝒞 hp => ?_⟩
  obtain ⟨f1, f2, f3⟩ := hn₂ n hn
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast (by omega : 3 ≤ n)
  have hnK : 16 * K ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈16 * K⌉₊ ≤ n))
  set l := Real.log n with hl
  have hl1 : 1 ≤ l := by
    rw [hl, Real.le_log_iff_exp_le (by linarith)]; have := Real.exp_one_lt_d9; linarith
  have hq0 : 1 ≤ Real.sqrt n := Real.one_le_sqrt.2 (by linarith)
  have hCabs := abs_nonneg C
  have hk : ((1 : ℕ) : ℝ) ≤ Real.sqrt n / l := by
    rw [le_div_iff₀ (by linarith)]; push_cast; nlinarith
  obtain ⟨w1, -⟩ := hW n (by omega) 1 le_rfl hk 𝒞
  obtain ⟨p1, p2, p3⟩ := w1 (Or.inl hp)
  set x := Pr n (fun P => fil P ∈ 𝒞) with hx
  set y := Pr (n + 1) (fun P => fil P ∈ 𝒞) with hy
  set t := |C| * l / Real.sqrt n with ht
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 / 2 := by
    rw [ht, div_le_iff₀ (by linarith)]; nlinarith
  have p3' : |Real.log (y / x)| ≤ t := by
    refine p3.trans ?_
    rw [ht]; push_cast; gcongr; rw [mul_one]; exact le_abs_self C
  have hyx : 0 < y / x := by positivity
  have r1 : |y / x - 1| ≤ 2 * t := by
    have h1 : y / x = Real.exp (Real.log (y / x)) := (Real.exp_log hyx).symm
    rw [h1]
    refine (Real.abs_exp_sub_one_le (p3'.trans (by linarith))).trans (by linarith)
  have hy1 : Real.exp (-l ^ 2) / 2 ≤ y := by
    have h1 := (abs_le.1 r1).1
    have h2 : 0 ≤ y / x := hyx.le
    have h3 := (abs_le.1 p3').1
    have h4 : Real.exp (-t) ≤ y / x := by rwa [← Real.le_log_iff_exp_le hyx]
    have h5 : 1 / 2 ≤ Real.exp (-t) := by have := Real.add_one_le_exp (-t); linarith
    have h6 := h5.trans h4
    rw [le_div_iff₀ p1] at h6; linarith
  have hbb1 := bb_pos (n := n + 1) (by omega)
  have a1 : Real.exp (-(δ * n)) ≤ pp 𝒞 (n + 1) := by rw [pp_eq]; nlinarith
  have a2 : Real.exp (-(δ * n)) ≤ pp Set.univ (n + 1) := by
    rw [fil_univ]
    have : Real.exp (-l ^ 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    nlinarith [Real.exp_pos (-(δ * n))]
  have b1 := hP n (by omega) 𝒞 a1
  have b2 := hP n (by omega) Set.univ a2
  rw [fil_univ] at b2
  have q1 : 0 < pp 𝒞 (n + 1) := (Real.exp_pos _).trans_le a1
  set κ := K / n with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hκ1 : κ ≤ 1 / 16 := by rw [hκ, div_le_iff₀ (by linarith)]; linarith
  set u := Phs 𝒞 n with hu
  set v := Phs Set.univ n with hv
  have hu0 : 0 < u := by have := (abs_le.1 b1).1; nlinarith
  have hv0 : 0 < v := by have := (abs_le.1 b2).1; nlinarith
  rw [ExC_eq (by omega) 𝒞 p1]
  have hpy : pp 𝒞 (n + 1) = bb (n + 1) * y := pp_eq _ _
  rw [hpy] at b1 q1
  set w := y / x / ((u / x) / v) with hw
  have hw' : w = y * v / u := by rw [hw]; field_simp
  have w0 : |w - 1| ≤ 4 * κ := by
    have e : w - 1 = (y * v - u) / u := by rw [hw']; field_simp
    rw [e, abs_div, abs_of_pos hu0, div_le_iff₀ hu0]
    have c1 : y * v - u = y * (v - bb (n + 1)) - (u - bb (n + 1) * y) := by ring
    have c2 : |y * v - u| ≤ 2 * κ * (bb (n + 1) * y) := by
      rw [c1]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_pos p2]
      have b3 := mul_le_mul_of_nonneg_left b2 p2.le
      have : y * (κ * bb (n + 1)) = κ * (bb (n + 1) * y) := by ring
      linarith
    have c3 : bb (n + 1) * y ≤ 2 * u := by have := (abs_le.1 b1).1; nlinarith
    nlinarith
  have hsn : Real.sqrt n ≤ n := by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ n by linarith)]
  have g1 : κ ≤ K * (l / Real.sqrt n) := by
    rw [hκ, ← mul_div_assoc]
    calc K / n ≤ K / Real.sqrt n := by gcongr
      _ ≤ _ := by gcongr; nlinarith
  constructor
  · refine w0.trans ?_
    rw [hκ, ← mul_div_assoc]; gcongr; linarith
  · have hE : (u / x) / v = (y / x) / w := by rw [hw]; field_simp
    have hwpos : 1 / 2 ≤ w := by have := (abs_le.1 w0).1; linarith
    have hE2 : (u / x) / v - 1 = (y / x - 1 - (w - 1)) / w := by rw [hE]; field_simp; ring
    rw [hE2, abs_div, abs_of_pos (by linarith : 0 < w), div_le_iff₀ (by linarith)]
    have h1 := abs_sub (y / x - 1) (w - 1)
    have h2 : (8 * K + 4 * |C| + 16 * K) * l / Real.sqrt n = 4 * t + 24 * (K * (l / Real.sqrt n)) := by rw [ht]; ring
    rw [h2]
    have h3 : 0 ≤ K * (l / Real.sqrt n) := by positivity
    nlinarith

end Fences.LS
#print axioms Fences.LS.phi_statement

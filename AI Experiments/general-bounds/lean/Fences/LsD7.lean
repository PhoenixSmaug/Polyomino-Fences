import Fences.LsD5
import Fences.LsD6

/-! [Lemma 21.4], [Theorem 21.1] -/

namespace Fences.LS
open Finset GS

/-- `p n = a_n(𝒞) z_c^n` -/
noncomputable def pp (𝒞 : Set (Set Cell)) (n : ℕ) : ℝ := (FV 𝒞 n).card * zc ^ n

theorem pp_eq (𝒞 : Set (Set Cell)) (n : ℕ) : pp 𝒞 n = bb n * Pr n (fun P => fil P ∈ 𝒞) := by
  rw [bb_Pr, pp, ← Set.ncard_coe_finset]; congr 3; ext P; rw [mem_coe, mem_FV]; rfl
theorem pp_nn (𝒞 : Set (Set Cell)) (n : ℕ) : 0 ≤ pp 𝒞 n := by have := zc_pos; unfold pp; positivity
theorem pp_le (𝒞 : Set (Set Cell)) (n : ℕ) : pp 𝒞 n ≤ 1 := by
  rw [pp_eq]; exact mul_le_one₀ (bb_le n) (Pr_nonneg _ _) (Pr_le_one _ _)

/-- the constants of the pattern lemma -/
theorem pat : ∃ c, 0 < c ∧ c ≤ 1 ∧ ∃ δ, 0 < δ ∧ ∃ C, 1 ≤ C ∧ ∀ (n : ℕ) (B : Finset (Finset Cell)), (∀ P ∈ B, P ∈ Fixed n ∧ ((HH P : ℝ) < c * n ∨ (FF P : ℝ) < c * n)) → (B.card : ℝ) * zc ^ n ≤ C * Real.exp (-(δ * n)) := by
  obtain ⟨c, hc, δ, hδ, C, h⟩ := pattern_statement
  refine ⟨min c 1, by positivity, min_le_right _ _, δ, hδ, max C 1, le_max_right _ _, fun n B hB => ?_⟩
  have h1 := h n
  rw [bb_Pr] at h1
  have hz := zc_pos
  have h2 : B.card ≤ {P ∈ Fixed n | (HH P : ℝ) < c * n ∨ (FF P : ℝ) < c * n}.ncard := by
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard (fun P hP => ?_) ((fixed_finite n).subset (Set.sep_subset _ _))
    have h3 := hB P hP
    have h4 : min c 1 * (n : ℝ) ≤ c * n := by gcongr; exact min_le_left _ _
    exact ⟨h3.1, h3.2.imp (fun h => h.trans_le h4) fun h => h.trans_le h4⟩
  calc (B.card : ℝ) * zc ^ n ≤ _ * zc ^ n := by gcongr
    _ ≤ C * Real.exp (-δ * n) := h1
    _ ≤ _ := by rw [neg_mul]; gcongr; exact le_max_left _ _

theorem phi_le {n : ℕ} {P : Finset Cell} (hP : P ∈ Fixed n) : 0 ≤ phiH P ∧ phiH P ≤ n := by
  unfold phiH
  refine ⟨by positivity, ?_⟩
  have h1 : (HH P : ℝ) ≤ n := by have := HH_le P; rw [hP.1.1] at this; exact_mod_cast this
  exact (div_le_self (Nat.cast_nonneg _) (by linarith [show (0 : ℝ) ≤ FF P from Nat.cast_nonneg _])).trans h1

/-- the typical members of the class -/
noncomputable def Gd (c : ℝ) (𝒞 : Set (Set Cell)) (n : ℕ) : Finset (Finset Cell) := (FV 𝒞 n).filter fun P => c * n ≤ HH P ∧ c * n ≤ FF P

theorem two_ratio {c n H F : ℝ} (hc : 0 < c) (hcn : 0 < c * n) (h1 : c * n ≤ H) (h2 : c * n ≤ F) (_h : 1 ≤ H) :
    (1 - 30 / (c * n)) * (H / (F + 1)) ^ 2 ≤ H * (H - 1) / ((F + 9) * (F + 18)) := by
  have hF : 0 < F := hcn.trans_le h2
  have hH : 0 < H := hcn.trans_le h1
  have hq1 : 30 / F ≤ 30 / (c * n) := by gcongr
  have a1 : 1 - 1 / (c * n) ≤ (H - 1) / H := by
    rw [sub_div, div_self hH.ne']; have : 1 / H ≤ 1 / (c * n) := by gcongr
    linarith
  have a2 : 1 - 26 / (c * n) ≤ (F + 1) ^ 2 / ((F + 9) * (F + 18)) := by
    have : 26 / F ≤ 26 / (c * n) := by gcongr
    refine le_trans (show _ ≤ 1 - 26 / F by linarith) ?_
    rw [le_div_iff₀ (by positivity), one_sub_div hF.ne', div_mul_eq_mul_div, div_le_iff₀ hF]
    nlinarith [mul_pos hF hF]
  have e : H * (H - 1) / ((F + 9) * (F + 18)) = ((H - 1) / H * ((F + 1) ^ 2 / ((F + 9) * (F + 18)))) * (H / (F + 1)) ^ 2 := by field_simp
  rw [e]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have b0 : 0 ≤ (H - 1) / H := div_nonneg (by linarith) hH.le
  have b2 : 0 ≤ (F + 1) ^ 2 / ((F + 9) * (F + 18)) := by positivity
  have x0 : 0 < 1 / (c * n) := by positivity
  have e1 : 30 / (c * n) = 30 * (1 / (c * n)) := by ring
  have e2 : 26 / (c * n) = 26 * (1 / (c * n)) := by ring
  rw [e1]; rw [e2] at a2
  set x := 1 / (c * n)
  set u := (H - 1) / H
  set v := (F + 1) ^ 2 / ((F + 9) * (F + 18))
  have hu1 : u ≤ 1 := by simp only [u]; rw [div_le_one hH]; linarith
  have hv1 : v ≤ 1 := by simp only [v]; rw [div_le_one (by positivity)]; nlinarith
  nlinarith [mul_nonneg (sub_nonneg.2 hu1) (sub_nonneg.2 hv1)]

/-- the lower bound for `∑ φ` over the typical members -/
theorem phi_sum {c δ C : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hC : 1 ≤ C)
    (h : ∀ (n : ℕ) (B : Finset (Finset Cell)), (∀ P ∈ B, P ∈ Fixed n ∧ ((HH P : ℝ) < c * n ∨ (FF P : ℝ) < c * n)) → (B.card : ℝ) * zc ^ n ≤ C * Real.exp (-(δ * n))) (hδ : 0 < δ)
    (𝒞 : Set (Set Cell)) (n : ℕ) : pp 𝒞 (n + 1) - C * (n + 1) * Real.exp (-(δ * n)) ≤ zc * (∑ P ∈ Gd c 𝒞 n, phiH P) * zc ^ n := by
  classical
  have hz := zc_pos; have hz1 := zc_lt
  have h1 := swap_up 𝒞 n
  have h2 : ((FV 𝒞 (n + 1)).card : ℝ) = ((FV 𝒞 (n + 1)).filter fun P => FF P ≠ 0).card + ((FV 𝒞 (n + 1)).filter fun P => ¬ FF P ≠ 0).card := by
    exact_mod_cast (card_filter_add_card_filter_not (s := FV 𝒞 (n + 1)) fun P => FF P ≠ 0).symm
  have h3 := h (n + 1) ((FV 𝒞 (n + 1)).filter fun P => ¬ FF P ≠ 0) fun P hP => by
    rw [mem_filter, mem_FV] at hP
    refine ⟨hP.1.1, Or.inr ?_⟩
    have : FF P = 0 := by have := hP.2; push Not at this; exact this
    rw [this]; push_cast; positivity
  have h4 : ∑ P ∈ FV 𝒞 n, phiH P = ∑ P ∈ Gd c 𝒞 n, phiH P + ∑ P ∈ (FV 𝒞 n).filter (fun P => ¬ (c * n ≤ HH P ∧ c * n ≤ FF P)), phiH P := (sum_filter_add_sum_filter_not _ _ _).symm
  set B := (FV 𝒞 n).filter (fun P => ¬ (c * n ≤ HH P ∧ c * n ≤ FF P)) with hB
  have h5 := h n B fun P hP => by
    rw [hB, mem_filter, mem_FV] at hP
    refine ⟨hP.1.1, ?_⟩
    have := hP.2; rw [not_and_or, not_le, not_le] at this; exact this
  have h6 : ∑ P ∈ B, phiH P ≤ B.card * n := by
    rw [← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun P hP => (phi_le (mem_FV.1 (mem_filter.1 hP).1).1).2
  have h7 : C * Real.exp (-(δ * (n + 1 : ℕ))) ≤ C * Real.exp (-(δ * n)) := by
    gcongr; push_cast; linarith
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hE := Real.exp_pos (-(δ * n))
  have h8 : pp 𝒞 (n + 1) ≤ (∑ P ∈ FV 𝒞 n, phiH P) * zc ^ (n + 1) + C * Real.exp (-(δ * n)) := by
    unfold pp; rw [h2, add_mul]
    exact add_le_add (by gcongr) (h3.trans h7)
  have h9 : (∑ P ∈ B, phiH P) * zc ^ (n + 1) ≤ n * (C * Real.exp (-(δ * n))) := by
    calc _ ≤ (B.card * n) * zc ^ (n + 1) := by gcongr
      _ = n * (B.card * zc ^ n) * zc := by rw [pow_succ]; ring
      _ ≤ n * (C * Real.exp (-(δ * n))) * 1 := by gcongr
      _ = _ := mul_one _
  rw [h4, add_mul] at h8
  have e : zc * (∑ P ∈ Gd c 𝒞 n, phiH P) * zc ^ n = (∑ P ∈ Gd c 𝒞 n, phiH P) * zc ^ (n + 1) := by rw [pow_succ]; ring
  rw [e]; nlinarith

/-- `n^2 e^{-εn}` is bounded -/
theorem sq_exp {ε : ℝ} (hε : 0 < ε) (n : ℕ) : (n : ℝ) ^ 2 * Real.exp (-(ε * n)) ≤ 2 / ε ^ 2 := by
  have h := Real.pow_div_factorial_le_exp (ε * n) (by positivity) 2
  norm_num [Nat.factorial] at h
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  nlinarith

/-- [Lemma 21.4] and the facts on positivity: the classes are regular with the same constants -/
theorem reg : ∃ (n₀ : ℕ) (δ K : ℝ), 0 < δ ∧ 0 ≤ K ∧ ∀ 𝒞, Reg n₀ δ K (pp 𝒞) := by
  obtain ⟨c, hc, hc1, δ, hδ, C, hC, h⟩ := pat
  have hz := zc_pos; have hz1 := zc_lt
  set D := 2 * C * (2 / (δ / 2) ^ 2) with hD
  have hD0 : 0 < D := by positivity
  -- the error is small compared with `p`
  have err : ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, Real.exp (-(δ / 2 * n)) ≤ x → C * (n + 1) * Real.exp (-(δ * n)) ≤ D / n * x := by
    intro n hn x hx
    have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h1 := sq_exp (show 0 < δ / 2 by positivity) n
    have h2 : Real.exp (-(δ * n)) = Real.exp (-(δ / 2 * n)) * Real.exp (-(δ / 2 * n)) := by rw [← Real.exp_add]; congr 1; ring
    have hE := Real.exp_pos (-(δ / 2 * n))
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    calc C * (n + 1) * Real.exp (-(δ * n)) * n ≤ C * (2 * n) * Real.exp (-(δ * n)) * n := by gcongr; linarith
      _ = 2 * C * (n ^ 2 * Real.exp (-(δ / 2 * n))) * Real.exp (-(δ / 2 * n)) := by rw [h2]; ring
      _ ≤ 2 * C * (2 / (δ / 2) ^ 2) * x := by gcongr
  refine ⟨⌈2 * D + 30 / c + 1⌉₊ + 1, δ / 2, 2 * D + 30 / c, by positivity, by positivity, fun 𝒞 => ⟨pp_nn 𝒞, pp_le 𝒞, fun n hn hp => ?_, fun n hn hp => ?_⟩⟩
  · have hn1 : 1 ≤ n := by omega
    have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hnD : 2 * D + 30 / c + 1 ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈2 * D + 30 / c + 1⌉₊ ≤ n))
    have hc3 : 0 < 30 / c := by positivity
    have hcn : 30 ≤ c * n := by
      have : 30 / c ≤ n := by linarith
      rwa [div_le_iff₀ hc, mul_comm] at this
    set S := ∑ P ∈ Gd c 𝒞 n, phiH P with hS
    have h1 := phi_sum hc hc1 hC h hδ 𝒞 n
    have h2 := err n hn1 _ hp
    have h3 : (1 - D / n) * pp 𝒞 (n + 1) ≤ zc * S * zc ^ n := by linarith
    have hp0 := (Real.exp_pos _).trans_le hp
    have hDn : D / n < 1 := by rw [div_lt_one (by linarith)]; linarith
    have hSpos : 0 < zc * S * zc ^ n := (mul_pos (by linarith) hp0).trans_le h3
    have hGF : Gd c 𝒞 n ⊆ FV 𝒞 n := filter_subset _ _
    have hcard : 0 < (FV 𝒞 n).card := by
      rw [card_pos]
      by_contra hne
      rw [not_nonempty_iff_eq_empty] at hne
      have : S = 0 := by rw [hS, subset_empty.1 (hGF.trans hne.subset)]; simp
      rw [this] at hSpos; simp at hSpos
    have hpn : 0 < pp 𝒞 n := by unfold pp; positivity
    refine ⟨hpn, ?_⟩
    -- Cauchy–Schwarz
    have h4 : S ^ 2 ≤ (FV 𝒞 n).card * ∑ P ∈ Gd c 𝒞 n, phiH P ^ 2 := by
      refine sq_sum_le_card_mul_sum_sq.trans ?_
      gcongr
    have h5 : (1 - 30 / (c * n)) * ∑ P ∈ Gd c 𝒞 n, phiH P ^ 2 ≤ (FV 𝒞 (n + 2)).card := by
      refine le_trans ?_ (swap_two 𝒞 n)
      rw [mul_sum]
      refine (sum_le_sum fun P hP => ?_).trans (sum_le_sum_of_subset_of_nonneg hGF fun P _ _ => ?_)
      · obtain ⟨-, g1, g2⟩ := mem_filter.1 hP
        exact two_ratio hc (by linarith) g1 g2 (by linarith)
      · rcases Nat.eq_zero_or_pos (HH P) with h0 | h0
        · rw [h0]; simp
        · have : (1 : ℝ) ≤ HH P := by exact_mod_cast h0
          exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
    have h6 : 0 ≤ 1 - 30 / (c * n) := by rw [sub_nonneg, div_le_one (by linarith)]; exact hcn
    have h7 : (1 - 30 / (c * n)) * S ^ 2 ≤ (FV 𝒞 n).card * (FV 𝒞 (n + 2)).card := by
      calc _ ≤ (1 - 30 / (c * n)) * ((FV 𝒞 n).card * ∑ P ∈ Gd c 𝒞 n, phiH P ^ 2) := by gcongr
        _ = (FV 𝒞 n).card * ((1 - 30 / (c * n)) * ∑ P ∈ Gd c 𝒞 n, phiH P ^ 2) := by ring
        _ ≤ _ := by gcongr
    have h8 : (1 - 30 / (c * n)) * (zc * S * zc ^ n) ^ 2 ≤ pp 𝒞 n * pp 𝒞 (n + 2) := by
      calc _ = (1 - 30 / (c * n)) * S ^ 2 * (zc ^ n * zc ^ (n + 2)) := by ring
        _ ≤ ((FV 𝒞 n).card * (FV 𝒞 (n + 2)).card) * (zc ^ n * zc ^ (n + 2)) := by gcongr
        _ = _ := by unfold pp; ring
    refine le_trans ?_ h8
    have h9 : ((1 - D / n) * pp 𝒞 (n + 1)) ^ 2 ≤ (zc * S * zc ^ n) ^ 2 := pow_le_pow_left₀ (mul_nonneg (by linarith) hp0.le) h3 2
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h9 h6)
    rw [mul_pow, ← mul_assoc (1 - 30 / (c * n) : ℝ)]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have e1 : (2 * D + 30 / c) / n = 2 * (D / n) + 30 / (c * n) := by field_simp
    rw [e1]
    have x0 : 0 ≤ D / n := by positivity
    have y0 : 0 ≤ 30 / (c * n) := by positivity
    set x := D / n
    set y := 30 / (c * n)
    have : 0 ≤ 1 - y := h6
    nlinarith [mul_nonneg x0 y0, mul_nonneg this (sq_nonneg x)]
  · have hn1 : 1 ≤ n := by omega
    have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hnD : 2 * D + 30 / c + 1 ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈2 * D + 30 / c + 1⌉₊ ≤ n))
    have hc3 : 0 < 30 / c := by positivity
    have hp0 := (Real.exp_pos _).trans_le hp
    have hcn : 0 < c * n := by positivity
    -- a typical member exists
    have : ∃ P ∈ FV 𝒞 n, 0 < HH P := by
      by_contra hcon
      push Not at hcon
      have h1 := h n (FV 𝒞 n) fun P hP => ⟨(mem_FV.1 hP).1, Or.inl (by have := hcon P hP; rw [Nat.le_zero.1 this]; simpa using hcn)⟩
      have h2 := err n hn1 _ hp
      have h3 : C * Real.exp (-(δ * n)) ≤ C * (n + 1) * Real.exp (-(δ * n)) := by gcongr; nlinarith
      have h4 : D / n * pp 𝒞 n < pp 𝒞 n := mul_lt_of_lt_one_left hp0 (by rw [div_lt_one (by linarith)]; linarith)
      have h5 : pp 𝒞 n = (FV 𝒞 n).card * zc ^ n := rfl
      linarith
    obtain ⟨P, hP, hH⟩ := this
    have h1 : 0 < ∑ P ∈ FV 𝒞 n, (HH P : ℝ) / (FF P + 9) := sum_pos' (fun P _ => by positivity) ⟨P, hP, by have : (0 : ℝ) < HH P := by { exact_mod_cast hH }; positivity⟩
    have h2 := h1.trans_le ((swap_low 𝒞 n).trans (Nat.cast_le.2 (card_filter_le _ _)))
    unfold pp; positivity

theorem fil_univ (n : ℕ) : pp Set.univ n = bb n := by
  unfold pp bb; congr 2
  rw [a, Set.ncard_eq_toFinset_card _ (fixed_finite n)]; congr 1; ext P; rw [mem_FV]; simp

theorem abs_sub_le_of_log {x y t : ℝ} (hx : 0 < x) (hy : 0 < y) (hx1 : x ≤ 1) (hy1 : y ≤ 1) (h : |Real.log (x / y)| ≤ t) : |x - y| ≤ t := by
  rw [Real.log_div hx.ne' hy.ne', abs_le] at h
  have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hx hy)
  have h2 := Real.one_sub_inv_le_log_of_pos (div_pos hy hx)
  rw [Real.log_div hx.ne' hy.ne', inv_div] at h1
  rw [Real.log_div hy.ne' hx.ne', inv_div] at h2
  have e1 : (x - y) = x * (1 - y / x) := by field_simp
  have e2 : (y - x) = y * (1 - x / y) := by field_simp
  have ht : 0 ≤ t := by linarith
  rw [abs_le]; constructor
  · nlinarith
  · nlinarith

theorem window_statement : WindowStatement := by
  obtain ⟨n₀, δ, K, hδ, hK, hreg⟩ := reg
  obtain ⟨C2, hC2⟩ := two_statement.2
  set B := max C2 0 with hB
  set A := 4 * B + 1 with hA
  have hB0 : 0 ≤ B := le_max_right _ _
  have hbb : ∀ n : ℕ, 1 ≤ n → -(B * (1 + Real.log n) ^ 2) ≤ Real.log (bb n) := fun n hn => by
    rw [Real.le_log_iff_exp_le (bb_pos hn)]
    refine le_trans (Real.exp_le_exp.2 ?_) (hC2 n hn)
    have : C2 * (1 + Real.log n) ^ 2 ≤ B * (1 + Real.log n) ^ 2 := by gcongr; exact le_max_left _ _
    linarith
  obtain ⟨C, hC, n₁, h⟩ := win_abs n₀ hδ hK (show 0 < A by positivity)
  refine ⟨2 * C + 1, max n₁ 3, fun n hn k hk1 hk 𝒞 => ?_⟩
  have hn1 : n₁ ≤ n := (le_max_left _ _).trans hn
  have hn3 : 3 ≤ n := (le_max_right _ _).trans hn
  have hn0 : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  set l := Real.log n with hl
  have hl1 : 1 ≤ l := by
    rw [hl, Real.le_log_iff_exp_le (by linarith)]; have := Real.exp_one_lt_d9; linarith
  have hq0 : 1 ≤ Real.sqrt n := Real.one_le_sqrt.2 (by linarith)
  have hkn : (k : ℝ) ≤ n := by
    refine hk.trans ((div_le_self (by linarith) hl1).trans ?_)
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ n by linarith)]
  have hlk : Real.log ((n + k : ℕ) : ℝ) ≤ l + 1 := by
    have : Real.log ((n + k : ℕ) : ℝ) ≤ Real.log (2 * n) := Real.log_le_log (by push_cast; linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg _]) (by push_cast; linarith)
    rw [Real.log_mul (by norm_num) (by linarith)] at this
    have := Real.log_two_lt_d9; linarith
  have hlk0 : 0 ≤ Real.log ((n + k : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n + k))
  -- the ratio for a class
  have ratio : ∀ 𝒞 : Set (Set Cell), (Real.exp (-l ^ 2) ≤ Pr n (fun P => fil P ∈ 𝒞) ∨ Real.exp (-l ^ 2) ≤ Pr (n + k) (fun P => fil P ∈ 𝒞)) →
      0 < pp 𝒞 n ∧ 0 < pp 𝒞 (n + k) ∧ |Real.log (pp 𝒞 (n + k)) - Real.log (pp 𝒞 n)| ≤ C * k * l / Real.sqrt n := by
    intro 𝒞 hp
    refine h _ (hreg 𝒞) n hn1 k hk ?_
    have low : ∀ m : ℕ, 1 ≤ m → 0 ≤ Real.log m → Real.log m ≤ l + 1 → Real.exp (-l ^ 2) ≤ Pr m (fun P => fil P ∈ 𝒞) → Real.exp (-(A * (1 + l) ^ 2)) ≤ pp 𝒞 m := by
      intro m hm hm0 hml hm2
      have h1 := hbb m hm
      have h2 : Real.exp (-(B * (1 + Real.log m) ^ 2)) ≤ bb m := by rwa [Real.le_log_iff_exp_le (bb_pos hm)] at h1
      rw [pp_eq]
      refine le_trans ?_ (mul_le_mul h2 hm2 (Real.exp_pos _).le (bb_nonneg m))
      rw [← Real.exp_add, Real.exp_le_exp]
      have h3 : (1 + Real.log m) ^ 2 ≤ (2 * (1 + l)) ^ 2 := by gcongr; linarith
      nlinarith [mul_le_mul_of_nonneg_left h3 hB0]
    exact hp.imp (low n (by omega) (by linarith) (by linarith)) (low (n + k) (by omega) hlk0 hlk)
  have hunk : ∀ m : ℕ, 1 ≤ m → Pr m (fun P => fil P ∈ (Set.univ : Set (Set Cell))) = 1 := fun m hm => by
    have h1 := pp_eq Set.univ m
    rw [fil_univ] at h1
    have := bb_pos hm
    field_simp at h1; linarith
  have r0 := (ratio Set.univ (Or.inl (by rw [hunk n (by omega), Real.exp_le_one_iff]; nlinarith))).2.2
  rw [fil_univ, fil_univ] at r0
  have hbn := bb_pos (n := n) (by omega); have hbk := bb_pos (n := n + k) (by omega)
  have first : (Real.exp (-l ^ 2) ≤ Pr n (fun P => fil P ∈ 𝒞) ∨ Real.exp (-l ^ 2) ≤ Pr (n + k) (fun P => fil P ∈ 𝒞)) →
      0 < Pr n (fun P => fil P ∈ 𝒞) ∧ 0 < Pr (n + k) (fun P => fil P ∈ 𝒞) ∧ |Real.log (Pr (n + k) (fun P => fil P ∈ 𝒞) / Pr n (fun P => fil P ∈ 𝒞))| ≤ 2 * C * k * l / Real.sqrt n := by
    intro hp
    obtain ⟨h1, h2, h3⟩ := ratio 𝒞 hp
    rw [pp_eq] at h1 h2
    have g1 := pos_of_mul_pos_right h1 hbn.le
    have g2 := pos_of_mul_pos_right h2 hbk.le
    refine ⟨g1, g2, ?_⟩
    rw [pp_eq, pp_eq, Real.log_mul hbk.ne' g2.ne', Real.log_mul hbn.ne' g1.ne'] at h3
    rw [Real.log_div g2.ne' g1.ne']
    have e : 2 * C * k * l / Real.sqrt n = C * k * l / Real.sqrt n + C * k * l / Real.sqrt n := by ring
    rw [e]; rw [abs_le] at *
    constructor <;> linarith [h3.1, h3.2, r0.1, r0.2]
  have hle : 2 * C * k * l / Real.sqrt n ≤ (2 * C + 1) * k * l / Real.sqrt n := by gcongr; linarith
  refine ⟨fun hp => ?_, ?_⟩
  · obtain ⟨g1, g2, g3⟩ := first hp
    exact ⟨g1, g2, g3.trans hle⟩
  · have hpos : 0 ≤ (2 * C + 1) * k * l / Real.sqrt n := by positivity
    have hpos2 : 1 / (n : ℝ) ≤ (2 * C + 1) / n := by gcongr; linarith
    have hpos3 : 0 < 1 / (n : ℝ) := by positivity
    have hexp : Real.exp (-l ^ 2) ≤ 1 / n := by
      have : (1 : ℝ) / n = Real.exp (-l) := by rw [Real.exp_neg, hl, Real.exp_log (by linarith), one_div]
      rw [this, Real.exp_le_exp]; nlinarith
    by_cases hp : 1 / (n : ℝ) ≤ Pr n (fun P => fil P ∈ 𝒞) ∨ 1 / (n : ℝ) ≤ Pr (n + k) (fun P => fil P ∈ 𝒞)
    · obtain ⟨g1, g2, g3⟩ := first (hp.imp hexp.trans hexp.trans)
      have := abs_sub_le_of_log g2 g1 (Pr_le_one _ _) (Pr_le_one _ _) (g3.trans hle)
      linarith
    · push Not at hp
      have a1 := Pr_nonneg n (fun P => fil P ∈ 𝒞); have a2 := Pr_nonneg (n + k) (fun P => fil P ∈ 𝒞)
      rw [abs_le]; constructor <;> linarith [hp.1, hp.2]

end Fences.LS
#print axioms Fences.LS.window_statement

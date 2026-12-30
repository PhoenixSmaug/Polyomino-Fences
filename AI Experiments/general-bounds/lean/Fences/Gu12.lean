import Fences.Gu10

/-! # All `n ≥ 101`, in closed form -/

namespace Fences.GU
open Finset

theorem a_geom (t : ℕ) (h : 1 ≤ t) : (1 / 2 : ℚ) * (10 / 3) ^ (t - 1) ≤ a t := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
      by_cases h13 : t ≤ 13
      · have h1 : (al t : ℚ) ≤ a t := by exact_mod_cast al_small t h h13
        refine le_trans ?_ h1
        have h2 : ∀ t < 14, 10 ^ (t - 1) ≤ 2 * 3 ^ (t - 1) * al t := by decide +kernel
        have h3 : (10 : ℚ) ^ (t - 1) ≤ 2 * 3 ^ (t - 1) * al t := by exact_mod_cast h2 t (by omega)
        have p : (0 : ℚ) < 3 ^ (t - 1) := by positivity
        rw [div_pow, ← mul_div_assoc, div_le_iff₀ p]; linarith
      · obtain ⟨s, rfl⟩ : ∃ s, t = s + 12 := ⟨t - 12, by omega⟩
        have h1 := ih s (by omega) (by omega)
        have h2 := glue_statement 13 s (by norm_num) (by omega)
        rw [a13, show 13 + s - 1 = s + 12 by omega] at h2
        have h3 : (1903890 : ℚ) * a s ≤ a (s + 12) := by exact_mod_cast h2
        have h4 : (10 / 3 : ℚ) ^ 12 ≤ 1903890 := by norm_num
        rw [show s + 12 - 1 = s - 1 + 12 by omega, pow_add]
        have h5 : (0 : ℚ) ≤ 1 / 2 * (10 / 3) ^ (s - 1) := by positivity
        calc (1 / 2 : ℚ) * ((10 / 3 : ℚ) ^ (s - 1) * (10 / 3 : ℚ) ^ 12) = (10 / 3 : ℚ) ^ 12 * (1 / 2 * (10 / 3 : ℚ) ^ (s - 1)) := by ring
          _ ≤ (1903890 : ℚ) * (a s : ℚ) := mul_le_mul h4 h1 h5 (by norm_num)
          _ ≤ (a (s + 12) : ℚ) := h3

theorem geom_sum (m : ℕ) : ∑ j ∈ Icc 1 m, (j : ℚ) * (3 / 14) ^ j = 42 / 121 - (3 / 14) ^ m * (3 * m / 11 + 42 / 121) := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_Icc_succ_top (by omega), ih, pow_succ]; push_cast; ring

theorem cmb_geom (k : ℕ) : ∀ m : ℕ, (cmb k m : ℚ) ≤ (42 / 121) ^ k * (14 / 3) ^ m := by
  induction k with
  | zero =>
      intro m; unfold cmb; rw [ite_eq_left rfl]
      split_ifs with h
      · subst h; norm_num
      · simp only [Nat.cast_zero]; positivity
  | succ k ih =>
      intro m
      rw [← cmb_succ]; push_cast
      calc ∑ j ∈ Icc 1 m, (j : ℚ) * cmb k (m - j) ≤ ∑ j ∈ Icc 1 m, ((42 / 121) ^ k * (14 / 3) ^ m) * ((j : ℚ) * (3 / 14) ^ j) := by
            refine sum_le_sum fun j hj => ?_
            have h1 := (mem_Icc.mp hj).2
            have e : (14 / 3 : ℚ) ^ m = (14 / 3) ^ (m - j) * (14 / 3) ^ j := by rw [← pow_add]; congr 1; omega
            have e2 : (14 / 3 : ℚ) ^ j * (3 / 14) ^ j = 1 := by rw [← mul_pow]; norm_num
            calc (j : ℚ) * cmb k (m - j) ≤ j * ((42 / 121) ^ k * (14 / 3) ^ (m - j)) := mul_le_mul_of_nonneg_left (ih _) (by positivity)
              _ = (42 / 121) ^ k * (14 / 3) ^ (m - j) * j * ((14 / 3 : ℚ) ^ j * (3 / 14) ^ j) := by rw [e2]; ring
              _ = _ := by rw [e]; ring
        _ = ((42 / 121) ^ k * (14 / 3) ^ m) * ∑ j ∈ Icc 1 m, ((j : ℚ) * (3 / 14) ^ j) := by rw [mul_sum]
        _ ≤ ((42 / 121) ^ k * (14 / 3) ^ m) * (42 / 121) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [geom_sum]; have : (0 : ℚ) ≤ (3 / 14) ^ m * (3 * m / 11 + 42 / 121) := by positivity
            linarith
        _ = _ := by rw [pow_succ]; ring

theorem binom_le (r m : ℕ) {z : ℚ} (hz : 0 ≤ z) : ∑ k ∈ range (m + 1), (r.choose k : ℚ) * z ^ k ≤ (1 + z) ^ r := by
  calc ∑ k ∈ range (m + 1), (r.choose k : ℚ) * z ^ k ≤ ∑ k ∈ range (r + 1 + m), (r.choose k : ℚ) * z ^ k :=
        sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun k _ _ => by positivity
    _ = ∑ k ∈ range (r + 1), (r.choose k : ℚ) * z ^ k := by
        symm; refine sum_subset (range_mono (by omega)) fun k _ hk => ?_
        rw [mem_range] at hk; rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    _ = (1 + z) ^ r := by rw [add_comm 1 z, add_pow]; exact sum_congr rfl fun k _ => by rw [one_pow]; ring

theorem dec_geom (r ℓ m : ℕ) (hℓ : 1 ≤ ℓ) : (dec r m : ℚ) ≤ a (ℓ + m) * (2 * (3 / 10) ^ (ℓ - 1) * (14 / 3) ^ m * (668 / 605) ^ r) := by
  refine (dec_bound r ℓ m hℓ).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  calc ∑ k ∈ range (m + 1), ((r.choose k * cmb k m : ℕ) : ℚ) / a (ℓ + k)
      ≤ ∑ k ∈ range (m + 1), (2 * (3 / 10) ^ (ℓ - 1) * (14 / 3) ^ m) * ((r.choose k : ℚ) * (63 / 605) ^ k) := by
        refine sum_le_sum fun k _ => ?_
        have h1 := a_geom (ℓ + k) (by omega)
        have p : (0 : ℚ) < a (ℓ + k) := by exact_mod_cast a_pos (by omega)
        rw [div_le_iff₀ p]; push_cast
        have e : (3 / 10 : ℚ) ^ (ℓ - 1) * (3 / 10) ^ k * (10 / 3) ^ (ℓ + k - 1) = 1 := by
          rw [← pow_add, show ℓ - 1 + k = ℓ + k - 1 by omega, ← mul_pow]; norm_num
        have h2 : (1 : ℚ) ≤ 2 * ((3 / 10) ^ (ℓ - 1) * (3 / 10) ^ k) * a (ℓ + k) := by
          have := mul_le_mul_of_nonneg_left h1 (show (0 : ℚ) ≤ 2 * ((3 / 10) ^ (ℓ - 1) * (3 / 10) ^ k) by positivity)
          refine le_trans (le_of_eq ?_) this
          calc (1 : ℚ) = (3 / 10 : ℚ) ^ (ℓ - 1) * (3 / 10) ^ k * (10 / 3) ^ (ℓ + k - 1) := e.symm
            _ = _ := by ring
        have h3 := mul_le_mul_of_nonneg_left (cmb_geom k m) (show (0 : ℚ) ≤ r.choose k by positivity)
        have e3 : (63 / 605 : ℚ) ^ k = (42 / 121) ^ k * (3 / 10) ^ k := by rw [← mul_pow]; norm_num
        calc (r.choose k : ℚ) * cmb k m ≤ r.choose k * ((42 / 121) ^ k * (14 / 3) ^ m) * 1 := by rw [mul_one]; exact h3
          _ ≤ r.choose k * ((42 / 121) ^ k * (14 / 3) ^ m) * (2 * ((3 / 10) ^ (ℓ - 1) * (3 / 10) ^ k) * a (ℓ + k)) := mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = _ := by rw [e3]; ring
    _ = (2 * (3 / 10) ^ (ℓ - 1) * (14 / 3) ^ m) * ∑ k ∈ range (m + 1), ((r.choose k : ℚ) * (63 / 605) ^ k) := by rw [mul_sum]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ((binom_le r m (by norm_num)).trans (le_of_eq ?_)) (by positivity)
        norm_num

/-! ### The number of paths, weighted with `3 ^ (2 x + y + 2 L)` -/

theorem Wt_le (j : ℕ) : ∀ x y : Fin 4, Wt 3 j x y ≤ 3 ^ (ex x + ex y) * 111 ^ j := by
  induction j with
  | zero => intro x y; rw [Wt_zero]; split_ifs <;> simp
  | succ j ih =>
      intro x y
      rw [Wt_succ]
      split_ifs with h
      · have h1 : ∑ z : Fin 4, (if z = x + 2 → x = y then Wt 3 j y z else 0) ≤ (∑ z : Fin 4, if (z = x + 2 → x = y) ∧ z ≠ y + 2 then 3 ^ (ex y + ex z) else 0) * 111 ^ j := by
          rw [sum_mul]; refine sum_le_sum fun z _ => ?_
          by_cases h2 : z = y + 2
          · subst h2; rw [Wt_opp]; simp
          · by_cases h3 : z = x + 2 → x = y
            · rw [ite_eq_left h3, ite_eq_left ⟨h3, h2⟩]; exact ih y z
            · rw [ite_eq_right h3]; exact Nat.zero_le _
        have h2 : ∀ x y : Fin 4, y ≠ x + 2 → 3 ^ ex x * (∑ z : Fin 4, if (z = x + 2 → x = y) ∧ z ≠ y + 2 then 3 ^ (ex y + ex z) else 0) ≤ 3 ^ (ex x + ex y) * 111 := by
          decide +kernel
        calc _ ≤ 3 ^ ex x * ((∑ z : Fin 4, if (z = x + 2 → x = y) ∧ z ≠ y + 2 then 3 ^ (ex y + ex z) else 0) * 111 ^ j) := Nat.mul_le_mul_left _ h1
          _ = (3 ^ ex x * ∑ z : Fin 4, if (z = x + 2 → x = y) ∧ z ≠ y + 2 then 3 ^ (ex y + ex z) else 0) * 111 ^ j := by ring
          _ ≤ 3 ^ (ex x + ex y) * 111 * 111 ^ j := Nat.mul_le_mul_right _ (h2 x y h)
          _ = _ := by ring
      · exact Nat.zero_le _

theorem pth_le {L : ℕ} (h : 1 ≤ L) : 111 * ∑ w ∈ pth L, 3 ^ exw w ≤ 112 * 111 ^ L := by
  rcases L with _ | _ | j
  · omega
  · rw [pth_sum]; decide +kernel
  · rw [pth_Wt]
    have : ∑ x : Fin 4, ∑ y : Fin 4, Wt 3 j x y ≤ ∑ x : Fin 4, ∑ y : Fin 4, (if y = x + 2 then 0 else 3 ^ (ex x + ex y)) * 111 ^ j := by
      refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
      by_cases h : y = x + 2
      · subst h; rw [Wt_opp]; exact Nat.zero_le _
      · rw [ite_eq_right h]; exact Wt_le j x y
    have e : ∑ x : Fin 4, ∑ y : Fin 4, (if y = x + 2 then 0 else 3 ^ (ex x + ex y)) * 111 ^ j = 12220 * 111 ^ j := by
      simp only [← sum_mul]; congr 1
    rw [e] at this
    rw [show j + 1 + 1 = j + 2 by ring, pow_add]; omega

theorem lin_le (j : ℕ) : j + 1 ≤ 3 ^ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ]; omega

/-- the sum in `PathStatement` for paths with `L` steps -/
theorem ends_le {L t : ℕ} (hL : 1 ≤ L) (ht : 1 ≤ t) : 111 * ((∑ᶠ w ∈ paths L, (ends w + 2 - t).toNat) * 3 ^ (2 * L + t - 1)) ≤ 112 * 111 ^ L := by
  refine le_trans (Nat.mul_le_mul_left 111 ?_) (pth_le hL)
  rw [finsum_mem_eq_finite_toFinset_sum _ (paths_finite L), sum_mul]
  refine sum_le_sum fun w hw => ?_
  have h1 := exw_ends w; rw [(mem_pth.mp (show w ∈ pth L from hw)).1] at h1
  by_cases h3 : 2 * L + t - 1 ≤ exw w
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le h3
    rw [show (ends w + 2 - t).toNat = j + 1 by omega, hj, pow_add, mul_comm]
    exact Nat.mul_le_mul_left _ (lin_le j)
  · rw [show (ends w + 2 - t).toNat = 0 by omega]; simp

/-! ### The sum -/

/-- one path length; `111/9 (668/605)² (3/10) (3/14) ≤ 967/1000` -/
theorem pt_le {n t L : ℕ} (hL : 1 ≤ L) (hn : L + 1 ≤ n) (ht : 1 ≤ t) :
    (pt n t (L + 1) : ℚ) ≤ a n * (2 * ((14 / 3) ^ n / 3 ^ t)) * (967 / 1000) ^ L := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h1 : (111 : ℚ) * ((∑ᶠ w ∈ paths L, (ends w + 2 - t).toNat : ℕ) * 3 ^ (2 * L + t - 1)) ≤ 112 * 111 ^ L := by exact_mod_cast ends_le hL ht
  have h2 := dec_geom (2 * (L + 1) + 2) (L + 1) m (by omega)
  unfold pt; rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel]
  generalize (∑ᶠ w ∈ paths L, (ends w + 2 - t).toNat) = W at h1 ⊢
  rw [Nat.add_sub_cancel] at h2
  have p3 : (0 : ℚ) < 3 ^ (2 * L + t - 1) := by positivity
  have h3 : (W : ℚ) ≤ 112 / 111 * 111 ^ L / 3 ^ (2 * L + t - 1) := by rw [le_div_iff₀ p3]; linarith
  have e3 : (3 : ℚ) ^ (2 * L + t - 1) = 9 ^ L * 3 ^ t / 3 := by
    rw [eq_div_iff (by norm_num), ← pow_succ, show 2 * L + t - 1 + 1 = 2 * L + t by omega, pow_add, pow_mul]; norm_num
  push_cast
  calc (W : ℚ) * dec (2 * (L + 1) + 2) m ≤ (112 / 111 * 111 ^ L / 3 ^ (2 * L + t - 1)) * (a (L + 1 + m) * (2 * (3 / 10) ^ L * (14 / 3) ^ m * (668 / 605) ^ (2 * (L + 1) + 2))) :=
        mul_le_mul h3 h2 (by positivity) (by positivity)
    _ = a (L + 1 + m) * ((14 / 3) ^ (L + 1 + m) / 3 ^ t) * (112 / 111 * 6 * (668 / 605) ^ 4 * (3 / 14)) * (111 / 9 * (668 / 605) ^ 2 * (3 / 10) * (3 / 14)) ^ L := by
        rw [e3, show 2 * (L + 1) + 2 = 2 * L + 4 by ring, pow_add (668 / 605 : ℚ), pow_mul (668 / 605 : ℚ), pow_add (14 / 3 : ℚ), pow_add (14 / 3 : ℚ) L 1,
          mul_pow, mul_pow, mul_pow, div_pow (111 : ℚ)]
        have e4 : (14 / 3 : ℚ) ^ L * (3 / 14) ^ L = 1 := by rw [← mul_pow]; norm_num
        have p9 : (9 : ℚ) ^ L ≠ 0 := by positivity
        have pt : (3 : ℚ) ^ t ≠ 0 := by positivity
        field_simp
        linear_combination (-6 * (a (L + 1 + m) : ℚ)) * e4
    _ ≤ _ := by
        rw [mul_assoc _ (112 / 111 * 6 * (668 / 605) ^ 4 * (3 / 14) : ℚ), mul_assoc (a (L + 1 + m) : ℚ), mul_assoc (a (L + 1 + m) : ℚ)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h5 : (111 / 9 * (668 / 605) ^ 2 * (3 / 10) * (3 / 14) : ℚ) ^ L ≤ (967 / 1000) ^ L := pow_le_pow_left₀ (by norm_num) (by norm_num) L
        have h6 : (112 / 111 * 6 * (668 / 605) ^ 4 * (3 / 14) : ℚ) ≤ 2 := by norm_num
        have p : (0 : ℚ) ≤ (14 / 3) ^ (L + 1 + m) / 3 ^ t := by positivity
        calc _ ≤ (14 / 3 : ℚ) ^ (L + 1 + m) / 3 ^ t * (2 * (967 / 1000) ^ L) := mul_le_mul_of_nonneg_left (mul_le_mul h6 h5 (by positivity) (by norm_num)) p
          _ = _ := by ring

/-- the sum over all path lengths -/
theorem pt_sum {n t : ℕ} (hn : 2 ≤ n) (ht : 1 ≤ t) : (∑ ℓ ∈ Icc 2 n, (pt n t ℓ : ℚ)) ≤ a n * (2 * ((14 / 3) ^ n / 3 ^ t)) * 30 := by
  have e : Icc 2 n = (Icc 1 (n - 1)).image (· + 1) := by
    ext x; simp only [mem_Icc, mem_image]; constructor
    · intro h; exact ⟨x - 1, by omega, by omega⟩
    · rintro ⟨y, h, rfl⟩; omega
  rw [e, sum_image fun _ _ _ _ h => Nat.succ_injective h]
  have h1 : ∀ m : ℕ, ∑ L ∈ Icc 1 m, (967 / 1000 : ℚ) ^ L ≤ 30 - 30 * (967 / 1000) ^ m := by
    intro m; induction m with
    | zero => simp
    | succ m ih => rw [sum_Icc_succ_top (by omega), pow_succ]; have : (0 : ℚ) ≤ (967 / 1000) ^ m := by positivity
                   linarith
  calc _ ≤ ∑ L ∈ Icc 1 (n - 1), a n * (2 * ((14 / 3) ^ n / 3 ^ t)) * (967 / 1000 : ℚ) ^ L := sum_le_sum fun L hL => by
        obtain ⟨h2, h3⟩ := mem_Icc.mp hL; exact pt_le h2 (by omega) ht
    _ = a n * (2 * ((14 / 3) ^ n / 3 ^ t)) * ∑ L ∈ Icc 1 (n - 1), (967 / 1000 : ℚ) ^ L := by rw [mul_sum]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ((h1 _).trans ?_) (by positivity)
        have : (0 : ℚ) ≤ (967 / 1000) ^ (n - 1) := by positivity
        linarith

/-- `480 (14/3)^n ≤ 3^t` for `t ≥ 73 n / 50` -/
theorem pow_large {n t : ℕ} (hn : 101 ≤ n) (ht : 73 * n ≤ 50 * t) : 480 * (14 / 3 : ℚ) ^ n ≤ 3 ^ t := by
  refine le_of_pow_le_pow_left₀ (n := 50) (by norm_num) (by positivity) ?_
  have h1 : (3 : ℚ) ^ (73 * n) ≤ (3 ^ t) ^ 50 := by rw [← pow_mul, mul_comm t]; exact pow_le_pow_right₀ (by norm_num) ht
  refine le_trans ?_ h1
  have h2 : (480 : ℚ) ^ 50 * ((14 / 3) ^ 50) ^ 101 ≤ (3 ^ 73) ^ 101 := by norm_num
  have h3 : ((14 / 3 : ℚ) ^ 50) ^ (n - 101) ≤ (3 ^ 73) ^ (n - 101) := pow_le_pow_left₀ (by positivity) (by norm_num) _
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_sub_cancel_left] at h3
  calc (480 * (14 / 3 : ℚ) ^ (101 + m)) ^ 50 = (480 : ℚ) ^ 50 * ((14 / 3) ^ 50) ^ 101 * ((14 / 3 : ℚ) ^ 50) ^ m := by
        rw [mul_pow, ← pow_mul, mul_comm (101 + m) 50, pow_mul, pow_add, mul_assoc]
    _ ≤ (3 ^ 73) ^ 101 * (3 ^ 73) ^ m := mul_le_mul h2 h3 (by positivity) (by positivity)
    _ = _ := by rw [← pow_add, ← pow_mul]

theorem upper_large {n : ℕ} (hn : 101 ≤ n) {F : Finset (Finset Cell)} (hF : IsFence n F) {R : Finset Cell} (hR : IsRegion F R) :
    25 * R.card ≤ n ^ 2 * F.card ^ 2 := by
  obtain ⟨t, h1, h2⟩ : ∃ t, 73 * n ≤ 50 * t ∧ 50 * t ≤ 73 * n + 49 := ⟨(73 * n + 49) / 50, by omega, by omega⟩
  have h3 := path_statement n t F (by omega) hF
  have h4 := pt_sum (n := n) (t := t) (by omega) (by omega)
  have h5 := pow_large hn h1
  have p : (0 : ℚ) < 3 ^ t := by positivity
  -- the truncated sum is at most `a n / 8 ≤ A`
  have h6 : ∑ P ∈ F, (stat P + 2 - t) ≤ F.card := by
    have h7 : ((∑ P ∈ F, (stat P + 2 - t) : ℕ) : ℚ) ≤ ∑ ℓ ∈ Icc 2 n, (pt n t ℓ : ℚ) := by exact_mod_cast h3
    have h8 : (14 / 3 : ℚ) ^ n / 3 ^ t ≤ 1 / 480 := by rw [div_le_iff₀ p]; linarith
    have h9 : (a n : ℚ) ≤ 8 * F.card := by exact_mod_cast a_le hF
    have h10 := mul_le_mul_of_nonneg_left h8 (show (0 : ℚ) ≤ a n by positivity)
    have : ((∑ P ∈ F, (stat P + 2 - t) : ℕ) : ℚ) ≤ F.card := by linarith
    exact_mod_cast this
  have h7 := sum_split F t
  have hN : 2815 ≤ a n := by
    have e := a_geom n (by omega)
    have : (10 / 3 : ℚ) ^ 100 ≤ (10 / 3) ^ (n - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h : (2815 : ℚ) ≤ 1 / 2 * (10 / 3) ^ 100 := by norm_num
    have : (2815 : ℚ) ≤ a n := by linarith
    exact_mod_cast this
  refine finish (S := 1) (U := t + 1) (N := a n) one_pos (by omega) le_rfl ?_ hF (by rw [one_mul, add_mul, one_mul]; omega) hR
  have h8 : 100 * (t + 1) ≤ 149 * n := by omega
  have h9 := Nat.mul_le_mul h8 h8
  have h10 := Nat.mul_le_mul_right (a n) h9
  have h11 := Nat.mul_le_mul_left (n ^ 2) hN
  nlinarith

end Fences.GU

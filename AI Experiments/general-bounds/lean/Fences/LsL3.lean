import Fences.LsL2

/-! [Theorem 22.2] -/

namespace Fences.LS
open Filter Topology MeasureTheory Finset GS GE ComplexConjugate
open Complex (I)

/-! ### the l1 ball -/

def W1b : Set ℂ := {u | |u.re| + |u.im| ≤ 1}
theorem W1_ip {u : ℂ} (hu : u ∈ W1b) (v : ℂ) : ip u v ≤ max |v.re| |v.im| := by
  have h : |u.re| + |u.im| ≤ 1 := hu
  set M := max |v.re| |v.im|
  have h1 : |v.re| ≤ M := le_max_left _ _; have h2 : |v.im| ≤ M := le_max_right _ _
  have hM : 0 ≤ M := (abs_nonneg _).trans h1
  unfold ip
  calc _ ≤ |u.re| * |v.re| + |u.im| * |v.im| := by rw [← abs_mul, ← abs_mul]; exact add_le_add (le_abs_self _) (le_abs_self _)
    _ ≤ |u.re| * M + |u.im| * M := by gcongr
    _ = (|u.re| + |u.im|) * M := by ring
    _ ≤ 1 * M := by gcongr
    _ = M := one_mul M
theorem W1_body : IsBody W1b := by
  refine ⟨?_, ?_, ⟨0, ?_⟩, fun u hu => ?_, fun u hu => ?_⟩
  · intro u hu v hv a b ha hb hab
    have hu : |u.re| + |u.im| ≤ 1 := hu; have hv : |v.re| + |v.im| ≤ 1 := hv
    show |(a • u + b • v).re| + |(a • u + b • v).im| ≤ 1
    simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    have h1 := abs_add_le (a * u.re) (b * v.re); have h2 := abs_add_le (a * u.im) (b * v.im)
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at h1 h2
    nlinarith
  · refine Metric.isCompact_of_isClosed_isBounded (isClosed_le (by fun_prop) continuous_const) ((Metric.isBounded_iff_subset_closedBall 0).2 ⟨1, fun u hu => ?_⟩)
    rw [mem_closedBall_zero_iff]; exact (Complex.norm_le_abs_re_add_abs_im u).trans hu
  · refine mem_interior_iff_mem_nhds.2 (mem_of_superset (Metric.ball_mem_nhds 0 (show (0 : ℝ) < 1 / 2 by norm_num)) fun u hu => ?_)
    rw [mem_ball_zero_iff] at hu
    have h1 := Complex.abs_re_le_norm u; have h2 := Complex.abs_im_le_norm u
    show |u.re| + |u.im| ≤ 1; linarith
  · show |(I * u).re| + |(I * u).im| ≤ 1; simp; rw [add_comm]; exact hu
  · show |(conj u).re| + |(conj u).im| ≤ 1; simp; exact hu
theorem W1_area : 2 ≤ area W1b := by
  have := area_low W1_body 1 (fun _ => 1 / 2) (fun _ => 1) (fun _ _ => by norm_num) (fun _ _ => ⟨zero_le_one, le_rfl⟩) (fun _ _ _ _ => le_rfl) fun k hk => by
    show |(_ : ℝ)| + |(_ : ℝ)| ≤ (1 : ℝ)
    interval_cases k <;> simp <;> norm_num [abs_of_pos]
  simp at this; norm_num at this; exact this

theorem W1_dW {n : ℕ} {P : Finset Cell} (hP : IsPolyomino n P) : dW W1b P ≤ max (width P : ℝ) (height P : ℝ) := by
  obtain ⟨v, ⟨d, e, hd, he, rfl⟩, h⟩ := dN_attain hP (hW_inv W1_body)
  rw [dW_eq, h]
  refine (hW_le W1_body fun u hu => W1_ip hu _).trans ?_
  have m1 := GS.mid_near d; have m2 := GS.mid_near e
  have a1 := con_dist hP.2 hd.1.1 he.1.1; have a2 := con_dist hP.2 he.1.1 hd.1.1
  have b1 := con_dist' hP.2 hd.1.1 he.1.1; have b2 := con_dist' hP.2 he.1.1 hd.1.1
  refine max_le_max ?_ ?_
  · simp only
    rw [abs_div, abs_of_pos (show (0 : ℝ) < 2 by norm_num), div_le_iff₀ (by norm_num)]
    have : |(mid d).1 - (mid e).1| ≤ (width P : ℤ) * 2 := by rw [abs_le]; constructor <;> omega
    exact_mod_cast this
  · simp only
    rw [abs_div, abs_of_pos (show (0 : ℝ) < 2 by norm_num), div_le_iff₀ (by norm_num)]
    have : |(mid d).2 - (mid e).2| ≤ (height P : ℤ) * 2 := by rw [abs_le]; constructor <;> omega
    exact_mod_cast this

/-! ### pieces with almost minimal perimeter are almost squares -/

set_option maxHeartbeats 1600000 in
theorem typical {n : ℕ} {P : Finset Cell} (hP : P ∈ Fixed n) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1 / 40) (hn : 100 ≤ n) (hper : (per P : ℝ) < (1 + r ^ 2) * 4 * Real.sqrt n) :
    dW W1b P ≤ (1 + 3 * r) * Real.sqrt n ∧ Real.sqrt 2 * Real.sqrt n - 6 * r * Real.sqrt n - 3 ≤ ell P := by
  classical
  have hn0 : (100 : ℝ) ≤ n := by exact_mod_cast hn
  set q := Real.sqrt n with hq
  have hq2 : q ^ 2 = n := Real.sq_sqrt (by linarith)
  have hq10 : 10 ≤ q := Real.le_sqrt_of_sq_le (by linarith)
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = width P := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : ℝ, h = height P := ⟨_, rfl⟩
  have h1 : w + h ≤ 2 * (1 + r ^ 2) * q := by
    have := per_box P
    have : 2 * (w + h) ≤ per P := by rw [hw, hh]; exact_mod_cast this
    linarith
  -- the box
  let B : Finset Cell := Ico (0 : ℤ) (width P) ×ˢ Ico (0 : ℤ) (height P)
  obtain ⟨⟨c1, c2⟩, c3, ⟨a, ha, ha0⟩, b, hb, hb0⟩ := hP
  have hPB : P ⊆ B := fun p hp => by
    have := con_dist c2 ha hp; have := con_dist' c2 hb hp; have := c3 p hp
    simp only [B, mem_product, mem_Ico]; omega
  have hBc : B.card = width P * height P := by simp [B]
  have h2 : (n : ℝ) ≤ w * h := by have := card_le_card hPB; rw [c1, hBc] at this; rw [hw, hh]; exact_mod_cast this
  have hw0 : 0 ≤ w := hw ▸ Nat.cast_nonneg _; have hh0 : 0 ≤ h := hh ▸ Nat.cast_nonneg _
  have hr2 : r ^ 2 ≤ 1 / 1600 := by nlinarith
  have h3 : w * h ≤ (1 + 3 * r ^ 2) * n := by
    have a1 : 4 * (w * h) ≤ (w + h) ^ 2 := by nlinarith [sq_nonneg (w - h)]
    have a2 : (w + h) ^ 2 ≤ (2 * (1 + r ^ 2) * q) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    have a3 : (2 * (1 + r ^ 2) * q) ^ 2 = 4 * (1 + 2 * r ^ 2 + r ^ 2 * r ^ 2) * n := by rw [← hq2]; ring
    have a4 : r ^ 2 * r ^ 2 ≤ r ^ 2 * 1 := by gcongr; linarith
    have a5 : 4 * (1 + 2 * r ^ 2 + r ^ 2 * r ^ 2) * n ≤ 4 * (1 + 3 * r ^ 2) * n := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  have hmax : max w h ≤ (1 + 3 * r) * q := by
    have a1 : (w - h) ^ 2 ≤ (4 * r * q) ^ 2 := by
      have a2 : (w + h) ^ 2 ≤ (2 * (1 + r ^ 2) * q) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      have a3 : (2 * (1 + r ^ 2) * q) ^ 2 = 4 * (1 + 2 * r ^ 2 + r ^ 2 * r ^ 2) * n := by rw [← hq2]; ring
      have a4 : r ^ 2 * r ^ 2 ≤ r ^ 2 * 1 := by gcongr; linarith
      have a5 : 4 * (1 + 2 * r ^ 2 + r ^ 2 * r ^ 2) * n ≤ 4 * (1 + 3 * r ^ 2) * n := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have a6 : (4 * r * q) ^ 2 = 16 * r ^ 2 * n := by rw [← hq2]; ring
      have a7 : 0 ≤ r ^ 2 * n := by positivity
      rw [a6]; nlinarith
    have a2 := abs_le.1 (abs_le_of_sq_le_sq a1 (by positivity))
    have a3 : r ^ 2 * q ≤ r * q := by gcongr; nlinarith
    refine max_le ?_ ?_ <;> linarith [a2.1, a2.2]
  refine ⟨(W1_dW ⟨c1, c2⟩).trans (by rw [← hw, ← hh]; exact hmax), ?_⟩
  -- the corner blocks
  set s := ⌊2 * r * q⌋₊ + 1 with hs
  have s1 : 2 * r * q < s := by rw [hs]; push_cast; exact Nat.lt_floor_add_one _
  have s2 : (s : ℝ) ≤ 2 * r * q + 1 := by rw [hs]; push_cast; gcongr; exact Nat.floor_le (by positivity)
  have hmw : w ≤ (1 + 3 * r) * q := (le_max_left _ _).trans hmax
  have hmh : h ≤ (1 + 3 * r) * q := (le_max_right _ _).trans hmax
  have s3 : (s : ℝ) ≤ q / 2 := by have : 2 * r * q ≤ 2 * (1 / 40) * q := by { gcongr }
                                  linarith
  have hqw : q / 2 ≤ w := by
    by_contra hc; push Not at hc
    have : w * h ≤ q / 2 * ((1 + 3 * r) * q) := by gcongr
    nlinarith [mul_pos (show 0 < q by linarith) (show 0 < q by linarith)]
  have hqh : q / 2 ≤ h := by
    by_contra hc; push Not at hc
    have : w * h ≤ (1 + 3 * r) * q * (q / 2) := by gcongr
    nlinarith [mul_pos (show 0 < q by linarith) (show 0 < q by linarith)]
  have sw : s ≤ width P := by have := s3.trans hqw; rw [hw] at this; exact_mod_cast this
  have sh : s ≤ height P := by have := s3.trans hqh; rw [hh] at this; exact_mod_cast this
  have meet : ∀ C : Finset Cell, C ⊆ B → C.card = s * s → ∃ p ∈ P, p ∈ C := fun C hC hCc => by
    by_contra hcon
    push Not at hcon
    have h4 : C ⊆ B \ P := fun c hc => mem_sdiff.2 ⟨hC hc, fun h => hcon c h hc⟩
    have h5 := card_le_card h4
    rw [card_sdiff_of_subset hPB, hCc, hBc, c1] at h5
    have h6 : (s * s + n : ℝ) ≤ w * h := by
      have : n ≤ width P * height P := by rw [hw, hh] at h2; exact_mod_cast h2
      rw [hw, hh]; exact_mod_cast (by omega : s * s + n ≤ width P * height P)
    have h7 : (2 * r * q) ^ 2 < s * s := by rw [← sq]; exact pow_lt_pow_left₀ s1 (by positivity) (by norm_num)
    have h8 : (2 * r * q) ^ 2 = 4 * r ^ 2 * n := by rw [← hq2]; ring
    have h9 : 0 ≤ r ^ 2 * n := by positivity
    nlinarith
  obtain ⟨p, hp, hpC⟩ := meet (Ico (0 : ℤ) s ×ˢ Ico (0 : ℤ) s) (fun c hc => by
    simp only [B, mem_product, mem_Ico] at *; omega) (by simp)
  obtain ⟨p', hp', hpC'⟩ := meet (Ico ((width P : ℤ) - s) (width P) ×ˢ Ico ((height P : ℤ) - s) (height P)) (fun c hc => by
    simp only [B, mem_product, mem_Ico] at *; omega) (by simp)
  simp only [mem_product, mem_Ico] at hpC hpC'
  have e1 : w - 2 * s ≤ (p'.1 : ℝ) - p.1 := by
    have : (width P : ℤ) - 2 * s ≤ p'.1 - p.1 := by omega
    have : (((width P : ℤ) - 2 * s : ℤ) : ℝ) ≤ ((p'.1 - p.1 : ℤ) : ℝ) := by exact_mod_cast this
    push_cast at this; first | (rw [hw]; exact this) | (rw [hh]; exact this)
  have e2 : h - 2 * s ≤ (p'.2 : ℝ) - p.2 := by
    have : (height P : ℤ) - 2 * s ≤ p'.2 - p.2 := by omega
    have : (((height P : ℤ) - 2 * s : ℤ) : ℝ) ≤ ((p'.2 - p.2 : ℤ) : ℝ) := by exact_mod_cast this
    push_cast at this; first | (rw [hw]; exact this) | (rw [hh]; exact this)
  refine le_trans ?_ (cell_norm ⟨c1, c2⟩ hp' hp)
  -- the norm against the sum of the coordinates
  have h20 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have h22 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2lt : Real.sqrt 2 ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hsum : 2 * q ≤ w + h := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, hq2]; nlinarith [sq_nonneg (w - h)]
  have e3 : (p'.1 - p.1 : ℝ) + (p'.2 - p.2) ≤ Real.sqrt 2 * ‖pt p' - pt p‖ := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, h22, Complex.sq_norm, Complex.normSq_apply]
    simp only [pt, Complex.sub_re, Complex.sub_im]; linarith [sq_nonneg (((p'.1 : ℝ) - p.1) - (p'.2 - p.2))]
  have e4 : 2 * q - 4 * s ≤ Real.sqrt 2 * ‖pt p' - pt p‖ := by linarith
  have e5 : Real.sqrt 2 * (Real.sqrt 2 * q - 3 * s) ≤ Real.sqrt 2 * ‖pt p' - pt p‖ := by
    have : (4 / 3 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
    have : (0 : ℝ) ≤ s := Nat.cast_nonneg _
    nlinarith
  have e6 := le_of_mul_le_mul_left e5 h20
  linarith

/-! ### the weighted means -/

theorem Ew_eq (n : ℕ) (w f : Finset Cell → ℝ) : Ew n w f = (∑ P ∈ FA n, w P * f P) / ∑ P ∈ FA n, w P := by
  unfold Ew FA; rw [finsum_mem_eq_finite_toFinset_sum _ (fixed_finite n), finsum_mem_eq_finite_toFinset_sum _ (fixed_finite n)]

theorem per_le (P : Finset Cell) : per P ≤ 4 * P.card := by
  rw [per_eq]; refine (card_filter_le _ _).trans (le_of_eq ?_); rw [card_product]; simp; ring

set_option maxHeartbeats 1600000 in
theorem nogo_core {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 10) : ∃ x₀, 0 < x₀ ∧ x₀ ≤ 1 ∧ ∀ x, 0 < x → x ≤ x₀ → ∀ᶠ n : ℕ in atTop, 0 < Real.sqrt n ∧
    0 ≤ Ew n (wper x) (dW W1b) ∧ Ew n (wper x) (dW W1b) ≤ (1 + θ) * Real.sqrt n ∧ (Real.sqrt 2 - θ) * Real.sqrt n ≤ Ew n (wper x) ell := by
  classical
  set r := θ / 12 with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 / 40 := by rw [hr]; linarith
  set l4 := Real.log 4 with hl4
  have hl40 : 0 < l4 := Real.log_pos (by norm_num)
  set L₀ := ((1 + r ^ 2) * l4 + 1) / r ^ 2 with hL₀
  have hL₀0 : 0 < L₀ := by positivity
  refine ⟨Real.exp (-L₀), Real.exp_pos _, Real.exp_le_one_iff.2 (by linarith), fun x hx hx0 => ?_⟩
  set L := -Real.log x with hL
  have hxL : x = Real.exp (-L) := by rw [hL, neg_neg, Real.exp_log hx]
  have hLL : L₀ ≤ L := by have := Real.log_le_log hx hx0; rw [Real.log_exp] at this; linarith
  have hLr : (1 + r ^ 2) * l4 + 1 ≤ L * r ^ 2 := by rw [hL₀, div_le_iff₀ (by positivity)] at hLL; exact hLL
  -- the error tends to 0
  have hlim : Tendsto (fun n : ℕ => 20 * Real.exp (4 * L) * (Real.sqrt n ^ 8 * Real.exp (-Real.sqrt n))) atTop (𝓝 0) := by
    have := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 8).comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul (20 * Real.exp (4 * L))
    rwa [mul_zero] at this
  have hqlim : ∀ᶠ n : ℕ in atTop, 20 / θ ≤ Real.sqrt n := (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  filter_upwards [hlim.eventually_le_const one_pos, hqlim, eventually_ge_atTop 100] with n h1 h2 hn
  have hn0 : (100 : ℝ) ≤ n := by exact_mod_cast hn
  set q := Real.sqrt n with hq
  have hq2 : q ^ 2 = n := Real.sq_sqrt (by linarith)
  have hq0 : 0 < q := Real.sqrt_pos.2 (by linarith)
  rw [div_le_iff₀ hθ] at h2
  -- the sums
  have hwn : ∀ P, 0 ≤ wper x P := fun P => by unfold wper; split_ifs <;> positivity
  set Z := ∑ P ∈ FA n, wper x P with hZ
  have hxp : ∀ m : ℕ, x ^ m = Real.exp (-(L * m)) := fun m => by rw [hxL, ← Real.exp_nat_mul]; congr 1; ring
  have hZl : Real.exp (-(L * (4 * q + 4))) ≤ Z := by
    obtain ⟨P, hP, hs, hp⟩ := square_piece (n := n) (by omega)
    refine le_trans ?_ (single_le_sum (fun P _ => hwn P) (mem_FA.2 hP))
    unfold wper; rw [ite_eq_left hs, hxp]
    apply Real.exp_le_exp.2; have : 0 ≤ L := hL₀0.le.trans hLL
    rw [neg_le_neg_iff]; gcongr
  have hZ0 : 0 < Z := (Real.exp_pos _).trans_le hZl
  set Bd' := (FA n).filter fun P => (1 + r ^ 2) * 4 * q ≤ per P with hBd
  set S := ∑ P ∈ Bd', wper x P with hS
  have hS0 : 0 ≤ S := sum_nonneg fun P _ => hwn P
  -- the bad pieces
  have hSle : S ≤ (4 * n + 1) * ((n + 1) ^ 2 * Real.exp (-((L - l4) * ((1 + r ^ 2) * 4 * q)))) := by
    have e1 : S = ∑ j ∈ range (4 * n + 1), ∑ P ∈ Bd'.filter (fun P => per P = j), wper x P := by
      refine (sum_fiberwise_of_maps_to (fun P hP => ?_) _).symm
      have := per_le P; rw [(mem_FA.1 (mem_filter.1 hP).1).1.1] at this; exact mem_range.2 (by omega)
    rw [e1]
    refine (sum_le_card_nsmul _ _ ((n + 1) ^ 2 * Real.exp (-((L - l4) * ((1 + r ^ 2) * 4 * q)))) fun j _ => ?_).trans (by rw [card_range, nsmul_eq_mul]; push_cast; exact le_rfl)
    by_cases hj : (1 + r ^ 2) * 4 * q ≤ j
    · have e2 : ∑ P ∈ Bd'.filter (fun P => per P = j), wper x P ≤ ∑ P ∈ FS n j, x ^ j := by
        have : ∑ P ∈ Bd'.filter (fun P => per P = j), wper x P = ∑ P ∈ (Bd'.filter fun P => per P = j).filter Simp, x ^ j := by
          rw [sum_filter (p := Simp)]; refine sum_congr rfl fun P hP => ?_
          unfold wper; rw [(mem_filter.1 hP).2]
        rw [this]
        refine sum_le_sum_of_subset_of_nonneg (fun P hP => ?_) fun _ _ _ => by positivity
        obtain ⟨h3, h4⟩ := mem_filter.1 hP; obtain ⟨h5, h6⟩ := mem_filter.1 h3
        unfold FS; exact mem_filter.2 ⟨(mem_filter.1 h5).1, h4, h6⟩
      refine e2.trans ?_
      rw [sum_const, nsmul_eq_mul]
      have h3 : ((FS n j).card : ℝ) ≤ (n + 1) ^ 2 * 4 ^ j := by exact_mod_cast FS_card n j
      have h4 : (4 : ℝ) ^ j * x ^ j = Real.exp (-((L - l4) * j)) := by
        rw [hxp, show (4 : ℝ) ^ j = Real.exp (l4 * j) by rw [mul_comm, Real.exp_nat_mul, hl4, Real.exp_log (by norm_num)], ← Real.exp_add]; congr 1; ring
      have h5 : 0 ≤ L - l4 := by
        have : l4 * r ^ 2 ≤ L * r ^ 2 := by nlinarith [sq_nonneg r]
        linarith [le_of_mul_le_mul_right this (by positivity)]
      calc _ ≤ ((n : ℝ) + 1) ^ 2 * 4 ^ j * x ^ j := by gcongr
        _ = (n + 1) ^ 2 * Real.exp (-((L - l4) * j)) := by rw [mul_assoc, h4]
        _ ≤ _ := by gcongr
    · rw [sum_eq_zero fun P hP => ?_]; · positivity
      obtain ⟨h3, h4⟩ := mem_filter.1 hP
      exact absurd (h4 ▸ (mem_filter.1 h3).2) hj
  have hβ : n * S ≤ Z := by
    have h3 : (n : ℝ) * ((4 * n + 1) * (n + 1) ^ 2) ≤ 20 * q ^ 8 := by
      have : q ^ 8 = (n : ℝ) ^ 4 := by rw [← hq2]; ring
      rw [this]
      have a1 : (4 * (n : ℝ) + 1) ≤ 5 * n := by linarith
      have a2 : ((n : ℝ) + 1) ^ 2 ≤ 2 * n ^ 2 := by nlinarith
      calc (n : ℝ) * ((4 * n + 1) * (n + 1) ^ 2) ≤ n * (5 * n * (2 * n ^ 2)) := by gcongr
        _ = 10 * (n : ℝ) ^ 4 := by ring
        _ ≤ _ := by have : 0 ≤ (n : ℝ) ^ 4 := by { positivity }
                    linarith
    have h4 : Real.exp (-((L - l4) * ((1 + r ^ 2) * 4 * q))) ≤ Real.exp (4 * L) * Real.exp (-q) * Real.exp (-(L * (4 * q + 4))) := by
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      have : ((1 + r ^ 2) * l4 + 1) * (4 * q) ≤ L * r ^ 2 * (4 * q) := by gcongr
      nlinarith
    calc (n : ℝ) * S ≤ n * ((4 * n + 1) * ((n + 1) ^ 2 * (Real.exp (4 * L) * Real.exp (-q) * Real.exp (-(L * (4 * q + 4)))))) := by gcongr; exact hSle.trans (by gcongr)
      _ = (n * ((4 * n + 1) * (n + 1) ^ 2)) * (Real.exp (4 * L) * Real.exp (-q)) * Real.exp (-(L * (4 * q + 4))) := by ring
      _ ≤ (20 * q ^ 8) * (Real.exp (4 * L) * Real.exp (-q)) * Real.exp (-(L * (4 * q + 4))) := by gcongr
      _ = (20 * Real.exp (4 * L) * (q ^ 8 * Real.exp (-q))) * Real.exp (-(L * (4 * q + 4))) := by ring
      _ ≤ 1 * Z := by gcongr
      _ = Z := one_mul Z
  have split : ∀ f : Finset Cell → ℝ, ∑ P ∈ FA n, wper x P * f P = ∑ P ∈ (FA n).filter (fun P => ¬ (1 + r ^ 2) * 4 * q ≤ per P), wper x P * f P + ∑ P ∈ Bd', wper x P * f P := fun f => by
    rw [add_comm]; exact (sum_filter_add_sum_filter_not _ _ _).symm
  have splitZ : Z = ∑ P ∈ (FA n).filter (fun P => ¬ (1 + r ^ 2) * 4 * q ≤ per P), wper x P + S := by
    rw [add_comm]; exact (sum_filter_add_sum_filter_not _ _ _).symm
  set Gd' := (FA n).filter fun P => ¬ (1 + r ^ 2) * 4 * q ≤ per P
  have good : ∀ P ∈ Gd', dW W1b P ≤ (1 + 3 * r) * q ∧ Real.sqrt 2 * q - 6 * r * q - 3 ≤ ell P := fun P hP => by
    obtain ⟨h3, h4⟩ := mem_filter.1 hP
    exact typical (mem_FA.1 h3) hr0 hr1 hn (not_le.1 h4)
  have hGZ : ∑ P ∈ Gd', wper x P ≤ Z := by linarith
  have hG0 : 0 ≤ ∑ P ∈ Gd', wper x P := sum_nonneg fun P _ => hwn P
  have hd0 : ∀ P ∈ FA n, 0 ≤ dW W1b P ∧ dW W1b P ≤ n := fun P hP => by
    have hP' := (mem_FA.1 hP).1
    obtain ⟨v, -, h⟩ := dN_attain hP' (hW_inv W1_body)
    refine ⟨by rw [dW_eq, h]; exact hW_nonneg W1_body v, (W1_dW hP').trans ?_⟩
    have a1 := width_le P; have a2 := height_le P; rw [hP'.1] at a1 a2
    exact max_le (by exact_mod_cast a1) (by exact_mod_cast a2)
  refine ⟨hq0, ?_, ?_, ?_⟩
  · rw [Ew_eq]; exact div_nonneg (sum_nonneg fun P hP => mul_nonneg (hwn P) (hd0 P hP).1) hZ0.le
  · rw [Ew_eq, div_le_iff₀ hZ0, split]
    have b1 : ∑ P ∈ Gd', wper x P * dW W1b P ≤ (1 + 3 * r) * q * Z := by
      calc _ ≤ ∑ P ∈ Gd', wper x P * ((1 + 3 * r) * q) := sum_le_sum fun P hP => mul_le_mul_of_nonneg_left (good P hP).1 (hwn P)
        _ = (∑ P ∈ Gd', wper x P) * ((1 + 3 * r) * q) := by rw [sum_mul]
        _ ≤ Z * ((1 + 3 * r) * q) := by gcongr
        _ = _ := mul_comm _ _
    have b2 : ∑ P ∈ Bd', wper x P * dW W1b P ≤ n * S := by
      rw [hS, mul_sum]; exact sum_le_sum fun P hP => by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hd0 P (mem_filter.1 hP).1).2 (hwn P)
    have b3 : (1 + 3 * r) * q + 1 ≤ (1 + θ) * q := by rw [hr]; nlinarith
    have b4 := mul_le_mul_of_nonneg_right b3 hZ0.le
    linarith
  · rw [Ew_eq, le_div_iff₀ hZ0, split]
    set Lo := Real.sqrt 2 * q - 6 * r * q - 3
    have hs2 : Real.sqrt 2 ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hLo : Lo ≤ 2 * n := by
      have a1 : Real.sqrt 2 * q ≤ 3 / 2 * q := by gcongr
      have a2 : 0 ≤ 6 * r * q := by positivity
      have a3 : q ≤ n := by nlinarith
      simp only [Lo]; linarith
    have b1 : Lo * (Z - S) ≤ ∑ P ∈ Gd', wper x P * ell P := by
      have e : Z - S = ∑ P ∈ Gd', wper x P := by linarith
      rw [e, mul_sum]; exact sum_le_sum fun P hP => by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (good P hP).2 (hwn P)
    have b2 : 0 ≤ ∑ P ∈ Bd', wper x P * ell P := sum_nonneg fun P _ => mul_nonneg (hwn P) (GS.ell_nonneg P)
    have b3 : Lo * S ≤ 2 * n * S := by gcongr
    have b4 : (Real.sqrt 2 - θ) * q ≤ Lo - 2 := by 
      have e : 6 * r * q = θ * q / 2 := by rw [hr]; ring
      simp only [Lo]; rw [e]; linarith
    have b5 := mul_le_mul_of_nonneg_right b4 hZ0.le
    clear_value Lo
    linarith

theorem nogo_statement : NogoStatement := by
  have hpi := Real.pi_pos
  have h22 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2l : (1.4 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have h2u : Real.sqrt 2 ≤ 1.5 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  constructor
  · intro η hη
    set θ := min (1 / 10) η with hθ
    have hθ0 : 0 < θ := by positivity
    have hθ1 : θ ≤ 1 / 10 := min_le_left _ _
    have hθη : θ ≤ η := min_le_right _ _
    obtain ⟨x₀, h1, h2, h3⟩ := nogo_core hθ0 hθ1
    refine ⟨x₀, h1, h2, fun x hx hx0 => ?_⟩
    filter_upwards [h3 x hx hx0] with n ⟨hq, a0, a1, a2⟩
    have hE : 0 < Ew n (wper x) ell := lt_of_lt_of_le (mul_pos (by linarith) hq) a2
    have b1 : sInf (quot (Ew n (wper x))) ≤ Ew n (wper x) (dW W1b) ^ 2 / (4 * area W1b) := csInf_le (quot_bdd _) ⟨W1b, W1_body, rfl⟩
    rw [div_le_iff₀ (by positivity)]
    refine b1.trans ?_
    have hA := W1_area
    rw [div_le_iff₀ (by linarith)]
    have b2 : Ew n (wper x) (dW W1b) ^ 2 ≤ ((1 + θ) * Real.sqrt n) ^ 2 := by gcongr
    have b3 : ((Real.sqrt 2 - θ) * Real.sqrt n) ^ 2 ≤ Ew n (wper x) ell ^ 2 := pow_le_pow_left₀ (mul_nonneg (by linarith) hq.le) a2 2
    have b4 : (1 + θ) ^ 2 ≤ (1 / 16 + η) * (Real.sqrt 2 - θ) ^ 2 * 8 := by
      have c1 : (1 / 16 + θ) * (Real.sqrt 2 - θ) ^ 2 * 8 ≤ (1 / 16 + η) * (Real.sqrt 2 - θ) ^ 2 * 8 := by gcongr
      refine le_trans ?_ c1
      have c2 : 2 - 3 * θ ≤ (Real.sqrt 2 - θ) ^ 2 := by nlinarith [sq_nonneg θ]
      have c3 : (1 / 16 + θ) * (2 - 3 * θ) * 8 ≤ (1 / 16 + θ) * (Real.sqrt 2 - θ) ^ 2 * 8 := by gcongr
      nlinarith
    calc _ ≤ ((1 + θ) * Real.sqrt n) ^ 2 := b2
      _ = (1 + θ) ^ 2 * Real.sqrt n ^ 2 := by ring
      _ ≤ ((1 / 16 + η) * (Real.sqrt 2 - θ) ^ 2 * 8) * Real.sqrt n ^ 2 := by gcongr
      _ = (1 / 16 + η) * ((Real.sqrt 2 - θ) * Real.sqrt n) ^ 2 * (4 * 2) := by ring
      _ ≤ (1 / 16 + η) * Ew n (wper x) ell ^ 2 * (4 * area W1b) := by gcongr
  · obtain ⟨x₀, h1, h2, h3⟩ := nogo_core (θ := 1 / 50) (by norm_num) (by norm_num)
    refine ⟨x₀, h1, h2, W1b, W1_body, 1 / 20, by norm_num, fun x hx hx0 => ?_⟩
    filter_upwards [h3 x hx hx0] with n ⟨hq, a0, a1, a2⟩
    have hA := W1_area
    have c1 : (0.79 : ℝ) ≤ Real.sqrt (area W1b / Real.pi) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [le_div_iff₀ hpi]; have := Real.pi_lt_d2; linarith
    calc _ ≤ (1 + 1 / 50) * Real.sqrt n := a1
      _ < (1 - 1 / 20) * ((1.4 - 1 / 50) * Real.sqrt n * 0.79) := by nlinarith
      _ ≤ (1 - 1 / 20) * ((Real.sqrt 2 - 1 / 50) * Real.sqrt n * Real.sqrt (area W1b / Real.pi)) := by
        gcongr; exact mul_nonneg (by linarith) hq.le
      _ ≤ _ := by gcongr

end Fences.LS
#print axioms Fences.LS.nogo_statement

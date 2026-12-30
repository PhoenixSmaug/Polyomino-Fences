import Fences.LsM1
import Fences.LsL3

/-! A set of long pieces that is not too rare [Corollary 22.3] -/

namespace Fences.LS
open Filter Topology MeasureTheory Finset GS GE ComplexConjugate
open Complex (I)

/-! ### the unit square of the maximum norm -/

def Wq : Set ℂ := {u | |u.re| ≤ 1 ∧ |u.im| ≤ 1}
theorem Wq_ip {u : ℂ} (hu : u ∈ Wq) (v : ℂ) : ip u v ≤ |v.re| + |v.im| := by
  unfold ip
  have h1 : u.re * v.re ≤ 1 * |v.re| := (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hu.1 (abs_nonneg _))
  have h2 : u.im * v.im ≤ 1 * |v.im| := (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hu.2 (abs_nonneg _))
  linarith
theorem Wq_body : IsBody Wq := by
  refine ⟨?_, ?_, ⟨0, ?_⟩, fun u hu => ?_, fun u hu => ?_⟩
  · have : Wq = Complex.reCLM ⁻¹' Set.Icc (-1) 1 ∩ Complex.imCLM ⁻¹' Set.Icc (-1) 1 := by
      ext u; simp [Wq, abs_le]
    rw [this]
    exact ((convex_Icc _ _).is_linear_preimage Complex.reCLM.isBoundedLinearMap.toIsLinearMap).inter ((convex_Icc _ _).is_linear_preimage Complex.imCLM.isBoundedLinearMap.toIsLinearMap)
  · have hcl : IsClosed {u : ℂ | |u.re| ≤ 1 ∧ |u.im| ≤ 1} := (isClosed_le (f := fun u : ℂ => |u.re|) (by fun_prop) continuous_const).inter (isClosed_le (f := fun u : ℂ => |u.im|) (by fun_prop) continuous_const)
    refine Metric.isCompact_of_isClosed_isBounded hcl ((Metric.isBounded_iff_subset_closedBall 0).2 ⟨2, fun u hu => ?_⟩)
    rw [mem_closedBall_zero_iff]; have h1 := Complex.norm_le_abs_re_add_abs_im u
    have h2 : |u.re| ≤ 1 := hu.1; have h3 : |u.im| ≤ 1 := hu.2; linarith
  · refine mem_interior_iff_mem_nhds.2 (mem_of_superset (Metric.ball_mem_nhds 0 (show (0 : ℝ) < 1 by norm_num)) fun u hu => ?_)
    rw [mem_ball_zero_iff] at hu
    exact ⟨(Complex.abs_re_le_norm u).trans hu.le, (Complex.abs_im_le_norm u).trans hu.le⟩
  · refine ⟨?_, ?_⟩ <;> simp; exacts [hu.2, hu.1]
  · refine ⟨?_, ?_⟩ <;> simp; exacts [hu.1, hu.2]
theorem Wq_area : 4 ≤ area Wq := by
  have := area_low Wq_body 1 (fun _ => 1) (fun _ => 0) (fun _ _ => by norm_num) (fun _ _ => ⟨le_rfl, zero_le_one⟩) (fun _ _ _ _ => le_rfl) fun k hk => by
    interval_cases k <;> constructor <;> simp
  simp at this; exact this
theorem Wq_le (v : ℂ) : LS.hW Wq v ≤ 2 * ‖v‖ :=
  (hW_le Wq_body fun u hu => Wq_ip hu v).trans (by linarith [Complex.abs_re_le_norm v, Complex.abs_im_le_norm v])

theorem Wq_dW {n : ℕ} {P : Finset Cell} (hP : IsPolyomino n P) : dW Wq P ≤ width P + height P := by
  obtain ⟨v, ⟨d, e, hd, he, rfl⟩, h⟩ := dN_attain hP (hW_inv Wq_body)
  rw [dW_eq, h]
  refine (hW_le Wq_body fun u hu => Wq_ip hu _).trans ?_
  have m1 := GS.mid_near d; have m2 := GS.mid_near e
  have a1 := con_dist hP.2 hd.1.1 he.1.1; have a2 := con_dist hP.2 he.1.1 hd.1.1
  have b1 := con_dist' hP.2 hd.1.1 he.1.1; have b2 := con_dist' hP.2 he.1.1 hd.1.1
  refine add_le_add ?_ ?_
  · simp only
    rw [abs_div, abs_of_pos (show (0 : ℝ) < 2 by norm_num), div_le_iff₀ (by norm_num)]
    have : |(mid d).1 - (mid e).1| ≤ (width P : ℤ) * 2 := by rw [abs_le]; constructor <;> omega
    exact_mod_cast this
  · simp only
    rw [abs_div, abs_of_pos (show (0 : ℝ) < 2 by norm_num), div_le_iff₀ (by norm_num)]
    have : |(mid d).2 - (mid e).2| ≤ (height P : ℤ) * 2 := by rw [abs_le]; constructor <;> omega
    exact_mod_cast this

set_option maxHeartbeats 1000000 in
/-- long pieces -/
theorem long_many {β : ℝ} (hβ : 0 < β) : ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∃ S ⊆ FA n, a n * Real.exp (-(C * (1 + Real.log n) ^ 2)) ≤ S.card ∧ ∀ P ∈ S, dW Wq P ≤ (1 + β) * ell P := by
  obtain ⟨-, C₀, hC₀⟩ := two_statement
  obtain ⟨k, hk⟩ : ∃ k : ℕ, 6 / β ≤ (2 : ℝ) ^ (k + 1) := by
    obtain ⟨k, hk⟩ := exists_nat_gt (6 / β)
    exact ⟨k, hk.le.trans (by have : k < 2 ^ (k + 1) := (Nat.lt_two_pow_self).trans (Nat.pow_lt_pow_right (by norm_num) (by omega)); exact_mod_cast this.le)⟩
  set L : ℕ := 2 ^ (k + 1) with hL
  have hL1 : 1 ≤ L := Nat.one_le_two_pow
  have hLβ : 6 ≤ β * L := by rw [div_le_iff₀ hβ] at hk; rw [hL]; push_cast; linarith
  set C' := max C₀ 0 with hC'
  have hC'0 : 0 ≤ C' := le_max_right _ _
  set lz := -Real.log zc with hlz
  have hlz0 : 0 ≤ lz := by have := Real.log_nonpos zc_pos.le zc_lt.le; linarith
  have hzc : zc = Real.exp (-lz) := by rw [hlz, neg_neg, Real.exp_log zc_pos]
  refine ⟨C' * L + lz * L + 4 * L + 2, ?_, ?_⟩
  · have : 0 ≤ C' * L := by positivity
    have : 0 ≤ lz * L := by positivity
    have : (0 : ℝ) ≤ L := Nat.cast_nonneg _
    linarith
  filter_upwards [eventually_ge_atTop (L + 5)] with n hn
  set m := (n - 1) / L with hm
  have hdm := Nat.div_add_mod (n - 1) L
  have hml := Nat.mod_lt (n - 1) hL1
  rw [← hm] at hdm
  have hm1 : 1 ≤ m := (Nat.one_le_div_iff hL1).2 (by omega)
  set r := (n - 1) % L + 1 with hr
  have hnr : L * m + r = n := by omega
  have hrL : r ≤ L := by omega
  have hmn : m + 1 ≤ n := by have : m ≤ n - 1 := Nat.div_le_self _ _; omega
  obtain ⟨w, hw1, hw2⟩ := Cl_long hm1 (show 1 ≤ r by omega) k
  rw [← hL, hnr] at hw2
  obtain ⟨S, hS1, hS2, hS3⟩ := Cl_fixed (n := n) (w := L * w + r) (H := 2 * w)
  have hw0 : 1 ≤ w := by by_contra h; have : w = 0 := by { omega }; subst this; omega
  refine ⟨S, hS1, ?_, fun P hP => ?_⟩
  · -- the number
    have hN0 : 0 < (Cl n (L * w + r) (2 * w) 0).ncard := by
      by_contra h; rw [Nat.eq_zero_of_not_pos h, mul_zero] at hw2
      have := Nat.pow_pos (n := L) (a_pos hm1); omega
    have hS0 : S.Nonempty := by rw [← card_pos]; by_contra h; rw [Nat.eq_zero_of_not_pos h, mul_zero] at hS2; omega
    have hwn : w + 1 ≤ n := by
      obtain ⟨P, hP⟩ := hS0
      obtain ⟨-, -, p, hp, q, hq, hpq⟩ := hS3 P hP
      have h1 := box (mem_FA.1 (hS1 hP)) hp; have h2 := box (mem_FA.1 (hS1 hP)) hq
      have h3 : w ≤ L * w := Nat.le_mul_of_pos_left _ hL1
      push_cast at hpq
      have h4 : (w : ℤ) ≤ L * w := by exact_mod_cast h3
      omega
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    set X := (1 + Real.log n) ^ 2 with hX
    have hlogn : 0 ≤ Real.log n := Real.log_natCast_nonneg n
    have hX1 : 1 ≤ X := by rw [hX]; nlinarith
    have hnX : (n : ℝ) ≤ Real.exp X := by
      nth_rw 1 [← Real.exp_log hn0]; apply Real.exp_le_exp.2; rw [hX]; nlinarith
    -- the inequality of the counts
    have e1 : (a m : ℝ) ^ L ≤ ((n : ℝ) ^ 4) ^ L * (n ^ 2 * S.card) := by
      have h1 : a m ^ L ≤ (n ^ 4) ^ L * (n ^ 2 * S.card) := by
        refine hw2.trans (Nat.mul_le_mul (Nat.pow_le_pow_left ?_ _) (hS2.trans (Nat.mul_le_mul_right _ ?_)))
        · calc 2 * (m + 1) ^ 3 ≤ n * n ^ 3 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hmn 3)
            _ = n ^ 4 := by ring
        · nlinarith
      exact_mod_cast h1
    have e2 : Real.exp (-(C' * X)) ≤ a m * zc ^ m := by
      refine le_trans (Real.exp_le_exp.2 ?_) (hC₀ m hm1)
      have h1 : (0 : ℝ) < m := by exact_mod_cast hm1
      have h2 : Real.log m ≤ Real.log n := Real.log_le_log h1 (by exact_mod_cast (by omega : m ≤ n))
      have h3 : 0 ≤ Real.log m := Real.log_natCast_nonneg m
      have h4 : (1 + Real.log m) ^ 2 ≤ X := by rw [hX]; gcongr
      have h5 : C₀ * (1 + Real.log m) ^ 2 ≤ C' * X := by
        calc _ ≤ C' * (1 + Real.log m) ^ 2 := by gcongr; exact le_max_left _ _
          _ ≤ _ := by gcongr
      linarith
    have e3 : (a n : ℝ) * zc ^ n ≤ 1 := bb_le n
    have hz := zc_pos
    have e4 : zc ^ n = (zc ^ m) ^ L * zc ^ r := by rw [← pow_mul, ← pow_add, mul_comm m L, hnr]
    have e5 : Real.exp (-(lz * L * X)) ≤ zc ^ r := by
      have h1 : zc ^ r = Real.exp (-(lz * r)) := by rw [hzc, ← Real.exp_nat_mul]; congr 1; ring
      rw [h1]; apply Real.exp_le_exp.2; rw [neg_le_neg_iff]
      calc lz * r = lz * r * 1 := by ring
        _ ≤ lz * L * X := by gcongr
    have e6 : ((n : ℝ) ^ 4) ^ L * n ^ 2 ≤ Real.exp ((4 * L + 2) * X) := by
      rw [← pow_mul, ← pow_add, show (4 * (L : ℝ) + 2) * X = ((4 * L + 2 : ℕ) : ℝ) * X by push_cast; ring, Real.exp_nat_mul]
      gcongr
    -- together
    have e7 : Real.exp (-(C' * L * X)) * Real.exp (-(lz * L * X)) ≤ Real.exp ((4 * L + 2) * X) * (S.card * zc ^ n) := by
      calc _ = Real.exp (-(C' * X)) ^ L * Real.exp (-(lz * L * X)) := by rw [← Real.exp_nat_mul]; congr 2; ring
        _ ≤ (a m * zc ^ m) ^ L * zc ^ r := by gcongr
        _ = (a m : ℝ) ^ L * zc ^ n := by rw [e4, mul_pow]; ring
        _ ≤ (((n : ℝ) ^ 4) ^ L * (n ^ 2 * S.card)) * zc ^ n := by gcongr
        _ = (((n : ℝ) ^ 4) ^ L * n ^ 2) * (S.card * zc ^ n) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right e6 (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hz.le _))
    have e8 : Real.exp (-((C' * L + lz * L + 4 * L + 2) * X)) ≤ S.card * zc ^ n := by
      have h1 : Real.exp (-((C' * L + lz * L + 4 * L + 2) * X)) = Real.exp (-((4 * L + 2) * X)) * (Real.exp (-(C' * L * X)) * Real.exp (-(lz * L * X))) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [h1]
      calc _ ≤ Real.exp (-((4 * L + 2) * X)) * (Real.exp ((4 * L + 2) * X) * (S.card * zc ^ n)) := by gcongr
        _ = _ := by rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    calc _ ≤ a n * (S.card * zc ^ n) := by gcongr
      _ = S.card * (a n * zc ^ n) := by ring
      _ ≤ S.card * 1 := mul_le_mul_of_nonneg_left e3 (Nat.cast_nonneg _)
      _ = _ := mul_one _
  · -- the shape
    obtain ⟨h1, h2, p, hp, q, hq, hpq⟩ := hS3 P hP
    have hP' := (mem_FA.1 (hS1 hP)).1
    have h3 := Wq_dW hP'
    have h4 := cell_norm hP' hp hq
    have h5 := (Complex.abs_re_le_norm (pt p - pt q)).trans h4
    have h6 : (L * w + r : ℝ) - 1 ≤ ell P := by
      refine le_trans ?_ ((le_abs_self _).trans h5)
      simp only [pt, Complex.sub_re]
      have : (((L * w + r : ℕ) : ℤ) : ℝ) - 1 = p.1 - q.1 := by exact_mod_cast hpq
      push_cast at this; linarith
    have h1' : (width P : ℝ) ≤ L * w + r := by exact_mod_cast h1
    have h2' : (height P : ℝ) ≤ 4 * w + 1 := by exact_mod_cast (by omega : height P ≤ 4 * w + 1)
    have hw0' : (1 : ℝ) ≤ w := by exact_mod_cast hw0
    have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
    have h7 : 6 * w ≤ β * L * w := by gcongr
    have h8 : β * (L * w + r - 1) ≤ β * ell P := by gcongr
    nlinarith

end Fences.LS

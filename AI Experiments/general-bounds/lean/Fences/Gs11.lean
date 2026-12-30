import Fences.Gs10
import Fences.GbL1
import Fences.Ge1

/-! Random polyominoes are sub-ballistic (Theorem 17.1), and the consequences for `μ(n)` and for fences. -/

namespace Fences.GS
open Finset

/-! ### Theorem 17.1 -/

/-- every positive speed has an exponential cost -/
theorem all_costly {z : ℝ} (hz : IsCrit z) {δ : ℝ} (hδ : 0 < δ) : Costly z δ := by
  by_contra h
  obtain ⟨h1, h2⟩ := mean_statement z hz ⟨δ, hδ, h⟩
  exact end_statement z hz h1 h2

theorem tr_height (v : Cell) (P : Finset Cell) : height (tr v P) = height P := by
  rw [← width_sw, sw_tr, tr_width, width_sw]

theorem count_width (n : ℕ) (u : ℝ) : {P ∈ Fixed n | u ≤ width P}.ncard = cnt n u :=
  fixed_count n (fun P => u ≤ width P) fun P t _ => by rw [tr_width]

theorem count_height (n : ℕ) (u : ℝ) : {P ∈ Fixed n | u ≤ height P}.ncard ≤ cnt n u := by
  rw [fixed_count n (fun P => u ≤ height P) fun P t _ => by rw [tr_height]]
  refine Set.ncard_le_ncard_of_injOn (fun P => nf (sw P)) ?_ ?_ (cnt_finite _ _)
  · rintro P ⟨h1, h2, h3⟩
    exact ⟨nf_an (sw_con h1.1), by rw [nf_card, sw_card, h2], by rw [nf_width, width_sw]; exact h3⟩
  · intro P hP Q hQ h
    exact nf_inj sw sw_sw (fun _ => sw_con) (fun v P => ⟨_, sw_tr v P⟩) hP.1 hQ.1 h

/-- **Theorem 17.1**: random polyominoes are sub-ballistic. -/
theorem subballistic : SubballisticStatement := by
  intro δ hδ
  obtain ⟨z, hz⟩ := crit_statement
  obtain ⟨c, c0, K, hK⟩ := all_costly hz hδ
  obtain ⟨n₁, h1⟩ := hz.2.2.2 (c / 4) (by linarith)
  obtain ⟨n₂, h2⟩ := exists_nat_ge (4 * (2 * |K|) / c)
  refine ⟨c / 2, by linarith, max n₁ n₂, fun n hn => ?_⟩
  have hn1 := h1 n ((le_max_left _ _).trans hn)
  have hn2 : 4 * (2 * |K|) / c ≤ n := h2.trans (by exact_mod_cast (le_max_right _ _).trans hn)
  have hzn : 0 < z ^ n := pow_pos hz.1 n
  have a1 : {P ∈ Fixed n | δ * n ≤ width P ∨ δ * n ≤ height P}.ncard ≤ 2 * cnt n (δ * n) := by
    have : {P ∈ Fixed n | δ * n ≤ width P ∨ δ * n ≤ height P} = {P ∈ Fixed n | δ * n ≤ width P} ∪ {P ∈ Fixed n | δ * n ≤ height P} := by
      ext P; simp only [Set.mem_ofPred_eq, Set.mem_union]; tauto
    rw [this]
    have b1 := Set.ncard_union_le {P ∈ Fixed n | δ * n ≤ width P} {P ∈ Fixed n | δ * n ≤ height P}
    have b2 := count_width n (δ * n); have b3 := count_height n (δ * n); omega
  have a2 : ({P ∈ Fixed n | δ * n ≤ width P ∨ δ * n ≤ height P}.ncard : ℝ) ≤ 2 * cnt n (δ * n) := by exact_mod_cast a1
  refine le_of_mul_le_mul_right ?_ hzn
  have a3 : 2 * |K| ≤ Real.exp (c / 4 * n) := by
    rw [div_le_iff₀ c0] at hn2
    have := Real.add_one_le_exp (c / 4 * n); linarith
  calc _ ≤ 2 * (cnt n (δ * n) : ℝ) * z ^ n := by gcongr
    _ = 2 * (cnt n (δ * n) * z ^ n) := by ring
    _ ≤ 2 * (|K| * Real.exp (-c * n)) := by
        refine mul_le_mul_of_nonneg_left ((hK n).trans ?_) (by norm_num)
        exact mul_le_mul_of_nonneg_right (le_abs_self K) (Real.exp_pos _).le
    _ = 2 * |K| * Real.exp (-c * n) := by ring
    _ ≤ Real.exp (c / 4 * n) * Real.exp (-c * n) := by gcongr
    _ = Real.exp (-(c / 2) * n) * Real.exp (-(c / 4) * n) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-(c / 2) * n) * (cnt n 0 * z ^ n) := by gcongr
    _ = _ := by rw [a_eq]; ring

/-! ### representatives of the free polyominoes -/

theorem free_system : FreeSystemStatement := by
  intro n
  obtain ⟨I, -, h⟩ := exists_reps n ∅ (by simp) (by simp)
  refine ⟨I, h.poly, fun P hP => ?_⟩
  obtain ⟨Q, hQ, hc⟩ := h.ex P hP
  exact ⟨Q, ⟨hQ, hc.symm⟩, fun R ⟨hR, hc'⟩ => (h.uniq Q hQ R hR (hc.trans hc')).symm⟩

theorem free_inj {n : ℕ} {S : Finset (Finset Cell)} (h : IsFreeSystem n S) {P Q : Finset Cell} (hP : P ∈ S) (hQ : Q ∈ S) (hc : Congruent P Q) : P = Q :=
  (h.2 P (h.1 P hP)).unique ⟨hP, Congruent.refl P⟩ ⟨hQ, hc⟩

theorem fixed_normal {n : ℕ} {P : Finset Cell} (h : P ∈ Fixed n) : Normal P := ⟨h.2.1, h.2.2.1, h.2.2.2⟩

/-- a free polyomino has at most 8 fixed versions -/
theorem a_le {n : ℕ} {S : Finset (Finset Cell)} (h : IsFreeSystem n S) : a n ≤ 8 * S.card := by
  classical
  unfold a
  rw [Set.ncard_eq_toFinset_card _ (fixed_finite n)]
  have h1 := card_le_classes (F := (fixed_finite n).toFinset) (I := S) (k := 8) (fun Q hQ => by
    obtain ⟨P, ⟨hP, hc⟩, -⟩ := h.2 Q ((fixed_finite n).mem_toFinset.1 hQ).1
    exact ⟨P, hP, hc.symm⟩) fun P _ => card_normal8 (fun Q hQ => fixed_normal ((fixed_finite n).mem_toFinset.1 hQ)) P
  exact h1.trans (Nat.mul_le_mul_left _ (card_le_card (filter_subset _ _)))

theorem free_count {n : ℕ} {S : Finset (Finset Cell)} (h : IsFreeSystem n S) (u : ℝ) :
    {P | P ∈ S ∧ (u ≤ width P ∨ u ≤ height P)}.ncard ≤ {P ∈ Fixed n | u ≤ width P ∨ u ≤ height P}.ncard := by
  have h0 : ∀ P : Finset Cell, ∃ t : Cell, P ∈ S → tr t P ∈ Fixed n := fun P => by
    by_cases hP : P ∈ S
    · obtain ⟨Q, ⟨hQ, t, rfl⟩, -⟩ := (fixed_statement n).2 P (h.1 P hP); exact ⟨t, fun _ => hQ⟩
    · exact ⟨0, fun h => absurd h hP⟩
  choose t ht using h0
  refine Set.ncard_le_ncard_of_injOn (fun P => tr (t P) P) ?_ ?_ ((fixed_finite n).subset fun P h => h.1)
  · rintro P ⟨hP, hu⟩; refine ⟨ht P hP, ?_⟩; rw [tr_width, tr_height]; exact hu
  · intro P hP Q hQ he
    have e1 : Congruent P (tr (t P) P) := congruent_tr (t P) P
    have e2 : Congruent Q (tr (t Q) Q) := congruent_tr (t Q) Q
    have he' : tr (t P) P = tr (t Q) Q := he
    rw [he'] at e1
    exact free_inj h hP.1 hQ.1 (e1.trans e2.symm)

/-! ### the longest vector -/

theorem mid_near (d : Dart) : (2 * (rc d).1 ≤ (mid d).1 ∧ (mid d).1 ≤ 2 * (rc d).1 + 2) ∧ 2 * (rc d).2 ≤ (mid d).2 ∧ (mid d).2 ≤ 2 * (rc d).2 + 2 := by
  obtain ⟨⟨x, y⟩, h⟩ := d; fin_cases h <;> simp [mid, rc, dest, dir, quad] <;> omega

theorem ell_nonneg (P : Finset Cell) : 0 ≤ ell P := Real.sSup_nonneg (by rintro r ⟨a, b, -, -, rfl⟩; positivity)

theorem ell_le {P : Finset Cell} (hP : Connected Adj4 P) : ell P ≤ width P + height P := by
  refine Real.sSup_le ?_ (by positivity)
  rintro r ⟨a, b, ha, hb, rfl⟩
  have h1 := mid_near a; have h2 := mid_near b
  have x1 := con_dist hP ha.1.1 hb.1.1; have x2 := con_dist hP hb.1.1 ha.1.1
  have y1 := con_dist' hP ha.1.1 hb.1.1; have y2 := con_dist' hP hb.1.1 ha.1.1
  have hx : |(((mid a).1 - (mid b).1 : ℤ) : ℝ)| ≤ 2 * width P := by
    rw [← Int.cast_abs]; exact_mod_cast abs_le.2 ⟨by omega, by omega⟩
  have hy : |(((mid a).2 - (mid b).2 : ℤ) : ℝ)| ≤ 2 * height P := by
    rw [← Int.cast_abs]; exact_mod_cast abs_le.2 ⟨by omega, by omega⟩
  rw [div_le_iff₀ (by norm_num)]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have a1 := sq_le_sq' (by linarith [abs_nonneg (((mid a).1 - (mid b).1 : ℤ) : ℝ)]) hx
  have a2 := sq_le_sq' (by linarith [abs_nonneg (((mid a).2 - (mid b).2 : ℤ) : ℝ)]) hy
  rw [sq_abs] at a1 a2
  have hw : (0 : ℝ) ≤ width P := Nat.cast_nonneg _
  have hh : (0 : ℝ) ≤ height P := Nat.cast_nonneg _
  nlinarith [mul_nonneg hw hh]

/-- `μ(n) = o(n)` -/
theorem mu_small : MuStatement := by
  classical
  intro ε hε
  obtain ⟨c, c0, n₀, h⟩ := subballistic (ε / 4) (by linarith)
  obtain ⟨n₁, h1⟩ := exists_nat_ge (32 / ε / c)
  refine ⟨max n₀ n₁, fun n hn S hS => ?_⟩
  have hb := h n ((le_max_left _ _).trans hn)
  have hn1 : 32 / ε / c ≤ n := h1.trans (by exact_mod_cast (le_max_right _ _).trans hn)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hS0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  have e1 : 16 * Real.exp (-c * n) ≤ ε / 2 := by
    rw [div_le_iff₀ c0] at hn1
    have := Real.add_one_le_exp (c * n)
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    rw [div_le_iff₀ hε] at hn1
    nlinarith
  let D : Finset (Finset Cell) := {P ∈ S | ε / 4 * n ≤ width P ∨ ε / 4 * n ≤ height P}
  have hD : (D.card : ℝ) ≤ Real.exp (-c * n) * (8 * S.card) := by
    have h2 := free_count hS (ε / 4 * n)
    have h3 : {P | P ∈ S ∧ (ε / 4 * n ≤ width P ∨ ε / 4 * n ≤ height P)}.ncard = D.card := by
      rw [← Set.ncard_coe_finset]; congr 1; ext P; simp [D]
    rw [h3] at h2
    refine (Nat.cast_le.2 h2).trans (hb.trans ?_)
    gcongr
    exact_mod_cast a_le hS
  have hle : ∀ P ∈ S, ell P ≤ ε / 2 * n + if ε / 4 * n ≤ width P ∨ ε / 4 * n ≤ height P then 2 * (n : ℝ) else 0 := by
    intro P hP
    have a1 := ell_le (hS.1 P hP).2
    have a2 : (width P : ℝ) ≤ n := by rw [← (hS.1 P hP).1]; exact_mod_cast width_le P
    have a3 : (height P : ℝ) ≤ n := by rw [← (hS.1 P hP).1]; exact_mod_cast height_le P
    have a4 : 0 ≤ ε / 2 * n := by positivity
    split_ifs with hc
    · linarith
    · push Not at hc; linarith [hc.1, hc.2]
  refine (sum_le_sum hle).trans ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_filter, sum_const, nsmul_eq_mul]
  have f1 : (D.card : ℝ) * (2 * n) ≤ Real.exp (-c * n) * (8 * S.card) * (2 * n) := by gcongr
  have f2 : 16 * Real.exp (-c * n) * (n * S.card) ≤ ε / 2 * (n * S.card) := by gcongr
  show (S.card : ℝ) * (ε / 2 * n) + (D.card : ℝ) * (2 * n) ≤ _
  nlinarith

/-! ### fences -/

theorem fence_free {n : ℕ} {F : Finset (Finset Cell)} (h : IsFence n F) : IsFreeSystem n F := ⟨h.pieces, h.each_once⟩

/-- the number of fixed `n`-ominoes tends to infinity -/
theorem a_large (X : ℝ) : ∃ n₀ : ℕ, ∀ n ≥ n₀, X ≤ a n := by
  obtain ⟨z, hz⟩ := crit_statement
  have hl : 0 < -Real.log z := by linarith [Real.log_neg hz.1 hz.2.1]
  set κ := -Real.log z / 2 with hκ
  have k0 : 0 < κ := by linarith
  obtain ⟨n₁, h1⟩ := hz.2.2.2 κ k0
  obtain ⟨n₂, h2⟩ := exists_nat_ge (X / κ)
  refine ⟨max n₁ n₂, fun n hn => ?_⟩
  have h3 := h1 n ((le_max_left _ _).trans hn)
  have h4 : X / κ ≤ n := h2.trans (by exact_mod_cast (le_max_right _ _).trans hn)
  rw [div_le_iff₀ k0] at h4
  have h5 : z ^ n = Real.exp (-(2 * κ) * n) := by
    rw [hκ, show -(2 * (-Real.log z / 2)) * (n : ℝ) = n * Real.log z by ring, Real.exp_nat_mul, Real.exp_log hz.1]
  have h6 : Real.exp (κ * n) ≤ cnt n 0 := by
    refine le_of_mul_le_mul_right ?_ (pow_pos hz.1 n)
    refine le_trans (le_of_eq ?_) h3
    rw [h5, ← Real.exp_add]; congr 1; ring
  rw [a_eq]
  have := Real.add_one_le_exp (κ * n); linarith

/-- **Corollary**: `f(n) = o(n² A(n)²)` -/
theorem fence_small : FenceStatement := by
  intro ε hε
  set η := min 1 ε with hη
  have η0 : 0 < η := lt_min one_pos hε
  have η1 : η ^ 2 ≤ ε := by
    have a1 : η ≤ 1 := min_le_left _ _
    have a2 : η ≤ ε := min_le_right _ _
    nlinarith
  obtain ⟨n₁, h1⟩ := mu_small η η0
  obtain ⟨n₂, h2⟩ := a_large (8 * (4 / ε + 1))
  refine ⟨max n₁ n₂, fun n hn F R hF hR => ?_⟩
  have hS := fence_free hF
  have hmu := h1 n ((le_max_left _ _).trans hn) F hS
  have ha := h2 n ((le_max_right _ _).trans hn)
  have ha' : (a n : ℝ) ≤ 8 * F.card := by exact_mod_cast a_le hS
  have hA : 4 / ε + 1 ≤ F.card := by linarith
  have hA1 : (1 : ℝ) ≤ F.card := le_trans (by linarith [show 0 < 4 / ε by positivity]) hA
  have hA2 : 4 ≤ ε * F.card := by
    have : 4 / ε ≤ F.card := by linarith
    rw [div_le_iff₀ hε] at this; linarith
  have hn0 : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
  have hA3 : 4 * (F.card : ℝ) ≤ ε * F.card ^ 2 := by nlinarith
  by_cases hbig : 4 * n ^ 2 < R.card
  · have hd := disc_statement n F R hF hR hbig
    have hs : 0 ≤ ∑ P ∈ F, ell P := sum_nonneg fun P _ => ell_nonneg P
    have b1 : (∑ P ∈ F, ell P) ^ 2 ≤ (η * n * F.card) ^ 2 := pow_le_pow_left₀ hs hmu 2
    have b2 : (∑ P ∈ F, ell P) ^ 2 / (4 * Real.pi) ≤ (η * n * F.card) ^ 2 / 4 := by
      refine div_le_div₀ (by positivity) b1 (by norm_num) (by linarith [Real.pi_gt_three])
    have b3 : (η * n * F.card) ^ 2 ≤ ε * ((n : ℝ) ^ 2 * F.card ^ 2) := by
      rw [show (η * n * F.card) ^ 2 = η ^ 2 * ((n : ℝ) ^ 2 * F.card ^ 2) by ring]; gcongr
    have b4 : (n : ℝ) ^ 2 / 8 * F.card ≤ (n : ℝ) ^ 2 / 32 * (ε * F.card ^ 2) := by nlinarith
    have b5 : 0 ≤ ε * ((n : ℝ) ^ 2 * F.card ^ 2) := by positivity
    nlinarith
  · have : (R.card : ℝ) ≤ 4 * n ^ 2 := by exact_mod_cast not_lt.1 hbig
    nlinarith [mul_le_mul_of_nonneg_left (show (4 : ℝ) ≤ ε * F.card ^ 2 by nlinarith) hn0]

end Fences.GS

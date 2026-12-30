import Fences.LsJ4
import Fences.LsH3

/-! [Theorem 23.2]: conclusion -/

namespace Fences.LS
open Filter Topology MeasureTheory Finset GS GE ComplexConjugate
open Complex (I)

/-- `μ(n) → ∞` -/
theorem muF_ge {n : ℕ} (hn : 1 ≤ n) : Real.sqrt n - 1 ≤ muF n ∧ 1 ≤ muF n := by
  unfold muF
  exact ⟨(Ex_bounds hn (φ := ell) (B := n) fun P hP => ⟨ell_sqrt hP, ell_card hP⟩).1, (Ex_bounds hn (φ := ell) (B := n) fun P hP => ⟨ell_pos hP, ell_card hP⟩).1⟩
theorem muF_lim : Tendsto muF atTop atTop := by
  have h1 : Tendsto (fun n : ℕ => Real.sqrt n - 1) atTop atTop := tendsto_atTop_add_const_right _ _ (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  exact tendsto_atTop_mono' _ (eventually_atTop.2 ⟨1, fun n hn => (muF_ge hn).1⟩) h1

/-- a function of the piece that is a norm diameter, as a function of the shape -/
theorem dF_nn {N : ℂ → ℝ} (hN : ∀ v, 0 ≤ N v) (S : Set Cell) : 0 ≤ dF N S := Real.sSup_nonneg (by rintro _ ⟨v, -, rfl⟩; exact hN v)

theorem dW_le_ell {n : ℕ} {P : Finset Cell} (hP : IsPolyomino n P) {W : Set ℂ} (hb : IsBody W) (hW1 : ∀ u ∈ W, ‖u‖ ≤ 1) : 0 ≤ dW W P ∧ dW W P ≤ ell P := by
  obtain ⟨v, hv, h⟩ := dN_attain hP (hW_inv hb)
  rw [dW_eq, h]
  exact ⟨hW_nonneg hb v, (hW_le hb fun u hu => (ip_leb u v).trans (mul_le_of_le_one_left (norm_nonneg _) (hW1 u hu))).trans (ell_ge hP hv)⟩

theorem sq_ge {n : ℕ} {P : Finset Cell} (hP : IsPolyomino n P) : ell P ≤ (n : ℝ) ^ 2 := by
  have h1 := ell_card hP; have h2 := ell_pos hP; nlinarith

/-- the means under `Ẽ_n` -/
theorem tE_facts {W : Set ℂ} (hb : IsBody W) (hW1 : ∀ u ∈ W, ‖u‖ ≤ 1) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ n in atTop, Nice n ∧ |tE n (fun P _ => ell P) - muF n| ≤ δ * muF n + δ ∧
    tE n (fun P _ => dW W P) ≤ (1 + δ) * Ex n (dW W) + δ ∧ tE n (fun _ _ => 1) ≤ 1 + 2 * δ ∧ tE n (fun P _ => if 2 * (n : ℝ) < ell P then ell P else 0) ≤ δ := by
  obtain ⟨n₂, hfar⟩ := far_sum δ hδ
  have hk : ∀ᶠ n : ℕ in atTop, kn n * Real.log n ^ 5 ≤ Real.sqrt n / Real.log n ∧ 1 ≤ Real.log n := by
    obtain ⟨c, -, n₁, -, h⟩ := Zn_low
    filter_upwards [eventually_ge_atTop n₁, (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1] with n hn hl
    exact ⟨(h n hn).2.1, hl⟩
  filter_upwards [nice_ev, tE_shape δ hδ, eventually_ge_atTop n₂, hk] with n hn h1 h2 ⟨h3, h4⟩
  have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn.one
  refine ⟨hn, ?_, ?_, ?_, ?_⟩
  · have := h1 (dF fun v => ‖v‖) (dF_nn fun v => norm_nonneg v) fun N P hP => by rw [← dN_fil, ← ell_dN]; exact sq_ge hP.1
    simp only [← dN_fil, ← ell_dN] at this; exact this
  · have := h1 (dF (hW W)) (dF_nn (hW_nonneg hb)) fun N P hP => by rw [← dN_fil]; exact (dW_le_ell hP.1 hb hW1).2.trans (sq_ge hP.1)
    simp only [← dN_fil, ← dW_eq] at this
    have := (abs_le.1 this).2; linarith
  · have := h1 (fun _ => 1) (fun _ => zero_le_one) fun N P hP => by
      have h5 := ell_pos hP.1; have := sq_ge hP.1; linarith
    have e : Ex n (fun _ => (1 : ℝ)) = 1 := by
      have ha : (0 : ℝ) < a n := by exact_mod_cast a_pos hn.one
      rw [Ex_eq, sum_const, FA_card, nsmul_eq_mul, mul_one, div_self ha.ne']
    rw [e] at this; have := (abs_le.1 this).2; linarith
  · obtain ⟨s1, s2⟩ := hfar n h2
    refine le_trans ?_ s2
    have hadm : Adm fun P _ => if 2 * (n : ℝ) < ell P then ell P else 0 := ⟨1, zero_le_one, fun N P hP o _ => by
      have h5 := ell_card hP.1; have h6 := ell_pos hP.1
      dsimp only
      split_ifs
      · rw [abs_of_nonneg (by linarith)]; linarith
      · rw [abs_zero]; positivity⟩
    have hs3 : Summable fun N : ℕ => (if |(N : ℝ) - n| ≤ kn n * Real.log n ^ 5 then 0 else wn n N * (N : ℝ) ^ 3) :=
      Summable.of_nonneg_of_le (fun N => by split_ifs; exacts [le_rfl, mul_nonneg (hn.nn N) (by positivity)]) (fun N => by split_ifs; exacts [mul_nonneg (hn.nn N) (by positivity), le_rfl]) s1
    refine (tE_sum hn hadm).tsum_le_tsum (fun N => ?_) hs3
    by_cases hN : N ≤ 2 * n
    · have e : Ex N (fun P => (∑ _o ∈ P, if 2 * (n : ℝ) < ell P then ell P else 0) / n) = 0 := by
        rw [Ex_eq]; rw [sum_eq_zero fun P hP => ?_]; · simp
        have h5 := ell_card (mem_FA.1 hP).1
        have h6 : (N : ℝ) ≤ 2 * n := by exact_mod_cast hN
        rw [ite_eq_right (by linarith)]; simp
      rw [e, mul_zero]; split_ifs; exacts [le_rfl, mul_nonneg (hn.nn N) (by positivity)]
    · push Not at hN
      have h6 : 2 * (n : ℝ) < N := by exact_mod_cast hN
      have h7 : ¬ |(N : ℝ) - n| ≤ kn n * Real.log n ^ 5 := by
        rw [not_le, abs_of_nonneg (by linarith)]
        have : Real.sqrt n / Real.log n ≤ n := (div_le_self (Real.sqrt_nonneg _) h4).trans (by have : 1 ≤ Real.sqrt n := Real.one_le_sqrt.2 hn0
                                                                                               nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ n by linarith)])
        linarith
      rw [ite_eq_right h7]
      refine mul_le_mul_of_nonneg_left ?_ (hn.nn N)
      have := (abs_le.1 (ex_adm (f := fun P _ => if 2 * (n : ℝ) < ell P then ell P else 0) hn.one zero_le_one (fun N P hP o _ => by
        have h5 := ell_card hP.1; have h6 := ell_pos hP.1
        split_ifs
        · rw [abs_of_nonneg (by linarith)]; linarith
        · rw [abs_zero]; positivity) N)).2
      linarith

theorem adm_ell : Adm fun P _ => ell P := ⟨1, zero_le_one, fun N P hP o _ => by rw [abs_of_nonneg (by linarith [ell_pos hP.1])]; linarith [ell_card hP.1]⟩
theorem adm_one : Adm fun _ _ => 1 := Adm.of_bdd (B := 1) fun _ _ _ _ _ => by simp
theorem adm_dW {W : Set ℂ} (hb : IsBody W) (hW1 : ∀ u ∈ W, ‖u‖ ≤ 1) : Adm fun P _ => dW W P := ⟨1, zero_le_one, fun N P hP o _ => by
  obtain ⟨h1, h2⟩ := dW_le_ell hP.1 hb hW1; rw [abs_of_nonneg h1]; linarith [ell_card hP.1]⟩

theorem hbar_le {W : Set ℂ} (hb : IsBody W) (hW1 : ∀ u ∈ W, ‖u‖ ≤ 1) : hbar W ≤ 1 := by
  have hpi := Real.pi_pos
  have h1 : ∫ θ in (0 : ℝ)..Real.pi / 4, hW W (Complex.exp (θ * I)) ≤ ∫ θ in (0 : ℝ)..Real.pi / 4, (1 : ℝ) := by
    refine intervalIntegral.integral_mono_on (by positivity) (((hW_cont hb).comp (by fun_prop)).intervalIntegrable _ _) (by simp) fun θ _ => ?_
    have := hW_lip hb hW1 (Complex.exp (θ * I)) 0
    rw [sub_zero, Complex.norm_exp_ofReal_mul_I] at this
    have h0 : hW W 0 = 0 := le_antisymm (hW_le hb fun u _ => by simp [ip]) (hW_nonneg hb 0)
    linarith
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] at h1
  unfold hbar
  calc _ ≤ 4 / Real.pi * (Real.pi / 4) := by gcongr
    _ = 1 := by field_simp
theorem hbar_pos {W : Set ℂ} (hb : IsBody W) : 0 < hbar W := by
  have h1 := isoper hb; have h2 := area_pos hb
  rcases (hbar_nonneg hb).eq_or_lt with h4 | h4
  · rw [← h4] at h1; simp at h1; linarith
  · exact h4

/-- parameters exist -/
theorem par_ex {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1 / 30) {T : ℕ} (hT : 20 ≤ T) : ∃ p, Par ε ε T p := by
  obtain ⟨p, a, b, c⟩ := p_ex T (by omega) h0 h0; exact ⟨p, h0, h1, h0, le_rfl, hT, a, b, c⟩

/-- the main inequality, for bodies with largest norm 1 -/
theorem inf_unit (h : HypInf) {W : Set ℂ} (hb : IsBody W) (hW1 : IsGreatest (norm '' W) 1) {ε' : ℝ} (hε' : 0 < ε') : ∀ᶠ n in atTop, (hbar W - ε') * muF n ≤ Ex n (dW W) := by
  have hW1' : ∀ u ∈ W, ‖u‖ ≤ 1 := fun u hu => hW1.2 ⟨u, hu, rfl⟩
  have hm0 := hbar_pos hb; have hm1 := hbar_le hb hW1'
  set m := hbar W
  set ε := min (min (1 / 30) (m / 2)) (ε' / 20000) with hε
  have he0 : 0 < ε := by positivity
  have he1 : ε ≤ 1 / 30 := (min_le_left _ _).trans (min_le_left _ _)
  have he2 : ε ≤ m / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have he3 : 20000 * ε ≤ ε' := by have : ε ≤ ε' / 20000 := min_le_right _ _
                                  linarith
  obtain ⟨p, hp⟩ := par_ex he0 he1 (T := 20) le_rfl
  obtain ⟨C, hC, heng⟩ := engine hp
  obtain ⟨K, hK, hrot⟩ := rot_mean hb hW1' he0
  let c : ℕ → ℂ := fun k => Complex.exp ((-(2 * Real.pi * k / K) : ℝ) * I)
  have hc : ∀ k, ‖c k‖ = 1 := fun k => Complex.norm_exp_ofReal_mul_I _
  -- cut-offs that are defined on the whole line
  let G : ℕ → ℝ → ℝ := fun j x => gam j (max x 0)
  have hGc : ∀ j, Continuous (G j) := fun j => (gam_cont j).comp (by fun_prop)
  have hG01 : ∀ j x, 0 ≤ G j x ∧ G j x ≤ 1 := fun j x => ⟨gam_nn (le_max_right _ _), gam_le _ _⟩
  have hGe : ∀ j {x : ℝ}, 0 ≤ x → G j x = gam j x := fun j x hx => by simp only [G]; rw [max_eq_left hx]
  have hGj : ∀ j, j ≠ 0 → G j = G 1 := fun j hj => by funext x; simp only [G, gam]; rw [ite_eq_right hj, ite_eq_right one_ne_zero]
  -- the hypothesis for all rotations
  have hyp : ∀ k, Tendsto (fun n => (∑ j ∈ range (Jn n + 1), 2 ^ j * muF n * nG n (obs (2 ^ j * muF n) ε 20 p (FG 20 p (G j)) W (c k))) / muF n) atTop (𝓝 0) := fun k => by
    have h1 := h W (c k) ε 20 p (FG 20 p (G 0)) (FG 20 p (G 1)) hb hW1 (hc k) he0 (by linarith) (by norm_num) hp.hp (FG_cb hp.hp (hGc 0) (fun x => (hG01 0 x).1) fun x => (hG01 0 x).2) (FG_cb hp.hp (hGc 1) (fun x => (hG01 1 x).1) fun x => (hG01 1 x).2) ⟨(1 / 2) ^ p, by positivity, fun u hu v hv hvb => by
      have h2 : v ^ (1 / (p : ℝ)) ≤ 1 / 2 := by
        have hp0 : (p : ℝ) ≠ 0 := by have := hp.hp; positivity
        calc v ^ (1 / (p : ℝ)) ≤ ((1 / 2 : ℝ) ^ p) ^ (1 / (p : ℝ)) := Real.rpow_le_rpow hv hvb (by positivity)
          _ = 1 / 2 := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_one_div_cancel hp0, Real.rpow_one]
      unfold FG; rw [hGe 1 (Real.rpow_nonneg hv _), gam_small one_ne_zero h2, zero_mul]⟩
    refine h1.congr fun n => ?_
    congr 1; refine sum_congr rfl fun j _ => ?_
    split_ifs with h0
    · rw [h0]
    · rw [hGj j h0]
  have hyps : Tendsto (fun n => ∑ k ∈ range K, (∑ j ∈ range (Jn n + 1), 2 ^ j * muF n * nG n (obs (2 ^ j * muF n) ε 20 p (FG 20 p (G j)) W (c k))) / muF n) atTop (𝓝 0) := by
    have := tendsto_finset_sum (range K) fun k _ => hyp k; simpa using this
  filter_upwards [heng, tE_facts hb hW1' he0, hyps.eventually_le_const (show 0 < ε / (C + 1) by positivity), muF_lim.eventually_ge_atTop (max 1 (2 / ε))] with n h1 ⟨hn, t1, t2, t3, t4⟩ h2 h3
  set μ := muF n with hμ
  have hμ1 : 1 ≤ μ := (le_max_left _ _).trans h3
  have hμ0 : 0 < μ := by linarith
  have hμe : 1 / μ ≤ ε / 2 := by
    have := (le_max_right _ _).trans h3
    rw [div_le_iff₀ he0] at this; rw [div_le_iff₀ hμ0]; linarith
  have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn.one
  -- the largest scale
  have hJ : 2 * (n : ℝ) ≤ 2 ^ Jn n * μ := by
    have h4 : Real.logb 2 (2 * n / μ) ≤ Jn n := Nat.le_ceil _
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity), Real.rpow_natCast, div_le_iff₀ hμ0] at h4; exact h4
  have h5 := h1 (range (Jn n + 1)) (fun j => 2 ^ j * μ) G (fun j _ => by positivity) hG01 W hb hW1' K c hK hc (m - ε) (by linarith) hrot
  -- the error from the hypothesis
  have herr : C * ∑ k ∈ range K, ∑ j ∈ range (Jn n + 1), 2 ^ j * μ * nG n (obs (2 ^ j * μ) ε 20 p (FG 20 p (G j)) W (c k)) ≤ ε * μ := by
    rw [← sum_div, div_le_iff₀ hμ0] at h2
    calc _ ≤ C * (ε / (C + 1) * μ) := by gcongr
      _ = C / (C + 1) * (ε * μ) := by ring
      _ ≤ 1 * (ε * μ) := by gcongr; rw [div_le_one (by positivity)]; linarith
      _ = _ := one_mul _
  -- the sums over the scales
  have hWn : ∀ v, hW W v ≤ ‖v‖ := fun v => hW_le hb fun u hu => (ip_leb u v).trans (mul_le_of_le_one_left (norm_nonneg _) (hW1' u hu))
  have adm : ∀ j : ℕ, ∀ W' : Set ℂ, Continuous (hW W') → (∀ v, 0 ≤ hW W' v) → (∀ v, hW W' v ≤ ‖v‖) → Adm fun P o => G j (DD (2 ^ j * μ) ε 20 p disc P o) * DD (2 ^ j * μ) ε 20 p W' P o := fun j W' b1 b2 b3 =>
    Adm.of_bdd (B := UU 20 p ^ (1 / (p : ℝ))) fun N P _ o _ => by
      obtain ⟨d1, d2⟩ := DD_le (s := 2 ^ j * μ) (η := ε) (p := p) (P := P) (o := o) (show 1 ≤ 20 by norm_num) b1 b2 b3
      obtain ⟨g1, g2⟩ := hG01 j (DD (2 ^ j * μ) ε 20 p disc P o)
      rw [abs_of_nonneg (mul_nonneg g1 d1)]
      calc _ ≤ 1 * UU 20 p ^ (1 / (p : ℝ)) := by gcongr
        _ = _ := one_mul _
  have hsum : ∀ W' : Set ℂ, Continuous (hW W') → (∀ v, 0 ≤ hW W' v) → (∀ v, hW W' v ≤ ‖v‖) → ∑ j ∈ range (Jn n + 1), 2 ^ j * μ * tE n (fun P o => G j (DD (2 ^ j * μ) ε 20 p disc P o) * DD (2 ^ j * μ) ε 20 p W' P o) =
      tE n fun P o => ∑ j ∈ range (Jn n + 1), 2 ^ j * μ * (gam j (DD (2 ^ j * μ) ε 20 p disc P o) * DD (2 ^ j * μ) ε 20 p W' P o) := fun W' b1 b2 b3 => by
    have hG' : ∀ (j : ℕ) P o, G j (DD (2 ^ j * μ) ε 20 p disc P o) = gam j (DD (2 ^ j * μ) ε 20 p disc P o) := fun j P o => hGe j (Real.rpow_nonneg (VV_nn disc_nn) _)
    rw [tE_fsum hn _ _ fun j _ => by have := (adm j W' b1 b2 b3).smul (2 ^ j * μ); simpa only [hG'] using this]
    refine sum_congr rfl fun j _ => ?_
    rw [tE_mul]; simp only [hG']
  have adms : ∀ W' : Set ℂ, Continuous (hW W') → (∀ v, 0 ≤ hW W' v) → (∀ v, hW W' v ≤ ‖v‖) → Adm fun P o => ∑ j ∈ range (Jn n + 1), 2 ^ j * μ * (gam j (DD (2 ^ j * μ) ε 20 p disc P o) * DD (2 ^ j * μ) ε 20 p W' P o) := fun W' b1 b2 b3 => by
    have hG' : ∀ (j : ℕ) P o, G j (DD (2 ^ j * μ) ε 20 p disc P o) = gam j (DD (2 ^ j * μ) ε 20 p disc P o) := fun j P o => hGe j (Real.rpow_nonneg (VV_nn disc_nn) _)
    exact Adm.sum _ _ fun j _ => by have := (adm j W' b1 b2 b3).smul (2 ^ j * μ); simpa only [hG'] using this
  have hd1 : ∀ v, hW disc v ≤ ‖v‖ := fun v => (disc_hW v).le
  rw [hsum disc disc_cont disc_nn hd1, hsum W (hW_cont hb) (hW_nonneg hb) hWn] at h5
  have admS : Adm fun P _ => 850 * ε * ell P + 850 * ε * μ * 1 := (adm_ell.smul _).add (adm_one.smul _)
  have tS : tE n (fun P _ => 850 * ε * ell P + 850 * ε * μ * 1) = 850 * ε * tE n (fun P _ => ell P) + 850 * ε * μ * tE n (fun _ _ => 1) := by
    rw [tE_add hn (adm_ell.smul _) (adm_one.smul _), tE_mul, tE_mul]
  have up : tE n (fun P o => ∑ j ∈ range (Jn n + 1), 2 ^ j * μ * (gam j (DD (2 ^ j * μ) ε 20 p disc P o) * DD (2 ^ j * μ) ε 20 p W P o)) ≤ tE n (fun P _ => dW W P) + (850 * ε * tE n (fun P _ => ell P) + 850 * ε * μ * tE n (fun _ _ => 1)) := by
    rw [← tS, ← tE_add hn (adm_dW hb hW1') admS]
    refine tE_mono hn (adms W (hW_cont hb) (hW_nonneg hb) hWn) ((adm_dW hb hW1').add admS) fun N P hP o ho => ?_
    have := (scale_sums hp hP.1 ho hμ0 hμe (Jn n) hb hW1').1; linarith
  have admL : Adm fun P _ => if 2 * (n : ℝ) < ell P then ell P else 0 := ⟨1, zero_le_one, fun N P hP o _ => by
    have h5 := ell_card hP.1; have h6 := ell_pos hP.1
    dsimp only
    split_ifs
    · rw [abs_of_nonneg (by linarith)]; linarith
    · rw [abs_zero]; positivity⟩
  have low : tE n (fun P _ => ell P) ≤ tE n (fun P o => ∑ j ∈ range (Jn n + 1), 2 ^ j * μ * (gam j (DD (2 ^ j * μ) ε 20 p disc P o) * DD (2 ^ j * μ) ε 20 p disc P o)) +
      ((850 * ε * tE n (fun P _ => ell P) + 850 * ε * μ * tE n (fun _ _ => 1)) + tE n fun P _ => if 2 * (n : ℝ) < ell P then ell P else 0) := by
    rw [← tS, ← tE_add hn admS admL, ← tE_add hn (adms disc disc_cont disc_nn hd1) (admS.add admL)]
    refine tE_mono hn adm_ell ((adms disc disc_cont disc_nn hd1).add (admS.add admL)) fun N P hP o ho => ?_
    have hℓ := ell_pos hP.1
    have hnn : 0 ≤ ∑ j ∈ range (Jn n + 1), 2 ^ j * μ * (gam j (DD (2 ^ j * μ) ε 20 p disc P o) * DD (2 ^ j * μ) ε 20 p disc P o) := sum_nonneg fun j _ => by
      have hy : 0 ≤ DD (2 ^ j * μ) ε 20 p disc P o := Real.rpow_nonneg (VV_nn disc_nn) _
      have := gam_nn (j := j) hy; positivity
    have hq : 0 ≤ 850 * ε * ell P + 850 * ε * μ * 1 := by positivity
    split_ifs with h6
    · linarith
    · have := (scale_sums hp hP.1 ho hμ0 hμe (Jn n) hb hW1').2 ((not_lt.1 h6).trans hJ); linarith
  -- numbers
  have hEx := (Ex_bounds hn.one (φ := dW W) (b := 0) (B := n) fun P hP => ⟨(dW_le_ell hP hb hW1').1, (dW_le_ell hP hb hW1').2.trans (ell_card hP)⟩).1
  have hExμ : Ex n (dW W) ≤ μ := by rw [hμ]; exact Ex_mono' fun P hP => (dW_le_ell hP.1 hb hW1').2
  obtain ⟨t1a, t1b⟩ := abs_le.1 t1
  set tl := tE n (fun P _ => ell P)
  set td := tE n (fun P _ => dW W P)
  set t1' := tE n (fun _ _ => 1)
  set Q := tE n (fun P o => ∑ j ∈ range (Jn n + 1), 2 ^ j * μ * (gam j (DD (2 ^ j * μ) ε 20 p disc P o) * DD (2 ^ j * μ) ε 20 p disc P o))
  set E := Ex n (dW W)
  have r1 : tl ≤ 2 * μ := by nlinarith
  have r2 : 850 * ε * tl + 850 * ε * μ * t1' ≤ 2720 * ε * μ := by
    have a1 : 850 * ε * tl ≤ 850 * ε * (2 * μ) := by gcongr
    have a2 : 850 * ε * μ * t1' ≤ 850 * ε * μ * (1 + 2 * (1 / 30)) := by gcongr; linarith
    have : 0 < ε * μ := by positivity
    nlinarith
  have r3 : ε ≤ ε * μ := le_mul_of_one_le_right he0.le hμ1
  have r4 : μ - 2723 * ε * μ ≤ Q := by linarith
  have r5 : (m - ε) * (μ - 2723 * ε * μ) ≤ (m - ε) * Q := by gcongr; linarith
  have r6 : (m - ε) * Q ≤ E + ε * E + 2722 * ε * μ := by linarith
  have r7 : ε * E ≤ ε * μ := by gcongr
  have r8 : (m - ε) * (μ - 2723 * ε * μ) ≥ m * μ - 2724 * ε * μ := by
    have : (m - ε) * (μ - 2723 * ε * μ) = m * μ - ε * μ - m * (2723 * ε * μ) + ε * (2723 * ε * μ) := by ring
    rw [this]
    have a1 : m * (2723 * ε * μ) ≤ 1 * (2723 * ε * μ) := by gcongr
    have a2 : 0 ≤ ε * (2723 * ε * μ) := by positivity
    linarith
  have r9 : 20000 * ε * μ ≤ ε' * μ := by gcongr
  have : 0 < ε * μ := by positivity
  nlinarith

/-- scaling of bodies -/
theorem scale_body {W : Set ℂ} (hb : IsBody W) {r : ℝ} (hr : 0 < r) : IsBody ((fun u : ℂ => (r : ℂ) * u) '' W) ∧ ∀ v, hW ((fun u : ℂ => (r : ℂ) * u) '' W) v = r * hW W v := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hb' : IsBody ((fun u : ℂ => (r : ℂ) * u) '' W) := by
    refine ⟨?_, hb.compact.image (by fun_prop), ?_, ?_, ?_⟩
    · rintro _ ⟨u, hu, rfl⟩ _ ⟨w, hw, rfl⟩ a b ha hb' hab
      exact ⟨a • u + b • w, hb.convex hu hw ha hb' hab, by simp; ring⟩
    · have := (Homeomorph.mulLeft₀ (r : ℂ) hr').isOpenMap.image_interior_subset W
      obtain ⟨u, hu⟩ := hb.interior; exact ⟨_, this ⟨u, hu, rfl⟩⟩
    · rintro _ ⟨u, hu, rfl⟩; exact ⟨I * u, hb.rot u hu, by simp only; ring⟩
    · rintro _ ⟨u, hu, rfl⟩; exact ⟨conj u, hb.refl u hu, by simp⟩
  refine ⟨hb', fun v => le_antisymm (hW_le hb' ?_) ?_⟩
  · rintro _ ⟨u, hu, rfl⟩; rw [ip_smul]; exact mul_le_mul_of_nonneg_left (le_hW hb hu v) hr.le
  · obtain ⟨u, hu, h⟩ := hW_attain hb v
    rw [h, ← ip_smul]; exact le_hW hb' ⟨u, hu, rfl⟩ v

/-- from bodies with largest norm 1 and fixed polyominoes to all bodies and free polyominoes -/
theorem mean_of_unitL {L : Set ℂ → ℝ} (hL : Fnl L) (h : ∀ W, IsBody W → IsGreatest (norm '' W) 1 → ∀ ε > 0, ∀ᶠ n in atTop, (L W - ε) * muF n ≤ Ex n (dW W)) : MeanL L := by
  intro W hb ε hε
  -- normalisation
  obtain ⟨u₀, hu₀, hmax⟩ := hb.compact.exists_isMaxOn hb.ne continuous_norm.continuousOn
  have hr : 0 < ‖u₀‖ := by
    obtain ⟨r, r0, r1, r2⟩ := rmax hb
    by_contra hc
    have h0 : ‖u₀‖ = 0 := le_antisymm (not_lt.1 hc) (norm_nonneg _)
    have := r2 0
    obtain ⟨u, hu, h3⟩ := hW_attain hb (Complex.exp ((0 : ℝ) * I))
    have h4 := ip_leb u (Complex.exp ((0 : ℝ) * I))
    rw [Complex.norm_exp_ofReal_mul_I, mul_one] at h4
    have h5 : ‖u‖ ≤ ‖u₀‖ := hmax hu
    linarith
  set r := ‖u₀‖
  obtain ⟨hb', hs⟩ := scale_body hb (show 0 < r⁻¹ by positivity)
  set W' := (fun u : ℂ => ((r⁻¹ : ℝ) : ℂ) * u) '' W
  have hg : IsGreatest (norm '' W') 1 := by
    have hn : ∀ u : ℂ, ‖((r⁻¹ : ℝ) : ℂ) * u‖ = r⁻¹ * ‖u‖ := fun u => by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    constructor
    · exact ⟨_, ⟨u₀, hu₀, rfl⟩, by simp only; rw [hn]; exact inv_mul_cancel₀ hr.ne'⟩
    · rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      simp only; rw [hn, inv_mul_le_iff₀ hr, mul_one]; exact hmax hu
  have hhb : L W' = r⁻¹ * L W := hL.scale hb hb' (by positivity) hs
  have hdW : ∀ n, 1 ≤ n → Ex n (dW W') = r⁻¹ * Ex n (dW W) := fun n _ => by
    rw [← Ex_mul]; unfold Ex; congr 1; refine finsum_mem_congr rfl fun P hP => ?_
    obtain ⟨v, hv, e⟩ := dN_attain hP.1 (hW_inv hb')
    obtain ⟨v', hv', e'⟩ := dN_attain hP.1 (hW_inv hb)
    refine le_antisymm ?_ ?_
    · rw [dW_eq, e, hs]; have := le_dN hP.1 (hW_inv hb) hv; rw [dW_eq]; gcongr
    · rw [dW_eq W, e', ← hs]; exact le_dN hP.1 (hW_inv hb') hv'
  have hm0 := hL.pos hb'
  have hm := hL.pos hb
  set δ := min (ε / 4) (1 / 4) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 4 := min_le_right _ _
  have hδe : 4 * δ ≤ ε := by have : δ ≤ ε / 4 := min_le_left _ _
                             linarith
  filter_upwards [h W' hb' hg (δ * L W') (by positivity), smt_lim.eventually_le_const (show 0 < δ / 288 by positivity), eventually_ge_atTop 1] with n h1 h2 hn
  have hmuF := (muF_ge hn).2; have hmu := mu_ge hn
  have c1 := (free_fixed hn (by linarith) hb).mono (ρ' := 1 + δ) (by
    obtain ⟨r, r0, r1, r2⟩ := rmax hb; linarith [(Ef_bounds hn fun P hP => dW_bounds hb r0 r1 r2 hP).1]) (by
    obtain ⟨r, r0, r1, r2⟩ := rmax hb; linarith [(Ex_bounds hn fun P hP => dW_bounds hb r0 r1 r2 hP).1]) (by linarith)
  have c2 := free_fixed hn (by linarith) disc_body
  rw [show dW disc = ell from funext dW_disc] at c2
  have c2 : Cls (1 + δ) (mu n) (muF n) := c2.mono (by linarith : (0 : ℝ) ≤ mu n) (by linarith : (0 : ℝ) ≤ muF n) (by linarith)
  rw [hdW n hn, hhb] at h1
  have h3 : (1 - δ) * L W * muF n ≤ Ex n (dW W) := by
    have : r⁻¹ * ((1 - δ) * L W * muF n) ≤ r⁻¹ * Ex n (dW W) := by linarith
    exact le_of_mul_le_mul_left this (by positivity)
  have h4 : (1 - δ) * L W * mu n ≤ (1 + δ) * ((1 + δ) * Ef n (dW W)) := by
    calc _ ≤ (1 - δ) * L W * ((1 + δ) * muF n) := by
          have : 0 ≤ (1 - δ) * L W := mul_nonneg (by linarith) hm.le
          gcongr; exact c2.1
      _ = (1 + δ) * ((1 - δ) * L W * muF n) := by ring
      _ ≤ (1 + δ) * Ex n (dW W) := by gcongr
      _ ≤ _ := by gcongr; exact c1.2
  have hP : 0 < L W * mu n := by positivity
  have h5 : (1 - ε) * (1 + δ) ^ 2 ≤ 1 - δ := by nlinarith [mul_pos hδ0 hδ0]
  have h6 : (1 + δ) ^ 2 * ((1 - ε) * (mu n * L W)) ≤ (1 + δ) ^ 2 * Ef n (dW W) := by
    calc _ = ((1 - ε) * (1 + δ) ^ 2) * (L W * mu n) := by ring
      _ ≤ (1 - δ) * (L W * mu n) := by gcongr
      _ ≤ _ := by linarith
  exact le_of_mul_le_mul_left h6 (by positivity)

theorem mean_of_unit (h : ∀ W, IsBody W → IsGreatest (norm '' W) 1 → ∀ ε > 0, ∀ᶠ n in atTop, (hbar W - ε) * muF n ≤ Ex n (dW W)) : MeanIso := mean_of_unitL fnl_hbar h

/-- **[Theorem 23.2]** -/
theorem inf_statement : InfStatement := fun h => by
  have h1 := mean_of_unit fun W hb hW ε hε => inf_unit h hb hW hε
  have h2 := mean_asymp h1
  exact ⟨mean_iso h1, h2, asymp_circ h2, asymp_angles h2⟩

end Fences.LS
#print axioms Fences.LS.inf_statement

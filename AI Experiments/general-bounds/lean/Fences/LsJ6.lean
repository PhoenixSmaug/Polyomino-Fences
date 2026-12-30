import Fences.LsJ5

/-! [Theorem 23.3] -/

namespace Fences.LS
open Filter Topology MeasureTheory Finset GS GE ComplexConjugate
open Complex (I)

variable {ε η : ℝ} {T p : ℕ} {P : Finset Cell} {o : Cell}

/-- the pointwise bounds on one scale, cut-off `θ(x/t)` -/
theorem one_scale {t : ℕ} (ht : 1 ≤ t) (hp : Par ε η (20 * t) p) {n : ℕ} (hP : IsPolyomino n P) (ho : o ∈ P) {μ : ℝ} (hμ : 0 < μ) (hμ1 : 1 / μ ≤ η / 2) {W : Set ℂ} (hb : IsBody W) (hW1 : ∀ u ∈ W, ‖u‖ ≤ 1) :
    μ * (th (DD μ η (20 * t) p disc P o / t) * DD μ η (20 * t) p W P o) ≤ th (ell P / μ / t) * dW W P + 20 * ε * (ell P + μ) ∧
    th (ell P / μ / t) * ell P - 20 * ε * (ell P + μ) ≤ μ * (th (DD μ η (20 * t) p disc P o / t) * DD μ η (20 * t) p disc P o) := by
  have ht0 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have he := hp.e1; have he0 := hp.e0; have hη := hp.h1; have hη0 := hp.h0
  have hℓ := ell_pos hP
  obtain ⟨d1, d2, -⟩ := D_disc (o := o) hp hP ho hμ hμ1
  have d3 := D_low2 (o := o) hp hP ho hμ hμ1
  push_cast at d2 d3
  set y := DD μ η (20 * t) p disc P o
  set X := ell P / μ with hX
  have hX0 : 0 ≤ X := by positivity
  have hXμ : X * μ = ell P := by rw [hX]; field_simp
  have hy0 : 0 ≤ y := Real.rpow_nonneg (VV_nn disc_nn) _
  -- the cut-offs
  have key : (X ≤ 4 * t ∧ |th (y / t) - th (X / t)| ≤ 8 * ε) ∨ (th (y / t) = 0 ∧ th (X / t) = 0) := by
    by_cases h1 : X ≤ 4 * t
    · left; refine ⟨h1, (th_lip _ _).trans ?_⟩
      have h2 := d2 (by linarith)
      rw [← sub_div, abs_div, abs_of_pos (by linarith : (0 : ℝ) < t), div_le_iff₀ (by linarith)]
      have h3 : ε * X ≤ ε * (4 * t) := by gcongr
      have h4 : ε * η ≤ 1 / 30 * ε := by nlinarith
      have h5 : ε ≤ ε * t := le_mul_of_one_le_right he0.le ht0
      rw [abs_le]; constructor <;> nlinarith
    · right; push Not at h1
      refine ⟨th_zero ?_, th_zero (by rw [le_div_iff₀ (by linarith)]; linarith)⟩
      rw [le_div_iff₀ (by linarith)]
      by_cases h3 : X ≤ 20 * t - 2
      · refine le_trans ?_ (d2 h3)
        calc (2 : ℝ) * t ≤ (1 - 1 / 30) * (4 * t - 3 * (1 / 30)) := by linarith
          _ ≤ _ := by gcongr <;> linarith
      · refine le_trans ?_ (d3 (not_le.1 h3))
        calc (2 : ℝ) * t ≤ (1 - 1 / 30) * (20 * t / 2 - 3) := by linarith
          _ ≤ _ := by gcongr; linarith
  obtain ⟨w0, w1⟩ := dW_le_ell hP hb hW1
  have D1 := D_up (s := μ) (o := o) hp hP hμ hb hW1
  have D0 : 0 ≤ DD μ η (20 * t) p W P o := Real.rpow_nonneg (VV_nn (hW_nonneg hb)) _
  have g0 := th_nn (y / t); have g1 := th_le (y / t); have g2 := th_nn (X / t); have g3 := th_le (X / t)
  have q0 : 0 < ε * μ := by positivity
  have q1 : 0 < ε * ell P := by positivity
  rcases key with ⟨hX4, hk⟩ | ⟨hk1, hk2⟩
  · obtain ⟨k1, k2⟩ := abs_le.1 hk
    constructor
    · have h1 : μ * DD μ η (20 * t) p W P o ≤ (1 + ε) * (dW W P + 3 * η * μ) := by
        calc _ ≤ μ * ((1 + ε) * (dW W P / μ + 3 * η)) := by gcongr
          _ = _ := by field_simp
      have h2 : (1 + ε) * (dW W P + 3 * η * μ) ≤ dW W P + ε * ell P + 4 * ε * μ := by
        have a1 : ε * dW W P ≤ ε * ell P := by gcongr
        have a2 : η * μ ≤ ε * μ := by gcongr
        have a3 : ε * (η * μ) ≤ 1 / 30 * (ε * μ) := by gcongr
        nlinarith
      have h3 : th (y / t) * (μ * DD μ η (20 * t) p W P o) ≤ th (y / t) * (dW W P + ε * ell P + 4 * ε * μ) := by gcongr; exact h1.trans h2
      have h4 : th (y / t) * dW W P ≤ (th (X / t) + 8 * ε) * dW W P := by gcongr; linarith
      have h5 : 8 * ε * dW W P ≤ 8 * ε * ell P := by gcongr
      have h6 : th (y / t) * (ε * ell P + 4 * ε * μ) ≤ 1 * (ε * ell P + 4 * ε * μ) := by gcongr
      nlinarith
    · have h2 := d2 (by linarith)
      have h1 : ell P - ε * ell P - 4 * ε * μ ≤ μ * y := by
        have : μ * ((1 - ε) * (X - 3 * η)) ≤ μ * y := by gcongr
        have e : μ * ((1 - ε) * (X - 3 * η)) = (1 - ε) * (ell P - 3 * η * μ) := by rw [← hXμ]; ring
        rw [e] at this
        have a2 : η * μ ≤ ε * μ := by gcongr
        have a3 : 0 ≤ ε * (η * μ) := by positivity
        nlinarith
      have h3 : th (y / t) * (ell P - ε * ell P - 4 * ε * μ) ≤ th (y / t) * (μ * y) := by gcongr
      have h4 : (th (X / t) - 8 * ε) * ell P ≤ th (y / t) * ell P := by gcongr; linarith
      have h6 : th (y / t) * (ε * ell P + 4 * ε * μ) ≤ 1 * (ε * ell P + 4 * ε * μ) := by gcongr
      nlinarith
  · rw [hk1, hk2]; constructor
    · have : 0 ≤ 20 * ε * (ell P + μ) := by positivity
      linarith
    · have : 0 ≤ 20 * ε * (ell P + μ) := by positivity
      linarith

set_option maxHeartbeats 1000000 in
/-- **the inequality on one scale**: `𝔼 diam_W ≥ (h̄ - (h̄ - h₀) tail_t - ε') μ` -/
theorem uh_unit (h : HypOne) {W : Set ℂ} (hb : IsBody W) (hW1 : IsGreatest (norm '' W) 1) {h₀ : ℝ} (hh0 : 0 ≤ h₀) (hh1 : h₀ ≤ hbar W) (hh : ∀ v, h₀ * ‖v‖ ≤ hW W v) {t : ℕ} (ht : 1 ≤ t) {ε' : ℝ} (hε' : 0 < ε') :
    ∀ᶠ n in atTop, (hbar W - (hbar W - h₀) * tail t n - ε') * muF n ≤ Ex n (dW W) := by
  classical
  have ht0 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hW1' : ∀ u ∈ W, ‖u‖ ≤ 1 := fun u hu => hW1.2 ⟨u, hu, rfl⟩
  have hm0 := hbar_pos hb; have hm1 := hbar_le hb hW1'
  set m := hbar W
  set ε := min (min (1 / 30) (m / 2)) (ε' / 1000) with hε
  have he0 : 0 < ε := by positivity
  have he1 : ε ≤ 1 / 30 := (min_le_left _ _).trans (min_le_left _ _)
  have he2 : ε ≤ m / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have he3 : 1000 * ε ≤ ε' := by have : ε ≤ ε' / 1000 := min_le_right _ _
                                 linarith
  obtain ⟨p, hp⟩ := par_ex he0 he1 (T := 20 * t) (by omega)
  have hT : 1 ≤ 20 * t := by omega
  obtain ⟨C, hC, heng⟩ := engine hp
  obtain ⟨K, hK, hrot⟩ := rot_mean hb hW1' he0
  let c : ℕ → ℂ := fun k => Complex.exp ((-(2 * Real.pi * k / K) : ℝ) * I)
  have hc : ∀ k, ‖c k‖ = 1 := fun k => Complex.norm_exp_ofReal_mul_I _
  let G : ℝ → ℝ := fun x => th (x / t)
  have hGc : Continuous G := th_cont.comp (by fun_prop)
  have hG01 : ∀ x, 0 ≤ G x ∧ G x ≤ 1 := fun x => ⟨th_nn _, th_le _⟩
  have hyp : ∀ k, Tendsto (fun n => nG n (obs (muF n) ε (20 * t) p (FG (20 * t) p G) W (c k))) atTop (𝓝 0) := fun k =>
    h W (c k) ε (20 * t) p (FG (20 * t) p G) hb hW1 (hc k) he0 (by linarith) hT hp.hp (FG_cb hp.hp hGc (fun x => (hG01 x).1) fun x => (hG01 x).2)
  have hyps : Tendsto (fun n => ∑ k ∈ range K, nG n (obs (muF n) ε (20 * t) p (FG (20 * t) p G) W (c k))) atTop (𝓝 0) := by
    have := tendsto_finset_sum (range K) fun k _ => hyp k; simpa using this
  filter_upwards [heng, tE_facts hb hW1' he0, hyps.eventually_le_const (show 0 < ε / (C + 1) by positivity), muF_lim.eventually_ge_atTop (max 1 (2 / ε)), tE_shape ε he0] with n h1 ⟨hn, t1, t2, t3, _⟩ h2 h3 hsh
  set μ := muF n with hμ
  have hμ1 : 1 ≤ μ := (le_max_left _ _).trans h3
  have hμ0 : 0 < μ := by linarith
  have hμe : 1 / μ ≤ ε / 2 := by
    have := (le_max_right _ _).trans h3
    rw [div_le_iff₀ he0] at this; rw [div_le_iff₀ hμ0]; linarith
  have h5 := h1 {0} (fun _ => μ) (fun _ => G) (fun _ _ => hμ0) (fun _ => hG01) W hb hW1' K c hK hc (m - ε) (by linarith) hrot
  simp only [sum_singleton] at h5
  have herr : C * ∑ k ∈ range K, μ * nG n (obs μ ε (20 * t) p (FG (20 * t) p G) W (c k)) ≤ ε * μ := by
    rw [← mul_sum]
    calc _ ≤ C * (μ * (ε / (C + 1))) := by gcongr
      _ = C / (C + 1) * (ε * μ) := by ring
      _ ≤ 1 * (ε * μ) := by gcongr; rw [div_le_one (by positivity)]; linarith
      _ = _ := one_mul _
  -- the functions of the shape
  let ψ : (ℂ → ℝ) → Set Cell → ℝ := fun N S => th (dF (fun v => ‖v‖) S / μ / t) * dF N S
  have hψ : ∀ N P, ψ N (fil P) = th (ell P / μ / t) * dN N P := fun N P => by simp only [ψ]; rw [← dN_fil, ← dN_fil, ← ell_dN]
  have sW := hsh (ψ (hW W)) (fun S => mul_nonneg (th_nn _) (dF_nn (hW_nonneg hb) S)) fun N P hP => by
    rw [hψ]; obtain ⟨a1, a2⟩ := dW_le_ell hP.1 hb hW1'
    exact (mul_le_of_le_one_left a1 (th_le _)).trans (a2.trans (sq_ge hP.1))
  have sL := hsh (ψ fun v => ‖v‖) (fun S => mul_nonneg (th_nn _) (dF_nn (fun v => norm_nonneg v) S)) fun N P hP => by
    rw [hψ, ← ell_dN]; exact (mul_le_of_le_one_left (by linarith [ell_pos hP.1]) (th_le _)).trans (sq_ge hP.1)
  simp only [hψ, ← ell_dN, ← dW_eq] at sW sL
  set gW' := Ex n fun P => th (ell P / μ / t) * dW W P
  set gL := Ex n fun P => th (ell P / μ / t) * ell P
  have admg : ∀ {f : Finset Cell → Cell → ℝ}, Adm f → Adm fun P o => th (ell P / μ / t) * f P o := fun ⟨B, hB, hf⟩ => ⟨B, hB, fun N P hP o ho => by
    rw [abs_mul, abs_of_nonneg (th_nn _)]; exact (mul_le_of_le_one_left (abs_nonneg _) (th_le _)).trans (hf N P hP o ho)⟩
  have hWn : ∀ v, hW W v ≤ ‖v‖ := fun v => hW_le hb fun u hu => (ip_leb u v).trans (mul_le_of_le_one_left (norm_nonneg _) (hW1' u hu))
  have adm : ∀ W' : Set ℂ, Continuous (hW W') → (∀ v, 0 ≤ hW W' v) → (∀ v, hW W' v ≤ ‖v‖) → Adm fun P o => G (DD μ ε (20 * t) p disc P o) * DD μ ε (20 * t) p W' P o := fun W' b1 b2 b3 =>
    Adm.of_bdd (B := UU (20 * t) p ^ (1 / (p : ℝ))) fun N P _ o _ => by
      obtain ⟨d1, d2⟩ := DD_le (s := μ) (η := ε) (p := p) (P := P) (o := o) hT b1 b2 b3
      obtain ⟨g1, g2⟩ := hG01 (DD μ ε (20 * t) p disc P o)
      rw [abs_of_nonneg (mul_nonneg g1 d1)]
      calc _ ≤ 1 * UU (20 * t) p ^ (1 / (p : ℝ)) := by gcongr
        _ = _ := one_mul _
  have admS : Adm fun P _ => 20 * ε * ell P + 20 * ε * μ * 1 := (adm_ell.smul _).add (adm_one.smul _)
  have tS : tE n (fun P _ => 20 * ε * ell P + 20 * ε * μ * 1) = 20 * ε * tE n (fun P _ => ell P) + 20 * ε * μ * tE n (fun _ _ => 1) := by
    rw [tE_add hn (adm_ell.smul _) (adm_one.smul _), tE_mul, tE_mul]
  have up : μ * tE n (fun P o => G (DD μ ε (20 * t) p disc P o) * DD μ ε (20 * t) p W P o) ≤ tE n (fun P _ => th (ell P / μ / t) * dW W P) + (20 * ε * tE n (fun P _ => ell P) + 20 * ε * μ * tE n (fun _ _ => 1)) := by
    rw [← tS, ← tE_add hn (admg (adm_dW hb hW1')) admS, ← tE_mul]
    refine tE_mono hn ((adm W (hW_cont hb) (hW_nonneg hb) hWn).smul _) ((admg (adm_dW hb hW1')).add admS) fun N P hP o ho => ?_
    have := (one_scale ht hp hP.1 ho hμ0 hμe hb hW1').1; linarith
  have low : tE n (fun P _ => th (ell P / μ / t) * ell P) ≤ μ * tE n (fun P o => G (DD μ ε (20 * t) p disc P o) * DD μ ε (20 * t) p disc P o) + (20 * ε * tE n (fun P _ => ell P) + 20 * ε * μ * tE n (fun _ _ => 1)) := by
    have ad := (adm disc disc_cont disc_nn fun v => (disc_hW v).le).smul μ
    rw [← tS, ← tE_mul, ← tE_add hn ad admS]
    refine tE_mono hn (admg adm_ell) (ad.add admS) fun N P hP o ho => ?_
    have := (one_scale ht hp hP.1 ho hμ0 hμe hb hW1').2; linarith
  -- the long pieces
  have hExμ : muF n = Ex n ell := rfl
  have long : h₀ * (μ - gL) ≤ Ex n (dW W) - gW' := by
    have e1 : μ - gL = Ex n fun P => (1 - th (ell P / μ / t)) * ell P := by
      have := Ex_add n (fun P => (1 - th (ell P / μ / t)) * ell P) (fun P => th (ell P / μ / t) * ell P)
      have e : (fun P => (1 - th (ell P / μ / t)) * ell P + th (ell P / μ / t) * ell P) = ell := by funext P; ring
      rw [e] at this; have h' : μ = Ex n ell := rfl; linarith
    have e2 : Ex n (dW W) - gW' = Ex n fun P => (1 - th (ell P / μ / t)) * dW W P := by
      have := Ex_add n (fun P => (1 - th (ell P / μ / t)) * dW W P) (fun P => th (ell P / μ / t) * dW W P)
      have e : (fun P => (1 - th (ell P / μ / t)) * dW W P + th (ell P / μ / t) * dW W P) = dW W := by funext P; ring
      rw [e] at this; rw [this]; ring
    rw [e1, e2, ← Ex_mul]
    refine Ex_mono' fun P hP => ?_
    obtain ⟨v, hv, h6⟩ := ell_attain hP.1
    have h7 : h₀ * ell P ≤ dW W P := by rw [h6]; exact (hh v).trans (le_dN hP.1 (hW_inv hb) hv)
    have h8 : 0 ≤ 1 - th (ell P / μ / t) := by linarith [th_le (ell P / μ / t)]
    calc _ = (1 - th (ell P / μ / t)) * (h₀ * ell P) := by ring
      _ ≤ _ := by gcongr
  have htail : μ - gL ≤ tail t n * μ := by
    have e0 : tail t n * μ = Ex n (fun P => if (t : ℝ) * muF n < ell P then ell P else 0) := by unfold tail; rw [← hμ]; field_simp
    have e1 : μ = gL + Ex n fun P => (1 - th (ell P / μ / t)) * ell P := by
      have := Ex_add n (fun P => th (ell P / μ / t) * ell P) (fun P => (1 - th (ell P / μ / t)) * ell P)
      have e : (fun P => th (ell P / μ / t) * ell P + (1 - th (ell P / μ / t)) * ell P) = ell := by funext P; ring
      rw [e] at this; exact this
    have e2 : μ - gL = Ex n fun P => (1 - th (ell P / μ / t)) * ell P := by linarith
    rw [e0, e2]
    refine Ex_mono' fun P hP => ?_
    have hℓ := ell_pos hP.1
    split_ifs with h6
    · have := th_nn (ell P / μ / t); nlinarith
    · rw [th_one (by rw [div_div, div_le_one (by positivity)]; push Not at h6; linarith)]; simp
  -- numbers
  have gL0 : 0 ≤ gL := (Ex_bounds hn.one (φ := fun P => th (ell P / μ / t) * ell P) (b := 0) (B := n) fun P hP => ⟨mul_nonneg (th_nn _) (by linarith [ell_pos hP]), (mul_le_of_le_one_left (by linarith [ell_pos hP]) (th_le _)).trans (ell_card hP)⟩).1
  have gLμ : gL ≤ μ := by
    rw [hμ, hExμ]; exact Ex_mono' fun P hP => mul_le_of_le_one_left (by linarith [ell_pos hP.1]) (th_le _)
  have gWμ : gW' ≤ μ := by
    rw [hμ, hExμ]; exact Ex_mono' fun P hP => (mul_le_of_le_one_left (dW_le_ell hP.1 hb hW1').1 (th_le _)).trans (dW_le_ell hP.1 hb hW1').2
  obtain ⟨t1a, t1b⟩ := abs_le.1 t1
  obtain ⟨sWa, sWb⟩ := abs_le.1 sW
  obtain ⟨sLa, sLb⟩ := abs_le.1 sL
  set tl := tE n (fun P _ => ell P)
  set tn := tE n (fun _ _ => 1)
  set Q := μ * tE n (fun P o => G (DD μ ε (20 * t) p disc P o) * DD μ ε (20 * t) p disc P o)
  set E := Ex n (dW W)
  have q0 : 0 < ε * μ := by positivity
  have r3 : ε ≤ ε * μ := le_mul_of_one_le_right he0.le hμ1
  have r1 : tl ≤ 2 * μ := by nlinarith
  have r2 : 20 * ε * tl + 20 * ε * μ * tn ≤ 70 * ε * μ := by
    have a1 : 20 * ε * tl ≤ 20 * ε * (2 * μ) := by gcongr
    have a2 : 20 * ε * μ * tn ≤ 20 * ε * μ * (1 + 2 * (1 / 30)) := by gcongr; linarith
    nlinarith
  have r4 : gL - 72 * ε * μ ≤ Q := by
    have : ε * gL ≤ ε * μ := by gcongr
    linarith
  have r5 : (m - ε) * (gL - 72 * ε * μ) ≤ (m - ε) * Q := by gcongr; linarith
  have r6 : (m - ε) * Q ≤ gW' + 73 * ε * μ := by
    have : ε * gW' ≤ ε * μ := by gcongr
    linarith
  have r8 : m * gL - 73 * ε * μ ≤ (m - ε) * (gL - 72 * ε * μ) := by
    have : (m - ε) * (gL - 72 * ε * μ) = m * gL - ε * gL - m * (72 * ε * μ) + ε * (72 * ε * μ) := by ring
    rw [this]
    have a1 : m * (72 * ε * μ) ≤ 1 * (72 * ε * μ) := by gcongr
    have a2 : 0 ≤ ε * (72 * ε * μ) := by positivity
    have a3 : ε * gL ≤ ε * μ := by gcongr
    linarith
  have r9 : m * gL + h₀ * (μ - gL) - 146 * ε * μ ≤ E := by linarith
  have r10 : m * μ - (m - h₀) * (tail t n * μ) ≤ m * gL + h₀ * (μ - gL) := by
    have : (m - h₀) * (μ - gL) ≤ (m - h₀) * (tail t n * μ) := by gcongr
    linarith
  have r11 : 1000 * ε * μ ≤ ε' * μ := by gcongr
  nlinarith

/-! ### the smallest width -/

noncomputable def hmin (W : Set ℂ) : ℝ := ⨅ θ : ℝ, hW W (Complex.exp (θ * I))
theorem hmin_le {W : Set ℂ} (hb : IsBody W) (θ : ℝ) : hmin W ≤ hW W (Complex.exp (θ * I)) := ciInf_le ⟨0, by rintro _ ⟨θ, rfl⟩; exact hW_nonneg hb _⟩ θ
theorem le_hmin {W : Set ℂ} {c : ℝ} (h : ∀ θ : ℝ, -Real.pi < θ → θ ≤ Real.pi → c ≤ hW W (Complex.exp (θ * I))) : c ≤ hmin W := by
  refine le_ciInf fun θ => ?_
  have h1 := h (Complex.exp (θ * I)).arg (Complex.neg_pi_lt_arg _) (Complex.arg_le_pi _)
  have h2 := Complex.norm_mul_exp_arg_mul_I (Complex.exp (θ * I))
  rw [Complex.norm_exp_ofReal_mul_I, Complex.ofReal_one, one_mul] at h2
  rwa [h2] at h1

theorem hmin_hbar {W : Set ℂ} (hb : IsBody W) : hmin W ≤ hbar W := by
  have hpi := Real.pi_pos
  have h1 : ∫ θ in (0 : ℝ)..Real.pi / 4, hmin W ≤ ∫ θ in (0 : ℝ)..Real.pi / 4, hW W (Complex.exp (θ * I)) :=
    intervalIntegral.integral_mono_on (by positivity) (by simp) (((hW_cont hb).comp (by fun_prop)).intervalIntegrable _ _) fun θ _ => hmin_le hb θ
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
  unfold hbar
  calc hmin W = 4 / Real.pi * (Real.pi / 4 * hmin W) := by field_simp
    _ ≤ _ := by gcongr

/-- the area is at most that of the square of side `2 h_W(e)` -/
theorem area_sq {W : Set ℂ} (hb : IsBody W) (θ : ℝ) : area W ≤ 4 * hW W (Complex.exp (θ * I)) ^ 2 := by
  set e := Complex.exp (θ * I) with he
  set h := hW W e
  have hh : 0 ≤ h := hW_nonneg hb e
  have hen : ‖e‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hsub : W ⊆ (fun u : ℂ => conj e * u) ⁻¹' (Complex.measurableEquivRealProd ⁻¹' (Set.Icc (-h) h ×ˢ Set.Icc (-h) h)) := fun u hu => by
    have a1 := le_hW hb hu e; have a2 := le_hW hb (hb.neg hu) e
    have a3 := le_hW hb hu (I * e); have a4 := le_hW hb (hb.neg hu) (I * e)
    rw [hW_I hb] at a3 a4
    have e1 : (conj e * u).re = ip u e := by simp [ip]; ring
    have e2 : (conj e * u).im = ip u (I * e) := by simp [ip]; ring
    have n1 : ∀ z, ip (-u) z = -ip u z := fun z => by simp [ip]; ring
    rw [n1] at a2 a4
    simp only [Set.mem_preimage, Complex.measurableEquivRealProd_apply, Set.mem_prod, Set.mem_Icc, e1, e2]
    exact ⟨⟨by linarith, a1⟩, by linarith, a3⟩
  have hmp : MeasurePreserving (fun u : ℂ => conj e * u) volume volume := by
    have hm : conj e ∈ Submonoid.unitSphere ℂ := by simp [Submonoid.unitSphere, hen]
    exact (rotation ⟨_, hm⟩).measurePreserving
  have hms : MeasurableSet (Set.Icc (-h) h ×ˢ Set.Icc (-h) h : Set (ℝ × ℝ)) := measurableSet_Icc.prod measurableSet_Icc
  have hv : volume ((fun u : ℂ => conj e * u) ⁻¹' (Complex.measurableEquivRealProd ⁻¹' (Set.Icc (-h) h ×ˢ Set.Icc (-h) h))) = ENNReal.ofReal (4 * h ^ 2) := by
    rw [hmp.measure_preimage (Complex.measurableEquivRealProd.measurable hms).nullMeasurableSet, Complex.volume_preserving_equiv_real_prod.measure_preimage hms.nullMeasurableSet, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, ← ENNReal.ofReal_mul (by linarith)]
    congr 1; ring
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) ((measure_mono hsub).trans hv.le)

theorem hmin_area {W : Set ℂ} (hb : IsBody W) : Real.sqrt (area W) / 2 ≤ hmin W := le_hmin fun θ _ _ => by
  have h1 := area_sq hb θ
  have h2 := hW_nonneg hb (Complex.exp (θ * I))
  have : Real.sqrt (area W) ≤ 2 * hW W (Complex.exp (θ * I)) := Real.sqrt_le_iff.2 ⟨by linarith, by linarith⟩
  linarith

noncomputable def Lom (ω : ℝ) (W : Set ℂ) : ℝ := (1 - ω) * hbar W + ω * hmin W

theorem fnl_om {ω : ℝ} (h0 : 0 ≤ ω) (h1 : ω ≤ 1) : Fnl (Lom ω) where
  close := fun {W W₀ r r₀ η} hb hb₀ hr hr₀ hη h => by
    have a := fnl_hbar.close hb hb₀ hr hr₀ hη h
    have b : hmin W / r ≤ hmin W₀ / r₀ + η := by
      have : (hmin W / r - η) * r₀ ≤ hmin W₀ := le_hmin fun θ t1 t2 => by
        have h2 := (abs_le.1 (h θ t1 t2)).2
        have h3 : hmin W / r ≤ hW W (Complex.exp (θ * I)) / r := by gcongr; exact hmin_le hb θ
        rw [← le_div_iff₀ hr₀]; linarith
      rw [← le_div_iff₀ hr₀] at this; linarith
    unfold Lom
    have e1 : ((1 - ω) * hbar W + ω * hmin W) / r = (1 - ω) * (hbar W / r) + ω * (hmin W / r) := by ring
    have e2 : ((1 - ω) * hbar W₀ + ω * hmin W₀) / r₀ + η = (1 - ω) * (hbar W₀ / r₀ + η) + ω * (hmin W₀ / r₀ + η) := by ring
    rw [e1, e2]; gcongr
  low := fun {W r} hb hr h => by
    have a := fnl_hbar.low hb hr h
    have b : r / 4 ≤ hmin W := le_hmin fun θ _ _ => h θ
    unfold Lom
    have : r / 4 = (1 - ω) * (r / 4) + ω * (r / 4) := by ring
    rw [this]; gcongr
  scale := fun {W W' r} hb hb' hr h => by
    have a := fnl_hbar.scale hb hb' hr h
    have b : hmin W' = r * hmin W := by unfold hmin; simp only [h]; exact (Real.mul_iInf_of_nonneg hr _).symm
    unfold Lom; rw [a, b]; ring

/-! ### the tails -/

theorem tail_bd {n : ℕ} (hn : 1 ≤ n) (t : ℝ) : 0 ≤ tail t n ∧ tail t n ≤ 1 := by
  classical
  have hμ := (muF_ge hn).2
  unfold tail
  constructor
  · refine div_nonneg ?_ (by linarith)
    exact (Ex_bounds hn (φ := fun P => if t * muF n < ell P then ell P else 0) (b := 0) (B := n) fun P hP => by
      have := ell_pos hP; have := ell_card hP
      constructor <;> split_ifs <;> linarith [Nat.cast_nonneg (α := ℝ) n]).1
  · rw [div_le_one (by linarith)]
    refine Ex_mono' fun P hP => ?_
    split_ifs; exacts [le_rfl, by linarith [ell_pos hP.1]]
theorem tail_anti {n : ℕ} {t t' : ℝ} (hn : 1 ≤ n) (h : t ≤ t') : tail t' n ≤ tail t n := by
  classical
  have hμ := (muF_ge hn).2
  unfold tail; refine div_le_div_of_nonneg_right (Ex_mono' fun P hP => ?_) (by linarith)
  have h1 := ell_pos hP.1
  have h2 : t * muF n ≤ t' * muF n := by gcongr
  split_ifs <;> linarith

theorem bdd_tail (t : ℝ) : IsBoundedUnder (· ≤ ·) atTop (tail t) ∧ IsCoboundedUnder (· ≤ ·) atTop (tail t) := by
  have h1 : ∀ᶠ n in atTop, tail t n ≤ 1 := eventually_atTop.2 ⟨1, fun n hn => (tail_bd hn t).2⟩
  have h2 : ∀ᶠ n in atTop, 0 ≤ tail t n := eventually_atTop.2 ⟨1, fun n hn => (tail_bd hn t).1⟩
  exact ⟨⟨1, h1⟩, IsBoundedUnder.isCoboundedUnder_le ⟨0, h2⟩⟩

noncomputable def omg : ℝ := ⨅ t : ℝ, limsup (tail t) atTop
theorem ls_bd (t : ℝ) : 0 ≤ limsup (tail t) atTop ∧ limsup (tail t) atTop ≤ 1 := by
  obtain ⟨b1, b2⟩ := bdd_tail t
  exact ⟨le_limsup_of_frequently_le (Eventually.frequently (eventually_atTop.2 ⟨1, fun n hn => (tail_bd hn t).1⟩)) b1, limsup_le_of_le b2 (eventually_atTop.2 ⟨1, fun n hn => (tail_bd hn t).2⟩)⟩
theorem ls_anti : Antitone fun t : ℝ => limsup (tail t) atTop := fun t t' h =>
  limsup_le_limsup (eventually_atTop.2 ⟨1, fun n hn => tail_anti hn h⟩) (bdd_tail t').2 (bdd_tail t).1
theorem omg_lim : Tendsto (fun t => limsup (tail t) atTop) atTop (𝓝 omg) := tendsto_atTop_ciInf ls_anti ⟨0, by rintro _ ⟨t, rfl⟩; exact (ls_bd t).1⟩
theorem omg_bd : omg ∈ Set.Icc (0 : ℝ) 1 := ⟨le_ciInf fun t => (ls_bd t).1, (ciInf_le ⟨0, by rintro _ ⟨t, rfl⟩; exact (ls_bd t).1⟩ 0).trans (ls_bd 0).2⟩

/-- the bound with `ω` -/
theorem uh_mean (h : HypOne) : MeanL (Lom omg) := by
  obtain ⟨w0, w1⟩ := omg_bd
  refine mean_of_unitL (fnl_om w0 w1) fun W hb hW ε hε => ?_
  have hh1 := hmin_hbar hb
  have hW1' : ∀ u ∈ W, ‖u‖ ≤ 1 := fun u hu => hW.2 ⟨u, hu, rfl⟩
  have hm1 := hbar_le hb hW1'
  have hmin0 : 0 ≤ hmin W := le_hmin fun θ _ _ => hW_nonneg hb _
  -- a large `t`
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 (omg_lim.eventually_lt_const (show omg < omg + ε / 2 by linarith))
  obtain ⟨t, ht⟩ := exists_nat_ge (max t₀ 1)
  have ht1 : 1 ≤ t := by exact_mod_cast (le_max_right _ _).trans ht
  have h2 := ht₀ t ((le_max_left _ _).trans ht)
  have h3 := eventually_lt_of_limsup_lt h2 (bdd_tail t).1
  filter_upwards [uh_unit h hb hW hmin0 hh1 (fun v => by
    rw [polar_hW hb]; have := hmin_le hb v.arg; rw [mul_comm]; gcongr) ht1 (show 0 < ε / 2 by positivity), h3, eventually_ge_atTop 1] with n a1 a2 hn
  refine le_trans ?_ a1
  have hμ := (muF_ge hn).2
  refine mul_le_mul_of_nonneg_right ?_ (by linarith)
  unfold Lom
  have : (hbar W - hmin W) * tail t n ≤ (hbar W - hmin W) * (omg + ε / 2) := by gcongr
  nlinarith

theorem uh_statement : UHStatement := by
  have hpi := Real.pi_pos
  constructor
  · intro hU h
    -- `ω = 0`
    have hom : omg = 0 := by
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) omg_bd.1
      obtain ⟨t, ht⟩ := hU ε hε
      rw [zero_add]
      refine (ciInf_le ⟨0, by rintro _ ⟨t, rfl⟩; exact (ls_bd t).1⟩ t).trans ?_
      exact limsup_le_of_le (bdd_tail t).2 (eventually_atTop.2 ⟨1, fun n hn => ht n hn⟩)
    have h1 : MeanIso := fun W hb ε hε => by
      have := uh_mean h W hb ε hε
      unfold Lom at this; rw [hom] at this; simpa using this
    have h2 := mean_asymp h1
    exact ⟨mean_iso h1, h2, asymp_circ h2⟩
  · obtain ⟨w0, w1⟩ := omg_bd
    have hq1 : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 hpi
    refine ⟨omg, omg_bd, omg_lim, fun h => ?_, fun hlt => ?_⟩
    · set B := (1 - omg) / Real.sqrt Real.pi + omg / 2 with hB
      have hB0 : 0 ≤ B := add_nonneg (div_nonneg (by linarith) hq1.le) (by linarith)
      -- eventual lower bounds
      have key : ∀ ε, 0 < ε → ε ≤ 1 → ∀ᶠ n : ℕ in atTop, (1 - ε) ^ 2 * (B ^ 2 / 4) - 1 / n ≤ (ff n : ℝ) / (mu n ^ 2 * (Afree n : ℝ) ^ 2) := fun ε hε hε1 => by
        filter_upwards [unifL (fnl_om w0 w1) (uh_mean h) hε, eventually_ge_atTop 50] with n h1 hn
        have hmu := mu_ge (n := n) (by omega)
        have h2 : (1 - ε) ^ 2 * (B ^ 2 / 4) ≤ Psi n / mu n ^ 2 := by
          rw [le_div_iff₀ (by positivity)]
          refine le_csInf (quot_ne n) ?_
          rintro x ⟨W, hb, rfl⟩
          have ha := area_pos hb
          have h3 := h1 W hb
          have h4 : B * Real.sqrt (area W) ≤ Lom omg W := by
            unfold Lom
            have a1 := sqrt_area_le hb
            rw [Real.sqrt_div ha.le] at a1
            have a2 := hmin_area hb
            calc B * Real.sqrt (area W) = (1 - omg) * (Real.sqrt (area W) / Real.sqrt Real.pi) + omg * (Real.sqrt (area W) / 2) := by rw [hB]; ring
              _ ≤ _ := by gcongr
          have h5 : (1 - ε) * (mu n * (B * Real.sqrt (area W))) ≤ Ef n (dW W) := by
            have h0 : 0 ≤ 1 - ε := by linarith
            exact le_trans (by gcongr) h3
          have h6 := pow_le_pow_left₀ (mul_nonneg (by linarith) (by positivity)) h5 2
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt ha.le] at h6
          rw [le_div_iff₀ (by positivity)]; linarith
        linarith [(abs_le.1 (ratio_close hn)).1]
      have hup : ∀ᶠ n : ℕ in atTop, (ff n : ℝ) / (mu n ^ 2 * (Afree n : ℝ) ^ 2) ≤ 2 := by
        filter_upwards [eventually_ge_atTop 50] with n hn
        have hmu := mu_ge (n := n) (by omega)
        have u1 := (abs_le.1 (ratio_close hn)).2
        have u2 : Psi n / mu n ^ 2 ≤ 1 / (4 * Real.pi) := by rw [div_le_iff₀ (by positivity)]; refine (Psi_le n).trans (le_of_eq ?_); ring
        have u3 : 1 / (4 * Real.pi) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [Real.pi_gt_three]
        have u4 : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one (by exact_mod_cast (by omega : 0 < n))]; exact_mod_cast (by omega : 1 ≤ n)
        linarith
      have hcob : IsCoboundedUnder (· ≥ ·) atTop fun n : ℕ => (ff n : ℝ) / (mu n ^ 2 * (Afree n : ℝ) ^ 2) := IsBoundedUnder.isCoboundedUnder_ge ⟨2, hup⟩
      refine le_of_forall_pos_lt_add fun δ hδ => ?_
      -- choose `ε`
      set ε := min 1 (δ / (B ^ 2 + 1)) with hε
      have hε0 : 0 < ε := by positivity
      have hεb : ε * (B ^ 2 / 4) ≤ δ / 4 := by
        have : ε ≤ δ / (B ^ 2 + 1) := min_le_right _ _
        rw [le_div_iff₀ (by positivity)] at this; nlinarith
      have h7 : (1 / 4) * B ^ 2 - 3 * δ / 4 ≤ liminf (fun n : ℕ => (ff n : ℝ) / (mu n ^ 2 * (Afree n : ℝ) ^ 2)) atTop := by
        refine le_liminf_of_le hcob ?_
        filter_upwards [key ε hε0 (min_le_left _ _), tendsto_one_div_atTop_nhds_zero_nat.eventually_le_const (show 0 < δ / 4 by positivity)] with n h1 h2
        nlinarith [mul_nonneg (sq_nonneg ε) (show 0 ≤ B ^ 2 / 4 by positivity)]
      linarith
    · have h1 : Real.sqrt Real.pi < 2 := by
        rw [Real.sqrt_lt' (by norm_num)]; linarith [Real.pi_lt_four]
      have h2 : 1 / 2 < 1 / Real.sqrt Real.pi := by gcongr
      have h3 : 1 / 2 < (1 - omg) / Real.sqrt Real.pi + omg / 2 := by
        have : (1 - omg) * (1 / 2) < (1 - omg) * (1 / Real.sqrt Real.pi) := by gcongr
        have e : (1 - omg) / Real.sqrt Real.pi = (1 - omg) * (1 / Real.sqrt Real.pi) := by ring
        rw [e]; linarith
      nlinarith

end Fences.LS
#print axioms Fences.LS.uh_statement

import Fences.LsJ2

/-! The functional `Ẽ_n` and the averaged comparison of rotated bodies -/

namespace Fences.LS
open Filter Topology MeasureTheory Finset GS GE ComplexConjugate
open Complex (I)

/-- `Ẽ_n[f]` -/
noncomputable def tE (n : ℕ) (f : Finset Cell → Cell → ℝ) : ℝ := ∑' N, wn n N * Ex N (fun P => (∑ o ∈ P, f P o) / n)

/-- at most linear growth on the polyominoes -/
def Adm (f : Finset Cell → Cell → ℝ) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ N, ∀ P ∈ Fixed N, ∀ o ∈ P, |f P o| ≤ C * N

/-- the facts on the weights for a given `n` -/
structure Nice (n : ℕ) : Prop where
  one : 1 ≤ n
  nn : ∀ N, 0 ≤ wn n N
  sum : HasSum (wn n) 1
  mom : Summable fun N : ℕ => wn n N * (N : ℝ) ^ 3

theorem nice_ev : ∀ᶠ n in atTop, Nice n := by
  obtain ⟨n₁, h1, h⟩ := wn_sum
  obtain ⟨n₂, h2⟩ := far_sum 1 one_pos
  filter_upwards [eventually_ge_atTop (max n₁ n₂)] with n hn
  have a := (le_max_left _ _).trans hn; have b := (le_max_right _ _).trans hn
  exact ⟨by omega, (h n a).1, (h n a).2, (h2 n b).1⟩

variable {n : ℕ} {f g : Finset Cell → Cell → ℝ}

theorem ex_adm (hn : 1 ≤ n) {C : ℝ} (hC : 0 ≤ C) (h : ∀ N, ∀ P ∈ Fixed N, ∀ o ∈ P, |f P o| ≤ C * N) (N : ℕ) : |Ex N (fun P => (∑ o ∈ P, f P o) / n)| ≤ C * (N : ℝ) ^ 3 := by
  have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rcases Nat.eq_zero_or_pos N with h0 | h0
  · subst h0; rw [Ex_eq, a_zero]; simp
  have ha : (0 : ℝ) < a N := by exact_mod_cast a_pos h0
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast h0
  rw [Ex_eq, abs_div, abs_of_pos ha, div_le_iff₀ ha]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (C * (N : ℝ) ^ 3) fun P hP => ?_).trans (by rw [FA_card, nsmul_eq_mul]; linarith))
  have hP := mem_FA.1 hP
  rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < n)]
  refine (div_le_self (abs_nonneg _) hn0).trans ((abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (C * N) fun o ho => h N P hP o ho).trans ?_))
  rw [hP.1.1, nsmul_eq_mul]
  have : C * (N : ℝ) ^ 2 * 1 ≤ C * (N : ℝ) ^ 2 * N := by gcongr
  nlinarith

theorem tE_sum (hn : Nice n) (hf : Adm f) : Summable fun N => wn n N * Ex N (fun P => (∑ o ∈ P, f P o) / n) := by
  obtain ⟨C, hC, h⟩ := hf
  refine Summable.of_norm_bounded (hn.mom.mul_left C) fun N => ?_
  rw [norm_mul, Real.norm_of_nonneg (hn.nn N), Real.norm_eq_abs]
  have := mul_le_mul_of_nonneg_left (ex_adm hn.one hC h N) (hn.nn N); linarith

theorem Ex_add (N : ℕ) (f g : Finset Cell → ℝ) : Ex N (fun P => f P + g P) = Ex N f + Ex N g := by rw [Ex_eq, Ex_eq, Ex_eq, sum_add_distrib, add_div]
theorem Ex_mul (N : ℕ) (c : ℝ) (f : Finset Cell → ℝ) : Ex N (fun P => c * f P) = c * Ex N f := by rw [Ex_eq, Ex_eq, ← mul_sum, mul_div_assoc]
theorem Ex_mono' {N : ℕ} {f g : Finset Cell → ℝ} (h : ∀ P ∈ Fixed N, f P ≤ g P) : Ex N f ≤ Ex N g := by
  rw [Ex_eq, Ex_eq]; exact div_le_div_of_nonneg_right (sum_le_sum fun P hP => h P (mem_FA.1 hP)) (Nat.cast_nonneg _)

theorem Adm.add (hf : Adm f) (hg : Adm g) : Adm fun P o => f P o + g P o := by
  obtain ⟨C, hC, h⟩ := hf; obtain ⟨D, hD, h'⟩ := hg
  exact ⟨C + D, by positivity, fun N P hP o ho => (abs_add_le _ _).trans (by have := h N P hP o ho; have := h' N P hP o ho; linarith)⟩
theorem Adm.smul (hf : Adm f) (c : ℝ) : Adm fun P o => c * f P o := by
  obtain ⟨C, hC, h⟩ := hf
  exact ⟨|c| * C, by positivity, fun N P hP o ho => by rw [abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (h N P hP o ho) (abs_nonneg _)⟩
theorem Adm.of_bdd {B : ℝ} (h : ∀ N, ∀ P ∈ Fixed N, ∀ o ∈ P, |f P o| ≤ B) : Adm f := by
  refine ⟨max B 0, le_max_right _ _, fun N P hP o ho => (h N P hP o ho).trans ?_⟩
  have : 1 ≤ N := by rw [← hP.1.1]; exact card_pos.2 ⟨o, ho⟩
  exact (le_max_left _ _).trans (le_mul_of_one_le_right (le_max_right _ _) (by exact_mod_cast this))
theorem Adm.sum {ι : Type*} (S : Finset ι) (F : ι → Finset Cell → Cell → ℝ) (h : ∀ i ∈ S, Adm (F i)) : Adm fun P o => ∑ i ∈ S, F i P o := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, le_rfl, fun N P _ o _ => by simp⟩
  | insert a S ha ih => simp only [sum_insert ha]; exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

theorem tE_add (hn : Nice n) (hf : Adm f) (hg : Adm g) : tE n (fun P o => f P o + g P o) = tE n f + tE n g := by
  unfold tE; rw [← (tE_sum hn hf).tsum_add (tE_sum hn hg)]; refine tsum_congr fun N => ?_
  rw [← mul_add, ← Ex_add]; congr 2; funext P; rw [sum_add_distrib, add_div]
theorem tE_mul (n : ℕ) (c : ℝ) (f : Finset Cell → Cell → ℝ) : tE n (fun P o => c * f P o) = c * tE n f := by
  unfold tE; rw [← tsum_mul_left]; refine tsum_congr fun N => ?_
  rw [mul_left_comm, ← Ex_mul N c]; congr 2; funext P; rw [← mul_sum, mul_div_assoc]
theorem tE_mono (hn : Nice n) (hf : Adm f) (hg : Adm g) (h : ∀ N, ∀ P ∈ Fixed N, ∀ o ∈ P, f P o ≤ g P o) : tE n f ≤ tE n g := by
  refine (tE_sum hn hf).tsum_le_tsum (fun N => ?_) (tE_sum hn hg)
  refine mul_le_mul_of_nonneg_left (Ex_mono' fun P hP => ?_) (hn.nn N)
  exact div_le_div_of_nonneg_right (sum_le_sum fun o ho => h N P hP o ho) (Nat.cast_nonneg _)
theorem tE_fsum (hn : Nice n) {ι : Type*} (S : Finset ι) (F : ι → Finset Cell → Cell → ℝ) (h : ∀ i ∈ S, Adm (F i)) : tE n (fun P o => ∑ i ∈ S, F i P o) = ∑ i ∈ S, tE n (F i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [sum_empty]; have := tE_mul n 0 (fun _ _ => (0 : ℝ)); simpa using this
  | insert a S ha ih =>
    simp only [sum_insert ha]
    rw [tE_add hn (h a (mem_insert_self _ _)) (Adm.sum S F fun i hi => h i (mem_insert_of_mem hi)), ih fun i hi => h i (mem_insert_of_mem hi)]

/-- functions of the filled shape: `Ẽ_n` is close to `𝔼_n` -/
theorem tE_shape : ∀ δ > 0, ∀ᶠ n in atTop, ∀ φ : Set Cell → ℝ, (∀ S, 0 ≤ φ S) → (∀ N, ∀ P ∈ Fixed N, φ (fil P) ≤ (N : ℝ) ^ 2) →
    |tE n (fun P _ => φ (fil P)) - Ex n (fun P => φ (fil P))| ≤ δ * Ex n (fun P => φ (fil P)) + δ := by
  intro δ hδ
  obtain ⟨n₂, h⟩ := avg_c δ hδ
  exact eventually_atTop.2 ⟨n₂, h⟩

/-! ### observables -/

noncomputable def UU (T p : ℕ) : ℝ := (4 * Real.pi * (T : ℝ) ^ 2) ^ 2 * (4 * (T : ℝ)) ^ p
/-- `F(u,v) = G(v^{1/p}) min(u,U)^{1/p}` -/
noncomputable def FG (T p : ℕ) (G : ℝ → ℝ) (u v : ℝ) : ℝ := G (v ^ (1 / (p : ℝ))) * min u (UU T p) ^ (1 / (p : ℝ))

theorem FG_cb {T p : ℕ} (hp : 1 ≤ p) {G : ℝ → ℝ} (hG : Continuous G) (h0 : ∀ x, 0 ≤ G x) (h1 : ∀ x, G x ≤ 1) : CB (FG T p G) := by
  have hp0 : (0 : ℝ) < 1 / p := by positivity
  have hU : 0 ≤ UU T p := by unfold UU; positivity
  constructor
  · unfold FG
    refine ContinuousOn.mul (hG.comp_continuousOn (continuousOn_snd.rpow_const fun x _ => Or.inr hp0.le)) ?_
    exact ((continuous_fst.min continuous_const).continuousOn).rpow_const fun x _ => Or.inr hp0.le
  · refine ⟨UU T p ^ (1 / (p : ℝ)), fun u hu v hv => ?_⟩
    have h2 : 0 ≤ min u (UU T p) := le_min hu hU
    unfold FG; rw [abs_of_nonneg (mul_nonneg (h0 _) (Real.rpow_nonneg h2 _))]
    calc _ ≤ 1 * UU T p ^ (1 / (p : ℝ)) := by gcongr; exacts [h1 _, min_le_right _ _]
      _ = _ := one_mul _

variable {s η : ℝ} {T p : ℕ} {P : Finset Cell} {o : Cell}

theorem VV_UU (hT : 1 ≤ T) {W : Set ℂ} (hc : Continuous (hW W)) (hn : ∀ v, 0 ≤ hW W v) (h1 : ∀ v, hW W v ≤ ‖v‖) : VV s η T p W P o ≤ UU T p := by
  refine VV_up hT hc hn (by positivity) fun x y hx hy => (h1 _).trans ((norm_sub_le _ _).trans ?_)
  have hx' : ‖x‖ ≤ 2 * T := by by_contra h; exact hx (bh_supp hT (by rwa [mem_closedBall_zero_iff]))
  have hy' : ‖y‖ ≤ 2 * T := by by_contra h; exact hy (bh_supp hT (by rwa [mem_closedBall_zero_iff]))
  linarith
theorem FG_eq (hT : 1 ≤ T) (G : ℝ → ℝ) {W : Set ℂ} (hc : Continuous (hW W)) (hn : ∀ v, 0 ≤ hW W v) (h1 : ∀ v, hW W v ≤ ‖v‖) :
    FG T p G (VV s η T p W P o) (VV s η T p disc P o) = G (DD s η T p disc P o) * DD s η T p W P o := by
  unfold FG DD; rw [min_eq_left (VV_UU hT hc hn h1)]
theorem DD_le (hT : 1 ≤ T) {W : Set ℂ} (hc : Continuous (hW W)) (hn : ∀ v, 0 ≤ hW W v) (h1 : ∀ v, hW W v ≤ ‖v‖) : 0 ≤ DD s η T p W P o ∧ DD s η T p W P o ≤ UU T p ^ (1 / (p : ℝ)) :=
  ⟨Real.rpow_nonneg (VV_nn hn) _, Real.rpow_le_rpow (VV_nn hn) (VV_UU hT hc hn h1) (by positivity)⟩

/-- **the comparison**: the average over finitely many rotations -/
theorem engine {ε : ℝ} (hp : Par ε η T p) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ (J : Finset ℕ) (S : ℕ → ℝ) (G : ℕ → ℝ → ℝ), (∀ j ∈ J, 0 < S j) → (∀ j x, 0 ≤ G j x ∧ G j x ≤ 1) →
    ∀ (W : Set ℂ), IsBody W → (∀ u ∈ W, ‖u‖ ≤ 1) → ∀ (K : ℕ) (c : ℕ → ℂ), 1 ≤ K → (∀ k, ‖c k‖ = 1) → ∀ κ : ℝ, 0 ≤ κ → (∀ v : ℂ, K * κ * ‖v‖ ≤ ∑ k ∈ range K, hW (rot (c k) W) v) →
    κ * ∑ j ∈ J, S j * tE n (fun P o => G j (DD (S j) η T p disc P o) * DD (S j) η T p disc P o) - C * ∑ k ∈ range K, ∑ j ∈ J, S j * nG n (obs (S j) η T p (FG T p (G j)) W (c k)) ≤
      ∑ j ∈ J, S j * tE n (fun P o => G j (DD (S j) η T p disc P o) * DD (S j) η T p W P o) := by
  obtain ⟨C, n₁, h3, ha⟩ := avg_a
  have hT : 1 ≤ T := by have := hp.hT; omega
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  filter_upwards [nice_ev, eventually_ge_atTop n₁] with n hn hn1 J S G hS hG W hb hW1 K c hK hc κ hκ hmean
  have hK0 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hWn : ∀ v, hW W v ≤ ‖v‖ := fun v => hW_le hb fun u hu => (ip_leb u v).trans (mul_le_of_le_one_left (norm_nonneg _) (hW1 u hu))
  have hRc : ∀ k, Continuous (hW (rot (c k) W)) := fun k => rot_cont (hc k) hb
  have hRn : ∀ k v, 0 ≤ hW (rot (c k) W) v := fun k v => by rw [rot_hW (hc k)]; exact hW_nonneg hb _
  have hR1 : ∀ k v, hW (rot (c k) W) v ≤ ‖v‖ := fun k v => by rw [rot_hW (hc k)]; refine (hWn _).trans (le_of_eq ?_); rw [norm_mul, Complex.norm_conj, hc k, one_mul]
  set B := UU T p ^ (1 / (p : ℝ))
  have adm : ∀ (j : ℕ) (W' : Set ℂ), Continuous (hW W') → (∀ v, 0 ≤ hW W' v) → (∀ v, hW W' v ≤ ‖v‖) → Adm fun P o => G j (DD (S j) η T p disc P o) * DD (S j) η T p W' P o := fun j W' h1 h2 h3 =>
    Adm.of_bdd (B := B) fun N P _ o _ => by
      obtain ⟨d1, d2⟩ := DD_le (s := S j) (η := η) (p := p) (P := P) (o := o) hT h1 h2 h3
      obtain ⟨g1, g2⟩ := hG j (DD (S j) η T p disc P o)
      rw [abs_of_nonneg (mul_nonneg g1 d1)]
      calc _ ≤ 1 * B := by gcongr
        _ = B := one_mul B
  -- one rotation
  have one : ∀ j ∈ J, ∀ k, tE n (fun P o => G j (DD (S j) η T p disc P o) * DD (S j) η T p (rot (c k) W) P o) - max C 0 * nG n (obs (S j) η T p (FG T p (G j)) W (c k)) ≤ tE n (fun P o => G j (DD (S j) η T p disc P o) * DD (S j) η T p W P o) := fun j _ k => by
    have e : ∀ P o, obs (S j) η T p (FG T p (G j)) W (c k) P o = G j (DD (S j) η T p disc P o) * DD (S j) η T p W P o - G j (DD (S j) η T p disc P o) * DD (S j) η T p (rot (c k) W) P o := fun P o => by
      unfold obs; rw [FG_eq hT _ (hW_cont hb) (hW_nonneg hb) hWn]
      have := FG_eq (s := S j) (η := η) (p := p) (P := P) (o := o) hT (G j) (hRc k) (hRn k) (hR1 k)
      unfold rot at this ⊢; rw [this]
    have a1 := adm j W (hW_cont hb) (hW_nonneg hb) hWn
    have a2 := adm j _ (hRc k) (hRn k) (hR1 k)
    have hbd : ∃ B' : ℝ, ∀ P o, |obs (S j) η T p (FG T p (G j)) W (c k) P o| ≤ B' := ⟨B + B, fun P o => by
      rw [e]
      obtain ⟨d1, d2⟩ := DD_le (s := S j) (η := η) (p := p) (P := P) (o := o) hT (hW_cont hb) (hW_nonneg hb) hWn
      obtain ⟨d3, d4⟩ := DD_le (s := S j) (η := η) (p := p) (P := P) (o := o) hT (hRc k) (hRn k) (hR1 k)
      obtain ⟨g1, g2⟩ := hG j (DD (S j) η T p disc P o)
      have x1 : G j (DD (S j) η T p disc P o) * DD (S j) η T p W P o ≤ 1 * B := by gcongr
      have x2 : G j (DD (S j) η T p disc P o) * DD (S j) η T p (rot (c k) W) P o ≤ 1 * B := by gcongr
      have x3 := mul_nonneg g1 d1; have x4 := mul_nonneg g1 d3
      rw [abs_le]; constructor <;> linarith⟩
    have h4 := (ha n hn1).2 _ hbd
    have h5 : tE n (obs (S j) η T p (FG T p (G j)) W (c k)) = tE n (fun P o => G j (DD (S j) η T p disc P o) * DD (S j) η T p W P o) - tE n (fun P o => G j (DD (S j) η T p disc P o) * DD (S j) η T p (rot (c k) W) P o) := by
      have e2 : obs (S j) η T p (FG T p (G j)) W (c k) = fun P o => G j (DD (S j) η T p disc P o) * DD (S j) η T p W P o + (-1) * (G j (DD (S j) η T p disc P o) * DD (S j) η T p (rot (c k) W) P o) := by funext P o; rw [e]; ring
      rw [e2, tE_add hn a1 (a2.smul _), tE_mul]; ring
    have hG0 : 0 ≤ nG n (obs (S j) η T p (FG T p (G j)) W (c k)) := by
      unfold nG
      have h6 : 0 ≤ 1 / kn n := by unfold kn; exact div_nonneg zero_le_one (div_nonneg (Real.sqrt_nonneg _) (pow_nonneg (Real.log_nonneg (by exact_mod_cast hn.one)) _))
      exact div_nonneg (intervalIntegral.integral_nonneg (by linarith) fun _ _ => norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (bb_nonneg n))
    have h7 := (abs_le.1 (show |tE n (obs (S j) η T p (FG T p (G j)) W (c k))| ≤ _ from h4)).1
    rw [h5] at h7
    have h8 : C * nG n (obs (S j) η T p (FG T p (G j)) W (c k)) ≤ max C 0 * nG n (obs (S j) η T p (FG T p (G j)) W (c k)) := by gcongr; exact le_max_left _ _
    linarith
  -- Minkowski, scale by scale
  have mk : ∀ j ∈ J, K * κ * tE n (fun P o => G j (DD (S j) η T p disc P o) * DD (S j) η T p disc P o) ≤ ∑ k ∈ range K, tE n (fun P o => G j (DD (S j) η T p disc P o) * DD (S j) η T p (rot (c k) W) P o) := fun j _ => by
    have hd1 : ∀ v, hW disc v ≤ ‖v‖ := fun v => (disc_hW v).le
    rw [← tE_mul, ← tE_fsum hn _ _ fun k _ => adm j _ (hRc k) (hRn k) (hR1 k)]
    refine tE_mono hn ((adm j disc disc_cont disc_nn hd1).smul _) (Adm.sum _ _ fun k _ => adm j _ (hRc k) (hRn k) (hR1 k)) fun N P _ o _ => ?_
    have h9 := D_mink (s := S j) (η := η) (P := P) (o := o) hT hp.hp (fun k => rot (c k) W) (fun k _ => hRc k) (fun k _ => hRn k) (show 0 ≤ (K : ℝ) * κ by positivity) hmean
    rw [← mul_sum]
    have := mul_le_mul_of_nonneg_left h9 (hG j (DD (S j) η T p disc P o)).1; linarith
  -- summation
  have fin : ∀ j ∈ J, K * κ * tE n (fun P o => G j (DD (S j) η T p disc P o) * DD (S j) η T p disc P o) - max C 0 * ∑ k ∈ range K, nG n (obs (S j) η T p (FG T p (G j)) W (c k)) ≤ K * tE n (fun P o => G j (DD (S j) η T p disc P o) * DD (S j) η T p W P o) := fun j hj => by
    have h10 := sum_le_sum fun k (_ : k ∈ range K) => one j hj k
    rw [sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul] at h10
    have := mk j hj; linarith
  have h11 := sum_le_sum fun j (hj : j ∈ J) => mul_le_mul_of_nonneg_left (fin j hj) (hS j hj).le
  have e1 : ∑ j ∈ J, S j * (K * κ * tE n (fun P o => G j (DD (S j) η T p disc P o) * DD (S j) η T p disc P o) - max C 0 * ∑ k ∈ range K, nG n (obs (S j) η T p (FG T p (G j)) W (c k))) =
      K * (κ * ∑ j ∈ J, S j * tE n (fun P o => G j (DD (S j) η T p disc P o) * DD (S j) η T p disc P o)) - max C 0 * ∑ k ∈ range K, ∑ j ∈ J, S j * nG n (obs (S j) η T p (FG T p (G j)) W (c k)) := by
    rw [sum_comm, mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sub, mul_left_comm (S j) (max C 0), mul_sum (range K) _ (S j)]; ring
  have e2 : ∑ j ∈ J, S j * (K * tE n (fun P o => G j (DD (S j) η T p disc P o) * DD (S j) η T p W P o)) = K * ∑ j ∈ J, S j * tE n (fun P o => G j (DD (S j) η T p disc P o) * DD (S j) η T p W P o) := by
    rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
  rw [e1, e2] at h11
  set E := ∑ k ∈ range K, ∑ j ∈ J, S j * nG n (obs (S j) η T p (FG T p (G j)) W (c k))
  have hE0 : 0 ≤ E := sum_nonneg fun k _ => sum_nonneg fun j hj => mul_nonneg (hS j hj).le (by
    unfold nG
    have h6 : 0 ≤ 1 / kn n := by unfold kn; exact div_nonneg zero_le_one (div_nonneg (Real.sqrt_nonneg _) (pow_nonneg (Real.log_nonneg (by exact_mod_cast hn.one)) _))
    exact div_nonneg (intervalIntegral.integral_nonneg (by linarith) fun _ _ => norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (bb_nonneg n)))
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  have h12 : max C 0 * E ≤ K * (max C 0 * E) := le_mul_of_one_le_left (by positivity) hK0
  refine le_of_mul_le_mul_left (a := (K : ℝ)) ?_ (by linarith)
  linarith

end Fences.LS

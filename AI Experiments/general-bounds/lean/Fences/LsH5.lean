import Fences.LsH4

/-! [Corollary 21.7] -/

namespace Fences.LS
open Filter Topology MeasureTheory Finset GS GE
open Complex (I)

/-- `x` and `y` differ by a factor of at most `ρ` -/
def Cls (ρ x y : ℝ) : Prop := x ≤ ρ * y ∧ y ≤ ρ * x
theorem Cls.symm {ρ x y : ℝ} (h : Cls ρ x y) : Cls ρ y x := ⟨h.2, h.1⟩
theorem Cls.mono {ρ ρ' x y : ℝ} (h : Cls ρ x y) (hx : 0 ≤ x) (hy : 0 ≤ y) (hr : ρ ≤ ρ') : Cls ρ' x y := ⟨h.1.trans (by gcongr), h.2.trans (by gcongr)⟩
theorem Cls.trans {ρ ρ' x y z : ℝ} (h : Cls ρ x y) (h' : Cls ρ' y z) (hr : 0 ≤ ρ) (hr' : 0 ≤ ρ') : Cls (ρ * ρ') x z :=
  ⟨h.1.trans (by rw [mul_assoc]; gcongr; exact h'.1), h'.2.trans (by rw [mul_comm ρ, mul_assoc]; gcongr; exact h.2)⟩
theorem Cls.ratio {ε x y : ℝ} (h : Cls (1 + ε) x y) (hy : 0 < y) (hε : 0 ≤ ε) : |x / y - 1| ≤ ε := by
  have h1 : x / y ≤ 1 + ε := by rw [div_le_iff₀ hy]; exact h.1
  have h2 : 1 ≤ (1 + ε) * (x / y) := by rw [mul_div_assoc', le_div_iff₀ hy]; linarith [h.2]
  rw [abs_le]; constructor
  · by_contra hc; push Not at hc; nlinarith
  · linarith

theorem dW_bounds {W : Set ℂ} (hb : IsBody W) {r : ℝ} (hr : 0 < r) (h1 : ∀ u ∈ W, ‖u‖ ≤ r) (h2 : ∀ θ : ℝ, r / 4 ≤ hW W (Complex.exp (θ * I))) {n : ℕ} {P : Finset Cell} (hP : IsPolyomino n P) :
    r / 4 ≤ dW W P ∧ dW W P ≤ 2 * r * n := by
  constructor
  · obtain ⟨v, hv, h⟩ := ell_attain hP
    refine le_trans ?_ (le_dN hP (hW_inv hb) hv)
    rw [polar_hW hb, ← h]
    have h3 := ell_pos hP; have h4 := h2 v.arg
    nlinarith
  · obtain ⟨v, hv, h⟩ := dN_attain hP (hW_inv hb)
    rw [dW_eq, h]
    have h3 : hW W v ≤ r * ‖v‖ := hW_le hb fun u hu => (ip_leb u v).trans (by gcongr; exact h1 u hu)
    have h4 := ell_ge hP hv
    have h5 := GS.ell_le hP.2
    have h6 : (width P : ℝ) ≤ n := by have := width_le P; rw [hP.1] at this; exact_mod_cast this
    have h7 : (height P : ℝ) ≤ n := by have := height_le P; rw [hP.1] at this; exact_mod_cast this
    calc _ ≤ r * ‖v‖ := h3
      _ ≤ r * (n + n) := by gcongr; linarith
      _ = _ := by ring

theorem Ex_bounds {n : ℕ} (hn : 1 ≤ n) {φ : Finset Cell → ℝ} {b B : ℝ} (h : ∀ P, IsPolyomino n P → b ≤ φ P ∧ φ P ≤ B) : b ≤ Ex n φ ∧ Ex n φ ≤ B := by
  have ha : (0 : ℝ) < a n := by exact_mod_cast a_pos hn
  rw [Ex_eq, le_div_iff₀ ha, div_le_iff₀ ha]
  have h1 := card_nsmul_le_sum (FA n) φ b fun P hP => (h P (mem_FA.1 hP).1).1
  have h2 := sum_le_card_nsmul (FA n) φ B fun P hP => (h P (mem_FA.1 hP).1).2
  rw [FA_card, nsmul_eq_mul] at h1 h2
  constructor <;> linarith
theorem Ef_bounds {n : ℕ} (hn : 1 ≤ n) {φ : Finset Cell → ℝ} {b B : ℝ} (h : ∀ P, IsPolyomino n P → b ≤ φ P ∧ φ P ≤ B) : b ≤ Ef n φ ∧ Ef n φ ≤ B := by
  have ha : (0 : ℝ) < (freeSys n).card := by exact_mod_cast Afree_pos hn
  unfold Ef; rw [le_div_iff₀ ha, div_le_iff₀ ha]
  have h1 := card_nsmul_le_sum (freeSys n) φ b fun P hP => (h P (fs_poly hP)).1
  have h2 := sum_le_card_nsmul (freeSys n) φ B fun P hP => (h P (fs_poly hP)).2
  rw [nsmul_eq_mul] at h1 h2
  constructor <;> linarith

/-- the means over free and over fixed polyominoes are close -/
theorem free_fixed {n : ℕ} (hn : 1 ≤ n) (hs : 144 * n * Pr n Smt ≤ 1) {W : Set ℂ} (hb : IsBody W) : Cls (1 + 288 * n * Pr n Smt) (Ef n (dW W)) (Ex n (dW W)) := by
  obtain ⟨r, hr, h1, h2⟩ := rmax hb
  have ha : (0 : ℝ) < a n := by exact_mod_cast a_pos hn
  have hA : (0 : ℝ) < Afree n := by exact_mod_cast Afree_pos hn
  have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hB := fun P (hP : IsPolyomino n P) => dW_bounds hb hr h1 h2 hP
  have e1 := free_close hn (ψ := dW W) (fun P Q hP h => dN_congr h hP (hW_inv hb)) (B := 2 * r * n) fun P hP => ⟨by linarith [(hB P hP).1], (hB P hP).2⟩
  have e2 := free_close hn (ψ := fun _ => 1) (fun _ _ _ _ => rfl) (B := 1) fun _ _ => ⟨zero_le_one, le_rfl⟩
  have x1 : Ex n (fun _ => (1 : ℝ)) = 1 := by rw [Ex_eq, sum_const, FA_card, nsmul_eq_mul, mul_one, div_self ha.ne']
  have x2 : Ef n (fun _ => (1 : ℝ)) = 1 := by unfold Ef; rw [sum_const, nsmul_eq_mul, mul_one]; exact div_self (by exact_mod_cast (Afree_pos hn).ne')
  rw [x1, x2, mul_one, mul_one, mul_one] at e2
  have hE := (Ex_bounds hn hB).1
  set E := Ex n (dW W); set E' := Ef n (dW W); set s := Pr n Smt
  have hs0 : 0 ≤ s := Pr_nonneg _ _
  have hE0 : 0 < E := by linarith
  have hE' : 0 < E' := by linarith [(Ef_bounds hn hB).1]
  rw [abs_le] at e1 e2
  set α : ℝ := (a n : ℝ); set β : ℝ := (Afree n : ℝ)
  have k1 : 8 * (2 * r * n) * (α * s) ≤ 64 * (n * s) * (α * E) := by
    have : r * (α * (n * s)) ≤ 4 * E * (α * (n * s)) := by gcongr; linarith
    nlinarith
  have k2 : 8 * (α * s) ≤ 8 * (n * s) * α := by have : α * s ≤ n * (α * s) := le_mul_of_one_le_left (by positivity) hn0
                                                nlinarith
  set y := n * s
  have hy0 : 0 ≤ y := by positivity
  have hy1 : 144 * y ≤ 1 := by simp only [y]; linarith
  have g1 : α * (1 - 8 * y) ≤ 8 * β := by nlinarith [e2.2]
  have g2 : 8 * β ≤ α * (1 + 8 * y) := by nlinarith [e2.1]
  have g3 : 8 * β * E' ≤ α * E * (1 + 64 * y) := by nlinarith [e1.1]
  have g4 : α * E * (1 - 64 * y) ≤ 8 * β * E' := by nlinarith [e1.2]
  have e : 288 * (n : ℝ) * s = 288 * y := by simp only [y]; ring
  unfold Cls; rw [e]
  constructor
  · have h3 : α * (1 - 8 * y) * E' ≤ α * E * (1 + 64 * y) := (mul_le_mul_of_nonneg_right g1 hE'.le).trans g3
    have h4 : (1 - 8 * y) * E' ≤ E * (1 + 64 * y) := by refine le_of_mul_le_mul_left (a := α) ?_ ha; linarith
    have h5 : 1 + 64 * y ≤ (1 + 288 * y) * (1 - 8 * y) := by nlinarith
    have h6 : E * (1 + 64 * y) ≤ E * ((1 + 288 * y) * (1 - 8 * y)) := by gcongr
    refine le_of_mul_le_mul_left (a := 1 - 8 * y) ?_ (by linarith); linarith
  · have h3 : α * E * (1 - 64 * y) ≤ α * (1 + 8 * y) * E' := g4.trans (mul_le_mul_of_nonneg_right g2 hE'.le)
    have h4 : E * (1 - 64 * y) ≤ (1 + 8 * y) * E' := by refine le_of_mul_le_mul_left (a := α) ?_ ha; linarith
    have h5 : 1 + 8 * y ≤ (1 + 288 * y) * (1 - 64 * y) := by nlinarith
    have h6 : (1 + 8 * y) * E' ≤ ((1 + 288 * y) * (1 - 64 * y)) * E' := by gcongr
    refine le_of_mul_le_mul_left (a := 1 - 64 * y) ?_ (by linarith); linarith

theorem smt_lim : Tendsto (fun n : ℕ => (n : ℝ) * Pr n Smt) atTop (𝓝 0) := by
  obtain ⟨c, hc, C, h⟩ := symm_statement
  have hC : 0 ≤ C := by have := (Pr_nonneg 0 _).trans (h 0); simpa using this
  refine squeeze_zero' (Eventually.of_forall fun n => mul_nonneg (Nat.cast_nonneg _) (Pr_nonneg _ _)) ?_ ((tendsto_one_div_atTop_nhds_zero_nat.const_mul (C * (2 / c ^ 2))).trans (by rw [mul_zero]))
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := sq_exp hc n
  have h2 : Pr n Smt ≤ C * Real.exp (-(c * n)) := by have := h n; rw [neg_mul] at this; exact this
  rw [mul_one_div, le_div_iff₀ hn0]
  calc (n : ℝ) * Pr n Smt * n ≤ n * (C * Real.exp (-(c * n))) * n := by gcongr
    _ = C * (n ^ 2 * Real.exp (-(c * n))) := by ring
    _ ≤ _ := by gcongr

theorem reg_main {k : ℕ → ℕ} (hk : Tendsto (fun n => (k n : ℝ) * Real.log n / Real.sqrt n) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, 1 ≤ n ∧ ∀ W, IsBody W → Cls (1 + ε) (Ex (n + k n) (dW W)) (Ex n (dW W)) ∧ Cls (1 + ε) (Ef (n + k n) (dW W)) (Ef n (dW W)) := by
  obtain ⟨C, hC, n₁, hn₁, hsh⟩ := shape_mean
  -- the errors
  have l1 : Tendsto (fun n => Real.exp (C * k n * Real.log n / Real.sqrt n) + 16 * (n * Real.exp (-(Real.log n) ^ 2))) atTop (𝓝 1) := by
    have a1 : Tendsto (fun n => Real.exp (C * k n * Real.log n / Real.sqrt n)) atTop (𝓝 1) := by
      have := (hk.const_mul C); rw [mul_zero] at this
      have := (Real.continuous_exp.tendsto _).comp this; rw [Real.exp_zero] at this
      refine this.congr fun n => ?_; simp only [Function.comp]; congr 1; ring
    have a2 : Tendsto (fun n : ℕ => (n : ℝ) * Real.exp (-(Real.log n) ^ 2)) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ tendsto_one_div_atTop_nhds_zero_nat
      have e1 : ∀ᶠ n : ℕ in atTop, 2 ≤ Real.log n := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
      filter_upwards [e1, eventually_ge_atTop 1] with n h1 h2
      have hn0 : (0 : ℝ) < n := by exact_mod_cast h2
      have h3 : Real.exp (-(Real.log n) ^ 2) ≤ Real.exp (-(2 * Real.log n)) := Real.exp_le_exp.2 (by nlinarith)
      have h4 : Real.exp (-(2 * Real.log n)) = 1 / (n : ℝ) ^ 2 := by rw [Real.exp_neg, show 2 * Real.log n = Real.log n + Real.log n by ring, Real.exp_add, Real.exp_log hn0]; ring
      calc (n : ℝ) * Real.exp (-(Real.log n) ^ 2) ≤ n * (1 / (n : ℝ) ^ 2) := by gcongr; rw [← h4]; exact h3
        _ = _ := by field_simp
    have := a1.add (a2.const_mul 16); rwa [mul_zero, add_zero] at this
  set δ := min (ε / 7) 1 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hδe : 7 * δ ≤ ε := by have : δ ≤ ε / 7 := min_le_left _ _
                             linarith
  have hcube : (1 + δ) * (1 + δ) * (1 + δ) ≤ 1 + ε := by nlinarith [mul_pos hδ0 hδ0]
  have l2 : ∀ᶠ m : ℕ in atTop, (m : ℝ) * Pr m Smt ≤ δ / 288 := smt_lim.eventually_le_const (by positivity)
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 l2
  filter_upwards [l1.eventually_le_const (show 1 < 1 + δ by linarith), hk.eventually_le_const (show (0 : ℝ) < 1 by norm_num), eventually_ge_atTop (max n₁ (m₀ + 3)), log_sq_small 1 one_pos] with n h1 h2 h3 h4
  have hn3 : 3 ≤ n := by have := (le_max_right _ _).trans h3; omega
  have hn1 : 1 ≤ n := by omega
  have hnn : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have hl1 : 1 ≤ Real.log n := by rw [Real.le_log_iff_exp_le (by linarith)]; have := Real.exp_one_lt_d9; linarith
  have hq0 : 0 < Real.sqrt n := Real.sqrt_pos.2 (by linarith)
  have hkk : (k n : ℝ) ≤ Real.sqrt n / Real.log n := by rw [div_le_one hq0] at h2; rw [le_div_iff₀ (by linarith)]; exact h2
  have hkn : k n ≤ n := by
    have : (k n : ℝ) ≤ n := by
      refine hkk.trans ((div_le_self hq0.le hl1).trans ?_)
      have : 1 ≤ Real.sqrt n := Real.one_le_sqrt.2 (by linarith)
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ n by linarith)]
    exact_mod_cast this
  refine ⟨hn1, fun W hb => ?_⟩
  obtain ⟨r, hr, r1, r2⟩ := rmax hb
  have hB : ∀ m, m ≤ 2 * n → ∀ P, IsPolyomino m P → r / 4 ≤ dW W P ∧ dW W P ≤ 4 * r * n := fun m hm P hP => by
    obtain ⟨b1, b2⟩ := dW_bounds hb hr r1 r2 hP
    refine ⟨b1, b2.trans ?_⟩
    have : (m : ℝ) ≤ 2 * n := by exact_mod_cast hm
    nlinarith
  have hfil : ∀ P, dW W P = dF (hW W) (fil P) := fun P => dN_fil _ P
  have hsh1 := hsh n ((le_max_left _ _).trans h3) (k n) hkk (dF (hW W)) (4 * r * n) (by positivity)
    (fun P hP => by rw [← hfil]; have := hB n (by omega) P (mem_FA.1 hP).1; exact ⟨by linarith [this.1], this.2⟩)
    (fun P hP => by rw [← hfil]; have := hB (n + k n) (by omega) P (mem_FA.1 hP).1; exact ⟨by linarith [this.1], this.2⟩)
  simp only [← hfil] at hsh1
  have E1 := (Ex_bounds hn1 (hB n (by omega))).1
  have E2 := (Ex_bounds (show 1 ≤ n + k n by omega) (hB (n + k n) (by omega))).1
  set θ := Real.exp (-(Real.log n) ^ 2)
  have hθ : 0 < θ := Real.exp_pos _
  have cx : Cls (1 + δ) (Ex (n + k n) (dW W)) (Ex n (dW W)) := by
    have aux : ∀ x y : ℝ, r / 4 ≤ x → y ≤ Real.exp (C * k n * Real.log n / Real.sqrt n) * x + 4 * r * n * θ → y ≤ (1 + δ) * x := fun x y hx hy => by
      have h5 : 4 * r * n * θ ≤ 16 * (n * θ) * x := by
        have : (n * θ) * (r / 4) ≤ (n * θ) * x := by gcongr
        nlinarith
      have h6 : (Real.exp (C * k n * Real.log n / Real.sqrt n) + 16 * (n * θ)) * x ≤ (1 + δ) * x := by gcongr; linarith
      nlinarith
    exact ⟨aux _ _ E1 hsh1.1, aux _ _ E2 hsh1.2⟩
  have cf : ∀ m, m₀ ≤ m → 1 ≤ m → m ≤ 2 * n → Cls (1 + δ) (Ef m (dW W)) (Ex m (dW W)) := fun m hm hm1 hm2 => by
    have h5 := hm₀ m hm
    refine (free_fixed hm1 (by linarith) hb).mono ?_ ?_ (by linarith)
    · linarith [(Ef_bounds hm1 (hB m hm2)).1]
    · linarith [(Ex_bounds hm1 (hB m hm2)).1]
  have hm : m₀ ≤ n := by have := (le_max_right _ _).trans h3; omega
  have p1 : 0 ≤ Ex (n + k n) (dW W) := by linarith
  have p2 : 0 ≤ Ex n (dW W) := by linarith
  refine ⟨cx.mono p1 p2 (by linarith), ?_⟩
  have := ((cf (n + k n) (by omega) (by omega) (by omega)).trans cx (by linarith) (by linarith)).trans (cf n hm hn1 (by omega)).symm (by positivity) (by linarith)
  refine this.mono ?_ ?_ hcube
  · linarith [(Ef_bounds (show 1 ≤ n + k n by omega) (hB (n + k n) (by omega))).1]
  · linarith [(Ef_bounds hn1 (hB n (by omega))).1]

theorem lim_of_cls {f : ℕ → ℝ} (h : ∀ ε > 0, ∀ᶠ n in atTop, |f n - 1| ≤ ε) : Tendsto f atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  exact (h (ε / 2) (by positivity)).mono fun n hn => by rw [Real.dist_eq]; linarith

theorem Psi_pos {n : ℕ} (hn : 1 ≤ n) : 1 / (64 * Real.pi) ≤ Psi n := by
  have hpi := Real.pi_pos
  refine le_csInf (quot_ne n) ?_
  rintro x ⟨W, hb, rfl⟩
  obtain ⟨r, hr, r1, r2⟩ := rmax hb
  have h1 := (Ef_bounds hn fun P hP => dW_bounds hb hr r1 r2 hP).1
  have ha := area_pos hb
  have h2 : area W ≤ Real.pi * r ^ 2 := by
    have : W ⊆ Metric.closedBall 0 r := fun u hu => by rw [mem_closedBall_zero_iff]; exact r1 u hu
    have h3 : area W ≤ area (Metric.closedBall (0 : ℂ) r) := ENNReal.toReal_mono measure_closedBall_lt_top.ne (measure_mono this)
    refine h3.trans (le_of_eq ?_)
    unfold area; rw [Complex.volume_closedBall]; simp [ENNReal.toReal_mul, ENNReal.toReal_ofReal hr.le]; ring
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h4 : (r / 4) ^ 2 ≤ Ef n (dW W) ^ 2 := by gcongr
  nlinarith

theorem regular_statement : RegularStatement := by
  intro k hk
  have hpi := Real.pi_pos
  have hPsi : ∀ ε > 0, ∀ᶠ n in atTop, |Psi (n + k n) / Psi n - 1| ≤ ε := fun ε hε => by
    set δ := min (ε / 3) 1 with hδ
    have hδ0 : 0 < δ := by positivity
    have hδ1 : δ ≤ 1 := min_le_right _ _
    have hδe : 3 * δ ≤ ε := by have : δ ≤ ε / 3 := min_le_left _ _
                               linarith
    filter_upwards [reg_main hk hδ0] with n ⟨hn, h⟩
    have key : ∀ m m' : ℕ, (∀ W, IsBody W → Ef m (dW W) ≤ (1 + δ) * Ef m' (dW W)) → (∀ W, IsBody W → 0 ≤ Ef m (dW W)) → Psi m ≤ (1 + ε) * Psi m' := fun m m' h1 h0 => by
      have h2 : Psi m / (1 + δ) ^ 2 ≤ Psi m' := by
        refine le_csInf (quot_ne m') ?_
        rintro x ⟨W, hb, rfl⟩
        have ha := area_pos hb
        rw [div_le_iff₀ (by positivity)]
        refine (csInf_le (quot_bdd _) ⟨W, hb, rfl⟩).trans ?_
        rw [div_mul_eq_mul_div, ← mul_pow, mul_comm]
        gcongr
        · exact h0 W hb
        · rw [mul_comm]; exact h1 W hb
      rw [div_le_iff₀ (by positivity)] at h2
      have h3 : 0 ≤ Psi m' := le_csInf (quot_ne m') (by rintro x ⟨W, hb, rfl⟩; have := area_pos hb; positivity)
      have h5 : (1 + δ) ^ 2 ≤ 1 + ε := by nlinarith
      have := mul_le_mul_of_nonneg_left h5 h3
      linarith
    have nn : ∀ m, 1 ≤ m → ∀ W, IsBody W → 0 ≤ Ef m (dW W) := fun m hm W hb => by
      obtain ⟨r, hr, r1, r2⟩ := rmax hb
      linarith [(Ef_bounds hm fun P hP => dW_bounds hb hr r1 r2 hP).1]
    have hp : 0 < Psi n := lt_of_lt_of_le (by positivity) (Psi_pos hn)
    exact Cls.ratio ⟨key _ _ (fun W hb => (h W hb).2.1) (nn _ (by omega)), key _ _ (fun W hb => (h W hb).2.2) (nn _ hn)⟩ hp hε.le
  refine ⟨fun ε hε => ?_, ?_, lim_of_cls hPsi, ?_⟩
  · filter_upwards [reg_main hk hε] with n ⟨hn, h⟩ W hb
    obtain ⟨r, hr, r1, r2⟩ := rmax hb
    have b := fun P (hP : IsPolyomino n P) => dW_bounds hb hr r1 r2 hP
    exact ⟨(h W hb).1.ratio (by linarith [(Ex_bounds hn b).1]) hε.le, (h W hb).2.ratio (by linarith [(Ef_bounds hn b).1]) hε.le⟩
  · refine lim_of_cls fun ε hε => ?_
    filter_upwards [reg_main hk hε] with n ⟨hn, h⟩
    have h1 := (h disc disc_body).2
    rw [show dW disc = ell from funext dW_disc] at h1
    exact h1.ratio (by have := mu_ge hn; unfold mu at this; linarith) hε.le
  · -- `f/A²` is close to `Ψ`
    have h1 : Tendsto (fun n : ℕ => (ff n : ℝ) / (Afree n : ℝ) ^ 2 / Psi n) atTop (𝓝 1) := by
      have h2 : Tendsto (fun n : ℕ => (ff n : ℝ) / (Afree n : ℝ) ^ 2 / Psi n - 1) atTop (𝓝 0) := by
        refine squeeze_zero_norm' ?_ ((tendsto_one_div_atTop_nhds_zero_nat.const_mul (64 * Real.pi)).trans (by rw [mul_zero]))
        filter_upwards [eventually_ge_atTop 50] with n hn
        obtain ⟨e1, e2⟩ := exact_statement n hn
        have hA := A_big hn
        have hn0 : (50 : ℝ) ≤ n := by exact_mod_cast hn
        have hA0 : (0 : ℝ) < Afree n := lt_of_lt_of_le (by positivity) hA
        have hP := Psi_pos (n := n) (by omega)
        have hP0 : 0 < Psi n := lt_of_lt_of_le (by positivity) hP
        have e : (ff n : ℝ) / (Afree n : ℝ) ^ 2 / Psi n - 1 = (ff n - (Afree n : ℝ) ^ 2 * Psi n) / ((Afree n : ℝ) ^ 2 * Psi n) := by field_simp
        rw [e, Real.norm_eq_abs, abs_div, abs_of_pos (show 0 < (Afree n : ℝ) ^ 2 * Psi n by positivity), mul_one_div, div_le_div_iff₀ (by positivity) (by linarith)]
        have h3 : |(ff n : ℝ) - (Afree n : ℝ) ^ 2 * Psi n| ≤ 2 * n ^ 2 * Afree n := by
          have : 0 ≤ (n : ℝ) ^ 2 * Afree n := by positivity
          rw [abs_le]; constructor <;> linarith
        have h4 : 1 ≤ 64 * Real.pi * Psi n := by rw [div_le_iff₀ (by positivity)] at hP; linarith
        have h5 : (n : ℝ) ^ 3 ≤ n ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
        calc |(ff n : ℝ) - (Afree n : ℝ) ^ 2 * Psi n| * n ≤ (2 * n ^ 2 * Afree n) * n := by gcongr
          _ = 2 * n ^ 3 * Afree n := by ring
          _ ≤ Afree n * Afree n := by gcongr; linarith
          _ ≤ (64 * Real.pi * Psi n) * (Afree n * Afree n) := le_mul_of_one_le_left (by positivity) h4
          _ = _ := by ring
      have := h2.add_const 1; simpa using this
    have hnk : Tendsto (fun n => n + k n) atTop atTop := tendsto_atTop_mono (fun n => Nat.le_add_right n (k n)) tendsto_id
    have h3 := ((h1.comp hnk).mul (lim_of_cls hPsi)).div h1 one_ne_zero
    rw [mul_one, div_one] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have p1 : Psi n ≠ 0 := (lt_of_lt_of_le (by positivity) (Psi_pos hn)).ne'
    have p2 : Psi (n + k n) ≠ 0 := (lt_of_lt_of_le (by positivity) (Psi_pos (n := n + k n) (by omega))).ne'
    simp only [Function.comp, Pi.div_apply, Pi.mul_apply]
    field_simp

end Fences.LS
#print axioms Fences.LS.regular_statement

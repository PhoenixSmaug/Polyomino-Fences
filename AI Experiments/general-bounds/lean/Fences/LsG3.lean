import Fences.LsG2

/-! [Theorem 14.2]: (iii) => (i), (iv) => (iii) -/

namespace Fences.LS
open Filter Topology MeasureTheory ComplexConjugate Finset GS GE
open Complex (I)

theorem srt_mem {W : Set ℂ} (hb : IsBody W) {u : ℂ} (hu : u ∈ W) : srt u ∈ W := by
  classical
  have hI : ∀ v, I * v ∈ W ↔ v ∈ W := fun v => ⟨fun h => by
    have := hb.neg (hb.rot _ h); rwa [← mul_assoc, Complex.I_mul_I, neg_one_mul, neg_neg] at this, hb.rot v⟩
  have hc : ∀ v, conj v ∈ W ↔ v ∈ W := fun v => ⟨fun h => by have := hb.refl _ h; rwa [Complex.conj_conj] at this, hb.refl v⟩
  have := D4_srt (f := fun v => if v ∈ W then (1 : ℝ) else 0) (fun v => by simp only [hI]) (fun v => by simp only [hc]) u
  simp only [hu, ite_true] at this
  by_contra h; simp [h] at this

/-- the largest norm in a body -/
theorem rmax {W : Set ℂ} (hb : IsBody W) : ∃ r : ℝ, 0 < r ∧ (∀ u ∈ W, ‖u‖ ≤ r) ∧ ∀ θ : ℝ, r / 4 ≤ hW W (Complex.exp (θ * I)) := by
  obtain ⟨u, hu, h⟩ := hb.compact.exists_isMaxOn hb.ne continuous_norm.continuousOn
  have h' : ∀ w ∈ W, ‖w‖ ≤ ‖u‖ := fun w hw => h hw
  refine ⟨‖u‖, ?_, h', fun θ => ?_⟩
  · by_contra hc
    have h0 : ‖u‖ = 0 := le_antisymm (not_lt.1 hc) (norm_nonneg _)
    have : W ⊆ {0} := fun w hw => by have := h' w hw; rw [h0] at this; simpa using this
    have h1 := area_pos hb
    unfold area at h1
    rw [measure_mono_null this (by simp)] at h1; simp at h1
  · set v := Complex.exp (θ * I) with hv
    have hv1 : ‖v‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
    have h1 := le_hW hb (srt_mem hb hu) (srt v)
    rw [← hW_inv hb v] at h1
    refine le_trans ?_ h1
    have a1 := (srt_norm u).2; have a2 := (srt_norm v).2
    rw [hv1] at a2
    have b1 := srt_ge u; have b2 := srt_ge v
    unfold ip
    nlinarith [mul_nonneg b1.1 b2.1, norm_nonneg u]

theorem hW_lip {W : Set ℂ} (hb : IsBody W) {r : ℝ} (hr : ∀ u ∈ W, ‖u‖ ≤ r) (v w : ℂ) : hW W v ≤ hW W w + r * ‖v - w‖ := by
  have h1 := hW_add hb w (v - w)
  rw [add_sub_cancel] at h1
  have h2 : hW W (v - w) ≤ r * ‖v - w‖ := hW_le hb fun u hu => (ip_leb _ _).trans (by gcongr; exact hr u hu)
  linarith

theorem exp_dist (θ φ : ℝ) : ‖Complex.exp (θ * I) - Complex.exp (φ * I)‖ ≤ |θ - φ| := by
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ - φ)
  have e : Complex.exp (θ * I) - Complex.exp (φ * I) = Complex.exp (φ * I) * (Complex.exp (I * (θ - φ : ℝ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]; congr 2; push_cast; ring
  rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]; simpa using h

/-- comparison of two bodies with similar normalised support functions -/
theorem compare {W W₀ : Set ℂ} (hb : IsBody W) (hb₀ : IsBody W₀) {r r₀ η : ℝ} (hr : 0 < r) (hr₀ : 0 < r₀)
    (h : ∀ θ : ℝ, -Real.pi < θ → θ ≤ Real.pi → |hW W (Complex.exp (θ * I)) / r - hW W₀ (Complex.exp (θ * I)) / r₀| ≤ η) (n : ℕ) :
    Ef n (dW W₀) / r₀ - η * mu n ≤ Ef n (dW W) / r ∧ hbar W / r ≤ hbar W₀ / r₀ + η := by
  have hpi := Real.pi_pos
  constructor
  · have e : Ef n (dW W₀) / r₀ - η * mu n = Ef n fun P => r₀⁻¹ * dW W₀ P + (-η) * ell P := by rw [Ef_add, Ef_mul, Ef_mul, mu]; ring
    have e' : Ef n (dW W) / r = Ef n fun P => r⁻¹ * dW W P := by rw [Ef_mul]; ring
    rw [e, e']
    refine Ef_mono fun P hP => ?_
    have hP' := fs_poly hP
    obtain ⟨v, hv, h1⟩ := dN_attain hP' (hW_inv hb₀)
    have h2 := le_dN hP' (hW_inv hb) hv
    have h3 := ell_ge hP' hv
    have h4 := (abs_le.1 (h v.arg (Complex.neg_pi_lt_arg v) (Complex.arg_le_pi v))).1
    have hη : 0 ≤ η := (abs_nonneg _).trans (h v.arg (Complex.neg_pi_lt_arg v) (Complex.arg_le_pi v))
    rw [dW_eq, h1, dW_eq]
    have h5 : r⁻¹ * hW W v ≤ r⁻¹ * dN (hW W) P := by gcongr
    refine le_trans ?_ h5
    rw [polar_hW hb, polar_hW hb₀]
    have h6 : ‖v‖ * (hW W₀ (Complex.exp (v.arg * I)) / r₀ - η) ≤ ‖v‖ * (hW W (Complex.exp (v.arg * I)) / r) := by gcongr; linarith
    have h7 : η * ‖v‖ ≤ η * ell P := by gcongr
    have e1 : r₀⁻¹ * (‖v‖ * hW W₀ (Complex.exp (v.arg * I))) = ‖v‖ * (hW W₀ (Complex.exp (v.arg * I)) / r₀) := by ring
    have e2 : r⁻¹ * (‖v‖ * hW W (Complex.exp (v.arg * I))) = ‖v‖ * (hW W (Complex.exp (v.arg * I)) / r) := by ring
    rw [e1, e2]; linarith
  · have hc : ∀ {W}, IsBody W → Continuous fun θ : ℝ => hW W (Complex.exp (θ * I)) := fun hb => (hW_cont hb).comp (by fun_prop)
    have h1 : ∫ θ in (0 : ℝ)..Real.pi / 4, hW W (Complex.exp (θ * I)) / r ≤ ∫ θ in (0 : ℝ)..Real.pi / 4, (hW W₀ (Complex.exp (θ * I)) / r₀ + η) := by
      refine intervalIntegral.integral_mono_on (by positivity) (((hc hb).div_const _).intervalIntegrable _ _) ((((hc hb₀).div_const _).add continuous_const).intervalIntegrable _ _) fun θ hθ => ?_
      have := (abs_le.1 (h θ (by linarith [hθ.1]) (by linarith [hθ.2]))).2; linarith
    rw [intervalIntegral.integral_add (((hc hb₀).div_const _).intervalIntegrable _ _) (by simp), intervalIntegral.integral_div, intervalIntegral.integral_div, intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
    unfold hbar
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4 / Real.pi by positivity)
    have e : 4 / Real.pi * (Real.pi / 4 * η) = η := by field_simp
    rw [mul_add, e] at h2
    rw [mul_div_assoc, mul_div_assoc]; exact h2

/-- bodies with similar normalised support functions -/
def Near (W W₀ : Set ℂ) (r r₀ η : ℝ) : Prop := ∀ θ : ℝ, -Real.pi < θ → θ ≤ Real.pi → |hW W (Complex.exp (θ * I)) / r - hW W₀ (Complex.exp (θ * I)) / r₀| ≤ η

/-- the functionals of a body that are used as lower bounds for the mean diameter: the mean of the support function, and combinations with its minimum -/
structure Fnl (L : Set ℂ → ℝ) : Prop where
  close : ∀ {W W₀ : Set ℂ} {r r₀ η : ℝ}, IsBody W → IsBody W₀ → 0 < r → 0 < r₀ → 0 ≤ η → Near W W₀ r r₀ η → L W / r ≤ L W₀ / r₀ + η
  low : ∀ {W : Set ℂ} {r : ℝ}, IsBody W → 0 < r → (∀ θ : ℝ, r / 4 ≤ hW W (Complex.exp (θ * I))) → r / 4 ≤ L W
  scale : ∀ {W W' : Set ℂ} {r : ℝ}, IsBody W → IsBody W' → 0 ≤ r → (∀ v, hW W' v = r * hW W v) → L W' = r * L W

theorem Fnl.pos {L : Set ℂ → ℝ} (hL : Fnl L) {W : Set ℂ} (hb : IsBody W) : 0 < L W := by
  obtain ⟨r, r0, -, r2⟩ := rmax hb; have := hL.low hb r0 r2; linarith

theorem fnl_hbar : Fnl hbar where
  close := fun hb hb₀ hr hr₀ _ h => (compare hb hb₀ hr hr₀ h 0).2
  low := fun {W r} hb hr h => by
    have hpi := Real.pi_pos
    have hc : Continuous fun θ : ℝ => hW W (Complex.exp (θ * I)) := (hW_cont hb).comp (by fun_prop)
    have h5 : ∫ θ in (0 : ℝ)..Real.pi / 4, r / 4 ≤ ∫ θ in (0 : ℝ)..Real.pi / 4, hW W (Complex.exp (θ * I)) :=
      intervalIntegral.integral_mono_on (by positivity) (by simp) (hc.intervalIntegrable _ _) fun θ _ => h θ
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h5
    unfold hbar
    calc r / 4 = 4 / Real.pi * (Real.pi / 4 * (r / 4)) := by field_simp
      _ ≤ _ := by gcongr
  scale := fun _ _ _ hs => by unfold hbar; simp only [hs]; rw [intervalIntegral.integral_const_mul]; ring

/-- the lower bound for the mean diameters by a functional -/
def MeanL (L : Set ℂ → ℝ) : Prop := ∀ W, IsBody W → ∀ ε > 0, ∀ᶠ n in atTop, (1 - ε) * (mu n * L W) ≤ Ef n (dW W)

/-- **uniformity in the body** -/
theorem unifL {L : Set ℂ → ℝ} (hL : Fnl L) (h : MeanL L) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ W, IsBody W → (1 - ε) * (mu n * L W) ≤ Ef n (dW W) := by
  classical
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_lt_four
  -- the grid
  obtain ⟨M, hM⟩ := exists_nat_ge (max 1 (17 * 16 / ε))
  have hM1 : (1 : ℝ) ≤ M := (le_max_left _ _).trans hM
  have hM0 : 0 < M := by exact_mod_cast hM1
  have hMe : 17 / (M : ℝ) ≤ ε / 16 := by
    have := (le_max_right _ _).trans hM
    rw [div_le_iff₀ hε] at this
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  choose! r hr0 hr1 hr2 using fun (W : Set ℂ) (hb : IsBody W) => rmax hb
  let gr : Fin M → ℝ := fun i => -Real.pi + 2 * Real.pi * i / M
  have hk1 : ∀ W, IsBody W → ∀ θ : ℝ, 0 ≤ hW W (Complex.exp (θ * I)) / r W ∧ hW W (Complex.exp (θ * I)) / r W ≤ 1 := fun W hb θ => by
    refine ⟨div_nonneg (hW_nonneg hb _) (hr0 W hb).le, (div_le_one (hr0 W hb)).2 (hW_le hb fun u hu => ?_)⟩
    have := ip_leb u (Complex.exp (θ * I))
    rw [Complex.norm_exp_ofReal_mul_I, mul_one] at this; exact this.trans (hr1 W hb u hu)
  let sg : Set ℂ → Fin M → Fin (M + 1) := fun W i => ⟨min M ⌊M * (hW W (Complex.exp (gr i * I)) / r W)⌋₊, by omega⟩
  -- bodies with the same signature
  have same : ∀ W W₀, IsBody W → IsBody W₀ → sg W = sg W₀ → ∀ θ : ℝ, -Real.pi < θ → θ ≤ Real.pi →
      |hW W (Complex.exp (θ * I)) / r W - hW W₀ (Complex.exp (θ * I)) / r W₀| ≤ 17 / M := by
    intro W W₀ hb hb₀ hs θ h1 h2
    obtain ⟨i, hi⟩ : ∃ i : Fin M, |θ - gr i| ≤ 8 / M := by
      set x := (θ + Real.pi) / (2 * Real.pi) * M with hx
      have hx0 : 0 ≤ x := by have : 0 ≤ θ + Real.pi := by { linarith }
                             positivity
      have hxM : x ≤ M := by
        rw [hx]; refine mul_le_of_le_one_left (by linarith) ?_
        rw [div_le_one (by positivity)]; linarith
      have key : ∀ i : ℕ, |x - i| ≤ 1 → |θ - (-Real.pi + 2 * Real.pi * i / M)| ≤ 8 / M := fun i hi => by
        have e : θ - (-Real.pi + 2 * Real.pi * i / M) = 2 * Real.pi / M * (x - i) := by rw [hx]; field_simp; ring
        rw [e, abs_mul, abs_of_pos (show 0 < 2 * Real.pi / M by positivity)]
        calc 2 * Real.pi / M * |x - i| ≤ 2 * Real.pi / M * 1 := by gcongr
          _ ≤ _ := by rw [mul_one]; gcongr; linarith
      by_cases hc : ⌊x⌋₊ < M
      · refine ⟨⟨⌊x⌋₊, hc⟩, key _ ?_⟩
        rw [abs_of_nonneg (sub_nonneg.2 (Nat.floor_le hx0))]; have := Nat.lt_floor_add_one x; linarith
      · refine ⟨⟨M - 1, by omega⟩, key _ ?_⟩
        have h3 : (M : ℝ) ≤ x := (Nat.le_floor_iff hx0).1 (not_lt.1 hc)
        have : x = M := le_antisymm hxM h3
        rw [this, Nat.cast_sub (by omega)]; simp
    have hi1 : |hW W (Complex.exp (gr i * I)) / r W - hW W₀ (Complex.exp (gr i * I)) / r W₀| ≤ 1 / M := by
      have h3 := congrArg Fin.val (congrFun hs i)
      have k1 := hk1 W hb (gr i); have k2 := hk1 W₀ hb₀ (gr i)
      simp only [sg] at h3
      have fl : ∀ y : ℝ, 0 ≤ y → y ≤ 1 → min M ⌊M * y⌋₊ = ⌊M * y⌋₊ := fun y _ hy => min_eq_right (Nat.floor_le_of_le (by nlinarith))
      rw [fl _ k1.1 k1.2, fl _ k2.1 k2.2] at h3
      set y := hW W (Complex.exp (gr i * I)) / r W
      set z := hW W₀ (Complex.exp (gr i * I)) / r W₀
      have a1 := Nat.floor_le (show 0 ≤ (M : ℝ) * y by have := k1.1; positivity); have a2 := Nat.lt_floor_add_one ((M : ℝ) * y)
      have b1 := Nat.floor_le (show 0 ≤ (M : ℝ) * z by have := k2.1; positivity); have b2 := Nat.lt_floor_add_one ((M : ℝ) * z)
      rw [h3] at a1 a2
      have hMp : (0 : ℝ) < M := by linarith
      rw [le_div_iff₀ hMp, show |y - z| * M = |(y - z) * M| by rw [abs_mul, abs_of_pos hMp], abs_le]
      constructor <;> linarith
    have lip : ∀ W, IsBody W → |hW W (Complex.exp (θ * I)) / r W - hW W (Complex.exp (gr i * I)) / r W| ≤ 8 / M := fun W hb => by
      have hr := hr0 W hb
      rw [← sub_div, abs_div, abs_of_pos hr, div_le_iff₀ hr]
      have h3 := hW_lip hb (hr1 W hb) (Complex.exp (θ * I)) (Complex.exp (gr i * I))
      have h4 := hW_lip hb (hr1 W hb) (Complex.exp (gr i * I)) (Complex.exp (θ * I))
      rw [norm_sub_rev] at h4
      have h5 : r W * ‖Complex.exp (θ * I) - Complex.exp (gr i * I)‖ ≤ r W * (8 / M) := by gcongr; exact (exp_dist _ _).trans hi
      rw [abs_le]; constructor <;> linarith
    have l1 := abs_le.1 (lip W hb); have l2 := abs_le.1 (lip W₀ hb₀); have l3 := abs_le.1 hi1
    have e : 17 / (M : ℝ) = 8 / M + 1 / M + 8 / M := by ring
    rw [e, abs_le]; constructor <;> linarith [l1.1, l1.2, l2.1, l2.2, l3.1, l3.2]
  -- representatives
  have hall : ∀ᶠ n in atTop, ∀ s : Fin M → Fin (M + 1), ∀ hs : ∃ W, IsBody W ∧ sg W = s, (1 - ε / 4) * (mu n * L hs.choose) ≤ Ef n (dW hs.choose) := by
    refine Filter.eventually_all.2 fun s => ?_
    by_cases hs : ∃ W, IsBody W ∧ sg W = s
    · exact (h _ hs.choose_spec.1 (ε / 4) (by positivity)).mono fun n hn _ => hn
    · exact Eventually.of_forall fun n h' => absurd h' hs
  filter_upwards [hall, eventually_ge_atTop 1] with n hn hn1 W hb
  have hmu := mu_ge hn1
  have hs : ∃ W', IsBody W' ∧ sg W' = sg W := ⟨W, hb, rfl⟩
  have h1 := hn (sg W) hs
  obtain ⟨hb₀, hs₀⟩ := hs.choose_spec
  set W₀ := hs.choose
  have c1 := (compare hb hb₀ (hr0 W hb) (hr0 W₀ hb₀) (same W W₀ hb hb₀ hs₀.symm) n).1
  have c2 := hL.close hb hb₀ (hr0 W hb) (hr0 W₀ hb₀) (by positivity) (same W W₀ hb hb₀ hs₀.symm)
  have hr := hr0 W hb; have hr₀ := hr0 W₀ hb₀
  -- lower bound of the mean
  have h4 : 1 / 4 ≤ L W / r W := by
    rw [le_div_iff₀ hr]; have := hL.low hb hr (hr2 W hb); linarith
  set η := 17 / (M : ℝ)
  have hη0 : 0 ≤ η := by positivity
  have h6 : (1 - ε / 4) * (mu n * (L W₀ / r W₀)) ≤ Ef n (dW W₀) / r W₀ := by
    rw [le_div_iff₀ hr₀]; refine le_trans (le_of_eq ?_) h1; field_simp
  by_cases hε1 : 1 ≤ ε
  · have : 0 ≤ Ef n (dW W) := by
      unfold Ef; refine div_nonneg (sum_nonneg fun P hP => ?_) (Nat.cast_nonneg _)
      obtain ⟨v, -, hv⟩ := dN_attain (fs_poly hP) (hW_inv hb)
      rw [dW_eq, hv]; exact hW_nonneg hb v
    refine le_trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) (mul_nonneg (by linarith) (hL.pos hb).le)) this
  push Not at hε1
  have h7 : (1 - ε) * (mu n * (L W / r W)) ≤ Ef n (dW W) / r W := by
    refine le_trans ?_ c1
    refine le_trans ?_ (sub_le_sub_right h6 _)
    set x := L W / r W
    set y := L W₀ / r W₀
    have h8 : (1 - ε / 4) * (x - η) ≤ (1 - ε / 4) * y := by gcongr <;> linarith
    have h9 : (1 - ε) * x ≤ (1 - ε / 4) * y - η := by nlinarith
    nlinarith
  rw [le_div_iff₀ hr] at h7
  refine le_trans (le_of_eq ?_) h7; field_simp

theorem unif (h : MeanIso) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ W, IsBody W → (1 - ε) * (mu n * hbar W) ≤ Ef n (dW W) := unifL fnl_hbar h hε

/-! ### `f(n) / μ² A²` against `Ψ_n / μ²` -/

theorem A_big {n : ℕ} (hn : 50 ≤ n) : 6400 * (n : ℝ) ^ 4 ≤ Afree n := by
  obtain ⟨J, f, hB, hc, -⟩ := core hn
  have := (TT_half hn hB).2; rw [hc] at this; exact_mod_cast this

theorem ratio_close {n : ℕ} (hn : 50 ≤ n) : |(ff n : ℝ) / (mu n ^ 2 * (Afree n : ℝ) ^ 2) - Psi n / mu n ^ 2| ≤ 1 / n := by
  obtain ⟨h1, h2⟩ := exact_statement n hn
  have hmu := mu_ge (n := n) (by omega)
  have hA := A_big hn
  have hn0 : (50 : ℝ) ≤ n := by exact_mod_cast hn
  have hn4 : (n : ℝ) ^ 3 ≤ n ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hA0 : (0 : ℝ) < Afree n := by have : (0 : ℝ) < (n : ℝ) ^ 4 := by { positivity }
                                     linarith
  have e : (ff n : ℝ) / (mu n ^ 2 * (Afree n : ℝ) ^ 2) - Psi n / mu n ^ 2 = (ff n - (Afree n : ℝ) ^ 2 * Psi n) / (mu n ^ 2 * (Afree n : ℝ) ^ 2) := by field_simp
  rw [e, abs_div, abs_of_pos (show 0 < mu n ^ 2 * (Afree n : ℝ) ^ 2 by positivity), div_le_div_iff₀ (by positivity) (by linarith)]
  have h3 : |(ff n : ℝ) - (Afree n : ℝ) ^ 2 * Psi n| ≤ 2 * n ^ 2 * Afree n := by
    rw [abs_le]; constructor
    · linarith
    · have : 0 ≤ (n : ℝ) ^ 2 * Afree n := by positivity
      linarith
  have h4 : 1 ≤ mu n ^ 2 := one_le_pow₀ hmu
  calc |(ff n : ℝ) - (Afree n : ℝ) ^ 2 * Psi n| * n ≤ (2 * n ^ 2 * Afree n) * n := by gcongr
    _ = 2 * n ^ 3 * Afree n := by ring
    _ ≤ Afree n * Afree n := by gcongr; linarith
    _ ≤ mu n ^ 2 * (Afree n * Afree n) := le_mul_of_one_le_left (by positivity) h4
    _ = _ := by ring

theorem disc_hW (v : ℂ) : hW disc v = ‖v‖ := by
  refine le_antisymm (hW_le disc_body fun u hu => (ip_leb u v).trans ?_) ?_
  · rw [disc, mem_closedBall_zero_iff] at hu; exact mul_le_of_le_one_left (norm_nonneg _) hu
  · by_cases h : v = 0
    · rw [h, norm_zero]; exact hW_nonneg disc_body _
    · have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 h
      have h1 := le_hW disc_body (u := (‖v‖⁻¹ : ℝ) * v) (by rw [disc, mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hn]) v
      rw [ip_smul, show ip v v = ‖v‖ ^ 2 by rw [Complex.sq_norm, Complex.normSq_apply]; rfl] at h1
      refine le_trans (le_of_eq ?_) h1; field_simp
theorem dW_disc (P : Finset Cell) : dW disc P = ell P := by rw [dW_eq, ell_dN, show hW disc = fun v => ‖v‖ from funext disc_hW]
theorem area_disc : area disc = Real.pi := by unfold area disc; rw [Complex.volume_closedBall]; simp

theorem Psi_le (n : ℕ) : Psi n ≤ mu n ^ 2 / (4 * Real.pi) := by
  refine csInf_le (quot_bdd _) ⟨disc, disc_body, ?_⟩
  rw [area_disc, show dW disc = ell from funext dW_disc]; rfl

/-- a uniform lower bound for the means gives a lower bound for `Ψ` -/
theorem Psi_ge {n : ℕ} (hn : 1 ≤ n) {κ : ℝ} (hκ : 0 ≤ κ) (h : ∀ W, IsBody W → κ * (mu n * Real.sqrt (area W / Real.pi)) ≤ Ef n (dW W)) : κ ^ 2 * (mu n ^ 2 / (4 * Real.pi)) ≤ Psi n := by
  have hpi := Real.pi_pos
  have hmu := mu_ge hn
  refine le_csInf (quot_ne n) ?_
  rintro x ⟨W, hb, rfl⟩
  have ha := area_pos hb
  have h1 := pow_le_pow_left₀ (by positivity) (h W hb) 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at h1
  rw [le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) h1; field_simp

theorem mean_asymp (h : MeanIso) : Asymp := by
  have hpi := Real.pi_pos
  unfold Asymp
  rw [Metric.tendsto_atTop]
  intro ε hε
  have e1 := unif h (ε := min 1 ε) (by positivity)
  have e2 : ∀ᶠ n : ℕ in atTop, 1 / (n : ℝ) < ε / 4 := tendsto_one_div_atTop_nhds_zero_nat.eventually_lt_const (by positivity)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (e1.and (e2.and (eventually_ge_atTop 50)))
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨f1, f2, f3⟩ := hn₀ n hn
  have hmu := mu_ge (n := n) (by omega)
  have g1 := abs_le.1 (ratio_close f3)
  have m1 : min 1 ε ≤ 1 := min_le_left _ _
  have m2 : min 1 ε ≤ ε := min_le_right _ _
  have g2 := Psi_ge (n := n) (by omega) (κ := 1 - min 1 ε) (by linarith) fun W hb => le_trans (by
    have := sqrt_area_le hb
    have : 0 ≤ 1 - min 1 ε := by linarith
    gcongr) (f1 W hb)
  have g3 := Psi_le n
  have hm2 : 0 < mu n ^ 2 := by positivity
  have g4 : Psi n / mu n ^ 2 ≤ 1 / (4 * Real.pi) := by rw [div_le_iff₀ hm2]; refine g3.trans (le_of_eq ?_); ring
  have g5 : (1 - min 1 ε) ^ 2 * (1 / (4 * Real.pi)) ≤ Psi n / mu n ^ 2 := by rw [le_div_iff₀ hm2]; refine le_trans (le_of_eq ?_) g2; ring
  have g6 : 1 / (4 * Real.pi) ≤ 1 / 12 := by gcongr; linarith [Real.pi_gt_three]
  have g7 : 0 < 1 / (4 * Real.pi) := by positivity
  rw [Real.dist_eq, abs_lt]
  constructor
  · have : (1 - 2 * min 1 ε) * (1 / (4 * Real.pi)) ≤ (1 - min 1 ε) ^ 2 * (1 / (4 * Real.pi)) := by gcongr; nlinarith [sq_nonneg (min 1 ε)]
    have : min 1 ε * (1 / (4 * Real.pi)) ≤ ε * (1 / 12) := by gcongr
    nlinarith [g1.1]
  · linarith [g1.2]

/-- (iv) => (iii) -/
theorem angles_mean (h : UniformAngles) : MeanIso := by
  obtain ⟨v, hv, h1, h2⟩ := h
  intro W hb ε hε
  have hpi := Real.pi_pos
  have hc : Continuous fun θ : ℝ => hW W (Complex.exp (θ * I)) := (hW_cont hb).comp (by fun_prop)
  have h3 := h2 _ hc
  have e : (∫ t in (0 : ℝ)..Real.pi / 4, hW W (Complex.exp (t * I))) / (Real.pi / 4) = hbar W := by
    unfold hbar; generalize (∫ t in (0 : ℝ)..Real.pi / 4, hW W (Complex.exp (t * I))) = X; field_simp
  rw [e] at h3
  have h4 := h1.mul h3
  rw [one_mul] at h4
  have hm : 0 < hbar W := by
    obtain ⟨r, r0, -, r2⟩ := rmax hb
    have h1 := isoper hb; have h2 := area_pos hb
    rcases (hbar_nonneg hb).eq_or_lt with h4 | h4
    · rw [← h4] at h1; simp at h1; linarith
    · exact h4
  filter_upwards [h4.eventually_const_le (show (1 - ε) * hbar W < hbar W by nlinarith), h1.eventually_const_lt (show (0 : ℝ) < 1 by norm_num), eventually_ge_atTop 1] with n hn hn2 hn1
  have hmu := mu_ge hn1
  have hE : 0 < Ef n (fun P => ‖v n P‖) := by by_contra h'; exact absurd (div_nonpos_of_nonpos_of_nonneg (not_lt.1 h') (by linarith)) (not_le.2 hn2)
  rw [div_mul_div_comm, mul_comm (mu n), mul_div_mul_left _ _ hE.ne', le_div_iff₀ (by linarith)] at hn
  refine le_trans (by linarith) (hn.trans (Ef_mono fun P hP => ?_))
  refine le_trans (le_of_eq ?_) (le_dN (fs_poly hP) (hW_inv hb) (hv n P hP hn1))
  rw [← hW_smul hb (norm_nonneg _), hW_inv hb (v n P)]
  congr 1
  -- polar coordinates of the class
  set u := v n P
  have hs := srt_ge u
  have hnorm : ‖u‖ = Real.sqrt ((srt u).re ^ 2 + (srt u).im ^ 2) := by
    rw [show ‖u‖ = ‖srt u‖ from norm_inv u, Complex.norm_def, Complex.normSq_apply]; congr 1; ring
  have hsang : sang u = Real.arctan ((srt u).im / (srt u).re) := rfl
  apply Complex.ext
  · rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, hsang, Real.cos_arctan, hnorm]
    rcases (hs.1.trans hs.2).eq_or_lt with h0 | h0
    · have : (srt u).im = 0 := le_antisymm (h0 ▸ hs.2) hs.1
      rw [← h0, this]; simp
    · rw [show (srt u).re ^ 2 + (srt u).im ^ 2 = (srt u).re ^ 2 * (1 + ((srt u).im / (srt u).re) ^ 2) by field_simp, Real.sqrt_mul (by positivity), Real.sqrt_sq h0.le]
      field_simp
  · rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, hsang, Real.sin_arctan, hnorm]
    rcases (hs.1.trans hs.2).eq_or_lt with h0 | h0
    · have : (srt u).im = 0 := le_antisymm (h0 ▸ hs.2) hs.1
      rw [← h0, this]; simp
    · rw [show (srt u).re ^ 2 + (srt u).im ^ 2 = (srt u).re ^ 2 * (1 + ((srt u).im / (srt u).re) ^ 2) by field_simp, Real.sqrt_mul (by positivity), Real.sqrt_sq h0.le]
      field_simp

end Fences.LS

import Fences.LsD1

/-! [Lemma 21.5] and the chain of steps in the proof of [Theorem 21.1], for abstract sequences -/

namespace Fences.LS
open Filter Topology

/-- the properties of `p n = a_n(𝒞) z_c^n` that are used -/
structure Reg (n₀ : ℕ) (δ K : ℝ) (p : ℕ → ℝ) : Prop where
  nn : ∀ n, 0 ≤ p n
  le : ∀ n, p n ≤ 1
  lc : ∀ n ≥ n₀, Real.exp (-(δ * n)) ≤ p (n + 1) → 0 < p n ∧ (1 - K / n) * p (n + 1) ^ 2 ≤ p n * p (n + 2)
  up : ∀ n ≥ n₀, Real.exp (-(δ * n)) ≤ p n → 0 < p (n + 1)

/-- the second difference -/
theorem Reg.sd {n₀ : ℕ} {δ K : ℝ} {p : ℕ → ℝ} (h : Reg n₀ δ K p) {n : ℕ} (hn : n₀ ≤ n) (hn1 : 1 ≤ n) (hK : 0 ≤ K) (hKn : 2 * K ≤ n) (hp : Real.exp (-(δ * n)) ≤ p (n + 1)) :
    0 < p n ∧ 0 < p (n + 2) ∧ (Real.log (p (n + 1)) - Real.log (p n)) - 2 * K / n ≤ Real.log (p (n + 2)) - Real.log (p (n + 1)) := by
  obtain ⟨h1, h2⟩ := h.lc n hn hp
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have h3 : 0 < p (n + 1) := (Real.exp_pos _).trans_le hp
  have h4 : K / n ≤ 1 / 2 := by rw [div_le_iff₀ hn0]; linarith
  have h4' : 0 ≤ K / n := by positivity
  have h5 : 0 < 1 - K / n := by linarith
  have h6 : 0 < p (n + 2) := by
    have : 0 < p n * p (n + 2) := lt_of_lt_of_le (by positivity) h2
    exact (mul_pos_iff_of_pos_left h1).1 this
  refine ⟨h1, h6, ?_⟩
  have h7 := Real.log_le_log (by positivity) h2
  rw [Real.log_mul h5.ne' (by positivity), Real.log_mul h1.ne' h6.ne', Real.log_pow] at h7
  have h8 : -(2 * (K / n)) ≤ Real.log (1 - K / n) := by
    have := Real.one_sub_inv_le_log_of_pos h5
    refine le_trans ?_ this
    rw [neg_le_sub_iff_le_add]
    have : (1 - K / n)⁻¹ ≤ 1 + 2 * (K / n) := by
      rw [inv_le_iff_one_le_mul₀ h5]; nlinarith
    linarith
  push_cast at h7
  rw [mul_div_assoc]; linarith

/-- the bound for `d` from the telescoped sums -/
theorem d_bound {κ L d m : ℝ} {I : ℕ} (hκ : 0 < κ) (hm : 0 < m) (hd : 0 < d) (hL : 0 ≤ L) (hI : min d κ * m / (4 * κ) - 1 ≤ I) (h : I * (min d κ / 2) ≤ L) (hbig : 8 * (L + κ) < κ * m) :
    d ^ 2 * m ≤ 8 * κ * (L + κ) := by
  set d' := min d κ with hd'
  have h0 : 0 < d' := lt_min hd hκ
  have h1 : d' ≤ κ := min_le_right _ _
  have h2 : d' ^ 2 * m ≤ 8 * κ * (L + κ) := by
    have h3 : (d' * m / (4 * κ) - 1) * (d' / 2) ≤ L := (mul_le_mul_of_nonneg_right hI (by positivity)).trans h
    have h4 : (d' * m / (4 * κ) - 1) * (d' / 2) = d' ^ 2 * m / (8 * κ) - d' / 2 := by field_simp; ring
    rw [h4] at h3
    have h5 : d' ^ 2 * m / (8 * κ) ≤ L + κ := by linarith
    rw [div_le_iff₀ (by positivity)] at h5; linarith
  rcases min_choice d κ with h3 | h3
  · rwa [hd', h3] at h2
  · rw [hd', h3] at h2; nlinarith

theorem step_up {n₀ : ℕ} {δ K κ L : ℝ} {p : ℕ → ℝ} (h : Reg n₀ δ K p) (hδ : 0 < δ) (hK : 0 ≤ K) (hκ : 0 < κ) (hκK : 2 * K ≤ κ) (hL : 0 ≤ L) {m : ℕ} (hm : n₀ ≤ m) (hm1 : 1 ≤ m)
    (hκm : κ ≤ m) (hLm : L ≤ δ * m / 2) (hbig : 8 * (L + κ) < κ * m) (h0 : 0 < p m) (hp : Real.exp (-L) ≤ p (m + 1)) (hd : 0 < Real.log (p (m + 1)) - Real.log (p m)) :
    (Real.log (p (m + 1)) - Real.log (p m)) ^ 2 * m ≤ 8 * κ * (L + κ) := by
  set d := Real.log (p (m + 1)) - Real.log (p m) with hdd
  set d' := min d κ with hd'
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hd0 : 0 < d' := lt_min hd hκ
  set I := ⌊d' * m / (4 * κ)⌋₊ with hI
  have hI1 : (I : ℝ) ≤ d' * m / (4 * κ) := Nat.floor_le (by positivity)
  have hv : -L ≤ Real.log (p (m + 1)) := by rw [Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hp)]; exact hp
  have key : ∀ i : ℕ, i ≤ I → 0 < p (m + i) ∧ 0 < p (m + i + 1) ∧ d - κ * i / m ≤ Real.log (p (m + i + 1)) - Real.log (p (m + i)) ∧ Real.log (p (m + 1)) + i * (d' / 2) ≤ Real.log (p (m + i + 1)) := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨h0, (Real.exp_pos _).trans_le hp, by simp [hdd], by simp⟩
    | succ i ih =>
      intro hi
      obtain ⟨a1, a2, a3, a4⟩ := ih (by omega)
      have hq : Real.exp (-(δ * (m + i : ℕ))) ≤ p (m + i + 1) := by
        rw [← Real.exp_log a2, Real.exp_le_exp]
        have : 0 ≤ (i : ℝ) * (d' / 2) := by positivity
        push_cast
        have : 0 ≤ δ * i := by positivity
        have : 0 ≤ δ * m := by positivity
        nlinarith
      have hKm : 2 * K ≤ ((m + i : ℕ) : ℝ) := by push_cast; have : (0 : ℝ) ≤ i := Nat.cast_nonneg _; linarith
      obtain ⟨b1, b2, b3⟩ := h.sd (n := m + i) (by omega) (by omega) hK hKm hq
      have c1 : 2 * K / ((m + i : ℕ) : ℝ) ≤ κ / m := by
        push_cast; gcongr; linarith [show (0 : ℝ) ≤ i from Nat.cast_nonneg _]
      have c2 : d - κ * ((i + 1 : ℕ) : ℝ) / m ≤ Real.log (p (m + i + 2)) - Real.log (p (m + i + 1)) := by
        have : κ * ((i + 1 : ℕ) : ℝ) / m = κ * i / m + κ / m := by push_cast; ring
        linarith
      have c3 : κ * ((i + 1 : ℕ) : ℝ) / m ≤ d' / 2 := by
        have h1 : ((i + 1 : ℕ) : ℝ) ≤ I := by exact_mod_cast hi
        have h2 := h1.trans hI1
        rw [le_div_iff₀ (by positivity)] at h2
        rw [div_le_div_iff₀ hm0 (by norm_num)]; nlinarith
      have c4 : d' ≤ d := min_le_left _ _
      refine ⟨a2, b2, c2, ?_⟩
      show _ ≤ Real.log (p (m + i + 2))
      push_cast at c2 c3 ⊢
      linarith
  obtain ⟨-, a2, -, a4⟩ := key I le_rfl
  have a5 := Real.log_nonpos a2.le (h.le _)
  exact d_bound hκ hm0 hd hL (by have := Nat.lt_floor_add_one (d' * m / (4 * κ)); linarith) (by linarith) hbig

theorem step_down {n₀ : ℕ} {δ K κ L : ℝ} {p : ℕ → ℝ} (h : Reg n₀ δ K p) (hδ : 0 < δ) (hK : 0 ≤ K) (hκ : 0 < κ) (hκK : 4 * K ≤ κ) (hL : 0 ≤ L) {m : ℕ} (hm : 2 * n₀ + 2 ≤ m)
    (hκm : κ ≤ m) (hLm : L ≤ δ * m / 2) (hbig : 8 * (L + κ) < κ * m) (h0 : 0 < p (m + 1)) (hp : Real.exp (-L) ≤ p m) (hd : 0 < Real.log (p m) - Real.log (p (m + 1))) :
    (Real.log (p m) - Real.log (p (m + 1))) ^ 2 * m ≤ 8 * κ * (L + κ) := by
  set d := Real.log (p m) - Real.log (p (m + 1)) with hdd
  set d' := min d κ with hd'
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hd0 : 0 < d' := lt_min hd hκ
  set I := ⌊d' * m / (4 * κ)⌋₊ with hI
  have hI1 : (I : ℝ) ≤ d' * m / (4 * κ) := Nat.floor_le (by positivity)
  have hI2 : 4 * I ≤ m := by
    have h1 : (I : ℝ) ≤ m / 4 := by
      refine hI1.trans ?_
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : d' ≤ κ := min_le_right _ _
      nlinarith
    have : (4 : ℝ) * I ≤ m := by linarith
    exact_mod_cast this
  have hv : -L ≤ Real.log (p m) := by rw [Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hp)]; exact hp
  have key : ∀ i j : ℕ, j + i = m → i ≤ I → 0 < p j ∧ 0 < p (j + 1) ∧ d - κ * i / m ≤ Real.log (p j) - Real.log (p (j + 1)) ∧ Real.log (p m) + i * (d' / 2) ≤ Real.log (p j) := by
    intro i
    induction i with
    | zero => rintro j rfl _; exact ⟨(Real.exp_pos _).trans_le hp, h0, by simp [hdd], by simp⟩
    | succ i ih =>
      intro j hj hi
      obtain ⟨a1, a2, a3, a4⟩ := ih (j + 1) (by omega) (by omega)
      have hj2 : m ≤ 2 * j := by omega
      have hj2' : (m : ℝ) ≤ 2 * j := by exact_mod_cast hj2
      have hj0 : (0 : ℝ) < j := by linarith
      have hq : Real.exp (-(δ * j)) ≤ p (j + 1) := by
        rw [← Real.exp_log a1, Real.exp_le_exp]
        have : 0 ≤ (i : ℝ) * (d' / 2) := by positivity
        nlinarith
      obtain ⟨b1, b2, b3⟩ := h.sd (n := j) (by omega) (by omega) hK (by linarith) hq
      have c1 : 2 * K / (j : ℝ) ≤ κ / m := by
        rw [div_le_div_iff₀ hj0 hm0]; nlinarith
      have c2 : d - κ * ((i + 1 : ℕ) : ℝ) / m ≤ Real.log (p j) - Real.log (p (j + 1)) := by
        have : κ * ((i + 1 : ℕ) : ℝ) / m = κ * i / m + κ / m := by push_cast; ring
        rw [show j + 1 + 1 = j + 2 from rfl] at a3
        linarith
      have c3 : κ * ((i + 1 : ℕ) : ℝ) / m ≤ d' / 2 := by
        have h1 : ((i + 1 : ℕ) : ℝ) ≤ I := by exact_mod_cast hi
        have h2 := h1.trans hI1
        rw [le_div_iff₀ (by positivity)] at h2
        rw [div_le_div_iff₀ hm0 (by norm_num)]; nlinarith
      have c4 : d' ≤ d := min_le_left _ _
      refine ⟨b1, a1, c2, ?_⟩
      push_cast at c2 c3 ⊢
      linarith
  obtain ⟨a1, -, -, a4⟩ := key I (m - I) (by omega) le_rfl
  have a5 := Real.log_nonpos a1.le (h.le _)
  exact d_bound hκ hm0 hd hL (by have := Nat.lt_floor_add_one (d' * m / (4 * κ)); linarith) (by linarith) hbig

theorem log_sq_small (c : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, c * (1 + Real.log n) ^ 2 ≤ ε * n := by
  have h1 : Tendsto (fun x : ℝ => (1 + Real.log x) ^ 2 / x) atTop (𝓝 0) := by
    have a0 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 0 one_ne_zero
    have a1 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have a2 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
    have := (a0.add (a1.const_mul 2)).add a2
    simp only [mul_zero, add_zero] at this
    refine this.congr fun x => ?_
    simp only [one_mul, add_zero]; ring
  have h2 := (h1.comp tendsto_natCast_atTop_atTop).const_mul c
  rw [mul_zero] at h2
  filter_upwards [h2.eventually_le_const hε, eventually_ge_atTop 1] with n hn hn1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  simp only [Function.comp] at hn
  rw [← mul_div_assoc, div_le_iff₀ hn0] at hn; exact hn

/-- [Lemma 21.5] -/
theorem step_abs (n₀ : ℕ) {δ K A : ℝ} (hδ : 0 < δ) (hK : 0 ≤ K) (hA : 0 < A) : ∃ C > 0, ∃ m₀ : ℕ, ∀ p, Reg n₀ δ K p → ∀ m ≥ m₀,
    (Real.exp (-(A * (1 + Real.log m) ^ 2)) ≤ p m ∨ Real.exp (-(A * (1 + Real.log m) ^ 2)) ≤ p (m + 1)) →
    0 < p m ∧ 0 < p (m + 1) ∧ |Real.log (p (m + 1)) - Real.log (p m)| ≤ C * (1 + Real.log m) / Real.sqrt m := by
  set κ := 4 * K + 1 with hκ
  have hκ0 : 0 < κ := by positivity
  refine ⟨Real.sqrt (8 * κ * (A + κ)), by positivity, ?_⟩
  have e1 := log_sq_small A (show 0 < δ / 2 by positivity)
  have e2 := log_sq_small (8 * (A + κ)) (show 0 < κ / 2 by positivity)
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 (e1.and (e2.and (eventually_ge_atTop (2 * n₀ + 2 + ⌈κ⌉₊))))
  refine ⟨m₀, fun p h m hm hp => ?_⟩
  obtain ⟨f1, f2, f3⟩ := hm₀ m hm
  have hm1 : 1 ≤ m := by omega
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hκm : κ ≤ m := (Nat.le_ceil κ).trans (by exact_mod_cast (by omega : ⌈κ⌉₊ ≤ m))
  set l := 1 + Real.log m with hl
  have hl1 : 1 ≤ l := by have := Real.log_nonneg (show (1 : ℝ) ≤ m by exact_mod_cast hm1); linarith
  have hl2 : 1 ≤ l ^ 2 := one_le_pow₀ hl1
  set L := A * l ^ 2 with hL
  have hL0 : 0 ≤ L := by positivity
  have hLm : L ≤ δ * m / 2 := by linarith
  have hLk : L + κ ≤ (A + κ) * l ^ 2 := by nlinarith
  have hbig : 8 * (L + κ) < κ * m := by nlinarith
  have hexp : Real.exp (-(δ * m)) ≤ Real.exp (-L) := Real.exp_le_exp.2 (by nlinarith [mul_pos hδ hm0])
  have pos : 0 < p m ∧ 0 < p (m + 1) := by
    rcases hp with hp | hp
    · exact ⟨(Real.exp_pos _).trans_le hp, h.up m (by omega) (hexp.trans hp)⟩
    · exact ⟨(h.lc m (by omega) (hexp.trans hp)).1, (Real.exp_pos _).trans_le hp⟩
  refine ⟨pos.1, pos.2, ?_⟩
  have key : (Real.log (p (m + 1)) - Real.log (p m)) ^ 2 * m ≤ 8 * κ * (L + κ) := by
    rcases lt_trichotomy (Real.log (p (m + 1)) - Real.log (p m)) 0 with hd | hd | hd
    · have hp' : Real.exp (-L) ≤ p m := by
        rcases hp with hp | hp
        · exact hp
        · exact hp.trans ((Real.log_le_log_iff pos.2 pos.1).1 (by linarith))
      have := step_down h hδ hK hκ0 (by linarith) hL0 (m := m) (by omega) hκm hLm hbig pos.2 hp' (by linarith)
      rwa [← neg_sub, neg_sq] at this
    · rw [hd]; have : 0 ≤ 8 * κ * (L + κ) := by positivity
      simpa using this
    · have hp' : Real.exp (-L) ≤ p (m + 1) := by
        rcases hp with hp | hp
        · exact hp.trans ((Real.log_le_log_iff pos.1 pos.2).1 (by linarith))
        · exact hp
      exact step_up h hδ hK hκ0 (by linarith) hL0 (m := m) (by omega) hm1 hκm hLm hbig pos.1 hp' hd
  rw [le_div_iff₀ (Real.sqrt_pos.2 hm0)]
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [mul_pow, mul_pow, sq_abs, Real.sq_sqrt hm0.le, Real.sq_sqrt (by positivity)]
  calc _ ≤ 8 * κ * (L + κ) := key
    _ ≤ 8 * κ * ((A + κ) * l ^ 2) := by gcongr
    _ = _ := by ring

/-- the chain of steps -/
theorem win_abs (n₀ : ℕ) {δ K A : ℝ} (hδ : 0 < δ) (hK : 0 ≤ K) (hA : 0 < A) : ∃ C > 0, ∃ n₁ : ℕ, ∀ p, Reg n₀ δ K p → ∀ n ≥ n₁, ∀ k : ℕ, (k : ℝ) ≤ Real.sqrt n / Real.log n →
    (Real.exp (-(A * (1 + Real.log n) ^ 2)) ≤ p n ∨ Real.exp (-(A * (1 + Real.log n) ^ 2)) ≤ p (n + k)) →
    0 < p n ∧ 0 < p (n + k) ∧ |Real.log (p (n + k)) - Real.log (p n)| ≤ C * k * Real.log n / Real.sqrt n := by
  obtain ⟨C, hC, m₀, hs⟩ := step_abs n₀ hδ hK (show 0 < 2 * A by positivity)
  refine ⟨4 * C, by positivity, ?_⟩
  have e1 : ∀ᶠ n : ℕ in atTop, max 1 (4 * C / A) ≤ Real.log n := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 (e1.and (eventually_ge_atTop (max m₀ 1)))
  refine ⟨n₁, fun p h n hn k hk hp => ?_⟩
  obtain ⟨f1, f2⟩ := hn₁ n hn
  have hm₀ : m₀ ≤ n := (le_max_left _ _).trans f2
  have hn1 : 1 ≤ n := (le_max_right _ _).trans f2
  have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  set l := Real.log n with hl
  have hl1 : 1 ≤ l := (le_max_left _ _).trans f1
  have hlA : 4 * C ≤ A * l := by have := (le_max_right _ _).trans f1; rw [div_le_iff₀ hA] at this; linarith
  have hq : 1 ≤ Real.sqrt n := Real.one_le_sqrt.2 hn0
  have hq0 : 0 < Real.sqrt n := by linarith
  have hkn : (k : ℝ) ≤ n := by
    refine hk.trans ((div_le_self hq0.le hl1).trans ?_)
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ n by linarith)]
  set s := 4 * C * l / Real.sqrt n with hsdef
  have hs0 : 0 ≤ s := by positivity
  have hsk : ∀ i : ℕ, i ≤ k → i * s ≤ A * (1 + l) ^ 2 := fun i hi => by
    have h1 : (i : ℝ) ≤ Real.sqrt n / l := (Nat.cast_le.2 hi).trans hk
    calc (i : ℝ) * s ≤ Real.sqrt n / l * s := by gcongr
      _ = 4 * C := by rw [hsdef]; field_simp
      _ ≤ _ := by nlinarith
  -- one step
  have one : ∀ i : ℕ, i < k → (-(2 * A * (1 + l) ^ 2) ≤ Real.log (p (n + i)) ∧ 0 < p (n + i) ∨ -(2 * A * (1 + l) ^ 2) ≤ Real.log (p (n + i + 1)) ∧ 0 < p (n + i + 1)) →
      0 < p (n + i) ∧ 0 < p (n + i + 1) ∧ |Real.log (p (n + i + 1)) - Real.log (p (n + i))| ≤ s := by
    intro i hi hor
    have hi' : (i : ℝ) ≤ n := (Nat.cast_le.2 hi.le).trans hkn
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
    have g1 : l ≤ Real.log ((n + i : ℕ) : ℝ) := Real.log_le_log (by linarith) (by push_cast; linarith)
    have g2 : Real.log ((n + i : ℕ) : ℝ) ≤ l + 1 := by
      have : Real.log ((n + i : ℕ) : ℝ) ≤ Real.log (2 * n) := Real.log_le_log (by push_cast; linarith) (by push_cast; linarith)
      rw [Real.log_mul (by norm_num) (by linarith)] at this
      have := Real.log_two_lt_d9; linarith
    have g3 : (2 * A) * (1 + l) ^ 2 ≤ (2 * A) * (1 + Real.log ((n + i : ℕ) : ℝ)) ^ 2 := by gcongr
    obtain ⟨b1, b2, b3⟩ := hs p h (n + i) (by omega) (hor.imp (fun h => by rw [← Real.exp_log h.2, Real.exp_le_exp]; linarith [h.1]) (fun h => by rw [← Real.exp_log h.2, Real.exp_le_exp]; linarith [h.1]))
    refine ⟨b1, b2, b3.trans ?_⟩
    rw [hsdef]
    have g4 : Real.sqrt n ≤ Real.sqrt ((n + i : ℕ) : ℝ) := Real.sqrt_le_sqrt (by push_cast; linarith)
    calc _ ≤ C * (1 + (l + 1)) / Real.sqrt n := by gcongr
      _ ≤ _ := div_le_div_of_nonneg_right (by nlinarith) hq0.le
  have fin : 4 * C * k * l / Real.sqrt n = k * s := by rw [hsdef]; ring
  rw [fin]
  rcases hp with hp | hp
  · have p0 := (Real.exp_pos _).trans_le hp
    have v0 := (Real.le_log_iff_exp_le p0).2 hp
    have key : ∀ i : ℕ, i ≤ k → 0 < p (n + i) ∧ |Real.log (p (n + i)) - Real.log (p n)| ≤ i * s := by
      intro i
      induction i with
      | zero => intro _; exact ⟨p0, by simp⟩
      | succ i ih =>
        intro hi
        obtain ⟨a1, a2⟩ := ih (by omega)
        have a3 := hsk i (by omega)
        have a4 := (abs_le.1 a2).1
        obtain ⟨b1, b2, b3⟩ := one i (by omega) (Or.inl ⟨by linarith, a1⟩)
        refine ⟨b2, ?_⟩
        have := abs_sub_le (Real.log (p (n + i + 1))) (Real.log (p (n + i))) (Real.log (p n))
        push_cast; show |Real.log (p (n + i + 1)) - _| ≤ _; linarith
    exact ⟨p0, key k le_rfl⟩
  · have p0 := (Real.exp_pos _).trans_le hp
    have v0 := (Real.le_log_iff_exp_le p0).2 hp
    have key : ∀ i j : ℕ, j + i = k → 0 < p (n + j) ∧ |Real.log (p (n + k)) - Real.log (p (n + j))| ≤ i * s := by
      intro i
      induction i with
      | zero => rintro j rfl; exact ⟨p0, by simp⟩
      | succ i ih =>
        intro j hj
        obtain ⟨a1, a2⟩ := ih (j + 1) (by omega)
        have a3 := hsk i (by omega)
        have a4 := (abs_le.1 a2).2
        obtain ⟨b1, b2, b3⟩ := one j (by omega) (Or.inr ⟨by rw [show n + j + 1 = n + (j + 1) from rfl]; linarith, a1⟩)
        refine ⟨b1, ?_⟩
        have := abs_sub_le (Real.log (p (n + k))) (Real.log (p (n + j + 1))) (Real.log (p (n + j)))
        rw [show n + (j + 1) = n + j + 1 from rfl] at a2
        push_cast; linarith
    obtain ⟨a1, a2⟩ := key k 0 (by omega)
    exact ⟨a1, p0, a2⟩

end Fences.LS

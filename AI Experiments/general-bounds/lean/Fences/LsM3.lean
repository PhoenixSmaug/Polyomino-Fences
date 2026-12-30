import Fences.LsM2

/-! The tilted model [Proposition 22.4] -/

namespace Fences.LS
open Filter Topology MeasureTheory Finset GS GE ComplexConjugate
open Complex (I)

/-! ### congruence of the filled shapes -/

theorem fil_congr {P P' : Finset Cell} (a b c : Bool) (t : Cell) (h : fil P = fil P') :
    fil (P.image fun p => sym a b c p + t) = fil (P'.image fun p => sym a b c p + t) := by
  have hinj : Function.Injective fun p => sym a b c p + t := fun p q h => sym_inj a b c (add_right_cancel h)
  have hsurj : Function.Surjective fun p => sym a b c p + t := by
    obtain ⟨b', c', h1⟩ := sym_inv a b c
    obtain ⟨b'', c'', h2⟩ := sym_inv a b' c'
    intro q; refine ⟨sym a b' c' (q - t), ?_⟩
    have h3 := h2 (sym a b c (sym a b' c' (q - t)))
    rw [h1, h2] at h3
    simp only; rw [← h3, sub_add_cancel]
  have h8 : ∀ p q, Adj8 (sym a b c p + t) (sym a b c q + t) ↔ Adj8 p q := fun p q => (adj8_tr t _ _).trans (sym_adj8 a b c p q)
  have key : ∀ P : Finset Cell, ∀ p, (sym a b c p + t ∈ fil (P.image fun p => sym a b c p + t) ↔ p ∈ fil P) := fun P p => by
    unfold fil; rw [Set.mem_union, Set.mem_union, mem_coe, mem_coe]
    refine or_congr ?_ ⟨holes_image_inv hinj hsurj h8, holes_image hinj hsurj h8⟩
    rw [mem_image]; exact ⟨fun ⟨q, hq, e⟩ => hinj e ▸ hq, fun h => ⟨p, h, rfl⟩⟩
  ext q; obtain ⟨p, rfl⟩ := hsurj q
  simp only; rw [key, key, h]

/-! ### the weight -/

noncomputable def tcut (β q : ℝ) : ℝ := max 0 (min 1 ((1 + 2 * β - q) / β))
theorem tcut_nn (β q : ℝ) : 0 ≤ tcut β q := le_max_left _ _
theorem tcut_le (β q : ℝ) : tcut β q ≤ 1 := max_le zero_le_one (min_le_left _ _)
theorem tcut_one {β q : ℝ} (hβ : 0 < β) (h : q ≤ 1 + β) : tcut β q = 1 := by
  have : 1 ≤ (1 + 2 * β - q) / β := by rw [le_div_iff₀ hβ]; linarith
  unfold tcut; rw [min_eq_left this]; norm_num
theorem tcut_zero {β q : ℝ} (hβ : 0 < β) (h : 1 + 2 * β ≤ q) : tcut β q = 0 := by
  have : (1 + 2 * β - q) / β ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hβ.le
  unfold tcut; rw [max_eq_left ((min_le_right _ _).trans this)]
theorem tcut_lip {β q q' : ℝ} (hβ : 0 < β) : |tcut β q - tcut β q'| ≤ |q - q'| / β := by
  unfold tcut
  have h1 := abs_max_sub_max_le_max (0 : ℝ) (min 1 ((1 + 2 * β - q) / β)) 0 (min 1 ((1 + 2 * β - q') / β))
  have h2 := abs_min_sub_min_le_max (1 : ℝ) ((1 + 2 * β - q) / β) 1 ((1 + 2 * β - q') / β)
  refine (h1.trans (max_le (by rw [sub_self, abs_zero]; exact abs_nonneg _) le_rfl)).trans ((h2.trans (max_le (by rw [sub_self, abs_zero]; exact abs_nonneg _) le_rfl)).trans ?_)
  rw [← sub_div, abs_div, abs_of_pos hβ, show 1 + 2 * β - q - (1 + 2 * β - q') = -(q - q') by ring, abs_neg]

/-- the exponent -/
noncomputable def tlE (D β : ℝ) (S : Set Cell) : ℝ := D * (1 + Real.log (dF (fun v => ‖v‖) S)) ^ 2 * tcut β (dF (hW Wq) S / dF (fun v => ‖v‖) S)
open Classical in
noncomputable def tg (D β : ℝ) (S : Set Cell) : ℝ := if ∃ P, Connected Adj4 P ∧ S = fil P then Real.exp (tlE D β S) else 1

theorem tlE_fil (D β : ℝ) (P : Finset Cell) : tlE D β (fil P) = D * (1 + Real.log (ell P)) ^ 2 * tcut β (dW Wq P / ell P) := by
  unfold tlE; rw [← dN_fil, ← dN_fil, ← ell_dN, ← dW_eq]
theorem tg_fil (D β : ℝ) {P : Finset Cell} (hP : Connected Adj4 P) : tg D β (fil P) = Real.exp (D * (1 + Real.log (ell P)) ^ 2 * tcut β (dW Wq P / ell P)) := by
  unfold tg; rw [ite_eq_left ⟨P, hP, rfl⟩, tlE_fil]

theorem tg_congr (D β : ℝ) {P Q : Finset Cell} (h : Congruent P Q) : tg D β (fil P) = tg D β (fil Q) := by
  have key : ∀ {P Q : Finset Cell}, Congruent P Q → ∀ P', Connected Adj4 P' → fil P = fil P' → tg D β (fil P) = tg D β (fil Q) := fun {P Q} h P' hP' e => by
    obtain ⟨a, b, c, t, rfl⟩ := h
    have h1 : Congruent P' (P'.image fun p => sym a b c p + t) := ⟨a, b, c, t, rfl⟩
    have h2 : IsPolyomino P'.card P' := ⟨rfl, hP'⟩
    have h3 := poly_congr h1 h2
    rw [← fil_congr a b c t e.symm, e, tg_fil D β hP', tg_fil D β h3.2, ell_dN, ell_dN, dW_eq, dW_eq, dN_congr h1 h2 norm_inv, dN_congr h1 h2 (hW_inv Wq_body)]
  by_cases h1 : ∃ P', Connected Adj4 P' ∧ fil P = fil P'
  · obtain ⟨P', h2, h3⟩ := h1; exact key h P' h2 h3
  · by_cases h2 : ∃ P', Connected Adj4 P' ∧ fil Q = fil P'
    · obtain ⟨P', h3, h4⟩ := h2; exact (key h.symm P' h3 h4).symm
    · unfold tg; rw [ite_eq_right h1, ite_eq_right h2]

/-! ### continuity -/

theorem dN_haus {n m : ℕ} {P Q : Finset Cell} (hP : IsPolyomino n P) (hQ : IsPolyomino m Q) {N : ℂ → ℝ} (hN : Inv4 N) {c : ℝ} (hc : 0 ≤ c) (hl : ∀ v w, N v ≤ N w + c * ‖v - w‖) :
    dN N P ≤ dN N Q + c * Metric.hausdorffDist (refs P) (refs Q) := by
  have ne : ∀ {n : ℕ} {P : Finset Cell}, IsPolyomino n P → (refs P).Nonempty := fun hP => by obtain ⟨v, hv, -⟩ := ell_attain hP; exact ⟨v, hv⟩
  obtain ⟨v, hv, e⟩ := dN_attain hP hN
  have hfin : Metric.hausdorffEDist (refs P) (refs Q) ≠ ⊤ := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (ne hP) (ne hQ) (refs_fin hP).isBounded (refs_fin hQ).isBounded
  obtain ⟨w, hw, e2⟩ := (refs_fin hQ).isCompact.exists_infDist_eq_dist (ne hQ) v
  have h1 := Metric.infDist_le_hausdorffDist_of_mem hv hfin
  rw [e2, dist_eq_norm] at h1
  rw [e]
  calc N v ≤ N w + c * ‖v - w‖ := hl v w
    _ ≤ _ := add_le_add (le_dN hQ hN hw) (by gcongr)

theorem ell_haus {P Q : Finset Cell} (hP : Connected Adj4 P) (hQ : Connected Adj4 Q) : ell P ≤ ell Q + Metric.hausdorffDist (refs P) (refs Q) := by
  have := dN_haus (P := P) (Q := Q) ⟨rfl, hP⟩ ⟨rfl, hQ⟩ norm_inv zero_le_one (fun v w => by
    have := norm_add_le w (v - w); rw [add_sub_cancel] at this; linarith)
  rwa [one_mul, ← ell_dN, ← ell_dN] at this
theorem dq_haus {P Q : Finset Cell} (hP : Connected Adj4 P) (hQ : Connected Adj4 Q) : dW Wq P ≤ dW Wq Q + 2 * Metric.hausdorffDist (refs P) (refs Q) :=
  dN_haus (P := P) (Q := Q) ⟨rfl, hP⟩ ⟨rfl, hQ⟩ (hW_inv Wq_body) zero_le_two (fun v w => by
    have := hW_add Wq_body w (v - w); rw [add_sub_cancel] at this; linarith [Wq_le (v - w)])

theorem dq_two {n : ℕ} {P : Finset Cell} (hP : IsPolyomino n P) : 0 ≤ dW Wq P ∧ dW Wq P ≤ 2 * ell P := by
  obtain ⟨v, hv, e⟩ := dN_attain hP (hW_inv Wq_body)
  rw [dW_eq, e]; exact ⟨hW_nonneg Wq_body v, (Wq_le v).trans (by have := ell_ge hP hv; linarith)⟩

/-- the calculation for (b) -/
theorem tilt_calc {D β l l' d d' ρ : ℝ} (hD : 0 ≤ D) (hβ : 0 < β) (hρ : 0 ≤ ρ) (hl' : 1 ≤ l') (h2 : 2 * (1 + ρ) ≤ l) (e1 : |l - l'| ≤ ρ) (e2 : |d - d'| ≤ 2 * ρ) (hd : 0 ≤ d') (hd2 : d' ≤ 2 * l') :
    |D * (1 + Real.log l) ^ 2 * tcut β (d / l) - D * (1 + Real.log l') ^ 2 * tcut β (d' / l')| ≤ D * (4 / β + 6) * ρ * (1 + Real.log l) ^ 2 / l := by
  have hl0 : 0 < l := by linarith
  have hl0' : 0 < l' := by linarith
  set x := 1 + Real.log l with hx
  set y := 1 + Real.log l' with hy
  have hx1 : 1 ≤ x := by have := Real.log_nonneg (show 1 ≤ l by linarith); linarith
  have hy1 : 1 ≤ y := by have := Real.log_nonneg hl'; linarith
  have a1 := abs_le.1 e1
  -- the logarithms
  have b1 : |x - y| ≤ 2 * ρ / l := by
    have c1 : Real.log l' - Real.log l ≤ ρ / l := by
      rw [← Real.log_div hl0'.ne' hl0.ne']
      refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
      rw [div_sub_one hl0.ne']; gcongr; linarith
    have c2 : Real.log l - Real.log l' ≤ 2 * ρ / l := by
      rw [← Real.log_div hl0.ne' hl0'.ne']
      refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
      rw [div_sub_one hl0'.ne', div_le_div_iff₀ hl0' hl0]
      calc (l - l') * l ≤ ρ * l := by gcongr; exact a1.2
        _ ≤ ρ * (2 * l') := by gcongr; linarith
        _ = _ := by ring
    have c3 : ρ / l ≤ 2 * ρ / l := by gcongr; linarith
    rw [abs_le]; constructor <;> linarith
  have hr1 : 2 * ρ / l ≤ 1 := by rw [div_le_one hl0]; linarith
  have b2 : |x ^ 2 - y ^ 2| ≤ 6 * ρ / l * x ^ 2 := by
    have c1 := abs_le.1 (b1.trans hr1)
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (by linarith : 0 ≤ x + y)]
    calc (x + y) * |x - y| ≤ (3 * x) * (2 * ρ / l) := by gcongr; linarith
      _ = 6 * ρ / l * x := by ring
      _ ≤ _ := by gcongr; nlinarith
  -- the quotients
  have b3 : |d / l - d' / l'| ≤ 4 * ρ / l := by
    have c1 : d / l - d' / l' = ((d - d') * l' + d' * (l' - l)) / (l * l') := by field_simp; ring
    rw [c1, abs_div, abs_of_pos (mul_pos hl0 hl0'), div_le_div_iff₀ (by positivity) hl0]
    have c2 : |(d - d') * l' + d' * (l' - l)| ≤ 2 * ρ * l' + 2 * l' * ρ := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_pos hl0']; gcongr
      · rw [abs_mul, abs_of_nonneg hd, abs_sub_comm]; gcongr
    calc _ ≤ (2 * ρ * l' + 2 * l' * ρ) * l := by gcongr
      _ = _ := by ring
  have b4 : |tcut β (d / l) - tcut β (d' / l')| ≤ 4 * ρ / l / β := (tcut_lip hβ).trans (by gcongr)
  have e : D * x ^ 2 * tcut β (d / l) - D * y ^ 2 * tcut β (d' / l') = D * (x ^ 2 * (tcut β (d / l) - tcut β (d' / l')) + (x ^ 2 - y ^ 2) * tcut β (d' / l')) := by ring
  rw [e, abs_mul, abs_of_nonneg hD]
  have b5 : |x ^ 2 * (tcut β (d / l) - tcut β (d' / l')) + (x ^ 2 - y ^ 2) * tcut β (d' / l')| ≤ x ^ 2 * (4 * ρ / l / β) + 6 * ρ / l * x ^ 2 * 1 := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (sq_nonneg x)]; gcongr
    · rw [abs_mul, abs_of_nonneg (tcut_nn _ _)]; gcongr
      · exact tcut_nn _ _
      · exact tcut_le _ _
  calc _ ≤ D * (x ^ 2 * (4 * ρ / l / β) + 6 * ρ / l * x ^ 2 * 1) := by gcongr
    _ = _ := by field_simp

/-! ### the statement -/

theorem tilt_main {β : ℝ} (hβ : 0 < β) : ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ n : ℕ in atTop, 1 ≤ Ew n (fun P => tg D β (fil P)) ell ∧ 0 ≤ Ew n (fun P => tg D β (fil P)) (dW Wq) ∧
    Ew n (fun P => tg D β (fil P)) (dW Wq) ≤ (1 + 3 * β) * Ew n (fun P => tg D β (fil P)) ell := by
  classical
  obtain ⟨C, hC1, hC⟩ := long_many hβ
  refine ⟨32 * C, by linarith, ?_⟩
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (2 / β)
  filter_upwards [hC, eventually_ge_atTop (N₀ + 256)] with n ⟨S, hS, hS1, hS2⟩ hn
  have hn0 : (256 : ℝ) ≤ n := by exact_mod_cast (by omega : 256 ≤ n)
  have hnβ : 2 / β ≤ n := hN₀.trans (by exact_mod_cast (by omega : N₀ ≤ n))
  set g : Finset Cell → ℝ := fun P => tg (32 * C) β (fil P) with hg
  have hpol : ∀ P ∈ FA n, IsPolyomino n P := fun P hP => (mem_FA.1 hP).1
  have hge : ∀ P ∈ FA n, g P = Real.exp (32 * C * (1 + Real.log (ell P)) ^ 2 * tcut β (dW Wq P / ell P)) := fun P hP => tg_fil _ _ (hpol P hP).2
  have hg1 : ∀ P ∈ FA n, 1 ≤ g P := fun P hP => by
    rw [hge P hP]; exact Real.one_le_exp (mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (tcut_nn _ _))
  set X := (1 + Real.log n) ^ 2 with hX
  have hlogn : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  set Z := ∑ P ∈ FA n, g P with hZ
  have han : (0 : ℝ) < a n := by exact_mod_cast a_pos (by omega)
  -- the total weight
  have hZl : a n * Real.exp X ≤ Z := by
    have h1 : ∀ P ∈ S, Real.exp (2 * C * X) ≤ g P := fun P hP => by
      have hP' := hpol P (hS hP)
      have hl := ell_pos hP'
      rw [hge P (hS hP), tcut_one hβ (by rw [div_le_iff₀ (by linarith)]; exact hS2 P hP), mul_one, Real.exp_le_exp]
      have h2 : Real.sqrt (Real.sqrt n) ≤ ell P := by
        have h3 := ell_sqrt hP'
        have h4 : 16 ≤ Real.sqrt n := Real.le_sqrt_of_sq_le (by linarith)
        have h5 : 4 ≤ Real.sqrt (Real.sqrt n) := Real.le_sqrt_of_sq_le (by linarith)
        have h6 := Real.sq_sqrt (Real.sqrt_nonneg (n : ℝ))
        nlinarith
      have h3 : Real.log n / 4 ≤ Real.log (ell P) := by
        have h4 := Real.log_le_log (Real.sqrt_pos.2 (Real.sqrt_pos.2 (by linarith))) h2
        rw [Real.log_sqrt (Real.sqrt_nonneg _), Real.log_sqrt (by linarith)] at h4; linarith
      have h4 : (1 + Real.log n) ^ 2 ≤ (4 * (1 + Real.log (ell P))) ^ 2 := by gcongr; linarith
      calc 2 * C * X ≤ 2 * C * (4 * (1 + Real.log (ell P))) ^ 2 := by gcongr
        _ = _ := by ring
    calc a n * Real.exp X ≤ a n * Real.exp (-(C * X)) * Real.exp (2 * C * X) := by
          rw [mul_assoc, ← Real.exp_add]; gcongr; nlinarith [sq_nonneg (1 + Real.log n)]
      _ ≤ S.card * Real.exp (2 * C * X) := by gcongr
      _ = ∑ _P ∈ S, Real.exp (2 * C * X) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ P ∈ S, g P := sum_le_sum h1
      _ ≤ Z := sum_le_sum_of_subset_of_nonneg hS fun P hP _ => zero_le_one.trans (hg1 P hP)
  have hexp : (n : ℝ) ^ 2 ≤ Real.exp X := by
    calc (n : ℝ) ^ 2 = Real.exp (2 * Real.log n) := by rw [show 2 * Real.log n = ((2 : ℕ) : ℝ) * Real.log n by norm_num, Real.exp_nat_mul, Real.exp_log (by linarith)]
      _ ≤ _ := by apply Real.exp_le_exp.2; rw [hX]; nlinarith
  have hbad : 2 * n * a n ≤ β * Z := by
    have h1 : 2 * (n : ℝ) ≤ β * n ^ 2 := by
      rw [div_le_iff₀ hβ] at hnβ
      calc 2 * (n : ℝ) ≤ n * β * n := by gcongr
        _ = _ := by ring
    calc 2 * n * (a n : ℝ) ≤ β * n ^ 2 * a n := by gcongr
      _ = β * (a n * n ^ 2) := by ring
      _ ≤ β * (a n * Real.exp X) := by gcongr
      _ ≤ _ := by gcongr
  have hZ0 : 0 < Z := lt_of_lt_of_le (by positivity) hZl
  have hEl : Z ≤ ∑ P ∈ FA n, g P * ell P := sum_le_sum fun P hP => by have := hg1 P hP; have := ell_pos (hpol P hP); nlinarith
  refine ⟨?_, ?_, ?_⟩
  · rw [Ew_eq, le_div_iff₀ hZ0, one_mul]; exact hEl
  · rw [Ew_eq]; exact div_nonneg (sum_nonneg fun P hP => mul_nonneg (zero_le_one.trans (hg1 P hP)) (dq_two (hpol P hP)).1) hZ0.le
  · rw [Ew_eq, Ew_eq, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hZ0.le
    have h1 : ∀ P ∈ FA n, g P * dW Wq P ≤ (1 + 2 * β) * (g P * ell P) + 2 * n := fun P hP => by
      have hl := ell_pos (hpol P hP); have hg0 := hg1 P hP
      by_cases hq : dW Wq P ≤ (1 + 2 * β) * ell P
      · have : g P * dW Wq P ≤ g P * ((1 + 2 * β) * ell P) := by gcongr
        nlinarith
      · push Not at hq
        have h2 : g P = 1 := by
          rw [hge P hP, tcut_zero hβ (by rw [le_div_iff₀ (by linarith)]; exact hq.le), mul_zero, Real.exp_zero]
        have h3 := (dq_two (hpol P hP)).2; have h4 := ell_card (hpol P hP)
        have h5 : 0 ≤ (1 + 2 * β) * (1 * ell P) := by positivity
        rw [h2]; linarith
    calc _ ≤ ∑ P ∈ FA n, ((1 + 2 * β) * (g P * ell P) + 2 * n) := sum_le_sum h1
      _ = (1 + 2 * β) * ∑ P ∈ FA n, g P * ell P + 2 * n * a n := by rw [sum_add_distrib, ← mul_sum, sum_const, FA_card, nsmul_eq_mul]; ring
      _ ≤ (1 + 2 * β) * ∑ P ∈ FA n, g P * ell P + β * ∑ P ∈ FA n, g P * ell P := by
          have := hbad.trans (mul_le_mul_of_nonneg_left hEl hβ.le); linarith
      _ = _ := by ring

theorem tilt_statement : TiltStatement := by
  classical
  intro η hη
  set β := min (1 / 2) η with hβd
  have hβ : 0 < β := by positivity
  have hβ1 : β ≤ 1 / 2 := min_le_left _ _
  have hβη : β ≤ η := min_le_right _ _
  obtain ⟨D, hD, hmain⟩ := tilt_main hβ
  have hC0 : 0 ≤ D * (4 / β + 6) := by positivity
  refine ⟨tg D β, D * (4 / β + 6) + D + 2, fun S => ?_, fun P Q h => tg_congr D β h, fun P hP => ?_, fun P Q ρ hP hQ hH hl => ?_, ?_⟩
  · unfold tg; split_ifs
    · refine Real.one_le_exp (mul_nonneg (mul_nonneg hD (sq_nonneg _)) (tcut_nn _ _))
    · exact le_rfl
  · rw [tg_fil D β hP, Real.exp_le_exp]
    have hP' : IsPolyomino P.card P := ⟨rfl, hP⟩
    have h1 := ell_pos hP'
    have h2 : Real.log (ell P) ≤ Real.log P.card := Real.log_le_log (by linarith) (ell_card hP')
    have h3 := Real.log_nonneg h1
    calc _ ≤ D * (1 + Real.log (ell P)) ^ 2 * 1 := by gcongr; exact tcut_le _ _
      _ = D * (1 + Real.log (ell P)) ^ 2 := mul_one _
      _ ≤ D * (1 + Real.log P.card) ^ 2 := by gcongr
      _ ≤ _ := by gcongr; linarith
  · have hρ : 0 ≤ ρ := Metric.hausdorffDist_nonneg.trans hH
    rw [tg_fil D β hP, tg_fil D β hQ, Real.log_exp, Real.log_exp]
    have h1 := ell_haus hP hQ; have h2 := ell_haus hQ hP; have h3 := dq_haus hP hQ; have h4 := dq_haus hQ hP
    rw [Metric.hausdorffDist_comm] at h2 h4
    have hQ' : IsPolyomino Q.card Q := ⟨rfl, hQ⟩
    have h5 : 2 * (1 + ρ) ≤ ell P := le_trans (by gcongr; linarith) hl
    refine (tilt_calc hD hβ hρ (ell_pos hQ') h5 (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (dq_two hQ').1 (dq_two hQ').2).trans ?_
    have h6 : 0 < ell P := by linarith
    gcongr
    · linarith
    · linarith
  · filter_upwards [hmain] with n ⟨h1, h0, h2⟩
    rw [div_le_iff₀ (by positivity)]
    refine (csInf_le (quot_bdd _) ⟨Wq, Wq_body, rfl⟩).trans ?_
    have hA := Wq_area
    rw [div_le_iff₀ (by linarith)]
    set E := Ew n (fun P => tg D β (fil P)) ell
    calc _ ≤ ((1 + 3 * β) * E) ^ 2 := by gcongr
      _ = (1 + 3 * β) ^ 2 * E ^ 2 := by ring
      _ ≤ (1 + 16 * η) * E ^ 2 := by gcongr; nlinarith
      _ = (1 / 16 + η) * E ^ 2 * (4 * 4) := by ring
      _ ≤ _ := by gcongr

end Fences.LS
#print axioms Fences.LS.tilt_statement

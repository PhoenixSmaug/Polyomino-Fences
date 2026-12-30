import Fences.LsK1
import Fences.LsH4

/-! [Lemma 24.6], the domain, and [Lemma 24.5] -/

namespace Fences.LS
open Filter Topology Finset GS ComplexConjugate
open Complex (I)
open scoped ENNReal

variable {z : ℝ}

theorem term_le (hz : 0 < z) (hzc : z < zc) {u : ℂ} (hu : u ∈ Dz z) (x : Cell) : Gz z x * eh u x ≤ (chw (zw z) u).toReal := by
  rw [Dz_iff hz hzc] at hu
  have h1 : Gw (zw z) x * ENNReal.ofReal (eh u x) ≤ chw (zw z) u := by unfold chw; exact ENNReal.le_tsum (f := fun x => Gw (zw z) x * ENNReal.ofReal (eh u x)) x
  rw [Gw_eq hz hzc, ← ENNReal.ofReal_mul (Gz_nn hz x)] at h1
  exact (ENNReal.ofReal_le_iff_le_toReal hu).1 h1

/-- an interior point has a splitting test -/
theorem dom_test (hz : 0 < z) (hzc : z < zc) {h : ℂ} (hh : h ∈ _root_.interior (Dz z)) : ∃ S : Finset Cell, (0, 0) ∈ S ∧ PhiS z S h < 1 := by
  classical
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hh)
  set ρ := r / 4 with hρ
  have hρ0 : 0 < ρ := by positivity
  let sg : Bool → ℝ := fun b => if b then ρ else -ρ
  let u : Bool × Bool → ℂ := fun b => h + ⟨sg b.1, sg b.2⟩
  have hsg : ∀ b, |sg b| = ρ := fun b => by simp only [sg]; split_ifs; exacts [abs_of_pos hρ0, by rw [abs_neg, abs_of_pos hρ0]]
  have hu : ∀ b, u b ∈ Dz z := fun b => hball (by
    rw [Metric.mem_ball, dist_eq_norm]
    have : u b - h = ⟨sg b.1, sg b.2⟩ := by simp only [u]; ring
    rw [this]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    simp only [hsg]; linarith)
  set M := ∑ b : Bool × Bool, (chw (zw z) (u b)).toReal with hM
  have hM0 : 0 ≤ M := sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  -- exponential decay
  have dec : ∀ y : Cell, Gz z y * eh h y ≤ M * Real.exp (-(ρ * (|(y.1 : ℝ)| + |(y.2 : ℝ)|))) := fun y => by
    let b : Bool × Bool := (decide (0 ≤ y.1), decide (0 ≤ y.2))
    have h1 := (term_le hz hzc (hu b) y).trans (single_le_sum (f := fun b => (chw (zw z) (u b)).toReal) (fun _ _ => ENNReal.toReal_nonneg) (mem_univ b))
    have h2 : eh (u b) y = eh h y * Real.exp (ρ * (|(y.1 : ℝ)| + |(y.2 : ℝ)|)) := by
      unfold eh; rw [← Real.exp_add]; congr 1
      have s1 : sg b.1 * y.1 = ρ * |(y.1 : ℝ)| := by
        simp only [sg, b]; by_cases c : 0 ≤ y.1
        · have : (0 : ℝ) ≤ y.1 := by exact_mod_cast c
          simp [c, abs_of_nonneg this]
        · have : (y.1 : ℝ) < 0 := by exact_mod_cast not_le.1 c
          simp [c, abs_of_neg this]
      have s2 : sg b.2 * y.2 = ρ * |(y.2 : ℝ)| := by
        simp only [sg, b]; by_cases c : 0 ≤ y.2
        · have : (0 : ℝ) ≤ y.2 := by exact_mod_cast c
          simp [c, abs_of_nonneg this]
        · have : (y.2 : ℝ) < 0 := by exact_mod_cast not_le.1 c
          simp [c, abs_of_neg this]
      have e : ip (u b) (pt y) = ip h (pt y) + (sg b.1 * y.1 + sg b.2 * y.2) := by simp only [u]; simp [ip, pt]; ring
      rw [e, s1, s2]; ring
    rw [h2] at h1
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]; linarith
  -- large boxes
  have hlim : Tendsto (fun L : ℕ => 4 * (2 * (L : ℝ) + 1) ^ 2 * (Real.exp (2 * ‖h‖) * M) * Real.exp (-(ρ * L))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun L : ℕ => (L : ℝ) ^ 2 * Real.exp (-(ρ * L))) atTop (𝓝 0) := by
      have := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 2 (r := Real.exp (-ρ)) (by rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]; linarith)
      refine this.tendsto_atTop_zero.congr fun L => ?_
      rw [← Real.exp_nat_mul]; congr 2; ring
    have h2 := h1.const_mul (36 * (Real.exp (2 * ‖h‖) * M))
    rw [mul_zero] at h2
    refine squeeze_zero' (Eventually.of_forall fun L => by positivity) ?_ h2
    filter_upwards [eventually_ge_atTop 1] with L hL
    have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
    have h3 : (2 * (L : ℝ) + 1) ^ 2 ≤ 9 * (L : ℝ) ^ 2 := by nlinarith
    calc _ ≤ 4 * (9 * (L : ℝ) ^ 2) * (Real.exp (2 * ‖h‖) * M) * Real.exp (-(ρ * L)) := by gcongr
      _ = _ := by ring
  obtain ⟨L, hL⟩ := (hlim.eventually_lt_const (show (0 : ℝ) < 1 by norm_num)).exists
  let S : Finset Cell := Icc (-(L : ℤ)) L ×ˢ Icc (-(L : ℤ)) L
  refine ⟨S, by simp [S], lt_of_le_of_lt ?_ hL⟩
  have hdir : ∀ k : Fin 4, ip h (pt (dir k)) ≤ 2 * ‖h‖ := fun k => by
    have := ip_leb h (pt (dir k))
    have h2 : ‖pt (dir k)‖ ≤ 2 := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      fin_cases k <;> simp [dir, pt]
    nlinarith [norm_nonneg h]
  have hterm : ∀ y ∈ S, ∀ k : Fin 4, (if y + dir k ∈ S then 0 else Gz z y * Real.exp (ip h (pt (y + dir k)))) ≤ Real.exp (2 * ‖h‖) * M * Real.exp (-(ρ * L)) := fun y hy k => by
    split_ifs with hk
    · positivity
    · have e : Real.exp (ip h (pt (y + dir k))) = eh h y * Real.exp (ip h (pt (dir k))) := by unfold eh; rw [← Real.exp_add]; congr 1; simp [ip, pt]; ring
      have hyL : (L : ℝ) ≤ |(y.1 : ℝ)| + |(y.2 : ℝ)| := by
        simp only [S, mem_product, mem_Icc] at hy hk
        have : (L : ℤ) ≤ |y.1| + |y.2| := by
          have d : (dir k).1 = 1 ∧ (dir k).2 = 0 ∨ (dir k).1 = 0 ∧ (dir k).2 = 1 ∨ (dir k).1 = -1 ∧ (dir k).2 = 0 ∨ (dir k).1 = 0 ∧ (dir k).2 = -1 := by fin_cases k <;> simp [dir]
          simp only [Prod.fst_add, Prod.snd_add] at hk
          rcases abs_cases y.1 with ⟨a, _⟩ | ⟨a, _⟩ <;> rcases abs_cases y.2 with ⟨b, _⟩ | ⟨b, _⟩ <;> omega
        exact_mod_cast this
      rw [e, ← mul_assoc]
      have h1 : Real.exp (-(ρ * (|(y.1 : ℝ)| + |(y.2 : ℝ)|))) ≤ Real.exp (-(ρ * L)) := by gcongr
      calc _ ≤ M * Real.exp (-(ρ * L)) * Real.exp (2 * ‖h‖) := by
            exact mul_le_mul ((dec y).trans (by gcongr)) (Real.exp_le_exp.2 (hdir k)) (Real.exp_pos _).le (by positivity)
        _ = _ := by ring
  unfold PhiS
  refine (sum_le_sum fun y hy => sum_le_sum fun k _ => hterm y hy k).trans (le_of_eq ?_)
  have hc : (S.card : ℝ) = (2 * L + 1) ^ 2 := by
    have : S.card = (2 * L + 1) ^ 2 := by simp only [S, card_product, Int.card_Icc]; rw [show ((L : ℤ) + 1 - -(L : ℤ)).toNat = 2 * L + 1 by omega]; ring
    rw [this]; push_cast; ring
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; rw [hc]; push_cast; ring

theorem simon_statement : SimonStatement := fun z hz hzc => by
  refine ⟨fun S h0 x hx => simon_ineq hz hzc h0 hx, ?_⟩
  ext h; constructor
  · exact fun hh => dom_test hz hzc hh
  · rintro ⟨S, h0, hS⟩
    rw [mem_interior_iff_mem_nhds]
    have hc : Continuous fun h => PhiS z S h := by
      unfold PhiS
      refine continuous_finset_sum _ fun y _ => continuous_finset_sum _ fun k _ => ?_
      split_ifs
      · exact continuous_const
      · unfold ip; fun_prop
    filter_upwards [hc.continuousAt.eventually_lt_const hS] with u hu using test_dom hz hzc h0 hu

/-! ### symmetries and shape of the domain -/

theorem Gw_sym (w : ℕ → ℝ≥0∞) (s a b : Bool) (x : Cell) : Gw w (sym s a b x) ≤ Gw w x := by
  classical
  -- the inverse symmetry
  obtain ⟨s', a', b', hinv, -⟩ : ∃ s' a' b' : Bool, (∀ p : Cell, sym s' a' b' (sym s a b p) = p) ∧ True := by
    cases s <;> cases a <;> cases b
    · exact ⟨false, false, false, fun p => by simp [sym], trivial⟩
    · exact ⟨false, false, true, fun p => by simp [sym], trivial⟩
    · exact ⟨false, true, false, fun p => by simp [sym], trivial⟩
    · exact ⟨false, true, true, fun p => by simp [sym], trivial⟩
    · exact ⟨true, false, false, fun p => by simp [sym], trivial⟩
    · exact ⟨true, true, false, fun p => by simp [sym], trivial⟩
    · exact ⟨true, false, true, fun p => by simp [sym], trivial⟩
    · exact ⟨true, true, true, fun p => by simp [sym], trivial⟩
  have h0 : sym s' a' b' (0, 0) = (0, 0) := by cases s' <;> cases a' <;> cases b' <;> simp [sym]
  let f : Px (sym s a b x) → Px x := fun P => ⟨P.1.image (sym s' a' b'), (sym_con s' a' b' P.2.1).1, mem_image.2 ⟨_, P.2.2.1, h0⟩, mem_image.2 ⟨_, P.2.2.2, hinv x⟩⟩
  have hinj : Function.Injective (sym s' a' b') := by
    intro p q h; cases s' <;> cases a' <;> cases b' <;> simp [sym, Prod.ext_iff] at h ⊢ <;> omega
  have hf : Function.Injective f := fun P Q h => Subtype.ext (image_injective hinj (congrArg (fun t : Px x => t.1) h))
  unfold Gw
  refine le_trans (le_of_eq (tsum_congr fun P => ?_)) (ENNReal.tsum_comp_le_tsum_of_injective hf fun P : Px x => w P.1.card)
  simp only [f]; rw [card_image_of_injective _ hinj]

theorem Gw_sym_eq (w : ℕ → ℝ≥0∞) (x : Cell) : Gw w (x.1, -x.2) = Gw w x ∧ Gw w (-x.1, x.2) = Gw w x ∧ Gw w (x.2, x.1) = Gw w x := by
  have e1 : ∀ x : Cell, Gw w (x.1, -x.2) ≤ Gw w x := fun x => by have := Gw_sym w false false true x; simpa [sym] using this
  have e2 : ∀ x : Cell, Gw w (-x.1, x.2) ≤ Gw w x := fun x => by have := Gw_sym w false true false x; simpa [sym] using this
  have e3 : ∀ x : Cell, Gw w (x.2, x.1) ≤ Gw w x := fun x => by have := Gw_sym w true false false x; simpa [sym] using this
  exact ⟨le_antisymm (e1 x) (by have := e1 (x.1, -x.2); simpa using this), le_antisymm (e2 x) (by have := e2 (-x.1, x.2); simpa using this), le_antisymm (e3 x) (e3 (x.2, x.1))⟩

theorem chw_sym (w : ℕ → ℝ≥0∞) (h : ℂ) : chw w (conj h) = chw w h ∧ chw w ⟨-h.re, h.im⟩ = chw w h ∧ chw w ⟨h.im, h.re⟩ = chw w h := by
  refine ⟨?_, ?_, ?_⟩
  · let e : Cell ≃ Cell := ⟨fun x => (x.1, -x.2), fun x => (x.1, -x.2), fun x => by simp, fun x => by simp⟩
    unfold chw; rw [← e.tsum_eq]; refine tsum_congr fun x => ?_
    show Gw w (x.1, -x.2) * _ = _
    rw [(Gw_sym_eq w x).1]; congr 2; unfold eh; congr 1; simp [ip, pt, e]
  · let e : Cell ≃ Cell := ⟨fun x => (-x.1, x.2), fun x => (-x.1, x.2), fun x => by simp, fun x => by simp⟩
    unfold chw; rw [← e.tsum_eq]; refine tsum_congr fun x => ?_
    show Gw w (-x.1, x.2) * _ = _
    rw [(Gw_sym_eq w x).2.1]; congr 2; unfold eh; congr 1; simp [ip, pt, e]
  · let e : Cell ≃ Cell := ⟨fun x => (x.2, x.1), fun x => (x.2, x.1), fun x => by simp, fun x => by simp⟩
    unfold chw; rw [← e.tsum_eq]; refine tsum_congr fun x => ?_
    show Gw w (x.2, x.1) * _ = _
    rw [(Gw_sym_eq w x).2.2]; congr 2; unfold eh; congr 1; simp [ip, pt, e]; ring

theorem Dz_convex (hz : 0 < z) : Convex ℝ (Dz z) := by
  intro u hu v hv s t hs ht hst
  refine Summable.of_nonneg_of_le (fun x => mul_nonneg (Gz_nn hz x) (Real.exp_pos _).le) (fun x => ?_) ((hu.mul_left s).add (hv.mul_left t))
  have e : ip (s • u + t • v) (pt x) = s * ip u (pt x) + t * ip v (pt x) := by simp [ip]; ring
  rw [e]
  have h1 := convexOn_exp.2 (Set.mem_univ (ip u (pt x))) (Set.mem_univ (ip v (pt x))) hs ht hst
  simp only [smul_eq_mul] at h1
  have := mul_le_mul_of_nonneg_left h1 (Gz_nn hz x); linarith

/-- the rows give an upper bound for the domain -/
theorem row_bound (hz : 0 < z) (hzc : z < zc) {t : ℝ} (ht : (t : ℂ) ∈ Dz z) : t ≤ -Real.log z := by
  classical
  by_contra hcon
  push Not at hcon
  have hs : Summable fun x : Cell => Gz z x * eh (t : ℂ) x := ht
  -- the terms along the axis
  have h1 : Summable fun m : ℕ => Gz z ((m : ℤ), 0) * eh (t : ℂ) ((m : ℤ), 0) := hs.comp_injective (i := fun m : ℕ => (((m : ℤ), 0) : Cell)) fun a b h => by simpa using h
  have h2 : ∀ m : ℕ, z ≤ Gz z ((m : ℤ), 0) * eh (t : ℂ) ((m : ℤ), 0) := fun m => by
    let P : Finset Cell := (range (m + 1)).image fun i : ℕ => ((i : ℤ), (0 : ℤ))
    have hP : Connected Adj4 P := by
      have h0 : ((0 : ℤ), (0 : ℤ)) ∈ P := mem_image.2 ⟨0, by simp, by simp⟩
      refine con_of h0 fun φ h0 hs p hp => ?_
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hp
      have hi := mem_range.1 hi
      clear hp
      induction i with
      | zero => simpa using h0
      | succ i ih => exact hs _ (mem_image.2 ⟨i, mem_range.2 (by omega), rfl⟩) _ (mem_image.2 ⟨i + 1, mem_range.2 (by omega), rfl⟩) (by rw [adj_iff]; right; simp) (ih (mem_range.2 (by omega)) (by omega))
    have hPc : P.card = m + 1 := by rw [card_image_of_injective _ fun a b h => by simpa using h, card_range]
    have h3 : ENNReal.ofReal (z ^ (m + 1)) ≤ Gw (zw z) ((m : ℤ), 0) := by
      let Q : Px ((m : ℤ), 0) := ⟨P, hP, mem_image.2 ⟨0, by simp, by simp⟩, mem_image.2 ⟨m, by simp, rfl⟩⟩
      have := ENNReal.le_tsum (f := fun P : Px ((m : ℤ), 0) => zw z P.1.card) Q
      simp only [Q, hPc] at this; exact this
    rw [Gw_eq hz hzc, ENNReal.ofReal_le_ofReal_iff (Gz_nn hz _)] at h3
    have h4 : eh (t : ℂ) ((m : ℤ), 0) = Real.exp (t * m) := by unfold eh; congr 1; simp [ip, pt]
    rw [h4]
    have hG := Gz_nn hz (((m : ℤ), 0) : Cell)
    calc z = z ^ (m + 1) * Real.exp (-Real.log z * m) := by
          rw [neg_mul, Real.exp_neg, mul_comm (Real.log z), Real.exp_nat_mul, Real.exp_log hz, pow_succ]; field_simp
      _ ≤ _ := by gcongr
  have h3 := h1.tendsto_atTop_zero.eventually_lt_const hz
  obtain ⟨m, hm⟩ := h3.exists
  exact absurd (h2 m) (not_le.2 hm)

/-- a neighbourhood of the origin -/
theorem Dz_nhds (hz : 0 < z) (hzc : z < zc) : ∃ ρ > 0, ∀ h : ℂ, ‖h‖ ≤ ρ → h ∈ Dz z := by
  set ρ := Real.log (zc / z) / 4 with hρ
  have hq : 1 < zc / z := (one_lt_div hz).2 hzc
  have hl : 0 < Real.log (zc / z) := Real.log_pos hq
  refine ⟨ρ, by positivity, fun h hh => ?_⟩
  rw [Dz_iff hz hzc, chw_eq]
  have h1 : z * Real.exp (2 * ρ) < zc := by
    have : Real.exp (2 * ρ) < zc / z := by
      rw [← Real.lt_log_iff_exp_lt (by positivity)]; rw [hρ]; linarith
    rw [lt_div_iff₀ hz] at this; linarith
  refine ne_top_of_le_ne_top (geo_fin hz (by positivity) h1) (le_trans (ENNReal.tsum_le_tsum fun P => ?_) (P0_sum fun n => ENNReal.ofReal (n * (z ^ n * Real.exp (2 * ρ * n)))))
  have h2 : ∑ x ∈ P.1, ENNReal.ofReal (eh h x) ≤ ENNReal.ofReal (P.1.card * Real.exp (2 * ρ * P.1.card)) := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => (eh_pos h x).le]
    refine ENNReal.ofReal_le_ofReal ((sum_le_card_nsmul _ _ (Real.exp (2 * ρ * P.1.card)) fun x hx => ?_).trans (by rw [nsmul_eq_mul]))
    unfold eh; rw [Real.exp_le_exp]
    refine (ip_leb _ _).trans ?_
    have a1 := con_dist P.2.1 P.2.2 hx; have a2 := con_dist P.2.1 hx P.2.2
    have b1 := con_dist' P.2.1 P.2.2 hx; have b2 := con_dist' P.2.1 hx P.2.2
    have w1 := width_le P.1; have w2 := height_le P.1
    simp only [sub_zero, zero_sub] at a1 a2 b1 b2
    have c1 : |(x.1 : ℝ)| ≤ P.1.card := by
      have : |x.1| ≤ (P.1.card : ℤ) := by rw [abs_le]; constructor <;> omega
      exact_mod_cast this
    have c2 : |(x.2 : ℝ)| ≤ P.1.card := by
      have : |x.2| ≤ (P.1.card : ℤ) := by rw [abs_le]; constructor <;> omega
      exact_mod_cast this
    have : ‖pt x‖ ≤ 2 * P.1.card := (Complex.norm_le_abs_re_add_abs_im _).trans (by simp only [pt]; linarith)
    calc _ ≤ ρ * (2 * P.1.card) := by gcongr
      _ = _ := by ring
  calc zw z P.1.card * _ ≤ ENNReal.ofReal (z ^ P.1.card) * ENNReal.ofReal (P.1.card * Real.exp (2 * ρ * P.1.card)) := by unfold zw; gcongr
    _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

theorem rz_bdd (hz : 0 < z) (hzc : z < zc) : BddAbove {t : ℝ | (t : ℂ) ∈ Dz z} := ⟨-Real.log z, fun _ ht => row_bound hz hzc ht⟩

theorem Dz_square (hz : 0 < z) (hzc : z < zc) {h : ℂ} (hh : h ∈ Dz z) : |h.re| ≤ rz z ∧ |h.im| ≤ rz z := by
  have sy : ∀ u : ℂ, u ∈ Dz z → conj u ∈ Dz z ∧ (⟨-u.re, u.im⟩ : ℂ) ∈ Dz z ∧ (⟨u.im, u.re⟩ : ℂ) ∈ Dz z := fun u hu => by
    simp only [Dz_iff hz hzc] at *
    obtain ⟨a, b, c⟩ := chw_sym (zw z) u
    rw [a, b, c]; exact ⟨hu, hu, hu⟩
  have key : ∀ u : ℂ, u ∈ Dz z → u.re ≤ rz z := fun u hu => by
    refine le_csSup (rz_bdd hz hzc) ?_
    have := Dz_convex hz hu (sy u hu).1 (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    show ((u.re : ℝ) : ℂ) ∈ Dz z
    convert this using 1; apply Complex.ext <;> simp; ring
  obtain ⟨-, s2, s3⟩ := sy h hh
  have a1 := key h hh; have a2 := key _ s2; have a3 := key _ s3; have a4 := key _ (sy _ s3).2.1
  simp only at a2 a3 a4
  exact ⟨abs_le.2 ⟨by linarith, a1⟩, abs_le.2 ⟨by linarith, a3⟩⟩

theorem rz_pos (hz : 0 < z) (hzc : z < zc) : 0 < rz z := by
  obtain ⟨ρ, hρ, h⟩ := Dz_nhds hz hzc
  exact lt_of_lt_of_le hρ (le_csSup (rz_bdd hz hzc) (h (ρ : ℂ) (by rw [Complex.norm_real, Real.norm_of_nonneg hρ.le])))

theorem rz_anti {z' : ℝ} (hz : 0 < z) (h : z ≤ z') (hzc : z' < zc) : rz z' ≤ rz z := by
  have hz' : 0 < z' := hz.trans_le h
  have hzc' : z < zc := h.trans_lt hzc
  refine csSup_le ⟨0, ?_⟩ fun t ht => le_csSup (rz_bdd hz hzc') ?_
  · obtain ⟨ρ, hρ, h0⟩ := Dz_nhds hz' hzc; exact h0 _ (by simp [hρ.le])
  · have ht' : (t : ℂ) ∈ Dz z' := ht
    show (t : ℂ) ∈ Dz z
    rw [Dz_iff hz' hzc] at ht'; rw [Dz_iff hz hzc']
    refine ne_top_of_le_ne_top ht' (ENNReal.tsum_le_tsum fun x => ?_)
    gcongr; unfold Gw zw; exact ENNReal.tsum_le_tsum fun P => by gcongr

/-! ### `r(z) → 0` -/

/-- `Σ_n cnt n w zⁿ` for animals of width at least `w` is at most `e^{-cw}` if `(c,0)` lies in the domain -/
theorem width_dec (hz : 0 < z) (hzc : z < zc) {c : ℝ} (hc : 0 < c) (hcD : (c : ℂ) ∈ Dz z) (w n : ℕ) : (GS.cnt n w : ℝ) * z ^ n ≤ Real.exp (-(c * w)) := by
  classical
  -- one bound with a constant
  have h1 : ∀ w n : ℕ, (GS.cnt n w : ℝ) * z ^ n * Real.exp (c * w) ≤ Real.exp c * (chw (zw z) (c : ℂ)).toReal := fun w n => by
    have hfin := (Dz_iff hz hzc _).1 hcD
    rw [chw_eq] at hfin ⊢
    set A : Finset (Finset Cell) := (cnt_finite n (w : ℝ)).toFinset with hA
    have mA : ∀ P, P ∈ A ↔ IsAn P ∧ P.card = n ∧ (w : ℝ) ≤ width P := fun P => by rw [hA]; simp
    have hAc : A.card = GS.cnt n w := by rw [hA]; unfold GS.cnt; rw [Set.ncard_eq_toFinset_card _ (cnt_finite n (w : ℝ))]
    let f : A → P0 := fun P => ⟨P.1, ((mA P.1).1 P.2).1.1, ((mA P.1).1 P.2).1.2.1⟩
    have hf : Function.Injective f := fun a b h => Subtype.ext (congrArg (fun t : P0 => t.1) h)
    have h2 : ∑' P : A, ENNReal.ofReal (z ^ n * Real.exp (c * w - c)) ≤ ∑' P : P0, zw z P.1.card * ∑ x ∈ P.1, ENNReal.ofReal (eh (c : ℂ) x) := by
      refine le_trans (ENNReal.tsum_le_tsum fun P => ?_) (ENNReal.tsum_comp_le_tsum_of_injective hf _)
      obtain ⟨p1, p2, p3⟩ := (mA P.1).1 P.2
      have p4 := tp_spec p1.ne
      have p5 : (width P.1 : ℤ) = (tp P.1).1 + 1 := an_width p1
      simp only [f]; rw [ENNReal.ofReal_mul (by positivity), p2]; unfold zw; gcongr
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) (single_le_sum (f := fun x => ENNReal.ofReal (eh (c : ℂ) x)) (fun _ _ => zero_le) p4.1)
      unfold eh; rw [Real.exp_le_exp]
      have p6 : (width P.1 : ℝ) = (tp P.1).1 + 1 := by exact_mod_cast p5
      simp [ip, pt]; rw [p6] at p3; nlinarith
    rw [tsum_fintype, sum_const, nsmul_eq_mul, card_univ, Fintype.card_coe, hAc] at h2
    have h3 := ENNReal.toReal_mono hfin h2
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity), Real.exp_sub] at h3
    have := Real.exp_pos c
    calc _ = (GS.cnt n w * (z ^ n * (Real.exp (c * w) / Real.exp c))) * Real.exp c := by field_simp
      _ ≤ _ * Real.exp c := by gcongr
      _ = _ := mul_comm _ _
  -- supermultiplicativity
  have h2 : ∀ k : ℕ, (GS.cnt n w : ℝ) ^ (k + 1) ≤ GS.cnt ((k + 1) * n) ((k + 1 : ℕ) * w : ℝ) := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have := cnt_mul ((k + 1) * n) n (((k + 1 : ℕ) : ℝ) * w) w
      have h3 : (GS.cnt ((k + 1) * n) ((k + 1 : ℕ) * w : ℝ) : ℝ) * GS.cnt n w ≤ GS.cnt ((k + 1) * n + n) (((k + 1 : ℕ) : ℝ) * w + w) := by exact_mod_cast this
      rw [pow_succ]
      refine (mul_le_mul_of_nonneg_right ih (Nat.cast_nonneg _)).trans (h3.trans (le_of_eq ?_))
      congr 2
      · ring
      · push_cast; ring
  by_contra hcon
  push Not at hcon
  set q := (GS.cnt n w : ℝ) * z ^ n * Real.exp (c * w)
  have hq : 1 < q := by
    have := mul_lt_mul_of_pos_right hcon (Real.exp_pos (c * w))
    rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at this
  have h3 : ∀ k : ℕ, q ^ (k + 1) ≤ Real.exp c * (chw (zw z) (c : ℂ)).toReal := fun k => by
    refine le_trans ?_ (h1 ((k + 1) * w) ((k + 1) * n))
    have e1 : q ^ (k + 1) = (GS.cnt n w : ℝ) ^ (k + 1) * z ^ ((k + 1) * n) * Real.exp (c * ((k + 1) * w : ℕ)) := by
      simp only [q]; rw [mul_pow, mul_pow, ← pow_mul, ← Real.exp_nat_mul, mul_comm n]; congr 2; push_cast; ring
    rw [e1]; gcongr
    have := h2 k; push_cast at this ⊢; exact this
  obtain ⟨k, hk⟩ := (tendsto_pow_atTop_atTop_of_one_lt hq).eventually_gt_atTop (Real.exp c * (chw (zw z) (c : ℂ)).toReal) |>.exists
  have := h3 k
  have : q ^ k ≤ q ^ (k + 1) := pow_le_pow_right₀ hq.le (by omega)
  linarith

theorem rz_small {c : ℝ} (hc : 0 < c) : ∃ z, 0 < z ∧ z < zc ∧ rz z ≤ c := by
  by_contra hcon
  push Not at hcon
  have hzc := zc_pos
  -- `(c/2, 0)` lies in all domains
  have hD : ∀ z, 0 < z → z < zc → ((c / 2 : ℝ) : ℂ) ∈ Dz z := fun z h1 h2 => by
    obtain ⟨t, ht, htc⟩ := exists_lt_of_lt_csSup ⟨0, by obtain ⟨ρ, hρ, h0⟩ := Dz_nhds h1 h2; exact h0 _ (by simp [hρ.le])⟩ (hcon z h1 h2)
    obtain ⟨ρ, hρ, h0⟩ := Dz_nhds h1 h2
    have ht0 : 0 < t := hc.trans htc
    have := Dz_convex h1 (show (t : ℂ) ∈ Dz z from ht) (h0 0 (by simp [hρ.le])) (show 0 ≤ c / 2 / t by positivity) (show 0 ≤ 1 - c / 2 / t by rw [sub_nonneg, div_le_one ht0]; linarith) (by ring)
    convert this using 1; rw [smul_zero, add_zero, Complex.real_smul, ← Complex.ofReal_mul]; congr 1; field_simp
  -- at the critical point
  have hcrit : ∀ w n : ℕ, (GS.cnt n w : ℝ) * zc ^ n ≤ Real.exp (-(c / 2 * w)) := fun w n => by
    have hlim : Tendsto (fun z : ℝ => (GS.cnt n w : ℝ) * z ^ n) (𝓝[<] zc) (𝓝 ((GS.cnt n w : ℝ) * zc ^ n)) := ((continuous_const.mul (continuous_pow n)).tendsto zc).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT hzc] with z hz using width_dec hz.1 hz.2 (by positivity) (hD z hz.1 hz.2) w n
  -- contradiction with the lower bound for `b_n`
  obtain ⟨C, hC⟩ := two_statement.2
  have hsmall : ∀ᶠ n : ℕ in atTop, (|C| + 2) * (1 + Real.log n) ^ 2 ≤ c / 16 * Real.sqrt n := by
    -- `(1 + log n)² ≪ √n`
    have h1 : Tendsto (fun x : ℝ => (1 + Real.log x) ^ 4 / x) atTop (𝓝 0) := by
      have t := fun j => Real.tendsto_pow_log_div_mul_add_atTop 1 0 j one_ne_zero
      have := (((t 0).add ((t 1).const_mul 4)).add ((t 2).const_mul 6)).add (((t 3).const_mul 4).add (t 4))
      simp only [mul_zero, add_zero] at this
      refine this.congr fun x => ?_
      simp only [one_mul, add_zero]; ring
    have h2 := (h1.comp tendsto_natCast_atTop_atTop).eventually_le_const (show (0 : ℝ) < (c / 16 / (|C| + 2)) ^ 2 by positivity)
    filter_upwards [h2, eventually_ge_atTop 1] with n h3 h4
    have hn0 : (0 : ℝ) < n := by exact_mod_cast h4
    simp only [Function.comp] at h3
    rw [div_le_iff₀ hn0] at h3
    have h5 : (1 + Real.log n) ^ 2 ≤ c / 16 / (|C| + 2) * Real.sqrt n := by
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      rw [mul_pow, Real.sq_sqrt hn0.le, ← pow_mul]; exact h3
    calc _ ≤ (|C| + 2) * (c / 16 / (|C| + 2) * Real.sqrt n) := by gcongr
      _ = _ := by field_simp
  obtain ⟨n, h1, h2⟩ := (hsmall.and (eventually_ge_atTop 100)).exists
  have hn0 : (100 : ℝ) ≤ n := by exact_mod_cast h2
  have hq : 10 ≤ Real.sqrt n := by rw [show (10 : ℝ) = Real.sqrt 100 by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]; exact Real.sqrt_le_sqrt hn0
  set w := ⌊Real.sqrt n / 4⌋₊ with hw
  have hw1 : (w : ℝ) ≤ Real.sqrt n / 4 := Nat.floor_le (by positivity)
  have hw2 : Real.sqrt n / 8 ≤ w := by have := Nat.lt_floor_add_one (Real.sqrt n / 4); linarith
  -- every animal is wide or high
  have h3 : a n ≤ 2 * GS.cnt n w := by
    have e1 := GS.count_width n (w : ℝ); have e2 := GS.count_height n (w : ℝ)
    have : (Fixed n) ⊆ {P ∈ Fixed n | (w : ℝ) ≤ width P} ∪ {P ∈ Fixed n | (w : ℝ) ≤ height P} := fun P hP => by
      by_contra hh
      rw [Set.mem_union, not_or] at hh
      have g1 : (width P : ℝ) < w := by by_contra h'; exact hh.1 ⟨hP, not_lt.1 h'⟩
      have g2 : (height P : ℝ) < w := by by_contra h'; exact hh.2 ⟨hP, not_lt.1 h'⟩
      have g3 := ell_sqrt hP.1; have g4 := GS.ell_le hP.1.2
      linarith
    have h4 := Set.ncard_le_ncard this (((fixed_finite n).subset (Set.sep_subset _ _)).union ((fixed_finite n).subset (Set.sep_subset _ _)))
    have h5 := Set.ncard_union_le {P ∈ Fixed n | (w : ℝ) ≤ width P} {P ∈ Fixed n | (w : ℝ) ≤ height P}
    unfold a; omega
  have h4 : bb n ≤ 2 * Real.exp (-(c / 2 * w)) := by
    have h5 := hcrit w n
    have h6 : (a n : ℝ) ≤ 2 * GS.cnt n w := by exact_mod_cast h3
    unfold bb
    calc _ ≤ 2 * (GS.cnt n w : ℝ) * zc ^ n := by gcongr
      _ = 2 * ((GS.cnt n w : ℝ) * zc ^ n) := by ring
      _ ≤ _ := by gcongr
  have h5 := (hC n (by omega)).trans h4
  have hl : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have h6 : (2 : ℝ) < Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
  have h7 : Real.exp (-C * (1 + Real.log n) ^ 2) < Real.exp (1 - c / 2 * w) := by
    rw [sub_eq_add_neg, Real.exp_add]; refine lt_of_le_of_lt h5 ?_; gcongr
  rw [Real.exp_lt_exp] at h7
  have h8 : 1 ≤ (1 + Real.log n) ^ 2 := one_le_pow₀ (by linarith)
  have h9 : C * (1 + Real.log n) ^ 2 ≤ |C| * (1 + Real.log n) ^ 2 := by gcongr; exact le_abs_self C
  have h10 : c / 16 * Real.sqrt n ≤ c / 2 * w := by nlinarith
  linarith

theorem shrink_statement : ShrinkStatement := by
  refine ⟨fun z hz hzc => ⟨?_, rz_pos hz hzc, Dz_convex hz, fun h hh => Dz_square hz hzc hh⟩, fun z z' hz h hzc => rz_anti hz h hzc, ?_⟩
  · refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨2 * rz z, fun h hh => ?_⟩
    rw [mem_closedBall_zero_iff]
    obtain ⟨h1, h2⟩ := Dz_square hz hzc hh
    exact (Complex.norm_le_abs_re_add_abs_im h).trans (by linarith)
  · rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨z₀, h1, h2, h3⟩ := rz_small (show 0 < ε / 2 by positivity)
    filter_upwards [Ioo_mem_nhdsLT h2] with z hz
    have h4 := rz_pos (h1.trans hz.1) hz.2
    have h5 := rz_anti h1 hz.1.le hz.2
    rw [Real.dist_eq, sub_zero, abs_of_pos h4]; linarith

end Fences.LS
#print axioms Fences.LS.simon_statement
#print axioms Fences.LS.shrink_statement

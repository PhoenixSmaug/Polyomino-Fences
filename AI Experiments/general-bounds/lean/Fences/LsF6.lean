import Fences.LsF5

/-! [Theorem 13.2] -/

namespace Fences.LS
open Filter Topology MeasureTheory ComplexConjugate Finset GS GE
open Complex (I)

theorem srt_I (v : ℂ) : srt (I * v) = srt v := by unfold srt; simp [max_comm, min_comm]
theorem srt_neg (v : ℂ) : srt (-v) = srt v := by unfold srt; simp
theorem srt_conj (v : ℂ) : srt (conj v) = srt v := by unfold srt; simp
theorem srt_ge (v : ℂ) : 0 ≤ (srt v).im ∧ (srt v).im ≤ (srt v).re := ⟨le_min (abs_nonneg _) (abs_nonneg _), min_le_max⟩
theorem srt_norm (v : ℂ) : (srt v).re ≤ ‖v‖ ∧ ‖v‖ ≤ 2 * (srt v).re := by
  refine ⟨max_le (Complex.abs_re_le_norm v) (Complex.abs_im_le_norm v), ?_⟩
  have := Complex.norm_le_abs_re_add_abs_im v
  have h1 := le_max_left |v.re| |v.im|; have h2 := le_max_right |v.re| |v.im|
  simp only [srt]; linarith

theorem srt_of {u : ℂ} (h0 : 0 ≤ u.im) (h1 : u.im ≤ u.re) : srt u = u := by
  unfold srt; apply Complex.ext
  · simp only; rw [abs_of_nonneg h0, abs_of_nonneg (h0.trans h1), max_eq_left h1]
  · simp only; rw [abs_of_nonneg h0, abs_of_nonneg (h0.trans h1), min_eq_right h1]

/-- the rearrangement inequality -/
theorem ip_srt {u v : ℂ} (h0 : 0 ≤ u.im) (h1 : u.im ≤ u.re) : ip u v ≤ ip u (srt v) := by
  unfold ip srt; simp only
  have a1 := le_abs_self v.re; have a2 := le_abs_self v.im
  have b1 : u.re * v.re ≤ u.re * |v.re| := by gcongr; exact h0.trans h1
  have b2 : u.im * v.im ≤ u.im * |v.im| := by gcongr
  rcases le_total |v.re| |v.im| with h | h
  · rw [max_eq_right h, min_eq_left h]; nlinarith
  · rw [max_eq_left h, min_eq_right h]; linarith

/-- the norm that belongs to a choice -/
noncomputable def GG (J : Finset (Finset Cell)) (f : Finset Cell → Tup) (v : ℂ) : ℝ := ∑ Q ∈ J, ph (srt v) (tv (f Q))

theorem GG_op (J : Finset (Finset Cell)) (f : Finset Cell → Tup) {t : Tup} (ht : t.c ≤ t.a) : GG J f (tv t) = gW J f t / 4 := by
  have e : srt (tv t) = tv t := by
    have h : (t.c : ℝ) ≤ t.a := by exact_mod_cast ht
    unfold srt tv; simp only
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), max_eq_left (by linarith), min_eq_right (by linarith)]
  unfold GG gW; rw [e]; push_cast; rw [sum_div]
  refine sum_congr rfl fun Q _ => ?_
  unfold ph pT tv; push_cast
  rw [← max_div_div_right (by norm_num)]; congr 1 <;> ring
theorem GG_inv (J : Finset (Finset Cell)) (f : Finset Cell → Tup) : Inv4 (GG J f) := fun v => by
  have e : srt (srt v) = srt v := srt_of (srt_ge v).1 (srt_ge v).2
  unfold GG; rw [e]

theorem tv_nn (t : Tup) : 0 ≤ (tv t).re ∧ 0 ≤ (tv t).im := ⟨by unfold tv; positivity, by unfold tv; positivity⟩

/-- the body of a choice -/
theorem exists_body {J : Finset (Finset Cell)} {f : Finset Cell → Tup} (hf : ∀ P ∈ J, (f P).c ≤ (f P).a) (hT : 0 < TT J f) :
    ∃ W, IsBody W ∧ (∀ v, hW W v ≤ GG J f v) ∧ (PI J f : ℝ) ≤ area W := by
  set G := GG J f with hG
  set τ : ℝ := ∑ Q ∈ J, (tv (f Q)).re with hτ
  have hτ0 : 0 < τ := by
    have : τ = (TT J f : ℝ) / 2 := by rw [hτ]; unfold TT tv; push_cast; rw [sum_div]
    rw [this]; have : (0 : ℝ) < TT J f := by exact_mod_cast hT
    positivity
  have hlow : ∀ v, (srt v).re * τ ≤ G v := fun v => by
    rw [hG, hτ]; unfold GG; rw [mul_sum]
    refine sum_le_sum fun Q _ => ?_
    unfold ph; refine le_max_of_le_left ?_
    have h1 := srt_ge v; have h2 := tv_nn (f Q)
    have := mul_nonneg (h1.1.trans h1.2) h2.2; linarith
  have hup : ∀ v, G v ≤ 2 * (srt v).re * τ := fun v => by
    rw [hG, hτ]; unfold GG; rw [mul_sum]
    refine sum_le_sum fun Q hQ => ?_
    have h1 := srt_ge v; have h2 := tv_nn (f Q)
    have h3 : (tv (f Q)).im ≤ (tv (f Q)).re := by unfold tv; simp only; have : ((f Q).c : ℝ) ≤ (f Q).a := by { exact_mod_cast hf Q hQ }
                                                  linarith
    unfold ph; refine max_le ?_ ?_
    · nlinarith [mul_le_mul_of_nonneg_left h3 (h1.1.trans h1.2)]
    · nlinarith [mul_le_mul_of_nonneg_right h1.2 h2.1]
  let W : Set ℂ := {u | ∀ v, ip u v ≤ G v}
  have hneg : ∀ v, G (-v) = G v := fun v => by rw [hG]; unfold GG; rw [srt_neg]
  have hI : ∀ v, G (I * v) = G v := fun v => by rw [hG]; unfold GG; rw [srt_I]
  have hco : ∀ v, G (conj v) = G v := fun v => by rw [hG]; unfold GG; rw [srt_conj]
  have hball : Metric.ball (0 : ℂ) (τ / 2) ⊆ W := fun u hu v => by
    rw [mem_ball_zero_iff] at hu
    refine (ip_leb u v).trans (le_trans ?_ (hlow v))
    have := (srt_norm v).2
    calc ‖u‖ * ‖v‖ ≤ τ / 2 * (2 * (srt v).re) := by gcongr
      _ = _ := by ring
  have hb : IsBody W := by
    refine ⟨?_, ?_, ⟨0, ?_⟩, ?_, ?_⟩
    · intro u hu w hw r s hr hs hrs v
      have : ip (r • u + s • w) v = r * ip u v + s * ip w v := by simp [ip]; ring
      rw [this]
      have h1 := mul_le_mul_of_nonneg_left (hu v) hr; have h2 := mul_le_mul_of_nonneg_left (hw v) hs
      have : G v = r * G v + s * G v := by rw [← add_mul, hrs, one_mul]
      linarith
    · refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
      · have : W = ⋂ v, {u | ip u v ≤ G v} := by ext u; simp [W]
        rw [this]; exact isClosed_iInter fun v => isClosed_le (ip_cont v) continuous_const
      · refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨2 * τ, fun u hu => ?_⟩
        rw [mem_closedBall_zero_iff]
        have h1 := (hu u).trans (hup u)
        have h2 : ip u u = ‖u‖ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; rfl
        rw [h2] at h1
        have h3 := (srt_norm u).1
        by_contra h
        push Not at h
        nlinarith [norm_nonneg u]
    · exact mem_interior_iff_mem_nhds.2 (mem_of_superset (Metric.ball_mem_nhds 0 (by positivity)) hball)
    · intro u hu v
      have : ip (I * u) v = ip u (-(I * v)) := by simp [ip]; ring
      rw [this]; have := hu (-(I * v)); rwa [hneg, hI] at this
    · intro u hu v
      have : ip (conj u) v = ip u (conj v) := by simp [ip]
      rw [this]; have := hu (conj v); rwa [hco] at this
  refine ⟨W, hb, fun v => hW_le hb fun u hu => hu v, ?_⟩
  -- sorted enumeration
  let N := J.card
  let e : Fin N ≃ J := J.equivFin.symm
  let sl : Fin N → ℝ := fun i => ((f (e i)).c : ℝ) / (f (e i)).a
  let σ : Equiv.Perm (Fin N) := Tuple.sort sl
  have hσ : Monotone (sl ∘ σ) := Tuple.monotone_sort sl
  let a : ℕ → ℝ := fun i => if h : i < N then ((f (e (σ ⟨i, h⟩))).a : ℝ) / 2 else 0
  let s : ℕ → ℝ := fun i => if h : i < N then sl (σ ⟨i, h⟩) else 0
  have hsum : ∀ F : Tup → ℝ, ∑ Q ∈ J, F (f Q) = ∑ i : Fin N, F (f (e (σ i))) := fun F => by
    rw [← sum_coe_sort J (fun Q => F (f Q)), ← (σ.trans e).sum_comp]; rfl
  have hca : ∀ i, (f (e i)).c ≤ (f (e i)).a := fun i => hf _ (e i).2
  have hs01 : ∀ i, 0 ≤ sl i ∧ sl i ≤ 1 := fun i => ⟨by simp only [sl]; positivity, by
    simp only [sl]; exact div_le_one_of_le₀ (by exact_mod_cast hca i) (by positivity)⟩
  have ha0 : ∀ i < N, 0 ≤ a i := fun i hi => by simp only [a, hi, dite_true]; positivity
  have hs0 : ∀ i < N, 0 ≤ s i ∧ s i ≤ 1 := fun i hi => by simp only [s, hi, dite_true]; exact hs01 _
  have has : ∀ i (hi : i < N), a i * s i = (tv (f (e (σ ⟨i, hi⟩)))).im := fun i hi => by
    simp only [a, s, hi, dite_true, sl, tv]
    rcases Nat.eq_zero_or_pos (f (e (σ ⟨i, hi⟩))).a with h | h
    · have h2 := hca (σ ⟨i, hi⟩); rw [h] at h2
      rw [h, Nat.le_zero.1 h2]; simp
    · have : ((f (e (σ ⟨i, hi⟩))).a : ℝ) ≠ 0 := by exact_mod_cast h.ne'
      field_simp
  have har : ∀ i (hi : i < N), a i = (tv (f (e (σ ⟨i, hi⟩)))).re := fun i hi => by simp only [a, hi, dite_true, tv]
  -- G in terms of `a`, `s`
  have hGs : ∀ v, G v = ∑ i ∈ range N, max ((srt v).re * (a i + a i * s i)) (((srt v).re + (srt v).im) * a i) := fun v => by
    have h1 := hsum fun t => ph (srt v) (tv t)
    rw [hG]; unfold GG; rw [h1, ← Fin.sum_univ_eq_sum_range (fun i => max ((srt v).re * (a i + a i * s i)) (((srt v).re + (srt v).im) * a i))]
    refine sum_congr rfl fun i _ => ?_
    rw [has i i.2, har i i.2]; rfl
  have hx : ∀ k ≤ N, (⟨∑ j ∈ range N, a j + ∑ j ∈ Ico k N, a j * s j, ∑ j ∈ range k, a j⟩ : ℂ) ∈ W := fun k hk v => by
    have y0 : 0 ≤ ∑ j ∈ range k, a j := sum_nonneg fun i hi => ha0 i (by have := mem_range.1 hi; omega)
    have y1 : ∑ j ∈ range k, a j ≤ ∑ j ∈ range N, a j + ∑ j ∈ Ico k N, a j * s j := by
      refine (sum_le_sum_of_subset_of_nonneg (range_mono hk) fun i hi _ => ha0 i (mem_range.1 hi)).trans (le_add_of_nonneg_right (sum_nonneg fun i hi => ?_))
      exact mul_nonneg (ha0 i (mem_Ico.1 hi).2) (hs0 i (mem_Ico.1 hi).2).1
    refine (ip_srt y0 y1).trans ?_
    rw [hGs, ← sum_range_add_sum_Ico (fun i => max ((srt v).re * (a i + a i * s i)) (((srt v).re + (srt v).im) * a i)) hk]
    have e1 : ip ⟨∑ j ∈ range N, a j + ∑ j ∈ Ico k N, a j * s j, ∑ j ∈ range k, a j⟩ (srt v) = ∑ i ∈ range k, ((srt v).re + (srt v).im) * a i + ∑ i ∈ Ico k N, (srt v).re * (a i + a i * s i) := by
      unfold ip; simp only
      rw [← sum_range_add_sum_Ico (fun i => a i) hk, ← mul_sum, ← mul_sum, sum_add_distrib]; ring
    rw [e1]
    exact add_le_add (sum_le_sum fun i _ => le_max_right _ _) (sum_le_sum fun i _ => le_max_left _ _)
  have h1 := area_low hb N a s ha0 hs0 (fun i j hij hj => by
    simp only [s, hj, lt_of_le_of_lt hij hj, dite_true]; exact hσ hij) hx
  refine le_trans (le_of_eq ?_) h1
  unfold PI; push_cast
  have h2 : ∀ P, ∑ Q ∈ J, (pT (f P) (f Q) : ℝ) = ∑ i : Fin N, (pT (f P) (f (e (σ i))) : ℝ) := fun P => hsum fun t => (pT (f P) t : ℝ)
  simp only [h2]
  rw [hsum fun t => ∑ i : Fin N, (pT t (f (e (σ i))) : ℝ), mul_sum, ← Fin.sum_univ_eq_sum_range (fun i => 4 * ∑ j ∈ range N, a i * a j * (1 + max (s i) (s j)))]
  refine sum_congr rfl fun i _ => ?_
  rw [← Fin.sum_univ_eq_sum_range (fun j => a i * a j * (1 + max (s i) (s j))), mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have hi := has i i.2; have hj := has j j.2
  have p1 := ha0 i i.2; have p2 := ha0 j j.2
  have e3 : a i * a j * (1 + max (s i) (s j)) = max (a i * a j + (a i * s i) * a j) (a i * a j + a i * (a j * s j)) := by
    rw [mul_add, mul_one, mul_max_of_nonneg _ _ (mul_nonneg p1 p2), ← max_add_add_left]; congr 1 <;> ring
  rw [e3, hi, hj, har i i.2, har j j.2]
  unfold pT tv; push_cast
  rw [mul_max_of_nonneg _ _ (by norm_num), max_comm]; congr 1 <;> ring

/-- [(13.4)] for a choice of options -/
theorem mink_op {n : ℕ} {J : Finset (Finset Cell)} (hJ : IsFreeSystem n J) {f : Finset Cell → Tup} (hf : ∀ P ∈ J, f P ∈ Op P) {W : Set ℂ} (hb : IsBody W) :
    (PI J f : ℝ) * area W ≤ 16 * (∑ P ∈ J, dW W P) ^ 2 := by
  have hs : ∀ P ∈ J, Shape n (f P) := fun P hP => op_shape (hJ.1 P hP) (hf P hP)
  have h01 : ∀ P ∈ J, 0 ≤ ((f P).c : ℝ) / (f P).a ∧ ((f P).c : ℝ) / (f P).a ≤ 1 := fun P hP => ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast (hs P hP).ca) (by positivity)⟩
  have h1 := mink hb J (fun P => ((f P).a : ℝ) / 2) (fun P => ((f P).c : ℝ) / (f P).a) h01 fun P _ => by positivity
  have hac : ∀ P ∈ J, ((f P).a : ℝ) * ((f P).c / (f P).a) = (f P).c := fun P hP => by
    rcases Nat.eq_zero_or_pos (f P).a with h | h
    · have h2 := (hs P hP).ca; rw [h] at h2; rw [h, Nat.le_zero.1 h2]; simp
    · have : ((f P).a : ℝ) ≠ 0 := by exact_mod_cast h.ne'
      field_simp
  have e1 : ∑ P ∈ J, ∑ Q ∈ J, ((f P).a : ℝ) / 2 * ((f Q).a / 2) * (1 + max (((f P).c : ℝ) / (f P).a) ((f Q).c / (f Q).a)) = PI J f / 4 := by
    unfold PI; push_cast; rw [sum_div]
    refine sum_congr rfl fun P hP => ?_
    rw [sum_div]
    refine sum_congr rfl fun Q hQ => ?_
    have h2 := hac P hP; have h3 := hac Q hQ
    have p : (0 : ℝ) ≤ (f P).a * (f Q).a := by positivity
    have : ((f P).a : ℝ) * (f Q).a * max (((f P).c : ℝ) / (f P).a) ((f Q).c / (f Q).a) = max (((f P).c : ℝ) * (f Q).a) ((f P).a * (f Q).c) := by
      rw [mul_max_of_nonneg _ _ p]; congr 1
      · calc _ = (((f P).a : ℝ) * ((f P).c / (f P).a)) * (f Q).a := by ring
          _ = _ := by rw [h2]
      · calc _ = ((f P).a : ℝ) * ((f Q).a * ((f Q).c / (f Q).a)) := by ring
          _ = _ := by rw [h3]
    have e4 : (pT (f P) (f Q) : ℝ) = (f P).a * (f Q).a + max (((f P).c : ℝ) * (f Q).a) ((f P).a * (f Q).c) := by
      unfold pT; push_cast; rw [← max_add_add_left, max_comm]; congr 1 <;> ring
    rw [e4, ← this]; ring
  have e2 : ∀ P ∈ J, ((f P).a : ℝ) / 2 * hW W ⟨1, (f P).c / (f P).a⟩ ≤ dW W P := fun P hP => by
    rw [← hW_smul hb (by positivity)]
    refine le_trans (le_of_eq ?_) (le_dN_op (hJ.1 P hP) (hW_inv hb) (hf P hP))
    congr 1; apply Complex.ext
    · simp [tv]
    · have := hac P hP
      simp [tv]; linarith
  rw [e1] at h1
  have h3 : 0 ≤ ∑ P ∈ J, ((f P).a : ℝ) / 2 * hW W ⟨1, (f P).c / (f P).a⟩ := sum_nonneg fun P _ => mul_nonneg (by positivity) (hW_nonneg hb _)
  have h4 := pow_le_pow_left₀ h3 (sum_le_sum e2) 2
  linarith

theorem area_pos {W : Set ℂ} (hb : IsBody W) : 0 < area W := by
  have h1 : 0 < volume (_root_.interior W) := isOpen_interior.measure_pos _ hb.interior
  exact ENNReal.toReal_pos (h1.trans_le (measure_mono interior_subset)).ne' (body_vol hb)

theorem disc_body : IsBody disc := by
  refine ⟨convex_closedBall _ _, isCompact_closedBall _ _, ⟨0, ?_⟩, fun u hu => ?_, fun u hu => ?_⟩
  · rw [disc, interior_closedBall _ one_ne_zero]; simp
  · rw [disc, mem_closedBall_zero_iff] at *; simpa using hu
  · rw [disc, mem_closedBall_zero_iff] at *; simpa using hu

theorem sum_dW {n : ℕ} {J : Finset (Finset Cell)} (hJ : IsFreeSystem n J) (hn : 1 ≤ n) {W : Set ℂ} (hb : IsBody W) : ∑ P ∈ J, dW W P = Afree n * Ef n (dW W) := by
  rw [Ef_sum hn, sum_free hJ (fs_spec n)]
  exact fun P Q hP h => dN_congr h hP (hW_inv hb)

theorem quot_ne (n : ℕ) : (quot (Ef n)).Nonempty := ⟨_, disc, disc_body, rfl⟩
theorem quot_bdd (E : (Finset Cell → ℝ) → ℝ) : BddBelow (quot E) := ⟨0, by rintro x ⟨W, hb, rfl⟩; have := area_pos hb; positivity⟩

/-- lower bound for `PI` against `A` -/
theorem PI_big {n : ℕ} (hn : 50 ≤ n) {J : Finset (Finset Cell)} {f : Finset Cell → Tup} (hB : Best n J f) : (J.card : ℤ) ^ 2 ≤ 4 * PI J f ∧ 6400 * (n : ℤ) ^ 4 ≤ J.card := by
  obtain ⟨g1, g2⟩ := TT_half hn hB
  have g3 := PI_ge J f
  exact ⟨by nlinarith [show (0 : ℤ) ≤ J.card by positivity], g2⟩

theorem exact_statement : ExactStatement := by
  intro n hn
  obtain ⟨J, f, hB, hc, h1, h2, -⟩ := core hn
  have hJ := reps_free hB.reps
  have hA0 : (0 : ℝ) < Afree n := by exact_mod_cast Afree_pos (by omega)
  have hn0 : (50 : ℝ) ≤ n := by exact_mod_cast hn
  have h1' : (PI J f : ℝ) ≤ 64 * ff n + 64 * (29 * (n : ℝ) ^ 2) + 8 * ((n : ℝ) ^ 2 + 2 * ((n : ℝ) + 1) ^ 2) * Afree n := by rw [← hc]; exact_mod_cast h1
  have h2' : 64 * (ff n : ℝ) ≤ PI J f + 8 * (n : ℝ) ^ 2 * Afree n := by rw [← hc]; exact_mod_cast h2
  obtain ⟨b1, b2⟩ := PI_big hn hB
  have b1' : (Afree n : ℝ) ^ 2 ≤ 4 * PI J f := by rw [← hc]; exact_mod_cast b1
  have b2' : 6400 * (n : ℝ) ^ 4 ≤ Afree n := by rw [← hc]; exact_mod_cast b2
  have hPI : (0 : ℝ) < PI J f := by nlinarith [pow_pos hA0 2]
  constructor
  · -- the body of the optimal selection
    have hT : 0 < TT J f := lt_of_lt_of_le (by positivity) (TT_big hn hB)
    obtain ⟨W, hb, hh, har⟩ := exists_body (fun P hP => (hB.shapef hP).ca) hT
    have ex : ∀ P ∈ J, ∃ t ∈ Op P, dN (hW W) P = hW W (tv t) := fun P hP => dN_attain_op (hJ.1 P hP) (hW_inv hb)
    choose! e he h3 using ex
    have h4 := best_choice hn hB e he
    have h5 : ∑ P ∈ J, dW W P ≤ (PI J f + 40 * (n : ℝ) ^ 2 * Afree n) / 4 := by
      have : (∑ P ∈ J, gW J f (e P) : ℤ) / (4 : ℝ) ≤ (PI J f + 40 * (n : ℝ) ^ 2 * Afree n) / 4 := by
        gcongr; rw [← hc]; exact_mod_cast h4
      refine le_trans ?_ this
      push_cast; rw [sum_div]
      refine sum_le_sum fun P hP => ?_
      rw [dW_eq, h3 P hP, ← GG_op J f (hB.shape hP (he P hP)).ca]; exact hh _
    rw [sum_dW hJ (by omega) hb] at h5
    have hE : 0 ≤ Ef n (dW W) := by
      unfold Ef; refine div_nonneg (sum_nonneg fun P hP => ?_) (Nat.cast_nonneg _)
      obtain ⟨v, -, hv⟩ := dN_attain (fs_poly hP) (hW_inv hb)
      rw [dW_eq, hv]; exact hW_nonneg hb v
    have h6 : Psi n ≤ (Ef n (dW W)) ^ 2 / (4 * area W) := csInf_le (quot_bdd _) ⟨W, hb, rfl⟩
    have h7 : (Afree n : ℝ) ^ 2 * Psi n ≤ (PI J f + 40 * (n : ℝ) ^ 2 * Afree n) ^ 2 / (64 * PI J f) := by
      calc _ ≤ (Afree n : ℝ) ^ 2 * ((Ef n (dW W)) ^ 2 / (4 * area W)) := by gcongr
        _ = (Afree n * Ef n (dW W)) ^ 2 / (4 * area W) := by ring
        _ ≤ ((PI J f + 40 * (n : ℝ) ^ 2 * Afree n) / 4) ^ 2 / (4 * PI J f) := by gcongr
        _ = _ := by field_simp; ring
    have h8 : (PI J f + 40 * (n : ℝ) ^ 2 * Afree n) ^ 2 / (64 * PI J f) ≤ PI J f / 64 + 80 / 64 * (n : ℝ) ^ 2 * Afree n + 100 * (n : ℝ) ^ 4 := by
      rw [div_le_iff₀ (by positivity)]
      have : 1600 * (n : ℝ) ^ 4 * (Afree n) ^ 2 ≤ 1600 * (n : ℝ) ^ 4 * (4 * PI J f) := by gcongr
      nlinarith
    -- numbers
    have n2 : 2500 ≤ (n : ℝ) ^ 2 := by nlinarith
    have c1 : 100 * (n : ℝ) ^ 4 ≤ Afree n / 64 := by linarith
    have c2 : 29 * (n : ℝ) ^ 2 ≤ Afree n := by nlinarith
    have c3 : ((n : ℝ) ^ 2 + 2 * ((n : ℝ) + 1) ^ 2) ≤ 3.1 * (n : ℝ) ^ 2 := by nlinarith
    have c4 : ((n : ℝ) ^ 2 + 2 * ((n : ℝ) + 1) ^ 2) * Afree n ≤ 3.1 * (n : ℝ) ^ 2 * Afree n := by gcongr
    have c5 : 2500 * (Afree n : ℝ) ≤ (n : ℝ) ^ 2 * Afree n := by gcongr
    linarith
  · have key : ∀ x ∈ quot (Ef n), ((ff n : ℝ) - n ^ 2 * Afree n / 8) / (Afree n : ℝ) ^ 2 ≤ x := by
      rintro x ⟨W, hb, rfl⟩
      have h3 := mink_op hJ hB.sel.mem hb
      rw [sum_dW hJ (by omega) hb] at h3
      have ha := area_pos hb
      rw [div_le_iff₀ (by positivity), div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith
    have h3 := le_csInf (quot_ne n) key
    rw [div_le_iff₀ (by positivity)] at h3
    unfold Psi; linarith

end Fences.LS
#print axioms Fences.LS.exact_statement

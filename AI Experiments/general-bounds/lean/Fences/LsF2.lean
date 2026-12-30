import Fences.LsF1
import Fences.GbIso

/-! Bodies: inscribed polygons and area; the isoperimetric inequality and Minkowski's inequality -/

namespace Fences.LS
open Filter Topology MeasureTheory ComplexConjugate Finset
open Complex (I)

variable {W : Set ℂ}

/-! ### area by sectors -/

def Oct : Set ℂ := {u | 0 ≤ u.im ∧ u.im ≤ u.re}

theorem oct_cover (hb : IsBody W) : W ⊆ ⋃ p : Fin 4 × Bool, (fun u : ℂ => I ^ (p.1 : ℕ) * (if p.2 then conj u else u)) ⁻¹' (W ∩ Oct) := by
  intro u hu
  have hm : ∀ p : Fin 4 × Bool, I ^ (p.1 : ℕ) * (if p.2 then conj u else u) ∈ W := by
    rintro ⟨k, b⟩
    have h1 : (if b then conj u else u) ∈ W := by cases b <;> simp [hu, hb.refl u hu]
    simp only
    generalize (k : ℕ) = m
    induction m with
    | zero => simpa using h1
    | succ m ih => rw [pow_succ', mul_assoc]; exact hb.rot _ ih
  suffices h : ∃ p : Fin 4 × Bool, I ^ (p.1 : ℕ) * (if p.2 then conj u else u) ∈ Oct by
    obtain ⟨p, hp⟩ := h; exact Set.mem_iUnion.2 ⟨p, hm p, hp⟩
  obtain ⟨x, y⟩ := u
  have e2 : I ^ 2 = -1 := Complex.I_sq
  have e3 : I ^ 3 = -I := Complex.I_pow_three
  rcases le_total 0 x with h1 | h1 <;> rcases le_total 0 y with h2 | h2 <;> rcases le_total |x| |y| with h3 | h3 <;>
    simp only [abs_of_nonneg, abs_of_nonpos, h1, h2] at h3
  · exact ⟨(1, true), by simp [Oct]; constructor <;> linarith⟩
  · exact ⟨(0, false), by simp [Oct]; constructor <;> linarith⟩
  · exact ⟨(1, false), by simp [Oct]; constructor <;> linarith⟩
  · exact ⟨(0, true), by simp [Oct]; constructor <;> linarith⟩
  · exact ⟨(3, false), by simp [Oct, e3]; constructor <;> linarith⟩
  · exact ⟨(2, true), by simp [Oct]; constructor <;> linarith⟩
  · exact ⟨(3, true), by simp [Oct, e3]; constructor <;> linarith⟩
  · exact ⟨(2, false), by simp [Oct]; constructor <;> linarith⟩

theorem sym_mp (p : Fin 4 × Bool) : MeasurePreserving (fun u : ℂ => I ^ (p.1 : ℕ) * (if p.2 then conj u else u)) volume volume := by
  have h1 : MeasurePreserving (fun u : ℂ => I ^ (p.1 : ℕ) * u) volume volume := by
    have hm : I ^ (p.1 : ℕ) ∈ Submonoid.unitSphere ℂ := by simp [Submonoid.unitSphere]
    exact (rotation ⟨_, hm⟩).measurePreserving
  cases h : p.2
  · simpa using h1
  · have := h1.comp Complex.conjLIE.measurePreserving
    simpa [Function.comp_def] using this

theorem oct_meas : MeasurableSet Oct := by unfold Oct; measurability

theorem vol_oct (hb : IsBody W) : volume W ≤ 8 * volume (W ∩ Oct) := by
  have hm : MeasurableSet (W ∩ Oct) := hb.compact.measurableSet.inter oct_meas
  refine (measure_mono (oct_cover hb)).trans ((measure_iUnion_le _).trans (le_of_eq ?_))
  simp only [fun p => (sym_mp p).measure_preimage hm.nullMeasurableSet]
  rw [tsum_fintype]; simp

/-- a triangle with one vertex at the origin -/
def Tri (R σ τ : ℝ) : Set ℂ := {u | u.re ∈ Set.Ioc 0 R ∧ σ * u.re ≤ u.im ∧ u.im ≤ τ * u.re}

theorem vol_tri {R σ τ : ℝ} (hR : 0 ≤ R) (h : σ ≤ τ) : volume (Tri R σ τ) = ENNReal.ofReal ((τ - σ) * R ^ 2 / 2) := by
  have e : Tri R σ τ = Complex.measurableEquivRealProd ⁻¹' {p : ℝ × ℝ | p.1 ∈ Set.Ioc 0 R ∧ p.2 ∈ Set.Icc (σ * p.1) (τ * p.1)} := by
    ext u; simp [Tri, Complex.measurableEquivRealProd_apply]
  have hms : MeasurableSet {p : ℝ × ℝ | p.1 ∈ Set.Ioc 0 R ∧ p.2 ∈ Set.Icc (σ * p.1) (τ * p.1)} := measurableSet_region_between_cc (by fun_prop) (by fun_prop) measurableSet_Ioc
  rw [e, Complex.volume_preserving_equiv_real_prod.measure_preimage hms.nullMeasurableSet]
  rw [Measure.volume_eq_prod, Measure.prod_apply hms]
  have e2 : ∀ x : ℝ, volume (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 ∈ Set.Ioc 0 R ∧ p.2 ∈ Set.Icc (σ * p.1) (τ * p.1)}) = (Set.Ioc 0 R).indicator (fun x => ENNReal.ofReal ((τ - σ) * x)) x := fun x => by
    by_cases hx : x ∈ Set.Ioc 0 R
    · rw [Set.indicator_of_mem hx]
      have : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 ∈ Set.Ioc 0 R ∧ p.2 ∈ Set.Icc (σ * p.1) (τ * p.1)} = Set.Icc (σ * x) (τ * x) := by ext y; simp [hx.1, hx.2]
      rw [this, Real.volume_Icc]; congr 1; ring
    · rw [Set.indicator_of_notMem hx]
      have : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 ∈ Set.Ioc 0 R ∧ p.2 ∈ Set.Icc (σ * p.1) (τ * p.1)} = ∅ := by
        ext y; simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]; exact fun h => hx h.1
      rw [this, measure_empty]
  simp only [e2]
  rw [lintegral_indicator measurableSet_Ioc, ← ofReal_integral_eq_lintegral_ofReal]
  · rw [integral_const_mul, ← intervalIntegral.integral_of_le hR, integral_id]; congr 1; ring
  · exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Set.Ioc_subset_Icc_self
  · refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun x hx => ?_)
    exact mul_nonneg (by linarith) hx.1.le

theorem body_vol (hb : IsBody W) : volume W ≠ ⊤ := hb.compact.measure_lt_top.ne

/-- the inscribed polygon with vertices at the slopes `i/N` -/
theorem poly (hb : IsBody W) {N : ℕ} (hN : 1 ≤ N) : ∃ a s : ℕ → ℝ, (∀ i < N, 0 < a i) ∧ (∀ i < N, 0 ≤ s i ∧ s i ≤ 1) ∧
    (∀ t, 0 ≤ t → t ≤ 1 → ∑ j ∈ range N, a j * (1 + max (s j) t) ≤ hW W ⟨1, t⟩) ∧
    area W * (1 - 1 / N) ≤ 4 * ∑ i ∈ range N, ∑ j ∈ range N, a i * a j * (1 + max (s i) (s j)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  set R : ℕ → ℝ := fun i => rad W hb (i / N) with hR
  have hRp : ∀ i, 0 < R i := fun i => rad_pos hb _
  set a : ℕ → ℝ := fun i => (i + 1 : ℕ) / N * R (i + 1) - i / N * R i with ha
  set c : ℕ → ℝ := fun i => R i - R (i + 1) with hc
  have hle : ∀ i : ℕ, (i : ℝ) / N ≤ (i + 1 : ℕ) / N := fun i => by gcongr; simp
  have hc0 : ∀ i, 0 ≤ c i := fun i => sub_nonneg.2 (rad_anti hb (by positivity) (hle i))
  have hac : ∀ i < N, c i ≤ a i := fun i hi => by
    have h1 := rad_mono hb (show 0 ≤ (i : ℝ) / N by positivity) (hle i) (by rw [div_le_one hN0]; exact_mod_cast hi)
    simp only [hc, ha, hR]; linarith
  have ha0 : ∀ i < N, 0 < a i := fun i hi => by
    by_contra h
    push Not at h
    have h1 := hac i hi; have h2 := hc0 i
    have h3 : c i = 0 := by linarith
    have h4 : a i = 0 := by linarith
    have h5 : R i = R (i + 1) := by simp only [hc] at h3; linarith
    simp only [ha] at h4; rw [h5] at h4
    have h6 : ((i + 1 : ℕ) : ℝ) / N * R (i + 1) - i / N * R (i + 1) = R (i + 1) / N := by push_cast; ring
    rw [h6] at h4
    have := div_pos (hRp (i + 1)) hN0; linarith
  set s : ℕ → ℝ := fun i => c i / a i with hs
  have has : ∀ i < N, a i * s i = c i := fun i hi => mul_div_cancel₀ _ (ha0 i hi).ne'
  have hs01 : ∀ i < N, 0 ≤ s i ∧ s i ≤ 1 := fun i hi => ⟨div_nonneg (hc0 i) (ha0 i hi).le, (div_le_one (ha0 i hi)).2 (hac i hi)⟩
  have hstep : ∀ i, i + 1 < N → s i ≤ s (i + 1) := fun i hi => by
    simp only [hs]
    rw [div_le_div_iff₀ (ha0 i (by omega)) (ha0 (i + 1) hi)]
    have h1 := rad_conv hb (((i + 1 : ℕ) : ℝ) / N) (1 / N)
    have e1 : ((i + 1 : ℕ) : ℝ) / N - 1 / N = i / N := by push_cast; ring
    have e2 : ((i + 1 : ℕ) : ℝ) / N + 1 / N = (i + 1 + 1 : ℕ) / N := by push_cast; ring
    rw [e1, e2] at h1
    have h2 : 2 * R i * R (i + 1 + 1) ≤ R (i + 1) * (R i + R (i + 1 + 1)) := h1
    have h3 : 0 ≤ (R (i + 1) * (R i + R (i + 1 + 1)) - 2 * R i * R (i + 1 + 1)) / N := div_nonneg (by linarith) hN0.le
    have h4 : c (i + 1) * a i - c i * a (i + 1) = (R (i + 1) * (R i + R (i + 1 + 1)) - 2 * R i * R (i + 1 + 1)) / N := by
      simp only [hc, ha]; push_cast; ring
    linarith
  have hsm : ∀ i j, i ≤ j → j < N → s i ≤ s j := fun i j hij => by
    induction j, hij using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ j hij ih => intro hj; exact (ih (by omega)).trans (hstep j hj)
  -- telescoping sums
  have ta : ∀ k, ∑ j ∈ range k, a j = k / N * R k := fun k => by
    have := sum_range_sub (fun i : ℕ => (i : ℝ) / N * R i) k
    simp only [ha]; rw [this]; simp
  have tc : ∀ k ≤ N, ∑ j ∈ Ico k N, c j = R k - R N := fun k hk => by
    have := sum_Ico_sub (fun i : ℕ => R i) hk
    simp only [hc]; rw [← neg_sub, ← this, ← sum_neg_distrib]; exact sum_congr rfl fun i _ => by ring
  have taN : ∑ j ∈ range N, a j = R N := by rw [ta, div_self hN0.ne', one_mul]
  have T : ∀ t k, k ≤ N → (∀ j < k, s j ≤ t) → (∀ j, k ≤ j → j < N → t ≤ s j) → ∑ j ∈ range N, a j * (1 + max (s j) t) = R k * (1 + t * (k / N)) := by
    intro t k hk h1 h2
    have e : ∑ j ∈ range N, a j * (1 + max (s j) t) = ∑ j ∈ range N, a j + ∑ j ∈ range N, a j * max (s j) t := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun j _ => by ring
    have e1 : ∑ j ∈ range k, a j * max (s j) t = t * ∑ j ∈ range k, a j := by
      rw [mul_sum]; exact sum_congr rfl fun j hj => by rw [max_eq_right (h1 j (mem_range.1 hj))]; ring
    have e2 : ∑ j ∈ Ico k N, a j * max (s j) t = ∑ j ∈ Ico k N, c j :=
      sum_congr rfl fun j hj => by rw [mem_Ico] at hj; rw [max_eq_left (h2 j hj.1 hj.2), has j hj.2]
    rw [e, ← sum_range_add_sum_Ico (fun j => a j * max (s j) t) hk, e1, e2, taN, ta, tc k hk]; ring
  refine ⟨a, s, ha0, hs01, fun t ht0 ht1 => ?_, ?_⟩
  · obtain ⟨k, hk, h1, h2⟩ : ∃ k ≤ N, (∀ j < k, s j ≤ t) ∧ ∀ j, k ≤ j → j < N → t ≤ s j := by
      by_cases h : ∃ j, j < N ∧ t < s j
      · classical
        refine ⟨Nat.find h, (Nat.find_spec h).1.le, fun j hj => ?_, fun j hj hjN => (Nat.find_spec h).2.le.trans (hsm _ _ hj hjN)⟩
        by_contra hcon
        exact Nat.find_min h hj ⟨hj.trans (Nat.find_spec h).1, not_le.1 hcon⟩
      · push Not at h; exact ⟨N, le_rfl, h, fun j h1 h2 => absurd h2 (by omega)⟩
    rw [T t k hk h1 h2]
    have := le_hW hb (rad_mem hb ((k : ℝ) / N)) ⟨1, t⟩
    refine le_trans (le_of_eq ?_) this
    simp [ip, hR]; ring
  · -- the double sum
    have h1 : ∀ i ∈ range N, ∑ j ∈ range N, a i * a j * (1 + max (s i) (s j)) = R i * R (i + 1) / N := fun i hi => by
      have hi := mem_range.1 hi
      have h2 := T (s i) i hi.le (fun j hj => hsm j i hj.le hi) fun j hj hjN => hsm i j hj hjN
      have e : ∑ j ∈ range N, a i * a j * (1 + max (s i) (s j)) = a i * ∑ j ∈ range N, a j * (1 + max (s j) (s i)) := by
        rw [mul_sum]; exact sum_congr rfl fun j _ => by rw [max_comm]; ring
      rw [e, h2]
      have h3 := has i hi
      calc a i * (R i * (1 + s i * (i / N))) = R i * (a i + (a i * s i) * (i / N)) := by ring
        _ = _ := by rw [h3]; simp only [ha, hc]; push_cast; field_simp; ring
    rw [sum_congr rfl h1]
    -- area
    have h2 : W ∩ Oct ⊆ {u : ℂ | u.re = 0} ∪ ⋃ i ∈ range N, Tri (R i) (i / N) ((i + 1 : ℕ) / N) := by
      rintro u ⟨hu, h0, h3⟩
      by_cases hx : u.re = 0
      · exact Or.inl hx
      right
      have hx0 : 0 < u.re := lt_of_le_of_ne (h0.trans h3) (Ne.symm hx)
      set σ := u.im / u.re with hσ
      have hσ0 : 0 ≤ σ := by positivity
      have hσ1 : σ ≤ 1 := (div_le_one hx0).2 h3
      have hmem : (u.re : ℂ) * (1 + σ * I) ∈ W := by
        convert hu using 1; apply Complex.ext <;> simp [hσ]; field_simp
      -- the index
      obtain ⟨i, hi, h4, h5⟩ : ∃ i < N, (i : ℝ) / N ≤ σ ∧ σ ≤ (i + 1 : ℕ) / N := by
        rcases hσ1.eq_or_lt with h | h
        · exact ⟨N - 1, by omega, by rw [h, div_le_one hN0]; exact_mod_cast Nat.sub_le _ _, by rw [h, Nat.sub_add_cancel hN, div_self hN0.ne']⟩
        · refine ⟨⌊σ * N⌋₊, (Nat.floor_lt (by positivity)).2 (by nlinarith), ?_, ?_⟩
          · rw [div_le_iff₀ hN0]; exact Nat.floor_le (by positivity)
          · rw [le_div_iff₀ hN0]; push_cast; exact (Nat.lt_floor_add_one _).le
      have hσu : u.im = σ * u.re := by rw [hσ]; field_simp
      refine Set.mem_iUnion₂.2 ⟨i, mem_range.2 hi, ⟨hx0, ?_⟩, ?_, ?_⟩
      · exact (le_rad hb hmem).trans (rad_anti hb (by positivity) h4)
      · rw [hσu]; gcongr
      · rw [hσu]; gcongr
    have hnull : volume {u : ℂ | u.re = 0} = 0 := by
      have := Complex.volume_preserving_equiv_real_prod.measure_preimage (s := {p : ℝ × ℝ | p.1 = 0}) (measurableSet_eq_fun measurable_fst measurable_const).nullMeasurableSet
      have e : {u : ℂ | u.re = 0} = Complex.measurableEquivRealProd ⁻¹' {p : ℝ × ℝ | p.1 = 0} := by ext u; simp [Complex.measurableEquivRealProd_apply]
      rw [e, this, show {p : ℝ × ℝ | p.1 = 0} = ({0} : Set ℝ) ×ˢ Set.univ by ext p; simp, Measure.volume_eq_prod, Measure.prod_prod]; simp
    have h3 : volume W ≤ ENNReal.ofReal (4 * ∑ i ∈ range N, R i ^ 2 / N) := by
      refine (vol_oct hb).trans ?_
      have h4 : volume (W ∩ Oct) ≤ ∑ i ∈ range N, ENNReal.ofReal (R i ^ 2 / N / 2) := by
        refine (measure_mono h2).trans ((measure_union_le _ _).trans ?_)
        rw [hnull, zero_add]
        refine (measure_biUnion_finset_le _ _).trans (le_of_eq (sum_congr rfl fun i _ => ?_))
        rw [vol_tri (hRp i).le (hle i)]; congr 1; push_cast; ring
      rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity] at h4
      refine (mul_le_mul_right h4 8).trans (le_of_eq ?_)
      rw [show (8 : ENNReal) = ENNReal.ofReal 8 by simp, ← ENNReal.ofReal_mul (by norm_num), ← sum_div]; congr 1; ring
    have h4 : area W ≤ 4 * ∑ i ∈ range N, R i ^ 2 / N := ENNReal.toReal_le_of_le_ofReal (by positivity) h3
    have hN1 : 0 ≤ 1 - 1 / (N : ℝ) := by rw [sub_nonneg, div_le_one hN0]; exact_mod_cast hN
    calc area W * (1 - 1 / N) ≤ (4 * ∑ i ∈ range N, R i ^ 2 / N) * (1 - 1 / N) := by gcongr
      _ = 4 * ∑ i ∈ range N, R i ^ 2 / N * (1 - 1 / N) := by rw [mul_assoc, sum_mul]
      _ ≤ _ := by
        gcongr with i hi
        have hi := mem_range.1 hi
        have h5 := rad_mono hb (show 0 ≤ (i : ℝ) / N by positivity) (hle i) (by rw [div_le_one hN0]; exact_mod_cast hi)
        change (1 + (i : ℝ) / N) * R i ≤ (1 + ((i + 1 : ℕ) : ℝ) / N) * R (i + 1) at h5
        have h6 : R i * (1 - 1 / N) ≤ R (i + 1) := by
          have p1 := hRp i; have p2 := hRp (i + 1)
          have x0 : (0 : ℝ) ≤ i / N := by positivity
          have y0 : (0 : ℝ) < 1 / N := by positivity
          have e : ((i + 1 : ℕ) : ℝ) / N = i / N + 1 / N := by push_cast; ring
          rw [e] at h5
          have q : 0 < 1 + ((i : ℝ) / N + 1 / N) := by positivity
          refine le_of_mul_le_mul_left (h5.trans' ?_) q
          have : (1 + ((i : ℝ) / N + 1 / N)) * (R i * (1 - 1 / N)) = (1 + i / N) * R i - R i * (1 / N) * (i / N + 1 / N) := by ring
          rw [this]; have : 0 ≤ R i * (1 / N) * ((i : ℝ) / N + 1 / N) := by positivity
          linarith
        calc R i ^ 2 / N * (1 - 1 / N) = R i * (R i * (1 - 1 / N)) / N := by ring
          _ ≤ _ := by have := hRp i; gcongr

end Fences.LS

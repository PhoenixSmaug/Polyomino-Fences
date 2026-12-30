import Fences.LsA5

/-! Convex bodies with the symmetry of the square: support function, inscribed polygons, area -/

namespace Fences.LS
open Filter Topology MeasureTheory ComplexConjugate Finset
open Complex (I)

theorem ip_cont (v : ℂ) : Continuous fun u => ip u v := by unfold ip; fun_prop
theorem ip_add (u u' v : ℂ) : ip (u + u') v = ip u v + ip u' v := by simp [ip]; ring
theorem ip_smul (r : ℝ) (u v : ℂ) : ip (r * u) v = r * ip u v := by simp [ip]; ring
theorem ip_smul' (r : ℝ) (u v : ℂ) : ip u (r * v) = r * ip u v := by simp [ip]; ring
theorem ip_leb (u v : ℂ) : ip u v ≤ ‖u‖ * ‖v‖ := by
  have h : ip u v ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by
    rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]; unfold ip
    nlinarith [sq_nonneg (u.re * v.im - u.im * v.re)]
  exact (abs_le_of_sq_le_sq' h (by positivity)).2

variable {W : Set ℂ}

theorem IsBody.bdd (hb : IsBody W) (v : ℂ) : BddAbove ((fun u => ip u v) '' W) := (hb.compact.image (ip_cont v)).bddAbove
theorem IsBody.ne (hb : IsBody W) : W.Nonempty := hb.interior.mono interior_subset
theorem IsBody.neg (hb : IsBody W) {u : ℂ} (h : u ∈ W) : -u ∈ W := by
  have := hb.rot _ (hb.rot _ h); rwa [← mul_assoc, Complex.I_mul_I, neg_one_mul] at this
theorem IsBody.zero_int (hb : IsBody W) : (0 : ℂ) ∈ _root_.interior W := by
  obtain ⟨u, hu⟩ := hb.interior
  have h1 : -u ∈ _root_.interior W := by
    have h2 : (Homeomorph.neg ℂ) ⁻¹' W = W := by
      ext z; exact ⟨fun h => by have := hb.neg h; simpa using this, fun h => hb.neg h⟩
    have h3 := (Homeomorph.neg ℂ).preimage_interior W
    rw [h2] at h3; rw [← h3] at hu; exact hu
  have h2 := hb.convex.interior hu h1 (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simpa using h2
theorem IsBody.zero (hb : IsBody W) : (0 : ℂ) ∈ W := interior_subset hb.zero_int
theorem IsBody.scale (hb : IsBody W) {u : ℂ} (h : u ∈ W) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : (r : ℂ) * u ∈ W := by
  have := hb.convex h hb.zero h0 (show 0 ≤ 1 - r by linarith) (by ring)
  simpa using this
theorem IsBody.comb (hb : IsBody W) {u v : ℂ} (h : u ∈ W) (h' : v ∈ W) {r s : ℝ} (h0 : 0 ≤ r) (h1 : 0 ≤ s) (h2 : r + s = 1) : (r : ℂ) * u + s * v ∈ W := by
  have := hb.convex h h' h0 h1 h2
  simpa using this

theorem le_hW (hb : IsBody W) {u : ℂ} (h : u ∈ W) (v : ℂ) : ip u v ≤ hW W v := le_csSup (hb.bdd v) ⟨u, h, rfl⟩
theorem hW_le (hb : IsBody W) {v : ℂ} {c : ℝ} (h : ∀ u ∈ W, ip u v ≤ c) : LS.hW W v ≤ c :=
  csSup_le (hb.ne.image _) (by rintro _ ⟨u, hu, rfl⟩; exact h u hu)
theorem hW_nonneg (hb : IsBody W) (v : ℂ) : 0 ≤ LS.hW W v := by have := le_hW hb hb.zero v; simpa [ip] using this
theorem hW_attain (hb : IsBody W) (v : ℂ) : ∃ u ∈ W, LS.hW W v = ip u v := by
  obtain ⟨u, hu, h⟩ := hb.compact.exists_isMaxOn hb.ne (ip_cont v).continuousOn
  exact ⟨u, hu, le_antisymm (hW_le hb fun w hw => h hw) (le_hW hb hu v)⟩
theorem hW_add (hb : IsBody W) (v w : ℂ) : LS.hW W (v + w) ≤ LS.hW W v + LS.hW W w := hW_le hb fun u hu => by
  have h1 := le_hW hb hu v; have h2 := le_hW hb hu w
  have : ip u (v + w) = ip u v + ip u w := by simp [ip]; ring
  linarith
theorem hW_smul (hb : IsBody W) {r : ℝ} (hr : 0 ≤ r) (v : ℂ) : LS.hW W (r * v) = r * LS.hW W v := by
  obtain ⟨u, hu, h⟩ := hW_attain hb v
  refine le_antisymm (hW_le hb fun w hw => ?_) ?_
  · rw [ip_smul']; exact mul_le_mul_of_nonneg_left (le_hW hb hw v) hr
  · rw [h, ← ip_smul']; exact le_hW hb hu _
theorem hW_I (hb : IsBody W) (v : ℂ) : LS.hW W (I * v) = LS.hW W v := by
  have key : ∀ v, LS.hW W (I * v) ≤ LS.hW W v := fun v => hW_le hb fun u hu => by
    have h1 := le_hW hb (hb.neg (hb.rot u hu)) v
    have : ip u (I * v) = ip (-(I * u)) v := by simp [ip]; ring
    rw [this]; exact h1
  refine le_antisymm (key v) ?_
  have h1 := (key (I * (I * v))).trans ((key (I * v)))
  have e : I * (I * (I * v)) = -(I * v) := by rw [← mul_assoc I I, Complex.I_mul_I, neg_one_mul]
  have h2 := (key (I * (I * (I * v)))).trans h1
  have e2 : I * (I * (I * (I * v))) = v := by rw [e, mul_neg, ← mul_assoc, Complex.I_mul_I]; simp
  rwa [e2] at h2
theorem hW_conj (hb : IsBody W) (v : ℂ) : LS.hW W (conj v) = LS.hW W v := by
  have key : ∀ v, LS.hW W (conj v) ≤ LS.hW W v := fun v => hW_le hb fun u hu => by
    have h1 := le_hW hb (hb.refl u hu) v
    have : ip u (conj v) = ip (conj u) v := by simp [ip]
    rw [this]; exact h1
  refine le_antisymm (key v) ?_
  have := key (conj v); rwa [Complex.conj_conj] at this
theorem hW_neg (hb : IsBody W) (v : ℂ) : LS.hW W (-v) = LS.hW W v := by
  have := hW_I hb (I * v); rw [← mul_assoc, Complex.I_mul_I, neg_one_mul] at this; rw [this, hW_I hb]

/-- the class of a vector -/
noncomputable def srt (v : ℂ) : ℂ := ⟨max |v.re| |v.im|, min |v.re| |v.im|⟩
theorem D4_srt {f : ℂ → ℝ} (h1 : ∀ v, f (I * v) = f v) (h2 : ∀ v, f (conj v) = f v) (v : ℂ) : f v = f (srt v) := by
  have hn : ∀ v, f (-v) = f v := fun v => by
    have := h1 (I * v); rw [← mul_assoc, Complex.I_mul_I, neg_one_mul] at this; rw [this, h1]
  have hr : ∀ v : ℂ, f ⟨-v.re, v.im⟩ = f v := fun v => by
    rw [← hn, ← h2]; congr 1; apply Complex.ext <;> simp
  have hs : ∀ v : ℂ, f ⟨v.im, v.re⟩ = f v := fun v => by
    rw [← h2 v, ← h1 (conj v)]; congr 1; apply Complex.ext <;> simp
  have ha : f v = f ⟨|v.re|, |v.im|⟩ := by
    rcases abs_cases v.re with ⟨h, _⟩ | ⟨h, _⟩ <;> rcases abs_cases v.im with ⟨h', _⟩ | ⟨h', _⟩ <;> rw [h, h']
    · rw [← h2 v]; congr 1
    · exact (hr v).symm
    · rw [← hn v]; congr 1
  rw [ha]; unfold srt
  rcases le_total |v.im| |v.re| with h | h
  · rw [max_eq_left h, min_eq_right h]
  · rw [max_eq_right h, min_eq_left h]; exact (hs ⟨|v.re|, |v.im|⟩).symm

/-- the bilinear function `φ` for real classes -/
noncomputable def ph (v w : ℂ) : ℝ := max (v.re * (w.re + w.im)) ((v.re + v.im) * w.re)

/-! ### the radial function -/

theorem ray_ex (hb : IsBody W) (σ : ℝ) : ∃ R : ℝ, 0 < R ∧ (R : ℂ) * (1 + σ * I) ∈ W ∧ ∀ r : ℝ, (r : ℂ) * (1 + σ * I) ∈ W → r ≤ R := by
  set S := {r : ℝ | (r : ℂ) * (1 + σ * I) ∈ W} with hS
  have hc : Continuous fun r : ℝ => (r : ℂ) * (1 + σ * I) := by fun_prop
  have hcl : IsClosed S := hb.compact.isClosed.preimage hc
  obtain ⟨M, hM⟩ := hb.compact.isBounded.exists_norm_le
  have hbd : BddAbove S := ⟨M, fun r hr => by
    have h1 := hM _ hr
    have h2 := Complex.abs_re_le_norm ((r : ℂ) * (1 + σ * I))
    simp at h1 h2
    exact (le_abs_self r).trans (h2.trans h1)⟩
  have h0 : S ∈ 𝓝 (0 : ℝ) := by
    have : W ∈ 𝓝 ((fun r : ℝ => (r : ℂ) * (1 + σ * I)) 0) := by simpa using mem_interior_iff_mem_nhds.1 hb.zero_int
    exact hc.continuousAt this
  obtain ⟨ε, hε, h1⟩ := Metric.mem_nhds_iff.1 h0
  have h2 : ε / 2 ∈ S := h1 (by simp [abs_of_pos hε]; linarith)
  refine ⟨sSup S, (by linarith : 0 < ε / 2).trans_le (le_csSup hbd h2), hcl.csSup_mem ⟨_, h2⟩ hbd, fun r hr => le_csSup hbd hr⟩

noncomputable def rad (W : Set ℂ) (hb : IsBody W) (σ : ℝ) : ℝ := (ray_ex hb σ).choose
theorem rad_pos (hb : IsBody W) (σ : ℝ) : 0 < rad W hb σ := (ray_ex hb σ).choose_spec.1
theorem rad_mem (hb : IsBody W) (σ : ℝ) : (rad W hb σ : ℂ) * (1 + σ * I) ∈ W := (ray_ex hb σ).choose_spec.2.1
theorem le_rad (hb : IsBody W) {σ r : ℝ} (h : (r : ℂ) * (1 + σ * I) ∈ W) : r ≤ rad W hb σ := (ray_ex hb σ).choose_spec.2.2 r h

theorem rad_anti (hb : IsBody W) {σ τ : ℝ} (h0 : 0 ≤ σ) (h : σ ≤ τ) : rad W hb τ ≤ rad W hb σ := by
  rcases h0.eq_or_lt with rfl | h0
  · refine le_rad hb ?_
    have h1 := rad_mem hb τ
    have := hb.comb h1 (hb.refl _ h1) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    convert this using 1; simp; ring
  · have hτ : 0 < τ := h0.trans_le h
    refine le_rad hb ?_
    have h1 := rad_mem hb τ
    have := hb.comb h1 (hb.refl _ h1) (r := (1 + σ / τ) / 2) (s := (1 - σ / τ) / 2) (by positivity) (by linarith [(div_le_one hτ).2 h]) (by ring)
    have hτ' : (τ : ℂ) ≠ 0 := by exact_mod_cast hτ.ne'
    convert this using 1; simp; field_simp; ring

theorem rad_mono (hb : IsBody W) {σ τ : ℝ} (h0 : 0 ≤ σ) (h : σ ≤ τ) (h1 : τ ≤ 1) : (1 + σ) * rad W hb σ ≤ (1 + τ) * rad W hb τ := by
  rcases eq_or_lt_of_le (h.trans h1) with he | he
  · have : τ = σ := by linarith
    rw [this]
  have hm := rad_mem hb σ
  have hs : I * conj ((rad W hb σ : ℂ) * (1 + σ * I)) ∈ W := hb.rot _ (hb.refl _ hm)
  have h2 : (1 + σ) / (1 + τ) * rad W hb σ ≤ rad W hb τ := by
    refine le_rad hb ?_
    -- weights
    have hp : (0 : ℝ) < (1 - σ) * (1 + τ) := mul_pos (by linarith) (by linarith)
    have := hb.comb hm hs (r := (1 - σ * τ) / ((1 - σ) * (1 + τ))) (s := (τ - σ) / ((1 - σ) * (1 + τ))) (div_nonneg (by nlinarith) hp.le) (div_nonneg (by linarith) hp.le)
      (by rw [← add_div, div_eq_one_iff_eq hp.ne']; ring)
    convert this using 1
    have a1 : (1 - σ : ℂ) ≠ 0 := by exact_mod_cast (by linarith : 1 - σ ≠ 0)
    have a2 : (1 + τ : ℂ) ≠ 0 := by exact_mod_cast (by linarith : 1 + τ ≠ 0)
    simp; field_simp
    ring_nf; simp only [Complex.I_sq]; ring
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)] at h2; linarith

theorem rad_conv (hb : IsBody W) (σ δ : ℝ) : 2 * rad W hb (σ - δ) * rad W hb (σ + δ) ≤ rad W hb σ * (rad W hb (σ - δ) + rad W hb (σ + δ)) := by
  have p0 := rad_pos hb (σ - δ); have p2 := rad_pos hb (σ + δ)
  set A := rad W hb (σ - δ) with hA
  set B := rad W hb (σ + δ) with hB
  have h2 : 2 * A * B / (A + B) ≤ rad W hb σ := by
    refine le_rad hb ?_
    have := hb.comb (rad_mem hb (σ - δ)) (rad_mem hb (σ + δ)) (r := B / (A + B)) (s := A / (A + B)) (by positivity) (by positivity) (by field_simp; ring)
    convert this using 1
    have a1 : (A + B : ℂ) ≠ 0 := by exact_mod_cast (by positivity : A + B ≠ 0)
    rw [← hA, ← hB]; push_cast; field_simp; ring
  rwa [div_le_iff₀ (by positivity)] at h2

end Fences.LS

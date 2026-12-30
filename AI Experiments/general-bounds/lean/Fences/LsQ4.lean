import Fences.LsQ3

/-! The Banach space of the states modulo translations with a momentum `k`, and the transfer operator. (For [Theorem 27.1].) -/

namespace Fences.LS
open Finset
open Complex (I)
open scoped ENNReal

abbrev SN := {R : Rel2 // IsSt R ∧ mn R = 0}
noncomputable abbrev ES := lp (fun _ : SN => ℂ) 1

/-- the phase of a translation -/
noncomputable def fph (k : ℝ) (a : ℤ) : ℂ := Complex.exp (((-(k * a) : ℝ) : ℂ) * I)
theorem fph_norm (k : ℝ) (a : ℤ) : ‖fph k a‖ = 1 := Complex.norm_exp_ofReal_mul_I _
theorem fph_add (k : ℝ) (a b : ℤ) : fph k (a + b) = fph k a * fph k b := by unfold fph; rw [← Complex.exp_add]; congr 1; push_cast; ring
theorem fph_zero (k : ℝ) : fph k 0 = 1 := by simp [fph]

theorem nrm_mem {R : Rel2} (h : IsSt R) : IsSt (sh (-mn R) R) ∧ mn (sh (-mn R) R) = 0 := ⟨st_sh h _, by rw [mn_sh h]; ring⟩

open Classical in
/-- the vector of a state -/
noncomputable def br (η k : ℝ) (R : Rel2) : ES := if h : IsSt R then (fph k (mn R) * NN η R) • lp.single 1 ⟨_, nrm_mem h⟩ (1 : ℂ) else 0

variable {η k : ℝ}

theorem br_eq {R : Rel2} (h : IsSt R) : br η k R = (fph k (mn R) * NN η R) • lp.single 1 (⟨_, nrm_mem h⟩ : SN) (1 : ℂ) := by unfold br; rw [dif_pos h]
theorem br_norm (hη : 0 < η) (hz : η < zc) {R : Rel2} (h : IsSt R) : ‖br η k R‖ = NN η R := by
  rw [br_eq h, norm_smul, norm_mul, fph_norm, one_mul, Complex.norm_real, Real.norm_of_nonneg (NN_pos hη hz h).le, lp.norm_single (by norm_num), norm_one, mul_one]
theorem br_sh {R : Rel2} (h : IsSt R) (a : ℤ) : br η k (sh a R) = fph k a • br η k R := by
  rw [br_eq h, br_eq (st_sh h a), smul_smul]
  have e : (⟨_, nrm_mem (st_sh h a)⟩ : SN) = ⟨_, nrm_mem h⟩ := Subtype.ext (by simp only; rw [mn_sh h, sh_sh]; congr 1; ring)
  rw [e, mn_sh h, NN_sh, fph_add]; congr 1; ring

/-- operators are determined by their values on states -/
theorem ES_ext (hη : 0 < η) (hz : η < zc) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {Φ Ψ : ES →L[ℂ] F} (h : ∀ R, IsSt R → Φ (br η k R) = Ψ (br η k R)) : Φ = Ψ := by
  have h1 : ∀ s : SN, Φ (lp.single 1 s 1) = Ψ (lp.single 1 s 1) := fun s => by
    have h2 := h s.1 s.2.1
    have e : (⟨_, nrm_mem s.2.1⟩ : SN) = s := Subtype.ext (by simp only; rw [s.2.2, neg_zero, sh_zero])
    rw [br_eq s.2.1, e, map_smul, map_smul] at h2
    refine smul_right_injective _ ?_ h2
    exact mul_ne_zero (Complex.exp_ne_zero _) (by exact_mod_cast (NN_pos hη hz s.2.1).ne')
  ext1 f
  have hf := lp.hasSum_single (p := 1) (by norm_num) f
  have h3 : ∀ s : SN, lp.single 1 s (f s) = f s • (lp.single 1 s (1 : ℂ) : ES) := fun s => by rw [← lp.single_smul, smul_eq_mul, mul_one]
  have a1 := hf.mapL Φ; have a2 := hf.mapL Ψ
  refine a1.unique (a2.congr_fun fun s => ?_)
  change Φ (lp.single 1 s (f s)) = Ψ (lp.single 1 s (f s))
  rw [h3, map_smul, map_smul, h1]

/-- the universal property -/
theorem ES_lift (hη : 0 < η) (hz : η < zc) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {C : ℝ} (hC : 0 ≤ C) (c : Rel2 → F) (h1 : ∀ R, IsSt R → ‖c R‖ ≤ C * NN η R) (h2 : ∀ R a, IsSt R → c (sh a R) = fph k a • c R) :
    ∃ Φ : ES →L[ℂ] F, ‖Φ‖ ≤ C ∧ ∀ R, IsSt R → Φ (br η k R) = c R := by
  let d : SN → F := fun s => ((NN η s.1 : ℝ) : ℂ)⁻¹ • c s.1
  have hd : ∀ s, ‖d s‖ ≤ C := fun s => by
    have h3 := NN_pos hη hz s.2.1
    simp only [d]; rw [norm_smul, _root_.norm_inv, Complex.norm_real, Real.norm_of_nonneg h3.le, inv_mul_le_iff₀ h3, mul_comm]; exact h1 s.1 s.2.1
  have hsn : ∀ f : ES, Summable fun s => ‖f s‖ := fun f => by
    have := (lp.memℓp f).summable (by norm_num); simpa using this
  have hfn : ∀ f : ES, ‖f‖ = ∑' s, ‖f s‖ := fun f => by
    have := lp.norm_eq_tsum_rpow (p := 1) (by norm_num) f; simpa using this
  have hs : ∀ f : ES, Summable fun s => f s • d s := fun f => Summable.of_norm_bounded ((hsn f).mul_right C) fun s => by rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hd s) (norm_nonneg _)
  let Φ₀ : ES →ₗ[ℂ] F :=
    { toFun := fun f => ∑' s, f s • d s
      map_add' := fun f g => by rw [← (hs f).tsum_add (hs g)]; exact tsum_congr fun s => by rw [lp.coeFn_add, Pi.add_apply, add_smul]
      map_smul' := fun a f => by rw [RingHom.id_apply, ← (hs f).tsum_const_smul]; exact tsum_congr fun s => by rw [lp.coeFn_smul, Pi.smul_apply, smul_assoc] }
  have hb : ∀ f, ‖Φ₀ f‖ ≤ C * ‖f‖ := fun f => by
    change ‖∑' s, f s • d s‖ ≤ _
    rw [hfn, ← tsum_mul_left]
    refine tsum_of_norm_bounded ((hsn f).mul_left C).hasSum fun s => ?_
    rw [norm_smul, mul_comm]; exact mul_le_mul_of_nonneg_right (hd s) (norm_nonneg _)
  refine ⟨Φ₀.mkContinuous C hb, Φ₀.mkContinuous_norm_le hC hb, fun R hR => ?_⟩
  rw [br_eq hR, map_smul, LinearMap.mkContinuous_apply]
  change (fph k (mn R) * NN η R) • ∑' s, (lp.single 1 (⟨_, nrm_mem hR⟩ : SN) (1 : ℂ) : ES) s • d s = _
  rw [tsum_eq_single (⟨_, nrm_mem hR⟩ : SN) fun s hs => by rw [lp.single_apply_ne _ _ _ hs, zero_smul]]
  rw [lp.single_apply_self, one_smul]
  simp only [d]
  have h4 : c R = fph k (mn R) • c (sh (-mn R) R) := by
    rw [h2 R _ hR, smul_smul, ← fph_add, add_neg_cancel, fph_zero, one_smul]
  rw [NN_sh, smul_smul, h4]; congr 1
  have : ((NN η R : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (NN_pos hη hz hR).ne'
  field_simp

/-- the norm of an operator -/
theorem ES_norm (hη : 0 < η) (hz : η < zc) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {C : ℝ} (hC : 0 ≤ C) (Φ : ES →L[ℂ] F) (h1 : ∀ R, IsSt R → ‖Φ (br η k R)‖ ≤ C * NN η R) : ‖Φ‖ ≤ C := by
  obtain ⟨Ψ, h2, h3⟩ := ES_lift (k := k) hη hz hC (fun R => Φ (br η k R)) h1 fun R a hR => by rw [br_sh hR, map_smul]
  rw [ES_ext hη hz fun R hR => (h3 R hR).symm]; exact h2

/-! ### the transfer operator, restricted to some transitions -/

/-- predicates on transitions that are invariant under translations -/
def Inv2 (q : Rel2 → Finset ℤ → Prop) : Prop := ∀ a R S, q (sh a R) (shS a S) ↔ q R S

open Classical in
/-- the column of the restricted operator -/
noncomputable def ct (η k z : ℝ) (q : Rel2 → Finset ℤ → Prop) (R : Rel2) (S : Finset ℤ) : ES := (if Tc R S ∧ q R S then ((z ^ S.card : ℝ) : ℂ) else 0) • br η k (nx R S)

variable {z : ℝ} {q : Rel2 → Finset ℤ → Prop}

open Classical in
theorem ct_norm (hη : 0 < η) (hzc : η < zc) (hz : 0 ≤ z) {R : Rel2} (hR : IsSt R) (S : Finset ℤ) : ‖ct η k z q R S‖ = (if Tc R S ∧ q R S then z ^ S.card else 0) * NN η (nx R S) := by
  unfold ct
  by_cases h : Tc R S ∧ q R S
  · rw [ite_eq_left h, ite_eq_left h, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), br_norm hη hzc (st_nx hR.sy (h.1.ne hR))]
  · rw [ite_eq_right h, ite_eq_right h]; simp

theorem ct_sum (hη : 0 < η) (hzc : η < zc) (hz : 0 ≤ z) (hzη : 2 * z ≤ η) {R : Rel2} (hR : IsSt R) {m : ℕ} (hq : ∀ S, q R S → m ≤ S.card) :
    Summable (ct η k z q R) ∧ ‖∑' S, ct η k z q R S‖ ≤ (2 * z / η) ^ m * NN η R := by
  classical
  obtain ⟨s1, e1⟩ := NN_tail hη hzc hz hzη hR m
  have hb : ∀ S, ‖ct η k z q R S‖ ≤ (if Tc R S ∧ m ≤ S.card then z ^ S.card else 0) * NN η (nx R S) := fun S => by
    rw [ct_norm hη hzc hz hR]
    have hN : 0 ≤ NN η (nx R S) := mul_nonneg (by positivity) (Fz_nn hη.le _)
    refine mul_le_mul_of_nonneg_right ?_ hN
    by_cases h : Tc R S ∧ q R S
    · rw [ite_eq_left h, ite_eq_left ⟨h.1, hq S h.2⟩]
    · rw [ite_eq_right h]; split_ifs <;> positivity
  exact ⟨Summable.of_norm_bounded s1 hb, (tsum_of_norm_bounded s1.hasSum hb).trans e1⟩

theorem op_ex (hη : 0 < η) (hzc : η < zc) (hz : 0 ≤ z) (hzη : 2 * z ≤ η) (hi : Inv2 q) {m : ℕ} (hq : ∀ R S, q R S → m ≤ S.card) :
    ∃ Φ : ES →L[ℂ] ES, ‖Φ‖ ≤ (2 * z / η) ^ m ∧ ∀ R, IsSt R → Φ (br η k R) = ∑' S, ct η k z q R S := by
  refine ES_lift hη hzc (by positivity) (fun R => ∑' S, ct η k z q R S) (fun R hR => (ct_sum hη hzc hz hzη hR (hq R)).2) fun R a hR => ?_
  rw [← (shE a).tsum_eq, ← tsum_const_smul'']
  refine tsum_congr fun S => ?_
  change ct η k z q (sh a R) (shS a S) = _
  unfold ct
  by_cases h : Tc R S ∧ q R S
  · rw [ite_eq_left h, ite_eq_left ⟨(tc_sh a R S).2 h.1, (hi a R S).2 h.2⟩, shS_card, nx_sh, br_sh (st_nx hR.sy (h.1.ne hR)), smul_comm]
  · rw [ite_eq_right h, ite_eq_right fun h' => h ⟨(tc_sh a R S).1 h'.1, (hi a R S).1 h'.2⟩]; simp

/-! ### projections -/

open Classical in
theorem pr_ex (hη : 0 < η) (hzc : η < zc) {t : Rel2 → Prop} (hi : ∀ a R, t (sh a R) ↔ t R) : ∃ Φ : ES →L[ℂ] ES, ‖Φ‖ ≤ 1 ∧ ∀ R, IsSt R → Φ (br η k R) = if t R then br η k R else 0 := by
  refine ES_lift hη hzc zero_le_one (fun R => if t R then br η k R else 0) (fun R hR => ?_) fun R a hR => ?_
  · rw [one_mul]; split_ifs
    · exact (br_norm hη hzc hR).le
    · rw [norm_zero]; exact (NN_pos hη hzc hR).le
  · by_cases h : t R
    · simp only [ite_eq_left h, ite_eq_left ((hi a R).2 h)]; exact br_sh hR a
    · simp only [ite_eq_right h, ite_eq_right fun h' => h ((hi a R).1 h')]; rw [smul_zero]

open Classical in
/-- the coordinate of a state -/
theorem co_ex (hη : 0 < η) (hzc : η < zc) {R₀ : Rel2} (h0 : IsSt R₀) : ∃ Φ : ES →L[ℂ] ℂ, ‖Φ‖ ≤ (NN η R₀)⁻¹ ∧ ∀ R, IsSt R → Φ (br η k R) = if R = sh (mn R - mn R₀) R₀ then fph k (mn R - mn R₀) else 0 := by
  have hp := NN_pos hη hzc h0
  refine ES_lift hη hzc (by positivity) (fun R => if R = sh (mn R - mn R₀) R₀ then fph k (mn R - mn R₀) else 0) (fun R hR => ?_) fun R a hR => ?_
  · split_ifs with h
    · rw [fph_norm]; conv_rhs => rw [h, NN_sh]
      rw [inv_mul_cancel₀ hp.ne']
    · rw [norm_zero]; have := NN_pos hη hzc hR; positivity
  · have e : sh a R = sh (mn (sh a R) - mn R₀) R₀ ↔ R = sh (mn R - mn R₀) R₀ := by
      rw [mn_sh hR]
      constructor
      · intro h; have := congrArg (sh (-a)) h
        rw [sh_sh, sh_sh, add_neg_cancel, sh_zero] at this
        rwa [show mn R + a - mn R₀ + -a = mn R - mn R₀ by ring] at this
      · intro h; have := congrArg (sh a) h
        rw [sh_sh] at this; rwa [show mn R - mn R₀ + a = mn R + a - mn R₀ by ring] at this
    by_cases h : R = sh (mn R - mn R₀) R₀
    · simp only [ite_eq_left h, ite_eq_left (e.2 h)]; rw [mn_sh hR, smul_eq_mul, ← fph_add]; congr 1; ring
    · simp only [ite_eq_right h, ite_eq_right fun h' => h (e.1 h')]; rw [smul_zero]

end Fences.LS

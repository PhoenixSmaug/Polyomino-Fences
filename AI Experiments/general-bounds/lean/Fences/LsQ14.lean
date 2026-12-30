import Fences.LsQ13

/-! The two-point function as `W T^t U`, and the duality for the state `d`. (For [Theorem 27.1].) -/

namespace Fences.LS
open Finset
open Complex (I)

variable {η z k : ℝ}

open Classical in
/-- one more transition in front of a function of the future -/
noncomputable def sgm (z : ℝ) (φ : Rel2 → List (Finset ℤ) → ℂ) : Rel2 → List (Finset ℤ) → ℂ
  | _, [] => 0
  | R, S :: L => (if Tc R S then ((z ^ S.card : ℝ) : ℂ) else 0) * φ (nx R S) L

/-- a functional is given by a function of the state and its future -/
def Rep (η k C : ℝ) (Φ : ES →L[ℂ] ℂ) (φ : Rel2 → List (Finset ℤ) → ℂ) : Prop :=
  (∀ R, IsSt R → Φ (br η k R) = ∑' L, φ R L) ∧ ∀ R L, IsSt R → ‖φ R L‖ ≤ C * (2 ^ (spp R).card * fw η R L)

theorem Rep.sum (hη : 0 < η) (hzc : η < zc) {C : ℝ} {Φ : ES →L[ℂ] ℂ} {φ : Rel2 → List (Finset ℤ) → ℂ} (h : Rep η k C Φ φ) {R : Rel2} (hR : IsSt R) : Summable (φ R) :=
  Summable.of_norm_bounded (((fw_sum hη hzc hR).mul_left _).mul_left C) fun L => h.2 R L hR

theorem Rep.adv (hη : 0 < η) (hzc : η < zc) (hz : 0 ≤ z) (hzη : 2 * z ≤ η) {T : ES →L[ℂ] ES} (hT : ∀ R, IsSt R → T (br η k R) = ∑' S, ct η k z (fun _ _ => True) R S)
    {C : ℝ} (hC : 0 ≤ C) {Φ : ES →L[ℂ] ℂ} {φ : Rel2 → List (Finset ℤ) → ℂ} (h : Rep η k C Φ φ) : Rep η k C (Φ.comp T) (sgm z φ) := by
  classical
  have hb : ∀ R L, IsSt R → ‖sgm z φ R L‖ ≤ C * (2 ^ (spp R).card * fw η R L) := fun R L hR => by
    have h0 : 0 ≤ C * (2 ^ (spp R).card * fw η R L) := by have := fw_nn hη.le R L; positivity
    cases L with
    | nil => simp only [sgm, norm_zero]; exact h0
    | cons S L =>
      simp only [sgm]
      by_cases hc : Tc R S
      · have hS := st_nx hR.sy (hc.ne hR)
        have h1 := h.2 _ L hS
        rw [spp_nx] at h1
        have hF := fw_nn hη.le (nx R S) L
        rw [ite_eq_left hc, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), fw_cons, ite_eq_left hc]
        have h2 : z ^ S.card * 2 ^ S.card ≤ η ^ S.card := by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) _
        have h3 : (1 : ℝ) ≤ 2 ^ (spp R).card := one_le_pow₀ one_le_two
        calc _ ≤ z ^ S.card * (C * (2 ^ S.card * fw η (nx R S) L)) := by gcongr
          _ = C * (1 * ((z ^ S.card * 2 ^ S.card) * fw η (nx R S) L)) := by ring
          _ ≤ _ := by gcongr
      · rw [ite_eq_right hc, zero_mul, norm_zero]; exact h0
  refine ⟨fun R hR => ?_, hb⟩
  have hs : Summable (sgm z φ R) := Summable.of_norm_bounded (((fw_sum hη hzc hR).mul_left _).mul_left C) fun L => hb R L hR
  rw [ContinuousLinearMap.comp_apply, opT hη hzc hz hzη hT Φ hR, tsum_list hs]
  simp only [sgm, zero_add]
  have hi : Function.Injective fun p : Finset ℤ × List (Finset ℤ) => p.1 :: p.2 := fun p q h => by
    obtain ⟨h1, h2⟩ := List.cons.inj h; exact Prod.ext h1 h2
  have h2 : Summable fun p : Finset ℤ × List (Finset ℤ) => (if Tc R p.1 then ((z ^ p.1.card : ℝ) : ℂ) else 0) * φ (nx R p.1) p.2 := hs.comp_injective hi
  rw [h2.tsum_prod]
  refine tsum_congr fun S => ?_
  dsimp only
  by_cases hc : Tc R S
  · simp_rw [ite_eq_left hc]; rw [ite_eq_left ⟨hc, trivial⟩, tsum_mul_left, h.1 _ (st_nx hR.sy (hc.ne hR)), smul_eq_mul]
  · simp_rw [ite_eq_right hc]; rw [ite_eq_right fun h => hc h.1]; simp

theorem Rep.iter (hη : 0 < η) (hzc : η < zc) (hz : 0 ≤ z) (hzη : 2 * z ≤ η) {T : ES →L[ℂ] ES} (hT : ∀ R, IsSt R → T (br η k R) = ∑' S, ct η k z (fun _ _ => True) R S)
    {C : ℝ} (hC : 0 ≤ C) {Φ : ES →L[ℂ] ℂ} {φ : Rel2 → List (Finset ℤ) → ℂ} (h : Rep η k C Φ φ) (t : ℕ) : Rep η k C (Φ.comp (T ^ t)) ((sgm z)^[t] φ) := by
  induction t with
  | zero =>
    have e : Φ.comp (T ^ 0) = Φ := by ext v; simp
    rw [e]; exact h
  | succ t ih =>
    have := ih.adv hη hzc hz hzη hT hC
    rw [Function.iterate_succ_apply', pow_succ]; exact this

/-! ### the vector of the pasts -/

/-- the pasts whose top row contains 0 -/
abbrev PX := {x : Finset ℤ × List (Finset ℤ) // x.1.Nonempty ∧ Ok (ini x.1) x.2 ∧ (0 : ℤ) ∈ spp (rn (ini x.1) x.2)}
def pn (x : PX) : ℕ := x.1.1.card + wt x.1.2
noncomputable def pr' (x : PX) : Rel2 := rn (ini x.1.1) x.1.2
theorem pr_st (x : PX) : IsSt (pr' x) := st_rn (st_ini x.2.1) x.2.2.1
theorem pr_card (x : PX) : (spp (pr' x)).card ≤ pn x := by
  obtain ⟨⟨S₀, L⟩, h1, h2, h3⟩ := x
  unfold pr' pn; simp only
  clear h1 h2 h3
  induction L using List.reverseRecOn with
  | nil => simp [rn, ini, spp_nx]
  | append_singleton L S _ => rw [rn_append]; change (spp (nx _ S)).card ≤ _; rw [spp_nx, wt_append, wt_cons]; omega

/-- the splitting of the positioned animals -/
def spl (x : TX) : PX × List (Finset ℤ) := (⟨(x.1.1, x.1.2.1), x.2.1.1, ((ok_append _ _ _).1 x.2.1.2.1).1, x.2.2⟩, x.1.2.2)
theorem spl_inj : Function.Injective spl := fun x y h => by
  have h1 := congrArg (fun t : PX × List (Finset ℤ) => (t.1.1.1, t.1.1.2, t.2)) h
  exact Subtype.ext h1
theorem spl_range (p : PX × List (Finset ℤ)) (h : fw η (pr' p.1) p.2 ≠ 0) : p ∈ Set.range spl := by
  have h1 : Ok (pr' p.1) p.2 ∧ One (rn (pr' p.1) p.2) := by by_contra hc; exact h (by unfold fw; exact ite_eq_right hc)
  exact ⟨⟨(p.1.1.1, p.1.1.2, p.2), ⟨p.1.2.1, (ok_append _ _ _).2 ⟨p.1.2.2.1, h1.1⟩, by rw [rn_append]; exact h1.2⟩, p.1.2.2.2⟩, rfl⟩

noncomputable def txE : TX ≃ P0 := Equiv.ofBijective _ txP_bij

theorem dom_sum (hη : 0 < η) (hzc : η < zc) : Summable fun p : PX × List (Finset ℤ) => η ^ pn p.1 * fw η (pr' p.1) p.2 := by
  rw [← spl_inj.summable_iff fun p hp => ?_]
  · refine ((txE.summable_iff (f := fun P : P0 => η ^ P.1.card)).2 (P0_summable hη hzc)).congr fun x => ?_
    have h1 : Ok (rn (ini x.1.1) x.1.2.1) x.1.2.2 ∧ One (rn (rn (ini x.1.1) x.1.2.1) x.1.2.2) := by
      have := x.2.1; rw [← rn_append]; exact ⟨((ok_append _ _ _).1 this.2.1).2, this.2.2⟩
    change η ^ (txP x).card = η ^ (x.1.1.card + wt x.1.2.1) * fw η (rn (ini x.1.1) x.1.2.1) x.1.2.2
    unfold fw; rw [ite_eq_left h1, txP_card, pow_add _ (x.1.1.card + wt x.1.2.1)]
  · by_contra h; exact hp (spl_range p fun h' => h (by rw [h', mul_zero]))

theorem two_pn (hz : 0 ≤ z) (hzη : 2 * z ≤ η) (x : PX) : z ^ pn x * 2 ^ (spp (pr' x)).card ≤ η ^ pn x := by
  have h1 : (2 : ℝ) ^ (spp (pr' x)).card ≤ 2 ^ pn x := pow_le_pow_right₀ one_le_two (pr_card x)
  calc _ ≤ z ^ pn x * 2 ^ pn x := by gcongr
    _ = (2 * z) ^ pn x := by rw [← mul_pow, mul_comm z]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hzη _

theorem U_sum (hη : 0 < η) (hzc : η < zc) (hz : 0 ≤ z) (hzη : 2 * z ≤ η) : Summable fun x : PX => ((z ^ pn x : ℝ) : ℂ) • br η k (pr' x) := by
  refine Summable.of_norm_bounded (dom_sum hη hzc).prod fun x => ?_
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), br_norm hη hzc (pr_st x)]
  dsimp only
  rw [tsum_mul_left]
  change _ ≤ η ^ pn x * Fz η (pr' x)
  have := Fz_nn hη.le (pr' x)
  calc _ = z ^ pn x * 2 ^ (spp (pr' x)).card * Fz η (pr' x) := by unfold NN; ring
    _ ≤ _ := by gcongr; exact two_pn hz hzη x

/-- the vector `U` -/
noncomputable def Uv (η z k : ℝ) : ES := ∑' x : PX, ((z ^ pn x : ℝ) : ℂ) • br η k (pr' x)

/-- a functional of `U` as a sum over the positioned animals -/
theorem Rep.U (hη : 0 < η) (hzc : η < zc) (hz : 0 ≤ z) (hzη : 2 * z ≤ η) {C : ℝ} (hC : 0 ≤ C) {Φ : ES →L[ℂ] ℂ} {φ : Rel2 → List (Finset ℤ) → ℂ} (h : Rep η k C Φ φ) :
    Φ (Uv η z k) = ∑' x : TX, ((z ^ (x.1.1.card + wt x.1.2.1) : ℝ) : ℂ) * φ (rn (ini x.1.1) x.1.2.1) x.1.2.2 := by
  let g : PX × List (Finset ℤ) → ℂ := fun p => ((z ^ pn p.1 : ℝ) : ℂ) * φ (pr' p.1) p.2
  have hb : ∀ p, ‖g p‖ ≤ C * (η ^ pn p.1 * fw η (pr' p.1) p.2) := fun p => by
    simp only [g]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h1 := h.2 _ p.2 (pr_st p.1)
    have hF := fw_nn hη.le (pr' p.1) p.2
    calc _ ≤ z ^ pn p.1 * (C * (2 ^ (spp (pr' p.1)).card * fw η (pr' p.1) p.2)) := by gcongr
      _ = C * ((z ^ pn p.1 * 2 ^ (spp (pr' p.1)).card) * fw η (pr' p.1) p.2) := by ring
      _ ≤ _ := by gcongr; exact two_pn hz hzη p.1
  have hg : Summable g := Summable.of_norm_bounded ((dom_sum hη hzc).mul_left C) hb
  have e1 : Φ (Uv η z k) = ∑' p, g p := by
    unfold Uv; rw [Φ.map_tsum (U_sum hη hzc hz hzη), hg.tsum_prod]
    refine tsum_congr fun x => ?_
    rw [map_smul, h.1 _ (pr_st x), smul_eq_mul, ← tsum_mul_left]
  rw [e1, ← spl_inj.tsum_eq fun p hp => ?_]
  · rfl
  · refine spl_range (η := η) p fun h' => hp ?_
    have := hb p; rw [h', mul_zero, mul_zero] at this; exact norm_le_zero_iff.1 this

/-! ### the closed forms -/

theorem sgm_W (t : ℕ) (R : Rel2) (L : List (Finset ℤ)) : (sgm z)^[t] (fun R L => wk k (spp R) * (fw z R L : ℂ)) R L = wk k (((spp R :: L)[t]?).getD ∅) * (fw z R L : ℂ) := by
  classical
  induction t generalizing R L with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    cases L with
    | nil => simp [sgm, wk]
    | cons S L =>
      simp only [sgm]; rw [ih, spp_nx, List.getElem?_cons_succ, fw_cons]
      split_ifs <;> push_cast <;> ring

open Classical in
theorem sgm_e (e' : ES →L[ℂ] ℂ) (t : ℕ) (R : Rel2) (L : List (Finset ℤ)) : (sgm z)^[t] (fun R L => if L = [] then e' (br η k R) else 0) R L = if L.length = t ∧ Ok R L then ((z ^ wt L : ℝ) : ℂ) * e' (br η k (rn R L)) else 0 := by
  induction t generalizing R L with
  | zero =>
    cases L with
    | nil => simp [Ok, wt, rn]
    | cons S L => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    cases L with
    | nil => simp [sgm]
    | cons S L =>
      simp only [sgm]; rw [ih, rn_cons]
      by_cases h1 : Tc R S <;> by_cases h2 : L.length = t ∧ Ok (nx R S) L
      · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left ⟨by simp [h2.1], h1, h2.2⟩, wt_cons, pow_add]; push_cast; ring
      · rw [ite_eq_right h2, mul_zero, ite_eq_right fun h => h2 ⟨by simpa using h.1, h.2.2⟩]
      · rw [ite_eq_right h1, zero_mul, ite_eq_right fun h => h1 h.2.1]
      · rw [ite_eq_right h1, zero_mul, ite_eq_right fun h => h1 h.2.1]

/-! ### the two-point function -/

theorem fw_val (x : TX) : (fw z (rn (ini x.1.1) x.1.2.1) x.1.2.2 : ℝ) = z ^ wt x.1.2.2 := by
  have h1 : Ok (rn (ini x.1.1) x.1.2.1) x.1.2.2 ∧ One (rn (rn (ini x.1.1) x.1.2.1) x.1.2.2) := by
    have := x.2.1; rw [← rn_append]; exact ⟨((ok_append _ _ _).1 this.2.1).2, this.2.2⟩
  unfold fw; exact ite_eq_left h1

theorem top_row (x : TX) (t : ℕ) : ((spp (rn (ini x.1.1) x.1.2.1) :: x.1.2.2)[t]?).getD ∅ = row (txP x) t := by
  rw [txP_row, spp_rn]
  cases t with
  | zero => rw [List.getElem?_cons_zero, add_zero, Option.getD_some, ← List.cons_append, List.getElem?_append_left (by simp)]
  | succ t => rw [List.getElem?_cons_succ, ← add_assoc, List.getElem?_cons_succ, List.getElem?_append_right (by omega)]; congr 2; omega

/-- `W T^t U` as a sum over the positioned animals -/
theorem WTU (O : Ops η z k) (t : ℕ) : O.dat.W ((O.dat.T ^ t) (Uv η z k)) = ∑' P : P0, ((z ^ P.1.card : ℝ) : ℂ) * wk k (row P.1 t) := by
  have h0 : Rep η k 1 O.W (fun R L => wk k (spp R) * (fw z R L : ℂ)) := by
    refine ⟨fun R hR => ?_, fun R L hR => ?_⟩
    · rw [O.hW R hR, tsum_mul_left, ← Complex.ofReal_tsum]; rfl
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (fw_nn O.hz R L), one_mul]
      exact mul_le_mul ((wk_norm k _).trans (card_two _)) (fw_mono O.hz O.hz1 R L) (fw_nn O.hz R L) (by positivity)
  have h1 := (h0.iter O.hη O.hzc O.hz O.hzη O.dat_T zero_le_one t).U O.hη O.hzc O.hz O.hzη zero_le_one
  change (O.W.comp (O.dat.T ^ t)) (Uv η z k) = _
  rw [h1, ← txE.tsum_eq]
  refine tsum_congr fun x => ?_
  rw [sgm_W, top_row, fw_val]
  change _ = ((z ^ (txP x).card : ℝ) : ℂ) * wk k (row (txP x) t)
  rw [txP_card, pow_add _ (x.1.1.card + wt x.1.2.1)]; push_cast; ring

theorem row_card (P : Finset Cell) (t : ℤ) : (row P t).card ≤ P.card := card_image_le.trans (card_filter_le _ _)

/-- the momentum representation of the statement -/
theorem Gk_eq (hη : 0 < η) (hzc : η < zc) (hz : 0 < z) (hzη : 2 * z ≤ η) (t : ℤ) : (Summable fun P : P0 => ((z ^ P.1.card : ℝ) : ℂ) * wk k (row P.1 t)) ∧ Gk z k t = ∑' P : P0, ((z ^ P.1.card : ℝ) : ℂ) * wk k (row P.1 t) := by
  classical
  let f : P0 × ℤ → ℂ := fun p => if p.2 ∈ row p.1.1 t then ((z ^ p.1.1.card : ℝ) : ℂ) * fph k p.2 else 0
  have hf1 : ∀ P : P0, HasSum (fun x => f (P, x)) (((z ^ P.1.card : ℝ) : ℂ) * wk k (row P.1 t)) := fun P => by
    unfold wk; rw [mul_sum]
    have : HasSum (fun x => f (P, x)) (∑ x ∈ row P.1 t, f (P, x)) := hasSum_sum_of_ne_finset_zero fun x hx => ite_eq_right hx
    rwa [sum_congr rfl fun x hx => ite_eq_left hx] at this
  have hf1n : ∀ P : P0, HasSum (fun x => ‖f (P, x)‖) (z ^ P.1.card * (row P.1 t).card) := fun P => by
    have : HasSum (fun x => ‖f (P, x)‖) (∑ x ∈ row P.1 t, ‖f (P, x)‖) := hasSum_sum_of_ne_finset_zero fun x hx => by simp only [f]; rw [ite_eq_right hx, norm_zero]
    have h2 : ∀ x ∈ row P.1 t, ‖f (P, x)‖ = z ^ P.1.card := fun x hx => by simp only [f]; rw [ite_eq_left hx, norm_mul, fph_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rwa [sum_congr rfl h2, sum_const, nsmul_eq_mul, mul_comm] at this
  have hb : ∀ P : P0, z ^ P.1.card * (row P.1 t).card ≤ η ^ P.1.card := fun P => by
    have h1 : ((row P.1 t).card : ℝ) ≤ 2 ^ P.1.card := (by exact_mod_cast row_card P.1 t : ((row P.1 t).card : ℝ) ≤ P.1.card).trans (card_two _)
    calc _ ≤ z ^ P.1.card * 2 ^ P.1.card := by gcongr
      _ = (2 * z) ^ P.1.card := by rw [← mul_pow, mul_comm z]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hzη _
  have hs0 : Summable fun P : P0 => z ^ P.1.card * ((row P.1 t).card : ℝ) := Summable.of_nonneg_of_le (fun P => by positivity) hb (P0_summable hη hzc)
  have hfs : Summable f := by
    refine Summable.of_norm ((summable_prod_of_nonneg fun p => norm_nonneg _).2 ⟨fun P => (hf1n P).summable, ?_⟩)
    exact hs0.congr fun P => (hf1n P).tsum_eq.symm
  have hzz : z < zc := by linarith
  have hG : ∀ x : ℤ, Complex.exp (-(I * k * x)) * Gz z (x, t) = ∑' P : P0, f (P, x) := fun x => by
    have e0 : Complex.exp (-(I * k * x)) = fph k x := by unfold fph; congr 1; push_cast; ring
    let ι : Px (x, t) → P0 := fun P => ⟨P.1, P.2.1, P.2.2.1⟩
    have hι : Function.Injective ι := fun P Q h => Subtype.ext (congrArg (fun t : P0 => t.1) h)
    rw [e0]; unfold Gz; rw [Complex.ofReal_tsum, ← tsum_mul_left, ← hι.tsum_eq (f := fun P : P0 => f (P, x)) fun P hP => ?_]
    · refine tsum_congr fun P => ?_
      change _ = if x ∈ row P.1 t then ((z ^ P.1.card : ℝ) : ℂ) * fph k x else 0
      rw [ite_eq_left (mem_row.2 P.2.2.2), mul_comm]
    · by_contra hc
      exact hP (ite_eq_right fun h => hc ⟨⟨P.1, P.2.1, P.2.2, mem_row.1 h⟩, rfl⟩)
  have h3 : Summable fun P : P0 => ((z ^ P.1.card : ℝ) : ℂ) * wk k (row P.1 t) := hfs.prod.congr fun P => (hf1 P).tsum_eq
  refine ⟨h3, ?_⟩
  unfold Gk; simp_rw [hG]
  have h4 : Summable (Function.uncurry fun (P : P0) (x : ℤ) => f (P, x)) := hfs
  rw [h4.tsum_comm]
  exact tsum_congr fun P => (hf1 P).tsum_eq

end Fences.LS

import Fences.LsQ14

/-! The duality for the state `d`: rotation of the animals by 180 degrees. (For [Theorem 27.1].) -/

namespace Fences.LS
open Finset
open Complex (I)

variable {η z k : ℝ}

theorem ini_d2 : ini {0, 2} = d2 := by classical rw [ini_pair rfl, ite_eq_right not_adj]; rfl
theorem br_empty : br η k (fl ∅) = 0 := by
  unfold br; rw [dif_neg]; intro h; obtain ⟨p, hp⟩ := h.ne; simp [fl] at hp

/-- the coordinate of the state `a` -/
theorem e2_ex (hη : 0 < η) (hzc : η < zc) : ∃ e2 : ES →L[ℂ] ℂ, (∀ a : ℤ, e2 (br η k (sh a a2)) = fph k a) ∧ ∀ R, IsSt R → e2 (br η k R) ≠ 0 → ∃ a, R = sh a a2 := by
  classical
  obtain ⟨e2, -, he⟩ := co_ex (k := k) hη hzc st_a2
  refine ⟨e2, fun a => ?_, fun R hR h => ?_⟩
  · rw [he _ (st_sh st_a2 a), mn_sh st_a2, mn_a2, zero_add, sub_zero, ite_eq_left rfl]
  · rw [he R hR] at h; by_contra hc; push Not at hc; exact h (ite_eq_right (hc _))

theorem fl_inj {S S' : Finset ℤ} (h : fl S = fl S') : S = S' := by have := congrArg spp h; rwa [spp_fl, spp_fl] at this
theorem sh_a2 (a : ℤ) : sh a a2 = fl {a, a + 2} := by
  unfold a2; rw [sh_fl]; congr 1; ext x; rw [mem_shS]; simp only [mem_insert, mem_singleton]; omega

/-- the rotated and shifted set -/
def rfl' (x t : ℤ) (P : Finset Cell) : Finset Cell := P.image fun c => (x - c.1, t - c.2)
theorem mem_rfl' {x t : ℤ} {P : Finset Cell} {u v : ℤ} : (u, v) ∈ rfl' x t P ↔ (x - u, t - v) ∈ P := by
  unfold rfl'; rw [mem_image]; constructor
  · rintro ⟨c, hc, h⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; simpa using hc
  · exact fun h => ⟨_, h, by simp⟩
theorem rfl'_inj (x t : ℤ) : Function.Injective fun c : Cell => ((x - c.1, t - c.2) : Cell) := fun c d h => by
  obtain ⟨h1, h2⟩ := Prod.mk.inj h; exact Prod.ext (by linarith) (by linarith)
theorem rfl'_con {P : Finset Cell} (h : Connected Adj4 P) (x t : ℤ) : Connected Adj4 (rfl' x t P) :=
  GS.con_image h _ fun p _ q _ hpq => Or.inr (by rw [GS.adj_iff] at *; simp only; omega)
theorem rfl'_rfl' (x t : ℤ) (P : Finset Cell) : rfl' x t (rfl' x t P) = P := by ext ⟨u, v⟩; rw [mem_rfl', mem_rfl', sub_sub_cancel, sub_sub_cancel]
theorem rfl'_card (x t : ℤ) (P : Finset Cell) : (rfl' x t P).card = P.card := card_image_of_injective _ (rfl'_inj x t)

open Classical in
/-- the value of a positioned animal whose top row has the height `t` -/
noncomputable def topv (e2 : ES →L[ℂ] ℂ) (η k : ℝ) (t : ℕ) (P : Finset Cell) : ℂ := if ∀ c ∈ P, c.2 ≤ t then e2 (br η k (fl (row P t))) else 0

theorem dual_right (O : Ops η z k) {e2 : ES →L[ℂ] ℂ} (h1 : ∀ a : ℤ, e2 (br η k (sh a a2)) = fph k a) (h2 : ∀ R, IsSt R → e2 (br η k R) ≠ 0 → ∃ a, R = sh a a2) (t : ℕ) :
    e2 ((O.dat.T ^ t) (Uv η z k)) = ∑' P : P0, ((z ^ P.1.card : ℝ) : ℂ) * topv e2 η k t P.1 := by
  classical
  have h0 : Rep η k 1 e2 (fun R L => if L = [] then e2 (br η k R) else 0) := by
    refine ⟨fun R hR => (tsum_ite_eq [] fun _ => e2 (br η k R)).symm, fun R L hR => ?_⟩
    have hF := fw_nn O.hη.le R L
    have hpos : 0 ≤ 1 * (2 ^ (spp R).card * fw η R L) := by positivity
    by_cases hL : L = []
    · subst hL
      simp only [if_true]
      by_cases h : e2 (br η k R) = 0
      · rw [h, norm_zero]; exact hpos
      · obtain ⟨a, rfl⟩ := h2 R hR h
        have ho : One (sh a a2) := (one_sh a a2).2 (one_fl _)
        have : fw η (sh a a2) [] = 1 := by unfold fw; rw [ite_eq_left ⟨trivial, ho⟩]; simp [wt]
        rw [h1, fph_norm, this, one_mul, mul_one]; exact one_le_pow₀ one_le_two
    · beta_reduce; rw [ite_eq_right hL, norm_zero]; exact hpos
  have h3 := (h0.iter O.hη O.hzc O.hz O.hzη O.dat_T zero_le_one t).U O.hη O.hzc O.hz O.hzη zero_le_one
  change (e2.comp (O.dat.T ^ t)) (Uv η z k) = _
  rw [h3, ← txE.tsum_eq]
  refine tsum_congr fun x => ?_
  rw [sgm_e]
  change _ = ((z ^ (txP x).card : ℝ) : ℂ) * topv e2 η k t (txP x)
  have hv := x.2.1
  have ho : Ok (rn (ini x.1.1) x.1.2.1) x.1.2.2 := ((ok_append _ _ _).1 hv.2.1).2
  have hst : IsSt (rn (ini x.1.1) (x.1.2.1 ++ x.1.2.2)) := st_rn (st_ini hv.1) hv.2.1
  -- the top row
  have hrow : row (txP x) (x.1.2.2.length : ℕ) = spp (rn (ini x.1.1) (x.1.2.1 ++ x.1.2.2)) := by rw [txP_row, spp_rn, List.length_append]
  have hup : ∀ c ∈ txP x, c.2 ≤ (x.1.2.2.length : ℕ) := fun c hc => by
    obtain ⟨i, hi, e, -⟩ := mem_cel.1 hc; simp at hi; omega
  obtain ⟨u, hu⟩ := hst.spp_ne
  rw [← hrow, mem_row] at hu
  rcases lt_trichotomy x.1.2.2.length t with hl | hl | hl
  · rw [ite_eq_right fun h => hl.ne h.1, mul_zero]
    have : row (txP x) t = ∅ := by
      ext w; rw [mem_row]; simp only [notMem_empty, iff_false]; intro h; have := hup _ h; simp only at this; omega
    unfold topv; rw [this, br_empty, map_zero, ite_self, mul_zero]
  · rw [ite_eq_left ⟨hl, ho⟩, ← rn_append, one_eq hst hv.2.2, ← hrow, hl]
    unfold topv; rw [ite_eq_left (by rw [← hl]; exact hup), txP_card, pow_add _ (x.1.1.card + wt x.1.2.1)]; push_cast; ring
  · rw [ite_eq_right fun h => hl.ne' h.1, mul_zero]
    unfold topv; rw [ite_eq_right fun h => ?_, mul_zero]
    have := h _ hu; simp only at this; omega

/-! ### the animals over the state `d` -/

abbrev AX (t : ℕ) := Σ L : {L : List (Finset ℤ) // Val {0, 2} L}, {x : ℤ // x ∈ row (cel 0 ({0, 2} :: L.1)) t}

def axP {t : ℕ} (y : AX t) : P0 := ⟨rfl' y.2.1 t (cel 0 ({0, 2} :: y.1.1)), rfl'_con (y.1.2.con 0) _ _, by rw [mem_rfl', sub_zero, sub_zero]; exact mem_row.1 y.2.2⟩

theorem row0 (L : List (Finset ℤ)) (S : Finset ℤ) : row (cel 0 (S :: L)) 0 = S := by have := row_cel (S :: L) 0 0; simpa using this

theorem axP_row {t : ℕ} (y : AX t) : row (axP y).1 t = {y.2.1 - 2, y.2.1 - 2 + 2} := by
  ext u; rw [mem_row]; change (u, (t : ℤ)) ∈ rfl' _ _ _ ↔ _
  rw [mem_rfl', sub_self, ← mem_row, row0]; simp only [mem_insert, mem_singleton]; omega

theorem axP_inj (t : ℕ) : Function.Injective (axP (t := t)) := fun y y' h => by
  have h1 := axP_row y; have h2 := axP_row y'
  rw [h] at h1; rw [h1] at h2
  have e1 : y.2.1 - 2 ∈ ({y'.2.1 - 2, y'.2.1 - 2 + 2} : Finset ℤ) := by rw [← h2]; simp
  have e2 : y'.2.1 - 2 ∈ ({y.2.1 - 2, y.2.1 - 2 + 2} : Finset ℤ) := by rw [h2]; simp
  simp only [mem_insert, mem_singleton] at e1 e2
  have hx : y.2.1 = y'.2.1 := by omega
  have h3 : rfl' y.2.1 t (cel 0 ({0, 2} :: y.1.1)) = rfl' y'.2.1 t (cel 0 ({0, 2} :: y'.1.1)) := congrArg Subtype.val h
  rw [← hx] at h3
  have h4 := congrArg (rfl' y.2.1 t) h3
  rw [rfl'_rfl', rfl'_rfl'] at h4
  have h5 := (List.cons.inj (cel_inj y.1.2.ne y'.1.2.ne h4)).2
  obtain ⟨⟨L, hL⟩, x, hxL⟩ := y; obtain ⟨⟨L', hL'⟩, x', hxL'⟩ := y'
  simp only at h5 hx; subst h5; subst hx; rfl

theorem axP_top {e2 : ES →L[ℂ] ℂ} (h1 : ∀ a : ℤ, e2 (br η k (sh a a2)) = fph k a) {t : ℕ} (y : AX t) : topv e2 η k t (axP y).1 = fph k (y.2.1 - 2) := by
  unfold topv; rw [ite_eq_left, axP_row, ← sh_a2, h1]
  rintro ⟨u, v⟩ hc
  have := mem_rfl'.1 hc
  obtain ⟨i, -, e, -⟩ := mem_cel.1 this; simp only at e ⊢; omega

theorem axP_range {e2 : ES →L[ℂ] ℂ} (h2 : ∀ R, IsSt R → e2 (br η k R) ≠ 0 → ∃ a, R = sh a a2) {t : ℕ} (P : P0) (h : topv e2 η k t P.1 ≠ 0) : P ∈ Set.range (axP (t := t)) := by
  unfold topv at h
  have hle : ∀ c ∈ P.1, c.2 ≤ t := by by_contra hc; exact h (ite_eq_right hc)
  rw [ite_eq_left hle] at h
  have hne : (row P.1 t).Nonempty := by
    by_contra hc; rw [not_nonempty_iff_eq_empty] at hc; rw [hc, br_empty, map_zero] at h; exact h rfl
  obtain ⟨a, ha⟩ := h2 _ (st_fl hne) h
  rw [sh_a2] at ha
  have hrow := fl_inj ha
  set P' := rfl' (a + 2) t P.1 with hP'
  have m0 : ∀ u : ℤ, (u, (0 : ℤ)) ∈ P' ↔ u = 0 ∨ u = 2 := fun u => by
    rw [hP', mem_rfl', sub_zero, ← mem_row, hrow]; simp only [mem_insert, mem_singleton]; omega
  obtain ⟨S₀, L, hv, e⟩ := rep (rfl'_con P.2.1 (a + 2) t) (b := 0) (fun c hc => by
    have := hle _ (mem_rfl'.1 (show (c.1, c.2) ∈ rfl' (a + 2) t P.1 from hc)); simp only at this; omega) ⟨(0, 0), (m0 0).2 (Or.inl rfl), rfl⟩
  have hS : S₀ = {0, 2} := by
    rw [← row0 L S₀, ← e]; ext u; rw [mem_row, m0]; simp
  subst hS
  have hx : a + 2 ∈ row (cel 0 ({0, 2} :: L)) t := by rw [mem_row, ← e, mem_rfl', sub_self, sub_self]; exact P.2.2
  exact ⟨⟨⟨L, hv⟩, a + 2, hx⟩, Subtype.ext (by change rfl' (a + 2) t (cel 0 ({0, 2} :: L)) = P.1; rw [← e, rfl'_rfl'])⟩

/-- **the duality** -/
theorem dual_eq (O : Ops η z k) {e2 : ES →L[ℂ] ℂ} (h1 : ∀ a : ℤ, e2 (br η k (sh a a2)) = fph k a) (h2 : ∀ R, IsSt R → e2 (br η k R) ≠ 0 → ∃ a, R = sh a a2) (t : ℕ) :
    ((z ^ 2 : ℝ) : ℂ) * fph k (-2) * O.dat.W ((O.dat.T ^ t) O.dat.d) = e2 ((O.dat.T ^ t) (Uv η z k)) := by
  classical
  -- the right side as a sum over `AX`
  have hr : e2 ((O.dat.T ^ t) (Uv η z k)) = ∑' y : AX t, ((z ^ (2 + wt y.1.1) : ℝ) : ℂ) * fph k (y.2.1 - 2) := by
    rw [dual_right O h1 h2, ← (axP_inj t).tsum_eq fun P hP => axP_range h2 P fun h => hP (by rw [h, mul_zero])]
    refine tsum_congr fun y => ?_
    rw [axP_top h1]
    have : (axP y).1.card = 2 + wt y.1.1 := by change (rfl' _ _ _).card = _; rw [rfl'_card, cel_card]; change wt _ = _; rw [wt_cons]; rfl
    rw [this]
  -- the left side
  have h0 : Rep η k 1 O.W (fun R L => wk k (spp R) * (fw z R L : ℂ)) := by
    refine ⟨fun R hR => ?_, fun R L hR => ?_⟩
    · rw [O.hW R hR, tsum_mul_left, ← Complex.ofReal_tsum]; rfl
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (fw_nn O.hz R L), one_mul]
      exact mul_le_mul ((wk_norm k _).trans (card_two _)) (fw_mono O.hz O.hz1 R L) (fw_nn O.hz R L) (by positivity)
  have hl : O.dat.W ((O.dat.T ^ t) O.dat.d) = ∑' L : {L : List (Finset ℤ) // Val {0, 2} L}, wk k (row (cel 0 ({0, 2} :: L.1)) t) * ((z ^ wt L.1 : ℝ) : ℂ) := by
    have h3 := (h0.iter O.hη O.hzc O.hz O.hzη O.dat_T zero_le_one t).1 d2 st_d2
    change (O.W.comp (O.dat.T ^ t)) (br η k d2) = _
    have hval : ∀ L, Val {0, 2} L ↔ Ok d2 L ∧ One (rn d2 L) := fun L => by unfold Val; rw [ini_d2]; exact ⟨fun h => h.2, fun h => ⟨⟨0, by simp⟩, h⟩⟩
    rw [h3, ← Subtype.val_injective.tsum_eq (g := fun L : {L : List (Finset ℤ) // Val {0, 2} L} => L.1) fun L hL => ?_]
    · refine tsum_congr fun L => ?_
      rw [sgm_W]
      have e1 : spp d2 = {0, 2} := by unfold d2; rw [spp_dg]
      have e2' := row_cel ({0, 2} :: L.1) 0 t
      rw [zero_add] at e2'
      rw [e1, ← e2']; congr 2
      unfold fw; exact ite_eq_left ((hval L.1).1 L.2)
    · by_contra hc
      refine hL ?_
      rw [sgm_W]
      have : fw z d2 L = 0 := by unfold fw; exact ite_eq_right fun h => hc ⟨⟨L, (hval L).2 h⟩, rfl⟩
      rw [this]; simp
  have hs : Summable fun y : AX t => ((z ^ (2 + wt y.1.1) : ℝ) : ℂ) * fph k (y.2.1 - 2) := by
    refine Summable.of_norm_bounded ((P0_summable O.hη O.hzc).comp_injective (axP_inj t)) fun y => ?_
    have : (axP y).1.card = 2 + wt y.1.1 := by change (rfl' _ _ _).card = _; rw [rfl'_card, cel_card]; change wt _ = _; rw [wt_cons]; rfl
    simp only [Function.comp]
    rw [this, norm_mul, fph_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg O.hz _)]
    exact pow_le_pow_left₀ O.hz O.hz1 _
  rw [hr, hl, hs.tsum_sigma, ← tsum_mul_left]
  refine tsum_congr fun L => ?_
  rw [tsum_fintype]
  have e3 : ∑ x : {x : ℤ // x ∈ row (cel 0 ({0, 2} :: L.1)) t}, ((z ^ (2 + wt L.1) : ℝ) : ℂ) * fph k (x.1 - 2) = ∑ x ∈ row (cel 0 ({0, 2} :: L.1)) t, ((z ^ (2 + wt L.1) : ℝ) : ℂ) * fph k (x - 2) :=
    sum_coe_sort (row (cel 0 ({0, 2} :: L.1)) t) fun x => ((z ^ (2 + wt L.1) : ℝ) : ℂ) * fph k (x - 2)
  rw [e3]; unfold wk; rw [sum_mul, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [sub_eq_add_neg, fph_add, pow_add]; push_cast; ring

end Fences.LS

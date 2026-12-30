import Fences.General
import Fences.FastMirror

/-!
# Holes, the outer boundary and `ell` under the grid symmetries
-/

namespace Fences
open Finset

theorem mem_holes {P : Finset Cell} {c : Cell} : c ∈ holes P ↔ Encl {P} c := Iff.rfl

theorem not_mem_of_holes {P : Finset Cell} {c : Cell} (h : c ∈ holes P) : c ∉ P := by
  obtain ⟨R, hR, hc⟩ := h; simpa [cover] using hR.free c hc

/-- holes are closed under free steps -/
theorem holes_step {P : Finset Cell} {c c' : Cell} (h : c ∈ holes P) (h8 : Adj8 c c') (h' : c' ∉ P) : c' ∈ holes P := by
  obtain ⟨R, hR, hc⟩ := h
  exact ⟨R, hR, hR.maximal c hc c' h8 (by simpa [cover] using h')⟩

theorem holes_image {e : Cell → Cell} (hi : Function.Injective e) (hs : Function.Surjective e) (h8 : ∀ a b, Adj8 (e a) (e b) ↔ Adj8 a b)
    {P : Finset Cell} {c : Cell} (h : c ∈ holes P) : e c ∈ holes (P.image e) := by
  obtain ⟨R, hR, hc⟩ := h
  have hP : ∀ x, x ∉ P → e x ∉ P.image e := fun x hx h => by
    obtain ⟨y, hy, h⟩ := mem_image.mp h; exact hx (hi h ▸ hy)
  refine encl_of_closed (R.image e) (mem_image_of_mem _ hc) ?_ ?_
  · have := hP c (by simpa [cover] using hR.free c hc); simpa [cover] using this
  · rintro a ha b hab hb
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
    obtain ⟨y, rfl⟩ := hs b
    refine mem_image_of_mem _ (hR.maximal x hx y ((h8 _ _).mp hab) fun h => hb ?_)
    have : y ∈ P := by simpa [cover] using h
    simpa [cover] using ⟨_, _, this, rfl⟩

/-! ### Translations -/

theorem adj8_tr (t a b : Cell) : Adj8 (a + t) (b + t) ↔ Adj8 a b := by
  simp [Adj8]

theorem outer_trd (t : Cell) {P : Finset Cell} {d : Dart} (h : OuterBd (tr t P) (trd t d)) : OuterBd P d := by
  obtain ⟨h1, h2⟩ := h
  constructor
  · unfold Bd rc lc trd at *; simp only [quad_add, mem_tr] at h1; exact h1
  · intro h; refine h2 ?_
    have := holes_image (e := (· + t)) (add_left_injective t) (add_right_surjective t) (adj8_tr t) h
    unfold lc trd at *; simp only [quad_add]; exact this

theorem tr_tr (t u : Cell) (P : Finset Cell) : tr u (tr t P) = tr (t + u) P := by
  unfold tr; rw [image_image]; refine image_congr fun c _ => ?_; simp [add_assoc]
theorem tr_zero (P : Finset Cell) : tr 0 P = P := by simp [tr]
theorem trd_neg (t : Cell) (d : Dart) : trd t (trd (-t) d) = d := by simp [trd]

/-! ### Rotation -/

theorem rcell_surj : Function.Surjective rcell := fun c => ⟨(c.2, -c.1 - 1), by ext <;> simp [rcell]⟩
theorem adj8_ro (a b : Cell) : Adj8 (rcell a) (rcell b) ↔ Adj8 a b := by
  obtain ⟨x, y⟩ := a; obtain ⟨z, w⟩ := b
  simp only [Adj8, rcell, ne_eq, Prod.mk.injEq, abs_le]; omega

theorem outer_rd {P : Finset Cell} {d : Dart} (h : OuterBd (ro P) (rd d)) : OuterBd P d := by
  obtain ⟨h1, h2⟩ := h
  constructor
  · unfold Bd rc lc rd at *; simp only at h1
    rw [fin_g] at h1; simp only [quad_rv, mem_ro] at h1; exact h1
  · intro h; refine h2 ?_
    have := holes_image rcell_inj rcell_surj adj8_ro h
    unfold lc rd at *; simp only [quad_rv]; exact this

/-! ### Mirror image -/

theorem adj8_sv (a b : Cell) : Adj8 (sv a) (sv b) ↔ Adj8 a b := by
  obtain ⟨x, y⟩ := a; obtain ⟨z, w⟩ := b
  simp only [Adj8, sv, ne_eq, Prod.mk.injEq]; tauto

theorem lc_md (d : Dart) : lc (md d) = sv (lc d) := by
  rw [lc_dest d]; show quad (sv (dest d)) (3 - d.2) = _
  rw [quad_sv]; congr 2; generalize d.2 = h; revert h; decide

theorem outer_md {P : Finset Cell} {d : Dart} (h : OuterBd P d) : OuterBd (sw P) (md d) := by
  refine ⟨Bd_md h.1, fun hh => h.2 ?_⟩
  have := holes_image (e := sv) (fun a b h => by have := congrArg sv h; exact this) (fun c => ⟨sv c, rfl⟩) adj8_sv hh
  have e : (sw P).image sv = P := sw_sw P
  rw [e, lc_md] at this; exact this

/-! ### `ell` -/

/-- the set in the definition of `ell` -/
def ellSet (P : Finset Cell) : Set ℝ :=
  {r | ∃ a b, OuterBd P a ∧ OuterBd P b ∧ r = Real.sqrt ((((mid a).1 - (mid b).1 : ℤ) : ℝ) ^ 2 + (((mid a).2 - (mid b).2 : ℤ) : ℝ) ^ 2) / 2}

theorem ell_eq (P : Finset Cell) : ell P = sSup (ellSet P) := rfl

theorem ellSet_tr (t : Cell) (P : Finset Cell) : ellSet (tr t P) ⊆ ellSet P := by
  rintro r ⟨a, b, ha, hb, rfl⟩
  rw [← trd_neg t a] at ha ⊢; rw [← trd_neg t b] at hb ⊢
  exact ⟨_, _, outer_trd t ha, outer_trd t hb, by simp [mid_trd]⟩

theorem ellSet_tr_eq (t : Cell) (P : Finset Cell) : ellSet (tr t P) = ellSet P := by
  refine (ellSet_tr t P).antisymm ?_
  have := ellSet_tr (-t) (tr t P)
  rwa [tr_tr, add_neg_cancel, tr_zero] at this

theorem ellSet_ro (P : Finset Cell) : ellSet (ro P) ⊆ ellSet P := by
  have hs : ∀ a : Dart, ∃ a', rd a' = a := fun a => ⟨((a.1.2, -a.1.1), a.2 + 3), by
    unfold rd rv; simp only [neg_neg]; rw [fin_c]⟩
  rintro r ⟨a, b, ha, hb, rfl⟩
  obtain ⟨a, rfl⟩ := hs a; obtain ⟨b, rfl⟩ := hs b
  refine ⟨_, _, outer_rd ha, outer_rd hb, ?_⟩
  simp only [mid_rd, rv]; push_cast; congr 2; ring

theorem ro4 (P : Finset Cell) : ro (ro (ro (ro P))) = P := by
  unfold ro; simp only [image_image]
  conv_rhs => rw [← image_id (s := P)]
  refine image_congr fun c _ => ?_
  ext <;> simp [rcell]

theorem ellSet_ro_eq (P : Finset Cell) : ellSet (ro P) = ellSet P := by
  refine (ellSet_ro P).antisymm ?_
  have := (ellSet_ro (ro (ro (ro P)))).trans ((ellSet_ro _).trans (ellSet_ro _))
  rwa [ro4] at this

theorem ellSet_sw (P : Finset Cell) : ellSet P ⊆ ellSet (sw P) := by
  rintro r ⟨a, b, ha, hb, rfl⟩
  refine ⟨_, _, outer_md ha, outer_md hb, ?_⟩
  simp only [mid_md, sv]; congr 2; ring

theorem ellSet_sw_eq (P : Finset Cell) : ellSet (sw P) = ellSet P := by
  refine Set.Subset.antisymm ?_ (ellSet_sw P)
  have := ellSet_sw (sw P); rwa [sw_sw] at this

theorem ell_congr : EllStatement := by
  intro P Q h
  obtain ⟨t, P', hP', h⟩ := congruent_cases h
  have h1 : ellSet P' = ellSet P := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP'
    rcases hP' with rfl | rfl
    · rfl
    · exact ellSet_sw_eq P
  rw [ell_eq, ell_eq]
  rcases h with rfl | rfl | rfl | rfl <;> simp only [ellSet_tr_eq, ellSet_ro_eq, h1]

end Fences

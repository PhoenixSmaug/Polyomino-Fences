import Fences.Gl00
import Fences.Ge1

/-!
# RealizeStatement, part 1: moving an option by the symmetries of the grid
-/

namespace Fences
open Finset

theorem tup_cls {P Q : Finset Cell} {a b : Dart} {k m : ℕ} (h : tupOf P a k = tupOf Q b m) : cls (optV P a k) = cls (optV Q b m) ∧ optD P a k = optD Q b m ∧ optd P a k = optd Q b m := by
  have h1 : kA (optV P a k) = kA (optV Q b m) := congrArg Tup.a h
  have h2 : kC (optV P a k) = kC (optV Q b m) := congrArg Tup.c h
  refine ⟨?_, congrArg Tup.D h, congrArg Tup.d h⟩
  have e : ∀ v : Vec, cls v = ((kA v : ℤ), (kC v : ℤ)) := fun v => by
    unfold cls kA kC; ext <;> simp only <;> rw [Int.toNat_of_nonneg] <;> first | exact cA_nonneg _ | exact cC_nonneg _
  rw [e, e, h1, h2]

theorem GG_clsM {x y : Vec} (h : cls x = cls y) (L : List Vec) : GG L x = GG L y := by
  have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
  simp only [cls] at h1 h2
  unfold GG; congr 1; exact List.map_congr_left fun v _ => by unfold phi; rw [h1, h2]

/-- a sufficient condition for `SameOpt` -/
theorem SameOpt.mk' {n : ℕ} {y z : Opt3} (hc : Congruent y.1 z.1) (ht : tupOf z.1 z.2.1 z.2.2 = tupOf y.1 y.2.1 y.2.2)
    (hcl : ∀ L, IsCleanOpt n L y.1 y.2.1 y.2.2 → IsCleanOpt n L z.1 z.2.1 z.2.2) : SameOpt n y z := by
  obtain ⟨h1, h2, h3⟩ := tup_cls ht
  refine ⟨hc, by unfold tagOf; rw [h1, h2], h3, fun L d h a' k' ho => ?_, hcl⟩
  obtain ⟨a1, o1, e1⟩ := opt_congr hc ho
  rw [GG_clsM (tup_cls e1).1, GG_clsM h1]; exact h a1 k' o1

theorem SameOpt.trans {n : ℕ} {x y z : Opt3} (h : SameOpt n x y) (h' : SameOpt n y z) : SameOpt n x z :=
  ⟨h.cong.trans h'.cong, h'.tag.trans h.tag, h'.corr.trans h.corr, fun L d hd => h'.defi L d (h.defi L d hd), fun L hc => h'.clean L (h.clean L hc)⟩
theorem SameOpt.refl (n : ℕ) (x : Opt3) : SameOpt n x x := ⟨Congruent.refl _, rfl, rfl, fun _ _ h => h, fun _ h => h⟩

/-- `z` is an outer option of an `n`-omino that comes from `y`, with the vector `v` and the directions `d`, `e` of the two edges -/
def Mvd (n : ℕ) (y z : Opt3) (v : Vec) (d e : Fin 4) : Prop :=
  SameOpt n y z ∧ IsPolyomino n z.1 ∧ IsOuterOpt z.1 z.2.1 z.2.2 ∧ optV z.1 z.2.1 z.2.2 = v ∧ z.2.1.2 = d ∧ (It z.1 z.2.1 z.2.2).2 = e

theorem congruent_ro (P : Finset Cell) : Congruent P (ro P) :=
  ⟨true, true, false, (-1, 0), by unfold ro; refine Finset.image_congr fun c _ => ?_; ext <;> simp [sym, rcell]; ring⟩
theorem congruent_sw (P : Finset Cell) : Congruent P (sw P) := ⟨true, false, false, 0, by unfold sw; refine Finset.image_congr fun c _ => ?_; ext <;> simp [sym, sv]⟩

section
variable {n : ℕ} {y : Opt3} {P : Finset Cell} {a : Dart} {k : ℕ} {v : Vec} {d e : Fin 4}

theorem Mvd.tr (h : Mvd n y (P, a, k) v d e) (t : Cell) : Mvd n y (tr t P, trd t a, k) v d e := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hc := congruent_tr t P
  refine ⟨h1.trans (.mk' hc (tupOf_trd t P a k) fun L hL => ?_), h2.congr hc, ?_, ?_, h5, ?_⟩
  · intro d hd h7 h8
    have hd' : trd t (trd (-t) d) = d := trd_neg t d
    rw [← hd'] at hd h7 h8 ⊢
    simp only [It_trd] at h8 ⊢
    have := hL _ (outer_trd t hd) (fun h => h7 (by rw [h])) (fun h => h8 (by rw [h]))
    simp only [mid_trd, optV_trd, add_sub_add_right_eq_sub] at this ⊢; exact this
  · have hb : OuterBd (Fences.tr t P) (trd t a) := by
      refine outer_trd (-t) ?_
      rw [tr_tr, add_neg_cancel, tr_zero]
      have : trd (-t) (trd t a) = a := by simp [trd]
      rw [this]; exact h3.2
    refine ⟨⟨hb.1, h3.1.pos, fun j j1 j2 e => h3.1.ne j j1 j2 ?_⟩, hb⟩
    simp only [It_trd] at e ⊢
    have e1 : (It P a j).1 = a.1 := add_right_cancel (congrArg Prod.fst e)
    have e2 : (It P a j).2 = a.2 := by have := congrArg (fun d : Dart => d.2) e; exact this
    exact Prod.ext e1 e2
  · simp only [optV_trd]; exact h4
  · simp only [It_trd]; exact h6

theorem rd_surj (d : Dart) : ∃ e, rd e = d := ⟨((d.1.2, -d.1.1), d.2 + 3), by unfold rd rv; simp only [neg_neg]; rw [fin_c]⟩

theorem Mvd.ro (h : Mvd n y (P, a, k) v d e) : Mvd n y (ro P, rd a, k) (rv v) (d + 1) (e + 1) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hc := congruent_ro P
  refine ⟨h1.trans (.mk' hc (tupOf_rd P a k) fun L hL => ?_), h2.congr hc, ?_, ?_, ?_, ?_⟩
  · intro d hd h7 h8
    obtain ⟨d, rfl⟩ := rd_surj d
    simp only [It_rd] at h8 ⊢
    have := hL _ (outer_rd hd) (fun h => h7 (by rw [h])) (fun h => h8 (by rw [h]))
    have hG : ∀ w, GG L (rv w) = GG L w := fun w => GG_clsM (by simp [cls, cA, cC, rv, max_comm, min_comm]) L
    simp only [mid_rd, optV_rd, ← rv_sub, hG] at this ⊢; exact this
  · have hb : OuterBd (Fences.ro P) (rd a) := by
      refine outer_rd (outer_rd (outer_rd ?_))
      rw [ro4]
      have : rd (rd (rd (rd a))) = a := by
        obtain ⟨⟨x, y⟩, g⟩ := a; simp only [rd, rv, neg_neg]; rw [show ∀ g : Fin 4, g + 1 + 1 + 1 + 1 = g by decide]
      rw [this]; exact h3.2
    refine ⟨⟨hb.1, h3.1.pos, fun j j1 j2 e => h3.1.ne j j1 j2 ?_⟩, hb⟩
    simp only [It_rd] at e; exact rd_inj e
  · simp only [optV_rd]; rw [← h4]
  · rw [← h5]; rfl
  · simp only [It_rd]; rw [← h6]; rfl

theorem Mvd.sw (h : Mvd n y (P, a, k) v d e) : Mvd n y (sw P, md (It P a k), k) (-v.2, -v.1) (3 - e) (3 - d) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hc := congruent_sw P
  have ho : IsOpt (Fences.sw (Fences.sw P)) a k := by rw [sw_sw]; exact h3.1
  obtain ⟨m1, m2, m3⟩ := mirror_spec ho
  rw [sw_sw] at m1 m2 m3
  have m4 := m3 k le_rfl
  rw [Nat.sub_self, It_zero] at m4
  refine ⟨h1.trans (.mk' hc m2.symm fun L hL => ?_), h2.congr hc, ⟨m1, outer_md (outer_It h3.2 k)⟩, ?_, ?_, ?_⟩
  · intro d hd h7 h8
    simp only at hd h7 h8 ⊢
    rw [m4] at h8 ⊢
    have hd2 := outer_md hd; rw [sw_sw] at hd2
    have := hL _ hd2 (fun h => h8 (by rw [← md_md d, h])) (fun h => h7 (by rw [← md_md d, h]))
    have hG : ∀ x y, GG L (sv x - sv y) = GG L (y - x) := fun x y => GG_clsM (by
      simp only [cls, cA, cC, sv, Prod.fst_sub, Prod.snd_sub]; rw [abs_sub_comm x.2, abs_sub_comm x.1, max_comm, min_comm]) L
    have hO : GG L (optV (Fences.sw P) (md (It P a k)) k) = GG L (optV P a k) := GG_clsM (tup_cls m2).1.symm L
    rw [hO]
    simp only [mid_md] at this ⊢
    have e1 : GG L (mid d - sv (mid (It P a k))) = GG L (mid (It P a k) - sv (mid d)) := hG (sv (mid d)) (mid (It P a k))
    have e2 : GG L (sv (mid a) - mid d) = GG L (sv (mid d) - mid a) := hG (mid a) (sv (mid d))
    rw [e1, e2]; exact this.symm
  · simp only [optV]; rw [m4, mid_md, mid_md, ← h4]; ext <;> simp [sv, optV]
  · show 3 - (It P a k).2 = _; rw [show (It P a k).2 = e from h6]
  · simp only; rw [m4]; show 3 - a.2 = _; rw [show a.2 = d from h5]

theorem Mvd.start {y : Opt3} (hP : IsPolyomino n y.1) (ho : IsOuterOpt y.1 y.2.1 y.2.2) : Mvd n y y (optV y.1 y.2.1 y.2.2) y.2.1.2 (It y.1 y.2.1 y.2.2).2 :=
  ⟨SameOpt.refl n y, hP, ho, rfl, rfl, rfl⟩

/-- some moved option has these data -/
def Can (n : ℕ) (y : Opt3) (v : Vec) (d e : Fin 4) : Prop := ∃ z, Mvd n y z v d e
theorem Can.ro (h : Can n y v d e) : Can n y (rv v) (d + 1) (e + 1) := by obtain ⟨⟨P, a, k⟩, h⟩ := h; exact ⟨_, h.ro⟩
theorem Can.sw (h : Can n y v d e) : Can n y (-v.2, -v.1) (3 - e) (3 - d) := by obtain ⟨⟨P, a, k⟩, h⟩ := h; exact ⟨_, h.sw⟩
theorem Can.rot (h : Can n y v d e) (j : Fin 4) : Can n y (rotV j v) (d + j) (e + j) := by
  have h1 := h.ro; have h2 := h1.ro; have h3 := h2.ro
  rw [show d + 1 + 1 + 1 = d + 3 by omega, show e + 1 + 1 + 1 = e + 3 by omega] at h3
  rw [show d + 1 + 1 = d + 2 by omega, show e + 1 + 1 = e + 2 by omega] at h2
  fin_cases j
  · simpa [rotV] using h
  · exact h1
  · exact h2
  · have : rv (rv (rv v)) = rotV 3 v := by simp [rv, rotV]
    rw [this] at h3; exact h3
/-- first normalise the incoming edge to the direction `1`; the mirror image then keeps the frame -/
theorem Can.norm (h : Can n y v d e) (q : Fin 4) : Can n y (rotV q (rotV (1 - d) v)) (q + 1) (e + 1 - d + q) := by
  have := (h.rot (1 - d)).rot q
  rwa [show d + (1 - d) + q = q + 1 by omega, show e + (1 - d) + q = e + 1 - d + q by omega] at this
end

/-- type (E): every vector of the class, in arc `q` -/
theorem TypeE.can {n : ℕ} {y : Opt3} (hP : IsPolyomino n y.1) (ho : IsOuterOpt y.1 y.2.1 y.2.2) (hE : TypeE y.1 y.2.1 y.2.2) {q : Fin 4} {x z : ℤ} (hz : |z| ≤ x)
    (hc : cls (rotV q (x, z)) = cls (optV y.1 y.2.1 y.2.2)) : Can n y (rotV q (x, z)) (q + 1) (q + 3) := by
  obtain ⟨h1, _, h2, h3⟩ := hE
  have h0 : Can n y _ _ _ := ⟨y, Mvd.start hP ho⟩
  have hk := fun q => h0.norm q
  rw [h1] at hk
  unfold nrm at h2
  rw [h1] at h2
  have hcl : cls (rotV q (x, z)) = (x, |z|) := by
    obtain ⟨a, b⟩ : cA (rotV q (x, z)) = x ∧ cC (rotV q (x, z)) = |z| := by
      have h0 : |x| = x := abs_of_nonneg ((abs_nonneg _).trans hz)
      fin_cases q <;> simp [rotV, cA, cC, h0, hz]
    exact Prod.ext a b
  rw [hcl] at hc
  have k1 : cA (optV y.1 y.2.1 y.2.2) = x := (congrArg Prod.fst hc).symm
  have k2 : cC (optV y.1 y.2.1 y.2.2) = |z| := (congrArg Prod.snd hc).symm
  have hs := cA_add_cC (optV y.1 y.2.1 y.2.2)
  rw [k1, k2] at hs; rw [k1] at h2 h3
  generalize optV y.1 y.2.1 y.2.2 = v at *
  generalize y.2.1.2 = d at *
  -- in the frame of the option the vector is `(x, ± z)`
  obtain ⟨w, hw, hw'⟩ : ∃ w, rotV (1 - d) v = (x, w) ∧ |w| = |z| := by
    obtain ⟨v1, v2⟩ := v
    have a1 := abs_of_pos h3
    fin_cases d <;> simp [dir, dot] at h2 <;> simp only [rotV] <;> simp <;> subst h2 <;> simp [a1] at hs ⊢ <;> (try rw [abs_neg] at a1) <;> linarith
  simp only [hw] at hk
  rcases abs_eq_abs.mp hw' with e | e
  · have := hk q; rw [e] at this
    rwa [show d + 2 + 1 - d + q = q + 3 by omega] at this
  · have := (hk 0).sw.rot (q + 1)
    rw [e] at this
    have e1 : rotV (q + 1) (-(rotV 0 (x, -z)).2, -(rotV 0 (x, -z)).1) = rotV q (x, z) := by fin_cases q <;> simp [rotV]
    rw [e1, show 3 - (d + 2 + 1 - d + 0) + (q + 1) = q + 1 by omega, show 3 - ((0 : Fin 4) + 1) + (q + 1) = q + 3 by omega] at this
    exact this

/-- type (C): every vector of the class in the quadrant between the arcs `q` and `q + 1` -/
theorem TypeC.can {n : ℕ} {y : Opt3} (hP : IsPolyomino n y.1) (ho : IsOuterOpt y.1 y.2.1 y.2.2) (hC : TypeC n y.1 y.2.1 y.2.2) {q : Fin 4} {x z : ℤ} (hx : 0 < x) (hz : 0 < z)
    (hc : cls (rotV q (x, z)) = cls (optV y.1 y.2.1 y.2.2)) :
    (optD y.1 y.2.1 y.2.2 = 1 → Can n y (rotV q (x, z)) (q + 1) q) ∧ (optD y.1 y.2.1 y.2.2 = -1 → Can n y (rotV q (x, z)) (q + 2) (q + 3)) := by
  obtain ⟨h1, h2, h3, _⟩ := hC
  have h0 : Can n y _ _ _ := ⟨y, Mvd.start hP ho⟩
  unfold nrm at h2 h3
  have hcl : cls (rotV q (x, z)) = (max x z, min x z) := by
    fin_cases q <;> simp [rotV, cls, cA, cC, abs_of_pos hx, abs_of_pos hz, max_comm, min_comm]
  rw [hcl] at hc
  have k1 : cA (optV y.1 y.2.1 y.2.2) = max x z := (congrArg Prod.fst hc).symm
  have k2 : cC (optV y.1 y.2.1 y.2.2) = min x z := (congrArg Prod.snd hc).symm
  -- positive numbers with the same maximum and minimum
  have two : ∀ r s : ℤ, 0 < r → 0 < s → max |r| |s| = max x z → min |r| |s| = min x z → (r = x ∧ s = z) ∨ (r = z ∧ s = x) := by
    intro r s hr hs e1 e2
    rw [abs_of_pos hr, abs_of_pos hs] at e1 e2
    rcases le_total r s with h | h <;> rcases le_total x z with h' | h' <;>
      simp only [max_eq_left h, max_eq_right h, min_eq_left h, min_eq_right h, max_eq_left h', max_eq_right h', min_eq_left h', min_eq_right h'] at e1 e2 <;> omega
  unfold cA at k1; unfold cC at k2
  generalize optV y.1 y.2.1 y.2.2 = v at *
  generalize y.2.1.2 = d at *
  generalize optD y.1 y.2.1 y.2.2 = D at *
  constructor
  · intro hD
    have hb : (It y.1 y.2.1 y.2.2).2 = d + 3 := by rcases h1 with h | h; exacts [h.1, by omega]
    rw [hb] at h0 h3
    have hk := fun q => h0.norm q
    obtain ⟨r, s, hw, hrs⟩ : ∃ r s, rotV (1 - d) v = (r, s) ∧ ((r = x ∧ s = z) ∨ (r = z ∧ s = x)) := by
      obtain ⟨v1, v2⟩ := v
      refine ⟨_, _, rfl, ?_⟩
      fin_cases d <;> simp [dir, dot] at h2 h3 <;> simp [rotV] <;> refine two _ _ (by omega) (by omega) ?_ ?_ <;> (try simp only [abs_neg]) <;> first | exact k1 | exact k2 | (rw [max_comm]; exact k1) | (rw [min_comm]; exact k2)
    simp only [hw] at hk
    rcases hrs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have := hk q
      rwa [show d + 3 + 1 - d + q = q by omega] at this
    · have := (hk 0).sw.rot (q + 2)
      have e1 : rotV (q + 2) (-(rotV 0 (r, s)).2, -(rotV 0 (r, s)).1) = rotV q (s, r) := by fin_cases q <;> simp [rotV]
      rw [e1, show 3 - (d + 3 + 1 - d + 0) + (q + 2) = q + 1 by omega, show 3 - ((0 : Fin 4) + 1) + (q + 2) = q by omega] at this
      exact this
  · intro hD
    have hb : (It y.1 y.2.1 y.2.2).2 = d + 1 := by rcases h1 with h | h; exacts [by omega, h.1]
    rw [hb] at h0 h3
    have hk := fun q => h0.norm q
    obtain ⟨r, s, hw, hrs⟩ : ∃ r s, rotV (1 - d) v = (s, -r) ∧ ((r = x ∧ s = z) ∨ (r = z ∧ s = x)) := by
      obtain ⟨v1, v2⟩ := v
      refine ⟨-(rotV (1 - d) (v1, v2)).2, (rotV (1 - d) (v1, v2)).1, by simp, ?_⟩
      fin_cases d <;> simp [dir, dot] at h2 h3 <;> simp [rotV] <;> refine two _ _ (by omega) (by omega) ?_ ?_ <;> (try simp only [abs_neg]) <;> first | exact k1 | exact k2 | (rw [max_comm]; exact k1) | (rw [min_comm]; exact k2)
    simp only [hw] at hk
    rcases hrs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have := hk (q + 1)
      have e1 : rotV (q + 1) (s, -r) = rotV q (r, s) := by fin_cases q <;> simp [rotV]
      rw [e1, show q + 1 + 1 = q + 2 by omega, show d + 1 + 1 - d + (q + 1) = q + 3 by omega] at this
      exact this
    · have := (hk 0).sw.rot (q + 1)
      have e1 : rotV (q + 1) (-(rotV 0 (s, -r)).2, -(rotV 0 (s, -r)).1) = rotV q (s, r) := by fin_cases q <;> simp [rotV]
      rw [e1, show 3 - (d + 1 + 1 - d + 0) + (q + 1) = q + 2 by omega, show 3 - ((0 : Fin 4) + 1) + (q + 1) = q + 3 by omega] at this
      exact this

end Fences

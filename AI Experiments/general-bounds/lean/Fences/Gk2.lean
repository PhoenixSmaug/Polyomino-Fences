import Fences.Gk1
import Fences.GdAll
import Fences.Reps

/-!
# Clean pieces, part 2: the property is invariant under congruence, and what it says about an option
-/

namespace Fences
open Finset

theorem cls_neg (v : Vec) : cls (-v) = cls v := by simp [cls, cA, cC]
theorem GG_neg (L : List Vec) (v : Vec) : GG L (-v) = GG L v := GG_congr (cls_neg v) L
theorem cls_cls (v : Vec) : cls (cls v) = cls v := (cls_mk (cC_nonneg v) (cC_le_cA v)).1
theorem cls_sym (a b c : Bool) (v : Vec) : cls (sym a b c v) = cls v := by
  cases a <;> cases b <;> cases c <;> simp [sym, cls, cA, cC, max_comm, min_comm]
theorem sym_sub (a b c : Bool) (v w : Cell) : sym a b c (v - w) = sym a b c v - sym a b c w := by
  cases a <;> cases b <;> cases c <;> ext <;> simp [sym] <;> ring

/-- `P` has a pair of outer edges of class `V`, every pair whose weight is at most `36 n²` smaller has the class `V`, and these pairs are disjoint -/
structure Clean (n : ℕ) (L : List Vec) (V : Vec) (P : Finset Cell) : Prop where
  ex : ∃ d e, OuterBd P d ∧ OuterBd P e ∧ d ≠ e ∧ cls (mid e - mid d) = V
  only : ∀ d e, OuterBd P d → OuterBd P e → d ≠ e → GG L V ≤ GG L (mid e - mid d) + 36 * (n : ℤ) ^ 2 →
    cls (mid e - mid d) = V ∧ ∀ e', OuterBd P e' → e' ≠ d → GG L V ≤ GG L (mid e' - mid d) + 36 * (n : ℤ) ^ 2 → e' = e

/-! ### Congruence -/

theorem holes_image_inv {e : Cell → Cell} (hi : Function.Injective e) (hs : Function.Surjective e) (h8 : ∀ a b, Adj8 (e a) (e b) ↔ Adj8 a b)
    {P : Finset Cell} {c : Cell} (h : e c ∈ holes (P.image e)) : c ∈ holes P := by
  let E := Equiv.ofBijective e ⟨hi, hs⟩
  have h1 : ∀ x, E.symm (e x) = x := fun x => E.symm_apply_apply x
  have h2 : ∀ x, e (E.symm x) = x := fun x => E.apply_symm_apply x
  have := holes_image E.symm.injective E.symm.surjective (fun a b => by rw [← h8, h2, h2]) h
  rw [h1, image_image] at this
  rwa [image_congr (f := E.symm ∘ e) (g := id) (fun x _ => h1 x), image_id] at this

theorem dir_sym (a b c : Bool) : ∀ h : Fin 4, ∃ h', dir h' = sym a b c (dir h) := by
  cases a <;> cases b <;> cases c <;> decide

/-- the image of the outer edges -/
theorem outer_transfer {P Q : Finset Cell} (h : Congruent P Q) : ∃ f : Dart → Dart, (∀ d, OuterBd P d → OuterBd Q (f d)) ∧ Function.Injective f ∧
    ∀ d e, cls (mid (f d) - mid (f e)) = cls (mid d - mid e) := by
  obtain ⟨a, b, c, t, rfl⟩ := h
  choose g hg using dir_sym a b c
  obtain ⟨b', c', hinv⟩ := sym_inv a b c
  obtain ⟨b'', c'', hinv'⟩ := sym_inv a b' c'
  have hinj : Function.Injective fun p => sym a b c p + t := by
    intro p q h; have := add_right_cancel h; rw [← hinv p, this, hinv]
  have hinv2 : ∀ p, sym a b c (sym a b' c' p) = p := fun p => by
    have h1 := hinv' (sym a b c (sym a b' c' p))
    rw [hinv, hinv'] at h1; exact h1.symm
  have hsurj : Function.Surjective fun p => sym a b c p + t := fun q => ⟨sym a b' c' (q - t), by simp only [hinv2]; simp⟩
  have h8 : ∀ p q, Adj8 (sym a b c p + t) (sym a b c q + t) ↔ Adj8 p q := by
    rintro ⟨x, y⟩ ⟨z, w⟩
    obtain ⟨u, v⟩ := t
    cases a <;> cases b <;> cases c <;> simp only [Adj8, sym, ne_eq, Prod.mk.injEq, Prod.mk_add_mk, abs_le, ite_true, ite_false, Bool.false_eq_true] <;> omega
  let f : Dart → Dart := fun d => rdart (sym a b c (rc d) + t) (g (d.2 + 1) + 3)
  have f1 : ∀ d, rc (f d) = sym a b c (rc d) + t := fun d => rc_rdart _ _
  have f2 : ∀ d, nrm (f d) = sym a b c (nrm d) := fun d => by
    unfold nrm; rw [show (f d).2 = g (d.2 + 1) + 3 from rdart_dir _ _, show ∀ h : Fin 4, h + 3 + 1 = h from by decide, hg]
  refine ⟨f, fun d hd => ?_, fun d e h => ?_, fun d e => ?_⟩
  · have hl : lc (f d) = sym a b c (lc d) + t := by rw [lc_eq, f1, f2, lc_eq d, sym_add]; abel
    refine ⟨⟨by rw [f1]; exact mem_image_of_mem _ hd.1.1, fun h => ?_⟩, fun h => hd.2 ?_⟩
    · rw [hl] at h; obtain ⟨x, hx, h⟩ := mem_image.mp h
      exact hd.1.2 (hinj h ▸ hx)
    · rw [hl] at h; exact holes_image_inv hinj hsurj h8 h
  · have e1 : rc d = rc e := hinj (by simp only; rw [← f1, ← f1, h])
    have e2 : nrm d = nrm e := by
      have : sym a b c (nrm d) = sym a b c (nrm e) := by rw [← f2, ← f2, h]
      rw [← hinv (nrm d), this, hinv]
    refine dart_eq e1 ?_
    have : ∀ x y : Fin 4, dir (x + 1) = dir (y + 1) → x = y := by decide
    exact this _ _ e2
  · have : mid (f d) - mid (f e) = sym a b c (mid d - mid e) := by
      rw [mid_eq, mid_eq, mid_eq, mid_eq, f1, f1, f2, f2]
      cases a <;> cases b <;> cases c <;> ext <;> simp [sym, ce] <;> ring
    rw [this, cls_sym]

theorem Clean.congr {n : ℕ} {L : List Vec} {V : Vec} {P Q : Finset Cell} (h : Congruent P Q) (hP : Clean n L V P) : Clean n L V Q := by
  obtain ⟨f, f1, f2, f3⟩ := outer_transfer h
  obtain ⟨g, g1, g2, g3⟩ := outer_transfer h.symm
  constructor
  · obtain ⟨d, e, hd, he, hne, h⟩ := hP.ex
    exact ⟨f d, f e, f1 d hd, f1 e he, fun h => hne (f2 h), by rw [f3, h]⟩
  · intro d e hd he hne h
    obtain ⟨h1, h2⟩ := hP.only (g d) (g e) (g1 d hd) (g1 e he) (fun h => hne (g2 h)) (by rwa [GG_congr (g3 e d)])
    refine ⟨by rw [← g3, h1], fun e' he' hne' h' => g2 (h2 (g e') (g1 e' he') (fun h => hne' (g2 h)) (by rwa [GG_congr (g3 e' d)]))⟩

/-- an option of a clean piece that is not much worse than the class `V` has this class, and it is clean -/
theorem Clean.opt {n : ℕ} {L : List Vec} {V : Vec} {P : Finset Cell} (hP : Clean n L V P) {a : Dart} {k : ℕ} (h : IsOuterOpt P a k)
    (hV : GG L V ≤ GG L (optV P a k) + 36 * (n : ℤ) ^ 2) : cls (optV P a k) = V ∧ IsCleanOpt n L P a k := by
  have hb := outer_It h.2 k
  have hne : It P a k ≠ a := h.1.ne k h.1.pos le_rfl
  have sw : ∀ x y : Vec, GG L (x - y) = GG L (y - x) := fun x y => by rw [← GG_neg, neg_sub]
  obtain ⟨h1, h2⟩ := hP.only a _ h.2 hb hne.symm hV
  have h3 := (hP.only _ a hb h.2 hne (by rw [sw]; exact hV)).2
  have hG : GG L (optV P a k) = GG L V := by
    obtain ⟨_, _, _, _, _, hh⟩ := hP.ex
    refine GG_congr (?_ : cls (mid (It P a k) - mid a) = _) L
    rw [h1, ← hh, cls_cls]
  refine ⟨h1, fun d hd hda hdb => ⟨?_, ?_⟩⟩
  · by_contra hc; rw [hG, not_lt] at hc; exact hdb (h2 d hd hda hc)
  · by_contra hc; rw [hG, not_lt, sw] at hc; exact hda (h3 d hd hdb hc)

/-- a clean piece with a small deficit -/
theorem Clean.of_def {n : ℕ} {L : List Vec} {V : Vec} {P : Finset Cell} (hP : Clean n L V P) (hc : Connected Adj4 P) {a : Dart} {k : ℕ} (h : IsOuterOpt P a k)
    (hV : DefLe L P a k (36 * (n : ℤ) ^ 2)) : cls (optV P a k) = V ∧ IsCleanOpt n L P a k := by
  refine hP.opt h ?_
  obtain ⟨d, e, hd, he, hne, hh⟩ := hP.ex
  obtain ⟨k', h1, h2⟩ := outer_opt_exists hc hd he hne
  have := hV d k' h1
  unfold optV at this; rw [h2] at this
  rw [← hh, GG_cls]; exact this

end Fences

import Fences.Gu0
import Fences.GbL1
import Fences.Upper

/-! # Fixed polyominoes, normal form, summation over the eight symmetries (`OrbitStatement`) -/

namespace Fences.GU
open Finset

theorem low_total {c : Cell} (h1 : Low c) (h2 : Low (-c)) : c = 0 := by
  obtain ⟨x, y⟩ := c; simp only [Low, Prod.neg_mk] at h1 h2
  ext <;> simp <;> omega

theorem exists_first {P : Finset Cell} (h : P.Nonempty) : ∃ m ∈ P, ∀ c ∈ P, Low (c - m) := by
  obtain ⟨m, hm, h⟩ := exists_min_image P (fun c => toLex (c.2, c.1)) h
  refine ⟨m, hm, fun c hc => ?_⟩
  have := h c hc
  rw [Prod.Lex.toLex_le_toLex] at this
  simp only [Low, Prod.fst_sub, Prod.snd_sub] at *; omega

theorem exists_last {P : Finset Cell} (h : P.Nonempty) : ∃ m ∈ P, ∀ c ∈ P, Low (m - c) := by
  obtain ⟨m, hm, h⟩ := exists_max_image P (fun c => toLex (c.2, c.1)) h
  refine ⟨m, hm, fun c hc => ?_⟩
  have := h c hc
  rw [Prod.Lex.toLex_le_toLex] at this
  simp only [Low, Prod.fst_sub, Prod.snd_sub] at *; omega

theorem mem_tr' {t c : Cell} {P : Finset Cell} : c ∈ tr t P ↔ c - t ∈ P := by
  have := mem_tr t (P := P) (c := c - t); rwa [sub_add_cancel] at this

/-- the first cell is the origin -/
def Nm (P : Finset Cell) : Prop := (0, 0) ∈ P ∧ ∀ c ∈ P, Low c

theorem nm_unique {t : Cell} {P : Finset Cell} (h : Nm P) (h' : Nm (tr t P)) : t = 0 := by
  have h1 := h.2 _ (mem_tr'.mp h'.1)
  have h2 := h'.2 (0 + t) ((mem_tr t).mpr h.1)
  rw [zero_add] at h2
  refine low_total h2 ?_
  have : ((0, 0) : Cell) - t = -t := by ext <;> simp
  rwa [this] at h1

theorem exists_nm {P : Finset Cell} (h : P.Nonempty) : ∃ t, Nm (tr t P) := by
  obtain ⟨m, hm, h⟩ := exists_first h
  refine ⟨-m, mem_tr'.mpr (by have : ((0, 0) : Cell) - -m = m := by ext <;> simp
                              rwa [this]), fun c hc => ?_⟩
  have := h _ (mem_tr'.mp hc)
  simpa using this

open Classical in
/-- normal form with respect to translations -/
noncomputable def nf (P : Finset Cell) : Finset Cell := if h : P.Nonempty then tr (exists_nm h).choose P else P

theorem nf_eq (P : Finset Cell) : ∃ t, nf P = tr t P := by
  unfold nf; split_ifs with h
  · exact ⟨_, rfl⟩
  · exact ⟨0, (tr_zero P).symm⟩
theorem nf_nm {P : Finset Cell} (h : P.Nonempty) : Nm (nf P) := by
  unfold nf; rw [dite_eq_left h]; exact (exists_nm h).choose_spec

theorem nf_eq_iff {P Q : Finset Cell} (hP : P.Nonempty) (hQ : Nm Q) : nf P = Q ↔ ∃ t, Q = tr t P := by
  obtain ⟨u, hu⟩ := nf_eq P
  constructor
  · rintro rfl; exact ⟨u, hu⟩
  · rintro ⟨t, rfl⟩
    have h1 := nf_nm hP
    have h2 : tr t P = tr (-u + t) (nf P) := by rw [hu, tr_tr]; congr 1; abel
    rw [h2] at hQ
    have := nm_unique h1 hQ
    rw [h2, this, tr_zero]

theorem congr_tr (t : Cell) (P : Finset Cell) : Congruent P (tr t P) := ⟨false, false, false, t, by simp [tr, sym]⟩

theorem mem_fixed {n : ℕ} {P : Finset Cell} : P ∈ fixed n ↔ IsPolyomino n P ∧ Nm P := Iff.rfl

theorem nf_fixed {n : ℕ} {P : Finset Cell} (h : IsPolyomino n P) : nf P ∈ fixed n := by
  obtain ⟨u, hu⟩ := nf_eq P
  exact ⟨by rw [hu]; exact h.congr (congr_tr u P), nf_nm h.2.1⟩

theorem fixed_box {n : ℕ} {P : Finset Cell} (h : P ∈ fixed n) : P ⊆ Icc (-(n : ℤ)) n ×ˢ Icc (-(n : ℤ)) n := by
  obtain ⟨X0, X1, Y0, Y1, hX, hY, hs, hbox⟩ := exists_bbox n P h.1
  intro c hc
  have h1 := hbox _ hc; have h2 := hbox _ h.2.1
  simp only [mem_product, mem_Icc]; simp only at h2; omega

theorem fixed_finite (n : ℕ) : (fixed n).Finite :=
  (finite_toSet (Icc (-(n : ℤ)) n ×ˢ Icc (-(n : ℤ)) n).powerset).subset fun _ h => mem_coe.mpr (mem_powerset.mpr (fixed_box h))

/-- the fixed `n`-ominoes as a finite set -/
noncomputable def fx (n : ℕ) : Finset (Finset Cell) := (fixed_finite n).toFinset
theorem mem_fx {n : ℕ} {P : Finset Cell} : P ∈ fx n ↔ IsPolyomino n P ∧ Nm P := by simp [fx, mem_fixed]
theorem a_eq (n : ℕ) : a n = (fx n).card := Set.ncard_eq_toFinset_card _ (fixed_finite n)

/-! ### The eight symmetries -/

abbrev G := Bool × Bool × Bool
def sg (g : G) (p : Cell) : Cell := sym g.1 g.2.1 g.2.2 p
/-- `cmp g h` is `g` after `h` -/
def cmp (g h : G) : G := (xor g.1 h.1, if g.1 then (xor g.2.1 h.2.2, xor g.2.2 h.2.1) else (xor g.2.1 h.2.1, xor g.2.2 h.2.2))
theorem sg_cmp (g h : G) (p : Cell) : sg (cmp g h) p = sg g (sg h p) := by
  obtain ⟨a, b, c⟩ := g; obtain ⟨a', b', c'⟩ := h
  cases a <;> cases a' <;> cases b <;> cases b' <;> cases c <;> cases c' <;> simp [sg, cmp, sym]
theorem cmp_inj (h : G) : Function.Injective fun g => cmp g h := by
  have : ∀ h g g' : G, cmp g h = cmp g' h → g = g' := by decide
  exact fun g g' e => this h g g' e

def im (g : G) (P : Finset Cell) : Finset Cell := P.image (sg g)
theorem im_congr (g : G) (P : Finset Cell) : Congruent P (im g P) := ⟨g.1, g.2.1, g.2.2, 0, by simp only [add_zero]; rfl⟩
theorem im_tr (g : G) (t : Cell) (P : Finset Cell) : im g (tr t P) = tr (sg g t) (im g P) := by
  unfold im tr; rw [image_image, image_image]; exact image_congr fun c _ => by simp [sg, sym_add]
theorem im_im (g h : G) (P : Finset Cell) : im g (im h P) = im (cmp g h) P := by
  unfold im; rw [image_image]; exact image_congr fun c _ => (sg_cmp g h c).symm
theorem congruent_iff {P Q : Finset Cell} : Congruent P Q ↔ ∃ g t, Q = tr t (im g P) := by
  constructor
  · rintro ⟨a, b, c, t, rfl⟩; exact ⟨(a, b, c), t, by unfold tr im; rw [image_image]; rfl⟩
  · rintro ⟨g, t, rfl⟩; exact (im_congr g P).trans (congr_tr t _)

theorem mult_eq (P : Finset Cell) : mult P = {g : G | ∃ t, P = tr t (im g P)}.ncard := by
  unfold mult; congr 1; ext g; simp only [Set.mem_ofPred_eq]
  refine exists_congr fun t => ?_
  unfold tr im; rw [image_image]; rfl

/-- the number of symmetries that lead from `Q` to a translate of `P` -/
theorem count_im {P Q : Finset Cell} (h : Congruent Q P) : {g : G | ∃ t, P = tr t (im g Q)}.ncard = mult P := by
  obtain ⟨h0, u, hu⟩ := congruent_iff.mp h
  -- `g ↦ g h0` maps the symmetries of `P` to those from `Q` to `P`
  have hbij : Function.Bijective fun g => cmp g h0 := Finite.injective_iff_bijective.mp (cmp_inj h0)
  rw [mult_eq, ← Set.ncard_image_of_injective {g : G | ∃ t, P = tr t (im g P)} (cmp_inj h0)]
  congr 1; ext g; simp only [Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨g', rfl⟩ := hbij.2 g
    refine ⟨g', ⟨-sg g' u + t, ?_⟩, rfl⟩
    have : im g' P = tr (sg g' u) (im (cmp g' h0) Q) := by rw [hu, im_tr, im_im]
    rw [this, tr_tr]; rw [show sg g' u + (-sg g' u + t) = t by abel]; exact ht
  · rintro ⟨g', ⟨t, ht⟩, rfl⟩
    have : im g' P = tr (sg g' u) (im (cmp g' h0) Q) := by rw [hu, im_tr, im_im]
    rw [this, tr_tr] at ht; exact ⟨_, ht⟩

theorem fence_unique {n : ℕ} {F : Finset (Finset Cell)} (hF : IsFence n F) {P : Finset Cell} (hP : IsPolyomino n P) :
    ∃ Q ∈ F, Congruent Q P ∧ ∀ Q' ∈ F, Congruent Q' P → Q' = Q := by
  obtain ⟨Q, ⟨h1, h2⟩, h3⟩ := hF.each_once P hP
  exact ⟨Q, h1, h2.symm, fun Q' h h' => h3 Q' ⟨h, h'.symm⟩⟩

theorem orbit_sum {n : ℕ} {F : Finset (Finset Cell)} (hF : IsFence n F) {ψ : Finset Cell → ℤ} (hψ : ∀ P Q, Congruent P Q → ψ P = ψ Q) :
    8 * ∑ P ∈ F, ψ P = ∑ P ∈ fx n, mult P * ψ P := by
  classical
  have h1 : 8 * ∑ P ∈ F, ψ P = ∑ x ∈ F ×ˢ (univ : Finset G), ψ (nf (im x.2 x.1)) := by
    rw [sum_product, mul_sum]
    refine sum_congr rfl fun Q _ => ?_
    have : ∀ g ∈ (univ : Finset G), ψ (nf (im g Q)) = ψ Q := fun g _ => by
      obtain ⟨t, ht⟩ := nf_eq (im g Q)
      rw [ht]; exact (hψ _ _ ((im_congr g Q).trans (congr_tr t _))).symm
    rw [sum_congr rfl this, sum_const]; simp
  rw [h1, ← sum_fiberwise_of_maps_to (s := F ×ˢ (univ : Finset G)) (t := fx n) (g := fun x => nf (im x.2 x.1))]
  · refine sum_congr rfl fun P hP => ?_
    rw [mem_fx] at hP
    rw [sum_congr rfl (g := fun _ => ψ P) fun x hx => by rw [(mem_filter.mp hx).2], sum_const, nsmul_eq_mul]
    congr 2
    obtain ⟨Q, hQ, hc, hu⟩ := fence_unique hF hP.1
    rw [← count_im hc, Set.ncard_eq_toFinset_card', ← card_map ⟨fun g : G => (Q, g), fun g g' e => (Prod.mk.inj e).2⟩]
    congr 1; ext ⟨Q', g⟩
    simp only [mem_filter, mem_product, mem_univ, and_true, mem_map, Set.mem_toFinset, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h, e⟩
      have hne : (im g Q').Nonempty := (hF.pieces Q' h).2.1.image _
      obtain ⟨t, ht⟩ := (nf_eq_iff hne hP.2).mp e
      have : Q' = Q := hu Q' h (congruent_iff.mpr ⟨g, t, ht⟩)
      subst this; exact ⟨g, ⟨t, ht⟩, rfl⟩
    · rintro ⟨g', ⟨t, ht⟩, e⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact ⟨hQ, (nf_eq_iff ((hF.pieces Q hQ).2.1.image _) hP.2).mpr ⟨t, ht⟩⟩
  · intro x hx
    have := hF.pieces x.1 (mem_product.mp hx).1
    exact (Set.Finite.mem_toFinset _).mpr (nf_fixed (this.congr (im_congr x.2 x.1)))

theorem orbit_statement : OrbitStatement := by
  intro n F ψ hF hψ
  rw [orbit_sum hF hψ, finsum_mem_eq_finite_toFinset_sum _ (fixed_finite n)]; rfl

theorem mult_le (P : Finset Cell) : mult P ≤ 8 := by
  unfold mult; refine (Set.ncard_le_card _).trans ?_; simp
theorem mult_pos (P : Finset Cell) : 1 ≤ mult P := by
  refine (Set.ncard_pos (Set.toFinite _)).mpr ⟨(false, false, false), 0, by simp [sym]⟩

/-- `a n ≤ 8 A` -/
theorem a_le {n : ℕ} {F : Finset (Finset Cell)} (hF : IsFence n F) : a n ≤ 8 * F.card := by
  have := orbit_sum hF (ψ := fun _ => 1) fun _ _ _ => rfl
  simp only [sum_const, nsmul_eq_mul, mul_one] at this
  have h2 : ((fx n).card : ℤ) ≤ ∑ P ∈ fx n, (mult P : ℤ) := by
    rw [card_eq_sum_ones, Nat.cast_sum]; exact sum_le_sum fun P _ => by exact_mod_cast mult_pos P
  rw [a_eq]; have := this ▸ h2; exact_mod_cast this

end Fences.GU

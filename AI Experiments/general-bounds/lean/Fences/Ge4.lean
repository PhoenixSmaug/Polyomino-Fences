import Fences.Ge2
import Fences.GbCorr

/-!
# Selections as functions on a set of representatives; the exchange inequality

`I`: one representative of each class of `n`-ominoes; `f P` is the data of the option that `P` uses, `nul` for the null option.
-/

namespace Fences.GE
open Finset

/-- the null option -/
def nul : Tup := ⟨0, 0, 0, 0, 0⟩
/-- the data of all options with the null option -/
def Op (P : Finset Cell) : Set Tup := insert nul (Opts P)
/-- `phi` for the classes of two data -/
def pT (s t : Tup) : ℤ := max ((s.a : ℤ) * (t.a + t.c)) (((s.a : ℤ) + s.c) * t.a)
/-- 64 times the value -/
def VV (I : Finset (Finset Cell)) (f : Finset Cell → Tup) : ℤ := ∑ P ∈ I, ∑ Q ∈ I, pT (f P) (f Q) + 8 * ∑ P ∈ I, (f P).d
/-- the weight `4 g` -/
def gW (I : Finset (Finset Cell)) (f : Finset Cell → Tup) (t : Tup) : ℤ := ∑ Q ∈ I, pT t (f Q)

structure Sel (I : Finset (Finset Cell)) (f : Finset Cell → Tup) : Prop where
  mem : ∀ P ∈ I, f P ∈ Op P
  rot : ∑ P ∈ I, (f P).D = 4
  par : Even (∑ P ∈ I, ((f P).B : ℤ))

structure Best (n : ℕ) (I : Finset (Finset Cell)) (f : Finset Cell → Tup) : Prop where
  reps : IsReps n I
  sel : Sel I f
  max : ∀ f', Sel I f' → VV I f' ≤ VV I f

theorem pT_nul (t : Tup) : pT nul t = 0 ∧ pT t nul = 0 := by simp [pT, nul]
theorem pT_comm (s t : Tup) : pT s t = pT t s := by
  unfold pT
  rw [show (s.a : ℤ) * (t.a + t.c) = (t.a + t.c) * s.a by ring, show ((s.a : ℤ) + s.c) * t.a = t.a * (s.a + s.c) by ring, max_comm]
theorem pT_phi (P : Finset Cell) (a : Dart) (k : ℕ) (Q : Finset Cell) (b : Dart) (j : ℕ) : phi (optV P a k) (optV Q b j) = pT (tupOf P a k) (tupOf Q b j) := by
  unfold phi pT; rw [(tup_ac P a k).1, (tup_ac P a k).2, (tup_ac Q b j).1, (tup_ac Q b j).2]
theorem gW_nul (I : Finset (Finset Cell)) (f : Finset Cell → Tup) : gW I f nul = 0 := sum_eq_zero fun _ _ => (pT_nul _).1

/-! ### Translation -/

theorem even_mod (l : List ℤ) : Even (l.map fun x => ((x.natAbs % 2 : ℕ) : ℤ)).sum ↔ Even l.sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [Int.even_add, Int.even_add, ih]
      have : Even ((x.natAbs % 2 : ℕ) : ℤ) ↔ Even x := by rw [Int.even_iff, Int.even_iff]; omega
      rw [this]

/-- the data of an entry of a selection -/
def tE (y : Finset Cell × Dart × ℕ) : Tup := tupOf y.1 y.2.1 y.2.2

theorem sum_reps {n : ℕ} {l : List (Finset Cell × Dart × ℕ)} (hl : IsSelection n l) :
    ∃ (I : Finset (Finset Cell)) (f : Finset Cell → Tup), IsReps n I ∧ (∀ y ∈ l, y.1 ∈ I ∧ f y.1 = tE y) ∧ (∀ P ∈ I, (∀ y ∈ l, y.1 ≠ P) → f P = nul) ∧
      (∀ F : Tup → ℤ, F nul = 0 → ∑ P ∈ I, F (f P) = (l.map fun y => F (tE y)).sum) := by
  classical
  have inj : ∀ y ∈ l, ∀ z ∈ l, Congruent y.1 z.1 → y = z := by
    intro y hy z hz h
    by_contra hne
    have : Std.Symm (fun x y : Finset Cell × Dart × ℕ => ¬ Congruent x.1 y.1) := ⟨fun _ _ h h' => h h'.symm⟩
    exact hl.distinct.forall hy hz hne h
  have nd : (l.map fun y => y.1).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact hl.distinct.imp fun {x y} h e => h (by rw [e]; exact Congruent.refl _)
  obtain ⟨I, h1, h2⟩ := exists_reps n (l.map fun y => y.1).toFinset (fun P hP => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hP); exact (hl.options y hy).1) fun P hP Q hQ h => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hP)
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hQ)
      rw [inj y hy z hz h]
  let f : Finset Cell → Tup := fun P => if h : ∃ y ∈ l, y.1 = P then tE h.choose else nul
  have f1 : ∀ y ∈ l, f y.1 = tE y := by
    intro y hy
    have h : ∃ z ∈ l, z.1 = y.1 := ⟨y, hy, rfl⟩
    have e := h.choose_spec
    simp only [f, dite_eq_left h]
    rw [inj _ e.1 y hy (by rw [e.2]; exact Congruent.refl _)]
  have f2 : ∀ P, (∀ y ∈ l, y.1 ≠ P) → f P = nul := by
    intro P h
    simp only [f]; rw [dite_eq_right]; rintro ⟨y, hy, e⟩; exact h y hy e
  refine ⟨I, f, h2, fun y hy => ⟨h1 (List.mem_toFinset.mpr (List.mem_map.mpr ⟨y, hy, rfl⟩)), f1 y hy⟩, fun P _ => f2 P, fun F hF => ?_⟩
  rw [← sum_subset h1 fun P _ hP => by
    rw [f2 P fun y hy e => hP (List.mem_toFinset.mpr (List.mem_map.mpr ⟨y, hy, e⟩)), hF], List.sum_toFinset _ nd, List.map_map]
  congr 1; exact List.map_congr_left fun y hy => by simp only [Function.comp]; rw [f1 y hy]

theorem VV_eq {l : List (Finset Cell × Dart × ℕ)} {I : Finset (Finset Cell)} {f : Finset Cell → Tup}
    (h : ∀ F : Tup → ℤ, F nul = 0 → ∑ P ∈ I, F (f P) = (l.map fun y => F (tE y)).sum) : VV I f = value64 l := by
  unfold VV value64 Phi
  rw [h (fun t => t.d) rfl, List.map_map]
  have e : ∀ t, ∑ Q ∈ I, pT t (f Q) = (l.map fun y => pT t (tE y)).sum := fun t => h (fun s => pT t s) (pT_nul t).2
  simp_rw [e]
  rw [h (fun t => (l.map fun y => pT t (tE y)).sum) (by simp [pT_nul])]
  congr 2
  refine List.map_congr_left fun y _ => ?_
  simp only [Function.comp, List.map_map]
  congr 1; exact List.map_congr_left fun z _ => (pT_phi _ _ _ _ _ _).symm

theorem Sel.of_list {n : ℕ} {l : List (Finset Cell × Dart × ℕ)} (hl : IsSelection n l) {I : Finset (Finset Cell)} {f : Finset Cell → Tup}
    (h1 : ∀ y ∈ l, y.1 ∈ I ∧ f y.1 = tE y) (h2 : ∀ P ∈ I, (∀ y ∈ l, y.1 ≠ P) → f P = nul)
    (h : ∀ F : Tup → ℤ, F nul = 0 → ∑ P ∈ I, F (f P) = (l.map fun y => F (tE y)).sum) : Sel I f := by
  refine ⟨fun P hP => ?_, ?_, ?_⟩
  · by_cases e : ∃ y ∈ l, y.1 = P
    · obtain ⟨y, hy, rfl⟩ := e
      exact .inr ⟨y.2.1, y.2.2, (hl.options y hy).2, (h1 y hy).2.symm⟩
    · push Not at e; exact .inl (h2 P hP e)
  · rw [h (fun t => t.D) rfl]; exact hl.rotation
  · rw [h (fun t => (t.B : ℤ)) rfl]
    have := hl.parity
    rw [← even_mod] at this
    rw [List.map_map] at this; exact this

theorem to_list {n : ℕ} {I : Finset (Finset Cell)} (hI : IsReps n I) {f : Finset Cell → Tup} (hf : Sel I f) :
    ∃ l, IsSelection n l ∧ value64 l = VV I f := by
  classical
  have ex : ∀ P, ∃ y : Dart × ℕ, P ∈ I → f P ≠ nul → IsOuterOpt P y.1 y.2 ∧ tupOf P y.1 y.2 = f P := by
    intro P
    by_cases hP : P ∈ I
    · rcases hf.mem P hP with h | ⟨a, k, ho, e⟩
      · exact ⟨default, fun _ h' => absurd h h'⟩
      · exact ⟨(a, k), fun _ _ => ⟨ho, e⟩⟩
    · exact ⟨default, fun h => absurd h hP⟩
  choose o ho using ex
  set J := I.filter fun P => f P ≠ nul with hJ
  set l : List (Finset Cell × Dart × ℕ) := J.toList.map fun P => (P, o P) with hl
  have hm : ∀ y ∈ l, y.1 ∈ I ∧ f y.1 = tE y ∧ IsOuterOpt y.1 y.2.1 y.2.2 := by
    intro y hy
    obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hy
    obtain ⟨p1, p2⟩ := mem_filter.mp (mem_toList.mp hP)
    have := ho P p1 p2
    exact ⟨p1, this.2.symm, this.1⟩
  have h : ∀ F : Tup → ℤ, F nul = 0 → ∑ P ∈ I, F (f P) = (l.map fun y => F (tE y)).sum := by
    intro F hF
    have e1 : ∑ P ∈ I, F (f P) = ∑ P ∈ J, F (f P) := by
      rw [hJ, sum_filter]; refine sum_congr rfl fun P _ => ?_
      split_ifs with h
      · rfl
      · push Not at h; rw [h, hF]
    rw [e1, ← sum_map_toList]; simp only [hl, List.map_map]
    congr 1; refine List.map_congr_left fun P hP => ?_
    have := hm (P, o P) (List.mem_map.mpr ⟨P, hP, rfl⟩)
    simp only [Function.comp]; rw [← this.2.1]
  refine ⟨l, ⟨fun y hy => ⟨hI.poly _ (hm y hy).1, (hm y hy).2.2⟩, ?_, ?_, ?_⟩, (VV_eq h).symm⟩
  · rw [hl, List.pairwise_map]
    refine (J.nodup_toList).imp_of_mem fun {P Q} hP hQ hne h => hne ?_
    exact hI.uniq P (mem_filter.mp (mem_toList.mp hP)).1 Q (mem_filter.mp (mem_toList.mp hQ)).1 h
  · rw [← hf.rot, h (fun t => t.D) rfl]; rfl
  · have := hf.par
    rw [h (fun t => (t.B : ℤ)) rfl] at this
    rw [← even_mod]
    rw [List.map_map]; exact this

/-- an optimal selection gives an optimal function -/
theorem exists_best {n : ℕ} {X : ℤ} {l : List (Finset Cell × Dart × ℕ)} (hX : IsFopt64 n X) (hl : IsSelection n l) (hv : value64 l = X) :
    ∃ (I : Finset (Finset Cell)) (f : Finset Cell → Tup), Best n I f ∧ (∀ y ∈ l, y.1 ∈ I ∧ f y.1 = tE y) ∧ (∀ P ∈ I, (∀ y ∈ l, y.1 ≠ P) → f P = nul) ∧
      (∀ F : Tup → ℤ, F nul = 0 → ∑ P ∈ I, F (f P) = (l.map fun y => F (tE y)).sum) := by
  obtain ⟨I, f, h1, h2, h3, h4⟩ := sum_reps hl
  refine ⟨I, f, ⟨h1, .of_list hl h2 h3 h4, fun f' hf' => ?_⟩, h2, h3, h4⟩
  obtain ⟨l', a, b⟩ := to_list h1 hf'
  rw [← b, VV_eq h4, hv]; exact hX.2 ⟨l', a, rfl⟩

/-! ### Exchange -/

/-- the quadratic term -/
def RR (s s' t t' : Tup) : ℤ := pT s' t' - pT s' t - pT s t' + pT s t

theorem VV_change {I C : Finset (Finset Cell)} (hC : C ⊆ I) {f f' : Finset Cell → Tup} (h : ∀ P ∈ I, P ∉ C → f' P = f P) :
    VV I f' = VV I f + 2 * ∑ P ∈ C, (gW I f (f' P) - gW I f (f P)) + ∑ P ∈ C, ∑ Q ∈ C, RR (f P) (f' P) (f Q) (f' Q) + 8 * ∑ P ∈ C, ((f' P).d - (f P).d) := by
  have e1 : ∑ P ∈ C, (gW I f (f' P) - gW I f (f P)) = ∑ P ∈ I, (gW I f (f' P) - gW I f (f P)) :=
    sum_subset hC fun P hP hP' => by rw [h P hP hP', sub_self]
  have e2 : ∑ P ∈ C, ((f' P).d - (f P).d) = ∑ P ∈ I, ((f' P).d - (f P).d) := sum_subset hC fun P hP hP' => by rw [h P hP hP', sub_self]
  have e3 : ∑ P ∈ C, ∑ Q ∈ C, RR (f P) (f' P) (f Q) (f' Q) = ∑ P ∈ I, ∑ Q ∈ I, RR (f P) (f' P) (f Q) (f' Q) := by
    rw [← sum_subset hC fun P hP hP' => sum_eq_zero fun Q _ => by rw [h P hP hP']; unfold RR; ring]
    exact sum_congr rfl fun P _ => sum_subset hC fun Q hQ hQ' => by rw [h Q hQ hQ']; unfold RR; ring
  rw [e1, e2, e3]
  unfold VV RR gW
  simp only [sum_add_distrib, sum_sub_distrib]
  have e4 : ∑ P ∈ I, ∑ Q ∈ I, pT (f P) (f' Q) = ∑ P ∈ I, ∑ Q ∈ I, pT (f' P) (f Q) := by
    rw [sum_comm]; exact sum_congr rfl fun P _ => sum_congr rfl fun Q _ => pT_comm _ _
  rw [e4]; ring

/-- **exchange inequality** -/
theorem Best.exch {n : ℕ} {I C : Finset (Finset Cell)} {f : Finset Cell → Tup} (hB : Best n I f) (hC : C ⊆ I) (e : Finset Cell → Tup) (he : ∀ P ∈ C, e P ∈ Op P)
    (hD : ∑ P ∈ C, ((e P).D - (f P).D) = 0) (hP : Even (∑ P ∈ C, (((e P).B : ℤ) - (f P).B))) :
    2 * ∑ P ∈ C, (gW I f (e P) - gW I f (f P)) + ∑ P ∈ C, ∑ Q ∈ C, RR (f P) (e P) (f Q) (e Q) + 8 * ∑ P ∈ C, ((e P).d - (f P).d) ≤ 0 := by
  classical
  set f' : Finset Cell → Tup := fun P => if P ∈ C then e P else f P with hf'
  have a1 : ∀ P ∈ C, f' P = e P := fun P h => by simp [hf', h]
  have a2 : ∀ P ∈ I, P ∉ C → f' P = f P := fun P _ h => by simp [hf', h]
  have sp : ∀ F : Tup → ℤ, ∑ P ∈ I, F (f' P) = ∑ P ∈ I, F (f P) + ∑ P ∈ C, (F (e P) - F (f P)) := by
    intro F
    have : ∑ P ∈ C, (F (e P) - F (f P)) = ∑ P ∈ I, (F (f' P) - F (f P)) := by
      rw [← sum_subset hC fun P hP hP' => by rw [a2 P hP hP', sub_self]]
      exact sum_congr rfl fun P hP => by rw [a1 P hP]
    rw [this, sum_sub_distrib]; ring
  have hs : Sel I f' := by
    refine ⟨fun P h => ?_, ?_, ?_⟩
    · by_cases hc : P ∈ C
      · rw [a1 P hc]; exact he P hc
      · rw [a2 P h hc]; exact hB.sel.mem P h
    · rw [sp (fun t => t.D), hD, hB.sel.rot]; rfl
    · rw [sp (fun t => (t.B : ℤ))]; exact hB.sel.par.add hP
  have m := hB.max f' hs
  rw [VV_change hC a2] at m
  have r1 : ∑ P ∈ C, (gW I f (f' P) - gW I f (f P)) = ∑ P ∈ C, (gW I f (e P) - gW I f (f P)) := sum_congr rfl fun P h => by rw [a1 P h]
  have r2 : ∑ P ∈ C, ((f' P).d - (f P).d) = ∑ P ∈ C, ((e P).d - (f P).d) := sum_congr rfl fun P h => by rw [a1 P h]
  have r3 : ∑ P ∈ C, ∑ Q ∈ C, RR (f P) (f' P) (f Q) (f' Q) = ∑ P ∈ C, ∑ Q ∈ C, RR (f P) (e P) (f Q) (e Q) :=
    sum_congr rfl fun P h => sum_congr rfl fun Q h' => by rw [a1 P h, a1 Q h']
  rw [r1, r2, r3] at m; linarith

/-! ### Properties of the data -/

structure Shape (n : ℕ) (t : Tup) : Prop where
  ca : t.c ≤ t.a
  size : t.a + t.c ≤ 2 * n
  rot : |t.D| ≤ 4 * n + 1
  par : t.a % 2 = t.c % 2
  B : t.B ≤ 1
  hi : t.d ≤ (n : ℤ) ^ 2
  lo : -((n : ℤ) ^ 2 + 2 * ((n : ℤ) + 1) ^ 2) ≤ t.d

theorem opts_shape {n : ℕ} {P : Finset Cell} (hP : IsPolyomino n P) {t : Tup} (ht : t ∈ Opts P) : Shape n t ∧ 0 < t.a := by
  obtain ⟨a, k, ho, rfl⟩ := ht
  obtain ⟨h1, h2⟩ := tup_ac P a k
  obtain ⟨s1, s2⟩ := opt_size hP ho
  have s3 := cC_le_cA (optV P a k)
  obtain ⟨d1, d2⟩ := correction_bounds n P a k hP ho
  refine ⟨⟨by omega, by omega, opt_D hP ho, ?_, by have : (tupOf P a k).B = (optB P a k).natAbs % 2 := rfl; omega, d1, d2⟩, by omega⟩
  have q : (optV P a k).1 % 2 = (optV P a k).2 % 2 := by
    have F : ∀ g h : Fin 4, h = g ∨ h = g + 2 ∨ h = g + 1 ∨ h = g + 3 := by decide
    rcases F a.2 (It P a k).2 with h | h | h | h
    · have p := parity_pure P a k ho.1.pos (.inl h); have p1 := p.1; have p2 := p.2.1; rw [Int.even_iff] at p1 p2; omega
    · have p := parity_pure P a k ho.1.pos (.inr h); have p1 := p.1; have p2 := p.2.1; rw [Int.even_iff] at p1 p2; omega
    · have p := parity_mixed P a k ho.1.pos (.inl h); have p1 := p.1; have p2 := p.2.1; rw [Int.odd_iff] at p1 p2; omega
    · have p := parity_mixed P a k ho.1.pos (.inr h); have p1 := p.1; have p2 := p.2.1; rw [Int.odd_iff] at p1 p2; omega
  have a1 := abs_cases (optV P a k).1; have a2 := abs_cases (optV P a k).2
  have : cA (optV P a k) % 2 = cC (optV P a k) % 2 := by unfold cA cC; omega
  omega

theorem op_shape {n : ℕ} {P : Finset Cell} (hP : IsPolyomino n P) {t : Tup} (ht : t ∈ Op P) : Shape n t := by
  rcases ht with rfl | h
  · refine ⟨le_rfl, by simp [nul], ?_, rfl, by simp [nul], ?_, ?_⟩ <;> simp only [nul] <;> try positivity
    have : (0 : ℤ) ≤ (n : ℤ) ^ 2 + 2 * ((n : ℤ) + 1) ^ 2 := by positivity
    omega
  · exact (opts_shape hP h).1

theorem opts_sib {P : Finset Cell} (hP : Connected Adj4 P) {t : Tup} (ht : t ∈ Opts P) : ∃ t' ∈ Opts P, t'.a = t.a ∧ t'.c = t.c ∧ t'.D = -t.D ∧ t'.B = t.B := by
  obtain ⟨a, k, ho, rfl⟩ := ht
  obtain ⟨k', o', _, v, D, B, _⟩ := sibling P a k hP ho
  have h1 := tup_ac P a k; have h2 := tup_ac P (It P a k) k'
  have n : cA (-optV P a k) = cA (optV P a k) ∧ cC (-optV P a k) = cC (optV P a k) := by simp [cA, cC]
  rw [v, n.1, n.2] at h2
  refine ⟨_, ⟨_, k', o', rfl⟩, by omega, by omega, D, ?_⟩
  have b1 : (tupOf P a k).B = (optB P a k).natAbs % 2 := rfl
  have b2 : (tupOf P (It P a k) k').B = (optB P (It P a k) k').natAbs % 2 := rfl
  rw [Int.even_iff] at B; omega

theorem op_sib {P : Finset Cell} (hP : Connected Adj4 P) {t : Tup} (ht : t ∈ Op P) : ∃ t' ∈ Op P, t'.a = t.a ∧ t'.c = t.c ∧ t'.D = -t.D ∧ t'.B = t.B := by
  rcases ht with rfl | h
  · exact ⟨nul, .inl rfl, rfl, rfl, rfl, rfl⟩
  · obtain ⟨t', h1, h2⟩ := opts_sib hP h; exact ⟨t', .inr h1, h2⟩

end Fences.GE

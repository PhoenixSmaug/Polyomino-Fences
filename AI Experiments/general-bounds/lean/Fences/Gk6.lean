import Fences.Gk5
import Fences.Ge1

/-!
# Clean pieces, part 6: how many pieces of a family are congruent, and how many pieces of a good selection are clean
-/

namespace Fences
open Finset

/-- in a piece in standard position, only `s` and `t` have the displacement `(a-1, c)` (up to symmetry) -/
theorem Std.ends {a c : ℕ} {Q : Finset Cell} (h : Std a c Q) (ha : 3 ≤ a) (hca : c < a) {p q : Cell} (hp : p ∈ Q) (hq : q ∈ Q) (x y z : Bool)
    (he : q - p = sym x y z ((a : ℤ) - 1, (c : ℤ))) : (p = (0, 0) ∧ q = ((a : ℤ) - 1, (c : ℤ))) ∨ (p = ((a : ℤ) - 1, (c : ℤ)) ∧ q = (0, 0)) := by
  have a1 := h.col _ hp; have a2 := h.col0 _ hp; have a3 := h.col1 _ hp
  have b1 := h.col _ hq; have b2 := h.col0 _ hq; have b3 := h.col1 _ hq
  have c1 := fun hh => h.far hh _ hp _ hq
  have c1' := fun hh => h.far hh _ hq _ hp
  obtain ⟨p1, p2⟩ := p; obtain ⟨q1, q2⟩ := q
  have e1 : q1 - p1 = (sym x y z ((a : ℤ) - 1, (c : ℤ))).1 := congrArg Prod.fst he
  have e2 : q2 - p2 = (sym x y z ((a : ℤ) - 1, (c : ℤ))).2 := congrArg Prod.snd he
  simp only at a1 a2 a3 b1 b2 b3 c1 c1'
  have key : q1 - p1 = a - 1 ∨ q1 - p1 = -(a - 1) := by
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt hca) with hcc | hcc
    · have c1 := c1 hcc; have c1' := c1' hcc
      cases x <;> cases y <;> cases z <;> simp [sym] at e1 e2 <;> omega
    · cases x <;> cases y <;> cases z <;> simp [sym] at e1 e2 <;> omega
  simp only [Prod.mk.injEq]
  rcases key with k | k
  · left; have := a2 (by omega); have := b3 (by omega); omega
  · right; have := a3 (by omega); have := b2 (by omega); omega

theorem sym_zero (x y z : Bool) : sym x y z (0, 0) = (0, 0) := by cases x <;> cases y <;> cases z <;> simp [sym]

/-- the possible images -/
def imS (a c : ℕ) (Q : Finset Cell) (s : Bool × Bool × Bool) : Finset Cell :=
  Q.image fun p => sym s.1 s.2.1 s.2.2 p + if sym s.1 s.2.1 s.2.2 ((a : ℤ) - 1, (c : ℤ)) = ((a : ℤ) - 1, (c : ℤ)) then 0 else ((a : ℤ) - 1, (c : ℤ))

theorem fiber {a c : ℕ} {Q Q' : Finset Cell} (h : Std a c Q) (h' : Std a c Q') (ha : 3 ≤ a) (hca : c < a) (hc : Congruent Q Q') :
    ∃ s : Bool × Bool × Bool, (sym s.1 s.2.1 s.2.2 ((a : ℤ) - 1, (c : ℤ)) = ((a : ℤ) - 1, (c : ℤ)) ∨ sym s.1 s.2.1 s.2.2 ((a : ℤ) - 1, (c : ℤ)) = -((a : ℤ) - 1, (c : ℤ))) ∧
      Q' = imS a c Q s := by
  obtain ⟨x, y, z, t, rfl⟩ := hc
  have m1 := mem_image_of_mem (fun p => sym x y z p + t) h.s
  have m2 := mem_image_of_mem (fun p => sym x y z p + t) h.t
  simp only [sym_zero] at m1
  refine ⟨(x, y, z), ?_⟩
  rcases h'.ends ha hca m1 m2 x y z (by simp) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have e : t = 0 := by simpa using h1
    subst e
    rw [add_zero] at h2
    exact ⟨.inl h2, by unfold imS; simp only [h2, ite_true]⟩
  · have e : t = ((a : ℤ) - 1, (c : ℤ)) := by rw [← h1]; exact (zero_add t).symm
    subst e
    have h3 : sym x y z ((a : ℤ) - 1, (c : ℤ)) = -((a : ℤ) - 1, (c : ℤ)) := by
      rw [eq_neg_iff_add_eq_zero]; exact h2
    refine ⟨.inr h3, ?_⟩
    unfold imS; simp only [h3]
    rw [ite_eq_right]
    intro hh; have := congrArg Prod.fst hh; simp at this; omega

open Classical in
theorem fiber_card {a c κ : ℕ} (ha : 3 ≤ a) (hca : c < a) (hκ : κ = 4 ∨ κ = 2 ∧ 0 < c ∧ c + 2 ≤ a) {F : Finset (Finset Cell)} (hF : ∀ Q ∈ F, Std a c Q) :
    ∀ Q ∈ F, (F.filter fun Q' => Congruent Q Q').card ≤ κ := by
  intro Q hQ
  let σ : Finset (Bool × Bool × Bool) := univ.filter fun s => sym s.1 s.2.1 s.2.2 ((a : ℤ) - 1, (c : ℤ)) = ((a : ℤ) - 1, (c : ℤ)) ∨
    sym s.1 s.2.1 s.2.2 ((a : ℤ) - 1, (c : ℤ)) = -((a : ℤ) - 1, (c : ℤ))
  have h1 : (F.filter fun Q' => Congruent Q Q') ⊆ σ.image (imS a c Q) := by
    intro Q' hQ'
    obtain ⟨h1, h2⟩ := mem_filter.mp hQ'
    obtain ⟨s, h3, h4⟩ := fiber (hF Q hQ) (hF Q' h1) ha hca h2
    exact mem_image.mpr ⟨s, mem_filter.mpr ⟨mem_univ _, h3⟩, h4.symm⟩
  refine (card_le_card h1).trans (card_image_le.trans ?_)
  have hσ : ∀ s ∈ σ, (s = (false, false, false) ∨ s = (false, true, true)) ∨ (c = 0 ∧ (s = (false, true, false) ∨ s = (false, false, true))) ∨
      (c + 1 = a ∧ (s = (true, false, false) ∨ s = (true, true, true))) := by
    rintro ⟨x, y, z⟩ hs
    have := (mem_filter.mp hs).2
    cases x <;> cases y <;> cases z <;> simp [sym] at this ⊢ <;> omega
  rcases hκ with rfl | ⟨rfl, h2, h3⟩
  · by_cases hc : c = 0
    · refine (card_le_card (t := {(false, false, false), (false, true, true), (false, true, false), (false, false, true)}) fun s hs => ?_).trans (by decide)
      have := hσ s hs; simp only [mem_insert, mem_singleton]
      rcases this with h | h | h
      · tauto
      · tauto
      · omega
    · refine (card_le_card (t := {(false, false, false), (false, true, true), (true, false, false), (true, true, true)}) fun s hs => ?_).trans (by decide)
      have := hσ s hs; simp only [mem_insert, mem_singleton]
      rcases this with h | h | h
      · tauto
      · omega
      · tauto
  · refine (card_le_card (t := {(false, false, false), (false, true, true)}) fun s hs => ?_).trans (by decide)
    have := hσ s hs; simp only [mem_insert, mem_singleton]
    rcases this with h | h | h
    · tauto
    · omega
    · omega

/-! ### Clean pieces of a good selection -/

/-- a good piece with a class different from the diagonal and from the second class has `D = 0` -/
theorem IsGood.typeE {n : ℕ} {l : List (Finset Cell × Dart × ℕ)} {X : Finset Cell} (hG : IsGood n l X) {y : Finset Cell × Dart × ℕ} (hy : y ∈ l)
    (h1 : cA (optV y.1 y.2.1 y.2.2) ≠ cC (optV y.1 y.2.1 y.2.2)) (h2 : cls (optV y.1 y.2.1 y.2.2) ≠ ((n : ℤ) + 1, (n : ℤ) - 1)) : TypeE y.1 y.2.1 y.2.2 := by
  rcases hG.type y hy with h | h
  · exact h
  · rcases h.2.2.2 with h | h
    · exact absurd h h1
    · exact absurd h h2

open Classical in
theorem clean_count {n κ : ℕ} {l : List (Finset Cell × Dart × ℕ)} {X : Finset Cell} (hG : IsGood n l X) {V : Vec} {F : Finset (Finset Cell)}
    (h1 : ∀ Q ∈ F, IsPolyomino n Q ∧ Clean n (vecs l) V Q) (h2 : ∀ Q ∈ F, (F.filter fun Q' => Congruent Q Q').card ≤ κ) :
    F.card ≤ κ * (cnt l V (fun z => IsCleanOpt n (vecs l) z.1 z.2.1 z.2.2) + 1) := by
  set I : Finset (Finset Cell) := (l.map Prod.fst).toFinset with hI
  have k1 : ∀ Q ∈ F, ∃ P ∈ I, Congruent P Q := by
    intro Q hQ
    obtain ⟨y, hy, h⟩ := hG.all Q (h1 Q hQ).1
    exact ⟨y.1, by rw [hI, List.mem_toFinset]; exact List.mem_map_of_mem hy, h.symm⟩
  have k2 : ∀ P ∈ I, (F.filter fun Q => Congruent P Q).card ≤ κ := by
    intro P _
    rcases (F.filter fun Q => Congruent P Q).eq_empty_or_nonempty with h | ⟨Q, hQ⟩
    · rw [h]; simp
    · obtain ⟨m1, m2⟩ := mem_filter.mp hQ
      refine (card_le_card fun Q' hQ' => ?_).trans (h2 Q m1)
      obtain ⟨m3, m4⟩ := mem_filter.mp hQ'
      exact mem_filter.mpr ⟨m3, m2.symm.trans m4⟩
  refine (card_le_classes k1 k2).trans (Nat.mul_le_mul_left κ ?_)
  have k3 : (I.filter fun P => ∃ Q ∈ F, Congruent P Q) ⊆
      insert X ((l.filter fun y => cls (optV y.1 y.2.1 y.2.2) = V ∧ IsCleanOpt n (vecs l) y.1 y.2.1 y.2.2).map Prod.fst).toFinset := by
    intro P hP
    obtain ⟨m1, Q, hQ, m2⟩ := mem_filter.mp hP
    rw [mem_insert]
    by_cases hX : P = X
    · exact .inl hX
    right
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp m1)
    obtain ⟨o1, o2⟩ := hG.sel.options y hy
    have := ((h1 Q hQ).2.congr m2.symm).of_def o1.2 o2 (hG.small y hy hX)
    exact List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_filter.mpr ⟨hy, by simpa using this⟩))
  refine (card_le_card k3).trans ((card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1))
  refine (List.toFinset_card_le _).trans ?_
  rw [List.length_map, cnt, List.countP_eq_length_filter]

/-- the clean pieces for one family -/
theorem IsGood.supply {n κ a c : ℕ} {l : List (Finset Cell × Dart × ℕ)} {X : Finset Cell} (hG : IsGood n l X) (hn : 50 ≤ n) (ha : 3 ≤ a) (hca : c < a)
    (hs : c * ((n + 1) / 2) < a * ((n - 1) / 2)) (hflat : c + 1 = a → ∃ b : ℕ, 0 < b ∧ 36 * n ^ 2 < 4 * b * (vecs l).countP fun v => cls v = (2 * (b : ℤ), 0))
    {F : Finset (Finset Cell)} (h1 : ∀ Q ∈ F, Std a c Q ∧ IsPolyomino n Q) (hκ : κ = 4 ∨ κ = 2 ∧ 0 < c ∧ c + 2 ≤ a) :
    F.card ≤ κ * (cnt l (2 * (a : ℤ), 2 * (c : ℤ)) (fun z => IsCleanOpt n (vecs l) z.1 z.2.1 z.2.2) + 1) :=
  clean_count hG (fun Q hQ => ⟨(h1 Q hQ).2, (h1 Q hQ).1.clean hn ha hca hG.steep hs hflat⟩) (fiber_card ha hca hκ fun Q hQ => (h1 Q hQ).1)

end Fences

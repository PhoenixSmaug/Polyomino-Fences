import Fences.Gl1

/-!
# The pocket between two pieces of small diameter (improved Lemma 11.5)
-/

namespace Fences
open Finset

/-- from a hole one meets the set in every direction, also diagonally -/
theorem hole_ray {X : Finset Cell} {c : Cell} (hc : c ∈ holes X) {e : Cell} (h1 : |e.1| ≤ 1) (h2 : |e.2| ≤ 1) (h0 : e ≠ 0) :
    ∃ j : ℕ, 1 ≤ j ∧ (c.1 + j * e.1, c.2 + j * e.2) ∈ X := by
  by_contra hcon; push Not at hcon
  have key : ∀ i : ℕ, (c.1 + i * e.1, c.2 + i * e.2) ∈ holes X := by
    intro i
    induction i with
    | zero => simpa using hc
    | succ i ih =>
      refine hole_step ih ⟨fun h => h0 ?_, ?_, ?_⟩ (hcon (i + 1) (by omega))
      · rw [Prod.mk.injEq] at h; push_cast at h
        exact Prod.ext (by show e.1 = 0; linarith [h.1]) (by show e.2 = 0; linarith [h.2])
      · push_cast; rw [abs_sub_comm]; convert h1 using 2; ring
      · push_cast; rw [abs_sub_comm]; convert h2 using 2; ring
  have hinj : Function.Injective fun i : ℕ => ((c.1 + i * e.1, c.2 + i * e.2) : Cell) := by
    intro i j hij
    rw [Prod.mk.injEq] at hij
    have : e.1 ≠ 0 ∨ e.2 ≠ 0 := by
      by_contra h; push Not at h; exact h0 (Prod.ext h.1 h.2)
    rcases this with h | h
    · exact_mod_cast mul_right_cancel₀ h (add_left_cancel hij.1)
    · exact_mod_cast mul_right_cancel₀ h (add_left_cancel hij.2)
  exact Set.infinite_of_injective_forall_mem hinj key (holes_finite X)

/-- the range of a linear function on the outer edges of two pieces with a common edge -/
theorem two_range {P Q : Finset Cell} {e : Dart} {r r' : ℤ} (he : OuterBd P e) (he' : OuterBd Q (rev e)) (u : Vec) (hu : |u.1| = 1 ∧ |u.2| = 1)
    (h : ∀ d d', OuterBd P d → OuterBd P d' → |(mid d - mid d').1| + |(mid d - mid d').2| ≤ r)
    (h' : ∀ d d', OuterBd Q d → OuterBd Q d' → |(mid d - mid d').1| + |(mid d - mid d').2| ≤ r') :
    ∃ lo hi : ℤ, hi - lo ≤ r + r' ∧ ∀ d, (rc d ∈ P ∪ Q ∨ lc d ∈ P ∪ Q) → lo ≤ dot u (mid d) ∧ dot u (mid d) ≤ hi := by
  have one : ∀ (X : Finset Cell) (b : Dart) (s : ℤ), OuterBd X b → (∀ d d', OuterBd X d → OuterBd X d' → |(mid d - mid d').1| + |(mid d - mid d').2| ≤ s) →
      ∃ lo hi : ℤ, hi - lo ≤ s ∧ lo ≤ dot u (mid b) ∧ dot u (mid b) ≤ hi ∧ ∀ d, (rc d ∈ X ∨ lc d ∈ X) → lo ≤ dot u (mid d) ∧ dot u (mid d) ≤ hi := by
    intro X b s hb hs
    obtain ⟨x, hx, hmax⟩ := (outS X).exists_max_image (fun d => dot u (mid d)) ⟨b, mem_outS.mpr hb⟩
    obtain ⟨y, hy, hmin⟩ := (outS X).exists_min_image (fun d => dot u (mid d)) ⟨b, mem_outS.mpr hb⟩
    refine ⟨dot u (mid y), dot u (mid x), ?_, hmin b (mem_outS.mpr hb), hmax b (mem_outS.mpr hb), fun d hd => ⟨?_, ?_⟩⟩
    · refine le_trans ?_ (hs x y (mem_outS.mp hx) (mem_outS.mp hy))
      rw [← dot_sub']; unfold dot
      refine (add_le_add (le_abs_self _) (le_abs_self _)).trans ?_
      rw [abs_mul, abs_mul, hu.1, hu.2, one_mul, one_mul]
    · obtain ⟨z, hz, hle⟩ := exists_outer_max (-u) hd
      rw [dot_neg', dot_neg'] at hle
      have := hmin z (mem_outS.mpr hz); linarith
    · obtain ⟨z, hz, hle⟩ := exists_outer_max u hd
      exact hle.trans (hmax z (mem_outS.mpr hz))
  obtain ⟨l1, h1, a1, a2, a3, a4⟩ := one P e r he h
  obtain ⟨l2, h2, b1, b2, b3, b4⟩ := one Q (rev e) r' he' h'
  rw [mid_rev] at b2 b3
  refine ⟨min l1 l2, max h1 h2, by omega, fun d hd => ?_⟩
  have : (rc d ∈ P ∨ lc d ∈ P) ∨ (rc d ∈ Q ∨ lc d ∈ Q) := by simp only [mem_union] at hd; tauto
  rcases this with h | h
  · have := a4 d h; omega
  · have := b4 d h; omega

theorem pocket_diamond : PocketDiamondStatement := by
  classical
  intro P Q e r r' he he' h h'
  obtain ⟨l1, h1, a1, a2⟩ := two_range he he' (1, 1) (by simp) h h'
  obtain ⟨l2, h2, b1, b2⟩ := two_range he he' (1, -1) (by simp) h h'
  -- the coordinates of a cell in the pocket
  have key : ∀ c ∈ pocket P Q, l1 + 3 ≤ 2 * (c.1 + c.2) ∧ 2 * (c.1 + c.2) ≤ h1 - 7 ∧ l2 + 5 ≤ 2 * (c.1 - c.2) ∧ 2 * (c.1 - c.2) ≤ h2 - 5 := by
    intro c hc
    have hc := hc.1
    have m : ∀ (x : Cell) (g : Fin 4), x ∈ P ∪ Q → (rc (rdart x g) ∈ P ∪ Q ∨ lc (rdart x g) ∈ P ∪ Q) := fun x g hx => .inl (by rw [rc_rdart]; exact hx)
    have md : ∀ (x : Cell) (g : Fin 4), mid (rdart x g) = ce x + dir (g + 1) := fun x g => by rw [mid_eq, rc_rdart]; unfold nrm; rw [rdart_dir]
    obtain ⟨i, i1, i2⟩ := hole_ray hc (e := (1, 1)) (by simp) (by simp) (by simp)
    obtain ⟨j, j1, j2⟩ := hole_ray hc (e := (-1, -1)) (by simp) (by simp) (by simp)
    obtain ⟨k, k1, k2⟩ := hole_ray hc (e := (1, -1)) (by simp) (by simp) (by simp)
    obtain ⟨l, l1', l2'⟩ := hole_ray hc (e := (-1, 1)) (by simp) (by simp) (by simp)
    have q1 := (a2 _ (m _ 0 i2)).2; have q2 := (a2 _ (m _ 2 j2)).1
    have q3 := (b2 _ (m _ 3 k2)).2; have q4 := (b2 _ (m _ 0 l2')).1
    rw [md] at q1 q2 q3 q4
    simp [dot, ce, dir] at q1 q2 q3 q4
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  rw [Set.ncard_eq_toFinset_card _ (pocket_finite P Q)]
  set S := (pocket_finite P Q).toFinset with hS
  have hmem : ∀ c, c ∈ S → c ∈ pocket P Q := fun c hc => (Set.Finite.mem_toFinset _).mp hc
  set K : ℤ := (r + r' - 10) / 2 with hK
  rcases S.eq_empty_or_nonempty with h0 | ⟨c0, h0⟩
  · rw [h0]; simp; positivity
  have hK0 : 0 ≤ K := by have := key c0 (hmem c0 h0); omega
  have hcard : S.card ≤ (Icc (0 : ℤ) K ×ˢ Icc (0 : ℤ) (K / 2)).card := by
    refine card_le_card_of_injOn (fun c => (c.1 + c.2 - (l1 + 4) / 2, (c.1 - c.2 - (l2 + 6) / 2) / 2)) ?_ ?_
    · intro c hc
      have := key c (hmem c hc)
      simp only [coe_product, coe_Icc, Set.mem_prod, Set.mem_Icc]; omega
    · intro c hc d hd hcd
      rw [Prod.mk.injEq] at hcd
      exact Prod.ext (by omega) (by omega)
  rw [card_product, Int.card_Icc, Int.card_Icc] at hcard
  have : (S.card : ℤ) ≤ (K + 1) * (K / 2 + 1) := by
    calc (S.card : ℤ) ≤ (((K + 1 - 0).toNat * (K / 2 + 1 - 0).toNat : ℕ) : ℤ) := by exact_mod_cast hcard
      _ = (K + 1) * (K / 2 + 1) := by push_cast; rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]; ring
  have h3 : 2 * (K / 2 + 1) ≤ K + 2 := by omega
  have h4 : 2 * K + 10 ≤ r + r' := by omega
  nlinarith

end Fences

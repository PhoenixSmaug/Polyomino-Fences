import Fences.Gl13
import Fences.Gl2

/-!
# PocketSumStatement, part 2: two consecutive pieces
-/

namespace Fences
open Finset Win

/-- two disjoint pieces, the outgoing edge of the first is the incoming edge of the second one -/
structure Pr (n : ℕ) (P Q : Finset Cell) (a a' : Dart) (k k' : ℕ) : Prop where
  hP : IsPolyomino n P
  hQ : IsPolyomino n Q
  dis : Disjoint P Q
  ho : IsOuterOpt P a k
  ho' : IsOuterOpt Q a' k'
  link : rev (It P a k) = a'

section
variable {n : ℕ} {P Q : Finset Cell} {a a' : Dart} {k k' : ℕ}

theorem Pr.outer (h : Pr n P Q a a' k k') {e : Dart} (h1 : rc e ∈ P) (h2 : lc e ∈ Q) : OuterBd P e ∧ OuterBd Q (rev e) := by
  have b := outer_It h.ho.2 k
  have b' := h.ho'.2
  rw [← h.link] at b'
  have c1 : lc (It P a k) ∈ Q := by have := b'.1.1; rwa [rc_rev] at this
  have c2 : lc (rev (It P a k)) ∈ P := by rw [lc_rev]; exact b.1.1
  refine ⟨⟨⟨h1, fun h3 => disjoint_left.mp h.dis h3 h2⟩, not_hole h.hQ.2 h.dis c1 b.2 _ h2⟩, ⟨⟨by rwa [rc_rev], fun h3 => ?_⟩, ?_⟩⟩
  · rw [lc_rev] at h3; exact disjoint_left.mp h.dis h1 h3
  · rw [lc_rev]; exact not_hole h.hP.2 h.dis.symm c2 b'.2 _ h1

/-- no second contact next to a clean piece -/
theorem Pr.no_contact (h : Pr n P Q a a' k k') {L : List Vec} {u : Vec} (hu : Supp L u) (h1 : GG L (optV P a k) ≤ dot u (optV P a k)) (h2 : GG L (optV Q a' k') ≤ dot u (optV Q a' k'))
    (hd : DefLe L P a k (36 * (n : ℤ) ^ 2)) (hd' : DefLe L Q a' k' (36 * (n : ℤ) ^ 2)) (g : 36 * (n : ℤ) ^ 2 < GG L (optV P a k)) (g' : 36 * (n : ℤ) ^ 2 < GG L (optV Q a' k'))
    (hc : IsCleanOpt n L P a k ∨ IsCleanOpt n L Q a' k') : ∀ e, rc e ∈ P → lc e ∈ Q → e = It P a k := by
  intro e e1 e2
  by_contra hne
  obtain ⟨o1, o2⟩ := h.outer e1 e2
  have hs : 0 ≤ 36 * (n : ℤ) ^ 2 := by positivity
  have s1 := (separation L P a k u _ 0 h.hP.2 h.ho hd hs hu (by linarith) e (.inl e1)).1
  have s2 := (separation L Q a' k' u _ 0 h.hQ.2 h.ho' hd' hs hu (by linarith) e (.inr e2)).2
  have hm : mid a' = mid (It P a k) := by rw [← h.link, mid_rev]
  rw [hm] at s2
  rcases hc with hc | hc
  · by_cases ha : e = a
    · subst ha
      have : dot u (mid e - mid (It P e k)) = - dot u (optV P e k) := by simp only [optV, dot_sub']; ring
      linarith
    · have := (hc e o1 ha hne).1
      have k1 := hu (mid e - mid a)
      have : dot u (mid e - mid (It P a k)) = dot u (mid e - mid a) - dot u (optV P a k) := by simp only [optV, dot_sub']; ring
      linarith
  · have hr : rev e ≠ a' := fun h3 => hne (by rw [← rev_rev e, h3, ← h.link, rev_rev])
    by_cases hb : rev e = It Q a' k'
    · have : dot u (mid e - mid (It P a k)) = dot u (optV Q a' k') := by simp only [optV]; rw [← hb, mid_rev, hm]
      linarith
    · have := (hc (rev e) o2 hr hb).2
      rw [mid_rev] at this
      have k1 := hu (mid (It Q a' k') - mid e)
      have : dot u (mid e - mid (It P a k)) = dot u (optV Q a' k') - dot u (mid (It Q a' k') - mid e) := by simp only [optV, dot_sub', hm]; ring
      linarith

/-- the edges of a piece with a diagonal class -/
theorem diag_dist {L : List Vec} (hP : IsPolyomino n P) (_ho : IsOuterOpt P a k) (hd : DefLe L P a k (36 * (n : ℤ) ^ 2)) (hT : 36 * (n : ℤ) ^ 2 < T2 L)
    (hc : cA (optV P a k) = cC (optV P a k)) : ∀ d d', OuterBd P d → OuterBd P d' → |(mid d - mid d').1| + |(mid d - mid d').2| ≤ 2 * cA (optV P a k) := by
  intro d d' h h'
  have h0 := cA_nonneg (optV P a k)
  by_cases hne : d' = d
  · subst hne; simp; exact h0
  obtain ⟨k', o, e⟩ := outer_opt_exists hP.2 h' h hne
  have h1 := hd d' k' o
  have hv : optV P d' k' = mid d - mid d' := by unfold optV; rw [e]
  rw [hv] at h1
  have h2 := GG_lower L (mid d - mid d')
  rw [cA_add_cC] at h2
  have h3 : GG L (optV P a k) = 2 * cA (optV P a k) * T2 L := by
    clear * - hc h0
    generalize optV P a k = v at *
    induction L with
    | nil => simp [GG, T2]
    | cons w L ih =>
      rw [GG_cons, ih]; simp only [T2, List.map_cons, List.sum_cons]
      have : phi v w = 2 * cA v * cA w := by
        unfold phi; rw [← hc, max_eq_right]
        · ring
        · have := mul_le_mul_of_nonneg_left (cC_le_cA w) h0; linarith
      rw [this]; ring
  by_contra hcon
  have h4 : (2 * cA (optV P a k) + 1) * T2 L ≤ (|(mid d - mid d').1| + |(mid d - mid d').2|) * T2 L :=
    mul_le_mul_of_nonneg_right (by omega) (le_trans (by positivity) hT.le)
  linarith

theorem Pr.diag (h : Pr n P Q a a' k k') {L : List Vec} (hd : DefLe L P a k (36 * (n : ℤ) ^ 2)) (hd' : DefLe L Q a' k' (36 * (n : ℤ) ^ 2)) (hT : 36 * (n : ℤ) ^ 2 < T2 L)
    (hc : cA (optV P a k) = cC (optV P a k)) (hc' : cA (optV Q a' k') = cC (optV Q a' k')) :
    ((pocket P Q).ncard : ℤ) ≤ cA (optV P a k) ^ 2 + cA (optV Q a' k') ^ 2 := by
  have := pocket_diamond P Q (It P a k) _ _ (outer_It h.ho.2 k) (by rw [h.link]; exact h.ho'.2) (diag_dist h.hP h.ho hd hT hc) (diag_dist h.hQ h.ho' hd' hT hc')
  nlinarith [sq_nonneg (cA (optV P a k) - cA (optV Q a' k'))]
end

/-! ### Changes between pure and other vectors -/

def chg : Bool → List ℕ → ℕ
  | _, [] => 0
  | s, x :: l => (if s = decide (x = 1) then 0 else 1) + chg (decide (x = 1)) l
def lst : Bool → List ℕ → Bool
  | s, [] => s
  | _, x :: l => lst (decide (x = 1)) l

theorem chg_append (s : Bool) (l m : List ℕ) : chg s (l ++ m) = chg s l + chg (lst s l) m := by
  induction l generalizing s with
  | nil => simp [chg, lst]
  | cons x l ih => simp only [List.cons_append, chg, lst, ih]; ring
theorem lst_append (s : Bool) (l m : List ℕ) : lst s (l ++ m) = lst (lst s l) m := by
  induction l generalizing s with
  | nil => rfl
  | cons x l ih => simp only [List.cons_append, lst, ih]

theorem chg_sorted (l : List ℕ) (h : l.Pairwise (· ≤ ·)) : chg false l ≤ 2 := by
  have key : ∀ l : List ℕ, l.Pairwise (· ≤ ·) → ∀ k, (∀ x ∈ l, k ≤ x) → chg (decide (k = 1)) l ≤ if k = 0 then 2 else if k = 1 then 1 else 0 := by
    intro l
    induction l with
    | nil => intro _ k _; simp [chg]
    | cons x l ih =>
      intro h k hk
      obtain ⟨h1, h2⟩ := List.pairwise_cons.mp h
      have i := ih h2 x h1
      have := hk x List.mem_cons_self
      simp only [chg]
      by_cases a1 : k = 0 <;> by_cases a2 : k = 1 <;> by_cases a3 : x = 0 <;> by_cases a4 : x = 1 <;> simp [a1, a2, a3, a4] at i ⊢ <;> omega
  have := key l h 0 fun x _ => Nat.zero_le x
  simpa using this

theorem chg_sum (l : List ℕ) : ∀ (s : Bool), 0 < l.length → chg s l = (if s = decide (l.getD 0 0 = 1) then 0 else 1) +
    ∑ i ∈ range (l.length - 1), (if decide (l.getD i 0 = 1) = decide (l.getD (i + 1) 0 = 1) then 0 else 1) := by
  induction l with
  | nil => intro s h; simp at h
  | cons x l ih =>
    intro s _
    cases l with
    | nil => simp [chg]
    | cons y l =>
      rw [chg, ih _ (by simp)]
      simp only [List.length_cons, Nat.add_sub_cancel]
      rw [sum_range_succ']
      simp; ring

theorem chg_cycle (l : List ℕ) (h : 0 < l.length) (hl : l.getD (l.length - 1) 0 ≠ 1) :
    ∑ i ∈ range l.length, (if decide (l.getD i 0 = 1) = decide (l.getD ((i + 1) % l.length) 0 = 1) then 0 else 1) = chg false l := by
  rw [chg_sum l false h]
  obtain ⟨m, hm⟩ : ∃ m, l.length = m + 1 := ⟨l.length - 1, by omega⟩
  rw [hm] at hl ⊢
  rw [Nat.add_sub_cancel] at hl ⊢
  rw [sum_range_succ, Nat.mod_self, add_comm]
  congr 1
  · rw [decide_eq_false hl]
  · refine sum_congr rfl fun i hi => ?_
    rw [Nat.mod_eq_of_lt (by have := mem_range.mp hi; omega)]

end Fences

import Fences.Gu3
import Fences.Gu8

/-! # `DecStatement`, and the number of paths by a recursion that the kernel can evaluate -/

namespace Fences.GU
open Finset

/-! ### Attached polyominoes relative to all polyominoes -/

/-- the number of sums `m = m_1 + … + m_k` with weight `m_1 ⋯ m_k` -/
def cmb (k m : ℕ) : ℕ := if k = 0 then (if m = 0 then 1 else 0) else (m + k - 1).choose (2 * k - 1)

theorem cmb_zero (k : ℕ) : cmb (k + 1) 0 = 0 := by unfold cmb; rw [ite_eq_right (by omega)]; exact Nat.choose_eq_zero_of_lt (by omega)

theorem cmb_one (m : ℕ) : cmb 1 m = m := by unfold cmb; simp

/-- `∑ (m - i) C(i + k, 2k + 1)`-type sum: `∑_{j=1}^m j C(m - j + k, 2 k + 1) = C(m + k + 1, 2 k + 3)` -/
theorem choose_conv (k : ℕ) : ∀ m : ℕ, ∑ j ∈ range (m + 1), j * (m - j + k).choose (2 * k + 1) = (m + k + 1).choose (2 * k + 3) ∧
    ∑ j ∈ range (m + 1), (j + k).choose (2 * k + 1) = (m + k + 1).choose (2 * k + 2)
  | 0 => by
      constructor
      · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
      · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp; exact Nat.choose_eq_zero_of_lt (by omega)
  | m + 1 => by
      obtain ⟨h1, h2⟩ := choose_conv k m
      have h2' : ∑ j ∈ range (m + 2), (j + k).choose (2 * k + 1) = (m + 1 + k + 1).choose (2 * k + 2) := by
        rw [sum_range_succ, h2, show m + 1 + k + 1 = (m + k + 1) + 1 by ring, Nat.choose_succ_succ' (m + k + 1) (2 * k + 1), show m + 1 + k = m + k + 1 by ring]; ring
      refine ⟨?_, h2'⟩
      have e : ∑ j ∈ range (m + 2), j * (m + 1 - j + k).choose (2 * k + 1) = ∑ j ∈ range (m + 1), (j + 1) * (m - j + k).choose (2 * k + 1) := by
        rw [sum_range_succ']; simp only [Nat.zero_mul, add_zero, Nat.add_sub_add_right]
      have r : ∑ j ∈ range (m + 1), (m - j + k).choose (2 * k + 1) = ∑ j ∈ range (m + 1), (j + k).choose (2 * k + 1) := by
        rw [← sum_range_reflect (fun j => (j + k).choose (2 * k + 1))]
        refine sum_congr rfl fun j hj => ?_
        rw [Nat.add_sub_cancel]
      rw [e]; simp only [add_mul, one_mul]
      rw [sum_add_distrib, h1, r, h2, show m + 1 + k + 1 = (m + k + 1) + 1 by ring, Nat.choose_succ_succ' (m + k + 1) (2 * k + 2)]; ring

theorem cmb_succ (k m : ℕ) : ∑ j ∈ Icc 1 m, j * cmb k (m - j) = cmb (k + 1) m := by
  have e : ∑ j ∈ Icc 1 m, j * cmb k (m - j) = ∑ j ∈ range (m + 1), j * cmb k (m - j) := by
    refine sum_subset (fun j hj => by rw [mem_Icc] at hj; rw [mem_range]; omega) fun j hj h => ?_
    rw [mem_range] at hj; rw [mem_Icc] at h
    have : j = 0 := by omega
    rw [this, Nat.zero_mul]
  rw [e]
  rcases k with _ | k
  · rw [cmb_one, sum_range_succ, sum_eq_zero fun j hj => by
      rw [mem_range] at hj; unfold cmb; rw [ite_eq_left rfl, ite_eq_right (by omega), Nat.mul_zero]]
    unfold cmb; simp
  · have := (choose_conv k m).1
    unfold cmb; rw [ite_eq_right (by omega), show m + (k + 1 + 1) - 1 = m + k + 1 by omega, show 2 * (k + 1 + 1) - 1 = 2 * k + 3 by omega, ← this]
    exact sum_congr rfl fun j _ => by rw [ite_eq_right (by omega), show m - j + (k + 1) - 1 = m - j + k by omega, show 2 * (k + 1) - 1 = 2 * k + 1 by omega]

/-- lower bounds for the numbers `a` -/
def tb (i : ℕ) : ℕ := [1, 1, 2, 6, 19, 63, 216, 760, 2725, 9910, 36446, 135268, 505861, 1903890].getD i 1
def al (t : ℕ) : ℕ := Nat.mul (Nat.pow 1903890 (Nat.div (Nat.sub t 2) 12)) (tb (Nat.sub t (Nat.mul 12 (Nat.div (Nat.sub t 2) 12))))

theorem a_one : 1 ≤ a 1 := by
  rw [a_eq]
  refine card_pos.mpr ⟨{(0, 0)}, mem_fx.mpr ⟨⟨by simp, by simp, fun p hp q hq => ?_⟩, by simp, by simp [Low]⟩⟩
  rw [mem_singleton] at hp hq; rw [hp, hq]

theorem al_small : ∀ t, 1 ≤ t → t ≤ 13 → al t ≤ a t := by
  intro t h1 h2
  interval_cases t
  · exact a_one
  all_goals simp only [a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13]; decide +kernel

theorem al_le (t : ℕ) (h : 1 ≤ t) : al t ≤ a t := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
      by_cases h13 : t ≤ 13
      · exact al_small t h h13
      · obtain ⟨s, rfl⟩ : ∃ s, t = s + 12 := ⟨t - 12, by omega⟩
        have h1 := ih s (by omega) (by omega)
        have h2 := glue_statement 13 s (by norm_num) (by omega)
        have e : al (s + 12) = 1903890 * al s := by
          have q : (s + 12 - 2) / 12 = (s - 2) / 12 + 1 := by omega
          have : ∀ t, al t = 1903890 ^ ((t - 2) / 12) * tb (t - 12 * ((t - 2) / 12)) := fun _ => rfl
          rw [this, this, q, show s + 12 - 12 * ((s - 2) / 12 + 1) = s - 12 * ((s - 2) / 12) by omega, pow_succ]; ring
        rw [e]; rw [a13, show 13 + s - 1 = s + 12 by omega] at h2
        exact (Nat.mul_le_mul_left _ h1).trans h2

theorem al_pos (t : ℕ) : 0 < al t := by
  have : al t = 1903890 ^ ((t - 2) / 12) * tb (t - 12 * ((t - 2) / 12)) := rfl
  rw [this]
  have h : t - 12 * ((t - 2) / 12) ≤ 13 := by omega
  refine Nat.mul_pos (by positivity) ?_
  generalize t - 12 * ((t - 2) / 12) = i at h
  interval_cases i <;> decide

theorem a_pos {t : ℕ} (h : 1 ≤ t) : 0 < a t := (al_pos t).trans_le (al_le t h)

theorem dec_bound (r : ℕ) : ∀ ℓ m : ℕ, 1 ≤ ℓ → (dec r m : ℚ) ≤ a (ℓ + m) * ∑ k ∈ range (m + 1), ((r.choose k * cmb k m : ℕ) : ℚ) / a (ℓ + k) := by
  induction r with
  | zero =>
      intro ℓ m hℓ
      have hp : (0 : ℚ) < a ℓ := by exact_mod_cast a_pos hℓ
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp [dec, cmb]; rw [mul_inv_cancel₀ hp.ne']
      · rw [dec, ite_eq_right (by omega)]; simp only [Nat.cast_zero]; positivity
  | succ r ih =>
      intro ℓ m hℓ
      have hterm : ∀ j ∈ Icc 1 m, ((j * a j * dec r (m - j) : ℕ) : ℚ) ≤ a (ℓ + m) * ∑ k ∈ range m, ((r.choose k * (j * cmb k (m - j)) : ℕ) : ℚ) / a (ℓ + k + 1) := by
        intro j hj
        obtain ⟨h1, h2⟩ := mem_Icc.mp hj
        have h3 := ih (ℓ + j) (m - j) (by omega)
        rw [show ℓ + j + (m - j) = ℓ + m by omega] at h3
        have h4 : ∑ k ∈ range (m - j + 1), ((r.choose k * cmb k (m - j) : ℕ) : ℚ) / a (ℓ + j + k) * (j * a j) ≤
            ∑ k ∈ range m, ((r.choose k * (j * cmb k (m - j)) : ℕ) : ℚ) / a (ℓ + k + 1) := by
          refine (sum_le_sum fun k _ => ?_).trans (sum_le_sum_of_subset_of_nonneg (range_mono (show m - j + 1 ≤ m by omega)) fun k _ _ => by positivity)
          have g := glue_statement j (ℓ + k + 1) h1 (by omega)
          rw [show j + (ℓ + k + 1) - 1 = ℓ + j + k by omega] at g
          have p1 : (0 : ℚ) < a (ℓ + j + k) := by exact_mod_cast a_pos (by omega)
          have p2 : (0 : ℚ) < a (ℓ + k + 1) := by exact_mod_cast a_pos (by omega)
          have g' : (a j : ℚ) * a (ℓ + k + 1) ≤ a (ℓ + j + k) := by exact_mod_cast g
          rw [div_mul_eq_mul_div, div_le_div_iff₀ p1 p2]; push_cast
          have : (0 : ℚ) ≤ r.choose k * cmb k (m - j) * j := by positivity
          nlinarith [mul_le_mul_of_nonneg_left g' this]
        rw [← sum_mul] at h4
        push_cast
        calc (j : ℚ) * a j * dec r (m - j) ≤ j * a j * (a (ℓ + m) * ∑ k ∈ range (m - j + 1), ((r.choose k * cmb k (m - j) : ℕ) : ℚ) / a (ℓ + j + k)) :=
              mul_le_mul_of_nonneg_left h3 (by positivity)
          _ = a (ℓ + m) * ((∑ k ∈ range (m - j + 1), ((r.choose k * cmb k (m - j) : ℕ) : ℚ) / a (ℓ + j + k)) * (j * a j)) := by ring
          _ ≤ _ := by have := mul_le_mul_of_nonneg_left h4 (show (0 : ℚ) ≤ a (ℓ + m) by positivity); push_cast at this ⊢; exact this
      rw [dec]; push_cast
      have h5 := add_le_add (ih ℓ m hℓ) (sum_le_sum hterm)
      push_cast at h5
      refine h5.trans (le_of_eq ?_)
      rw [← mul_sum, ← mul_add]; congr 1
      rw [sum_comm]
      -- compare the coefficients of `1 / a (ℓ + k)`
      rw [sum_range_succ' (fun k => (r.choose k * cmb k m : ℚ) / a (ℓ + k)), sum_range_succ' (fun k => ((r + 1).choose k * cmb k m : ℚ) / a (ℓ + k))]
      simp only [Nat.choose_zero_right]
      rw [add_right_comm, ← sum_add_distrib]; congr 1
      refine sum_congr rfl fun k _ => ?_
      rw [← sum_div, ← mul_sum, ← add_assoc, ← add_div]; congr 1
      have := cmb_succ k m
      have h6 : (∑ j ∈ Icc 1 m, (j : ℚ) * cmb k (m - j)) = cmb (k + 1) m := by exact_mod_cast this
      rw [h6, Nat.choose_succ_succ']; push_cast; ring

theorem dec_statement : DecStatement := by
  intro ℓ r m hℓ
  refine (dec_bound r ℓ m hℓ).trans (le_of_eq ?_)
  congr 1; refine sum_congr rfl fun k _ => ?_
  unfold cmb; push_cast; rfl

/-! ### The number of paths -/

/-- `2x + y + 2` for a step -/
def ex : Fin 4 → ℕ
  | 0 => 4
  | 1 => 3
  | 2 => 0
  | 3 => 1
def exw (w : List (Fin 4)) : ℕ := (w.map ex).sum
theorem exw_ends (w : List (Fin 4)) : (exw w : ℤ) = ends w + 2 * w.length := by
  induction w with
  | nil => rfl
  | cons h w ih =>
      have e1 : ends (h :: w) = 2 * (dir h).1 + (dir h).2 + ends w := by simp [ends]
      have e2 : exw (h :: w) = ex h + exw w := by simp [exw]
      have e3 : (ex h : ℤ) = 2 * (dir h).1 + (dir h).2 + 2 := by fin_cases h <;> rfl
      rw [e1, e2, List.length_cons]; push_cast; rw [e3, ih]; ring
theorem exw_le (w : List (Fin 4)) : exw w ≤ 4 * w.length := by
  induction w with
  | nil => simp [exw]
  | cons h w ih =>
      have e2 : exw (h :: w) = ex h + exw w := by simp [exw]
      have : ex h ≤ 4 := by fin_cases h <;> decide
      rw [e2, List.length_cons]; omega

/-- all words of length `j` -/
def aw : ℕ → List (List (Fin 4))
  | 0 => [[]]
  | j + 1 => [0, 1, 2, 3].flatMap fun h => (aw j).map (h :: ·)
theorem mem_aw {j : ℕ} : ∀ {w : List (Fin 4)}, w ∈ aw j ↔ w.length = j := by
  induction j with
  | zero => intro w; simp [aw]
  | succ j ih =>
      intro w
      have h4 : ∀ h : Fin 4, h ∈ ([0, 1, 2, 3] : List (Fin 4)) := by decide
      simp only [aw, List.mem_flatMap, List.mem_map, ih]
      constructor
      · rintro ⟨h, _, v, hv, rfl⟩; simp [hv]
      · intro hw
        rcases w with _ | ⟨h, v⟩
        · simp at hw
        · exact ⟨h, h4 h, v, by simpa using hw, rfl⟩
theorem aw_nodup (j : ℕ) : (aw j).Nodup := by
  induction j with
  | zero => simp [aw]
  | succ j ih =>
      rw [aw, List.nodup_flatMap]
      refine ⟨fun h _ => ih.map fun v v' e => (List.cons.inj e).2, ?_⟩
      have : ([0, 1, 2, 3] : List (Fin 4)).Pairwise (· ≠ ·) := by decide
      refine this.imp fun {h h'} hne w hw hw' => ?_
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hw
      obtain ⟨v', _, e⟩ := List.mem_map.mp hw'
      exact hne (List.cons.inj e).1.symm

instance : DecidablePred Good := by
  intro w
  induction w with
  | nil => exact isTrue trivial
  | cons x w ih =>
      rcases w with _ | ⟨y, _ | ⟨z, w⟩⟩
      · exact isTrue trivial
      · exact inferInstanceAs (Decidable (y ≠ x + 2))
      · exact inferInstanceAs (Decidable (y ≠ x + 2 ∧ (z = x + 2 → x = y) ∧ Good (y :: z :: w)))

theorem pth_sum (j : ℕ) (f : List (Fin 4) → ℕ) : ∑ w ∈ pth j, f w = ((aw j).map fun w => if Good w then f w else 0).sum := by
  rw [← List.sum_toFinset _ (aw_nodup j), ← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext w; rw [mem_pth, mem_filter, List.mem_toFinset, mem_aw]

/-- the part of the sum with the first two steps `x`, `y` -/
def Wt (X j : ℕ) (x y : Fin 4) : ℕ := ((aw j).map fun w => if Good (x :: y :: w) then X ^ exw (x :: y :: w) else 0).sum

theorem Wt_zero (X : ℕ) (x y : Fin 4) : Wt X 0 x y = if y ≠ x + 2 then X ^ (ex x + ex y) else 0 := by
  have h : Good [x, y] ↔ y ≠ x + 2 := Iff.rfl
  unfold Wt; simp only [aw, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h]; simp [exw]

theorem aw_sum (j : ℕ) (f : List (Fin 4) → ℕ) : ((aw (j + 1)).map f).sum = ∑ h : Fin 4, ((aw j).map fun w => f (h :: w)).sum := by
  rw [Fin.sum_univ_four]
  simp only [aw, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append, List.map_map, List.sum_append, Function.comp_def]; ring

theorem Wt_succ (X j : ℕ) (x y : Fin 4) : Wt X (j + 1) x y = if y ≠ x + 2 then X ^ ex x * ∑ z : Fin 4, (if z = x + 2 → x = y then Wt X j y z else 0) else 0 := by
  unfold Wt; rw [aw_sum]
  have h : ∀ z w, Good (x :: y :: z :: w) ↔ y ≠ x + 2 ∧ (z = x + 2 → x = y) ∧ Good (y :: z :: w) := fun _ _ => Iff.rfl
  have e : ∀ v, exw (x :: v) = ex x + exw v := fun v => by simp [exw]
  by_cases h1 : y ≠ x + 2
  · rw [ite_eq_left h1, mul_sum]
    refine sum_congr rfl fun z _ => ?_
    by_cases h2 : z = x + 2 → x = y
    · rw [ite_eq_left h2, ← List.sum_map_mul_left]
      refine congrArg List.sum (List.map_congr_left fun w _ => ?_)
      by_cases h3 : Good (y :: z :: w)
      · rw [ite_eq_left h3, ite_eq_left ((h z w).mpr ⟨h1, h2, h3⟩), e, pow_add]
      · rw [ite_eq_right h3, ite_eq_right fun h4 => h3 ((h z w).mp h4).2.2, Nat.mul_zero]
    · rw [ite_eq_right h2, Nat.mul_zero]
      refine List.sum_eq_zero fun u hu => ?_
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hu
      rw [ite_eq_right fun h3 => h2 ((h z w).mp h3).2.1]
  · rw [ite_eq_right h1]
    refine sum_eq_zero fun z _ => List.sum_eq_zero fun u hu => ?_
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hu
    rw [ite_eq_right fun h3 => h1 ((h z w).mp h3).1]

theorem pth_Wt (X j : ℕ) : ∑ w ∈ pth (j + 2), X ^ exw w = ∑ x : Fin 4, ∑ y : Fin 4, Wt X j x y := by
  rw [pth_sum, aw_sum]
  exact sum_congr rfl fun x _ => aw_sum j _

end Fences.GU

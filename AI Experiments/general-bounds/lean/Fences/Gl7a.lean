import Fences.Gl6

/-!
# Preparations for Lemma 11.4: directions with tags

`Dr α T v`: the vector `v` has the tag `T`; `T / 4` counts quarter turns, `T % 4 = 0` diagonal or second class, `1`, `3` steep, `2` between the steep directions.
-/

namespace Fences.Win
open Finset

def Fr (α : ℤ) (l : ℕ) (X Y : ℤ) : Prop :=
  0 < X ∧ ((l = 0 ∧ (Y = -X ∨ (X = 2 * α - 1 ∧ Y = -(2 * α + 1)))) ∨ (l = 1 ∧ α * Y = -((α - 1) * X)) ∨
    (l = 2 ∧ -((α - 1) * X) < α * Y ∧ α * Y < (α - 1) * X) ∨ (l = 3 ∧ α * Y = (α - 1) * X))

theorem Fr.det {α : ℤ} (hα : 25 ≤ α) {l l' : ℕ} {X Y X' Y' : ℤ} (h : Fr α l X Y) (h' : Fr α l' X' Y') (hl : l < l') : 0 < X * Y' - Y * X' := by
  obtain ⟨p, h⟩ := h; obtain ⟨p', h'⟩ := h'
  have hpp := mul_pos p p'
  have q' : -((α - 1) * X') ≤ α * Y' := by
    rcases h' with ⟨rfl, _⟩ | ⟨_, h⟩ | ⟨_, h, _⟩ | ⟨_, h⟩
    · omega
    · exact h.ge
    · exact h.le
    · rw [h]; nlinarith
  refine pos_of_mul_pos_right (a := α) ?_ (by omega)
  rcases h with ⟨_, rfl | ⟨rfl, rfl⟩⟩ | ⟨rfl, h⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, _⟩
  · have := mul_le_mul_of_nonneg_left q' p.le; linarith
  · have := mul_le_mul_of_nonneg_left q' p.le
    have := mul_pos p' (show 0 < 4 * α - 1 by omega); linarith
  · have q2 : -((α - 1) * X') < α * Y' := by
      rcases h' with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, h, _⟩ | ⟨_, h⟩
      · omega
      · omega
      · exact h
      · rw [h]; nlinarith
    have := mul_lt_mul_of_pos_left q2 p
    have : α * Y * X' = -((α - 1) * X) * X' := by rw [h]
    linarith
  · have h3 : α * Y' = (α - 1) * X' := by rcases h' with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;> first | omega | exact h
    have := mul_lt_mul_of_pos_right h2 p'
    have : X * (α * Y') = X * ((α - 1) * X') := by rw [h3]
    linarith
  · rcases h' with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega

theorem Fr.dot {α : ℤ} (hα : 25 ≤ α) {l l' : ℕ} {X Y X' Y' : ℤ} (h : Fr α l X Y) (h' : Fr α l' X' Y') : 0 < X * X' + Y * Y' := by
  obtain ⟨p, h⟩ := h; obtain ⟨p', h'⟩ := h'
  have hpp := mul_pos p p'
  have bd : ∀ {l X Y}, 0 < X → ((l = 1 ∧ α * Y = -((α - 1) * X)) ∨
    (l = 2 ∧ -((α - 1) * X) < α * Y ∧ α * Y < (α - 1) * X) ∨ (l = 3 ∧ α * Y = (α - 1) * X)) → -((α - 1) * X) ≤ α * Y ∧ α * Y ≤ (α - 1) * X := by
    intro l X Y p h
    have : 0 < (α - 1) * X := mul_pos (by omega) p
    rcases h with ⟨_, h⟩ | ⟨_, h1, h2⟩ | ⟨_, h⟩ <;> constructor <;> linarith
  have mix : ∀ {X Y X' Y'}, 0 < X → 0 < X' → (Y = -X ∨ (X = 2 * α - 1 ∧ Y = -(2 * α + 1))) → α * Y' ≤ (α - 1) * X' → 0 < X * X' + Y * Y' := by
    intro X Y X' Y' p p' h k
    refine pos_of_mul_pos_right (a := α) ?_ (by omega)
    rcases h with rfl | ⟨rfl, rfl⟩
    · have := mul_le_mul_of_nonneg_left k p.le; have := mul_pos p p'; linarith
    · have := mul_le_mul_of_nonneg_left k (show 0 ≤ 2 * α + 1 by omega); linarith
  rcases h with ⟨_, h⟩ | h
  · rcases h' with ⟨_, h'⟩ | h'
    · have n1 : Y < 0 := by rcases h with h | h <;> omega
      have n2 : Y' < 0 := by rcases h' with h | h <;> omega
      have := mul_pos_of_neg_of_neg n1 n2; linarith
    · exact mix p p' h (bd p' h').2
  · rcases h' with ⟨_, h'⟩ | h'
    · have := mix p' p h' (bd p h).2; linarith
    · obtain ⟨a1, a2⟩ := bd p h; obtain ⟨b1, b2⟩ := bd p' h'
      have e : 0 ≤ α * α * (Y * Y') + (α - 1) * (α - 1) * (X * X') := by
        have k1 := mul_nonneg (sub_nonneg.mpr a1) (sub_nonneg.mpr b1)
        have k2 := mul_nonneg (sub_nonneg.mpr a2) (sub_nonneg.mpr b2)
        linarith
      have k3 : 0 < (α * α - (α - 1) * (α - 1)) * (X * X') := mul_pos (by nlinarith) hpp
      refine pos_of_mul_pos_right (a := α * α) ?_ (by positivity)
      linarith

/-- rotation by `k` quarter turns, `k` a natural number -/
def rN (k : ℕ) (v : Vec) : Vec := rotV (Fin.ofNat 4 k) v
theorem rN_add4 (k : ℕ) (v : Vec) : rN (k + 4) v = rN k v := by
  unfold rN; congr 1; apply Fin.ext; simp [Fin.ofNat]
theorem rN_succ (k : ℕ) (x y : ℤ) : rN (k + 1) (x, y) = rN k (-y, x) := by
  unfold rN
  have : (Fin.ofNat 4 (k + 1)) = Fin.ofNat 4 k + 1 := by apply Fin.ext; simp [Fin.ofNat, Fin.val_add]
  rw [this]; generalize Fin.ofNat 4 k = q; fin_cases q <;> simp [rotV]
theorem rN_det (k : ℕ) (u v : Vec) : Fences.det (rN k u) (rN k v) = Fences.det u v := rot_det _ _ _
theorem rN_dot (k : ℕ) (u v : Vec) : Fences.dot (rN k u) (rN k v) = Fences.dot u v := rot_dot _ _ _

def Dr (α : ℤ) (T : ℕ) (v : Vec) : Prop := ∃ X Y, v = rN (T / 4) (X, Y) ∧ Fr α (T % 4) X Y

theorem Dr.add16 {α : ℤ} {T : ℕ} {v : Vec} (h : Dr α T v) : Dr α (T + 16) v := by
  obtain ⟨X, Y, rfl, h⟩ := h
  refine ⟨X, Y, ?_, by rwa [show (T + 16) % 4 = T % 4 by omega]⟩
  rw [show (T + 16) / 4 = T / 4 + 4 + 4 + 4 + 4 - 12 by omega, show T / 4 + 4 + 4 + 4 + 4 - 12 = T / 4 + 4 by omega, rN_add4]

section
variable {α : ℤ} {T T' : ℕ} {v v' : Vec}

theorem Dr.det_pos (hα : 25 ≤ α) (h : Dr α T v) (h' : Dr α T' v') (h1 : T < T') (h2 : T' < T + 8) : 0 < Fences.det v v' := by
  obtain ⟨X, Y, rfl, h⟩ := h; obtain ⟨X', Y', rfl, h'⟩ := h'
  rcases (by omega : T' / 4 = T / 4 ∨ T' / 4 = T / 4 + 1 ∨ T' / 4 = T / 4 + 1 + 1) with e | e | e <;> rw [e]
  · rw [rN_det]; have := h.det hα h' (by omega); simp only [Fences.det]; linarith
  · rw [rN_succ, rN_det]; have := h.dot hα h'; simp only [Fences.det]; linarith
  · rw [rN_succ, rN_succ, rN_det]; have := h'.det hα h (by omega); simp only [Fences.det]; linarith

theorem Dr.det_neg (hα : 25 ≤ α) (h : Dr α T v) (h' : Dr α T' v') (h1 : T + 8 < T') (h2 : T' < T + 16) : Fences.det v v' < 0 := by
  rw [det_swap]; have := h'.det_pos hα h.add16 h2 (by omega); linarith

theorem Dr.dot_pos (hα : 25 ≤ α) (h : Dr α T v) (h' : Dr α T' v') (h1 : T ≤ T') (h2 : T' ≤ T + 2) : 0 < Fences.dot v v' := by
  obtain ⟨X, Y, rfl, h⟩ := h; obtain ⟨X', Y', rfl, h'⟩ := h'
  rcases (by omega : T' / 4 = T / 4 ∨ T' / 4 = T / 4 + 1) with e | e <;> rw [e]
  · rw [rN_dot]; exact h.dot hα h'
  · rw [rN_succ, rN_dot]; have := h'.det hα h (by omega); simp only [Fences.dot]; linarith

/-- an odd tag fixes the direction -/
theorem Dr.odd (hα : 25 ≤ α) (h : Dr α T v) (h' : Dr α T' v') (ho : T % 2 = 1) (e : T' = T ∨ T' = T + 8 ∨ T' = T + 16) : Fences.det v v' = 0 := by
  obtain ⟨X, Y, rfl, _, h⟩ := h; obtain ⟨X', Y', rfl, _, h'⟩ := h'
  have key : X * Y' - Y * X' = 0 := by
    have : α * (X * Y' - Y * X') = 0 := by
      rcases h with ⟨h, _⟩ | ⟨h0, h⟩ | ⟨h, _⟩ | ⟨h0, h⟩ <;> rcases h' with ⟨h', _⟩ | ⟨h0', h'⟩ | ⟨h', _⟩ | ⟨h0', h'⟩ <;>
        first | omega | (linear_combination X * h' - X' * h)
    exact (mul_eq_zero.mp this).resolve_left (by omega)
  rcases e with rfl | rfl | rfl
  · rw [rN_det]; simpa [Fences.det] using key
  · rw [show (T + 8) / 4 = T / 4 + 1 + 1 by omega, rN_succ, rN_succ, rN_det]; simp only [Fences.det]; linarith
  · rw [show (T + 16) / 4 = T / 4 + 4 by omega, rN_add4, rN_det]; simpa [Fences.det] using key

/-- the wide sector opposite to `e`: once `det e` is negative it stays negative -/
theorem Dr.opp {e : Vec} (he : Dr α T e) (h : Dr α (T + 8) v) (h' : Dr α (T + 8) v') (hs : 0 ≤ Fences.det v v') (hv : 0 ≤ Fences.det e v') : 0 ≤ Fences.det e v := by
  obtain ⟨X, Y, rfl, p, _⟩ := he; obtain ⟨x, y, rfl, q, _⟩ := h; obtain ⟨x', y', rfl, q', _⟩ := h'
  rw [rN_det] at hs
  rw [show (T + 8) / 4 = T / 4 + 1 + 1 by omega, rN_succ, rN_succ, rN_det] at hv ⊢
  simp only [Fences.det] at *
  by_contra hc
  have k1 : 0 < x' * (X * y - Y * x) := mul_pos q' (by linarith)
  have k2 : 0 ≤ x * (Y * x' - X * y') := mul_nonneg q.le (by linarith)
  have k3 : 0 ≤ X * (x * y' - y * x') := mul_nonneg p.le (by linarith)
  linarith

/-- the second class -/
def sec (c : Vec) : ℤ := if Odd c.1 ∧ c.2 ≠ c.1 then 1 else 0
theorem sec_nonneg (c : Vec) : 0 ≤ sec c := by unfold sec; split_ifs <;> norm_num

/-- the diagonal direction as test vector -/
theorem Dr.diag (hα : 25 ≤ α) (h0 : T % 4 = 0) (h' : Dr α T' v') (e : T' = T ∨ T' = T + 8 ∨ T' = T + 16) : |Fences.det (rN (T / 4) (1, -1)) v'| ≤ 2 * sec (cls v') := by
  obtain ⟨X', Y', rfl, p, h'⟩ := h'
  have hz : T' % 4 = 0 := by omega
  have hc : cls (rN (T' / 4) (X', Y')) = cls (X', Y') := rot_cls _ _
  have key : |X' + Y'| ≤ 2 * sec (cls (X', Y')) := by
    rcases h' with ⟨_, rfl | ⟨rfl, rfl⟩⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩
    · rw [add_neg_cancel, abs_zero]; have := sec_nonneg (cls (X', -X')); linarith
    · have c1 : cls (2 * α - 1, -(2 * α + 1)) = (2 * α + 1, 2 * α - 1) := by
        simp only [cls, cA, cC, abs_neg, abs_of_pos (show 0 < 2 * α - 1 by omega), abs_of_pos (show 0 < 2 * α + 1 by omega)]
        rw [max_eq_right (by omega), min_eq_left (by omega)]
      rw [c1]; unfold sec
      rw [ite_eq_left ⟨⟨α, rfl⟩, by simp only [ne_eq]; omega⟩, show 2 * α - 1 + -(2 * α + 1) = -2 by ring]; norm_num
    all_goals omega
  rw [hc]
  rcases e with rfl | rfl | rfl
  · rw [rN_det]; simp only [Fences.det]; rwa [show 1 * Y' - -1 * X' = X' + Y' by ring]
  · rw [show (T + 8) / 4 = T / 4 + 1 + 1 by omega, rN_succ, rN_succ, rN_det]; simp only [Fences.det]
    rwa [show 1 * -Y' - -1 * -X' = -(X' + Y') by ring, abs_neg]
  · rw [show (T + 16) / 4 = T / 4 + 4 by omega, rN_add4, rN_det]; simp only [Fences.det]; rwa [show 1 * Y' - -1 * X' = X' + Y' by ring]

theorem Dr.diag_self (h0 : T % 4 = 0) : Dr α T (rN (T / 4) (1, -1)) := ⟨1, -1, rfl, by norm_num, .inl ⟨h0, .inl rfl⟩⟩
end

end Fences.Win

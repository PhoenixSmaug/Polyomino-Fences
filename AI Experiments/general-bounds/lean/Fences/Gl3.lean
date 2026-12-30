import Fences.Gl1

/-!
# Preparations for the window lemma (Lemma 11.2): sorted lists of tags, and the loss of one vector
-/

namespace Fences.Win
open Finset

/-! ### Lists -/

/-- if all places of elements with `p` lie strictly between `lo` and `hi`, there are fewer than `hi - lo` of them -/
theorem countP_between {α : Type} (p : α → Bool) (S : List α) (lo hi : ℕ) (h : ∀ m (hm : m < S.length), p S[m] = true → lo < m ∧ m < hi) :
    S.countP p ≤ hi - lo - 1 := by
  have e : S = S.take (lo + 1) ++ ((S.drop (lo + 1)).take (hi - lo - 1) ++ (S.drop (lo + 1)).drop (hi - lo - 1)) := by
    rw [List.take_append_drop, List.take_append_drop]
  have c1 : (S.take (lo + 1)).countP p = 0 := by
    rw [List.countP_eq_zero]; intro x hx hp
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hx
    rw [List.length_take] at hm
    rw [List.getElem_take] at hp
    have := (h m (by omega) hp).1; omega
  have c2 : ((S.drop (lo + 1)).drop (hi - lo - 1)).countP p = 0 := by
    rw [List.countP_eq_zero]; intro x hx hp
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hx
    rw [List.length_drop, List.length_drop] at hm
    rw [List.getElem_drop, List.getElem_drop] at hp
    have := (h _ (by omega) hp).2; omega
  conv_lhs => rw [e]
  rw [List.countP_append, List.countP_append, c1, c2, zero_add, add_zero]
  exact List.countP_le_length.trans (by rw [List.length_take]; omega)

theorem countP_before {α : Type} (p : α → Bool) (S : List α) (hi : ℕ) (h : ∀ m (hm : m < S.length), p S[m] = true → m < hi) : S.countP p ≤ hi := by
  have c2 : (S.drop hi).countP p = 0 := by
    rw [List.countP_eq_zero]; intro x hx hp
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hx
    rw [List.length_drop] at hm
    rw [List.getElem_drop] at hp
    have := h _ (by omega) hp; omega
  conv_lhs => rw [← List.take_append_drop hi S]
  rw [List.countP_append, c2, add_zero]
  exact List.countP_le_length.trans (by rw [List.length_take]; omega)

theorem count_between {S : List ℕ} (hs : S.Pairwise (· ≤ ·)) {c lo hi : ℕ} (hlo : lo < S.length) (h1 : S[lo] < c) (h2 : ∀ h : hi < S.length, c < S[hi]) :
    S.count c ≤ hi - lo - 1 := by
  refine countP_between _ S lo hi fun m hm hp => ?_
  have hp : S[m] = c := by simpa using hp
  have mono := List.pairwise_iff_getElem.mp hs
  constructor
  · by_contra h
    rcases Nat.lt_or_ge m lo with h' | h'
    · have := mono m lo hm hlo h'; omega
    · obtain rfl : m = lo := by omega
      omega
  · by_contra h
    rcases Nat.lt_or_ge hi m with h' | h'
    · have := mono hi m (by omega) hm h'; have := h2 (by omega); omega
    · obtain rfl : m = hi := by omega
      have := h2 hm; omega

/-- **sectors**: tags 0..16 in increasing order, each odd tag more than `W` times. A window of `W + 1` places sees one sector only. -/
theorem sector (S : List ℕ) (W : ℕ) (hs : S.Pairwise (· ≤ ·)) (h16 : ∀ x ∈ S, x ≤ 16) (hodd : ∀ t < 8, W < S.count (2 * t + 1)) (i : ℕ) :
    (∀ j ≤ W, ∀ h : (i + j) % S.length < S.length, S[(i + j) % S.length] = 15 ∨ S[(i + j) % S.length] = 16 ∨ S[(i + j) % S.length] = 0 ∨ S[(i + j) % S.length] = 1) ∨
    (i % S.length + W < S.length ∧ ∃ s, 1 ≤ s ∧ s ≤ 7 ∧ ∀ j ≤ W, ∀ h : i % S.length + j < S.length, 2 * s - 1 ≤ S[i % S.length + j] ∧ S[i % S.length + j] ≤ 2 * s + 1) := by
  have hN : W < S.length := (hodd 0 (by norm_num)).trans_le List.count_le_length
  have hi0 : i % S.length < S.length := Nat.mod_lt _ (by omega)
  have mono : ∀ a b (ha : a < S.length) (hb : b < S.length), a ≤ b → S[a] ≤ S[b] := by
    intro a b ha hb hab
    rcases Nat.lt_or_ge a b with h | h
    · exact List.pairwise_iff_getElem.mp hs a b ha hb h
    · obtain rfl : a = b := by omega
      exact le_rfl
  have hmod : ∀ j ≤ W, (i + j) % S.length = if i % S.length + j < S.length then i % S.length + j else i % S.length + j - S.length := by
    intro j hj
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show j < S.length by omega)]
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega)]; exact Nat.mod_eq_of_lt (by omega)
  generalize i % S.length = i0 at *
  -- after a tag below 15 there is no wrap
  have nowrap : S[i0] < 15 → i0 + W < S.length := by
    intro h
    have := count_between hs (c := 15) (lo := i0) (hi := S.length) hi0 h (fun h => absurd h (lt_irrefl _))
    have := hodd 7 (by norm_num); norm_num at this; omega
  have upto : ∀ c, S[i0] < c → c % 2 = 1 → c ≤ 15 → ∀ j ≤ W, ∀ h : i0 + j < S.length, S[i0 + j] ≤ c := by
    intro c h1 h2 h3 j hj h
    by_contra hc
    have := count_between hs (c := c) (lo := i0) (hi := i0 + j) hi0 h1 (fun _ => not_le.mp hc)
    have h4 := hodd (c / 2) (by omega)
    rw [show 2 * (c / 2) + 1 = c by omega] at h4; omega
  have hx := h16 _ (List.getElem_mem hi0)
  by_cases h15 : 15 ≤ S[i0]
  · left; intro j hj h
    have e := hmod j hj
    by_cases hw : i0 + j < S.length
    · rw [ite_eq_left hw] at e
      have h1 := mono i0 (i0 + j) hi0 hw (by omega)
      have h2 := h16 _ (List.getElem_mem hw)
      simp only [e]; omega
    · rw [ite_eq_right hw] at e
      simp only [e]
      have hlt : i0 + j - S.length < S.length := by omega
      have : S[i0 + j - S.length] ≤ 1 := by
        by_contra hc
        have h4 := hodd 0 (by norm_num); norm_num at h4
        have : S.count 1 ≤ i0 + j - S.length := by
          refine countP_before _ S _ fun m hm hp => ?_
          have hp : S[m] = 1 := by simpa using hp
          by_contra h5
          have := mono (i0 + j - S.length) m hlt hm (by omega); omega
        omega
      omega
  · have hnw := nowrap (by omega)
    by_cases h0 : S[i0] = 0
    · left; intro j hj h
      have e := hmod j hj
      rw [ite_eq_left (by omega)] at e
      have := upto 1 (by omega) (by norm_num) (by norm_num) j hj (by omega)
      simp only [e]; omega
    · right; refine ⟨hnw, (S[i0] + 1) / 2, by omega, by omega, fun j hj h => ?_⟩
      have h1 := mono i0 (i0 + j) hi0 h (by omega)
      by_cases he : S[i0] % 2 = 0
      · have := upto (S[i0] + 1) (by omega) (by omega) (by omega) j hj h; omega
      · by_cases h13 : S[i0] = 15
        · omega
        · have := upto (S[i0] + 2) (by omega) (by omega) (by omega) j hj h; omega

/-! ### The loss of one vector in a wide sector -/

/-- the gradient for `w` at the direction `e = (x0, y0)`, turned a little to the left -/
def gr (e w : Vec) : Vec := if e.2 * cA w < -(cC w * e.1) then (cA w, -cA w) else if e.2 * cA w < cC w * e.1 then (cA w + cC w, 0) else (cA w, cA w)

theorem gr_supp (e w x : Vec) : dot (gr e w) x ≤ phi x w := by
  have h1 := grad_le w x
  have h2 := (grad_le w (x.1, -x.2)).1
  rw [phi_congr (y := x) (by simp [cls, cA, cC])] at h2
  unfold gr; split_ifs
  · refine le_trans (le_of_eq ?_) h2; simp [dot]
  · exact h1.2
  · exact h1.1

/-- `u` strictly between `e` and `v` -/
def btw (e u v : Vec) : Prop := 0 < det e u ∧ 0 < det u v
instance (e u v : Vec) : Decidable (btw e u v) := by unfold btw; infer_instance

theorem cls_wide {x y : ℤ} (h : |y| ≤ x) : cA (x, y) = x ∧ cC (x, y) = |y| := by
  have h0 : |x| = x := abs_of_nonneg ((abs_nonneg _).trans h)
  simp only [cA, cC, h0]; exact ⟨max_eq_left h, min_eq_right h⟩

theorem loss_wide {n : ℤ} {e v w : Vec} (he : 0 < e.1) (hv : 0 < v.1) (hvy : |v.2| ≤ v.1) (hs : 0 ≤ det e v) (hvn : cA v + cC v ≤ 2 * n) (hw : cA w + cC w ≤ 2 * n) :
    phi v w - dot (gr e w) v ≤ 2 * n ^ 2 * ((if btw e (cA w, cC w) v then 1 else 0) + if btw e (cA w, -cC w) v then 1 else 0) := by
  have ind : ∀ (p : Prop) [Decidable p], (0 : ℤ) ≤ (if p then 1 else 0) ∧ (p → (if p then (1 : ℤ) else 0) = 1) := by
    intro p _; split_ifs with h
    · exact ⟨by norm_num, fun _ => rfl⟩
    · exact ⟨le_rfl, fun h' => absurd h' h⟩
  obtain ⟨a0, a1⟩ := ind (btw e (cA w, cC w) v); obtain ⟨b0, b1⟩ := ind (btw e (cA w, -cC w) v)
  generalize (if btw e (cA w, cC w) v then (1 : ℤ) else 0) = α at *
  generalize (if btw e (cA w, -cC w) v then (1 : ℤ) else 0) = β at *
  obtain ⟨x0, y0⟩ := e; obtain ⟨x, y⟩ := v
  obtain ⟨h1, h2⟩ := cls_wide hvy
  have hp : phi (x, y) w = max (x * (cA w + cC w)) ((x + |y|) * cA w) := by unfold phi; rw [h1, h2]
  rw [h1, h2] at hvn; rw [hp]
  have hC := cC_nonneg w; have hCA := cC_le_cA w
  unfold gr; unfold btw at a1 b1
  generalize cA w = A at *; generalize cC w = C at *
  simp only [det, dot] at *
  clear hp h1 h2 ind
  have hn : 0 ≤ n := by linarith
  have hA := hC.trans hCA
  have hay : 0 ≤ |y| := abs_nonneg y
  have e1 : A * |y| ≤ 2 * n ^ 2 := by
    have k1 : |y| ≤ n := by linarith
    have k2 : A ≤ 2 * n := by linarith
    nlinarith
  have e3 : C * x + A * |y| ≤ 2 * n ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hCA) (sub_nonneg.mpr hvy), mul_nonneg (sub_nonneg.mpr hvn) (sub_nonneg.mpr hw)]
  have hB : 0 ≤ 2 * n ^ 2 := by positivity
  generalize 2 * n ^ 2 = B at *
  have na := mul_nonneg hB a0; have nb := mul_nonneg hB b0
  have hCx := mul_nonneg hC hv.le
  have hAy := mul_nonneg hA hay
  rw [mul_add]
  by_cases c1 : y0 * A < -(C * x0)
  · rw [ite_eq_left c1]; simp only
    have q1 : 0 < x0 * -C - y0 * A := by linarith
    have q2 : 0 < x0 * C - y0 * A := by linarith [mul_nonneg he.le hC]
    rcases abs_cases y with ⟨hy, hy0⟩ | ⟨hy, hy0⟩
    · rw [hy] at e1 e3 hAy ⊢
      by_cases c2 : 0 < A * y - C * x
      · rw [a1 ⟨q2, c2⟩, b1 ⟨q1, by linarith⟩, max_eq_right (by linarith)]; linarith
      · rw [max_eq_left (by linarith)]
        by_cases c3 : 0 < A * y - -C * x
        · rw [b1 ⟨q1, c3⟩]; linarith
        · linarith
    · rw [hy] at e1 e3 hAy ⊢
      by_cases c3 : 0 < A * y - -C * x
      · rw [b1 ⟨q1, c3⟩, max_eq_left (by linarith)]; linarith
      · rw [max_eq_right (by linarith)]; linarith
  · rw [ite_eq_right c1]
    by_cases c2 : y0 * A < C * x0
    · rw [ite_eq_left c2]; simp only
      by_cases c3 : 0 < A * |y| - C * x
      · rcases abs_cases y with ⟨hy, hy0⟩ | ⟨hy, hy0⟩
        · rw [hy] at c3 e1 e3 hAy ⊢
          rw [a1 ⟨by linarith, c3⟩, max_eq_right (by linarith)]; linarith
        · exfalso; rw [hy] at c3
          have k1 : x0 * (y * A + C * x) < 0 := mul_neg_of_pos_of_neg he (by linarith)
          have k2 : 0 ≤ x * (y0 * A + C * x0) := mul_nonneg hv.le (by linarith)
          have k3 : 0 ≤ A * (x0 * y - y0 * x) := mul_nonneg hA hs
          linarith
      · rw [max_eq_left (by linarith)]; linarith
    · rw [ite_eq_right c2]; simp only
      have k : C * x ≤ A * y := by
        have k2 : 0 ≤ x * (y0 * A - C * x0) := mul_nonneg hv.le (by linarith)
        have k3 : 0 ≤ A * (x0 * y - y0 * x) := mul_nonneg hA hs
        have : 0 ≤ x0 * (A * y - C * x) := by linarith
        linarith [nonneg_of_mul_nonneg_right this he]
      rcases abs_cases y with ⟨hy, hy0⟩ | ⟨hy, hy0⟩
      · rw [hy] at e1 e3 hAy ⊢; rw [max_eq_right (by linarith)]; linarith
      · have hA0 : A = 0 := by
          by_contra h
          have h1 : 0 < A := lt_of_le_of_ne hA (Ne.symm h)
          linarith [mul_neg_of_pos_of_neg h1 hy0]
        have hC0 : C = 0 := by linarith
        subst hA0; subst hC0; simp only [mul_zero, add_zero, max_self, zero_mul]; linarith

end Fences.Win

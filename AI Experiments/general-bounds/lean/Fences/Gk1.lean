import Fences.Gl0

/-!
# Clean pieces, part 1: comparison of the weights

A vector `x` with `|x|_∞ ≤ 2a - 1`, `|x|₁ ≤ 2 (a + c)` is worse than `(2a, 2c)` by at least 4 for each steep piece.
-/

namespace Fences
open Finset

theorem sum_gain {α : Type} (l : List α) (f g : α → ℤ) (p : α → Bool) (t : ℤ) (h : ∀ x ∈ l, f x ≤ g x) (hp : ∀ x ∈ l, p x = true → f x + t ≤ g x) :
    (l.map f).sum + t * (l.countP p : ℤ) ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) fun x hx => hp x (List.mem_cons_of_mem _ hx)
    have h2 := h a List.mem_cons_self
    have h3 := hp a List.mem_cons_self
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, List.countP_cons]
    by_cases hc : p a = true
    · have := h3 hc; rw [ite_eq_left hc]; push_cast; linarith
    · rw [ite_eq_right hc]; push_cast; linarith

theorem phi_comm (v w : Vec) : phi v w = phi w v := by
  unfold phi; rw [max_comm]; congr 1 <;> ring
theorem GG_eq (L : List Vec) (x : Vec) : GG L x = (L.map fun w => phi w x).sum := by
  unfold GG; congr 1; exact List.map_congr_left fun w _ => phi_comm x w

theorem phi_cls (w v : Vec) : phi w (cls v) = phi w v := by
  have h1 := cC_nonneg v; have h2 := cA_nonneg v; have h3 := cC_le_cA v
  have e1 : cA (cls v) = cA v := by
    show max |cA v| |cC v| = cA v
    rw [abs_of_nonneg h1, abs_of_nonneg h2, max_eq_left h3]
  have e2 : cC (cls v) = cC v := by
    show min |cA v| |cC v| = cC v
    rw [abs_of_nonneg h1, abs_of_nonneg h2, min_eq_right h3]
  unfold phi; rw [e1, e2]

theorem GG_cls (L : List Vec) (v : Vec) : GG L (cls v) = GG L v := by
  rw [GG_eq, GG_eq]; congr 1; exact List.map_congr_left fun w _ => phi_cls w v
theorem GG_congr {v w : Vec} (h : cls v = cls w) (L : List Vec) : GG L v = GG L w := by rw [← GG_cls, h, GG_cls]

theorem cls_mk {a c : ℤ} (h0 : 0 ≤ c) (h1 : c ≤ a) : cls (a, c) = (a, c) ∧ cA (a, c) = a ∧ cC (a, c) = c := by
  have e1 : cA (a, c) = a := by show max |a| |c| = a; rw [abs_of_nonneg h0, abs_of_nonneg (h0.trans h1), max_eq_left h1]
  have e2 : cC (a, c) = c := by show min |a| |c| = c; rw [abs_of_nonneg h0, abs_of_nonneg (h0.trans h1), min_eq_right h1]
  exact ⟨Prod.ext e1 e2, e1, e2⟩

theorem cAC (v : Vec) : cA v + cC v = |v.1| + |v.2| := by unfold cA cC; exact max_add_min _ _

/-- monotone in `|x|_∞`, `|x|₁` -/
theorem phi_mono (w : Vec) {x v : Vec} (h1 : cA x ≤ cA v) (h2 : cA x + cC x ≤ cA v + cC v) : phi w x ≤ phi w v := by
  have := cA_nonneg w; have := cC_nonneg w
  unfold phi
  exact max_le_max (mul_le_mul_of_nonneg_left h2 (by assumption)) (mul_le_mul_of_nonneg_left h1 (by linarith))

/-- the gain for a steep piece -/
theorem phi_steep {α β a c : ℤ} (hα : β < α) (hm : 2 ≤ α + β) (hc : 0 ≤ c) (hca : c ≤ a) (hs : c * α < a * β) {w x : Vec} (hw : cls w = (2 * α, 2 * β))
    (h1 : cA x ≤ 2 * a - 1) (h2 : cA x + cC x ≤ 2 * (a + c)) : phi w x + 4 ≤ phi w (2 * a, 2 * c) := by
  have e1 : cA w = 2 * α := congrArg Prod.fst hw
  have e2 : cC w = 2 * β := congrArg Prod.snd hw
  obtain ⟨-, e3, e4⟩ := cls_mk (a := 2 * a) (c := 2 * c) (by linarith) (by linarith)
  unfold phi; rw [e1, e2, e3, e4]
  have h : (2 * α + 2 * β) * (2 * a) ≤ max (2 * α * (2 * a + 2 * c)) ((2 * α + 2 * β) * (2 * a)) := le_max_right _ _
  have h3 : 2 * α * (cA x + cC x) ≤ 2 * α * (2 * (a + c)) := mul_le_mul_of_nonneg_left h2 (by linarith)
  have h4 : (2 * α + 2 * β) * cA x ≤ (2 * α + 2 * β) * (2 * a - 1) := mul_le_mul_of_nonneg_left h1 (by linarith)
  refine le_trans ?_ h
  rw [← max_add_add_right]
  refine max_le ?_ ?_
  · nlinarith
  · nlinarith

theorem steep_nums {n : ℕ} (hn : 50 ≤ n) : ∃ α β : ℕ, α = (n + 1) / 2 ∧ β = (n - 1) / 2 ∧ α = β + 1 ∧ 24 ≤ β ∧ 2 * α ≤ n + 1 ∧ n ≤ 2 * α ∧ steepC n = (2 * (α : ℤ), 2 * (β : ℤ)) :=
  ⟨_, _, rfl, rfl, by omega, by omega, by omega, by omega, rfl⟩

/-- worse vectors, first kind -/
theorem GG_gap {n : ℕ} (hn : 50 ≤ n) {L : List Vec} (hL : 100 * n ^ 2 ≤ L.countP fun v => cls v = steepC n) {a c : ℕ} (hca : c < a)
    (hs : c * ((n + 1) / 2) < a * ((n - 1) / 2)) {x : Vec} (h1 : cA x ≤ 2 * a - 1) (h2 : cA x + cC x ≤ 2 * ((a : ℤ) + c)) :
    GG L x + 36 * (n : ℤ) ^ 2 < GG L (2 * (a : ℤ), 2 * (c : ℤ)) := by
  obtain ⟨α, β, ha, hb, h3, h4, h5, h6, h7⟩ := steep_nums hn
  rw [← ha, ← hb] at hs
  have hs' : (c : ℤ) * α < a * β := by exact_mod_cast hs
  obtain ⟨-, e3, e4⟩ := cls_mk (a := 2 * (a : ℤ)) (c := 2 * (c : ℤ)) (by omega) (by omega)
  have := sum_gain L (fun w => phi w x) (fun w => phi w (2 * (a : ℤ), 2 * (c : ℤ))) (fun v => cls v = steepC n) 4
    (fun w _ => phi_mono w (by rw [e3]; linarith) (by rw [e3, e4]; linarith))
    (fun w _ hw => phi_steep (α := α) (β := β) (by omega) (by omega) (by omega) (by omega) hs' (by rw [← h7]; simpa using hw) h1 h2)
  have hL' : 100 * (n : ℤ) ^ 2 ≤ ((L.countP fun v => cls v = steepC n : ℕ) : ℤ) := by exact_mod_cast hL
  have hn' : (50 : ℤ) ≤ n := by exact_mod_cast hn
  rw [GG_eq, GG_eq]
  nlinarith

/-- worse vectors, second kind: only for `c = a - 1`; the gain comes from the class `(b, 0)` -/
theorem GG_gap' {n b : ℕ} (hb : 0 < b) {L : List Vec} (hL : 36 * n ^ 2 < 4 * b * L.countP fun v => cls v = (2 * (b : ℤ), 0)) {a c : ℕ} (hca : c < a) (hc : 1 ≤ c)
    {x : Vec} (h1 : cA x ≤ 2 * a) (h2 : cA x + cC x ≤ 2 * ((a : ℤ) + c) - 2) : GG L x + 36 * (n : ℤ) ^ 2 < GG L (2 * (a : ℤ), 2 * (c : ℤ)) := by
  obtain ⟨-, e3, e4⟩ := cls_mk (a := 2 * (a : ℤ)) (c := 2 * (c : ℤ)) (by omega) (by omega)
  have := sum_gain L (fun w => phi w x) (fun w => phi w (2 * (a : ℤ), 2 * (c : ℤ))) (fun v => cls v = (2 * (b : ℤ), 0)) (4 * b)
    (fun w _ => phi_mono w (by rw [e3]; linarith) (by rw [e3, e4]; linarith))
    (fun w _ hw => by
      have hw : cls w = (2 * (b : ℤ), 0) := by simpa using hw
      have e1 : cA w = 2 * b := congrArg Prod.fst hw
      have e2 : cC w = 0 := congrArg Prod.snd hw
      have hb' : (0 : ℤ) < b := by exact_mod_cast hb
      show phi w x + 4 * b ≤ phi w (2 * (a : ℤ), 2 * (c : ℤ))
      unfold phi; rw [e1, e2, e3, e4]
      refine le_trans ?_ (le_max_left _ _)
      rw [← max_add_add_right]
      have hc' : (1 : ℤ) ≤ c := by exact_mod_cast hc
      refine max_le ?_ ?_ <;> nlinarith)
  have hL' : 36 * (n : ℤ) ^ 2 < 4 * b * ((L.countP fun v => cls v = (2 * (b : ℤ), 0) : ℕ) : ℤ) := by exact_mod_cast hL
  rw [GG_eq, GG_eq]
  linarith

end Fences

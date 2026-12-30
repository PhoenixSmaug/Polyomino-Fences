import Fences.Gl3

/-!
# The window lemma (Lemma 11.2)
-/

namespace Fences.Win
open Finset

/-! ### Frames -/

/-- inverse of `rotV q` -/
def ur (q : Fin 4) (v : Vec) : Vec :=
  match q with
  | 0 => v
  | 1 => (v.2, -v.1)
  | 2 => (-v.1, -v.2)
  | 3 => (-v.2, v.1)
theorem rot_ur (q : Fin 4) (v : Vec) : rotV q (ur q v) = v := by fin_cases q <;> simp [rotV, ur]
theorem ur_rot (q : Fin 4) (v : Vec) : ur q (rotV q v) = v := by fin_cases q <;> simp [rotV, ur]
theorem rot_cls (q : Fin 4) (v : Vec) : cls (rotV q v) = cls v := by fin_cases q <;> simp [rotV, cls, cA, cC, max_comm, min_comm]
theorem ur_cls (q : Fin 4) (v : Vec) : cls (ur q v) = cls v := by rw [← rot_cls q, rot_ur]
theorem rot_dot (q : Fin 4) (u v : Vec) : dot (rotV q u) (rotV q v) = dot u v := by fin_cases q <;> simp [rotV, dot] <;> ring
theorem rot_det (q : Fin 4) (u v : Vec) : det (rotV q u) (rotV q v) = det u v := by fin_cases q <;> simp [rotV, det] <;> ring
theorem ur_det (q : Fin 4) (u v : Vec) : det (ur q u) (ur q v) = det u v := by rw [← rot_det q, rot_ur, rot_ur]
theorem cA_rot (q : Fin 4) (v : Vec) : cA (rotV q v) = cA v := congrArg Prod.fst (rot_cls q v)
theorem cC_rot (q : Fin 4) (v : Vec) : cC (rotV q v) = cC v := congrArg Prod.snd (rot_cls q v)
theorem rot_next (q : Fin 4) (x y : ℤ) : rotV (q + 1) (x, -y) = rotV q (y, x) := by fin_cases q <;> simp [rotV]
theorem supp_rot {L : List Vec} {u : Vec} (q : Fin 4) (h : ∀ x, dot u x ≤ GG L x) : Supp L (rotV q u) := by
  intro x; rw [← rot_ur q x, rot_dot]; exact (h _).trans (GG_congrL (by rw [rot_cls]) L).le

/-- strict arcs are disjoint -/
theorem arc_unique {q q' : Fin 4} {x y x' y' : ℤ} (h : |y| < x) (h' : |y'| ≤ x') (e : rotV q (x, y) = rotV q' (x', y')) : q = q' := by
  have h1 := abs_lt.mp h; have h2 := abs_le.mp h'
  fin_cases q <;> fin_cases q' <;> simp [rotV] at e ⊢ <;> omega

/-! ### Levels -/

def lev (a b : ℤ) (v : Vec) : ℕ :=
  if v.2 * a < -(v.1 * b) then 0 else if v.2 * a = -(v.1 * b) then 1 else if v.2 * a < v.1 * b then 2 else if v.2 * a = v.1 * b then 3 else 4

theorem lev_le (a b : ℤ) (v : Vec) : lev a b v ≤ 4 := by unfold lev; split_ifs <;> omega
theorem lev_mono {a b : ℤ} (ha : 0 < a) {v w : Vec} (hv : 0 < v.1) (hw : 0 < w.1) (h : 0 ≤ det v w) : lev a b v ≤ lev a b w := by
  obtain ⟨x, y⟩ := v; obtain ⟨x', y'⟩ := w
  simp only [det] at h hv hw
  have k := mul_nonneg ha.le h
  have p : x' * (y * a + x * b) ≤ x * (y' * a + x' * b) := by linarith
  have q : x' * (y * a - x * b) ≤ x * (y' * a - x' * b) := by linarith
  have s : ∀ P P' : ℤ, x' * P ≤ x * P' → (0 ≤ P → 0 ≤ P') ∧ (0 < P → 0 < P') := by
    intro P P' h
    refine ⟨fun h1 => ?_, fun h1 => ?_⟩
    · by_contra h2; linarith [mul_nonneg hw.le h1, mul_neg_of_pos_of_neg hv (not_le.mp h2)]
    · by_contra h2; linarith [mul_pos hw h1, mul_nonpos_of_nonneg_of_nonpos hv.le (not_lt.mp h2)]
  obtain ⟨p1, p2⟩ := s _ _ p; obtain ⟨q1, q2⟩ := s _ _ q
  unfold lev; simp only
  generalize y * a = A at *; generalize x * b = B at *; generalize y' * a = A' at *; generalize x' * b = B' at *
  split_ifs <;> omega

/-! ### The tagged ring -/

section
variable (a b : ℤ) (E : Fin 4 → List Vec) (K : Fin 4 → List (Vec × ℤ))

def eT (q : Fin 4) : List (Vec × ℕ) := (E q).map fun v => (v, 4 * q.val + lev a b (ur q v))
def kT (q : Fin 4) : List (Vec × ℕ) := (K q).map fun x => (x.1, 4 * q.val + 4)
def PL : List (Vec × ℕ) := eT a b E 0 ++ kT K 0 ++ (eT a b E 1 ++ kT K 1) ++ (eT a b E 2 ++ kT K 2) ++ (eT a b E 3 ++ kT K 3)

theorem PL_fst : (PL a b E K).map Prod.fst = ringList E K := by
  simp [PL, eT, kT, ringList, List.map_append, List.map_map, Function.comp_def]

theorem mem_PL {x : Vec × ℕ} : x ∈ PL a b E K ↔ ∃ q, x ∈ eT a b E q ∨ x ∈ kT K q := by
  constructor
  · intro h; simp only [PL, List.mem_append] at h
    rcases h with (((h | h) | (h | h)) | (h | h)) | (h | h)
    exacts [⟨0, .inl h⟩, ⟨0, .inr h⟩, ⟨1, .inl h⟩, ⟨1, .inr h⟩, ⟨2, .inl h⟩, ⟨2, .inr h⟩, ⟨3, .inl h⟩, ⟨3, .inr h⟩]
  · rintro ⟨q, h⟩; simp only [PL, List.mem_append]; fin_cases q <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at h <;> tauto

variable {a b E K}
theorem eT_tag {q : Fin 4} {x : Vec × ℕ} (h : x ∈ eT a b E q) : 4 * q.val ≤ x.2 ∧ x.2 ≤ 4 * q.val + 4 := by
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp h; have := lev_le a b (ur q v); simp only; omega
theorem kT_tag {q : Fin 4} {x : Vec × ℕ} (h : x ∈ kT K q) : x.2 = 4 * q.val + 4 := by
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp h; rfl

theorem PL_split (q : Fin 4) : ∃ A B, PL a b E K = A ++ eT a b E q ++ B ∧ (∀ x ∈ A, x.2 ≤ 4 * q.val) ∧ ∀ x ∈ B, 4 * q.val + 4 ≤ x.2 := by
  have e0 := fun x => @eT_tag a b E 0 x; have e1 := fun x => @eT_tag a b E 1 x; have e2 := fun x => @eT_tag a b E 2 x; have e3 := fun x => @eT_tag a b E 3 x
  have k0 := fun x => @kT_tag K 0 x; have k1 := fun x => @kT_tag K 1 x; have k2 := fun x => @kT_tag K 2 x; have k3 := fun x => @kT_tag K 3 x
  have v0 : (0 : Fin 4).val = 0 := rfl
  have v1 : (1 : Fin 4).val = 1 := rfl
  have v2 : (2 : Fin 4).val = 2 := rfl
  have v3 : (3 : Fin 4).val = 3 := rfl
  rw [v0] at e0 k0; rw [v1] at e1 k1; rw [v2] at e2 k2; rw [v3] at e3 k3
  have cases4 : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by fin_cases q <;> simp
  rcases cases4 with rfl | rfl | rfl | rfl
  · refine ⟨[], kT K 0 ++ (eT a b E 1 ++ kT K 1) ++ (eT a b E 2 ++ kT K 2) ++ (eT a b E 3 ++ kT K 3), by simp [PL], by simp, fun x hx => ?_⟩
    simp only [List.mem_append] at hx; rw [v0]
    rcases hx with ((h | h | h) | h | h) | h | h <;> [have := k0 x h; have := e1 x h; have := k1 x h; have := e2 x h; have := k2 x h; have := e3 x h; have := k3 x h] <;> omega
  · refine ⟨eT a b E 0 ++ kT K 0, kT K 1 ++ (eT a b E 2 ++ kT K 2) ++ (eT a b E 3 ++ kT K 3), by simp [PL], fun x hx => ?_, fun x hx => ?_⟩ <;>
      simp only [List.mem_append] at hx <;> rw [v1]
    · rcases hx with h | h <;> [have := e0 x h; have := k0 x h] <;> omega
    · rcases hx with (h | h | h) | h | h <;> [have := k1 x h; have := e2 x h; have := k2 x h; have := e3 x h; have := k3 x h] <;> omega
  · refine ⟨eT a b E 0 ++ kT K 0 ++ (eT a b E 1 ++ kT K 1), kT K 2 ++ (eT a b E 3 ++ kT K 3), by simp [PL], fun x hx => ?_, fun x hx => ?_⟩ <;>
      simp only [List.mem_append] at hx <;> rw [v2]
    · rcases hx with (h | h) | h | h <;> [have := e0 x h; have := k0 x h; have := e1 x h; have := k1 x h] <;> omega
    · rcases hx with h | h | h <;> [have := k2 x h; have := e3 x h; have := k3 x h] <;> omega
  · refine ⟨eT a b E 0 ++ kT K 0 ++ (eT a b E 1 ++ kT K 1) ++ (eT a b E 2 ++ kT K 2), kT K 3, by simp [PL], fun x hx => ?_, fun x hx => ?_⟩ <;>
      rw [v3]
    · simp only [List.mem_append] at hx
      rcases hx with ((h | h) | h | h) | h | h <;> [have := e0 x h; have := k0 x h; have := e1 x h; have := k1 x h; have := e2 x h; have := k2 x h] <;> omega
    · have := k3 x hx; omega
end

/-! ### Counting -/

theorem count_le_sum {α β : Type} [DecidableEq α] (M : Multiset α) (p : α → Prop) [DecidablePred p] (F : Finset β) (g : β → α)
    (h : ∀ x ∈ M, p x → ∃ u ∈ F, g u = x) : (M.map fun x => if p x then (1 : ℤ) else 0).sum ≤ ∑ u ∈ F, (M.count (g u) : ℤ) := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons x M ih =>
    rw [Multiset.map_cons, Multiset.sum_cons]
    have i := ih fun y hy => h y (Multiset.mem_cons_of_mem hy)
    have e : ∑ u ∈ F, ((x ::ₘ M).count (g u) : ℤ) = ∑ u ∈ F, (if g u = x then (1 : ℤ) else 0) + ∑ u ∈ F, (M.count (g u) : ℤ) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun u _ => ?_
      rw [Multiset.count_cons]; split_ifs <;> push_cast <;> ring
    rw [e]
    have : (if p x then (1 : ℤ) else 0) ≤ ∑ u ∈ F, (if g u = x then (1 : ℤ) else 0) := by
      have nn : ∀ u ∈ F, (0 : ℤ) ≤ if g u = x then 1 else 0 := fun u _ => by split_ifs <;> norm_num
      split_ifs with hp
      · obtain ⟨u, hu, hg⟩ := h x (Multiset.mem_cons_self _ _) hp
        have := Finset.single_le_sum nn hu; rwa [ite_eq_left hg] at this
      · exact Finset.sum_nonneg nn
    linarith

theorem sum_count_le {α β : Type} [DecidableEq α] (S : List α) (p : α → Bool) (F : Finset β) (g : β → α) (hg : ∀ u ∈ F, ∀ w ∈ F, g u = g w → u = w)
    (h : ∀ u ∈ F, p (g u) = true) : ∑ u ∈ F, S.count (g u) ≤ S.countP p := by
  induction S with
  | nil => simp
  | cons x S ih =>
    simp only [List.count_cons, List.countP_cons, Finset.sum_add_distrib]
    refine Nat.add_le_add ih ?_
    by_cases hx : ∃ u ∈ F, g u = x
    · obtain ⟨u, hu, rfl⟩ := hx
      rw [ite_eq_left (h u hu), Finset.sum_eq_single_of_mem u hu]
      · simp
      · intro w hw hne; simp only [beq_iff_eq]; rw [ite_eq_right]; exact fun e => hne (hg w hw u hu e.symm)
    · push Not at hx
      rw [Finset.sum_eq_zero]
      · exact Nat.zero_le _
      · intro u hu; simp only [beq_iff_eq]; rw [ite_eq_right]; exact fun e => hx u hu e.symm

end Fences.Win

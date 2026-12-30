import Fences.FastMirror
import Fences.ComputeFast

/-!
# Correctness of `candL`: the options of a piece from its closed boundary walks
-/

namespace Fences.Fast
open Finset

/-! ### Sums along the walk -/

section
variable (P : Finset Cell) (z : Dart)

def KK (t : ℕ) : ℤ := ∑ j ∈ range t, tn P (It P z j)
def SS (t : ℕ) : ℤ := 4 * ∑ j ∈ range t, dd2 (It P z j)
def QQ (t : ℕ) : ℤ := SS P z t + 2 * dd2 (It P z t)
def par (d : Dart) : ℕ := (d.1.1 + d.1.2).natAbs % 2
def data (t : ℕ) : WD := ⟨(mid (It P z t)).1, (mid (It P z t)).2, KK P z t, QQ P z t, par (It P z t)⟩

theorem It_add (i j : ℕ) : It P (It P z i) j = It P z (i + j) := by
  unfold It; rw [← Function.iterate_add_apply, add_comm]

theorem dest_par (d : Dart) : (dest d).1 + (dest d).2 = d.1.1 + d.1.2 + 1 ∨ (dest d).1 + (dest d).2 = d.1.1 + d.1.2 - 1 := by
  obtain ⟨⟨x, y⟩, h⟩ := d; fin_cases h <;> simp [dest, dir] <;> omega

theorem tupOf_shift (i : ℕ) {k : ℕ} (hk : 1 ≤ k) : tupOf P (It P z i) k =
    ⟨kA (mid (It P z (i + k)) - mid (It P z i)), kC (mid (It P z (i + k)) - mid (It P z i)), 2 + KK P z (i + k) - KK P z i,
      (par (It P z i) + par (It P z (i + k)) + 1) % 2, QQ P z (i + k) - QQ P z i + det (mid (It P z (i + k))) (mid (It P z i))⟩ := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have e1 : optV P (It P z i) (m + 1) = mid (It P z (i + (m + 1))) - mid (It P z i) := by unfold optV; rw [It_add]
  have e2 : optD P (It P z i) (m + 1) = 2 + KK P z (i + (m + 1)) - KK P z i := by
    unfold optD KK; rw [Finset.sum_range_add _ i (m + 1)]; simp only [It_add]; ring
  have e3 : (optB P (It P z i) (m + 1)).natAbs % 2 = (par (It P z i) + par (It P z (i + (m + 1))) + 1) % 2 := by
    unfold optB par
    rw [Nat.add_sub_cancel, ← It_start, It_add]
    rcases dest_par (It P z i) with h | h <;> omega
  have e4 : optd P (It P z i) (m + 1) = QQ P z (i + (m + 1)) - QQ P z i + det (mid (It P z (i + (m + 1)))) (mid (It P z i)) := by
    rw [optd_eq]
    simp only [It_add]
    have : SS P z (i + (m + 1)) = SS P z i + 4 * dd2 (It P z i) + 4 * ∑ j ∈ range m, dd2 (It P z (i + (j + 1))) := by
      unfold SS; rw [Finset.sum_range_add _ i (m + 1), Finset.sum_range_succ', add_zero]; ring
    unfold QQ; rw [this]; ring
  unfold tupOf; rw [e1, e2, e3, e4]

theorem walkD_spec (e : Dart) : ∀ (m j : ℕ), e.2 = (It P z (j + m)).2 →
    walkD e ((List.range' j m).map (It P z)) (KK P z j) (SS P z j) = ((List.range' j m).map (data P z), KK P z (j + m), SS P z (j + m)) := by
  intro m
  induction m with
  | zero => intro j _; simp [walkD]
  | succ m ih =>
      intro j he
      rw [List.range'_succ, List.map_cons, List.map_cons, walkD]
      have h1 : (((List.range' (j + 1) m).map (It P z)).headD e).2 = (nxt P (It P z j)).2 := by
        rw [← It_succ]
        cases m with
        | zero => simpa using he
        | succ m => rw [List.range'_succ]; rfl
      have h2 : KK P z j + turnH (It P z j).2 (((List.range' (j + 1) m).map (It P z)).headD e).2 = KK P z (j + 1) := by
        rw [h1, turnH_eq]; unfold KK; rw [Finset.sum_range_succ]
      have h3 : SS P z j + 4 * det2 (It P z j).1 (cdest (It P z j)) = SS P z (j + 1) := by
        rw [cdest_eq]; unfold SS; rw [Finset.sum_range_succ, mul_add]; rfl
      rw [h2, h3, ih (j + 1) (by rw [he]; congr 2; ring)]
      rw [show j + 1 + m = j + (m + 1) by ring]
      simp only [Prod.mk.injEq, List.cons.injEq, and_true]
      unfold data par QQ
      simp only [WD.mk.injEq]
      refine ⟨?_, ?_, trivial, ?_, trivial⟩
      · rw [cdest_eq]; rfl
      · rw [cdest_eq]; rfl
      · rw [cdest_eq]; rfl

variable {P z}

theorem per {l : ℕ} (hz : It P z l = z) (t : ℕ) : It P z (t + l) = It P z t := by
  rw [add_comm, ← It_add, hz]
theorem KK_per {l : ℕ} (hz : It P z l = z) (t : ℕ) : KK P z (t + l) = KK P z t + KK P z l := by
  unfold KK; rw [add_comm t l, Finset.sum_range_add, add_comm]; congr 1
  refine Finset.sum_congr rfl fun j _ => ?_; rw [add_comm, per hz]
theorem QQ_per {l : ℕ} (hz : It P z l = z) (t : ℕ) : QQ P z (t + l) = QQ P z t + SS P z l := by
  unfold QQ; rw [per hz]
  have : SS P z (t + l) = SS P z t + SS P z l := by
    unfold SS; rw [add_comm t l, Finset.sum_range_add, mul_add, add_comm]; congr 2
    refine Finset.sum_congr rfl fun j _ => ?_; rw [add_comm, per hz]
  rw [this]; ring

theorem pairT_eq (kt st : ℤ) (u v : WD) : pairT kt st u v =
    (⟨max (v.x - u.x).natAbs (v.y - u.y).natAbs, min (v.x - u.x).natAbs (v.y - u.y).natAbs, 2 + v.k - u.k, (u.p + v.p + 1) % 2, v.q - u.q + (v.x * u.y - v.y * u.x)⟩,
     ⟨max (v.x - u.x).natAbs (v.y - u.y).natAbs, min (v.x - u.x).natAbs (v.y - u.y).natAbs, 2 + u.k - v.k + kt, (u.p + v.p + 1) % 2, u.q - v.q + st - (v.x * u.y - v.y * u.x)⟩) := by
  unfold pairT; simp only
  split_ifs with h
  · rw [max_eq_left h, min_eq_right h]
  · rw [max_eq_right (by omega), min_eq_left (by omega)]

theorem kA_eq (v : Vec) : kA v = max v.1.natAbs v.2.natAbs := by
  obtain ⟨x, y⟩ := v; simp only [kA, cA, Int.abs_eq_natAbs]; omega
theorem kC_eq (v : Vec) : kC v = min v.1.natAbs v.2.natAbs := by
  obtain ⟨x, y⟩ := v; simp only [kC, cC, Int.abs_eq_natAbs]; omega

/-- every option with the incoming edge on the closed walk belongs to a pair of darts of the walk -/
theorem opt_pair {l i k : ℕ} (hz : It P z l = z) (hi : i < l) (ho : IsOpt P (It P z i) k) :
    ∃ s t, s < t ∧ t < l ∧ (tupOf P (It P z i) k = (pairT (KK P z l) (SS P z l) (data P z s) (data P z t)).1 ∨
      tupOf P (It P z i) k = (pairT (KK P z l) (SS P z l) (data P z s) (data P z t)).2) := by
  have hk : k < l := by
    by_contra h
    refine ho.ne l (by omega) (by omega) ?_
    rw [It_add, per hz]
  have h1 := ho.pos
  by_cases h : i + k < l
  · refine ⟨i, i + k, by omega, h, .inl ?_⟩
    rw [tupOf_shift P z i h1, pairT_eq, kA_eq, kC_eq]
    simp only [data, det, Prod.fst_sub, Prod.snd_sub]
  · obtain ⟨j, hj⟩ : ∃ j, i + k = j + l := ⟨i + k - l, by omega⟩
    refine ⟨j, i, by omega, hi, .inr ?_⟩
    rw [tupOf_shift P z i h1, pairT_eq, kA_eq, kC_eq, hj, per hz, KK_per hz, QQ_per hz]
    simp only [data, det, Prod.fst_sub, Prod.snd_sub, Tup.mk.injEq]
    refine ⟨by omega, by omega, by ring, by omega, by ring⟩
end

/-! ### The loops over all pairs -/

/-- the pair `(g, tt)` is in the list or far below the maximum -/
def Cv (δ : ℕ) (s : CSt) (g : ℕ) (tt : Tup × Tup) : Prop := g ≤ s.g ∧ ((g, tt) ∈ s.l ∨ g + δ < s.g)

structure Jv (Pp : ℕ × Tup × Tup → Prop) (s : CSt) : Prop where
  all : ∀ e ∈ s.l, Pp e
  top : s.g = 0 ∨ ∃ tt, (s.g, tt) ∈ s.l

/-- one step of the loop -/
def upd (δ g : ℕ) (tt : Tup × Tup) (s : CSt) : CSt := if s.g ≤ g + δ then ⟨if s.g < g then g else s.g, (g, tt) :: s.l⟩ else s

theorem upd_mono {δ g g' : ℕ} {tt tt' : Tup × Tup} {s : CSt} (h : Cv δ s g tt) : Cv δ (upd δ g' tt' s) g tt := by
  obtain ⟨h1, h2⟩ := h
  unfold upd; by_cases h3 : s.g ≤ g' + δ
  · rw [ite_eq_left h3]
    refine ⟨by simp only; split_ifs <;> omega, ?_⟩
    rcases h2 with h2 | h2
    · exact .inl (List.mem_cons_of_mem _ h2)
    · right; simp only; split_ifs <;> omega
  · rw [ite_eq_right h3]; exact ⟨h1, h2⟩

theorem upd_new (δ g : ℕ) (tt : Tup × Tup) (s : CSt) : Cv δ (upd δ g tt s) g tt := by
  unfold upd; by_cases h3 : s.g ≤ g + δ
  · rw [ite_eq_left h3]
    exact ⟨by simp only; split_ifs <;> omega, .inl (by simp)⟩
  · rw [ite_eq_right h3]; exact ⟨by omega, .inr (by omega)⟩

theorem upd_J {Pp : ℕ × Tup × Tup → Prop} {δ g : ℕ} {tt : Tup × Tup} {s : CSt} (h : Jv Pp s) (hp : Pp (g, tt)) : Jv Pp (upd δ g tt s) := by
  unfold upd; by_cases h3 : s.g ≤ g + δ
  · rw [ite_eq_left h3]
    refine ⟨fun e he => ?_, ?_⟩
    · rcases List.mem_cons.mp he with rfl | he; exacts [hp, h.all e he]
    · simp only; split_ifs with h4
      · exact .inr ⟨tt, by simp⟩
      · rcases h.top with h5 | ⟨t, h5⟩
        · exact .inl h5
        · exact .inr ⟨t, List.mem_cons_of_mem _ h5⟩
  · rw [ite_eq_right h3]; exact h

section
variable {w : Array ℕ} {δ : ℕ} {kt st : ℤ}

theorem loopV_eq (u : WD) : ∀ (vs : List WD) (s : CSt), loopV w δ kt st u vs s =
    vs.foldl (fun s v => upd δ (wAt w (v.x - u.x) (v.y - u.y)) (pairT kt st u v) s) s := by
  intro vs; induction vs with
  | nil => intro s; rfl
  | cons v vs ih => intro s; rw [List.foldl_cons, ← ih]; rfl

theorem loopV_mono {g : ℕ} {tt : Tup × Tup} (u : WD) (vs : List WD) (s : CSt) (h : Cv δ s g tt) : Cv δ (loopV w δ kt st u vs s) g tt := by
  rw [loopV_eq]; induction vs generalizing s with
  | nil => exact h
  | cons v vs ih => exact ih _ (upd_mono h)

theorem loopV_new (u : WD) (vs : List WD) (s : CSt) {v : WD} (hv : v ∈ vs) :
    Cv δ (loopV w δ kt st u vs s) (wAt w (v.x - u.x) (v.y - u.y)) (pairT kt st u v) := by
  induction vs generalizing s with
  | nil => simp at hv
  | cons x vs ih =>
      rcases List.mem_cons.mp hv with rfl | hv
      · exact loopV_mono u vs _ (upd_new _ _ _ _)
      · exact ih _ hv

theorem loopU_mono {g : ℕ} {tt : Tup × Tup} : ∀ (us : List WD) (s : CSt), Cv δ s g tt → Cv δ (loopU w δ kt st us s) g tt := by
  intro us; induction us with
  | nil => intro s h; exact h
  | cons u us ih => intro s h; exact ih _ (loopV_mono u us s h)

theorem loopU_new {u v : WD} : ∀ (us : List WD) (s : CSt), [u, v].Sublist us →
    Cv δ (loopU w δ kt st us s) (wAt w (v.x - u.x) (v.y - u.y)) (pairT kt st u v) := by
  intro us; induction us with
  | nil => intro s h; simp at h
  | cons x us ih =>
      intro s h
      cases h with
      | cons _ h => exact ih _ h
      | cons_cons _ h => exact loopU_mono us _ (loopV_new _ us s (List.singleton_sublist.mp h))

theorem loopU_J {Pp : ℕ × Tup × Tup → Prop} : ∀ (us : List WD) (s : CSt), Jv Pp s →
    (∀ u ∈ us, ∀ v ∈ us, Pp (wAt w (v.x - u.x) (v.y - u.y), pairT kt st u v)) → Jv Pp (loopU w δ kt st us s) := by
  have hV : ∀ (u : WD) (vs : List WD) (s : CSt), Jv Pp s → (∀ v ∈ vs, Pp (wAt w (v.x - u.x) (v.y - u.y), pairT kt st u v)) → Jv Pp (loopV w δ kt st u vs s) := by
    intro u vs; induction vs with
    | nil => intro s h _; exact h
    | cons v vs ih => intro s h hp; exact ih _ (upd_J h (hp v (by simp))) fun v hv => hp v (List.mem_cons_of_mem _ hv)
  intro us; induction us with
  | nil => intro s h _; exact h
  | cons u us ih =>
      intro s h hp
      exact ih _ (hV u us s h fun v hv => hp u (by simp) v (List.mem_cons_of_mem _ hv))
        fun u hu v hv => hp u (List.mem_cons_of_mem _ hu) v (List.mem_cons_of_mem _ hv)
end

theorem pair_sub {α : Type} (f : ℕ → α) {i j : ℕ} (hij : i < j) : ∀ m, j < m → [f i, f j].Sublist ((List.range m).map f) := by
  intro m; induction m with
  | zero => intro h; omega
  | succ m ih =>
      intro h
      rw [List.range_succ, List.map_append]
      by_cases hj : j < m
      · exact (ih hj).trans (List.sublist_append_left _ _)
      · obtain rfl : j = m := by omega
        exact List.Sublist.append (l₁ := [f i]) (List.singleton_sublist.mpr (List.mem_map_of_mem (List.mem_range.mpr hij))) (List.Sublist.refl _)

end Fences.Fast

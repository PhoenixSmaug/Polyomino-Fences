import Fences.GbHalf

/-!
# The closed curve: along the boundary of the piece from one edge to the other one, and back through the centres of cells
-/

namespace Fences
open Finset

/-! ### The part on the boundary -/

/-- the boundary from the midpoint of `a` to the midpoint of `It P a k` -/
def bet (P : Finset Cell) (a : Dart) (k : ℕ) : List Dart := (List.range k).flatMap fun j => [h2 (It P a j), h1 (It P a (j + 1))]

theorem bet_succ (P : Finset Cell) (a : Dart) (k : ℕ) : bet P a (k + 1) = bet P a k ++ [h2 (It P a k), h1 (It P a (k + 1))] := by
  simp [bet, List.range_succ, List.flatMap_append]

theorem bet_sum (P : Finset Cell) (a : Dart) (k : ℕ) (f : Cell → ℤ) :
    ((bet P a k).map fun d => f (dest d) - f d.1).sum = f (mid (It P a k)) - f (mid a) := by
  induction k with
  | zero => simp [bet, It]
  | succ k ih =>
      have : (h1 (It P a (k + 1))).1 = dest (h2 (It P a k)) := by rw [dest_h2, ← It_start]; rfl
      rw [bet_succ, List.map_append, List.sum_append, ih]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, this, dest_h1]
      show _ + (_ - f (mid (It P a k)) + _) = _
      ring

theorem bet_dd2 (P : Finset Cell) (a : Dart) (k : ℕ) (hk : 1 ≤ k) :
    optd P a k = ((bet P a k).map dd2).sum + det (mid (It P a k)) (mid a) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  rw [optd_eq]; congr 1
  clear hk
  induction n with
  | zero => simp [bet, dd2_h1, dd2_h2, It]
  | succ n ih =>
      rw [bet_succ, List.map_append, List.sum_append, ← ih, sum_range_succ]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, dd2_h1, dd2_h2]; ring

theorem mem_bet {P : Finset Cell} {a : Dart} {k : ℕ} {e : Dart} : e ∈ bet P a k ↔ ∃ j < k, e = h2 (It P a j) ∨ e = h1 (It P a (j + 1)) := by
  simp [bet]

theorem h1_inj {d e : Dart} (h : h1 d = h1 e) : d = e := by
  obtain ⟨⟨x, y⟩, k⟩ := d; obtain ⟨⟨z, w⟩, l⟩ := e; simp only [h1, Prod.mk.injEq] at h ⊢; omega
theorem h2_inj {d e : Dart} (h : h2 d = h2 e) : d = e := by
  have := congrArg rev h; rw [rev_h2, rev_h2] at this
  rw [← rev_rev d, h1_inj this, rev_rev]
theorem h1_ne_h2 (d e : Dart) : h1 d ≠ h2 e := by
  obtain ⟨⟨x, y⟩, k⟩ := d; obtain ⟨⟨z, w⟩, l⟩ := e
  intro h; fin_cases l <;> simp [h1, h2, mid, dest, dir] at h <;> omega
theorem half_ne_sp {d e : Dart} (he : e = h1 d ∨ e = h2 d) (x : Cell) (h : Fin 4) : e ≠ sp x h ∧ e ≠ ins x h := by
  have key : ∀ y : Cell, y = d.1 → True := fun _ _ => trivial
  obtain ⟨⟨u, v⟩, k⟩ := d; obtain ⟨x, y⟩ := x
  constructor <;> rcases he with rfl | rfl <;> intro hh <;> fin_cases k <;> fin_cases h <;>
    simp [h1, h2, mid, dest, dir, sp, ins, ce] at hh <;> omega

theorem It_inj {P : Finset Cell} {a : Dart} {k : ℕ} (h : IsOpt P a k) : ∀ i j, i ≤ k → j ≤ k → It P a i = It P a j → i = j := by
  have key : ∀ i d, It P a i = It P a (i + d) → It P a d = a := by
    intro i; induction i with
    | zero => intro d h; rw [zero_add] at h; exact h.symm
    | succ i ih =>
        intro d hh
        refine ih d ?_
        rw [show i + 1 + d = (i + d) + 1 by ring, It_succ, It_succ] at hh
        exact nxt_inj (h.bd.It _) (h.bd.It _) hh
  intro i j hi hj hh
  by_contra hne
  rcases lt_or_gt_of_ne hne with h' | h'
  · exact h.ne (j - i) (by omega) (by omega) (key i _ (by rw [Nat.add_sub_cancel' h'.le]; exact hh))
  · exact h.ne (i - j) (by omega) (by omega) (key j _ (by rw [Nat.add_sub_cancel' h'.le]; exact hh.symm))

theorem bet_nodup {P : Finset Cell} {a : Dart} {k : ℕ} (h : IsOpt P a k) : (bet P a k).Nodup := by
  unfold bet
  rw [List.nodup_flatMap]
  constructor
  · intro j _; simpa using (h1_ne_h2 _ _).symm
  · refine List.Pairwise.imp_of_mem ?_ (List.nodup_range (n := k))
    intro i j hi hj hij
    rw [List.mem_range] at hi hj
    simp only [Function.onFun, List.disjoint_cons_left, List.mem_cons, List.not_mem_nil, or_false, List.disjoint_nil_left, and_true, not_or]
    exact ⟨⟨fun e => hij (It_inj h _ _ (by omega) (by omega) (h2_inj e)), (h1_ne_h2 _ _).symm⟩, h1_ne_h2 _ _,
      fun e => hij (by have := It_inj h _ _ (by omega) (by omega) (h1_inj e); omega)⟩

/-! ### The part through the cells -/

/-- from the side of the cell `x` (entering in direction `h`) through the cells reached by the steps `gs`, leaving in direction `z` -/
def gam (x : Cell) (h : Fin 4) : List (Fin 4) → Fin 4 → List Dart
  | [], z => [ins x h, sp x z]
  | g :: gs, z => ins x h :: sp x g :: gam (x + dir g) g gs z
def cells (x : Cell) : List (Fin 4) → List Cell
  | [] => [x]
  | g :: gs => x :: cells (x + dir g) gs
def fin (x : Cell) : List (Fin 4) → Cell
  | [] => x
  | g :: gs => fin (x + dir g) gs

theorem ce_step (x : Cell) (g : Fin 4) : (ins (x + dir g) g).1 = dest (sp x g) := by
  obtain ⟨x, y⟩ := x; fin_cases g <;> simp [ins, sp, ce, dest, dir] <;> omega

theorem gam_sum (f : Cell → ℤ) (z : Fin 4) : ∀ gs x h, ((gam x h gs z).map fun d => f (dest d) - f d.1).sum = f (ce (fin x gs) + dir z) - f (ce x - dir h) := by
  intro gs; induction gs with
  | nil => intro x h; simp only [gam, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, dest_ins, dest_sp, fin]; show _ - f (ce x - dir h) + (_ - f (ce x) + _) = _; ring
  | cons g gs ih =>
      intro x h
      have := ce_step x g
      change ce (x + dir g) - dir g = ce x + dir g at this
      simp only [gam, List.map_cons, List.sum_cons, ih, dest_ins, dest_sp, fin, this]
      show _ - f (ce x - dir h) + (_ - f (ce x) + _) = _; ring

/-- a dart of the curve in the cell `y`, `y` on the path -/
theorem mem_gam {z : Fin 4} {e : Dart} : ∀ gs x h, e ∈ gam x h gs z → ∃ y ∈ cells x gs, ∃ k, e = sp y k ∨ e = ins y k := by
  intro gs; induction gs with
  | nil =>
      intro x h he; simp only [gam, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact ⟨x, by simp [cells], _, .inr rfl⟩
      · exact ⟨x, by simp [cells], _, .inl rfl⟩
  | cons g gs ih =>
      intro x h he; simp only [gam, List.mem_cons] at he
      rcases he with rfl | rfl | he
      · exact ⟨x, by simp [cells], _, .inr rfl⟩
      · exact ⟨x, by simp [cells], _, .inl rfl⟩
      · obtain ⟨y, hy, h⟩ := ih _ _ he; exact ⟨y, by simp [cells, hy], h⟩

/-! ### The area of the second part -/

/-- `A` = sum of `dd2` over a path of `N` unit steps from `S` to `E` -/
def PathArea (S E : Cell) (A N : ℤ) : Prop := ∃ H V : ℤ, 0 ≤ H ∧ 0 ≤ V ∧ H + V = N ∧ |A + det E S| ≤ H * V ∧ |E.1 - S.1| ≤ H ∧ |E.2 - S.2| ≤ V

theorem PathArea.step {S E : Cell} {A N : ℤ} (hp : PathArea S E A N) (d : Dart) (hd : dest d = S) : PathArea d.1 E (dd2 d + A) (N + 1) := by
  obtain ⟨H, V, hH, hV, hN, hA, h1, h2⟩ := hp
  have hS : d.1 = S - dir d.2 := by rw [← hd]; simp [dest]
  unfold dd2; rw [hd, hS]
  obtain ⟨⟨x, y⟩, h⟩ := d
  obtain ⟨s, t⟩ := S; obtain ⟨u, v⟩ := E
  simp only [det, abs_le] at *
  fin_cases h
  · refine ⟨H + 1, V, by omega, hV, by omega, ?_, ?_, ?_⟩ <;> simp [dir, det, abs_le] at * <;> constructor <;> nlinarith
  · refine ⟨H, V + 1, hH, by omega, by omega, ?_, ?_, ?_⟩ <;> simp [dir, det, abs_le] at * <;> constructor <;> nlinarith
  · refine ⟨H + 1, V, by omega, hV, by omega, ?_, ?_, ?_⟩ <;> simp [dir, det, abs_le] at * <;> constructor <;> nlinarith
  · refine ⟨H, V + 1, hH, by omega, by omega, ?_, ?_, ?_⟩ <;> simp [dir, det, abs_le] at * <;> constructor <;> nlinarith

theorem gam_area (z : Fin 4) : ∀ gs x h, PathArea (ce x - dir h) (ce (fin x gs) + dir z) ((gam x h gs z).map dd2).sum (2 * (cells x gs).length) := by
  have h0 : ∀ E : Cell, PathArea E E 0 0 := fun E => ⟨0, 0, by simp⟩
  intro gs; induction gs with
  | nil =>
      intro x h
      have := ((h0 (ce x + dir z)).step (sp x z) (dest_sp _ _)).step (ins x h) (dest_ins _ _)
      change PathArea (ce x - dir h) _ _ _ at this
      simpa [gam, cells, fin] using this
  | cons g gs ih =>
      intro x h
      have := ((ih (x + dir g) g).step (sp x g) (ce_step x g).symm).step (ins x h) (dest_ins _ _)
      change PathArea (ce x - dir h) _ _ _ at this
      simp only [gam, cells, fin, List.map_cons, List.sum_cons, List.length_cons]
      have e : (2 * ((cells (x + dir g) gs).length + 1 : ℕ) : ℤ) = 2 * (cells (x + dir g) gs).length + 1 + 1 := by push_cast; ring
      rw [e]; exact this

theorem PathArea.bound {S E : Cell} {A : ℤ} {m : ℤ} (hp : PathArea S E A (2 * m)) : |A + det E S| ≤ m ^ 2 := by
  obtain ⟨H, V, _, _, hN, hA, _, _⟩ := hp
  refine hA.trans ?_
  nlinarith [sq_nonneg (H - V)]

end Fences

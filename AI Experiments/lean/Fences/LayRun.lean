import Fences.LayPlace

/-!
# From the blocks of an arrangement to the sequence of the pieces of a run
-/

namespace Fences.Lay
open Finset Fast

def flatB (b : Blk) : List Sl := (List.replicate b.m b.st).flatten
def flatR (bl : List Blk) : List Sl := (bl.map flatB).flatten

theorem chainB_iff {f : Sl → Sl → Bool} : ∀ l : List Sl, chainB f l = true ↔ List.IsChain (fun a b => f a b = true) l
  | [] => by simp [chainB]
  | [a] => by simp [chainB]
  | a :: b :: l => by rw [chainB, Bool.and_eq_true, chainB_iff (b :: l), List.isChain_cons_cons]

theorem getLastD_mem {l : List Sl} (h : l ≠ []) : ∀ y, l.getLast? = some y ↔ l.getLastD default = y := by
  intro y; rw [List.getLast?_eq_some_getLast h, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast h]; simp
theorem headD_mem {l : List Sl} (h : l ≠ []) : ∀ y, l.head? = some y ↔ l.headD default = y := by
  intro y; cases l with
  | nil => exact absurd rfl h
  | cons a l => simp

structure BOK (S : ℕ) (b : Blk) : Prop where
  m : 0 < b.m
  ne : b.st ≠ []
  ch : List.IsChain (fun x y => compat x y = true) b.st
  wrap : b.m = 1 ∨ compat (b.st.getLastD default) (b.st.headD default) = true
  dir : (∀ x ∈ b.st, 0 ≤ x.dy) ∨ ∀ x ∈ b.st, x.dy ≤ 0
  wide : ∀ x ∈ b.st, Wide S x

theorem blk_ok {S : ℕ} {b : Blk} (h : b.ok S = true) : BOK S b := by
  simp only [Blk.ok, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true, Nat.ble_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨h1, h2, (chainB_iff _).mp h3, h4, h5, fun x hx => ⟨(h6 x hx).1.1.1, (h6 x hx).1.1.2, (h6 x hx).1.2⟩⟩

theorem flatB_ne {S : ℕ} {b : Blk} (h : BOK S b) : flatB b ≠ [] := by
  unfold flatB; obtain ⟨m, hm⟩ : ∃ m, b.m = m + 1 := ⟨b.m - 1, by have := h.m; omega⟩
  rw [hm, List.replicate_succ, List.flatten_cons]; simp [h.ne]

theorem flatB_head {S : ℕ} {b : Blk} (h : BOK S b) : (flatB b).head? = some (b.st.headD default) := by
  unfold flatB; obtain ⟨m, hm⟩ : ∃ m, b.m = m + 1 := ⟨b.m - 1, by have := h.m; omega⟩
  rw [hm, List.replicate_succ, List.flatten_cons]
  have := h.ne; cases hs : b.st with
  | nil => exact absurd hs this
  | cons a l => simp

theorem flatB_last {S : ℕ} {b : Blk} (h : BOK S b) : (flatB b).getLast? = some (b.st.getLastD default) := by
  unfold flatB; obtain ⟨m, hm⟩ : ∃ m, b.m = m + 1 := ⟨b.m - 1, by have := h.m; omega⟩
  rw [hm, List.replicate_succ', List.flatten_append, List.flatten_singleton, List.getLast?_append_of_ne_nil _ h.ne]
  exact (getLastD_mem h.ne _).mpr rfl

theorem flatB_mem {b : Blk} {x : Sl} (h : x ∈ flatB b) : x ∈ b.st := by
  unfold flatB at h; obtain ⟨l, hl, hx⟩ := List.mem_flatten.mp h
  rwa [(List.mem_replicate.mp hl).2] at hx

theorem flatB_chain {S : ℕ} {b : Blk} (h : BOK S b) : List.IsChain (fun x y => compat x y = true) (flatB b) := by
  unfold flatB
  refine (List.isChain_flatten (fun hm => h.ne (List.mem_replicate.mp hm).2.symm)).mpr ⟨fun l hl => by rw [(List.mem_replicate.mp hl).2]; exact h.ch, ?_⟩
  rcases h.wrap with h1 | h1
  · rw [h1]; simp
  · refine List.isChain_replicate_of_rel _ ?_
    intro x hx y hy
    rw [Option.mem_def, getLastD_mem h.ne] at hx; rw [Option.mem_def, headD_mem h.ne] at hy
    rw [← hx, ← hy]; exact h1

structure ROK (S : ℕ) (xs : List Sl) : Prop where
  wide : ∀ x ∈ xs, Wide S x
  ch : List.IsChain (fun x y => compat x y = true) xs
  ne : xs ≠ []
  first : ∀ y, xs.head? = some y → firstOK y = true
  last : ∀ y, xs.getLast? = some y → lastOK y = true

theorem run_ok {S : ℕ} {r : RunL} (h : r.ok S = true) : ROK S (flatR r.bl) ∧ ∀ b ∈ r.bl, BOK S b := by
  simp only [RunL.ok, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have hb : ∀ b ∈ r.bl, BOK S b := fun b hb => blk_ok (h1 b hb)
  refine ⟨?_, hb⟩
  generalize r.bl = bl at *
  have hne : [] ∉ bl.map flatB := by
    intro hm; obtain ⟨b, hb', e⟩ := List.mem_map.mp hm; exact flatB_ne (hb b hb') e
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx; unfold flatR at hx
    obtain ⟨l, hl, hx⟩ := List.mem_flatten.mp hx; obtain ⟨b, hb', rfl⟩ := List.mem_map.mp hl
    exact (hb b hb').wide x (flatB_mem hx)
  · unfold flatR
    refine (List.isChain_flatten hne).mpr ⟨fun l hl => ?_, ?_⟩
    · obtain ⟨b, hb', rfl⟩ := List.mem_map.mp hl; exact flatB_chain (hb b hb')
    · rw [List.isChain_map]
      clear h1 h3 h4 h5 hne
      induction bl with
      | nil => exact .nil
      | cons a bl ih =>
          cases bl with
          | nil => exact .singleton _
          | cons b bl =>
              simp only [linkB, Bool.and_eq_true] at h2
              refine List.isChain_cons_cons.mpr ⟨?_, ih h2.2 fun c hc => hb c (List.mem_cons_of_mem _ hc)⟩
              intro x hx y hy
              rw [flatB_last (hb a (by simp)), Option.mem_def, Option.some.injEq] at hx
              rw [flatB_head (hb b (by simp)), Option.mem_def, Option.some.injEq] at hy
              rw [← hx, ← hy]; exact h2.1
  · cases bl with
    | nil => exact absurd rfl h3
    | cons b bl => unfold flatR; rw [List.map_cons, List.flatten_cons]; simp [flatB_ne (hb b (by simp))]
  · intro y hy
    cases bl with
    | nil => exact absurd rfl h3
    | cons b bl =>
        unfold flatR at hy
        rw [List.map_cons, List.flatten_cons, List.head?_append, flatB_head (hb b (by simp))] at hy
        simp only [Option.some_or, Option.some.injEq] at hy
        rw [← hy]; exact h4
  · intro y hy
    obtain ⟨bl', b, rfl⟩ : ∃ l b, bl = l ++ [b] := ⟨_, _, (List.dropLast_append_getLast h3).symm⟩
    unfold flatR at hy
    rw [List.map_append, List.flatten_append, List.map_singleton, List.flatten_singleton, List.getLast?_append_of_ne_nil _ (flatB_ne (hb b (by simp))),
      flatB_last (hb b (by simp)), Option.some.injEq] at hy
    rw [← hy]; simpa using h5

/-! ### Vertices, area and boxes -/

theorem perV_cons (v : CC) (x : Sl) (st : List Sl) : perV v (x :: st) = perV (nx x v) st := rfl
theorem perV_append (v : CC) (a b : List Sl) : perV v (a ++ b) = perV (perV v a) b := List.foldl_append
theorem perA_cons (v : CC) (x : Sl) (st : List Sl) : perA v (x :: st) = det2 (2 * v.1, 2 * v.2 + 1) (2 * (nx x v).1, 2 * (nx x v).2 + 1) + perA (nx x v) st := rfl
theorem perA_append (a b : List Sl) : ∀ v, perA v (a ++ b) = perA v a + perA (perV v a) b := by
  induction a with
  | nil => intro v; simp [perA, perV]
  | cons x a ih => intro v; rw [List.cons_append, perA_cons, ih, perA_cons, perV_cons]; ring

theorem perV_add (st : List Sl) : ∀ v w : CC, perV (v + w) st = perV v st + w := by
  induction st with
  | nil => intro v w; rfl
  | cons x st ih =>
      intro v w
      rw [perV_cons, perV_cons, ← ih]; congr 1; ext <;> simp [nx] <;> ring

theorem perV_zero (st : List Sl) (v : CC) : perV v st = v + perV (0, 0) st := by
  have := perV_add st (0, 0) v
  rw [show ((0, 0) : CC) + v = v by ext <;> simp] at this; rw [this, add_comm]

theorem perA_shift (st : List Sl) : ∀ v w : CC, perA (v + w) st = perA v st + 2 * det2 w (2 * ((perV v st).1 - v.1), 2 * ((perV v st).2 - v.2)) := by
  induction st with
  | nil => intro v w; simp [perA, perV, det2]
  | cons x st ih =>
      intro v w
      have e : nx x (v + w) = nx x v + w := by ext <;> simp [nx] <;> ring
      rw [perA_cons, perA_cons, e, ih, perV_cons]
      simp only [det2, Prod.fst_add, Prod.snd_add, nx]; ring

theorem rep_spec' (st : List Sl) : ∀ (m : ℕ) (v : CC), perV v (List.replicate m st).flatten = (v.1 + m * (perV (0, 0) st).1, v.2 + m * (perV (0, 0) st).2) ∧
    perA v (List.replicate m st).flatten = m * perA v st := by
  intro m; induction m with
  | zero => intro v; simp [perV, perA]
  | succ m ih =>
      intro v
      rw [List.replicate_succ, List.flatten_cons, perV_append, perA_append]
      obtain ⟨h1, h2⟩ := ih (perV v st)
      rw [h1, h2]
      have e := perV_zero st v
      constructor
      · rw [e]; ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> push_cast <;> ring
      · have : perA (perV v st) st = perA v st := by
          conv_lhs => rw [e]
          rw [perA_shift, e]; simp only [det2, Prod.fst_add, Prod.snd_add]; ring
        rw [this]; push_cast; ring

/-- the pieces with their start vertices -/
def posn : List Sl → CC → List (Sl × CC)
  | [], _ => []
  | x :: xs, u => (x, u) :: posn xs (nx x u)

theorem posn_append (a b : List Sl) : ∀ u, posn (a ++ b) u = posn a u ++ posn b (perV u a) := by
  induction a with
  | nil => intro u; rfl
  | cons x a ih => intro u; rw [List.cons_append, posn, ih, posn, perV_cons]; rfl

def Rect.sub (a b : Rect) : Prop := b.x0 ≤ a.x0 ∧ a.x1 ≤ b.x1 ∧ b.y0 ≤ a.y0 ∧ a.y1 ≤ b.y1

theorem InBox.mono {a b : Rect} {C E : CS} (h : InBox a C E) (hs : a.sub b) : InBox b C E := by
  intro c hc; have := h c hc; unfold Rect.sub at hs; omega

theorem posn_mono {xs : List Sl} : ∀ {u : CC}, ((∀ x ∈ xs, 0 ≤ x.dy) ∨ ∀ x ∈ xs, x.dy ≤ 0) →
    (u.1 ≤ (perV u xs).1 ∧ ((∀ x ∈ xs, 0 ≤ x.dy) → u.2 ≤ (perV u xs).2) ∧ ((∀ x ∈ xs, x.dy ≤ 0) → (perV u xs).2 ≤ u.2)) ∧
    ∀ q ∈ posn xs u, u.1 ≤ q.2.1 ∧ (nx q.1 q.2).1 ≤ (perV u xs).1 ∧ min u.2 (perV u xs).2 ≤ min q.2.2 (nx q.1 q.2).2 ∧ max q.2.2 (nx q.1 q.2).2 ≤ max u.2 (perV u xs).2 := by
  induction xs with
  | nil => intro u _; simp [perV, posn]
  | cons x xs ih =>
      intro u hd
      have hd' : (∀ y ∈ xs, 0 ≤ y.dy) ∨ ∀ y ∈ xs, y.dy ≤ 0 := by
        rcases hd with h | h; exacts [.inl fun y hy => h y (by simp [hy]), .inr fun y hy => h y (by simp [hy])]
      obtain ⟨⟨a1, a2, a3⟩, h2⟩ := ih (u := nx x u) hd'
      rw [perV_cons]
      have e1 : (nx x u).1 = u.1 + x.W := rfl
      have e2 : (nx x u).2 = u.2 + x.dy := rfl
      refine ⟨⟨by omega, fun h => ?_, fun h => ?_⟩, fun q hq => ?_⟩
      · have := a2 fun y hy => h y (by simp [hy]); have := h x (by simp); omega
      · have := a3 fun y hy => h y (by simp [hy]); have := h x (by simp); omega
      · have hv : (u.2 ≤ (nx x u).2 ∧ (nx x u).2 ≤ (perV (nx x u) xs).2) ∨ ((nx x u).2 ≤ u.2 ∧ (perV (nx x u) xs).2 ≤ (nx x u).2) := by
          rcases hd with h | h
          · left; have := a2 fun y hy => h y (by simp [hy]); have := h x (by simp); omega
          · right; have := a3 fun y hy => h y (by simp [hy]); have := h x (by simp); omega
        rw [posn] at hq
        rcases List.mem_cons.mp hq with rfl | hq
        · simp only; omega
        · have := h2 q hq; omega

theorem perE_ge (n : ℕ) : ∀ (st : List Sl) (e : ℤ), e ≤ st.foldl (fun e s => max e (extE n s.W s.H)) e ∧ ∀ x ∈ st, extE n x.W x.H ≤ st.foldl (fun e s => max e (extE n s.W s.H)) e := by
  intro st; induction st with
  | nil => intro e; simp
  | cons a st ih =>
      intro e; obtain ⟨h1, h2⟩ := ih (max e (extE n a.W a.H))
      refine ⟨(le_max_left _ _).trans h1, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      exacts [(le_max_right _ _).trans h1, h2 x hx]

theorem posn_fst : ∀ (xs : List Sl) (u : CC), ∀ q ∈ posn xs u, q.1 ∈ xs := by
  intro xs; induction xs with
  | nil => intro u q hq; simp [posn] at hq
  | cons x xs ih => intro u q hq; rw [posn] at hq; rcases List.mem_cons.mp hq with rfl | hq; exacts [by simp, by simp [ih _ q hq]]

theorem runW_spec {n S : ℕ} : ∀ (bl : List Blk) (v : CC) (a : ℤ) (R : List Rect), (∀ b ∈ bl, BOK S b) →
    (runW n S bl v a R).1 = perV v (flatR bl) ∧ (runW n S bl v a R).2.1 = a + perA v (flatR bl) ∧
    (∀ r ∈ R, r ∈ (runW n S bl v a R).2.2) ∧ ∀ q ∈ posn (flatR bl) v, ∃ r ∈ (runW n S bl v a R).2.2, (boxS n S q.1 q.2).sub r := by
  intro bl; induction bl with
  | nil => intro v a R _; simp [runW, flatR, perV, perA, posn]
  | cons b bl ih =>
      intro v a R hb
      have hB := hb b (by simp)
      have e0 : flatR (b :: bl) = flatB b ++ flatR bl := rfl
      obtain ⟨p1, p2⟩ := rep_spec' b.st b.m v
      have e1 : perV v (flatB b) = (v.1 + (b.m : ℤ) * (perV (0, 0) b.st).1, v.2 + (b.m : ℤ) * (perV (0, 0) b.st).2) := p1
      have e2 := congrArg Prod.fst e1; have e3 := congrArg Prod.snd e1; simp only at e2 e3
      unfold runW
      simp only
      rw [← e1, ← e2, ← e3]
      obtain ⟨h1, h2, h3, h4⟩ := ih (perV v (flatB b)) (a + (b.m : ℤ) * perA v b.st)
        (⟨v.1 - S - 1, (perV v (flatB b)).1 + S, min v.2 (perV v (flatB b)).2 - perE n b.st, max v.2 (perV v (flatB b)).2 + perE n b.st⟩ :: R)
        fun c hc => hb c (List.mem_cons_of_mem _ hc)
      rw [e0, perV_append, perA_append, posn_append]
      refine ⟨h1, ?_, fun r hr => h3 r (List.mem_cons_of_mem _ hr), fun q hq => ?_⟩
      · rw [h2, show perA v (flatB b) = b.m * perA v b.st from p2]; ring
      · rcases List.mem_append.mp hq with hq | hq
        · refine ⟨_, h3 _ List.mem_cons_self, ?_⟩
          have hd : (∀ x ∈ flatB b, 0 ≤ x.dy) ∨ ∀ x ∈ flatB b, x.dy ≤ 0 := by
            rcases hB.dir with h | h; exacts [.inl fun x hx => h x (flatB_mem hx), .inr fun x hx => h x (flatB_mem hx)]
          have g1 := (posn_mono (u := v) hd).2 q hq
          have g2 := (perE_ge n b.st 0).2 q.1 (flatB_mem (posn_fst _ _ q hq))
          unfold Rect.sub boxS perE; simp only; omega
        · exact h4 q hq

end Fences.Lay

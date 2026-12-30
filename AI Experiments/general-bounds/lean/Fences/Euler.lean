import Fences.Statement
import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sum

/-!
# Euler characteristic of finite sets of cells, as a sum of corner terms

At a vertex `v` with exactly two diagonal cells of `X`, the predicate `J v` says whether these are joined.
`corner` is `+1, 0, -1` for 1, 2 adjacent, 3 cells and `±2` for a diagonal pair (joined: `-2`).
* `T_le`: if `X` is nonempty and connected, the sum of all corner terms is at most 4.
* `le_T`: if `X` is nonempty and its complement is connected (with the opposite joining rule), it is at least 4.
No Jordan curve theorem is used: a connected graph on `V` nodes has at least `V - 1` edges.
-/

namespace Fences
open Finset

/-- the four cells around the vertex `v` (lower left corner of the cell `v`), counterclockwise from NE -/
def quad (v : Cell) (k : Fin 4) : Cell :=
  match k with
  | 0 => v
  | 1 => (v.1 - 1, v.2)
  | 2 => (v.1 - 1, v.2 - 1)
  | 3 => (v.1, v.2 - 1)

def corner (a b c d j : Bool) : ℤ :=
  match a, b, c, d with
  | true, false, false, false => 1
  | false, true, false, false => 1
  | false, false, true, false => 1
  | false, false, false, true => 1
  | true, true, true, false => -1
  | true, true, false, true => -1
  | true, false, true, true => -1
  | false, true, true, true => -1
  | true, false, true, false => if j then -2 else 2
  | false, true, false, true => if j then -2 else 2
  | _, _, _, _ => 0

/-- corner term of `X` at `v` -/
def ct (X : Finset Cell) (J : Cell → Bool) (v : Cell) : ℤ :=
  corner (quad v 0 ∈ X) (quad v 1 ∈ X) (quad v 2 ∈ X) (quad v 3 ∈ X) (J v)

/-- the vertices touched by `X` -/
def verts (X : Finset Cell) : Finset Cell :=
  X ∪ X.image (fun c => (c.1 + 1, c.2)) ∪ X.image (fun c => (c.1 + 1, c.2 + 1)) ∪ X.image (fun c => (c.1, c.2 + 1))

theorem mem_verts {X : Finset Cell} {v : Cell} : v ∈ verts X ↔ ∃ k, quad v k ∈ X := by
  obtain ⟨x, y⟩ := v
  simp only [verts, mem_union, mem_image, Fin.exists_fin_succ, quad, Prod.mk.injEq, Prod.exists]
  constructor
  · rintro (((h | ⟨a, b, h, rfl, rfl⟩) | ⟨a, b, h, rfl, rfl⟩) | ⟨a, b, h, rfl, rfl⟩)
    · exact .inl h
    · right; left; simpa using h
    · right; right; left; simpa using h
    · right; right; right; left; simpa using h
  · rintro (h | h | h | h | ⟨k, _⟩)
    · exact .inl (.inl (.inl h))
    · exact .inl (.inl (.inr ⟨_, _, h, by simp, rfl⟩))
    · exact .inl (.inr ⟨_, _, h, by simp, by simp⟩)
    · exact .inr ⟨_, _, h, rfl, by simp⟩
    · exact k.elim0

theorem ct_eq_zero {X : Finset Cell} {J : Cell → Bool} {v : Cell} (h : v ∉ verts X) : ct X J v = 0 := by
  rw [mem_verts] at h; push Not at h
  simp [ct, h, corner]

/-- total turning / four times the Euler characteristic -/
def T (X : Finset Cell) (J : Cell → Bool) : ℤ := ∑ v ∈ verts X, ct X J v

theorem T_eq {X W : Finset Cell} (J : Cell → Bool) (h : verts X ⊆ W) : T X J = ∑ v ∈ W, ct X J v :=
  Finset.sum_subset h fun _ _ hv => ct_eq_zero hv

/-- horizontal pairs, vertical pairs, full vertices, joined diagonal vertices -/
def hp (X : Finset Cell) : Finset Cell := X.filter fun c => (c.1 + 1, c.2) ∈ X
def vp (X : Finset Cell) : Finset Cell := X.filter fun c => (c.1, c.2 + 1) ∈ X
def full (X : Finset Cell) : Finset Cell := (hp X).filter fun c => (c.1, c.2 - 1) ∈ hp X
def IsDiag (X : Finset Cell) (v : Cell) : Prop :=
  (quad v 0 ∈ X ∧ quad v 1 ∉ X ∧ quad v 2 ∈ X ∧ quad v 3 ∉ X) ∨ (quad v 0 ∉ X ∧ quad v 1 ∈ X ∧ quad v 2 ∉ X ∧ quad v 3 ∈ X)
instance (X : Finset Cell) : DecidablePred (IsDiag X) := fun v => by unfold IsDiag; infer_instance
def dg (X : Finset Cell) (J : Cell → Bool) : Finset Cell := (verts X).filter fun v => IsDiag X v ∧ J v = true

theorem count_shift {X W : Finset Cell} (h : verts X ⊆ W) (A : Finset Cell) (k : Fin 4) (hA : A ⊆ X) :
    ∑ v ∈ W, (if quad v k ∈ A then (1 : ℤ) else 0) = A.card := by
  rw [Finset.sum_boole]
  congr 1
  refine Finset.card_bij (fun v _ => quad v k) (fun v hv => (mem_filter.mp hv).2) ?_ ?_
  · rintro ⟨a, b⟩ _ ⟨c, d⟩ _ e
    fin_cases k <;> simpa [quad] using e
  · intro c hc
    have : ∃ v, quad v k = c := by
      fin_cases k
      · exact ⟨c, rfl⟩
      · exact ⟨(c.1 + 1, c.2), by simp [quad]⟩
      · exact ⟨(c.1 + 1, c.2 + 1), by simp [quad]⟩
      · exact ⟨(c.1, c.2 + 1), by simp [quad]⟩
    obtain ⟨v, rfl⟩ := this
    exact ⟨v, mem_filter.mpr ⟨h (mem_verts.mpr ⟨k, hA hc⟩), hc⟩, rfl⟩

theorem T_count (X : Finset Cell) (J : Cell → Bool) :
    T X J = 4 * (X.card - (hp X).card - (vp X).card - (dg X J).card + (full X).card) := by
  have hs : verts X ⊆ verts X := Finset.Subset.refl _
  have hh : hp X ⊆ X := filter_subset _ _
  have hv : vp X ⊆ X := filter_subset _ _
  have hf : full X ⊆ X := (filter_subset _ _).trans hh
  have hd : ((dg X J).card : ℤ) = ∑ v ∈ verts X, if (IsDiag X v ∧ J v = true) then (1 : ℤ) else 0 := by
    rw [Finset.sum_boole]; rfl
  have key : ∀ v, ct X J v = ((if quad v 0 ∈ X then (1 : ℤ) else 0) + (if quad v 1 ∈ X then (1 : ℤ) else 0)
      + (if quad v 2 ∈ X then (1 : ℤ) else 0) + (if quad v 3 ∈ X then (1 : ℤ) else 0))
      - 2 * ((if quad v 1 ∈ hp X then (1 : ℤ) else 0) + (if quad v 2 ∈ hp X then (1 : ℤ) else 0))
      - 2 * ((if quad v 3 ∈ vp X then (1 : ℤ) else 0) + (if quad v 2 ∈ vp X then (1 : ℤ) else 0))
      - 4 * (if (IsDiag X v ∧ J v = true) then (1 : ℤ) else 0) + 4 * (if quad v 1 ∈ full X then (1 : ℤ) else 0) := by
    intro v
    have e1 : quad v 1 ∈ hp X ↔ quad v 1 ∈ X ∧ quad v 0 ∈ X := by simp [hp, quad]
    have e2 : quad v 2 ∈ hp X ↔ quad v 2 ∈ X ∧ quad v 3 ∈ X := by simp [hp, quad]
    have e3 : quad v 3 ∈ vp X ↔ quad v 3 ∈ X ∧ quad v 0 ∈ X := by simp [vp, quad]
    have e4 : quad v 2 ∈ vp X ↔ quad v 2 ∈ X ∧ quad v 1 ∈ X := by simp [vp, quad]
    have e5 : quad v 1 ∈ full X ↔ quad v 1 ∈ hp X ∧ quad v 2 ∈ hp X := by simp [full, quad]
    simp only [e5, e1, e2, e3, e4]
    unfold ct IsDiag
    by_cases h0 : quad v 0 ∈ X <;> by_cases h1 : quad v 1 ∈ X <;> by_cases h2 : quad v 2 ∈ X <;>
    by_cases h3 : quad v 3 ∈ X <;> cases J v <;> simp [h0, h1, h2, h3, corner]
  unfold T
  rw [Finset.sum_congr rfl fun v _ => key v]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, count_shift hs X _ (Finset.Subset.refl _),
    count_shift hs _ _ hh, count_shift hs _ _ hv, count_shift hs _ _ hf, ← hd]
  ring

/-! ### Connected sets have at least `card - 1` edges -/

section
variable {V ε : Type} [DecidableEq V]

def Link (E : Finset ε) (a b : ε → V) (u w : V) : Prop := ∃ e ∈ E, (a e = u ∧ b e = w) ∨ (a e = w ∧ b e = u)

theorem card_le_of_links (X : Finset V) (E : Finset ε) (a b : ε → V) (hX : X.Nonempty)
    (hE : ∀ e ∈ E, a e ∈ X ∧ b e ∈ X)
    (h : ∀ x ∈ X, ∀ y ∈ X, Relation.ReflTransGen (Link E a b) x y) : X.card ≤ E.card + 1 := by
  classical
  let G : SimpleGraph X := SimpleGraph.fromEdgeSet
    ((E.attach.image fun e => s(⟨a e.1, (hE e.1 e.2).1⟩, ⟨b e.1, (hE e.1 e.2).2⟩) : Finset (Sym2 X)) : Set (Sym2 X))
  have hc : G.Connected := by
    have : Nonempty X := ⟨⟨hX.choose, hX.choose_spec⟩⟩
    refine ⟨fun x y => ?_⟩
    have : ∀ z, Relation.ReflTransGen (Link E a b) x.1 z → ∃ hz : z ∈ X, G.Reachable x ⟨z, hz⟩ := by
      intro z hz
      induction hz with
      | refl => exact ⟨x.2, SimpleGraph.Reachable.refl _⟩
      | tail _ hs ih =>
          obtain ⟨hu, hr⟩ := ih
          obtain ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hs
          · refine ⟨(hE e he).2, hr.trans ?_⟩
            by_cases hab : a e = b e
            · have : (⟨a e, hu⟩ : X) = ⟨b e, (hE e he).2⟩ := Subtype.ext hab
              rw [this]
            · refine SimpleGraph.Adj.reachable ?_
              rw [SimpleGraph.fromEdgeSet_adj]
              refine ⟨?_, fun h => hab (congrArg Subtype.val h)⟩
              simp only [coe_image, Set.mem_image, mem_coe, mem_attach, true_and, Subtype.exists]
              exact ⟨e, he, rfl⟩
          · refine ⟨(hE e he).1, hr.trans ?_⟩
            by_cases hab : a e = b e
            · have : (⟨b e, hu⟩ : X) = ⟨a e, (hE e he).1⟩ := Subtype.ext hab.symm
              rw [this]
            · refine SimpleGraph.Adj.reachable (SimpleGraph.Adj.symm ?_)
              rw [SimpleGraph.fromEdgeSet_adj]
              refine ⟨?_, fun h => hab (congrArg Subtype.val h)⟩
              simp only [coe_image, Set.mem_image, mem_coe, mem_attach, true_and, Subtype.exists]
              exact ⟨e, he, rfl⟩
    exact (this y.1 (h _ x.2 _ y.2)).2
  have h1 := hc.card_vert_le_card_edgeSet_add_one
  have h2 : Nat.card G.edgeSet ≤ E.card := by
    rw [SimpleGraph.edgeSet_fromEdgeSet, Nat.card_coe_set_eq]
    refine (Set.ncard_le_ncard Set.sdiff_subset (Finset.finite_toSet _)).trans ?_
    rw [Set.ncard_coe_finset]
    exact Finset.card_image_le.trans (by simp)
  have h3 : Nat.card X = X.card := by simp
  omega
end

/-! ### The reduced edge set -/

/-- a step inside a set: an edge neighbour, or a diagonal neighbour at a joining vertex -/
def Step (J : Cell → Bool) (a b : Cell) : Prop :=
  Adj4 a b ∨ ∃ v k, J v = true ∧ a = quad v k ∧ b = quad v (k + 2)

def ConnectedJ (J : Cell → Bool) (X : Finset Cell) : Prop :=
  ∀ p ∈ X, ∀ q ∈ X, Relation.ReflTransGen (fun a b => a ∈ X ∧ b ∈ X ∧ Step J a b) p q

theorem adj4_iff {a b : Cell} : Adj4 a b ↔
    b = (a.1 + 1, a.2) ∨ a = (b.1 + 1, b.2) ∨ b = (a.1, a.2 + 1) ∨ a = (b.1, b.2 + 1) := by
  obtain ⟨x, y⟩ := a; obtain ⟨z, w⟩ := b
  simp only [Adj4, Prod.mk.injEq]
  rcases abs_cases (x - z) with ⟨h, _⟩ | ⟨h, _⟩ <;> rcases abs_cases (y - w) with ⟨h', _⟩ | ⟨h', _⟩ <;> rw [h, h'] <;> omega

/-- edge objects: horizontal pairs, vertical pairs, joined diagonal vertices -/
abbrev Obj := Cell ⊕ (Cell ⊕ Cell)
def objA (X : Finset Cell) : Obj → Cell
  | .inl c => c
  | .inr (.inl c) => c
  | .inr (.inr v) => if quad v 0 ∈ X then quad v 0 else quad v 1
def objB (X : Finset Cell) : Obj → Cell
  | .inl c => (c.1 + 1, c.2)
  | .inr (.inl c) => (c.1, c.2 + 1)
  | .inr (.inr v) => if quad v 0 ∈ X then quad v 2 else quad v 3
def objs (X : Finset Cell) (J : Cell → Bool) (H : Finset Cell) : Finset Obj := H.disjSum ((vp X).disjSum (dg X J))

abbrev Reach (X : Finset Cell) (J : Cell → Bool) (H : Finset Cell) : Cell → Cell → Prop :=
  Relation.ReflTransGen (Link (objs X J H) (objA X) (objB X))

theorem Reach.symm {X : Finset Cell} {J : Cell → Bool} {H : Finset Cell} {a b : Cell} (h : Reach X J H a b) :
    Reach X J H b a := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih =>
      refine Relation.ReflTransGen.head ?_ ih
      obtain ⟨e, he, h | h⟩ := hs
      · exact ⟨e, he, .inr h⟩
      · exact ⟨e, he, .inl h⟩

variable {X : Finset Cell} {J : Cell → Bool} {H : Finset Cell}

theorem reach_h {c : Cell} (h : c ∈ H) : Reach X J H c (c.1 + 1, c.2) :=
  .single ⟨.inl c, by simp [objs, h], .inl ⟨rfl, rfl⟩⟩

theorem reach_v {c : Cell} (h : c ∈ X) (h' : (c.1, c.2 + 1) ∈ X) : Reach X J H c (c.1, c.2 + 1) :=
  .single ⟨.inr (.inl c), by simp [objs, vp, h, h'], .inl ⟨rfl, rfl⟩⟩

theorem exists_low (X : Finset Cell) : ∃ m : ℤ, ∀ c ∈ X, m ≤ c.2 := by
  obtain ⟨m, hm⟩ := (X.image Prod.snd).bddBelow
  exact ⟨m, fun c hc => hm (by simpa using ⟨c.1, by simpa using hc⟩)⟩

/-- A horizontal pair stays connected through the pairs below it. -/
theorem reach_down (x y : ℤ) (hH : ∀ y' ≤ y, (x, y') ∈ hp X \ full X → (x, y') ∈ H)
    (h : (x, y) ∈ hp X) : Reach X J H (x, y) (x + 1, y) := by
  obtain ⟨m, hm⟩ := exists_low X
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = (y - m).toNat := ⟨_, rfl⟩
  induction n generalizing y with
  | zero =>
      by_cases hf : (x, y) ∈ full X
      · have h1 := (mem_filter.mp (mem_filter.mp hf).2).1
        have h2 := hm _ h1; have h3 := hm _ (mem_filter.mp h).1
        simp only at h2 h3; omega
      · exact reach_h (hH y le_rfl (mem_sdiff.mpr ⟨h, hf⟩))
  | succ n ih =>
      by_cases hf : (x, y) ∈ full X
      · have h0 : (x, y - 1) ∈ hp X := (mem_filter.mp hf).2
        have h1 := (mem_filter.mp h0).1
        have h2 := (mem_filter.mp h0).2
        have h3 := (mem_filter.mp h).1
        have h4 := (mem_filter.mp h).2
        have r := ih (y - 1) (fun y' hy' => hH y' (by omega)) h0 (by have := hm _ h1; simp only at this; omega)
        have v1 : Reach X J H (x, y - 1) (x, y) := by
          have := reach_v (J := J) (H := H) h1 (by simpa using h3); simpa using this
        have v2 : Reach X J H (x + 1, y - 1) (x + 1, y) := by
          have := reach_v (J := J) (H := H) h2 (by simpa using h4); simpa using this
        exact (v1.symm.trans r).trans v2
      · exact reach_h (hH y le_rfl (mem_sdiff.mpr ⟨h, hf⟩))

/-- If all horizontal pairs stay connected, so does the whole set. -/
theorem reach_all (hr : ∀ c ∈ hp X, Reach X J H c (c.1 + 1, c.2)) (hc : ConnectedJ J X) :
    ∀ p ∈ X, ∀ q ∈ X, Reach X J H p q := by
  have adj : ∀ a ∈ X, ∀ b ∈ X, Adj4 a b → Reach X J H a b := by
    intro a ha b hb h
    rcases adj4_iff.mp h with rfl | rfl | rfl | rfl
    · exact hr a (mem_filter.mpr ⟨ha, hb⟩)
    · exact (hr b (mem_filter.mpr ⟨hb, ha⟩)).symm
    · exact reach_v ha hb
    · exact (reach_v hb ha).symm
  intro p hp q hq
  have := hc p hp q hq
  clear hp hq
  induction this with
  | refl => exact .refl
  | tail _ hs ih =>
      refine ih.trans ?_
      obtain ⟨ha, hb, h | ⟨v, k, hJ, rfl, rfl⟩⟩ := hs
      · exact adj _ ha _ hb h
      · -- diagonal step: directly, or through a third cell
        have a01 : Adj4 (quad v 0) (quad v 1) := by rw [adj4_iff]; simp [quad]
        have a12 : Adj4 (quad v 1) (quad v 2) := by rw [adj4_iff]; simp [quad]
        have a23 : Adj4 (quad v 2) (quad v 3) := by rw [adj4_iff]; simp [quad]
        have a30 : Adj4 (quad v 3) (quad v 0) := by rw [adj4_iff]; simp [quad]
        have r02 : quad v 0 ∈ X → quad v 2 ∈ X → Reach X J H (quad v 0) (quad v 2) := by
          intro h0 h2
          by_cases h1 : quad v 1 ∈ X
          · exact (adj _ h0 _ h1 a01).trans (adj _ h1 _ h2 a12)
          by_cases h3 : quad v 3 ∈ X
          · exact (adj _ h3 _ h0 a30).symm.trans (adj _ h2 _ h3 a23).symm
          refine .single ⟨.inr (.inr v), ?_, .inl ⟨by simp [objA, h0], by simp [objB, h0]⟩⟩
          simp only [objs, inr_mem_disjSum, dg, mem_filter]
          exact ⟨mem_verts.mpr ⟨0, h0⟩, .inl ⟨h0, h1, h2, h3⟩, hJ⟩
        have r13 : quad v 1 ∈ X → quad v 3 ∈ X → Reach X J H (quad v 1) (quad v 3) := by
          intro h1 h3
          by_cases h0 : quad v 0 ∈ X
          · exact (adj _ h0 _ h1 a01).symm.trans (adj _ h3 _ h0 a30).symm
          by_cases h2 : quad v 2 ∈ X
          · exact (adj _ h1 _ h2 a12).trans (adj _ h2 _ h3 a23)
          refine .single ⟨.inr (.inr v), ?_, .inl ⟨by simp [objA, h0], by simp [objB, h0]⟩⟩
          simp only [objs, inr_mem_disjSum, dg, mem_filter]
          exact ⟨mem_verts.mpr ⟨1, h1⟩, .inr ⟨h0, h1, h2, h3⟩, hJ⟩
        fin_cases k
        · exact r02 ha hb
        · exact r13 ha hb
        · exact (r02 hb ha).symm
        · exact (r13 hb ha).symm

theorem card_bound (hX : X.Nonempty) (hH : H ⊆ hp X) (h : ∀ p ∈ X, ∀ q ∈ X, Reach X J H p q) :
    X.card ≤ H.card + (vp X).card + (dg X J).card + 1 := by
  have := card_le_of_links X (objs X J H) (objA X) (objB X) hX ?_ h
  · simpa [objs, card_disjSum, add_assoc] using this
  · intro e he
    rcases e with c | c | v
    · have : c ∈ hp X := hH (by simpa [objs] using he)
      exact ⟨(mem_filter.mp this).1, (mem_filter.mp this).2⟩
    · have : c ∈ vp X := by simpa [objs] using he
      exact ⟨(mem_filter.mp this).1, (mem_filter.mp this).2⟩
    · have : v ∈ dg X J := by simpa [objs] using he
      obtain ⟨_, h | h, _⟩ := mem_filter.mp this <;> simp [objA, objB, h]

/-- **Upper bound**: a nonempty connected set has total turning at most 4. -/
theorem T_le (hX : X.Nonempty) (hc : ConnectedJ J X) : T X J ≤ 4 := by
  have h := card_bound (H := hp X \ full X) hX sdiff_subset
    (reach_all (fun c hc => reach_down c.1 c.2 (fun _ _ h => h) hc) hc)
  have h2 : (hp X \ full X).card + (full X).card = (hp X).card := card_sdiff_add_card_eq_card (filter_subset _ _)
  rw [T_count]; omega

/-! ### Lower bound -/

theorem col_path {x a b : ℤ} (hab : a ≤ b) (h : ∀ y, a ≤ y → y ≤ b → (x, y) ∈ X) : Reach X J H (x, a) (x, b) := by
  obtain ⟨n, rfl⟩ := Int.le.dest hab
  clear hab
  induction n with
  | zero => simpa using .refl
  | succ n ih =>
      have := reach_v (J := J) (H := H) (h (a + n) (by omega) (by push_cast; omega))
        (by have := h (a + n + 1) (by omega) (by push_cast; omega); simpa using this)
      refine (ih fun y h1 h2 => h y h1 (by push_cast; omega)).trans ?_
      push_cast; rw [← add_assoc]; exact this

theorem row_path {y a b : ℤ} (hab : a ≤ b) (h : ∀ x, a ≤ x → x < b → Reach X J H (x, y) (x + 1, y)) :
    Reach X J H (a, y) (b, y) := by
  obtain ⟨n, rfl⟩ := Int.le.dest hab
  clear hab
  induction n with
  | zero => simpa using .refl
  | succ n ih =>
      refine (ih fun y h1 h2 => h y h1 (by push_cast; omega)).trans ?_
      have := h (a + n) (by omega) (by push_cast; omega)
      push_cast; rw [← add_assoc]; exact this

def box (M : ℤ) : Finset Cell := Icc (-M) M ×ˢ Icc (-M) M

theorem mem_box {M : ℤ} {c : Cell} : c ∈ box M ↔ -M ≤ c.1 ∧ c.1 ≤ M ∧ -M ≤ c.2 ∧ c.2 ≤ M := by
  simp [box, and_assoc]

theorem T_box {M : ℤ} (hM : 0 ≤ M) (J : Cell → Bool) : T (box M) J = 4 := by
  have h1 : hp (box M) = Icc (-M) (M - 1) ×ˢ Icc (-M) M := by
    ext ⟨a, b⟩; simp only [hp, mem_filter, mem_box, mem_product, mem_Icc]; omega
  have h2 : vp (box M) = Icc (-M) M ×ˢ Icc (-M) (M - 1) := by
    ext ⟨a, b⟩; simp only [vp, mem_filter, mem_box, mem_product, mem_Icc]; omega
  have h3 : full (box M) = Icc (-M) (M - 1) ×ˢ Icc (-M + 1) M := by
    ext ⟨a, b⟩; simp only [full, h1, mem_filter, mem_product, mem_Icc]; omega
  have h4 : dg (box M) J = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; rintro ⟨a, b⟩ h
    have := (mem_filter.mp h).2.1
    simp only [IsDiag, quad, mem_box] at this; omega
  rw [T_count, h1, h2, h3, h4, box]
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hM
  simp only [card_product, Int.card_Icc, card_empty]
  have e1 : ((m : ℤ) + 1 - -(m : ℤ)).toNat = 2 * m + 1 := by omega
  have e2 : ((m : ℤ) - 1 + 1 - -(m : ℤ)).toNat = 2 * m := by omega
  have e3 : ((m : ℤ) + 1 - (-(m : ℤ) + 1)).toNat = 2 * m := by omega
  rw [e1, e2, e3]; push_cast; ring

def clamp (M : ℤ) (c : Cell) : Cell := (max (-M) (min M c.1), max (-M) (min M c.2))

def neg (J : Cell → Bool) : Cell → Bool := fun v => !J v

theorem quad_cases (v : Cell) (k : Fin 4) :
    (quad v k = (v.1, v.2) ∧ quad v (k + 2) = (v.1 - 1, v.2 - 1)) ∨ (quad v k = (v.1 - 1, v.2) ∧ quad v (k + 2) = (v.1, v.2 - 1)) ∨
    (quad v k = (v.1 - 1, v.2 - 1) ∧ quad v (k + 2) = (v.1, v.2)) ∨ (quad v k = (v.1, v.2 - 1) ∧ quad v (k + 2) = (v.1 - 1, v.2)) := by
  fin_cases k <;> simp [quad]

theorem T_add_compl {X : Finset Cell} (J : Cell → Bool) {M : ℤ} (hM0 : 0 < M)
    (hM : ∀ c ∈ X, -M < c.1 ∧ c.1 < M ∧ -M < c.2 ∧ c.2 < M) : T X J + T (box M \ X) (neg J) = 4 := by
  have hXB : X ⊆ box M := fun c hc => by have := hM c hc; rw [mem_box]; omega
  have vm : ∀ {A B : Finset Cell}, A ⊆ B → verts A ⊆ verts B := fun h v hv => by
    rw [mem_verts] at *; exact hv.imp fun k hk => h hk
  rw [← T_box hM0.le (neg J), T_eq J (vm hXB), T_eq (neg J) (vm (sdiff_subset : box M \ X ⊆ box M)), T, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases h : ∀ k, quad v k ∈ box M
  · simp only [ct, mem_sdiff, h, neg, true_and]
    by_cases h0 : quad v 0 ∈ X <;> by_cases h1 : quad v 1 ∈ X <;> by_cases h2 : quad v 2 ∈ X <;>
    by_cases h3 : quad v 3 ∈ X <;> cases J v <;> simp [h0, h1, h2, h3, corner]
  · have hx : ∀ k, quad v k ∉ X := by
      intro k hk; apply h; intro k'
      have := hM _ hk
      rw [mem_box]
      rcases quad_cases v k with ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ <;>
      rcases quad_cases v k' with ⟨e', _⟩ | ⟨e', _⟩ | ⟨e', _⟩ | ⟨e', _⟩ <;>
      · rw [e] at this; rw [e']; simp only at *; omega
    simp [ct, mem_sdiff, hx, neg, corner]

def cl1 (M x : ℤ) : ℤ := max (-M) (min M x)

theorem cl1_succ (M x : ℤ) (hM : 0 < M) : cl1 M (x + 1) = cl1 M x ∨ (cl1 M (x + 1) = cl1 M x + 1 ∧ -M ≤ x ∧ x + 1 ≤ M) := by
  unfold cl1; omega

theorem adj4_symm {u v : Cell} (h : Adj4 u v) : Adj4 v u := by rw [adj4_iff] at *; tauto

theorem clamp_adj {M : ℤ} (hM : 0 < M) {a b : Cell} (h : Adj4 a b) :
    clamp M a = clamp M b ∨ Adj4 (clamp M a) (clamp M b) := by
  have key : ∀ x y, (clamp M (x, y) = clamp M (x + 1, y) ∨ Adj4 (clamp M (x, y)) (clamp M (x + 1, y))) ∧
      (clamp M (x, y) = clamp M (x, y + 1) ∨ Adj4 (clamp M (x, y)) (clamp M (x, y + 1))) := by
    intro x y
    have e : ∀ u v, clamp M (u, v) = (cl1 M u, cl1 M v) := fun _ _ => rfl
    simp only [e, adj4_iff]
    constructor
    · rcases cl1_succ M x hM with h | ⟨h, _⟩ <;> rw [h] <;> simp
    · rcases cl1_succ M y hM with h | ⟨h, _⟩ <;> rw [h] <;> simp
  rcases adj4_iff.mp h with rfl | rfl | rfl | rfl
  · exact (key a.1 a.2).1
  · exact (key b.1 b.2).1.imp Eq.symm adj4_symm
  · exact (key a.1 a.2).2
  · exact (key b.1 b.2).2.imp Eq.symm adj4_symm

theorem clamp_step {M : ℤ} (hM : 0 < M) {J : Cell → Bool} {a b : Cell} (h : Step J a b) :
    clamp M a = clamp M b ∨ Adj4 (clamp M a) (clamp M b) ∨ (a ∈ box M ∧ b ∈ box M) := by
  rcases h with h | ⟨v, k, _, rfl, rfl⟩
  · exact (clamp_adj hM h).imp_right .inl
  · have e : ∀ u v, clamp M (u, v) = (cl1 M u, cl1 M v) := fun _ _ => rfl
    have h1 := cl1_succ M (v.1 - 1) hM
    have h2 := cl1_succ M (v.2 - 1) hM
    rw [sub_add_cancel] at h1 h2
    rcases quad_cases v k with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
    · rw [e1, e2, e, e, adj4_iff, mem_box, mem_box]
      rcases h1 with h1 | ⟨h1, h1', h1''⟩ <;> rcases h2 with h2 | ⟨h2, h2', h2''⟩ <;> rw [h1, h2] <;> simp <;> omega

theorem connected_box {X : Finset Cell} {J : Cell → Bool} {M : ℤ} (hM0 : 0 < M)
    (hM : ∀ c ∈ X, -M < c.1 ∧ c.1 < M ∧ -M < c.2 ∧ c.2 < M)
    (hc : ∀ p, p ∉ X → ∀ q, q ∉ X → Relation.ReflTransGen (fun a b => a ∉ X ∧ b ∉ X ∧ Step (neg J) a b) p q) :
    ConnectedJ (neg J) (box M \ X) := by
  set Y := box M \ X with hY
  have memY : ∀ c, c ∈ Y ↔ c ∈ box M ∧ c ∉ X := fun c => mem_sdiff
  have cl_mem : ∀ c, c ∉ X → clamp M c ∈ Y := by
    intro c hc
    rw [memY]
    refine ⟨by rw [mem_box]; simp only [clamp]; omega, fun h => ?_⟩
    have h1 := hM _ h
    have : clamp M c = c := by
      ext <;> simp only [clamp] at * <;> omega
    rw [this] at h; exact hc h
  have cl_id : ∀ c ∈ Y, clamp M c = c := by
    intro c hc; have := mem_box.mp ((memY c).mp hc).1
    ext <;> simp only [clamp] <;> omega
  intro p hp q hq
  have h := hc p ((memY p).mp hp).2 q ((memY q).mp hq).2
  rw [← cl_id p hp, ← cl_id q hq]
  clear hp hq
  induction h with
  | refl => exact .refl
  | @tail a b _ hs ih =>
      refine ih.trans ?_
      obtain ⟨ha, hb, hs⟩ := hs
      have near : clamp M a = clamp M b ∨ Adj4 (clamp M a) (clamp M b) ∨
          (a ∈ box M ∧ b ∈ box M) := by
        exact clamp_step hM0 hs
      rcases near with h | h | ⟨h, h'⟩
      · rw [h]
      · exact .single ⟨cl_mem a ha, cl_mem b hb, .inl h⟩
      · have ha' := (memY a).mpr ⟨h, ha⟩
        have hb' := (memY b).mpr ⟨h', hb⟩
        rw [cl_id a ha', cl_id b hb']
        exact .single ⟨ha', hb', hs⟩

/-- **Lower bound**: if the complement is connected, the total turning is at least 4. -/
theorem le_T {X : Finset Cell} {J : Cell → Bool} (hX : X.Nonempty)
    (hc : ∀ p, p ∉ X → ∀ q, q ∉ X → Relation.ReflTransGen (fun a b => a ∉ X ∧ b ∉ X ∧ Step (neg J) a b) p q) :
    4 ≤ T X J := by
  -- a box around `X`
  obtain ⟨M, hM⟩ : ∃ M : ℤ, ∀ c ∈ X, -M < c.1 ∧ c.1 < M ∧ -M < c.2 ∧ c.2 < M := by
    refine ⟨∑ c ∈ X, (|c.1| + |c.2|) + 1, fun c hc => ?_⟩
    have := Finset.single_le_sum (f := fun c : Cell => |c.1| + |c.2|) (fun i _ => by positivity) hc
    have h1 := abs_nonneg c.1; have h2 := abs_nonneg c.2
    have h3 := neg_abs_le c.1; have h4 := neg_abs_le c.2; have h5 := le_abs_self c.1; have h6 := le_abs_self c.2
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  obtain ⟨c0, hc0⟩ := hX
  have hM0 : 0 < M := by have := hM c0 hc0; omega
  set Y := box M \ X with hY
  have memY : ∀ c, c ∈ Y ↔ c ∈ box M ∧ c ∉ X := fun c => mem_sdiff
  have hsum := T_add_compl J hM0 hM
  have hYc := connected_box hM0 hM hc
  rw [← hY] at hsum hYc
  -- the superfluous pair above a cell of `X`
  have b0 := hM c0 hc0
  let K := (Icc (c0.2 + 1) M).filter fun y => ∀ y' ∈ Icc y M, (c0.1, y') ∈ Y ∧ (c0.1 + 1, y') ∈ Y
  have border : ∀ c, c ∈ box M → (c.1 = -M ∨ c.1 = M ∨ c.2 = -M ∨ c.2 = M) → c ∈ Y := by
    intro c hc h; rw [memY]; refine ⟨hc, fun h' => ?_⟩; have := hM c h'; omega
  have hK : K.Nonempty := by
    refine ⟨M, mem_filter.mpr ⟨by rw [mem_Icc]; omega, fun y' hy' => ?_⟩⟩
    obtain rfl : y' = M := by rw [mem_Icc] at hy'; omega
    exact ⟨border _ (by rw [mem_box]; simp only; omega) (by simp), border _ (by rw [mem_box]; simp only; omega) (by simp)⟩
  obtain ⟨hy1, hy2⟩ := mem_filter.mp (K.min'_mem hK)
  have hmin : ∀ y ∈ K, K.min' hK ≤ y := fun y hy => K.min'_le y hy
  generalize K.min' hK = ys at hy1 hy2 hmin
  rw [mem_Icc] at hy1
  let L : Cell := (c0.1, ys)
  have hL1 : L ∈ hp Y := mem_filter.mpr (hy2 ys (by rw [mem_Icc]; omega))
  have hL2 : L ∉ full Y := by
    intro h
    have h' := mem_filter.mp (mem_filter.mp h).2
    simp only [L] at h'
    have hne : ys - 1 ≠ c0.2 := by
      intro e; rw [e] at h'; exact ((memY _).mp h'.1).2 hc0
    have := hmin (ys - 1) (mem_filter.mpr ⟨by rw [mem_Icc]; omega, fun y' hy' => ?_⟩)
    · omega
    · rw [mem_Icc] at hy'
      by_cases e : y' = ys - 1
      · subst e; exact h'
      · exact hy2 y' (by rw [mem_Icc]; omega)
  let H := (hp Y \ full Y).erase L
  have hreach : ∀ c ∈ hp Y, Reach Y (neg J) H c (c.1 + 1, c.2) := by
    have easy : ∀ x y, (x, y) ∈ hp Y → (x ≠ c0.1 ∨ y < ys) → Reach Y (neg J) H (x, y) (x + 1, y) := by
      intro x y h h'
      refine reach_down x y (fun y' hy' hh => mem_erase.mpr ⟨?_, hh⟩) h
      intro e; simp only [L, Prod.mk.injEq] at e; omega
    rintro ⟨x, y⟩ h
    by_cases h' : x ≠ c0.1 ∨ y < ys
    · exact easy x y h h'
    push Not at h'
    obtain ⟨rfl, hyy⟩ := h'
    have hyM : y ≤ M := (mem_box.mp ((memY _).mp (mem_filter.mp h).1).1).2.2.2
    have hrow : ∀ (s : ℤ), (s = M ∨ s = -M) → ∀ x, -M ≤ x → x < M → (x, s) ∈ hp Y := by
      intro s hs x h1 h2
      refine mem_filter.mpr ⟨border _ (by rw [mem_box]; simp only; omega) (by simp only; omega),
        border _ (by rw [mem_box]; simp only; omega) (by simp only; omega)⟩
    have hcol : ∀ (s : ℤ), (s = M ∨ s = -M) → ∀ y, -M ≤ y → y ≤ M → (s, y) ∈ Y := by
      intro s hs y h1 h2
      exact border _ (by rw [mem_box]; simp only; omega) (by simp only; omega)
    have p1 : Reach Y (neg J) H (c0.1, y) (c0.1, M) :=
      col_path hyM fun y' h1 h2 => (hy2 y' (by rw [mem_Icc]; omega)).1
    have p2 : Reach Y (neg J) H (c0.1 + 1, y) (c0.1 + 1, M) :=
      col_path hyM fun y' h1 h2 => (hy2 y' (by rw [mem_Icc]; omega)).2
    have p3 : Reach Y (neg J) H (-M, M) (c0.1, M) :=
      row_path (by omega) fun x h1 h2 => easy x M (hrow M (.inl rfl) x h1 (by omega)) (.inl (by omega))
    have p4 : Reach Y (neg J) H (c0.1 + 1, M) (M, M) :=
      row_path (by omega) fun x h1 h2 => easy x M (hrow M (.inl rfl) x (by omega) (by omega)) (.inl (by omega))
    have p5 : Reach Y (neg J) H (-M, -M) (M, -M) :=
      row_path (by omega) fun x h1 h2 => easy x (-M) (hrow (-M) (.inr rfl) x (by omega) (by omega)) (.inr (by omega))
    have p6 : Reach Y (neg J) H (-M, -M) (-M, M) := col_path (by omega) fun y h1 h2 => hcol _ (.inr rfl) y h1 h2
    have p7 : Reach Y (neg J) H (M, -M) (M, M) := col_path (by omega) fun y h1 h2 => hcol _ (.inl rfl) y h1 h2
    exact ((((((p1.trans p3.symm).trans p6.symm).trans p5).trans p7).trans p4.symm).trans p2.symm)
  have hb := card_bound (H := H) (J := neg J) ⟨L, (mem_filter.mp hL1).1⟩ ((erase_subset _ _).trans sdiff_subset) (reach_all hreach hYc)
  have h2 : (hp Y \ full Y).card + (full Y).card = (hp Y).card := card_sdiff_add_card_eq_card (filter_subset _ _)
  have h3 : H.card + 1 = (hp Y \ full Y).card := card_erase_add_one (mem_sdiff.mpr ⟨hL1, hL2⟩)
  have h4 : T Y (neg J) ≤ 0 := by rw [T_count]; omega
  omega

end Fences

import Fences.UpperBig
import Fences.ComputeLower

/-!
# Correctness of the fence checker

`lower_bound`: if `lowerOK n A ps ppar w` evaluates to `true`, there is an `n`-omino fence with a region of `A` cells.
-/

namespace Fences
open Finset

/-! ### The canonical form depends only on the class -/

theorem minZ_unique {l : List ℤ} {m : ℤ} (hb : ∀ x ∈ l, x < 1000) (h1 : m ∈ l) (h2 : ∀ x ∈ l, m ≤ x) : minZ l = m := by
  obtain ⟨h3, h4⟩ := minZ_spec l (List.ne_nil_of_mem h1) hb
  exact le_antisymm (h4 m h1) (h2 _ h3)

theorem insN_sorted {a : ℕ} {l : List ℕ} (h : l.Pairwise (· ≤ ·)) : (insN a l).Pairwise (· ≤ ·) := by
  induction l with
  | nil => simp [insN]
  | cons b l ih =>
      rw [List.pairwise_cons] at h
      unfold insN; split_ifs with h1
      · refine List.pairwise_cons.mpr ⟨fun x hx => ?_, List.pairwise_cons.mpr h⟩
        rcases List.mem_cons.mp hx with rfl | hx; exacts [h1, h1.trans (h.1 x hx)]
      · refine List.pairwise_cons.mpr ⟨fun x hx => ?_, ih h.2⟩
        rcases List.mem_cons.mp ((insN_perm a l).mem_iff.mp hx) with rfl | hx; exacts [by omega, h.1 x hx]

theorem sort_sorted (l : List ℕ) : (l.foldr insN []).Pairwise (· ≤ ·) := by
  induction l with
  | nil => simp
  | cons a l ih => exact insN_sorted ih

theorem normN_translate {M M' : List Cell} (t : Cell) (hp : M'.Perm (M.map (· + t))) (hne : M ≠ [])
    (hb : ∀ c ∈ M, c.1 < 1000 ∧ c.2 < 1000) (hb' : ∀ c ∈ M', c.1 < 1000 ∧ c.2 < 1000) : normN M' = normN M := by
  have mn : ∀ (f : Cell → ℤ) (u : ℤ), (∀ c, f (c + t) = f c + u) → (∀ c ∈ M, f c < 1000) → (∀ c ∈ M', f c < 1000) →
      minZ (M'.map f) = minZ (M.map f) + u := by
    intro f u hf h1 h2
    obtain ⟨h3, h4⟩ := minZ_spec (M.map f) (by simpa using hne) (by intro x hx; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx; exact h1 c hc)
    refine minZ_unique (by intro x hx; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx; exact h2 c hc) ?_ ?_
    · obtain ⟨c, hc, e⟩ := List.mem_map.mp h3
      rw [← e, ← hf]
      exact List.mem_map_of_mem (hp.mem_iff.mpr (List.mem_map_of_mem hc))
    · intro x hx
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp (hp.mem_iff.mp hc)
      rw [hf]; exact add_le_add_left (h4 _ (List.mem_map_of_mem hd)) _
  have e1 := mn Prod.fst t.1 (fun _ => rfl) (fun c hc => (hb c hc).1) (fun c hc => (hb' c hc).1)
  have e2 := mn Prod.snd t.2 (fun _ => rfl) (fun c hc => (hb c hc).2) (fun c hc => (hb' c hc).2)
  unfold normN
  simp only [e1, e2]
  congr 1
  have key : (M'.map fun c : Cell => ((c.1 - (minZ (M.map Prod.fst) + t.1)).toNat * 32 + (c.2 - (minZ (M.map Prod.snd) + t.2)).toNat)).Perm
      (M.map fun c : Cell => ((c.1 - minZ (M.map Prod.fst)).toNat * 32 + (c.2 - minZ (M.map Prod.snd)).toNat)) := by
    refine (hp.map _).trans (List.Perm.of_eq ?_)
    rw [List.map_map]; refine List.map_congr_left fun c _ => ?_
    simp only [Function.comp, Prod.fst_add, Prod.snd_add]
    rw [add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]
  exact List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun a b _ _ h1 h2 => le_antisymm h1 h2) (sort_sorted _) (sort_sorted _)
    (((sort_perm _).trans key).trans (sort_perm _).symm)

theorem syms_iff {L M : List Cell} : M ∈ syms L ↔ ∃ a b c, M = L.map (sym a b c) := by
  have e : syms L = [L.map (sym false false false), L.map (sym false true false), L.map (sym false false true), L.map (sym false true true),
      L.map (sym true false false), L.map (sym true true false), L.map (sym true false true), L.map (sym true true true)] := by
    have h0 : L.map (sym false false false) = L := (List.map_congr_left fun c _ => by simp [sym]).trans (List.map_id L)
    rw [h0]; simp [syms, sym]
  rw [e]
  constructor
  · intro h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h | h | h | h <;> exact ⟨_, _, _, h⟩
  · rintro ⟨a, b, c, rfl⟩; cases a <;> cases b <;> cases c <;> simp

theorem canon_le {L M : List Cell} (h : M ∈ syms L) : canon L ≤ normN M := by
  have gen : ∀ (l : List (List Cell)) (k : ℕ), l.foldl (fun k M => min k (normN M)) k ≤ k ∧ ∀ M ∈ l, l.foldl (fun k M => min k (normN M)) k ≤ normN M := by
    intro l; induction l with
    | nil => intro k; simp
    | cons a l ih =>
        intro k; obtain ⟨h1, h2⟩ := ih (min k (normN a))
        refine ⟨h1.trans (min_le_left _ _), fun M hM => ?_⟩
        rcases List.mem_cons.mp hM with rfl | hM; exacts [h1.trans (min_le_right _ _), h2 M hM]
  exact (gen _ _).2 M h

def Small (L : List Cell) : Prop := ∀ c ∈ L, |c.1| < 100 ∧ |c.2| < 100

theorem canon_congr_le {p q : List Cell} (hp : p.Nodup) (hq : q.Nodup) (hne : p ≠ []) (sp : Small p) (sq : Small q)
    (h : Congruent p.toFinset q.toFinset) : canon p ≤ canon q := by
  obtain ⟨a, b, c, t, e⟩ := h
  have hinj : Function.Injective fun x => sym a b c x + t := by
    obtain ⟨b', c', e⟩ := sym_inv a b c
    intro x y h; have := add_right_cancel h; rw [← e x, this, e]
  have hperm : q.Perm (p.map fun x => sym a b c x + t) := by
    refine List.perm_of_nodup_nodup_toFinset_eq hq (hp.map hinj) ?_
    rw [e]; ext x; simp
  obtain ⟨M, hM, eM⟩ := canon_mem q
  obtain ⟨a', b', c', rfl⟩ := syms_iff.mp hM
  obtain ⟨a'', b'', c'', ec⟩ := sym_comp a' b' c' a b c
  have small : ∀ {L : List Cell} (x y z : Bool), Small L → ∀ c ∈ L.map (sym x y z), c.1 < 1000 ∧ c.2 < 1000 := by
    intro L x y z hL d hd
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
    obtain ⟨h1, h2⟩ := hL e he; rw [abs_lt] at h1 h2
    cases x <;> cases y <;> cases z <;> simp [sym] <;> omega
  have : normN (q.map (sym a' b' c')) = normN (p.map (sym a'' b'' c'')) := by
    refine normN_translate (sym a' b' c' t) ?_ (by simpa using hne) (small _ _ _ sp) (small _ _ _ sq)
    refine (hperm.map _).trans (List.Perm.of_eq ?_)
    rw [List.map_map, List.map_map]; refine List.map_congr_left fun x _ => ?_
    simp only [Function.comp, sym_add, ec]
  rw [eM, this]; exact canon_le (syms_iff.mpr ⟨_, _, _, rfl⟩)

theorem shift0_spec (p : List Cell) : shift0 p = p.map (· + (-(p.headD (0, 0)))) := by
  unfold shift0; refine List.map_congr_left fun c _ => ?_
  ext <;> simp [sub_eq_add_neg]

theorem shift0_congr (p : List Cell) : Congruent p.toFinset (shift0 p).toFinset := by
  refine ⟨false, false, false, -(p.headD (0, 0)), ?_⟩
  rw [shift0_spec]; ext x
  simp only [List.mem_toFinset, List.mem_map, mem_image, sym, Bool.false_eq_true, ite_false]

/-! ### Connectivity checks -/

theorem adjL_iff {a b : Cell} : adjL a b = true ↔ Adj4 a b := by
  rw [adj4_iff]; obtain ⟨x, y⟩ := a; obtain ⟨z, w⟩ := b
  simp only [adjL, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Prod.mk.injEq]; omega

theorem connL_spec : ∀ l : List Cell, connL l = true → Connected Adj4 l.toFinset := by
  intro l
  induction l with
  | nil => intro h; simp [connL] at h
  | cons c l ih =>
      intro h
      cases l with
      | nil =>
          refine ⟨by simp, fun p hp q hq => ?_⟩
          simp at hp hq; rw [hp, hq]
      | cons d l =>
          simp only [connL, Bool.and_eq_true, List.any_eq_true] at h
          obtain ⟨⟨e, he, hce⟩, h2⟩ := h
          rw [List.toFinset_cons]
          exact (ih h2).insert_cell (List.mem_toFinset.mpr he) (adj4_symm (adjL_iff.mp hce))

/-- elements of a tree are linked to the first one -/
theorem tree_linked {α : Type} [Inhabited α] {touch : α → α → Bool} {T : Array α} {par : Array ℕ} (h : treeOK touch T par = true)
    {β : Type} {rel : β → β → Prop} (hs : ∀ a b, rel a b → rel b a) (cells : α → Set β)
    (h1 : ∀ i (hi : i < T.size), ∀ a ∈ cells T[i], ∀ b ∈ cells T[i], Relation.ReflTransGen rel a b)
    (h2 : ∀ i j (hi : i < T.size) (hj : j < T.size), touch T[i] T[j] = true → ∃ a ∈ cells T[i], ∃ b ∈ cells T[j], Relation.ReflTransGen rel a b) :
    ∀ i j (hi : i < T.size) (hj : j < T.size), ∀ a ∈ cells T[i], ∀ b ∈ cells T[j], Relation.ReflTransGen rel a b := by
  unfold treeOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true] at h
  obtain ⟨⟨h0, _⟩, h⟩ := h
  have key : ∀ i (hi : i < T.size), ∀ a ∈ cells T[i], ∀ b ∈ cells T[0], Relation.ReflTransGen rel a b := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi a ha b hb
      rcases h i hi with rfl | ⟨h3, h4⟩
      · exact h1 0 hi a ha b hb
      · generalize par.getD i i = j at h3 h4
        have hj : j < T.size := by omega
        have e1 : T.getD i default = T[i] := by simp [Array.getD, hi]
        have e2 : T.getD j default = T[j] := by simp [Array.getD, hj]
        rw [e1, e2] at h4
        obtain ⟨x, hx, y, hy, hxy⟩ := h2 i j hi hj h4
        exact ((h1 i hi a ha x hx).trans hxy).trans (ih j h3 hj y hy b hb)
  intro i j hi hj a ha b hb
  obtain ⟨c, hc⟩ | he := (cells T[0]).eq_empty_or_nonempty.symm
  · exact (key i hi a ha c hc).trans (rtg_symm hs (key j hj b hb c hc))
  · -- the first element has no cells: impossible unless there is nothing to show
    exfalso
    have : ∀ i (hi : i < T.size), cells T[i] = ∅ ∨ i ≠ 0 := by
      intro i hi; by_cases h : i = 0
      · subst h; exact .inl he
      · exact .inr h
    -- follow the parents down to the first element
    have down : ∀ i (hi : i < T.size), i ≠ 0 → False := by
      intro i
      induction i using Nat.strong_induction_on with
      | _ i ih =>
        intro hi hne
        rcases h i hi with h3 | ⟨h3, h4⟩
        · exact hne h3
        · generalize par.getD i i = j at h3 h4
          have hj : j < T.size := by omega
          have e1 : T.getD i default = T[i] := by simp [Array.getD, hi]
          have e2 : T.getD j default = T[j] := by simp [Array.getD, hj]
          rw [e1, e2] at h4
          obtain ⟨_, _, y, hy, _⟩ := h2 i j hi hj h4
          by_cases hj0 : j = 0
          · subst hj0; rw [he] at hy; exact hy
          · exact ih j h3 hj hj0
    by_cases hi0 : i = 0
    · subst hi0; rw [he] at ha; exact ha
    · exact down i hi hi0

/-! ### Rows -/

theorem mem_segCells {y : ℤ} {g : Seg} {c : Cell} : c ∈ segCells y g ↔ c.2 = y ∧ g.s ≤ c.1 ∧ c.1 ≤ g.e := by
  unfold segCells
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨rfl, by simp only; omega, by simp only; omega⟩
  · rintro ⟨rfl, h1, h2⟩; exact ⟨(c.1 - g.s).toNat, by omega, Prod.ext (by simp only; omega) rfl⟩

theorem segCells_length (y : ℤ) (g : Seg) : (segCells y g).length = (g.e + 1 - g.s).toNat := by simp [segCells]

theorem segCells_nodup (y : ℤ) (g : Seg) : (segCells y g).Nodup := by
  unfold segCells
  refine List.Nodup.map ?_ List.nodup_range
  intro i j h; simp at h; exact h

/-- the cells of the segments with `r = v` -/
def rowCells (v : Bool) : ℤ → List (List Seg) → List Cell
  | _, [] => []
  | y, row :: rest => (row.filter fun g => g.r == v).flatMap (segCells y) ++ rowCells v (y + 1) rest

theorem fenceCells_eq : ∀ (rows : List (List Seg)) (y : ℤ), fenceCells y rows = rowCells false y rows := by
  intro rows; induction rows with
  | nil => intro y; rfl
  | cons row rows ih =>
      intro y; unfold fenceCells rowCells; rw [ih]; congr 2

theorem mem_rowCells_y {v : Bool} : ∀ (rows : List (List Seg)) (y : ℤ) (c : Cell), c ∈ rowCells v y rows → y ≤ c.2 := by
  intro rows; induction rows with
  | nil => intro y c h; simp [rowCells] at h
  | cons row rows ih =>
      intro y c h
      rcases List.mem_append.mp h with h | h
      · obtain ⟨g, _, hg⟩ := List.mem_flatMap.mp h; exact (mem_segCells.mp hg).1.ge
      · have := ih _ _ h; omega

theorem sortedS_cons {g : Seg} {l : List Seg} (h : sortedS (g :: l) = true) : g.s ≤ g.e ∧ sortedS l = true ∧ ∀ h' ∈ l, g.e < h'.s := by
  induction l generalizing g with
  | nil => simpa [sortedS] using h
  | cons a l ih =>
      simp only [sortedS, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      obtain ⟨h4, _, h5⟩ := ih h3
      refine ⟨h1, h3, fun b hb => ?_⟩
      rcases List.mem_cons.mp hb with rfl | hb; exacts [h2, by have := h5 b hb; omega]

theorem row_nodup (y : ℤ) : ∀ row : List Seg, sortedS row = true → (row.flatMap (segCells y)).Nodup := by
  intro row; induction row with
  | nil => intro _; simp
  | cons g l ih =>
      intro h
      obtain ⟨h1, h2, h3⟩ := sortedS_cons h
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨segCells_nodup _ _, ih h2, ?_⟩
      intro a ha b hb e
      obtain ⟨g', hg', hb⟩ := List.mem_flatMap.mp hb
      have := h3 g' hg'
      have h4 := mem_segCells.mp ha; have h5 := mem_segCells.mp hb
      rw [e] at h4; omega

theorem rowsOK_cons {prev row : List Seg} {rest : List (List Seg)} (h : rowsOK prev (row :: rest) = true) :
    sortedS row = true ∧ (∀ g ∈ row, g.r = true → coverS prev (g.s - 1) (g.e + 1) = true ∧ coverS row (g.s - 1) (g.e + 1) = true ∧
      coverS (rest.headD []) (g.s - 1) (g.e + 1) = true) ∧ rowsOK row rest = true := by
  simp only [rowsOK, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  refine ⟨h.1.1, fun g hg hr => ?_, h.2⟩
  rcases h.1.2 g hg with h' | h'
  · rw [hr] at h'; simp at h'
  · exact ⟨h'.1.1, h'.1.2, h'.2⟩

theorem all_nodup : ∀ (rows : List (List Seg)) (prev : List Seg) (y : ℤ), rowsOK prev rows = true →
    (rowCells true y rows).Nodup ∧ (rowCells false y rows).Nodup ∧ ∀ c ∈ rowCells true y rows, c ∉ rowCells false y rows := by
  intro rows; induction rows with
  | nil => intro _ y _; simp [rowCells]
  | cons row rows ih =>
      intro prev y h
      obtain ⟨h1, _, h3⟩ := rowsOK_cons h
      obtain ⟨i1, i2, i3⟩ := ih row (y + 1) h3
      have hrow := row_nodup y row h1
      have sub : ∀ v : Bool, ((row.filter fun g => g.r == v).flatMap (segCells y)).Nodup := fun v =>
        hrow.sublist (List.Sublist.flatMap List.filter_sublist _)
      have ys : ∀ (v v' : Bool) (c : Cell), c ∈ (row.filter fun g => g.r == v).flatMap (segCells y) → c ∉ rowCells v' (y + 1) rows := by
        intro v v' c hc hc'
        obtain ⟨g, _, hg⟩ := List.mem_flatMap.mp hc
        have := mem_rowCells_y _ _ _ hc'; have := (mem_segCells.mp hg).1; omega
      refine ⟨?_, ?_, ?_⟩
      · exact List.nodup_append.mpr ⟨sub _, i1, fun a ha b hb e => ys _ _ a ha (e ▸ hb)⟩
      · exact List.nodup_append.mpr ⟨sub _, i2, fun a ha b hb e => ys _ _ a ha (e ▸ hb)⟩
      · intro c hc hc'
        rcases List.mem_append.mp hc with hc | hc <;> rcases List.mem_append.mp hc' with hc' | hc'
        · obtain ⟨g, hg, hcg⟩ := List.mem_flatMap.mp hc
          obtain ⟨g', hg', hcg'⟩ := List.mem_flatMap.mp hc'
          obtain ⟨hg, hgr⟩ := List.mem_filter.mp hg
          obtain ⟨hg', hgr'⟩ := List.mem_filter.mp hg'
          -- two different segments of a sorted row are disjoint
          have key : ∀ row : List Seg, sortedS row = true → ∀ g ∈ row, ∀ g' ∈ row, (∃ x, g.s ≤ x ∧ x ≤ g.e ∧ g'.s ≤ x ∧ x ≤ g'.e) → g = g' := by
            intro row; induction row with
            | nil => simp
            | cons a l ih =>
                intro hs g hg g' hg' ⟨x, hx⟩
                obtain ⟨_, h2, h3⟩ := sortedS_cons hs
                rcases List.mem_cons.mp hg with rfl | hg2 <;> rcases List.mem_cons.mp hg' with rfl | hg2'
                · rfl
                · have := h3 g' hg2'; omega
                · have := h3 g hg2; omega
                · exact ih h2 g hg2 g' hg2' ⟨x, hx⟩
          have e := key row h1 g hg g' hg' ⟨c.1, (mem_segCells.mp hcg).2.1, (mem_segCells.mp hcg).2.2, (mem_segCells.mp hcg').2.1, (mem_segCells.mp hcg').2.2⟩
          subst e; simp at hgr hgr'; rw [hgr] at hgr'; simp at hgr'
        · exact ys _ _ c hc hc'
        · exact ys _ _ c hc' hc
        · exact i3 c hc hc'

theorem coverS_spec : ∀ (l : List Seg) (a b x : ℤ), coverS l a b = true → a ≤ x → x ≤ b → ∃ g ∈ l, g.s ≤ x ∧ x ≤ g.e := by
  intro l; induction l with
  | nil => intro a b x h h1 h2; simp [coverS] at h; omega
  | cons g l ih =>
      intro a b x h h1 h2
      unfold coverS at h
      split_ifs at h with c1 c2 c3
      · obtain ⟨g', hg', h'⟩ := ih a b x h h1 h2; exact ⟨g', by simp [hg'], h'⟩
      · exact ⟨g, by simp, by omega, by omega⟩
      · by_cases hx : x ≤ g.e
        · exact ⟨g, by simp, by omega, hx⟩
        · obtain ⟨g', hg', h'⟩ := ih _ b x h (by omega) h2; exact ⟨g', by simp [hg'], h'⟩

theorem mem_of_seg {row : List Seg} {g : Seg} {y x : ℤ} (hg : g ∈ row) (h1 : g.s ≤ x) (h2 : x ≤ g.e) :
    (x, y) ∈ (row.filter fun g => g.r == true).flatMap (segCells y) ∨ (x, y) ∈ (row.filter fun g => g.r == false).flatMap (segCells y) := by
  have hc : (x, y) ∈ segCells y g := mem_segCells.mpr ⟨rfl, h1, h2⟩
  cases hr : g.r
  · right; exact List.mem_flatMap.mpr ⟨g, List.mem_filter.mpr ⟨hg, by simp [hr]⟩, hc⟩
  · left; exact List.mem_flatMap.mpr ⟨g, List.mem_filter.mpr ⟨hg, by simp [hr]⟩, hc⟩

/-- the neighbours of a region cell are region or fence cells -/
theorem rows_closed : ∀ (rows : List (List Seg)) (prev : List Seg) (y : ℤ), rowsOK prev rows = true →
    ∀ c ∈ rowCells true y rows, ∀ c', Adj8 c c' → c' ∈ rowCells true (y - 1) (prev :: rows) ∨ c' ∈ rowCells false (y - 1) (prev :: rows) := by
  intro rows; induction rows with
  | nil => intro _ y _ c hc; simp [rowCells] at hc
  | cons row rows ih =>
      intro prev y h c hc c' ha
      obtain ⟨_, h2, h3⟩ := rowsOK_cons h
      have up : ∀ v, rowCells v (y - 1) (prev :: row :: rows) = (prev.filter fun g => g.r == v).flatMap (segCells (y - 1)) ++
          ((row.filter fun g => g.r == v).flatMap (segCells y) ++ rowCells v (y + 1) rows) := by
        intro v; simp only [rowCells, sub_add_cancel]
      rw [up, up]
      simp only [List.mem_append]
      rcases List.mem_append.mp hc with hc | hc
      · obtain ⟨g, hg, hcg⟩ := List.mem_flatMap.mp hc
        obtain ⟨hg, hgr⟩ := List.mem_filter.mp hg
        obtain ⟨c1, c2, c3⟩ := h2 g hg (by simpa using hgr)
        obtain ⟨e, hs, he⟩ := mem_segCells.mp hcg
        obtain ⟨_, hx, hy⟩ := ha
        rw [abs_le] at hx hy
        obtain ⟨x', y'⟩ := c'
        simp only at hx hy
        have : y' = y - 1 ∨ y' = y ∨ y' = y + 1 := by omega
        rcases this with rfl | rfl | rfl
        · obtain ⟨g', hg', h5, h6⟩ := coverS_spec _ _ _ x' c1 (by omega) (by omega)
          rcases mem_of_seg (y := y - 1) hg' h5 h6 with h | h; exacts [.inl (.inl h), .inr (.inl h)]
        · obtain ⟨g', hg', h5, h6⟩ := coverS_spec _ _ _ x' c2 (by omega) (by omega)
          rcases mem_of_seg (y := y') hg' h5 h6 with h | h; exacts [.inl (.inr (.inl h)), .inr (.inr (.inl h))]
        · obtain ⟨g', hg', h5, h6⟩ := coverS_spec _ _ _ x' c3 (by omega) (by omega)
          cases rows with
          | nil => simp at hg'
          | cons nx rows =>
              rcases mem_of_seg (y := y + 1) hg' h5 h6 with h | h
              · exact .inl (.inr (.inr (List.mem_append_left _ h)))
              · exact .inr (.inr (.inr (List.mem_append_left _ h)))
      · have := ih row (y + 1) h3 c hc c' ha
        rw [show y + 1 - 1 = y by ring] at this
        simp only [rowCells, List.mem_append] at this
        tauto

def runCells (r : Run) : List Cell := segCells r.y ⟨r.s, r.e, true⟩

theorem runsOf_cells : ∀ (rows : List (List Seg)) (y : ℤ), (runsOf y rows).flatMap runCells = rowCells true y rows := by
  intro rows; induction rows with
  | nil => intro y; rfl
  | cons row rows ih =>
      intro y
      unfold runsOf rowCells
      rw [List.flatMap_append, ih, List.flatMap_map]
      congr 1

theorem runs_pos : ∀ (rows : List (List Seg)) (prev : List Seg) (y : ℤ), rowsOK prev rows = true → ∀ r ∈ runsOf y rows, r.s ≤ r.e := by
  intro rows; induction rows with
  | nil => intro _ y _ r h; simp [runsOf] at h
  | cons row rows ih =>
      intro prev y h r hr
      obtain ⟨h1, _, h3⟩ := rowsOK_cons h
      rcases List.mem_append.mp hr with hr | hr
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hr
        have : ∀ row : List Seg, sortedS row = true → ∀ g ∈ row, g.s ≤ g.e := by
          intro row; induction row with
          | nil => simp
          | cons a l ih =>
              intro hs g hg; obtain ⟨a1, a2, _⟩ := sortedS_cons hs
              rcases List.mem_cons.mp hg with rfl | hg; exacts [a1, ih a2 g hg]
        exact this row h1 g (List.mem_filter.mp hg).1
      · exact ih row (y + 1) h3 r hr

/-! ### The theorem -/

/-- the lower bound with the conditions as separate hypotheses (used for the evaluation in the kernel) -/
theorem lower_core {n A : ℕ} (hn : 1 ≤ n) (hn16 : n ≤ 32) {ps : List (List Cell)} {ppar : Array ℕ} {w : Wit}
    (hp0 : (ps.all fun p => decide (p.length = n) && connL p && (shift0 p).all fun c => (shift0 p).all fun e => decide (c.1 - e.1 ≤ 31) && decide (c.2 - e.2 ≤ 31)) = true)
    (hkp : (ps.map fun p => canon (shift0 p)).Perm (repsN n)) (hptree : treeOK touchP ps.toArray ppar = true)
    (hcp : ps.flatten.Perm (fenceCells w.y0 w.rows)) (hrows : rowsOK [] w.rows = true) (htree : treeOK touch w.tree w.par = true)
    (hrp : (w.tree.toList).Perm (runsOf w.y0 w.rows)) (hA : ((runsOf w.y0 w.rows).map fun r => r.e + 1 - r.s).sum = (A : ℤ)) :
    ∃ F, IsFence n F ∧ ∃ R, IsRegion F R ∧ R.card = A := by
  classical
  have hp := hp0
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hp
  have hperm : ps.flatten.Perm (rowCells false w.y0 w.rows) := by rw [← fenceCells_eq]; exact hcp
  obtain ⟨nd1, nd2, hdis⟩ := all_nodup w.rows [] w.y0 hrows
  have hnd : ps.flatten.Nodup := hperm.nodup_iff.mpr nd2
  rw [List.nodup_flatten] at hnd
  obtain ⟨hndp, hpw⟩ := hnd
  -- the pieces
  have hlen : ∀ p ∈ ps, p.length = n := fun p hp' => (hp p hp').1.1
  have hcon : ∀ p ∈ ps, Connected Adj4 p.toFinset := fun p hp' => connL_spec p (hp p hp').1.2
  have hne : ∀ p ∈ ps, p ≠ [] := fun p hp' e => by have := hlen p hp'; rw [e] at this; simp at this; omega
  have hpoly : ∀ p ∈ ps, IsPolyomino n p.toFinset := fun p hp' => ⟨by rw [List.toFinset_card_of_nodup (hndp p hp'), hlen p hp'], hcon p hp'⟩
  have hsmall : ∀ p ∈ ps, Small (shift0 p) := by
    intro p hp' c hc
    have h0 : ((0, 0) : Cell) ∈ shift0 p := by
      cases p with
      | nil => exact absurd rfl (hne _ hp')
      | cons a l => simp [shift0]
    have h1 := (hp p hp').2 c hc (0, 0) h0
    have h2 := (hp p hp').2 (0, 0) h0 c hc
    rw [abs_lt, abs_lt]; simp only at h1 h2; omega
  have hsnd : ∀ p ∈ ps, (shift0 p).Nodup := by
    intro p hp'; rw [shift0_spec]; exact (hndp p hp').map (add_left_injective _)
  have hslen : ∀ p, (shift0 p).length = p.length := fun p => by simp [shift0]
  have hsne : ∀ p ∈ ps, shift0 p ≠ [] := fun p hp' e => by have := hslen p; rw [e, hlen p hp'] at this; simp at this; omega
  have hkn : (ps.map fun p => canon (shift0 p)).Nodup := hkp.nodup_iff.mpr (repsN_nodup n)
  have same : ∀ p ∈ ps, ∀ q ∈ ps, Congruent p.toFinset q.toFinset → p = q := by
    intro p hp' q hq h
    refine List.inj_on_of_nodup_map hkn hp' hq ?_
    have h1 : Congruent (shift0 p).toFinset (shift0 q).toFinset := ((shift0_congr p).symm.trans h).trans (shift0_congr q)
    exact le_antisymm (canon_congr_le (hsnd p hp') (hsnd q hq) (hsne p hp') (hsmall p hp') (hsmall q hq) h1)
      (canon_congr_le (hsnd q hq) (hsnd p hp') (hsne q hq) (hsmall q hq) (hsmall p hp') h1.symm)
  let F : Finset (Finset Cell) := (ps.map List.toFinset).toFinset
  have memF : ∀ Q, Q ∈ F ↔ ∃ p ∈ ps, p.toFinset = Q := by intro Q; simp [F]
  have hcover : ∀ c, c ∈ cover F ↔ c ∈ rowCells false w.y0 w.rows := by
    intro c; rw [mem_cover, ← hperm.mem_iff, List.mem_flatten]
    constructor
    · rintro ⟨Q, hQ, hc⟩; obtain ⟨p, hp', rfl⟩ := (memF Q).mp hQ; exact ⟨p, hp', by simpa using hc⟩
    · rintro ⟨p, hp', hc⟩; exact ⟨p.toFinset, (memF _).mpr ⟨p, hp', rfl⟩, by simpa using hc⟩
  have hfence : IsFence n F := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro Q hQ; obtain ⟨p, hp', rfl⟩ := (memF Q).mp hQ; exact hpoly p hp'
    · intro P hP
      obtain ⟨k, hk, hkP⟩ := reps_complete n hn hn16 P hP
      obtain ⟨p, hp', rfl⟩ := List.mem_map.mp (hkp.mem_iff.mpr hk)
      have h1 := (canon_spec (L := shift0 p) (hsne p hp') (w := 31) le_rfl (fun c hc => by
        have := hsmall p hp' c hc; constructor <;> linarith [this.1, this.2]) (fun c hc e he => (hp p hp').2 c hc e he)).1
      rw [hslen, hlen p hp'] at h1
      have h2 : Congruent P p.toFinset := ((shift0_congr p).trans (h1.trans hkP)).symm
      refine ⟨p.toFinset, ⟨(memF _).mpr ⟨p, hp', rfl⟩, h2⟩, ?_⟩
      rintro Q ⟨hQ, hPQ⟩
      obtain ⟨q, hq, rfl⟩ := (memF Q).mp hQ
      rw [same p hp' q hq (h2.symm.trans hPQ)]
    · intro P hP Q hQ hne'
      obtain ⟨p, hp', rfl⟩ := (memF P).mp hP
      obtain ⟨q, hq, rfl⟩ := (memF Q).mp hQ
      rw [Finset.disjoint_left]
      intro c hc hc'
      rw [List.mem_toFinset] at hc hc'
      have hpq : p ≠ q := fun e => hne' (by rw [e])
      exact hpw.forall hp' hq hpq hc hc'
    · -- the union is connected
      have hlink := tree_linked hptree (rel := fun a b => a ∈ cover F ∧ b ∈ cover F ∧ Adj4 a b) (fun a b h => ⟨h.2.1, h.1, adj4_symm h.2.2⟩)
        (fun p : List Cell => {c | c ∈ p}) (by
          intro i hi a ha b hb
          have hm : ps.toArray[i] ∈ ps := by simpa using List.getElem_mem (l := ps) (by simpa using hi)
          generalize ps.toArray[i] = p at *
          have := (hcon p hm).2 a (by simpa using ha) b (by simpa using hb)
          have hin : ∀ c ∈ p.toFinset, c ∈ cover F := fun c hc => mem_cover.mpr ⟨p.toFinset, (memF _).mpr ⟨p, hm, rfl⟩, hc⟩
          exact rtg_mono (fun a b h => ⟨hin a h.1, hin b h.2.1, h.2.2⟩) this) (by
          intro i j hi hj ht
          have hm : ps.toArray[i] ∈ ps := by simpa using List.getElem_mem (l := ps) (by simpa using hi)
          have hm' : ps.toArray[j] ∈ ps := by simpa using List.getElem_mem (l := ps) (by simpa using hj)
          generalize ps.toArray[i] = p at *
          generalize ps.toArray[j] = q at *
          have hin : ∀ p ∈ ps, ∀ c ∈ p, c ∈ cover F := fun p hm c hc => mem_cover.mpr ⟨p.toFinset, (memF _).mpr ⟨p, hm, rfl⟩, by simpa using hc⟩
          simp only [touchP, List.any_eq_true] at ht
          obtain ⟨a, ha, b, hb, hab⟩ := ht
          exact ⟨a, ha, b, hb, .single ⟨hin p hm a ha, hin q hm' b hb, adjL_iff.mp hab⟩⟩)
      have hidx : ∀ c ∈ cover F, ∃ i, ∃ hi : i < ps.toArray.size, c ∈ ps.toArray[i] := by
        intro c hc
        obtain ⟨Q, hQ, hc⟩ := mem_cover.mp hc
        obtain ⟨p, hp', rfl⟩ := (memF Q).mp hQ
        obtain ⟨i, hi, e⟩ := List.getElem_of_mem hp'
        exact ⟨i, by simpa using hi, by simpa [e] using hc⟩
      refine ⟨?_, fun a ha b hb => ?_⟩
      · have h0 : 0 < ps.toArray.size := by
          simp only [treeOK, Bool.and_eq_true, decide_eq_true_eq] at hptree; exact hptree.1.1
        have hm : ps.toArray[0] ∈ ps := by simpa using List.getElem_mem (l := ps) (by simpa using h0)
        obtain ⟨c, hc⟩ := (hcon _ hm).1
        exact ⟨c, mem_cover.mpr ⟨_, (memF _).mpr ⟨_, hm, rfl⟩, hc⟩⟩
      · obtain ⟨i, hi, ha⟩ := hidx a ha
        obtain ⟨j, hj, hb⟩ := hidx b hb
        exact hlink i j hi hj a ha b hb
  -- the region
  let R : Finset Cell := (rowCells true w.y0 w.rows).toFinset
  have memR : ∀ c, c ∈ R ↔ c ∈ rowCells true w.y0 w.rows := fun c => List.mem_toFinset
  have memT : ∀ i (hi : i < w.tree.size), w.tree[i] ∈ runsOf w.y0 w.rows := fun i hi =>
    hrp.mem_iff.mp (by simpa using Array.getElem_mem hi)
  have runR : ∀ r ∈ runsOf w.y0 w.rows, ∀ c ∈ runCells r, c ∈ R := fun r hr c hc => by
    rw [memR, ← runsOf_cells]; exact List.mem_flatMap.mpr ⟨r, hr, hc⟩
  refine ⟨F, hfence, R, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro c hc h; exact hdis c ((memR c).mp hc) ((hcover c).mp h)
  · have hlink := tree_linked htree (rel := fun a b => a ∈ R ∧ b ∈ R ∧ Adj8 a b) (fun a b h => ⟨h.2.1, h.1, adj8_symm h.2.2⟩)
      (fun r : Run => {c | c ∈ runCells r}) (by
        intro i hi a ha b hb
        have hm := memT i hi
        generalize w.tree[i] = r at *
        have hin := runR r hm
        -- along the run
        have go : ∀ (k : ℕ) (x : ℤ), r.s ≤ x → x + k ≤ r.e → Relation.ReflTransGen (fun a b => a ∈ R ∧ b ∈ R ∧ Adj8 a b) (x, r.y) (x + k, r.y) := by
          intro k; induction k with
          | zero => intro x _ _; simpa using .refl
          | succ k ih =>
              intro x h1 h2
              push_cast at h2
              refine (ih x h1 (by omega)).tail ⟨hin _ (mem_segCells.mpr ⟨rfl, by simp only; omega, by simp only; omega⟩),
                hin _ (mem_segCells.mpr ⟨rfl, by simp only; omega, by simp only; push_cast; omega⟩), adj8_of_adj4 ?_⟩
              rw [adj4_iff]; left; ext <;> simp; ring
        have sy : ∀ a b : Cell, (a ∈ R ∧ b ∈ R ∧ Adj8 a b) → (b ∈ R ∧ a ∈ R ∧ Adj8 b a) := fun a b h => ⟨h.2.1, h.1, adj8_symm h.2.2⟩
        obtain ⟨a2, a3, a4⟩ := mem_segCells.mp ha
        obtain ⟨b2, b3, b4⟩ := mem_segCells.mp hb
        obtain ⟨ax, ay⟩ := a; obtain ⟨bx, bz⟩ := b
        simp only at a2 a3 a4 b2 b3 b4; subst a2 b2
        rcases le_total ax bx with h | h
        · have := go (bx - ax).toNat ax a3 (by omega)
          rwa [show ax + ((bx - ax).toNat : ℤ) = bx by omega] at this
        · have := go (ax - bx).toNat bx b3 (by omega)
          rw [show bx + ((ax - bx).toNat : ℤ) = ax by omega] at this
          exact rtg_symm sy this) (by
        intro i j hi hj ht
        have hm := memT i hi; have hm' := memT j hj
        generalize w.tree[i] = r at *
        generalize w.tree[j] = q at *
        have p1 := runs_pos _ _ _ hrows r hm; have p2 := runs_pos _ _ _ hrows q hm'
        simp only [touch, Bool.and_eq_true, decide_eq_true_eq] at ht
        obtain ⟨⟨⟨t1, t2⟩, t3⟩, t4⟩ := ht
        obtain ⟨x, z, hx1, hx2, hz1, hz2, hxz1, hxz2⟩ : ∃ x z : ℤ, r.s ≤ x ∧ x ≤ r.e ∧ q.s ≤ z ∧ z ≤ q.e ∧ x - z ≤ 1 ∧ z - x ≤ 1 := by
          by_cases c1 : r.e < q.s
          · exact ⟨r.e, q.s, by omega, le_rfl, le_rfl, by omega, by omega, by omega⟩
          by_cases c2 : q.e < r.s
          · exact ⟨r.s, q.e, le_rfl, by omega, by omega, le_rfl, by omega, by omega⟩
          · exact ⟨max r.s q.s, max r.s q.s, by omega, by omega, by omega, by omega, by omega, by omega⟩
        have ha : (x, r.y) ∈ runCells r := mem_segCells.mpr ⟨rfl, hx1, hx2⟩
        have hb : (z, q.y) ∈ runCells q := mem_segCells.mpr ⟨rfl, hz1, hz2⟩
        refine ⟨_, ha, _, hb, ?_⟩
        by_cases e : ((x, r.y) : Cell) = (z, q.y)
        · rw [e]
        · refine .single ⟨runR r hm _ ha, runR q hm' _ hb, e, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> simp only <;> omega)
    have hidx : ∀ c ∈ R, ∃ i, ∃ hi : i < w.tree.size, c ∈ runCells w.tree[i] := by
      intro c hc
      rw [memR, ← runsOf_cells] at hc
      obtain ⟨r, hr, hc⟩ := List.mem_flatMap.mp hc
      obtain ⟨i, hi, e⟩ := List.getElem_of_mem (hrp.mem_iff.mpr hr)
      exact ⟨i, by simpa using hi, by simpa [← e] using hc⟩
    refine ⟨?_, fun a ha b hb => ?_⟩
    · have h0 : 0 < w.tree.size := by
        simp only [treeOK, Bool.and_eq_true, decide_eq_true_eq] at htree; exact htree.1.1
      have hm := memT 0 h0
      have := runs_pos _ _ _ hrows _ hm
      exact ⟨(w.tree[0].s, w.tree[0].y), runR _ hm _ (mem_segCells.mpr ⟨rfl, le_rfl, this⟩)⟩
    · obtain ⟨i, hi, ha⟩ := hidx a ha
      obtain ⟨j, hj, hb⟩ := hidx b hb
      exact hlink i j hi hj a ha b hb
  · intro c hc c' ha hc'
    rw [memR] at hc ⊢
    have := rows_closed _ _ _ hrows c hc c' ha
    simp only [rowCells, List.filter_nil, List.flatMap_nil, List.nil_append, sub_add_cancel] at this
    rcases this with h | h
    · exact h
    · exact absurd ((hcover c').mpr h) hc'
  · have h1 : R.card = (rowCells true w.y0 w.rows).length := List.toFinset_card_of_nodup nd1
    have h2 : ∀ rs : List Run, (∀ r ∈ rs, r.s ≤ r.e) → ((rs.flatMap runCells).length : ℤ) = (rs.map fun r => r.e + 1 - r.s).sum := by
      intro rs; induction rs with
      | nil => intro _; rfl
      | cons r rs ih =>
          intro h
          rw [List.flatMap_cons, List.length_append, Nat.cast_add, ih fun r hr => h r (by simp [hr]), List.map_cons, List.sum_cons]
          congr 1
          have := h r (by simp)
          unfold runCells; rw [segCells_length]; simp only; omega
    have h3 := h2 (runsOf w.y0 w.rows) (runs_pos w.rows [] w.y0 hrows)
    rw [runsOf_cells, hA, ← h1] at h3
    exact_mod_cast h3

/-- **Lower bound from the check.** -/
theorem lower_bound {n A : ℕ} (hn : 1 ≤ n) (hn16 : n ≤ 32) {ps : List (List Cell)} {ppar : Array ℕ} {w : Wit} (h : lowerOK n A ps ppar w = true) :
    ∃ F, IsFence n F ∧ ∃ R, IsRegion F R ∧ R.card = A := by
  simp only [lowerOK, piecesOK, regionOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hp, hkeys⟩, hptree⟩, ⟨⟨⟨hcells, hrows⟩, htree⟩, hruns⟩, hA⟩ := h
  rw [repsF_eq] at hkeys
  exact lower_core hn hn16 hp (by rw [← hkeys]; exact (List.mergeSort_perm _ _).symm) hptree
    (by rw [← hcells]; exact (List.mergeSort_perm _ _).symm) hrows htree (by rw [← hruns]; exact (List.mergeSort_perm _ _).symm) hA

end Fences

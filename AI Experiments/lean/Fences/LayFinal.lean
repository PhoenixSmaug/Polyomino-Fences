import Fences.LayMain
import Fences.LayUse
import Fences.FastUniq
import Fences.FastUpper

/-!
# The lower bound from the pass with placements and a checked arrangement

`lower_bound_lay`: if all parts of the pass (`partL`) and the final check (`finL`) are evaluated to `true`, there is an `n`-omino fence with a region of
`A` cells (`n ≤ 31`).
-/

namespace Fences.Lay
open Finset Fast

/-! ### Counting with hash maps -/

section
variable {α : Type} [BEq α] [Hashable α] [LawfulBEq α] [DecidableEq α]

def expG (T : List (α × ℕ)) : List α := T.flatMap fun e => List.replicate e.2 e.1

theorem expG_perm {T T' : List (α × ℕ)} (h : T.Perm T') : (expG T).Perm (expG T') := h.flatMap_right _
theorem expG_append (T T' : List (α × ℕ)) : expG (T ++ T') = expG T ++ expG T' := List.flatMap_append
theorem expG_cons (e : α × ℕ) (T : List (α × ℕ)) : expG (e :: T) = List.replicate e.2 e.1 ++ expG T := rfl

theorem ins_expand (m : Std.HashMap α ℕ) (k : α) (c : ℕ) : (expG (m.insert k (m.getD k 0 + c)).toList).Perm (List.replicate c k ++ expG m.toList) := by
  refine (expG_perm (Std.HashMap.toList_insert_perm (m := m) (k := k) (v := m.getD k 0 + c))).trans ?_
  have hdis := Std.HashMap.distinct_keys_toList (m := m)
  have hmem : ∀ k v, (k, v) ∈ m.toList ↔ m[k]? = some v := fun k v => Std.HashMap.mem_toList_iff_getElem?_eq_some
  have hgd : ∀ v, (k, v) ∈ m.toList → m.getD k 0 = v := by
    intro v hv; rw [Std.HashMap.getD_eq_getD_getElem?, (hmem _ _).mp hv]; rfl
  have hno : (∀ v, (k, v) ∉ m.toList) → m.getD k 0 = 0 := by
    intro hv; rw [Std.HashMap.getD_eq_getD_getElem?]
    cases h' : m[k]? with
    | none => rfl
    | some v => exact absurd ((hmem _ _).mpr h') (hv v)
  generalize m.getD k 0 = v0 at *
  generalize m.toList = T at *
  clear hmem
  rw [expG_cons, Nat.add_comm, List.replicate_add, List.append_assoc]
  refine List.Perm.append_left _ ?_
  induction T with
  | nil => rw [hno (by simp)]; exact List.Perm.refl _
  | cons e T ih =>
      rw [List.pairwise_cons] at hdis
      obtain ⟨k', v'⟩ := e
      by_cases hk : k' = k
      · subst hk
        rw [hgd v' (by simp)]
        have : ((k', v') :: T).filter (fun p => !(k' == p.1)) = T := by
          rw [List.filter_cons]; simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ite_false]
          rw [List.filter_eq_self]; intro e he
          have := hdis.1 e he
          simpa using this
        simp only [decide_not, Bool.decide_eq_true] at this ⊢
        rw [this]; exact List.Perm.refl _
      · have : ((k', v') :: T).filter (fun p => !(k == p.1)) = (k', v') :: T.filter (fun p => !(k == p.1)) := by
          rw [List.filter_cons]; simp [Ne.symm hk]
        simp only [decide_not, Bool.decide_eq_true] at this ih ⊢
        rw [this, expG_cons, expG_cons]
        have h2 := ih hdis.2 (fun v hv => hgd v (List.mem_cons_of_mem _ hv)) (fun hv => hno fun v hv' => by
          rcases List.mem_cons.mp hv' with h | h
          · exact hk (by simp only [Prod.mk.injEq] at h; exact h.1.symm)
          · exact hv v h)
        refine List.Perm.trans ?_ (h2.append_left _)
        rw [← List.append_assoc, ← List.append_assoc]
        exact List.perm_append_comm.append_right _

/-- counting a list with multiplicities -/
theorem fold_expand : ∀ (T : List (α × ℕ)) (m : Std.HashMap α ℕ), (expG (T.foldl (fun m e => m.insert e.1 (m.getD e.1 0 + e.2)) m).toList).Perm (expG T ++ expG m.toList) := by
  intro T; induction T with
  | nil => intro m; exact List.Perm.refl _
  | cons e T ih =>
      intro m
      rw [List.foldl_cons, expG_cons]
      refine (ih _).trans ?_
      refine ((ins_expand m e.1 e.2).append_left _).trans ?_
      rw [← List.append_assoc]
      exact List.perm_append_comm.append_right _

theorem fold_getD (k : α) : ∀ (T : List (α × ℕ)) (m : Std.HashMap α ℕ), (T.foldl (fun m e => m.insert e.1 (m.getD e.1 0 + e.2)) m).getD k 0 = m.getD k 0 + (expG T).count k := by
  intro T; induction T with
  | nil => intro m; simp [expG]
  | cons e T ih =>
      intro m
      rw [List.foldl_cons, ih, expG_cons, List.count_append, Std.HashMap.getD_insert, List.count_replicate]
      by_cases h : e.1 = k
      · subst h; simp; ring
      · have : (e.1 == k) = false := by simpa using h
        simp [this]
end

theorem sameCounts_perm {a b : List (Cl × ℕ)} (h : sameCounts a b = true) : (expG a).Perm (expG b) := by
  simp only [sameCounts, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  have hc : ∀ (T : List (Cl × ℕ)) k, (cntC T).getD k 0 = (expG T).count k := by
    intro T k; unfold cntC; rw [fold_getD]; simp
  have hmem : ∀ (T : List (Cl × ℕ)) k, k ∈ expG T → ∃ e ∈ T, e.1 = k := by
    intro T k hk; obtain ⟨e, he, h⟩ := List.mem_flatMap.mp hk; exact ⟨e, he, (List.mem_replicate.mp h).2.symm⟩
  rw [List.perm_iff_count]
  intro k
  by_cases h1 : k ∈ expG a
  · obtain ⟨e, he, rfl⟩ := hmem a k h1; rw [← hc, ← hc]; exact h.1 e he
  · by_cases h2 : k ∈ expG b
    · obtain ⟨e, he, rfl⟩ := hmem b k h2; rw [← hc, ← hc]; exact h.2 e he
    · rw [List.count_eq_zero_of_not_mem h1, List.count_eq_zero_of_not_mem h2]

/-! ### The pass -/

def baseG (g : Grp) : ℤ := (g.headD default).1.d
def normG (g : Grp) : Grp := shiftG (baseG g) g

structure CountsL (gs : List Grp) (T : List (Grp × ℕ)) (dd : ℤ) : Prop where
  perm : (gs.map normG).Perm (expG T)
  dd : (gs.map baseG).sum = dd

theorem addL_counts {s : LSt} {gs : List Grp} (h : CountsL gs s.m.toList s.dd) (g : Grp) : CountsL (g :: gs) (s.add g).m.toList (s.add g).dd := by
  have hadd : s.add g = ⟨s.m.insert (normG g) (s.m.getD (normG g) 0 + 1), s.dd + baseG g, s.ok⟩ := rfl
  rw [hadd]
  refine ⟨?_, by simp only [List.map_cons, List.sum_cons, h.dd]; ring⟩
  refine List.Perm.trans ?_ (ins_expand s.m (normG g) 1).symm
  rw [List.map_cons]; exact h.perm.cons _

def stepL (w : Array ℕ) (A δ n : ℕ) (a : LSt) (L : List Cell) : LSt :=
  if accept n L then (match candL w A δ L with | none => ⟨a.m, a.dd, false⟩ | some C => a.add (usesP n w δ L C)) else a

theorem passL_eq (w : Array ℕ) (A δ n k : ℕ) (T : List GSt) : passL w A δ n k T = (vis k T).foldl (stepL w A δ n) ⟨{}, 0, true⟩ := by
  unfold passL vis
  generalize (⟨{}, 0, true⟩ : LSt) = a
  induction T generalizing a with
  | nil => rfl
  | cons s T ih => rw [List.foldl_cons, List.flatMap_cons, List.foldl_append, ih, genF_eq]; rfl

theorem passL_counts {w : Array ℕ} {A δ n : ℕ} : ∀ (V : List (List Cell)) (a : LSt) (gs : List Grp), CountsL gs a.m.toList a.dd →
    (V.foldl (stepL w A δ n) a).ok = true → a.ok = true ∧ ∃ gs', List.Forall₂ (fun (L : List Cell) g => UOK n L.toFinset g) (V.filter (accept n)) gs' ∧
      CountsL (gs'.reverse ++ gs) (V.foldl (stepL w A δ n) a).m.toList (V.foldl (stepL w A δ n) a).dd := by
  intro V; induction V with
  | nil => intro a gs h hok; exact ⟨hok, [], .nil, by simpa using h⟩
  | cons L V ih =>
      intro a gs h hok
      rw [List.foldl_cons] at hok ⊢
      by_cases hac : accept n L = true
      · rw [List.filter_cons, ite_eq_left hac]
        cases hC : candL w A δ L with
        | none =>
            have e : stepL w A δ n a L = ⟨a.m, a.dd, false⟩ := by unfold stepL; rw [ite_eq_left hac, hC]
            rw [e] at hok
            exact absurd (ih ⟨a.m, a.dd, false⟩ gs h hok).1 (by simp)
        | some C =>
            have e : stepL w A δ n a L = a.add (usesP n w δ L C) := by unfold stepL; rw [ite_eq_left hac, hC]
            rw [e] at hok ⊢
            obtain ⟨h1, gs', h2, h3⟩ := ih _ _ (addL_counts h (usesP n w δ L C)) hok
            exact ⟨h1, _ :: gs', .cons usesP_spec.1 h2, by simpa using h3⟩
      · have e : stepL w A δ n a L = a := by unfold stepL; rw [ite_eq_right hac]
        rw [e] at hok ⊢
        rw [List.filter_cons, ite_eq_right hac]
        exact ih _ _ h hok

/-- the first `q` states are treated, with the results `res` -/
def DoneL (n k0 q : ℕ) (res : List LRes) : Prop :=
  ∃ gs, List.Forall₂ (fun (L : List Cell) g => UOK n L.toFinset g) ((vis (n - k0) ((genS k0 start).take q)).filter (accept n)) gs ∧
    CountsL gs (res.flatMap (·.1)) (res.map (·.2)).sum

theorem doneL_zero (n k0 : ℕ) : DoneL n k0 0 [] := ⟨[], by simp [vis], by simp [expG], rfl⟩

theorem partL_spec {Lr : List Cls} {A δ n k0 p q : ℕ} {r : LRes} (h : partL Lr A δ n k0 p q r = true) :
    ∃ gs, List.Forall₂ (fun (L : List Cell) g => UOK n L.toFinset g) ((vis (n - k0) (((genS k0 start).take q).drop p)).filter (accept n)) gs ∧ CountsL gs r.1 r.2 := by
  unfold partL sameL at h
  rw [passL_eq] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hok, hnd⟩, hdd⟩, hsz⟩, hall⟩ := h
  obtain ⟨_, gs, h1, h2⟩ := passL_counts _ ⟨{}, 0, true⟩ [] ⟨by simp [expG], rfl⟩ hok
  generalize (vis (n - k0) (((genS k0 start).take q).drop p)).foldl (stepL (wTab Lr) A δ n) ⟨{}, 0, true⟩ = s at *
  refine ⟨gs, h1, ?_⟩
  rw [List.append_nil] at h2
  have hp : r.1.Perm s.m.toList := by
    have hsub : r.1 ⊆ s.m.toList := fun e he => Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr (hall e he)
    exact ((List.Nodup.of_map _ hnd).subperm hsub).perm_of_length_le (by rw [Std.HashMap.length_toList, hsz])
  refine ⟨?_, ?_⟩
  · exact (((List.reverse_perm gs).symm.map _).trans h2.perm).trans (expG_perm hp.symm)
  · rw [← hdd, ← h2.dd, ((List.reverse_perm gs).map _).sum_eq]

theorem DoneL.step {Lr : List Cls} {A δ n k0 p q : ℕ} {res : List LRes} {r : LRes} (h : DoneL n k0 p res) (hpq : p ≤ q)
    (hr : partL Lr A δ n k0 p q r = true) : DoneL n k0 q (res ++ [r]) := by
  obtain ⟨gs, h1, h2⟩ := h
  obtain ⟨gs', h3, h4⟩ := partL_spec hr
  have e : (genS k0 start).take q = (genS k0 start).take p ++ ((genS k0 start).take q).drop p := by
    conv_lhs => rw [← List.take_append_drop p ((genS k0 start).take q)]
    rw [List.take_take, min_eq_left hpq]
  refine ⟨gs ++ gs', ?_, ?_, ?_⟩
  · rw [e, vis, List.flatMap_append, List.filter_append]; exact List.rel_append h1 h3
  · rw [List.map_append, List.flatMap_append, expG_append]
    exact h2.perm.append (by simpa using h4.perm)
  · rw [List.map_append, List.sum_append, h2.dd, h4.dd]; simp

/-! ### Assignment of the pieces to the places -/

/-- the entries chosen for the pieces of a group -/
def chosen (g : Alloc) : List (Tup × Option Cl) := (g.1.zip g.2).flatMap fun e => List.replicate e.2 e.1

theorem chosen_len : ∀ (a : Grp) (b : List ℕ), b.length = a.length → ((a.zip b).flatMap fun e => List.replicate e.2 e.1).length = b.sum := by
  intro a; induction a with
  | nil => intro b h; have : b = [] := List.eq_nil_of_length_eq_zero (by simpa using h); subst this; rfl
  | cons x a ih =>
      intro b h; cases b with
      | nil => simp at h
      | cons c b => rw [List.zip_cons_cons, List.flatMap_cons, List.length_append, List.length_replicate, ih b (by simpa using h), List.sum_cons]

theorem forall2_replicate {α β : Type} {R : α → β → Prop} {a : α} : ∀ {l : List β}, (∀ b ∈ l, R a b) → List.Forall₂ R (List.replicate l.length a) l
  | [], _ => .nil
  | b :: l, h => .cons (h b (by simp)) (forall2_replicate fun c hc => h c (List.mem_cons_of_mem _ hc))

/-- class of an entry -/
def cOf (e : Tup × Option Cl) : Cl := e.2.getD default

theorem supply_eq (al : List Alloc) (h : ∀ g ∈ al, ∀ e ∈ g.1.zip g.2, e.1.2.isSome = true ∨ e.2 = 0) : expG (supply al) = (al.flatMap chosen).map cOf := by
  have one : ∀ l : List ((Tup × Option Cl) × ℕ), (∀ e ∈ l, e.1.2.isSome = true ∨ e.2 = 0) →
      expG (l.filterMap fun e => match e.1.2 with | some c => some (c, e.2) | none => none) = (l.flatMap fun e => List.replicate e.2 e.1).map cOf := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons e l ih =>
        intro hl
        have ih' := ih fun e he => hl e (List.mem_cons_of_mem _ he)
        obtain ⟨⟨t, o⟩, c⟩ := e
        rw [List.flatMap_cons, List.map_append, ← ih']
        cases o with
        | none =>
            have := hl _ List.mem_cons_self
            simp only [Option.isSome_none, Bool.false_eq_true, false_or] at this
            subst this; simp
        | some κ => simp only [List.filterMap_cons, expG_cons, List.map_replicate]; rfl
  unfold supply
  induction al with
  | nil => rfl
  | cons g al ih =>
      rw [List.flatMap_cons, expG_append, ih fun g' hg' => h g' (List.mem_cons_of_mem _ hg'), List.flatMap_cons, List.map_append]
      exact congrArg (· ++ _) (one (g.1.zip g.2) (h g (by simp)))

theorem supplyD_eq (al : List Alloc) : supplyD al = ((al.flatMap chosen).map fun e => e.1.d).sum := by
  have one : ∀ l : List ((Tup × Option Cl) × ℕ), (l.map fun e => e.1.1.d * (e.2 : ℤ)).sum = ((l.flatMap fun e => List.replicate e.2 e.1).map fun e => e.1.d).sum := by
    intro l; induction l with
    | nil => rfl
    | cons e l ih => rw [List.map_cons, List.sum_cons, ih, List.flatMap_cons, List.map_append, List.sum_append, List.map_replicate, List.sum_replicate]; simp; ring
  unfold supplyD
  induction al with
  | nil => rfl
  | cons g al ih => rw [List.map_cons, List.sum_cons, ih, one, List.flatMap_cons, List.map_append, List.sum_append]; rfl

theorem demand_perm (rs : List RunL) : (expG (demand rs)).Perm (clAll rs) := by
  have rep : ∀ (m : ℕ) (st : List Sl), (expG (st.map fun s => (s.cl, m))).Perm ((List.replicate m st).flatten.map Sl.cl) := by
    intro m st
    induction m with
    | zero =>
        have : ∀ st : List Sl, expG (st.map fun s => (s.cl, 0)) = [] := by intro st; induction st with
          | nil => rfl
          | cons x st ih => rw [List.map_cons, expG_cons, ih]; rfl
        rw [this]; simp
    | succ m ih =>
        rw [List.replicate_succ, List.flatten_cons, List.map_append]
        refine List.Perm.trans ?_ (ih.append_left _)
        clear ih
        induction st with
        | nil => exact List.Perm.refl _
        | cons x st ih =>
            simp only [List.map_cons, expG_cons, List.replicate_succ, List.cons_append]
            refine List.Perm.cons _ ?_
            refine (ih.append_left _).trans ?_
            rw [← List.append_assoc, ← List.append_assoc]
            exact List.perm_append_comm.append_right _
  have blk : ∀ bl : List Blk, (expG (bl.flatMap fun b => b.st.map fun s => (s.cl, b.m))).Perm ((flatR bl).map Sl.cl) := by
    intro bl; induction bl with
    | nil => exact List.Perm.refl _
    | cons b bl ih =>
        have : flatR (b :: bl) = flatB b ++ flatR bl := rfl
        rw [List.flatMap_cons, expG_append, this, List.map_append]; exact (rep b.m b.st).append ih
  unfold demand clAll
  induction rs with
  | nil => exact List.Perm.refl _
  | cons r rs ih =>
      rw [List.flatMap_cons, List.flatMap_cons, expG_append]
      refine List.Perm.append ?_ ih
      rw [expG_cons]; unfold clR
      exact ((blk r.bl).append_left _).trans List.perm_append_comm

/-! ### The fence -/

theorem fence_of_placed {n S A : ℕ} (hn : 1 ≤ n) (hA : 0 < A) {d8 : ℤ} {rs : List RunL} (h : layOK n S A d8 rs = true) {Ds : List PD}
    (hD : List.Forall₂ (Match n) (clAll rs) Ds) (hd : (Ds.map (·.d)).sum = d8) (h1 : ∀ D ∈ Ds, IsPolyomino n D.P0)
    (h2 : Ds.Pairwise fun D D' => ¬ Congruent D.P0 D'.P0) (h3 : ∀ P, IsPolyomino n P → ∃ D ∈ Ds, Congruent D.P0 P) :
    ∃ F, IsFence n F ∧ ∃ R, IsRegion F R ∧ R.card = A := by
  classical
  obtain ⟨G, a, hne, hlink, hgood, hsep, harea⟩ := layout_list h hD hd
  let F : Finset (Finset Cell) := (G.map (·.1)).toFinset
  have hF : ∀ Q, Q ∈ F ↔ ∃ g ∈ G, g.1 = Q := by intro Q; simp [F]
  have hcov : ∀ c, c ∈ cover F ↔ ∃ g ∈ G, c ∈ g.1 := by
    intro c; rw [mem_cover]
    constructor
    · rintro ⟨Q, hQ, hc⟩; obtain ⟨g, hg, rfl⟩ := (hF Q).mp hQ; exact ⟨g, hg, hc⟩
    · rintro ⟨g, hg, hc⟩; exact ⟨g.1, (hF _).mpr ⟨g, hg, rfl⟩, hc⟩
  have hlen := hgood.length_eq
  have hget : ∀ i (hi : i < G.length), Good (Ds[i]'(hlen ▸ hi)) G[i] := fun i hi => hgood.get (hlen ▸ hi) hi
  have hpoly : ∀ i (hi : i < G.length), IsPolyomino n (G[i]).1 := fun i hi => IsPolyomino.congr (hget i hi).cong (h1 _ (List.getElem_mem _))
  obtain ⟨hconn, R, r1, r2, r3, r4⟩ := region_of_list hne hlink (fun g hg => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg
    exact ⟨(hget i hi).opt, (hget i hi).two, (hpoly i hi).2⟩) hsep hA harea hcov
  refine ⟨F, ⟨?_, ?_, ?_, hconn⟩, R, ⟨r1, r2, r3⟩, r4⟩
  · intro P hP
    obtain ⟨g, hg, rfl⟩ := (hF P).mp hP
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg; exact hpoly i hi
  · intro P hP
    obtain ⟨D, hDm, hc⟩ := h3 P hP
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hDm
    have hi' : i < G.length := hlen ▸ hi
    refine ⟨(G[i]).1, ⟨(hF _).mpr ⟨_, List.getElem_mem _, rfl⟩, Congruent.trans hc.symm (hget i hi').cong⟩, ?_⟩
    rintro Q ⟨hQ, hPQ⟩
    obtain ⟨g, hg, rfl⟩ := (hF Q).mp hQ
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
    have e : i = j := by
      by_contra hij
      have hcc : Congruent (Ds[i]).P0 (Ds[j]'(hlen ▸ hj)).P0 := Congruent.trans hc (Congruent.trans hPQ (hget j hj).cong.symm)
      rcases lt_or_gt_of_ne hij with hl | hl
      · exact List.pairwise_iff_getElem.mp h2 i j hi (hlen ▸ hj) hl hcc
      · exact List.pairwise_iff_getElem.mp h2 j i (hlen ▸ hj) hi hl hcc.symm
    subst e; rfl
  · intro P hP Q hQ hPQ
    obtain ⟨g, hg, rfl⟩ := (hF P).mp hP; obtain ⟨g', hg', rfl⟩ := (hF Q).mp hQ
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg'
    have hij : i ≠ j := by rintro rfl; exact hPQ rfl
    rw [Finset.disjoint_left]; intro c c1 c2
    rcases lt_or_gt_of_ne hij with hl | hl
    · exact (List.pairwise_iff_getElem.mp hsep i j hi hj hl c).1 ⟨c1, c2⟩
    · exact (List.pairwise_iff_getElem.mp hsep j i hj hi hl c).1 ⟨c2, c1⟩

/-- **Lower bound from the layout criterion.** -/
theorem lower_bound_lay {n k0 q S A : ℕ} (hn : 1 ≤ n) (hk : k0 < n) (hn31 : n ≤ 31) (hA : 0 < A) {res : List LRes} (hdone : DoneL n k0 q res)
    (hq : (genS k0 start).length ≤ q) {al : List Alloc} {rs : List RunL} (hf : finL n S A res al rs = true) :
    ∃ F, IsFence n F ∧ ∃ R, IsRegion F R ∧ R.card = A := by
  classical
  obtain ⟨gs, hgs, hcnt⟩ := hdone
  rw [List.take_of_length_le hq] at hgs
  have hV : (vis (n - k0) (genS k0 start)).filter (accept n) = (visited k0 (n - k0)).filter (accept n) := rfl
  rw [hV] at hgs
  set V := (visited k0 (n - k0)).filter (accept n) with hVd
  obtain ⟨v1, v2⟩ := accepted_spec (n := n) (k0 := k0) hn hk hn31
  simp only [finL, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hf
  obtain ⟨⟨⟨⟨hnd, hsz⟩, hal⟩, hsame⟩, hlay⟩ := hf
  set T := res.flatMap (·.1) with hT
  -- the groups
  have hal' : ∀ g ∈ al, ∃ c, (mergeG T)[g.1]? = some c ∧ allocOK g c = true := by
    intro g hg; have := hal g hg
    split at this
    · exact absurd this (by simp)
    · next c hc => exact ⟨c, hc, this⟩
  have hal2 : ∀ g ∈ al, g.2.length = g.1.length ∧ (mergeG T)[g.1]? = some g.2.sum ∧ ∀ e ∈ g.1.zip g.2, e.1.2.isSome = true ∨ e.2 = 0 := by
    intro g hg
    obtain ⟨c, hc, h⟩ := hal' g hg
    simp only [allocOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at h
    exact ⟨h.1.1, by rw [h.1.2]; exact hc, h.2⟩
  have hperm1 : (expG T).Perm (al.flatMap fun g => List.replicate g.2.sum g.1) := by
    have p1 : (expG (mergeG T).toList).Perm (expG T) := by
      have := fold_expand T ({} : Std.HashMap Grp ℕ)
      simpa [mergeG, expG] using this
    have p2 : (al.map fun g => (g.1, g.2.sum)).Perm (mergeG T).toList := by
      have hsub : (al.map fun g => (g.1, g.2.sum)) ⊆ (mergeG T).toList := by
        intro e he; obtain ⟨g, hg, rfl⟩ := List.mem_map.mp he
        exact Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr (hal2 g hg).2.1
      have hnd' : (al.map fun g => (g.1, g.2.sum)).Nodup := List.Nodup.of_map Prod.fst (by rw [List.map_map]; exact hnd)
      exact (hnd'.subperm hsub).perm_of_length_le (by rw [Std.HashMap.length_toList, hsz, List.length_map])
    refine p1.symm.trans ((expG_perm p2.symm).trans (List.Perm.of_eq ?_))
    unfold expG; rw [List.flatMap_map]
  have hch : List.Forall₂ (fun (g : Grp) e => e ∈ g ∧ e.2.isSome = true) (al.flatMap fun g => List.replicate g.2.sum g.1) (al.flatMap chosen) := by
    clear hperm1 hsame hlay hnd hsz hal hal'
    induction al with
    | nil => exact .nil
    | cons g al ih =>
        rw [List.flatMap_cons, List.flatMap_cons]
        refine List.rel_append ?_ (ih fun g' hg' => hal2 g' (List.mem_cons_of_mem _ hg'))
        obtain ⟨k1, _, k3⟩ := hal2 g (by simp)
        rw [← chosen_len g.1 g.2 k1]
        refine forall2_replicate fun e he => ?_
        obtain ⟨x, hx, hex⟩ := List.mem_flatMap.mp he
        obtain ⟨m1, m2⟩ := List.mem_replicate.mp hex
        subst m2
        exact ⟨(List.of_mem_zip (show (x.1, x.2) ∈ g.1.zip g.2 from hx)).1, (k3 x hx).resolve_right m1⟩
  -- pieces with their groups, in the order of the choices
  let Z := V.zip gs
  have hZ1 : Z.map (·.1) = V := List.map_fst_zip (by rw [hgs.length_eq])
  have hZ2 : Z.map (·.2) = gs := List.map_snd_zip (by rw [hgs.length_eq])
  have hZ : ∀ z ∈ Z, UOK n z.1.toFinset z.2 := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
    have hi1 : i < V.length := by have : Z.length = min V.length gs.length := List.length_zip; omega
    have hi2 : i < gs.length := hgs.length_eq ▸ hi1
    have e : Z[i] = (V[i], gs[i]) := List.getElem_zip
    rw [e]; exact hgs.get hi1 hi2
  obtain ⟨Z', hp, hZ'⟩ := perm_map_exists (fun z : List Cell × Grp => normG z.2) (l := Z) (l' := al.flatMap fun g => List.replicate g.2.sum g.1) (by
    have : Z.map (fun z => normG z.2) = gs.map normG := by rw [← hZ2, List.map_map]; rfl
    rw [this]; exact hcnt.perm.trans hperm1)
  rw [← hZ', List.forall₂_map_left_iff] at hch
  -- the placements
  have hDs : ∃ Ds : List PD, List.Forall₂ (fun (e : Tup × Option Cl) D => Match n (cOf e) D) (al.flatMap chosen) Ds ∧
      Ds.map (·.P0) = Z'.map (·.1.toFinset) ∧ (Ds.map (·.d)).sum = ((al.flatMap chosen).map fun e => e.1.d).sum + (Z'.map fun z => baseG z.2).sum := by
    have hZ3 : ∀ z ∈ Z', UOK n z.1.toFinset z.2 := fun z hz => hZ z (hp.mem_iff.mp hz)
    generalize al.flatMap chosen = CL at hch
    clear hp hZ'
    induction hch with
    | nil => exact ⟨[], .nil, rfl, rfl⟩
    | @cons z e Z' CL h1 _ ih =>
        obtain ⟨Ds, i1, i2, i3⟩ := ih fun z hz => hZ3 z (List.mem_cons_of_mem _ hz)
        obtain ⟨he, hsome⟩ := h1
        obtain ⟨⟨t, o⟩, ho, rfl⟩ := List.mem_map.mp he
        obtain ⟨κ, rfl⟩ := Option.isSome_iff_exists.mp hsome
        obtain ⟨C, k, hC⟩ := hZ3 z (by simp) _ ho κ rfl
        refine ⟨⟨z.1.toFinset, C, k, t.d⟩ :: Ds, .cons hC i1, by simp [i2], ?_⟩
        simp only [List.map_cons, List.sum_cons, i3, Tup.shift]; ring
  obtain ⟨Ds, d1, d2, d3⟩ := hDs
  -- the order of the arrangement
  have hcl : (clAll rs).Perm ((al.flatMap chosen).map cOf) := by
    rw [← supply_eq al fun g hg => (hal2 g hg).2.2]
    exact ((sameCounts_perm hsame).trans (demand_perm rs)).symm
  have d1' : List.Forall₂ (Match n) ((al.flatMap chosen).map cOf) Ds := by rw [List.forall₂_map_left_iff]; exact d1
  obtain ⟨Es, e1, e2⟩ := List.perm_comp_forall₂ hcl d1'
  have hPp : (Es.map (·.P0)).Perm (V.map (·.toFinset)) := by
    refine (e2.map _).trans ?_
    rw [d2]
    have := (hp.map (fun z : List Cell × Grp => z.1.toFinset))
    refine this.trans (List.Perm.of_eq ?_)
    rw [← hZ1, List.map_map]; rfl
  have hsumd : (Es.map (·.d)).sum = supplyD al + (res.map (·.2)).sum := by
    rw [(e2.map _).sum_eq, d3, supplyD_eq, (hp.map _).sum_eq, ← hcnt.dd]
    congr 2; rw [← hZ2, List.map_map]; rfl
  refine fence_of_placed hn hA hlay e1 hsumd ?_ ?_ ?_
  · intro D hD
    obtain ⟨L, hL, e⟩ := List.mem_map.mp (hPp.mem_iff.mp (List.mem_map_of_mem hD))
    rw [← e]; exact (v1 L hL).2
  · have h1 : (V.map (·.toFinset)).Pairwise fun P Q => ¬ Congruent P Q := by rw [List.pairwise_map]; exact v2
    have h2 := (hPp.symm.pairwise_iff (R := fun P Q => ¬ Congruent P Q) (fun h h' => h h'.symm)).mp h1
    rwa [List.pairwise_map] at h2
  · intro P hP
    obtain ⟨L, hL, h1, h2⟩ := piece_complete hn hn31 hP (j := k0) (k := n - k0) (by omega)
    have : L.toFinset ∈ Es.map (·.P0) := hPp.mem_iff.mpr (List.mem_map_of_mem (List.mem_filter.mpr ⟨hL, h1⟩))
    obtain ⟨D, hD, e⟩ := List.mem_map.mp this
    exact ⟨D, hD, by rw [e]; exact h2⟩

end Fences.Lay

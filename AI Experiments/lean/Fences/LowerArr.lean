import Fences.Tree
import Fences.ComputeArr

/-!
# Correctness of the fence checker with arrays

`lower_bound_arr`: if `fenceOK n A d cuts b` evaluates to `true`, there is an `n`-omino fence with a region of `A` cells.
-/

namespace Fences
open Finset

/-! ### Loops -/

theorem allB_iff (f : ℕ → Bool) : ∀ n, allB f n = true ↔ ∀ i < n, f i = true := by
  intro n; induction n with
  | zero => simp [allB]
  | succ n ih =>
      simp only [allB, Bool.and_eq_true, ih]
      constructor
      · rintro ⟨h1, h2⟩ i hi; rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl; exacts [h2 i h, h1]
      · intro h; exact ⟨h n (by omega), fun i hi => h i (by omega)⟩

theorem sumB_eq (f : ℕ → ℕ) : ∀ n s, sumB f n s = s + ∑ i ∈ range n, f i := by
  intro n; induction n with
  | zero => intro s; simp [sumB]
  | succ n ih => intro s; rw [sumB, ih, sum_range_succ]; omega

/-! ### Cells as numbers -/

def cellK (z : ℕ) : Cell := (((z % wid : ℕ) : ℤ), ((z / wid : ℕ) : ℤ))

theorem cellK_inj {z z' : ℕ} (h : cellK z = cellK z') : z = z' := by
  simp only [cellK, Prod.mk.injEq, Nat.cast_inj, wid] at h; omega

theorem inBox_iff {c : Cell} : inBox c = true ↔ 1 ≤ c.1 ∧ c.1 + 1 < 67108864 ∧ 1 ≤ c.2 := by
  simp only [inBox, Bool.and_eq_true, decide_eq_true_eq, wid, and_assoc]; norm_num

theorem cellK_key {c : Cell} (h : inBox c = true) : cellK (keyC c) = c := by
  rw [inBox_iff] at h
  obtain ⟨x, y⟩ := c
  simp only [cellK, keyC, wid, Prod.mk.injEq] at h ⊢; omega

/-! ### The cells of the pieces -/

theorem pushCells_spec (p : Plc) : ∀ (l : List Cell) (ok : Bool) (a : Array ℕ),
    ((pushCells p l ok a).1 = true → ok = true ∧ ∀ c ∈ l, inBox (p.app c) = true) ∧
    (pushCells p l ok a).2.toList = a.toList ++ (l.map p.app).map keyC := by
  intro l; induction l with
  | nil => intro ok a; simp [pushCells]
  | cons c l ih =>
      intro ok a
      obtain ⟨h1, h2⟩ := ih (ok && inBox (p.app c)) (a.push (keyC (p.app c)))
      refine ⟨fun h => ?_, ?_⟩
      · obtain ⟨h3, h4⟩ := h1 h
        rw [Bool.and_eq_true] at h3
        exact ⟨h3.1, fun x hx => by rcases List.mem_cons.mp hx with rfl | hx; exacts [h3.2, h4 x hx]⟩
      · show (pushCells p l _ _).2.toList = _
        rw [h2]; simp

def leafStep (n : ℕ) (pl : ℕ → Plc) (s : PSt) (k : ℕ) : PSt :=
  let r := pushCells (pl s.j) (decodeN n k) s.ok s.ks; ⟨s.j + 1, r.1, r.2⟩

theorem placeTree_eq (n : ℕ) (pl : ℕ → Plc) : ∀ (d m k : ℕ) (s : PSt), placeTree n pl d m k s = (leavesN d m k).foldl (leafStep n pl) s := by
  intro d; induction d with
  | zero => intro m k s; rfl
  | succ d ih =>
      intro m k s
      have : ∀ (l : List ℕ) (s : PSt), l.foldl (fun s k' => placeTree n pl d (m + 1) k' s) s = (l.flatMap (leavesN d (m + 1))).foldl (leafStep n pl) s := by
        intro l; induction l with
        | nil => intro s; rfl
        | cons a l ih2 => intro s; rw [List.foldl_cons, ih2, ih, List.flatMap_cons, List.foldl_append]
      exact this _ s

/-- `ps` are placed copies of the pieces `ks`, inside of the box -/
def Placed (n : ℕ) (ks : List ℕ) (ps : List (List Cell)) : Prop :=
  List.Forall₂ (fun k p => ∃ q : Plc, p = (decodeN n k).map q.app) ks ps ∧ ∀ p ∈ ps, ∀ c ∈ p, inBox c = true

theorem Placed.append {n : ℕ} {ks ks' : List ℕ} {ps ps' : List (List Cell)} (h : Placed n ks ps) (h' : Placed n ks' ps') :
    Placed n (ks ++ ks') (ps ++ ps') := by
  refine ⟨List.rel_append h.1 h'.1, fun p hp => ?_⟩
  rcases List.mem_append.mp hp with hp | hp; exacts [h.2 p hp, h'.2 p hp]

theorem leafStep_spec (n : ℕ) (pl : ℕ → Plc) : ∀ (ks : List ℕ) (s : PSt), (ks.foldl (leafStep n pl) s).ok = true →
    s.ok = true ∧ ∃ ps, Placed n ks ps ∧ (ks.foldl (leafStep n pl) s).ks.toList = s.ks.toList ++ ps.flatten.map keyC := by
  intro ks; induction ks with
  | nil => intro s h; exact ⟨h, [], ⟨.nil, by simp⟩, by simp⟩
  | cons k ks ih =>
      intro s h
      rw [List.foldl_cons] at h ⊢
      obtain ⟨h1, ps, h2, h3⟩ := ih _ h
      obtain ⟨p1, p2⟩ := pushCells_spec (pl s.j) (decodeN n k) s.ok s.ks
      obtain ⟨p3, p4⟩ := p1 h1
      refine ⟨p3, (decodeN n k).map (pl s.j).app :: ps, ⟨.cons ⟨_, rfl⟩ h2.1, ?_⟩, ?_⟩
      · intro p hp c hc
        rcases List.mem_cons.mp hp with rfl | hp
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc; exact p4 x hx
        · exact h2.2 p hp c hc
      · rw [h3]
        have : (leafStep n pl s k).ks.toList = s.ks.toList ++ ((decodeN n k).map (pl s.j).app).map keyC := p2
        rw [this]; simp

theorem chunk_flat : ∀ (cuts : List (ℕ × ℕ)) (l : List ℕ), (chunk l cuts).flatMap (·.1) = l := by
  intro cuts; induction cuts with
  | nil => intro l; simp [chunk]
  | cons c r ih => intro l; obtain ⟨c, j⟩ := c; simp only [chunk, List.flatMap_cons, ih, List.take_append_drop]

theorem cellsPar_spec {n d : ℕ} {cuts : List (ℕ × ℕ)} {b : ByteArray} (h : (cellsPar n d cuts b).1 = true) :
    ∃ ps, Placed n ((repsF (n - d)).flatMap (leavesN d (n - d))) ps ∧ (cellsPar n d cuts b).2.toList = ps.flatten.map keyC := by
  let run : List ℕ × ℕ → PSt := fun c => c.1.foldl (fun s k => placeTree n (readPlc b) d (n - d) k s) ⟨c.2, true, #[]⟩
  have hrun : ∀ c, run c = (c.1.flatMap (leavesN d (n - d))).foldl (leafStep n (readPlc b)) ⟨c.2, true, #[]⟩ := by
    intro c
    have : ∀ (l : List ℕ) (s : PSt), l.foldl (fun s k => placeTree n (readPlc b) d (n - d) k s) s =
        (l.flatMap (leavesN d (n - d))).foldl (leafStep n (readPlc b)) s := by
      intro l; induction l with
      | nil => intro s; rfl
      | cons a l ih => intro s; rw [List.foldl_cons, ih, placeTree_eq, List.flatMap_cons, List.foldl_append]
    exact this _ _
  have e : cellsPar n d cuts b = (chunk (repsF (n - d)) cuts).foldl (fun r c => (r.1 && (run c).ok, r.2 ++ (run c).ks)) (true, #[]) := by
    unfold cellsPar; rw [List.foldl_map]; rfl
  have gen : ∀ (cs : List (List ℕ × ℕ)) (r : Bool × Array ℕ),
      (cs.foldl (fun r c => (r.1 && (run c).ok, r.2 ++ (run c).ks)) r).1 = true →
      r.1 = true ∧ ∃ ps, Placed n ((cs.flatMap (·.1)).flatMap (leavesN d (n - d))) ps ∧
        (cs.foldl (fun r c => (r.1 && (run c).ok, r.2 ++ (run c).ks)) r).2.toList = r.2.toList ++ ps.flatten.map keyC := by
    intro cs; induction cs with
    | nil => intro r h; exact ⟨h, [], ⟨.nil, by simp⟩, by simp⟩
    | cons c cs ih =>
        intro r h
        rw [List.foldl_cons] at h ⊢
        obtain ⟨h1, ps, h2, h3⟩ := ih _ h
        simp only [Bool.and_eq_true] at h1
        have h4 := h1.2
        rw [hrun] at h4
        obtain ⟨_, ps', h5, h6⟩ := leafStep_spec _ _ _ _ h4
        rw [← hrun] at h6
        refine ⟨h1.1, ps' ++ ps, ?_, ?_⟩
        · rw [List.flatMap_cons, List.flatMap_append]; exact h5.append h2
        · rw [h3, Array.toList_append, h6]; simp
  rw [e] at h ⊢
  obtain ⟨_, ps, h1, h2⟩ := gen _ _ h
  rw [chunk_flat] at h1
  exact ⟨ps, h1, by simpa using h2⟩

/-! ### Sorting -/

theorem sortedOK_spec {P Q S : Array ℕ} (h : sortedOK P Q S = true) :
    (∀ i j, i < j → j < S.size → S.getD i 0 < S.getD j 0) ∧ P.toList.Nodup ∧ ∀ z, z ∈ P.toList ↔ ∃ i < S.size, S.getD i 0 = z := by
  simp only [sortedOK, Bool.and_eq_true, decide_eq_true_eq, allB_iff, Bool.or_eq_true] at h
  obtain ⟨hsz, h⟩ := h
  have mono : ∀ i j, i < j → j < S.size → S.getD i 0 < S.getD j 0 := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => intro hj; have := (h i (by omega)).2; show S.getD i 0 < S.getD (i + 1) 0; have h9 : i + 1 < S.size := hj; omega
    | succ j hij ih => intro hj; have h1 := ih (by omega); have h2 := (h j (by omega)).2; omega
  have inj : ∀ i j, i < S.size → j < S.size → S.getD i 0 = S.getD j 0 → i = j := by
    intro i j hi hj e
    rcases lt_trichotomy i j with h | h | h
    · have := mono i j h hj; omega
    · exact h
    · have := mono j i h hi; omega
  let q : Fin P.size → Fin P.size := fun i => ⟨Q.getD i 0, (h i (by rw [hsz]; exact i.2)).1.1⟩
  have hq : ∀ i, P.getD (q i) 0 = S.getD i 0 := fun i => (h i (by rw [hsz]; exact i.2)).1.2
  have hqi : Function.Injective q := by
    intro i j e
    have h1 := hq i; rw [e, hq j] at h1
    exact Fin.ext (inj _ _ (by rw [hsz]; exact i.2) (by rw [hsz]; exact j.2) h1.symm)
  have hqs := Finite.injective_iff_surjective.mp hqi
  have gP : ∀ i (hi : i < P.size), P.getD i 0 = P[i] := fun i hi => by simp [Array.getD, hi]
  refine ⟨mono, ?_, fun z => ?_⟩
  · rw [List.nodup_iff_injective_get]
    intro a b e
    have ha : (a : ℕ) < P.size := by simpa using a.2
    have hb : (b : ℕ) < P.size := by simpa using b.2
    obtain ⟨i, hi⟩ := hqs ⟨a, ha⟩
    obtain ⟨j, hj⟩ := hqs ⟨b, hb⟩
    have h1 := hq i; have h2 := hq j
    rw [hi] at h1; rw [hj] at h2
    simp only [gP _ ha, gP _ hb] at h1 h2
    simp only [List.get_eq_getElem, Array.getElem_toList] at e
    have h3 := inj i j (by rw [hsz]; exact i.2) (by rw [hsz]; exact j.2) (by rw [← h1, ← h2, e])
    have : i = j := Fin.ext h3
    subst this
    rw [hi] at hj; exact Fin.ext (congrArg Fin.val hj)
  · constructor
    · intro hz
      obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hz
      have ha' : a < P.size := by simpa using ha
      obtain ⟨i, hi⟩ := hqs ⟨a, ha'⟩
      refine ⟨i, by rw [hsz]; exact i.2, ?_⟩
      rw [← hq i, hi]; simp only [gP _ ha', Array.getElem_toList]
    · rintro ⟨i, hi, rfl⟩
      have h1 := hq ⟨i, by omega⟩
      rw [← h1, gP _ (q _).2]
      exact Array.getElem_mem_toList _

/-! ### Search in a graph -/

/-- marked vertices are linked to the root by marked vertices -/
structure Inv2 (E : ℕ → ℕ → Bool) (N root : ℕ) (fl : Array Bool) : Prop where
  size : fl.size = N
  hroot : fl.getD root false = true
  link : ∀ t, fl.getD t false = true →
    Relation.ReflTransGen (fun a b => fl.getD a false = true ∧ fl.getD b false = true ∧ E a b = true) root t

theorem getD_set {fl : Array Bool} {j t : ℕ} : (fl.setIfInBounds j true).getD t false = true ↔ (t = j ∧ j < fl.size) ∨ fl.getD t false = true := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases h : j = t
  · subst h
    by_cases h2 : j < fl.size
    · simp [h2]
    · simp [h2]
  · simp [h, Ne.symm h]

theorem visit_inv {E : ℕ → ℕ → Bool} {N root i j : ℕ} {st : Array Bool × List ℕ} (h : Inv2 E N root st.1) : Inv2 E N root (visit E i st j).1 := by
  obtain ⟨fl, nx⟩ := st
  unfold visit
  simp only
  split_ifs with hc
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    obtain ⟨⟨hi, hE⟩, _⟩ := hc
    simp only at h ⊢
    have up : ∀ t, fl.getD t false = true → (fl.setIfInBounds j true).getD t false = true := fun t ht => getD_set.mpr (.inr ht)
    have old : ∀ t, fl.getD t false = true → Relation.ReflTransGen (fun a b => (fl.setIfInBounds j true).getD a false = true ∧
        (fl.setIfInBounds j true).getD b false = true ∧ E a b = true) root t := fun t ht =>
      rtg_mono (fun a b h => ⟨up a h.1, up b h.2.1, h.2.2⟩) (h.link t ht)
    refine ⟨by rw [Array.size_setIfInBounds, h.size], up _ h.hroot, fun t ht => ?_⟩
    rcases getD_set.mp ht with ⟨rfl, _⟩ | h'
    · exact (old i hi).tail ⟨up i hi, ht, hE⟩
    · exact old t h'
  · exact h

theorem flood_inv {E : ℕ → ℕ → Bool} {nb : ℕ → List ℕ} {N root : ℕ} : ∀ (f : ℕ) (fl : Array Bool) (cur : List ℕ), Inv2 E N root fl →
    Inv2 E N root (flood E nb f fl cur) := by
  have h1 : ∀ i (l : List ℕ) (st : Array Bool × List ℕ), Inv2 E N root st.1 → Inv2 E N root (l.foldl (visit E i) st).1 := by
    intro i l; induction l with
    | nil => intro st h; exact h
    | cons j l ih => intro st h; exact ih _ (visit_inv h)
  have h2 : ∀ (l : List ℕ) (st : Array Bool × List ℕ), Inv2 E N root st.1 →
      Inv2 E N root (l.foldl (fun st i => (nb i).foldl (visit E i) st) st).1 := by
    intro l; induction l with
    | nil => intro st h; exact h
    | cons j l ih => intro st h; exact ih _ (h1 _ _ _ h)
  intro f; induction f with
  | zero => intro fl cur h; exact h
  | succ f ih =>
      intro fl cur h
      cases cur with
      | nil => exact h
      | cons i cur => exact ih _ _ (h2 _ _ h)

theorem init_inv {E : ℕ → ℕ → Bool} {N root : ℕ} (hr : root < N) : Inv2 E N root ((Array.replicate N false).setIfInBounds root true) := by
  refine ⟨by simp, getD_set.mpr (.inl ⟨rfl, by simpa using hr⟩), fun t ht => ?_⟩
  rcases getD_set.mp ht with ⟨rfl, _⟩ | h
  · exact .refl
  · simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate] at h
    split_ifs at h <;> simp at h

/-! ### The region -/

section
variable {S : Array ℕ} {fl : Array Bool}

theorem gapOK_iff {t : ℕ} : gapOK S t = true ↔ t + 1 < S.size ∧ S.getD t 0 / 67108864 = S.getD (t + 1) 0 / 67108864 ∧ S.getD t 0 + 1 < S.getD (t + 1) 0 := by
  simp only [gapOK, Bool.and_eq_true, decide_eq_true_eq, and_assoc]; rfl

theorem coverG_spec {hi : ℕ} : ∀ (f j : ℕ), coverG S fl hi f j = true → j < S.size → ∀ z, S.getD j 0 ≤ z → z ≤ hi →
    (∃ i < S.size, S.getD i 0 = z) ∨ ∃ i, fl.getD i false = true ∧ S.getD i 0 < z ∧ z < S.getD (i + 1) 0 := by
  intro f; induction f with
  | zero => intro j h; simp [coverG] at h
  | succ f ih =>
      intro j h hj z h1 h2
      by_cases e : z = S.getD j 0
      · exact .inl ⟨j, hj, e.symm⟩
      rw [coverG] at h
      by_cases hc : hi ≤ S.getD j 0
      · omega
      · rw [if_neg hc] at h
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
        obtain ⟨⟨h3, h4⟩, h5⟩ := h
        by_cases hz : S.getD (j + 1) 0 ≤ z
        · exact ih _ h5 h3 z hz h2
        · rcases h4 with h4 | h4
          · omega
          · exact .inr ⟨j, h4, by omega, by omega⟩

theorem coverFrom_spec {i lo hi : ℕ} (h : coverFrom S fl i lo hi = true) (z : ℕ) (h1 : lo ≤ z) (h2 : z ≤ hi) :
    (∃ i < S.size, S.getD i 0 = z) ∨ ∃ i, fl.getD i false = true ∧ S.getD i 0 < z ∧ z < S.getD (i + 1) 0 := by
  simp only [coverFrom, Bool.and_eq_true, decide_eq_true_eq] at h
  exact coverG_spec _ _ h.2 h.1.1 z (h.1.2.trans h1) h2

end

/-- the region of the marked gaps -/
theorem region_spec {S : Array ℕ} {A : ℕ} (hmono : ∀ i j, i < j → j < S.size → S.getD i 0 < S.getD j 0) (h : regionG S A = true)
    {C : Finset Cell} (hC : ∀ c, c ∈ C ↔ ∃ i < S.size, cellK (S.getD i 0) = c) :
    ∃ R : Finset Cell, (∀ p ∈ R, p ∉ C) ∧ Connected Adj8 R ∧ (∀ p ∈ R, ∀ q, Adj8 p q → q ∉ C → q ∈ R) ∧ R.card = A := by
  classical
  simp only [regionG, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hroot, hcl⟩, hA⟩ := h
  generalize longest S = root at *
  have hinv : Inv2 (touchG S) S.size root (regionFl S root) := flood_inv _ _ _ (init_inv (by have := gapOK_iff.mp hroot; omega))
  generalize regionFl S root = fl at *
  have hgap : ∀ t, fl.getD t false = true → gapOK S t = true := by
    intro t ht
    rcases (hinv.link t ht).cases_tail with h | ⟨u, _, _, _, h⟩
    · rw [h]; exact hroot
    · simp only [touchG, Bool.and_eq_true] at h; exact h.1.2
  let G : ℕ → Finset ℕ := fun t => Finset.Ioo (S.getD t 0) (S.getD (t + 1) 0)
  let Z : Finset ℕ := ((range S.size).filter fun t => fl.getD t false = true).biUnion G
  have memZ : ∀ z, z ∈ Z ↔ ∃ t, fl.getD t false = true ∧ S.getD t 0 < z ∧ z < S.getD (t + 1) 0 := by
    intro z; simp only [Z, G, mem_biUnion, mem_filter, mem_range, mem_Ioo]
    constructor
    · rintro ⟨t, ⟨_, h1⟩, h2⟩; exact ⟨t, h1, h2⟩
    · rintro ⟨t, h1, h2⟩; exact ⟨t, ⟨by have := gapOK_iff.mp (hgap t h1); omega, h1⟩, h2⟩
  let R : Finset Cell := Z.image cellK
  have memR : ∀ z, cellK z ∈ R ↔ z ∈ Z := by
    intro z; simp only [R, mem_image]
    exact ⟨fun ⟨w, hw, e⟩ => cellK_inj e ▸ hw, fun h => ⟨z, h, rfl⟩⟩
  -- entries of `S` are not in gaps
  have hfree : ∀ t i, t + 1 < S.size → i < S.size → S.getD t 0 < S.getD i 0 → S.getD i 0 < S.getD (t + 1) 0 → False := by
    intro t i ht hi h1 h2
    rcases lt_trichotomy i t with h | h | h
    · have := hmono i t h (by omega); omega
    · subst h; omega
    · rcases Nat.lt_or_ge (t + 1) i with h' | h'
      · have := hmono (t + 1) i h' hi; omega
      · have : i = t + 1 := by omega
        subst this; omega
  refine ⟨R, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro p hp hpC
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hp
    obtain ⟨t, ht, h1, h2⟩ := (memZ z).mp hz
    obtain ⟨i, hi, e⟩ := (hC _).mp hpC
    have := cellK_inj e; subst this
    exact hfree t i (gapOK_iff.mp (hgap t ht)).1 hi h1 h2
  · have h1 := gapOK_iff.mp hroot
    exact ⟨cellK (S.getD root 0 + 1), (memR _).mpr ((memZ _).mpr ⟨root, hinv.hroot, by omega, by omega⟩)⟩
  · -- connected
    let rel : Cell → Cell → Prop := fun a b => a ∈ R ∧ b ∈ R ∧ Adj8 a b
    have sy : ∀ a b : Cell, rel a b → rel b a := fun a b h => ⟨h.2.1, h.1, adj8_symm h.2.2⟩
    have hin : ∀ t, fl.getD t false = true → ∀ z, S.getD t 0 < z → z < S.getD (t + 1) 0 → cellK z ∈ R := fun t ht z h1 h2 =>
      (memR z).mpr ((memZ z).mpr ⟨t, ht, h1, h2⟩)
    have go : ∀ t, fl.getD t false = true → ∀ (k z : ℕ), S.getD t 0 < z → z + k < S.getD (t + 1) 0 →
        Relation.ReflTransGen rel (cellK z) (cellK (z + k)) := by
      intro t ht k; induction k with
      | zero => intro z _ _; exact .refl
      | succ k ih =>
          intro z h1 h2
          have hg := gapOK_iff.mp (hgap t ht)
          refine (ih z h1 (by omega)).tail ⟨hin t ht _ (by omega) (by omega), hin t ht _ (by omega) (by omega), ?_, ?_, ?_⟩
          · intro e; have := cellK_inj e; omega
          · simp only [cellK, wid]; rw [abs_le]; omega
          · simp only [cellK, wid]; rw [abs_le]; omega
    have inner : ∀ t, fl.getD t false = true → ∀ z z', S.getD t 0 < z → z < S.getD (t + 1) 0 → S.getD t 0 < z' → z' < S.getD (t + 1) 0 →
        Relation.ReflTransGen rel (cellK z) (cellK z') := by
      intro t ht z z' h1 h2 h3 h4
      rcases le_total z z' with h | h
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h; exact go t ht k z h1 h4
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h; exact rtg_symm sy (go t ht k z' h3 h2)
    have cross : ∀ t u, fl.getD t false = true → fl.getD u false = true → touchG S t u = true →
        ∃ z z', (S.getD t 0 < z ∧ z < S.getD (t + 1) 0) ∧ (S.getD u 0 < z' ∧ z' < S.getD (u + 1) 0) ∧ rel (cellK z) (cellK z') := by
      intro t u ht hu htu
      simp only [touchG, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at htu
      obtain ⟨⟨g1, g2⟩, h3⟩ := htu
      rw [gapOK_iff] at g1 g2
      have key : ∀ z z', (S.getD t 0 < z ∧ z < S.getD (t + 1) 0) → (S.getD u 0 < z' ∧ z' < S.getD (u + 1) 0) → z ≠ z' →
          |((z % 67108864 : ℕ) : ℤ) - ((z' % 67108864 : ℕ) : ℤ)| ≤ 1 → |((z / 67108864 : ℕ) : ℤ) - ((z' / 67108864 : ℕ) : ℤ)| ≤ 1 → 
          ∃ z z', (S.getD t 0 < z ∧ z < S.getD (t + 1) 0) ∧ (S.getD u 0 < z' ∧ z' < S.getD (u + 1) 0) ∧ rel (cellK z) (cellK z') :=
        fun z z' h1 h2 hne h4 h5 => ⟨z, z', h1, h2, hin t ht z h1.1 h1.2, hin u hu z' h2.1 h2.2, fun e => hne (cellK_inj e), h4, h5⟩
      simp only [wid] at h3
      generalize S.getD t 0 = a at *
      generalize S.getD (t + 1) 0 = b at *
      generalize S.getD u 0 = c at *
      generalize S.getD (u + 1) 0 = d at *
      rcases h3 with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · -- `u` is in the next row
        by_cases c1 : c + 1 < b + 67108864
        · by_cases c2 : a + 67108864 < c + 1
          · exact key (c + 1 - 67108864) (c + 1) (by omega) (by omega) (by omega) (by rw [abs_le]; omega) (by rw [abs_le]; omega)
          · by_cases c3 : a + 1 + 67108864 < d
            · exact key (a + 1) (a + 1 + 67108864) (by omega) (by omega) (by omega) (by rw [abs_le]; omega) (by rw [abs_le]; omega)
            · exact key (a + 1) (d - 1) (by omega) (by omega) (by omega) (by rw [abs_le]; omega) (by rw [abs_le]; omega)
        · exact key (b - 1) (c + 1) (by omega) (by omega) (by omega) (by rw [abs_le]; omega) (by rw [abs_le]; omega)
      · by_cases c1 : a + 1 < d + 67108864
        · by_cases c2 : c + 67108864 < a + 1
          · exact key (a + 1) (a + 1 - 67108864) (by omega) (by omega) (by omega) (by rw [abs_le]; omega) (by rw [abs_le]; omega)
          · by_cases c3 : c + 1 + 67108864 < b
            · exact key (c + 1 + 67108864) (c + 1) (by omega) (by omega) (by omega) (by rw [abs_le]; omega) (by rw [abs_le]; omega)
            · exact key (b - 1) (c + 1) (by omega) (by omega) (by omega) (by rw [abs_le]; omega) (by rw [abs_le]; omega)
        · exact key (a + 1) (d - 1) (by omega) (by omega) (by omega) (by rw [abs_le]; omega) (by rw [abs_le]; omega)
    have groot := gapOK_iff.mp hroot
    have main : ∀ t, fl.getD t false = true → ∀ z, S.getD t 0 < z → z < S.getD (t + 1) 0 →
        Relation.ReflTransGen rel (cellK (S.getD root 0 + 1)) (cellK z) := by
      intro t ht
      have := hinv.link t ht
      induction this with
      | refl => intro z h1 h2; exact inner root hinv.hroot _ _ (by omega) (by omega) h1 h2
      | @tail u t _ hs ih =>
          intro z h1 h2
          obtain ⟨x, x', h3, h4, h5⟩ := cross u t hs.1 hs.2.1 hs.2.2
          exact ((ih hs.1 x h3.1 h3.2).tail h5).trans (inner t ht _ _ h4.1 h4.2 h1 h2)
    intro p hp q hq
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hp
    obtain ⟨z', hz', rfl⟩ := mem_image.mp hq
    obtain ⟨t, ht, h1, h2⟩ := (memZ z).mp hz
    obtain ⟨t', ht', h1', h2'⟩ := (memZ z').mp hz'
    exact (rtg_symm sy (main t ht z h1 h2)).trans (main t' ht' z' h1' h2')
  · -- maximal
    intro p hp q hpq hqC
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hp
    obtain ⟨t, ht, h1, h2⟩ := (memZ z).mp hz
    have hg := gapOK_iff.mp (hgap t ht)
    have hc := (allB_iff _ _).mp hcl t (by omega)
    simp only [ht, ite_true, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨c1, c2⟩, c3⟩ := hc
    have fin : ∀ z', cellK z' = q → ((∃ i < S.size, S.getD i 0 = z') ∨ ∃ i, fl.getD i false = true ∧ S.getD i 0 < z' ∧ z' < S.getD (i + 1) 0) → q ∈ R := by
      rintro z' rfl (⟨i, hi, e⟩ | h)
      · exact absurd ((hC _).mpr ⟨i, hi, by rw [e]⟩) hqC
      · exact (memR _).mpr ((memZ _).mpr h)
    obtain ⟨x, y⟩ := q
    obtain ⟨_, hx, hy⟩ := hpq
    simp only [cellK, abs_le, wid] at hx hy
    have c2' := coverFrom_spec c2; have c3' := coverFrom_spec c3
    simp only [wid] at c1 c2' c3'
    have s0 : (∃ i < S.size, S.getD i 0 = S.getD t 0) := ⟨t, by omega, rfl⟩
    have s1 : (∃ i < S.size, S.getD i 0 = S.getD (t + 1) 0) := ⟨t + 1, by omega, rfl⟩
    have hxy : 0 ≤ x ∧ x < 67108864 ∧ 0 ≤ y := by
      generalize S.getD t 0 = a at *
      generalize S.getD (t + 1) 0 = b at *
      omega
    obtain ⟨hx0, hx1, hy0⟩ := hxy
    have hq : cellK (y.toNat * 67108864 + x.toNat) = (x, y) := by simp only [cellK, wid, Prod.mk.injEq]; omega
    refine fin _ hq ?_
    have hyc : y = ((z / 67108864 : ℕ) : ℤ) ∨ y = ((z / 67108864 : ℕ) : ℤ) + 1 ∨ y = ((z / 67108864 : ℕ) : ℤ) - 1 := by omega
    rcases hyc with hyc | hyc | hyc
    · by_cases e1 : y.toNat * 67108864 + x.toNat = S.getD t 0
      · rw [e1]; exact .inl s0
      by_cases e2 : y.toNat * 67108864 + x.toNat = S.getD (t + 1) 0
      · rw [e2]; exact .inl s1
      refine .inr ⟨t, ht, ?_, ?_⟩ <;> clear s0 s1 c2' c3' fin hC memR memZ <;>
        generalize S.getD t 0 = a at * <;> generalize S.getD (t + 1) 0 = b at * <;> omega
    · refine c2' _ ?_ ?_ <;> clear s0 s1 c2' c3' fin hC memR memZ <;>
        generalize S.getD t 0 = a at * <;> generalize S.getD (t + 1) 0 = b at * <;> omega
    · refine c3' _ ?_ ?_ <;> clear s0 s1 c2' c3' fin hC memR memZ <;>
        generalize S.getD t 0 = a at * <;> generalize S.getD (t + 1) 0 = b at * <;> omega
  · -- the number of cells
    have e1 : R.card = Z.card := card_image_of_injective _ fun _ _ h => cellK_inj h
    rw [e1, card_biUnion]
    · rw [← hA, areaG, sumB_eq, Nat.zero_add, sum_filter]
      refine sum_congr rfl fun t _ => ?_
      simp only [G, Nat.card_Ioo]
    · intro t ht u hu hne
      have ht' := gapOK_iff.mp (hgap t (mem_filter.mp ht).2)
      have hu' := gapOK_iff.mp (hgap u (mem_filter.mp hu).2)
      show Disjoint (G t) (G u)
      rw [Finset.disjoint_left]
      intro z h1 h2
      simp only [G, mem_Ioo] at h1 h2
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · rcases Nat.lt_or_ge (t + 1) u with h' | h'
        · have := hmono (t + 1) u h' (by omega); omega
        · have : u = t + 1 := by omega
          subst this; omega
      · rcases Nat.lt_or_ge (u + 1) t with h' | h'
        · have := hmono (u + 1) t h' (by omega); omega
        · have : t = u + 1 := by omega
          subst this; omega

/-! ### The theorem -/

theorem f2_right {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ R l l') : ∀ {b}, b ∈ l' → ∃ a ∈ l, R a b := by
  induction h with
  | nil => intro b hb; simp at hb
  | cons h _ ih =>
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨_, by simp, h⟩
      · obtain ⟨a, ha, h'⟩ := ih hb; exact ⟨a, by simp [ha], h'⟩

theorem f2_left {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ R l l') : ∀ {a}, a ∈ l → ∃ b ∈ l', R a b := by
  induction h with
  | nil => intro b hb; simp at hb
  | cons h _ ih =>
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨_, by simp, h⟩
      · obtain ⟨a, ha, h'⟩ := ih hb; exact ⟨a, by simp [ha], h'⟩

theorem app_congr {q : Plc} {L : List Cell} : Congruent L.toFinset (L.map q.app).toFinset := by
  refine ⟨q.sw, q.nx, q.ny, (q.tx, q.ty), ?_⟩
  ext x
  have e : ∀ c : Cell, q.app c = sym q.sw q.nx q.ny c + (q.tx, q.ty) := fun c => rfl
  simp only [List.mem_toFinset, List.mem_map, mem_image, e]

/-- placed copies of all pieces that do not overlap and are connected form a fence -/
theorem fence_of_placed {n : ℕ} (hn : 1 ≤ n) (hn16 : n ≤ 32) {ks : List ℕ} (hks : ks.Perm (repsN n)) {ps : List (List Cell)} (hp : Placed n ks ps)
    (hnd : ps.flatten.Nodup) (hne : ps.flatten ≠ [])
    (hcon : ∀ a ∈ ps.flatten, ∀ b ∈ ps.flatten, Relation.ReflTransGen (fun a b => a ∈ ps.flatten ∧ b ∈ ps.flatten ∧ Adj4 a b) a b) :
    ∃ F, IsFence n F ∧ ∀ c, c ∈ cover F ↔ c ∈ ps.flatten := by
  classical
  rw [List.nodup_flatten] at hnd
  obtain ⟨hndp, hpw⟩ := hnd
  have hrep : ∀ k ∈ ks, Rep n k := fun k hk => rep_spec n hn hn16 k (hks.mem_iff.mp hk)
  -- the number of a piece
  have hex : ∀ p ∈ ps, ∃ k ∈ ks, Congruent (decodeN n k).toFinset p.toFinset := by
    intro p hp'
    obtain ⟨k, hk, q, e⟩ := f2_right hp.1 hp'
    exact ⟨k, hk, by rw [e]; exact app_congr⟩
  have hex' : ∀ k ∈ ks, ∃ p ∈ ps, Congruent (decodeN n k).toFinset p.toFinset := by
    intro k hk
    obtain ⟨p, hp', q, e⟩ := f2_left hp.1 hk
    exact ⟨p, hp', by rw [e]; exact app_congr⟩
  have key : ∀ k ∈ ks, ∀ k' ∈ ks, Congruent (decodeN n k).toFinset (decodeN n k').toFinset → k = k' := by
    intro k hk k' hk' h
    have r := hrep k hk; have r' := hrep k' hk'
    rw [← r.can, ← r'.can]
    refine canon_congr r.nd r'.nd ?_ (box_small hn16 r.box) (box_small hn16 r'.box) h
    intro e; have := decodeN_length n k; rw [e] at this; simp at this; omega
  -- congruent pieces are equal
  have same : ∀ {ks : List ℕ} {ps : List (List Cell)}, List.Forall₂ (fun k p => ∃ q : Plc, p = (decodeN n k).map q.app) ks ps → ks.Nodup →
      (∀ k ∈ ks, ∀ k' ∈ ks, Congruent (decodeN n k).toFinset (decodeN n k').toFinset → k = k') →
      ∀ p ∈ ps, ∀ p' ∈ ps, Congruent p.toFinset p'.toFinset → p = p' := by
    intro ks ps h
    induction h with
    | nil => intro _ _ p hp; simp at hp
    | @cons k p ks ps hkp h ih =>
        intro hnd hkey a ha b hb hab
        obtain ⟨q, rfl⟩ := hkp
        have cross : ∀ b ∈ ps, ¬ Congruent (decodeN n k).toFinset b.toFinset := by
          intro b hb hc
          obtain ⟨k', hk', q', e⟩ := f2_right h hb
          have h1 : Congruent (decodeN n k).toFinset (decodeN n k').toFinset := hc.trans (by rw [e]; exact app_congr.symm)
          have := hkey k (by simp) k' (by simp [hk']) h1
          subst this; exact (List.nodup_cons.mp hnd).1 hk'
        rcases List.mem_cons.mp ha with rfl | ha <;> rcases List.mem_cons.mp hb with rfl | hb
        · rfl
        · exact absurd (app_congr.trans hab) (cross b hb)
        · exact absurd (app_congr.trans hab.symm) (cross a ha)
        · exact ih (List.nodup_cons.mp hnd).2 (fun x hx y hy => hkey x (by simp [hx]) y (by simp [hy])) a ha b hb hab
  have same' := same hp.1 (hks.nodup_iff.mpr (repsN_nodup n)) key
  let F : Finset (Finset Cell) := (ps.map List.toFinset).toFinset
  have memF : ∀ Q, Q ∈ F ↔ ∃ p ∈ ps, p.toFinset = Q := by intro Q; simp [F]
  have hcover : ∀ c, c ∈ cover F ↔ c ∈ ps.flatten := by
    intro c; rw [mem_cover, List.mem_flatten]
    constructor
    · rintro ⟨Q, hQ, hc⟩; obtain ⟨p, hp', rfl⟩ := (memF Q).mp hQ; exact ⟨p, hp', by simpa using hc⟩
    · rintro ⟨p, hp', hc⟩; exact ⟨p.toFinset, (memF _).mpr ⟨p, hp', rfl⟩, by simpa using hc⟩
  refine ⟨F, ⟨?_, ?_, ?_, ?_⟩, hcover⟩
  · intro Q hQ
    obtain ⟨p, hp', rfl⟩ := (memF Q).mp hQ
    obtain ⟨k, hk, h⟩ := hex p hp'
    exact IsPolyomino.congr h (hrep k hk).poly
  · intro P hP
    obtain ⟨k, hk, hkP⟩ := reps_complete n hn hn16 P hP
    obtain ⟨p, hp', h⟩ := hex' k (hks.mem_iff.mpr hk)
    have h2 : Congruent P p.toFinset := hkP.symm.trans h
    refine ⟨p.toFinset, ⟨(memF _).mpr ⟨p, hp', rfl⟩, h2⟩, ?_⟩
    rintro Q ⟨hQ, hPQ⟩
    obtain ⟨q, hq, rfl⟩ := (memF Q).mp hQ
    rw [same' p hp' q hq (h2.symm.trans hPQ)]
  · intro P hP Q hQ hne'
    obtain ⟨p, hp', rfl⟩ := (memF P).mp hP
    obtain ⟨q, hq, rfl⟩ := (memF Q).mp hQ
    rw [Finset.disjoint_left]
    intro c hc hc'
    rw [List.mem_toFinset] at hc hc'
    have hpq : p ≠ q := fun e => hne' (by rw [e])
    exact hpw.forall hp' hq hpq hc hc'
  · obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ hne
    refine ⟨⟨c, (hcover c).mpr hc⟩, fun a ha b hb => ?_⟩
    exact rtg_mono (fun a b h => ⟨(hcover a).mpr h.1, (hcover b).mpr h.2.1, h.2.2⟩) (hcon a ((hcover a).mp ha) b ((hcover b).mp hb))

theorem adjK_adj {x y : ℕ} (h : adjK x y = true) (hx : 1 ≤ x % 67108864 ∧ x % 67108864 + 1 < 67108864)
    (hy : 1 ≤ y % 67108864 ∧ y % 67108864 + 1 < 67108864) : Adj4 (cellK x) (cellK y) := by
  simp only [adjK, Bool.or_eq_true, decide_eq_true_eq] at h
  simp only [wid] at h
  rw [adj4_iff]
  simp only [cellK, wid, Prod.mk.injEq]
  omega

/-- **Lower bound from the check with arrays.** -/
theorem lower_bound_arr {n A d : ℕ} (hd : d < n) (hn16 : n ≤ 32) {cuts : List (ℕ × ℕ)} {b : ByteArray} (h : fenceOK n A d cuts b = true) :
    ∃ F, IsFence n F ∧ ∃ R, IsRegion F R ∧ R.card = A := by
  classical
  simp only [fenceOK, sortAll, Bool.and_eq_true] at h
  obtain ⟨hcells, ⟨⟨hsort, hpos⟩, hconn⟩, hreg⟩ := h
  obtain ⟨ps, hpl, hkeys⟩ := cellsPar_spec hcells
  generalize (cellsPar n d cuts b).2 = P at *
  replace hpos := of_decide_eq_true hpos
  generalize (sortIdx P).map (fun i => P.getD i 0) = S at *
  obtain ⟨hmono, hnd, hmem⟩ := sortedOK_spec hsort
  rw [hkeys] at hnd hmem
  have hks := leaves_perm d (n - d) (by omega) (by omega)
  rw [Nat.sub_add_cancel hd.le, ← repsF_eq (n - d)] at hks
  have hbox : ∀ c ∈ ps.flatten, inBox c = true := by
    intro c hc; obtain ⟨p, hp, hc⟩ := List.mem_flatten.mp hc; exact hpl.2 p hp c hc
  have hcell : ∀ c, c ∈ ps.flatten ↔ ∃ i < S.size, cellK (S.getD i 0) = c := by
    intro c
    constructor
    · intro hc
      obtain ⟨i, hi, e⟩ := (hmem _).mp (List.mem_map_of_mem hc)
      exact ⟨i, hi, by rw [e, cellK_key (hbox c hc)]⟩
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨c, hc, e⟩ := List.mem_map.mp ((hmem _).mpr ⟨i, hi, rfl⟩)
      rw [← e, cellK_key (hbox c hc)]; exact hc
  have hrange : ∀ i < S.size, 1 ≤ S.getD i 0 % 67108864 ∧ S.getD i 0 % 67108864 + 1 < 67108864 := by
    intro i hi
    have h1 := inBox_iff.mp (hbox _ ((hcell _).mpr ⟨i, hi, rfl⟩))
    simp only [cellK, wid] at h1; omega
  -- the fence is connected
  have hlink : ∀ i < S.size, Relation.ReflTransGen (fun a b => a ∈ ps.flatten ∧ b ∈ ps.flatten ∧ Adj4 a b) (cellK (S.getD 0 0)) (cellK (S.getD i 0)) := by
    simp only [fenceConn, allB_iff] at hconn
    have hinv := flood_inv (nb := fun i => let z := S.getD i 0; [i + 1, i - 1, look S i (z + wid), look S i (z - wid)]) S.size _ [0]
      (init_inv (E := fun i j => adjK (S.getD i 0) (S.getD j 0)) hpos)
    intro i hi
    have hl := hinv.link i (hconn i hi)
    have lt : ∀ {fl : Array Bool} {i : ℕ}, fl.size = S.size → fl.getD i false = true → i < S.size := by
      intro fl i h1 h2; by_contra h3; simp [Array.getD, h1, h3] at h2
    have hsz := hinv.size
    clear hinv hconn
    generalize flood _ _ _ _ _ = fl at hl hsz
    refine Relation.ReflTransGen.lift (p := fun a b => a ∈ ps.flatten ∧ b ∈ ps.flatten ∧ Adj4 a b) (fun i => cellK (S.getD i 0)) (fun a b hab => ?_) _ _ hl
    obtain ⟨ha, hb, hab⟩ := hab
    have ha' := lt hsz ha; have hb' := lt hsz hb
    refine ⟨(hcell _).mpr ⟨a, ha', rfl⟩, (hcell _).mpr ⟨b, hb', rfl⟩, ?_⟩
    exact adjK_adj hab (hrange a ha') (hrange b hb')
  have sy : ∀ a b : Cell, (a ∈ ps.flatten ∧ b ∈ ps.flatten ∧ Adj4 a b) → (b ∈ ps.flatten ∧ a ∈ ps.flatten ∧ Adj4 b a) :=
    fun a b h => ⟨h.2.1, h.1, adj4_symm h.2.2⟩
  obtain ⟨F, hF, hcov⟩ := fence_of_placed (by omega) hn16 hks hpl (List.Nodup.of_map _ hnd)
    (List.ne_nil_of_mem ((hcell _).mpr ⟨0, hpos, rfl⟩)) (by
      intro a ha b hb
      obtain ⟨i, hi, rfl⟩ := (hcell a).mp ha
      obtain ⟨j, hj, rfl⟩ := (hcell b).mp hb
      exact (rtg_symm sy (hlink i hi)).trans (hlink j hj))
  obtain ⟨R, h1, h2, h3, h4⟩ := region_spec hmono hreg (C := cover F) (fun c => (hcov c).trans (hcell c))
  exact ⟨F, hF, R, ⟨h1, h2, h3⟩, h4⟩

end Fences

import Fences.OneArc
import Fences.ComputeFour

/-!
# Correctness of the exact search over four arcs

`excl4_sound`: the same statement as `excl_sound`, for the program `excl4` (Section 5.3 of the paper). The conditions on closing
the polygon are not used; whole vectors are used through the residues of the numbers of parts in the eight directions.
-/

namespace Fences.Four
open Finset

/-! ### Options with a value -/

def LeO (o : Option ℤ) (v : ℤ) : Prop := ∃ a, o = some a ∧ a ≤ v

theorem omin_left {a : Option ℤ} (b : Option ℤ) {v : ℤ} (h : LeO a v) : LeO (omin a b) v := by
  obtain ⟨x, rfl, hx⟩ := h
  cases b with
  | none => exact ⟨x, rfl, hx⟩
  | some y => refine ⟨_, rfl, ?_⟩; split_ifs <;> omega

theorem omin_right (a : Option ℤ) {b : Option ℤ} {v : ℤ} (h : LeO b v) : LeO (omin a b) v := by
  obtain ⟨x, rfl, hx⟩ := h
  cases a with
  | none => exact ⟨x, rfl, hx⟩
  | some y => refine ⟨_, rfl, ?_⟩; split_ifs <;> omega

theorem loopQ_acc (f : Key → Option ℤ) (x dy v : ℤ) : ∀ (n : ℕ) (y : ℤ) (acc : Option ℤ), LeO acc v → LeO (loopQ f x dy n y acc) v
  | 0, _, _, h => h
  | n + 1, y, acc, h => loopQ_acc f x dy v n _ _ (omin_left _ h)

theorem loopQ_le (f : Key → Option ℤ) (x dy v : ℤ) : ∀ (n : ℕ) (y : ℤ) (acc : Option ℤ) (i : ℕ), i < n →
    LeO (f (x, ((y + i * dy).natAbs : ℤ))) v → LeO (loopQ f x dy n y acc) v
  | 0, _, _, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | n + 1, y, acc, 0, _, h => loopQ_acc f x dy v n _ _ (omin_right _ (by simpa using h))
  | n + 1, y, acc, i + 1, hi, h => loopQ_le f x dy v n _ _ i (by omega) (by
      have e : y + dy + (i : ℤ) * dy = y + ((i + 1 : ℕ) : ℤ) * dy := by push_cast; ring
      rw [e]; exact h)

theorem loopP_acc (u : Th4) (f : Key → Option ℤ) (ey : ℤ) (k : Key) (v : ℤ) : ∀ (n : ℕ) (p : ℤ) (acc : Option ℤ), LeO acc v →
    LeO (loopP u f ey k n p acc) v
  | 0, _, _, h => h
  | n + 1, p, acc, h => loopP_acc u f ey k v n _ _ (loopQ_acc _ _ _ _ _ _ _ h)

theorem loopP_le (u : Th4) (f : Key → Option ℤ) (ey : ℤ) (k : Key) (v : ℤ) : ∀ (n : ℕ) (p : ℤ) (acc : Option ℤ) (j i : ℕ), j < n →
    i < u.qn ey k (p + j) → LeO (f (k.1 + u.t.A * (p + j), ((k.2 + u.t.C * (u.q0 ey k (p + j) + 2 * (i : ℤ))).natAbs : ℤ))) v →
    LeO (loopP u f ey k n p acc) v
  | 0, _, _, _, _, hj, _, _ => absurd hj (Nat.not_lt_zero _)
  | n + 1, p, acc, 0, i, _, hi, h => by
      rw [Nat.cast_zero, add_zero] at hi h
      refine loopP_acc u f ey k v n _ _ (loopQ_le _ _ _ _ _ _ _ i hi ?_)
      have e : k.2 + u.t.C * u.q0 ey k p + (i : ℤ) * (2 * u.t.C) = k.2 + u.t.C * (u.q0 ey k p + 2 * (i : ℤ)) := by ring
      rw [e]; exact h
  | n + 1, p, acc, j + 1, i, hj, hi, h => by
      have e : p + ((j + 1 : ℕ) : ℤ) = p + 1 + j := by push_cast; ring
      rw [e] at hi h
      exact loopP_le u f ey k v n _ _ j i (by omega) hi h

/-! ### The ranges contain all steps -/

/-- conditions on the weights of a threshold -/
structure _root_.Fences.Th.Pos (t : Th) : Prop where
  A : 0 < t.A
  ds : 0 < t.ds
  dt : 0 ≤ t.dt
  C : t.C = 0 ∨ 0 < t.dt

theorem range_mem {u : Th4} (hu : u.t.Pos) {bud : ℤ} {k : Key} {p q : ℤ} (hp0 : 0 ≤ p) (hpm : p ≤ u.m) (hq : |q| ≤ p)
    (hpar : (p - q) % 2 = 0) (hC : u.t.C = 0 → q = p) (hcost : u.t.cost (k.1 + u.t.A * p) (k.2 + u.t.C * q) ≤ bud) :
    (u.p0 (u.ex bud) k ≤ p ∧ p ≤ u.p1 (u.ex bud) k) ∧ ∃ i : ℕ, i < u.qn (u.ey bud) k p ∧ q = u.q0 (u.ey bud) k p + 2 * (i : ℤ) := by
  obtain ⟨hA, hds, hdt, hC'⟩ := hu
  have c1 : u.t.ds * (4 * (k.1 + u.t.A * p) - u.t.X) ^ 2 ≤ bud := by
    have : 0 ≤ 16 * u.t.dt * (k.2 + u.t.C * q) ^ 2 := by positivity
    unfold Th.cost at hcost; linarith
  have c2 : 16 * u.t.dt * (k.2 + u.t.C * q) ^ 2 ≤ bud := by
    have : 0 ≤ u.t.ds * (4 * (k.1 + u.t.A * p) - u.t.X) ^ 2 := by positivity
    unfold Th.cost at hcost; linarith
  have e1 : |4 * (k.1 + u.t.A * p) - u.t.X| ≤ u.ex bud := abs_le_isq hds c1
  have hA' : (0 : ℤ) < u.t.A := by exact_mod_cast hA
  rw [abs_le] at e1
  constructor
  · unfold Th4.p0 Th4.p1
    generalize u.ex bud = e at *
    refine ⟨max_le hp0 ?_, le_min hpm ?_⟩
    · have : -p ≤ (k.1 + (e - u.t.X) / 4) / u.t.A := by
        rw [Int.le_ediv_iff_mul_le hA']
        have : -(k.1 + u.t.A * p) ≤ (e - u.t.X) / 4 := by omega
        linarith
      linarith
    · rw [Int.le_ediv_iff_mul_le hA']
      have : k.1 + u.t.A * p ≤ (u.t.X + e) / 4 := by omega
      linarith
  · by_cases hC0 : u.t.C = 0
    · exact ⟨0, by simp [Th4.qn, hC0], by simp [Th4.q0, hC0, hC hC0]⟩
    · have hdt' : 0 < u.t.dt := hC'.resolve_left hC0
      have e2 : |k.2 + u.t.C * q| ≤ u.ey bud := abs_le_isq (by positivity : 0 < 16 * u.t.dt) c2
      have hCp : (0 : ℤ) < u.t.C := by exact_mod_cast Nat.pos_of_ne_zero hC0
      rw [abs_le] at e2 hq
      unfold Th4.qn Th4.q0
      simp only [hC0, ite_false]
      generalize u.ey bud = ey at *
      have h1 : -((ey + k.2) / u.t.C) ≤ q := by
        have : -q ≤ (ey + k.2) / u.t.C := by rw [Int.le_ediv_iff_mul_le hCp]; linarith [e2.1]
        linarith
      have h2 : q ≤ (ey - k.2) / u.t.C := by rw [Int.le_ediv_iff_mul_le hCp]; linarith [e2.2]
      have h3 := max_le hq.1 h1
      have h4 := le_min hq.2 h2
      generalize max (-p) (-((ey + k.2) / u.t.C)) = lo at *
      generalize min p ((ey - k.2) / u.t.C) = hi at *
      exact ⟨((q - (lo + (lo - p) % 2)) / 2).toNat, by omega, by omega⟩

theorem best_le {u : Th4} (hu : u.t.Pos) {bud : ℤ} {k : Key} {p q : ℤ} (hp0 : 0 ≤ p) (hpm : p ≤ u.m) (hq : |q| ≤ p)
    (hpar : (p - q) % 2 = 0) (hC : u.t.C = 0 → q = p) (hcost : u.t.cost (k.1 + u.t.A * p) (k.2 + u.t.C * q) ≤ bud)
    {f : Key → Option ℤ} {v : ℤ} (h : LeO (f (k.1 + u.t.A * p, ((k.2 + u.t.C * q).natAbs : ℤ))) v) : LeO (u.best bud f k) v := by
  obtain ⟨⟨h1, h2⟩, i, hi, rfl⟩ := range_mem hu hp0 hpm hq hpar hC hcost
  unfold Th4.best
  simp only
  have e : p = u.p0 (u.ex bud) k + ((p - u.p0 (u.ex bud) k).toNat : ℤ) := by omega
  refine loopP_le u f _ k v _ _ _ (p - u.p0 (u.ex bud) k).toNat i (by omega) (by rw [← e]; exact hi) (by rw [← e]; exact h)

theorem opts_mem {u : Th4} (hu : u.t.Pos) {bud : ℤ} {k : Key} {p q : ℤ} (hp0 : 0 ≤ p) (hpm : p ≤ u.m) (hq : |q| ≤ p)
    (hpar : (p - q) % 2 = 0) (hC : u.t.C = 0 → q = p) (hcost : u.t.cost (k.1 + u.t.A * p) (k.2 + u.t.C * q) ≤ bud)
    {f : Key → Option ℤ} {v : ℤ} (h : LeO (f (k.1 + u.t.A * p, ((k.2 + u.t.C * q).natAbs : ℤ))) v) :
    ∃ z ∈ u.opts bud f k, z.p = p ∧ z.k = (k.1 + u.t.A * p, ((k.2 + u.t.C * q).natAbs : ℤ)) ∧
      z.w = u.t.cost (k.1 + u.t.A * p) (k.2 + u.t.C * q) ∧ z.r = (p + q) / 2 % u.G + (p - q) / 2 % u.G ∧ z.red ≤ v := by
  obtain ⟨⟨h1, h2⟩, i, hi, rfl⟩ := range_mem hu hp0 hpm hq hpar hC hcost
  obtain ⟨a, ha, hav⟩ := h
  refine ⟨⟨p, _, u.t.cost (k.1 + u.t.A * p) (((k.2 + u.t.C * (u.q0 (u.ey bud) k p + 2 * (i : ℤ))).natAbs : ℤ)), _, a⟩, ?_, rfl, rfl, ?_, rfl, hav⟩
  · unfold Th4.opts
    simp only [List.mem_flatMap, List.mem_filterMap, List.mem_range, mem_irange]
    exact ⟨p, ⟨h1, h2⟩, i, hi, by rw [ha]⟩
  · simp only [Th.cost, Int.natCast_natAbs, sq_abs]

/-! ### The tables -/

def TabsOK (bud : ℤ) : List Th4 → List Tab → Prop
  | u :: us, tab :: tabs => (∀ (k : Key) (e : Option ℤ), tab[k]? = some e → e = totS bud u us k) ∧ TabsOK bud us tabs
  | _, _ => True

theorem look_eq {bud : ℤ} {u : Th4} {us : List Th4} {tab : Tab} (h : ∀ (k : Key) (e : Option ℤ), tab[k]? = some e → e = totS bud u us k) :
    look bud u us tab = totS bud u us := by
  funext k; unfold look
  split
  · next e he => exact h k e he
  · rfl

theorem valT_eq {bud : ℤ} : ∀ (us : List Th4) (tabs : List Tab), TabsOK bud us tabs → valT bud us tabs = valS bud us
  | [], [], _ => rfl
  | [], _ :: _, _ => rfl
  | _ :: _, [], _ => rfl
  | u :: us, tab :: tabs, h => by
      funext k
      show u.best bud (look bud u us tab) k = _
      rw [look_eq h.1]; rfl

theorem insertAll_get {β : Type} (f : Key → β) : ∀ (ks : List Key) (m : Std.HashMap Key β), (∀ (k : Key) (e : β), m[k]? = some e → e = f k) →
    ∀ (k : Key) (e : β), (ks.foldl (fun m k => m.insert k (f k)) m)[k]? = some e → e = f k
  | [], _, h => h
  | a :: ks, m, h => insertAll_get f ks _ (by
      intro k e he
      rw [Std.HashMap.getElem?_insert] at he
      split_ifs at he with h1
      · have : a = k := by simpa using h1
        subst this; exact (Option.some.inj he).symm
      · exact h k e he)

theorem mkTabs_ok (bud : ℤ) : ∀ (us : List Th4) (kss : List (List Key)), TabsOK bud us (mkTabs bud us kss)
  | [], _ => trivial
  | _ :: _, [] => trivial
  | u :: us, ks :: kss => by
      refine ⟨?_, mkTabs_ok bud us kss⟩
      have e : (fun k => u.tot bud k (if u.t.cost k.1 k.2 ≤ bud then valT bud us (mkTabs bud us kss) k else none)) = totS bud u us := by
        funext k
        rw [valT_eq us _ (mkTabs_ok bud us kss)]
        unfold totS Th4.tot
        by_cases h : u.t.cost k.1 k.2 ≤ bud <;> simp [h]
      have := insertAll_get (fun k => u.tot bud k (if u.t.cost k.1 k.2 ≤ bud then valT bud us (mkTabs bud us kss) k else none)) ks {} (by
        intro k e he; simp at he)
      intro k v hv
      rw [← e]; exact this k v hv

/-! ### Choosing one option for each arc -/

theorem insK_perm (a : Key) : ∀ l : List Key, (insK a l).Perm (a :: l)
  | [] => List.Perm.refl _
  | b :: l => by
      unfold insK; split_ifs
      · exact List.Perm.refl _
      · exact ((insK_perm a l).cons b).trans (List.Perm.swap a b l)

/-- the map contains the state `K` (up to the order) with at most the loss `v` -/
def CovM (m : SMap) (K : List Key) (v : ℤ) : Prop := ∃ (l : List Key) (v' : ℤ), m[l]? = some v' ∧ l.Perm K ∧ v' ≤ v

theorem add_mono {m : SMap} {K : List Key} {v : ℤ} (l : List Key) (w : ℤ) (h : CovM m K v) : CovM (m.add l w) K v := by
  obtain ⟨l', v', h1, h2, h3⟩ := h
  unfold SMap.add
  by_cases hl : l = l'
  · subst hl
    rw [h1]; simp only
    split_ifs with h4
    · exact ⟨l, v', h1, h2, h3⟩
    · exact ⟨l, w, by simp, h2, by omega⟩
  · have key : (m.insert l w)[l']? = some v' := by rw [Std.HashMap.getElem?_insert]; simp [hl, h1]
    split
    · split_ifs
      · exact ⟨l', v', h1, h2, h3⟩
      · exact ⟨l', v', key, h2, h3⟩
    · exact ⟨l', v', key, h2, h3⟩

theorem add_cov (m : SMap) {l K : List Key} (w : ℤ) (h : l.Perm K) : CovM (m.add l w) K w := by
  unfold SMap.add
  split
  · next v' hv' =>
      split_ifs with h4
      · exact ⟨l, v', hv', h, h4⟩
      · exact ⟨l, w, by simp, h, le_rfl⟩
  · exact ⟨l, w, by simp, h, le_rfl⟩

theorem foldl_mono {α β : Type} (P : β → Prop) (g : β → α → β) (h : ∀ b a, P b → P (g b a)) : ∀ (l : List α) (b : β), P b → P (l.foldl g b)
  | [], _, hb => hb
  | a :: l, b, hb => foldl_mono P g h l _ (h b a hb)

theorem foldl_hit {α β : Type} (P : β → Prop) (g : β → α → β) (h : ∀ b a, P b → P (g b a)) {a : α} (ha : ∀ b, P (g b a)) :
    ∀ (l : List α) (b : β), a ∈ l → P (l.foldl g b)
  | [], _, hm => absurd hm (by simp)
  | c :: l, b, hm => by
      rcases List.mem_cons.mp hm with rfl | hm
      · exact foldl_mono P g h l _ (ha b)
      · exact foldl_hit P g h ha l _ hm

theorem foldW_mono (P : SMap → Prop) (r : ℤ) (g : SMap → Opt → SMap) (h : ∀ b a, P b → P (g b a)) : ∀ (l : List Opt) (b : SMap), P b → P (foldW r g l b)
  | [], _, hb => hb
  | a :: l, b, hb => by
      unfold foldW; split_ifs
      · exact foldW_mono P r g h l _ (h b a hb)
      · exact hb

theorem foldW_hit (P : SMap → Prop) (r : ℤ) (g : SMap → Opt → SMap) (h : ∀ b a, P b → P (g b a)) {a : Opt} (ha : ∀ b, P (g b a)) (har : a.red ≤ r) :
    ∀ (l : List Opt) (b : SMap), l.Pairwise (fun a b => a.red ≤ b.red) → a ∈ l → P (foldW r g l b)
  | [], _, _, hm => absurd hm (by simp)
  | c :: l, b, hl, hm => by
      rw [List.pairwise_cons] at hl
      unfold foldW
      rcases List.mem_cons.mp hm with rfl | hm
      · rw [ite_eq_left har]; exact foldW_mono P r g h l _ (ha b)
      · rw [ite_eq_left ((hl.1 a hm).trans har)]; exact foldW_hit P r g h ha har l _ hl.2 hm

theorem mkEnt_mem {os : List Opt} {z : Opt} : z ∈ (mkEnt os).os ↔ z ∈ os := by unfold mkEnt; exact List.mem_mergeSort

theorem mkEnt_sorted (os : List Opt) : (mkEnt os).os.Pairwise (fun a b => a.red ≤ b.red) := by
  have := List.pairwise_mergeSort (le := fun a b : Opt => decide (a.red ≤ b.red)) (fun a b c h1 h2 => by simp at *; omega)
    (fun a b => by simp; omega) os
  exact this.imp fun h => by simpa using h

theorem ext_mono {K : List Key} {v0 : ℤ} : ∀ (es : List Ent) (need res rem : ℤ) (ks : List Key) (v : ℤ) (acc : SMap), CovM acc K v0 →
    CovM (ext es need res rem ks v acc) K v0
  | [], need, res, rem, ks, v, acc, h => by
      unfold ext; split_ifs
      · exact add_mono _ _ h
      · exact h
  | e :: es, need, res, rem, ks, v, acc, h => by
      unfold ext
      refine foldW_mono (fun m => CovM m K v0) _ _ ?_ _ _ h
      intro b z hb
      split_ifs
      · exact ext_mono es _ _ _ _ _ _ hb
      · exact hb

theorem ext_cov {α : Type} (E : α → Ent) (z : α → Opt) (hz : ∀ a, z a ∈ (E a).os) (hmn : ∀ a, (E a).mn ≤ (z a).red)
    (hp : ∀ a, 0 ≤ (z a).p) (hr : ∀ a, 0 ≤ (z a).r)
    (hsort : ∀ a, (E a).os.Pairwise (fun a b => a.red ≤ b.red)) : ∀ (as : List α) (need res rem : ℤ) (ks : List Key) (v : ℤ) (acc : SMap),
    (as.map fun a => (z a).p).sum = need → (as.map fun a => (z a).r).sum ≤ res → (as.map fun a => (z a).red).sum ≤ rem →
    CovM (ext (as.map E) need res rem ks v acc) ((as.map fun a => (z a).k) ++ ks) (v + (as.map fun a => (z a).w).sum)
  | [], need, res, rem, ks, v, acc, h1, h2, h3 => by
      simp only [List.map_nil, List.sum_nil] at h1 h2 h3
      simp only [List.map_nil, List.nil_append, List.sum_nil, add_zero, ext]
      rw [ite_eq_left ⟨h1.symm, h2, h3⟩]
      exact add_cov _ _ (List.Perm.refl _)
  | a :: as, need, res, rem, ks, v, acc, h1, h2, h3 => by
      simp only [List.map_cons, List.sum_cons] at h1 h2 h3 ⊢
      unfold ext
      simp only
      have s1 : ((as.map E).map (·.mn)).sum ≤ (as.map fun a => (z a).red).sum := by
        rw [List.map_map]; exact List.sum_le_sum fun a _ => hmn a
      refine foldW_hit (fun m => CovM m _ _) _ _ ?_ (a := z a) ?_ (by linarith) _ _ (hsort a) (hz a)
      · intro b z' hb
        split_ifs
        · exact ext_mono _ _ _ _ _ _ _ hb
        · exact hb
      · intro b
        have s2 : 0 ≤ (as.map fun a => (z a).p).sum := List.sum_nonneg (by simpa using fun a _ => hp a)
        have s3 : 0 ≤ (as.map fun a => (z a).r).sum := List.sum_nonneg (by simpa using fun a _ => hr a)
        have s4 : (as.map E).isEmpty = false ∨ (z a).p = need := by
          cases as with
          | nil => right; simpa using h1
          | cons b as => left; rfl
        rw [ite_eq_left ⟨by linarith, s4, by linarith⟩]
        obtain ⟨l, v', g1, g2, g3⟩ := ext_cov E z hz hmn hp hr hsort as (need - (z a).p) (res - (z a).r) (rem - (z a).red) (insK (z a).k ks) (v + (z a).w) b
          (by linarith) (by linarith) (by linarith)
        refine ⟨l, v', g1, g2.trans ?_, by linarith⟩
        exact ((insK_perm _ _).append_left _).trans List.perm_middle

theorem mkEnt_mn {os : List Opt} {z : Opt} (h : z ∈ (mkEnt os).os) : (mkEnt os).mn ≤ z.red := by
  unfold mkEnt at h ⊢
  simp only at h ⊢
  generalize os.mergeSort _ = os at h
  have key : ∀ (l : List Opt) (m : ℤ), l.foldl (fun m z => min m z.red) m ≤ m ∧ ∀ z ∈ l, l.foldl (fun m z => min m z.red) m ≤ z.red := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
        intro m
        obtain ⟨h1, h2⟩ := ih (min m a.red)
        refine ⟨h1.trans (min_le_left _ _), fun z hz => ?_⟩
        rcases List.mem_cons.mp hz with rfl | hz
        · exact h1.trans (min_le_right _ _)
        · exact h2 z hz
  cases os with
  | nil => simp at h
  | cons o l =>
      rcases List.mem_cons.mp h with rfl | h
      · exact (key l _).1
      · exact (key l _).2 z h

theorem lookE_eq (f : Key → Ent) (S : List (List Key × ℤ)) : lookE f (entTab f S) = f := by
  have h1 : ∀ (m : Std.HashMap Key Ent), (∀ (k : Key) (e : Ent), m[k]? = some e → e = f k) → ∀ a : Key,
      ∀ (k : Key) (e : Ent), (if m.contains a then m else m.insert a (f a))[k]? = some e → e = f k := by
    intro m hm a k e he
    split_ifs at he
    · exact hm k e he
    · exact insertAll_get f [a] m hm k e he
  have h2 : ∀ (k : Key) (e : Ent), (entTab f S)[k]? = some e → e = f k := by
    unfold entTab
    refine foldl_mono (fun m : Std.HashMap Key Ent => ∀ (k : Key) (e : Ent), m[k]? = some e → e = f k) _ ?_ S _ (by intro k e he; simp at he)
    intro m s hm
    exact foldl_mono (fun m : Std.HashMap Key Ent => ∀ (k : Key) (e : Ent), m[k]? = some e → e = f k) _ (fun m a hm => h1 m hm a) s.1 m hm
  funext k; unfold lookE
  split
  · next e he => exact h2 k e he
  · rfl

/-! ### The four paths of a closed sequence of vectors -/

/-- the pair of arc `k` after the classes `pr` -/
def nk (vs : List Vec) (pr : ℕ → ℕ → Bool) (k : Fin 4) : Key := (xk vs k pr, |yk vs k pr|)

/-- the class of `u` leads from the classes `prev` to the classes `u.t.sl` -/
def StepOK (vs : List Vec) (prev : ℕ → ℕ → Bool) (u : Th4) : Prop :=
  u.t.Pos ∧ (∑ k, xk vs k u.t.sl = u.t.X) ∧ ∃ p q : Fin 4 → ℤ,
    (∀ k, 0 ≤ p k ∧ |q k| ≤ p k ∧ (p k - q k) % 2 = 0 ∧ (u.t.C = 0 → q k = p k) ∧
      xk vs k u.t.sl = xk vs k prev + u.t.A * p k ∧ yk vs k u.t.sl = yk vs k prev + u.t.C * q k) ∧
    ∑ k, p k = u.m ∧ ∑ k, ((p k + q k) / 2 % (u.G : ℤ) + (p k - q k) / 2 % (u.G : ℤ)) ≤ u.R

def Chain (vs : List Vec) : (ℕ → ℕ → Bool) → List Th4 → Prop
  | _, [] => True
  | prev, u :: us => StepOK vs prev u ∧ Chain vs u.t.sl us

/-- cost with multipliers of the classes `us` in arc `k` -/
def restC (vs : List Vec) (us : List Th4) (k : Fin 4) : ℤ :=
  (us.map fun u => kcost vs k u.t + u.t.lam * (4 * xk vs k u.t.sl - u.t.X)).sum

/-- a step in terms of the pairs `(x, |y|)` -/
theorem step_abs {vs : List Vec} {prev : ℕ → ℕ → Bool} {u : Th4} (h : StepOK vs prev u) : ∃ p r : Fin 4 → ℤ, (∑ k, p k = u.m) ∧
    (∑ k, r k ≤ u.R) ∧ (∀ k, 0 ≤ p k) ∧ (∀ k, 0 ≤ r k) ∧ ∀ k, ∃ q : ℤ, p k ≤ u.m ∧ |q| ≤ p k ∧ (p k - q) % 2 = 0 ∧ (u.t.C = 0 → q = p k) ∧
      u.t.cost ((nk vs prev k).1 + u.t.A * p k) ((nk vs prev k).2 + u.t.C * q) = kcost vs k u.t ∧
      ((nk vs prev k).1 + u.t.A * p k, (((nk vs prev k).2 + u.t.C * q).natAbs : ℤ)) = nk vs u.t.sl k ∧
      r k = (p k + q) / 2 % u.G + (p k - q) / 2 % u.G := by
  obtain ⟨_, _, p, q, h1, h2, h3⟩ := h
  refine ⟨p, _, h2, h3, fun k => (h1 k).1, fun k => ?_, fun k => ?_⟩
  · obtain ⟨a, b, _⟩ := h1 k
    rw [abs_le] at b
    have nn : ∀ x : ℤ, 0 ≤ x → 0 ≤ x % (u.G : ℤ) := by
      intro x hx
      by_cases hG : (u.G : ℤ) = 0
      · rw [hG, Int.emod_zero]; exact hx
      · exact Int.emod_nonneg _ hG
    exact add_nonneg (nn _ (by omega)) (nn _ (by omega))
  · obtain ⟨a, b, c, d, e, f⟩ := h1 k
    have hm : p k ≤ u.m := by rw [← h2]; exact Finset.single_le_sum (fun i _ => (h1 i).1) (Finset.mem_univ k)
    by_cases hs : 0 ≤ yk vs k prev ∨ u.t.C = 0
    · have hy : |yk vs k u.t.sl| = |(|yk vs k prev| + u.t.C * q k)| := by
        rcases hs with hs | hs
        · rw [f, abs_of_nonneg hs]
        · rw [f, hs]; simp
      refine ⟨q k, hm, b, c, d, ?_, ?_, rfl⟩
      · simp only [nk, kcost, Th.cost, ← e]
        rw [← sq_abs (yk vs k u.t.sl), hy, sq_abs]
      · simp only [nk, ← e, Int.natCast_natAbs, hy]
    · push Not at hs
      have hy : |yk vs k u.t.sl| = |(|yk vs k prev| + u.t.C * -q k)| := by
        rw [f, abs_of_neg hs.1, ← abs_neg]; congr 1; ring
      refine ⟨-q k, hm, by rwa [abs_neg], by omega, fun h => absurd h hs.2, ?_, ?_, ?_⟩
      · simp only [nk, kcost, Th.cost, ← e]
        rw [← sq_abs (yk vs k u.t.sl), hy, sq_abs]
      · simp only [nk, ← e, Int.natCast_natAbs, hy]
      · rw [sub_neg_eq_add, ← sub_eq_add_neg, add_comm]

theorem valS_le {vs : List Vec} {bud : ℤ} (k : Fin 4) : ∀ (us : List Th4) (prev : ℕ → ℕ → Bool), Chain vs prev us →
    (∀ u ∈ us, kcost vs k u.t ≤ bud) → LeO (valS bud us (nk vs prev k)) (restC vs us k)
  | [], _, _, _ => ⟨0, rfl, by simp [restC]⟩
  | u :: us, prev, h, hb => by
      obtain ⟨p, r, _, _, hp, _, h1⟩ := step_abs h.1
      obtain ⟨q, a1, a2, a3, a4, a5, a6, _⟩ := h1 k
      have hbu := hb u (by simp)
      refine best_le (bud := bud) h.1.1 (hp k) a1 a2 a3 a4 (by rw [a5]; exact hbu) ?_
      rw [a6]
      exact tot_le k h.2 hb (valS_le k us _ h.2 fun u hu => hb u (List.mem_cons_of_mem _ hu))
where
  tot_le {vs : List Vec} {bud : ℤ} (k : Fin 4) {u : Th4} {us : List Th4} (_ : Chain vs u.t.sl us) (hb : ∀ u' ∈ u :: us, kcost vs k u'.t ≤ bud)
      (h : LeO (valS bud us (nk vs u.t.sl k)) (restC vs us k)) : LeO (u.tot bud (nk vs u.t.sl k) (valS bud us (nk vs u.t.sl k))) (restC vs (u :: us) k) := by
    obtain ⟨v, hv, hle⟩ := h
    have e : u.t.cost (nk vs u.t.sl k).1 (nk vs u.t.sl k).2 = kcost vs k u.t := by simp only [nk, kcost, Th.cost, sq_abs]
    refine ⟨_, by unfold Th4.tot; simp only [e, hv]; rw [ite_eq_left (hb u (by simp))], ?_⟩
    simp only [restC, List.map_cons, List.sum_cons, nk] at hle ⊢
    linarith

theorem sum_perm {K : List (Fin 4)} (hK : K.Perm (List.finRange 4)) (f : Fin 4 → ℤ) : (K.map f).sum = ∑ k, f k := by
  rw [(hK.map f).sum_eq, Fin.sum_univ_def]

/-- the list `S` contains the state after the classes `pr`, with at most the loss `L` -/
def CovS (vs : List Vec) (pr : ℕ → ℕ → Bool) (S : List (List Key × ℤ)) (L : ℤ) : Prop :=
  ∃ s ∈ S, s.1.Perm ((List.finRange 4).map (nk vs pr)) ∧ s.2 ≤ L

theorem step4_cov {vs : List Vec} {bud : ℤ} {u : Th4} {us : List Th4} {prev : ℕ → ℕ → Bool} (h : Chain vs prev (u :: us))
    (hb : ∀ k, ∀ u' ∈ u :: us, kcost vs k u'.t ≤ bud) {S : List (List Key × ℤ)} {L : ℤ} (hS : CovS vs prev S L)
    (hL : L + ∑ k, restC vs (u :: us) k ≤ bud) : CovS vs u.t.sl (step4 bud u (totS bud u us) S) (L + ∑ k, kcost vs k u.t) := by
  obtain ⟨s, hs, hperm, hsL⟩ := hS
  obtain ⟨K, hK1, hK⟩ : ∃ K : List (Fin 4), s.1 = K.map (nk vs prev) ∧ K.Perm (List.finRange 4) := by
    have h2 : List.Forall₂ (fun a k => a = nk vs prev k) ((List.finRange 4).map (nk vs prev)) (List.finRange 4) := by
      rw [List.forall₂_map_left_iff]; exact List.forall₂_same.mpr fun _ _ => rfl
    obtain ⟨K, h3, h4⟩ := List.perm_comp_forall₂ hperm h2
    refine ⟨K, ?_, h4⟩
    clear h4 h2 hperm hs hsL
    generalize s.1 = l at h3 ⊢
    induction h3 with
    | nil => rfl
    | cons h _ ih => rw [List.map_cons, h, ih]
  obtain ⟨p, r, hpm, hrR, hp, hr, h1⟩ := step_abs h.1
  have hopt : ∀ k, ∃ z ∈ u.opts bud (totS bud u us) (nk vs prev k), z.p = p k ∧ z.k = nk vs u.t.sl k ∧ z.w = kcost vs k u.t ∧ z.r = r k ∧
      z.red ≤ restC vs (u :: us) k := by
    intro k
    obtain ⟨q, a1, a2, a3, a4, a5, a6, a7⟩ := h1 k
    have hv : LeO (totS bud u us (nk vs u.t.sl k)) (restC vs (u :: us) k) :=
      valS_le.tot_le k h.2 (hb k) (valS_le k us _ h.2 fun u hu => hb k u (List.mem_cons_of_mem _ hu))
    rw [← a6] at hv
    obtain ⟨z, hz, b1, b2, b3, b4, b5⟩ := opts_mem (bud := bud) h.1.1 (hp k) a1 a2 a3 a4 (by rw [a5]; exact hb k u (by simp)) hv
    exact ⟨z, hz, b1, b2.trans a6, b3.trans a5, b4.trans a7.symm, b5⟩
  choose z hz z1 z2 z3 z4 z5 using hopt
  unfold step4
  simp only [lookE_eq]
  set E : Fin 4 → Ent := fun k => mkEnt (u.opts bud (totS bud u us) (nk vs prev k)) with hE
  have key : CovM (S.foldl (fun acc s => ext (s.1.map fun k => mkEnt (u.opts bud (totS bud u us) k)) u.m u.R (bud - s.2) [] s.2 acc) ({} : SMap))
      ((List.finRange 4).map (nk vs u.t.sl)) (L + ∑ k, kcost vs k u.t) := by
    refine foldl_hit (fun m => CovM m _ _) _ (fun b a hb => ext_mono _ _ _ _ _ _ _ hb) (a := s) ?_ _ _ hs
    intro b
    have e1 : (s.1.map fun k => mkEnt (u.opts bud (totS bud u us) k)) = K.map E := by rw [hK1, List.map_map]; rfl
    have hsum : (K.map fun k => (z k).red).sum ≤ bud - s.2 := by
      rw [sum_perm hK]; have := Finset.sum_le_sum fun k (_ : k ∈ (Finset.univ : Finset (Fin 4))) => z5 k; linarith
    simp only [e1]
    obtain ⟨l, v', g1, g2, g3⟩ := ext_cov E z (fun k => mkEnt_mem.mpr (hz k)) (fun k => mkEnt_mn (mkEnt_mem.mpr (hz k))) (fun k => by rw [z1]; exact hp k) (fun k => by rw [z4]; exact hr k)
      (fun k => mkEnt_sorted _)
      K u.m u.R (bud - s.2) [] s.2 b (by rw [sum_perm hK]; simp only [z1]; exact hpm) (by rw [sum_perm hK]; simp only [z4]; exact hrR)
      hsum
    refine ⟨l, v', g1, ?_, ?_⟩
    · rw [List.append_nil] at g2
      simp only [z2] at g2
      exact g2.trans (hK.map _)
    · rw [sum_perm hK] at g3; simp only [z3] at g3; linarith
  obtain ⟨l, v', g1, g2, g3⟩ := key
  exact ⟨(l, v'), Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr g1, g2, g3⟩

theorem run4_cov {vs : List Vec} {bud : ℤ} : ∀ (us : List Th4) (tabs : List Tab) (prev : ℕ → ℕ → Bool) (S : List (List Key × ℤ)) (L : ℤ),
    TabsOK bud us tabs → Chain vs prev us → (∀ k, ∀ u ∈ us, kcost vs k u.t ≤ bud) → CovS vs prev S L →
    L + (us.map fun u => ∑ k, kcost vs k u.t).sum ≤ bud → run4 bud us tabs S ≠ []
  | [], _, _, S, _, _, _, _, ⟨s, hs, _⟩, _ => by
      intro h; simp only [run4] at h; rw [h] at hs; simp at hs
  | u :: us, tabs, prev, S, L, ht, hc, hb, hS, hL => by
      have e1 : look bud u us (tabs.headD {}) = totS bud u us := by
        cases tabs with
        | nil => exact look_eq (by intro k e he; simp at he)
        | cons tab tabs => exact look_eq ht.1
      have e2 : TabsOK bud us tabs.tail := by
        cases tabs with
        | nil => cases us <;> trivial
        | cons tab tabs => exact ht.2
      show run4 bud us tabs.tail (step4 bud u (look bud u us (tabs.headD {})) S) ≠ []
      rw [e1]
      have hrest : ∀ (us : List Th4) (prev : ℕ → ℕ → Bool), Chain vs prev us → ∑ k, restC vs us k = (us.map fun u => ∑ k, kcost vs k u.t).sum := by
        intro us
        induction us with
        | nil => intro _ _; simp [restC]
        | cons u us ih =>
            intro prev h
            have := ih _ h.2
            simp only [restC, List.map_cons, List.sum_cons, Finset.sum_add_distrib] at this ⊢
            rw [this, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, h.1.2.1]
            simp
      refine run4_cov us tabs.tail _ _ _ e2 hc.2 (fun k u hu => hb k u (List.mem_cons_of_mem _ hu)) (step4_cov hc hb hS ?_) ?_
      · rw [hrest _ _ hc]; exact hL
      · simp only [List.map_cons, List.sum_cons] at hL; linarith

theorem fourArc_sound {vs : List Vec} {bud : ℤ} {us : List Th4} (h : fourArc bud us = true) (hc : Chain vs (fun _ _ => false) us)
    (hb : ∀ k, ∀ u ∈ us, kcost vs k u.t ≤ bud) : bud < (us.map fun u => ∑ k, kcost vs k u.t).sum := by
  by_contra hcon
  push Not at hcon
  have h0 : CovS vs (fun _ _ => false) [([(0, 0), (0, 0), (0, 0), (0, 0)], 0)] 0 :=
    ⟨_, List.mem_singleton.mpr rfl, by simp [nk, xk, yk, List.finRange_succ], le_rfl⟩
  have := run4_cov us _ _ _ 0 (mkTabs_ok bud us (keysAll bud ((0, 0), 0) us)) hc hb h0 (by linarith)
  unfold fourArc at h
  exact this (List.isEmpty_iff.mp h)

/-! ### The steps of the four arcs -/

theorem cast_sum_nonneg (l : List Vec) (f : Vec → ℕ) : 0 ≤ (l.map fun v => (f v : ℤ)).sum := by
  refine List.sum_nonneg ?_
  intro x hx; obtain ⟨v, _, rfl⟩ := List.mem_map.mp hx; exact Int.natCast_nonneg _

theorem sum_mod_le (G : ℕ) : ∀ l : List Vec, ∀ f : Vec → ℕ, (((l.map fun v => (f v : ℤ)).sum) % (G : ℤ)) ≤ (l.map fun v => ((f v % G : ℕ) : ℤ)).sum
  | [], f => by simp
  | a :: l, f => by
      simp only [List.map_cons, List.sum_cons]
      have h := sum_mod_le G l f
      obtain ⟨n, hn⟩ : ∃ n : ℕ, (l.map fun v => (f v : ℤ)).sum = n :=
        Int.eq_ofNat_of_zero_le (cast_sum_nonneg l f)
      rw [hn] at h ⊢
      have h2 : (f a + n) % G ≤ f a % G + n % G := by rw [Nat.add_mod]; exact Nat.mod_le _ _
      have h3 : (((f a + n) % G : ℕ) : ℤ) ≤ ((f a % G : ℕ) : ℤ) + ((n % G : ℕ) : ℤ) := by exact_mod_cast h2
      push_cast at h h3 ⊢
      linarith

theorem newPart_sum {vs : List Vec} {M : List Cls} (hM : HasClasses vs M) (prev : ℕ → ℕ → Bool) (t : Th) (g : ℕ → ℕ) (g0 : g 0 = 0) :
    (vs.map fun v => ((g (if t.sl (kA v) (kC v) && !prev (kA v) (kC v) then kA v / t.A else 0) : ℕ) : ℤ)).sum =
      ((M.map fun z => z.m * g (newPart prev t z)).sum : ℕ) := by
  refine (hM (fun a c => ((g (if t.sl a c && !prev a c then a / t.A else 0) : ℕ) : ℤ)) (by simp [g0])).trans ?_
  rw [Nat.cast_list_sum, List.map_map]; refine congrArg List.sum (List.map_congr_left fun z _ => ?_)
  simp only [Function.comp, newPart]; push_cast; rfl

theorem stepOK_of {vs : List Vec} {M : List Cls} (hM : HasClasses vs M) {prev : ℕ → ℕ → Bool} {t : Th} {ts : List Th}
    (hval : validTh M prev (t :: ts) = true) (G : ℕ) :
    StepOK vs prev ⟨t, (M.map fun z => z.m * newPart prev t z).sum, G, (M.map fun z => z.m * (newPart prev t z % G)).sum⟩ := by
  have hXe := (validTh_mem _ _ hval t (by simp)).2.2
  simp only [validTh, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, Bool.not_eq_false'] at hval
  obtain ⟨⟨⟨⟨⟨⟨⟨hA, hds⟩, hdt⟩, hC⟩, hcls⟩, -⟩, -⟩, -⟩ := hval
  let np : Vec → ℕ := fun v => if t.sl (kA v) (kC v) && !prev (kA v) (kC v) then kA v / t.A else 0
  have hz : ∀ v ∈ vs, (prev (kA v) (kC v) = true → t.sl (kA v) (kC v) = true) ∧
      (t.sl (kA v) (kC v) = true → prev (kA v) (kC v) = false → cA v = t.A * (kA v / t.A : ℕ) ∧ cC v = t.C * (kA v / t.A : ℕ)) := by
    intro v hv
    by_cases h0 : kA v = 0 ∧ kC v = 0
    · refine ⟨fun _ => by simp [Th.sl, h0.1, h0.2], fun _ _ => ?_⟩
      rw [← kA_cast, ← kC_cast, h0.1, h0.2]; simp
    · obtain ⟨z, hzM, ha, hc⟩ := class_mem hM hv h0
      obtain ⟨h1, h2⟩ := hcls z hzM
      rw [ha, hc] at h1 h2
      refine ⟨fun h => ?_, fun h h' => ?_⟩
      · rcases h1 with h1 | h1
        · rw [h] at h1; exact absurd h1 (by simp)
        · exact h1
      · rcases h2 with h2 | ⟨h2, h3⟩
        · rcases h2 with h2 | h2
          · rw [h] at h2; exact absurd h2 (by simp)
          · rw [h'] at h2; exact absurd h2 (by simp)
        · rw [← kA_cast, ← kC_cast]; exact ⟨by exact_mod_cast h2.symm, by exact_mod_cast h3.symm⟩
  -- numbers of parts in the two directions of arc `k`
  let Pf : Fin 4 → Vec → ℕ := fun k v => if arc v = k ∧ 0 ≤ cB v then np v else 0
  let Nf : Fin 4 → Vec → ℕ := fun k v => if arc v = k ∧ ¬ 0 ≤ cB v then np v else 0
  let P : Fin 4 → ℤ := fun k => (vs.map fun v => (Pf k v : ℤ)).sum
  let N : Fin 4 → ℤ := fun k => (vs.map fun v => (Nf k v : ℤ)).sum
  have hP : ∀ k, 0 ≤ P k := fun k => cast_sum_nonneg vs _
  have hN : ∀ k, 0 ≤ N k := fun k => cast_sum_nonneg vs _
  have ex : ∀ k, xk vs k t.sl = xk vs k prev + t.A * (P k + N k) := by
    intro k
    simp only [P, N]
    rw [← List.sum_map_add]
    refine sum_map_eq _ _ _ _ _ fun v hv => ?_
    obtain ⟨h1, h2⟩ := hz v hv
    simp only [Pf, Nf, np]
    by_cases hk : arc v = k <;> by_cases hp : prev (kA v) (kC v) = true <;> by_cases hs : t.sl (kA v) (kC v) = true <;>
      by_cases hb : 0 ≤ cB v <;> simp [hk, hp, hs, hb]
    · exact absurd (h1 hp) hs
    · exact absurd (h1 hp) hs
    · simpa using (h2 hs (by simpa using hp)).1
    · simpa using (h2 hs (by simpa using hp)).1
  have ey : ∀ k, yk vs k t.sl = yk vs k prev + t.C * (P k - N k) := by
    intro k
    simp only [P, N]
    rw [sub_eq_add_neg, ← neg_one_mul, ← List.sum_map_mul_left, ← List.sum_map_add]
    refine sum_map_eq _ _ _ _ _ fun v hv => ?_
    obtain ⟨h1, h2⟩ := hz v hv
    have h4 := cB_abs v
    simp only [Pf, Nf, np]
    by_cases hk : arc v = k <;> by_cases hp : prev (kA v) (kC v) = true <;> by_cases hs : t.sl (kA v) (kC v) = true <;>
      by_cases hb : 0 ≤ cB v <;> simp [hk, hp, hs, hb]
    · exact absurd (h1 hp) hs
    · exact absurd (h1 hp) hs
    · rw [abs_of_nonneg hb] at h4; rw [h4]; simpa using (h2 hs (by simpa using hp)).2
    · rw [abs_of_neg (by omega)] at h4; have h5 := (h2 hs (by simpa using hp)).2
      have h6 : cB v = -(t.C * (kA v / t.A : ℕ)) := by linarith
      simpa using h6
  have hN0 : t.C = 0 → ∀ k, N k = 0 := by
    intro hC0 k
    refine List.sum_eq_zero ?_
    intro x hx; obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
    obtain ⟨h1, h2⟩ := hz v hv
    simp only [Nf, np]
    by_cases hb : 0 ≤ cB v
    · simp [hb]
    by_cases hp : prev (kA v) (kC v) = true
    · simp [hp]
    by_cases hs : t.sl (kA v) (kC v) = true
    · have h3 := (h2 hs (by simpa using hp)).2
      rw [hC0, ← cB_abs v] at h3
      have : cB v = 0 := by simpa using h3
      exact absurd (le_of_eq this.symm) hb
    · simp [hs]
  refine ⟨⟨hA, hds, hdt, hC⟩, by rw [sum_xk hM]; exact hXe.symm, fun k => P k + N k, fun k => P k - N k, fun k => ⟨by linarith [hP k, hN k], ?_,
    by show (P k + N k - (P k - N k)) % 2 = 0; omega,
    fun hC0 => by simp only [hN0 hC0 k]; ring, ex k, ey k⟩, ?_, ?_⟩
  · rw [abs_le]; constructor <;> linarith [hP k, hN k]
  · have h1 := newPart_sum hM prev t (fun n => n) rfl
    rw [← h1]
    simp only [P, N, Fin.sum_univ_four, ← List.sum_map_add]
    refine congrArg List.sum (List.map_congr_left fun v _ => ?_)
    show _ = (np v : ℤ)
    simp only [Pf, Nf]
    generalize arc v = k
    by_cases hb : 0 ≤ cB v <;> fin_cases k <;> simp [hb]
  · have h1 := newPart_sum hM prev t (fun n => n % G) (Nat.zero_mod _)
    have e1 : ∀ k, (P k + N k + (P k - N k)) / 2 = P k := fun k => by omega
    have e2 : ∀ k, (P k + N k - (P k - N k)) / 2 = N k := fun k => by omega
    simp only [e1, e2]
    rw [← h1]
    refine (Finset.sum_le_sum fun k _ => add_le_add (sum_mod_le G vs (Pf k)) (sum_mod_le G vs (Nf k))).trans (le_of_eq ?_)
    simp only [Fin.sum_univ_four, ← List.sum_map_add]
    refine congrArg List.sum (List.map_congr_left fun v _ => ?_)
    show _ = ((np v % G : ℕ) : ℤ)
    simp only [Pf, Nf]
    generalize arc v = k
    by_cases hb : 0 ≤ cB v <;> fin_cases k <;> simp [hb]

theorem chain_of {vs : List Vec} {M : List Cls} (hM : HasClasses vs M) : ∀ (ts : List Th) (prev : ℕ → ℕ → Bool), validTh M prev ts = true →
    Chain vs prev (mkTh4 M prev ts)
  | [], _, _ => trivial
  | t :: ts, prev, h => ⟨stepOK_of hM h _, chain_of hM ts t.sl (by simp only [validTh, Bool.and_eq_true] at h; exact h.2)⟩

theorem mkTh4_map (M : List Cls) : ∀ (ts : List Th) (prev : ℕ → ℕ → Bool), (mkTh4 M prev ts).map (·.t) = ts
  | [], _ => rfl
  | t :: ts, prev => by simp only [mkTh4, List.map_cons, mkTh4_map M ts]

/-! ### The loss identity in the units of the program -/

/-- a closed sequence that reaches the target costs at most the budget (first part of the proof of `excl_sound`) -/
theorem cost_le {M : List Cls} {d : ℤ} {T Q : ℕ} {ts : List Th} (hQ : 0 < Q) (h1 : validTh M (fun _ _ => false) ts = true)
    (h2 : pairTh M Q ts = true) {vs : List Vec} (h0 : vs.sum = 0) (hM : HasClasses vs M) (hcon : 64 * T ≤ 8 * area2 vs + 8 * d) :
    ∑ j : Fin ts.length, ∑ k, kcost vs k ts[j] ≤ 4 * Q * (Phi64 M + 8 * d - 64 * T) ∧
      ∀ k, ∀ t ∈ ts, kcost vs k t ≤ 4 * Q * (Phi64 M + 8 * d - 64 * T) := by
  have hPhi := Phi64_eq hM
  set bud : ℤ := 4 * Q * (Phi64 M + 8 * d - 64 * T) with hbud
  let θ := certTh hQ h1 h2
  have key := lossBound θ vs h0 (fun v hv => by
    by_cases h0 : kA v = 0 ∧ kC v = 0
    · left; rw [← kA_cast, h0.1]; rfl
    · exact .inr (class_mem hM hv h0))
  have ex : ∀ (j : Fin ts.length) k, xs θ vs j k = (xk vs k ts[j].sl : ℚ) := by
    intro j k
    unfold xs xk
    rw [list_sum_fin, Int.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    show ind k _ * (if ts[j].sl (kA _) (kC _) then (1 : ℚ) else 0) * _ = _
    unfold ind
    generalize vs[(i : ℕ)] = u
    generalize ts[(j : ℕ)] = t
    by_cases ha : arc u = k <;> by_cases hb : t.sl (kA u) (kC u) = true <;> simp [ha, hb]
  have ey : ∀ (j : Fin ts.length) k, ys θ vs j k = (yk vs k ts[j].sl : ℚ) := by
    intro j k
    unfold ys yk
    rw [list_sum_fin, Int.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    show ind k _ * (if ts[j].sl (kA _) (kC _) then (1 : ℚ) else 0) * _ = _
    unfold ind
    generalize vs[(i : ℕ)] = u
    generalize ts[(j : ℕ)] = t
    by_cases ha : arc u = k <;> by_cases hb : t.sl (kA u) (kC u) = true <;> simp [ha, hb]
  have eX : ∀ j : Fin ts.length, ∑ k, xk vs k ts[j].sl = ts[j].X := fun j => by
    rw [sum_xk hM]; exact (validTh_mem ts _ h1 _ (List.getElem_mem _)).2.2.symm
  -- the sum of all costs is at most the budget
  have hsum : ∑ j : Fin ts.length, ∑ k, kcost vs k ts[j] ≤ bud := by
    have e1 : ((∑ j : Fin ts.length, ∑ k, kcost vs k ts[j] : ℤ) : ℚ) = 4 * (∑ j, θ.ds j * (4 * ∑ k, xs θ vs j k ^ 2 - (∑ k, xs θ vs j k) ^ 2)
      + 4 * ∑ j, θ.dt j * ∑ k, ys θ vs j k ^ 2) := by
      rw [Int.cast_sum, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [ex, ey]
      have eX' : (∑ k, (xk vs k ts[j].sl : ℚ)) = ts[j].X := by exact_mod_cast eX j
      rw [eX']
      show _ = 4 * ((ts[j].ds : ℚ) * _) + 4 * (4 * ((ts[j].dt : ℚ) * _))
      rw [Int.cast_sum]
      simp only [kcost, Th.cost, Fin.sum_univ_four] at eX' ⊢
      push_cast; linear_combination (-8 * (ts[j].ds : ℚ) * ts[j].X) * eX'
    have e2 : θ.Q = Q := rfl
    have : ((∑ j : Fin ts.length, ∑ k, kcost vs k ts[j] : ℤ) : ℚ) ≤ bud := by
      rw [e1, hbud, ← hPhi]
      have hc : (64 * T : ℚ) ≤ 8 * area2 vs + 8 * d := by exact_mod_cast hcon
      have hQ' : (0 : ℚ) < Q := by exact_mod_cast hQ
      rw [e2] at key
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left hc hQ'.le]
    exact_mod_cast this
  have hnn : ∀ (t : Th), t ∈ ts → ∀ k, 0 ≤ kcost vs k t := by
    intro t ht k
    obtain ⟨a, b, _⟩ := validTh_mem ts _ h1 t ht
    unfold kcost Th.cost; positivity
  have hle : ∀ k, ∀ t ∈ ts, kcost vs k t ≤ bud := by
    intro k t ht
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
    refine le_trans ?_ hsum
    refine le_trans ?_ (Finset.single_le_sum (f := fun j : Fin ts.length => ∑ k, kcost vs k ts[j])
      (fun j _ => Finset.sum_nonneg fun k _ => hnn _ (List.getElem_mem _) k) (Finset.mem_univ ⟨i, hi⟩))
    exact Finset.single_le_sum (f := fun k => kcost vs k ts[i]) (fun k _ => hnn _ ht k) (Finset.mem_univ k)
  exact ⟨hsum, hle⟩

end Four
open Four

/-- **Correctness of the exact search over four arcs.** -/
theorem excl4_sound {M : List Cls} {d : ℤ} {T : ℕ} {lam : List ℤ} (h : excl4 M d T lam = true) {vs : List Vec}
    (h0 : vs.sum = 0) (hM : HasClasses vs M) : 8 * area2 vs + 8 * d < 64 * T := by
  by_contra hcon
  push Not at hcon
  have hPhi := Phi64_eq hM
  have harea := area2_le_Phi vs h0
  unfold excl4 at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨⟨⟨hQ, h1⟩, h2⟩, h3⟩
  · rw [← hPhi] at h; linarith
  generalize mkTh _ 0 _ lam = ts at *
  generalize lcmAll (slopes M) = Q at *
  obtain ⟨hsum, hle⟩ := cost_le hQ h1 h2 h0 hM hcon
  have h4 := fourArc_sound h3 (chain_of hM ts _ h1) (fun k u hu => hle k u.t (by
    rw [← mkTh4_map M ts (fun _ _ => false)]; exact List.mem_map_of_mem hu))
  have h5 : ((mkTh4 M (fun _ _ => false) ts).map fun u => ∑ k, kcost vs k u.t).sum = ∑ j : Fin ts.length, ∑ k, kcost vs k ts[j] := by
    rw [show (fun u : Th4 => ∑ k, kcost vs k u.t) = (fun t : Th => ∑ k, kcost vs k t) ∘ Th4.t from rfl, ← List.map_map, mkTh4_map]
    exact (Fin.sum_univ_fun_getElem ts fun t => ∑ k, kcost vs k t).symm
  rw [h5] at h4
  exact absurd h4 (not_lt.mpr hsum)

theorem exclA_sound {M : List Cls} {d : ℤ} {T : ℕ} {lam : List ℤ} (h : exclA M d T lam = true) {vs : List Vec}
    (h0 : vs.sum = 0) (hM : HasClasses vs M) : 8 * area2 vs + 8 * d < 64 * T := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact excl4_sound h h0 hM
  · exact excl_sound h h0 hM

end Fences

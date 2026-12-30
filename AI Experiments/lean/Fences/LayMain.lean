import Fences.LayRun

/-!
# A checked arrangement gives a fence

`lower_of_layout`: if `layOK n S A d8 rs` holds and the pieces have placements of the classes of the arrangement, there is a fence with a region of `A` cells.
-/

namespace Fences.Lay
open Finset Fast

/-- placed piece: cells, incoming dart, number of steps to the outgoing dart -/
abbrev GPl := Finset Cell × Dart × ℕ
/-- data of a piece: free piece, placement in the local frame, number of steps, `d` -/
structure PD where
  P0 : Finset Cell
  C : Finset Cell
  k : ℕ
  d : ℤ

def outG (g : GPl) : Dart := It g.1 g.2.1 g.2.2
def cs (g : GPl) : CS × CS := (fun c => c ∈ g.1, Fac g.1 g.2.1 g.2.2)
def phiG (g : GPl) : ℤ := det (mid g.2.1) (mid (outG g))

structure Good (D : PD) (g : GPl) : Prop where
  cong : Congruent D.P0 g.1
  opt : IsOpt g.1 g.2.1 g.2.2
  two : 2 ≤ g.2.2
  d : optd g.1 g.2.1 g.2.2 = D.d

/-- the outgoing edge of each piece is the incoming edge of the next one; `a` = first incoming edge, `b` = the edge after the last piece -/
def LinkF : Dart → List GPl → Dart → Prop
  | a, [], b => a = b
  | a, g :: l, b => g.2.1 = a ∧ LinkF (rev (outG g)) l b

theorem LinkF.append {l l' : List GPl} {b c : Dart} (h' : LinkF b l' c) : ∀ {a}, LinkF a l b → LinkF a (l ++ l') c := by
  induction l with
  | nil => intro a h; have : a = b := h; subst this; exact h'
  | cons g l ih => intro a h; exact ⟨h.1, ih h.2⟩

theorem LinkF.append' {l l' : List GPl} {a b c : Dart} (h : LinkF a l b) (h' : LinkF b l' c) : LinkF a (l ++ l') c := LinkF.append h' h

/-! ### Rotation -/

def Im (r : ℕ) (A : CS) : CS := fun c => ∃ c', rcell^[r] c' = c ∧ A c'
def rot (r : ℕ) (g : GPl) : GPl := (ro^[r] g.1, rd^[r] g.2.1, g.2.2)

theorem rc_inj (r : ℕ) : Function.Injective (rcell^[r]) := rcell_inj.iterate r

theorem It_rdN (r : ℕ) (P : Finset Cell) (a : Dart) (j : ℕ) : It (ro^[r] P) (rd^[r] a) j = rd^[r] (It P a j) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', It_rd, ih, Function.iterate_succ_apply']

theorem lc_rdN (r : ℕ) (d : Dart) : lc (rd^[r] d) = rcell^[r] (lc d) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply', lc_rd, ih, Function.iterate_succ_apply']

theorem rev_rdN (r : ℕ) (d : Dart) : rev (rd^[r] d) = rd^[r] (rev d) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply', rev_rd, ih, Function.iterate_succ_apply']

theorem mem_roN (r : ℕ) (P : Finset Cell) (c : Cell) : c ∈ ro^[r] P ↔ ∃ c', rcell^[r] c' = c ∧ c' ∈ P := by
  induction r generalizing c with
  | zero => simp
  | succ r ih =>
      rw [Function.iterate_succ_apply']
      unfold ro; rw [mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨c', h1, h2⟩ := (ih x).mp hx
        exact ⟨c', by rw [Function.iterate_succ_apply', h1], h2⟩
      · rintro ⟨c', h1, h2⟩
        exact ⟨_, (ih _).mpr ⟨c', rfl, h2⟩, by rw [← h1, Function.iterate_succ_apply']⟩

theorem cs_rot (r : ℕ) (g : GPl) : cs (rot r g) = (Im r (cs g).1, Im r (cs g).2) := by
  unfold cs rot Im
  refine Prod.ext (funext fun c => propext (mem_roN r _ c)) (funext fun c => propext ?_)
  simp only [Fac, It_rdN, lc_rdN]
  constructor
  · rintro ⟨j, h1, h2, h3⟩; exact ⟨_, h3, j, h1, h2, rfl⟩
  · rintro ⟨c', h3, j, h1, h2, rfl⟩; exact ⟨j, h1, h2, h3⟩

theorem Sep.im {C E C' E' : CS} (r : ℕ) (h : Sep C E C' E') : Sep (Im r C) (Im r E) (Im r C') (Im r E') := by
  have key : ∀ {A B : CS}, (∀ c, ¬ (A c ∧ B c)) → ∀ c, ¬ (Im r A c ∧ Im r B c) := by
    rintro A B h c ⟨⟨x, hx, ha⟩, ⟨y, hy, hb⟩⟩
    have := rc_inj r (hx.trans hy.symm); subst this; exact h x ⟨ha, hb⟩
  exact fun c => ⟨key (fun c => (h c).1) c, key (fun c => (h c).2.1) c, key (fun c => (h c).2.2) c⟩

theorem sepP_rot (r : ℕ) {g g' : GPl} (h : SepP (cs g) (cs g')) : SepP (cs (rot r g)) (cs (rot r g')) := by
  rw [cs_rot, cs_rot]; exact Sep.im r h

theorem mid_rdN_det (r : ℕ) (a b : Dart) : det (mid (rd^[r] a)) (mid (rd^[r] b)) = det (mid a) (mid b) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', mid_rd, mid_rd, det_rv, ih]

theorem good_rot (r : ℕ) {D : PD} {g : GPl} (h : Good D g) : Good D (rot r g) := by
  have key : ∀ r, IsOpt (ro^[r] g.1) (rd^[r] g.2.1) g.2.2 ∧ optd (ro^[r] g.1) (rd^[r] g.2.1) g.2.2 = D.d ∧ Congruent D.P0 (ro^[r] g.1) := by
    intro r; induction r with
    | zero => exact ⟨h.opt, h.d, h.cong⟩
    | succ r ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        obtain ⟨h1, h2⟩ := opt_ro ih.1
        exact ⟨h1, h2.trans ih.2.1, Congruent.trans ih.2.2 (congr_ro _)⟩
  exact ⟨(key r).2.2, (key r).1, h.two, (key r).2.1⟩

theorem out_rot (r : ℕ) (g : GPl) : outG (rot r g) = rd^[r] (outG g) := It_rdN r _ _ _
theorem phi_rot (r : ℕ) (g : GPl) : phiG (rot r g) = phiG g := by unfold phiG; rw [out_rot]; exact mid_rdN_det r _ _

theorem link_rot (r : ℕ) : ∀ (l : List GPl) (a b : Dart), LinkF a l b → LinkF (rd^[r] a) (l.map (rot r)) (rd^[r] b) := by
  intro l; induction l with
  | nil => intro a b h; have : a = b := h; subst this; rfl
  | cons g l ih =>
      intro a b h
      refine ⟨by rw [← h.1]; rfl, ?_⟩
      have := ih _ _ h.2
      rw [out_rot, rev_rdN]; exact this

theorem rotN_succ (r : Rect) (k : ℕ) : r.rotN (k + 1) = (r.rotN k).rot := rfl

theorem box_rot (r : ℕ) {b : Rect} {C E : CS} (h : InBox b C E) : InBox (b.rotN r) (Im r C) (Im r E) := by
  have key : ∀ (r : ℕ) (c : Cell), (b.x0 ≤ c.1 ∧ c.1 ≤ b.x1 ∧ b.y0 ≤ c.2 ∧ c.2 ≤ b.y1) →
      (b.rotN r).x0 ≤ (rcell^[r] c).1 ∧ (rcell^[r] c).1 ≤ (b.rotN r).x1 ∧ (b.rotN r).y0 ≤ (rcell^[r] c).2 ∧ (rcell^[r] c).2 ≤ (b.rotN r).y1 := by
    intro r; induction r with
    | zero => intro c h; exact h
    | succ r ih =>
        intro c h; have := ih c h
        rw [Function.iterate_succ_apply', rotN_succ]; simp only [Rect.rot, rcell]; omega
  rintro c (⟨x, rfl, hx⟩ | ⟨x, rfl, hx⟩)
  exacts [key r x (h x (.inl hx)), key r x (h x (.inr hx))]

theorem sep_of_box {a b : Rect} {C E C' E' : CS} (h : a.sep b = true) (h1 : InBox a C E) (h2 : InBox b C' E') : Sep C E C' E' := by
  simp only [Rect.sep, Bool.or_eq_true, decide_eq_true_eq] at h
  intro c
  refine ⟨fun ⟨x, y⟩ => ?_, fun ⟨x, y⟩ => ?_, fun ⟨x, y⟩ => ?_⟩
  · have := h1 c (.inl x); have := h2 c (.inl y); omega
  · have := h1 c (.inr x); have := h2 c (.inl y); omega
  · have := h1 c (.inl x); have := h2 c (.inr y); omega

/-! ### One run -/

theorem mid_a0 (u : CC) : mid (trd u a0) = (2 * u.1, 2 * u.2 + 1) := by
  simp only [mid, trd, a0, dest, dir]; ext <;> simp <;> ring

/-- the placed pieces of a run in its frame -/
structure RunF (n S : ℕ) (xs : List Sl) (W H : ℕ) (u : CC) (Ds : List PD) (Dc : PD) (Gs : List GPl) (Gc : GPl) : Prop where
  placed : Placed xs u (Gs.map cs) (cs Gc)
  good : List.Forall₂ Good Ds Gs
  goodc : Good Dc Gc
  link : LinkF (trd u a0) (Gs ++ [Gc]) (rd (trd (cnx W H (perV u xs)) a0))
  co : FitCo (cnx W H (perV u xs)) (fun c => (cs Gc).1 (rcell c)) (fun c => (cs Gc).2 (rcell c))
  box : List.Forall₂ (fun q g => InBox (boxS n S q.1 q.2) (cs g).1 (cs g).2) (posn xs u) Gs
  boxc : InBox (boxC n H (perV u xs)) (cs Gc).1 (cs Gc).2
  area : (Gs.map phiG).sum = perA u xs
  areac : phiG Gc = det2 (2 * (perV u xs).1, 2 * (perV u xs).2 + 1) (2 * ((perV u xs).1 + W + 1) - 1, 2 * ((perV u xs).2 + H))

theorem run_build {n S : ℕ} {W H : ℕ} {Dc : PD} (hc : LocP n Dc.P0 (.co W H) Dc.d Dc.C Dc.k) : ∀ (xs : List Sl) (u : CC) (Ds : List PD),
    List.Forall₂ (fun x D => LocP n D.P0 (Sl.cl x) D.d D.C D.k) xs Ds → (∀ x ∈ xs, Wide S x) → ∃ Gs Gc, RunF n S xs W H u Ds Dc Gs Gc := by
  intro xs; induction xs with
  | nil =>
      intro u Ds h _
      cases h
      obtain ⟨Q, f, h1, h2, h3⟩ := place_co hc u
      refine ⟨[], (Q, trd u a0, Dc.k), h1, .nil, ⟨f.cong, f.opt, f.two, f.d⟩, ⟨rfl, ?_⟩, h2, .nil, h3, rfl, ?_⟩
      · show rev (It Q (trd u a0) Dc.k) = _; rw [f.out, rev_rev]; rfl
      · show det (mid (trd u a0)) (mid (It Q (trd u a0) Dc.k)) = _
        rw [f.out, mid_rev, mid_rd, mid_a0, mid_a0]
        simp only [rv, cnx, det, det2, perV, List.foldl_nil]; ring
  | cons x xs ih =>
      intro u Ds h hw
      cases h with
      | @cons _ D _ Ds hx h =>
        obtain ⟨Q, f, h1, h2⟩ := place_st hx (hw x (by simp)) u
        obtain ⟨Gs, Gc, r⟩ := ih (nx x u) Ds h fun y hy => hw y (List.mem_cons_of_mem _ hy)
        have ho : outG (Q, trd u a0, D.k) = trd (nx x u) (rev a0) := f.out
        refine ⟨(Q, trd u a0, D.k) :: Gs, Gc, ⟨h1, r.placed⟩, .cons ⟨f.cong, f.opt, f.two, f.d⟩ r.good, r.goodc, ⟨rfl, ?_⟩, r.co, .cons h2 r.box, r.boxc, ?_, r.areac⟩
        · rw [ho, rev_trd, rev_rev]; exact r.link
        · rw [List.map_cons, List.sum_cons, r.area, perA_cons]
          congr 1
          show det (mid (trd u a0)) (mid (outG (Q, trd u a0, D.k))) = _
          rw [ho, ← rev_trd, mid_rev, mid_a0, mid_a0]; rfl

/-! ### A closed list of placed pieces -/

theorem adj_lc_rc (d : Dart) : Adj4 (lc d) (rc d) := by
  rw [lc_dest, rc_dest]; have := adj4_quad (dest d) (d.2 + 1); rwa [fin_a] at this

theorem conn_union {A B : Finset Cell} (hA : Connected Adj4 A) (hB : Connected Adj4 B) {a b : Cell} (ha : a ∈ A) (hb : b ∈ B) (h : Adj4 a b) :
    Connected Adj4 (A ∪ B) := by
  have mA : ∀ {x y}, Relation.ReflTransGen (fun a b => a ∈ A ∧ b ∈ A ∧ Adj4 a b) x y → Relation.ReflTransGen (fun a b => a ∈ A ∪ B ∧ b ∈ A ∪ B ∧ Adj4 a b) x y := fun h =>
    rtg_mono (fun a b h => ⟨mem_union_left _ h.1, mem_union_left _ h.2.1, h.2.2⟩) h
  have mB : ∀ {x y}, Relation.ReflTransGen (fun a b => a ∈ B ∧ b ∈ B ∧ Adj4 a b) x y → Relation.ReflTransGen (fun a b => a ∈ A ∪ B ∧ b ∈ A ∪ B ∧ Adj4 a b) x y := fun h =>
    rtg_mono (fun a b h => ⟨mem_union_right _ h.1, mem_union_right _ h.2.1, h.2.2⟩) h
  have ab : Relation.ReflTransGen (fun a b => a ∈ A ∪ B ∧ b ∈ A ∪ B ∧ Adj4 a b) a b := .single ⟨mem_union_left _ ha, mem_union_right _ hb, h⟩
  have toA : ∀ x ∈ A ∪ B, Relation.ReflTransGen (fun a b => a ∈ A ∪ B ∧ b ∈ A ∪ B ∧ Adj4 a b) x a := by
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · exact mA (hA.2 x hx a ha)
    · exact (mB (hB.2 x hx b hb)).trans (rtg_symm (fun a b h => ⟨h.2.1, h.1, adj4_symm h.2.2⟩) ab)
  refine ⟨⟨a, mem_union_left _ ha⟩, fun x hx y hy => (toA x hx).trans (rtg_symm (fun a b h => ⟨h.2.1, h.1, adj4_symm h.2.2⟩) (toA y hy))⟩

theorem link_get : ∀ (l : List GPl) (a b : Dart), LinkF a l b → ∀ i (hi : i < l.length), (i = 0 → l[i].2.1 = a) ∧
    (∀ h : i + 1 < l.length, rev (outG l[i]) = l[i + 1].2.1) ∧ (i + 1 = l.length → rev (outG l[i]) = b) := by
  intro l; induction l with
  | nil => intro a b _ i hi; simp at hi
  | cons g l ih =>
      intro a b h i hi
      cases i with
      | zero =>
          refine ⟨fun _ => h.1, fun h2 => ?_, fun h2 => ?_⟩
          · have := (ih _ _ h.2 0 (by simpa using h2)).1 rfl
            simpa using this.symm
          · have : l = [] := List.eq_nil_of_length_eq_zero (by simpa using h2)
            subst this; exact h.2
      | succ i =>
          have := ih _ _ h.2 i (by simpa using hi)
          refine ⟨by simp, fun h2 => ?_, fun h2 => ?_⟩
          · simpa using this.2.1 (by simpa using h2)
          · simpa using this.2.2 (by simpa using h2)

theorem region_of_list {G : List GPl} {a : Dart} (hne : G ≠ []) (hl : LinkF a G a) (ho : ∀ g ∈ G, IsOpt g.1 g.2.1 g.2.2 ∧ 2 ≤ g.2.2 ∧ Connected Adj4 g.1)
    (hs : G.Pairwise fun g g' => SepP (cs g) (cs g')) {A : ℕ} (hA0 : 0 < A) (hA : (G.map fun g => phiG g + optd g.1 g.2.1 g.2.2).sum = 8 * A)
    {F : Finset Cell} (hF : ∀ c, c ∈ F ↔ ∃ g ∈ G, c ∈ g.1) :
    Connected Adj4 F ∧ ∃ R : Finset Cell, (∀ p ∈ R, p ∉ F) ∧ Connected Adj8 R ∧ (∀ p ∈ R, ∀ q, Adj8 p q → q ∉ F → q ∈ R) ∧ R.card = A := by
  classical
  have hN : 0 < G.length := List.length_pos_iff.mpr hne
  let df : GPl := (∅, a0, 0)
  have hget : ∀ i (hi : i < G.length), G.getD i df = G[i] := fun i hi => by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  have hmem : ∀ i (hi : i < G.length), G[i] ∈ G := fun i hi => List.getElem_mem hi
  have hnext : ∀ i (hi : i < G.length), rev (outG G[i]) = (G.getD ((i + 1) % G.length) df).2.1 := by
    intro i hi
    obtain ⟨_, h2, h3⟩ := link_get G a a hl i hi
    by_cases h : i + 1 < G.length
    · rw [Nat.mod_eq_of_lt h, hget _ h]; exact h2 h
    · have : i + 1 = G.length := by omega
      rw [this, Nat.mod_self, hget 0 hN, h3 this]; exact ((link_get G a a hl 0 hN).1 rfl).symm
  -- the union is connected
  have hconn : Connected Adj4 F := by
    have key : ∀ m, m < G.length → ∃ U : Finset Cell, Connected Adj4 U ∧ ∀ c, c ∈ U ↔ ∃ i, ∃ hi : i < G.length, i ≤ m ∧ c ∈ (G[i]).1 := by
      intro m; induction m with
      | zero => intro h; exact ⟨(G[0]).1, (ho _ (hmem 0 h)).2.2, fun c => ⟨fun hc => ⟨0, h, le_rfl, hc⟩, fun ⟨i, hi, h0, hc⟩ => by
          have : i = 0 := by omega
          subst this; exact hc⟩⟩
      | succ m ih =>
          intro h
          obtain ⟨U, h1, h2⟩ := ih (by omega)
          refine ⟨U ∪ (G[m + 1]).1, ?_, fun c => ?_⟩
          · have hb := (ho _ (hmem m (by omega))).1.bd.It (G[m]).2.2
            have hb' := (ho _ (hmem (m + 1) h)).1.bd
            have e : rev (outG G[m]) = (G[m + 1]).2.1 := (link_get G a a hl m (by omega)).2.1 h
            refine conn_union h1 (ho _ (hmem _ h)).2.2 (a := rc (outG G[m])) (b := lc (outG G[m])) ((h2 _).mpr ⟨m, by omega, le_rfl, hb.1⟩) ?_ (adj4_symm (adj_lc_rc _))
            have := hb'.1; rw [← e, rc_rev] at this; exact this
          · rw [mem_union, h2]
            constructor
            · rintro (⟨i, hi, h3, h4⟩ | h3)
              exacts [⟨i, hi, by omega, h4⟩, ⟨m + 1, h, le_rfl, h3⟩]
            · rintro ⟨i, hi, h3, h4⟩
              by_cases h5 : i = m + 1
              · subst h5; exact .inr h4
              · exact .inl ⟨i, hi, by omega, h4⟩
    obtain ⟨U, h1, h2⟩ := key (G.length - 1) (by omega)
    have : U = F := by
      ext c; rw [h2, hF]
      constructor
      · rintro ⟨i, hi, _, h⟩; exact ⟨_, hmem i hi, h⟩
      · rintro ⟨g, hg, h⟩; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg; exact ⟨i, hi, by omega, h⟩
    rw [← this]; exact h1
  refine ⟨hconn, ?_⟩
  -- separation of two different pieces
  have hsep : ∀ i (hi : i < G.length) j (hj : j < G.length), i ≠ j → SepP (cs G[i]) (cs G[j]) := by
    intro i hi j hj hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact List.pairwise_iff_getElem.mp hs i j hi hj h
    · exact Sep.symm (List.pairwise_iff_getElem.mp hs j i hj hi h)
  have hcyc : Cyc G.length (fun i => (G.getD i df).1) (fun i => (G.getD i df).2.1) (fun i => (G.getD i df).2.2) F := by
    refine ⟨hN, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi c hc; simp only [hget i hi] at hc; exact (hF c).mpr ⟨_, hmem i hi, hc⟩
    · intro i hi; simp only [hget i hi]; exact (ho _ (hmem i hi)).1.bd
    · intro i hi; simp only [hget i hi]; exact (ho _ (hmem i hi)).2.1
    · intro i hi j h1 h2; simp only [hget i hi] at h2 ⊢; exact (ho _ (hmem i hi)).1.ne j h1 h2.le
    · intro i hi; have := hnext i hi; simp only [hget i hi]; exact this
    · intro i hi j hj hij; simp only [hget i hi, hget j hj]
      rw [Finset.disjoint_left]; intro c h1 h2; exact (hsep i hi j hj hij c).1 ⟨h1, h2⟩
    · intro i hi j h1 h2 hc; simp only [hget i hi] at h2 hc
      obtain ⟨g, hg, h3⟩ := (hF _).mp hc
      obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hg
      by_cases h4 : i = m
      · subst h4; exact ((ho _ (hmem i hi)).1.bd.It j).2 h3
      · exact (hsep i hi m hm h4 _).2.1 ⟨⟨j, h1, h2, rfl⟩, h3⟩
  refine hcyc.region hconn hA0 ?_
  rw [← hA]
  have e : (G.map fun g => phiG g + optd g.1 g.2.1 g.2.2).sum = ∑ i ∈ range G.length, (phiG (G.getD i df) + optd (G.getD i df).1 (G.getD i df).2.1 (G.getD i df).2.2) := by
    rw [← Fin.sum_univ_fun_getElem, Finset.sum_range]
    exact Finset.sum_congr rfl fun i _ => by rw [hget i.1 i.2]
  rw [e]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [← hnext i hi, mid_rev, hget i hi]; rfl

/-! ### Four runs -/

def runsAt : List Rect × Rect → List Rect := fun q => q.1

/-- one run after rotation -/
structure RunG (n S r : ℕ) (Rs : List Rect) (Rc : Rect) (Ds : List PD) (Dc : PD) (a b : Dart) (G : List GPl) (g : GPl) (ar : ℤ) : Prop where
  good : List.Forall₂ Good (Ds ++ [Dc]) (G ++ [g])
  link : LinkF a (G ++ [g]) b
  sep : (G ++ [g]).Pairwise fun x y => SepP (cs x) (cs y)
  box : ∀ x ∈ G, ∃ q ∈ Rs, InBox q (cs x).1 (cs x).2
  boxc : InBox Rc (cs g).1 (cs g).2
  area : ((G ++ [g]).map phiG).sum = ar

/-- the vertex after a run -/
def runEnd (r : RunL) (u : CC) : CC := cnx r.cW r.cH (perV u (flatR r.bl))
def runArea (r : RunL) (u : CC) : ℤ := perA u (flatR r.bl) + det2 (2 * (perV u (flatR r.bl)).1, 2 * (perV u (flatR r.bl)).2 + 1)
    (2 * ((perV u (flatR r.bl)).1 + r.cW + 1) - 1, 2 * ((perV u (flatR r.bl)).2 + r.cH))

def startD (r : ℕ) (u : CC) : Dart := rd^[r] (trd u a0)

theorem run_global {n S : ℕ} {r : RunL} (hr : r.ok S = true) (k : ℕ) (u : CC) {Ds : List PD} {Dc : PD}
    (hD : List.Forall₂ (fun x D => LocP n D.P0 (Sl.cl x) D.d D.C D.k) (flatR r.bl) Ds) (hc : LocP n Dc.P0 (.co r.cW r.cH) Dc.d Dc.C Dc.k) :
    ∃ G g, RunG n S k ((runW n S r.bl u 0 []).2.2.map (·.rotN k)) ((boxC n r.cH (perV u (flatR r.bl))).rotN k) Ds Dc (startD k u) (startD (k + 1) (runEnd r u)) G g (runArea r u) ∧
      (∀ c : CS × CS, FitCo u c.1 c.2 → ∀ x ∈ G ++ [g], Sep (Im k c.1) (Im k c.2) (cs x).1 (cs x).2) ∧
      ∃ c : CS × CS, FitCo (runEnd r u) c.1 c.2 ∧ (cs g) = (Im (k + 1) c.1, Im (k + 1) c.2) := by
  obtain ⟨hok, hB⟩ := run_ok hr
  obtain ⟨Gs, Gc, f⟩ := run_build (S := S) hc (flatR r.bl) u Ds hD hok.wide
  have hsep := run_sep _ _ _ _ f.placed hok.wide hok.ch hok.last
  have e0 : (Gs.map (rot k) ++ [rot k Gc]) = (Gs ++ [Gc]).map (rot k) := by simp
  refine ⟨Gs.map (rot k), rot k Gc, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · refine List.rel_append ?_ (.cons (good_rot k f.goodc) .nil)
    rw [List.forall₂_map_right_iff]; exact f.good.imp fun _ _ h => good_rot k h
  · rw [e0]
    have := link_rot k _ _ _ f.link
    unfold startD runEnd; rw [Function.iterate_succ_apply]; exact this
  · rw [e0, List.pairwise_map]
    have : ((Gs ++ [Gc]).map cs).Pairwise SepP := by rw [List.map_append]; exact hsep
    rw [List.pairwise_map] at this
    exact this.imp fun h => sepP_rot k h
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    have hl := f.box.length_eq
    have hb := f.box.get (hl ▸ hi) hi
    obtain ⟨_, _, _, h4⟩ := runW_spec (n := n) (S := S) r.bl u 0 [] hB
    obtain ⟨q, hq, hsub⟩ := h4 _ (List.getElem_mem (hl ▸ hi))
    refine ⟨q.rotN k, List.mem_map_of_mem hq, ?_⟩
    rw [cs_rot]; exact box_rot k (InBox.mono hb hsub)
  · rw [cs_rot]; exact box_rot k f.boxc
  · have e1 : phiG ∘ rot k = phiG := funext fun g => phi_rot k g
    rw [e0, List.map_map, e1, List.map_append, List.sum_append, f.area, List.map_singleton, List.sum_singleton, f.areac]; rfl
  · intro c hco x hx
    rw [e0] at hx; obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    rw [cs_rot]
    have hne := hok.ne
    have : ∀ (xs : List Sl), xs = flatR r.bl → SepP c (cs y) := by
      intro xs hxs
      cases xs with
      | nil => exact absurd hxs.symm hne
      | cons x xs =>
          have hp := f.placed; rw [← hxs] at hp
          refine corner_sep (S := S) hp (by rw [hxs]; exact hok.wide) (by rw [hxs]; exact hok.ch) (by rw [hxs]; exact hok.last) (hok.first x (by rw [← hxs]; rfl)) hco _ ?_
          have : cs y ∈ (Gs ++ [Gc]).map cs := List.mem_map_of_mem hy
          simpa using this
    exact Sep.im k (this _ rfl)
  · refine ⟨(fun c => (cs Gc).1 (rcell c), fun c => (cs Gc).2 (rcell c)), f.co, ?_⟩
    rw [cs_rot]
    have key : ∀ A : CS, Im k A = Im (k + 1) fun c => A (rcell c) := by
      intro A; funext c; refine propext ⟨?_, ?_⟩
      · rintro ⟨x, h1, h2⟩
        have hx : rcell (x.2, -x.1 - 1) = x := by ext <;> simp [rcell]
        exact ⟨(x.2, -x.1 - 1), by rw [Function.iterate_succ_apply, hx]; exact h1, by show A (rcell (x.2, -x.1 - 1)); rw [hx]; exact h2⟩
      · rintro ⟨x, h1, h2⟩; exact ⟨rcell x, by rw [← Function.iterate_succ_apply]; exact h1, h2⟩
    rw [← key, ← key]

theorem rd4 (d : Dart) : rd^[4] d = d := by
  obtain ⟨⟨x, y⟩, h⟩ := d
  show rd (rd (rd (rd ((x, y), h)))) = _
  simp only [rd, rv]
  refine Prod.ext (Prod.ext (by simp) (by simp)) ?_
  show h + 1 + 1 + 1 + 1 = h; revert h; decide

theorem im4 (A : CS) : Im 4 A = Im 0 A := by
  have key : ∀ x : Cell, rcell^[4] x = x := by intro x; show rcell (rcell (rcell (rcell x))) = x; ext <;> simp [rcell]
  funext c; unfold Im; simp only [key, Function.iterate_zero, id_eq]

/-- classes of the arrangement in the order of the pieces -/
def clR (r : RunL) : List Cl := (flatR r.bl).map Sl.cl ++ [.co r.cW r.cH]
def clAll (rs : List RunL) : List Cl := rs.flatMap clR

def Match (n : ℕ) (κ : Cl) (D : PD) : Prop := LocP n D.P0 κ D.d D.C D.k

theorem split2 {α β : Type} {R : α → β → Prop} : ∀ {a b : List α} {l : List β}, List.Forall₂ R (a ++ b) l →
    ∃ l1 l2, List.Forall₂ R a l1 ∧ List.Forall₂ R b l2 ∧ l = l1 ++ l2 := by
  intro a; induction a with
  | nil => intro b l h; exact ⟨[], l, .nil, h, rfl⟩
  | cons x a ih =>
      intro b l h
      cases h with
      | cons h1 h2 => obtain ⟨l1, l2, h3, h4, rfl⟩ := ih h2; exact ⟨_ :: l1, l2, .cons h1 h3, h4, rfl⟩

theorem match_run {n : ℕ} {r : RunL} {Ds : List PD} (h : List.Forall₂ (Match n) (clR r) Ds) : ∃ Es Dc, Ds = Es ++ [Dc] ∧
    List.Forall₂ (fun x D => LocP n D.P0 (Sl.cl x) D.d D.C D.k) (flatR r.bl) Es ∧ LocP n Dc.P0 (.co r.cW r.cH) Dc.d Dc.C Dc.k := by
  unfold clR at h
  obtain ⟨Es, Fs, h1, h2, rfl⟩ := split2 h
  cases h2 with
  | cons h3 h4 =>
      cases h4
      exact ⟨Es, _, rfl, List.forall₂_map_left_iff.mp h1, h3⟩

theorem sepAll_spec {a b : List Rect} (h : sepAll a b = true) : ∀ x ∈ a, ∀ y ∈ b, x.sep y = true := by
  intro x hx y hy
  exact List.all_eq_true.mp (List.all_eq_true.mp h x hx) y hy

theorem runW_box {n S : ℕ} : ∀ (bl : List Blk) (v : CC) (a b : ℤ) (R : List Rect), (runW n S bl v a R).2.2 = (runW n S bl v b R).2.2 := by
  intro bl; induction bl with
  | nil => intro v a b R; rfl
  | cons c bl ih => intro v a b R; unfold runW; exact ih _ _ _ _

/-- boxes of a run and of its corner piece, as computed by the program -/
def bxs (n S k : ℕ) (r : RunL) (u : CC) : List Rect × Rect := ((runW n S r.bl u 0 []).2.2.map (·.rotN k), (boxC n r.cH (perV u (flatR r.bl))).rotN k)

theorem allW_step {n S : ℕ} {r : RunL} (hr : r.ok S = true) (rs : List RunL) (k : ℕ) (v : CC) (a : ℤ) (R : List (List Rect × Rect)) :
    allW n S (r :: rs) k v a R = allW n S rs (k + 1) (runEnd r v) (a + runArea r v) (bxs n S k r v :: R) := by
  obtain ⟨h1, h2, _⟩ := runW_spec (n := n) (S := S) r.bl v a [] (run_ok hr).2
  conv_lhs => unfold allW
  simp only
  rw [h1, h2, runW_box r.bl v a 0]
  unfold runArea bxs boxC runEnd cnx
  simp only [add_assoc]

/-- the placed pieces of a checked arrangement -/
theorem layout_list {n S A : ℕ} {d8 : ℤ} {rs : List RunL} (h : layOK n S A d8 rs = true) {Ds : List PD} (hD : List.Forall₂ (Match n) (clAll rs) Ds)
    (hd : (Ds.map (·.d)).sum = d8) : ∃ (G : List GPl) (a : Dart), G ≠ [] ∧ LinkF a G a ∧ List.Forall₂ Good Ds G ∧ (G.Pairwise fun g g' => SepP (cs g) (cs g')) ∧
      (G.map fun g => phiG g + optd g.1 g.2.1 g.2.2).sum = 8 * A := by
  simp only [layOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hlen, hok⟩, hend⟩, harea⟩, hfar⟩ := h
  obtain ⟨r0, r1, r2, r3, rfl⟩ : ∃ a b c d, rs = [a, b, c, d] := by
    match rs, hlen with
    | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩
  have ok0 := hok r0 (by simp); have ok1 := hok r1 (by simp); have ok2 := hok r2 (by simp); have ok3 := hok r3 (by simp)
  have eall : clAll [r0, r1, r2, r3] = clR r0 ++ (clR r1 ++ (clR r2 ++ clR r3)) := by simp [clAll]
  rw [eall] at hD
  obtain ⟨D0, X1, m0, hX1, rfl⟩ := split2 hD
  obtain ⟨D1, X2, m1, hX2, rfl⟩ := split2 hX1
  obtain ⟨D2, D3, m2, m3, rfl⟩ := split2 hX2
  obtain ⟨E0, F0, rfl, p0, q0⟩ := match_run m0
  obtain ⟨E1, F1, rfl, p1, q1⟩ := match_run m1
  obtain ⟨E2, F2, rfl, p2, q2⟩ := match_run m2
  obtain ⟨E3, F3, rfl, p3, q3⟩ := match_run m3
  set u0 : CC := (0, 0) with hu0
  set u1 := runEnd r0 u0 with hu1
  set u2 := runEnd r1 u1 with hu2
  set u3 := runEnd r2 u2 with hu3
  set u4 := runEnd r3 u3 with hu4
  obtain ⟨G0, g0, a0', f0, s0⟩ := run_global ok0 0 u0 p0 q0
  obtain ⟨G1, g1, a1, f1, s1⟩ := run_global ok1 1 u1 p1 q1
  obtain ⟨G2, g2, a2, f2, s2⟩ := run_global ok2 2 u2 p2 q2
  obtain ⟨G3, g3, a3, f3, s3⟩ := run_global ok3 3 u3 p3 q3
  -- the program computes the same positions
  rw [allW_step ok0, allW_step ok1, allW_step ok2, allW_step ok3] at hend harea hfar
  simp only [allW, ← hu1, ← hu2, ← hu3, ← hu4] at hend harea hfar
  have hu40 : u4 = (0, 0) := by
    have : ∀ v : CC, rvN v 4 = v := by intro v; simp [rvN, rvc]
    rw [this] at hend; exact hend
  simp only [farOK, Bool.and_eq_true] at hfar
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨t01, t02⟩, t03⟩, t12⟩, t13⟩, t23⟩, k02⟩, k03⟩, k13⟩, k10⟩, k20⟩, k21⟩, k31⟩, k32⟩, kc02⟩, kc13⟩ := hfar
  -- separation by boxes
  have bb : ∀ {R R' : List Rect} {G G' : List GPl}, sepAll R R' = true → (∀ x ∈ G, ∃ q ∈ R, InBox q (cs x).1 (cs x).2) → (∀ x ∈ G', ∃ q ∈ R', InBox q (cs x).1 (cs x).2) →
      ∀ x ∈ G, ∀ y ∈ G', SepP (cs x) (cs y) := by
    intro R R' G G' h h1 h2 x hx y hy
    obtain ⟨q, hq, h3⟩ := h1 x hx; obtain ⟨q', hq', h4⟩ := h2 y hy
    exact sep_of_box (sepAll_spec h q hq q' hq') h3 h4
  have sg : ∀ {Rc : Rect} {g : GPl}, InBox Rc (cs g).1 (cs g).2 → ∀ x ∈ [g], ∃ q ∈ [Rc], InBox q (cs x).1 (cs x).2 := by
    intro Rc g h x hx; rw [List.mem_singleton.mp hx]; exact ⟨Rc, by simp, h⟩
  have cc : ∀ {Rc Rc' : Rect} {g g' : GPl}, Rc.sep Rc' = true → InBox Rc (cs g).1 (cs g).2 → InBox Rc' (cs g').1 (cs g').2 → SepP (cs g) (cs g') := fun h h1 h2 => sep_of_box h h1 h2
  -- a corner piece and the next run
  have cr0 : ∀ y ∈ G1 ++ [g1], SepP (cs g0) (cs y) := by
    intro y hy; obtain ⟨c, h1, h2⟩ := s0; rw [h2]; exact f1 c h1 y hy
  have cr1 : ∀ y ∈ G2 ++ [g2], SepP (cs g1) (cs y) := by
    intro y hy; obtain ⟨c, h1, h2⟩ := s1; rw [h2]; exact f2 c h1 y hy
  have cr2 : ∀ y ∈ G3 ++ [g3], SepP (cs g2) (cs y) := by
    intro y hy; obtain ⟨c, h1, h2⟩ := s2; rw [h2]; exact f3 c h1 y hy
  have cr3 : ∀ y ∈ G0 ++ [g0], SepP (cs g3) (cs y) := by
    intro y hy; obtain ⟨c, h1, h2⟩ := s3
    rw [h2, im4, im4]; rw [← hu4, hu40] at h1; exact f0 c h1 y hy
  have app : ∀ {G : List GPl} {g : GPl} {Q : GPl → Prop}, (∀ y ∈ G, Q y) → Q g → ∀ y ∈ G ++ [g], Q y := by
    intro G g Q h1 h2 y hy
    rcases List.mem_append.mp hy with h | h
    · exact h1 y h
    · rw [List.mem_singleton.mp h]; exact h2
  have sym : ∀ {a b : CS × CS}, SepP a b → SepP b a := fun h => Sep.symm h
  have x01 : ∀ x ∈ G0 ++ [g0], ∀ y ∈ G1 ++ [g1], SepP (cs x) (cs y) := app (fun x hx => app (bb t01 a0'.box a1.box x hx) (sym (bb k10 (sg a1.boxc) a0'.box g1 (by simp) x hx))) cr0
  have x12 : ∀ x ∈ G1 ++ [g1], ∀ y ∈ G2 ++ [g2], SepP (cs x) (cs y) := app (fun x hx => app (bb t12 a1.box a2.box x hx) (sym (bb k21 (sg a2.boxc) a1.box g2 (by simp) x hx))) cr1
  have x23 : ∀ x ∈ G2 ++ [g2], ∀ y ∈ G3 ++ [g3], SepP (cs x) (cs y) := app (fun x hx => app (bb t23 a2.box a3.box x hx) (sym (bb k32 (sg a3.boxc) a2.box g3 (by simp) x hx))) cr2
  have x02 : ∀ x ∈ G0 ++ [g0], ∀ y ∈ G2 ++ [g2], SepP (cs x) (cs y) :=
    app (fun x hx => app (bb t02 a0'.box a2.box x hx) (sym (bb k20 (sg a2.boxc) a0'.box g2 (by simp) x hx))) (app (fun y hy => bb k02 (sg a0'.boxc) a2.box g0 (by simp) y hy) (cc kc02 a0'.boxc a2.boxc))
  have x13 : ∀ x ∈ G1 ++ [g1], ∀ y ∈ G3 ++ [g3], SepP (cs x) (cs y) :=
    app (fun x hx => app (bb t13 a1.box a3.box x hx) (sym (bb k31 (sg a3.boxc) a1.box g3 (by simp) x hx))) (app (fun y hy => bb k13 (sg a1.boxc) a3.box g1 (by simp) y hy) (cc kc13 a1.boxc a3.boxc))
  have x03 : ∀ x ∈ G0 ++ [g0], ∀ y ∈ G3 ++ [g3], SepP (cs x) (cs y) := by
    refine app (fun x hx => app (bb t03 a0'.box a3.box x hx) (sym (cr3 x (List.mem_append_left _ hx)))) (app (fun y hy => bb k03 (sg a0'.boxc) a3.box g0 (by simp) y hy) (sym (cr3 g0 (by simp))))
  refine ⟨(G0 ++ [g0]) ++ ((G1 ++ [g1]) ++ ((G2 ++ [g2]) ++ (G3 ++ [g3]))), startD 0 u0, by simp, ?_, ?_, ?_, ?_⟩
  · have hl := a0'.link.append' (a1.link.append' (a2.link.append' a3.link))
    have : startD (3 + 1) (runEnd r3 u3) = startD 0 u0 := by rw [← hu4, hu40]; exact rd4 _
    rw [this] at hl; exact hl
  · exact List.rel_append a0'.good (List.rel_append a1.good (List.rel_append a2.good a3.good))
  · refine List.pairwise_append.mpr ⟨a0'.sep, List.pairwise_append.mpr ⟨a1.sep, List.pairwise_append.mpr ⟨a2.sep, a3.sep, x23⟩, ?_⟩, ?_⟩
    · intro x hx y hy; rcases List.mem_append.mp hy with hy | hy; exacts [x12 x hx y hy, x13 x hx y hy]
    · intro x hx y hy
      rcases List.mem_append.mp hy with hy | hy
      · exact x01 x hx y hy
      · rcases List.mem_append.mp hy with hy | hy; exacts [x02 x hx y hy, x03 x hx y hy]
  · have hgood := List.rel_append a0'.good (List.rel_append a1.good (List.rel_append a2.good a3.good))
    have hds : ∀ {Ds : List PD} {G : List GPl}, List.Forall₂ Good Ds G → (G.map fun g => optd g.1 g.2.1 g.2.2).sum = (Ds.map (·.d)).sum := by
      intro Ds G h; induction h with
      | nil => rfl
      | cons h _ ih => simp only [List.map_cons, List.sum_cons, ih, h.d]
    rw [List.sum_map_add, hds hgood, hd]
    simp only [List.map_append, List.sum_append] at *
    have z0 := a0'.area; have z1 := a1.area; have z2 := a2.area; have z3 := a3.area
    simp only [List.map_append, List.sum_append] at z0 z1 z2 z3
    omega

end Fences.Lay

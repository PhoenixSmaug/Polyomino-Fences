import Fences.Walk

/-!
# From fences to vectors (Lemma 2 of the paper)

`model`: for a region of more than `4 n^2` cells there are options of different pieces such that the four equations
(area, closure, rotation, parity) hold.
-/

namespace Fences
open Finset

/-- `j` steps along the boundary of `P` -/
def It (P : Finset Cell) (a : Dart) (j : ℕ) : Dart := (nxt P)^[j] a

/-- twice the end point of the `j`-th dart, relative to (twice) the first midpoint -/
def rel (P : Finset Cell) (a : Dart) (j : ℕ) : Vec := dest (It P a j) + dest (It P a j) - mid a

/-- the doubled reference vector of the option `(a,k)`: incoming edge `a`, outgoing edge `k` steps later -/
def optV (P : Finset Cell) (a : Dart) (k : ℕ) : Vec := mid (It P a k) - mid a
/-- the rotation `D` -/
def optD (P : Finset Cell) (a : Dart) (k : ℕ) : ℤ := 2 + ∑ j ∈ range k, tn P (It P a j)
/-- `8 Δ` -/
def optd (P : Finset Cell) (a : Dart) (k : ℕ) : ℤ :=
  (∑ j ∈ range (k - 1), det (rel P a j) (rel P a (j + 1))) + det (rel P a (k - 1)) (optV P a k)
/-- a number with the parity `B` -/
def optB (P : Finset Cell) (a : Dart) (k : ℕ) : ℤ :=
  ((dest (It P a (k - 1))).1 + (dest (It P a (k - 1))).2) - ((dest a).1 + (dest a).2)

/-- `(a,k)` is an option of `P`: two different boundary edges on the same boundary component -/
structure IsOpt (P : Finset Cell) (a : Dart) (k : ℕ) : Prop where
  bd : Bd P a
  pos : 1 ≤ k
  ne : ∀ j, 1 ≤ j → j ≤ k → It P a j ≠ a

theorem It_zero (P : Finset Cell) (a : Dart) : It P a 0 = a := rfl
theorem It_succ (P : Finset Cell) (a : Dart) (j : ℕ) : It P a (j + 1) = nxt P (It P a j) := Function.iterate_succ_apply' _ _ _
theorem It_succ' (P : Finset Cell) (a : Dart) (j : ℕ) : It P a (j + 1) = It P (nxt P a) j := Function.iterate_succ_apply _ _ _
theorem It_start (P : Finset Cell) (a : Dart) (j : ℕ) : (It P a (j + 1)).1 = dest (It P a j) := by rw [It_succ]; rfl
theorem Bd.It {P : Finset Cell} {a : Dart} (h : Bd P a) (j : ℕ) : Bd P (It P a j) := by
  induction j with
  | zero => exact h
  | succ j ih => rw [It_succ]; exact ih.nxt

variable {S : Finset (Finset Cell)} {r0 : Cell} {R : Finset Cell}

/-! ### Every piece is visited -/

theorem adj8_vertex {a b : Cell} (h : Adj8 a b) : ∃ v k j, a = quad v k ∧ b = quad v j := by
  rcases adj8_iff.mp h with h | ⟨v, k, rfl, rfl⟩
  · rcases adj4_iff.mp h with rfl | rfl | rfl | rfl
    · exact ⟨(a.1 + 1, a.2), 1, 0, by simp [quad], by simp [quad]⟩
    · exact ⟨(b.1 + 1, b.2), 0, 1, by simp [quad], by simp [quad]⟩
    · exact ⟨(a.1, a.2 + 1), 3, 0, by simp [quad], by simp [quad]⟩
    · exact ⟨(b.1, b.2 + 1), 0, 3, by simp [quad], by simp [quad]⟩
  · exact ⟨v, k, _, rfl, rfl⟩

theorem run_start : ∀ (g : Fin 4 → Bool) (k j : Fin 4), g k = true → g j = false → ∃ i, g i = true ∧ g (i + 3) = false := by decide

theorem MinEncl.visit (m : MinEncl S r0 R) {P : Finset Cell} (hP : P ∈ S) : ∃ d ∈ Om S R, pc S (rc d) = P := by
  classical
  have h1 : ∃ c ∈ P, ∃ r ∈ R, Adj8 c r := by
    by_contra hcon; push Not at hcon
    have he : Encl (S.erase P) r0 := by
      refine encl_of_closed R m.mem ?_ ?_
      · intro h; obtain ⟨Q, hQ, h⟩ := mem_cover.mp h
        exact m.not_mem_R (mem_of_mem_erase hQ) h m.mem
      · intro c hc c' h h'
        by_contra h2
        obtain ⟨Q, hQ, hcQ⟩ := m.nbr hc h h2
        refine h' (mem_cover.mpr ⟨Q, mem_erase.mpr ⟨?_, hQ⟩, hcQ⟩)
        rintro rfl; exact hcon c' hcQ c hc (adj8_symm h)
    have := m.min _ (erase_subset _ _) he
    exact (Finset.erase_eq_self.mp this) hP
  obtain ⟨c, hc, r, hr, h⟩ := h1
  obtain ⟨v, k, j, rfl, rfl⟩ := adj8_vertex h
  obtain ⟨i, hi, hi'⟩ := run_start (fun i => decide (quad v i ∈ P)) k j (by simpa using hc)
    (by simpa using fun h => m.not_mem_R hP h hr)
  simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hi hi'
  let d : Dart := (v - dir (i + 2), i + 2)
  have hdv : dest d = v := by simp [d, dest]
  have hr' : rc d = quad v i := by rw [rc_dest, hdv]; congr 1; show i + 2 + 2 = i; exact fin_d i
  have hl : lc d = quad v (i + 3) := by rw [lc_dest, hdv]; congr 1; exact fin_b i
  have hpc : pc S (rc d) = P := by rw [hr']; exact m.pc_eq hP hi
  refine ⟨d, mem_Om.mpr ⟨by rw [hdv]; exact mem_verts.mpr ⟨j, hr⟩, by rw [hr']; exact m.not_mem_R hP hi, .inr ?_⟩, hpc⟩
  rw [hpc, hl]; exact hi'

/-! ### Each piece is entered at most once -/

/-- entering darts of `P` -/
noncomputable def inD (S : Finset (Finset Cell)) (R P : Finset Cell) : Finset Dart :=
  open Classical in (Om S R).filter fun d => lc d ∉ R ∧ pc S (rc d) = P
noncomputable def brD (S : Finset (Finset Cell)) (R P : Finset Cell) : Finset Dart :=
  open Classical in (Om S R).filter fun d => lc d ∈ R ∧ pc S (rc d) = P
def outD (R P : Finset Cell) : Finset Dart := (outP R P).image fun e => ((e.1, e.2 + 1) : Dart)

theorem mem_outD {P : Finset Cell} {d : Dart} (h : Bd P d) (h1 : lc d ∉ R) (h2 : d.1 ∈ verts R) : d ∈ outD R P := by
  refine mem_image.mpr ⟨(d.1, d.2 + 3), ?_, Prod.ext rfl (fin_c d.2)⟩
  simp only [outP, mem_filter, mem_product, mem_univ, and_true]
  rw [fin_c]; exact ⟨h2, h.1, h1, h.2⟩

theorem MinEncl.once (m : MinEncl S r0 R) {P : Finset Cell} (hP : P ∈ S) (hS : 2 ≤ S.card) :
    (inD S R P).card ≤ 1 ∧ ((inD S R P).Nonempty → (outD R P).card ≤ 1) := by
  classical
  have h0 := m.in_out_le hP hS
  have h1 : (inD S R P).card ≤ (inP R P).card := by
    refine card_le_card_of_injOn (fun d => (dest d, d.2 + 1)) ?_ ?_
    · intro d hd
      obtain ⟨hd, hl, hp⟩ := mem_filter.mp hd
      obtain ⟨_, hb⟩ := m.bd (mem_Om.mp hd)
      rw [hp] at hb
      simp only [inP, coe_filter, mem_product, mem_univ, and_true, Set.mem_ofPred_eq]
      rw [fin_a, ← lc_dest, ← rc_dest]
      exact ⟨(mem_Om.mp hd).dv, hl, hb.2, hb.1⟩
    · intro d _ e _ h
      simp only [Prod.mk.injEq] at h
      exact dart_ext h.1 (add_right_cancel h.2)
  have h2 : (outD R P).card ≤ (outP R P).card := card_image_le
  have h3 : (inD S R P).card + (brD S R P).card ≤ (brD S R P).card + (outD R P).card := by
    have e : Disjoint (inD S R P) (brD S R P) := by
      rw [disjoint_left]; intro d h h'
      exact (mem_filter.mp h).2.1 (mem_filter.mp h').2.1
    rw [← card_union_of_disjoint e]
    refine le_trans ?_ (card_union_le _ _)
    refine card_le_card_of_injOn (nxt P) ?_ ?_
    · intro d hd
      have hd' : d ∈ Om S R ∧ pc S (rc d) = P := by
        rcases mem_union.mp (mem_coe.mp hd) with h | h
        · exact ⟨(mem_filter.mp h).1, (mem_filter.mp h).2.2⟩
        · exact ⟨(mem_filter.mp h).1, (mem_filter.mp h).2.2⟩
      obtain ⟨hd1, hp⟩ := hd'
      have ho := mem_Om.mp hd1
      obtain ⟨_, hb⟩ := m.bd ho
      rw [hp] at hb
      rw [mem_coe, mem_union]
      by_cases hl : lc (nxt P d) ∈ R
      · left
        have hs : sg S R d = nxt P d := by unfold sg; rw [hp, ite_eq_left hl]
        refine mem_filter.mpr ⟨by rw [← hs]; exact mem_Om.mpr (m.sg_mem ho), hl, m.pc_eq hP hb.nxt.1⟩
      · right; exact mem_outD hb.nxt hl ho.dv
    · intro d hd e he h
      have hh : ∀ d, d ∈ inD S R P ∪ brD S R P → Bd P d := by
        intro d hd
        have hd' : d ∈ Om S R ∧ pc S (rc d) = P := by
          rcases mem_union.mp hd with h | h
          · exact ⟨(mem_filter.mp h).1, (mem_filter.mp h).2.2⟩
          · exact ⟨(mem_filter.mp h).1, (mem_filter.mp h).2.2⟩
        have := (m.bd (mem_Om.mp hd'.1)).2; rwa [hd'.2] at this
      exact nxt_inj (hh d hd) (hh e he) h
  refine ⟨by omega, fun hne => ?_⟩
  have := card_pos.mpr hne
  omega

/-- with at least three pieces, a walk along `P` never returns to its first edge -/
theorem MinEncl.not_back (m : MinEncl S r0 R) (hS : 3 ≤ S.card) {a : Dart} (ha : a ∈ Om S R) (hl : lc a ∉ R)
    (h1 : a.1 ∈ verts R) : False := by
  classical
  have ho := mem_Om.mp ha
  obtain ⟨hP, hb⟩ := m.bd ho
  set P := pc S (rc a) with hPdef
  have hcov := m.covered (v := dest a) ho.dv (k := a.2 + 1) (by rw [← lc_dest]; exact hl)
  rw [← lc_dest] at hcov
  obtain ⟨Q, hQ, hlQ⟩ := hcov
  have hrQ : rc a ∉ Q := by
    intro h
    have := m.pc_eq hQ h
    rw [← hPdef] at this; rw [← this] at hlQ; exact hb.2 hlQ
  have hbr : Bd Q (rev a) := ⟨by rw [rc_rev]; exact hlQ, by rw [lc_rev]; exact hrQ⟩
  have hpQ : pc S (rc (rev a)) = Q := by rw [rc_rev]; exact m.pc_eq hQ hlQ
  have hro : rev a ∈ Om S R := mem_Om.mpr ⟨by rw [dest_rev]; exact h1, by rw [rc_rev]; exact hl,
    .inr (by rw [hpQ, lc_rev]; exact hrQ)⟩
  have hlr : lc (rev a) ∉ R := by rw [lc_rev]; exact ho.r
  have oP : ∀ y ∈ outD R P, y = a := by
    intro y hy
    have := (m.once hP (by omega)).2 ⟨a, mem_filter.mpr ⟨ha, hl, rfl⟩⟩
    exact card_le_one.mp this y hy a (mem_outD hb hl h1)
  have oQ : ∀ y ∈ outD R Q, y = rev a := by
    intro y hy
    have := (m.once hQ (by omega)).2 ⟨rev a, mem_filter.mpr ⟨hro, hlr, hpQ⟩⟩
    exact card_le_one.mp this y hy (rev a) (mem_outD hbr hlr ho.dv)
  let O := (Om S R).filter fun d => pc S (rc d) = P ∨ pc S (rc d) = Q
  have hO : O = Om S R := by
    refine m.single_orbit O (filter_subset _ _) ?_ ⟨a, mem_filter.mpr ⟨ha, .inl rfl⟩⟩
    intro d hd
    obtain ⟨hd1, hd2⟩ := mem_filter.mp hd
    have hod := mem_Om.mp hd1
    refine mem_filter.mpr ⟨mem_Om.mpr (m.sg_mem hod), ?_⟩
    obtain ⟨hD, hbd⟩ := m.bd hod
    unfold sg
    split_ifs with hn
    · rw [m.pc_eq hD hbd.nxt.1]; exact hd2
    · rcases hd2 with h | h
      · rw [h] at hbd hn ⊢
        rw [oP _ (mem_outD hbd.nxt hn hod.dv)]; exact .inr hpQ
      · rw [h] at hbd hn ⊢
        rw [oQ _ (mem_outD hbd.nxt hn hod.dv), rev_rev]; exact .inl rfl
  have : S ⊆ {P, Q} := by
    intro X hX
    obtain ⟨d, hd, rfl⟩ := m.visit hX
    rw [← hO] at hd
    simpa using (mem_filter.mp hd).2
  have := (card_le_card this).trans (card_le_two)
  omega

/-! ### Decomposition of the orbit into options -/

noncomputable abbrev pd (S : Finset (Finset Cell)) (a : Dart) : Finset Cell := pc S (rc a)

noncomputable def blk (S : Finset (Finset Cell)) (o : Dart × ℕ) : List Dart := (List.range o.2).map (It (pd S o.1) o.1)

/-- the end of an option, reversed: the incoming edge of the next piece -/
noncomputable def nextIn (S : Finset (Finset Cell)) (o : Dart × ℕ) : Dart := rev (It (pd S o.1) o.1 o.2)

def Linked (S : Finset (Finset Cell)) : Dart × ℕ → List (Dart × ℕ) → Dart → Prop
  | o, [], z => nextIn S o = z
  | o, o' :: ops, z => nextIn S o = o'.1 ∧ Linked S o' ops z

structure Good (S : Finset (Finset Cell)) (R : Finset Cell) (o : Dart × ℕ) : Prop where
  om : o.1 ∈ Om S R
  pos : 1 ≤ o.2
  mid : ∀ j, 1 ≤ j → j < o.2 → lc (It (pd S o.1) o.1 j) ∈ R
  last : lc (It (pd S o.1) o.1 o.2) ∉ R

theorem MinEncl.blocks (m : MinEncl S r0 R) (z : Dart) (hz : lc z ∉ R) : ∀ (t : List Dart) (x : Dart),
    (∀ d ∈ x :: t, d ∈ Om S R) → List.IsChain (fun x y => sg S R x = y) (x :: t ++ [z]) →
    ∃ k ops, x :: t = blk S (x, k) ++ ops.flatMap (blk S) ∧ Good S R (x, k) ∧
      (∀ o ∈ ops, Good S R o ∧ lc o.1 ∉ R) ∧ Linked S (x, k) ops z := by
  intro t
  induction t with
  | nil =>
      intro x hx hc
      have hs : sg S R x = z := by simpa using hc
      have hn : lc (nxt (pd S x) x) ∉ R := by
        intro h; unfold sg at hs; rw [ite_eq_left h] at hs; rw [hs] at h; exact hz h
      refine ⟨1, [], by simp [blk, It], ⟨hx x (by simp), le_rfl, by intro j h1 h2; simp only at h2; omega, hn⟩, by simp, ?_⟩
      unfold sg at hs; rw [ite_eq_right hn] at hs; exact hs
  | cons y t ih =>
      intro x hx hc
      rw [List.cons_append, List.cons_append, List.isChain_cons_cons] at hc
      obtain ⟨hs, hc⟩ := hc
      obtain ⟨k, ops, e, hg, ho, hl⟩ := ih y (fun d hd => hx d (List.mem_cons_of_mem _ hd)) hc
      have hxo := hx x (by simp)
      obtain ⟨hP, hb⟩ := m.bd (mem_Om.mp hxo)
      by_cases hn : lc (nxt (pd S x) x) ∈ R
      · have hy : y = nxt (pd S x) x := by unfold sg at hs; rw [ite_eq_left hn] at hs; exact hs.symm
        have hp : pd S y = pd S x := by rw [hy]; exact m.pc_eq hP hb.nxt.1
        have hit : ∀ j, It (pd S x) x (j + 1) = It (pd S y) y j := fun j => by rw [It_succ', hp, ← hy]
        refine ⟨k + 1, ops, ?_, ⟨hxo, by simp, ?_, ?_⟩, ho, ?_⟩
        · have : blk S (x, k + 1) = x :: blk S (y, k) := by
            simp only [blk, List.range_succ_eq_map, List.map_cons, List.map_map]
            congr 1; refine List.map_congr_left fun j _ => ?_; exact hit j
          rw [this, e]; rfl
        · intro j h1 h2
          obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
          show lc (It (pd S x) x (j + 1)) ∈ R
          rw [hit]
          rcases Nat.eq_zero_or_pos j with rfl | h3
          · rw [It_zero, hy]; exact hn
          · exact hg.mid j h3 (by simp only at h2 ⊢; omega)
        · show lc (It (pd S x) x (k + 1)) ∉ R
          rw [hit]; exact hg.last
        · have hne : nextIn S (x, k + 1) = nextIn S (y, k) := by
            show rev (It (pd S x) x (k + 1)) = rev (It (pd S y) y k); rw [hit]
          cases ops with
          | nil => simp only [Linked] at *; rw [hne]; exact hl
          | cons o ops => simp only [Linked] at *; rw [hne]; exact hl
      · have hy : y = rev (nxt (pd S x) x) := by unfold sg at hs; rw [ite_eq_right hn] at hs; exact hs.symm
        have hly : lc y ∉ R := by rw [hy, lc_rev]; exact m.not_mem_R hP hb.nxt.1
        refine ⟨1, (y, k) :: ops, by rw [e]; simp [blk, It], ⟨hxo, le_rfl, by intro j h1 h2; simp only at h2; omega, hn⟩, ?_, ?_⟩
        · intro o ho'
          rcases List.mem_cons.mp ho' with rfl | h
          · exact ⟨hg, hly⟩
          · exact ho o h
        · exact ⟨hy.symm, hl⟩

theorem linked_sum (f : Dart → ℤ) : ∀ (ops : List (Dart × ℕ)) (o : Dart × ℕ) (z : Dart), Linked S o ops z →
    ((o :: ops).map fun o => f (nextIn S o)).sum = (ops.map fun o => f o.1).sum + f z := by
  intro ops
  induction ops with
  | nil => intro o z h; simp only [Linked] at h; simp [h]
  | cons o' ops ih =>
      intro o z h; simp only [Linked] at h
      have := ih o' z h.2
      rw [List.map_cons, List.sum_cons, this, h.1]; simp; ring

theorem mid_nextIn (o : Dart × ℕ) : mid (nextIn S o) = mid (It (pd S o.1) o.1 o.2) := mid_rev _

theorem linked_polygon : ∀ (ops : List (Dart × ℕ)) (o : Dart × ℕ) (z : Dart), Linked S o ops z →
    ((o :: ops).map fun o => optV (pd S o.1) o.1 o.2).sum = mid z - mid o.1 ∧
    area2 ((o :: ops).map fun o => optV (pd S o.1) o.1 o.2) =
      ((o :: ops).map fun o => det (mid o.1) (mid (nextIn S o))).sum + det (mid z) (mid o.1) := by
  intro ops
  induction ops with
  | nil =>
      intro o z h; simp only [Linked] at h
      constructor
      · simp [optV, ← mid_nextIn, h]
      · simp only [List.map_cons, List.map_nil, area2, List.sum_nil, List.sum_cons, det_zero_right, h]
        rw [det_swap (mid z)]; ring
  | cons o' ops ih =>
      intro o z h; simp only [Linked] at h
      obtain ⟨h1, h2⟩ := ih o' z h.2
      have hv : optV (pd S o.1) o.1 o.2 = mid o'.1 - mid o.1 := by unfold optV; rw [← mid_nextIn, h.1]
      constructor
      · rw [List.map_cons, List.sum_cons, h1, hv]; abel
      · rw [List.map_cons, area2, h2, h1, hv]; simp only [List.map_cons, List.sum_cons, h.1]
        simp only [det, Prod.fst_sub, Prod.snd_sub]; ring

/-! ### The orbit as a list -/

theorem MinEncl.exists_list (m : MinEncl S r0 R) {e0 : Dart} (h0 : e0 ∈ Om S R) :
    ∃ t : List Dart, (e0 :: t).Nodup ∧ (∀ d, d ∈ e0 :: t ↔ d ∈ Om S R) ∧
      List.IsChain (fun x y => sg S R x = y) (e0 :: t ++ [e0]) := by
  classical
  let f := sg S R
  have hin : ∀ i, f^[i] e0 ∈ Om S R := by
    intro i; induction i with
    | zero => exact h0
    | succ i ih => rw [Function.iterate_succ_apply']; exact mem_Om.mpr (m.sg_mem (mem_Om.mp ih))
  have hinj : ∀ i d, f^[i] e0 = f^[i + d] e0 → f^[d] e0 = e0 := by
    intro i; induction i with
    | zero => intro d h; simpa using h.symm
    | succ i ih =>
        intro d h
        refine ih d ?_
        rw [show i + 1 + d = (i + d) + 1 by ring, Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
        exact m.sg_inj (mem_Om.mp (hin _)) (mem_Om.mp (hin _)) h
  have hper : ∃ n, 1 ≤ n ∧ f^[n] e0 = e0 := by
    obtain ⟨a, _, b, _, hab, h⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := range ((Om S R).card + 1)) (t := Om S R) (by simp) (f := fun i => f^[i] e0) (fun i _ => hin i)
    rcases lt_or_gt_of_ne hab with h' | h'
    · exact ⟨b - a, by omega, hinj a _ (by rw [Nat.add_sub_cancel' h'.le]; exact h)⟩
    · exact ⟨a - b, by omega, hinj b _ (by rw [Nat.add_sub_cancel' h'.le]; exact h.symm)⟩
  let N := Nat.find hper
  obtain ⟨hN1, hN⟩ : 1 ≤ N ∧ f^[N] e0 = e0 := Nat.find_spec hper
  have hmin : ∀ k, 1 ≤ k → k < N → f^[k] e0 ≠ e0 := fun k h1 h2 h3 => Nat.find_min hper h2 ⟨h1, h3⟩
  obtain ⟨N', hN'⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  let l := (List.range N).map fun i => f^[i] e0
  have hl : l = e0 :: ((List.range N').map fun i => f^[i + 1] e0) := by
    simp only [l, hN', List.range_succ_eq_map, List.map_cons, List.map_map]; rfl
  refine ⟨(List.range N').map fun i => f^[i + 1] e0, ?_, ?_, ?_⟩
  · rw [← hl]
    refine List.Nodup.map_on ?_ List.nodup_range
    intro a ha b hb h
    rw [List.mem_range] at ha hb
    by_contra hne
    rcases lt_or_gt_of_ne hne with h' | h'
    · exact hmin (b - a) (by omega) (by omega) (hinj a _ (by rw [Nat.add_sub_cancel' h'.le]; exact h))
    · exact hmin (a - b) (by omega) (by omega) (hinj b _ (by rw [Nat.add_sub_cancel' h'.le]; exact h.symm))
  · rw [← hl]
    have : l.toFinset = Om S R := by
      refine m.single_orbit _ ?_ ?_ ⟨e0, by rw [hl]; simp⟩
      · intro d hd
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hd); exact hin i
      · intro d hd
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hd)
        rw [List.mem_range] at hi
        show f (f^[i] e0) ∈ _
        rw [← Function.iterate_succ_apply' f, List.mem_toFinset]
        by_cases h : i + 1 = N
        · rw [Nat.succ_eq_add_one, h, hN, hl]; simp
        · exact List.mem_map.mpr ⟨i + 1, List.mem_range.mpr (by omega), rfl⟩
    intro d; rw [← this, List.mem_toFinset]
  · rw [← hl]
    have : l ++ [e0] = (List.range (N + 1)).map fun i => f^[i] e0 := by
      rw [List.range_succ, List.map_append]; simp [l, hN]
    rw [this, List.isChain_map]
    refine (List.isChain_range _ _).mpr ?_
    intro i _; exact (Function.iterate_succ_apply' f i e0).symm

/-! ### The sums -/

theorem opt_area (P : Finset Cell) (a : Dart) (k : ℕ) (hk : 1 ≤ k) :
    det (mid a) (mid (It P a k)) + optd P a k =
      det (mid a) (dest a + dest a) + (∑ j ∈ range (k - 1), 4 * det (It P a (j + 1)).1 (dest (It P a (j + 1))))
        + det (dest (It P a (k - 1)) + dest (It P a (k - 1))) (mid (It P a k)) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  unfold optd optV
  simp only [Nat.add_sub_cancel]
  generalize mid (It P a (n + 1)) = mb
  have key : ∀ n, (∑ j ∈ range n, det (rel P a j) (rel P a (j + 1))) =
      (∑ j ∈ range n, 4 * det (It P a (j + 1)).1 (dest (It P a (j + 1)))) + det (mid a) (dest a + dest a)
        - det (mid a) (dest (It P a n) + dest (It P a n)) := by
    intro n; induction n with
    | zero => simp [It]
    | succ n ih =>
        rw [sum_range_succ, sum_range_succ, ih, It_start]
        simp only [rel, det, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add]; ring
  rw [key]
  simp only [rel, det, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add]; ring

theorem sum_list_range (g : ℕ → ℤ) (n : ℕ) : ((List.range n).map g).sum = ∑ j ∈ range n, g j := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

theorem sum_flatMap (g : Dart → ℤ) (ops : List (Dart × ℕ)) :
    ((ops.flatMap (blk S)).map g).sum = (ops.map fun o => ∑ j ∈ range o.2, g (It (pd S o.1) o.1 j)).sum := by
  induction ops with
  | nil => rfl
  | cons o ops ih =>
      rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]
      congr 1
      simp only [blk, List.map_map]
      exact sum_list_range _ _

/-- the start of the dart with the cell `(0,0)` on its left -/
def off (h : Fin 4) : Cell := match h with
  | 0 => (0, 0)
  | 1 => (1, 0)
  | 2 => (1, 1)
  | 3 => (0, 1)
def ldart (c : Cell) (h : Fin 4) : Dart := (c + off h, h)
theorem lc_ldart (c : Cell) (h : Fin 4) : lc (ldart c h) = c := by
  obtain ⟨x, y⟩ := c; fin_cases h <;> simp [lc, ldart, off, quad]
theorem ldart_lc (d : Dart) : ldart (lc d) d.2 = d := by
  obtain ⟨⟨x, y⟩, h⟩ := d; fin_cases h <;> simp [lc, ldart, off, quad]

/-- **Green's formula** -/
theorem green (R : Finset Cell) (O : Finset Dart) (hO : ∀ d, d ∈ O ↔ lc d ∈ R ∧ rc d ∉ R) :
    ∑ d ∈ O, det d.1 (dest d) = 2 * R.card := by
  classical
  let A : Finset Dart := (R ×ˢ univ).image fun e : Cell × Fin 4 => ldart e.1 e.2
  have memA : ∀ d, d ∈ A ↔ lc d ∈ R := by
    intro d; simp only [A, mem_image, mem_product, mem_univ, and_true]
    exact ⟨by rintro ⟨e, he, rfl⟩; rw [lc_ldart]; exact he, fun h => ⟨(lc d, d.2), h, ldart_lc d⟩⟩
  have h1 : ∑ d ∈ A, det d.1 (dest d) = 2 * R.card := by
    rw [Finset.sum_image]
    · rw [Finset.sum_product]
      have : ∀ c : Cell, ∑ h : Fin 4, det (ldart c h).1 (dest (ldart c h)) = 2 := by
        rintro ⟨x, y⟩; rw [Fin.sum_univ_four]; simp [ldart, off, dest, dir, det]; ring
      simp only [this, Finset.sum_const]; simp; ring
    · rintro ⟨c, h⟩ _ ⟨c', h'⟩ _ e
      have e1 : h = h' := congrArg Prod.snd e
      have e2 := congrArg lc e
      simp only [lc_ldart] at e2; rw [e1, e2]
  have h2 : ∑ d ∈ A.filter (fun d => rc d ∈ R), det d.1 (dest d) = 0 := by
    refine Finset.sum_involution (fun d _ => rev d) ?_ ?_ ?_ ?_
    · intro d _; rw [dest_rev]; show det d.1 (dest d) + det (dest d) d.1 = 0; rw [det_swap]; ring
    · intro d _ _ h
      have := congrArg Prod.snd h
      change d.2 + 2 = d.2 at this
      generalize d.2 = k at this; revert k; decide
    · intro d hd
      rw [mem_filter, memA] at *; rw [lc_rev, rc_rev]; exact ⟨hd.2, hd.1⟩
    · intro d _; exact rev_rev d
  have h3 : O = A.filter fun d => ¬ rc d ∈ R := by ext d; rw [hO, mem_filter, memA]
  rw [h3, ← h1, ← Finset.sum_filter_add_sum_filter_not A (fun d => rc d ∈ R), h2, zero_add]

/-- labels: 0 for the region, other numbers for pieces -/
theorem exists_labels {α : Type} [DecidableEq α] (f : Fin 4 → Option α) :
    ∃ a : Fin 4 → Fin 5, (∀ k, a k = 0 ↔ f k = none) ∧ ∀ j k, a j = a k ↔ f j = f k := by
  have hne : ∀ k, (univ.filter fun j => f j = f k).Nonempty := fun k => ⟨k, by simp⟩
  let g : Fin 4 → Fin 4 := fun k => (univ.filter fun j => f j = f k).min' (hne k)
  have hg : ∀ k, f (g k) = f k := fun k => (mem_filter.mp (min'_mem _ (hne k))).2
  have hg2 : ∀ j k, f j = f k → g j = g k := fun j k h => by simp only [g, h]
  refine ⟨fun k => if f k = none then 0 else (g k).succ, fun k => ?_, fun j k => ?_⟩
  · beta_reduce; split_ifs with h <;> simp [h, Fin.succ_ne_zero]
  · beta_reduce; constructor
    · split_ifs with h1 h2 h2
      · intro _; rw [h1, h2]
      · intro h; exact absurd h.symm (Fin.succ_ne_zero _)
      · intro h; exact absurd h (Fin.succ_ne_zero _)
      · intro h; rw [← hg j, ← hg k, Fin.succ_injective _ h]
    · intro h; simp only [h, hg2 j k h]

def lnd (a : Fin 4 → Fin 5) (h : Fin 4) : Fin 4 := if a (h + 3) ≠ a (h + 2) then h + 3 else if a h ≠ a (h + 2) then h else h + 1
def ltn (a : Fin 4 → Fin 5) (h : Fin 4) : ℤ := if a (h + 3) ≠ a (h + 2) then -1 else if a h ≠ a (h + 2) then 0 else 1
def lval (a : Fin 4 → Fin 5) (h : Fin 4) : ℤ :=
  if a (h + 2) ≠ 0 ∧ (a (h + 1) = 0 ∨ a (h + 1) ≠ a (h + 2)) then ltn a h + (if a (lnd a h) = 0 then 0 else 2) else 0

theorem turn_identity' : ∀ a0 a1 a2 a3 : Fin 5, (a0 = 0 ∨ a1 = 0 ∨ a2 = 0 ∨ a3 = 0) →
    lval ![a0, a1, a2, a3] 0 + lval ![a0, a1, a2, a3] 1 + lval ![a0, a1, a2, a3] 2 + lval ![a0, a1, a2, a3] 3 =
      corner (a0 = 0) (a1 = 0) (a2 = 0) (a3 = 0) true := by decide +kernel

theorem turn_identity (a : Fin 4 → Fin 5) (h : ∃ k, a k = 0) :
    ∑ h, lval a h = corner (a 0 = 0) (a 1 = 0) (a 2 = 0) (a 3 = 0) true := by
  have e : a = ![a 0, a 1, a 2, a 3] := by ext k; fin_cases k <;> rfl
  rw [Fin.sum_univ_four]
  conv_lhs => rw [e]
  apply turn_identity'
  obtain ⟨k, hk⟩ := h; fin_cases k
  · exact .inl hk
  · exact .inr (.inl hk)
  · exact .inr (.inr (.inl hk))
  · exact .inr (.inr (.inr hk))

/-- turning of the walk: turns inside the pieces, and a half turn at every change of the piece -/
theorem MinEncl.turning (m : MinEncl S r0 R) :
    ∑ d ∈ Om S R, (tn (pd S d) d + if lc d ∈ R then 0 else 2) = 4 := by
  classical
  have hinj : Set.InjOn (sg S R) (Om S R) := fun a ha b hb h => m.sg_inj (mem_Om.mp ha) (mem_Om.mp hb) h
  have himg : (Om S R).image (sg S R) = Om S R :=
    Finset.eq_of_subset_of_card_le (by intro x hx; obtain ⟨a, ha, rfl⟩ := mem_image.mp hx; exact mem_Om.mpr (m.sg_mem (mem_Om.mp ha)))
      (by rw [card_image_of_injOn hinj])
  have h1 : ∑ d ∈ Om S R, (if lc d ∈ R then (0 : ℤ) else 2) = ∑ d ∈ Om S R, if lc (sg S R d) ∈ R then 0 else 2 := by
    conv_lhs => rw [← himg]
    rw [Finset.sum_image hinj]
  rw [Finset.sum_add_distrib, h1, ← Finset.sum_add_distrib, ← m.T_R, T]
  -- group by the end point
  rw [← Finset.sum_fiberwise_of_maps_to (g := dest) (t := verts R) (fun d hd => (mem_Om.mp hd).dv)]
  refine Finset.sum_congr rfl fun v hv => ?_
  let dv : Fin 4 → Dart := fun h => (v - dir h, h)
  have hdv : ∀ h, dest (dv h) = v := fun h => by simp [dv, dest]
  have e1 : ∑ d ∈ Om S R with dest d = v, (tn (pd S d) d + if lc (sg S R d) ∈ R then (0 : ℤ) else 2) =
      ∑ h, if dv h ∈ Om S R then (tn (pd S (dv h)) (dv h) + if lc (sg S R (dv h)) ∈ R then (0 : ℤ) else 2) else 0 := by
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_nbij dv ?_ ?_ ?_ ?_
    · intro h hh; exact mem_filter.mpr ⟨(mem_filter.mp hh).2, hdv h⟩
    · intro h _ h' _ e; exact congrArg Prod.snd e
    · intro d hd
      obtain ⟨hd1, hd2⟩ := mem_filter.mp (mem_coe.mp hd)
      have : dv d.2 = d := dart_ext (by rw [hdv, hd2]) rfl
      exact ⟨d.2, mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, by rw [this]; exact hd1⟩), this⟩
    · intro h _; rfl
  rw [e1]
  obtain ⟨a, ha0, ha⟩ := exists_labels (fun k => if quad v k ∈ R then none else some (pc S (quad v k)))
  have ha0 : ∀ k, a k = 0 ↔ quad v k ∈ R := by intro k; rw [ha0]; split_ifs with h <;> simp [h]
  have ha : ∀ j k, quad v k ∉ R → (a j = a k ↔ quad v j ∈ pc S (quad v k)) := by
    intro j k hk
    obtain ⟨hK, hkK⟩ := m.pc_mem hv hk
    rw [ha, ite_eq_right hk]
    by_cases hj : quad v j ∈ R
    · simp only [hj, ite_true, reduceCtorEq, false_iff]; exact fun h => m.not_mem_R hK h hj
    · simp only [hj, ite_false, Option.some.injEq]
      obtain ⟨hJ, hjJ⟩ := m.pc_mem hv hj
      exact ⟨fun h => h ▸ hjJ, fun h => m.pc_eq hK h⟩
  have hct : ct R (fun _ => true) v = corner (a 0 = 0) (a 1 = 0) (a 2 = 0) (a 3 = 0) true := by simp only [ct, ha0]
  rw [hct, ← turn_identity a (by obtain ⟨k, hk⟩ := mem_verts.mp hv; exact ⟨k, (ha0 k).mpr hk⟩)]
  refine Finset.sum_congr rfl fun h _ => ?_
  have hr : rc (dv h) = quad v (h + 2) := by rw [rc_dest, hdv]
  have hl : lc (dv h) = quad v (h + 1) := by rw [lc_dest, hdv]
  by_cases hR : quad v (h + 2) ∈ R
  · have : dv h ∉ Om S R := fun h' => (mem_Om.mp h').r (by rw [hr]; exact hR)
    rw [ite_eq_right this]; unfold lval; rw [ite_eq_right]; exact fun h' => h'.1 ((ha0 _).mpr hR)
  have hom : dv h ∈ Om S R ↔ (a (h + 2) ≠ 0 ∧ (a (h + 1) = 0 ∨ a (h + 1) ≠ a (h + 2))) := by
    rw [mem_Om, ne_eq, ne_eq, ha0, ha0, ha _ _ hR]
    constructor
    · intro h'; have := h'.l; rw [hl, hr] at this; exact ⟨hR, this⟩
    · intro h'; exact ⟨by rw [hdv]; exact hv, by rw [hr]; exact hR, by rw [hl, hr]; exact h'.2⟩
  unfold lval
  by_cases hd : dv h ∈ Om S R
  · rw [ite_eq_left hd, ite_eq_left (hom.mp hd)]
    have hnd : nd (pd S (dv h)) v h = lnd a h := by
      unfold nd lnd; rw [show pd S (dv h) = pc S (quad v (h + 2)) by rw [← hr]]
      simp only [ne_eq, ha _ _ hR]
    have ht : tn (pd S (dv h)) (dv h) = ltn a h := by
      unfold tn ltn; rw [hdv, show pd S (dv h) = pc S (quad v (h + 2)) by rw [← hr]]
      simp only [ne_eq, ha _ _ hR]; rfl
    have hln : lc (nxt (pd S (dv h)) (dv h)) = quad v (lnd a h) := by
      rw [← hnd]; unfold nxt lc; rw [hdv]
    rw [ht]; congr 1
    obtain ⟨hP, hb⟩ := m.bd (mem_Om.mp hd)
    by_cases hq : quad v (lnd a h) ∈ R
    · have : lc (sg S R (dv h)) ∈ R := by unfold sg; rw [ite_eq_left (by rw [hln]; exact hq), hln]; exact hq
      rw [ite_eq_left this, ite_eq_left ((ha0 _).mpr hq)]
    · have : lc (sg S R (dv h)) ∉ R := by
        unfold sg; rw [ite_eq_right (by rw [hln]; exact hq), lc_rev]; exact m.not_mem_R hP hb.nxt.1
      rw [ite_eq_right this, ite_eq_right (fun h => hq ((ha0 _).mp h))]
  · rw [ite_eq_right hd, ite_eq_right (fun h' => hd (hom.mpr h'))]

/-! ### Small cases -/

theorem small_region {F : Finset (Finset Cell)} {n : ℕ} (hn : ∀ Q ∈ F, Q.card = n) (h : IsRegion F R) (hF : F.card ≤ 2) :
    R.card ≤ 4 * n ^ 2 := by
  classical
  have hc : (cover F).card ≤ 2 * n :=
    (card_biUnion_le.trans (Finset.sum_le_card_nsmul _ _ n fun Q hQ => (hn Q hQ).le)).trans
      (by simpa using Nat.mul_le_mul_right n hF)
  have hx : (R.image Prod.fst).card ≤ 2 * n := by
    refine le_trans (card_le_card_of_surjOn Prod.fst ?_) hc
    intro x hx
    obtain ⟨c, hcR, rfl⟩ := mem_image.mp (mem_coe.mp hx)
    obtain ⟨b, hb, hmin⟩ := (R.filter fun e => e.1 = c.1).exists_min_image Prod.snd ⟨c, by simp [hcR]⟩
    obtain ⟨hbR, hb1⟩ := mem_filter.mp hb
    refine ⟨(b.1, b.2 - 1), ?_, hb1⟩
    by_contra hcon
    have := h.maximal b hbR (b.1, b.2 - 1) (adj8_of_adj4 (by rw [adj4_iff]; simp)) (by simpa using hcon)
    have := hmin _ (mem_filter.mpr ⟨this, hb1⟩); simp at this
  have hy : (R.image Prod.snd).card ≤ 2 * n := by
    refine le_trans (card_le_card_of_surjOn Prod.snd ?_) hc
    intro x hx
    obtain ⟨c, hcR, rfl⟩ := mem_image.mp (mem_coe.mp hx)
    obtain ⟨b, hb, hmin⟩ := (R.filter fun e => e.2 = c.2).exists_min_image Prod.fst ⟨c, by simp [hcR]⟩
    obtain ⟨hbR, hb1⟩ := mem_filter.mp hb
    refine ⟨(b.1 - 1, b.2), ?_, hb1⟩
    by_contra hcon
    have := h.maximal b hbR (b.1 - 1, b.2) (adj8_of_adj4 (by rw [adj4_iff]; simp)) (by simpa using hcon)
    have := hmin _ (mem_filter.mpr ⟨this, hb1⟩); simp at this
  have : R ⊆ R.image Prod.fst ×ˢ R.image Prod.snd := fun c hc =>
    mem_product.mpr ⟨mem_image_of_mem _ hc, mem_image_of_mem _ hc⟩
  calc R.card ≤ _ := card_le_card this
    _ = _ := card_product _ _
    _ ≤ (2 * n) * (2 * n) := Nat.mul_le_mul hx hy
    _ = 4 * n ^ 2 := by ring

/-- **Lemma 2 of the paper (from fences to vectors).** -/
theorem model {F : Finset (Finset Cell)} {n : ℕ} (hconn : ∀ Q ∈ F, Connected Adj4 Q)
    (hdisj : ∀ P ∈ F, ∀ Q ∈ F, P ≠ Q → Disjoint P Q) (hn : ∀ Q ∈ F, Q.card = n)
    {R0 : Finset Cell} (hR0 : IsRegion F R0) (hbig : 4 * n ^ 2 < R0.card) :
    ∃ l : List (Finset Cell × Dart × ℕ), (l.map fun x => x.1).Nodup ∧ (∀ x ∈ l, x.1 ∈ F ∧ IsOpt x.1 x.2.1 x.2.2) ∧
      (l.map fun x => optV x.1 x.2.1 x.2.2).sum = 0 ∧ (l.map fun x => optD x.1 x.2.1 x.2.2).sum = 4 ∧
      (l.map fun x => optB x.1 x.2.1 x.2.2).sum = 0 ∧
      8 * (R0.card : ℤ) ≤ area2 (l.map fun x => optV x.1 x.2.1 x.2.2) + (l.map fun x => optd x.1 x.2.1 x.2.2).sum := by
  classical
  obtain ⟨r0, hr0⟩ := hR0.connected.1
  -- a smallest enclosing set of pieces
  obtain ⟨S, hS, hSmin⟩ := (F.powerset.filter fun S => Encl S r0).exists_min_image card
    ⟨F, mem_filter.mpr ⟨by simp, R0, hR0, hr0⟩⟩
  obtain ⟨hSF, R, hR, hrR⟩ := mem_filter.mp hS
  rw [mem_powerset] at hSF
  have m : MinEncl S r0 R := by
    refine ⟨fun Q hQ => hconn Q (hSF hQ), fun P hP Q hQ => hdisj P (hSF hP) Q (hSF hQ), hR, hrR, fun S' hS' he => ?_⟩
    exact Finset.eq_of_subset_of_card_le hS' (hSmin S' (mem_filter.mpr ⟨mem_powerset.mpr (hS'.trans hSF), he⟩))
  have hsub : R0 ⊆ R := by
    intro c hc
    have := hR0.connected.2 r0 hr0 c hc
    clear hc
    induction this with
    | refl => exact hrR
    | tail _ hs ih =>
        refine hR.maximal _ ih _ hs.2.2 fun h => hR0.free _ hs.2.1 ?_
        obtain ⟨Q, hQ, h⟩ := mem_cover.mp h; exact mem_cover.mpr ⟨Q, hSF hQ, h⟩
  have hcard : R0.card ≤ R.card := card_le_card hsub
  have hS3 : 3 ≤ S.card := by
    by_contra h
    have := small_region (fun Q hQ => hn Q (hSF hQ)) hR (by omega); omega
  -- an entering dart
  obtain ⟨e0, he0, hl0⟩ : ∃ e ∈ Om S R, lc e ∉ R := by
    by_contra hcon; push Not at hcon
    obtain ⟨P, hP⟩ : S.Nonempty := card_pos.mp (by omega)
    obtain ⟨d0, hd0, hp0⟩ := m.visit hP
    have := m.single_orbit ((Om S R).filter fun d => pc S (rc d) = P) (filter_subset _ _) (by
      intro d hd
      obtain ⟨hd1, hd2⟩ := mem_filter.mp hd
      have hs := mem_Om.mpr (m.sg_mem (mem_Om.mp hd1))
      refine mem_filter.mpr ⟨hs, ?_⟩
      obtain ⟨hD, hb⟩ := m.bd (mem_Om.mp hd1)
      have := hcon _ hs
      unfold sg at this ⊢
      split_ifs at this ⊢ with h
      · rw [m.pc_eq hD hb.nxt.1]; exact hd2
      · rw [lc_rev] at this; exact absurd this (m.not_mem_R hD hb.nxt.1)) ⟨d0, mem_filter.mpr ⟨hd0, hp0⟩⟩
    have : S ⊆ {P} := by
      intro X hX
      obtain ⟨d, hd, rfl⟩ := m.visit hX
      rw [← this] at hd; simpa using (mem_filter.mp hd).2
    have := card_le_card this; simp at this; omega
  obtain ⟨t, hnd, hmem, hchain⟩ := m.exists_list he0
  obtain ⟨k0, ops, hdec, hg0, hgs, hlink⟩ := m.blocks e0 hl0 t e0 (fun d hd => (hmem d).mp hd) hchain
  let os : List (Dart × ℕ) := (e0, k0) :: ops
  have hos : ∀ o ∈ os, Good S R o ∧ lc o.1 ∉ R := by
    intro o ho; rcases List.mem_cons.mp ho with rfl | h
    exacts [⟨hg0, hl0⟩, hgs o h]
  have hflat : e0 :: t = os.flatMap (blk S) := by rw [hdec]; rfl
  have hbd : ∀ o ∈ os, pd S o.1 ∈ S ∧ Bd (pd S o.1) o.1 := fun o ho => m.bd (mem_Om.mp (hos o ho).1.om)
  have hsum : ∀ g : Dart → ℤ, ∑ d ∈ Om S R, g d = (os.map fun o => ∑ j ∈ range o.2, g (It (pd S o.1) o.1 j)).sum := by
    intro g
    rw [← sum_flatMap, ← hflat, ← List.sum_toFinset g hnd]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext d; rw [List.mem_toFinset, hmem]
  have hpd : ∀ o ∈ os, ∀ j, pd S (It (pd S o.1) o.1 j) = pd S o.1 := fun o ho j =>
    m.pc_eq (hbd o ho).1 ((hbd o ho).2.It j).1
  have hlast : ∀ o ∈ os, It (pd S o.1) o.1 (o.2 - 1) ∈ Om S R := by
    intro o ho
    rw [← hmem, hflat, List.mem_flatMap]
    exact ⟨o, ho, List.mem_map.mpr ⟨o.2 - 1, by have := (hos o ho).1.pos; rw [List.mem_range]; omega, rfl⟩⟩
  have hend : ∀ o ∈ os, (It (pd S o.1) o.1 o.2).1 = dest (It (pd S o.1) o.1 (o.2 - 1)) := by
    intro o ho
    have := (hos o ho).1.pos
    rw [← It_start, Nat.sub_add_cancel this]
  have hnext : ∀ o ∈ os, dest (nextIn S o) = dest (It (pd S o.1) o.1 (o.2 - 1)) := by
    intro o ho; unfold nextIn; rw [dest_rev, hend o ho]
  -- the options are the sums over the blocks
  have hfirst : ∀ o ∈ os, ∀ (f g : Dart → ℤ), ∑ j ∈ range o.2, (if lc (It (pd S o.1) o.1 j) ∈ R then f (It (pd S o.1) o.1 j)
      else g (It (pd S o.1) o.1 j)) = g o.1 + ∑ j ∈ range (o.2 - 1), f (It (pd S o.1) o.1 (j + 1)) := by
    intro o ho f g
    obtain ⟨hg, hl⟩ := hos o ho
    obtain ⟨n, hn⟩ : ∃ n, o.2 = n + 1 := ⟨o.2 - 1, by have := hg.pos; omega⟩
    rw [hn, sum_range_succ', It_zero, ite_eq_right hl, Nat.add_sub_cancel, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [ite_eq_left (hg.mid (j + 1) (by omega) (by rw [mem_range] at hj; omega))]
  refine ⟨os.map fun o => (pd S o.1, o.1, o.2), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- different pieces
    rw [List.map_map]
    have h1 : (os.map Prod.fst).Nodup := by
      have : (os.map Prod.fst).Sublist (e0 :: t) := by
        rw [hflat]
        have : ∀ os' : List (Dart × ℕ), (∀ o ∈ os', 1 ≤ o.2) → (os'.map Prod.fst).Sublist (os'.flatMap (blk S)) := by
          intro os'; induction os' with
          | nil => intro _; simp
          | cons o os' ih =>
              intro h
              rw [List.map_cons, List.flatMap_cons]
              have h2 : [o.1].Sublist (blk S o) := by
                rw [List.singleton_sublist]
                exact List.mem_map.mpr ⟨0, List.mem_range.mpr (h o (by simp)), rfl⟩
              exact h2.append (ih fun o' ho' => h o' (List.mem_cons_of_mem _ ho'))
        exact this os fun o ho => (hos o ho).1.pos
      exact hnd.sublist this
    have h2 : (os.map Prod.fst).map (pd S) = os.map ((fun x : Finset Cell × Dart × ℕ => x.1) ∘ fun o => (pd S o.1, o.1, o.2)) := by
      rw [List.map_map]; rfl
    rw [← h2]
    refine List.Nodup.map_on ?_ h1
    intro x hx y hy hxy
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hx
    obtain ⟨o', ho', rfl⟩ := List.mem_map.mp hy
    exact card_le_one.mp (m.once (hbd o ho).1 (by omega)).1 _ (mem_filter.mpr ⟨(hos o ho).1.om, (hos o ho).2, rfl⟩) _
      (mem_filter.mpr ⟨(hos o' ho').1.om, (hos o' ho').2, hxy.symm⟩)
  · intro x hx
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hx
    obtain ⟨hg, hl⟩ := hos o ho
    refine ⟨hSF (hbd o ho).1, (hbd o ho).2, hg.pos, fun j h1 h2 h => ?_⟩
    simp only at h h2
    rcases Nat.lt_or_ge j o.2 with h3 | h3
    · exact hl (h ▸ hg.mid j h1 h3)
    · obtain rfl : j = o.2 := by omega
      refine m.not_back hS3 hg.om hl ?_
      rw [← h, hend o ho]; exact (mem_Om.mp (hlast o ho)).dv
  · rw [List.map_map]
    exact (linked_polygon ops (e0, k0) e0 hlink).1.trans (sub_self _)
  · rw [List.map_map, ← m.turning, hsum]
    refine congrArg List.sum (List.map_congr_left fun o ho => ?_)
    show optD _ _ _ = _
    rw [Finset.sum_add_distrib, hfirst o ho (fun _ => 0) (fun _ => 2)]
    unfold optD
    rw [Finset.sum_const_zero, add_zero, add_comm]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [hpd o ho]
  · rw [List.map_map]
    have h1 := linked_sum (fun d => (dest d).1 + (dest d).2) ops (e0, k0) e0 hlink
    have h2 : (os.map fun o => (dest (nextIn S o)).1 + (dest (nextIn S o)).2).sum = (os.map fun o => (dest o.1).1 + (dest o.1).2).sum := by
      rw [h1]; simp only [os, List.map_cons, List.sum_cons]; ring
    have h3 : (os.map ((fun x : Finset Cell × Dart × ℕ => optB x.1 x.2.1 x.2.2) ∘ fun o => (pd S o.1, o.1, o.2))) =
        os.map fun o => ((dest (nextIn S o)).1 + (dest (nextIn S o)).2) - ((dest o.1).1 + (dest o.1).2) := by
      refine List.map_congr_left fun o ho => ?_
      show optB _ _ _ = _
      unfold optB; rw [hnext o ho]
    rw [h3]
    have h4 : ∀ (L : List (Dart × ℕ)) (f g : Dart × ℕ → ℤ), (L.map fun o => f o - g o).sum = (L.map f).sum - (L.map g).sum := by
      intro L f g; induction L with
      | nil => rfl
      | cons o L ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    rw [h4, h2, sub_self]
  · rw [List.map_map, List.map_map]
    have hpoly := (linked_polygon ops (e0, k0) e0 hlink).2
    rw [det_self, add_zero] at hpoly
    have harea : ∑ d ∈ Om S R, (if lc d ∈ R then 4 * det d.1 (dest d) else 0) = 8 * R.card := by
      rw [← Finset.sum_filter, ← Finset.mul_sum, green R]
      · ring
      · intro d; rw [mem_filter, mem_Om]
        exact ⟨fun h => ⟨h.2, h.1.r⟩, fun h => ⟨⟨mem_verts.mpr ⟨_, by rw [← lc_dest]; exact h.1⟩, h.2, .inl h.1⟩, h.1⟩⟩
    have h1 := linked_sum (fun a => det (dest a + dest a) (mid a)) ops (e0, k0) e0 hlink
    have key : (os.map fun o => det (mid o.1) (mid (nextIn S o))).sum + (os.map fun o => optd (pd S o.1) o.1 o.2).sum = 8 * R.card := by
      rw [← harea, hsum, ← List.sum_map_add]
      have e : ∀ o ∈ os, det (mid o.1) (mid (nextIn S o)) + optd (pd S o.1) o.1 o.2 =
          (∑ j ∈ range o.2, (if lc (It (pd S o.1) o.1 j) ∈ R then 4 * det (It (pd S o.1) o.1 j).1 (dest (It (pd S o.1) o.1 j)) else 0))
          + (det (dest (nextIn S o) + dest (nextIn S o)) (mid (nextIn S o)) - det (dest o.1 + dest o.1) (mid o.1)) := by
        intro o ho
        rw [hfirst o ho (fun d => 4 * det d.1 (dest d)) (fun _ => 0), mid_nextIn, opt_area _ _ _ (hos o ho).1.pos, hnext o ho,
          det_swap (mid o.1)]; ring
      rw [List.map_congr_left e, List.sum_map_add]
      have h4 : ∀ (L : List (Dart × ℕ)) (f g : Dart × ℕ → ℤ), (L.map fun o => f o - g o).sum = (L.map f).sum - (L.map g).sum := by
        intro L f g; induction L with
        | nil => rfl
        | cons o L ih => simp only [List.map_cons, List.sum_cons, ih]; ring
      rw [h4, h1]; simp only [os, List.map_cons, List.sum_cons]; ring
    have : (8 * R0.card : ℤ) ≤ 8 * R.card := by exact_mod_cast Nat.mul_le_mul_left 8 hcard
    refine this.trans (le_of_eq ?_)
    rw [← key, ← hpoly]; rfl

end Fences

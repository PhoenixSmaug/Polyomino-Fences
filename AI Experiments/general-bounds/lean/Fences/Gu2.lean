import Fences.Gu1

/-! # Enumeration of the fixed polyominoes, in a form that the kernel can evaluate

A cell `(x,y)` has the code `32 y + x + 16`; sets of cells are bit masks. The recursion decides for one neighbouring cell after the other whether it belongs to
the polyomino. -/

namespace Fences.GU
open Finset

/-- the cell with code `m` -/
def dc (m : ℕ) : Cell := (((m % 32 : ℕ) : ℤ) - 16, ((m / 32 : ℕ) : ℤ))
/-- the code of a cell -/
def cd (c : Cell) : ℕ := (32 * c.2 + c.1 + 16).toNat

theorem cd_dc (m : ℕ) : cd (dc m) = m := by unfold cd dc; simp only; omega
theorem dc_inj : Function.Injective dc := fun a b h => by rw [← cd_dc a, h, cd_dc]
theorem dc_cd {c : Cell} (h1 : 0 ≤ c.2) (h2 : -16 ≤ c.1) (h3 : c.1 < 16) : dc (cd c) = c := by
  obtain ⟨x, y⟩ := c; unfold cd dc; simp only at *; ext <;> simp only <;> omega
theorem low_dc {m : ℕ} : Low (dc m) ↔ 16 ≤ m := by unfold Low dc; simp only; omega

/-! ### The recursion -/

section
variable {α : Type}

/-- add the code `c` to the list `U` and to the mask `s`, if it is new -/
def nb (s c : ℕ) (U : List ℕ) (k : List ℕ → ℕ → ℕ) : ℕ :=
  cond (Nat.beq (Nat.land (Nat.shiftRight s c) 1) 0) (k (c :: U) (Nat.lor s (Nat.shiftLeft 1 c))) (k U s)
/-- add the four neighbours of `u` -/
def push (u : ℕ) (U : List ℕ) (s : ℕ) (k : List ℕ → ℕ → ℕ) : ℕ :=
  nb s (Nat.add u 1) U fun U s => nb s (Nat.sub u 1) U fun U s => nb s (Nat.add u 32) U fun U s => nb s (Nat.sub u 32) U k

/-- `run base upd k U s x`: `k + 1` cells are to be added; `U`: cells that can be added, `s`: cells already looked at, `x`: data of the present cells -/
noncomputable def run (base : List ℕ → α → ℕ) (upd : α → ℕ → α) (k : ℕ) : List ℕ → ℕ → α → ℕ :=
  Nat.rec (fun U _ x => base U x)
    (fun _ f U => List.rec (fun _ _ => 0) (fun u U ih s x => Nat.add (push u U s fun U' s' => f U' s' (upd x u)) (ih s x)) U) k

variable {base : List ℕ → α → ℕ} {upd : α → ℕ → α}
theorem run_zero (U : List ℕ) (s : ℕ) (x : α) : run base upd 0 U s x = base U x := rfl
theorem run_nil (k s : ℕ) (x : α) : run base upd (k + 1) [] s x = 0 := rfl
theorem run_cons (k u : ℕ) (U : List ℕ) (s : ℕ) (x : α) :
    run base upd (k + 1) (u :: U) s x = push u U s (fun U' s' => run base upd k U' s' (upd x u)) + run base upd (k + 1) U s x := rfl

theorem bit_eq (s c : ℕ) : Nat.beq (Nat.land (Nat.shiftRight s c) 1) 0 = !s.testBit c := by
  have h : Nat.land (Nat.shiftRight s c) 1 = (s >>> c) % 2 := Nat.and_one_is_mod _
  rw [h, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  rcases Nat.mod_two_eq_zero_or_one (s / 2 ^ c) with h | h <;> rw [h] <;> rfl

/-- `(U', s')` arises from `(U, s)` by adding the codes in `N` -/
structure Ext (s : ℕ) (U : List ℕ) (N : List ℕ) (s' : ℕ) (U' : List ℕ) : Prop where
  bit : ∀ m, s'.testBit m = true ↔ s.testBit m = true ∨ m ∈ N
  mem : ∀ m, m ∈ U' ↔ m ∈ U ∨ (m ∈ N ∧ ¬ s.testBit m = true)
  nodup : U'.Nodup

theorem nb_ext {s0 : ℕ} {U0 : List ℕ} {N : List ℕ} {s : ℕ} {U : List ℕ} (h : Ext s0 U0 N s U) (hU : ∀ u ∈ U0, s0.testBit u = true) (c : ℕ) (k : List ℕ → ℕ → ℕ) :
    ∃ U' s', Ext s0 U0 (c :: N) s' U' ∧ nb s c U k = k U' s' := by
  unfold nb; rw [bit_eq]
  by_cases hc : s.testBit c = true
  · refine ⟨U, s, ⟨fun m => ?_, fun m => ?_, h.nodup⟩, by rw [hc]; rfl⟩
    · rw [h.bit, List.mem_cons]; constructor
      · tauto
      · rintro (h1 | rfl | h1)
        exacts [.inl h1, (h.bit _).mp hc, .inr h1]
    · rw [h.mem, List.mem_cons]; constructor
      · tauto
      · rintro (h1 | ⟨rfl | h1, h2⟩)
        exacts [.inl h1, .inr ⟨((h.bit _).mp hc).resolve_left h2, h2⟩, .inr ⟨h1, h2⟩]
  · have hb : ∀ m, (Nat.lor s (Nat.shiftLeft 1 c)).testBit m = true ↔ s.testBit m = true ∨ m = c := fun m => by
      have : Nat.lor s (Nat.shiftLeft 1 c) = s ||| 2 ^ c := by
        rw [← Nat.one_shiftLeft]; rfl
      rw [this, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq, eq_comm (a := c)]
    refine ⟨c :: U, _, ⟨fun m => ?_, fun m => ?_, ?_⟩, by rw [Bool.not_eq_true] at hc; rw [hc]; rfl⟩
    · rw [hb, h.bit, List.mem_cons]; tauto
    · have := h.bit c
      rw [List.mem_cons, h.mem, List.mem_cons]; constructor
      · rintro (rfl | h1 | h1)
        exacts [.inr ⟨.inl rfl, fun h => hc (this.mpr (.inl h))⟩, .inl h1, .inr ⟨.inr h1.1, h1.2⟩]
      · tauto
    · refine List.nodup_cons.mpr ⟨fun hm => hc ((h.bit c).mpr ?_), h.nodup⟩
      rcases (h.mem c).mp hm with h1 | h1
      exacts [.inl (hU c h1), .inr h1.1]

theorem push_ext {s : ℕ} {U : List ℕ} (hU : ∀ u ∈ U, s.testBit u = true) (hd : U.Nodup) (u : ℕ) :
    ∃ U' s', Ext s U [u - 32, u + 32, u - 1, u + 1] s' U' ∧ ∀ k, push u U s k = k U' s' := by
  -- the result does not depend on `k`: use the pair for all `k` at once
  have h0 : Ext s U [] s U := ⟨by simp, by simp, hd⟩
  have key : ∀ {N : List ℕ} {s1 : ℕ} {U1 : List ℕ} (_ : Ext s U N s1 U1) (c : ℕ), ∃ U' s', Ext s U (c :: N) s' U' ∧ ∀ k, nb s1 c U1 k = k U' s' := by
    intro N s1 U1 h c
    by_cases hc : Nat.beq (Nat.land (Nat.shiftRight s1 c) 1) 0 = true
    · obtain ⟨U', s', h1, _⟩ := nb_ext h hU c fun _ _ => 0
      refine ⟨c :: U1, Nat.lor s1 (Nat.shiftLeft 1 c), ?_, fun k => by unfold nb; rw [hc]; rfl⟩
      obtain ⟨V, t, h3, h4⟩ := nb_ext h hU c fun V t => Nat.pair (Encodable.encode V) t
      unfold nb at h4; rw [hc, cond_true] at h4
      obtain ⟨e1, e2⟩ := Nat.pair_eq_pair.mp h4
      rw [Encodable.encode_injective e1, e2]; exact h3
    · rw [Bool.not_eq_true] at hc
      refine ⟨U1, s1, ?_, fun k => by unfold nb; rw [hc]; rfl⟩
      obtain ⟨V, t, h3, h4⟩ := nb_ext h hU c fun V t => Nat.pair (Encodable.encode V) t
      unfold nb at h4; rw [hc, cond_false] at h4
      obtain ⟨e1, e2⟩ := Nat.pair_eq_pair.mp h4
      rw [Encodable.encode_injective e1, e2]; exact h3
  obtain ⟨U1, s1, h1, e1⟩ := key h0 (u + 1)
  obtain ⟨U2, s2, h2, e2⟩ := key h1 (u - 1)
  obtain ⟨U3, s3, h3, e3⟩ := key h2 (u + 32)
  obtain ⟨U4, s4, h4, e4⟩ := key h3 (u - 32)
  refine ⟨U4, s4, h4, fun k => ?_⟩
  unfold push
  exact (e1 _).trans ((e2 _).trans ((e3 _).trans (e4 _)))

/-! ### Correctness -/

/-- the invariant: `I` is the set of present cells -/
structure Inv (i : ℕ) (I : Finset Cell) (U : List ℕ) (s : ℕ) : Prop where
  poly : I ∈ fx i
  nodup : U.Nodup
  seen : ∀ u ∈ U, s.testBit u = true
  free : ∀ u ∈ U, dc u ∉ I
  small : ∀ m ≤ 16, s.testBit m = true
  big : ∀ u ∈ U, 16 ≤ u ∧ ∃ c ∈ I, Adj4 c (dc u)
  nbr : ∀ c ∈ I, ∀ c', Adj4 c c' → Low c' → s.testBit (cd c') = true
  self : ∀ c ∈ I, s.testBit (cd c) = true

open Classical in
/-- the polyominoes that remain possible -/
noncomputable def Tg (n : ℕ) (I : Finset Cell) (U : List ℕ) (s : ℕ) : Finset (Finset Cell) :=
  (fx n).filter fun P => I ⊆ P ∧ ∀ c ∈ P, c ∉ I → s.testBit (cd c) = true → cd c ∈ U

theorem fx_bound {n : ℕ} (hn : n ≤ 14) {P : Finset Cell} (h : P ∈ fx n) {c : Cell} (hc : c ∈ P) : 0 ≤ c.2 ∧ -14 ≤ c.1 ∧ c.1 ≤ 14 := by
  have h1 := fixed_box (mem_fx.mp h) hc
  have h2 := (mem_fx.mp h).2.2 c hc
  simp only [mem_product, mem_Icc] at h1; unfold Low at h2; omega

/-- a connected proper superset contains a neighbour -/
theorem exists_nbr {P I : Finset Cell} (hP : Connected Adj4 P) (hI : I ⊆ P) (h0 : I.Nonempty) (hne : I ≠ P) : ∃ c ∈ I, ∃ c' ∈ P, c' ∉ I ∧ Adj4 c c' := by
  obtain ⟨x, hx⟩ := h0
  obtain ⟨y, hy, hyI⟩ : ∃ y ∈ P, y ∉ I := by
    by_contra h; push Not at h; exact hne (Subset.antisymm hI h)
  have := hP.2 x (hI hx) y hy
  clear hy
  by_contra hcon; push Not at hcon
  refine hyI ?_; clear hyI
  induction this with
  | refl => exact hx
  | tail _ hs ih => by_contra h; exact hcon _ ih _ hs.2.1 h hs.2.2

theorem Inv.ins {i : ℕ} (hi : i + 1 ≤ 14) {I : Finset Cell} {u : ℕ} {U : List ℕ} {s : ℕ} (h : Inv i I (u :: U) s) {U' : List ℕ} {s' : ℕ}
    (hx : Ext s U [u - 32, u + 32, u - 1, u + 1] s' U') : Inv (i + 1) (insert (dc u) I) U' s' := by
  classical
  obtain ⟨h16, c0, hc0, hadj⟩ := h.big u (by simp)
  have hu := h.free u (by simp)
  have hp : insert (dc u) I ∈ fx (i + 1) := by
    have := mem_fx.mp h.poly
    refine mem_fx.mpr ⟨⟨by rw [card_insert_of_notMem hu, this.1.1], this.1.2.insert_cell hc0 hadj⟩, mem_insert_of_mem this.2.1, fun c hc => ?_⟩
    rcases mem_insert.mp hc with rfl | hc
    exacts [low_dc.mpr h16, this.2.2 c hc]
  have hb := fx_bound hi hp (mem_insert_self (dc u) I)
  have hs : ∀ m, s.testBit m = true → s'.testBit m = true := fun m hm => (hx.bit m).mpr (.inl hm)
  -- the neighbours of `dc u` that are low have the codes in the list
  have hcode : ∀ c', Adj4 (dc u) c' → Low c' → cd c' ∈ [u - 32, u + 32, u - 1, u + 1] := by
    rintro ⟨x, y⟩ h1 h2
    rw [adj4_iff] at h1
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    unfold Low at h2; unfold cd; unfold dc at h1 hb; simp only [Prod.mk.injEq] at *; omega
  have hcode' : ∀ m ∈ [u - 32, u + 32, u - 1, u + 1], 16 ≤ m → Adj4 (dc u) (dc m) := by
    intro m hm h1
    rw [adj4_iff]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    unfold dc at hb ⊢; simp only [Prod.mk.injEq] at *; omega
  refine ⟨hp, hx.nodup, fun m hm => ?_, fun m hm => ?_, fun m hm => hs m (h.small m hm), fun m hm => ?_, fun c hc c' ha hl => ?_, fun c hc => ?_⟩
  · rcases (hx.mem m).mp hm with h1 | h1
    exacts [hs m (h.seen m (List.mem_cons_of_mem _ h1)), (hx.bit m).mpr (.inr h1.1)]
  · rw [mem_insert, not_or]
    rcases (hx.mem m).mp hm with h1 | h1
    · refine ⟨fun e => ?_, h.free m (List.mem_cons_of_mem _ h1)⟩
      rw [dc_inj e] at h1; exact (List.nodup_cons.mp h.nodup).1 h1
    · refine ⟨fun e => h1.2 ?_, fun e => h1.2 ?_⟩
      · rw [dc_inj e]; exact h.seen u (by simp)
      · have := h.self _ e; rwa [cd_dc] at this
  · rcases (hx.mem m).mp hm with h1 | h1
    · obtain ⟨h2, c, hc, h3⟩ := h.big m (List.mem_cons_of_mem _ h1)
      exact ⟨h2, c, mem_insert_of_mem hc, h3⟩
    · have : 16 ≤ m := by by_contra h3; exact h1.2 (h.small m (by omega))
      exact ⟨this, dc u, mem_insert_self _ _, hcode' m h1.1 this⟩
  · rcases mem_insert.mp hc with rfl | hc
    · exact (hx.bit _).mpr (.inr (hcode c' ha hl))
    · exact hs _ (h.nbr c hc c' ha hl)
  · rcases mem_insert.mp hc with rfl | hc
    · rw [cd_dc]; exact hs _ (h.seen u (by simp))
    · exact hs _ (h.self c hc)

theorem Inv.tail {i : ℕ} {I : Finset Cell} {u : ℕ} {U : List ℕ} {s : ℕ} (h : Inv i I (u :: U) s) : Inv i I U s :=
  ⟨h.poly, (List.nodup_cons.mp h.nodup).2, fun m hm => h.seen m (List.mem_cons_of_mem _ hm), fun m hm => h.free m (List.mem_cons_of_mem _ hm), h.small,
    fun m hm => h.big m (List.mem_cons_of_mem _ hm), h.nbr, h.self⟩

/-- no cell left: no polyomino -/
theorem Tg_nil {n i : ℕ} (hn : n ≤ 14) (hi : i < n) {I : Finset Cell} {s : ℕ} (h : Inv i I [] s) : Tg n I [] s = ∅ := by
  classical
  refine eq_empty_of_forall_notMem fun P hP => ?_
  obtain ⟨h1, h2, h3⟩ := mem_filter.mp hP
  have hI := mem_fx.mp h.poly; have hP' := mem_fx.mp h1
  obtain ⟨c, hc, c', hc', h4, h5⟩ := exists_nbr hP'.1.2 h2 hI.1.2.1 (by rintro rfl; have := hI.1.1; have := hP'.1.1; omega)
  have := h3 c' hc' h4 (h.nbr c hc c' h5 (hP'.2.2 c' hc'))
  simp at this

/-- the polyominoes that contain the cell `u`, and the others -/
theorem Tg_cons {n i : ℕ} (hn : n ≤ 14) {I : Finset Cell} {u : ℕ} {U : List ℕ} {s : ℕ} (h : Inv i I (u :: U) s) {U' : List ℕ} {s' : ℕ}
    (hx : Ext s U [u - 32, u + 32, u - 1, u + 1] s' U') (φ : Finset Cell → ℕ) :
    ∑ P ∈ Tg n I (u :: U) s, φ P = ∑ P ∈ Tg n (insert (dc u) I) U' s', φ P + ∑ P ∈ Tg n I U s, φ P := by
  classical
  rw [← sum_filter_add_sum_filter_not (Tg n I (u :: U) s) fun P => dc u ∈ P]
  have key : ∀ P ∈ fx n, ∀ c ∈ P, cd c = u ↔ c = dc u := fun P hP c hc => by
    have := fx_bound hn hP hc
    constructor
    · rintro rfl; exact (dc_cd this.1 (by omega) (by omega)).symm
    · rintro rfl; exact cd_dc u
  congr 1
  · refine sum_congr ?_ fun _ _ => rfl
    ext P; simp only [Tg, mem_filter, insert_subset_iff, mem_insert, not_or]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      refine ⟨h1, ⟨h4, h2⟩, fun c hc hc' hb => (hx.mem _).mpr ?_⟩
      rcases (hx.bit _).mp hb with h5 | h5
      · rcases List.mem_cons.mp (h3 c hc hc'.2 h5) with h6 | h6
        exacts [absurd ((key P h1 c hc).mp h6) hc'.1, .inl h6]
      · by_cases h7 : s.testBit (cd c) = true
        · rcases List.mem_cons.mp (h3 c hc hc'.2 h7) with h6 | h6
          exacts [absurd ((key P h1 c hc).mp h6) hc'.1, .inl h6]
        · exact .inr ⟨h5, h7⟩
    · rintro ⟨h1, ⟨h4, h2⟩, h3⟩
      refine ⟨⟨h1, h2, fun c hc hc' hb => List.mem_cons.mpr ?_⟩, h4⟩
      by_cases h5 : c = dc u
      · exact .inl ((key P h1 c hc).mpr h5)
      · exact .inr (((hx.mem _).mp (h3 c hc ⟨h5, hc'⟩ ((hx.bit _).mpr (.inl hb)))).resolve_right fun h6 => h6.2 hb)
  · refine sum_congr ?_ fun _ _ => rfl
    ext P; simp only [Tg, mem_filter]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      refine ⟨h1, h2, fun c hc hc' hb => (List.mem_cons.mp (h3 c hc hc' hb)).resolve_left fun h5 => h4 ?_⟩
      rwa [← (key P h1 c hc).mp h5]
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨h1, h2, fun c hc hc' hb => List.mem_cons_of_mem _ (h3 c hc hc' hb)⟩, fun h4 => ?_⟩
      have := h3 _ h4 (h.free u (by simp)) (by rw [cd_dc]; exact h.seen u (by simp))
      rw [cd_dc] at this; exact (List.nodup_cons.mp h.nodup).1 this

theorem Tg_full {n : ℕ} {I : Finset Cell} {U : List ℕ} {s : ℕ} (h : I ∈ fx n) : Tg n I U s = {I} := by
  classical
  ext P; simp only [Tg, mem_filter, mem_singleton]
  constructor
  · rintro ⟨h1, h2, _⟩
    exact (eq_of_subset_of_card_le h2 (by rw [(mem_fx.mp h1).1.1, (mem_fx.mp h).1.1])).symm
  · rintro rfl; exact ⟨h, Subset.refl _, fun c hc h => absurd hc h⟩

/-- the last cell -/
theorem Tg_last {n i : ℕ} (hn : n ≤ 14) (hi : i + 1 = n) (φ : Finset Cell → ℕ) {I : Finset Cell} : ∀ (U : List ℕ) {s : ℕ}, Inv i I U s →
    ∑ P ∈ Tg n I U s, φ P = (U.map fun u => φ (insert (dc u) I)).sum
  | [], s, h => by rw [Tg_nil hn (by omega) h]; rfl
  | u :: U, s, h => by
      obtain ⟨U', s', hx, _⟩ := push_ext (fun m hm => h.seen m (List.mem_cons_of_mem _ hm)) (List.nodup_cons.mp h.nodup).2 u
      have h1 := h.ins (by omega) hx
      rw [Tg_cons hn h hx, Tg_last hn hi φ U h.tail, Tg_full (hi ▸ h1.poly), sum_singleton, List.map_cons, List.sum_cons]

/-- **The recursion is correct.** `Rel x I`: `x` is the data of the set `I`. -/
theorem run_eq {n : ℕ} (hn : n ≤ 14) (φ : Finset Cell → ℕ) (Rel : α → Finset Cell → Prop)
    (hupd : ∀ i x I U s u, Inv i I (u :: U) s → Rel x I → Rel (upd x u) (insert (dc u) I))
    (hbase : ∀ i x I U s, i + 1 = n → Inv i I U s → Rel x I → base U x = (U.map fun u => φ (insert (dc u) I)).sum) :
    ∀ (k i : ℕ) (I : Finset Cell) (U : List ℕ) (s : ℕ) (x : α), i + k + 1 = n → Inv i I U s → Rel x I → run base upd k U s x = ∑ P ∈ Tg n I U s, φ P := by
  intro k
  induction k with
  | zero => intro i I U s x hi h hx; rw [run_zero, Tg_last hn (by omega) φ U h, hbase i x I U s (by omega) h hx]
  | succ k ih =>
      intro i I U
      induction U with
      | nil => intro s x hi h hx; rw [run_nil, Tg_nil hn (by omega) h]; rfl
      | cons u U ihU =>
          intro s x hi h hx
          obtain ⟨U', s', he, hp⟩ := push_ext (fun m hm => h.seen m (List.mem_cons_of_mem _ hm)) (List.nodup_cons.mp h.nodup).2 u
          rw [run_cons, hp, Tg_cons hn h he, ihU s x hi h.tail hx, ih (i + 1) _ U' s' _ (by omega) (h.ins (by omega) he) (hupd i x I U s u h hx)]

/-- the start: the origin is present, its two low neighbours have the codes 17 and 48 -/
def s0 : ℕ := 2 ^ 48 + 2 ^ 18 - 1
theorem s0_bit (m : ℕ) : s0.testBit m = true ↔ m ≤ 17 ∨ m = 48 := by
  have : s0 = 2 ^ 48 ||| (2 ^ 18 - 1) := by decide +kernel
  rw [this, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, Nat.testBit_two_pow_sub_one, decide_eq_true_eq, decide_eq_true_eq]; omega

theorem inv_start : Inv 1 {(0, 0)} [17, 48] s0 := by
  have e17 : dc 17 = (1, 0) := by decide
  have e48 : dc 48 = (0, 1) := by decide
  refine ⟨mem_fx.mpr ⟨⟨by simp, by simp, ?_⟩, by simp, by simp [Low]⟩, by simp, ?_, ?_, fun m hm => (s0_bit m).mpr (by omega), ?_, ?_, ?_⟩
  · intro p hp q hq; rw [mem_singleton] at hp hq; rw [hp, hq]
  · intro u hu; rw [s0_bit]; simp at hu; omega
  · intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu; rcases hu with rfl | rfl
    · rw [e17]; simp
    · rw [e48]; simp
  · intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu; rcases hu with rfl | rfl
    · exact ⟨by omega, (0, 0), by simp, by rw [e17]; simp [Adj4]⟩
    · exact ⟨by omega, (0, 0), by simp, by rw [e48]; simp [Adj4]⟩
  · rintro c hc ⟨x, y⟩ h1 h2
    rw [mem_singleton.mp hc, adj4_iff] at h1
    rw [s0_bit]; unfold Low at h2; unfold cd; simp only [Prod.mk.injEq] at *; omega
  · intro c hc; rw [mem_singleton.mp hc, s0_bit]; unfold cd; simp

theorem Tg_start {n : ℕ} (hn : n ≤ 14) : Tg n {(0, 0)} [17, 48] s0 = fx n := by
  classical
  refine filter_true_of_mem fun P hP => ⟨singleton_subset_iff.mpr (mem_fx.mp hP).2.1, fun c hc h h' => ?_⟩
  rw [s0_bit] at h'
  have h1 := (mem_fx.mp hP).2.2 c hc
  have hb := fx_bound hn hP hc
  obtain ⟨x, y⟩ := c
  simp only [mem_singleton, Prod.mk.injEq] at h
  unfold Low cd at *; simp only [List.mem_cons, List.not_mem_nil, or_false] at *; omega

/-- the sum over all fixed `n`-ominoes -/
theorem sum_fx {n : ℕ} (h2 : 2 ≤ n) (hn : n ≤ 14) (φ : Finset Cell → ℕ) (Rel : α → Finset Cell → Prop)
    (hupd : ∀ i x I U s u, Inv i I (u :: U) s → Rel x I → Rel (upd x u) (insert (dc u) I))
    (hbase : ∀ i x I U s, i + 1 = n → Inv i I U s → Rel x I → base U x = (U.map fun u => φ (insert (dc u) I)).sum)
    {x : α} (hx : Rel x {(0, 0)}) : ∑ P ∈ fx n, φ P = run base upd (n - 2) [17, 48] s0 x := by
  rw [run_eq hn φ Rel hupd hbase (n - 2) 1 _ _ _ x (by omega) inv_start hx, Tg_start hn]

end

/-! ### Counting -/

noncomputable def len (U : List ℕ) (_ : Unit) : ℕ := List.rec 0 (fun _ _ n => Nat.succ n) U
/-- the number of polyominoes -/
noncomputable def cnt (k : ℕ) (U : List ℕ) (s : ℕ) : ℕ := run len (fun x _ => x) k U s ()

theorem a_cnt {n : ℕ} (h2 : 2 ≤ n) (hn : n ≤ 14) : a n = cnt (n - 2) [17, 48] s0 := by
  rw [a_eq, card_eq_sum_ones]
  refine sum_fx h2 hn (fun _ => 1) (fun _ _ => True) (fun _ _ _ _ _ _ _ _ => trivial) (fun i x I U s _ _ _ => ?_) trivial
  rw [List.map_const', List.sum_replicate, smul_eq_mul, mul_one]
  clear * -
  induction U with
  | nil => rfl
  | cons u U ih => exact congrArg Nat.succ ih

theorem cnt_node {k u : ℕ} {U : List ℕ} {s : ℕ} {U' : List ℕ} {s' v v' : ℕ} (hp : ∀ f, push u U s f = f U' s') (h1 : cnt k U' s' = v) (h2 : cnt (k + 1) U s = v') :
    cnt (k + 1) (u :: U) s = v + v' := by
  unfold cnt at *; rw [run_cons, hp, h1, h2]

end Fences.GU

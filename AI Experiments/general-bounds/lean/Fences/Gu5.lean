import Fences.Gu3
import Fences.Gu4

/-! # Bounding boxes and symmetry numbers in the enumeration (used for `5 ≤ n ≤ 11`) -/

namespace Fences.GU
open Finset

/-- the largest differences of the coordinates of two cells -/
def wX (P : Finset Cell) : ℕ := P.sup fun c => P.sup fun d => (c.1 - d.1).natAbs
def wY (P : Finset Cell) : ℕ := P.sup fun c => P.sup fun d => (c.2 - d.2).natAbs

theorem wX_ge {P : Finset Cell} {c d : Cell} (hc : c ∈ P) (hd : d ∈ P) : (c.1 - d.1).natAbs ≤ wX P :=
  (le_sup (f := fun d : Cell => (c.1 - d.1).natAbs) hd).trans (le_sup (f := fun c : Cell => P.sup fun d => (c.1 - d.1).natAbs) hc)
theorem wY_ge {P : Finset Cell} {c d : Cell} (hc : c ∈ P) (hd : d ∈ P) : (c.2 - d.2).natAbs ≤ wY P :=
  (le_sup (f := fun d : Cell => (c.2 - d.2).natAbs) hd).trans (le_sup (f := fun c : Cell => P.sup fun d => (c.2 - d.2).natAbs) hc)
theorem wX_eq {P : Finset Cell} {l h : ℤ} (hb : ∀ c ∈ P, l ≤ c.1 ∧ c.1 ≤ h) (hl : ∃ c ∈ P, c.1 = l) (hh : ∃ c ∈ P, c.1 = h) : wX P = (h - l).natAbs := by
  apply le_antisymm
  · refine Finset.sup_le fun c hc => Finset.sup_le fun d hd => ?_
    have := hb c hc; have := hb d hd; omega
  · obtain ⟨c, hc, rfl⟩ := hl; obtain ⟨d, hd, rfl⟩ := hh; exact wX_ge hd hc
theorem wY_eq {P : Finset Cell} {l h : ℤ} (hb : ∀ c ∈ P, l ≤ c.2 ∧ c.2 ≤ h) (hl : ∃ c ∈ P, c.2 = l) (hh : ∃ c ∈ P, c.2 = h) : wY P = (h - l).natAbs := by
  apply le_antisymm
  · refine Finset.sup_le fun c hc => Finset.sup_le fun d hd => ?_
    have := hb c hc; have := hb d hd; omega
  · obtain ⟨c, hc, rfl⟩ := hl; obtain ⟨d, hd, rfl⟩ := hh; exact wY_ge hd hc

theorem wX_tr (t : Cell) (P : Finset Cell) : wX (tr t P) = wX P := by
  unfold wX tr; simp only [sup_image, Function.comp_def, Prod.fst_add, add_sub_add_right_eq_sub]
theorem wY_tr (t : Cell) (P : Finset Cell) : wY (tr t P) = wY P := by
  unfold wY tr; simp only [sup_image, Function.comp_def, Prod.snd_add, add_sub_add_right_eq_sub]
theorem w_im (g : G) (P : Finset Cell) : (wX (im g P) = wX P ∧ wY (im g P) = wY P) ∨ (wX (im g P) = wY P ∧ wY (im g P) = wX P) := by
  have h (u v : ℤ) : (v - u).natAbs = (u - v).natAbs := by omega
  have h' (u v : ℤ) : (-u + v).natAbs = (u - v).natAbs := by omega
  obtain ⟨a, b, c⟩ := g
  cases a
  · left; unfold wX wY im; cases b <;> cases c <;> simp [sup_image, Function.comp_def, sg, sym, h, h']
  · right; unfold wX wY im; cases b <;> cases c <;> simp [sup_image, Function.comp_def, sg, sym, h, h']

/-- bound for the norm, from the bounding box -/
def hbox (p q r X Y : ℕ) : ℕ := p * (X + 1 + Y) + 2 * q * (X + 1) + r * max (3 * (X + 1)) (2 * (X + 1 + Y))
def hP (p q r : ℕ) (P : Finset Cell) : ℕ := hbox p q r (max (wX P) (wY P)) (min (wX P) (wY P))

theorem hP_congr (p q r : ℕ) {P Q : Finset Cell} (h : Congruent P Q) : hP p q r P = hP p q r Q := by
  obtain ⟨g, t, rfl⟩ := congruent_iff.mp h
  unfold hP; rw [wX_tr, wY_tr]
  rcases w_im g P with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
  rw [max_comm, min_comm]

theorem hP_option (p q r : ℕ) {P : Finset Cell} {e : Dart} {k : ℕ} (h : IsOuterOpt P e k) :
    nrm p q r (cA (optV P e k)) (cC (optV P e k)) ≤ 2 * (hP p q r P : ℤ) := by
  have := nrm_option p q r h (X := (max (wX P) (wY P) : ℕ)) (Y := (min (wX P) (wY P) : ℕ)) fun c hc d hd => by
    have h1 := wX_ge hc hd; have h2 := wY_ge hc hd
    rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]
    constructor
    · exact_mod_cast max_le_max h1 h2
    · have : max (wX P) (wY P) + min (wX P) (wY P) = wX P + wY P := max_add_min _ _
      exact_mod_cast this ▸ Nat.add_le_add h1 h2
  refine this.trans (le_of_eq ?_)
  unfold nrm hP hbox; push_cast; ring

/-! ### The data of a set of cells -/

/-- list of the codes, mask, smallest and largest column, largest row -/
structure Dat where
  L : List ℕ
  M : ℕ
  lo : ℕ
  hi : ℕ
  top : ℕ

/-- `Nat.max`, `Nat.min` in a form that is fast in the kernel -/
def mx (a b : ℕ) : ℕ := cond (Nat.ble a b) b a
def mn (a b : ℕ) : ℕ := cond (Nat.ble a b) a b
theorem mx_eq (a b : ℕ) : mx a b = max a b := by
  unfold mx; cases h : Nat.ble a b
  · have : ¬ a ≤ b := fun h' => by rw [Nat.ble_eq.mpr h'] at h; cases h
    rw [Bool.cond_false]; omega
  · have := Nat.le_of_ble_eq_true h; rw [Bool.cond_true]; omega
theorem mn_eq (a b : ℕ) : mn a b = min a b := by
  unfold mn; cases h : Nat.ble a b
  · have : ¬ a ≤ b := fun h' => by rw [Nat.ble_eq.mpr h'] at h; cases h
    rw [Bool.cond_false]; omega
  · have := Nat.le_of_ble_eq_true h; rw [Bool.cond_true]; omega

def updD (x : Dat) (u : ℕ) : Dat := ⟨u :: x.L, Nat.lor x.M (Nat.shiftLeft 1 u), mn x.lo (Nat.mod u 32), mx x.hi (Nat.mod u 32), mx x.top (Nat.div u 32)⟩

/-- the data `x` belong to the set `I` -/
structure RelD (x : Dat) (I : Finset Cell) : Prop where
  list : ∀ c, c ∈ I ↔ ∃ m ∈ x.L, dc m = c
  mask : ∀ m, x.M.testBit m = true ↔ dc m ∈ I
  col : ∀ m ∈ x.L, x.lo ≤ m % 32 ∧ m % 32 ≤ x.hi
  row : ∀ m ∈ x.L, m / 32 ≤ x.top
  lo : ∃ m ∈ x.L, m % 32 = x.lo
  hi : ∃ m ∈ x.L, m % 32 = x.hi
  top : ∃ m ∈ x.L, m / 32 = x.top
  bot : ∃ m ∈ x.L, m / 32 = 0

theorem RelD.upd {x : Dat} {I : Finset Cell} (h : RelD x I) (u : ℕ) : RelD (updD x u) (insert (dc u) I) := by
  have e1 : (updD x u).lo = min x.lo (u % 32) := mn_eq _ _
  have e2 : (updD x u).hi = max x.hi (u % 32) := mx_eq _ _
  have e3 : (updD x u).top = max x.top (u / 32) := mx_eq _ _
  refine ⟨fun c => ?_, fun m => ?_, fun m hm => ?_, fun m hm => ?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_insert, h.list]; simp only [updD, List.mem_cons, exists_eq_or_imp]; rw [eq_comm]
  · have : (updD x u).M = x.M ||| 2 ^ u := by rw [← Nat.one_shiftLeft]; rfl
    rw [this, Nat.testBit_or, Bool.or_eq_true, h.mask, Nat.testBit_two_pow, decide_eq_true_eq, mem_insert]
    constructor
    · rintro (h1 | rfl); exacts [.inr h1, .inl rfl]
    · rintro (h1 | h1); exacts [.inr (dc_inj h1).symm, .inl h1]
  · rw [e1, e2]
    rcases List.mem_cons.mp hm with rfl | hm
    · omega
    · have := h.col m hm; omega
  · rw [e3]
    rcases List.mem_cons.mp hm with rfl | hm
    · omega
    · have := h.row m hm; omega
  · rw [e1]; obtain ⟨m, hm, h1⟩ := h.lo
    rcases le_total x.lo (u % 32) with h2 | h2
    · exact ⟨m, List.mem_cons_of_mem _ hm, by omega⟩
    · exact ⟨u, List.mem_cons_self, by omega⟩
  · rw [e2]; obtain ⟨m, hm, h1⟩ := h.hi
    rcases le_total (u % 32) x.hi with h2 | h2
    · exact ⟨m, List.mem_cons_of_mem _ hm, by omega⟩
    · exact ⟨u, List.mem_cons_self, by omega⟩
  · rw [e3]; obtain ⟨m, hm, h1⟩ := h.top
    rcases le_total (u / 32) x.top with h2 | h2
    · exact ⟨m, List.mem_cons_of_mem _ hm, by omega⟩
    · exact ⟨u, List.mem_cons_self, by omega⟩
  · obtain ⟨m, hm, h1⟩ := h.bot; exact ⟨m, List.mem_cons_of_mem _ hm, h1⟩

theorem RelD.wX {x : Dat} {I : Finset Cell} (h : RelD x I) : wX I = x.hi - x.lo := by
  obtain ⟨m1, k1, e1⟩ := h.lo; obtain ⟨m2, k2, e2⟩ := h.hi
  rw [wX_eq (l := (x.lo : ℤ) - 16) (h := (x.hi : ℤ) - 16)]
  · have := h.col _ k1; omega
  · intro c hc; obtain ⟨m, hm, rfl⟩ := (h.list c).mp hc
    have := h.col m hm; unfold dc; simp only; omega
  · exact ⟨dc m1, (h.list _).mpr ⟨m1, k1, rfl⟩, by unfold dc; simp only [e1]⟩
  · exact ⟨dc m2, (h.list _).mpr ⟨m2, k2, rfl⟩, by unfold dc; simp only [e2]⟩
theorem RelD.wY {x : Dat} {I : Finset Cell} (h : RelD x I) : wY I = x.top := by
  obtain ⟨m1, k1, e1⟩ := h.bot; obtain ⟨m2, k2, e2⟩ := h.top
  rw [wY_eq (l := 0) (h := (x.top : ℤ))]
  · omega
  · intro c hc; obtain ⟨m, hm, rfl⟩ := (h.list c).mp hc
    have := h.row m hm; unfold dc; simp only; omega
  · exact ⟨dc m1, (h.list _).mpr ⟨m1, k1, rfl⟩, by unfold dc; simp only [e1]; rfl⟩
  · exact ⟨dc m2, (h.list _).mpr ⟨m2, k2, rfl⟩, by unfold dc; simp only [e2]⟩

/-! ### The symmetry number -/

/-- is the image of every cell a cell? `f m` is the code of the image of the cell `m` -/
noncomputable def tst (M : ℕ) (f : ℕ → ℕ) (L : List ℕ) : ℕ :=
  List.rec 1 (fun m _ ih => cond (Nat.beq (Nat.land (Nat.shiftRight M (f m)) 1) 0) 0 ih) L

theorem tst_eq (M : ℕ) (f : ℕ → ℕ) (L : List ℕ) : tst M f L = if ∀ m ∈ L, M.testBit (f m) = true then 1 else 0 := by
  induction L with
  | nil => simp [tst]
  | cons m L ih =>
      have : tst M f (m :: L) = cond (Nat.beq (Nat.land (Nat.shiftRight M (f m)) 1) 0) 0 (tst M f L) := rfl
      rw [this, bit_eq, ih]
      cases h : M.testBit (f m) <;> simp [h]

/-- the code of the image of the cell with code `m` under the symmetry `g`, translated into the box -/
def cim (x : Dat) (g : G) (m : ℕ) : ℕ :=
  let i := Nat.sub (Nat.mod m 32) x.lo
  let j := Nat.div m 32
  let W := Nat.sub x.hi x.lo
  let i' := cond g.1 (cond g.2.1 (Nat.sub x.top j) j) (cond g.2.1 (Nat.sub W i) i)
  let j' := cond g.1 (cond g.2.2 (Nat.sub W i) i) (cond g.2.2 (Nat.sub x.top j) j)
  Nat.add (Nat.mul 32 j') (Nat.add x.lo i')

theorem cim_eq (x : Dat) (g : G) (m : ℕ) : cim x g m = 32 * cond g.1 (cond g.2.2 (x.hi - x.lo - (m % 32 - x.lo)) (m % 32 - x.lo)) (cond g.2.2 (x.top - m / 32) (m / 32)) +
    (x.lo + cond g.1 (cond g.2.1 (x.top - m / 32) (m / 32)) (cond g.2.1 (x.hi - x.lo - (m % 32 - x.lo)) (m % 32 - x.lo))) := rfl

noncomputable def mulD (x : Dat) : ℕ :=
  let t := fun g => tst x.M (cim x g) x.L
  Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add 1 (t (false, false, true))) (t (false, true, false))) (t (false, true, true))) (t (true, false, false)))
    (t (true, false, true))) (t (true, true, false))) (t (true, true, true))

/-- a symmetry maps `I` to a translate of `I` if and only if the test succeeds -/
theorem RelD.sym_iff {x : Dat} {I : Finset Cell} (h : RelD x I) (hr : x.hi + x.top < 32) (g : G) :
    (∃ t, I = tr t (im g I)) ↔ ∀ m ∈ x.L, x.M.testBit (cim x g m) = true := by
  obtain ⟨m1, k1, e1⟩ := h.lo; obtain ⟨m2, k2, e2⟩ := h.hi
  obtain ⟨m3, k3, e3⟩ := h.bot; obtain ⟨m4, k4, e4⟩ := h.top
  have hL : ∀ m ∈ x.L, dc m ∈ I := fun m hm => (h.list _).mpr ⟨m, hm, rfl⟩
  -- the translation
  let t : Cell := (cond g.1 (cond g.2.1 ((x.lo : ℤ) + x.top - 16) ((x.lo : ℤ) - 16)) (cond g.2.1 ((x.lo : ℤ) + x.hi - 32) 0),
    cond g.1 (cond g.2.2 ((x.hi : ℤ) - 16) (16 - (x.lo : ℤ))) (cond g.2.2 (x.top : ℤ) 0))
  have hcim : ∀ m ∈ x.L, dc (cim x g m) = sg g (dc m) + t := by
    intro m hm
    have h1 := h.col m hm; have h2 := h.row m hm
    rw [cim_eq]
    obtain ⟨a, b, c⟩ := g
    cases a <;> cases b <;> cases c <;> simp only [t, sg, sym, dc, Bool.cond_true, Bool.cond_false, ite_true, ite_false, Bool.false_eq_true, Prod.mk_add_mk, Prod.mk.injEq] <;>
      constructor <;> omega
  constructor
  · rintro ⟨s, hs⟩ m hm
    rw [h.mask, hcim m hm]
    have key : ∀ c ∈ I, sg g c + s ∈ I := fun c hc => by
      rw [hs]; exact (mem_tr s).mpr (mem_image_of_mem _ hc)
    have key' : ∀ c ∈ I, ∃ d ∈ I, c = sg g d + s := fun c hc => by
      rw [hs] at hc; obtain ⟨d, hd, rfl⟩ := mem_image.mp hc
      obtain ⟨d', hd', rfl⟩ := mem_image.mp hd; exact ⟨d', hd', rfl⟩
    have hb : ∀ c ∈ I, (x.lo : ℤ) - 16 ≤ c.1 ∧ c.1 ≤ x.hi - 16 ∧ 0 ≤ c.2 ∧ c.2 ≤ x.top := fun c hc => by
      obtain ⟨m, hm, rfl⟩ := (h.list c).mp hc
      have := h.col m hm; have := h.row m hm; unfold dc; simp only; omega
    suffices s = t by rw [← this]; exact key _ (hL m hm)
    have a1 := hb _ (key _ (hL _ k1)); have a2 := hb _ (key _ (hL _ k2))
    have a3 := hb _ (key _ (hL _ k3)); have a4 := hb _ (key _ (hL _ k4))
    obtain ⟨d1, l1, f1⟩ := key' _ (hL _ k1); obtain ⟨d3, l3, f3⟩ := key' _ (hL _ k3)
    have b1 := hb _ l1; have b3 := hb _ l3
    have f1' := congrArg Prod.fst f1; have f3' := congrArg Prod.snd f3
    clear key key' hb hcim hL f1 f3 hs l1 l3 hm
    obtain ⟨u, v⟩ := s; obtain ⟨d1, d1'⟩ := d1; obtain ⟨d3, d3'⟩ := d3
    obtain ⟨a, b, c⟩ := g
    cases a <;> cases b <;> cases c <;> simp only [t, sg, sym, dc, Bool.cond_true, Bool.cond_false, ite_true, ite_false, Bool.false_eq_true, Prod.fst_add, Prod.snd_add, Prod.mk.injEq] at * <;>
      omega
  · intro hs
    refine ⟨t, ?_⟩
    have hsub : tr t (im g I) ⊆ I := fun c hc => by
      obtain ⟨d, hd, rfl⟩ := mem_image.mp hc
      obtain ⟨d', hd', rfl⟩ := mem_image.mp hd
      obtain ⟨m, hm, rfl⟩ := (h.list d').mp hd'
      rw [← hcim m hm, ← h.mask]; exact hs m hm
    refine (eq_of_subset_of_card_le hsub (le_of_eq ?_)).symm
    unfold tr im
    rw [card_image_of_injective _ (add_left_injective t), card_image_of_injective]
    intro p q hpq
    obtain ⟨b', c', e⟩ := sym_inv g.1 g.2.1 g.2.2
    rw [← e p, ← e q]; exact congrArg _ hpq

theorem RelD.mulE {x : Dat} {I : Finset Cell} (h : RelD x I) (hr : x.hi + x.top < 32) : mult I = mulD x := by
  classical
  have h1 : mult I = ∑ g : G, tst x.M (cim x g) x.L := by
    rw [mult_eq, Set.ncard_eq_toFinset_card', card_eq_sum_ones]
    have : ({g : G | ∃ t, I = tr t (im g I)} : Set G).toFinset = univ.filter fun g : G => ∃ t, I = tr t (im g I) := by ext g; simp
    rw [this, sum_filter]
    refine sum_congr rfl fun g _ => ?_
    rw [tst_eq]; simp only [h.sym_iff hr g]
  have h2 : tst x.M (cim x (false, false, false)) x.L = 1 := by
    rw [tst_eq, ite_eq_left ((h.sym_iff hr _).mp ⟨0, ?_⟩)]
    rw [tr_zero]; unfold im sg sym; simp
  rw [h1]; simp only [Fintype.sum_prod_type, Fintype.sum_bool, h2]
  unfold mulD; simp only [Nat.add_eq]; omega

/-! ### The sum -/

noncomputable def leaf (p q r : ℕ) (x : Dat) : ℕ :=
  let W := Nat.sub x.hi x.lo
  let X := Nat.succ (mx W x.top)
  let S := Nat.add X (mn W x.top)
  Nat.mul (mulD x) (Nat.succ (Nat.mul 1099511627776 (Nat.add (Nat.add (Nat.mul p S) (Nat.mul (Nat.mul 2 q) X)) (Nat.mul r (mx (Nat.mul 3 X) (Nat.mul 2 S))))))
noncomputable def baseD (p q r : ℕ) (U : List ℕ) (x : Dat) : ℕ := List.rec 0 (fun u _ ih => Nat.add (leaf p q r (updD x u)) ih) U
def x0 : Dat := ⟨[16], 65536, 16, 16, 0⟩
noncomputable def boxRun (p q r k : ℕ) (U : List ℕ) (s : ℕ) (x : Dat) : ℕ := run (baseD p q r) updD k U s x

theorem leaf_eq (p q r : ℕ) {x : Dat} {I : Finset Cell} (h : RelD x I) (hr : x.hi + x.top < 32) :
    leaf p q r x = mult I * (1099511627776 * hP p q r I + 1) := by
  rw [h.mulE hr]; unfold leaf hP hbox
  rw [h.wX, h.wY]; simp only [mx_eq, mn_eq]; rfl

theorem relD_start : RelD x0 {(0, 0)} := by
  have e : dc 16 = (0, 0) := by decide
  refine ⟨fun c => ?_, fun m => ?_, ?_, ?_, ⟨16, by simp [x0], rfl⟩, ⟨16, by simp [x0], rfl⟩, ⟨16, by simp [x0], rfl⟩, ⟨16, by simp [x0], rfl⟩⟩
  · simp only [x0, List.mem_singleton, exists_eq_left, e, mem_singleton]; exact eq_comm
  · rw [show x0.M = 2 ^ 16 by decide, Nat.testBit_two_pow, decide_eq_true_eq, mem_singleton, ← e]
    exact ⟨fun h => by rw [h], fun h => (dc_inj h).symm⟩
  · intro m hm; rw [List.mem_singleton.mp hm]; decide
  · intro m hm; rw [List.mem_singleton.mp hm]; decide

theorem box_sum {n : ℕ} (h2 : 2 ≤ n) (hn : n ≤ 14) (p q r : ℕ) :
    ∑ P ∈ fx n, mult P * (1099511627776 * hP p q r P + 1) = boxRun p q r (n - 2) [17, 48] s0 x0 := by
  refine sum_fx h2 hn _ RelD (fun i x I U s u _ h => h.upd u) (fun i x I U s hi hI h => ?_) relD_start
  have hU : ∀ u ∈ U, leaf p q r (updD x u) = mult (insert (dc u) I) * (1099511627776 * hP p q r (insert (dc u) I) + 1) := fun u hu => by
    refine leaf_eq p q r (h.upd u) ?_
    -- the size of the box
    obtain ⟨h16, c0, hc0, hadj⟩ := hI.big u hu
    have hp : insert (dc u) I ∈ fx (i + 1) := by
      have := mem_fx.mp hI.poly
      refine mem_fx.mpr ⟨⟨by rw [card_insert_of_notMem (hI.free u hu), this.1.1], this.1.2.insert_cell hc0 hadj⟩, mem_insert_of_mem this.2.1, fun c hc => ?_⟩
      rcases mem_insert.mp hc with rfl | hc
      exacts [low_dc.mpr h16, this.2.2 c hc]
    have hr := h.upd u
    obtain ⟨X0, X1, Y0, Y1, hX, hY, hs, hbox⟩ := exists_bbox (i + 1) _ (mem_fx.mp hp).1
    obtain ⟨m1, k1, e1⟩ := hr.hi; obtain ⟨m2, k2, e2⟩ := hr.top; obtain ⟨m3, k3, e3⟩ := hr.bot
    have b0 := hbox _ (mem_fx.mp hp).2.1
    have b1 := hbox _ ((hr.list _).mpr ⟨m1, k1, rfl⟩)
    have b2 := hbox _ ((hr.list _).mpr ⟨m2, k2, rfl⟩)
    unfold dc at b1 b2; simp only at b0 b1 b2; omega
  clear hI
  induction U with
  | nil => rfl
  | cons u U ih =>
      rw [List.map_cons, List.sum_cons, ← hU u (by simp), ← ih fun v hv => hU v (List.mem_cons_of_mem _ hv)]; rfl

/-- the numbers `A` and `∑ h` for a fence, from the value of the recursion -/
theorem box_use {n : ℕ} (h2 : 2 ≤ n) (hn : n ≤ 13) (p q r S A : ℕ) (hA : 8 * A < 1099511627776)
    (hrun : boxRun p q r (n - 2) [17, 48] s0 x0 = 1099511627776 * (8 * S) + 8 * A) {F : Finset (Finset Cell)} (hF : IsFence n F) :
    F.card = A ∧ ∑ P ∈ F, hP p q r P = S := by
  rw [← box_sum h2 (by omega)] at hrun
  have e1 := orbit_sum hF (ψ := fun _ => 1) fun _ _ _ => rfl
  have e2 := orbit_sum hF (ψ := fun P => (hP p q r P : ℤ)) fun P Q h => by rw [hP_congr p q r h]
  simp only [sum_const, nsmul_eq_mul, mul_one] at e1
  have e3 : ∑ P ∈ fx n, mult P * (1099511627776 * hP p q r P + 1) = 1099511627776 * ∑ P ∈ fx n, mult P * hP p q r P + ∑ P ∈ fx n, mult P := by
    rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun P _ => by ring
  have e4 : 8 * F.card = ∑ P ∈ fx n, mult P := by exact_mod_cast e1
  have e5 : 8 * ∑ P ∈ F, hP p q r P = ∑ P ∈ fx n, mult P * hP p q r P := by exact_mod_cast e2
  have e6 : ∑ P ∈ fx n, mult P ≤ 8 * a n := by
    rw [a_eq, card_eq_sum_ones, mul_sum]; exact sum_le_sum fun P _ => by simpa using mult_le P
  have e7 : a n ≤ 1903890 := by
    interval_cases n <;> simp only [a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13] <;> norm_num
  rw [e3, ← e4, ← e5] at hrun
  rw [← e4] at e6
  omega

/-! ### A cheaper version without symmetry numbers -/

/-- `C + 8 (h - T)` or `C - (T - h)` -/
def cr (C T h : ℕ) : ℕ := cond (Nat.ble h T) (Nat.sub C (Nat.sub T h)) (Nat.add C (Nat.mul 8 (Nat.sub h T)))
def leafC (p q r C T : ℕ) (x : Dat) : ℕ :=
  let W := Nat.sub x.hi x.lo
  let X := Nat.succ (mx W x.top)
  let S := Nat.add X (mn W x.top)
  cr C T (Nat.add (Nat.add (Nat.mul p S) (Nat.mul (Nat.mul 2 q) X)) (Nat.mul r (mx (Nat.mul 3 X) (Nat.mul 2 S))))
noncomputable def baseC (p q r C T : ℕ) (U : List ℕ) (x : Dat) : ℕ := List.rec 0 (fun u _ ih => Nat.add (leafC p q r C T (updD x u)) ih) U
noncomputable def crRun (p q r C T k : ℕ) (U : List ℕ) (s : ℕ) (x : Dat) : ℕ := run (baseC p q r C T) updD k U s x

theorem leafC_eq (p q r C T : ℕ) {x : Dat} {I : Finset Cell} (h : RelD x I) : leafC p q r C T x = cr C T (hP p q r I) := by
  unfold leafC hP hbox
  rw [h.wX, h.wY]; simp only [mx_eq, mn_eq]; rfl

theorem cr_sum {n : ℕ} (h2 : 2 ≤ n) (hn : n ≤ 14) (p q r C T : ℕ) :
    ∑ P ∈ fx n, cr C T (hP p q r P) = crRun p q r C T (n - 2) [17, 48] s0 x0 := by
  refine sum_fx h2 hn _ RelD (fun i x I U s u _ h => h.upd u) (fun i x I U s hi hI h => ?_) relD_start
  clear hI
  induction U with
  | nil => rfl
  | cons u U ih => rw [List.map_cons, List.sum_cons, ← leafC_eq p q r C T (h.upd u), ← ih]; rfl

/-- `T` is a bound for the mean of `h` -/
theorem cr_use {n : ℕ} (h2 : 2 ≤ n) (hn : n ≤ 14) (p q r C T V N : ℕ) (hC : T ≤ C) (ha : a n = N) (hV : V ≤ C * N)
    (hrun : crRun p q r C T (n - 2) [17, 48] s0 x0 = V) {F : Finset (Finset Cell)} (hF : IsFence n F) : ∑ P ∈ F, hP p q r P ≤ T * F.card := by
  rw [← cr_sum h2 hn] at hrun
  have e1 := orbit_sum hF (ψ := fun P => (hP p q r P : ℤ) - T) fun P Q h => by rw [hP_congr p q r h]
  have e2 : ∑ P ∈ fx n, (mult P * ((hP p q r P : ℤ) - T)) ≤ ∑ P ∈ fx n, ((cr C T (hP p q r P) : ℤ) - C) := by
    refine sum_le_sum fun P _ => ?_
    have m1 : (mult P : ℤ) ≤ 8 := by exact_mod_cast mult_le P
    have m2 : (1 : ℤ) ≤ mult P := by exact_mod_cast mult_pos P
    unfold cr; cases h : Nat.ble (hP p q r P) T
    · have h' : ¬ hP p q r P ≤ T := fun h' => by rw [Nat.ble_eq.mpr h'] at h; cases h
      have : ((C + 8 * (hP p q r P - T) : ℕ) : ℤ) = C + 8 * ((hP p q r P : ℤ) - T) := by omega
      have e : cond false (Nat.sub C (Nat.sub T (hP p q r P))) (Nat.add C (Nat.mul 8 (Nat.sub (hP p q r P) T))) = C + 8 * (hP p q r P - T) := rfl
      rw [e, this]
      have := mul_le_mul_of_nonneg_right m1 (show (0 : ℤ) ≤ (hP p q r P : ℤ) - T by omega)
      linarith
    · have h' := Nat.le_of_ble_eq_true h
      have : ((C - (T - hP p q r P) : ℕ) : ℤ) = C - ((T : ℤ) - hP p q r P) := by omega
      have e : cond true (Nat.sub C (Nat.sub T (hP p q r P))) (Nat.add C (Nat.mul 8 (Nat.sub (hP p q r P) T))) = C - (T - hP p q r P) := rfl
      rw [e, this]
      have := mul_le_mul_of_nonneg_right m2 (show (0 : ℤ) ≤ (T : ℤ) - hP p q r P by omega)
      linarith
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← a_eq, ha] at e2
  have e3 : ((∑ P ∈ fx n, cr C T (hP p q r P) : ℕ) : ℤ) ≤ C * N := by rw [hrun]; exact_mod_cast hV
  push_cast at e3
  rw [← e1, sum_sub_distrib, sum_const, nsmul_eq_mul] at e2
  have : (∑ P ∈ F, (hP p q r P : ℤ)) ≤ T * F.card := by linarith
  exact_mod_cast this

theorem cr_bound {n p q r T N H : ℕ} (hn : 2 ≤ n) (hH : nrmH p q r = H) (h0 : 0 < H) (ha : a n = N) (hN : 80 ≤ N)
    (hnum : 25 * (T ^ 2 * N + 16 * H * n ^ 2) ≤ 16 * H * (n ^ 2 * N)) (hT : 25 * T ^ 2 ≤ 16 * H * n ^ 2)
    {F : Finset (Finset Cell)} (hF : IsFence n F) (h : ∑ P ∈ F, hP p q r P ≤ T * F.card) {R : Finset Cell} (hR : IsRegion F R) :
    25 * R.card ≤ n ^ 2 * F.card ^ 2 := by
  have hA : N ≤ 8 * F.card := ha ▸ a_le hF
  by_cases hbig : 4 * n ^ 2 < R.card
  · have := linear_statement p q r n F R (fun P => (hP p q r P : ℤ)) hF hR hbig (fun P _ => by positivity) fun P _ e k h => hP_option p q r h
    rw [hH] at this
    have h2 : 16 * H * R.card ≤ (∑ P ∈ F, hP p q r P) ^ 2 + 2 * H * n ^ 2 * F.card := by exact_mod_cast this
    have h3 := Nat.pow_le_pow_left h 2
    -- `25 (T² A + 2 H n²) ≤ 16 H n² A` for `A = N / 8`, hence for all larger `A`
    have h4 : 25 * (T ^ 2 * F.card + 2 * H * n ^ 2) ≤ 16 * H * n ^ 2 * F.card := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hA
      obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hT
      have : 25 * (T ^ 2 * (8 * F.card) + 16 * H * n ^ 2) ≤ 16 * H * n ^ 2 * (8 * F.card) := by
        rw [hd, he]; rw [he] at hnum; nlinarith [Nat.zero_le (e * d)]
      nlinarith
    refine le_of_mul_le_mul_left ?_ (show 0 < 16 * H by omega)
    have h5 := Nat.mul_le_mul_right F.card h4
    nlinarith
  · push Not at hbig
    have h10 : 100 ≤ F.card ^ 2 := by nlinarith
    have := Nat.mul_le_mul_left (n ^ 2) h10
    nlinarith

/-- the bound for one `n` -/
theorem box_bound {n p q r S A H : ℕ} (hH : nrmH p q r = H) (h0 : 0 < H) (h10 : 100 ≤ A ^ 2) (hnum : 25 * (S ^ 2 + 2 * H * n ^ 2 * A) ≤ 16 * H * (n ^ 2 * A ^ 2))
    {F : Finset (Finset Cell)} (hF : IsFence n F) (h : F.card = A ∧ ∑ P ∈ F, hP p q r P = S) {R : Finset Cell} (hR : IsRegion F R) :
    25 * R.card ≤ n ^ 2 * F.card ^ 2 := by
  rw [h.1]
  by_cases hbig : 4 * n ^ 2 < R.card
  · have := linear_statement p q r n F R (fun P => (hP p q r P : ℤ)) hF hR hbig (fun P _ => by positivity) fun P _ e k h => hP_option p q r h
    rw [hH, h.1] at this
    have h2 : 16 * H * R.card ≤ S ^ 2 + 2 * H * n ^ 2 * A := by rw [← h.2]; exact_mod_cast this
    refine le_of_mul_le_mul_left ?_ (show 0 < 16 * H by omega)
    calc 16 * H * (25 * R.card) = 25 * (16 * H * R.card) := by ring
      _ ≤ _ := (Nat.mul_le_mul_left 25 h2).trans hnum
  · push Not at hbig
    have := Nat.mul_le_mul_left (n ^ 2) h10
    nlinarith

theorem box_node {p q r k u : ℕ} {U : List ℕ} {s : ℕ} {x : Dat} {U' : List ℕ} {s' : ℕ} {x' : Dat} {v v' : ℕ} (hp : ∀ f, push u U s f = f U' s') (hx : updD x u = x')
    (h1 : boxRun p q r k U' s' x' = v) (h2 : boxRun p q r (k + 1) U s x = v') : boxRun p q r (k + 1) (u :: U) s x = v + v' := by
  unfold boxRun at *; rw [run_cons, hp, hx, h1, h2]
theorem cr_node {p q r C T k u : ℕ} {U : List ℕ} {s : ℕ} {x : Dat} {U' : List ℕ} {s' : ℕ} {x' : Dat} {v v' : ℕ} (hp : ∀ f, push u U s f = f U' s') (hx : updD x u = x')
    (h1 : crRun p q r C T k U' s' x' = v) (h2 : crRun p q r C T (k + 1) U s x = v') : crRun p q r C T (k + 1) (u :: U) s x = v + v' := by
  unfold crRun at *; rw [run_cons, hp, hx, h1, h2]

end Fences.GU

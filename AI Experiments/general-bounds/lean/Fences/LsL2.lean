import Fences.LsL1
import Fences.LsJ1

/-! Counting hole-free polyominoes by their perimeter [Theorem 22.2] -/

namespace Fences.LS
open Finset GS

/-- hole-free pieces have no holes -/
theorem simp_holes {P : Finset Cell} (h : Simp P) : holes P = ∅ := by
  classical
  by_contra hne
  obtain ⟨c, hc⟩ := Set.nonempty_iff_ne_empty.2 hne
  have hcP := not_mem_of_holes hc
  obtain ⟨R, hR, hcR⟩ := hc
  -- a cell outside `P` and `R`
  obtain ⟨d, hd⟩ := Infinite.exists_notMem_finset (P ∪ R)
  rw [mem_union, not_or] at hd
  have h1 := h c hcP d hd.1
  have key : ∀ e, Relation.ReflTransGen (fun p q => p ∉ P ∧ q ∉ P ∧ Adj4 p q) c e → e ∈ R := fun e he => by
    induction he with
    | refl => exact hcR
    | tail _ h2 ih => exact hR.maximal _ ih _ (adj8_of h2.2.2) (by simpa [cover] using h2.2.1)
  exact hd.2 (key d h1)

/-- a finite set is determined by its boundary -/
theorem pB_inj {P Q : Finset Cell} (h : pB P = pB Q) : P = Q := by
  have key : ∀ {P Q : Finset Cell}, pB P = pB Q → P ⊆ Q := fun {P Q} h c hc => by
    classical
    by_contra hcQ
    have e0 : c + (((0 : ℕ) : ℤ), 0) = c := by ext <;> simp
    -- the run to the right
    have hex : ∃ m : ℕ, c + ((m : ℤ), 0) ∉ P := by
      by_contra hcon
      push Not at hcon
      have : Function.Injective fun m : ℕ => c + ((m : ℤ), 0) := fun a b hab => by simpa using hab
      exact Set.infinite_range_of_injective this (P.finite_toSet.subset (by rintro _ ⟨m, rfl⟩; exact mem_coe.2 (hcon m)))
    set M := Nat.find hex with hM
    have h1 : c + ((M : ℤ), 0) ∉ P := Nat.find_spec hex
    have h2 : ∀ m < M, c + ((m : ℤ), 0) ∈ P := fun m hm => by by_contra h'; exact Nat.find_min hex hm h'
    have hM0 : M ≠ 0 := fun h0 => h1 (by rw [h0, e0]; exact hc)
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hM0
    have h3 : (c + ((m : ℤ), 0), (0 : Fin 4)) ∈ pB P := mem_pB.2 ⟨h2 m (by omega), by
      have : c + ((m : ℤ), 0) + dir 0 = c + ((M : ℤ), 0) := by rw [hm]; ext <;> simp [dir]; ring
      simp only; rw [this]; exact h1⟩
    rw [h, mem_pB] at h3
    -- no cell of the run lies in `Q`
    have h4 : ∀ i < M, c + ((i : ℤ), 0) ∉ Q := fun i => by
      induction i with
      | zero => intro _; rw [e0]; exact hcQ
      | succ i ih =>
        intro hi hQ
        have h5 : (c + (((i + 1 : ℕ) : ℤ), 0), (2 : Fin 4)) ∈ pB Q := mem_pB.2 ⟨hQ, by
          have : c + (((i + 1 : ℕ) : ℤ), 0) + dir 2 = c + ((i : ℤ), 0) := by ext <;> simp [dir] <;> ring
          simp only; rw [this]; exact ih (by omega)⟩
        rw [← h, mem_pB] at h5
        refine h5.2 ?_
        have : c + (((i + 1 : ℕ) : ℤ), 0) + dir 2 = c + ((i : ℤ), 0) := by ext <;> simp [dir] <;> ring
        simp only; rw [this]; exact h2 i (by omega)
    exact h4 m (by omega) h3.1
  exact Finset.Subset.antisymm (key h) (key h.symm)

theorem It_det {P Q : Finset Cell} {a b : Dart} (h0 : a.1 = b.1) {q : ℕ} (h : ∀ j < q, (It P a j).2 = (It Q b j).2) : ∀ j < q, It P a j = It Q b j := by
  intro j
  induction j with
  | zero => intro hj; exact Prod.ext h0 (h 0 hj)
  | succ j ih => intro hj; refine Prod.ext ?_ (h _ hj); rw [It_start, It_start, ih (by omega)]

/-- the boundary of a hole-free piece is one cycle -/
theorem cycle {P : Finset Cell} (hP : Connected Adj4 P) (hs : Simp P) {a : Dart} (ha : Bd P a) {d : Dart} (hd : Bd P d) : ∃ j < per P, It P a j = d := by
  classical
  have hh := simp_holes hs
  have hex := outer_orbit hP ha (by rw [hh]; exact Set.notMem_empty _) d hd (by rw [hh]; exact Set.notMem_empty _)
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  set k := Nat.find hex with hk
  have hkd : It P a k = d := Nat.find_spec hex
  -- the darts before are distinct
  have hinj : ∀ i ≤ k, ∀ j ≤ k, i < j → It P a i ≠ It P a j := fun i hi j hj hij h => by
    have h1 : It P a (i + (k - j)) = d := by
      rw [← hkd]
      have e : ∀ m, It P a (i + m) = It P a (j + m) := fun m => by
        induction m with
        | zero => simpa using h
        | succ m ih => rw [← Nat.add_assoc, ← Nat.add_assoc, It_succ, It_succ, ih]
      rw [e]; congr 1; omega
    exact Nat.find_min hex (show i + (k - j) < k by omega) h1
  have h2 : (range (k + 1)).card ≤ per P := by
    rw [per_eq]
    refine card_le_card_of_injOn (fun j => dc (It P a j)) (fun j _ => mem_coe.2 ((bd_dc P _).1 (ha.It j))) fun i hi j hj h => ?_
    have h := dc_bij.1 h
    have hi := mem_range.1 (mem_coe.1 hi); have hj := mem_range.1 (mem_coe.1 hj)
    rcases lt_trichotomy i j with h' | h' | h'
    · exact absurd h (hinj i (by omega) j (by omega) h')
    · exact h'
    · exact absurd h.symm (hinj j (by omega) i (by omega) h')
  rw [card_range] at h2; omega

open Classical in
/-- the hole-free fixed `n`-ominoes with perimeter `q` -/
noncomputable def FS (n q : ℕ) : Finset (Finset Cell) := (FA n).filter fun P => Simp P ∧ per P = q

theorem FS_card (n q : ℕ) : (FS n q).card ≤ (n + 1) ^ 2 * 4 ^ q := by
  classical
  have ex : ∀ P : Finset Cell, ∃ a : Dart, P.Nonempty → Bd P a := fun P => by
    by_cases h : P.Nonempty
    · obtain ⟨d, hd⟩ := outer_ex h; exact ⟨d, fun _ => hd.1⟩
    · exact ⟨(0, 0), fun h' => absurd h' h⟩
  choose a ha using ex
  let T : Finset (Cell × (Fin q → Fin 4)) := (Icc (0 : ℤ) n ×ˢ Icc (0 : ℤ) n) ×ˢ univ
  have hT : T.card = (n + 1) ^ 2 * 4 ^ q := by
    simp only [T, card_product, Int.card_Icc, card_univ, Fintype.card_fun, Fintype.card_fin]
    rw [show ((n : ℤ) + 1 - 0).toNat = n + 1 by omega]; ring
  rw [← hT]
  have mF : ∀ P, P ∈ FS n q ↔ P ∈ Fixed n ∧ Simp P ∧ per P = q := fun P => by unfold FS; rw [mem_filter, mem_FA]
  refine card_le_card_of_injOn (fun P => ((a P).1, fun j => (It P (a P) j).2)) (fun P hP => ?_) fun P hP Q hQ h => ?_
  · obtain ⟨h1, -, -⟩ := (mF P).1 (mem_coe.1 hP)
    have h2 := box h1 (ha P h1.1.2.1).1
    refine mem_coe.2 (mem_product.2 ⟨mem_product.2 ?_, mem_univ _⟩)
    simp only [mem_Icc]
    generalize a P = d at *
    obtain ⟨⟨x, y⟩, k⟩ := d
    fin_cases k <;> simp [rc, quad] at h2 ⊢ <;> omega
  · obtain ⟨p1, p2, p3⟩ := (mF P).1 (mem_coe.1 hP); obtain ⟨q1, q2, q3⟩ := (mF Q).1 (mem_coe.1 hQ)
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have h3 := It_det (P := P) (Q := Q) h1 (q := q) fun j hj => congrFun h2 ⟨j, hj⟩
    have hbd : ∀ d, Bd P d ↔ Bd Q d := fun d => by
      constructor
      · intro hd
        obtain ⟨j, hj, rfl⟩ := cycle p1.1.2 p2 (ha P p1.1.2.1) hd
        rw [h3 j (by omega)]; exact (ha Q q1.1.2.1).It j
      · intro hd
        obtain ⟨j, hj, rfl⟩ := cycle q1.1.2 q2 (ha Q q1.1.2.1) hd
        rw [← h3 j (by omega)]; exact (ha P p1.1.2.1).It j
    refine pB_inj ?_
    ext x; obtain ⟨d, rfl⟩ := dc_bij.2 x
    rw [← bd_dc, ← bd_dc]; exact hbd d

/-! ### a nearly square piece -/

theorem square_piece {n : ℕ} (hn : 1 ≤ n) : ∃ P ∈ Fixed n, Simp P ∧ (per P : ℝ) ≤ 4 * Real.sqrt n + 4 := by
  classical
  set m := ⌈Real.sqrt n⌉₊ with hm
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hm1 : 1 ≤ m := Nat.one_le_ceil_iff.2 (Real.sqrt_pos.2 hn0)
  have hmm : n ≤ m * m := by
    have h1 : Real.sqrt n ≤ m := Nat.le_ceil _
    have : (n : ℝ) ≤ m * m := by nlinarith [Real.sq_sqrt hn0.le, Real.sqrt_nonneg (n : ℝ)]
    exact_mod_cast this
  let f : ℕ → Cell := fun i => (((i % m : ℕ) : ℤ), ((i / m : ℕ) : ℤ))
  let P : Finset Cell := (range n).image f
  have mP : ∀ x y : ℤ, (x, y) ∈ P ↔ 0 ≤ x ∧ x < m ∧ 0 ≤ y ∧ y * m + x < n := fun x y => by
    simp only [P, f, mem_image, mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨i, hi, rfl, rfl⟩
      have h1 := Nat.mod_lt i hm1; have h2 := Nat.div_add_mod i m
      refine ⟨by positivity, by exact_mod_cast h1, by positivity, ?_⟩
      have : i / m * m + i % m < n := by rw [mul_comm]; omega
      exact_mod_cast this
    · rintro ⟨h1, h2, h3, h4⟩
      lift x to ℕ using h1; lift y to ℕ using h3
      have h2' : x < m := by exact_mod_cast h2
      refine ⟨y * m + x, by exact_mod_cast h4, ?_, ?_⟩
      · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h2']
      · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt h2', zero_add]
  have hinj : Function.Injective f := fun i j h => by
    simp only [f, Prod.mk.injEq, Nat.cast_inj] at h
    rw [← Nat.div_add_mod i m, ← Nat.div_add_mod j m, h.1, h.2]
  have hcard : P.card = n := by rw [card_image_of_injective _ hinj, card_range]
  have h00 : ((0, 0) : Cell) ∈ P := (mP 0 0).2 ⟨le_rfl, by exact_mod_cast hm1, le_rfl, by simp; omega⟩
  have hdown : ∀ x y, (x, y) ∈ P → 0 < y → (x, y - 1) ∈ P := fun x y h hy => by
    rw [mP] at *; refine ⟨h.1, h.2.1, by omega, ?_⟩; have : (0 : ℤ) ≤ m := by positivity
    nlinarith [h.2.2.2]
  have hleft : ∀ x y, (x, y) ∈ P → 0 < x → (x - 1, y) ∈ P := fun x y h hx => by rw [mP] at *; omega
  have hcon : Connected Adj4 P := by
    refine con_of h00 fun φ h0 hs => ?_
    -- first row, then columns
    have row : ∀ i : ℕ, ((i : ℤ), (0 : ℤ)) ∈ P → φ ((i : ℤ), 0) := fun i => by
      induction i with
      | zero => exact fun _ => h0
      | succ i ih =>
        intro h
        have h1 := hleft _ _ h (by positivity)
        have e : (((i + 1 : ℕ) : ℤ) - 1) = i := by push_cast; ring
        rw [e] at h1
        exact hs _ h1 _ h (by rw [adj_iff]; right; simp) (ih h1)
    have col : ∀ (j : ℕ) (x : ℤ), (x, (j : ℤ)) ∈ P → φ (x, j) := fun j => by
      induction j with
      | zero => intro x h; have := ((mP _ _).1 h).1; lift x to ℕ using this; exact row x h
      | succ j ih =>
        intro x h
        have h1 := hdown _ _ h (by positivity)
        have e : (((j + 1 : ℕ) : ℤ) - 1) = j := by push_cast; ring
        rw [e] at h1
        exact hs _ h1 _ h (by rw [adj_iff]; left; simp) (ih x h1)
    rintro ⟨x, y⟩ h
    have := ((mP _ _).1 h).2.2.1; lift y to ℕ using this; exact col y x h
  have hsimp : Simp P := by
    -- everything is connected with the row `n + 1`
    have up : ∀ x y : ℤ, (x, y) ∉ P → (0 ≤ y ∨ x < 0 ∨ m ≤ x) → ∀ j : ℕ, (x, y + j) ∉ P := fun x y h hy j hj => by
      rw [mP] at *
      have : (0 : ℤ) ≤ m := by positivity
      rcases hy with hy | hy | hy
      · refine h ⟨hj.1, hj.2.1, hy, ?_⟩; nlinarith [hj.2.2.2, mul_nonneg (show (0 : ℤ) ≤ j by positivity) this]
      · omega
      · omega
    have top : ∀ x y : ℤ, n < y → (x, y) ∉ P := fun x y hy h => by
      rw [mP] at h; have : (1 : ℤ) ≤ m := by exact_mod_cast hm1
      nlinarith
    let Y : ℤ → ℤ := fun y => max y (n + 1)
    have toTop : ∀ x y : ℤ, (x, y) ∉ P → (0 ≤ y ∨ x < 0 ∨ m ≤ x) → Cc P (x, y) (x, Y y) := fun x y h hy => by
      have := Cc.line (P := P) (x, y) (0, 1) (by simp) (Y y - y).toNat fun i _ => by
        have e : ((x, y) : Cell) + ((i : ℤ) * 0, (i : ℤ) * 1) = (x, y + i) := by ext <;> simp
        rw [e]; exact up x y h hy i
      have hle : y ≤ Y y := le_max_left _ _
      convert this using 1; ext <;> simp; omega
    have horiz : ∀ (y : ℤ), (∀ x, (x, y) ∉ P) → ∀ x x' : ℤ, x ≤ x' → Cc P (x, y) (x', y) := fun y h x x' hx => by
      have := Cc.line (P := P) (x, y) (1, 0) (by simp) (x' - x).toNat fun i _ => by
        have e : ((x, y) : Cell) + ((i : ℤ) * 1, (i : ℤ) * 0) = (x + i, y) := by ext <;> simp
        rw [e]; exact h _
      convert this using 1; ext <;> simp; omega
    have toBase : ∀ c, c ∉ P → Cc P c (-1, n + 1) := fun ⟨x, y⟩ h => by
      -- a cell on the left side, or above
      have left : ∀ y : ℤ, Cc P (-1, y) (-1, n + 1) := fun y => by
        have hc : ∀ y' : ℤ, ((-1, y') : Cell) ∉ P := fun y' h' => by rw [mP] at h'; omega
        rcases le_total y (n + 1) with hy | hy
        · have := Cc.line (P := P) (-1, y) (0, 1) (by simp) (n + 1 - y).toNat fun i _ => by
            have e : ((-1, y) : Cell) + ((i : ℤ) * 0, (i : ℤ) * 1) = (-1, y + i) := by ext <;> simp
            rw [e]; exact hc _
          convert this using 1; ext <;> simp; omega
        · refine Cc.symm ?_
          have := Cc.line (P := P) (-1, n + 1) (0, 1) (by simp) (y - (n + 1)).toNat fun i _ => by
            have e : ((-1, n + 1) : Cell) + ((i : ℤ) * 0, (i : ℤ) * 1) = ((-1, (n : ℤ) + 1 + i) : Cell) := by ext <;> simp
            rw [e]; exact hc _
          convert this using 1; ext <;> simp; omega
      have side : ∀ y : ℤ, (∀ x, (x, y) ∉ P) → ∀ x, Cc P (x, y) (-1, n + 1) := fun y hy x => by
        rcases le_total x (-1) with hx | hx
        · exact (horiz y hy _ _ hx).trans (left y)
        · exact (horiz y hy _ _ hx).symm.trans (left y)
      by_cases hy : 0 ≤ y
      · exact (toTop x y h (Or.inl hy)).trans (side _ (fun x' => top _ _ (by have := le_max_right y (n + 1 : ℤ); simp only [Y]; omega)) x)
      · exact side y (fun x' h' => by rw [mP] at h'; omega) x
    exact fun c hc d hd => (toBase c hc).trans (toBase d hd).symm
  refine ⟨P, ⟨⟨hcard, hcon⟩, fun p hp => by have := (mP p.1 p.2).1 hp; exact ⟨this.1, this.2.2.1⟩, ⟨_, h00, rfl⟩, _, h00, rfl⟩, hsimp, ?_⟩
  have h1 := per_convex (P := P) (fun c hc c' hc' h1 h2 => by
      have a1 := (mP c.1 c.2).1 hc; have a2 := (mP c'.1 c'.2).1 hc'
      rw [← h1] at a2
      constructor
      · show (c.1 + 1, c.2 + 0) ∈ P; rw [mP, add_zero]; omega
      · show (c'.1 + -1, c'.2 + 0) ∈ P; rw [mP, add_zero, ← h1]; omega) (fun c hc c' hc' h1 h2 => by
      have a1 := (mP c.1 c.2).1 hc; have a2 := (mP c'.1 c'.2).1 hc'
      have hm0 : (0 : ℤ) ≤ m := by positivity
      constructor
      · show (c.1 + 0, c.2 + 1) ∈ P; rw [mP]; refine ⟨by omega, by omega, by omega, ?_⟩
        have : (c.2 + 1) * m ≤ c'.2 * m := by gcongr; omega
        omega
      · show (c'.1 + 0, c'.2 + -1) ∈ P; rw [mP]; refine ⟨by omega, by omega, by omega, ?_⟩
        have : (c'.2 + -1) * m ≤ c'.2 * m := by gcongr; omega
        omega)
  have w1 : width P ≤ m := by
    have : P.image Prod.fst ⊆ (range m).image fun i : ℕ => (i : ℤ) := fun x hx => by
      obtain ⟨⟨x, y⟩, hp, rfl⟩ := mem_image.1 hx
      have := (mP _ _).1 hp
      exact mem_image.2 ⟨x.toNat, mem_range.2 (by omega), by simp; omega⟩
    exact (card_le_card this).trans (card_image_le.trans (card_range m).le)
  have w2 : height P ≤ m := by
    have : P.image Prod.snd ⊆ (range m).image fun i : ℕ => (i : ℤ) := fun x hx => by
      obtain ⟨⟨x, y⟩, hp, rfl⟩ := mem_image.1 hx
      have h3 := (mP _ _).1 hp
      have hym : y < m := by
        by_contra hcon; push Not at hcon
        have h4 : (n : ℤ) ≤ m * m := by exact_mod_cast hmm
        have hm0 : (0 : ℤ) ≤ m := by positivity
        nlinarith [h3.1, h3.2.2.2]
      exact mem_image.2 ⟨y.toNat, mem_range.2 (by omega), by simp; omega⟩
    exact (card_le_card this).trans (card_image_le.trans (card_range m).le)
  have h2 : (per P : ℝ) ≤ 4 * m := by exact_mod_cast (by omega : per P ≤ 4 * m)
  have h3 : (m : ℝ) ≤ Real.sqrt n + 1 := (Nat.ceil_lt_add_one (Real.sqrt_nonneg _)).le
  linarith

end Fences.LS

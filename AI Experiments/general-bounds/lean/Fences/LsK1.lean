import Fences.LsJ1

/-! The two-point function; [Lemma 24.6] -/

namespace Fences.LS
open Filter Topology Finset GS
open Complex (I)
open scoped ENNReal

/-- positioned animals that contain `0` and `x` -/
abbrev Px (x : Cell) := {P : Finset Cell // Connected Adj4 P ∧ (0, 0) ∈ P ∧ x ∈ P}
/-- the two-point function with weights `w |P|` -/
noncomputable def Gw (w : ℕ → ℝ≥0∞) (x : Cell) : ℝ≥0∞ := ∑' P : Px x, w P.1.card

/-- cutting a connected set between `S` and its complement -/
theorem cut_edge {P S : Finset Cell} (hP : Connected Adj4 P) {o x : Cell} (ho : o ∈ P) (hoS : o ∈ S) (hx : x ∈ P) (hxS : x ∉ S) :
    ∃ y k B, y ∈ S ∧ y + dir k ∉ S ∧ B ⊆ P ∧ Connected Adj4 B ∧ Connected Adj4 (P \ B) ∧ o ∈ P \ B ∧ y ∈ P \ B ∧ y + dir k ∈ B ∧ x ∈ B := by
  classical
  -- the component of `o` in `P ∩ S`
  let A : Finset Cell := P.filter fun p => Relation.ReflTransGen (fun a b => (a ∈ P ∧ a ∈ S) ∧ (b ∈ P ∧ b ∈ S) ∧ Adj4 a b) o p
  have mA : ∀ p, p ∈ A ↔ p ∈ P ∧ Relation.ReflTransGen (fun a b => (a ∈ P ∧ a ∈ S) ∧ (b ∈ P ∧ b ∈ S) ∧ Adj4 a b) o p := fun p => mem_filter
  have oA : o ∈ A := (mA o).2 ⟨ho, .refl⟩
  have AS : ∀ p ∈ A, p ∈ S := fun p hp => by
    have := ((mA p).1 hp).2; rcases Relation.ReflTransGen.cases_tail this with h | ⟨_, _, h⟩
    · rw [h]; exact hoS
    · exact h.2.1.2
  have Acl : ∀ p ∈ A, ∀ q ∈ P, q ∈ S → Adj4 p q → q ∈ A := fun p hp q hq hqS hpq => (mA q).2 ⟨hq, ((mA p).1 hp).2.tail ⟨⟨((mA p).1 hp).1, AS p hp⟩, ⟨hq, hqS⟩, hpq⟩⟩
  have Acon : ∀ φ : Cell → Prop, φ o → (∀ p ∈ A, ∀ q ∈ A, Adj4 p q → φ p → φ q) → ∀ p ∈ A, φ p := fun φ h0 hs p hp => by
    have h := ((mA p).1 hp).2
    clear hp
    have : p ∈ A ∧ φ p := by
      induction h with
      | refl => exact ⟨oA, h0⟩
      | tail _ h ih => have := Acl _ ih.1 _ h.2.1.1 h.2.1.2 h.2.2; exact ⟨this, hs _ ih.1 _ this h.2.2 ih.2⟩
    exact this.2
  have xA : x ∉ A := fun h => hxS (AS x h)
  -- the component of `x` in the rest
  let B : Finset Cell := P.filter fun p => Relation.ReflTransGen (fun a b => (a ∈ P ∧ a ∉ A) ∧ (b ∈ P ∧ b ∉ A) ∧ Adj4 a b) x p
  have mB : ∀ p, p ∈ B ↔ p ∈ P ∧ Relation.ReflTransGen (fun a b => (a ∈ P ∧ a ∉ A) ∧ (b ∈ P ∧ b ∉ A) ∧ Adj4 a b) x p := fun p => mem_filter
  have xB : x ∈ B := (mB x).2 ⟨hx, .refl⟩
  have BA : ∀ p ∈ B, p ∉ A := fun p hp => by
    have := ((mB p).1 hp).2; rcases Relation.ReflTransGen.cases_tail this with h | ⟨_, _, h⟩
    · rw [h]; exact xA
    · exact h.2.1.2
  have Bcl : ∀ p ∈ B, ∀ q ∈ P, q ∉ A → Adj4 p q → q ∈ B := fun p hp q hq hqA hpq => (mB q).2 ⟨hq, ((mB p).1 hp).2.tail ⟨⟨((mB p).1 hp).1, BA p hp⟩, ⟨hq, hqA⟩, hpq⟩⟩
  have BP : B ⊆ P := filter_subset _ _
  have conB : Connected Adj4 B := by
    refine con_of xB fun φ h0 hs p hp => ?_
    have h := ((mB p).1 hp).2
    clear hp
    have : p ∈ B ∧ φ p := by
      induction h with
      | refl => exact ⟨xB, h0⟩
      | tail _ h ih => have := Bcl _ ih.1 _ h.2.1.1 h.2.1.2 h.2.2; exact ⟨this, hs _ ih.1 _ this h.2.2 ih.2⟩
    exact this.2
  have AsubB : ∀ p ∈ A, p ∈ P \ B := fun p hp => mem_sdiff.2 ⟨((mA p).1 hp).1, fun h => BA p h hp⟩
  have conR : Connected Adj4 (P \ B) := by
    refine con_of (AsubB o oA) fun φ h0 hs p hp => ?_
    have hA := Acon φ h0 fun p hp q hq h => hs p (AsubB p hp) q (AsubB q hq) h
    -- every cell of `P \ B` is reached from `A` outside `B`
    have key := con_ind (φ := fun p => p ∈ B ∨ (p ∈ P \ B ∧ φ p)) hP ho (Or.inr ⟨AsubB o oA, h0⟩) (fun p hp q hq hpq h => by
      by_cases hqB : q ∈ B
      · exact Or.inl hqB
      · have hq' := mem_sdiff.2 ⟨hq, hqB⟩
        rcases h with h | h
        · by_cases hqA : q ∈ A
          · exact Or.inr ⟨hq', hA q hqA⟩
          · exact absurd (Bcl p h q hq hqA hpq) hqB
        · exact Or.inr ⟨hq', hs p h.1 q hq' hpq h.2⟩) p (mem_sdiff.1 hp).1
    exact (key.resolve_left (mem_sdiff.1 hp).2).2
  -- the edge between `A` and `B`
  obtain ⟨y, hy, y', hy', hyy⟩ : ∃ y ∈ A, ∃ y' ∈ B, Adj4 y y' := by
    by_contra h
    push Not at h
    have := con_ind (φ := (· ∉ B)) hP ho (fun h' => BA o h' oA) (fun p hp q hq hpq hpB hqB => by
      by_cases hpA : p ∈ A
      · exact h p hpA q hqB hpq
      · exact hpB (Bcl q hqB p hp hpA (adj_symm hpq))) x hx
    exact this xB
  obtain ⟨k, hk⟩ : ∃ k : Fin 4, y' = y + dir k := by
    have := adj_iff.1 hyy
    rcases this with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
    · exact ⟨3, by ext <;> simp [dir] <;> omega⟩
    · exact ⟨1, by ext <;> simp [dir] <;> omega⟩
    · exact ⟨2, by ext <;> simp [dir] <;> omega⟩
    · exact ⟨0, by ext <;> simp [dir] <;> omega⟩
  subst hk
  exact ⟨y, k, B, AS y hy, fun h => BA _ hy' (Acl y hy _ (BP hy') h hyy), BP, conB, conR, AsubB o oA, AsubB y hy, hy', xB⟩

/-- the splitting inequality for general weights -/
theorem simon_w {u v w : ℕ → ℝ≥0∞} (hw : ∀ a b, w (a + b) ≤ u a * v b) {S : Finset Cell} (h0 : (0, 0) ∈ S) {x : Cell} (hx : x ∉ S) :
    Gw w x ≤ ∑ y ∈ S, ∑ k : Fin 4, if y + dir k ∈ S then 0 else Gw u y * Gw v (x - (y + dir k)) := by
  classical
  have ex : ∀ P : Px x, ∃ y k B, y ∈ S ∧ y + dir k ∉ S ∧ B ⊆ P.1 ∧ Connected Adj4 B ∧ Connected Adj4 (P.1 \ B) ∧ (0, 0) ∈ P.1 \ B ∧ y ∈ P.1 \ B ∧ y + dir k ∈ B ∧ x ∈ B := fun P => cut_edge P.2.1 P.2.2.1 h0 P.2.2.2 hx
  choose y k B a1 a2 a3 a4 a5 a6 a7 a8 a9 using ex
  let T := Σ e : Cell × Fin 4, Px e.1 × Px (x - (e.1 + dir e.2))
  let f : Px x → T := fun P => ⟨(y P, k P), ⟨P.1 \ B P, a5 P, a6 P, a7 P⟩, ⟨GS.tr (-(y P + dir (k P))) (B P), tr_con (a4 P) _, GS.mem_tr.2 (by have := a8 P; convert this using 1; ext <;> simp), GS.mem_tr.2 (by have := a9 P; convert this using 1; ext <;> simp <;> ring)⟩⟩
  have hf : Function.Injective f := fun P Q h => by
    have e1 : (y P, k P) = (y Q, k Q) := congrArg Sigma.fst h
    have e2 : P.1 \ B P = Q.1 \ B Q := congrArg (fun t : T => t.2.1.1) h
    have e3 : GS.tr (-(y P + dir (k P))) (B P) = GS.tr (-(y Q + dir (k Q))) (B Q) := congrArg (fun t : T => t.2.2.1) h
    obtain ⟨e4, e5⟩ := Prod.mk.inj e1
    rw [e4, e5] at e3
    have e6 := GS.tr_inj e3
    apply Subtype.ext
    rw [← sdiff_union_of_subset (a3 P), ← sdiff_union_of_subset (a3 Q), e2, e6]
  let F : T → ℝ≥0∞ := fun t => if t.1.1 ∈ S ∧ t.1.1 + dir t.1.2 ∉ S then u t.2.1.1.card * v t.2.2.1.card else 0
  have h1 : Gw w x ≤ ∑' P : Px x, F (f P) := by
    refine ENNReal.tsum_le_tsum fun P => ?_
    simp only [F, f]; rw [ite_eq_left ⟨a1 P, a2 P⟩, GS.tr_card]
    rw [← card_sdiff_add_card_eq_card (a3 P)]; exact hw _ _
  refine h1.trans ((ENNReal.tsum_comp_le_tsum_of_injective hf F).trans (le_of_eq ?_))
  rw [ENNReal.tsum_sigma']
  have h2 : ∀ e : Cell × Fin 4, ∑' t : Px e.1 × Px (x - (e.1 + dir e.2)), F ⟨e, t⟩ = if e.1 ∈ S ∧ e.1 + dir e.2 ∉ S then Gw u e.1 * Gw v (x - (e.1 + dir e.2)) else 0 := fun e => by
    simp only [F]
    split_ifs
    · rw [ENNReal.tsum_prod']; unfold Gw; simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    · simp
  simp only [h2]
  rw [ENNReal.tsum_prod', tsum_eq_sum (s := S) fun y hy => by simp [hy]]
  refine sum_congr rfl fun y hy => ?_
  rw [tsum_fintype]; refine sum_congr rfl fun k _ => ?_
  by_cases h : y + dir k ∈ S <;> simp [h, hy]

/-! ### finiteness -/

/-- all positioned animals that contain the origin -/
abbrev P0 := {P : Finset Cell // Connected Adj4 P ∧ (0, 0) ∈ P}

theorem P0_sum (f : ℕ → ℝ≥0∞) : ∑' P : P0, f P.1.card ≤ ∑' n : ℕ, (n * a n : ℕ) * f n := by
  classical
  rw [← (Equiv.sigmaFiberEquiv fun P : P0 => P.1.card).tsum_eq, ENNReal.tsum_sigma']
  refine ENNReal.tsum_le_tsum fun n => ?_
  have h1 : ∀ P : {P : P0 // P.1.card = n}, f (((Equiv.sigmaFiberEquiv fun P : P0 => P.1.card) ⟨n, P⟩).1.card) = f n := fun P => by rw [show ((Equiv.sigmaFiberEquiv fun P : P0 => P.1.card) ⟨n, P⟩) = P.1 from rfl, P.2]
  simp only [h1]
  let e : {P : P0 // P.1.card = n} ≃ (C0 n : Set (Finset Cell)) := ⟨fun P => ⟨P.1.1, mem_coe.2 (mem_C0.2 ⟨P.1.2.1, P.1.2.2, P.2⟩)⟩, fun P => ⟨⟨P.1, (mem_C0.1 (mem_coe.1 P.2)).1, (mem_C0.1 (mem_coe.1 P.2)).2.1⟩, (mem_C0.1 (mem_coe.1 P.2)).2.2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [e.tsum_eq (fun _ => f n), tsum_fintype, sum_const, nsmul_eq_mul]
  gcongr
  have : Fintype.card (C0 n : Set (Finset Cell)) = (C0 n).card := by simp
  rw [card_univ, this]; exact C0_card n

/-- the weights `z^n` -/
noncomputable def zw (z : ℝ) (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal (z ^ n)
theorem zw_add {z : ℝ} (hz : 0 ≤ z) (a b : ℕ) : zw z (a + b) = zw z a * zw z b := by unfold zw; rw [pow_add, ENNReal.ofReal_mul (by positivity)]

theorem geo_fin {z ρ : ℝ} (hz : 0 < z) (_hρ : 0 ≤ ρ) (h : z * Real.exp ρ < zc) : ∑' n : ℕ, (n * a n : ℕ) * (ENNReal.ofReal (n * (z ^ n * Real.exp (ρ * n)))) ≠ ⊤ := by
  have hzc := zc_pos
  set q := z * Real.exp ρ / zc with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := (div_lt_one hzc).2 h
  have hs : Summable fun n : ℕ => (n : ℝ) ^ 2 * q ^ n := summable_pow_mul_geometric_of_norm_lt_one 2 (by rwa [Real.norm_of_nonneg hq0])
  refine ne_top_of_le_ne_top hs.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum fun n => ?_)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := bb_le n
  unfold bb at h1
  have e : z ^ n * Real.exp (ρ * n) = q ^ n * zc ^ n := by rw [hq, div_pow, div_mul_cancel₀ _ (by positivity), mul_pow, ← Real.exp_nat_mul, mul_comm ρ]
  rw [e]; push_cast
  calc (n : ℝ) * a n * (n * (q ^ n * zc ^ n)) = (n : ℝ) ^ 2 * q ^ n * (a n * zc ^ n) := by ring
    _ ≤ (n : ℝ) ^ 2 * q ^ n * 1 := by gcongr
    _ = _ := mul_one _

theorem Gw_fin {z : ℝ} (hz : 0 < z) (h : z < zc) (x : Cell) : Gw (zw z) x ≠ ⊤ := by
  have h1 : Gw (zw z) x ≤ ∑' P : P0, zw z P.1.card := by
    let f : Px x → P0 := fun P => ⟨P.1, P.2.1, P.2.2.1⟩
    exact ENNReal.tsum_comp_le_tsum_of_injective (f := f) (fun P Q h => Subtype.ext (congrArg (fun t : P0 => t.1) h)) fun P : P0 => zw z P.1.card
  refine ne_top_of_le_ne_top (geo_fin hz le_rfl (by simpa using h)) (h1.trans ((P0_sum _).trans (ENNReal.tsum_le_tsum fun n => ?_)))
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0; simp
  · unfold zw; gcongr
    rw [zero_mul, Real.exp_zero, mul_one]; exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast h0)

theorem Gz_eq {z : ℝ} (hz : 0 < z) (x : Cell) : Gz z x = (Gw (zw z) x).toReal := by
  unfold Gz Gw zw; rw [ENNReal.tsum_toReal_eq fun _ => ENNReal.ofReal_ne_top]
  exact tsum_congr fun P => (ENNReal.toReal_ofReal (by positivity)).symm
theorem Gw_eq {z : ℝ} (hz : 0 < z) (h : z < zc) (x : Cell) : Gw (zw z) x = ENNReal.ofReal (Gz z x) := by rw [Gz_eq hz, ENNReal.ofReal_toReal (Gw_fin hz h x)]
theorem Gz_nn {z : ℝ} (hz : 0 < z) (x : Cell) : 0 ≤ Gz z x := by rw [Gz_eq hz]; exact ENNReal.toReal_nonneg

theorem simon_ineq {z : ℝ} (hz : 0 < z) (h : z < zc) {S : Finset Cell} (h0 : (0, 0) ∈ S) {x : Cell} (hx : x ∉ S) :
    Gz z x ≤ ∑ y ∈ S, ∑ k : Fin 4, if y + dir k ∈ S then 0 else Gz z y * Gz z (x - (y + dir k)) := by
  have h1 := simon_w (u := zw z) (v := zw z) (w := zw z) (fun a b => (zw_add hz.le a b).le) h0 hx
  have e : (∑ y ∈ S, ∑ k : Fin 4, if y + dir k ∈ S then 0 else Gw (zw z) y * Gw (zw z) (x - (y + dir k))) = ENNReal.ofReal (∑ y ∈ S, ∑ k : Fin 4, if y + dir k ∈ S then 0 else Gz z y * Gz z (x - (y + dir k))) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun y _ => sum_nonneg fun k _ => by split_ifs; exacts [le_rfl, mul_nonneg (Gz_nn hz _) (Gz_nn hz _)]]
    refine sum_congr rfl fun y _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun k _ => by split_ifs; exacts [le_rfl, mul_nonneg (Gz_nn hz _) (Gz_nn hz _)]]
    refine sum_congr rfl fun k _ => ?_
    split_ifs
    · simp
    · rw [Gw_eq hz h, Gw_eq hz h, ENNReal.ofReal_mul (Gz_nn hz _)]
  rw [e, Gw_eq hz h] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (sum_nonneg fun y _ => sum_nonneg fun k _ => by split_ifs; exacts [le_rfl, mul_nonneg (Gz_nn hz _) (Gz_nn hz _)])).1 h1

/-! ### the domain -/

noncomputable def eh (h : ℂ) (x : Cell) : ℝ := Real.exp (ip h (pt x))
theorem eh_pos (h : ℂ) (x : Cell) : 0 < eh h x := Real.exp_pos _
theorem eh_add (h : ℂ) (x y : Cell) : eh h (x + y) = eh h x * eh h y := by unfold eh; rw [← Real.exp_add]; congr 1; simp [ip, pt]; ring

/-- `χ` with general weights -/
noncomputable def chw (w : ℕ → ℝ≥0∞) (h : ℂ) : ℝ≥0∞ := ∑' x : Cell, Gw w x * ENNReal.ofReal (eh h x)

theorem Dz_iff {z : ℝ} (hz : 0 < z) (h : z < zc) (u : ℂ) : u ∈ Dz z ↔ chw (zw z) u ≠ ⊤ := by
  have e : ∀ x, Gw (zw z) x * ENNReal.ofReal (eh u x) = ENNReal.ofReal (Gz z x * Real.exp (ip u (pt x))) := fun x => by rw [Gw_eq hz h, ← ENNReal.ofReal_mul (Gz_nn hz x)]; rfl
  unfold Dz chw; simp only [e, Set.mem_setOf_eq]
  constructor
  · exact fun hs => hs.tsum_ofReal_ne_top
  · intro hs
    have := ENNReal.summable_toReal hs
    refine this.congr fun x => ?_
    exact ENNReal.toReal_ofReal (mul_nonneg (Gz_nn hz x) (Real.exp_pos _).le)

/-- exchange of the sums -/
theorem chw_eq (w : ℕ → ℝ≥0∞) (h : ℂ) : chw w h = ∑' P : P0, w P.1.card * ∑ x ∈ P.1, ENNReal.ofReal (eh h x) := by
  classical
  let e : (Σ x : Cell, Px x) ≃ Σ P : P0, {x // x ∈ P.1} := ⟨fun t => ⟨⟨t.2.1, t.2.2.1, t.2.2.2.1⟩, ⟨t.1, t.2.2.2.2⟩⟩, fun t => ⟨t.2.1, ⟨t.1.1, t.1.2.1, t.1.2.2, t.2.2⟩⟩, fun _ => rfl, fun _ => rfl⟩
  have h1 : chw w h = ∑' t : Σ x : Cell, Px x, w t.2.1.card * ENNReal.ofReal (eh h t.1) := by
    rw [ENNReal.tsum_sigma']; unfold chw Gw; exact tsum_congr fun x => ENNReal.tsum_mul_right.symm
  rw [h1, ← e.symm.tsum_eq, ENNReal.tsum_sigma']
  refine tsum_congr fun P => ?_
  rw [← sum_coe_sort P.1 fun x => ENNReal.ofReal (eh h x), mul_sum, tsum_fintype]; rfl

theorem PhiS_nn {z : ℝ} (hz : 0 < z) (S : Finset Cell) (h : ℂ) : 0 ≤ PhiS z S h := sum_nonneg fun y _ => sum_nonneg fun k _ => by split_ifs; exacts [le_rfl, mul_nonneg (Gz_nn hz _) (Real.exp_pos _).le]

theorem test_dom {z : ℝ} (hz : 0 < z) (hzc : z < zc) {S : Finset Cell} (h0 : (0, 0) ∈ S) {h : ℂ} (hS : PhiS z S h < 1) : h ∈ Dz z := by
  classical
  rw [Dz_iff hz hzc]
  -- truncated weights
  let wN : ℕ → ℕ → ℝ≥0∞ := fun N n => if n ≤ N then zw z n else 0
  set Φ : ℝ≥0∞ := ENNReal.ofReal (PhiS z S h) with hΦ
  set A : ℝ≥0∞ := ∑ x ∈ S, Gw (zw z) x * ENNReal.ofReal (eh h x) with hA
  have hAf : A ≠ ⊤ := (ENNReal.sum_lt_top.2 fun x _ => ENNReal.mul_lt_top (Gw_fin hz hzc x).lt_top ENNReal.ofReal_lt_top).ne
  have hΦ1 : Φ < 1 := by rw [hΦ, ← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 hS
  have hw : ∀ N a b, wN N (a + b) ≤ zw z a * wN N b := fun N a b => by
    simp only [wN]; split_ifs with h1 h2
    · exact (zw_add hz.le a b).le
    · omega
    · exact zero_le
    · simp
  have hle : ∀ N x, Gw (wN N) x ≤ Gw (zw z) x := fun N x => ENNReal.tsum_le_tsum fun P => by simp only [wN]; split_ifs; exacts [le_rfl, zero_le]
  have hfin : ∀ N, chw (wN N) h ≠ ⊤ := fun N => by
    rw [chw_eq]
    have hsub : ∑' P : P0, wN N P.1.card * ∑ x ∈ P.1, ENNReal.ofReal (eh h x) = ∑' Q : ((range (N + 1)).biUnion C0 : Finset (Finset Cell)), wN N Q.1.card * ∑ x ∈ Q.1, ENNReal.ofReal (eh h x) := by
      let f : ((range (N + 1)).biUnion C0 : Finset (Finset Cell)) → P0 := fun Q => ⟨Q.1, by obtain ⟨n, -, hn⟩ := mem_biUnion.1 Q.2; have := mem_C0.1 hn; exact ⟨this.1, this.2.1⟩⟩
      have hf : Function.Injective f := fun a b hab => Subtype.ext (congrArg (fun t : P0 => t.1) hab)
      rw [← hf.tsum_eq (f := fun P : P0 => wN N P.1.card * ∑ x ∈ P.1, ENNReal.ofReal (eh h x))]
      intro P hP
      by_contra hcon
      refine hP ?_
      have : ¬ P.1.card ≤ N := fun hc => hcon ⟨⟨P.1, mem_biUnion.2 ⟨P.1.card, mem_range.2 (by omega), mem_C0.2 ⟨P.2.1, P.2.2, rfl⟩⟩⟩, rfl⟩
      simp only [wN]; rw [ite_eq_right this, zero_mul]
    rw [hsub, tsum_fintype]
    refine (ENNReal.sum_lt_top.2 fun Q _ => ENNReal.mul_lt_top ?_ (ENNReal.sum_lt_top.2 fun _ _ => ENNReal.ofReal_lt_top)).ne
    simp only [wN]; split_ifs; exacts [ENNReal.ofReal_lt_top, ENNReal.zero_lt_top]
  -- the inequality for the truncated sums
  have key : ∀ N, chw (wN N) h ≤ A + Φ * chw (wN N) h := fun N => by
    have h1 : ∀ x, Gw (wN N) x * ENNReal.ofReal (eh h x) ≤ (if x ∈ S then Gw (zw z) x * ENNReal.ofReal (eh h x) else 0) +
        ∑ y ∈ S, ∑ k : Fin 4, (if y + dir k ∈ S then 0 else Gw (zw z) y * ENNReal.ofReal (eh h (y + dir k))) * (Gw (wN N) (x - (y + dir k)) * ENNReal.ofReal (eh h (x - (y + dir k)))) := fun x => by
      by_cases hx : x ∈ S
      · rw [ite_eq_left hx]; exact le_add_right (by gcongr; exact hle N x)
      · rw [ite_eq_right hx, zero_add]
        refine (mul_le_mul_left (simon_w (hw N) h0 hx) _).trans (le_of_eq ?_)
        rw [sum_mul]; refine sum_congr rfl fun y _ => ?_
        rw [sum_mul]; refine sum_congr rfl fun k _ => ?_
        split_ifs
        · simp
        · have e : eh h x = eh h (y + dir k) * eh h (x - (y + dir k)) := by rw [← eh_add]; congr 1; abel
          rw [e, ENNReal.ofReal_mul (eh_pos _ _).le]; ring
    refine (ENNReal.tsum_le_tsum h1).trans (le_of_eq ?_)
    rw [ENNReal.tsum_add]; congr 1
    · rw [tsum_eq_sum (s := S) fun x hx => by simp [hx]]; exact sum_congr rfl fun x hx => by simp [hx]
    · rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable, hΦ]
      unfold PhiS
      rw [ENNReal.ofReal_sum_of_nonneg fun y _ => sum_nonneg fun k _ => by split_ifs; exacts [le_rfl, mul_nonneg (Gz_nn hz _) (Real.exp_pos _).le], sum_mul]
      refine sum_congr rfl fun y _ => ?_
      rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable, ENNReal.ofReal_sum_of_nonneg fun k _ => by split_ifs; exacts [le_rfl, mul_nonneg (Gz_nn hz _) (Real.exp_pos _).le], sum_mul]
      refine sum_congr rfl fun k _ => ?_
      rw [ENNReal.tsum_mul_left]
      have e : ∑' x : Cell, Gw (wN N) (x - (y + dir k)) * ENNReal.ofReal (eh h (x - (y + dir k))) = chw (wN N) h := (Equiv.subRight (y + dir k)).tsum_eq fun x => Gw (wN N) x * ENNReal.ofReal (eh h x)
      rw [e]; congr 1
      split_ifs
      · simp
      · rw [Gw_eq hz hzc, ← ENNReal.ofReal_mul (Gz_nn hz _)]; rfl
  -- uniform bound
  have hbd : ∀ N, chw (wN N) h ≤ A / (1 - Φ) := fun N => by
    rw [ENNReal.le_div_iff_mul_le (Or.inl (tsub_pos_of_lt hΦ1).ne') (Or.inl (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)), ENNReal.mul_sub (fun _ _ => hfin N), mul_one, mul_comm]
    exact tsub_le_iff_right.2 (key N)
  refine ne_top_of_le_ne_top (ENNReal.div_ne_top hAf (tsub_pos_of_lt hΦ1).ne') ?_
  rw [chw_eq]
  rw [ENNReal.tsum_eq_iSup_sum]; refine iSup_le fun s => ?_
  refine le_trans ?_ (hbd (s.sup fun P => P.1.card))
  rw [chw_eq]
  refine le_trans (le_of_eq (sum_congr rfl fun P hP => ?_)) (ENNReal.sum_le_tsum s)
  simp only [wN]; rw [ite_eq_left (le_sup (f := fun P : P0 => P.1.card) hP)]

end Fences.LS

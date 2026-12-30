import Fences.Gs6

/-! Animals with many narrow lines are rare; thin animals have many narrow lines (E6). -/

namespace Fences.GS
open Finset

/-! ### the induction over the number of narrow lines -/

theorem choice_card (S : Finset ℤ) (k g : ℕ) (h : (k + 1) * g ≤ S.card) : g ≤ ({x ∈ S | k * g ≤ ({y ∈ S | x < y} : Finset ℤ).card} : Finset ℤ).card := by
  have h1 := card_filter_add_card_filter_not (s := S) (fun x => k * g ≤ ({y ∈ S | x < y} : Finset ℤ).card)
  have h2 : ({x ∈ S | ¬ k * g ≤ ({y ∈ S | x < y} : Finset ℤ).card} : Finset ℤ).card ≤ k * g := by
    set U := ({x ∈ S | ¬ k * g ≤ ({y ∈ S | x < y} : Finset ℤ).card} : Finset ℤ) with hU
    rcases U.eq_empty_or_nonempty with h0 | h0
    · rw [h0]; simp
    · obtain ⟨u, hu, hm⟩ := U.exists_min_image id h0
      have h3 : U ⊆ insert u ({y ∈ S | u < y} : Finset ℤ) := fun y hy => by
        have := hm y hy; simp only [id] at this
        rw [mem_insert, mem_filter]
        rcases this.eq_or_lt with h | h
        · exact Or.inl h.symm
        · exact Or.inr ⟨(mem_filter.1 hy).1, h⟩
      have h4 := card_le_card h3; have h5 := card_insert_le u ({y ∈ S | u < y} : Finset ℤ)
      have h6 := (mem_filter.1 hu).2; omega
  rw [Nat.add_mul, one_mul] at h; omega

open Classical in
/-- the weight of the animals with at most the cut 1 and at least `k g` narrow lines -/
noncomputable def Tk (z : ℝ) (M g k : ℕ) : ENNReal := ∑' P : An, if J1 P.1 ∧ k * g ≤ (nar M P.1).card then ENNReal.ofReal (z ^ P.1.card) else 0

theorem Tk_zero {z : ℝ} (hz : IsCrit z) (M g : ℕ) : Tk z M g 0 ≤ 2 := by
  have := class_sum hz (fun P => J1 P ∧ 0 * g ≤ (nar M P).card) 2 fun k f h => J1_len k f h.1
  unfold Tk
  refine le_trans (le_of_eq (tsum_congr fun P => ?_)) (this.trans (by norm_num))
  congr 1

/-- pairs of an animal and a line at which bars are inserted -/
def Idx (M g k : ℕ) : Set (An × ℤ) := {y | (J1 y.1.1 ∧ (k + 1) * g ≤ (nar M y.1.1).card) ∧ y.2 ∈ nar M y.1.1 ∧ k * g ≤ ({x ∈ nar M y.1.1 | y.2 < x} : Finset ℤ).card}

theorem Tk_low (z : ℝ) (M g k : ℕ) (c : ENNReal) : g * c * Tk z M g (k + 1) ≤ ∑' y : Idx M g k, c * ENNReal.ofReal (z ^ y.1.1.1.card) := by
  classical
  rw [_root_.tsum_subtype (Idx M g k) fun y : An × ℤ => c * ENNReal.ofReal (z ^ y.1.1.card), ENNReal.tsum_prod']
  unfold Tk
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun P => ?_
  by_cases h : J1 P.1 ∧ (k + 1) * g ≤ (nar M P.1).card
  · rw [ite_eq_left h]
    have h1 := choice_card _ _ _ h.2
    refine le_trans ?_ (ENNReal.sum_le_tsum ({x ∈ nar M P.1 | k * g ≤ ({y ∈ nar M P.1 | x < y} : Finset ℤ).card} : Finset ℤ))
    rw [Finset.sum_congr rfl fun x hx => Set.indicator_of_mem (show (P, x) ∈ Idx M g k from ⟨h, (mem_filter.1 hx).1, (mem_filter.1 hx).2⟩) _]
    simp only
    rw [sum_const, nsmul_eq_mul, mul_assoc]
    gcongr
  · rw [ite_eq_right h, mul_zero]; exact bot_le

theorem Tk_step {z : ℝ} (hz : IsCrit z) (M g k : ℕ) : g * ENNReal.ofReal (z ^ (2 * M)) * Tk z M g (k + 1) ≤ 3 * Tk z M g k := by
  classical
  refine (Tk_low z M g k _).trans ?_
  have hr : ∀ y : Idx M g k, ∃ a b, Rng y.1.1.1 y.1.2 a b := fun y =>
    have := (mem_nar.1 y.2.2.1).1; rng_ex y.1.1.2 this.1 this.2
  choose a b hr using hr
  have h1 : ∀ y : Idx M g k, 1 ≤ y.1.2 := fun y => (mem_nar.1 y.2.2.1).1.1
  have h2 : ∀ y : Idx M g k, y.1.2 < width y.1.1.1 := fun y => (mem_nar.1 y.2.2.1).1.2
  let e : Idx M g k → An × An := fun y => (⟨Lb y.1.1.1 y.1.2 (a y) (b y), Lb_an y.1.1.2 (h1 y) (h2 y) (hr y)⟩, ⟨Rb y.1.1.1 y.1.2 (a y) (b y), Rb_an y.1.1.2 (h1 y) (h2 y) (hr y)⟩)
  have he : Function.Injective e := fun y y' h => by
    have h3 := congrArg (fun x : An × An => x.1.1) h; have h4 := congrArg (fun x : An × An => x.2.1) h
    have := bars_inj y.1.1.2 (h1 y) (h2 y) (hr y) y'.1.1.2 (h1 y') (h2 y') (hr y') h3 h4
    exact Subtype.ext (Prod.ext (Subtype.ext this.1) this.2)
  let F : An → ENNReal := fun P => if J2 P.1 then ENNReal.ofReal (z ^ P.1.card) else 0
  let G : An → ENNReal := fun P => if J1 P.1 ∧ k * g ≤ (nar M P.1).card then ENNReal.ofReal (z ^ P.1.card) else 0
  have hle : ∀ y : Idx M g k, ENNReal.ofReal (z ^ (2 * M)) * ENNReal.ofReal (z ^ y.1.1.1.card) ≤ F (e y).1 * G (e y).2 := by
    intro y
    have hP := y.1.1.2
    have hJ := y.2.1.1
    have hn := (mem_nar.1 y.2.2.1).2
    have hF : F (e y).1 = ENNReal.ofReal (z ^ (e y).1.1.card) := ite_eq_left (Lb_J2 hP (h1 y) (h2 y) (hr y) hJ)
    have hG : G (e y).2 = ENNReal.ofReal (z ^ (e y).2.1.card) :=
      ite_eq_left ⟨Rb_J1 (h1 y) hJ, y.2.2.2.trans (Rb_nar hP (h1 y) (h2 y) (hr y) M)⟩
    rw [hF, hG, ← ENNReal.ofReal_mul (pow_nonneg hz.1.le _), ← ENNReal.ofReal_mul (pow_nonneg hz.1.le _), ← pow_add, ← pow_add]
    refine ENNReal.ofReal_le_ofReal (pow_le_pow_of_le_one hz.1.le hz.2.1.le ?_)
    have h3 := bars_card (P := y.1.1.1) (x := y.1.2) (a := a y) (b := b y)
    obtain ⟨p, hp, hp', hpa⟩ := (hr y).2.1; obtain ⟨q, hq, hq', hqb⟩ := (hr y).2.2
    have h4 := hn q hq p hp hq' hp'
    show (Lb y.1.1.1 y.1.2 (a y) (b y)).card + (Rb y.1.1.1 y.1.2 (a y) (b y)).card ≤ _
    omega
  refine (ENNReal.tsum_le_tsum hle).trans ((ENNReal.tsum_comp_le_tsum_of_injective he fun x : An × An => F x.1 * G x.2).trans ?_)
  rw [ENNReal.tsum_prod']
  simp_rw [ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_mul_right]
  have h5 : ∑' P : An, F P ≤ 3 := by exact_mod_cast class_sum hz J2 3 J2_len
  exact mul_le_mul_left h5 _

theorem Tk_bound {z : ℝ} (hz : IsCrit z) (M : ℕ) : ∃ g : ℕ, 1 ≤ g ∧ ∀ k, Tk z M g k ≤ ENNReal.ofReal (2 * (1 / 2) ^ k) := by
  have hp : 0 < z ^ (2 * M) := pow_pos hz.1 _
  obtain ⟨g, hg⟩ := exists_nat_ge (6 / z ^ (2 * M))
  have g0 : (0 : ℝ) < g := lt_of_lt_of_le (by positivity) hg
  refine ⟨g, by exact_mod_cast g0, fun k => ?_⟩
  induction k with
  | zero => simpa using Tk_zero hz M g
  | succ k ih =>
    have h6 : (6 : ENNReal) ≤ g * ENNReal.ofReal (z ^ (2 * M)) := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), show (6 : ENNReal) = ENNReal.ofReal 6 by simp]
      exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hp).1 hg)
    have h7 : 6 * Tk z M g (k + 1) ≤ 3 * ENNReal.ofReal (2 * (1 / 2) ^ k) :=
      (mul_le_mul_left h6 _).trans ((Tk_step hz M g k).trans (mul_le_mul_right ih _))
    have h8 : 3 * ENNReal.ofReal (2 * (1 / 2) ^ k) = 6 * ENNReal.ofReal (2 * (1 / 2) ^ (k + 1)) := by
      rw [show (6 : ENNReal) = ENNReal.ofReal 6 by simp, show (3 : ENNReal) = ENNReal.ofReal 3 by simp, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
      congr 1; ring
    rw [h8] at h7
    exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).1 h7

/-! ### thin animals have many narrow lines -/

theorem cross_ex {P : Finset Cell} (hP : IsAn P) {x : ℤ} (h1 : 1 ≤ x) (h2 : x < width P) : ∃ y, (x - 1, y) ∈ P ∧ (x, y) ∈ P := by
  by_contra hc
  push Not at hc
  obtain ⟨c, hc1, hc2⟩ := an_col_ex hP (by omega : 0 ≤ x) h2
  have := con_ind (φ := fun p => p.1 < x) hP.1 hP.2.1 (by simp only; omega) (fun p hp q hq hpq h => by
    show q.1 < x
    have h' : p.1 < x := h
    by_contra hq'
    rw [adj_iff] at hpq
    refine hc p.2 ?_ ?_
    · rwa [show (x - 1, p.2) = p from Prod.ext (by simp only; omega) rfl]
    · rwa [show (x, p.2) = q from Prod.ext (by simp only; omega) (by simp only; omega)]) c hc1
  have h' : c.1 < x := this
  omega

theorem nar_count {P : Finset Cell} (hP : IsAn P) (r : ℕ) (S : Finset (Finset Cell)) (h1 : ∀ A ∈ S, Connected Adj4 A ∧ A.card ≤ 4 * r)
    (h3 : S.biUnion id = P) : 3 * width P ≤ 2 * ∑ A ∈ S, width A - width P + (nar (8 * r) P).card + 1 + width P ∧
      3 * width P ≤ 2 * (∑ A ∈ S, width A) + (nar (8 * r) P).card + 1 := by
  classical
  set w := width P with hw
  let m : ℤ → ℕ := fun x => ({A ∈ S | x ∈ A.image Prod.fst} : Finset (Finset Cell)).card
  have hsum : ∑ A ∈ S, width A = ∑ x ∈ Finset.Ico (0 : ℤ) w, m x := by
    simp only [m, card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun A hA => ?_
    rw [← card_filter]; unfold width
    congr 1; ext x; rw [mem_filter, mem_Ico]
    refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
    obtain ⟨p, hp, rfl⟩ := mem_image.1 h
    exact an_col_lt hP (by rw [← h3]; exact mem_biUnion.2 ⟨A, hA, hp⟩)
  have hm : ∀ x ∈ Finset.Ico (0 : ℤ) w, 1 ≤ m x := fun x hx => by
    rw [mem_Ico] at hx
    obtain ⟨p, hp, rfl⟩ := an_col_ex hP hx.1 hx.2
    rw [← h3] at hp; obtain ⟨A, hA, hp⟩ := mem_biUnion.1 hp
    exact card_pos.2 ⟨A, mem_filter.2 ⟨hA, mem_image_of_mem _ hp⟩⟩
  let D : Finset ℤ := {x ∈ Finset.Ico (0 : ℤ) w | 2 ≤ m x}
  have hD : w + D.card ≤ ∑ A ∈ S, width A := by
    rw [hsum]
    have : ∑ x ∈ Finset.Ico (0 : ℤ) w, (1 + if 2 ≤ m x then 1 else 0) ≤ ∑ x ∈ Finset.Ico (0 : ℤ) w, m x := sum_le_sum fun x hx => by
      have := hm x hx; split_ifs <;> omega
    rw [sum_add_distrib, sum_const, Int.card_Ico, ← card_filter] at this
    simpa using this
  have hN : Finset.Ico (1 : ℤ) w ⊆ nar (8 * r) P ∪ (D ∪ D.image (· + 1)) := by
    intro x hx
    rw [mem_Ico] at hx
    rw [mem_union, mem_union]
    by_cases d1 : x ∈ D
    · exact Or.inr (Or.inl d1)
    by_cases d2 : x - 1 ∈ D
    · exact Or.inr (Or.inr (mem_image.2 ⟨_, d2, by simp⟩))
    left
    have e1 : m x ≤ 1 := by by_contra h; exact d1 (mem_filter.2 ⟨mem_Ico.2 ⟨by omega, hx.2⟩, by omega⟩)
    have e2 : m (x - 1) ≤ 1 := by by_contra h; exact d2 (mem_filter.2 ⟨mem_Ico.2 ⟨by omega, by omega⟩, by omega⟩)
    obtain ⟨y, y1, y2⟩ := cross_ex hP hx.1 hx.2
    have key : ∀ x', m x' ≤ 1 → (x', y) ∈ P → ∀ p ∈ P, p.1 = x' → p.2 - y < 4 * r ∧ y - p.2 < 4 * r := by
      intro x' hx' hy p hp hpx
      rw [← h3] at hy hp
      obtain ⟨A, hA, hy⟩ := mem_biUnion.1 hy; obtain ⟨B, hB, hp⟩ := mem_biUnion.1 hp
      have : A = B := card_le_one.1 hx' A (mem_filter.2 ⟨hA, mem_image.2 ⟨_, hy, rfl⟩⟩) B (mem_filter.2 ⟨hB, mem_image.2 ⟨p, hp, hpx⟩⟩)
      subst this
      have b1 := con_dist' (h1 A hA).1 hy hp; have b2 := con_dist' (h1 A hA).1 hp hy
      have := height_le A; have := (h1 A hA).2
      simp only at b1 b2; omega
    refine mem_nar.2 ⟨hx, fun p hp q hq hp' hq' => ?_⟩
    have a1 : p.2 - y < 4 * r := by
      rcases hp' with h | h
      · exact (key _ e2 y1 p hp h).1
      · exact (key _ e1 y2 p hp h).1
    have a2 : y - q.2 < 4 * r := by
      rcases hq' with h | h
      · exact (key _ e2 y1 q hq h).2
      · exact (key _ e1 y2 q hq h).2
    push_cast; omega
  have c1 := card_le_card hN
  have c2 := card_union_le (nar (8 * r) P) (D ∪ D.image (· + 1)); have c3 := card_union_le D (D.image (· + 1))
  have c4 : (D.image (· + 1)).card ≤ D.card := card_image_le
  rw [Int.card_Ico] at c1
  constructor <;> omega

/-! ### E6 -/

theorem geom_top {C x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) : ∑' n : ℕ, ENNReal.ofReal (C * x ^ n) < ⊤ :=
  ((summable_geometric_of_lt_one h0 h1).mul_left C).tsum_ofReal_lt_top

theorem thin_statement : ThinStatement := by
  classical
  intro z B δ hz hB ⟨κ, hκ, K', hK'⟩ hδ
  obtain ⟨r, hr, K, hK⟩ := cut_statement (κ / 2) (by linarith)
  obtain ⟨g, hg, hT⟩ := Tk_bound hz (8 * r)
  have g0 : (0 : ℝ) < g := by exact_mod_cast hg
  -- the exponent
  let c : ℝ := min (κ / 4) (Real.log (3 / 2) / (2 * g))
  have hl : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have c0 : 0 < c := lt_min (by linarith) (by positivity)
  have c1 : c ≤ κ / 4 := min_le_left _ _
  have c2 : Real.exp (2 * g * c) ≤ 3 / 2 := by
    rw [← Real.exp_log (show (0 : ℝ) < 3 / 2 by norm_num), Real.exp_le_exp]
    have : c ≤ Real.log (3 / 2) / (2 * g) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this; linarith
  refine ⟨c, c0, ?_⟩
  -- the exceptional class
  let X : Finset Cell → Prop := fun P => IsAn P ∧ P.card ≤ B * width P ∧ ∃ S : Finset (Finset Cell),
    (∀ A ∈ S, Connected Adj4 A ∧ A.card ≤ 4 * r) ∧ (∀ A ∈ S, ∀ B ∈ S, A ≠ B → Disjoint A B) ∧ S.biUnion id = P ∧ S.card * r ≤ P.card + r ∧
    9 / 8 * (width P : ℝ) ≤ ∑ A ∈ S, (width A : ℝ)
  have s1 : ∑' P : {P // X P}, ENNReal.ofReal (z ^ P.1.card * Real.exp (c * P.1.card)) < ⊤ := by
    rw [by_size X (fun P h => h.1) fun n => ENNReal.ofReal (z ^ n * Real.exp (c * n))]
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun n => ?_) (geom_top (C := |K| * K') (Real.exp_pos (-(κ / 4))).le (by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)))
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsub : ({P | X P ∧ P.card = n}.ncard : ℝ) ≤ K * Real.exp (κ / 2 * n) * cnt n (δ * n) := by
      refine le_trans ?_ (hK n (δ * n))
      refine Nat.cast_le.2 (Set.ncard_le_ncard ?_ ((an_finite n).subset fun P h => ⟨h.1, h.2.1⟩))
      rintro P ⟨⟨a1, a2, S, b1, b2, b3, b4, b5⟩, rfl⟩
      refine ⟨a1, rfl, S, b1, b2, b3, b4, le_trans ?_ b5⟩
      have hw : (0 : ℝ) ≤ width P := Nat.cast_nonneg _
      have hc : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
      rcases le_total δ 0 with h | h
      · nlinarith
      · nlinarith [mul_le_mul_of_nonneg_left a2 h, mul_le_mul_of_nonneg_right hδ.le hw]
    have h2 := hK' n
    have hz0 : 0 ≤ z ^ n := pow_nonneg hz.1.le _
    have hcz : 0 ≤ cnt n (δ * n) * z ^ n := by positivity
    calc ({P | X P ∧ P.card = n}.ncard : ℝ) * (z ^ n * Real.exp (c * n)) ≤ (K * Real.exp (κ / 2 * n) * cnt n (δ * n)) * (z ^ n * Real.exp (c * n)) := by gcongr
      _ = K * (Real.exp (κ / 2 * n) * Real.exp (c * n)) * (cnt n (δ * n) * z ^ n) := by ring
      _ ≤ |K| * (Real.exp (κ / 2 * n) * Real.exp (κ / 4 * n)) * (K' * Real.exp (-κ * n)) := by
          gcongr
          exact le_abs_self K
      _ = |K| * K' * Real.exp (-(κ / 4)) ^ n := by
          rw [← Real.exp_add, ← Real.exp_nat_mul]
          rw [show |K| * Real.exp (κ / 2 * n + κ / 4 * n) * (K' * Real.exp (-κ * n)) = |K| * K' * (Real.exp (κ / 2 * n + κ / 4 * n) * Real.exp (-κ * n)) by ring, ← Real.exp_add]
          congr 2; ring
  -- the animals with many narrow lines
  have s2 : ∑' k : ℕ, ∑' P : An, ENNReal.ofReal (Real.exp (2 * g * c * (k + 1))) * (if J1 P.1 ∧ k * g ≤ (nar (8 * r) P.1).card then ENNReal.ofReal (z ^ P.1.card) else 0) < ⊤ := by
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun k => ?_) (geom_top (C := 3) (x := 3 / 4) (by norm_num) (by norm_num))
    rw [ENNReal.tsum_mul_left]
    refine (mul_le_mul_right (hT k) _).trans ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have : Real.exp (2 * g * c * (k + 1)) = Real.exp (2 * g * c) ^ (k + 1) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [this]
    calc _ ≤ (3 / 2 : ℝ) ^ (k + 1) * (2 * (1 / 2) ^ k) := by gcongr
      _ = _ := by rw [pow_succ, show (3 / 4 : ℝ) = 3 / 2 * (1 / 2) by norm_num, mul_pow]; ring
  -- comparison
  unfold wt
  rw [ENNReal.tsum_comm] at s2
  let F1 : Finset Cell → ENNReal := Set.indicator {P | X P} fun P => ENNReal.ofReal (z ^ P.card * Real.exp (c * P.card))
  have s1' : ∑' P, F1 P < ⊤ := by rw [← _root_.tsum_subtype]; exact s1
  let F2 : An → ENNReal := fun P => ∑' k : ℕ, ENNReal.ofReal (Real.exp (2 * g * c * (k + 1))) * (if J1 P.1 ∧ k * g ≤ (nar (8 * r) P.1).card then ENNReal.ofReal (z ^ P.1.card) else 0)
  let i : {P // Irr P ∧ (P.card : ℝ) ≤ B * width P} → An := fun P => ⟨P.1, P.2.1.1⟩
  have hi : Function.Injective i := fun P Q h => Subtype.ext (congrArg (fun x : An => x.1) h)
  have hle : ∀ P : {P // Irr P ∧ (P.card : ℝ) ≤ B * width P}, ENNReal.ofReal (z ^ P.1.card * Real.exp (c * width P.1)) ≤ F1 P.1 + F2 (i P) := by
    rintro ⟨P, hP, hB'⟩
    simp only
    obtain ⟨S, b1, b2, b3, b4⟩ := partition_statement r P hr hP.1.1
    by_cases h : 9 / 8 * (width P : ℝ) ≤ ∑ A ∈ S, (width A : ℝ)
    · refine le_trans ?_ le_self_add
      simp only [F1]
      rw [Set.indicator_of_mem (show P ∈ {P | X P} from ⟨hP.1, hB', S, b1, b2, b3, b4, h⟩)]
      refine ENNReal.ofReal_le_ofReal ?_
      have := width_le P
      have hz0 : 0 ≤ z ^ P.card := pow_nonneg hz.1.le _
      gcongr
    · refine le_trans ?_ le_add_self
      push Not at h
      have h4 := (nar_count hP.1 r S b1 b3).2
      have h5 : 3 * (width P : ℝ) ≤ 2 * (∑ A ∈ S, (width A : ℝ)) + (nar (8 * r) P).card + 1 := by exact_mod_cast h4
      set k := (nar (8 * r) P).card / g with hk
      have h6 : k * g ≤ (nar (8 * r) P).card := Nat.div_mul_le_self _ _
      have h7 : ((nar (8 * r) P).card : ℝ) + 1 ≤ g * (k + 1) := by
        have := Nat.lt_div_mul_add (a := (nar (8 * r) P).card) (b := g) hg
        rw [← hk] at this
        have h8 : (nar (8 * r) P).card + 1 ≤ g * (k + 1) := by rw [mul_add, mul_comm g k]; omega
        exact_mod_cast h8
      refine le_trans ?_ (ENNReal.le_tsum k)
      rw [ite_eq_left ⟨irr_J1 hP, h6⟩, ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
      refine ENNReal.ofReal_le_ofReal ?_
      have hz0 : 0 ≤ z ^ P.card := pow_nonneg hz.1.le _
      gcongr ?_ * _
      rw [Real.exp_le_exp]
      have : (width P : ℝ) ≤ 2 * (g * (k + 1)) := by have : (0 : ℝ) ≤ width P := Nat.cast_nonneg _; linarith
      calc c * (width P : ℝ) ≤ c * (2 * (g * (k + 1))) := by gcongr
        _ = _ := by ring
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum hle) ?_
  rw [ENNReal.tsum_add]
  refine ENNReal.add_lt_top.2 ⟨?_, ?_⟩
  · exact lt_of_le_of_lt (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective F1) s1'
  · exact lt_of_le_of_lt (ENNReal.tsum_comp_le_tsum_of_injective hi F2) s2

end Fences.GS

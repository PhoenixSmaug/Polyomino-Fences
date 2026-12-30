import Fences.LsD8

/-! [Proposition 21.8 (b)] and [Lemma 21.6] -/

namespace Fences.LS
open Finset GS Filter Topology

theorem fil_compl (𝒞 : Set (Set Cell)) {n : ℕ} (hn : 1 ≤ n) : Pr n (fun P => fil P ∈ 𝒞ᶜ) = 1 - Pr n (fun P => fil P ∈ 𝒞) := by
  have h : (FV 𝒞ᶜ n).card + (FV 𝒞 n).card = a n := by
    rw [← FA_card, ← card_union_of_disjoint]
    · congr 1; ext P; rw [mem_union, mem_FV, mem_FV, mem_FA, Set.mem_compl_iff]; tauto
    · rw [disjoint_left]; intro P h1 h2; exact (mem_FV.1 h1).2 (mem_FV.1 h2).2
  have ha : (0 : ℝ) < a n := by exact_mod_cast a_pos hn
  rw [Pr_eq, Pr_eq, eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq ha.ne']; exact_mod_cast h

theorem phicond_statement : PhiCondStatement := by
  intro hyp κ hκ
  set η := min (κ / 2) (1 / 2) with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ κ / 2 := min_le_left _ _
  obtain ⟨K, n₁, hK⟩ := hyp η hη0
  obtain ⟨C, n₂, hP⟩ := phi_statement
  set D := 2 * |K| + 2 * |C| with hD
  have hD0 : 0 ≤ D := by positivity
  have e1 : ∀ᶠ n : ℕ in atTop, -(Real.log n) ^ 2 ≤ Real.log η :=
    ((tendsto_neg_atTop_atBot.comp ((tendsto_pow_atTop two_ne_zero).comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))).eventually_le_atBot (Real.log η))
  obtain ⟨n₃, hn₃⟩ := eventually_atTop.1 (e1.and (eventually_ge_atTop (n₁ + n₂ + 1 + ⌈D⌉₊)))
  -- one step
  have one : ∀ j ≥ n₃, ∀ 𝒞 : Set (Set Cell), η ≤ Pr j (fun P => fil P ∈ 𝒞) → |Pr (j + 1) (fun P => fil P ∈ 𝒞) - Pr j (fun P => fil P ∈ 𝒞)| ≤ D / j := by
    intro j hj 𝒞 hp
    obtain ⟨f1, f2⟩ := hn₃ j hj
    have hj0 : (1 : ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
    have hjD : D ≤ j := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈D⌉₊ ≤ j))
    have h1 := (hP j (by omega) 𝒞 (le_trans (by rwa [← Real.le_log_iff_exp_le hη0]) hp)).1
    have h2 := hK j (by omega) 𝒞 hp
    set x := Pr j (fun P => fil P ∈ 𝒞)
    set y := Pr (j + 1) (fun P => fil P ∈ 𝒞)
    set E := ExC j (fun P => fil P ∈ 𝒞) phiH / Ex j phiH
    have hx : 0 < x := hη0.trans_le hp
    have hx1 : x ≤ 1 := Pr_le_one _ _
    have h1' : |y / x / E - 1| ≤ |C| / j := h1.trans (by gcongr; exact le_abs_self _)
    have h2' : |E - 1| ≤ |K| / j := h2.trans (by gcongr; exact le_abs_self _)
    have hE : E ≠ 0 := by
      intro h0; rw [h0] at h2'; norm_num at h2'
      rw [le_div_iff₀ (by linarith)] at h2'
      have := abs_nonneg C; have := abs_nonneg K; linarith
    have hCj : 0 ≤ |C| / j := by positivity
    have hK1 : |K| / j ≤ 1 := by rw [div_le_one (by linarith)]; have := abs_nonneg C; have := abs_nonneg K; linarith
    have e2 : y - x = x * ((y / x / E - 1) * E + (E - 1)) := by field_simp; ring
    have h3 : |E| ≤ 2 := by have := abs_sub_abs_le_abs_sub E 1; rw [abs_one] at this; linarith
    rw [e2, abs_mul, abs_of_pos hx]
    have h4 : |(y / x / E - 1) * E + (E - 1)| ≤ |C| / j * 2 + |K| / j := (abs_add_le _ _).trans (add_le_add (by rw [abs_mul]; gcongr) h2')
    have h5 : D / j = 2 * (|K| / j) + 2 * (|C| / j) := by rw [hD]; ring
    have hKj : 0 ≤ |K| / j := by positivity
    rw [h5]
    calc x * |(y / x / E - 1) * E + (E - 1)| ≤ 1 * |(y / x / E - 1) * E + (E - 1)| := by gcongr
      _ ≤ _ := by linarith
  -- one direction
  have dir1 : ∀ n ≥ n₃, ∀ k : ℕ, (k : ℝ) ≤ κ / (2 * (D + 1)) * n → ∀ 𝒞 : Set (Set Cell), Pr n (fun P => fil P ∈ 𝒞) - Pr (n + k) (fun P => fil P ∈ 𝒞) ≤ κ := by
    intro n hn k hk 𝒞
    have hn1 : 1 ≤ n := by have := (hn₃ n hn).2; omega
    have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    by_cases hc : Pr n (fun P => fil P ∈ 𝒞) ≤ κ
    · have := Pr_nonneg (n + k) (fun P => fil P ∈ 𝒞); linarith
    push Not at hc
    have hkD : k * (D / n) ≤ κ / 2 := by
      calc (k : ℝ) * (D / n) ≤ κ / (2 * (D + 1)) * n * (D / n) := by gcongr
        _ = κ / 2 * (D / (D + 1)) := by field_simp
        _ ≤ κ / 2 * 1 := by gcongr; rw [div_le_one (by linarith)]; linarith
        _ = _ := mul_one _
    have key : ∀ i : ℕ, i ≤ k → Pr n (fun P => fil P ∈ 𝒞) - i * (D / n) ≤ Pr (n + i) (fun P => fil P ∈ 𝒞) := by
      intro i
      induction i with
      | zero => intro _; simp
      | succ i ih =>
        intro hi
        have h1 := ih (by omega)
        have h2 : (i : ℝ) * (D / n) ≤ k * (D / n) := by gcongr; omega
        have h3 := one (n + i) (by omega) 𝒞 (by linarith)
        have h4 : D / ((n + i : ℕ) : ℝ) ≤ D / n := by gcongr; omega
        have h5 := (abs_le.1 h3).1
        rw [show n + (i + 1) = n + i + 1 from rfl]; push_cast; linarith
    have := key k le_rfl; linarith
  refine ⟨κ / (2 * (D + 1)), by positivity, n₃, fun n hn k hk 𝒞 => ?_⟩
  have hn1 : 1 ≤ n := by have := (hn₃ n hn).2; omega
  have h1 := dir1 n hn k hk 𝒞
  have h2 := dir1 n hn k hk 𝒞ᶜ
  rw [fil_compl 𝒞 hn1, fil_compl 𝒞 (by omega : 1 ≤ n + k)] at h2
  rw [abs_le]; constructor <;> linarith

/-! ### symmetric pieces -/

theorem hole_insert_other {P : Finset Cell} {x y : Cell} (_hx : IsHole P x) (hy : IsHole P y) (h : y ≠ x) : IsHole (insert x P) y :=
  ⟨by rw [mem_insert, not_or]; exact ⟨h, hy.1⟩, fun z hz => mem_insert_of_mem (hy.2 z hz)⟩

theorem fixed_fill {n : ℕ} (X : Finset Cell) : ∀ P ∈ Fixed n, (∀ x ∈ X, IsHole P x) → P ∪ X ∈ Fixed (n + X.card) := by
  classical
  induction X using Finset.induction_on with
  | empty => intro P hP _; simpa using hP
  | insert x X hx ih =>
    intro P hP h
    have h1 := ih P hP fun y hy => h y (mem_insert_of_mem hy)
    have h2 : IsHole (P ∪ X) x := by
      have := h x (mem_insert_self _ _)
      exact ⟨by rw [mem_union, not_or]; exact ⟨this.1, hx⟩, fun z hz => mem_union_left _ (this.2 z hz)⟩
    have := fixed_insert h1 h2
    rw [card_insert_of_notMem hx, union_insert, ← add_assoc]; exact this

theorem sym_inj (s x y : Bool) : Function.Injective (sym s x y) := by
  intro p q h
  cases s <;> cases x <;> cases y <;> simp [sym, Prod.ext_iff] at h ⊢ <;> omega
theorem sym_adj8 (s x y : Bool) (p q : Cell) : Adj8 (sym s x y p) (sym s x y q) ↔ Adj8 p q := by
  unfold Adj8; simp only [abs_le, ne_eq, Prod.ext_iff]
  cases s <;> cases x <;> cases y <;> simp only [sym] <;> simp <;> omega

/-- fixed points of a nontrivial symmetry with a translation: one coordinate determines the point -/
theorem fix_line {s x y : Bool} (h : (s, x, y) ≠ (false, false, false)) (t : Cell) :
    (∀ p q, sym s x y p + t = p → sym s x y q + t = q → p.1 = q.1 → p = q) ∨ (∀ p q, sym s x y p + t = p → sym s x y q + t = q → p.2 = q.2 → p = q) := by
  cases s <;> cases x <;> cases y <;> simp [sym, Prod.ext_iff] at h ⊢ <;> first | (left; intros; omega) | (right; intros; omega)

/-- a subset that is disjoint from its image -/
theorem free_part {H : Finset Cell} {γ : Cell → Cell} (hγ : Function.Injective γ) (hH : ∀ x ∈ H, γ x ≠ x) : ∃ T ⊆ H, (∀ x ∈ T, γ x ∉ T) ∧ H.card ≤ 3 * T.card := by
  obtain ⟨T, hT, hmax⟩ := (H.powerset.filter fun T => ∀ x ∈ T, γ x ∉ T).exists_max_image card ⟨∅, by simp⟩
  rw [mem_filter, mem_powerset] at hT
  refine ⟨T, hT.1, hT.2, ?_⟩
  have h : H ⊆ T ∪ T.image γ ∪ H.filter fun x => γ x ∈ T := by
    intro x hx
    by_contra hcon
    simp only [mem_union, mem_image, mem_filter, not_or, not_exists, not_and] at hcon
    obtain ⟨⟨h1, h2⟩, h3⟩ := hcon
    have h4 := hmax (insert x T) (mem_filter.2 ⟨mem_powerset.2 (insert_subset hx hT.1), fun z hz => by
      rw [mem_insert, not_or]
      rcases mem_insert.1 hz with rfl | hz
      · exact ⟨hH _ hx, h3 hx⟩
      · exact ⟨h2 z hz, hT.2 z hz⟩⟩)
    rw [card_insert_of_notMem h1] at h4; omega
  have h1 : (H.filter fun x => γ x ∈ T).card ≤ T.card := card_le_card_of_injOn γ (fun x hx => (mem_filter.1 hx).2) hγ.injOn
  have h2 : (T.image γ).card ≤ T.card := card_image_le
  have := (card_le_card h).trans (card_union_le _ _)
  have := card_union_le T (T.image γ)
  omega

/-- large binomial coefficients -/
theorem choose_big {c R : ℝ} (hc : 0 < c) (hR : 1 ≤ R) : ∃ η : ℝ, 0 < η ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n ≥ n₀ → ∀ m : ℕ, c * n ≤ m → R ^ ⌈η * n⌉₊ ≤ m.choose ⌈η * n⌉₊ ∧ (⌈η * n⌉₊ : ℝ) ≤ n := by
  set η := min (c / (6 * R)) (1 / 2) with hη
  have hη0 : 0 < η := by positivity
  refine ⟨η, hη0, ⌈1 / η⌉₊ + 1, fun n hn m hm => ?_⟩
  have hn0 : 1 / η ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈1 / η⌉₊ ≤ n))
  rw [div_le_iff₀ hη0] at hn0
  set k := ⌈η * n⌉₊
  have k1 : η * n ≤ k := Nat.le_ceil _
  have hnn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have k2 : (k : ℝ) ≤ 2 * (η * n) := by have := Nat.ceil_lt_add_one (show 0 ≤ η * n by positivity); linarith
  have k0 : (1 : ℝ) ≤ k := by linarith
  have h1 : η ≤ c / (6 * R) := min_le_left _ _
  have h2 : η ≤ 1 / 2 := min_le_right _ _
  have h3 : η * R ≤ c / 6 := by
    calc η * R ≤ c / (6 * R) * R := by gcongr
      _ = _ := by field_simp
  have hηc : η ≤ c / 6 := by nlinarith
  have q1 : η * n ≤ c / 6 * n := by gcongr
  have q2 : 0 ≤ c * n := by positivity
  have q3 : η * n ≤ 1 / 2 * n := by gcongr
  refine ⟨?_, by linarith⟩
  have hkm : (k : ℝ) ≤ m := by linarith
  have hkm' : k ≤ m + 1 := by have : k ≤ m := by { exact_mod_cast hkm }
                              omega
  refine le_trans ?_ (Nat.pow_le_choose (α := ℝ) k m)
  rw [Nat.cast_sub hkm']
  have h4 : (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast Nat.factorial_le_pow k
  rw [le_div_iff₀ (by exact_mod_cast k.factorial_pos)]
  refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans ?_
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  push_cast
  calc R * k ≤ R * (2 * (η * n)) := by gcongr
    _ = 2 * (η * R) * n := by ring
    _ ≤ 2 * (c / 6) * n := by gcongr
    _ ≤ c * n - c / 6 * 2 * n := by nlinarith
    _ ≤ _ := by nlinarith

/-- the property of [Lemma 21.6] -/
def Smt (P : Finset Cell) : Prop := ∃ s x y, (s, x, y) ≠ (false, false, false) ∧ ∃ t : Cell, P = P.image fun p => sym s x y p + t

theorem box {n : ℕ} {P : Finset Cell} (hP : P ∈ Fixed n) {p : Cell} (hp : p ∈ P) : 0 ≤ p.1 ∧ p.1 < n ∧ 0 ≤ p.2 ∧ p.2 < n := by
  obtain ⟨⟨h1, h2⟩, h3, ⟨a, ha, ha0⟩, b, hb, hb0⟩ := hP
  have := con_dist h2 ha hp; have := con_dist' h2 hb hp
  have := width_le P; have := height_le P; have := h3 p hp
  omega

theorem sym_count (n i m : ℕ) (B : Finset (Finset Cell)) (hB : ∀ P ∈ B, P ∈ Fixed n ∧ Smt P ∧ ∀ s x y t, (s, x, y) ≠ (false, false, false) → P = P.image (fun p => sym s x y p + t) → m ≤ (((SpF true P).filter fun p => sym s x y p + t ≠ p).card + 2) / 3) :
    B.card * m.choose i ≤ a (n + i) * (8 * (4 * n + 1) ^ 2) := by
  classical
  have ex : ∀ P ∈ B, ∃ (g : (Bool × Bool × Bool) × Cell) (T : Finset Cell), P = P.image (fun p => sym g.1.1 g.1.2.1 g.1.2.2 p + g.2) ∧ T ⊆ SpF true P ∧ m ≤ T.card ∧ (∀ x ∈ T, sym g.1.1 g.1.2.1 g.1.2.2 x + g.2 ∉ T) := by
    intro P hP
    obtain ⟨h1, ⟨s, x, y, h2, t, h3⟩, h4⟩ := hB P hP
    obtain ⟨T, t1, t2, t3⟩ := free_part (γ := fun p => sym s x y p + t) (fun p q h => sym_inj s x y (add_right_cancel h)) (H := (SpF true P).filter fun p => sym s x y p + t ≠ p) fun p hp => (mem_filter.1 hp).2
    exact ⟨((s, x, y), t), T, h3, t1.trans (filter_subset _ _), by have := h4 s x y t h2 h3; omega, t2⟩
  choose! g T g1 g2 g3 g4 using ex
  have h1 : B.card * m.choose i ≤ (B.sigma fun P => powersetCard i (T P)).card := by
    rw [card_sigma, ← smul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun P hP => ?_
    rw [card_powersetCard]; exact Nat.choose_le_choose _ (g3 P hP)
  let U : Finset (Finset Cell × ((Bool × Bool × Bool) × Cell)) := FA (n + i) ×ˢ (univ ×ˢ (Icc (-(2 * n) : ℤ) (2 * n) ×ˢ Icc (-(2 * n) : ℤ) (2 * n)))
  have hU : U.card = a (n + i) * (8 * (4 * n + 1) ^ 2) := by
    have e : (2 * (n : ℤ) + 1 - -(2 * n)).toNat = 4 * n + 1 := by omega
    simp only [U, card_product, FA_card, Int.card_Icc, e, card_univ, Fintype.card_prod, Fintype.card_bool]; ring
  rw [← hU]
  refine h1.trans (card_le_card_of_injOn (fun x => (x.1 ∪ x.2, g x.1)) ?_ ?_)
  · rintro ⟨P, X⟩ hx
    obtain ⟨hP, hX⟩ := mem_sigma.1 (mem_coe.1 hx)
    obtain ⟨hXT, hXi⟩ := mem_powersetCard.1 hX
    simp only at hP hXT hXi
    have hF := (hB P hP).1
    refine mem_coe.2 (mem_product.2 ⟨mem_FA.2 ?_, mem_product.2 ⟨mem_univ _, ?_⟩⟩)
    · rw [← hXi]; exact fixed_fill X P hF fun x hx => sp_true.1 (mem_SpF.1 (g2 P hP (hXT hx)))
    · obtain ⟨p, hp⟩ := hF.1.2.1
      have hq : sym (g P).1.1 (g P).1.2.1 (g P).1.2.2 p + (g P).2 ∈ P := by
        have e := mem_image_of_mem (fun p => sym (g P).1.1 (g P).1.2.1 (g P).1.2.2 p + (g P).2) hp
        rw [← g1 P hP] at e; exact e
      have b1 := box hF hp; have b2 := box hF hq
      simp only [Prod.fst_add, Prod.snd_add] at b2
      have b3 : |(sym (g P).1.1 (g P).1.2.1 (g P).1.2.2 p).1| ≤ n ∧ |(sym (g P).1.1 (g P).1.2.1 (g P).1.2.2 p).2| ≤ n := by
        rw [abs_le, abs_le]
        generalize (g P).1.1 = s; generalize (g P).1.2.1 = x; generalize (g P).1.2.2 = y
        cases s <;> cases x <;> cases y <;> simp only [sym] <;> simp <;> omega
      rw [abs_le, abs_le] at b3
      simp only [mem_product, mem_Icc]; omega
  · rintro ⟨P, X⟩ hx ⟨P', X'⟩ hx' h
    have sub : ∀ P X, (⟨P, X⟩ : (_ : Finset Cell) × Finset Cell) ∈ B.sigma (fun P => powersetCard i (T P)) →
        P = (P ∪ X).filter (fun p => sym (g P).1.1 (g P).1.2.1 (g P).1.2.2 p + (g P).2 ∈ P ∪ X) ∧ X = (P ∪ X) \ P := by
      intro P X h
      obtain ⟨hP, hX⟩ := mem_sigma.1 h
      obtain ⟨hXT, hXi⟩ := mem_powersetCard.1 hX
      simp only at hP hXT
      have hh : ∀ x ∈ T P, IsHole P x := fun x hx => sp_true.1 (mem_SpF.1 (g2 P hP hx))
      set γ : Cell → Cell := fun p => sym (g P).1.1 (g P).1.2.1 (g P).1.2.2 p + (g P).2 with hγ
      have hγi : Function.Injective γ := fun p q h => sym_inj _ _ _ (add_right_cancel h)
      have hγP : ∀ p, γ p ∈ P ↔ p ∈ P := fun p => by
        constructor
        · intro h; rw [g1 P hP] at h; obtain ⟨q, hq, e⟩ := mem_image.1 h; rwa [← hγi e]
        · intro h; rw [g1 P hP]; exact mem_image_of_mem _ h
      constructor
      · ext p
        show p ∈ P ↔ p ∈ (P ∪ X).filter (fun p => γ p ∈ P ∪ X)
        rw [mem_filter, mem_union, mem_union]
        constructor
        · exact fun h => ⟨Or.inl h, Or.inl ((hγP p).2 h)⟩
        · rintro ⟨h | h, h'⟩
          · exact h
          · rcases h' with h' | h'
            · exact (hγP p).1 h'
            · exact absurd (hXT h') (g4 P hP p (hXT h))
      · ext p; rw [Finset.mem_sdiff, mem_union]
        have := fun h : p ∈ X => (hh p (hXT h)).1
        tauto
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨a1, a2⟩ := sub _ _ (mem_coe.1 hx); obtain ⟨b1, b2⟩ := sub _ _ (mem_coe.1 hx')
    rw [h1, h2, ← b1] at a1
    subst a1
    rw [h1, ← b2] at a2
    rw [a2]

end Fences.LS

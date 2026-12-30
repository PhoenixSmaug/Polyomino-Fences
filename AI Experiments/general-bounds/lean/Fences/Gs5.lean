import Fences.Gs4
import Mathlib.Analysis.Subadditive
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.Tuple.Basic

/-! Critical weight (E4), factorisation into irreducible animals, generating functions, `q ≤ 1` (E5). -/

namespace Fences.GS
open Finset Filter Topology

/-! ### Fekete -/

theorem cnt_pos {n : ℕ} (h : 1 ≤ n) : 1 ≤ cnt n 0 := (cnt_row h).trans (cnt_mono n (Nat.cast_nonneg n))

theorem single_an : IsAn {(0, 0)} := ⟨con_single _, mem_singleton_self _, fun p hp => by rw [mem_singleton.1 hp]; exact lx_refl _⟩

theorem cnt_two : 2 ≤ cnt 2 0 := by
  rw [cnt_zero]
  have h1 : IsAn {(0, 0), (0, 1)} := ⟨con_union (con_single (0, 0)) (con_single (0, 1)) (mem_singleton_self _) (mem_singleton_self _) (by rw [adj_iff]; simp),
    by simp, fun p hp => by simp at hp; rcases hp with rfl | rfl <;> simp [Lx]⟩
  have h2 : IsAn {(0, 0), (1, 0)} := ⟨con_union (con_single (0, 0)) (con_single (1, 0)) (mem_singleton_self _) (mem_singleton_self _) (by rw [adj_iff]; simp),
    by simp, fun p hp => by simp at hp; rcases hp with rfl | rfl <;> simp [Lx]⟩
  have h3 : ({(0, 0), (0, 1)} : Finset Cell) ≠ {(0, 0), (1, 0)} := by decide
  refine (Set.ncard_pair h3).ge.trans (Set.ncard_le_ncard ?_ (an_finite 2))
  rintro P (rfl | rfl)
  · exact ⟨h1, by decide⟩
  · exact ⟨h2, by decide⟩

theorem crit_statement : CritStatement := by
  let u : ℕ → ℝ := fun n => -Real.log (cnt n 0)
  have u0 : u 0 = 0 := by
    have : cnt 0 0 = 0 := by
      rw [cnt_zero, Set.ncard_eq_zero (an_finite 0)]
      ext P; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, card_eq_zero]
      rintro h rfl; exact absurd h.ne (by simp)
    simp [u, this]
  have hu : Subadditive u := by
    intro m n
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [u0]; simp
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [u0]; simp
    have h1 : (1 : ℝ) ≤ cnt m 0 := by exact_mod_cast cnt_pos hm
    have h2 : (1 : ℝ) ≤ cnt n 0 := by exact_mod_cast cnt_pos hn
    have h3 : (cnt m 0 : ℝ) * cnt n 0 ≤ cnt (m + n) 0 := by have := cnt_mul m n 0 0; rw [add_zero] at this; exact_mod_cast this
    simp only [u]
    rw [← neg_add, neg_le_neg_iff, ← Real.log_mul (by linarith) (by linarith)]
    exact Real.log_le_log (by nlinarith) h3
  have hb : BddBelow (Set.range fun n => u n / n) := by
    refine ⟨-Real.log 25, ?_⟩
    rintro _ ⟨n, rfl⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Real.log_nonneg]
    have h2 : (1 : ℝ) ≤ cnt n 0 := by exact_mod_cast cnt_pos hn
    have h3 : (cnt n 0 : ℝ) ≤ 25 ^ n := by exact_mod_cast cnt_growth n
    have h4 := Real.log_le_log (by linarith) h3
    rw [Real.log_pow] at h4
    have : (0 : ℝ) < n := by exact_mod_cast hn
    simp only [u]
    rw [le_div_iff₀ this]; linarith
  have hL : ∀ n, 1 ≤ n → hu.lim * n ≤ u n := fun n hn => by
    have := hu.lim_le_div hb (n := n) (by omega)
    rwa [le_div_iff₀ (by exact_mod_cast hn)] at this
  refine ⟨Real.exp hu.lim, Real.exp_pos _, ?_, ?_, ?_⟩
  · have h1 := hL 2 (by norm_num)
    have h2 : (2 : ℝ) ≤ cnt 2 0 := by exact_mod_cast cnt_two
    have h3 := Real.log_pos (show (1 : ℝ) < cnt 2 0 by linarith)
    simp only [u] at h1; push_cast at h1
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
  · intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have := cnt_growth 0; simpa using this
    have h2 : (1 : ℝ) ≤ cnt n 0 := by exact_mod_cast cnt_pos hn
    have := hL n hn
    rw [← Real.exp_nat_mul]
    calc (cnt n 0 : ℝ) * Real.exp (n * hu.lim) = Real.exp (Real.log (cnt n 0) + n * hu.lim) := by rw [Real.exp_add, Real.exp_log (by linarith)]
      _ ≤ 1 := by rw [Real.exp_le_one_iff]; simp only [u] at this; linarith
  · intro ε hε
    have h1 := (tendsto_order.1 (hu.tendsto_lim hb)).2 (hu.lim + ε) (by linarith)
    obtain ⟨n₀, hn⟩ := eventually_atTop.1 h1
    refine ⟨max n₀ 1, fun n h => ?_⟩
    have h0 : 1 ≤ n := (le_max_right _ _).trans h
    have h3 := hn n ((le_max_left _ _).trans h)
    have h2 : (1 : ℝ) ≤ cnt n 0 := by exact_mod_cast cnt_pos h0
    rw [div_lt_iff₀ (by exact_mod_cast h0)] at h3
    rw [← Real.exp_nat_mul]
    calc Real.exp (-ε * n) ≤ Real.exp (Real.log (cnt n 0) + n * hu.lim) := by
          rw [Real.exp_le_exp]; simp only [u] at h3; linarith
      _ = _ := by rw [Real.exp_add, Real.exp_log (by linarith)]

/-! ### factorisation -/

theorem irr_iff {P : Finset Cell} : Irr P ↔ IsAn P ∧ ∀ Q R, IsAn Q → IsAn R → P ≠ glue Q R := by
  unfold Irr
  refine and_congr_right fun _ => ⟨fun h Q R hQ hR he => h ⟨Q, R, hQ, hR, (isGlue_iff hQ.ne).2 he⟩, ?_⟩
  rintro h ⟨Q, R, hQ, hR, he⟩; exact h Q R hQ hR ((isGlue_iff hQ.ne).1 he)

theorem factor_ex : ∀ (N : ℕ) (P : Finset Cell), P.card = N → IsAn P → ∃ l : List (Finset Cell), l ≠ [] ∧ (∀ X ∈ l, Irr X) ∧ gl l = P := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro P hN hP
  by_cases h : Irr P
  · exact ⟨[P], by simp, by simpa using h, rfl⟩
  · have : ∃ Q R, IsAn Q ∧ IsAn R ∧ P = glue Q R := by
      by_contra hc; push Not at hc; exact h (irr_iff.2 ⟨hP, fun Q R hQ hR => hc Q R hQ hR⟩)
    obtain ⟨Q, R, hQ, hR, rfl⟩ := this
    have hc := glue_card hQ hR
    have := card_pos.2 hQ.ne; have := card_pos.2 hR.ne
    obtain ⟨l, l1, l2, l3⟩ := ih _ (by omega) Q rfl hQ
    obtain ⟨l', l1', l2', l3'⟩ := ih _ (by omega) R rfl hR
    refine ⟨l ++ l', by simp [l1], fun X hX => (List.mem_append.1 hX).elim (l2 X) (l2' X), ?_⟩
    have key : ∀ m : List (Finset Cell), m ≠ [] → (∀ X ∈ m, Irr X) → gl (m ++ l') = glue (gl m) (gl l') := by
      intro m
      induction m with
      | nil => intro h; exact absurd rfl h
      | cons X m ihm =>
        intro _ hm
        rcases eq_or_ne m [] with rfl | hne
        · rw [List.singleton_append, gl_cons X l1']; rfl
        · have hm' := fun Y (hY : Y ∈ m) => hm Y (List.mem_cons_of_mem _ hY)
          rw [List.cons_append, gl_cons X (by simp [hne]), gl_cons X hne, ihm hne hm',
            glue_assoc (hm X (by simp)).1 (gl_spec m hne fun Y hY => (hm' Y hY).1).1]
    rw [key l l1 l2, l3, l3']

theorem factor_unique : ∀ l l' : List (Finset Cell), l ≠ [] → l' ≠ [] → (∀ X ∈ l, Irr X) → (∀ X ∈ l', Irr X) → gl l = gl l' → l = l'
  | [], _, h, _, _, _, _ => absurd rfl h
  | _ :: _, [], _, h, _, _, _ => absurd rfl h
  | [X], [X'], _, _, _, _, h => by simpa [gl] using h
  | [X], X' :: Y' :: l', _, _, h1, h2, h => by
    exact absurd h ((irr_iff.1 (h1 X (by simp))).2 _ _ (h2 X' (by simp)).1 (gl_spec (Y' :: l') (by simp) fun Z hZ => (h2 Z (List.mem_cons_of_mem _ hZ)).1).1)
  | X :: Y :: l, [X'], _, _, h1, h2, h => by
    exact absurd h.symm ((irr_iff.1 (h2 X' (by simp))).2 _ _ (h1 X (by simp)).1 (gl_spec (Y :: l) (by simp) fun Z hZ => (h1 Z (List.mem_cons_of_mem _ hZ)).1).1)
  | X :: Y :: l, X' :: Y' :: l', _, _, h1, h2, h => by
    have a := h1 X (by simp); have a' := h2 X' (by simp)
    have b := fun Z (hZ : Z ∈ Y :: l) => h1 Z (List.mem_cons_of_mem _ hZ)
    have b' := fun Z (hZ : Z ∈ Y' :: l') => h2 Z (List.mem_cons_of_mem _ hZ)
    have c := (gl_spec (Y :: l) (by simp) fun Z hZ => (b Z hZ).1).1
    have c' := (gl_spec (Y' :: l') (by simp) fun Z hZ => (b' Z hZ).1).1
    rw [gl_cons X (by simp), gl_cons X' (by simp)] at h
    rcases lt_trichotomy (width X) (width X') with hw | hw | hw
    · obtain ⟨S, hS, h3, -⟩ := glue_levi a.1 c a'.1 c' h hw
      exact absurd h3 ((irr_iff.1 a').2 _ _ a.1 hS)
    · have := glue_cancel a.1 c a'.1 c' h hw
      rw [this.1, factor_unique (Y :: l) (Y' :: l') (by simp) (by simp) b b' this.2]
    · obtain ⟨S, hS, h3, -⟩ := glue_levi a'.1 c' a.1 c h.symm hw
      exact absurd h3 ((irr_iff.1 a).2 _ _ a'.1 hS)

/-! ### generating functions -/

abbrev An := {P : Finset Cell // IsAn P}
abbrev Ir := {P : Finset Cell // Irr P}

/-- the product of `k+1` irreducible animals -/
noncomputable def prodF (x : Σ k : ℕ, Fin (k + 1) → Ir) : An :=
  ⟨gl (List.ofFn fun i => (x.2 i).1), (gl_spec _ (by simp) fun X hX => by
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hX; exact (x.2 i).2.1).1⟩

theorem prodF_bij : Function.Bijective prodF := by
  constructor
  · rintro ⟨k, f⟩ ⟨k', f'⟩ h
    have h1 := congrArg Subtype.val h
    simp only [prodF] at h1
    have h2 := factor_unique _ _ (by simp) (by simp) (fun X hX => by obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hX; exact (f i).2)
      (fun X hX => by obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hX; exact (f' i).2) h1
    have h3 := congrArg List.length h2
    simp only [List.length_ofFn, Nat.add_right_cancel_iff] at h3
    subst h3
    have h4 := List.ofFn_injective h2
    congr 1; funext i; exact Subtype.ext (congrFun h4 i)
  · rintro ⟨P, hP⟩
    obtain ⟨l, l1, l2, rfl⟩ := factor_ex _ P rfl hP
    have hl : 0 < l.length := List.length_pos_iff.2 l1
    refine ⟨⟨l.length - 1, fun i => ⟨l.get (i.cast (by omega)), l2 _ (List.get_mem _ _)⟩⟩, Subtype.ext ?_⟩
    simp only [prodF]
    congr 1
    refine List.ext_getElem (by rw [List.length_ofFn]; omega) fun i h1 h2 => by simp only [List.getElem_ofFn]; rfl

theorem gen0 (F : Finset Cell → ENNReal) : ∑' P : An, F P.1 = ∑' k : ℕ, ∑' f : Fin (k + 1) → Ir, F (gl (List.ofFn fun i => (f i).1)) := by
  rw [← (Equiv.ofBijective prodF prodF_bij).tsum_eq, ENNReal.tsum_sigma']; rfl

theorem tsum_fin_pow {ι : Type*} (g : ι → ENNReal) : ∀ k : ℕ, ∑' f : Fin k → ι, ∏ i, g (f i) = (∑' x, g x) ^ k
  | 0 => by simp [tsum_fintype]
  | k + 1 => by
    rw [← (Fin.consEquiv fun _ : Fin (k + 1) => ι).tsum_eq, ENNReal.tsum_prod']
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    simp_rw [ENNReal.tsum_mul_left]
    rw [tsum_fin_pow g k, ENNReal.tsum_mul_right, pow_succ']

theorem gl_mult (g : Finset Cell → ENNReal) (hg : ∀ P Q, IsAn P → IsAn Q → g (glue P Q) = g P * g Q) :
    ∀ l : List (Finset Cell), l ≠ [] → (∀ X ∈ l, IsAn X) → g (gl l) = (l.map g).prod
  | [], h, _ => absurd rfl h
  | [X], _, _ => by simp [gl]
  | X :: Y :: l, _, h => by
    have h' := fun Z (hZ : Z ∈ Y :: l) => h Z (List.mem_cons_of_mem _ hZ)
    rw [gl_cons X (by simp), hg _ _ (h X (by simp)) (gl_spec _ (by simp) h').1, gl_mult g hg (Y :: l) (by simp) h']; simp

theorem gen (g : Finset Cell → ENNReal) (hg : ∀ P Q, IsAn P → IsAn Q → g (glue P Q) = g P * g Q) (c : ℕ → ENNReal) :
    ∑' k : ℕ, ∑' f : Fin (k + 1) → Ir, c k * g (gl (List.ofFn fun i => (f i).1)) = ∑' k : ℕ, c k * (∑' P : Ir, g P.1) ^ (k + 1) := by
  refine tsum_congr fun k => ?_
  rw [ENNReal.tsum_mul_left, ← tsum_fin_pow]
  congr 1
  refine tsum_congr fun f => ?_
  rw [gl_mult g hg _ (by simp) fun X hX => by obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hX; exact (f i).2.1]
  rw [List.map_ofFn, List.prod_ofFn]; rfl

theorem gen1 (g : Finset Cell → ENNReal) (hg : ∀ P Q, IsAn P → IsAn Q → g (glue P Q) = g P * g Q) :
    ∑' P : An, g P.1 = ∑' k : ℕ, (∑' P : Ir, g P.1) ^ (k + 1) := by
  rw [gen0]; simpa using gen g hg fun _ => 1

theorem geom_lt_one {q : ENNReal} (h : ∑' k : ℕ, q ^ (k + 1) ≠ ⊤) : q < 1 := by
  by_contra hq
  push Not at hq
  refine h (top_le_iff.1 ?_)
  rw [← ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) (one_ne_zero)]
  exact ENNReal.tsum_le_tsum fun k => one_le_pow₀ hq

/-- a sum over animals that depends only on the size -/
theorem by_size (X : Finset Cell → Prop) (hX : ∀ P, X P → IsAn P) (h : ℕ → ENNReal) :
    ∑' P : {P // X P}, h P.1.card = ∑' n : ℕ, ({P | X P ∧ P.card = n}.ncard : ENNReal) * h n := by
  rw [← (Equiv.sigmaFiberEquiv fun P : {P // X P} => P.1.card).tsum_eq, ENNReal.tsum_sigma']
  refine tsum_congr fun n => ?_
  have hf : {P | X P ∧ P.card = n}.Finite := (an_finite n).subset fun P hP => ⟨hX P hP.1, hP.2⟩
  let e : {x : {P // X P} // x.1.card = n} ≃ {P | X P ∧ P.card = n} :=
    ⟨fun x => ⟨x.1.1, x.1.2, x.2⟩, fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩, fun _ => rfl, fun _ => rfl⟩
  have h1 : ∀ x : {x : {P // X P} // x.1.card = n}, h ((Equiv.sigmaFiberEquiv fun P : {P // X P} => P.1.card) ⟨n, x⟩).1.card = h n := fun x => by
    rw [show ((Equiv.sigmaFiberEquiv fun P : {P // X P} => P.1.card) ⟨n, x⟩) = x.1 from rfl, x.2]
  rw [tsum_congr h1, ← e.symm.tsum_eq, ENNReal.tsum_const]
  congr 1
  rw [ENat.card_coe_set_eq, ← hf.cast_ncard_eq]; simp

theorem ofReal_mult (z : ℝ) (hz : 0 < z) (P Q : Finset Cell) (hP : IsAn P) (hQ : IsAn Q) :
    ENNReal.ofReal (z ^ (glue P Q).card) = ENNReal.ofReal (z ^ P.card) * ENNReal.ofReal (z ^ Q.card) := by
  rw [← ENNReal.ofReal_mul (by positivity), glue_card hP hQ, pow_add]

theorem irr_lt {z z' : ℝ} (hz : IsCrit z) (h0 : 0 < z') (h1 : z' < z) : ∑' P : Ir, ENNReal.ofReal (z' ^ P.1.card) < 1 := by
  apply geom_lt_one
  rw [← gen1 (fun P => ENNReal.ofReal (z' ^ P.card)) (ofReal_mult z' h0), by_size IsAn (fun _ h => h) (fun n => ENNReal.ofReal (z' ^ n))]
  have hs : Summable fun n : ℕ => (z' / z) ^ n := summable_geometric_of_lt_one (by have := hz.1; positivity) ((div_lt_one hz.1).2 h1)
  refine ne_top_of_le_ne_top hs.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum fun n => ?_)
  rw [← cnt_zero, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 := hz.2.2.1 n
  have h3 : z' ^ n = (z' / z) ^ n * z ^ n := by rw [← mul_pow, div_mul_cancel₀ _ hz.1.ne']
  have h4 : 0 ≤ (z' / z) ^ n := by have := hz.1; positivity
  rw [h3]; nlinarith

theorem irr_statement : IrrStatement := by
  intro z hz
  unfold wt
  simp only [mul_one]
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun P _ => pow_nonneg hz.1.le _, ENNReal.ofReal_le_one]
  have hc : Continuous fun x : ℝ => ∑ P ∈ s, x ^ P.1.card := by fun_prop
  refine le_of_tendsto (hc.continuousWithinAt (s := Set.Iio z) (x := z)) ?_
  filter_upwards [Ioo_mem_nhdsLT hz.1] with x hx
  rw [← ENNReal.ofReal_le_one, ENNReal.ofReal_sum_of_nonneg fun P _ => pow_nonneg hx.1.le _]
  exact (ENNReal.sum_le_tsum s).trans (irr_lt hz hx.1 hx.2).le

end Fences.GS

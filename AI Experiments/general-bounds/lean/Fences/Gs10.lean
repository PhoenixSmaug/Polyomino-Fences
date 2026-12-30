import Fences.Gs9
import Mathlib.Probability.StrongLaw
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProbabilityMassFunction.Basic

/-! Independent irreducible animals, law of large numbers, contradiction (E8). -/

namespace Fences.GS
open Finset Filter Topology MeasureTheory ProbabilityTheory

instance : MeasurableSpace Ir := ⊤
instance : DiscreteMeasurableSpace Ir := ⟨fun _ => trivial⟩

/-- the distribution of the irreducible animals -/
noncomputable def pm (z : ℝ) (h : ∑' P : Ir, ENNReal.ofReal (z ^ P.1.card) = 1) : PMF Ir :=
  ⟨fun P => ENNReal.ofReal (z ^ P.1.card), h ▸ ENNReal.summable.hasSum⟩

/-- the distribution of a sequence of independent irreducible animals -/
noncomputable def nu (z : ℝ) (h : ∑' P : Ir, ENNReal.ofReal (z ^ P.1.card) = 1) : Measure (ℕ → Ir) :=
  Measure.infinitePi fun _ : ℕ => (pm z h).toMeasure

/-! ### representation of animals by sequences -/

theorem rep_fin {k : ℕ} (f : Fin (k + 1) → Ir) : ∃ ω : ℕ → Ir, (∀ i : Fin (k + 1), ω i = f i) ∧ gl (List.ofFn fun i => (f i).1) = Gw ω k := by
  refine ⟨fun i => if h : i < k + 1 then f ⟨i, h⟩ else f 0, fun i => by simp [i.2], ?_⟩
  rw [← Gw_eq]; congr 2; funext i; simp [i.2]

theorem rep_ex {P : Finset Cell} (hP : IsAn P) : ∃ x : ℕ × (ℕ → Ir), Gw x.2 x.1 = P := by
  obtain ⟨⟨k, f⟩, h⟩ := prodF_bij.2 ⟨P, hP⟩
  obtain ⟨ω, -, h2⟩ := rep_fin f
  exact ⟨(k, ω), h2.symm.trans (congrArg Subtype.val h)⟩

/-- the sequences with the same first `k+1` members as `ω₀` -/
def Cy (ω₀ : ℕ → Ir) (k : ℕ) : Set (ℕ → Ir) := Set.pi (range (k + 1) : Finset ℕ) fun i => {ω₀ i}

theorem Cy_meas (ω₀ : ℕ → Ir) (k : ℕ) : MeasurableSet (Cy ω₀ k) := MeasurableSet.pi (Finset.countable_toSet _) fun _ _ => MeasurableSet.of_discrete

theorem Gw_congr {ω ω' : ℕ → Ir} : ∀ {k : ℕ}, (∀ i < k + 1, ω i = ω' i) → Gw ω k = Gw ω' k
  | 0, h => by simp only [Gw]; rw [h 0 (by omega)]
  | k + 1, h => by simp only [Gw]; rw [h (k + 1) (by omega), Gw_congr fun i hi => h i (by omega)]

theorem mem_Cy {ω₀ ω : ℕ → Ir} {k : ℕ} : ω ∈ Cy ω₀ k ↔ ∀ i < k + 1, ω i = ω₀ i := by simp [Cy, Set.mem_pi]

theorem Sz_mono (ω : ℕ → Ir) {i j : ℕ} (h : i < j) : Sz ω i < Sz ω j := by
  unfold Sz
  refine sum_lt_sum_of_subset (range_subset_range.2 h.le) (mem_range.2 h) (by simp) (card_pos.2 (ω i).2.1.ne) fun _ _ _ => Nat.zero_le _

/-- different animals of the same size have disjoint cylinders -/
theorem Cy_disj {ω₀ ω₁ : ℕ → Ir} {k l : ℕ} (h : (Gw ω₀ k).card = (Gw ω₁ l).card) (hne : Gw ω₀ k ≠ Gw ω₁ l) : Disjoint (Cy ω₀ k) (Cy ω₁ l) := by
  rw [Set.disjoint_left]
  intro ω h0 h1
  have e0 := Gw_congr (mem_Cy.1 h0); have e1 := Gw_congr (mem_Cy.1 h1)
  rw [← e0, ← e1] at h hne
  rw [Gw_card, Gw_card] at h
  rcases lt_trichotomy k l with hkl | hkl | hkl
  · have := Sz_mono ω (show k + 1 < l + 1 by omega); omega
  · exact hne (by rw [hkl])
  · have := Sz_mono ω (show l + 1 < k + 1 by omega); omega

section
variable {z : ℝ} (hz : IsCrit z) (hq : ∑' P : Ir, ENNReal.ofReal (z ^ P.1.card) = 1)

instance : IsProbabilityMeasure (nu z hq) := by unfold nu; infer_instance

include hz in
theorem Cy_nu (ω₀ : ℕ → Ir) (k : ℕ) : nu z hq (Cy ω₀ k) = ENNReal.ofReal (z ^ (Gw ω₀ k).card) := by
  unfold nu Cy
  rw [Measure.infinitePi_pi _ (fun _ _ => MeasurableSet.of_discrete), Gw_card, Sz, ← prod_pow_eq_pow_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ => pow_nonneg hz.1.le _]
  refine prod_congr rfl fun i _ => ?_
  rw [PMF.toMeasure_apply_singleton _ _ MeasurableSet.of_discrete]; rfl

/-- law of large numbers for a function of the members -/
theorem lln (g : Ir → ℝ) (hg : Integrable g (pm z hq).toMeasure) :
    ∃ m : ℝ, ∀ᵐ ω ∂(nu z hq), Tendsto (fun n : ℕ => (∑ i ∈ range n, g (ω i)) / n) atTop (𝓝 m) := by
  have hgm : Measurable g := measurable_from_top
  have hmp : ∀ i : ℕ, MeasurePreserving (Function.eval i) (nu z hq) (pm z hq).toMeasure := fun i => measurePreserving_eval_infinitePi (fun _ : ℕ => (pm z hq).toMeasure) i
  have h1 : Integrable (fun ω : ℕ → Ir => g (ω 0)) (nu z hq) := ((hmp 0).integrable_comp hgm.aestronglyMeasurable).2 hg
  have h2 : iIndepFun (fun (i : ℕ) (ω : ℕ → Ir) => g (ω i)) (nu z hq) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => (pm z hq).toMeasure) (X := fun _ => g) fun _ => hgm
  have h3 : ∀ i : ℕ, IdentDistrib (fun ω : ℕ → Ir => g (ω i)) (fun ω : ℕ → Ir => g (ω 0)) (nu z hq) (nu z hq) := fun i => by
    have : IdentDistrib (Function.eval i) (Function.eval 0) (nu z hq) (nu z hq) :=
      ⟨(hmp i).aemeasurable, (hmp 0).aemeasurable, by rw [(hmp i).map_eq, (hmp 0).map_eq]⟩
    exact this.comp hgm
  exact ⟨_, strong_law_ae_real (fun (i : ℕ) (ω : ℕ → Ir) => g (ω i)) h1 (fun i j hij => h2.indepFun hij) h3⟩

theorem integrable_of (hz0 : 0 < z) (hm : ∑' P : Ir, ENNReal.ofReal (z ^ P.1.card * P.1.card) < ⊤) (g : Ir → ℝ) (hg : ∀ P, |g P| ≤ P.1.card) :
    Integrable g (pm z hq).toMeasure := by
  refine ⟨measurable_from_top.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_countable']
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun P => ?_) hm
  rw [PMF.toMeasure_apply_singleton _ _ MeasurableSet.of_discrete, mul_comm, ENNReal.ofReal_mul (pow_nonneg hz0.le _)]
  refine mul_le_mul_right ?_ _
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hg P)

theorem bound_of_tendsto {s : ℕ → ℝ} {m ε : ℝ} (hε : 0 < ε) (h : Tendsto (fun n : ℕ => s n / n) atTop (𝓝 m)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, |s k - k * m| ≤ ε * k + C := by
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 h ε hε
  refine ⟨∑ k ∈ range (K + 1), |s k - k * m|, sum_nonneg fun _ _ => abs_nonneg _, fun k => ?_⟩
  by_cases hk : k < K + 1
  · have := single_le_sum (f := fun k : ℕ => |s k - k * m|) (fun _ _ => abs_nonneg _) (mem_range.2 hk)
    have : (0 : ℝ) ≤ ε * k := by positivity
    linarith
  · have h0 : 0 ≤ ∑ k ∈ range (K + 1), |s k - k * m| := sum_nonneg fun _ _ => abs_nonneg _
    have h1 := hK k (by omega)
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    rw [Real.dist_eq] at h1
    have : |s k - k * m| = |s k / k - m| * k := by
      rw [← abs_of_pos hk0, ← abs_mul, abs_of_pos hk0]; congr 1; field_simp
    rw [this]; nlinarith

include hz in
theorem near_ex (hm : ∑' P : Ir, ENNReal.ofReal (z ^ P.1.card * P.1.card) < ⊤) :
    ∃ m d : ℝ, 1 ≤ m ∧ ∀ ε : ℝ, 0 < ε → ∀ η : ENNReal, 0 < η → ∃ C : ℕ, 1 < nu z hq {ω | Near m d ε C ω} + η := by
  obtain ⟨m, h1⟩ := lln hq (fun P => P.1.card) (integrable_of hq hz.1 hm _ fun P => by simp)
  obtain ⟨d, h2⟩ := lln hq (fun P => (tp P.1).2) (integrable_of hq hz.1 hm _ fun P => by
    exact_mod_cast an_height P.2.1 (tp_spec P.2.1.ne).1)
  refine ⟨m, d, ?_, fun ε hε η hη => ?_⟩
  · obtain ⟨ω, hω⟩ := h1.exists
    refine ge_of_tendsto hω (eventually_atTop.2 ⟨1, fun n hn => ?_⟩)
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    rw [le_div_iff₀ hn0, one_mul]
    have := Sz_ge ω n; unfold Sz at this
    exact_mod_cast this
  · have hmono : Monotone fun C : ℕ => {ω | Near m d ε C ω} := fun C C' h ω hω k => by
      have h' : (C : ℝ) ≤ C' := by exact_mod_cast h
      exact ⟨(hω k).1.trans (by linarith), (hω k).2.trans (by linarith)⟩
    have hU : nu z hq (⋃ C : ℕ, {ω | Near m d ε C ω}) = 1 := by
      have hae : ∀ᵐ ω ∂(nu z hq), ω ∈ ⋃ C : ℕ, {ω | Near m d ε C ω} := by
        filter_upwards [h1, h2] with ω a1 a2
        obtain ⟨C1, c1, b1⟩ := bound_of_tendsto hε a1
        obtain ⟨C2, c2, b2⟩ := bound_of_tendsto hε a2
        obtain ⟨C, hC⟩ := exists_nat_ge (C1 + C2)
        refine Set.mem_iUnion.2 ⟨C, fun k => ⟨?_, ?_⟩⟩
        · have := b1 k; unfold Sz; push_cast; linarith
        · have := b2 k; unfold Dz; push_cast; linarith
      exact (measure_congr (eventuallyEqSet_univ.2 hae)).trans measure_univ
    rw [hmono.measure_iUnion] at hU
    have : 1 - η < ⨆ C : ℕ, nu z hq {ω | Near m d ε C ω} := by
      rw [hU]; exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hη.ne'
    obtain ⟨C, hC⟩ := lt_iSup_iff.1 this
    refine ⟨C, ?_⟩
    by_contra hcon
    push Not at hcon
    exact absurd hC (not_lt.2 (ENNReal.le_sub_of_add_le_right (ne_top_of_le_ne_top ENNReal.one_ne_top (le_add_self.trans hcon)) hcon))

/-- few animals are not typical -/
theorem nontyp {m d ε : ℝ} {C : ℕ} (hz : IsCrit z) (hm : 0 ≤ m) (hε : 0 ≤ ε) {η : ℝ} (hη : 0 ≤ η) (h : 1 < nu z hq {ω | Near m d ε C ω} + ENNReal.ofReal η) (n : ℕ) :
    ({P | (IsAn P ∧ P.card = n) ∧ ¬ Typ m d ε (3 * C + m + |d|) P}.ncard : ℝ) * z ^ n ≤ η := by
  have hf : {P | (IsAn P ∧ P.card = n) ∧ ¬ Typ m d ε (3 * C + m + |d|) P}.Finite := (an_finite n).subset fun P h => h.1
  set T := {P | (IsAn P ∧ P.card = n) ∧ ¬ Typ m d ε (3 * C + m + |d|) P} with hT
  have hrep : ∀ P : Finset Cell, ∃ x : ℕ × (ℕ → Ir), IsAn P → Gw x.2 x.1 = P := fun P => by
    by_cases hP : IsAn P
    · obtain ⟨x, hx⟩ := rep_ex hP; exact ⟨x, fun _ => hx⟩
    · exact ⟨(0, fun _ => ⟨{(0, 0)}, irr_iff.2 ⟨single_an, fun Q R hQ hR he => by
        have := congrArg card he; rw [glue_card hQ hR, card_singleton] at this
        have := card_pos.2 hQ.ne; have := card_pos.2 hR.ne; omega⟩⟩), fun h => absurd h hP⟩
  choose x hx using hrep
  have hx' : ∀ P ∈ hf.toFinset, Gw (x P).2 (x P).1 = P := fun P hP => hx P (hf.mem_toFinset.1 hP).1.1
  have hc : ∀ P ∈ hf.toFinset, P.card = n := fun P hP => (hf.mem_toFinset.1 hP).1.2
  have h1 : nu z hq (⋃ P ∈ hf.toFinset, Cy (x P).2 (x P).1) = ENNReal.ofReal (T.ncard * z ^ n) := by
    rw [measure_biUnion_finset (fun P hP Q hQ hPQ => Cy_disj (by rw [hx' P hP, hx' Q hQ, hc P hP, hc Q hQ]) (by rwa [hx' P hP, hx' Q hQ])) fun _ _ => Cy_meas _ _]
    rw [sum_congr rfl fun P hP => by rw [Cy_nu hz hq, hx' P hP, hc P hP]]
    rw [sum_const, nsmul_eq_mul, Set.ncard_eq_toFinset_card _ hf, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have h2 : Disjoint (⋃ P ∈ hf.toFinset, Cy (x P).2 (x P).1) {ω | Near m d ε C ω} := by
    rw [Set.disjoint_left]
    intro ω h0 hN
    obtain ⟨P, hP, h0⟩ := Set.mem_iUnion₂.1 h0
    have := near_typ hm hε (Nat.cast_nonneg C) hN (x P).1
    rw [Gw_congr (mem_Cy.1 h0), hx' P hP] at this
    exact (hf.mem_toFinset.1 hP).2 this
  have h3 := measure_union h2.symm (μ := nu z hq) (MeasurableSet.biUnion (Finset.countable_toSet _) fun P _ => Cy_meas _ _)
  have h4 : nu z hq ({ω | Near m d ε C ω} ∪ ⋃ P ∈ hf.toFinset, Cy (x P).2 (x P).1) ≤ 1 := prob_le_one
  rw [h3, h1] at h4
  have h5 := lt_of_le_of_lt h4 h
  have h6 := (ENNReal.add_lt_add_iff_left (measure_ne_top _ _)).1 h5
  exact (ENNReal.ofReal_le_ofReal_iff hη).1 h6.le

/-- for infinitely many `n` the critical weight of all animals of size `n` is bounded from below -/
theorem many {m d : ℝ} {C : ℕ} (hz : IsCrit z) (hm : 1 ≤ m) (h : 1 < nu z hq {ω | Near m d 1 C ω} + ENNReal.ofReal (1 / 2)) :
    ∀ n₀ : ℕ, ∃ n ≥ n₀, 1 / (4 * (m + 1)) ≤ cnt n 0 * z ^ n := by
  classical
  intro n₀
  by_contra hcon
  push Not at hcon
  have key : ∀ K N : ℕ, (K : ℝ) * (m + 1) + C ≤ N → (K : ℝ) / 2 ≤ n₀ + 1 / (4 * (m + 1)) * (N + 1) := by
    intro K N hKN
    let F : Finset Cell → ENNReal := fun P => if P.card ≤ N then ENNReal.ofReal (z ^ P.card) else 0
    have a1 : ∀ k ∈ range K, ENNReal.ofReal (1 / 2) ≤ ∑' f : Fin (k + 1) → Ir, F (gl (List.ofFn fun i => (f i).1)) := by
      intro k hk
      have b1 : ENNReal.ofReal (1 / 2) ≤ nu z hq {ω | Near m d 1 C ω} := by
        by_contra hlt
        push Not at hlt
        have h' := h.trans (ENNReal.add_lt_add_right ENNReal.ofReal_ne_top hlt)
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)] at h'
        norm_num at h'
      choose w hw1 hw2 using fun f : Fin (k + 1) → Ir => rep_fin f
      have b2 : {ω | Near m d 1 C ω} ⊆ ⋃ f : Fin (k + 1) → Ir, if (gl (List.ofFn fun i => (f i).1)).card ≤ N then Cy (w f) k else ∅ := by
        intro ω hω
        let f : Fin (k + 1) → Ir := fun i => ω i
        refine Set.mem_iUnion.2 ⟨f, ?_⟩
        have c1 : ω ∈ Cy (w f) k := mem_Cy.2 fun i hi => (hw1 f ⟨i, hi⟩).symm
        have c2 := abs_le.1 (hω (k + 1)).1
        rw [ite_eq_left]
        · exact c1
        · rw [hw2 f, ← Gw_congr (mem_Cy.1 c1), Gw_card]
          have c3 : ((k + 1 : ℕ) : ℝ) ≤ K := by exact_mod_cast mem_range.1 hk
          have c4 := mul_le_mul_of_nonneg_right c3 (by linarith : (0 : ℝ) ≤ m + 1)
          have : (Sz ω (k + 1) : ℝ) ≤ N := by linarith [c2.2]
          exact_mod_cast this
      refine b1.trans ((measure_mono b2).trans ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun f => ?_)))
      simp only [F]
      by_cases hf : (gl (List.ofFn fun i => (f i).1)).card ≤ N
      · rw [ite_eq_left hf, ite_eq_left hf, Cy_nu hz hq, hw2 f]
      · rw [ite_eq_right hf, ite_eq_right hf]; simp
    have a2 := sum_le_sum a1
    rw [sum_const, card_range] at a2
    have a3 := a2.trans (ENNReal.sum_le_tsum (f := fun k : ℕ => ∑' f : Fin (k + 1) → Ir, F (gl (List.ofFn fun i => (f i).1))) (range K))
    rw [← gen0, by_size IsAn (fun _ h => h) fun n => if n ≤ N then ENNReal.ofReal (z ^ n) else 0] at a3
    rw [tsum_eq_sum (s := range (N + 1)) fun n hn => by rw [ite_eq_right (by simpa using hn), mul_zero]] at a3
    have a4 : ∑ n ∈ range (N + 1), (({P | IsAn P ∧ P.card = n}.ncard : ENNReal) * if n ≤ N then ENNReal.ofReal (z ^ n) else 0) =
        ENNReal.ofReal (∑ n ∈ range (N + 1), cnt n 0 * z ^ n) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun n _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hz.1.le _)]
      refine sum_congr rfl fun n hn => ?_
      rw [ite_eq_left (by have := mem_range.1 hn; omega), ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, cnt_zero]
    rw [a4, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_le_ofReal_iff (sum_nonneg fun n _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hz.1.le _))] at a3
    have a5 : ∑ n ∈ range (N + 1), (cnt n 0 : ℝ) * z ^ n ≤ ∑ n ∈ range (N + 1), ((if n < n₀ then 1 else 0) + 1 / (4 * (m + 1))) := by
      refine sum_le_sum fun n _ => ?_
      have : (0 : ℝ) < 1 / (4 * (m + 1)) := by positivity
      by_cases hn : n < n₀
      · rw [ite_eq_left hn]; linarith [hz.2.2.1 n]
      · rw [ite_eq_right hn]; linarith [hcon n (by omega)]
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, sum_boole] at a5
    have a6 : (({n ∈ range (N + 1) | n < n₀} : Finset ℕ).card : ℝ) ≤ n₀ := by
      have : ({n ∈ range (N + 1) | n < n₀} : Finset ℕ) ⊆ range n₀ := fun n hn => mem_range.2 (mem_filter.1 hn).2
      have := card_le_card this; rw [card_range] at this; exact_mod_cast this
    push_cast at a5
    linarith
  have hM : (0 : ℝ) < m + 1 := by linarith
  obtain ⟨K, hK⟩ := exists_nat_gt (4 * (n₀ + 1 / (4 * (m + 1)) * (C + 2)))
  obtain ⟨N, hN1, hN2⟩ : ∃ N : ℕ, (K : ℝ) * (m + 1) + C ≤ N ∧ (N : ℝ) ≤ K * (m + 1) + C + 1 :=
    ⟨⌈(K : ℝ) * (m + 1) + C⌉₊, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le⟩
  have h1 := key K N hN1
  have h2 : 1 / (4 * (m + 1)) * ((N : ℝ) + 1) ≤ 1 / (4 * (m + 1)) * (K * (m + 1) + (C + 2)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h3 : 1 / (4 * (m + 1)) * ((K : ℝ) * (m + 1) + (C + 2)) = K / 4 + 1 / (4 * (m + 1)) * (C + 2) := by field_simp
  linarith

/-- a typical animal whose reflected and transposed images are typical -/
theorem three_typ (hz : IsCrit z) {m d ε : ℝ} (hm1 : 1 ≤ m) (hε : 0 < ε)
    (hN : ∀ ε : ℝ, 0 < ε → ∀ η : ENNReal, 0 < η → ∃ C : ℕ, 1 < nu z hq {ω | Near m d ε C ω} + η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n₀ : ℕ, ∃ P, IsAn P ∧ n₀ ≤ P.card ∧ Typ m d ε C P ∧ Typ m d ε C (nf (mir P)) ∧ Typ m d ε C (nf (sw P)) := by
  obtain ⟨C0, hC0⟩ := hN 1 one_pos (ENNReal.ofReal (1 / 2)) (by simp)
  have hmany := many hq hz hm1 hC0
  set v : ℝ := 1 / (4 * (m + 1)) with hv
  have v0 : 0 < v := by positivity
  obtain ⟨C, hC⟩ := hN ε hε (ENNReal.ofReal (v / 4)) (by simpa using v0)
  refine ⟨3 * C + m + |d|, by positivity, fun n₀ => ?_⟩
  obtain ⟨n, hn, hvn⟩ := hmany n₀
  have hnt := nontyp hq hz (by linarith : 0 ≤ m) hε.le (by linarith : 0 ≤ v / 4) hC n
  set T := {P | (IsAn P ∧ P.card = n) ∧ ¬ Typ m d ε (3 * C + m + |d|) P} with hT
  have hTf : T.Finite := (an_finite n).subset fun P h => h.1
  by_contra hcon
  push Not at hcon
  have hsub : {P | IsAn P ∧ P.card = n} ⊆ T ∪ ({P | IsAn P ∧ nf (mir P) ∈ T} ∪ {P | IsAn P ∧ nf (sw P) ∈ T}) := by
    rintro P ⟨hP, rfl⟩
    by_cases h1 : Typ m d ε (3 * C + m + |d|) P
    · by_cases h2 : Typ m d ε (3 * C + m + |d|) (nf (mir P))
      · exact Or.inr (Or.inr ⟨hP, ⟨nf_an (sw_con hP.1), by rw [nf_card, sw_card]⟩, hcon P hP hn h1 h2⟩)
      · exact Or.inr (Or.inl ⟨hP, ⟨nf_an (mir_con hP.1), by rw [nf_card, mir_card]⟩, h2⟩)
    · exact Or.inl ⟨⟨hP, rfl⟩, h1⟩
  have m1 : Set.MapsTo (fun P => nf (mir P)) {P | IsAn P ∧ nf (mir P) ∈ T} T := fun P h => h.2
  have i1 : Set.InjOn (fun P => nf (mir P)) {P | IsAn P ∧ nf (mir P) ∈ T} := fun P hP Q hQ h =>
    nf_inj mir mir_mir (fun _ => mir_con) (fun v P => ⟨_, mir_tr v P⟩) hP.1 hQ.1 h
  have m2 : Set.MapsTo (fun P => nf (sw P)) {P | IsAn P ∧ nf (sw P) ∈ T} T := fun P h => h.2
  have i2 : Set.InjOn (fun P => nf (sw P)) {P | IsAn P ∧ nf (sw P) ∈ T} := fun P hP Q hQ h =>
    nf_inj sw sw_sw (fun _ => sw_con) (fun v P => ⟨_, sw_tr v P⟩) hP.1 hQ.1 h
  have c1 := Set.ncard_le_ncard_of_injOn _ m1 i1 hTf
  have c2 := Set.ncard_le_ncard_of_injOn _ m2 i2 hTf
  have f1 := Set.Finite.of_injOn m1 i1 hTf
  have f2 := Set.Finite.of_injOn m2 i2 hTf
  have c3 := Set.ncard_le_ncard hsub (hTf.union (f1.union f2))
  have c4 := Set.ncard_union_le T ({P | IsAn P ∧ nf (mir P) ∈ T} ∪ {P | IsAn P ∧ nf (sw P) ∈ T})
  have c5 := Set.ncard_union_le {P | IsAn P ∧ nf (mir P) ∈ T} {P | IsAn P ∧ nf (sw P) ∈ T}
  rw [← cnt_zero] at c3
  have c6 : (cnt n 0 : ℝ) ≤ 3 * T.ncard := by exact_mod_cast (by omega : cnt n 0 ≤ 3 * T.ncard)
  have c7 := mul_le_mul_of_nonneg_right c6 (pow_nonneg hz.1.le n)
  linarith
end

theorem end_statement : EndStatement := by
  intro z hz hq hm
  unfold wt at hq hm
  simp only [mul_one] at hq
  obtain ⟨m, d, hm1, hN⟩ := near_ex hz hq hm
  by_cases hd : d = 0
  · subst hd
    set ε : ℝ := 1 / 2 / (1 + 6 * m) with hε
    have e0 : 0 < ε := by positivity
    obtain ⟨C, hC, h⟩ := three_typ hq hz hm1 e0 hN
    obtain ⟨n₀, hn⟩ := exists_nat_gt (2 * ((2 * C + 1) * m + C))
    obtain ⟨P, hP, h1, h2, -, h3⟩ := h n₀
    exact sw_contra hm1 e0 (by rw [hε]; field_simp; exact le_rfl) hC hP (lt_of_lt_of_le hn (by exact_mod_cast h1)) h2 h3
  · have hd0 := abs_pos.2 hd
    set ε : ℝ := min (1 / 2) (|d| / (24 * m)) with hε
    have e0 : 0 < ε := lt_min (by norm_num) (by positivity)
    obtain ⟨C, hC, h⟩ := three_typ hq hz hm1 e0 hN
    obtain ⟨n₀, hn⟩ := exists_nat_gt (2 * (2 * C * |d| + 4 * m * C) / |d|)
    obtain ⟨P, hP, h1, h2, h3, -⟩ := h n₀
    refine mir_contra hm1 hd e0 (min_le_left _ _) ?_ hC hP ?_ h2 h3
    · have : ε ≤ |d| / (24 * m) := min_le_right _ _
      rw [le_div_iff₀ (by positivity)] at this; linarith
    · rw [← div_lt_iff₀ hd0]; exact lt_of_lt_of_le hn (by exact_mod_cast h1)

end Fences.GS

import Fences.General
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The isoperimetric inequality for symmetrised polygons

`Phi_le_sq`: `Phi l ≤ (4/π) (∑ |v|)²`. For classes with first coordinates `a, b` and slopes `s, t` one has `phi = a b (1 + max s t)` and
`1 + max s t = 2 - ∫₀¹ 1[s < τ] 1[t < τ] dτ`. So `Phi = 2 A² - ∫₀¹ S²` with a step function `S`, and `∫₀¹ (S - κ τ/√(1+τ²))² ≥ 0` for a suitable
`κ` gives the claim; the constant is `∫₀¹ τ²/(1+τ²) = 1 - π/4`.
-/

namespace Fences
open MeasureTheory intervalIntegral

/-- integral of a function that is cut off below `s` -/
theorem cut_integral {f : ℝ → ℝ} (hf : Continuous f) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    IntervalIntegrable ((Set.Ioi s).indicator f) volume 0 1 ∧ ∫ τ in (0:ℝ)..1, (Set.Ioi s).indicator f τ = ∫ τ in s..1, f τ := by
  constructor
  · rw [intervalIntegrable_iff]
    exact ((hf.intervalIntegrable 0 1).def').indicator measurableSet_Ioi
  · rw [integral_of_le zero_le_one, integral_of_le h1, setIntegral_indicator measurableSet_Ioi]
    congr 2
    ext x; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioi]
    constructor
    · rintro ⟨⟨_, h⟩, h'⟩; exact ⟨h', h⟩
    · rintro ⟨h, h'⟩; exact ⟨⟨h0.trans_lt h, h'⟩, h⟩

noncomputable def psi (τ : ℝ) : ℝ := τ / Real.sqrt (1 + τ ^ 2)

theorem psi_cont : Continuous psi := by
  unfold psi
  refine continuous_id.div (by fun_prop) fun x => ?_
  have : 0 < 1 + x ^ 2 := by positivity
  exact (Real.sqrt_pos.mpr this).ne'

theorem psi_integral (s : ℝ) : ∫ τ in s..1, psi τ = Real.sqrt 2 - Real.sqrt (1 + s ^ 2) := by
  have h : ∀ x ∈ Set.uIcc s 1, HasDerivAt (fun x => Real.sqrt (1 + x ^ 2)) (psi x) x := by
    intro x _
    have h0 : 0 < 1 + x ^ 2 := by positivity
    have := ((hasDerivAt_pow 2 x).const_add 1).sqrt h0.ne'
    convert this using 1
    unfold psi; field_simp; simp [mul_comm]
  rw [integral_eq_sub_of_hasDerivAt h (psi_cont.intervalIntegrable _ _)]
  norm_num

theorem psi_sq (x : ℝ) : psi x ^ 2 = 1 - 1 / (1 + x ^ 2) := by
  have h0 : 0 < 1 + x ^ 2 := by positivity
  unfold psi; rw [div_pow, Real.sq_sqrt h0.le]; field_simp; ring

theorem psi_sq_integral : ∫ τ in (0:ℝ)..1, psi τ ^ 2 = 1 - Real.pi / 4 := by
  simp only [psi_sq]
  rw [integral_sub (by simp) (Continuous.intervalIntegrable (by
    refine continuous_const.div (by fun_prop) fun x => ?_
    have : 0 < 1 + x ^ 2 := by positivity
    exact this.ne') _ _)]
  simp

variable {ι : Type} [Fintype ι]

theorem ii_sum {f : ι → ℝ → ℝ} (h : ∀ i, IntervalIntegrable (f i) volume 0 1) : IntervalIntegrable (fun τ => ∑ i, f i τ) volume 0 1 := by
  have := IntervalIntegrable.sum (Finset.univ : Finset ι) (f := f) (fun i _ => h i)
  convert this using 1; ext τ; simp

theorem sum_map_fin {α : Type} (l : List α) (f : α → ℝ) : (l.map f).sum = ∑ i : Fin l.length, f l[i] := by
  rw [← Fin.sum_univ_fun_getElem]; rfl
theorem sum_map_cast {α : Type} (l : List α) (f : α → ℤ) : ((l.map f).sum : ℝ) = ∑ i : Fin l.length, (f l[i] : ℝ) := by
  rw [← Fin.sum_univ_fun_getElem, Int.cast_sum]; rfl

/-- the integral of the square -/
theorem square_integral (a s : ι → ℝ) (h0 : ∀ i, 0 ≤ s i) (h1 : ∀ i, s i ≤ 1) (κ : ℝ) :
    0 ≤ ∑ i, ∑ j, a i * a j * (1 - max (s i) (s j)) - 2 * κ * ∑ i, a i * (Real.sqrt 2 - Real.sqrt (1 + s i ^ 2)) + κ ^ 2 * (1 - Real.pi / 4) := by
  have c1 := fun i j => cut_integral (f := fun _ => 1) continuous_const (le_max_of_le_left (h0 i) : 0 ≤ max (s i) (s j)) (max_le (h1 i) (h1 j))
  have c2 := fun i => cut_integral psi_cont (h0 i) (h1 i)
  have c3 : IntervalIntegrable (fun τ => psi τ ^ 2) volume 0 1 := (psi_cont.pow 2).intervalIntegrable _ _
  have e : ∀ τ : ℝ, (∑ i, a i * (Set.Ioi (s i)).indicator (fun _ => 1) τ - κ * psi τ) ^ 2 =
      ∑ i, ∑ j, a i * a j * (Set.Ioi (max (s i) (s j))).indicator (fun _ => 1) τ
        - 2 * κ * ∑ i, a i * (Set.Ioi (s i)).indicator psi τ + κ ^ 2 * psi τ ^ 2 := by
    intro τ
    have e1 : ∀ i, (Set.Ioi (s i)).indicator psi τ = (Set.Ioi (s i)).indicator (fun _ => (1:ℝ)) τ * psi τ := by
      intro i; simp only [Set.indicator_apply]; split_ifs <;> simp
    have e2 : ∀ i j, (Set.Ioi (max (s i) (s j))).indicator (fun _ => (1:ℝ)) τ =
        (Set.Ioi (s i)).indicator (fun _ => (1:ℝ)) τ * (Set.Ioi (s j)).indicator (fun _ => (1:ℝ)) τ := by
      intro i j; simp only [Set.indicator_apply, Set.mem_Ioi, max_lt_iff]
      by_cases h : s i < τ <;> by_cases h' : s j < τ <;> simp [h, h']
    simp only [e1, e2]
    have e3 : ∑ i, ∑ j, a i * a j * ((Set.Ioi (s i)).indicator (fun _ => (1:ℝ)) τ * (Set.Ioi (s j)).indicator (fun _ => (1:ℝ)) τ) =
        (∑ i, a i * (Set.Ioi (s i)).indicator (fun _ => (1:ℝ)) τ) ^ 2 := by
      rw [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have e4 : ∑ i, a i * ((Set.Ioi (s i)).indicator (fun _ => (1:ℝ)) τ * psi τ) = (∑ i, a i * (Set.Ioi (s i)).indicator (fun _ => (1:ℝ)) τ) * psi τ := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [e3, e4]; ring
  have key : 0 ≤ ∫ τ in (0:ℝ)..1, (∑ i, a i * (Set.Ioi (s i)).indicator (fun _ => 1) τ - κ * psi τ) ^ 2 :=
    integral_nonneg zero_le_one fun _ _ => sq_nonneg _
  simp only [e] at key
  have i1 : IntervalIntegrable (fun τ => ∑ i, ∑ j, a i * a j * (Set.Ioi (max (s i) (s j))).indicator (fun _ => (1:ℝ)) τ) volume 0 1 :=
    ii_sum fun i => ii_sum fun j => (c1 i j).1.const_mul _
  have i2 : IntervalIntegrable (fun τ => 2 * κ * ∑ i, a i * (Set.Ioi (s i)).indicator psi τ) volume 0 1 :=
    (ii_sum fun i => (c2 i).1.const_mul _).const_mul _
  rw [integral_add (i1.sub i2) (c3.const_mul _), integral_sub i1 i2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, psi_sq_integral,
    integral_finsetSum fun i _ => ii_sum fun j => (c1 i j).1.const_mul _,
    integral_finsetSum fun i _ => (c2 i).1.const_mul _] at key
  have e5 : ∀ i, ∫ τ in (0:ℝ)..1, ∑ j, a i * a j * (Set.Ioi (max (s i) (s j))).indicator (fun _ => (1:ℝ)) τ = ∑ j, a i * a j * (1 - max (s i) (s j)) := by
    intro i
    rw [integral_finsetSum fun j _ => (c1 i j).1.const_mul _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_const_mul, (c1 i j).2]; simp
  have e6 : ∀ i, ∫ τ in (0:ℝ)..1, a i * (Set.Ioi (s i)).indicator psi τ = a i * (Real.sqrt 2 - Real.sqrt (1 + s i ^ 2)) := by
    intro i; rw [intervalIntegral.integral_const_mul, (c2 i).2, psi_integral]
  simpa only [e5, e6] using key

theorem slope_ineq (a s : ι → ℝ) (h0 : ∀ i, 0 ≤ s i) (h1 : ∀ i, s i ≤ 1) :
    ∑ i, ∑ j, a i * a j * (1 + max (s i) (s j)) ≤ 4 / Real.pi * (∑ i, a i * Real.sqrt (1 + s i ^ 2)) ^ 2 := by
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_lt_four
  set A := ∑ i, a i with hA
  set L := ∑ i, a i * Real.sqrt (1 + s i ^ 2) with hL
  set y := Real.sqrt 2 * A with hy
  have hy2 : y ^ 2 = 2 * A ^ 2 := by rw [hy, mul_pow, Real.sq_sqrt (by norm_num)]
  have hd : 0 < 1 - Real.pi / 4 := by linarith
  have key := square_integral a s h0 h1 ((y - L) / (1 - Real.pi / 4))
  have e1 : ∑ i, a i * (Real.sqrt 2 - Real.sqrt (1 + s i ^ 2)) = y - L := by
    rw [hy, hA, hL, Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : ∑ i, ∑ j, a i * a j * (1 + max (s i) (s j)) = 2 * A ^ 2 - ∑ i, ∑ j, a i * a j * (1 - max (s i) (s j)) := by
    rw [eq_sub_iff_add_eq, ← Finset.sum_add_distrib, sq, hA, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e1] at key; rw [e2, ← hy2]
  have e3 : 2 * ((y - L) / (1 - Real.pi / 4)) * (y - L) - ((y - L) / (1 - Real.pi / 4)) ^ 2 * (1 - Real.pi / 4) = (y - L) ^ 2 / (1 - Real.pi / 4) := by
    field_simp; ring
  have e4 : 4 / Real.pi * L ^ 2 - y ^ 2 + (y - L) ^ 2 / (1 - Real.pi / 4) = (Real.pi / 4) / (1 - Real.pi / 4) * (y - 4 / Real.pi * L) ^ 2 := by
    field_simp; ring
  have e5 : 0 ≤ (Real.pi / 4) / (1 - Real.pi / 4) * (y - 4 / Real.pi * L) ^ 2 := by positivity
  linarith

/-- Euclidean length -/
noncomputable def len (v : Vec) : ℝ := Real.sqrt ((v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2)

theorem len_eq (v : Vec) : len v = Real.sqrt ((cA v : ℝ) ^ 2 + (cC v : ℝ) ^ 2) := by
  unfold len; congr 1; unfold cA cC; push_cast
  rw [← sq_abs (v.1 : ℝ), ← sq_abs (v.2 : ℝ)]
  rcases le_total |(v.1 : ℝ)| |(v.2 : ℝ)| with h | h
  · rw [max_eq_right h, min_eq_left h]; ring
  · rw [max_eq_left h, min_eq_right h]

theorem Phi_le_sq (l : List Vec) : (Phi l : ℝ) ≤ 4 / Real.pi * (l.map len).sum ^ 2 := by
  let a : Fin l.length → ℝ := fun i => cA l[i]
  let s : Fin l.length → ℝ := fun i => cC l[i] / cA l[i]
  have ha : ∀ i, 0 ≤ a i := fun i => by simpa [a] using cA_nonneg l[i]
  have hc : ∀ i : Fin l.length, (0:ℝ) ≤ cC l[i] := fun i => by exact_mod_cast cC_nonneg l[i]
  have hca : ∀ i : Fin l.length, (cC l[i] : ℝ) ≤ a i := fun i => by simpa [a] using cC_le_cA l[i]
  have hs : ∀ i, a i * s i = cC l[i] := by
    intro i
    rcases (ha i).eq_or_lt with h | h
    · have := hca i; have := hc i; rw [← h, zero_mul]; linarith
    · simp only [s]; exact mul_div_cancel₀ _ h.ne'
  have key := slope_ineq a s (fun i => div_nonneg (hc i) (ha i)) (fun i => div_le_one_of_le₀ (hca i) (ha i))
  have e1 : (l.map len).sum = ∑ i, a i * Real.sqrt (1 + s i ^ 2) := by
    rw [sum_map_fin]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : a i * Real.sqrt (1 + s i ^ 2) = Real.sqrt (a i ^ 2 * (1 + s i ^ 2)) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (ha i)]
    rw [len_eq, e]
    congr 1; rw [← hs i]; ring
  have e2 : (Phi l : ℝ) = ∑ i, ∑ j, a i * a j * (1 + max (s i) (s j)) := by
    unfold Phi
    rw [sum_map_cast]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sum_map_cast]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 := hs i; have h2 := hs j
    unfold phi; push_cast
    show max (a i * (a j + cC l[j])) ((a i + cC l[i]) * a j) = _
    rw [← h1, ← h2, ← max_add_add_left, mul_max_of_nonneg _ _ (mul_nonneg (ha i) (ha j)), max_comm]
    congr 1 <;> ring
  rw [e1, e2]; exact key

end Fences

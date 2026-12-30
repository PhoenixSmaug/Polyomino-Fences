import Fences.Sorting
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# The loss inequality (Lemma 5 and Lemma 7) for arbitrary closed sequences of vectors

`lossBound`: for a closed sequence `v`,  `8 * area2 v + (nonnegative terms, one for each threshold) ≤ Φ v`,
where `Φ v` is `64 F(M)` in the units of the programs (doubled coordinates).
-/

namespace Fences
open Finset

/-- the class `(cA v, cC v)` of a vector: sorted absolute values -/
def cA (v : Vec) : ℤ := max |v.1| |v.2|
def cC (v : Vec) : ℤ := min |v.1| |v.2|
def phi (v w : Vec) : ℤ := max (cA v * (cA w + cC w)) ((cA v + cC v) * cA w)

theorem phi_eq (v w : Vec) : phi v w = cA v * cA w + max (cA v * cC w) (cC v * cA w) := by
  unfold phi; rw [← max_add_add_left]; congr 1 <;> ring

/-- the arc of a vector: 0 = E, 1 = N, 2 = W, 3 = S -/
def arc (v : Vec) : Fin 4 :=
  if -v.1 ≤ v.2 ∧ v.2 < v.1 then 0 else if -v.2 < v.1 ∧ v.1 ≤ v.2 then 1
  else if v.1 < v.2 ∧ v.2 ≤ -v.1 then 2 else 3

/-- second coordinate in the frame of the arc (the first one is `cA v`) -/
def cB (v : Vec) : ℤ := if arc v = 0 then v.2 else if arc v = 1 then -v.1 else if arc v = 2 then -v.2 else v.1

theorem arc_cases (v : Vec) :
    (arc v = 0 ∧ v = (cA v, cB v)) ∨ (arc v = 1 ∧ v = (-cB v, cA v)) ∨
    (arc v = 2 ∧ v = (-cA v, -cB v)) ∨ (arc v = 3 ∧ v = (cB v, -cA v)) := by
  obtain ⟨x, y⟩ := v
  by_cases h0 : -x ≤ y ∧ y < x
  · left; have : arc (x, y) = 0 := by simp [arc, h0]
    refine ⟨this, ?_⟩; simp only [cB, this, cA, ite_true, Prod.mk.injEq, and_true]
    rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩ <;> rcases abs_cases y with ⟨h', _⟩ | ⟨h', _⟩ <;> rw [h, h'] <;> omega
  by_cases h1 : -y < x ∧ x ≤ y
  · right; left; have : arc (x, y) = 1 := by simp [arc, h0, h1]
    refine ⟨this, ?_⟩; simp only [cB, this, cA, Prod.mk.injEq]; constructor
    · simp
    · rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩ <;> rcases abs_cases y with ⟨h', _⟩ | ⟨h', _⟩ <;> rw [h, h'] <;> omega
  by_cases h2 : x < y ∧ y ≤ -x
  · right; right; left; have : arc (x, y) = 2 := by simp [arc, h0, h1, h2]
    refine ⟨this, ?_⟩; simp only [cB, this, cA, Prod.mk.injEq]; constructor
    · rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩ <;> rcases abs_cases y with ⟨h', _⟩ | ⟨h', _⟩ <;> rw [h, h'] <;> omega
    · simp
  · right; right; right; have : arc (x, y) = 3 := by simp [arc, h0, h1, h2]
    refine ⟨this, ?_⟩; simp only [cB, this, cA, Prod.mk.injEq]; constructor
    · simp
    · rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩ <;> rcases abs_cases y with ⟨h', _⟩ | ⟨h', _⟩ <;> rw [h, h'] <;> omega

theorem cA_add_cC (v : Vec) : cA v + cC v = |v.1| + |v.2| := max_add_min _ _

theorem cB_abs (v : Vec) : |cB v| = cC v := by
  have h1 := cA_add_cC v
  have h0 : 0 ≤ cA v := by simp [cA]
  rcases arc_cases v with ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ <;>
  · have e1 := congrArg Prod.fst e; have e2 := congrArg Prod.snd e
    simp only at e1 e2
    rw [e1, e2] at h1
    simp only [abs_neg, abs_of_nonneg h0] at h1
    linarith

theorem cC_nonneg (v : Vec) : 0 ≤ cC v := by simp [cC]
theorem cA_nonneg (v : Vec) : 0 ≤ cA v := by simp [cA]
theorem cC_le_cA (v : Vec) : cC v ≤ cA v := by simp [cA, cC]

/-- determinant of two vectors in the same arc -/
theorem det_same_arc {v w : Vec} (h : arc v = arc w) : det v w = cA v * cB w - cB v * cA w := by
  rcases arc_cases v with ⟨hv, ev⟩ | ⟨hv, ev⟩ | ⟨hv, ev⟩ | ⟨hv, ev⟩ <;>
  rcases arc_cases w with ⟨hw, ew⟩ | ⟨hw, ew⟩ | ⟨hw, ew⟩ | ⟨hw, ew⟩ <;>
  first
  | (rw [hv, hw] at h; exact absurd h (by decide))
  | (conv_lhs => rw [ev, ew]
     simp only [det]; try ring)

theorem abs_sub_formula {a c b a' c' b' : ℤ} (hc : c ≤ a) (hc' : c' ≤ a') (hb : |b| = c) (hb' : |b'| = c') :
    |a * b' - b * a'| * (c * c') = max (a * c') (c * a') * (c * c') - min (a * c') (c * a') * (b * b') := by
  have h0 : 0 ≤ c := hb ▸ abs_nonneg _
  have h0' : 0 ≤ c' := hb' ▸ abs_nonneg _
  have ha : 0 ≤ a := h0.trans hc
  have ha' : 0 ≤ a' := h0'.trans hc'
  have p1 := mul_nonneg ha h0'
  have p2 := mul_nonneg h0 ha'
  rcases abs_cases b with ⟨e, _⟩ | ⟨e, _⟩ <;> rcases abs_cases b' with ⟨e', _⟩ | ⟨e', _⟩ <;>
    rw [e] at hb <;> rw [e'] at hb'
  · subst hb hb'
    rcases le_total (a * b') (b * a') with h | h
    · rw [abs_of_nonpos (by linarith), max_eq_right h, min_eq_left h]; ring
    · rw [abs_of_nonneg (by linarith), max_eq_left h, min_eq_right h]; ring
  · obtain rfl : b' = -c' := by linarith
    subst hb
    have : a * -c' - b * a' = -(a * c' + b * a') := by ring
    rw [this, abs_neg, abs_of_nonneg (by linarith)]
    rcases le_total (a * c') (b * a') with h | h
    · rw [max_eq_right h, min_eq_left h]; ring
    · rw [max_eq_left h, min_eq_right h]; ring
  · obtain rfl : b = -c := by linarith
    subst hb'
    have : a * b' - -c * a' = (a * b' + c * a') := by ring
    rw [this, abs_of_nonneg (by linarith)]
    rcases le_total (a * b') (c * a') with h | h
    · rw [max_eq_right h, min_eq_left h]; ring
    · rw [max_eq_left h, min_eq_right h]; ring
  · obtain rfl : b' = -c' := by linarith
    obtain rfl : b = -c := by linarith
    rcases le_total (a * c') (c * a') with h | h
    · rw [abs_of_nonneg (by linarith), max_eq_right h, min_eq_left h]; ring
    · rw [abs_of_nonpos (by linarith), max_eq_left h, min_eq_right h]; ring

/-- A system of thresholds: finitely many indicator functions with weights that represent the kernels
`max(s,s')` and `min(1/s,1/s')` for the slopes `s = c/a` of the vectors under consideration. -/
structure Thresholds (ι : Type) [Fintype ι] (P : Vec → Prop) where
  Q : ℚ
  Q_pos : 0 < Q
  ds : ι → ℚ
  dt : ι → ℚ
  ds_nonneg : ∀ j, 0 ≤ ds j
  dt_nonneg : ∀ j, 0 ≤ dt j
  I : ι → Vec → ℚ
  smax : ∀ v w, P v → P w →
    Q * max (cA v * cC w : ℚ) (cC v * cA w) = cA v * cA w * (Q - ∑ j, ds j * (I j v * I j w))
  smin : ∀ v w, P v → P w →
    Q * min (cA v * cC w : ℚ) (cC v * cA w) = cC v * cC w * (Q + ∑ j, dt j * (I j v * I j w))

variable {ι : Type} [Fintype ι] {P : Vec → Prop} (θ : Thresholds ι P)

theorem abs_det_arc {v w : Vec} (hv : P v) (hw : P w) (h : arc v = arc w) :
    θ.Q * |(det v w : ℚ)| = cA v * cA w * (θ.Q - ∑ j, θ.ds j * (θ.I j v * θ.I j w))
      - cB v * cB w * (θ.Q + ∑ j, θ.dt j * (θ.I j v * θ.I j w)) := by
  have hmax := θ.smax v w hv hw
  have hmin := θ.smin v w hv hw
  rw [← hmax]
  by_cases hc : cC v * cC w = 0
  · -- one of the vectors is an axis vector
    have hb : cB v * cB w = 0 := by
      rw [← abs_eq_zero, abs_mul, cB_abs, cB_abs, hc]
    have hb' : (cB v * cB w : ℚ) = 0 := by exact_mod_cast hb
    rw [hb', det_same_arc h]
    have : |cA v * cB w - cB v * cA w| = max (cA v * cC w) (cC v * cA w) := by
      have a1 := mul_nonneg (cA_nonneg v) (cC_nonneg w)
      have a2 := mul_nonneg (cC_nonneg v) (cA_nonneg w)
      rcases mul_eq_zero.mp hc with h0 | h0
      · have : cB v = 0 := by rw [← abs_eq_zero, cB_abs, h0]
        rw [this, h0]; simp only [zero_mul]; rw [sub_zero, abs_mul, cB_abs, abs_of_nonneg (cA_nonneg v), max_eq_left a1]
      · have : cB w = 0 := by rw [← abs_eq_zero, cB_abs, h0]
        rw [this, h0]; simp only [mul_zero]; rw [zero_sub, abs_neg, abs_mul, cB_abs, abs_of_nonneg (cA_nonneg w), max_eq_right a2]
    have : (|((cA v * cB w - cB v * cA w : ℤ) : ℚ)|) = max (cA v * cC w : ℚ) (cC v * cA w) := by
      rw [← Int.cast_abs, this]; push_cast; rfl
    rw [this]; ring
  · have key := abs_sub_formula (cC_le_cA v) (cC_le_cA w) (cB_abs v) (cB_abs w)
    rw [← det_same_arc h] at key
    have key' : |(det v w : ℚ)| * (cC v * cC w) =
        max (cA v * cC w : ℚ) (cC v * cA w) * (cC v * cC w) - min (cA v * cC w : ℚ) (cC v * cA w) * (cB v * cB w) := by
      exact_mod_cast key
    have hc' : (cC v * cC w : ℚ) ≠ 0 := by exact_mod_cast hc
    apply mul_right_cancel₀ hc'
    linear_combination θ.Q * key' - (cB v * cB w : ℚ) * hmin

/-! ### Sums over a sequence -/

theorem pairAbs_double (l : List Vec) : 2 * pairAbs l = (l.map fun v => (l.map fun w => |det v w|).sum).sum := by
  induction l with
  | nil => simp [pairAbs]
  | cons u l ih =>
      have e : (l.map fun v => (|det v u| + (l.map fun w => |det v w|).sum)).sum =
          (l.map fun w => |det u w|).sum + (l.map fun v => (l.map fun w => |det v w|).sum).sum := by
        rw [List.sum_map_add]; congr 2; refine List.map_congr_left fun v _ => ?_; rw [det_swap, abs_neg]
      simp only [pairAbs, List.map_cons, List.sum_cons, det_self, abs_zero, zero_add, e, ← ih]; ring

theorem sum_map_filter (p : Vec → Prop) [DecidablePred p] (f : Vec → ℤ) (l : List Vec) :
    ((l.filter fun v => p v).map f).sum = (l.map fun v => if p v then f v else 0).sum := by
  induction l with
  | nil => rfl
  | cons v l ih => by_cases h : p v <;> simp [h, ih]

theorem pairAbs_filter (p : Vec → Prop) [DecidablePred p] (l : List Vec) :
    2 * pairAbs (l.filter fun v => p v) =
      (l.map fun v => (l.map fun w => if p v ∧ p w then |det v w| else 0).sum).sum := by
  rw [pairAbs_double, sum_map_filter]; congr 2; funext v
  rw [sum_map_filter]
  by_cases h : p v <;> simp [h]

/-- rotation by 45 degrees, scaled -/
def T45 (v : Vec) : Vec := (v.1 - v.2, v.1 + v.2)

theorem det_T45 (v w : Vec) : det (T45 v) (T45 w) = 2 * det v w := by simp [det, T45]; ring
theorem sum_T45 (l : List Vec) : (l.map T45).sum = T45 l.sum := by
  induction l with
  | nil => simp [T45, Prod.ext_iff]
  | cons v l ih => simp only [List.map_cons, List.sum_cons, ih]; ext <;> simp [T45] <;> ring
theorem area2_T45 (l : List Vec) : area2 (l.map T45) = 2 * area2 l := by
  induction l with
  | nil => rfl
  | cons v l ih => simp only [List.map_cons, area2, ih, sum_T45, det_T45]; ring

/-- `v` lies in the arcs E or N -/
def Upper (v : Vec) : Prop := ¬ Low (T45 v)
instance : DecidablePred Upper := fun v => by unfold Upper; infer_instance

theorem upper_iff (v : Vec) (h : v ≠ 0) : Upper v ↔ arc v = 0 ∨ arc v = 1 := by
  obtain ⟨x, y⟩ := v
  have h' : ¬ (x = 0 ∧ y = 0) := by simpa using h
  simp only [Upper, Low, T45, arc]
  split_ifs <;> simp <;> omega

theorem sort_halves (l : List Vec) (h0 : l.sum = 0) :
    2 * area2 l ≤ (l.map fun v => (l.map fun w => if (Upper v ↔ Upper w) then |det v w| else 0).sum).sum := by
  have h := area2_le_halves (l.map T45) (by rw [sum_T45, h0]; simp [T45])
  rw [area2_T45] at h
  have h1 := pairAbs_filter (fun v => ¬ Low v) (l.map T45)
  have h2 := pairAbs_filter (fun v => Low v) (l.map T45)
  have e : 2 * (l.map fun v => (l.map fun w => if (Upper v ↔ Upper w) then |det v w| else 0).sum).sum =
      2 * pairAbs ((l.map T45).filter fun v => ¬ Low v) + 2 * pairAbs ((l.map T45).filter fun v => Low v) := by
    rw [h1, h2, ← List.sum_map_add, List.map_map, ← List.sum_map_mul_left]
    congr 2; funext v
    simp only [Function.comp, List.map_map]
    rw [← List.sum_map_add, ← List.sum_map_mul_left]
    congr 2; funext w
    simp only [Function.comp, det_T45, abs_mul, Upper]
    by_cases hv : Low (T45 v) <;> by_cases hw : Low (T45 w) <;> simp [hv, hw]
  linarith

theorem list_sum_fin (l : List Vec) (f : Vec → ℤ) : (l.map f).sum = ∑ i : Fin l.length, f l[i] :=
  (Fin.sum_univ_fun_getElem l f).symm

section
variable {α : Type} [Fintype α]

theorem double_sum (f g : α → ℚ) : (∑ i, f i) * (∑ j, g j) = ∑ i, ∑ j, f i * g j := Finset.sum_mul_sum _ _ _ _

theorem weighted_squares (c : ι → ℚ) (f : ι → α → ℚ) :
    ∑ j, c j * (∑ i, f j i) ^ 2 = ∑ i, ∑ i', ∑ j, c j * (f j i * f j i') := by
  simp_rw [sq, double_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

theorem arc_sum (Q : ℚ) (ds dt : ι → ℚ) (I : ι → α → ℚ) (e a b : α → ℚ) :
    ∑ i, ∑ i', e i * e i' * (a i * a i' * (Q - ∑ j, ds j * (I j i * I j i')) - b i * b i' * (Q + ∑ j, dt j * (I j i * I j i')))
      = Q * ((∑ i, e i * a i) ^ 2 - (∑ i, e i * b i) ^ 2) - ∑ j, ds j * (∑ i, e i * I j i * a i) ^ 2
        - ∑ j, dt j * (∑ i, e i * I j i * b i) ^ 2 := by
  rw [weighted_squares, weighted_squares, sq, sq, double_sum, double_sum]
  simp_rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
  have h1 : ∑ j, ds j * (e i * I j i * a i * (e i' * I j i' * a i')) = e i * e i' * (a i * a i') * ∑ j, ds j * (I j i * I j i') := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  have h2 : ∑ j, dt j * (e i * I j i * b i * (e i' * I j i' * b i')) = e i * e i' * (b i * b i') * ∑ j, dt j * (I j i * I j i') := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [h1, h2]; ring
end

/-- indicator of arc `k` -/
def ind (k : Fin 4) (v : Vec) : ℚ := if arc v = k then 1 else 0

theorem pair_formula {v w : Vec} (hv : P v) (hw : P w) :
    θ.Q * ((if (Upper v ↔ Upper w) then |det v w| else 0 : ℤ) : ℚ) =
      (∑ k, ind k v * ind k w * (cA v * cA w * (θ.Q - ∑ j, θ.ds j * (θ.I j v * θ.I j w))
        - cB v * cB w * (θ.Q + ∑ j, θ.dt j * (θ.I j v * θ.I j w))))
      + θ.Q * ((ind 0 v * ind 1 w + ind 1 v * ind 0 w + ind 2 v * ind 3 w + ind 3 v * ind 2 w) *
          (cA v * cA w + cB v * cB w)) := by
  by_cases hv0 : v = 0
  · subst hv0; simp [cA, cB]
  by_cases hw0 : w = 0
  · subst hw0; simp [cA, cB]
  have bound : ∀ u : Vec, |cB u| ≤ cA u := fun u => by rw [cB_abs]; exact cC_le_cA u
  have pos : 0 ≤ cA v * cA w + cB v * cB w := by
    have : |cB v * cB w| ≤ cA v * cA w := by
      rw [abs_mul]; exact mul_le_mul (bound v) (bound w) (abs_nonneg _) (cA_nonneg v)
    linarith [neg_abs_le (cB v * cB w)]
  by_cases h : arc v = arc w
  · have hu : (Upper v ↔ Upper w) := by rw [upper_iff v hv0, upper_iff w hw0, h]
    rw [ite_eq_left hu, Int.cast_abs, abs_det_arc θ hv hw h]
    have : ∀ k, ind k v * ind k w = if arc v = k then 1 else 0 := by
      intro k; simp only [ind, ← h]; split_ifs <;> simp
    simp only [this, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp only [ind, ← h]
    generalize arc v = k; fin_cases k <;> simp
  · have hs : ∀ k, ind k v * ind k w = 0 := by
      intro k; simp only [ind]; split_ifs with h1 h2
      · exact absurd (h1.trans h2.symm) h
      all_goals simp
    simp only [hs, zero_mul, Finset.sum_const_zero, zero_add]
    congr 1
    simp only [upper_iff v hv0, upper_iff w hw0, ind]
    rcases arc_cases v with ⟨h1, e1⟩ | ⟨h1, e1⟩ | ⟨h1, e1⟩ | ⟨h1, e1⟩ <;>
    rcases arc_cases w with ⟨h2, e2⟩ | ⟨h2, e2⟩ | ⟨h2, e2⟩ | ⟨h2, e2⟩ <;>
    first
    | exact absurd (h1.trans h2.symm) h
    | (simp [h1, h2]; done)
    | (have hd : |det v w| = cA v * cA w + cB v * cB w := by
         conv_lhs => rw [e1, e2]
         first
         | (rw [← abs_of_nonneg pos]; congr 1; simp only [det]; ring1)
         | (rw [← abs_of_nonneg pos, ← abs_neg]; congr 1; simp only [det]; ring1)
       simp only [h1, h2, hd]; simp)

/-- `64 F(M)` -/
def Phi (l : List Vec) : ℤ := (l.map fun v => (l.map fun w => phi v w).sum).sum

/-- the sum of the first coordinates over the vectors of arc `k` counted by threshold `j` -/
def xs (l : List Vec) (j : ι) (k : Fin 4) : ℚ := ∑ i : Fin l.length, ind k l[i] * θ.I j l[i] * cA l[i]
def ys (l : List Vec) (j : ι) (k : Fin 4) : ℚ := ∑ i : Fin l.length, ind k l[i] * θ.I j l[i] * cB l[i]

theorem sum_ind (v : Vec) (c : ℚ) : ∑ k, ind k v * c = c := by simp [ind]

/-- **Loss inequality.** -/
theorem lossBound (l : List Vec) (h0 : l.sum = 0) (hP : ∀ v ∈ l, P v) :
    θ.Q * (8 * area2 l) + (∑ j, θ.ds j * (4 * ∑ k, xs θ l j k ^ 2 - (∑ k, xs θ l j k) ^ 2)
      + 4 * ∑ j, θ.dt j * ∑ k, ys θ l j k ^ 2) ≤ θ.Q * Phi l := by
  have hP' : ∀ i : Fin l.length, P l[i] := fun i => hP _ (List.getElem_mem _)
  set X : Fin 4 → ℚ := fun k => ∑ i : Fin l.length, ind k l[i] * cA l[i] with hX
  set Y : Fin 4 → ℚ := fun k => ∑ i : Fin l.length, ind k l[i] * cB l[i] with hY
  -- the area
  have h1 : θ.Q * (2 * area2 l) ≤ (∑ k, (θ.Q * (X k ^ 2 - Y k ^ 2) - ∑ j, θ.ds j * xs θ l j k ^ 2
        - ∑ j, θ.dt j * ys θ l j k ^ 2))
      + 2 * θ.Q * (X 0 * X 1 + Y 0 * Y 1 + X 2 * X 3 + Y 2 * Y 3) := by
    have h := sort_halves l h0
    rw [list_sum_fin] at h
    simp_rw [list_sum_fin] at h
    have h' : θ.Q * (2 * area2 l) ≤ θ.Q * ((∑ i : Fin l.length, ∑ i' : Fin l.length,
        if (Upper l[i] ↔ Upper l[i']) then |det l[i] l[i']| else 0 : ℤ) : ℚ) := by
      apply mul_le_mul_of_nonneg_left _ θ.Q_pos.le; exact_mod_cast h
    refine h'.trans (le_of_eq ?_)
    rw [Int.cast_sum, Finset.mul_sum]
    simp_rw [Int.cast_sum, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => pair_formula θ (hP' i) (hP' i')]
    simp_rw [Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      exact arc_sum θ.Q θ.ds θ.dt (fun j i => θ.I j l[i]) (fun i => ind k l[i]) (fun i => cA l[i]) (fun i => cB l[i])
    · have e : ∀ (k k' : Fin 4), X k * X k' + Y k * Y k' = ∑ i : Fin l.length, ∑ i' : Fin l.length,
          ind k l[i] * ind k' l[i'] * (cA l[i] * cA l[i'] + cB l[i] * cB l[i']) := by
        intro k k'
        rw [hX, hY]; simp only [double_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring
      have e' : 2 * θ.Q * (X 0 * X 1 + Y 0 * Y 1 + X 2 * X 3 + Y 2 * Y 3) =
          θ.Q * ((X 0 * X 1 + Y 0 * Y 1) + (X 1 * X 0 + Y 1 * Y 0) + (X 2 * X 3 + Y 2 * Y 3) + (X 3 * X 2 + Y 3 * Y 2)) := by ring
      rw [e', e, e, e, e]
      simp only [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring
  -- closure
  have hc : X 0 - Y 1 - X 2 + Y 3 = 0 ∧ Y 0 + X 1 - Y 2 - X 3 = 0 := by
    have s1 : (l.map fun v => v.1).sum = 0 := by
      have := congrArg Prod.fst h0
      rwa [show (l.map fun v : Vec => v.1).sum = l.sum.1 from (map_list_sum (AddMonoidHom.fst ℤ ℤ) l).symm]
    have s2 : (l.map fun v => v.2).sum = 0 := by
      have := congrArg Prod.snd h0
      rwa [show (l.map fun v : Vec => v.2).sum = l.sum.2 from (map_list_sum (AddMonoidHom.snd ℤ ℤ) l).symm]
    rw [list_sum_fin] at s1 s2
    have s1' : (∑ i : Fin l.length, (l[i].1 : ℚ)) = 0 := by exact_mod_cast s1
    have s2' : (∑ i : Fin l.length, (l[i].2 : ℚ)) = 0 := by exact_mod_cast s2
    constructor
    · rw [← s1', hX, hY]; simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      generalize l[i] = v
      rcases arc_cases v with ⟨h1, e1⟩ | ⟨h1, e1⟩ | ⟨h1, e1⟩ | ⟨h1, e1⟩ <;>
      · have := congrArg Prod.fst e1; rw [this]; simp [ind, h1]
    · rw [← s2', hX, hY]; simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      generalize l[i] = v
      rcases arc_cases v with ⟨h1, e1⟩ | ⟨h1, e1⟩ | ⟨h1, e1⟩ | ⟨h1, e1⟩ <;>
      · have := congrArg Prod.snd e1; rw [this]; simp [ind, h1]
  -- the symmetric bound
  have h2 : θ.Q * Phi l = 2 * θ.Q * (∑ k, X k) ^ 2 - ∑ j, θ.ds j * (∑ k, xs θ l j k) ^ 2 := by
    have eX : ∑ k, X k = ∑ i : Fin l.length, (cA l[i] : ℚ) := by
      rw [hX, Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => sum_ind _ _
    have ex : ∀ j, ∑ k, xs θ l j k = ∑ i : Fin l.length, θ.I j l[i] * cA l[i] := by
      intro j; unfold xs; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← sum_ind l[i] (θ.I j l[i] * cA l[i])]; exact Finset.sum_congr rfl fun k _ => by ring
    simp_rw [ex]; rw [eX, weighted_squares, sq, double_sum]
    unfold Phi; rw [list_sum_fin]; simp_rw [list_sum_fin]
    push_cast
    simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
    have := θ.smax _ _ (hP' i) (hP' i')
    have h3 : ∑ j, θ.ds j * (θ.I j l[i] * cA l[i] * (θ.I j l[i'] * cA l[i'])) =
        cA l[i] * cA l[i'] * ∑ j, θ.ds j * (θ.I j l[i] * θ.I j l[i']) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [phi_eq, h3]; push_cast; linear_combination this
  have e1 : ∑ j, θ.ds j * (4 * ∑ k, xs θ l j k ^ 2 - (∑ k, xs θ l j k) ^ 2) =
      4 * ∑ k, ∑ j, θ.ds j * xs θ l j k ^ 2 - ∑ j, θ.ds j * (∑ k, xs θ l j k) ^ 2 := by
    rw [Finset.sum_comm (s := (univ : Finset (Fin 4))), Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum]; ring
  have e2 : ∑ j, θ.dt j * ∑ k, ys θ l j k ^ 2 = ∑ k, ∑ j, θ.dt j * ys θ l j k ^ 2 := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
  rw [h2, e1, e2]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at h1
  simp only [Fin.sum_univ_four] at h1 ⊢
  obtain ⟨c1, c2⟩ := hc
  have hsq : 0 ≤ θ.Q * (2 * (Y 0 - Y 1 + Y 2 - Y 3) ^ 2) := mul_nonneg θ.Q_pos.le (by positivity)
  have hid : 2 * (X 0 + X 1 + X 2 + X 3) ^ 2 - 4 * ((X 0 ^ 2 - Y 0 ^ 2) + (X 1 ^ 2 - Y 1 ^ 2) + (X 2 ^ 2 - Y 2 ^ 2) + (X 3 ^ 2 - Y 3 ^ 2))
      - 8 * (X 0 * X 1 + Y 0 * Y 1 + X 2 * X 3 + Y 2 * Y 3) = 2 * (Y 0 - Y 1 + Y 2 - Y 3) ^ 2 := by
    have a1 : X 0 = Y 1 + X 2 - Y 3 := by linarith
    have a2 : X 1 = Y 2 + X 3 - Y 0 := by linarith
    rw [a1, a2]; ring
  nlinarith [congrArg (fun t => θ.Q * t) hid]

end Fences

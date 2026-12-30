import Fences.Gc0

/-!
# The loss identity (Lemma 3.8) for four sorted arcs

`lossEq` is `lossBound` as an equality, with the last square. `sorted_halves`: its hypothesis holds if the sequence consists of four arcs that are sorted by slope.
-/

namespace Fences
open Finset

variable {ι : Type} [Fintype ι] {P : Vec → Prop} (θ : Thresholds ι P)

/-- sum of the second coordinates (in the frame of the arc) over arc `k` -/
def Ysum (l : List Vec) (k : Fin 4) : ℚ := ∑ i : Fin l.length, ind k l[i] * cB l[i]

/-- **Loss equality** for a closed sequence for which the sorting bound `sort_halves` is an equality. -/
theorem lossEq (l : List Vec) (h0 : l.sum = 0) (hP : ∀ v ∈ l, P v)
    (hs : 2 * area2 l = (l.map fun v => (l.map fun w => if (Upper v ↔ Upper w) then |det v w| else 0).sum).sum) :
    θ.Q * (8 * area2 l) + (∑ j, θ.ds j * (4 * ∑ k, xs θ l j k ^ 2 - (∑ k, xs θ l j k) ^ 2)
      + 4 * ∑ j, θ.dt j * ∑ k, ys θ l j k ^ 2)
      + θ.Q * (2 * (Ysum l 0 - Ysum l 1 + Ysum l 2 - Ysum l 3) ^ 2) = θ.Q * Phi l := by
  have hP' : ∀ i : Fin l.length, P l[i] := fun i => hP _ (List.getElem_mem _)
  set X : Fin 4 → ℚ := fun k => ∑ i : Fin l.length, ind k l[i] * cA l[i] with hX
  set Y : Fin 4 → ℚ := fun k => ∑ i : Fin l.length, ind k l[i] * cB l[i] with hY
  -- the area
  have h1 : θ.Q * (2 * area2 l) = (∑ k, (θ.Q * (X k ^ 2 - Y k ^ 2) - ∑ j, θ.ds j * xs θ l j k ^ 2
        - ∑ j, θ.dt j * ys θ l j k ^ 2))
      + 2 * θ.Q * (X 0 * X 1 + Y 0 * Y 1 + X 2 * X 3 + Y 2 * Y 3) := by
    have h := hs
    rw [list_sum_fin] at h
    simp_rw [list_sum_fin] at h
    have h' : θ.Q * (2 * area2 l) = θ.Q * ((∑ i : Fin l.length, ∑ i' : Fin l.length,
        if (Upper l[i] ↔ Upper l[i']) then |det l[i] l[i']| else 0 : ℤ) : ℚ) := by
      congr 1; exact_mod_cast h
    refine h'.trans ?_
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
  have eY : ∀ k, Ysum l k = Y k := fun k => rfl
  simp only [eY]
  have hid : 2 * (X 0 + X 1 + X 2 + X 3) ^ 2 - 4 * ((X 0 ^ 2 - Y 0 ^ 2) + (X 1 ^ 2 - Y 1 ^ 2) + (X 2 ^ 2 - Y 2 ^ 2) + (X 3 ^ 2 - Y 3 ^ 2))
      - 8 * (X 0 * X 1 + Y 0 * Y 1 + X 2 * X 3 + Y 2 * Y 3) = 2 * (Y 0 - Y 1 + Y 2 - Y 3) ^ 2 := by
    have a1 : X 0 = Y 1 + X 2 - Y 3 := by linarith
    have a2 : X 1 = Y 2 + X 3 - Y 0 := by linarith
    rw [a1, a2]; ring
  linear_combination 4 * h1 - θ.Q * hid


/-! ### Sorted sequences -/

theorem det_sum_eq (v : Vec) (l : List Vec) (h : ∀ w ∈ l, 0 ≤ det v w) : det v l.sum = (l.map fun w => |det v w|).sum := by
  induction l with
  | nil => simp
  | cons w l ih =>
      rw [List.forall_mem_cons] at h
      simp only [List.sum_cons, det_add_right, List.map_cons, ih h.2, abs_of_nonneg h.1]

theorem area2_sorted (l : List Vec) (h : l.Pairwise fun v w => 0 ≤ det v w) : area2 l = pairAbs l := by
  induction l with
  | nil => rfl
  | cons v l ih => rw [List.pairwise_cons] at h; simp only [area2, pairAbs, ih h.2, det_sum_eq v l h.1]

/-- order by slope inside an arc -/
def SlopeLe (v w : Vec) : Prop := cB v * cA w ≤ cA v * cB w

theorem det_arc_nonneg {v w : Vec} (h : arc v = arc w) (hs : SlopeLe v w) : 0 ≤ det v w := by
  rw [det_same_arc h]; unfold SlopeLe at hs; linarith

theorem cB_le (v : Vec) : |cB v| ≤ cA v := by rw [cB_abs]; exact cC_le_cA v

theorem det_next_arc {v w : Vec} (h : (arc v = 0 ∧ arc w = 1) ∨ (arc v = 2 ∧ arc w = 3)) : 0 ≤ det v w := by
  have p : |cB v * cB w| ≤ cA v * cA w := by rw [abs_mul]; exact mul_le_mul (cB_le v) (cB_le w) (abs_nonneg _) (cA_nonneg v)
  have q := neg_abs_le (cB v * cB w)
  have e : det v w = cA v * cA w + cB v * cB w := by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain e1 := (arc_cases v).resolve_right (by simp [h1]); obtain e2 := ((arc_cases w).resolve_left (by simp [h2])).resolve_right (by simp [h2])
      conv_lhs => rw [e1.2, e2.2]
      simp only [det]; ring
    · obtain e1 := (((arc_cases v).resolve_left (by simp [h1])).resolve_left (by simp [h1])).resolve_right (by simp [h1])
      obtain e2 := (((arc_cases w).resolve_left (by simp [h2])).resolve_left (by simp [h2])).resolve_left (by simp [h2])
      conv_lhs => rw [e1.2, e2.2]
      simp only [det]; ring
  linarith

/-- four arcs, each sorted by slope -/
structure FourArcs (A : Fin 4 → List Vec) : Prop where
  arc : ∀ k, ∀ v ∈ A k, arc v = k
  ne : ∀ k, ∀ v ∈ A k, v ≠ 0
  slope : ∀ k, (A k).Pairwise SlopeLe

theorem sorted_halves (A : Fin 4 → List Vec) (h : FourArcs A) (h0 : (A 0 ++ A 1 ++ (A 2 ++ A 3)).sum = 0) :
    2 * area2 (A 0 ++ A 1 ++ (A 2 ++ A 3)) = ((A 0 ++ A 1 ++ (A 2 ++ A 3)).map fun v => ((A 0 ++ A 1 ++ (A 2 ++ A 3)).map fun w =>
      if (Upper v ↔ Upper w) then |det v w| else 0).sum).sum := by
  set U := A 0 ++ A 1 with hU
  set D := A 2 ++ A 3 with hD
  have uU : ∀ v ∈ U, Upper v := by
    intro v hv; rw [hU, List.mem_append] at hv
    rcases hv with hv | hv
    · exact (upper_iff v (h.ne _ v hv)).mpr (.inl (h.arc _ v hv))
    · exact (upper_iff v (h.ne _ v hv)).mpr (.inr (h.arc _ v hv))
  have uD : ∀ v ∈ D, ¬ Upper v := by
    intro v hv; rw [hD, List.mem_append] at hv
    rcases hv with hv | hv
    · rw [upper_iff v (h.ne _ v hv), h.arc _ v hv]; decide
    · rw [upper_iff v (h.ne _ v hv), h.arc _ v hv]; decide
  have sU : U.Pairwise fun v w => 0 ≤ det v w := by
    rw [hU, List.pairwise_append]
    refine ⟨(h.slope 0).imp_of_mem fun hv hw hs => det_arc_nonneg (by rw [h.arc _ _ hv, h.arc _ _ hw]) hs,
      (h.slope 1).imp_of_mem fun hv hw hs => det_arc_nonneg (by rw [h.arc _ _ hv, h.arc _ _ hw]) hs,
      fun v hv w hw => det_next_arc (.inl ⟨h.arc _ _ hv, h.arc _ _ hw⟩)⟩
  have sD : D.Pairwise fun v w => 0 ≤ det v w := by
    rw [hD, List.pairwise_append]
    refine ⟨(h.slope 2).imp_of_mem fun hv hw hs => det_arc_nonneg (by rw [h.arc _ _ hv, h.arc _ _ hw]) hs,
      (h.slope 3).imp_of_mem fun hv hw hs => det_arc_nonneg (by rw [h.arc _ _ hv, h.arc _ _ hw]) hs,
      fun v hv w hw => det_next_arc (.inr ⟨h.arc _ _ hv, h.arc _ _ hw⟩)⟩
  have e1 : ((U ++ D).filter fun v => Upper v) = U := by
    rw [List.filter_append, List.filter_eq_self.mpr (fun v hv => by simpa using uU v hv), List.filter_eq_nil_iff.mpr (fun v hv => by simpa using uD v hv)]; simp
  have e2 : ((U ++ D).filter fun v => ¬ Upper v) = D := by
    rw [List.filter_append, List.filter_eq_nil_iff.mpr (fun v hv => by simpa using uU v hv), List.filter_eq_self.mpr (fun v hv => by simpa using uD v hv)]; simp
  have p1 := pairAbs_filter (fun v => Upper v) (U ++ D)
  have p2 := pairAbs_filter (fun v => ¬ Upper v) (U ++ D)
  rw [e1] at p1; rw [e2] at p2
  have a : area2 (U ++ D) = area2 U + area2 D := by
    have : D.sum = - U.sum := by rw [List.sum_append] at h0; exact eq_neg_of_add_eq_zero_right h0
    rw [area2_append, this, det_neg_right]; simp
  rw [a, mul_add, area2_sorted U sU, area2_sorted D sD, p1, p2, ← List.sum_map_add]
  congr 2; funext v
  rw [← List.sum_map_add]; congr 2; funext w
  by_cases hv : Upper v <;> by_cases hw : Upper w <;> simp [hv, hw]

end Fences

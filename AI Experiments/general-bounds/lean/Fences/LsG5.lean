import Fences.LsG4

/-! Reference polygons of optimal fences: the data that are used -/

namespace Fences.LS
open Filter Topology MeasureTheory ComplexConjugate Finset GS GE
open Complex (I)

/-! ### transport of a choice to the fixed representatives -/

theorem to_free {n : ℕ} {J : Finset (Finset Cell)} (hJ : IsReps n J) {f : Finset Cell → Tup} (hf : ∀ P ∈ J, f P ∈ Op P) :
    ∃ f' : Finset Cell → Tup, (∀ P ∈ freeSys n, f' P ∈ Op P) ∧ ∀ G : Tup → ℝ, ∑ P ∈ J, G (f P) = ∑ P ∈ freeSys n, G (f' P) := by
  have h := reps_free hJ
  have ex : ∀ P ∈ freeSys n, ∃ Q ∈ J, Congruent P Q := fun P hP => by obtain ⟨Q, hQ, -⟩ := h.2 P (fs_poly hP); exact ⟨Q, hQ⟩
  choose! φ h1 h2 using ex
  refine ⟨fun P => f (φ P), fun P hP => by rw [Op_congr (h2 P hP)]; exact hf _ (h1 P hP), fun G => ?_⟩
  symm
  refine sum_nbij φ h1 (fun P hP Q hQ e => ?_) (fun Q hQ => ?_) fun P hP => rfl
  · have a := h2 P hP; have b := h2 Q hQ
    rw [show φ P = φ Q from e] at a
    exact free_inj (fs_spec n) hP hQ (a.trans b.symm)
  · obtain ⟨P, ⟨hP, hc⟩, -⟩ := (fs_spec n).2 Q (h.1 Q hQ)
    exact ⟨P, hP, free_inj h (h1 P hP) hQ ((h2 P hP).symm.trans hc.symm)⟩

/-- the vector of an option, not doubled -/
noncomputable def hv (w : Vec) : ℂ := ⟨(w.1 : ℝ) / 2, (w.2 : ℝ) / 2⟩
theorem hv_zero : hv 0 = 0 := by unfold hv; apply Complex.ext <;> simp
theorem hv_srt (P : Finset Cell) (a : Dart) (k : ℕ) : srt (hv (optV P a k)) = tv (tupOf P a k) := by
  have h := srt_cls (It P a k) a
  have h1 := tup_ac P a k
  unfold hv tv optV at *
  have e : ∀ x y : Dart, (⟨(((mid x - mid y).1 : ℤ) : ℝ) / 2, (((mid x - mid y).2 : ℤ) : ℝ) / 2⟩ : ℂ) = ⟨(((mid x).1 - (mid y).1 : ℤ) : ℝ) / 2, (((mid x).2 - (mid y).2 : ℤ) : ℝ) / 2⟩ := fun _ _ => rfl
  rw [e, h, ← h1.1, ← h1.2]; simp

/-! ### the area in terms of the sorted polygon -/

def LowC (v : ℂ) : Prop := v.im < 0 ∨ (v.im = 0 ∧ v.re < 0)
open Classical in
/-- `|det|` for vectors in the same half plane -/
noncomputable def kk (v w : ℂ) : ℝ := if (LowC v ↔ LowC w) then |dt v w| else 0

theorem pairAbs_double (l : List Vec) : 2 * pairAbs l = (l.map fun v => (l.map fun w => |det v w|).sum).sum := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    have e : (l.map fun x => |det x v| + (l.map fun w => |det x w|).sum).sum = (l.map fun w => |det v w|).sum + (l.map fun x => (l.map fun w => |det x w|).sum).sum := by
      rw [List.sum_map_add]; congr 1; congr 1; refine List.map_congr_left fun w _ => ?_; rw [det_swap, abs_neg]
    simp only [pairAbs, List.map_cons, List.sum_cons, det_self, abs_zero, zero_add]
    rw [e, ← ih]; ring

theorem low_hv (w : Vec) : LowC (hv w) ↔ Low w := by
  unfold LowC Low hv; simp only
  have h1 : ((w.2 : ℝ) / 2 < 0) ↔ w.2 < 0 := by rw [div_neg_iff]; norm_num
  have h2 : ((w.1 : ℝ) / 2 < 0) ↔ w.1 < 0 := by rw [div_neg_iff]; norm_num
  have h3 : ((w.2 : ℝ) / 2 = 0) ↔ w.2 = 0 := by simp
  rw [h1, h2, h3]
theorem dt_hv (v w : Vec) : (det v w : ℝ) = 4 * dt (hv v) (hv w) := by unfold det dt hv; push_cast; ring

theorem filter_sum {α : Type*} (p : α → Prop) [DecidablePred p] (g : α → ℝ) (l : List α) : ((l.filter p).map g).sum = (l.map fun x => if p x then g x else 0).sum := by
  induction l with
  | nil => simp
  | cons a l ih => by_cases h : p a <;> simp [List.filter_cons, h, ih]

theorem area2_kk (l : List Vec) (h0 : l.sum = 0) : (area2 l : ℝ) ≤ 2 * (l.map fun v => (l.map fun w => kk (hv v) (hv w)).sum).sum := by
  have h1 := area2_le_halves l h0
  have h2 := pairAbs_double (l.filter fun v => ¬ Low v)
  have h3 := pairAbs_double (l.filter fun v => Low v)
  have c : ∀ m : List Vec, ((m.map fun v => (m.map fun w => |det v w|).sum).sum : ℝ) = (m.map fun v => (m.map fun w => |(det v w : ℝ)|).sum).sum := fun m => by
    have e : ∀ (m : List Vec) (g : Vec → ℤ), (((m.map g).sum : ℤ) : ℝ) = (m.map fun v => (g v : ℝ)).sum := fun m g => by
      induction m with
      | nil => simp
      | cons a m ih => simp [ih]
    rw [e]; congr 1; refine List.map_congr_left fun v _ => ?_
    rw [e]; congr 1; refine List.map_congr_left fun w _ => ?_; push_cast; rfl
  have h2' : 2 * (pairAbs (l.filter fun v => ¬ Low v) : ℝ) = ((l.filter fun v => ¬ Low v).map fun v => ((l.filter fun v => ¬ Low v).map fun w => |(det v w : ℝ)|).sum).sum := by rw [← c]; exact_mod_cast h2
  have h3' : 2 * (pairAbs (l.filter fun v => Low v) : ℝ) = ((l.filter fun v => Low v).map fun v => ((l.filter fun v => Low v).map fun w => |(det v w : ℝ)|).sum).sum := by rw [← c]; exact_mod_cast h3
  have h1' : (area2 l : ℝ) ≤ pairAbs (l.filter fun v => ¬ Low v) + pairAbs (l.filter fun v => Low v) := by exact_mod_cast h1
  have key : 4 * (l.map fun v => (l.map fun w => kk (hv v) (hv w)).sum).sum = 2 * (pairAbs (l.filter fun v => ¬ Low v) : ℝ) + 2 * pairAbs (l.filter fun v => Low v) := by
    rw [h2', h3', filter_sum, filter_sum, ← List.sum_map_add, ← List.sum_map_mul_left]
    congr 1; refine List.map_congr_left fun v _ => ?_
    rw [filter_sum, filter_sum, ← List.sum_map_mul_left]
    have e : ∀ w, 4 * kk (hv v) (hv w) = if (Low v ↔ Low w) then |(det v w : ℝ)| else 0 := fun w => by
      unfold kk; simp only [low_hv]
      split_ifs
      · rw [dt_hv, abs_mul, abs_of_pos (show (0 : ℝ) < 4 by norm_num)]
      · ring
    simp only [e]
    by_cases hv : Low v <;> simp [hv]
  linarith

/-- for a closed polygon with edges sorted by direction the area is the sum over the half planes -/
theorem ar2_kk {N : ℕ} (v : Fin N → ℂ) (h0 : ∑ i, v i = 0) (hne : ∀ i, v i ≠ 0) (hs : ∀ i j, i < j → (v i).arg ≤ (v j).arg) : ∑ i, ∑ j, kk (v i) (v j) = 2 * ar2 v := by
  classical
  -- the three classes: `arg < 0`, `0 ≤ arg < π`, `arg = π`
  let a : Fin N → ℝ := fun i => if (v i).arg < 0 then 1 else 0
  let c : Fin N → ℝ := fun i => if (v i).arg = Real.pi then 1 else 0
  have hpi := Real.pi_pos
  have hsig : ∀ i, (v i).arg < 0 ↔ (v i).im < 0 := fun i => Complex.arg_neg_iff
  have hpi' : ∀ i, (v i).arg = Real.pi ↔ (v i).re < 0 ∧ (v i).im = 0 := fun i => Complex.arg_eq_pi_iff
  have hlow : ∀ i, LowC (v i) ↔ ((v i).arg < 0 ∨ (v i).arg = Real.pi) := fun i => by rw [hsig, hpi']; unfold LowC; tauto
  -- signs
  have sgn : ∀ i j, i < j → (LowC (v i) ↔ LowC (v j)) → |dt (v i) (v j)| = dt (v i) (v j) - 2 * (a i * c j) * dt (v i) (v j) := fun i j hij hl => by
    have h1 := hs i j hij
    rw [hlow, hlow] at hl
    have hb := Complex.arg_le_pi (v j); have hb' := Complex.neg_pi_lt_arg (v i)
    have p := mul_nonneg (norm_nonneg (v i)) (norm_nonneg (v j))
    by_cases hi : (v i).arg < 0 ∧ (v j).arg = Real.pi
    · have e : a i * c j = 1 := by simp only [a, c]; rw [ite_eq_left hi.1, ite_eq_left hi.2, one_mul]
      have hneg : dt (v i) (v j) ≤ 0 := by
        have := (hpi' j).1 hi.2; have h2 := (hsig i).1 hi.1
        unfold dt; rw [this.2]; nlinarith [this.1]
      rw [e, abs_of_nonpos hneg]; ring
    · have e : a i * c j = 0 := by
        simp only [a, c]; rcases not_and_or.1 hi with h | h <;> simp [h]
      have hpos : 0 ≤ dt (v i) (v j) := by
        rw [dt_polar]; refine mul_nonneg p (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) ?_)
        by_cases h2 : (v i).arg < 0
        · have : (v j).arg < 0 := (hl.1 (Or.inl h2)).resolve_right fun h => hi ⟨h2, h⟩
          linarith
        · push Not at h2; linarith
      rw [e, abs_of_nonneg hpos]; ring
  let b : Fin N → ℝ := fun i => 1 - a i - c i
  -- the pairs in different half planes
  have diff : ∀ i j, i < j → ¬ (LowC (v i) ↔ LowC (v j)) → a i * b j + b i * c j = 1 := fun i j hij hl => by
    have h1 := hs i j hij
    have hb := Complex.arg_le_pi (v j)
    rw [hlow, hlow] at hl
    simp only [a, b, c]
    by_cases h2 : (v i).arg < 0
    · have h3 : ¬ ((v j).arg < 0 ∨ (v j).arg = Real.pi) := fun h => hl ⟨fun _ => h, fun _ => Or.inl h2⟩
      rw [not_or] at h3
      simp [h2, h3.1, h3.2]
    · by_cases h3 : (v i).arg = Real.pi
      · have : (v j).arg = Real.pi := le_antisymm hb (h3 ▸ h1)
        exact absurd ⟨fun _ => Or.inr this, fun _ => Or.inr h3⟩ hl
      · have h4 : (v j).arg < 0 ∨ (v j).arg = Real.pi := by by_contra h; exact hl ⟨fun h' => absurd h' (by tauto), fun h' => absurd h' h⟩
        have h5 : ¬ (v j).arg < 0 := by push Not at h2; linarith
        simp [h2, h3, h4.resolve_left h5]
  have same : ∀ i j, i < j → (LowC (v i) ↔ LowC (v j)) → a i * b j + b i * c j = 0 := fun i j hij hl => by
    have h1 := hs i j hij
    rw [hlow, hlow] at hl
    simp only [a, b, c]
    by_cases h2 : (v i).arg < 0
    · have h5 : ¬ (v i).arg = Real.pi := fun h => by linarith
      rcases hl.1 (Or.inl h2) with h3 | h3
      · have h4 : ¬ (v j).arg = Real.pi := fun h => by linarith
        simp only [h2, h3, h4, h5, ite_true, ite_false]; norm_num
      · have h4 : ¬ (v j).arg < 0 := fun h => by linarith
        rw [ite_eq_left h2, ite_eq_right h4, ite_eq_left h3, ite_eq_right h5]; norm_num
    · by_cases h3 : (v i).arg = Real.pi
      · rw [ite_eq_right h2, ite_eq_left h3]; ring
      · have h4 : ¬ ((v j).arg < 0 ∨ (v j).arg = Real.pi) := fun h => by rcases hl.2 h with h | h <;> contradiction
        rw [not_or] at h4; rw [ite_eq_right h2, ite_eq_right h4.2]; ring
  -- one formula for all pairs
  have all : ∀ i j, i < j → kk (v i) (v j) = dt (v i) (v j) - (a i * b j + b i * c j + 2 * (a i * c j)) * dt (v i) (v j) := fun i j hij => by
    unfold kk; split_ifs with h
    · rw [sgn i j hij h, same i j hij h]; ring
    · have h1 := diff i j hij h
      have : a i * c j = 0 := by
        rw [hlow, hlow] at h
        simp only [a, c]; by_cases h2 : (v i).arg < 0
        · by_cases h3 : (v j).arg = Real.pi
          · exact absurd ⟨fun _ => Or.inr h3, fun _ => Or.inl h2⟩ h
          · simp [h3]
        · simp [h2]
      rw [h1, this]; ring
  -- pairs in the wrong order do not contribute to the correction
  have wrong : ∀ i j, ¬ i < j → (a i * b j + b i * c j + 2 * (a i * c j)) * dt (v i) (v j) = 0 := fun i j hij => by
    rcases (not_lt.1 hij).eq_or_lt with h | h
    · subst h; unfold dt; ring
    · have h1 := hs j i h
      have hb := Complex.arg_le_pi (v i)
      have : a i * b j + b i * c j + 2 * (a i * c j) = 0 := by
        simp only [a, b, c]
        by_cases h2 : (v i).arg < 0
        · have h3 : (v j).arg < 0 := by linarith
          have h4 : (v j).arg ≠ Real.pi := by linarith
          simp [h2, h3, h4]
        · by_cases h3 : (v j).arg = Real.pi
          · have h4 : (v i).arg = Real.pi := le_antisymm hb (h3 ▸ h1)
            simp [h2, h3, h4, hpi.not_gt]
          · simp [h2, h3]
      rw [this, zero_mul]
  -- the correction vanishes for closed polygons
  have hcorr : ∑ i, ∑ j, (a i * b j + b i * c j + 2 * (a i * c j)) * dt (v i) (v j) = 0 := by
    have r0 : ∑ i, (v i).re = 0 := by have := congrArg Complex.re h0; simpa using this
    have r1 : ∑ i, (v i).im = 0 := by have := congrArg Complex.im h0; simpa using this
    have e : ∀ i j, (a i * b j + b i * c j + 2 * (a i * c j)) * dt (v i) (v j) =
        (a i * (v i).re) * (v j).im - (a i * (v i).im) * (v j).re + ((v i).re * (c j * (v j).im) - (v i).im * (c j * (v j).re)) -
          ((a i * (v i).re) * (a j * (v j).im) - (a i * (v i).im) * (a j * (v j).re)) - ((c i * (v i).re) * (c j * (v j).im) - (c i * (v i).im) * (c j * (v j).re)) := fun i j => by
      simp only [b]; unfold dt; ring
    simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, r0, r1]; ring
  have hsymk : ∀ i j, kk (v i) (v j) = kk (v j) (v i) := fun i j => by
    unfold kk; have : dt (v j) (v i) = -dt (v i) (v j) := by unfold dt; ring
    rw [this, abs_neg]; simp only [iff_comm]
  have hself : ∀ i, kk (v i) (v i) = 0 := fun i => by unfold kk dt; simp; ring
  have e1 : ∑ i, ∑ j, kk (v i) (v j) = 2 * ∑ i, ∑ j, if i < j then kk (v i) (v j) else 0 := by
    have : ∑ i, ∑ j, kk (v i) (v j) = ∑ i, ∑ j, (if i < j then kk (v i) (v j) else 0) + ∑ i, ∑ j, (if j < i then kk (v j) (v i) else 0) := by
      rw [← sum_add_distrib]; refine sum_congr rfl fun i _ => ?_
      rw [← sum_add_distrib]; refine sum_congr rfl fun j _ => ?_
      rcases lt_trichotomy i j with h | h | h
      · simp [h, h.not_gt]
      · subst h; simp [hself]
      · simp [h, h.not_gt, hsymk i j]
    rw [this, sum_comm (f := fun i j => if j < i then kk (v j) (v i) else 0), two_mul]
  have e2 : ∑ i, ∑ j, (if i < j then kk (v i) (v j) else 0) = ar2 v - ∑ i, ∑ j, (a i * b j + b i * c j + 2 * (a i * c j)) * dt (v i) (v j) := by
    unfold ar2; rw [← sum_sub_distrib]; refine sum_congr rfl fun i _ => ?_
    rw [← sum_sub_distrib]; refine sum_congr rfl fun j _ => ?_
    by_cases h : i < j
    · simp only [h, ite_true]; rw [all i j h]
    · simp only [h, ite_false]; rw [wrong i j h]; ring
  rw [e1, e2, hcorr]; ring

/-! ### the data of a reference polygon -/

/-- the partial sums -/
noncomputable def ps {N : ℕ} (v : Fin N → ℂ) (j : ℕ) : ℂ := ∑ i : Fin N, if (i : ℕ) < j then v i else 0

structure RefD (n : ℕ) (K : Set ℂ) (N : ℕ) (v : Fin N → ℂ) (f : Finset Cell → Tup) : Prop where
  closed : ∑ i, v i = 0
  ne : ∀ i, v i ≠ 0
  sorted : ∀ i j, i < j → (v i).arg ≤ (v j).arg
  hull : ∃ c, K = convexHull ℝ {x | ∃ j ≤ N, x = c + ps v j}
  area : 2 * (ff n : ℝ) - n ^ 2 * Afree n / 4 ≤ ar2 v
  op : ∀ P ∈ freeSys n, f P ∈ Op P
  link : ∀ G : ℂ → ℝ, Inv4 G → G 0 = 0 → ∑ P ∈ freeSys n, G (tv (f P)) = ∑ i, G (v i)

theorem take_filter (L : List ℂ) : {x | ∃ j ≤ L.length, x = (L.take j).sum} = {x | ∃ j ≤ (L.filter fun z => z ≠ 0).length, x = ((L.filter fun z => z ≠ 0).take j).sum} := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    have e : ∀ M : List ℂ, ∀ a : ℂ, {x | ∃ j ≤ (a :: M).length, x = ((a :: M).take j).sum} = {0} ∪ (a + ·) '' {x | ∃ j ≤ M.length, x = (M.take j).sum} := fun M a => by
      ext x; simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_singleton_iff, Set.mem_image]
      constructor
      · rintro ⟨j, hj, rfl⟩
        rcases j with _ | j
        · left; simp
        · right; exact ⟨_, ⟨j, by simpa using hj, rfl⟩, by simp⟩
      · rintro (rfl | ⟨_, ⟨j, hj, rfl⟩, rfl⟩)
        · exact ⟨0, by simp, by simp⟩
        · exact ⟨j + 1, by simpa using hj, by simp⟩
    rw [e, ih]
    by_cases h : a = 0
    · subst h
      have : ((0 : ℂ) :: L).filter (fun z => z ≠ 0) = L.filter fun z => z ≠ 0 := by simp
      rw [this]
      ext x; simp only [zero_add, Set.image_id', Set.mem_union, Set.mem_singleton_iff, or_iff_right_iff_imp]
      rintro rfl; exact ⟨0, by simp, by simp⟩
    · have : (a :: L).filter (fun z => z ≠ 0) = a :: L.filter fun z => z ≠ 0 := by simp [h]
      rw [this, e]

theorem refd {n : ℕ} {K : Set ℂ} (h : IsRefPolygon n K) : ∃ N v f, RefD n K N v f := by
  classical
  obtain ⟨F, R, l, hF, hR, hRc, hl, hnd, hsub, h8, hV0, L, hperm, hsort, c, hK⟩ := h
  set V : List ℂ := l.map fun x => ⟨((optV x.1 x.2.1 x.2.2).1 : ℝ) / 2, ((optV x.1 x.2.1 x.2.2).2 : ℝ) / 2⟩ with hV
  have hVe : V = l.map fun x => hv (optV x.1 x.2.1 x.2.2) := rfl
  set M := L.filter fun z => z ≠ 0 with hM
  let v : Fin M.length → ℂ := fun i => M[i]
  -- sums over the list
  have hsum : ∀ G : ℂ → ℝ, G 0 = 0 → (l.map fun x => G (hv (optV x.1 x.2.1 x.2.2))).sum = ∑ i, G (v i) := fun G hG => by
    have e1 : (l.map fun x => G (hv (optV x.1 x.2.1 x.2.2))).sum = (L.map G).sum := by
      rw [(hperm.map G).sum_eq, hVe, List.map_map]; rfl
    have e2 : (L.map G).sum = (M.map G).sum := by
      rw [hM]; clear * - hG
      induction L with
      | nil => rfl
      | cons a L ih => by_cases h : a = 0 <;> simp [List.filter_cons, h, hG, ih]
    rw [e1, e2, ← Fin.sum_univ_fun_getElem M G]; rfl
  have hMsum : M.sum = 0 := by
    have : L.sum = 0 := by rw [hperm.sum_eq]; exact hV0
    rw [← this, hM]; clear * -
    induction L with
    | nil => rfl
    | cons a L ih => by_cases h : a = 0 <;> simpa [List.filter_cons, h] using ih
  have hvsum : ∑ i, v i = 0 := by rw [← hMsum, ← Fin.sum_univ_getElem]; rfl
  have hMne : ∀ z ∈ M, z ≠ 0 := fun z hz => by have := (List.mem_filter.1 hz).2; simpa using this
  have hne : ∀ i, v i ≠ 0 := fun i => hMne _ (List.getElem_mem _)
  have hs : ∀ i j, i < j → (v i).arg ≤ (v j).arg := fun i j hij => by
    have h1 : M.Pairwise fun v w => v = 0 ∨ w = 0 ∨ v.arg ≤ w.arg := hsort.filter _
    have h2 := List.pairwise_iff_getElem.1 h1 i j i.2 j.2 hij
    exact (h2.resolve_left (hne i)).resolve_left (hne j)
  -- the choice
  obtain ⟨J, g, hJ, hg1, hg2, -⟩ := sum_reps hl
  have hgop : ∀ P ∈ J, g P ∈ Op P := fun P hP => by
    by_cases h : ∀ y ∈ l, y.1 ≠ P
    · rw [hg2 P hP h]; exact Set.mem_insert _ _
    · push Not at h
      obtain ⟨y, hy, rfl⟩ := h
      rw [(hg1 y hy).2]; exact Set.mem_insert_of_mem _ ⟨_, _, (hl.options y hy).2, rfl⟩
  have hgs : ∀ G : Tup → ℝ, G nul = 0 → ∑ P ∈ J, G (g P) = (l.map fun y => G (tE y)).sum := fun G hG => by
    have e : (l.map fun y => G (tE y)).sum = ∑ P ∈ (l.map fun x => x.1).toFinset, G (g P) := by
      rw [List.sum_toFinset _ hnd, List.map_map]; congr 1
      exact List.map_congr_left fun y hy => by simp only [Function.comp]; rw [(hg1 y hy).2]
    rw [e]; symm
    refine sum_subset (fun P hP => ?_) fun P hP hP' => ?_
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hP); exact (hg1 y hy).1
    · rw [hg2 P hP fun y hy e => hP' (List.mem_toFinset.2 (List.mem_map.2 ⟨y, hy, e⟩)), hG]
  obtain ⟨f, hf1, hf2⟩ := to_free hJ hgop
  refine ⟨M.length, v, f, ⟨hvsum, hne, hs, ⟨c, ?_⟩, ?_, hf1, fun G hG hG0 => ?_⟩⟩
  · rw [hK]; congr 1
    have h1 := take_filter L
    have h2 : ∀ j ≤ M.length, (M.take j).sum = ps v j := fun j hj => by
      unfold ps
      rw [← Fin.sum_univ_getElem (M.take j), ← sum_filter]
      have hlen : (M.take j).length = j := by simp [hj]
      refine sum_nbij (fun i => ⟨i, by have := i.2; omega⟩) (fun i _ => ?_) (fun a _ b _ h => ?_) (fun i hi => ?_) (fun i _ => ?_)
      · rw [mem_filter]; exact ⟨mem_univ _, by have := i.2; simp only; omega⟩
      · simp only [Fin.mk.injEq] at h; exact Fin.ext h
      · rw [mem_coe, mem_filter] at hi
        exact ⟨⟨i, by omega⟩, mem_coe.2 (mem_univ _), rfl⟩
      · simp [v]
    ext x; constructor
    · rintro ⟨j, hj, rfl⟩
      have : (L.take j).sum ∈ {x | ∃ j ≤ L.length, x = (L.take j).sum} := ⟨j, hj, rfl⟩
      rw [h1] at this; obtain ⟨j', hj', e⟩ := this
      exact ⟨j', hj', by rw [e, ← h2 j' hj']⟩
    · rintro ⟨j, hj, rfl⟩
      have : (M.take j).sum ∈ {x | ∃ j ≤ M.length, x = (M.take j).sum} := ⟨j, hj, rfl⟩
      rw [← h1] at this; obtain ⟨j', hj', e⟩ := this
      exact ⟨j', hj', by rw [← h2 j hj, e]⟩
  · -- the area
    set W : List Vec := l.map fun x => optV x.1 x.2.1 x.2.2 with hW'
    have hW0 : W.sum = 0 := by
      have e : ∀ m : List Vec, (m.map hv).sum = hv m.sum := fun m => by
        induction m with
        | nil => simp [hv_zero]
        | cons a m ih => rw [List.map_cons, List.sum_cons, List.sum_cons, ih]; unfold hv; apply Complex.ext <;> simp <;> ring
      have h1 : hv W.sum = 0 := by rw [← e, hW', List.map_map]; exact hV0
      have h2 := congrArg Complex.re h1; have h3 := congrArg Complex.im h1
      unfold hv at h2 h3; simp at h2 h3
      exact Prod.ext h2 h3
    have h1 := area2_kk W hW0
    have k0 : ∀ z, kk z 0 = 0 ∧ kk 0 z = 0 := fun z => by unfold kk dt; simp
    have h2 : (W.map fun v => (W.map fun w => kk (hv v) (hv w)).sum).sum = ∑ i, ∑ j, kk (v i) (v j) := by
      rw [hW', List.map_map]
      have e : ∀ z : ℂ, ((l.map fun x => optV x.1 x.2.1 x.2.2).map fun w => kk z (hv w)).sum = ∑ j, kk z (v j) := fun z => by
        rw [List.map_map]; exact hsum (fun w => kk z w) (k0 z).1
      have := hsum (fun z => ∑ j, kk z (v j)) (sum_eq_zero fun j _ => (k0 _).2)
      rw [← this]; congr 1; exact List.map_congr_left fun x _ => by simp only [Function.comp]; exact e _
    rw [h2, ar2_kk v hvsum hne hs] at h1
    have h3 := optd_sum_le l hl.options
    have hF' : (l.map fun x => x.1).toFinset ⊆ F := fun P hP => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hP); exact hsub x hx
    have hlen : l.length ≤ Afree n := by
      have := card_le_card hF'
      rw [List.toFinset_card_of_nodup hnd, List.length_map] at this
      exact this.trans (card_free (fence_free hF) (fs_spec n)).le
    have h4 : 8 * (ff n : ℝ) ≤ area2 W + l.length * (n : ℝ) ^ 2 := by
      rw [← hRc]; have : 8 * (R.card : ℤ) ≤ area2 W + l.length * (n : ℤ) ^ 2 := by linarith
      exact_mod_cast this
    have h5 : (l.length : ℝ) * (n : ℝ) ^ 2 ≤ Afree n * (n : ℝ) ^ 2 := by gcongr
    linarith
  · rw [← hf2 fun t => G (tv t), hgs (fun t => G (tv t)) (by rw [tv_nul]; exact hG0), ← hsum G hG0]
    congr 1; refine List.map_congr_left fun x _ => ?_
    show G (tv (tupOf _ _ _)) = _
    rw [← hv_srt, ← hG]

/-- **control**: the optimal fences have a reference polygon -/
theorem ref_exists {n : ℕ} (hn : 50 ≤ n) : ∃ K, IsRefPolygon n K := by
  classical
  obtain ⟨F, R, hF, hR, hc⟩ := ff_region hn
  obtain ⟨-, -, -, -, -, -, hbig⟩ := core hn
  obtain ⟨l, h1, h2, h3, h4, h5⟩ := fence_selection hF hR (by rw [hc]; exact hbig)
  set V : List ℂ := l.map fun x => ⟨((optV x.1 x.2.1 x.2.2).1 : ℝ) / 2, ((optV x.1 x.2.1 x.2.2).2 : ℝ) / 2⟩ with hV
  let r : ℂ → ℂ → Prop := fun v w => v.arg ≤ w.arg
  haveI : IsTrans ℂ r := ⟨fun _ _ _ => le_trans⟩
  haveI : Std.Total r := ⟨fun a b => le_total a.arg b.arg⟩
  let L := V.insertionSort r
  refine ⟨convexHull ℝ {x | ∃ j ≤ L.length, x = 0 + (L.take j).sum}, F, R, l, hF, hR, hc, h1, h2, h3, h5, ?_, L, List.perm_insertionSort r V, ?_, 0, rfl⟩
  · have e : ∀ m : List Vec, (m.map hv).sum = hv m.sum := fun m => by
      induction m with
      | nil => simp [hv_zero]
      | cons a m ih => rw [List.map_cons, List.sum_cons, List.sum_cons, ih]; unfold hv; apply Complex.ext <;> simp <;> ring
    have h6 := e (l.map fun x => optV x.1 x.2.1 x.2.2)
    rw [h4, hv_zero, List.map_map] at h6; exact h6
  · exact (List.pairwise_insertionSort r V).imp fun h => Or.inr (Or.inr h)

end Fences.LS
#print axioms Fences.LS.refd
#print axioms Fences.LS.ref_exists

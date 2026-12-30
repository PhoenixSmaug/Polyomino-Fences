import Fences.Loss

/-!
# Symmetrisation (Lemma 4 + sorting) and the linear bound (Lemma 6)

* `area2_le_Phi`:  `8 * area2 l ≤ Phi l`  for every closed sequence `l`.
* `Phi_mul_le`:  `Phi l * Phi L ≤ (Gsum l L)^2`  for all sequences.
-/

namespace Fences
open Finset

/-- all numerators are integers when slopes are written with denominator `N` -/
def DivN (N : ℕ) (v : Vec) : Prop := cA v = 0 ∨ ∃ m : ℕ, m ≤ N ∧ cA v * m = cC v * N

theorem telescope (N M : ℕ) (hM : 0 < M) (h : M ≤ N) :
    ∑ τ ∈ range N, (if M ≤ τ then ((N : ℚ) / τ - N / (τ + 1)) else 0) = N / M - 1 := by
  induction N, h using Nat.le_induction with
  | base =>
      rw [Finset.sum_eq_zero]
      · have : (M : ℚ) ≠ 0 := by positivity
        rw [div_self this]; ring
      · intro τ hτ; rw [ite_eq_right]; simpa using hτ
  | succ K hK ih =>
      have hK0 : (0 : ℚ) < K := by exact_mod_cast lt_of_lt_of_le hM hK
      have hM0 : (0 : ℚ) < M := by exact_mod_cast hM
      have : ∑ τ ∈ range (K + 1), (if M ≤ τ then (((K + 1 : ℕ) : ℚ) / τ - (K + 1 : ℕ) / (τ + 1)) else 0) =
          ((K + 1 : ℕ) : ℚ) / K * ∑ τ ∈ range (K + 1), (if M ≤ τ then ((K : ℚ) / τ - K / (τ + 1)) else 0) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun τ _ => ?_
        split_ifs with h
        · have : (0 : ℚ) < τ := by exact_mod_cast lt_of_lt_of_le hM h
          field_simp
        · simp
      rw [this, Finset.sum_range_succ, ih, ite_eq_left hK]
      push_cast; field_simp; ring

/-- thresholds at all multiples of `1/N` -/
noncomputable def unitThresholds (N : ℕ) (hN : 0 < N) : Thresholds (Fin N) (DivN N) where
  Q := N
  Q_pos := by exact_mod_cast hN
  ds _ := 1
  dt τ := if (τ : ℕ) = 0 then 0 else N * ((N : ℚ) / (τ : ℕ) - N / ((τ : ℕ) + 1))
  ds_nonneg _ := by norm_num
  dt_nonneg τ := by
    split_ifs with h
    · exact le_rfl
    · have : (0 : ℚ) < (τ : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero h
      apply mul_nonneg (by positivity)
      rw [sub_nonneg]; exact div_le_div_of_nonneg_left (by positivity) this (by linarith)
  I τ v := if cC v * N ≤ (τ : ℕ) * cA v then 1 else 0
  smax v w hv hw := by
    by_cases ha : cA v = 0
    · have : cC v = 0 := le_antisymm (ha ▸ cC_le_cA v) (cC_nonneg v)
      simp [ha, this]
    by_cases ha' : cA w = 0
    · have : cC w = 0 := le_antisymm (ha' ▸ cC_le_cA w) (cC_nonneg w)
      simp [ha', this]
    obtain ⟨m, hm, e⟩ := hv.resolve_left ha
    obtain ⟨m', hm', e'⟩ := hw.resolve_left ha'
    have p : 0 < cA v := lt_of_le_of_ne (cA_nonneg v) (Ne.symm ha)
    have p' : 0 < cA w := lt_of_le_of_ne (cA_nonneg w) (Ne.symm ha')
    have hI : ∀ (τ : ℕ) , (cC v * N ≤ τ * cA v ↔ m ≤ τ) := fun τ => by
      rw [← e, mul_comm]; constructor
      · intro h; exact_mod_cast le_of_mul_le_mul_right h p
      · intro h; exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) p.le
    have hI' : ∀ (τ : ℕ) , (cC w * N ≤ τ * cA w ↔ m' ≤ τ) := fun τ => by
      rw [← e', mul_comm]; constructor
      · intro h; exact_mod_cast le_of_mul_le_mul_right h p'
      · intro h; exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) p'.le
    have hs : (∑ j : Fin N, (1 : ℚ) * ((if cC v * N ≤ ((j : ℕ) : ℤ) * cA v then 1 else 0) *
        (if cC w * N ≤ ((j : ℕ) : ℤ) * cA w then 1 else 0))) = N - max m m' := by
      simp only [hI, hI']
      rw [Fin.sum_univ_eq_sum_range (fun τ => (1 : ℚ) * ((if m ≤ τ then 1 else 0) * (if m' ≤ τ then 1 else 0))) N]
      have : ∀ τ, (1 : ℚ) * ((if m ≤ τ then 1 else 0) * (if m' ≤ τ then 1 else 0)) = if max m m' ≤ τ then 1 else 0 := by
        intro τ; simp only [max_le_iff]; split_ifs <;> simp_all
      simp only [this, Finset.sum_boole]
      have : (range N).filter (fun τ => max m m' ≤ τ) = Finset.Ico (max m m') N := by
        ext τ; simp only [mem_filter, mem_range, mem_Ico]; omega
      rw [this, Nat.card_Ico, Nat.cast_sub (max_le hm hm')]
    rw [hs]
    have e1 : (cA v * m : ℚ) = cC v * N := by exact_mod_cast e
    have e2 : (cA w * m' : ℚ) = cC w * N := by exact_mod_cast e'
    have hNq : (0 : ℚ) ≤ N := by positivity
    have hAA : (0 : ℚ) ≤ cA v * cA w := by exact_mod_cast (mul_pos p p').le
    rw [mul_max_of_nonneg _ _ hNq, Nat.cast_max]
    rw [show (cA v * cA w * (N - (N - max (m : ℚ) m')) : ℚ) = cA v * cA w * max (m : ℚ) m' by ring, mul_max_of_nonneg _ _ hAA, max_comm]
    congr 1
    · linear_combination (-(cA w : ℚ)) * e1
    · linear_combination (-(cA v : ℚ)) * e2
  smin v w hv hw := by
    by_cases ha : cA v = 0
    · have : cC v = 0 := le_antisymm (ha ▸ cC_le_cA v) (cC_nonneg v)
      simp [ha, this]
    by_cases ha' : cA w = 0
    · have : cC w = 0 := le_antisymm (ha' ▸ cC_le_cA w) (cC_nonneg w)
      simp [ha', this]
    obtain ⟨m, hm, e⟩ := hv.resolve_left ha
    obtain ⟨m', hm', e'⟩ := hw.resolve_left ha'
    have p : 0 < cA v := lt_of_le_of_ne (cA_nonneg v) (Ne.symm ha)
    have p' : 0 < cA w := lt_of_le_of_ne (cA_nonneg w) (Ne.symm ha')
    by_cases hc : cC v = 0
    · have : (0 : ℚ) ≤ cA v * cC w := by exact_mod_cast mul_nonneg p.le (cC_nonneg w)
      simp [hc, this]
    by_cases hc' : cC w = 0
    · have : (0 : ℚ) ≤ cC v * cA w := by exact_mod_cast mul_nonneg (cC_nonneg v) p'.le
      simp [hc', this]
    have q : 0 < cC v := lt_of_le_of_ne (cC_nonneg v) (Ne.symm hc)
    have q' : 0 < cC w := lt_of_le_of_ne (cC_nonneg w) (Ne.symm hc')
    have hm0 : 0 < m := by
      rcases Nat.eq_zero_or_pos m with rfl | h
      · have : 0 < cC v * N := by positivity
        simp at e; omega
      · exact h
    have hm0' : 0 < m' := by
      rcases Nat.eq_zero_or_pos m' with rfl | h
      · have : 0 < cC w * N := by positivity
        simp at e'; omega
      · exact h
    have hI : ∀ (τ : ℕ) , (cC v * N ≤ τ * cA v ↔ m ≤ τ) := fun τ => by
      rw [← e, mul_comm]; constructor
      · intro h; exact_mod_cast le_of_mul_le_mul_right h p
      · intro h; exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) p.le
    have hI' : ∀ (τ : ℕ) , (cC w * N ≤ τ * cA w ↔ m' ≤ τ) := fun τ => by
      rw [← e', mul_comm]; constructor
      · intro h; exact_mod_cast le_of_mul_le_mul_right h p'
      · intro h; exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) p'.le
    have hs : (∑ j : Fin N, (if (j : ℕ) = 0 then (0 : ℚ) else N * ((N : ℚ) / (j : ℕ) - N / ((j : ℕ) + 1))) *
        ((if cC v * N ≤ ((j : ℕ) : ℤ) * cA v then 1 else 0) *
        (if cC w * N ≤ ((j : ℕ) : ℤ) * cA w then 1 else 0))) = N * (N / (max m m' : ℕ) - 1) := by
      simp only [hI, hI']
      rw [Fin.sum_univ_eq_sum_range (fun τ => (if τ = 0 then (0 : ℚ) else N * ((N : ℚ) / τ - N / (τ + 1))) *
        ((if m ≤ τ then 1 else 0) * (if m' ≤ τ then 1 else 0))) N,
        ← telescope N (max m m') (by omega) (max_le hm hm'), Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ => ?_
      by_cases h1 : m ≤ τ <;> by_cases h2 : m' ≤ τ
      · have : τ ≠ 0 := by omega
        simp [h1, h2, this]
      all_goals simp [h1, h2]
    rw [hs]
    have e1 : (cA v * m : ℚ) = cC v * N := by exact_mod_cast e
    have e2 : (cA w * m' : ℚ) = cC w * N := by exact_mod_cast e'
    have hNq : (0 : ℚ) < N := by exact_mod_cast hN
    have hm0q : (0 : ℚ) < m := by exact_mod_cast hm0
    have hm0q' : (0 : ℚ) < m' := by exact_mod_cast hm0'
    have hAA : (0 : ℚ) < cA v * cA w := by exact_mod_cast (mul_pos p p')
    have c1 : (cC v : ℚ) = cA v * m / N := by field_simp; linarith
    have c2 : (cC w : ℚ) = cA w * m' / N := by field_simp; linarith
    rcases le_total m m' with h | h
    · have hq : (m : ℚ) ≤ m' := by exact_mod_cast h
      have : (cC v * cA w : ℚ) ≤ cA v * cC w := by
        rw [c1, c2]
        have : (cA v * m / N * cA w : ℚ) = cA v * cA w * m / N := by ring
        rw [this, show (cA v * (cA w * m' / N) : ℚ) = cA v * cA w * m' / N by ring]
        gcongr
      rw [min_eq_right this, max_eq_right h, c1, c2]; field_simp; ring
    · have hq : (m' : ℚ) ≤ m := by exact_mod_cast h
      have : (cA v * cC w : ℚ) ≤ cC v * cA w := by
        rw [c1, c2]
        have : (cA v * m / N * cA w : ℚ) = cA v * cA w * m / N := by ring
        rw [this, show (cA v * (cA w * m' / N) : ℚ) = cA v * cA w * m' / N by ring]
        gcongr
      rw [min_eq_left this, max_eq_left h, c1, c2]; field_simp; ring

/-- a common denominator for the slopes of finitely many vectors -/
theorem exists_denominator (l : List Vec) : ∃ N : ℕ, 0 < N ∧ ∀ v ∈ l, DivN N v := by
  induction l with
  | nil => exact ⟨1, one_pos, by simp⟩
  | cons v l ih =>
      obtain ⟨N, hN, h⟩ := ih
      by_cases ha : cA v = 0
      · exact ⟨N, hN, List.forall_mem_cons.mpr ⟨.inl ha, h⟩⟩
      have p : 0 < cA v := lt_of_le_of_ne (cA_nonneg v) (Ne.symm ha)
      obtain ⟨a, ea⟩ := Int.eq_ofNat_of_zero_le p.le
      obtain ⟨c, ec⟩ := Int.eq_ofNat_of_zero_le (cC_nonneg v)
      have hca : c ≤ a := by have := cC_le_cA v; rw [ea, ec] at this; exact_mod_cast this
      refine ⟨a * N, Nat.mul_pos (by omega) hN, List.forall_mem_cons.mpr ⟨.inr ⟨c * N, Nat.mul_le_mul_right _ hca, ?_⟩, ?_⟩⟩
      · rw [ea, ec]; push_cast; ring
      · intro w hw
        rcases h w hw with h0 | ⟨m, hm, e⟩
        · exact .inl h0
        · exact .inr ⟨a * m, Nat.mul_le_mul_left _ hm, by push_cast; linear_combination (a : ℤ) * e⟩

/-- **Symmetrisation**: `area ≤ F(M)` for every closed sequence of vectors. -/
theorem area2_le_Phi (l : List Vec) (h0 : l.sum = 0) : 8 * area2 l ≤ Phi l := by
  obtain ⟨N, hN, h⟩ := exists_denominator l
  let θ := unitThresholds N hN
  have key := lossBound θ l h0 h
  have h1 : 0 ≤ ∑ j, θ.ds j * (4 * ∑ k, xs θ l j k ^ 2 - (∑ k, xs θ l j k) ^ 2) := by
    refine Finset.sum_nonneg fun j _ => mul_nonneg (θ.ds_nonneg j) ?_
    simp only [Fin.sum_univ_four]
    nlinarith [sq_nonneg (xs θ l j 0 - xs θ l j 1), sq_nonneg (xs θ l j 0 - xs θ l j 2), sq_nonneg (xs θ l j 0 - xs θ l j 3),
      sq_nonneg (xs θ l j 1 - xs θ l j 2), sq_nonneg (xs θ l j 1 - xs θ l j 3), sq_nonneg (xs θ l j 2 - xs θ l j 3)]
  have h2 : 0 ≤ 4 * ∑ j, θ.dt j * ∑ k, ys θ l j k ^ 2 := by
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ => mul_nonneg (θ.dt_nonneg j) ?_)
    exact Finset.sum_nonneg fun k _ => sq_nonneg _
  have : (8 * area2 l : ℚ) ≤ Phi l := le_of_mul_le_mul_left (by linarith) θ.Q_pos
  exact_mod_cast this

/-- `G`: the mixed sum of `phi` over two sequences -/
def Gsum (l L : List Vec) : ℤ := (l.map fun v => (L.map fun w => phi v w).sum).sum

theorem Phi_eq_Gsum (l : List Vec) : Phi l = Gsum l l := rfl

theorem phi_nonneg (v w : Vec) : 0 ≤ phi v w := by
  unfold phi; exact le_max_of_le_left (mul_nonneg (cA_nonneg v) (add_nonneg (cA_nonneg w) (cC_nonneg w)))

theorem Gsum_nonneg (l L : List Vec) : 0 ≤ Gsum l L := by
  unfold Gsum
  refine List.sum_nonneg ?_
  simp only [List.mem_map]; rintro _ ⟨v, _, rfl⟩
  refine List.sum_nonneg ?_
  simp only [List.mem_map]; rintro _ ⟨w, _, rfl⟩
  exact phi_nonneg v w

variable {ι : Type} [Fintype ι] {P : Vec → Prop} (θ : Thresholds ι P)

theorem Gsum_formula (l L : List Vec) (h : ∀ v ∈ l, P v) (h' : ∀ v ∈ L, P v) :
    θ.Q * Gsum l L = 2 * θ.Q * ((∑ i : Fin l.length, (cA l[i] : ℚ)) * ∑ i : Fin L.length, (cA L[i] : ℚ))
      - ∑ j, θ.ds j * ((∑ i : Fin l.length, θ.I j l[i] * cA l[i]) * ∑ i : Fin L.length, θ.I j L[i] * cA L[i]) := by
  have hP : ∀ i : Fin l.length, P l[i] := fun i => h _ (List.getElem_mem _)
  have hP' : ∀ i : Fin L.length, P L[i] := fun i => h' _ (List.getElem_mem _)
  have e : ∑ j, θ.ds j * ((∑ i : Fin l.length, θ.I j l[i] * cA l[i]) * ∑ i : Fin L.length, θ.I j L[i] * cA L[i]) =
      ∑ i : Fin l.length, ∑ i' : Fin L.length, ∑ j, θ.ds j * (θ.I j l[i] * cA l[i] * (θ.I j L[i'] * cA L[i'])) := by
    simp_rw [Finset.sum_mul_sum, Finset.mul_sum]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [e, Finset.sum_mul_sum]
  unfold Gsum; rw [list_sum_fin]; simp_rw [list_sum_fin]
  push_cast
  simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
  have := θ.smax _ _ (hP i) (hP' i')
  have h3 : ∑ j, θ.ds j * (θ.I j l[i] * cA l[i] * (θ.I j L[i'] * cA L[i'])) =
      cA l[i] * cA L[i'] * ∑ j, θ.ds j * (θ.I j l[i] * θ.I j L[i']) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [phi_eq, h3]; push_cast; linear_combination this

theorem square_expand (c a b : ι → ℚ) (p q : ℚ) : ∑ j, c j * (q * a j - p * b j) ^ 2 =
    q ^ 2 * (∑ j, c j * (a j * a j)) - 2 * p * q * (∑ j, c j * (a j * b j)) + p ^ 2 * (∑ j, c j * (b j * b j)) := by
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **Minkowski's inequality** for the symmetric polygons of `l` and `L`. -/
theorem Phi_mul_le (l L : List Vec) : Phi l * Phi L ≤ Gsum l L ^ 2 := by
  obtain ⟨N, hN, h⟩ := exists_denominator (l ++ L)
  let θ := unitThresholds N hN
  have hl : ∀ v ∈ l, DivN N v := fun v hv => h v (by simp [hv])
  have hL : ∀ v ∈ L, DivN N v := fun v hv => h v (by simp [hv])
  have f1 := Gsum_formula θ l l hl hl
  have f2 := Gsum_formula θ l L hl hL
  have f3 := Gsum_formula θ L L hL hL
  set p : ℚ := ∑ i : Fin l.length, (cA l[i] : ℚ) with hp
  set q : ℚ := ∑ i : Fin L.length, (cA L[i] : ℚ) with hq
  have g1 : (0 : ℚ) ≤ Phi l := by exact_mod_cast Gsum_nonneg l l
  have g3 : (0 : ℚ) ≤ Phi L := by exact_mod_cast Gsum_nonneg L L
  rw [← Phi_eq_Gsum] at f1 f3
  have hQ : 0 < θ.Q := θ.Q_pos
  have key : θ.Q * (q ^ 2 * Phi l - 2 * p * q * Gsum l L + p ^ 2 * Phi L) ≤ 0 := by
    have : θ.Q * (q ^ 2 * Phi l - 2 * p * q * Gsum l L + p ^ 2 * Phi L) =
        - ∑ j, θ.ds j * (q * (∑ i : Fin l.length, θ.I j l[i] * cA l[i]) - p * ∑ i : Fin L.length, θ.I j L[i] * cA L[i]) ^ 2 := by
      rw [square_expand]; linear_combination q ^ 2 * f1 - 2 * p * q * f2 + p ^ 2 * f3
    rw [this, neg_nonpos]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (θ.ds_nonneg j) (sq_nonneg _)
  have key' : q ^ 2 * Phi l + p ^ 2 * Phi L ≤ 2 * p * q * Gsum l L := by
    have := nonpos_of_mul_nonpos_right key hQ; linarith
  have zero : ∀ (m : List Vec), (∑ i : Fin m.length, (cA m[i] : ℚ)) = 0 → Phi m = 0 := by
    intro m hm
    have hz : ∀ v ∈ m, cA v = 0 := by
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by exact_mod_cast cA_nonneg _)).mp hm
      intro v hv
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
      exact_mod_cast h1 ⟨i, hi⟩ (Finset.mem_univ _)
    unfold Phi
    refine List.sum_eq_zero ?_
    simp only [List.mem_map]; rintro _ ⟨v, hv, rfl⟩
    refine List.sum_eq_zero ?_
    simp only [List.mem_map]; rintro _ ⟨w, hw, rfl⟩
    have := cC_nonneg v; have := cC_le_cA v
    have h0 : cC v = 0 := by have := hz v hv; omega
    simp [phi, hz v hv, h0]
  have goalQ : (Phi l * Phi L : ℚ) ≤ Gsum l L ^ 2 := by
    by_cases hp0 : p = 0
    · have : (Phi l : ℚ) = 0 := by exact_mod_cast zero l hp0
      rw [this, zero_mul]; positivity
    by_cases hq0 : q = 0
    · have : (Phi L : ℚ) = 0 := by exact_mod_cast zero L hq0
      rw [this, mul_zero]; positivity
    have hpq : 0 < 4 * (p * q) ^ 2 := by positivity
    have a1 : 0 ≤ q ^ 2 * Phi l + p ^ 2 * Phi L := by positivity
    have a2 : (q ^ 2 * Phi l + p ^ 2 * Phi L) ^ 2 ≤ (2 * p * q * Gsum l L) ^ 2 := by
      apply pow_le_pow_left₀ a1 key'
    refine le_of_mul_le_mul_left ?_ hpq
    nlinarith [sq_nonneg (q ^ 2 * Phi l - p ^ 2 * Phi L : ℚ)]
  exact_mod_cast goalQ

end Fences

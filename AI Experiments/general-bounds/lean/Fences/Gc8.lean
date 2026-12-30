import Fences.Gc7

/-!
# Assembly: the lists of the ring and the loss
-/

set_option linter.unusedSimpArgs false

namespace Fences

theorem cls_diag (k : Fin 4) {b : ℤ} (h : 0 < b) : arc (rotV k (gcdd b)) = k + 1 ∧ cA (rotV k (gcdd b)) = b ∧ cB (rotV k (gcdd b)) = -b ∧ cC (rotV k (gcdd b)) = b := by
  have hr : arc (rotV k (gcdd b)) = k + 1 := by
    match k with
    | 0 => exact arc_eq1 (by omega)
    | 1 => exact arc_eq2 (by simp only [gcdd]; omega)
    | 2 => exact arc_eq3 (by simp only [gcdd]; omega)
    | 3 => exact arc_eq0 (by simp only [gcdd]; omega)
  have hA : cA (rotV k (gcdd b)) = b := by
    match k with | 0 => simp [rotV, gcdd, cA, h.le] | 1 => simp [rotV, gcdd, cA, h.le] | 2 => simp [rotV, gcdd, cA, h.le] | 3 => simp [rotV, gcdd, cA, h.le]
  have hC : cC (rotV k (gcdd b)) = b := by
    match k with | 0 => simp [rotV, gcdd, cC, h.le] | 1 => simp [rotV, gcdd, cC, h.le] | 2 => simp [rotV, gcdd, cC, h.le] | 3 => simp [rotV, gcdd, cC, h.le]
  have hB : cB (rotV k (gcdd b)) = -b := by
    unfold cB; rw [hr]
    match k with | 0 => simp [rotV, gcdd] | 1 => simp [rotV, gcdd] | 2 => simp [rotV, gcdd] | 3 => simp [rotV, gcdd]
  exact ⟨hr, hA, hB, hC⟩

theorem sec_abs (n : ℕ) (hn : 50 ≤ n) : |(n : ℤ) - 1| < (n : ℤ) + 1 ∧ |(n : ℤ) - 1| = n - 1 := by
  have : |(n : ℤ) - 1| = n - 1 := abs_of_nonneg (by omega)
  exact ⟨by rw [this]; omega, this⟩

/-- vectors above the threshold do not contribute -/
theorem Bd_zero (N τ : ℕ) (l : List Vec) (h : ∀ v ∈ l, ¬ cC v * N ≤ τ * cA v) : GcBd N τ l 0 0 := by
  induction l with
  | nil => exact Bd_nil N τ
  | cons v l ih =>
      rw [List.forall_mem_cons] at h
      have : GcBd N τ [v] 0 0 := ⟨by simp [Xs_single, h.1], by simp [Ys_single, h.1]⟩
      simpa using this.append (ih h.2)

theorem Bd_one (N τ : ℕ) (v : Vec) : GcBd N τ [v] (cA v) (cC v) := by
  have := cA_nonneg v; have := cC_nonneg v; have := cB_abs v
  constructor
  · intro k k'; rw [Xs_single, Xs_single]; split_ifs <;> omega
  · intro k; rw [Ys_single]; split_ifs
    · exact this.le
    · simpa using cC_nonneg v

/-- one vector: `1.74 > √3` -/
theorem Q_one (N τ : ℕ) (v : Vec) : GcQ N τ [v] (1.74 * cA v) (cC v) := by
  have a0 : (0 : ℚ) ≤ cA v := by exact_mod_cast cA_nonneg v
  have c0 : (0 : ℚ) ≤ cC v := by exact_mod_cast cC_nonneg v
  have e : (cB v : ℚ) ^ 2 = cC v ^ 2 := by have := sq_abs (cB v); rw [cB_abs] at this; exact_mod_cast this.symm
  refine ⟨by positivity, c0, ?_, ?_⟩
  · simp only [Xs_single, Fin.sum_univ_four]
    generalize arc v = k
    by_cases h : cC v * N ≤ τ * cA v
    · fin_cases k <;> simp [h] <;> nlinarith [sq_nonneg (cA v : ℚ)]
    · simp [h]; positivity
  · simp only [Ys_single, Fin.sum_univ_four]
    generalize arc v = k
    by_cases h : cC v * N ≤ τ * cA v
    · fin_cases k <;> simp [h, e]
    · simp [h]; positivity

theorem Phi_perm {l m : List Vec} (h : l.Perm m) : Phi l = Phi m := by
  unfold Phi
  rw [(h.map _).sum_eq]; congr 1
  exact List.map_congr_left fun v _ => (h.map _).sum_eq

/-- the ring as a function of the vectors at the corners -/
def ringV (E K : Fin 4 → List Vec) : List Vec := E 0 ++ K 0 ++ (E 1 ++ K 1) ++ (E 2 ++ K 2) ++ (E 3 ++ K 3)

theorem ringV_perm (E K : Fin 4 → List Vec) : (ringV E K).Perm (all4 E ++ all4 K) := by
  rw [← Multiset.coe_eq_coe]; simp only [ringV, all4, ← Multiset.coe_add]; abel

theorem ringV_split (E K : Fin 4 → List Vec) (k0 : Fin 4) : ∃ A B, ∀ K' : Fin 4 → List Vec, (∀ k, k ≠ k0 → K' k = K k) → ringV E K' = A ++ K' k0 ++ B := by
  match k0 with
  | 0 => exact ⟨E 0, E 1 ++ K 1 ++ (E 2 ++ K 2) ++ (E 3 ++ K 3), fun K' h => by simp [ringV, h 1 (by decide), h 2 (by decide), h 3 (by decide)]⟩
  | 1 => exact ⟨E 0 ++ K 0 ++ E 1, (E 2 ++ K 2) ++ (E 3 ++ K 3), fun K' h => by simp [ringV, h 0 (by decide), h 2 (by decide), h 3 (by decide)]⟩
  | 2 => exact ⟨E 0 ++ K 0 ++ (E 1 ++ K 1) ++ E 2, (E 3 ++ K 3), fun K' h => by simp [ringV, h 0 (by decide), h 1 (by decide), h 3 (by decide)]⟩
  | 3 => exact ⟨E 0 ++ K 0 ++ (E 1 ++ K 1) ++ (E 2 ++ K 2) ++ E 3, [], fun K' h => by simp [ringV, h 0 (by decide), h 1 (by decide), h 2 (by decide)]⟩

theorem area2_swap (A B : List Vec) (x y : Vec) : area2 (A ++ (x :: y :: B)) = area2 (A ++ (y :: x :: B)) + 2 * det x y := by
  simp only [area2_append, area2, List.sum_cons, det_add_right]
  have := det_swap y x; rw [this]; have : x + (y + B.sum) = y + (x + B.sum) := by abel
  linarith

theorem det_rot (k : Fin 4) (v w : Vec) : det (rotV k v) (rotV k w) = det v w := by
  match k with | 0 => rfl | 1 => simp [rotV, det]; ring | 2 => simp [rotV, det] | 3 => simp [rotV, det]; ring

variable {n : ℕ} {K : Fin 4 → List (Vec × ℤ)} {dl pd : Fin 4 → List ℤ} {σ : Fin 4 → List Vec}

/-- the vectors at the corners, the second class first -/
def Kst (dl : Fin 4 → List ℤ) (σ : Fin 4 → List Vec) (k : Fin 4) : List Vec := (σ k ++ (dl k).map gcdd).map (rotV k)

theorem exchange_area (h : Corner n K dl pd σ) (E : Fin 4 → List Vec) :
    area2 (ringV E (Kst dl σ)) ≤ area2 (ringV E fun k => ((K k).map Prod.fst).map (rotV k)) + 4 * n ∧
      ∀ k, (((K k).map Prod.fst).map (rotV k)).Perm (Kst dl σ k) := by
  have eq : ∀ k, σ k = [] → ((K k).map Prod.fst).map (rotV k) = Kst dl σ k := by
    intro k hk
    rcases h.shape k with e | ⟨b, l, e1, _⟩
    · rw [e]; rfl
    · rw [hk] at e1; simp at e1
  constructor
  · rcases h.sig with s | ⟨k0, s0, s1⟩
    · rw [show (fun k => ((K k).map Prod.fst).map (rotV k)) = Kst dl σ from funext fun k => eq k (s k)]; omega
    · obtain ⟨A, B, hAB⟩ := ringV_split E (Kst dl σ) k0
      rw [hAB _ (fun k hk => eq k (s1 k hk)), hAB _ (fun _ _ => rfl)]
      rcases h.shape k0 with e | ⟨b, l, e1, e2, e3⟩
      · rw [e]; simp only [Kst]; omega
      · have hb := h.pos k0 b (by rw [e2]; simp)
        simp only [e3, Kst, e1, e2, List.map_cons, List.map_append, List.cons_append, List.nil_append, List.append_assoc, List.map_nil]
        rw [area2_swap A _ (rotV k0 (secC n)), det_rot]
        have : det (secC n) (gcdd b) = 2 * b := by simp only [det, secC, gcdd]; ring
        rw [this]; omega
  · intro k
    rcases h.shape k with e | ⟨b, l, e1, e2, e3⟩
    · rw [e]; rfl
    · rw [e3, Kst, e1, e2]; exact (List.Perm.swap _ _ _).map _

/-- vectors of the pure diagonal options at corner `k` -/
def Pst (pd : Fin 4 → List ℤ) (k : Fin 4) : List Vec := ((pd k).map gcdd).map (rotV k)

/-- the four sorted arcs -/
def Bst (dl pd : Fin 4 → List ℤ) (σ S : Fin 4 → List Vec) (k : Fin 4) : List Vec :=
  ((dl (k + 3)).map gcdd).map (rotV (k + 3)) ++ (Pst pd (k + 3) ++ S k) ++ (σ k).map (rotV k)

/-- `E k` -/
def Est (pd : Fin 4 → List ℤ) (S : Fin 4 → List Vec) (k : Fin 4) : List Vec := Pst pd (k + 3) ++ S k

/-- vectors with `a > c`, distributed to the arcs and sorted -/
structure Sorted (n : ℕ) (V : List Vec) (S : Fin 4 → List Vec) : Prop where
  perm : (all4 S).Perm V
  arc : ∀ k, ∀ v ∈ S k, arc v = k
  cl : ∀ v ∈ V, cC v < cA v ∧ cA v + cC v ≤ 2 * n ∧ Even (cA v) ∧ Even (cC v)
  slope : ∀ k, (S k).Pairwise SlopeLe

theorem exists_Sorted (n : ℕ) (V : List Vec) (hV : ∀ v ∈ V, cC v < cA v ∧ cA v + cC v ≤ 2 * n ∧ Even (cA v) ∧ Even (cC v)) : ∃ S, Sorted n V S := by
  choose S h1 h2 using fun k : Fin 4 => exists_sorted (fun v : Vec => (cB v : ℚ) / cA v) (V.filter fun v => arc v = k)
  have hm : ∀ k, ∀ v ∈ S k, v ∈ V ∧ arc v = k := fun k v hv => by simpa using (h1 k).mem_iff.mp hv
  refine ⟨S, ?_, fun k v hv => (hm k v hv).2, hV, fun k => (h2 k).imp_of_mem fun {v w} hv hw h => ?_⟩
  · refine (((h1 0).append (h1 1)).append (h1 2)).append (h1 3) |>.trans ?_
    classical
    rw [List.perm_iff_count]; intro a
    simp only [List.count_append, List.count_filter]
    by_cases ha : a ∈ V
    · clear * -
      induction V with
      | nil => simp
      | cons v V ih =>
          simp only [List.filter_cons]
          generalize arc v = k at *
          fin_cases k <;> simp [List.count_cons] <;> omega
    · have : ∀ p : Vec → Bool, (V.filter p).count a = 0 := fun p => List.count_eq_zero.mpr fun h => ha (List.mem_of_mem_filter h)
      rw [this, this, this, this, List.count_eq_zero.mpr ha]
  · have a := (hV v (hm k v hv).1).1; have b := (hV w (hm k w hw).1).1
    have a' : (0 : ℚ) < cA v := by exact_mod_cast (cC_nonneg v).trans_lt a
    have b' : (0 : ℚ) < cA w := by exact_mod_cast (cC_nonneg w).trans_lt b
    rw [div_le_div_iff₀ a' b'] at h
    have h' : cB v * cA w ≤ cB w * cA v := by exact_mod_cast h
    unfold SlopeLe; linarith

theorem prev_next (k : Fin 4) : k + 3 + 1 = k := by revert k; decide

theorem Bst_arcs (hn : 50 ≤ n) (h : Corner n K dl pd σ) (hpd : ∀ k, ∀ b ∈ pd k, 0 < b) {V : List Vec} {S : Fin 4 → List Vec} (hS : Sorted n V S) :
    FourArcs (Bst dl pd σ S) := by
  have hSV : ∀ k, ∀ v ∈ S k, v ∈ V := fun k v hv => hS.perm.mem_iff.mp (mem_all4.mpr ⟨k, hv⟩)
  have hσ : ∀ k, σ k = [] ∨ σ k = [secC n] := by
    intro k; rcases h.sig with s | ⟨k0, s0, s1⟩
    · exact .inl (s k)
    · by_cases e : k = k0
      · subst e; exact .inr s0
      · exact .inl (s1 k e)
  obtain ⟨n1, n2⟩ := sec_abs n hn
  -- the elements: diagonal, sorted part, second class
  have mem : ∀ k, ∀ v ∈ Bst dl pd σ S k, (arc v = k ∧ 0 < cA v) := by
    intro k v hv
    simp only [Bst, Pst, List.mem_append, List.mem_map] at hv
    rcases hv with (⟨_, ⟨b, hb, rfl⟩, rfl⟩ | ⟨_, ⟨b, hb, rfl⟩, rfl⟩ | hv) | ⟨z, hz, rfl⟩
    · obtain ⟨a1, a2, _⟩ := cls_diag (k + 3) (h.pos _ b hb).1; rw [a1, a2, prev_next]; exact ⟨rfl, (h.pos _ b hb).1⟩
    · obtain ⟨a1, a2, _⟩ := cls_diag (k + 3) (hpd _ b hb); rw [a1, a2, prev_next]; exact ⟨rfl, hpd _ b hb⟩
    · exact ⟨hS.arc k v hv, (cC_nonneg v).trans_lt (hS.cl v (hSV k v hv)).1⟩
    · rcases hσ k with e | e <;> rw [e] at hz
      · simp at hz
      · rw [List.mem_singleton] at hz; subst hz
        obtain ⟨a1, a2, _⟩ := arc_rot k n1; simp only [secC]; rw [a1, a2]; exact ⟨rfl, by omega⟩
  -- diagonal vectors come first
  have diag : ∀ (k : Fin 4) (b : ℤ) (w : Vec), 0 < b → SlopeLe (rotV (k + 3) (gcdd b)) w := by
    intro k b w hb; obtain ⟨_, a2, a3, _⟩ := cls_diag (k + 3) hb
    unfold SlopeLe; rw [a2, a3]
    have := neg_abs_le (cB w); have := cB_le w
    nlinarith
  refine ⟨fun k v hv => (mem k v hv).1, fun k v hv e => ?_, fun k => ?_⟩
  · have := (mem k v hv).2; rw [e] at this; simp [cA] at this
  · have dpair : ∀ l : List ℤ, (∀ b ∈ l, 0 < b) → ((l.map gcdd).map (rotV (k + 3))).Pairwise SlopeLe := by
      intro l hl; rw [List.map_map, List.pairwise_map]
      exact List.pairwise_of_forall_mem_list fun a ha b _ => diag k a _ (hl a ha)
    simp only [Bst, Pst]
    rw [List.pairwise_append, List.pairwise_append, List.pairwise_append]
    refine ⟨⟨dpair _ fun b hb => (h.pos _ b hb).1, ⟨dpair _ fun b hb => hpd _ b hb, hS.slope k, ?_⟩, ?_⟩, ?_, ?_⟩
    · intro v hv w _; simp only [List.mem_map] at hv; obtain ⟨_, ⟨b, hb, rfl⟩, rfl⟩ := hv; exact diag k b w (hpd _ b hb)
    · intro v hv w _; simp only [List.mem_map] at hv; obtain ⟨_, ⟨b, hb, rfl⟩, rfl⟩ := hv; exact diag k b w (h.pos _ b hb).1
    · rcases hσ k with e | e <;> rw [e] <;> simp
    · intro v hv w hw
      rcases hσ k with e | e <;> rw [e] at hw
      · simp at hw
      · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hw; subst hw
        simp only [List.mem_append, List.mem_map] at hv
        rcases hv with ⟨_, ⟨b, hb, rfl⟩, rfl⟩ | ⟨_, ⟨b, hb, rfl⟩, rfl⟩ | hv
        · exact diag k b _ (h.pos _ b hb).1
        · exact diag k b _ (hpd _ b hb)
        · obtain ⟨a1, a2, a3, _⟩ := arc_rot k n1
          obtain ⟨c1, c2, c3, c4⟩ := hS.cl v (hSV k v hv)
          unfold SlopeLe; simp only [secC]; rw [a2, a3]
          have h1 : cC v + 2 ≤ cA v := by obtain ⟨a, ha⟩ := c3; obtain ⟨c, hc⟩ := c4; omega
          have h2 := le_abs_self (cB v); rw [cB_abs] at h2
          have n0 : (0 : ℤ) ≤ n := by positivity
          nlinarith [mul_le_mul_of_nonneg_right h2 (show (0 : ℤ) ≤ n + 1 by omega), mul_le_mul_of_nonneg_left h1 n0]

theorem ring_rot (dl pd : Fin 4 → List ℤ) (σ S : Fin 4 → List Vec) : ∃ X Y : List Vec, ringV (Est pd S) (Kst dl σ) = X ++ Y ∧
    Bst dl pd σ S 0 ++ Bst dl pd σ S 1 ++ (Bst dl pd σ S 2 ++ Bst dl pd σ S 3) = Y ++ X := by
  refine ⟨Est pd S 0 ++ (σ 0).map (rotV 0) ++ ((dl 0).map gcdd).map (rotV 0) ++ (Est pd S 1 ++ (σ 1).map (rotV 1) ++ ((dl 1).map gcdd).map (rotV 1)) ++
    (Est pd S 2 ++ (σ 2).map (rotV 2) ++ ((dl 2).map gcdd).map (rotV 2)) ++ (Est pd S 3 ++ (σ 3).map (rotV 3)), ((dl 3).map gcdd).map (rotV 3), ?_, ?_⟩
  · simp only [ringV, Kst, List.map_append, List.append_assoc]
  · have e0 : (0 : Fin 4) + 3 = 3 := rfl
    have e1 : (1 : Fin 4) + 3 = 0 := rfl
    have e2 : (2 : Fin 4) + 3 = 1 := rfl
    have e3 : (3 : Fin 4) + 3 = 2 := rfl
    simp only [Bst, Est, e0, e1, e2, e3, List.append_assoc]

theorem area2_rot (X Y : List Vec) (h : (X ++ Y).sum = 0) : area2 (X ++ Y) = area2 (Y ++ X) := by
  rw [List.sum_append] at h
  rw [area2_append, area2_append, eq_neg_of_add_eq_zero_right h, det_neg_right, det_neg_left]; simp; ring

end Fences

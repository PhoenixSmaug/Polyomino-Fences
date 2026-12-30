import Fences.Gc2

/-!
# Greedy distribution of the vectors with `a > c`

The vectors are given to the arcs in the order of their slopes, each to the arc with the smallest sum of first coordinates, with the sign that is opposite to the
present sum of the second coordinates. All partial sums stay balanced, for every threshold.
-/

namespace Fences

theorem arc_eq0 {x y : ℤ} (h : -x ≤ y ∧ y < x) : arc (x, y) = 0 := by simp [arc, h]
theorem arc_eq1 {x y : ℤ} (h : -y < x ∧ x ≤ y) : arc (x, y) = 1 := by
  have : ¬ (-x ≤ y ∧ y < x) := by omega
  simp [arc, h, this]
theorem arc_eq2 {x y : ℤ} (h : x < y ∧ y ≤ -x) : arc (x, y) = 2 := by
  have h1 : ¬ (-x ≤ y ∧ y < x) := by omega
  have h2 : ¬ (-y < x ∧ x ≤ y) := by omega
  simp [arc, h, h1, h2]
theorem arc_eq3 {x y : ℤ} (h : y ≤ x ∧ x < -y) : arc (x, y) = 3 := by
  have h1 : ¬ (-x ≤ y ∧ y < x) := by omega
  have h2 : ¬ (-y < x ∧ x ≤ y) := by omega
  have h3 : ¬ (x < y ∧ y ≤ -x) := by omega
  simp [arc, h1, h2, h3]

theorem arc_rot (k : Fin 4) {a y : ℤ} (h : |y| < a) :
    arc (rotV k (a, y)) = k ∧ cA (rotV k (a, y)) = a ∧ cB (rotV k (a, y)) = y ∧ cC (rotV k (a, y)) = |y| := by
  have ha : 0 < a := (abs_nonneg y).trans_lt h
  obtain ⟨h1, h2⟩ := abs_lt.mp h
  have hr : arc (rotV k (a, y)) = k := by
    match k with
    | 0 => exact arc_eq0 (by omega)
    | 1 => exact arc_eq1 (by omega)
    | 2 => exact arc_eq2 (by omega)
    | 3 => exact arc_eq3 (by omega)
  have hA : cA (rotV k (a, y)) = a := by
    fin_cases k <;> simp only [rotV, cA, abs_neg, abs_of_pos ha] <;> omega
  have hB : cB (rotV k (a, y)) = y := by
    unfold cB; rw [hr]; fin_cases k <;> simp [rotV]
  exact ⟨hr, hA, hB, by rw [← cB_abs, hB]⟩

theorem cls_rot (k : Fin 4) {a y : ℤ} (h : |y| < a) : cls (rotV k (a, y)) = (a, |y|) := by
  obtain ⟨_, h1, _, h2⟩ := arc_rot k h; simp [cls, h1, h2]

theorem Xs_single (N τ : ℕ) (v : Vec) (k : Fin 4) : Xs N τ [v] k = if arc v = k ∧ cC v * N ≤ τ * cA v then cA v else 0 := by simp [Xs]
theorem Ys_single (N τ : ℕ) (v : Vec) (k : Fin 4) : Ys N τ [v] k = if arc v = k ∧ cC v * N ≤ τ * cA v then cB v else 0 := by simp [Ys]

/-- if all vectors are below the threshold, the threshold does not matter -/
theorem Xs_full {N τ : ℕ} {l : List Vec} (h : ∀ v ∈ l, cC v * N ≤ τ * cA v) (k : Fin 4) : Xs N τ l k = Xs 1 1 l k := by
  unfold Xs; congr 1; refine List.map_congr_left fun v hv => ?_
  have := cC_le_cA v; have := h v hv; simp [*]
theorem Ys_full {N τ : ℕ} {l : List Vec} (h : ∀ v ∈ l, cC v * N ≤ τ * cA v) (k : Fin 4) : Ys N τ l k = Ys 1 1 l k := by
  unfold Ys; congr 1; refine List.map_congr_left fun v hv => ?_
  have := cC_le_cA v; have := h v hv; simp [*]

theorem exists_min4 (f : Fin 4 → ℤ) : ∃ k, ∀ k', f k ≤ f k' := by
  obtain ⟨k, _, h⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin 4)) f ⟨0, by simp⟩
  exact ⟨k, fun k' => h k' (by simp)⟩

/-- one greedy step: adding `a ≤ r` to the smallest of four numbers keeps the range `≤ r` -/
theorem range_step {f : Fin 4 → ℤ} {r a : ℤ} {k0 : Fin 4} (h : ∀ k k', f k - f k' ≤ r) (hm : ∀ k', f k0 ≤ f k') (h0 : 0 ≤ a) (ha : a ≤ r)
    (k k' : Fin 4) : (f k + if k0 = k then a else 0) - (f k' + if k0 = k' then a else 0) ≤ r := by
  have := h k k'; have := hm k'
  split_ifs with h1 h2 h2 <;> first | omega | (subst h1; omega)

theorem greedy (n : ℕ) (hn : 1 ≤ n) (R : List Vec) (hR : ∀ z ∈ R, 0 ≤ z.2 ∧ z.2 < z.1 ∧ z.1 + z.2 ≤ 2 * n)
    (hs : R.Pairwise fun z w => z.2 * w.1 ≤ w.2 * z.1) :
    ∃ G : List Vec, G.map cls = R ∧ (∀ N τ : ℕ, 0 < N → GcBd N τ G (2 * n) (n - 1) ∧ ∀ k, |Ys N τ G k| * (N + τ) ≤ 2 * n * τ) := by
  induction R using List.reverseRecOn with
  | nil => exact ⟨[], rfl, fun N τ _ => ⟨⟨by simp [Xs], by simp [Ys]; omega⟩, by intro k; simp [Ys]; positivity⟩⟩
  | append_singleton R z ih =>
      rw [List.pairwise_append] at hs
      obtain ⟨G, hG, hb⟩ := ih (fun w hw => hR w (by simp [hw])) hs.1
      obtain ⟨z0, z1, z2⟩ := hR z (by simp)
      obtain ⟨a, c⟩ := z
      simp only at z0 z1 z2
      obtain ⟨k0, hk⟩ := exists_min4 (Xs 1 1 G)
      -- the sign
      obtain ⟨y, hy, hyc, hsg⟩ : ∃ y : ℤ, |y| = c ∧ (∀ t : ℤ, |Ys 1 1 G k0| ≤ t → c ≤ t → |Ys 1 1 G k0 + y| ≤ t) ∧ True := by
        rcases le_total (Ys 1 1 G k0) 0 with h | h
        · refine ⟨c, abs_of_nonneg z0, fun t h1 h2 => ?_, trivial⟩
          rw [abs_le] at h1 ⊢; omega
        · refine ⟨-c, by rw [abs_neg, abs_of_nonneg z0], fun t h1 h2 => ?_, trivial⟩
          rw [abs_le] at h1 ⊢; omega
      obtain ⟨e1, e2, e3, e4⟩ := arc_rot k0 (a := a) (y := y) (by omega)
      refine ⟨G ++ [rotV k0 (a, y)], by rw [List.map_append, hG]; simp [cls, e2, e4, hy], fun N τ hN => ?_⟩
      obtain ⟨b, by'⟩ := hb N τ hN
      have hN' : (0 : ℤ) < N := by exact_mod_cast hN
      by_cases hi : c * N ≤ τ * a
      · -- below the threshold: then all earlier ones are, too
        have all : ∀ v ∈ G, cC v * N ≤ τ * cA v := by
          intro v hv
          have hv' : cls v ∈ R := by rw [← hG]; exact List.mem_map_of_mem hv
          have h1 := hs.2.2 _ hv' (a, c) (by simp)
          have h2 := hR (cls v) (by simp [hv'])
          simp only [cls] at h1 h2
          have a0 : 0 < a := by omega
          have : cC v * N * a ≤ τ * cA v * a := by nlinarith [mul_le_mul_of_nonneg_right h1 hN'.le, mul_le_mul_of_nonneg_right hi (cA_nonneg v)]
          exact le_of_mul_le_mul_right this a0
        have cN : c * (N + τ) ≤ 2 * n * τ := by nlinarith [mul_nonneg (Int.natCast_nonneg τ) (show (0 : ℤ) ≤ 2 * n - a - c by omega)]
        have Y : ∀ k, |Ys N τ (G ++ [rotV k0 (a, y)]) k| ≤ n - 1 ∧ |Ys N τ (G ++ [rotV k0 (a, y)]) k| * (N + τ) ≤ 2 * n * τ := by
          intro k
          rw [Ys_append, Ys_single, e1, e2, e3, e4, hy]
          by_cases hk0 : k0 = k
          · subst hk0
            simp only [true_and, hi, ite_true]
            rw [Ys_full all]
            have b1 := b.y k0; have b2 := by' k0
            rw [Ys_full all] at b1 b2
            refine ⟨hyc _ b1 (by omega), ?_⟩
            have := hyc (max |Ys 1 1 G k0| c) (le_max_left _ _) (le_max_right _ _)
            refine (mul_le_mul_of_nonneg_right this (by positivity : (0 : ℤ) ≤ N + τ)).trans ?_
            rcases max_cases |Ys 1 1 G k0| c with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> assumption
          · simp only [hk0, false_and, ite_false, add_zero]; exact ⟨b.y k, by' k⟩
        refine ⟨⟨fun k k' => ?_, fun k => (Y k).1⟩, fun k => (Y k).2⟩
        have hx : ∀ k, Xs N τ (G ++ [rotV k0 (a, y)]) k = Xs 1 1 G k + if k0 = k then a else 0 := by
          intro k; rw [Xs_append, Xs_single, e1, e2, e4, hy, Xs_full all]; simp only [hi, and_true]
        rw [hx, hx]
        exact range_step (fun k k' => by rw [← Xs_full all, ← Xs_full all]; exact b.x k k') hk (by omega) (by omega) k k'
      · have hx : ∀ k, Xs N τ (G ++ [rotV k0 (a, y)]) k = Xs N τ G k := by
          intro k; rw [Xs_append, Xs_single, e1, e2, e4, hy]; simp [hi]
        have hy' : ∀ k, Ys N τ (G ++ [rotV k0 (a, y)]) k = Ys N τ G k := by
          intro k; rw [Ys_append, Ys_single, e1, e2, e4, hy]; simp [hi]
        exact ⟨⟨fun k k' => by rw [hx, hx]; exact b.x k k', fun k => by rw [hy']; exact b.y k⟩, fun k => by rw [hy']; exact by' k⟩

/-! ### Sums from the frames -/

theorem sum_fst (l : List Vec) : l.sum.1 = Xs 1 1 l 0 - Ys 1 1 l 1 - Xs 1 1 l 2 + Ys 1 1 l 3 := by
  induction l with
  | nil => simp [Xs, Ys]
  | cons v l ih =>
      have ex := fun k => Xs_append 1 1 [v] l k; have ey := fun k => Ys_append 1 1 [v] l k
      simp only [List.singleton_append] at ex ey
      rw [List.sum_cons, Prod.fst_add, ih, ex, ex, ey, ey, Xs_single, Xs_single, Ys_single, Ys_single]
      have := cC_le_cA v
      rcases arc_cases v with ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ <;>
      · have e' : v.1 = _ := congrArg Prod.fst e
        rw [e']; simp [h, this]; ring

theorem sum_snd (l : List Vec) : l.sum.2 = Ys 1 1 l 0 + Xs 1 1 l 1 - Ys 1 1 l 2 - Xs 1 1 l 3 := by
  induction l with
  | nil => simp [Xs, Ys]
  | cons v l ih =>
      have ex := fun k => Xs_append 1 1 [v] l k; have ey := fun k => Ys_append 1 1 [v] l k
      simp only [List.singleton_append] at ex ey
      rw [List.sum_cons, Prod.snd_add, ih, ex, ex, ey, ey, Xs_single, Xs_single, Ys_single, Ys_single]
      have := cC_le_cA v
      rcases arc_cases v with ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ <;>
      · have e' : v.2 = _ := congrArg Prod.snd e
        rw [e']; simp [h, this]; ring

theorem Wsum_frames (l : List Vec) : Wsum l = Ys 1 1 l 0 - Ys 1 1 l 1 + Ys 1 1 l 2 - Ys 1 1 l 3 := by
  induction l with
  | nil => simp [Wsum, Ys]
  | cons v l ih =>
      have ey := fun k => Ys_append 1 1 [v] l k
      have ew := Wsum_append [v] l
      simp only [List.singleton_append] at ey ew
      rw [ew, ih, ey, ey, ey, ey, Ys_single, Ys_single, Ys_single, Ys_single]
      have := cC_le_cA v
      rcases arc_cases v with ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ <;> simp [Wsum, h, this] <;> ring

end Fences

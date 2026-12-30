import Fences.Gl4

/-!
# The window lemma (Lemma 11.2), assembly
-/

namespace Fences.Win
open Finset

/-- integers `α ≥ 1` with `n ≤ 2 α ≤ n + 1`, and the steep class `(2α, 2α - 2)` -/
theorem steep_eq {n : ℕ} (hn : 50 ≤ n) : ∃ α : ℤ, 25 ≤ α ∧ (n : ℤ) ≤ 2 * α ∧ 2 * α ≤ n + 1 ∧ steepC n = (2 * α, 2 * α - 2) := by
  refine ⟨((n + 1) / 2 : ℕ), by omega, by omega, by omega, ?_⟩
  unfold steepC; ext <;> simp only <;> omega

/-- Lemma 9.5 for even (doubled) coordinates -/
theorem above_steep {n α x y : ℤ} (hα : 25 ≤ α) (h1 : n ≤ 2 * α) (h2 : 2 * α ≤ n + 1) (hx : Even x) (hy : Even y) (h0 : 0 ≤ y) (hyx : y ≤ x) (hs : x + y ≤ 2 * n)
    (h : x * (2 * α - 2) ≤ y * (2 * α)) : x = y ∨ (x = y + 2 ∧ 2 * α - 2 ≤ y) := by
  obtain ⟨p, rfl⟩ := hx; obtain ⟨q, rfl⟩ := hy
  have k : (p - q) * α ≤ p := by nlinarith
  rcases (by omega : p = q ∨ p = q + 1 ∨ q + 2 ≤ p) with e | e | e
  · left; omega
  · right; subst e; constructor
    · ring
    · nlinarith
  · exfalso
    have : 2 * α ≤ p := by nlinarith
    nlinarith

section
variable {n : ℕ} {M : Multiset (Vec × ℤ)} {E : Fin 4 → List Vec} {K : Fin 4 → List (Vec × ℤ)}

theorem mem_E (h : IsBalanced n M E K) {q : Fin 4} {v : Vec} (hv : v ∈ E q) : (cls v, (0 : ℤ)) ∈ M := by
  rw [← h.classes]; refine Multiset.mem_add.mpr (.inl (Multiset.mem_map.mpr ⟨v, ?_, rfl⟩))
  simp only [Multiset.mem_coe, List.mem_append]
  fin_cases q <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hv <;> tauto
theorem mem_K (h : IsBalanced n M E K) {q : Fin 4} {v : Vec × ℤ} (hv : v ∈ K q) : (cls v.1, v.2) ∈ M := by
  rw [← h.classes]; refine Multiset.mem_add.mpr (.inr (Multiset.mem_map.mpr ⟨v, ?_, rfl⟩))
  simp only [Multiset.mem_coe, List.mem_append]
  fin_cases q <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hv <;> tauto

/-- sums over the ring that depend only on the classes -/
theorem sum_M (h : IsBalanced n M E K) (f : Vec → ℤ) : ((ringList E K).map fun v => f (cls v)).sum = (M.map fun x => f x.1).sum := by
  rw [← h.classes, Multiset.map_add, Multiset.sum_add, Multiset.map_map, Multiset.map_map]
  simp only [Multiset.map_coe, Multiset.sum_coe, Function.comp_def, ringList, List.map_append, List.sum_append, List.map_map]; ring

theorem odd_D (hI : IsInput n M) {x : Vec × ℤ} (hx : x ∈ M) : (x.2 = 0 ∧ Even x.1.1 ∧ Even x.1.2) ∨ x.1.2 = x.1.1 ∨ (x.2 ≠ 0 ∧ x.1 = ((n : ℤ) + 1, (n : ℤ) - 1) ∧ Even n) := by
  rcases hI.type x hx with h | ⟨h1, h2, h3 | h3⟩
  · exact .inl h
  · exact .inr (.inl h3)
  · refine .inr (.inr ⟨by rcases h1 with h | h <;> rw [h] <;> norm_num, h3, ?_⟩)
    rw [h3] at h2; simp only at h2
    have : Even (n : ℤ) := by obtain ⟨k, hk⟩ := h2; exact ⟨k, by linarith⟩
    exact_mod_cast this

/-! ### Narrow sectors -/

/-- vectors of the narrow sector `q` -/
def Nar (α : ℤ) (q : Fin 4) (v : Vec) : Prop := ∃ x y : ℤ, 0 < x ∧ 0 < y ∧ v = rotV q (x, y) ∧ (x = y ∨ (x = y + 2 ∧ 2 * α - 2 ≤ y) ∨ (y = x + 2 ∧ 2 * α - 2 ≤ x))

theorem narrow_window (hn : 50 ≤ n) (hI : IsInput n M) (hB : IsBalanced n M E K) {α : ℤ} (hα : 25 ≤ α) (h1 : (n : ℤ) ≤ 2 * α) (h2 : 2 * α ≤ n + 1)
    (hd : diag2 (ringList E K) ≤ 128 * (n : ℤ) ^ 4) (q : Fin 4) :
    ∃ u, Supp (ringList E K) u ∧ ∀ v, Nar α q v → GG (ringList E K) v ≤ dot u v + 260 * (n : ℤ) ^ 4 := by
  set L := ringList E K
  refine ⟨rotV q (T2 L, T2 L), supp_rot q fun x => ?_, ?_⟩
  · refine le_trans ?_ (GG_lower L x)
    rw [cA_add_cC]; simp only [dot]
    have : 0 ≤ T2 L := List.sum_nonneg fun y hy => by obtain ⟨v, _, rfl⟩ := List.mem_map.mp hy; exact cA_nonneg v
    nlinarith [le_abs_self x.1, le_abs_self x.2]
  · rintro v ⟨x, y, hx, hy, rfl, hxy⟩
    rw [rot_dot]; simp only [dot]
    have hcl : cA (x, y) + cC (x, y) = x + y := by rw [cA_add_cC, abs_of_pos hx, abs_of_pos hy]
    -- the bound for one class
    have key : ∀ z ∈ M, phi (x, y) z.1 - (x + y) * cA z.1 ≤ 2 * (if cA z.1 = cC z.1 then cA z.1 else 0) + 2 * (if z.2 ≠ 0 ∧ z.1.2 ≠ z.1.1 then 1 else 0) := by
      intro z hz
      obtain ⟨s1, s2, s3, s4⟩ := hI.shape z hz
      obtain ⟨c1, c2⟩ := cls_of s1 s2
      have hp : phi (x, y) z.1 = max (cA (x, y) * (z.1.1 + z.1.2)) ((x + y) * z.1.1) := by
        unfold phi; rw [show cA z.1 = z.1.1 from c1, show cC z.1 = z.1.2 from c2, hcl]
      rw [hp, show cA z.1 = z.1.1 from c1, show cC z.1 = z.1.2 from c2]
      have r2 : (0 : ℤ) ≤ if z.2 ≠ 0 ∧ z.1.2 ≠ z.1.1 then 1 else 0 := by split_ifs <;> norm_num
      have r1 : (0 : ℤ) ≤ if z.1.1 = z.1.2 then z.1.1 else 0 := by split_ifs <;> omega
      rw [sub_le_iff_le_add]; refine max_le ?_ (by linarith)
      have ca : cA (x, y) = max x y := by simp only [cA, abs_of_pos hx, abs_of_pos hy]
      rw [ca]
      have hmx : max x y ≤ min x y + 2 := by omega
      have hsum : max x y + min x y = x + y := max_add_min x y
      have hmn : max x y = min x y ∨ 2 * α - 2 ≤ min x y := by omega
      have hmm : min x y ≤ max x y := by omega
      have hm0 : 0 < min x y := by omega
      rw [← hsum]
      generalize max x y = a at *; generalize min x y = m at *
      obtain ⟨⟨A, C⟩, D⟩ := z; simp only at *
      rcases odd_D hI hz with ⟨_, e1, e2⟩ | e | ⟨e0, e1, e2⟩
      · by_cases hAC : A = C
        · subst hAC; rw [ite_eq_left rfl] at r1 ⊢; nlinarith
        · have : C + 2 ≤ A := by obtain ⟨p, rfl⟩ := e1; obtain ⟨r, rfl⟩ := e2; simp only at *; omega
          rcases hmn with e | e
          · subst e; nlinarith
          · have hC : C ≤ m := by obtain ⟨p, rfl⟩ := e1; obtain ⟨r, rfl⟩ := e2; simp only at *; omega
            nlinarith
      · simp only at e; subst e; rw [ite_eq_left rfl] at r1 ⊢; nlinarith
      · rw [Prod.mk.injEq] at e1; obtain ⟨rfl, rfl⟩ := e1
        rw [ite_eq_right (by omega), ite_eq_left ⟨e0, by omega⟩]
        rcases hmn with e | e
        · subst e; nlinarith
        · nlinarith
    have e1 : GG L (rotV q (x, y)) - (x + y) * T2 L = (L.map fun v => phi (x, y) (cls v) - (x + y) * cA (cls v)).sum := by
      rw [GG_congrL (rot_cls q (x, y))]
      have cc : ∀ v : Vec, cA (cls v) = cA v ∧ cC (cls v) = cC v := fun v => cls_of (cC_nonneg v) (cC_le_cA v)
      have hf : (fun v => phi (x, y) (cls v) - (x + y) * cA (cls v)) = fun v => phi (x, y) v - (x + y) * cA v := by
        funext v; unfold phi; rw [(cc v).1, (cc v).2]
      rw [hf]; clear * -
      induction L with
      | nil => simp [GG, T2]
      | cons v L ih => rw [GG_cons]; simp only [T2, List.map_cons, List.sum_cons] at *; linarith
    have e2 : diag2 L = (M.map fun z => if cA z.1 = cC z.1 then cA z.1 else 0).sum := by
      rw [← sum_M hB fun w => if cA w = cC w then cA w else 0]
      have cc : ∀ v : Vec, cA (cls v) = cA v ∧ cC (cls v) = cC v := fun v => cls_of (cC_nonneg v) (cC_le_cA v)
      have hf : (fun v : Vec => if cA (cls v) = cC (cls v) then cA (cls v) else 0) = fun v => if cA v = cC v then cA v else 0 := by
        funext v; rw [(cc v).1, (cc v).2]
      rw [hf]; show diag2 L = (L.map _).sum
      clear * -
      induction L with
      | nil => simp [diag2]
      | cons v L ih =>
        unfold diag2 at *
        rw [List.map_cons, List.sum_cons, ← ih]
        by_cases h : cA v = cC v
        · rw [List.filter_cons_of_pos (by simpa using h), ite_eq_left h]; simp
        · rw [List.filter_cons_of_neg (by simpa using h), ite_eq_right h, zero_add]
    have e3 : (M.map fun z => if z.2 ≠ 0 ∧ z.1.2 ≠ z.1.1 then (1 : ℤ) else 0).sum ≤ 1 := by
      have h := hI.second
      have : ∀ M : Multiset (Vec × ℤ), (M.map fun z => if z.2 ≠ 0 ∧ z.1.2 ≠ z.1.1 then (1 : ℤ) else 0).sum = (M.countP (fun z => z.2 ≠ 0 ∧ z.1.2 ≠ z.1.1) : ℤ) := by
        intro M; induction M using Multiset.induction_on with
        | empty => simp
        | cons z M ih => rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.countP_cons]; split_ifs <;> push_cast <;> ring
      rw [this]; exact_mod_cast h
    have e4 := Multiset.sum_map_le_sum_map _ _ key
    rw [Multiset.sum_map_add, Multiset.sum_map_mul_left, Multiset.sum_map_mul_left, ← e2, ← sum_M hB fun w => phi (x, y) w - (x + y) * cA w, ← e1] at e4
    have h4 : (1 : ℤ) ≤ (n : ℤ) ^ 4 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ n))
    linarith

/-! ### Wide sectors -/

set_option maxHeartbeats 1600000 in
theorem wide_window (hn : 50 ≤ n) (hI : IsInput n M) (hB : IsBalanced n M E K) {α : ℤ} (hα : 25 ≤ α) (h1 : (n : ℤ) ≤ 2 * α) (h2 : 2 * α ≤ n + 1)
    (hst : steepC n = (2 * α, 2 * α - 2)) (q : Fin 4) (m0 : ℕ) (hm0 : m0 < (E q).length)
    (hw0 : |(ur q (E q)[m0]).2| * (2 * α) ≤ (ur q (E q)[m0]).1 * (2 * α - 2)) :
    ∃ u, Supp (ringList E K) u ∧ ∀ j, j ≤ 10 * n ^ 2 → ∀ h : m0 + j < (E q).length, |(ur q (E q)[m0 + j]).2| * (2 * α) ≤ (ur q (E q)[m0 + j]).1 * (2 * α - 2) →
      GG (ringList E K) (E q)[m0 + j] ≤ dot u (E q)[m0 + j] + 260 * (n : ℤ) ^ 4 := by
  set L := ringList E K with hL
  -- facts on vectors of `E q`
  have fE : ∀ v ∈ E q, 0 < (ur q v).1 ∧ |(ur q v).2| ≤ (ur q v).1 ∧ (ur q v).1 + |(ur q v).2| ≤ 2 * n := by
    intro v hv
    obtain ⟨x, y, h3, rfl⟩ := hB.arcs q v hv
    obtain ⟨s1, s2, s3, s4⟩ := hI.shape _ (mem_E hB hv)
    rw [ur_rot]; rw [rot_cls] at s3 s4
    obtain ⟨c1, c2⟩ := cls_wide h3
    simp only [cls, c1, c2] at s3 s4
    exact ⟨s3, h3, s4⟩
  have srt : ∀ i j (hi : i < (E q).length) (hj : j < (E q).length), i ≤ j → 0 ≤ det (ur q (E q)[i]) (ur q (E q)[j]) := by
    intro i j hi hj hij
    rw [ur_det]
    rcases Nat.lt_or_ge i j with h | h
    · exact List.pairwise_iff_getElem.mp (hB.sorted q) i j hi hj h
    · obtain rfl : i = j := by omega
      rw [det_self]
  set e := ur q (E q)[m0] with he
  obtain ⟨he1, he2, he3⟩ := fE _ (List.getElem_mem hm0)
  rw [← he] at he1 he2 he3
  -- the support vector
  have sumL : ∀ L : List Vec, ∃ g : Vec, (∀ x, dot g x ≤ GG L x) ∧ ∀ x, GG L x - dot g x = (L.map fun w => phi x w - dot (gr e w) x).sum := by
    intro L
    induction L with
    | nil => exact ⟨0, by simp [dot, GG], by simp [dot, GG]⟩
    | cons w L ih =>
      obtain ⟨g, i1, i2⟩ := ih
      refine ⟨gr e w + g, fun x => ?_, fun x => ?_⟩
      · rw [dot_addL, GG_cons]; exact add_le_add (gr_supp e w x) (i1 x)
      · rw [dot_addL, GG_cons, List.map_cons, List.sum_cons, ← i2]; ring
  obtain ⟨g, g1, g2⟩ := sumL L
  refine ⟨rotV q g, supp_rot q g1, fun j hj hlt hwj => ?_⟩
  set v := ur q (E q)[m0 + j] with hv
  obtain ⟨hv1, hv2, hv3⟩ := fE _ (List.getElem_mem hlt)
  rw [← hv] at hv1 hv2 hv3
  have ev : (E q)[m0 + j] = rotV q v := (rot_ur q _).symm
  rw [ev, rot_dot, GG_congrL (rot_cls q v)]
  have hdet : 0 ≤ det e v := srt m0 (m0 + j) hm0 hlt (by omega)
  obtain ⟨cv1, cv2⟩ := cls_wide (x := v.1) (y := v.2) hv2
  -- losses of the classes
  have ell : ∀ w ∈ L, phi v w - dot (gr e w) v ≤ 2 * (n : ℤ) ^ 2 * ((if btw e (cA (cls w), cC (cls w)) v then 1 else 0) + if btw e (cA (cls w), -cC (cls w)) v then 1 else 0) := by
    intro w hw
    have cc : cA (cls w) = cA w ∧ cC (cls w) = cC w := cls_of (cC_nonneg w) (cC_le_cA w)
    rw [cc.1, cc.2]
    refine loss_wide he1 hv1 hv2 hdet (by rw [show v = (v.1, v.2) from rfl, cv1, cv2]; exact hv3) ?_
    rw [hL, ← PL_fst (2 * α) (2 * α - 2)] at hw
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
    obtain ⟨r, h | h⟩ := (mem_PL _ _ _ _).mp hx
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h; exact (hI.shape _ (mem_E hB hy)).2.2.2
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h; exact (hI.shape _ (mem_K hB hy)).2.2.2
  -- directions strictly between
  let F := ((Icc (1 : ℤ) n) ×ˢ (Icc (-(n : ℤ)) n)).filter fun p => btw e (2 * p.1, 2 * p.2) v
  have slopes : ∀ A C : ℤ, 0 ≤ A → btw e (A, C) v → |C| * (2 * α) < A * (2 * α - 2) := by
    intro A C hA hb
    obtain ⟨b1, b2⟩ := hb
    simp only [det] at b1 b2
    have k1 := le_abs_self v.2; have k2 := neg_abs_le e.2
    have s1 : C * (2 * α) < A * (2 * α - 2) := by
      by_contra hc
      have : v.1 * (A * (2 * α - 2)) ≤ v.1 * (C * (2 * α)) := mul_le_mul_of_nonneg_left (not_lt.mp hc) hv1.le
      have p1 : A * (v.2 * (2 * α)) ≤ A * (v.1 * (2 * α - 2)) := mul_le_mul_of_nonneg_left (le_trans (by nlinarith) hwj) hA
      nlinarith
    have s2 : -C * (2 * α) < A * (2 * α - 2) := by
      by_contra hc
      have : e.1 * (A * (2 * α - 2)) ≤ e.1 * (-C * (2 * α)) := mul_le_mul_of_nonneg_left (not_lt.mp hc) he1.le
      have p1 : A * (-e.2 * (2 * α)) ≤ A * (e.1 * (2 * α - 2)) := mul_le_mul_of_nonneg_left (le_trans (by nlinarith) hw0) hA
      nlinarith
    rcases abs_cases C with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> assumption
  -- classes that occur strictly between are pure
  have pure : ∀ x ∈ M, |x.1.2| * (2 * α) < x.1.1 * (2 * α - 2) → x.2 = 0 ∧ Even x.1.1 ∧ Even x.1.2 := by
    intro x hx hlt
    obtain ⟨s1, s2, s3, s4⟩ := hI.shape x hx
    rw [abs_of_nonneg s1] at hlt
    rcases odd_D hI hx with h | h | ⟨_, h, h'⟩
    · exact h
    · exfalso; rw [h] at hlt; nlinarith
    · exfalso; rw [h] at hlt; simp only at hlt
      have : 2 * α = n := by obtain ⟨k, hk⟩ := h'; omega
      rw [← this] at hlt; nlinarith
  have part : ∀ s : ℤ, (s = 1 ∨ s = -1) → (M.map fun x => if btw e (cA x.1, s * cC x.1) v then (1 : ℤ) else 0).sum ≤
      ∑ p ∈ F.filter (fun p => 0 ≤ s * p.2), (M.count (((2 * p.1, 2 * (s * p.2)) : Vec), (0 : ℤ)) : ℤ) := by
    intro s hs
    apply count_le_sum M (fun x => btw e (cA x.1, s * cC x.1) v) (F.filter fun p => 0 ≤ s * p.2) (fun p => (((2 * p.1, 2 * (s * p.2)) : Vec), (0 : ℤ)))
    intro x hx hb
    obtain ⟨s1, s2, s3, s4⟩ := hI.shape x hx
    obtain ⟨c1, c2⟩ := cls_of s1 s2
    rw [show cA x.1 = x.1.1 from c1, show cC x.1 = x.1.2 from c2] at hb
    have hsl := slopes _ _ s3.le hb
    have habs : |s * x.1.2| = |x.1.2| := by rcases hs with rfl | rfl <;> simp
    rw [habs] at hsl
    obtain ⟨p0, ⟨a, ha⟩, ⟨c, hc⟩⟩ := pure x hx hsl
    have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
    refine ⟨(a, s * c), mem_filter.mpr ⟨mem_filter.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
    · rw [mem_product, mem_Icc, mem_Icc]; simp only
      rcases hs with rfl | rfl <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> omega
    · convert hb using 2
      · simp only; omega
      · simp only; rw [hc]; ring
    · simp only; rw [← mul_assoc, hss]; omega
    · refine Prod.ext (Prod.ext ?_ ?_) p0.symm
      · simp only; omega
      · simp only; rw [← mul_assoc s, hss]; omega
  -- the number of vectors of `E q` strictly between
  have hS : ∑ p ∈ F, (E q).count (rotV q (2 * p.1, 2 * p.2)) ≤ 10 * n ^ 2 := by
    refine (sum_count_le (E q) (fun w => decide (btw e (ur q w) v)) F (fun p => rotV q (2 * p.1, 2 * p.2)) ?_ ?_).trans ?_
    · intro u _ w _ h
      have := congrArg (ur q) h; rw [ur_rot, ur_rot, Prod.mk.injEq] at this
      exact Prod.ext (by omega) (by omega)
    · intro u hu; rw [ur_rot]; simpa using (mem_filter.mp hu).2
    · refine (countP_between _ (E q) m0 (m0 + j) fun m hm hp => ?_).trans (by omega)
      have hp : btw e (ur q (E q)[m]) v := by simpa using hp
      constructor
      · by_contra h
        have := srt m m0 hm hm0 (by omega)
        rw [det_swap, ← he] at this; have := hp.1; omega
      · by_contra h
        have := srt (m0 + j) m hlt hm (by omega)
        rw [det_swap, ← hv] at this; have := hp.2; omega
  -- each direction
  have dirs : ∀ p ∈ F, (if 0 ≤ (1 : ℤ) * p.2 then (M.count (((2 * p.1, 2 * ((1 : ℤ) * p.2)) : Vec), (0 : ℤ)) : ℤ) else 0) +
      (if 0 ≤ (-1 : ℤ) * p.2 then (M.count (((2 * p.1, 2 * ((-1 : ℤ) * p.2)) : Vec), (0 : ℤ)) : ℤ) else 0) ≤ 8 * ((E q).count (rotV q (2 * p.1, 2 * p.2)) : ℤ) + 15 := by
    intro p hp
    obtain ⟨hp1, hb⟩ := mem_filter.mp hp
    rw [mem_product, mem_Icc, mem_Icc] at hp1
    have hsl := slopes _ _ (by omega) hb
    have hlt' : |2 * p.2| < 2 * p.1 := by
      by_contra h
      have : 0 < 2 * p.1 := by omega
      nlinarith
    obtain ⟨c1, c2⟩ := cls_wide hlt'.le
    have hcnt : (E 0 ++ E 1 ++ E 2 ++ E 3).count (rotV q (2 * p.1, 2 * p.2)) = (E q).count (rotV q (2 * p.1, 2 * p.2)) := by
      have z : ∀ q', q' ≠ q → (E q').count (rotV q (2 * p.1, 2 * p.2)) = 0 := by
        intro q' hq
        rw [List.count_eq_zero]; intro hmem
        obtain ⟨x, y, h3, h4⟩ := hB.arcs q' _ hmem
        exact hq (arc_unique hlt' h3 h4).symm
      rw [List.count_append, List.count_append, List.count_append]
      have cases4 : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by clear * -; fin_cases q <;> simp
      rcases cases4 with rfl | rfl | rfl | rfl
      · rw [z 1 (by decide), z 2 (by decide), z 3 (by decide)]; omega
      · rw [z 0 (by decide), z 2 (by decide), z 3 (by decide)]; omega
      · rw [z 0 (by decide), z 1 (by decide), z 3 (by decide)]; omega
      · rw [z 0 (by decide), z 1 (by decide), z 2 (by decide)]; omega
    have hcl : cls (rotV q (2 * p.1, 2 * p.2)) = (2 * p.1, |2 * p.2|) := by rw [rot_cls]; exact Prod.ext c1 c2
    rcases lt_trichotomy p.2 0 with h | h | h
    · have := hB.count (rotV q (2 * p.1, 2 * p.2)) (by rw [cC_rot, c2]; exact abs_pos.mpr (by omega)) (by rw [cC_rot, cA_rot, c1, c2]; exact hlt')
        (by rw [hcl, hst]; intro h5; rw [Prod.mk.injEq] at h5; rw [h5.1, h5.2] at hsl; linarith)
      rw [hcnt, hcl, abs_of_neg (by omega)] at this
      rw [ite_eq_right (by omega), ite_eq_left (by omega), show 2 * (-1 * p.2) = -(2 * p.2) by ring]; omega
    · have := hB.count_axis (rotV q (2 * p.1, 2 * p.2)) (by rw [cC_rot, c2, h]; simp) (by rw [cA_rot, c1]; omega)
      rw [hcnt, hcl, h] at this
      rw [h]; simp only [mul_zero, le_refl, ite_true, abs_zero] at this ⊢; omega
    · have := hB.count (rotV q (2 * p.1, 2 * p.2)) (by rw [cC_rot, c2]; exact abs_pos.mpr (by omega)) (by rw [cC_rot, cA_rot, c1, c2]; exact hlt')
        (by rw [hcl, hst]; intro h5; rw [Prod.mk.injEq] at h5; rw [h5.1, h5.2] at hsl; linarith)
      rw [hcnt, hcl, abs_of_pos (by omega)] at this
      rw [ite_eq_left (by omega), ite_eq_right (by omega), one_mul]; omega
  have hF : (F.card : ℤ) ≤ n * (2 * n + 1) := by
    have : F.card ≤ _ := card_filter_le _ _
    rw [card_product, Int.card_Icc, Int.card_Icc] at this
    calc (F.card : ℤ) ≤ (((n : ℤ) + 1 - 1).toNat * ((n : ℤ) + 1 - -n).toNat : ℕ) := by exact_mod_cast this
      _ = n * (2 * n + 1) := by push_cast; rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]; ring
  have total : (M.map fun x => ((if btw e (cA x.1, cC x.1) v then (1 : ℤ) else 0) + if btw e (cA x.1, -cC x.1) v then 1 else 0)).sum ≤ 80 * (n : ℤ) ^ 2 + 15 * (n * (2 * n + 1)) := by
    rw [Multiset.sum_map_add]
    have a1 := part 1 (.inl rfl); have a2 := part (-1) (.inr rfl)
    simp only [one_mul, neg_one_mul] at a1 a2
    rw [Finset.sum_filter] at a1 a2
    have a3 := Finset.sum_le_sum dirs
    simp only [one_mul, neg_one_mul] at a3
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at a3
    have a4 : (∑ p ∈ F, ((E q).count (rotV q (2 * p.1, 2 * p.2)) : ℤ)) ≤ 10 * (n : ℤ) ^ 2 := by exact_mod_cast hS
    linarith
  have fin1 : GG L v - dot g v ≤ 2 * (n : ℤ) ^ 2 * (80 * (n : ℤ) ^ 2 + 15 * (n * (2 * n + 1))) := by
    rw [g2]
    refine (List.sum_le_sum ell).trans ?_
    rw [List.sum_map_mul_left]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [sum_M hB fun w => (if btw e (cA w, cC w) v then (1 : ℤ) else 0) + if btw e (cA w, -cC w) v then 1 else 0]
    exact total
  have hn' : (50 : ℤ) ≤ n := by exact_mod_cast hn
  have : 2 * (n : ℤ) ^ 2 * (80 * (n : ℤ) ^ 2 + 15 * (n * (2 * n + 1))) ≤ 260 * (n : ℤ) ^ 4 := by
    have h3 : 0 ≤ (n : ℤ) ^ 3 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hn' h3]
  linarith

end

end Fences.Win

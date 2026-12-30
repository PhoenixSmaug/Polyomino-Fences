import Fences.Gl9
import Fences.Gl11
import Fences.Gl12

/-!
# PocketSumStatement, part 1: consecutive vectors of an arc have a common support vector
-/

namespace Fences
open Finset Win

/-- a common support vector, if no direction of `L` lies strictly between `e` and `v` -/
theorem exact_pair {n : ℤ} {e v : Vec} (he : 0 < e.1) (hey : |e.2| ≤ e.1) (hen : cA e + cC e ≤ 2 * n) (hv : 0 < v.1) (hvy : |v.2| ≤ v.1) (hs : 0 ≤ det e v)
    (hvn : cA v + cC v ≤ 2 * n) : ∀ L : List Vec, (∀ w ∈ L, cA w + cC w ≤ 2 * n ∧ ¬ btw e (cA w, cC w) v ∧ ¬ btw e (cA w, -cC w) v) →
      ∃ u, (∀ x, dot u x ≤ GG L x) ∧ GG L e ≤ dot u e ∧ GG L v ≤ dot u v := by
  intro L
  induction L with
  | nil => intro _; exact ⟨0, by simp [dot, GG], by simp [dot, GG], by simp [dot, GG]⟩
  | cons w L ih =>
    intro h
    obtain ⟨u, i1, i2, i3⟩ := ih fun w' hw => h w' (List.mem_cons_of_mem _ hw)
    obtain ⟨h1, h2, h3⟩ := h w List.mem_cons_self
    have l1 := loss_wide he hv hvy hs hvn h1
    have nb : ∀ x, ¬ btw e x e := fun x hx => by have := hx.1; have := hx.2; rw [det_swap] at this; linarith
    have l2 := loss_wide he he hey (by rw [det_self]) hen h1
    rw [ite_eq_right h2, ite_eq_right h3] at l1
    rw [ite_eq_right (nb _), ite_eq_right (nb _)] at l2
    refine ⟨gr e w + u, fun x => ?_, ?_, ?_⟩
    · rw [dot_addL, GG_cons]; exact add_le_add (gr_supp e w x) (i1 x)
    · rw [dot_addL, GG_cons]; linarith
    · rw [dot_addL, GG_cons]; linarith

/-- `t`, `t'` are neighbours in a list `E q` -/
def Nb (E : Fin 4 → List Vec) (t t' : Tag) : Prop := ∃ q A B, E q = A ++ t.1 :: t'.1 :: B

section
variable {n : ℕ} {M : Multiset (Vec × ℤ)} {E : Fin 4 → List Vec} {K : Fin 4 → List (Vec × ℤ)}

theorem K_ne (hB : IsBalanced n M E K) (q : Fin 4) : K q ≠ [] := by
  obtain ⟨j, hj⟩ := hB.alternating q
  intro h; rw [h] at hj; simp at hj

theorem nb_chain (hB : IsBalanced n M E K) : (ringTag E K).IsChain fun t t' => Pure t → Pure t' → Nb E t t' := by
  have hE : ∀ q, ((E q).map fun v => ((v, q, (0 : ℤ)) : Tag)).IsChain fun t t' => Pure t → Pure t' → Nb E t t' := by
    intro q
    have : ∀ l A, E q = A ++ l → (l.map fun v => ((v, q, (0 : ℤ)) : Tag)).IsChain fun t t' => Pure t → Pure t' → Nb E t t' := by
      intro l
      induction l with
      | nil => intro A _; simp
      | cons v l ih =>
        intro A h
        have i := ih (A ++ [v]) (by rw [h]; simp)
        cases l with
        | nil => simp
        | cons v' l => exact List.isChain_cons_cons.mpr ⟨fun _ _ => ⟨q, A, l, h⟩, i⟩
    exact this _ [] rfl
  have np : ∀ q, ∀ t ∈ (K q).map (fun x => ((x.1, q, x.2) : Tag)), ¬ Pure t := by
    intro q t ht hp
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
    have := hp.1; simp only at this
    rcases K_D hB hx with h | h <;> omega
  have hK : ∀ q, ((K q).map fun x => ((x.1, q, x.2) : Tag)).IsChain fun t t' => Pure t → Pure t' → Nb E t t' := by
    intro q
    have : ∀ l : List Tag, (∀ t ∈ l, ¬ Pure t) → l.IsChain fun t t' => Pure t → Pure t' → Nb E t t' := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons v l ih =>
        intro h
        cases l with
        | nil => simp
        | cons v' l => exact List.isChain_cons_cons.mpr ⟨fun h1 => absurd h1 (h v List.mem_cons_self), ih fun t ht => h t (List.mem_cons_of_mem _ ht)⟩
    exact this _ (np q)
  have hb : ∀ q, ((E q).map (fun v => ((v, q, (0 : ℤ)) : Tag)) ++ (K q).map fun x => ((x.1, q, x.2) : Tag)).IsChain fun t t' => Pure t → Pure t' → Nb E t t' := by
    intro q
    refine List.isChain_append.mpr ⟨hE q, hK q, fun x _ y hy _ h2 => ?_⟩
    exact absurd h2 (np q y (List.mem_of_mem_head? hy))
  have app : ∀ (l : List Tag) (q : Fin 4) (l' : List Tag), l.IsChain (fun t t' => Pure t → Pure t' → Nb E t t') → l'.IsChain (fun t t' => Pure t → Pure t' → Nb E t t') →
      (∃ m, l = m ++ (K q).map fun x => ((x.1, q, x.2) : Tag)) → (l ++ l').IsChain fun t t' => Pure t → Pure t' → Nb E t t' := by
    rintro l q l' h h' ⟨m, rfl⟩
    refine List.isChain_append.mpr ⟨h, h', fun x hx y _ h1 => ?_⟩
    rw [List.getLast?_append_of_ne_nil _ (by simpa using K_ne hB q)] at hx
    exact absurd h1 (np q x (List.mem_of_mem_getLast? hx))
  unfold ringTag
  exact app _ 2 _ (app _ 1 _ (app _ 0 _ (hb 0) (hb 1) ⟨_, rfl⟩) (hb 2) ⟨_, (List.append_assoc _ _ _).symm⟩) (hb 3) ⟨_, (List.append_assoc _ _ _).symm⟩

/-- the slope of a pure vector is at most the steep slope -/
theorem slope_le {α x y : ℤ} (hα : 25 ≤ α) (h1 : (n : ℤ) ≤ 2 * α) (h2 : 2 * α ≤ n + 1) (hx : Even x) (hy : Even y) (h0 : 0 ≤ y) (hyx : y < x) (hs : x + y ≤ 2 * n) :
    y * (2 * α) ≤ x * (2 * α - 2) := by
  by_contra hc
  rcases above_steep hα h1 h2 hx hy h0 hyx.le hs (not_le.mp hc).le with e | ⟨e, e'⟩
  · omega
  · subst e; obtain ⟨k, hk⟩ := hy
    have : 2 * α - 2 < y := by linarith
    omega

/-- a class with enough pieces occurs in every direction -/
theorem present (hB : IsBalanced n M E K) {w : Vec} (h0 : 0 ≤ w.2) (h1 : w.2 < w.1) (h : 16 ≤ M.count (w, 0) ∨ w = steepC n) (q : Fin 4) {z : ℤ} (hz : |z| = w.2) :
    rotV q (w.1, z) ∈ E q := by
  have hlt : |z| < w.1 := by rw [hz]; exact h1
  obtain ⟨c1, c2⟩ := cls_wide hlt.le
  have hc : cls (rotV q (w.1, z)) = w := by rw [rot_cls]; exact Prod.ext c1 (c2.trans hz)
  have a1 : cA (rotV q (w.1, z)) = w.1 := congrArg Prod.fst hc
  have a2 : cC (rotV q (w.1, z)) = w.2 := congrArg Prod.snd hc
  rw [← List.count_pos_iff, ← count_arc hB hlt]
  by_cases hst : w = steepC n
  · have := hB.count_steep (rotV q (w.1, z)) (by rw [hc, hst]); omega
  · have h := h.resolve_right hst
    rcases h0.eq_or_lt with h5 | h5
    · have := hB.count_axis (rotV q (w.1, z)) (by rw [a2, h5]) (by rw [a1]; omega); rw [hc] at this; omega
    · have := hB.count (rotV q (w.1, z)) (by rw [a2]; exact h5) (by rw [a1, a2]; exact h1) (by rw [hc]; exact hst); rw [hc] at this; omega
end

section
variable {n : ℕ} {l : List Opt3} {X : Finset Cell} {E : Fin 4 → List Vec} {K : Fin 4 → List (Vec × ℤ)}

set_option maxHeartbeats 800000 in
theorem common_support (hn : 50 ≤ n) (hG : IsGood n l X) (hC : HasClean n l) (hB : IsBalanced n (inputM l) E K) {t t' : Tag} (hp : Pure t) (hp' : Pure t') (hnb : Nb E t t') :
    0 < dot t.1 t'.1 ∧ ∃ u, Supp (vecs l) u ∧ GG (vecs l) t.1 ≤ dot u t.1 ∧ GG (vecs l) t'.1 ≤ dot u t'.1 := by
  have hI := input n l X hn hG hC
  obtain ⟨α, hα, h1, h2, hst⟩ := steep_eq hn
  obtain ⟨q, A, B, hE⟩ := hnb
  have hm : t.1 ∈ E q := by rw [hE]; simp
  have hm' : t'.1 ∈ E q := by rw [hE]; simp
  obtain ⟨x0, y0, e1, a1, a2, a3, a4, a5⟩ := frame_E hI hB hm
  obtain ⟨x, y, e2, b1, b2, b3, b4, b5⟩ := frame_E hI hB hm'
  obtain ⟨c1, c2⟩ := cls_wide a2; obtain ⟨c3, c4⟩ := cls_wide b2
  have p1 : |y0| < x0 := by have := hp.2; rwa [e1, cA_rot, cC_rot, c1, c2] at this
  have p2 : |y| < x := by have := hp'.2; rwa [e2, cA_rot, cC_rot, c3, c4] at this
  have s1 := slope_le hα h1 h2 a4 (by rcases abs_choice y0 with h | h <;> rw [h]; exacts [a5, a5.neg]) (abs_nonneg _) p1 a3
  have s2 := slope_le hα h1 h2 b4 (by rcases abs_choice y with h | h <;> rw [h]; exacts [b5, b5.neg]) (abs_nonneg _) p2 b3
  have hsort := hB.sorted q
  rw [hE, List.pairwise_append] at hsort
  obtain ⟨_, so2, so3⟩ := hsort
  obtain ⟨so4, so5⟩ := List.pairwise_cons.mp so2
  have so6 := (List.pairwise_cons.mp so5).1
  have hdet : 0 ≤ det (x0, y0) (x, y) := by have := so4 t'.1 (by simp); rwa [e1, e2, rot_det] at this
  have b0 := abs_lt.mp p1; have b0' := abs_lt.mp p2
  -- no direction strictly between
  have key : ∀ w ∈ vecs l, ∀ z, |z| = cC w → ¬ btw (x0, y0) (cA w, z) (x, y) := by
    intro w hw z hz hb
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hw
    have hmem : tagOf o ∈ inputM l := by unfold inputM; rw [Multiset.mem_coe]; exact List.mem_map_of_mem ho
    obtain ⟨g1, g2, g3, g4⟩ := hI.shape _ hmem
    obtain ⟨b6, b7⟩ := hb
    simp only [tagOf, cls, det] at g1 g2 g3 g4 b6 b7
    have zc := abs_cases z
    have y0c := le_abs_self y0; have y0c' := neg_abs_le y0; have yc := le_abs_self y; have yc' := neg_abs_le y
    have ty : (optD o.1 o.2.1 o.2.2 = 0 ∧ Even (cA (optV o.1 o.2.1 o.2.2)) ∧ Even (cC (optV o.1 o.2.1 o.2.2))) ∨ cC (optV o.1 o.2.1 o.2.2) = cA (optV o.1 o.2.1 o.2.2) ∨
        (cA (optV o.1 o.2.1 o.2.2) = n + 1 ∧ cC (optV o.1 o.2.1 o.2.2) = n - 1 ∧ (n : ℤ) = 2 * α) := by
      rcases hI.type _ hmem with h | ⟨_, h, h' | h'⟩
      · exact .inl h
      · exact .inr (.inl h')
      · have k1 : cA (optV o.1 o.2.1 o.2.2) = n + 1 := congrArg Prod.fst h'
        have k2 : cC (optV o.1 o.2.1 o.2.2) = n - 1 := congrArg Prod.snd h'
        simp only [tagOf, cls] at h; rw [k1] at h; obtain ⟨m, hm⟩ := h
        exact .inr (.inr ⟨k1, k2, by omega⟩)
    set W := optV o.1 o.2.1 o.2.2 with hWd
    have diag : cC W ≠ cA W := by
      intro h
      rw [h] at hz
      rcases zc with ⟨h5, _⟩ | ⟨h5, _⟩
      · have : z = cA W := by omega
        rw [this] at b7
        have := mul_pos g3 (show 0 < x - y by omega); linarith
      · have : z = -cA W := by omega
        rw [this] at b6
        have := mul_pos g3 (show 0 < x0 + y0 by omega); linarith
    have sec : ¬ (cA W = n + 1 ∧ cC W = n - 1 ∧ (n : ℤ) = 2 * α) := by
      rintro ⟨h3, h4, h5⟩
      rw [h3, h5] at b6 b7; rw [h4, h5] at hz
      rcases zc with ⟨h6, _⟩ | ⟨h6, _⟩
      · have : z = 2 * α - 1 := by omega
        rw [this] at b7
        have k := mul_lt_mul_of_pos_right b7 (show 0 < 2 * α by omega)
        have k2 := mul_le_mul_of_nonneg_right (show y * (2 * α) ≤ x * (2 * α - 2) by nlinarith) (show 0 ≤ 2 * α + 1 by omega)
        nlinarith
      · have : z = -(2 * α - 1) := by omega
        rw [this] at b6
        have k := mul_lt_mul_of_pos_right b6 (show 0 < 2 * α by omega)
        have k2 := mul_le_mul_of_nonneg_right (show -y0 * (2 * α) ≤ x0 * (2 * α - 2) by nlinarith) (show 0 ≤ 2 * α + 1 by omega)
        nlinarith
    obtain ⟨hD, ev1, ev2⟩ := (ty.resolve_right (by rintro (h | h); exacts [diag h, sec h]))
    have hlt : cC W < cA W := lt_of_le_of_ne g2 diag
    have s3 := slope_le hα h1 h2 ev1 ev2 g1 hlt g4
    -- a parallel class that occurs in every direction
    obtain ⟨w', w0, w1, w2, wpar⟩ : ∃ w' : Vec, 0 ≤ w'.2 ∧ w'.2 < w'.1 ∧ (16 ≤ (inputM l).count (w', 0) ∨ w' = steepC n) ∧ det w' (cA W, cC W) = 0 := by
      by_cases hs : cls W = steepC n
      · exact ⟨cls W, g1, hlt, .inr hs, by simp only [cls, det]; ring⟩
      have many : ∀ w' : Vec, det w' (cls W) = 0 → 16 ≤ cnt l w' (fun _ => True) → 0 ≤ w'.2 ∧ w'.2 < w'.1 ∧ (16 ≤ (inputM l).count (w', 0) ∨ w' = steepC n) ∧ det w' (cA W, cC W) = 0 := by
        intro w' hd hcnt
        have hex : ∃ z ∈ l, cls (optV z.1 z.2.1 z.2.2) = w' := by
          have : 0 < cnt l w' (fun _ => True) := by omega
          unfold cnt at this
          obtain ⟨z, hz, h⟩ := List.countP_pos_iff.mp this
          exact ⟨z, hz, by simpa using h⟩
        have pos : 0 ≤ w'.2 ∧ 0 < w'.1 := by
          obtain ⟨z, hz, rfl⟩ := hex
          have := hI.shape _ (show tagOf z ∈ inputM l by unfold inputM; rw [Multiset.mem_coe]; exact List.mem_map_of_mem hz)
          exact ⟨this.1, this.2.2.1⟩
        simp only [det, cls] at hd
        have lt : w'.2 < w'.1 := by
          have h5 : w'.2 * cA W < w'.1 * cA W := by have := mul_lt_mul_of_pos_left hlt pos.2; linarith
          exact lt_of_mul_lt_mul_right h5 g3.le
        refine ⟨pos.1, lt, .inl ?_, hd⟩
        rw [input_count]
        refine hcnt.trans ?_
        unfold cnt
        refine List.countP_mono_left fun z hz h => ?_
        simp only [and_true, decide_eq_true_eq] at h ⊢
        refine ⟨h, ?_⟩
        rcases hI.type _ (show tagOf z ∈ inputM l by unfold inputM; rw [Multiset.mem_coe]; exact List.mem_map_of_mem hz) with h6 | ⟨_, h7, h6 | h6⟩
        · exact h6.1
        · exfalso; simp only [tagOf] at h6; rw [h] at h6; omega
        · exfalso; simp only [tagOf] at h6 h7; rw [h] at h6 h7; rw [h6] at hd h7; simp only at hd h7
          obtain ⟨m, hm⟩ := h7
          have h8 : (n : ℤ) = 2 * α := by omega
          rw [h8] at hd
          nlinarith
      rcases hC.slope o ho hD hlt hs with ⟨w', d1, d2, _⟩ | ⟨_, d2⟩
      · exact ⟨w', many w' d1 (by omega)⟩
      · refine ⟨cls W, many _ (det_self _) ?_⟩
        refine le_trans (by omega) (d2.trans ?_)
        unfold cnt
        exact List.countP_mono_left fun z _ h => by simp only [decide_eq_true_eq] at h ⊢; exact ⟨h.1, trivial⟩
    -- the sign
    obtain ⟨z', hz', hzz⟩ : ∃ z', |z'| = w'.2 ∧ w'.1 * z = z' * cA W := by
      simp only [det] at wpar
      rcases zc with ⟨h6, _⟩ | ⟨h6, _⟩
      · exact ⟨w'.2, abs_of_nonneg w0, by rw [show z = cC W by omega]; linarith⟩
      · exact ⟨-w'.2, by rw [abs_neg, abs_of_nonneg w0], by rw [show z = -cC W by omega]; linarith⟩
    have hw1 : 0 < w'.1 := by omega
    have hin := present hB w0 w1 w2 q hz'
    have d1 : 0 < det (x0, y0) (w'.1, z') := by
      refine pos_of_mul_pos_right (a := cA W) ?_ g3.le
      have := mul_pos hw1 b6
      simp only [det]; linear_combination this + x0 * hzz
    have d2 : 0 < det (w'.1, z') (x, y) := by
      refine pos_of_mul_pos_right (a := cA W) ?_ g3.le
      have := mul_pos hw1 b7
      simp only [det]; linear_combination this - x * hzz
    rw [hE] at hin
    have neg : ∀ a b : Vec, 0 < det a b → det b a < 0 := fun a b h => by rw [det_swap]; linarith
    simp only [List.mem_append, List.mem_cons] at hin
    rcases hin with h | h | h | h
    · have := so3 _ h t.1 (by simp); rw [e1, rot_det] at this; have := neg _ _ d1; linarith
    · have := d1; rw [← rot_det q, h, ← e1, det_self] at this; exact lt_irrefl _ this
    · have := d2; rw [← rot_det q, h, ← e2, det_self] at this; exact lt_irrefl _ this
    · have := so6 _ h; rw [e2, rot_det] at this; have := neg _ _ d2; linarith
  obtain ⟨u, u1, u2, u3⟩ := exact_pair (n := n) (e := (x0, y0)) (v := (x, y)) a1 a2 (by rw [c1, c2]; exact a3) b1 b2 hdet (by rw [c3, c4]; exact b3) (vecs l) (fun w hw => by
    refine ⟨?_, key w hw _ (abs_of_nonneg (cC_nonneg w)), key w hw _ (by rw [abs_neg, abs_of_nonneg (cC_nonneg w)])⟩
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hw
    exact (hI.shape _ (show tagOf o ∈ inputM l by unfold inputM; rw [Multiset.mem_coe]; exact List.mem_map_of_mem ho)).2.2.2)
  refine ⟨?_, rotV q u, supp_rot q u1, ?_, ?_⟩
  · rw [e1, e2, rot_dot]; simp only [dot]
    have h := mul_lt_mul'' p1 p2 (abs_nonneg _) (abs_nonneg _)
    rw [← abs_mul] at h; have := neg_abs_le (y0 * y); linarith
  · rw [e1, rot_dot, GG_congrL (rot_cls q _)]; exact u2
  · rw [e2, rot_dot, GG_congrL (rot_cls q _)]; exact u3
end

end Fences

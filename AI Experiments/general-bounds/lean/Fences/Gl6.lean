import Fences.Gl5

/-!
# The window lemma (Lemma 11.2)
-/

namespace Fences.Win
open Finset

variable {n : ℕ} {M : Multiset (Vec × ℤ)} {E : Fin 4 → List Vec} {K : Fin 4 → List (Vec × ℤ)}

/-- vectors of `E q` in the frame of the arc -/
theorem frame_E (hI : IsInput n M) (hB : IsBalanced n M E K) {q : Fin 4} {v : Vec} (hv : v ∈ E q) :
    ∃ x y, v = rotV q (x, y) ∧ 0 < x ∧ |y| ≤ x ∧ x + |y| ≤ 2 * n ∧ Even x ∧ Even y := by
  obtain ⟨x, y, h3, rfl⟩ := hB.arcs q v hv
  have hm := mem_E hB hv
  obtain ⟨s1, s2, s3, s4⟩ := hI.shape _ hm
  rw [rot_cls] at s3 s4 hm
  obtain ⟨c1, c2⟩ := cls_wide h3
  simp only [cls, c1, c2] at s3 s4 hm
  refine ⟨x, y, rfl, s3, h3, s4, ?_⟩
  rcases hI.type _ hm with ⟨_, e1, e2⟩ | ⟨h | h, _⟩
  · exact ⟨e1, even_abs.mp e2⟩
  · simp at h
  · simp at h

theorem frame_K (hB : IsBalanced n M E K) {q : Fin 4} {v : Vec × ℤ} (hv : v ∈ K q) {α : ℤ} (hn : 50 ≤ n) (h2 : 2 * α ≤ n + 1) : Nar α q v.1 := by
  rcases hB.corner q v hv with ⟨b, hb, h⟩ | h
  · exact ⟨b, b, hb, hb, h, .inl rfl⟩
  · exact ⟨_, _, by omega, by omega, h, .inr (.inl ⟨by ring, by omega⟩)⟩

theorem pw_app {A B : List (Vec × ℕ)} (h1 : A.Pairwise fun x y => x.2 ≤ y.2) (h2 : B.Pairwise fun x y => x.2 ≤ y.2) (c : ℕ) (hA : ∀ x ∈ A, x.2 ≤ c) (hB : ∀ x ∈ B, c ≤ x.2) :
    (A ++ B).Pairwise fun x y => x.2 ≤ y.2 :=
  List.pairwise_append.mpr ⟨h1, h2, fun x hx y hy => (hA x hx).trans (hB y hy)⟩

theorem PL_sorted (hI : IsInput n M) (hB : IsBalanced n M E K) {a b : ℤ} (ha : 0 < a) : (PL a b E K).Pairwise fun x y => x.2 ≤ y.2 := by
  have he : ∀ q, (eT a b E q).Pairwise fun x y => x.2 ≤ y.2 := by
    intro q
    unfold eT; rw [List.pairwise_map]
    refine (List.Pairwise.imp_of_mem ?_ (hB.sorted q))
    intro v w hv hw h
    obtain ⟨x, y, rfl, h1, _⟩ := frame_E hI hB hv; obtain ⟨x', y', rfl, h1', _⟩ := frame_E hI hB hw
    rw [rot_det] at h; simp only [ur_rot]
    have := lev_mono (b := b) ha (v := (x, y)) (w := (x', y')) h1 h1' h; omega
  have hk : ∀ q, (kT K q).Pairwise fun x y => x.2 ≤ y.2 := by
    intro q; unfold kT; rw [List.pairwise_map]; exact List.pairwise_of_forall fun _ _ => le_rfl
  have bl : ∀ q, (eT a b E q ++ kT K q).Pairwise fun x y => x.2 ≤ y.2 := fun q =>
    pw_app (he q) (hk q) (4 * q.val + 4) (fun x hx => (eT_tag hx).2) (fun x hx => (kT_tag hx).ge)
  have bd : ∀ q, ∀ x ∈ eT a b E q ++ kT K q, 4 * q.val ≤ x.2 ∧ x.2 ≤ 4 * q.val + 4 := by
    intro q x hx; rcases List.mem_append.mp hx with h | h
    · exact eT_tag h
    · have := kT_tag h; omega
  have b0 := bd 0; have b1 := bd 1; have b2 := bd 2; have b3 := bd 3
  rw [show (0 : Fin 4).val = 0 from rfl] at b0; rw [show (1 : Fin 4).val = 1 from rfl] at b1
  rw [show (2 : Fin 4).val = 2 from rfl] at b2; rw [show (3 : Fin 4).val = 3 from rfl] at b3
  unfold PL
  refine pw_app (pw_app (pw_app (bl 0) (bl 1) 4 (fun x hx => (b0 x hx).2) (fun x hx => (b1 x hx).1)) (bl 2) 8 (fun x hx => ?_) (fun x hx => (b2 x hx).1)) (bl 3) 12
    (fun x hx => ?_) (fun x hx => (b3 x hx).1)
  · rcases List.mem_append.mp hx with h | h
    · have := (b0 x h).2; omega
    · exact (b1 x h).2
  · rcases List.mem_append.mp hx with h | h
    · rcases List.mem_append.mp h with h | h
      · have := (b0 x h).2; omega
      · have := (b1 x h).2; omega
    · exact (b2 x h).2

/-- counts in the four arcs of a vector strictly inside arc `q` -/
theorem count_arc (hB : IsBalanced n M E K) {q : Fin 4} {x y : ℤ} (h : |y| < x) :
    (E 0 ++ E 1 ++ E 2 ++ E 3).count (rotV q (x, y)) = (E q).count (rotV q (x, y)) := by
  have z : ∀ q', q' ≠ q → (E q').count (rotV q (x, y)) = 0 := by
    intro q' hq
    rw [List.count_eq_zero]; intro hmem
    obtain ⟨x', y', h3, h4⟩ := hB.arcs q' _ hmem
    exact hq (arc_unique h h3 h4).symm
  rw [List.count_append, List.count_append, List.count_append]
  have cases4 : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by clear * -; fin_cases q <;> simp
  rcases cases4 with rfl | rfl | rfl | rfl
  · rw [z 1 (by decide), z 2 (by decide), z 3 (by decide)]; omega
  · rw [z 0 (by decide), z 2 (by decide), z 3 (by decide)]; omega
  · rw [z 0 (by decide), z 1 (by decide), z 3 (by decide)]; omega
  · rw [z 0 (by decide), z 1 (by decide), z 2 (by decide)]; omega

theorem odd_count (hB : IsBalanced n M E K) {α : ℤ} (hα : 25 ≤ α) (hst : steepC n = (2 * α, 2 * α - 2)) :
    ∀ t < 8, 10 * n ^ 2 < ((PL (2 * α) (2 * α - 2) E K).map Prod.snd).count (2 * t + 1) := by
  have key : ∀ (q : Fin 4) (y : ℤ) (l : ℕ), |y| = 2 * α - 2 → lev (2 * α) (2 * α - 2) (2 * α, y) = l →
      10 * n ^ 2 < ((PL (2 * α) (2 * α - 2) E K).map Prod.snd).count (4 * q.val + l) := by
    intro q y l hy hl
    obtain ⟨c1, c2⟩ := cls_wide (x := 2 * α) (y := y) (by omega)
    have h1 := hB.count_steep (rotV q (2 * α, y)) (by rw [rot_cls, hst]; exact Prod.ext c1 (c2.trans hy))
    rw [count_arc hB (by omega)] at h1
    obtain ⟨A, B, hs, _, _⟩ := PL_split (a := 2 * α) (b := 2 * α - 2) (E := E) (K := K) q
    rw [hs, List.map_append, List.map_append, List.count_append, List.count_append]
    have h2 : (E q).count (rotV q (2 * α, y)) ≤ ((eT (2 * α) (2 * α - 2) E q).map Prod.snd).count (4 * q.val + l) := by
      unfold eT; rw [List.map_map]
      have := List.count_le_count_map (l := E q) (f := Prod.snd ∘ fun v => (v, 4 * q.val + lev (2 * α) (2 * α - 2) (ur q v))) (x := rotV q (2 * α, y))
      simp only [Function.comp_apply, ur_rot, hl] at this; exact this
    have : 10 * n ^ 2 ≤ 12 * n ^ 2 := by omega
    omega
  have l1 : lev (2 * α) (2 * α - 2) (2 * α, -(2 * α - 2)) = 1 := by
    unfold lev; simp only
    rw [ite_eq_right (by linarith), ite_eq_left (by ring)]
  have l3 : lev (2 * α) (2 * α - 2) (2 * α, 2 * α - 2) = 3 := by
    unfold lev; simp only
    have : 0 < 2 * α * (2 * α - 2) := by nlinarith
    rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_left (by ring)]
  intro t ht
  have k1 := fun q => key q _ 1 (by rw [abs_neg]; exact abs_of_pos (by omega)) l1
  have k3 := fun q => key q _ 3 (abs_of_pos (by omega)) l3
  interval_cases t
  exacts [k1 0, k3 0, k1 1, k3 1, k1 2, k3 2, k1 3, k3 3]

/-- elements next to the corner `q` -/
theorem nar_of (hn : 50 ≤ n) (hI : IsInput n M) (hB : IsBalanced n M E K) {α : ℤ} (hα : 25 ≤ α) (h1 : (n : ℤ) ≤ 2 * α) (h2 : 2 * α ≤ n + 1) (q : Fin 4) {x : Vec × ℕ}
    (hx : (x ∈ eT (2 * α) (2 * α - 2) E q ∧ 4 * q.val + 3 ≤ x.2) ∨ x ∈ kT K q ∨ (x ∈ eT (2 * α) (2 * α - 2) E (q + 1) ∧ x.2 ≤ 4 * (q + 1).val + 1)) : Nar α q x.1 := by
  rcases hx with ⟨h, ht⟩ | h | ⟨h, ht⟩
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
    obtain ⟨X, Y, rfl, p1, p2, p3, p4, p5⟩ := frame_E hI hB hv
    simp only [ur_rot] at ht ⊢
    have hl : X * (2 * α - 2) ≤ Y * (2 * α) := by
      by_contra hc; unfold lev at ht; simp only at ht; split_ifs at ht <;> omega
    have hY : 0 < Y := by
      by_contra hc; nlinarith
    rw [abs_of_pos hY] at p2 p3
    rcases above_steep hα h1 h2 p4 p5 hY.le p2 p3 hl with e | e
    · exact ⟨X, Y, p1, hY, rfl, .inl e⟩
    · exact ⟨X, Y, p1, hY, rfl, .inr (.inl e)⟩
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
    exact frame_K hB hv hn h2
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
    obtain ⟨X, Y, rfl, p1, p2, p3, p4, p5⟩ := frame_E hI hB hv
    simp only [ur_rot] at ht ⊢
    have hl : X * (2 * α - 2) ≤ -Y * (2 * α) := by
      rw [neg_mul]
      by_contra hc; unfold lev at ht; simp only at ht; split_ifs at ht <;> omega
    have hY : 0 < -Y := by
      by_contra hc; nlinarith
    rw [abs_of_neg (by omega)] at p2 p3
    have e0 : rotV (q + 1) (X, Y) = rotV q (-Y, X) := by have := rot_next q X (-Y); rwa [neg_neg] at this
    rcases above_steep hα h1 h2 p4 (by simpa using p5) hY.le p2 p3 hl with e | e
    · exact ⟨-Y, X, hY, p1, e0, .inl e.symm⟩
    · exact ⟨-Y, X, hY, p1, e0, .inr (.inr e)⟩

end Fences.Win

namespace Fences
open Finset Win

theorem window : WindowStatement := by
  intro n M E K hn hI hB hd i
  obtain ⟨α, hα, h1, h2, hst⟩ := steep_eq hn
  set L := ringList E K with hL
  set Q := PL (2 * α) (2 * α - 2) E K with hQ
  have hQL : Q.map Prod.fst = L := PL_fst _ _ _ _
  have hlen : Q.length = L.length := by rw [← hQL, List.length_map]
  have hlen' : (Q.map Prod.snd).length = L.length := by rw [List.length_map, hlen]
  have hcyc : ∀ m (hm : m % L.length < Q.length), cyc L m = Q[m % L.length].1 := by
    intro m hm
    unfold cyc; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    have : L[m % L.length]'(by omega) = (Q.map Prod.fst)[m % L.length]'(by rw [List.length_map]; exact hm) := by simp only [hQL]
    rw [this, List.getElem_map]
  have h16 : ∀ x ∈ Q.map Prod.snd, x ≤ 16 := by
    intro x hx; obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    obtain ⟨q, h | h⟩ := (mem_PL _ _ _ _).mp hy
    · have := (eT_tag h).2; have := q.isLt; omega
    · have := kT_tag h; have := q.isLt; omega
  have hsec := sector (Q.map Prod.snd) (10 * n ^ 2) (List.pairwise_map.mpr (PL_sorted hI hB (by omega))) h16 (odd_count hB hα hst) i
  simp only [hlen', List.getElem_map] at hsec
  have hpos : 0 < L.length := by
    have := odd_count hB hα hst 0 (by norm_num)
    have h3 := this.trans_le List.count_le_length; rw [← hQ, hlen'] at h3; omega
  -- the narrow case
  have nar : ∀ q : Fin 4, (∀ j ≤ 10 * n ^ 2, Nar α q (cyc L (i + j))) → ∃ u, Supp L u ∧ ∀ j, j ≤ 10 * n ^ 2 → GG L (cyc L (i + j)) ≤ dot u (cyc L (i + j)) + 260 * (n : ℤ) ^ 4 := by
    intro q h
    obtain ⟨u, hu, hv⟩ := narrow_window hn hI hB hα h1 h2 hd q
    exact ⟨u, hu, fun j hj => hv _ (h j hj)⟩
  rcases hsec with h | ⟨hnw, s, hs1, hs7, h⟩
  · refine nar 3 fun j hj => ?_
    have hm : (i + j) % L.length < Q.length := by rw [hlen]; exact Nat.mod_lt _ hpos
    rw [hcyc _ hm]
    have ht := h j hj (by omega)
    refine nar_of hn hI hB hα h1 h2 3 ?_
    have e4 : (3 : Fin 4) + 1 = 0 := by decide
    rw [e4]
    obtain ⟨q, h | h⟩ := (mem_PL _ _ _ _).mp (List.getElem_mem hm)
    · have k := eT_tag h
      rcases ht with ht | ht | ht | ht
      · obtain rfl : q = 3 := by apply Fin.ext; show q.val = 3; have := q.isLt; omega
        exact .inl ⟨h, by rw [ht]; decide⟩
      · obtain rfl : q = 3 := by apply Fin.ext; show q.val = 3; have := q.isLt; omega
        exact .inl ⟨h, by rw [ht]; decide⟩
      · obtain rfl : q = 0 := by apply Fin.ext; show q.val = 0; omega
        exact .inr (.inr ⟨h, by rw [ht]; decide⟩)
      · obtain rfl : q = 0 := by apply Fin.ext; show q.val = 0; omega
        exact .inr (.inr ⟨h, by rw [ht]; decide⟩)
    · have k := kT_tag h
      obtain rfl : q = 3 := by apply Fin.ext; show q.val = 3; have := q.isLt; omega
      exact .inr (.inl h)
  · have hmod : ∀ j ≤ 10 * n ^ 2, (i + j) % L.length = i % L.length + j := by
      intro j hj
      rw [Nat.add_mod, Nat.mod_eq_of_lt (show j < L.length by omega)]; exact Nat.mod_eq_of_lt (by omega)
    have hcyc' : ∀ j (hj : j ≤ 10 * n ^ 2), cyc L (i + j) = (Q[i % L.length + j]'(by omega)).1 := by
      intro j hj; rw [hcyc _ (by rw [hmod j hj]; omega)]; simp only [hmod j hj]
    rcases Nat.even_or_odd' s with ⟨r, rfl | rfl⟩
    · -- narrow, `s = 2 (q + 1)`
      obtain ⟨q, hq⟩ : ∃ q : Fin 4, q.val + 1 = r ∧ (q + 1).val = q.val + 1 := by
        have hr1 : r ≤ 3 := by omega
        interval_cases r
        · omega
        · exact ⟨0, rfl, rfl⟩
        · exact ⟨1, rfl, rfl⟩
        · exact ⟨2, rfl, rfl⟩
      refine nar q fun j hj => ?_
      rw [hcyc' j hj]
      have ht := h j hj (by omega)
      refine nar_of hn hI hB hα h1 h2 q ?_
      obtain ⟨p, h' | h'⟩ := (mem_PL _ _ _ _).mp (List.getElem_mem (show i % L.length + j < Q.length by omega))
      · have k := eT_tag h'
        rcases (by omega : p.val = q.val ∨ p.val = q.val + 1) with e | e
        · obtain rfl : p = q := Fin.ext e
          exact .inl ⟨h', by omega⟩
        · obtain rfl : p = q + 1 := Fin.ext (by rw [e, hq.2])
          exact .inr (.inr ⟨h', by omega⟩)
      · have k := kT_tag h'
        obtain rfl : p = q := Fin.ext (by omega)
        exact .inr (.inl h')
    · -- wide, `s = 2 q + 1`
      obtain ⟨q, rfl⟩ : ∃ q : Fin 4, q.val = r := ⟨⟨r, by omega⟩, rfl⟩
      obtain ⟨A, B, hsp, hA, hBB⟩ := PL_split (a := 2 * α) (b := 2 * α - 2) (E := E) (K := K) q
      rw [← hQ] at hsp
      have hl : (eT (2 * α) (2 * α - 2) E q).length = (E q).length := by unfold eT; rw [List.length_map]
      have hlQ : Q.length = A.length + (E q).length + B.length := by rw [hsp, List.length_append, List.length_append, hl]
      have pos : ∀ j (hj : j ≤ 10 * n ^ 2), A.length ≤ i % L.length + j ∧ i % L.length + j < A.length + (E q).length := by
        intro j hj
        have ht := h j hj (by omega)
        constructor
        · by_contra hc
          have := hA _ (List.getElem_mem (show i % L.length + j < A.length by omega))
          have e : Q[i % L.length + j]'(by omega) = A[i % L.length + j]'(by omega) := by
            simp only [hsp]; rw [List.getElem_append_left (by rw [List.length_append]; omega), List.getElem_append_left (by omega)]
          rw [e] at ht; omega
        · by_contra hc
          have hb : i % L.length + j - (A ++ eT (2 * α) (2 * α - 2) E q).length < B.length := by rw [List.length_append, hl]; omega
          have := hBB _ (List.getElem_mem hb)
          have e : Q[i % L.length + j]'(by omega) = B[i % L.length + j - (A ++ eT (2 * α) (2 * α - 2) E q).length]'hb := by
            simp only [hsp]; rw [List.getElem_append_right (by rw [List.length_append, hl]; omega)]
          rw [e] at ht; omega
      have p0 := pos 0 (by omega)
      set m0 := i % L.length - A.length with hm0
      have el : ∀ j (hj : j ≤ 10 * n ^ 2), Q[i % L.length + j]'(by omega) =
          ((E q)[m0 + j]'(by have := pos j hj; omega), 4 * q.val + lev (2 * α) (2 * α - 2) (ur q ((E q)[m0 + j]'(by have := pos j hj; omega)))) := by
        intro j hj
        have pj := pos j hj
        have e1 : Q[i % L.length + j]'(by omega) = (eT (2 * α) (2 * α - 2) E q)[m0 + j]'(by rw [hl]; omega) := by
          simp only [hsp]
          rw [List.getElem_append_left (by rw [List.length_append, hl]; omega), List.getElem_append_right (by omega)]
          congr 1; omega
        rw [e1]; unfold eT; rw [List.getElem_map]
      have lv : ∀ j (hj : j ≤ 10 * n ^ 2), |(ur q ((E q)[m0 + j]'(by have := pos j hj; omega))).2| * (2 * α) ≤ (ur q ((E q)[m0 + j]'(by have := pos j hj; omega))).1 * (2 * α - 2) := by
        intro j hj
        have ht := h j hj (by omega)
        rw [el j hj] at ht; simp only at ht
        have hx : 0 < (ur q ((E q)[m0 + j]'(by have := pos j hj; omega))).1 * (2 * α - 2) := by
          obtain ⟨X, Y, e, p1, _⟩ := frame_E hI hB (List.getElem_mem (show m0 + j < (E q).length by have := pos j hj; omega))
          rw [e, ur_rot]; exact mul_pos p1 (by omega)
        generalize ur q _ = v at *
        unfold lev at ht
        rcases abs_cases v.2 with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> (try rw [neg_mul]) <;> split_ifs at ht <;> omega
      obtain ⟨u, hu, hv⟩ := wide_window hn hI hB hα h1 h2 hst q m0 (by omega) (lv 0 (by omega))
      refine ⟨u, hu, fun j hj => ?_⟩
      rw [hcyc' j hj, el j hj]
      exact hv j hj (by have := pos j hj; omega) (lv j hj)

end Fences

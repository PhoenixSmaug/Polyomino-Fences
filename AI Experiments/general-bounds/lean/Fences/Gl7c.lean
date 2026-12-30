import Fences.Gl7b

/-!
# Lemma 11.4: the balanced ring, unrolled
-/

namespace Fences.Win
open Finset

/-! ### Sums over one period -/

theorem sum_range_getD {β : Type} [AddCommMonoid β] {γ : Type} (S : List γ) (d : γ) (g : γ → β) : ∑ m ∈ range S.length, g (S.getD m d) = (S.map g).sum := by
  induction S with
  | nil => simp
  | cons x S ih =>
    rw [List.length_cons, sum_range_succ', List.map_cons, List.sum_cons, ← ih, add_comm]
    simp

theorem sum_period {β : Type} [AddCommGroup β] {N : ℕ} (f : ℕ → β) (h : ∀ l, f (l + N) = f l) (p : ℕ) : ∑ l ∈ Ico p (p + N), f l = ∑ l ∈ range N, f l := by
  induction p with
  | zero => rw [Nat.zero_add, Nat.Ico_zero_eq_range]
  | succ p ih =>
    rw [← ih]
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · rw [sum_eq_sum_Ico_succ_bot (show p < p + N by omega), show p + 1 + N = (p + N) + 1 by omega, sum_Ico_succ_top (by omega), h, add_comm]

section
variable {n : ℕ} {M : Multiset (Vec × ℤ)} {E : Fin 4 → List Vec} {K : Fin 4 → List (Vec × ℤ)}

theorem rN_fin (q : Fin 4) (v : Vec) : rN q.val v = rotV q v := by unfold rN; congr 1; apply Fin.ext; simp [Fin.ofNat]
theorem rN_fin' (q : Fin 4) (x y : ℤ) : rN (q.val + 1) (x, -y) = rotV q (y, x) := by rw [rN_succ, rN_fin, neg_neg]

theorem PL_dr (hn : 50 ≤ n) (hI : IsInput n M) (hB : IsBalanced n M E K) {α : ℤ} (hα : 25 ≤ α) (h1 : (n : ℤ) ≤ 2 * α) (h2 : 2 * α ≤ n + 1) {x : Vec × ℕ}
    (hx : x ∈ PL (2 * α) (2 * α - 2) E K) : Dr α x.2 x.1 := by
  obtain ⟨q, h | h⟩ := (mem_PL _ _ _ _).mp hx
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
    obtain ⟨X, Y, rfl, p1, p2, p3, p4, p5⟩ := frame_E hI hB hv
    simp only [ur_rot]
    have hp := abs_le.mp p2
    have key : ∀ l, l < 4 → lev (2 * α) (2 * α - 2) (X, Y) = l → Fr α l X Y → Dr α (4 * q.val + lev (2 * α) (2 * α - 2) (X, Y)) (rotV q (X, Y)) := by
      intro l hl e hf
      rw [e]; exact ⟨X, Y, by rw [show (4 * q.val + l) / 4 = q.val by omega, rN_fin], by rwa [show (4 * q.val + l) % 4 = l by omega]⟩
    by_cases c0 : Y * (2 * α) < -(X * (2 * α - 2))
    · have hl : lev (2 * α) (2 * α - 2) (X, Y) = 0 := by unfold lev; rw [ite_eq_left c0]
      have hY : Y < 0 := by
        by_contra hc
        have := mul_nonneg (not_lt.mp hc) (show 0 ≤ 2 * α by omega); have := mul_nonneg p1.le (show 0 ≤ 2 * α - 2 by omega); linarith
      rw [abs_of_neg hY] at p3
      refine key 0 (by norm_num) hl ⟨p1, .inl ⟨rfl, .inl ?_⟩⟩
      rcases above_steep hα h1 h2 p4 p5.neg (by omega) (by omega) p3 (by linarith) with e | ⟨e, e'⟩
      · omega
      · exfalso
        subst e; obtain ⟨k, hk⟩ := p5
        have : 2 * α - 2 < -Y := by linarith
        omega
    by_cases c1 : Y * (2 * α) = -(X * (2 * α - 2))
    · exact key 1 (by norm_num) (by unfold lev; rw [ite_eq_right c0, ite_eq_left c1]) ⟨p1, .inr (.inl ⟨rfl, by linarith⟩)⟩
    by_cases c2 : Y * (2 * α) < X * (2 * α - 2)
    · refine key 2 (by norm_num) (by unfold lev; rw [ite_eq_right c0, ite_eq_right c1, ite_eq_left c2]) ⟨p1, .inr (.inr (.inl ⟨rfl, ?_, by linarith⟩))⟩
      have := lt_of_le_of_ne (not_lt.mp c0) (Ne.symm c1); linarith
    by_cases c3 : Y * (2 * α) = X * (2 * α - 2)
    · exact key 3 (by norm_num) (by unfold lev; rw [ite_eq_right c0, ite_eq_right c1, ite_eq_right c2, ite_eq_left c3]) ⟨p1, .inr (.inr (.inr ⟨rfl, by linarith⟩))⟩
    · have hl : lev (2 * α) (2 * α - 2) (X, Y) = 4 := by unfold lev; rw [ite_eq_right c0, ite_eq_right c1, ite_eq_right c2, ite_eq_right c3]
      have c4 : X * (2 * α - 2) < Y * (2 * α) := lt_of_le_of_ne (not_lt.mp c2) (Ne.symm c3)
      have hY : 0 < Y := by
        by_contra hc
        have := mul_nonneg (neg_nonneg.mpr (not_lt.mp hc)) (show 0 ≤ 2 * α by omega); have := mul_nonneg p1.le (show 0 ≤ 2 * α - 2 by omega); linarith
      rw [abs_of_pos hY] at p3
      have : X = Y := by
        rcases above_steep hα h1 h2 p4 p5 hY.le (by omega) p3 c4.le with e | ⟨e, e'⟩
        · exact e
        · exfalso; subst e; obtain ⟨k, hk⟩ := p5
          have : 2 * α - 2 < Y := by linarith
          omega
      subst this
      rw [hl]
      refine ⟨X, -X, by rw [show (4 * q.val + 4) / 4 = q.val + 1 by omega, rN_fin'], p1, .inl ⟨by omega, .inl rfl⟩⟩
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
    simp only
    have e4 : (4 * q.val + 4) / 4 = q.val + 1 := by omega
    rcases hB.corner q v hv with ⟨b, hb, h⟩ | h
    · exact ⟨b, -b, by rw [e4, rN_fin', h], hb, .inl ⟨by omega, .inl rfl⟩⟩
    · have hm := mem_K hB hv
      rw [h, rot_cls] at hm
      have hc : cls ((n : ℤ) + 1, (n : ℤ) - 1) = ((n : ℤ) + 1, (n : ℤ) - 1) := by
        obtain ⟨a, b⟩ := cls_of (a := (n : ℤ) + 1) (c := (n : ℤ) - 1) (by omega) (by omega); exact Prod.ext a b
      rw [hc] at hm
      have hev : (n : ℤ) = 2 * α := by
        have hD : v.2 ≠ 0 := by
          obtain ⟨j, hj⟩ := hB.alternating q
          have h5 : v.2 ∈ (K q).map Prod.snd := List.mem_map_of_mem hv
          rw [hj, List.mem_cons, List.mem_flatten] at h5
          rcases h5 with h5 | ⟨l, hl, h5⟩
          · rw [h5]; norm_num
          · rw [(List.mem_replicate.mp hl).2] at h5
            simp only [List.mem_cons, List.not_mem_nil, or_false] at h5
            rcases h5 with h5 | h5 <;> rw [h5] <;> norm_num
        rcases hI.type _ hm with ⟨h3, _⟩ | ⟨_, h3, _⟩
        · exact absurd h3 hD
        · obtain ⟨k, hk⟩ := h3; simp only at hk; omega
      exact ⟨2 * α - 1, -(2 * α + 1), by rw [e4, rN_fin', h, hev], by omega, .inl ⟨by omega, .inr ⟨rfl, rfl⟩⟩⟩

theorem PL_wide (hI : IsInput n M) (hB : IsBalanced n M E K) {a b : ℤ} : (PL a b E K).Pairwise fun x y => x.2 = y.2 → x.2 % 4 = 2 → 0 ≤ det x.1 y.1 := by
  have he : ∀ q, (eT a b E q).Pairwise fun x y => x.2 = y.2 → x.2 % 4 = 2 → 0 ≤ det x.1 y.1 := fun q => by
    unfold eT; rw [List.pairwise_map]; exact (hB.sorted q).imp fun h _ _ => h
  have hk : ∀ q, (kT K q).Pairwise fun x y => x.2 = y.2 → x.2 % 4 = 2 → 0 ≤ det x.1 y.1 := fun q => by
    unfold kT; rw [List.pairwise_map]; exact List.pairwise_of_forall fun _ _ _ h => by simp only at h; omega
  have app : ∀ {A B : List (Vec × ℕ)}, A.Pairwise (fun x y => x.2 = y.2 → x.2 % 4 = 2 → 0 ≤ det x.1 y.1) → B.Pairwise (fun x y => x.2 = y.2 → x.2 % 4 = 2 → 0 ≤ det x.1 y.1) →
      ∀ c, (∀ x ∈ A, x.2 ≤ 4 * c) → (∀ x ∈ B, 4 * c ≤ x.2) → (A ++ B).Pairwise fun x y => x.2 = y.2 → x.2 % 4 = 2 → 0 ≤ det x.1 y.1 := by
    intro A B h1 h2 c hA hB
    refine List.pairwise_append.mpr ⟨h1, h2, fun x hx y hy e m => ?_⟩
    have := hA x hx; have := hB y hy; omega
  have bl : ∀ q, (eT a b E q ++ kT K q).Pairwise fun x y => x.2 = y.2 → x.2 % 4 = 2 → 0 ≤ det x.1 y.1 := fun q =>
    app (he q) (hk q) (q.val + 1) (fun x hx => (eT_tag hx).2) (fun x hx => (kT_tag hx).ge)
  have bd : ∀ q, ∀ x ∈ eT a b E q ++ kT K q, 4 * q.val ≤ x.2 ∧ x.2 ≤ 4 * q.val + 4 := by
    intro q x hx; rcases List.mem_append.mp hx with h | h
    · exact eT_tag h
    · have := kT_tag h; omega
  have b0 := bd 0; have b1 := bd 1; have b2 := bd 2; have b3 := bd 3
  rw [show (0 : Fin 4).val = 0 from rfl] at b0; rw [show (1 : Fin 4).val = 1 from rfl] at b1
  rw [show (2 : Fin 4).val = 2 from rfl] at b2; rw [show (3 : Fin 4).val = 3 from rfl] at b3
  unfold PL
  refine app (app (app (bl 0) (bl 1) 1 (fun x hx => (b0 x hx).2) (fun x hx => (b1 x hx).1)) (bl 2) 2 (fun x hx => ?_) (fun x hx => (b2 x hx).1)) (bl 3) 3
    (fun x hx => ?_) (fun x hx => (b3 x hx).1)
  · rcases List.mem_append.mp hx with h | h
    · have := (b0 x h).2; omega
    · exact (b1 x h).2
  · rcases List.mem_append.mp hx with h | h
    · rcases List.mem_append.mp h with h | h
      · have := (b0 x h).2; omega
      · have := (b1 x h).2; omega
    · exact (b2 x h).2

theorem sec_one (hI : IsInput n M) (hB : IsBalanced n M E K) : ((ringList E K).map fun v => sec (cls v)).sum ≤ 1 := by
  rw [sum_M hB sec]
  have h : (M.map fun x => sec x.1).sum ≤ (M.countP fun x => x.2 ≠ 0 ∧ x.1.2 ≠ x.1.1 : ℕ) := by
    have ht := hI.type
    clear hI hB
    induction M using Multiset.induction_on with
    | empty => simp
    | cons x M ih =>
      have := ih fun y hy => ht y (Multiset.mem_cons_of_mem hy)
      rw [Multiset.map_cons, Multiset.sum_cons, Multiset.countP_cons]; push_cast
      have h2 : sec x.1 ≤ if x.2 ≠ 0 ∧ x.1.2 ≠ x.1.1 then 1 else 0 := by
        unfold sec; split_ifs with h1 h2 h2 <;> try norm_num
        exfalso
        rcases ht x (Multiset.mem_cons_self _ _) with ⟨_, h3, _⟩ | ⟨h3, _⟩
        · exact (Int.not_even_iff_odd.mpr h1.1) h3
        · exact h2 ⟨by rcases h3 with h | h <;> rw [h] <;> norm_num, h1.2⟩
      linarith
  have := hI.second; have h3 : ((M.countP fun x => x.2 ≠ 0 ∧ x.1.2 ≠ x.1.1 : ℕ) : ℤ) ≤ 1 := by exact_mod_cast this
  linarith

theorem mem_ring {v : Vec} (hB : IsBalanced n M E K) (hv : v ∈ ringList E K) : ∃ D, (cls v, D) ∈ M := by
  have h : ∃ q, v ∈ E q ∨ v ∈ (K q).map Prod.fst := by
    simp only [ringList, List.mem_append] at hv
    rcases hv with (((h | h) | (h | h)) | (h | h)) | (h | h)
    exacts [⟨0, .inl h⟩, ⟨0, .inr h⟩, ⟨1, .inl h⟩, ⟨1, .inr h⟩, ⟨2, .inl h⟩, ⟨2, .inr h⟩, ⟨3, .inl h⟩, ⟨3, .inr h⟩]
  obtain ⟨q, h | h⟩ := h
  · exact ⟨_, mem_E hB h⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h; exact ⟨_, mem_K hB hx⟩

theorem unrolled (hn : 50 ≤ n) (hI : IsInput n M) (hB : IsBalanced n M E K) :
    0 < (ringList E K).length ∧ ∃ α τ, 25 ≤ α ∧ Unr n (ringList E K).length α (cyc (ringList E K)) τ := by
  obtain ⟨α, hα, h1, h2, hst⟩ := steep_eq hn
  set L := ringList E K with hL
  set Q := PL (2 * α) (2 * α - 2) E K with hQ
  have hQL : Q.map Prod.fst = L := PL_fst _ _ _ _
  have hlen : Q.length = L.length := by rw [← hQL, List.length_map]
  set S := Q.map Prod.snd with hS
  have hlS : S.length = L.length := by rw [hS, List.length_map, hlen]
  have hodd := odd_count hB hα hst
  rw [← hQ, ← hS] at hodd
  have hpos : 0 < L.length := by have := (hodd 0 (by norm_num)).trans_le List.count_le_length; omega
  set N := L.length with hN
  set τ : ℕ → ℕ := fun l => S.getD (l % N) 0 + 16 * (l / N) with hτ
  have el : ∀ l, ∃ h : l % N < Q.length, cyc L l = Q[l % N].1 ∧ S.getD (l % N) 0 = Q[l % N].2 := by
    intro l
    have hm : l % N < Q.length := by rw [hlen]; exact Nat.mod_lt _ hpos
    refine ⟨hm, ?_, ?_⟩
    · unfold cyc
      have : L[l % N]'(by omega) = (Q.map Prod.fst)[l % N]'(by rw [List.length_map]; exact hm) := by simp only [hQL]
      rw [← hN, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some, this, List.getElem_map]
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some, List.getElem_map]
  have h16 : ∀ x ∈ Q, x.2 ≤ 16 := by
    intro y hy
    obtain ⟨q, h | h⟩ := (mem_PL _ _ _ _).mp hy
    · have := (eT_tag h).2; have := q.isLt; omega
    · have := kT_tag h; have := q.isLt; omega
  have perV : ∀ l, cyc L (l + N) = cyc L l := fun l => by unfold cyc; rw [← hN, Nat.add_mod_right]
  have perT : ∀ l, τ (l + N) = τ l + 16 := fun l => by simp only [hτ]; rw [Nat.add_mod_right, Nat.add_div_right _ hpos]; ring
  have dm := fun l => Nat.div_add_mod l N
  have ml := fun l => Nat.mod_lt l hpos
  have mono : ∀ l l', l ≤ l' → τ l ≤ τ l' := by
    intro l l' h
    obtain ⟨a, _, a2⟩ := el l; obtain ⟨b, _, b2⟩ := el l'
    simp only [hτ]; rw [a2, b2]
    have hd : l / N ≤ l' / N := Nat.div_le_div_right h
    rcases Nat.lt_or_ge (l / N) (l' / N) with h3 | h3
    · have := h16 _ (List.getElem_mem a); omega
    · have e : l / N = l' / N := le_antisymm hd h3
      have h4 : l % N ≤ l' % N := by have d1 := dm l; have d2 := dm l'; rw [e] at d1; omega
      rw [e]
      rcases Nat.lt_or_ge (l % N) (l' % N) with h5 | h5
      · have := List.pairwise_iff_getElem.mp (PL_sorted hI hB (a := 2 * α) (b := 2 * α - 2) (by omega)) _ _ a b h5
        have := this; simp only [← hQ] at this; omega
      · have : l % N = l' % N := le_antisymm h4 h5
        simp only [this]; exact le_rfl
  refine ⟨hpos, α, τ, hα, perV, perT, mono, fun l => ?_, fun l l' h e m => ?_, fun p r c hc h3 h4 => ?_, fun p => ?_, fun p => ?_, fun l => ?_⟩
  · obtain ⟨a, a1, a2⟩ := el l
    have := PL_dr hn hI hB hα h1 h2 (List.getElem_mem a)
    rw [← a1, ← a2] at this
    simp only [hτ]
    generalize l / N = k
    induction k with
    | zero => exact this
    | succ k ih => have := ih.add16; rwa [show S.getD (l % N) 0 + 16 * (k + 1) = S.getD (l % N) 0 + 16 * k + 16 by ring]
  · obtain ⟨a, a1, a2⟩ := el l; obtain ⟨b, b1, b2⟩ := el l'
    simp only [hτ] at e m; rw [a2, b2] at e; rw [a2] at m
    have b16 := h16 _ (List.getElem_mem a); have b16' := h16 _ (List.getElem_mem b)
    have e1 : l / N = l' / N := by omega
    have e2 : l % N ≤ l' % N := by have d1 := dm l; have d2 := dm l'; rw [e1] at d1; omega
    rw [a1, b1]
    rcases Nat.lt_or_ge (l % N) (l' % N) with h5 | h5
    · exact List.pairwise_iff_getElem.mp (PL_wide hI hB (a := 2 * α) (b := 2 * α - 2)) _ _ a b h5 (by simp only [← hQ]; omega) (by simp only [← hQ]; omega)
    · have : l % N = l' % N := le_antisymm e2 h5
      simp only [this]; rw [det_self]
  · have k1 := hodd (c % 16 / 2) (by omega)
    rw [show 2 * (c % 16 / 2) + 1 = c % 16 by omega] at k1
    refine k1.trans_le ?_
    have k2 : S.count (c % 16) = ((range N).filter fun m => S.getD m 0 = c % 16).card := by
      have := sum_range_getD S 0 (fun x => if x = c % 16 then 1 else 0)
      rw [hlS] at this
      rw [card_filter, this]
      clear * -
      induction S with
      | nil => simp
      | cons x S ih => rw [List.count_cons, ih, List.map_cons, List.sum_cons, add_comm]; simp
    rw [k2]
    have tv : ∀ m < N, S.getD m 0 = c % 16 → τ (c / 16 * N + m) = c := by
      intro m hm e
      simp only [hτ]
      rw [show c / 16 * N + m = m + N * (c / 16) by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hm, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hm, e]; omega
    refine card_le_card_of_injOn (fun m => c / 16 * N + m) (fun m hm => ?_) (fun a _ b _ h => by simpa using h)
    rw [mem_coe, mem_filter, mem_range] at hm
    have h5 := tv m hm.1 hm.2
    rw [mem_coe, mem_filter, mem_Ico]
    refine ⟨⟨?_, ?_⟩, h5⟩
    · by_contra h; have := mono _ _ (not_le.mp h).le; simp only at this; omega
    · by_contra h; have := mono _ _ (not_lt.mp h); simp only at this; omega
  · rw [sum_period _ perV]
    have e : ∑ l ∈ range N, cyc L l = ∑ l ∈ range N, id (L.getD l 0) := sum_congr rfl fun l hl => by
      unfold cyc; rw [← hN, Nat.mod_eq_of_lt (mem_range.mp hl)]; rfl
    rw [e, hN, sum_range_getD, List.map_id]; exact hB.closed
  · rw [sum_period (fun l => sec (cls (cyc L l))) (fun l => by simp only [perV])]
    have e : ∑ l ∈ range N, sec (cls (cyc L l)) = ∑ l ∈ range N, (fun v => sec (cls v)) (L.getD l 0) := sum_congr rfl fun l hl => by
      unfold cyc; rw [← hN, Nat.mod_eq_of_lt (mem_range.mp hl)]
    rw [e, hN]; exact (sum_range_getD L 0 fun v => sec (cls v)).trans_le (sec_one hI hB)
  · have hm : cyc L l ∈ L := by
      unfold cyc; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (Nat.mod_lt _ hpos), Option.getD_some]; exact List.getElem_mem _
    obtain ⟨D, hD⟩ := mem_ring hB hm
    have := (hI.shape _ hD).2.2.2
    simp only [cls] at this; rwa [cA_add_cC] at this
end

end Fences.Win

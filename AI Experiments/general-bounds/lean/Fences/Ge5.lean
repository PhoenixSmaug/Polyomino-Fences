import Fences.Ge4
import Mathlib.Combinatorics.Pigeonhole

/-!
# Few pieces have a large deficit (Lemma 9.4)
-/

namespace Fences.GE
open Finset

theorem gW_congr (I : Finset (Finset Cell)) (f : Finset Cell → Tup) {s t : Tup} (h1 : s.a = t.a) (h2 : s.c = t.c) : gW I f s = gW I f t := by
  unfold gW pT; rw [h1, h2]

theorem pT_bounds {n : ℕ} {s t : Tup} (hs : Shape n s) (ht : Shape n t) : 0 ≤ pT s t ∧ pT s t ≤ 4 * (n : ℤ) ^ 2 := by
  have a1 := hs.size; have a2 := ht.size
  unfold pT
  have b1 : (s.a : ℤ) ≤ 2 * n := by omega
  have b2 : (t.a : ℤ) ≤ 2 * n := by omega
  have b3 : (s.a : ℤ) + s.c ≤ 2 * n := by omega
  have b4 : (t.a : ℤ) + t.c ≤ 2 * n := by omega
  refine ⟨le_max_of_le_left (by positivity), max_le ?_ ?_⟩
  · calc (s.a : ℤ) * (t.a + t.c) ≤ (2 * n) * (2 * n) := mul_le_mul b1 b4 (by positivity) (by positivity)
      _ = _ := by ring
  · calc ((s.a : ℤ) + s.c) * t.a ≤ (2 * n) * (2 * n) := mul_le_mul b3 b2 (by positivity) (by positivity)
      _ = _ := by ring

variable {n : ℕ} {I : Finset (Finset Cell)} {f : Finset Cell → Tup}

theorem Best.shape (hB : Best n I f) {P : Finset Cell} (hP : P ∈ I) {t : Tup} (ht : t ∈ Op P) : Shape n t := op_shape (hB.reps.poly P hP) ht
theorem Best.shapef (hB : Best n I f) {P : Finset Cell} (hP : P ∈ I) : Shape n (f P) := hB.shape hP (hB.sel.mem P hP)

/-- the coarse exchange inequality -/
theorem Best.coarse (hB : Best n I f) {C : Finset (Finset Cell)} (hC : C ⊆ I) (e : Finset Cell → Tup) (he : ∀ P ∈ C, e P ∈ Op P)
    (hD : ∑ P ∈ C, ((e P).D - (f P).D) = 0) (hP : Even (∑ P ∈ C, (((e P).B : ℤ) - (f P).B))) :
    ∑ P ∈ C, (gW I f (e P) - gW I f (f P)) ≤ 4 * (n : ℤ) ^ 2 * (C.card : ℤ) ^ 2 + 4 * C.card * (4 * (n : ℤ) ^ 2 + 4 * n + 2) := by
  have h := hB.exch hC e he hD hP
  have r1 : ∑ P ∈ C, ∑ Q ∈ C, (-(8 * (n : ℤ) ^ 2)) ≤ ∑ P ∈ C, ∑ Q ∈ C, RR (f P) (e P) (f Q) (e Q) := by
    refine sum_le_sum fun P h1 => sum_le_sum fun Q h2 => ?_
    have a1 := hB.shapef (hC h1); have a2 := hB.shape (hC h1) (he P h1); have a3 := hB.shapef (hC h2); have a4 := hB.shape (hC h2) (he Q h2)
    have b1 := pT_bounds a2 a4; have b2 := pT_bounds a2 a3; have b3 := pT_bounds a1 a4; have b4 := pT_bounds a1 a3
    unfold RR; linarith
  have r2 : ∑ P ∈ C, (-(4 * (n : ℤ) ^ 2 + 4 * n + 2)) ≤ ∑ P ∈ C, ((e P).d - (f P).d) := by
    refine sum_le_sum fun P h1 => ?_
    have a1 := (hB.shapef (hC h1)).hi; have a2 := (hB.shape (hC h1) (he P h1)).lo
    linarith
  simp only [sum_const, nsmul_eq_mul] at r1 r2
  nlinarith

/-- the threshold for large deficits -/
def sig (n : ℕ) : ℤ := 134 * (n : ℤ) ^ 4
def IsBad (n : ℕ) (I : Finset (Finset Cell)) (f : Finset Cell → Tup) (P : Finset Cell) : Prop := ∃ t ∈ Op P, gW I f (f P) + sig n < gW I f t

theorem bad_zero (hn : 50 ≤ n) (hB : Best n I f) (S : Finset (Finset Cell)) (hS : S ⊆ I) (h1 : ∀ P ∈ S, IsBad n I f P) (h2 : ∀ P ∈ S, (f P).D = 0) :
    S.card ≤ 16 * n + 6 := by
  classical
  by_contra hcon; push Not at hcon
  choose! b b1 b2 using h1
  have hsh : ∀ P ∈ S, Shape n (b P) := fun P hP => hB.shape (hS hP) (b1 P hP)
  obtain ⟨P, hP, Q, hQ, hne, e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to (s := S) (t := Icc (-(4 * (n : ℤ) + 1)) (4 * n + 1) ×ˢ range 2)
    (f := fun P => ((b P).D, ((b P).B + (f P).B) % 2)) (by
      rw [card_product, Int.card_Icc, card_range]; omega) (fun P hP => by
      have := abs_le.mp (hsh P hP).rot
      simp only [coe_product, Set.mem_prod, mem_coe, mem_Icc, mem_range]; omega)
  simp only [Prod.mk.injEq] at e
  obtain ⟨t, t1, t2, t3, t4, t5⟩ := op_sib (hB.reps.poly Q (hS hQ)).2 (b1 Q hQ)
  have key := hB.coarse (C := {P, Q}) (by rw [insert_subset_iff, singleton_subset_iff]; exact ⟨hS hP, hS hQ⟩) (fun R => if R = P then b P else t)
    (by
      intro R hR; rw [mem_insert, mem_singleton] at hR
      rcases hR with rfl | rfl
      · simp only [ite_true]; exact b1 _ hP
      · simp only [Ne.symm hne, ite_false]; exact t1)
    (by rw [sum_pair hne]; simp only [ite_true, Ne.symm hne, ite_false]; rw [h2 P hP, h2 Q hQ, t4, e.1]; ring)
    (by rw [sum_pair hne]; simp only [ite_true, Ne.symm hne, ite_false]; rw [t5, Int.even_iff]; omega)
  rw [sum_pair hne, card_pair hne] at key
  simp only [ite_true, Ne.symm hne, ite_false] at key
  rw [gW_congr I f t2 t3] at key
  have g1 := b2 P hP; have g2 := b2 Q hQ
  unfold sig at g1 g2
  have hn' : (50 : ℤ) ≤ n := by exact_mod_cast hn
  have : (n : ℤ) * 50 ^ 3 ≤ (n : ℤ) ^ 4 := by rw [show (n : ℤ) ^ 4 = n * n ^ 3 by ring]; gcongr
  have : (n : ℤ) ^ 2 * 50 ^ 2 ≤ (n : ℤ) ^ 4 := by rw [show (n : ℤ) ^ 4 = n ^ 2 * n ^ 2 by ring]; gcongr
  push_cast at key; nlinarith

theorem bad_arith (hn : 50 ≤ n) {x y : ℕ} (hx : 1 ≤ x) (hx' : x ≤ 4 * n + 1) (hy : y ≤ 8 * n + 2) :
    4 * (n : ℤ) ^ 2 * ((2 * x + y : ℕ) : ℤ) ^ 2 + 4 * ((2 * x + y : ℕ) : ℤ) * (4 * (n : ℤ) ^ 2 + 4 * n + 2) ≤ 2 * x * sig n := by
  unfold sig
  have hn' : (50 : ℤ) ≤ n := by exact_mod_cast hn
  obtain ⟨W, hW⟩ : ∃ W : ℤ, W = 4 * n + 1 := ⟨_, rfl⟩
  have x1 : (1 : ℤ) ≤ x := by exact_mod_cast hx
  have x2 : (x : ℤ) ≤ W := by rw [hW]; exact_mod_cast hx'
  have r1 : ((2 * x + y : ℕ) : ℤ) ≤ 2 * (x * (1 + W)) := by
    have : (y : ℤ) ≤ 2 * W := by rw [hW]; omega
    push_cast; nlinarith
  have r2 : ((2 * x + y : ℕ) : ℤ) ^ 2 ≤ 4 * (x * (1 + W) ^ 2) := by
    have h : ((2 * x + y : ℕ) : ℤ) ≤ 2 * (x + W) := by
      have : (y : ℤ) ≤ 2 * W := by rw [hW]; omega
      push_cast; linarith
    have h2 : ((2 * x + y : ℕ) : ℤ) ^ 2 ≤ (2 * (x + W)) ^ 2 := pow_le_pow_left₀ (by positivity) h 2
    have : 0 ≤ ((x : ℤ) - 1) * (W ^ 2 - x) := mul_nonneg (by linarith) (by nlinarith)
    nlinarith
  have k : 16 * (n : ℤ) ^ 2 * (1 + W) ^ 2 + 8 * (1 + W) * (4 * (n : ℤ) ^ 2 + 4 * n + 2) ≤ 268 * (n : ℤ) ^ 4 := by
    rw [hW]
    obtain ⟨m, hm⟩ : ∃ m : ℤ, (n : ℤ) = 50 + m := ⟨n - 50, by ring⟩
    have m0 : 0 ≤ m := by linarith
    rw [hm, ← sub_nonneg]; ring_nf; positivity
  calc _ ≤ 4 * (n : ℤ) ^ 2 * (4 * (x * (1 + W) ^ 2)) + 4 * (2 * (x * (1 + W))) * (4 * (n : ℤ) ^ 2 + 4 * n + 2) := by gcongr
    _ = x * (16 * (n : ℤ) ^ 2 * (1 + W) ^ 2 + 8 * (1 + W) * (4 * (n : ℤ) ^ 2 + 4 * n + 2)) := by ring
    _ ≤ x * (268 * (n : ℤ) ^ 4) := by gcongr
    _ = _ := by ring

/-- one sign of the rotation, `ε = ± 1` -/
theorem bad_sign (hn : 50 ≤ n) (hB : Best n I f) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (S : Finset (Finset Cell)) (hS : S ⊆ I) (h1 : ∀ P ∈ S, IsBad n I f P)
    (h2 : ∀ P ∈ S, 0 < ε * (f P).D) : S.card ≤ 4 * (4 * n + 1) ^ 2 * (4 * n + 2) := by
  classical
  by_contra hcon; push Not at hcon
  have ee : ∀ x : ℤ, ε * (-x) = -(ε * x) := fun x => by ring
  have eabs : ∀ x : ℤ, |ε * x| = |x| := by rcases hε with rfl | rfl <;> simp
  have e0 : ∀ x : ℤ, ε * x = 0 → x = 0 := by rcases hε with rfl | rfl <;> intro x <;> omega
  have ex : ∀ P ∈ S, ∃ t ∈ Op P, gW I f (f P) + sig n < gW I f t ∧ ε * t.D ≤ 0 := by
    intro P hP
    obtain ⟨t, t1, t2⟩ := h1 P hP
    rcases le_total (ε * t.D) 0 with h | h
    · exact ⟨t, t1, t2, h⟩
    · obtain ⟨t', s1, s2, s3, s4, _⟩ := op_sib (hB.reps.poly P (hS hP)).2 t1
      exact ⟨t', s1, by rw [gW_congr I f s2 s3]; exact t2, by rw [s4, ee]; linarith⟩
  choose! b b1 b2 b3 using ex
  have sbx : ∀ P ∈ I, ∃ t ∈ Op P, t.a = (f P).a ∧ t.c = (f P).c ∧ t.D = -(f P).D ∧ t.B = (f P).B :=
    fun P hP => op_sib (hB.reps.poly P hP).2 (hB.sel.mem P hP)
  choose! sb sb1 sb2 sb3 sb4 sb5 using sbx
  have rot : ∀ P ∈ I, |ε * (f P).D| ≤ 4 * n + 1 := fun P hP => by rw [eabs]; exact (hB.shapef hP).rot
  have rotb : ∀ P ∈ S, |ε * (b P).D| ≤ 4 * n + 1 := fun P hP => by rw [eabs]; exact (hB.shape (hS hP) (b1 P hP)).rot
  -- pieces of the opposite sign
  set N := I.filter fun P => ε * (f P).D < 0 with hN
  have hNS : Disjoint S N := disjoint_left.mpr fun P hP hP' => by have := h2 P hP; have := (mem_filter.mp hP').2; omega
  have cN : 2 * (4 * n + 1) ^ 2 < N.card := by
    have t := hB.sel.rot
    have t' : ∑ P ∈ I, ε * (f P).D = ε * 4 := by rw [← mul_sum, t]
    have t2 : ∑ P ∈ S ∪ N, ε * (f P).D ≤ ∑ P ∈ I, ε * (f P).D :=
      sum_le_sum_of_subset_of_nonneg (union_subset hS (filter_subset _ _)) fun P hP hP' => by
        by_contra h; exact hP' (mem_union_right _ (mem_filter.mpr ⟨hP, by omega⟩))
    rw [sum_union hNS] at t2
    have t3 : ∑ P ∈ S, (1 : ℤ) ≤ ∑ P ∈ S, ε * (f P).D := sum_le_sum fun P hP => h2 P hP
    have t4 : ∑ P ∈ N, (-(4 * (n : ℤ) + 1)) ≤ ∑ P ∈ N, ε * (f P).D := sum_le_sum fun P hP => (abs_le.mp (rot P (mem_filter.mp hP).1)).1
    simp only [sum_const, nsmul_eq_mul, mul_one] at t3 t4
    have h4 : ε * 4 ≤ 4 := by rcases hε with rfl | rfl <;> norm_num
    by_contra h; push Not at h
    have h5 : (N.card : ℤ) * (4 * n + 1) ≤ 2 * (4 * n + 1) ^ 2 * (4 * n + 1) := by
      have : (N.card : ℤ) ≤ 2 * (4 * n + 1) ^ 2 := by exact_mod_cast h
      gcongr
    have h6 : (4 * (4 * n + 1) ^ 2 * (4 * n + 2) : ℤ) < S.card := by exact_mod_cast hcon
    have h7 : (0 : ℤ) ≤ n := by positivity
    nlinarith [mul_nonneg h7 h7, mul_nonneg h7 (mul_nonneg h7 h7)]
  -- many of them have the same rotation `-x`
  obtain ⟨x, hx, hxc⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to (s := N) (t := Icc 1 (4 * n + 1)) (f := fun P => (ε * (f P).D).natAbs) (n := 8 * n + 2)
    (fun P hP => by
      obtain ⟨p1, p2⟩ := mem_filter.mp hP
      have := abs_le.mp (rot P p1); rw [mem_Icc]; omega) (by rw [Nat.card_Icc]; calc _ = 2 * (4 * n + 1) ^ 2 := by rw [Nat.add_sub_cancel]; ring
                                                               _ < _ := cN)
  rw [mem_Icc] at hx
  -- many bad pieces with the same data
  obtain ⟨⟨u, v, w⟩, hu, huc⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to (s := S) (t := Icc 1 (4 * n + 1) ×ˢ range (4 * n + 2) ×ˢ range 2)
    (f := fun P => ((ε * (f P).D).natAbs, (ε * (b P).D).natAbs, ((b P).B + (f P).B) % 2)) (n := 8 * n + 2)
    (fun P hP => by
      have := abs_le.mp (rot P (hS hP)); have := abs_le.mp (rotb P hP); have := h2 P hP
      simp only [mem_product, mem_Icc, mem_range]; omega)
    (by rw [card_product, card_product, Nat.card_Icc, card_range, card_range, Nat.add_sub_cancel]; calc _ = 4 * (4 * n + 1) ^ 2 * (4 * n + 2) := by ring
                                                                                                         _ < _ := hcon)
  simp only [mem_product, mem_Icc, mem_range] at hu
  obtain ⟨A, hA, cA⟩ := exists_subset_card_eq (n := 2 * x) (s := S.filter fun P => ((ε * (f P).D).natAbs, (ε * (b P).D).natAbs, ((b P).B + (f P).B) % 2) = (u, v, w)) (by omega)
  obtain ⟨Y, hY, cY⟩ := exists_subset_card_eq (n := u + v) (s := N.filter fun P => (ε * (f P).D).natAbs = x) (by omega)
  have AS : A ⊆ S := hA.trans (filter_subset _ _)
  have YN : Y ⊆ N := hY.trans (filter_subset _ _)
  have YI : Y ⊆ I := YN.trans (filter_subset _ _)
  have dj : Disjoint A Y := disjoint_of_subset_left AS (disjoint_of_subset_right YN hNS)
  have a1 : ∀ P ∈ A, ε * (f P).D = u ∧ ε * (b P).D = -v ∧ ((b P).B + (f P).B) % 2 = w := by
    intro P hP
    have h := (mem_filter.mp (hA hP)).2; simp only [Prod.mk.injEq] at h
    have := h2 P (AS hP); have := b3 P (AS hP); omega
  have y1 : ∀ P ∈ Y, ε * (f P).D = -x := by
    intro P hP
    have h := (mem_filter.mp (hY hP)).2; have := (mem_filter.mp (YN hP)).2; omega
  set e : Finset Cell → Tup := fun P => if P ∈ A then b P else sb P with he
  have eA : ∀ P ∈ A, e P = b P := fun P h => by simp [he, h]
  have eY : ∀ P ∈ Y, e P = sb P := fun P h => by simp [he, disjoint_right.mp dj h]
  have spl : ∀ F : Finset Cell → ℤ, ∀ G H : Finset Cell → ℤ, (∀ P ∈ A, F P = G P) → (∀ P ∈ Y, F P = H P) → ∑ P ∈ A ∪ Y, F P = ∑ P ∈ A, G P + ∑ P ∈ Y, H P :=
    fun F G H h h' => by rw [sum_union dj, sum_congr rfl h, sum_congr rfl h']
  have key := hB.coarse (C := A ∪ Y) (union_subset (AS.trans hS) YI) e
    (by
      intro P hP; rcases mem_union.mp hP with h | h
      · rw [eA P h]; exact b1 P (AS h)
      · rw [eY P h]; exact sb1 P (YI h))
    (by
      apply e0; rw [mul_sum]
      rw [spl _ (fun _ => -(u : ℤ) - v) (fun _ => 2 * (x : ℤ)) (fun P h => by rw [eA P h, mul_sub, (a1 P h).1, (a1 P h).2.1]; ring)
        (fun P h => by rw [eY P h, sb4 P (YI h), mul_sub, ee, y1 P h]; ring)]
      simp only [sum_const, nsmul_eq_mul, cA, cY]; push_cast; ring)
    (by
      rw [spl _ (fun P => ((b P).B : ℤ) - (f P).B) (fun _ => 0) (fun P h => by rw [eA P h]) (fun P h => by rw [eY P h, sb5 P (YI h)]; ring), sum_const_zero, add_zero]
      have : ∑ P ∈ A, (((b P).B : ℤ) - (f P).B) = ∑ P ∈ A, ((w : ℤ) + 2 * ((((b P).B : ℤ) - (f P).B - w) / 2)) :=
        sum_congr rfl fun P h => by have := (a1 P h).2.2; omega
      rw [this, sum_add_distrib, ← mul_sum, sum_const, cA, nsmul_eq_mul]
      exact Even.add ⟨x * w, by push_cast; ring⟩ (even_two_mul _))
  rw [spl _ (fun P => gW I f (b P) - gW I f (f P)) (fun _ => 0) (fun P h => by rw [eA P h])
    (fun P h => by rw [eY P h, gW_congr I f (sb2 P (YI h)) (sb3 P (YI h)), sub_self]), sum_const_zero, add_zero, card_union_of_disjoint dj, cA, cY] at key
  have g : ∑ P ∈ A, sig n < ∑ P ∈ A, (gW I f (b P) - gW I f (f P)) :=
    sum_lt_sum_of_nonempty (card_pos.mp (by omega)) fun P h => by have := b2 P (AS h); linarith
  rw [sum_const, cA, nsmul_eq_mul] at g
  have := bad_arith hn hx.1 hx.2 (y := u + v) (by omega)
  push_cast at *; linarith

open Classical in
/-- **Lemma 9.4** -/
theorem few_bad (hn : 50 ≤ n) (hB : Best n I f) : (I.filter fun P => IsBad n I f P).card ≤ 530 * n ^ 3 := by
  set S := I.filter fun P => IsBad n I f P with hS
  have s1 : S ⊆ (S.filter fun P => (f P).D = 0) ∪ ((S.filter fun P => 0 < (1 : ℤ) * (f P).D) ∪ S.filter fun P => 0 < (-1 : ℤ) * (f P).D) := by
    intro P hP; simp only [mem_union, mem_filter, hP, true_and]; omega
  have SI : S ⊆ I := filter_subset _ _
  have hb : ∀ P ∈ S, IsBad n I f P := fun P hP => (mem_filter.mp hP).2
  have c1 := bad_zero hn hB (S.filter fun P => (f P).D = 0) ((filter_subset _ _).trans SI) (fun P hP => hb P (mem_filter.mp hP).1) fun P hP => (mem_filter.mp hP).2
  have c2 := bad_sign hn hB 1 (.inl rfl) (S.filter fun P => 0 < (1 : ℤ) * (f P).D) ((filter_subset _ _).trans SI) (fun P hP => hb P (mem_filter.mp hP).1) fun P hP => (mem_filter.mp hP).2
  have c3 := bad_sign hn hB (-1) (.inr rfl) (S.filter fun P => 0 < (-1 : ℤ) * (f P).D) ((filter_subset _ _).trans SI) (fun P hP => hb P (mem_filter.mp hP).1) fun P hP => (mem_filter.mp hP).2
  have c4 := (card_le_card s1).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
  refine c4.trans ((Nat.add_le_add c1 (Nat.add_le_add c2 c3)).trans ?_)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  zify; rw [← sub_nonneg]; ring_nf; positivity

end Fences.GE

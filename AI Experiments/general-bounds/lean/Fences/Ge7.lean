import Fences.Ge6

/-!
# Repair with steep steps: alternatives of one or two pieces (Lemma 9.7)
-/

namespace Fences.GE
open Finset

variable {n : ℕ} {I : Finset (Finset Cell)} {f : Finset Cell → Tup}

theorem opts_par {P : Finset Cell} {t : Tup} (ht : t ∈ Opts P) (h : t.a % 2 = 0) : (4 : ℤ) ∣ t.a + t.c + t.D - 2 * t.B := by
  obtain ⟨a, k, ho, rfl⟩ := ht
  have F : ∀ g h : Fin 4, (h = g ∨ h = g + 2) ∨ (h = g + 1 ∨ h = g + 3) := by decide
  rcases F a.2 (It P a k).2 with e | e
  · exact tup_par_pure P a k ho.1.pos e
  · exfalso
    have p := parity_mixed P a k ho.1.pos e; have p1 := p.1; have p2 := p.2.1
    rw [Int.odd_iff] at p1 p2
    have a1 := abs_cases (optV P a k).1; have a2 := abs_cases (optV P a k).2
    have : cA (optV P a k) % 2 = 1 := by unfold cA; omega
    have := (tup_ac P a k).1; omega

theorem StdE.mem (hn : 50 ≤ n) (hB : Best n I f) {P : Finset Cell} (hP : P ∈ I) (h : StdE n f P) : f P ∈ Opts P := by
  rcases hB.sel.mem P hP with e | e
  · have := h.a; have := (pp_spec hn).1; rw [e] at *; simp only [nul] at *; push_cast at *; omega
  · exact e

/-- a steep step changes `phi` against another piece by at most `4 n` -/
theorem step_phi (hn : 50 ≤ n) {x y y' : Tup} (hx : Shape n x) (h1 : (y.a : ℤ) = pp n) (h2 : (y.c : ℤ) = pp n - 2) (h3 : (y'.a : ℤ) = pp n - 1) (h4 : (y'.c : ℤ) = pp n - 1) :
    pT x y' ≤ pT x y ∧ pT x y ≤ pT x y' + 4 * n := by
  obtain ⟨p1, p2, _⟩ := pp_spec hn
  have ca : (x.c : ℤ) ≤ x.a := by exact_mod_cast hx.ca
  have sz : (x.a : ℤ) + x.c ≤ 2 * n := by exact_mod_cast hx.size
  have c0 : (0 : ℤ) ≤ x.c := by positivity
  unfold pT; rw [h1, h2, h3, h4]
  generalize pp n = p at *; generalize (x.a : ℤ) = a at *; generalize (x.c : ℤ) = c at *
  have pc : 0 ≤ p * (a - c) := mul_nonneg (by omega) (by omega)
  have pc' : 0 ≤ (p - 2) * (a - c) := mul_nonneg (by omega) (by omega)
  constructor
  · exact max_le (le_max_of_le_left (by linarith)) (le_max_of_le_left (by linarith))
  · rw [← max_add_add_right]
    exact max_le (le_max_of_le_left (by linarith)) (le_max_of_le_left (by linarith))

theorem step_step (hn : 50 ≤ n) {x x' y y' : Tup} (g1 : (x.a : ℤ) = pp n) (g2 : (x.c : ℤ) = pp n - 2) (g3 : (x'.a : ℤ) = pp n - 1) (g4 : (x'.c : ℤ) = pp n - 1)
    (h1 : (y.a : ℤ) = pp n) (h2 : (y.c : ℤ) = pp n - 2) (h3 : (y'.a : ℤ) = pp n - 1) (h4 : (y'.c : ℤ) = pp n - 1) : -(2 * (n : ℤ)) ≤ RR x x' y y' := by
  obtain ⟨p1, p2, _⟩ := pp_spec hn
  unfold RR pT; rw [g1, g2, g3, g4, h1, h2, h3, h4]
  generalize pp n = p at *
  rw [max_eq_left (a := (p - 1) * (p - 1 + (p - 1))) (by linarith), max_eq_right (a := (p - 1) * (p + (p - 2))) (by linarith), max_eq_left (a := p * (p - 1 + (p - 1))) (by linarith),
    max_eq_left (a := p * (p + (p - 2))) (by linarith)]
  linarith

theorem engine (hn : 50 ≤ n) (hB : Best n I f) {C : Finset (Finset Cell)} (hC : C ⊆ I) (hc : C.card ≤ 2) (e : Finset Cell → Tup) (he : ∀ P ∈ C, e P ∈ Op P)
    (K : ℕ) (hK : K ≤ 20 * n) (hD : |∑ P ∈ C, ((e P).D - (f P).D)| = K)
    (hp : Even (∑ P ∈ C, ((e P).D - (f P).D) + ∑ P ∈ C, (((e P).B : ℤ) - (f P).B))) :
    2 * ∑ P ∈ C, (gW I f (e P) - gW I f (f P)) ≤ 2 * K * kap n I f + 8 * (n : ℤ) ^ 2 * (C.card : ℤ) ^ 2 + 8 * n * C.card * K + 2 * n * (K : ℤ) ^ 2 +
      8 * (4 * (n : ℤ) ^ 2 + 4 * n + 2) * C.card + 8 * (2 * n + 2) * K := by
  classical
  have p0 : 2 * (((n + 1) / 2 : ℕ) : ℤ) = pp n := rfl
  obtain ⟨p1, p2, p3, p4, p5⟩ := pp_spec hn
  set δ := ∑ P ∈ C, ((e P).D - (f P).D) with hδ
  obtain ⟨σ, hσ, hs⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ δ + K * σ = 0 := by
    rcases abs_cases δ with h | h
    · exact ⟨-1, .inr rfl, by linarith⟩
    · exact ⟨1, .inl rfl, by linarith⟩
  obtain ⟨Y, hY, cY⟩ := exists_subset_card_eq (n := K) (s := stdS n I f \ C) (by
    have a := many_std hn hB
    have b := le_card_sdiff C (stdS n I f)
    have c := (pow_big hn).2.2.1
    have : (20 * n + 2 : ℤ) ≤ (stdS n I f).card := by linarith
    have : 20 * n + 2 ≤ (stdS n I f).card := by exact_mod_cast this
    omega)
  have YS : ∀ P ∈ Y, P ∈ I ∧ StdE n f P := fun P hP => std_mem.mp (mem_sdiff.mp (hY hP)).1
  have dj : Disjoint C Y := disjoint_right.mpr fun P hP => (mem_sdiff.mp (hY hP)).2
  have ex : ∀ P ∈ Y, ∃ t ∈ Op P, (t.a : ℤ) = pp n - 1 ∧ (t.c : ℤ) = pp n - 1 ∧ t.D = σ ∧ t.B ≠ (f P).B ∧ |t.d - (f P).d| ≤ 2 * n + 2 := by
    intro P hP
    obtain ⟨hI, st⟩ := YS P hP
    obtain ⟨t, t1, t2, t3, t4, t5, t6⟩ := st.opts.nb (f P) (st.mem hn hB hI) (by rw [st.a, p0]) (by rw [st.c, p4]) σ hσ
    have := st.a
    exact ⟨t, .inr t1, by omega, by omega, t4, t5, t6⟩
  choose! b b1 b2 b3 b4 b5 b6 using ex
  set e' : Finset Cell → Tup := fun P => if P ∈ C then e P else b P with he'
  have eC : ∀ P ∈ C, e' P = e P := fun P h => by simp [he', h]
  have eY : ∀ P ∈ Y, e' P = b P := fun P h => by simp [he', disjoint_right.mp dj h]
  have spl : ∀ F G H : Finset Cell → ℤ, (∀ P ∈ C, F P = G P) → (∀ P ∈ Y, F P = H P) → ∑ P ∈ C ∪ Y, F P = ∑ P ∈ C, G P + ∑ P ∈ Y, H P :=
    fun F G H h h' => by rw [sum_union dj, sum_congr rfl h, sum_congr rfl h']
  have key := hB.exch (C := C ∪ Y) (union_subset hC fun P h => (YS P h).1) e'
    (by
      intro P hP; rcases mem_union.mp hP with h | h
      · rw [eC P h]; exact he P h
      · rw [eY P h]; exact b1 P h)
    (by
      rw [spl _ (fun P => (e P).D - (f P).D) (fun _ => σ) (fun P h => by rw [eC P h]) (fun P h => by rw [eY P h, b4 P h, (YS P h).2.D, sub_zero]), sum_const, cY, nsmul_eq_mul]
      exact hs)
    (by
      rw [spl _ (fun P => ((e P).B : ℤ) - (f P).B) (fun P => 1 + 2 * ((((b P).B : ℤ) - (f P).B - 1) / 2)) (fun P h => by rw [eC P h]) (fun P h => by
        rw [eY P h]
        have h1 := (hB.shape (YS P h).1 (b1 P h)).B; have h2 := (hB.shapef (YS P h).1).B; have h3 := b5 P h; omega)]
      rw [sum_add_distrib, ← mul_sum, sum_const, cY, nsmul_eq_mul, mul_one]
      generalize ∑ P ∈ C, (((e P).B : ℤ) - (f P).B) = β at *
      generalize ∑ P ∈ Y, (((b P).B : ℤ) - (f P).B - 1) / 2 = γ
      rw [Int.even_iff] at hp ⊢; rcases hσ with rfl | rfl <;> omega)
  -- the three parts
  have r1 : ∑ P ∈ C ∪ Y, (gW I f (e' P) - gW I f (f P)) = ∑ P ∈ C, (gW I f (e P) - gW I f (f P)) + K * (GQ I f (pp n - 1) (2 * pp n - 2) - GQ I f (pp n) (2 * pp n - 2)) := by
    rw [spl _ (fun P => gW I f (e P) - gW I f (f P)) (fun _ => GQ I f (pp n - 1) (2 * pp n - 2) - GQ I f (pp n) (2 * pp n - 2)) (fun P h => by rw [eC P h]) (fun P h => by
      rw [eY P h, gW_GQ, gW_GQ, b2 P h, b3 P h, (YS P h).2.a, (YS P h).2.c]
      congr 2 <;> ring), sum_const, cY, nsmul_eq_mul]
  have r2 : -(4 * (n : ℤ) ^ 2 + 4 * n + 2) * C.card - (2 * n + 2) * K ≤ ∑ P ∈ C ∪ Y, ((e' P).d - (f P).d) := by
    rw [sum_union dj]
    have a : ∑ P ∈ C, (-(4 * (n : ℤ) ^ 2 + 4 * n + 2)) ≤ ∑ P ∈ C, ((e' P).d - (f P).d) := sum_le_sum fun P h => by
      rw [eC P h]
      have a1 := (hB.shapef (hC h)).hi; have a2 := (hB.shape (hC h) (he P h)).lo; linarith
    have a' : ∑ P ∈ Y, (-(2 * (n : ℤ) + 2)) ≤ ∑ P ∈ Y, ((e' P).d - (f P).d) := sum_le_sum fun P h => by
      rw [eY P h]; exact (abs_le.mp (b6 P h)).1
    rw [sum_const, nsmul_eq_mul] at a a'; rw [cY] at a'; linarith
  have r3 : -(8 * (n : ℤ) ^ 2 * (C.card : ℤ) ^ 2 + 8 * n * C.card * K + 2 * n * (K : ℤ) ^ 2) ≤ ∑ P ∈ C ∪ Y, ∑ Q ∈ C ∪ Y, RR (f P) (e' P) (f Q) (e' Q) := by
    rw [sum_union dj]; simp only [sum_union dj, sum_add_distrib]
    have shC : ∀ P ∈ C, Shape n (f P) ∧ Shape n (e' P) := fun P h => ⟨hB.shapef (hC h), by rw [eC P h]; exact hB.shape (hC h) (he P h)⟩
    have clY : ∀ P ∈ Y, ((f P).a : ℤ) = pp n ∧ ((f P).c : ℤ) = pp n - 2 ∧ ((e' P).a : ℤ) = pp n - 1 ∧ ((e' P).c : ℤ) = pp n - 1 := fun P h => by
      rw [eY P h]; exact ⟨(YS P h).2.a, (YS P h).2.c, b2 P h, b3 P h⟩
    have q1 : ∑ P ∈ C, ∑ Q ∈ C, (-(8 * (n : ℤ) ^ 2)) ≤ ∑ P ∈ C, ∑ Q ∈ C, RR (f P) (e' P) (f Q) (e' Q) := by
      refine sum_le_sum fun P h1 => sum_le_sum fun Q h2 => ?_
      obtain ⟨a1, a2⟩ := shC P h1; obtain ⟨a3, a4⟩ := shC Q h2
      have b1 := pT_bounds a2 a4; have b2 := pT_bounds a2 a3; have b3 := pT_bounds a1 a4; have b4 := pT_bounds a1 a3
      unfold RR; linarith
    have q2 : ∑ P ∈ C, ∑ Q ∈ Y, (-(4 * (n : ℤ))) ≤ ∑ P ∈ C, ∑ Q ∈ Y, RR (f P) (e' P) (f Q) (e' Q) := by
      refine sum_le_sum fun P h1 => sum_le_sum fun Q h2 => ?_
      obtain ⟨a1, a2⟩ := shC P h1; obtain ⟨c1, c2, c3, c4⟩ := clY Q h2
      have u := step_phi hn a1 c1 c2 c3 c4; have v := step_phi hn a2 c1 c2 c3 c4
      unfold RR; linarith
    have q3 : ∑ P ∈ Y, ∑ Q ∈ C, (-(4 * (n : ℤ))) ≤ ∑ P ∈ Y, ∑ Q ∈ C, RR (f P) (e' P) (f Q) (e' Q) := by
      refine sum_le_sum fun P h1 => sum_le_sum fun Q h2 => ?_
      obtain ⟨a1, a2⟩ := shC Q h2; obtain ⟨c1, c2, c3, c4⟩ := clY P h1
      have u := step_phi hn a1 c1 c2 c3 c4; have v := step_phi hn a2 c1 c2 c3 c4
      unfold RR; rw [pT_comm (e' P) (e' Q), pT_comm (e' P) (f Q), pT_comm (f P) (e' Q), pT_comm (f P) (f Q)]; linarith
    have q4 : ∑ P ∈ Y, ∑ Q ∈ Y, (-(2 * (n : ℤ))) ≤ ∑ P ∈ Y, ∑ Q ∈ Y, RR (f P) (e' P) (f Q) (e' Q) := by
      refine sum_le_sum fun P h1 => sum_le_sum fun Q h2 => ?_
      obtain ⟨a1, a2, a3, a4⟩ := clY P h1; obtain ⟨c1, c2, c3, c4⟩ := clY Q h2
      exact step_step hn a1 a2 a3 a4 c1 c2 c3 c4
    simp only [sum_const, nsmul_eq_mul, cY] at q1 q2 q3 q4
    linarith
  have r4 := steep_cost hn hB
  have r5 : 0 ≤ (K : ℤ) * (GQ I f (pp n - 1) (2 * pp n - 2) + kap n I f - GQ I f (pp n) (2 * pp n - 2)) := mul_nonneg (by positivity) (by linarith)
  rw [r1] at key
  linarith

/-! ### One piece -/

theorem sum_one (P : Finset Cell) (F : Finset Cell → ℤ) : ∑ Q ∈ ({P} : Finset (Finset Cell)), F Q = F P := sum_singleton _ _

theorem one_even (hn : 50 ≤ n) (hB : Best n I f) {P : Finset Cell} (hP : P ∈ I) {t : Tup} (ht : t ∈ Op P) (h : Even ((t.D - (f P).D) + ((t.B : ℤ) - (f P).B))) :
    gW I f t ≤ gW I f (f P) + 8800 * (n : ℤ) ^ 5 := by
  have a := abs_le.mp (hB.shape hP ht).rot; have b := abs_le.mp (hB.shapef hP).rot
  obtain ⟨K, hK⟩ : ∃ K : ℕ, |t.D - (f P).D| = K := ⟨_, (Int.natCast_natAbs _).symm⟩
  have hK' : K ≤ 8 * n + 2 := by have := abs_cases (t.D - (f P).D); omega
  have key := engine hn hB (C := {P}) (singleton_subset_iff.mpr hP) (by simp) (fun _ => t) (by intro Q hQ; rw [mem_singleton.mp hQ]; exact ht) K (by omega)
    (by rw [sum_one]; exact hK) (by rw [sum_one, sum_one]; exact h)
  rw [sum_one, card_singleton] at key
  have k1 := kap_rough hn hB
  have k0 := kap_nonneg (n := n) (I := I) (f := f)
  have hK2 : (K : ℤ) ≤ 8 * n + 2 := by exact_mod_cast hK'
  have K0 : (0 : ℤ) ≤ K := by positivity
  have e1 : 2 * (K : ℤ) * kap n I f ≤ 2 * (8 * n + 2) * (1082 * (n : ℤ) ^ 4) := by gcongr
  have e2 : 2 * (n : ℤ) * (K : ℤ) ^ 2 ≤ 2 * n * (8 * n + 2) ^ 2 := by gcongr
  have e3 : 8 * (n : ℤ) * K ≤ 8 * n * (8 * n + 2) := by gcongr
  have e4 : 8 * (2 * (n : ℤ) + 2) * K ≤ 8 * (2 * n + 2) * (8 * n + 2) := by gcongr
  have fin : 2 * (8 * n + 2) * (1082 * (n : ℤ) ^ 4) + 8 * n ^ 2 + 8 * n * (8 * n + 2) + 2 * n * (8 * n + 2) ^ 2 + 8 * (4 * n ^ 2 + 4 * n + 2) + 8 * (2 * n + 2) * (8 * n + 2) ≤
      2 * (8800 * (n : ℤ) ^ 5) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    push_cast; rw [← sub_nonneg]; ring_nf; positivity
  push_cast at key; linarith

/-- the parity step costs less than `2 (2 T)` -/
theorem parity_cost (hn : 50 ≤ n) (hB : Best n I f) : GQ I f (pp n) (2 * pp n - 2) + 25600 * (n : ℤ) ^ 5 ≤ GQ I f (pp n) (2 * pp n - 4) + 2 * TT I f := by
  classical
  obtain ⟨p1, p2, _⟩ := pp_spec hn
  have h : ∑ Q ∈ stdS n I f, 2 * pp n ≤ ∑ Q ∈ I, (mx (pp n) (2 * pp n - 4) (f Q) + 2 * ((f Q).a : ℤ) - mx (pp n) (2 * pp n - 2) (f Q)) := by
    refine (sum_le_sum fun Q hQ => ?_).trans (sum_le_sum_of_subset_of_nonneg (f := fun Q => mx (pp n) (2 * pp n - 4) (f Q) + 2 * ((f Q).a : ℤ) - mx (pp n) (2 * pp n - 2) (f Q)) std_sub fun Q _ _ => ?_)
    · have st := (std_mem.mp hQ).2
      unfold mx; rw [st.a, st.c, max_eq_left (by linarith), max_eq_left (by linarith)]; linarith
    · have a0 : (0 : ℤ) ≤ (f Q).a := by positivity
      unfold mx; rw [sub_nonneg, ← max_add_add_right]
      exact max_le (le_max_of_le_left (by linarith)) (le_max_of_le_right (by linarith))
  rw [sum_const, nsmul_eq_mul, sum_sub_distrib, sum_add_distrib, ← mul_sum] at h
  have hs := many_std hn hB
  have h2 : 12800 * (n : ℤ) ^ 4 * n ≤ (stdS n I f).card * pp n := mul_le_mul hs p1 (by positivity) (by positivity)
  unfold GQ TT; linarith [show 12800 * (n : ℤ) ^ 4 * n = 12800 * (n : ℤ) ^ 5 by ring]

theorem one_any (hn : 50 ≤ n) (hB : Best n I f) {P : Finset Cell} (hP : P ∈ I) {t : Tup} (ht : t ∈ Op P) :
    gW I f t ≤ gW I f (f P) + 2 * TT I f - 16000 * (n : ℤ) ^ 5 := by
  classical
  have hT := TT_big hn hB
  have n5 : (0 : ℤ) ≤ (n : ℤ) ^ 5 := by positivity
  by_cases h : Even ((t.D - (f P).D) + ((t.B : ℤ) - (f P).B))
  · have := one_even hn hB hP ht h; linarith
  obtain ⟨Q, hQ⟩ : (stdS n I f \ {P}).Nonempty := by
    rw [← card_pos]
    have a := many_std hn hB; have b := le_card_sdiff {P} (stdS n I f); have c := (pow_big hn).2.2.2
    rw [card_singleton] at b
    have : (2 : ℤ) ≤ (stdS n I f).card := by linarith
    omega
  obtain ⟨hQ1, hQ2⟩ := mem_sdiff.mp hQ
  obtain ⟨hQI, st⟩ := std_mem.mp hQ1
  have hne : P ≠ Q := fun e => hQ2 (mem_singleton.mpr e.symm)
  obtain ⟨p1, p2, p3, p4, p5⟩ := pp_spec hn
  have p0 : 2 * (((n + 1) / 2 : ℕ) : ℤ) = pp n := rfl
  obtain ⟨t1, _, t2, ht2, _, _, _, _, ⟨a1, c1, _⟩, ⟨a2, c2, D2, _⟩, _⟩ := st.opts.ex
  rw [p0] at a1; rw [p4] at c1
  have a2' : (t2.a : ℤ) = pp n := by omega
  have c2' : (t2.c : ℤ) = pp n - 4 := by omega
  have q1 := opts_par ht2 (by omega)
  have q2 := opts_par (st.mem hn hB hQI) (by have := st.a; omega)
  rw [a2', c2', D2] at q1; rw [st.a, st.c, st.D] at q2
  have hB2 := (hB.shape hQI (.inr ht2)).B; have hBf := (hB.shapef hQI).B
  have sD := st.D
  have a := abs_le.mp (hB.shape hP ht).rot; have b := abs_le.mp (hB.shapef hP).rot
  obtain ⟨K, hK⟩ : ∃ K : ℕ, |t.D - (f P).D| = K := ⟨_, (Int.natCast_natAbs _).symm⟩
  have hK' : K ≤ 8 * n + 2 := by have := abs_cases (t.D - (f P).D); omega
  have s2 : ∀ F : Tup → ℤ, ∑ R ∈ ({P, Q} : Finset (Finset Cell)), (F (if R = P then t else t2) - F (f R)) = (F t - F (f P)) + (F t2 - F (f Q)) := by
    intro F; rw [sum_pair hne]; simp [hne.symm]
  have key := engine hn hB (C := {P, Q}) (by rw [insert_subset_iff, singleton_subset_iff]; exact ⟨hP, hQI⟩) (card_le_two) (fun R => if R = P then t else t2)
    (by
      intro R hR; rw [mem_insert, mem_singleton] at hR
      rcases hR with rfl | rfl
      · simp only [ite_true]; exact ht
      · simp only [hne.symm, ite_false]; exact .inr ht2) K (by omega)
    (by rw [s2 (fun t => t.D), D2, sD]; simpa using hK)
    (by
      rw [s2 (fun t => t.D), s2 (fun t => (t.B : ℤ)), D2, sD]
      rw [Int.even_iff] at h ⊢; omega)
  rw [s2 (fun t => gW I f t), card_pair hne] at key
  have g1 : gW I f t2 = GQ I f (pp n) (2 * pp n - 4) := by rw [gW_GQ, a2', c2']; congr 1; ring
  have g2 : gW I f (f Q) = GQ I f (pp n) (2 * pp n - 2) := by rw [gW_GQ, st.a, st.c]; congr 1; ring
  rw [g1, g2] at key
  have pc := parity_cost hn hB
  have k1 := kap_rough hn hB
  have k0 := kap_nonneg (n := n) (I := I) (f := f)
  have hK2 : (K : ℤ) ≤ 8 * n + 2 := by exact_mod_cast hK'
  have K0 : (0 : ℤ) ≤ K := by positivity
  have e1 : 2 * (K : ℤ) * kap n I f ≤ 2 * (8 * n + 2) * (1082 * (n : ℤ) ^ 4) := by gcongr
  have e2 : 2 * (n : ℤ) * (K : ℤ) ^ 2 ≤ 2 * n * (8 * n + 2) ^ 2 := by gcongr
  have e3 : 8 * (n : ℤ) * 2 * K ≤ 8 * n * 2 * (8 * n + 2) := by gcongr
  have e4 : 8 * (2 * (n : ℤ) + 2) * K ≤ 8 * (2 * n + 2) * (8 * n + 2) := by gcongr
  have fin : 2 * (8 * n + 2) * (1082 * (n : ℤ) ^ 4) + 8 * n ^ 2 * 2 ^ 2 + 8 * n * 2 * (8 * n + 2) + 2 * n * (8 * n + 2) ^ 2 + 8 * (4 * n ^ 2 + 4 * n + 2) * 2 + 8 * (2 * n + 2) * (8 * n + 2) ≤
      2 * (8800 * (n : ℤ) ^ 5) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    push_cast; rw [← sub_nonneg]; ring_nf; positivity
  push_cast at key; linarith

end Fences.GE

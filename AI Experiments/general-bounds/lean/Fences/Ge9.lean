import Fences.Ge8

/-!
# Small deficits (Lemma 9.10)

No null options, best options have `|D| ≤ 1`, at most one piece of the second class, `diag2 ≤ 5 n + 2`, all deficits but one at most `36 n²`.
-/

namespace Fences.GE
open Finset

variable {n : ℕ} {I : Finset (Finset Cell)} {f : Finset Cell → Tup}

theorem exists_wide {P : Finset Cell} (hP : Connected Adj4 P) : ∃ t ∈ Opts P, 2 ≤ t.a := by
  obtain ⟨c, hc⟩ := hP.1
  obtain ⟨i', m', e'⟩ := exists_extreme hc 2
  obtain ⟨i, m, e⟩ := exists_extreme hc 0
  have r' : RayFree P (ed (stp c 2 i') 2) := ray_of_extreme (c := stp c 2 i') (fun j => by rw [stp_add]; exact e' j) (ed_rc _ _) (ed_nd _ _)
  have r : RayFree P (ed (stp c 0 i) 0) := ray_of_extreme (c := stp c 0 i) (fun j => by rw [stp_add]; exact e j) (ed_rc _ _) (ed_nd _ _)
  obtain ⟨k, o, Ik⟩ := outer_opt_exists hP (r'.outer (by rw [ed_rc]; exact m')) (r.outer (by rw [ed_rc]; exact m)) (ed_ne (by decide))
  refine ⟨_, ⟨_, k, o, rfl⟩, ?_⟩
  have v := optV_ed (s := stp c 2 i') rfl Ik
  have fr := (tup_frame P (ed (stp c 2 i') 2) k 0).1
  have x : dot (optV P (ed (stp c 2 i') 2) k) (dir 0) = 2 * i + 2 * i' + 2 := by
    rw [v]; simp [dot, dir, ce, stp]; ring
  rw [x, abs_of_nonneg (by positivity)] at fr
  have := le_max_left (2 * (i : ℤ) + 2 * i' + 2) |dot (optV P (ed (stp c 2 i') 2) k) (dir (0 + 1))|
  omega

theorem n5pos (hn : 50 ≤ n) : (0 : ℤ) < (n : ℤ) ^ 5 := by have : 0 < n := by omega
                                                          positivity

/-- no null options -/
theorem used (hn : 50 ≤ n) (hB : Best n I f) {P : Finset Cell} (hP : P ∈ I) : f P ∈ Opts P := by
  rcases hB.sel.mem P hP with e | e
  · exfalso
    obtain ⟨t, t1, t2⟩ := exists_wide (hB.reps.poly P hP).2
    have h := one_any hn hB hP (.inr t1)
    rw [e, gW_nul, gW_GQ] at h
    have g := GQ_ge (I := I) (f := f) (a := t.a) (s := t.a + t.c) (by positivity) (by linarith [show (0 : ℤ) ≤ t.c by positivity])
    have : 2 * TT I f ≤ t.a * TT I f := mul_le_mul_of_nonneg_right (by exact_mod_cast t2) TT_nonneg
    have := n5pos hn; linarith
  · exact e

theorem noalt_used (hn : 50 ≤ n) (hB : Best n I f) {P : Finset Cell} (hP : P ∈ I) : NoAlt n I f P (f P) :=
  ⟨fun t ht => by have := one_any hn hB hP (.inr ht); have := n5pos hn; linarith, fun t ht h => one_even hn hB hP (.inr ht) h⟩

theorem IsE.D {P : Finset Cell} {a : Dart} {k : ℕ} (h : IsE P a k) : optD P a k = 0 := by obtain ⟨_, _, _, _, _, _, _, h, _⟩ := h; exact h
theorem IsC.D {P : Finset Cell} {a : Dart} {k : ℕ} (h : IsC n P a k) : optD P a k = 1 ∨ optD P a k = -1 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, h, _⟩ := h; rw [h]; split_ifs <;> simp

/-- a best option, with a rotation close to the one in use -/
theorem best_opt (hn : 50 ≤ n) (hB : Best n I f) {P : Finset Cell} (hP : P ∈ I) :
    ∃ t ∈ Op P, (∀ t' ∈ Op P, gW I f t' ≤ gW I f t) ∧ |t.D - (f P).D| ≤ 1 := by
  have hc := (hB.reps.poly P hP).2
  obtain ⟨m, ⟨t, ht, hm⟩, hmax⟩ := Int.exists_greatest_of_bdd (P := fun z => ∃ t ∈ Opts P, gW I f t = z)
    ⟨gW I f (f P) + 2 * TT I f, by rintro z ⟨t, ht, rfl⟩; exact ((noalt_used hn hB hP).any t ht).le⟩ ⟨_, f P, used hn hB hP, rfl⟩
  have mx : ∀ t' ∈ Op P, gW I f t' ≤ gW I f t := by
    rintro t' (rfl | h)
    · rw [gW_nul]; exact sum_nonneg fun Q _ => le_max_of_le_left (by positivity)
    · rw [hm]; exact hmax _ ⟨t', h, rfl⟩
  have hT : 0 < TT I f := by have := TT_big hn hB; have := n5pos hn; linarith
  have na : NoAlt n I f P t := ⟨fun t' h => by have := mx t' (.inr h); linarith, fun t' h _ => by have := mx t' (.inr h); have := n5pos hn; linarith⟩
  have d1 : t.D = 0 ∨ t.D = 1 ∨ t.D = -1 := by
    obtain ⟨a, k, ho, rfl⟩ := ht
    rcases classify hn hB hP ho na with h | h
    · exact .inl h.D
    · exact .inr h.D
  have d2 : (f P).D = 0 ∨ (f P).D = 1 ∨ (f P).D = -1 := by
    have na := noalt_used hn hB hP
    obtain ⟨a, k, ho, e⟩ := used hn hB hP
    rw [← e] at na ⊢
    rcases classify hn hB hP ho na with h | h
    · exact .inl h.D
    · exact .inr h.D
  by_cases h : |t.D - (f P).D| ≤ 1
  · exact ⟨t, .inr ht, mx, h⟩
  · obtain ⟨t', s1, s2, s3, s4, _⟩ := opts_sib hc ht
    refine ⟨t', .inr s1, fun x hx => by rw [gW_congr I f s2 s3]; exact mx x hx, ?_⟩
    rw [s4]; rw [abs_le] at h ⊢; omega

/-- of two pieces at least one has a small deficit -/
theorem two_min (hn : 50 ≤ n) (hB : Best n I f) {P Q : Finset Cell} (hP : P ∈ I) (hQ : Q ∈ I) (hne : P ≠ Q) :
    (∀ t ∈ Op P, gW I f t ≤ gW I f (f P) + kap n I f + 25 * (n : ℤ) ^ 2) ∨ (∀ t ∈ Op Q, gW I f t ≤ gW I f (f Q) + kap n I f + 25 * (n : ℤ) ^ 2) := by
  classical
  have k0 := kap_nonneg (n := n) (I := I) (f := f)
  have hn' : (50 : ℤ) ≤ n := by exact_mod_cast hn
  have one : ∀ R ∈ I, ∀ t ∈ Op R, |t.D - (f R).D| ≤ 1 → Even ((t.D - (f R).D) + ((t.B : ℤ) - (f R).B)) → gW I f t ≤ gW I f (f R) + kap n I f + 25 * (n : ℤ) ^ 2 := by
    intro R hR t ht h1 h
    obtain ⟨K, hK⟩ : ∃ K : ℕ, |t.D - (f R).D| = K := ⟨_, (Int.natCast_natAbs _).symm⟩
    have K1 : (K : ℤ) ≤ 1 := by omega
    have K0 : (0 : ℤ) ≤ K := by positivity
    have key := engine hn hB (C := {R}) (singleton_subset_iff.mpr hR) (by simp) (fun _ => t) (by intro Q hQ; rw [mem_singleton.mp hQ]; exact ht) K (by omega)
      (by rw [sum_one]; exact hK) (by rw [sum_one, sum_one]; exact h)
    rw [sum_one, card_singleton] at key
    have e1 : 2 * (K : ℤ) * kap n I f ≤ 2 * 1 * kap n I f := by gcongr
    have e2 : 2 * (n : ℤ) * (K : ℤ) ^ 2 ≤ 2 * n * 1 ^ 2 := by gcongr
    have e3 : 8 * (n : ℤ) * K ≤ 8 * n * 1 := by gcongr
    have e4 : 8 * (2 * (n : ℤ) + 2) * K ≤ 8 * (2 * n + 2) * 1 := by gcongr
    push_cast at key; nlinarith
  obtain ⟨t, t1, t2, t3⟩ := best_opt hn hB hP
  obtain ⟨s, s1, s2, s3⟩ := best_opt hn hB hQ
  by_cases h1 : Even ((t.D - (f P).D) + ((t.B : ℤ) - (f P).B))
  · exact .inl fun x hx => (t2 x hx).trans (one P hP t t1 t3 h1)
  by_cases h2 : Even ((s.D - (f Q).D) + ((s.B : ℤ) - (f Q).B))
  · exact .inr fun x hx => (s2 x hx).trans (one Q hQ s s1 s3 h2)
  have s4 : ∀ F : Tup → ℤ, ∑ R ∈ ({P, Q} : Finset (Finset Cell)), (F (if R = P then t else s) - F (f R)) = (F t - F (f P)) + (F s - F (f Q)) := by
    intro F; rw [sum_pair hne]; simp [hne.symm]
  obtain ⟨K, hK⟩ : ∃ K : ℕ, |(t.D - (f P).D) + (s.D - (f Q).D)| = K := ⟨_, (Int.natCast_natAbs _).symm⟩
  have K2 : (K : ℤ) ≤ 2 := by rw [← hK]; exact (abs_add_le _ _).trans (by linarith)
  have K0 : (0 : ℤ) ≤ K := by positivity
  have key := engine hn hB (C := {P, Q}) (by rw [insert_subset_iff, singleton_subset_iff]; exact ⟨hP, hQ⟩) card_le_two (fun R => if R = P then t else s)
    (by
      intro R hR; rw [mem_insert, mem_singleton] at hR
      rcases hR with rfl | rfl
      · simp only [ite_true]; exact t1
      · simp only [hne.symm, ite_false]; exact s1) K (by omega)
    (by rw [s4 (fun t => t.D)]; exact hK)
    (by
      rw [s4 (fun t => t.D), s4 (fun t => (t.B : ℤ))]
      rw [Int.even_iff] at h1 h2 ⊢; omega)
  rw [s4 (fun t => gW I f t), card_pair hne] at key
  have e1 : 2 * (K : ℤ) * kap n I f ≤ 2 * 2 * kap n I f := by gcongr
  have e2 : 2 * (n : ℤ) * (K : ℤ) ^ 2 ≤ 2 * n * 2 ^ 2 := by gcongr
  have e3 : 8 * (n : ℤ) * 2 * K ≤ 8 * n * 2 * 2 := by gcongr
  have e4 : 8 * (2 * (n : ℤ) + 2) * K ≤ 8 * (2 * n + 2) * 2 := by gcongr
  push_cast at key
  have tot : (gW I f t - gW I f (f P)) + (gW I f s - gW I f (f Q)) ≤ 2 * kap n I f + 50 * (n : ℤ) ^ 2 := by nlinarith
  by_cases h : gW I f t ≤ gW I f (f P) + kap n I f + 25 * (n : ℤ) ^ 2
  · exact .inl fun x hx => (t2 x hx).trans h
  · exact .inr fun x hx => (s2 x hx).trans (by linarith)

/-- at most one piece uses the second class -/
theorem sec_le_one (hn : 50 ≤ n) (hB : Best n I f) : (secS n I f).card ≤ 1 := by
  classical
  by_contra h; push Not at h
  obtain ⟨P, hP, Q, hQ, hne⟩ := one_lt_card.mp h
  obtain ⟨hP1, hP2⟩ := mem_filter.mp hP; obtain ⟨hQ1, hQ2⟩ := mem_filter.mp hQ
  have k := kap_rough hn hB; obtain ⟨_, b2, _, b4⟩ := pow_big hn
  obtain ⟨t, t1, t2⟩ := sec_deficit hn hB hP1 hP2; obtain ⟨s, s1, s2⟩ := sec_deficit hn hB hQ1 hQ2
  rcases two_min hn hB hP1 hQ1 hne with h | h
  · have := h t (.inr t1); linarith
  · have := h s (.inr s1); linarith

/-! ### Diagonal classes -/

theorem vclass (v : Vec) (g e : Fin 4) (he : e = g + 1 ∨ e = g + 3) (x : ℤ) (hx : 1 ≤ x) (h1 : dot v (dir g) = x) (h2 : dot v (dir e) = x) :
    (cA (v + (dir e - dir g)) = x + 1 ∧ cC (v + (dir e - dir g)) = x - 1) ∧ (cA (-(v + (dir e - dir g))) = x + 1 ∧ cC (-(v + (dir e - dir g))) = x - 1) ∧
      |det v (dir e - dir g)| = 2 * x := by
  obtain ⟨y, z⟩ := v
  rcases he with rfl | rfl <;> fin_cases g <;>
    simp only [dot, dir, cA, cC, det, abs_eq_max_neg, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.reduceAdd, zero_add] at h1 h2 ⊢ <;> omega

/-- a small change of a diagonal option -/
structure SmallMv (P : Finset Cell) (t0 t : Tup) (δ : ℤ) : Prop where
  mem : t ∈ Opts P
  a : t.a = t0.a + 1
  s : t.a + t.c = 2 * t0.a
  D : t.D = t0.D + δ
  B : t.B ≠ t0.B
  d : |t.d - t0.d| ≤ 2 * t0.a + 1

theorem mv_E {P : Finset Cell} (hP : Connected Adj4 P) {a : Dart} {k : ℕ} (ho : IsOuterOpt P a k) (H : NoAlt n I f P (tupOf P a k)) (h : IsE P a k)
    (hd : (tupOf P a k).c = (tupOf P a k).a) (h0 : 0 < (tupOf P a k).a) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) : ∃ t, SmallMv P (tupOf P a k) t σ := by
  obtain ⟨s, t, g, h1, h2, r1, r2, D0, vg⟩ := h
  have ta := tup_ac P a k
  obtain ⟨e, he, ve⟩ : ∃ e, (e = g + 1 ∨ e = g + 3) ∧ dot (optV P a k) (dir e) = cA (optV P a k) := by
    have fr := (tup_frame P a k g).2
    rw [vg] at fr
    have := cA_nonneg (optV P a k)
    rw [abs_of_nonneg this] at fr
    rcases abs_cases (dot (optV P a k) (dir (g + 1))) with q | q
    · exact ⟨g + 1, .inl rfl, by omega⟩
    · exact ⟨g + 3, .inr rfl, by rw [dot_neg3]; omega⟩
  obtain ⟨i, i', k', o', I', r', r, D', A', C'⟩ := axis hP ho e
  have p1 : dot (dir g) (dir e) = 0 ∧ dot (dir (g + 2)) (dir e) = 0 := (by decide : ∀ g e : Fin 4, e = g + 1 ∨ e = g + 3 → dot (dir g) (dir e) = 0 ∧ dot (dir (g + 2)) (dir e) = 0) g e he
  have na : nrm a = dir (g + 2) := by rw [h1, ed_nrm]
  have nb : nrm (It P a k) = dir g := by rw [h2, ed_nrm]
  have ra : rc a = s := by rw [h1, ed_rc]
  have rb : rc (It P a k) = t := by rw [h2, ed_rc]
  rw [na, nb, p1.1, p1.2, ve] at A'
  rw [na, nb] at C'
  have fr := tup_frame P a k e
  have fr' := tup_frame P (ed (stp (rc a) (e + 2) i') (e + 2)) k' e
  rw [ve] at fr; rw [A', C'] at fr'
  have ii : i = 0 ∧ i' = 0 := by
    by_contra hc
    have w1 : ∀ g e : Fin 4, |dot (dir g) (dir (e + 1))| ≤ 1 := by decide
    have x1 := abs_le.mp (w1 g e); have x2 := abs_le.mp (w1 (g + 2) e)
    have cn := cA_nonneg (optV P a k)
    rw [abs_of_nonneg cn] at fr; rw [abs_of_nonneg (by linarith)] at fr'
    refine H.no2 (t := tupOf P (ed (stp (rc a) (e + 2) i') (e + 2)) k') ⟨_, k', o', rfl⟩ ?_ ?_
    · have := le_max_left (cA (optV P a k) + 2 * ↑i + 2 * ↑i' + (1 - 0) + (1 + 0)) |dot (optV P a k) (dir (e + 1)) - dot (dir g) (dir (e + 1)) + dot (dir (g + 2)) (dir (e + 1))|
      rw [← fr'.1] at this; have a1 := ta.1; clear * - this a1 hc; omega
    · have a1 := abs_cases (dot (optV P a k) (dir (e + 1)))
      have a2 := abs_cases (dot (optV P a k) (dir (e + 1)) - dot (dir g) (dir (e + 1)) + dot (dir (g + 2)) (dir (e + 1)))
      have f1 := fr.2; have f2 := fr'.2
      clear * - a1 a2 f1 f2 x1 x2 hc
      omega
  obtain ⟨rfl, rfl⟩ := ii
  rw [stp_zero, rb] at r; rw [stp_zero, ra] at r'
  obtain ⟨a'', k'', o'', v'', D'', b'', d''⟩ := pm_mv hP ho h1 h2 he r1 r2 r r' (by rw [vg]; omega) (by rw [ve]; omega) σ hσ
  obtain ⟨c1, c2, c3⟩ := vclass (optV P a k) g e he (cA (optV P a k)) (by omega) vg ve
  have cl : cA (optV P a'' k'') = cA (optV P a k) + 1 ∧ cC (optV P a'' k'') = cA (optV P a k) - 1 := by
    rcases v'' with v | v <;> rw [v]
    · exact c1
    · exact c2
  have tb := tup_ac P a'' k''
  have Dt : (tupOf P a k).D = 0 := D0
  refine ⟨tupOf P a'' k'', ⟨a'', k'', o'', rfl⟩, by clear * - tb cl ta; omega, by clear * - tb cl ta; omega, by rw [Dt, zero_add]; exact D'', ?_, ?_⟩
  · have p := tup_par_pure P a k ho.1.pos (.inr (by rw [h2, h1]; unfold ed; rw [rdart_dir, rdart_dir]; exact (by decide : ∀ g : Fin 4, g + 3 = g + 2 + 3 + 2) g))
    unfold absV at b''; rw [← cA_add_cC, cl.1, cl.2] at b''
    have q : (tupOf P a'' k'').B = (optB P a'' k'').natAbs % 2 := rfl
    have q' : (tupOf P a k).B < 2 := Nat.mod_lt _ (by norm_num)
    rw [Dt, hd] at p
    have a1 := ta.1
    intro h; rw [h] at q; clear * - p q q' b'' a1; omega
  · have e : (tupOf P a'' k'').d - (tupOf P a k).d = optd P a'' k'' - optd P a k := rfl
    rw [e, ta.1]; rw [c3] at d''; exact d''

theorem mv_C {P : Finset Cell} (hP : Connected Adj4 P) {a : Dart} {k : ℕ} (ho : IsOuterOpt P a k) (H : NoAlt n I f P (tupOf P a k)) (h : IsC n P a k)
    (hd : (tupOf P a k).c = (tupOf P a k).a) (h0 : 0 < (tupOf P a k).a) : ∃ t, SmallMv P (tupOf P a k) t (-(tupOf P a k).D) := by
  obtain ⟨s, t, g, e, h1, h2, he, r1, r2, D0, vg0, ve0, _, od⟩ := h
  have ta := tup_ac P a k
  have he' : g = e + 1 ∨ g = e + 3 := (by decide : ∀ g e : Fin 4, e = g + 1 ∨ e = g + 3 → g = e + 1 ∨ g = e + 3) g e he
  have all : ∀ q, |dot (optV P a k) (dir q)| = cA (optV P a k) := by
    intro q
    have fr := tup_frame P a k q
    have := le_max_left |dot (optV P a k) (dir q)| |dot (optV P a k) (dir (q + 1))|
    have := le_max_right |dot (optV P a k) (dir q)| |dot (optV P a k) (dir (q + 1))|
    omega
  have vg : dot (optV P a k) (dir g) = cA (optV P a k) := by rw [← all g, abs_of_pos vg0]
  have ve : dot (optV P a k) (dir e) = cA (optV P a k) := by rw [← all e, abs_of_pos ve0]
  obtain ⟨i, i', k', o', I', r', r, D', A', C'⟩ := axis hP ho g
  have p1 : dot (dir e) (dir g) = 0 ∧ dot (dir (g + 2)) (dir g) = -1 ∧ dot (dir (g + 2)) (dir (g + 1)) = 0 ∧ |dot (dir e) (dir (g + 1))| ≤ 1 :=
    (by decide : ∀ g e : Fin 4, e = g + 1 ∨ e = g + 3 → dot (dir e) (dir g) = 0 ∧ dot (dir (g + 2)) (dir g) = -1 ∧ dot (dir (g + 2)) (dir (g + 1)) = 0 ∧ |dot (dir e) (dir (g + 1))| ≤ 1) g e he
  have na : nrm a = dir (g + 2) := by rw [h1, ed_nrm]
  have nb : nrm (It P a k) = dir e := by rw [h2, ed_nrm]
  have rb : rc (It P a k) = t := by rw [h2, ed_rc]
  rw [na, nb, p1.1, p1.2.1, vg] at A'
  rw [na, nb, p1.2.2.1] at C'
  have fr' := tup_frame P (ed (stp (rc a) (g + 2) i') (g + 2)) k' g
  rw [A', C'] at fr'
  have ii : i = 0 := by
    by_contra hc
    have x1 := abs_le.mp p1.2.2.2
    have cn := cA_nonneg (optV P a k)
    have al := all (g + 1)
    rw [abs_of_nonneg (by linarith)] at fr'
    refine H.no2 (t := tupOf P (ed (stp (rc a) (g + 2) i') (g + 2)) k') ⟨_, k', o', rfl⟩ ?_ ?_
    · have := le_max_left (cA (optV P a k) + 2 * ↑i + 2 * ↑i' + (1 - 0) + (1 + -1)) |dot (optV P a k) (dir (g + 1)) - dot (dir e) (dir (g + 1)) + 0|
      rw [← fr'.1] at this; have a1 := ta.1; clear * - this a1 hc; omega
    · have a1 := abs_cases (dot (optV P a k) (dir (g + 1)))
      have a2 := abs_cases (dot (optV P a k) (dir (g + 1)) - dot (dir e) (dir (g + 1)) + 0)
      have f2 := fr'.2; have t1 := ta.1
      clear * - a1 a2 al f2 x1 hc t1 hd
      omega
  subst ii
  rw [stp_zero, rb] at r
  obtain ⟨m, om, Im, dm⟩ := corner_mv ho h2 (ray_adj r2) (ray_adj r) he' (by rw [h1]; exact ed_ne ((by decide : ∀ g : Fin 4, g + 2 ≠ g) g))
  have v := optV_ed h1 h2; have v' := optV_ed h1 Im
  have vv : optV P a m = optV P a k + (dir g - dir e) := by rw [v, v']; abel
  obtain ⟨c1, _, c3⟩ := vclass (optV P a k) e g he' (cA (optV P a k)) (by omega) ve vg
  rw [← vv] at c1
  have opp : (It P a m).2 = a.2 + 2 := by rw [Im, h1]; unfold ed; rw [rdart_dir, rdart_dir]; exact (by decide : ∀ g : Fin 4, g + 3 = g + 2 + 3 + 2) g
  have Dm := rays_opposite P a m hP om.1 (by rw [h1]; exact r1) (by rw [Im]; exact r) opp
  have tb := tup_ac P a m
  have Dm' : (tupOf P a m).D = 0 := Dm
  refine ⟨tupOf P a m, ⟨a, m, om, rfl⟩, by clear * - tb c1 ta; omega, by clear * - tb c1 ta; omega, by rw [Dm']; ring, ?_, ?_⟩
  · have p := tup_par_pure P a m om.1.pos (.inr opp)
    have p0 := tup_par_corner P a k ho.1.pos (by
        rw [h2, h1]; unfold ed; rw [rdart_dir, rdart_dir]; exact (by decide : ∀ g e : Fin 4, e = g + 1 ∨ e = g + 3 → e + 3 = g + 2 + 3 + 1 ∨ e + 3 = g + 2 + 3 + 3) g e he)
      (by
        rw [na, nb, dot_comm (dir e), dot_comm (dir (g + 2)), (by decide : ∀ h : Fin 4, dir (h + 2) = -dir h) g]
        have : dot (optV P a k) (-dir g) = - dot (optV P a k) (dir g) := by simp [dot]; ring
        rw [this]; exact ⟨fun _ => ve0, fun _ => by omega⟩)
    have a1 := ta.1; have b1 := tb.1; have b2 := tb.2; rw [c1.1] at b1; rw [c1.2] at b2
    intro h; rw [Dm', h] at p; rw [hd] at p0; clear * - p p0 a1 b1 b2; omega
  · have ee : (tupOf P a m).d - (tupOf P a k).d = optd P a m - optd P a k := rfl
    have dd : det (optV P a k) (optV P a m) = det (optV P a k) (dir g - dir e) := by rw [vv]; simp only [det, Prod.fst_add, Prod.snd_add]; ring
    rw [ee, ta.1]; rw [dd, c3] at dm; exact dm

theorem RR_small {x x' y y' : Tup} (h1 : x.c = x.a) (h2 : y.c = y.a) (g1 : x'.a = x.a + 1) (g2 : x'.a + x'.c = 2 * x.a) (g3 : y'.a = y.a + 1) (g4 : y'.a + y'.c = 2 * y.a) :
    -(2 * (x.a : ℤ)) ≤ RR x x' y y' := by
  have g2' : (x'.a : ℤ) + x'.c = 2 * x.a := by exact_mod_cast g2
  have g4' : (y'.a : ℤ) + y'.c = 2 * y.a := by exact_mod_cast g4
  unfold RR pT; rw [g2', g4', h1, h2, g1, g3]; push_cast
  have a0 : (0 : ℤ) ≤ x.a := by positivity
  have b0 : (0 : ℤ) ≤ y.a := by positivity
  generalize (x.a : ℤ) = a at *; generalize (y.a : ℤ) = b at *
  rw [max_eq_left (a := (a + 1) * (b + b)) (by nlinarith), max_eq_right (a := a * (2 * b)) (by nlinarith), max_eq_left (a := a * (b + b)) (by nlinarith)]
  have := le_max_left ((a + 1) * (2 * b)) (2 * a * (b + 1)); have := le_max_right ((a + 1) * (2 * b)) (2 * a * (b + 1))
  nlinarith

/-- two opposite small changes -/
theorem dg_of_two (hB : Best n I f) {P Q : Finset Cell} (hP : P ∈ I) (hQ : Q ∈ I) (hne : P ≠ Q) (dP : (f P).c = (f P).a) (dQ : (f Q).c = (f Q).a)
    {t s : Tup} {δ δ' : ℤ} (hδ : δ + δ' = 0) (ht : SmallMv P (f P) t δ) (hs : SmallMv Q (f Q) s δ') : dgS I f ≤ 5 * n + 2 := by
  classical
  have s4 : ∀ F : Tup → ℤ, ∑ R ∈ ({P, Q} : Finset (Finset Cell)), (F (if R = P then t else s) - F (f R)) = (F t - F (f P)) + (F s - F (f Q)) := by
    intro F; rw [sum_pair hne]; simp [hne.symm]
  have key := hB.exch (C := {P, Q}) (by rw [insert_subset_iff, singleton_subset_iff]; exact ⟨hP, hQ⟩) (fun R => if R = P then t else s)
    (by
      intro R hR; rw [mem_insert, mem_singleton] at hR
      rcases hR with rfl | rfl
      · simp only [ite_true]; exact .inr ht.mem
      · simp only [hne.symm, ite_false]; exact .inr hs.mem)
    (by rw [s4 (fun t => t.D), ht.D, hs.D]; linarith)
    (by
      rw [s4 (fun t => (t.B : ℤ)), Int.even_iff]
      have := ht.B; have := hs.B
      have := (hB.shape hP (.inr ht.mem)).B; have := (hB.shape hQ (.inr hs.mem)).B; have := (hB.shapef hP).B; have := (hB.shapef hQ).B; omega)
  rw [s4 (fun t => gW I f t), s4 (fun t => t.d)] at key
  simp only [sum_pair hne, ite_true, hne.symm, ite_false] at key
  have r1 := RR_small dP dP ht.a ht.s ht.a ht.s; have r2 := RR_small dP dQ ht.a ht.s hs.a hs.s
  have r3 := RR_small dQ dP hs.a hs.s ht.a ht.s; have r4 := RR_small dQ dQ hs.a hs.s hs.a hs.s
  have gn : ∀ (x y : Tup), x.c = x.a → y.a = x.a + 1 → y.a + y.c = 2 * x.a → gW I f x + 2 * dgS I f ≤ gW I f y := by
    intro x y h1 h2 h3
    have h3' : (y.a : ℤ) + y.c = 2 * x.a := by exact_mod_cast h3
    rw [gW_GQ, gW_GQ, h1, h3', h2, ← two_mul]; push_cast; exact diag_gain (by positivity)
  have g1 := gn _ _ dP ht.a ht.s; have g2 := gn _ _ dQ hs.a hs.s
  have d1 := (abs_le.mp ht.d).1; have d2 := (abs_le.mp hs.d).1
  have z1 := (hB.shapef hP).size; have z2 := (hB.shapef hQ).size
  rw [dP] at z1; rw [dQ] at z2
  omega

theorem dg_small (hn : 50 ≤ n) (hB : Best n I f) : dgS I f ≤ 5 * n + 2 := by
  classical
  set S := I.filter fun P => (f P).c = (f P).a with hS
  have aS : ∀ P ∈ S, ((f P).a : ℤ) ≤ n := fun P hP => by
    obtain ⟨h1, h2⟩ := mem_filter.mp hP
    have := (hB.shapef h1).size; omega
  have byc : ∀ m : ℕ, S.card ≤ m → dgS I f ≤ m * n := by
    intro m hm
    have : ∑ P ∈ S, ((f P).a : ℤ) ≤ ∑ P ∈ S, (n : ℤ) := sum_le_sum aS
    rw [sum_const, nsmul_eq_mul] at this
    calc dgS I f ≤ _ := this
      _ ≤ _ := by gcongr
  -- the possible changes
  have mv : ∀ P ∈ I, ((f P).D = 0 ∧ ((f P).c = (f P).a → ∀ σ : ℤ, σ = 1 ∨ σ = -1 → ∃ t, SmallMv P (f P) t σ)) ∨
      (((f P).D = 1 ∨ (f P).D = -1) ∧ ((f P).c = (f P).a ∨ Sec n (f P)) ∧ ((f P).c = (f P).a → ∃ t, SmallMv P (f P) t (-(f P).D))) := by
    intro P hP
    have na := noalt_used hn hB hP
    have hc := (hB.reps.poly P hP).2
    have a0 := (opts_shape (hB.reps.poly P hP) (used hn hB hP)).2
    obtain ⟨a, k, ho, e⟩ := used hn hB hP
    rw [← e] at na a0 ⊢
    rcases classify hn hB hP ho na with h | h
    · exact .inl ⟨h.D, fun hd σ hσ => mv_E hc ho na h hd a0 σ hσ⟩
    · refine .inr ⟨h.D, ?_, fun hd => mv_C hc ho na h hd a0⟩
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := h; exact h
  by_cases h1 : S.card ≤ 1
  · have := byc 1 h1; push_cast at this; linarith
  push Not at h1
  by_cases hop : ∃ P ∈ S, ∃ Q ∈ S, P ≠ Q ∧ ∃ t s δ, SmallMv P (f P) t δ ∧ SmallMv Q (f Q) s (-δ)
  · obtain ⟨P, hP, Q, hQ, hne, t, s, δ, m1, m2⟩ := hop
    exact dg_of_two hB (mem_filter.mp hP).1 (mem_filter.mp hQ).1 hne (mem_filter.mp hP).2 (mem_filter.mp hQ).2 (add_neg_cancel δ) m1 m2
  -- all diagonal pieces have the same rotation `± 1`
  have h2 : ∀ P ∈ S, ∀ Q ∈ S, P ≠ Q → ((f P).D = 1 ∨ (f P).D = -1) ∧ (f Q).D = (f P).D := by
    intro P hP Q hQ hne
    obtain ⟨p1, p2⟩ := mem_filter.mp hP; obtain ⟨q1, q2⟩ := mem_filter.mp hQ
    have no : ∀ t s δ, SmallMv P (f P) t δ → SmallMv Q (f Q) s (-δ) → False := fun t s δ a b => hop ⟨P, hP, Q, hQ, hne, t, s, δ, a, b⟩
    rcases mv P p1 with ⟨a1, a2⟩ | ⟨a1, _, a2⟩ <;> rcases mv Q q1 with ⟨b1, b2⟩ | ⟨b1, _, b2⟩
    · obtain ⟨t, ht⟩ := a2 p2 1 (.inl rfl); obtain ⟨s, hs⟩ := b2 q2 (-1) (.inr rfl); exact (no _ _ _ ht hs).elim
    · obtain ⟨s, hs⟩ := b2 q2; obtain ⟨t, ht⟩ := a2 p2 (f Q).D b1; exact (no _ _ _ ht hs).elim
    · obtain ⟨t, ht⟩ := a2 p2; obtain ⟨s, hs⟩ := b2 q2 (f P).D a1; exact (no _ _ _ ht (by rw [neg_neg]; exact hs)).elim
    · obtain ⟨t, ht⟩ := a2 p2; obtain ⟨s, hs⟩ := b2 q2
      refine ⟨a1, ?_⟩
      by_contra hd
      exact no _ _ _ ht (by have : -(-(f P).D) = -(f Q).D := by omega
                            rw [this]; exact hs)
  obtain ⟨P0, hP0, Q0, hQ0, hne0⟩ := one_lt_card.mp h1
  have h3 : ∀ Q ∈ S, (f Q).D = (f P0).D := fun Q hQ => by
    by_cases e : Q = P0
    · rw [e]
    · exact (h2 P0 hP0 Q hQ (Ne.symm e)).2
  have h4 := (h2 P0 hP0 Q0 hQ0 hne0).1
  have t := hB.sel.rot
  rw [← sum_filter_add_sum_filter_not I (fun P => (f P).c = (f P).a), ← hS, sum_congr rfl h3, sum_const, nsmul_eq_mul] at t
  have r : |∑ P ∈ I.filter (fun P => ¬ (f P).c = (f P).a), (f P).D| ≤ 1 := by
    have e : ∑ P ∈ I.filter (fun P => ¬ (f P).c = (f P).a), |(f P).D| ≤ ∑ P ∈ secS n I f, (1 : ℤ) := by
      have hsub : ∀ P ∈ I.filter (fun P => ¬ (f P).c = (f P).a), |(f P).D| ≤ if Sec n (f P) then 1 else 0 := by
        intro P hP
        obtain ⟨p1, p2⟩ := mem_filter.mp hP
        rcases mv P p1 with ⟨a1, _⟩ | ⟨a1, a2, _⟩
        · rw [a1, abs_zero]; split_ifs <;> norm_num
        · rw [ite_eq_left (a2.resolve_left p2)]; rcases a1 with e | e <;> rw [e] <;> norm_num
      refine (sum_le_sum hsub).trans ?_
      have e2 : ∑ P ∈ I, (if Sec n (f P) then (1 : ℤ) else 0) = ∑ P ∈ secS n I f, (1 : ℤ) := by
        unfold secS; rw [sum_filter]
      rw [← e2]
      exact sum_le_sum_of_subset_of_nonneg (filter_subset (fun P => ¬ (f P).c = (f P).a) I) fun P _ _ => by by_cases h : Sec n (f P) <;> simp [h]
    rw [sum_const, nsmul_eq_mul, mul_one] at e
    have s1 : ((secS n I f).card : ℤ) ≤ 1 := by exact_mod_cast sec_le_one hn hB
    exact (abs_sum_le_sum_abs _ _).trans (e.trans s1)
  have r' := abs_le.mp r
  have : S.card ≤ 5 := by rcases h4 with e | e <;> rw [e] at t <;> omega
  have := byc 5 this; push_cast at this; linarith

/-- **Lemma 9.10 (iii)** -/
theorem deficits (hn : 50 ≤ n) (hB : Best n I f) : ∃ X, ∀ P ∈ I, P ≠ X → ∀ t ∈ Op P, gW I f t ≤ gW I f (f P) + 36 * (n : ℤ) ^ 2 := by
  have hk : kap n I f ≤ 11 * (n : ℤ) ^ 2 := by
    have a := dg_small hn hB
    have b : ((secS n I f).card : ℤ) ≤ 1 := by exact_mod_cast sec_le_one hn hB
    have hn' : (50 : ℤ) ≤ n := by exact_mod_cast hn
    unfold kap; nlinarith
  by_cases h : ∃ X ∈ I, ∃ t ∈ Op X, gW I f (f X) + 36 * (n : ℤ) ^ 2 < gW I f t
  · obtain ⟨X, hX, t, t1, t2⟩ := h
    refine ⟨X, fun P hP hne s hs => ?_⟩
    rcases two_min hn hB hP hX hne with h | h
    · have := h s hs; linarith
    · have := h t t1; linarith
  · push Not at h; exact ⟨∅, fun P hP _ => h P hP⟩

end Fences.GE

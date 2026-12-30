import Fences.Ge7

/-!
# The structure of an option without good alternatives (Lemma 9.8)

`classify`: an option such that no alternative of the piece increases the weight by `2 (2 T)`, and none with the right parity by more than `8800 n^5`, has type (E) or (C).
It is applied to the options of the selection and to the best options.
-/

namespace Fences.GE
open Finset

variable {n : ℕ} {I : Finset (Finset Cell)} {f : Finset Cell → Tup}

structure NoAlt (n : ℕ) (I : Finset (Finset Cell)) (f : Finset Cell → Tup) (P : Finset Cell) (t0 : Tup) : Prop where
  any : ∀ t ∈ Opts P, gW I f t < gW I f t0 + 2 * TT I f
  even : ∀ t ∈ Opts P, Even ((t.D - t0.D) + ((t.B : ℤ) - t0.B)) → gW I f t ≤ gW I f t0 + 8800 * (n : ℤ) ^ 5

theorem NoAlt.no2 {P : Finset Cell} {t0 t : Tup} (h : NoAlt n I f P t0) (ht : t ∈ Opts P) (h1 : t0.a + 2 ≤ t.a) (h2 : t0.a + t0.c + 2 ≤ t.a + t.c) : False := by
  have := h.any t ht
  have g := GQ_add (I := I) (f := f) (t0.a : ℤ) (t0.a + t0.c) (x := 2) (by norm_num)
  have m : GQ I f ((t0.a : ℤ) + 2) (t0.a + t0.c + 2) ≤ GQ I f t.a (t.a + t.c) := GQ_mono (by exact_mod_cast h1) (by exact_mod_cast h2)
  rw [gW_GQ, gW_GQ] at this; linarith

theorem NoAlt.no1 (hn : 50 ≤ n) (hB : Best n I f) {P : Finset Cell} {t0 t : Tup} (h : NoAlt n I f P t0) (ht : t ∈ Opts P)
    (e : Even ((t.D - t0.D) + ((t.B : ℤ) - t0.B))) (h1 : t0.a + 1 ≤ t.a) (h2 : t0.a + t0.c + 1 ≤ t.a + t.c) : False := by
  have := h.even t ht e
  have g := GQ_add (I := I) (f := f) (t0.a : ℤ) (t0.a + t0.c) (x := 1) (by norm_num)
  have m : GQ I f ((t0.a : ℤ) + 1) (t0.a + t0.c + 1) ≤ GQ I f t.a (t.a + t.c) := GQ_mono (by exact_mod_cast h1) (by exact_mod_cast h2)
  have hT := TT_big hn hB
  have n5 : (0 : ℤ) < (n : ℤ) ^ 5 := by have : 0 < n := by omega
                                        positivity
  rw [gW_GQ, gW_GQ] at this; linarith

/-- the steep pieces give a gain, if the class is not steeper -/
theorem flat_gain (hn : 50 ≤ n) (hB : Best n I f) {a s : ℤ} (hs : s * pp n ≤ a * (2 * pp n - 2)) :
    GQ I f a s + 24000 * (n : ℤ) ^ 5 ≤ GQ I f (a + 1) s := by
  obtain ⟨p1, p2, _⟩ := pp_spec hn
  have g : GQ I f a s + ∑ Q ∈ stdS n I f, (2 * pp n - 2) ≤ GQ I f (a + 1) s := by
    refine GQ_gain (by linarith) le_rfl std_sub _ fun Q hQ => ?_
    have st := (std_mem.mp hQ).2
    unfold mx; rw [st.a, st.c, ← max_add_add_right]
    exact le_max_of_le_left (max_le (by linarith) (by linarith))
  rw [sum_const, nsmul_eq_mul] at g
  have h2 : 12800 * (n : ℤ) ^ 4 * (2 * n - 2) ≤ (stdS n I f).card * (2 * pp n - 2) := mul_le_mul (many_std hn hB) (by linarith) (by omega) (by positivity)
  have : 24000 * (n : ℤ) ^ 5 ≤ 12800 * (n : ℤ) ^ 4 * (2 * n - 2) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    push_cast; rw [← sub_nonneg]; ring_nf; positivity
  linarith

theorem NoAlt.noflat (hn : 50 ≤ n) (hB : Best n I f) {P : Finset Cell} {t0 t : Tup} (h : NoAlt n I f P t0) (ht : t ∈ Opts P)
    (e : Even ((t.D - t0.D) + ((t.B : ℤ) - t0.B))) (h1 : t0.a + 1 ≤ t.a) (h2 : t0.a + t0.c ≤ t.a + t.c) : (pp n - 2) * t0.a < pp n * t0.c := by
  by_contra hc; push Not at hc
  have := h.even t ht e
  have g := flat_gain hn hB (a := t0.a) (s := t0.a + t0.c) (by linarith)
  have m : GQ I f ((t0.a : ℤ) + 1) (t0.a + t0.c) ≤ GQ I f t.a (t.a + t.c) := GQ_mono (by exact_mod_cast h1) (by exact_mod_cast h2)
  have n5 : (0 : ℤ) < (n : ℤ) ^ 5 := by have : 0 < n := by omega
                                        positivity
  rw [gW_GQ, gW_GQ] at this; linarith

/-- type (E) -/
def IsE (P : Finset Cell) (a : Dart) (k : ℕ) : Prop := ∃ s t g, a = ed s (g + 2) ∧ It P a k = ed t g ∧ RayFree P (ed s (g + 2)) ∧ RayFree P (ed t g) ∧ optD P a k = 0 ∧
  dot (optV P a k) (dir g) = cA (optV P a k)
/-- type (C) -/
def IsC (n : ℕ) (P : Finset Cell) (a : Dart) (k : ℕ) : Prop := ∃ s t g e, a = ed s (g + 2) ∧ It P a k = ed t e ∧ (e = g + 1 ∨ e = g + 3) ∧ RayFree P (ed s (g + 2)) ∧
  RayFree P (ed t e) ∧ optD P a k = (if e = g + 1 then 1 else -1) ∧ 0 < dot (optV P a k) (dir g) ∧ 0 < dot (optV P a k) (dir e) ∧
  ((tupOf P a k).c = (tupOf P a k).a ∨ Sec n (tupOf P a k)) ∧ (tupOf P a k).a % 2 = 1

/-- a boundary edge whose ray is not free: the extreme cell is at least two steps away -/
theorem extreme_far {P : Finset Cell} {c : Cell} {g : Fin 4} (hb : Bd P (ed c g)) : ∃ i, RayFree P (ed (stp c g i) g) ∧ stp c g i ∈ P ∧ (i = 0 ∨ 2 ≤ i) := by
  have hc : c ∈ P := by have := hb.1; rwa [ed_rc] at this
  obtain ⟨i, m, e⟩ := exists_extreme hc g
  refine ⟨i, ray_of_extreme (c := stp c g i) (fun j => by rw [stp_add]; exact e j) (ed_rc _ _) (ed_nd _ _), m, ?_⟩
  by_contra h
  have : i = 1 := by omega
  subst this
  have := hb.2; rw [lc_eq, ed_rc, ed_nrm] at this
  exact this (by simpa [stp] using m)

theorem dir_opp (g h : Fin 4) : (dot (dir g) (dir h) = 1 → g = h) ∧ (dot (dir g) (dir h) = -1 → g = h + 2) ∧
    (dot (dir g) (dir (h + 1)) = 1 → g = h + 1) ∧ (dot (dir g) (dir (h + 1)) = -1 → g = h + 3) := by revert g h; decide

theorem dot_neg3 (v : Vec) (h : Fin 4) : dot v (dir (h + 3)) = - dot v (dir (h + 1)) := by fin_cases h <;> simp [dot, dir]

/-! Arithmetic of the four cases (`A`, `C`: old coordinates, `a c`: old class, `a' c'`: new class) -/

theorem ar_pp {A C w w' : ℤ} {i i' a c a' c' : ℕ} (h1 : (a : ℤ) = A) (h2 : (c : ℤ) = |C|) (h3 : A + 2 * i + 2 * i' + (1 - 0) + (1 + 0) ≤ a')
    (h4 : (a' : ℤ) + c' = A + 2 * i + 2 * i' + (1 - 0) + (1 + 0) + |C - w' + w|) (hw : w = 1 ∨ w = -1) (hw' : w' = 1 ∨ w' = -1)
    (no : ¬ (a + 2 ≤ a' ∧ a + c + 2 ≤ a' + c')) : w' = -w ∧ a + 1 ≤ a' ∧ a' + c' = a + c := by
  have ae := abs_cases C; have ae' := abs_cases (C - w' + w)
  have q : a + 2 ≤ a' := by omega
  have q' : a' + c' < a + c + 2 := by by_contra h; exact no ⟨q, by omega⟩
  clear no
  rcases hw with rfl | rfl <;> rcases hw' with rfl | rfl <;> omega

theorem ar_in {A C u' w : ℤ} {i i' a c a' c' : ℕ} (h1 : (a : ℤ) = A) (h2 : (c : ℤ) = |C|) (h3 : A + 2 * i + 2 * i' + (1 - u') + (1 + 0) ≤ a')
    (h4 : (a' : ℤ) + c' = A + 2 * i + 2 * i' + (1 - u') + (1 + 0) + |C - 0 + w|) (hw : w = 1 ∨ w = -1) (hu : u' = 1 ∨ u' = -1)
    (no : ¬ (a + 2 ≤ a' ∧ a + c + 2 ≤ a' + c')) : i = 0 ∧ i' = 0 ∧ u' = 1 ∧ a + 1 ≤ a' ∧ (a' : ℤ) + c' = a + 1 + |C + w| := by
  have q : i = 0 ∧ i' = 0 ∧ u' = 1 := by
    by_contra hc
    refine no ?_
    have ae := abs_cases C; have ae' := abs_cases (C - 0 + w)
    clear no
    rcases hu with rfl | rfl <;> rcases hw with rfl | rfl <;> omega
  obtain ⟨rfl, rfl, rfl⟩ := q
  rw [sub_zero] at h4
  refine ⟨rfl, rfl, rfl, by omega, by omega⟩

theorem ar_out {A C u w' : ℤ} {i i' a c a' c' : ℕ} (h1 : (a : ℤ) = A) (h2 : (c : ℤ) = |C|) (h3 : A + 2 * i + 2 * i' + (1 - 0) + (1 + u) ≤ a')
    (h4 : (a' : ℤ) + c' = A + 2 * i + 2 * i' + (1 - 0) + (1 + u) + |C - w' + 0|) (hw : w' = 1 ∨ w' = -1) (hu : u = 1 ∨ u = -1)
    (no : ¬ (a + 2 ≤ a' ∧ a + c + 2 ≤ a' + c')) : i = 0 ∧ i' = 0 ∧ u = -1 ∧ a + 1 ≤ a' ∧ (a' : ℤ) + c' = a + 1 + |C - w'| := by
  have q : i = 0 ∧ i' = 0 ∧ u = -1 := by
    by_contra hc
    refine no ?_
    have ae := abs_cases C; have ae' := abs_cases (C - w' + 0)
    clear no
    rcases hu with rfl | rfl <;> rcases hw with rfl | rfl <;> omega
  obtain ⟨rfl, rfl, rfl⟩ := q
  rw [add_zero] at h4
  refine ⟨rfl, rfl, rfl, by omega, by omega⟩

theorem ar_par {a' c' a c : ℕ}: ∀ {C A u u' : ℤ} {i i' : ℕ}, (a : ℤ) = A → (c : ℤ) = |C| → A + 2 * i + 2 * i' + (1 - u') + (1 + u) ≤ a' → (a' : ℤ) + c' = A + 2 * i + 2 * i' + (1 - u') + (1 + u) + |C - 0 + 0| →
    (u = 1 ∨ u = -1) → (u' = 1 ∨ u' = -1) → ¬ (a + 2 ≤ a' ∧ a + c + 2 ≤ a' + c') → i = 0 ∧ i' = 0 ∧ u' = 1 ∧ u = -1 := by
  intro C A u u' i i' h1 h2 h3 h4 hu hu' no
  by_contra hc
  refine no ?_
  rw [sub_zero, add_zero] at h4
  clear no
  rcases hu with rfl | rfl <;> rcases hu' with rfl | rfl <;> omega

/-- the parity of the change is even -/
theorem pa_same {D : ℤ} {B B' s s' : ℕ} (h' : (4 : ℤ) ∣ (s' : ℤ) + 0 - 2 * B') (h : (4 : ℤ) ∣ (s : ℤ) + 2 - 2 * B) (hD : D % 2 = 1) (e : s' = s) : Even ((0 - D) + ((B' : ℤ) - B)) := by
  subst e; rw [Int.even_iff]; omega
theorem pa_diff {D : ℤ} {B B' s s' : ℕ} (h' : (4 : ℤ) ∣ (s' : ℤ) + 0 - 2 * B') (h : (4 : ℤ) ∣ (s : ℤ) - 2 * B) (hD : D % 2 = 1) (e : s' = s + 2) : Even ((0 - D) + ((B' : ℤ) - B)) := by
  subst e; rw [Int.even_iff]; push_cast at h'; omega
theorem pa_four {D : ℤ} {B B' s s' : ℕ} (h' : (4 : ℤ) ∣ (s' : ℤ) + 0 - 2 * B') (h : (4 : ℤ) ∣ (s : ℤ) + D - 2 * B) (hD : 4 ∣ D) (e : s' = s) : Even ((0 - D) + ((B' : ℤ) - B)) := by
  subst e; rw [Int.even_iff]; omega

theorem out_cases {C w : ℤ} (hw : w = 1 ∨ w = -1) (h0 : C ≠ 0) : (w * C < 0 ∧ |C + w| = |C| - 1 ∧ |C| = -(w * C)) ∨ (0 < w * C ∧ |C + w| = |C| + 1) := by
  have h := abs_cases C; have h' := abs_cases (C + w)
  rcases hw with rfl | rfl <;> omega

/-- mixed options with exactly one outward edge -/
theorem tup_par_half (P : Finset Cell) (a : Dart) (k : ℕ) (hk : 1 ≤ k) (h : (It P a k).2 = a.2 + 1 ∨ (It P a k).2 = a.2 + 3)
    (h' : ¬ (dot (nrm a) (optV P a k) < 0 ↔ 0 < dot (nrm (It P a k)) (optV P a k))) :
    (4 : ℤ) ∣ (tupOf P a k).a + (tupOf P a k).c - 2 * (tupOf P a k).B := by
  have p := (parity_mixed P a k hk h).2.2.2.2 h'
  unfold absV at p; rw [← cA_add_cC, ← (tup_ac P a k).1, ← (tup_ac P a k).2] at p
  have b : (tupOf P a k).B = (optB P a k).natAbs % 2 := rfl
  omega

theorem mixed_odd {P : Finset Cell} {a : Dart} {k : ℕ} (hk : 1 ≤ k) (h : (It P a k).2 = a.2 + 1 ∨ (It P a k).2 = a.2 + 3) :
    (tupOf P a k).a % 2 = 1 ∧ (tupOf P a k).c % 2 = 1 ∧ optD P a k % 2 = 1 := by
  have mx := parity_mixed P a k hk h
  have q1 := Int.odd_iff.mp mx.1; have q2 := Int.odd_iff.mp mx.2.1; have q3 := Int.odd_iff.mp mx.2.2.1
  clear mx h
  have t := tup_ac P a k
  have a1 := abs_cases (optV P a k).1; have a2 := abs_cases (optV P a k).2
  have : cA (optV P a k) % 2 = 1 ∧ cC (optV P a k) % 2 = 1 := by unfold cA cC; omega
  omega

theorem pure_even {P : Finset Cell} {a : Dart} {k : ℕ} (hk : 1 ≤ k) (h : (It P a k).2 = a.2 + 2) : (tupOf P a k).a % 2 = 0 ∧ 4 ∣ optD P a k := by
  have mx := parity_pure P a k hk (.inr h)
  refine ⟨?_, mx.2.2.2.1.mpr h⟩
  have q1 := Int.even_iff.mp mx.1; have q2 := Int.even_iff.mp mx.2.1
  clear mx h
  have t := (tup_ac P a k).1
  have a1 := abs_cases (optV P a k).1; have a2 := abs_cases (optV P a k).2
  have : cA (optV P a k) % 2 = 0 := by unfold cA; omega
  omega

/-- moving an edge to the extreme position in its own direction gives a class that is larger by 2 -/
theorem ar_far {A C z : ℤ} {j a c a' c' : ℕ} (h1 : (a : ℤ) = A) (h2 : (c : ℤ) = |C|) (h3 : a ≤ c + 2) (hj : 2 ≤ j) (s0 : (a : ℤ) + c = |C| + |z|)
    (h4 : (a' : ℤ) = max (|C| + 2 * j) |z|) (h5 : (a' : ℤ) + c' = |C| + 2 * j + |z|) : a + 2 ≤ a' ∧ a + c + 2 ≤ a' + c' := by
  have := le_max_left (|C| + 2 * (j : ℤ)) |z|; omega

set_option maxHeartbeats 1000000 in
/-- **Lemma 9.8** -/
theorem classify (hn : 50 ≤ n) (hB : Best n I f) {P : Finset Cell} (hP : P ∈ I) {a : Dart} {k : ℕ} (ho : IsOuterOpt P a k) (H : NoAlt n I f P (tupOf P a k)) :
    IsE P a k ∨ IsC n P a k := by
  have hc := (hB.reps.poly P hP).2
  have hO : tupOf P a k ∈ Opts P := ⟨a, k, ho, rfl⟩
  obtain ⟨sh, a0⟩ := opts_shape (hB.reps.poly P hP) hO
  have ea := ed_eq a; have eb := ed_eq (It P a k)
  -- the frame
  obtain ⟨h, h1, h2⟩ : ∃ h, dot (optV P a k) (dir h) = cA (optV P a k) ∧
      ((tupOf P a k).c = (tupOf P a k).a → dot (nrm a) (dir h) = 0 → dot (nrm (It P a k)) (dir h) ≠ 0) := by
    obtain ⟨h, h1⟩ := exists_frame (optV P a k)
    by_cases h2 : (tupOf P a k).c = (tupOf P a k).a → dot (nrm a) (dir h) = 0 → dot (nrm (It P a k)) (dir h) ≠ 0
    · exact ⟨h, h1, h2⟩
    push Not at h2
    obtain ⟨u1, u2, u3⟩ := h2
    have fr := tup_frame P a k h
    have t1 := (tup_ac P a k).1
    rw [h1, abs_of_nonneg (cA_nonneg _), ← t1] at fr
    have c1 := dir_cases (a.2 + 1) h
    unfold nrm at u2 u3 ⊢
    have ne1 : ∀ g h : Fin 4, dot (dir g) (dir h) = 0 → dot (dir g) (dir (h + 1)) ≠ 0 ∧ dot (dir g) (dir (h + 3)) ≠ 0 := by decide
    rcases abs_cases (dot (optV P a k) (dir (h + 1))) with q | q
    · exact ⟨h + 1, by omega, fun _ x => absurd x (ne1 _ _ u2).1⟩
    · exact ⟨h + 3, by rw [dot_neg3]; omega, fun _ x => absurd x (ne1 _ _ u2).2⟩
  obtain ⟨i, i', k', o', I', r', r, D', A', C'⟩ := axis hc ho h
  have f1 := (tup_frame P a k h).2
  have f2 := tup_frame P (ed (stp (rc a) (h + 2) i') (h + 2)) k' h
  have t1 := (tup_ac P a k).1
  have hO' : tupOf P (ed (stp (rc a) (h + 2) i') (h + 2)) k' ∈ Opts P := ⟨_, k', o', rfl⟩
  have par' := tup_par_pure P _ k' o'.1.pos (.inr (by rw [I']; unfold ed; rw [rdart_dir, rdart_dir]; exact (by decide : ∀ g : Fin 4, g + 3 = g + 2 + 3 + 2) h))
  have D0 : (tupOf P (ed (stp (rc a) (h + 2) i') (h + 2)) k').D = 0 := D'
  have Dt : (tupOf P a k).D = optD P a k := rfl
  rw [D0, ← Nat.cast_add] at par'
  rw [A', C'] at f2
  have nea : nrm a = dir (a.2 + 1) := rfl
  have neb : nrm (It P a k) = dir ((It P a k).2 + 1) := rfl
  have c1 := dir_cases (a.2 + 1) h; have c2 := dir_cases ((It P a k).2 + 1) h
  have o1 := dir_opp (a.2 + 1) h; have o2 := dir_opp ((It P a k).2 + 1) h
  rw [← nea] at c1 o1; rw [← neb] at c2 o2
  clear D' A' C'
  generalize tupOf P (ed (stp (rc a) (h + 2) i') (h + 2)) k' = t' at *
  have aA : ((tupOf P a k).a : ℤ) = dot (optV P a k) (dir h) := by rw [t1, h1]
  have A0 : 0 < dot (optV P a k) (dir h) := by rw [← aA]; exact_mod_cast a0
  rw [abs_of_pos A0, ← aA] at f1
  have aC : ((tupOf P a k).c : ℤ) = |dot (optV P a k) (dir (h + 1))| := add_left_cancel f1
  have b1 : -1 ≤ dot (nrm a) (dir h) := by rcases c1 with ⟨e, _⟩ | ⟨e | e, _⟩ <;> rw [e] <;> norm_num
  have b2 : dot (nrm (It P a k)) (dir h) ≤ 1 := by rcases c2 with ⟨e, _⟩ | ⟨e | e, _⟩ <;> rw [e] <;> norm_num
  have absA' : 0 ≤ dot (optV P a k) (dir h) + 2 * (i : ℤ) + 2 * (i' : ℤ) + (1 - dot (nrm (It P a k)) (dir h)) + (1 + dot (nrm a) (dir h)) := by
    have : (0 : ℤ) ≤ i := by positivity
    have : (0 : ℤ) ≤ i' := by positivity
    linarith
  rw [abs_of_nonneg absA'] at f2
  have ta : dot (optV P a k) (dir h) + 2 * (i : ℤ) + 2 * (i' : ℤ) + (1 - dot (nrm (It P a k)) (dir h)) + (1 + dot (nrm a) (dir h)) ≤ t'.a := by rw [f2.1]; exact le_max_left _ _
  have ts := f2.2
  clear f2 f1 absA' b1 b2
  have no2 : ¬ ((tupOf P a k).a + 2 ≤ t'.a ∧ (tupOf P a k).a + (tupOf P a k).c + 2 ≤ t'.a + t'.c) := fun hh => H.no2 hO' hh.1 hh.2
  have cS : ∀ t : Tup, ((t.a + t.c : ℕ) : ℤ) = t.a + t.c := fun t => Nat.cast_add _ _
  rcases c1 with ⟨u0, wv⟩ | ⟨uv, w0⟩ <;> rcases c2 with ⟨u0', wv'⟩ | ⟨uv', w0'⟩
  · -- both edges perpendicular to the frame
    exfalso
    have hca : (tupOf P a k).c ≠ (tupOf P a k).a := fun e => h2 e u0 u0'
    rw [u0, u0'] at ta ts
    obtain ⟨ww, z1, z2⟩ := ar_pp aA aC ta ts wv wv' no2
    have opp : (It P a k).2 = a.2 + 2 := by
      have F : ∀ x y h : Fin 4, dot (dir (y + 1)) (dir (h + 1)) = -dot (dir (x + 1)) (dir (h + 1)) → dot (dir (x + 1)) (dir h) = 0 → dot (dir (y + 1)) (dir h) = 0 → y = x + 2 := by decide
      exact F a.2 (It P a k).2 h (by rw [← nea, ← neb]; exact ww) (by rw [← nea]; exact u0) (by rw [← neb]; exact u0')
    obtain ⟨ev, d4⟩ := pure_even ho.1.pos opp
    have p0 := tup_par_pure P a k ho.1.pos (.inr opp)
    rw [Dt, ← Nat.cast_add] at p0
    have fl := H.noflat hn hB hO' (by rw [D0, Dt]; exact pa_four par' p0 d4 z2) z1 z2.ge
    rcases class_cases hn sh fl with e | e
    · exact hca e
    · have e1 := e.1; have := (pp_spec hn).2.2.2.2; clear * - e1 this ev; omega
  · -- in perpendicular, out parallel
    right
    rw [u0] at ta ts; rw [w0'] at ts
    obtain ⟨i0, i0', u1, z1, z2⟩ := ar_in aA aC ta ts wv uv' no2
    have mxd : (It P a k).2 = a.2 + 1 ∨ (It P a k).2 = a.2 + 3 := by
      have F : ∀ x y h : Fin 4, dot (dir (x + 1)) (dir h) = 0 → dot (dir (y + 1)) (dir h) = 1 → y = x + 1 ∨ y = x + 3 := by decide
      exact F a.2 (It P a k).2 h (by rw [← nea]; exact u0) (by rw [← neb]; exact u1)
    obtain ⟨od, od', dO⟩ := mixed_odd ho.1.pos mxd
    have s1 : dot (nrm (It P a k)) (optV P a k) = dot (optV P a k) (dir h) := by
      rw [dot_comm]; have := o2.1 u1; rw [neb, this]
    have s2 : dot (nrm a) (optV P a k) = dot (nrm a) (dir (h + 1)) * dot (optV P a k) (dir (h + 1)) := by
      rcases wv with e | e
      · have q := o1.2.2.1 e; rw [e, one_mul, dot_comm, nea, q]
      · have q := o1.2.2.2 e; rw [e, dot_comm, nea, q, dot_neg3]; ring
    have C0 : dot (optV P a k) (dir (h + 1)) ≠ 0 := by intro e; rw [e, abs_zero] at aC; clear * - aC od'; omega
    rcases out_cases wv C0 with ⟨out, cc, cw⟩ | ⟨out, cc⟩
    swap
    · exfalso
      have pq := tup_par_half P a k ho.1.pos mxd (by rw [s1, s2]; intro hh; exact absurd (hh.mpr A0) (not_lt.mpr out.le))
      rw [← Nat.cast_add] at pq
      have z3 : t'.a + t'.c = (tupOf P a k).a + (tupOf P a k).c + 2 := by rw [cc, ← aC] at z2; clear * - z2; omega
      exact H.no1 hn hB hO' (by rw [D0, Dt]; exact pa_diff par' pq dO z3) z1 (by clear * - z3; omega)
    have pq := tup_par_corner P a k ho.1.pos mxd (by rw [s1, s2]; exact ⟨fun _ => A0, fun _ => out⟩)
    rw [← Nat.cast_add] at pq
    have z3 : t'.a + t'.c = (tupOf P a k).a + (tupOf P a k).c := by rw [cc, ← aC] at z2; clear * - z2; omega
    have fl := class_cases hn sh (H.noflat hn hB hO' (by rw [D0, Dt]; exact pa_same par' pq dO z3) z1 z3.ge)
    have near : (tupOf P a k).a ≤ (tupOf P a k).c + 2 := by
      rcases fl with e | e
      · clear * - e; omega
      · have e1 := e.1; have e2 := e.2; clear * - e1 e2; omega
    -- the incoming edge is extreme
    rw [i0] at r; rw [i0'] at r'
    rw [stp_zero] at r
    have hb : It P a k = ed (rc (It P a k)) h := by conv_lhs => rw [← eb, o2.1 u1]
    obtain ⟨g, hg, hg', wg⟩ : ∃ g, a = ed (rc a) (g + 2) ∧ (h = g + 1 ∨ h = g + 3) ∧ dot (optV P a k) (dir g) = |dot (optV P a k) (dir (h + 1))| := by
      rcases wv with e | e
      · refine ⟨h + 3, ?_, .inl ((by decide : ∀ h : Fin 4, h = h + 3 + 1) h), ?_⟩
        · conv_lhs => rw [← ea, o1.2.2.1 e]
          rw [(by decide : ∀ h : Fin 4, h + 3 + 2 = h + 1) h]
        · rw [dot_neg3, cw, e]; ring
      · refine ⟨h + 1, ?_, .inr ((by decide : ∀ h : Fin 4, h = h + 1 + 3) h), ?_⟩
        · conv_lhs => rw [← ea, o1.2.2.2 e]
          rw [(by decide : ∀ h : Fin 4, h + 1 + 2 = h + 3) h]
        · rw [cw, e]; ring
    obtain ⟨j, rj, mj, hj⟩ := extreme_far (P := P) (c := rc a) (g := g + 2) (by rw [← hg]; exact ho.1.bd)
    have j0 : j = 0 := by
      rcases hj with hj | hj
      · exact hj
      exfalso
      obtain ⟨m, om, Im⟩ := outer_opt_exists hc (rj.outer (by rw [ed_rc]; exact mj)) (r.outer (by rw [ed_rc]; exact (ho.1.bd.It k).1))
        (ed_ne ((by decide : ∀ g h : Fin 4, h = g + 1 ∨ h = g + 3 → g + 2 ≠ h) g h hg'))
      have v1 := optV_ed hg hb; have v2 := optV_ed (s := stp (rc a) (g + 2) j) rfl Im
      have fg := tup_frame P a k g; have fm := tup_frame P (ed (stp (rc a) (g + 2) j) (g + 2)) m g
      have dd := dir_dot g
      have x1 : dot (optV P (ed (stp (rc a) (g + 2) j) (g + 2)) m) (dir g) = dot (optV P a k) (dir g) + 2 * j := by
        rw [v1, v2]; simp only [dot_sub, dot_add, ce_stp, dd.2.2.2.2.1]; ring
      have x2 : dot (optV P (ed (stp (rc a) (g + 2) j) (g + 2)) m) (dir (g + 1)) = dot (optV P a k) (dir (g + 1)) := by
        rw [v1, v2]; simp only [dot_sub, dot_add, ce_stp, dd.2.2.2.2.2.1]; ring
      rw [x1, x2] at fm
      rw [wg] at fg fm
      rw [abs_of_nonneg (by positivity)] at fm; rw [abs_abs] at fg
      have far := ar_far aA aC near hj fg.2 fm.1 fm.2
      exact H.no2 (t := tupOf P (ed (stp (rc a) (g + 2) j) (g + 2)) m) ⟨_, m, om, rfl⟩ far.1 far.2
    subst j0; rw [stp_zero] at rj
    refine ⟨rc a, rc (It P a k), g, h, hg, hb, hg', rj, r, ?_, by rw [wg]; exact abs_pos.mpr C0, A0, fl, od⟩
    refine corner_D hc ho hg hb hg' rj r ?_
    have v1 := optV_ed hg hb
    have : dot (optV P a k) (dir g) = 2 * dot (rc (It P a k) - rc a) (dir g) + 1 := by
      have e0 : dot (dir h) (dir g) = 0 := (by decide : ∀ g h : Fin 4, h = g + 1 ∨ h = g + 3 → dot (dir h) (dir g) = 0) g h hg'
      rw [v1, show ce (rc (It P a k)) + dir h - (ce (rc a) + dir (g + 2)) = (ce (rc (It P a k)) - ce (rc a)) + (dir h - dir (g + 2)) by abel, dot_add, ce_dot_sub, dot_sub (dir h), e0,
        (dir_dot g).2.2.2.2.1]; ring
    have C1 := abs_pos.mpr C0; rw [wg] at this; clear * - this C1; omega
  · -- in parallel, out perpendicular
    right
    rw [u0'] at ta ts; rw [w0] at ts
    obtain ⟨i0, i0', u1, z1, z2⟩ := ar_out aA aC ta ts wv' uv no2
    have mxd : (It P a k).2 = a.2 + 1 ∨ (It P a k).2 = a.2 + 3 := by
      have F : ∀ x y h : Fin 4, dot (dir (x + 1)) (dir h) = -1 → dot (dir (y + 1)) (dir h) = 0 → y = x + 1 ∨ y = x + 3 := by decide
      exact F a.2 (It P a k).2 h (by rw [← nea]; exact u1) (by rw [← neb]; exact u0')
    obtain ⟨od, od', dO⟩ := mixed_odd ho.1.pos mxd
    have s1 : dot (nrm a) (optV P a k) = -dot (optV P a k) (dir h) := by
      have q := o1.2.1 u1
      rw [nea, q, (by decide : ∀ h : Fin 4, dir (h + 2) = -dir h) h]; simp [dot]; ring
    have s2 : dot (nrm (It P a k)) (optV P a k) = dot (nrm (It P a k)) (dir (h + 1)) * dot (optV P a k) (dir (h + 1)) := by
      rcases wv' with e | e
      · have q := o2.2.2.1 e; rw [e, one_mul, dot_comm, neb, q]
      · have q := o2.2.2.2 e; rw [e, dot_comm, neb, q, dot_neg3]; ring
    have C0 : dot (optV P a k) (dir (h + 1)) ≠ 0 := by intro e; rw [e, abs_zero] at aC; clear * - aC od'; omega
    have wn : -dot (nrm (It P a k)) (dir (h + 1)) = 1 ∨ -dot (nrm (It P a k)) (dir (h + 1)) = -1 := by rcases wv' with e | e <;> rw [e] <;> norm_num
    rw [sub_eq_add_neg] at z2
    have A1 : -dot (optV P a k) (dir h) < 0 := neg_lt_zero.mpr A0
    rcases out_cases wn C0 with ⟨out, cc, cw⟩ | ⟨out, cc⟩
    swap
    · exfalso
      have pq := tup_par_half P a k ho.1.pos mxd (by rw [s1, s2]; intro hh; have := hh.mp A1; linarith)
      rw [← Nat.cast_add] at pq
      have z3 : t'.a + t'.c = (tupOf P a k).a + (tupOf P a k).c + 2 := by rw [cc, ← aC] at z2; clear * - z2; omega
      exact H.no1 hn hB hO' (by rw [D0, Dt]; exact pa_diff par' pq dO z3) z1 (by clear * - z3; omega)
    have pq := tup_par_corner P a k ho.1.pos mxd (by rw [s1, s2]; exact ⟨fun _ => by linarith, fun _ => A1⟩)
    rw [← Nat.cast_add] at pq
    have z3 : t'.a + t'.c = (tupOf P a k).a + (tupOf P a k).c := by rw [cc, ← aC] at z2; clear * - z2; omega
    have fl := class_cases hn sh (H.noflat hn hB hO' (by rw [D0, Dt]; exact pa_same par' pq dO z3) z1 z3.ge)
    have near : (tupOf P a k).a ≤ (tupOf P a k).c + 2 := by
      rcases fl with e | e
      · clear * - e; omega
      · have e1 := e.1; have e2 := e.2; clear * - e1 e2; omega
    rw [i0] at r; rw [i0'] at r'
    rw [stp_zero] at r'
    have hg : a = ed (rc a) (h + 2) := by conv_lhs => rw [← ea, o1.2.1 u1]
    obtain ⟨e, hb, he, we⟩ : ∃ e, It P a k = ed (rc (It P a k)) e ∧ (e = h + 1 ∨ e = h + 3) ∧ dot (optV P a k) (dir e) = |dot (optV P a k) (dir (h + 1))| := by
      rcases wv' with e | e
      · refine ⟨h + 1, by conv_lhs => rw [← eb, o2.2.2.1 e], .inl rfl, ?_⟩
        rw [cw, e]; ring
      · refine ⟨h + 3, by conv_lhs => rw [← eb, o2.2.2.2 e], .inr rfl, ?_⟩
        rw [dot_neg3, cw, e]; ring
    obtain ⟨j, rj, mj, hj⟩ := extreme_far (P := P) (c := rc (It P a k)) (g := e) (by rw [← hb]; exact ho.1.bd.It k)
    have j0 : j = 0 := by
      rcases hj with hj | hj
      · exact hj
      exfalso
      obtain ⟨m, om, Im⟩ := outer_opt_exists hc (r'.outer (by rw [ed_rc]; exact ho.1.bd.1)) (rj.outer (by rw [ed_rc]; exact mj))
        (ed_ne ((by decide : ∀ g h : Fin 4, h = g + 1 ∨ h = g + 3 → g + 2 ≠ h) h e he))
      have v1 := optV_ed hg hb; have v2 := optV_ed (s := rc a) rfl Im
      have fg := tup_frame P a k e; have fm := tup_frame P (ed (rc a) (h + 2)) m e
      have dd := dir_dot e
      have x1 : dot (optV P (ed (rc a) (h + 2)) m) (dir e) = dot (optV P a k) (dir e) + 2 * j := by
        rw [v1, v2]; simp only [dot_sub, dot_add, ce_stp, dd.1]; ring
      have x2 : dot (optV P (ed (rc a) (h + 2)) m) (dir (e + 1)) = dot (optV P a k) (dir (e + 1)) := by
        rw [v1, v2]; simp only [dot_sub, dot_add, ce_stp, dd.2.2.1]; ring
      rw [x1, x2] at fm
      rw [we] at fg fm
      rw [abs_of_nonneg (by positivity)] at fm; rw [abs_abs] at fg
      have far := ar_far aA aC near hj fg.2 fm.1 fm.2
      exact H.no2 (t := tupOf P (ed (rc a) (h + 2)) m) ⟨_, m, om, rfl⟩ far.1 far.2
    subst j0; rw [stp_zero] at rj
    refine ⟨rc a, rc (It P a k), h, e, hg, hb, he, r', rj, ?_, A0, by rw [we]; exact abs_pos.mpr C0, fl, od⟩
    refine corner_D hc ho hg hb he r' rj ?_
    have v1 := optV_ed hg hb
    have : dot (optV P a k) (dir h) = 2 * dot (rc (It P a k) - rc a) (dir h) + 1 := by
      have e0 : dot (dir e) (dir h) = 0 := (by decide : ∀ g h : Fin 4, h = g + 1 ∨ h = g + 3 → dot (dir h) (dir g) = 0) h e he
      rw [v1, show ce (rc (It P a k)) + dir e - (ce (rc a) + dir (h + 2)) = (ce (rc (It P a k)) - ce (rc a)) + (dir e - dir (h + 2)) by abel, dot_add, ce_dot_sub, dot_sub (dir e), e0,
        (dir_dot h).2.2.2.2.1]; ring
    clear * - this A0; omega
  · -- both parallel
    left
    rw [w0, w0'] at ts
    obtain ⟨i0, i0', u1, u2⟩ := ar_par aA aC ta ts uv uv' no2
    rw [i0] at r; rw [i0'] at r'
    rw [stp_zero] at r r'
    have hg : a = ed (rc a) (h + 2) := by conv_lhs => rw [← ea, o1.2.1 u2]
    have hb : It P a k = ed (rc (It P a k)) h := by conv_lhs => rw [← eb, o2.1 u1]
    refine ⟨rc a, rc (It P a k), h, hg, hb, r', r, ?_, h1⟩
    refine rays_opposite P a k hc ho.1 (by rw [hg]; exact r') (by rw [hb]; exact r) ?_
    have q1 : (It P a k).2 + 1 = h := o2.1 u1
    have q2 : a.2 + 1 = h + 2 := o1.2.1 u2
    exact (by decide : ∀ x y h : Fin 4, y + 1 = h → x + 1 = h + 2 → y = x + 2) _ _ _ q1 q2

end Fences.GE

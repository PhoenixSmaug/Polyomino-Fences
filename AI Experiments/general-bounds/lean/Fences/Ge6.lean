import Fences.Ge5

/-!
# Most steep pieces are in standard use; diagonal and second classes (Lemmas 9.5, 9.6)

`pp n = 2 α`; the steep class is `(pp n, pp n - 2)`, the second class (only for even `n`) `(pp n + 1, pp n - 1)`.
-/

set_option linter.unusedVariables false

namespace Fences.GE
open Finset

def pp (n : ℕ) : ℤ := 2 * ((n + 1) / 2 : ℕ)
theorem pp_spec {n : ℕ} (hn : 50 ≤ n) : (n : ℤ) ≤ pp n ∧ pp n ≤ n + 1 ∧ Even (pp n) ∧ 2 * (((n - 1) / 2 : ℕ) : ℤ) = pp n - 2 ∧ pp n % 2 = 0 := by
  unfold pp; refine ⟨by omega, by omega, even_two_mul _, by omega, by omega⟩

/-- one term of the weight, `s = a + c` -/
def mx (a s : ℤ) (t : Tup) : ℤ := max (a * (t.a + t.c)) (s * t.a)
/-- the weight of the class `(a, s - a)` -/
def GQ (I : Finset (Finset Cell)) (f : Finset Cell → Tup) (a s : ℤ) : ℤ := ∑ Q ∈ I, mx a s (f Q)
/-- `2 T` -/
def TT (I : Finset (Finset Cell)) (f : Finset Cell → Tup) : ℤ := ∑ Q ∈ I, ((f Q).a : ℤ)

variable {n : ℕ} {I : Finset (Finset Cell)} {f : Finset Cell → Tup}

theorem gW_GQ (t : Tup) : gW I f t = GQ I f t.a (t.a + t.c) := rfl

theorem mx_mono {a s a' s' : ℤ} (h1 : a ≤ a') (h2 : s ≤ s') (t : Tup) : mx a s t ≤ mx a' s' t :=
  max_le_max (mul_le_mul_of_nonneg_right h1 (by positivity)) (mul_le_mul_of_nonneg_right h2 (by positivity))

theorem GQ_mono {a s a' s' : ℤ} (h1 : a ≤ a') (h2 : s ≤ s') : GQ I f a s ≤ GQ I f a' s' := sum_le_sum fun _ _ => mx_mono h1 h2 _

/-- gains of a subset -/
theorem GQ_gain {a s a' s' : ℤ} (h1 : a ≤ a') (h2 : s ≤ s') {S : Finset (Finset Cell)} (hS : S ⊆ I) (w : Finset Cell → ℤ)
    (h : ∀ Q ∈ S, mx a s (f Q) + w Q ≤ mx a' s' (f Q)) : GQ I f a s + ∑ Q ∈ S, w Q ≤ GQ I f a' s' := by
  have e : ∑ Q ∈ S, w Q ≤ ∑ Q ∈ I, (mx a' s' (f Q) - mx a s (f Q)) :=
    (sum_le_sum fun Q hQ => by have := h Q hQ; linarith).trans
      (sum_le_sum_of_subset_of_nonneg (f := fun Q => mx a' s' (f Q) - mx a s (f Q)) hS fun Q _ _ => sub_nonneg.mpr (mx_mono h1 h2 _))
  rw [sum_sub_distrib] at e
  unfold GQ; linarith

theorem GQ_add (a s : ℤ) {x : ℤ} (hx : 0 ≤ x) : GQ I f a s + x * TT I f ≤ GQ I f (a + x) (s + x) := by
  unfold TT; rw [mul_sum]
  refine GQ_gain (by linarith) (by linarith) (Subset.refl _) _ fun Q _ => ?_
  unfold mx; rw [← max_add_add_right]
  refine max_le_max ?_ (by ring_nf; rfl)
  have : (0 : ℤ) ≤ x * (f Q).c := by positivity
  nlinarith

theorem TT_nonneg : 0 ≤ TT I f := sum_nonneg fun _ _ => by positivity

theorem GQ_ge {a s : ℤ} (h : 0 ≤ a) (hs : a ≤ s) : a * TT I f ≤ GQ I f a s := by
  have := GQ_add (I := I) (f := f) 0 (s - a) h
  have h0 : 0 ≤ GQ I f 0 (s - a) := sum_nonneg fun Q _ => le_max_of_le_left (by simp)
  rw [zero_add, sub_add_cancel] at this; linarith

/-! ### An option with a larger first coordinate -/

theorem tup_frame (P : Finset Cell) (a : Dart) (k : ℕ) (h : Fin 4) :
    ((tupOf P a k).a : ℤ) = max |dot (optV P a k) (dir h)| |dot (optV P a k) (dir (h + 1))| ∧
    ((tupOf P a k).a : ℤ) + (tupOf P a k).c = |dot (optV P a k) (dir h)| + |dot (optV P a k) (dir (h + 1))| := by
  obtain ⟨h1, h2, h3⟩ := frame_cls (optV P a k) h
  rw [(tup_ac P a k).1, (tup_ac P a k).2]
  exact ⟨h1, by rw [cA_add_cC, h3]⟩

theorem dir_cases (g h : Fin 4) : (dot (dir g) (dir h) = 0 ∧ (dot (dir g) (dir (h + 1)) = 1 ∨ dot (dir g) (dir (h + 1)) = -1)) ∨
    ((dot (dir g) (dir h) = 1 ∨ dot (dir g) (dir h) = -1) ∧ dot (dir g) (dir (h + 1)) = 0) := by
  revert g h; decide

/-- a diagonal or a mixed option can be improved -/
theorem improve {P : Finset Cell} (hP : Connected Adj4 P) {t : Tup} (ht : t ∈ Opts P) (h0 : 0 < t.a) (h : t.c = t.a ∨ t.a % 2 = 1) :
    ∃ t' ∈ Opts P, t.a + 1 ≤ t'.a ∧ t.a + t.c ≤ t'.a + t'.c := by
  obtain ⟨a, k, ho, rfl⟩ := ht
  -- a frame in which one of the normals is perpendicular to the direction of the larger coordinate
  have key : ∃ h, dot (optV P a k) (dir h) = cA (optV P a k) ∧ (dot (nrm a) (dir h) = 0 ∨ dot (nrm (It P a k)) (dir h) = 0) := by
    rcases h with h | h
    · have e : |(optV P a k).1| = cA (optV P a k) ∧ |(optV P a k).2| = cA (optV P a k) := by
        have h1 := tup_ac P a k; have h2 := cA_add_cC (optV P a k)
        have h3 : |(optV P a k).1| ≤ cA (optV P a k) := le_max_left _ _
        have h4 : |(optV P a k).2| ≤ cA (optV P a k) := le_max_right _ _
        omega
      obtain ⟨e1, e2⟩ := e
      unfold nrm; generalize a.2 + 1 = g
      rw [abs_eq_max_neg] at e1 e2
      have : (g = 0 ∨ g = 2) ∨ (g = 1 ∨ g = 3) := by revert g; decide
      rcases this with hg | hg
      · rcases max_choice (optV P a k).2 (-(optV P a k).2) with c | c
        · exact ⟨1, by rw [← e2, c]; simp [dot, dir], .inl (by rcases hg with rfl | rfl <;> decide)⟩
        · exact ⟨3, by rw [← e2, c]; simp [dot, dir], .inl (by rcases hg with rfl | rfl <;> decide)⟩
      · rcases max_choice (optV P a k).1 (-(optV P a k).1) with c | c
        · exact ⟨0, by rw [← e1, c]; simp [dot, dir], .inl (by rcases hg with rfl | rfl <;> decide)⟩
        · exact ⟨2, by rw [← e1, c]; simp [dot, dir], .inl (by rcases hg with rfl | rfl <;> decide)⟩
    · obtain ⟨g, hg⟩ := exists_frame (optV P a k)
      refine ⟨g, hg, ?_⟩
      have od : Odd (cA (optV P a k)) := by rw [← (tup_ac P a k).1, Int.odd_iff]; omega
      rw [← hg, optV_nrm] at od
      unfold nrm at *
      rcases dir_cases (a.2 + 1) g with h1 | h1
      · exact .inl h1.1
      rcases dir_cases ((It P a k).2 + 1) g with h2 | h2
      · exact .inr h2.1
      exfalso
      simp only [dot_sub, dot_add] at od
      rw [Int.odd_iff] at od
      generalize dot (dir (a.2 + 1)) (dir g) = u at *; generalize dot (dir ((It P a k).2 + 1)) (dir g) = u' at *
      have e : dot (ce (rc (It P a k))) (dir g) % 2 = dot (ce (rc a)) (dir g) % 2 := by
        generalize rc a = c; generalize rc (It P a k) = d; clear * -
        fin_cases g <;> simp [dot, dir, ce]
      omega
  obtain ⟨g, h1, h2⟩ := key
  obtain ⟨i, i', k', o', _, _, _, _, A', C'⟩ := axis hP ho g
  refine ⟨_, ⟨_, k', o', rfl⟩, ?_⟩
  have f1 := tup_frame P a k g
  have f2 := tup_frame P (ed (stp (rc a) (g + 2) i') (g + 2)) k' g
  unfold nrm at *
  have c1 := dir_cases (a.2 + 1) g; have c2 := dir_cases ((It P a k).2 + 1) g
  have a0 := (tup_ac P a k).1
  rw [← h1] at a0
  generalize dot (dir (a.2 + 1)) (dir g) = u at *; generalize dot (dir ((It P a k).2 + 1)) (dir g) = u' at *
  generalize dot (dir (a.2 + 1)) (dir (g + 1)) = w at *; generalize dot (dir ((It P a k).2 + 1)) (dir (g + 1)) = w' at *
  generalize dot (optV P a k) (dir g) = A at *; generalize dot (optV P a k) (dir (g + 1)) = C at *
  rw [A', C'] at f2
  have e1 : A + 1 ≤ |A + 2 * i + 2 * i' + (1 - u') + (1 + u)| ∧ |A| + |C| ≤ |A + 2 * i + 2 * i' + (1 - u') + (1 + u)| + |C - w' + w| := by
    clear f1 f2 A' C' h1 o'
    have a1 : |A| = A := abs_of_nonneg (by omega)
    have a2 : |A + 2 * i + 2 * i' + (1 - u') + (1 + u)| = A + 2 * i + 2 * i' + (1 - u') + (1 + u) := abs_of_nonneg (by omega)
    have a3 := abs_cases C; have a4 := abs_cases (C - w' + w)
    rw [a1, a2]; omega
  have m := le_max_left |A + 2 * i + 2 * i' + (1 - u') + (1 + u)| |C - w' + w|
  omega

/-! ### Classes -/

/-- the second class -/
def Sec (n : ℕ) (t : Tup) : Prop := (t.a : ℤ) = pp n + 1 ∧ (t.c : ℤ) = pp n - 1

theorem class_cases (hn : 50 ≤ n) {t : Tup} (ht : Shape n t) (h : (pp n - 2) * t.a < pp n * t.c) : t.c = t.a ∨ Sec n t := by
  obtain ⟨p1, p2, p3, p4, p5⟩ := pp_spec hn
  unfold Sec
  generalize pp n = p at *
  have a1 := ht.ca; have a2 := ht.size; have a3 := ht.par
  by_cases e : t.c = t.a
  · exact .inl e
  right
  obtain ⟨j, hj⟩ : ∃ j : ℕ, t.a = t.c + 2 * (j + 1) := ⟨(t.a - t.c) / 2 - 1, by omega⟩
  rw [hj] at h ⊢ a2; push_cast at h ⊢
  have hj0 : j = 0 := by
    by_contra hj0
    have : (1 : ℤ) ≤ j := by omega
    nlinarith
  subst hj0; push_cast at h ⊢
  have : 2 * p - 4 < 2 * (t.c : ℤ) := by linarith
  omega

open Classical in
/-- the sum of the coordinates of the diagonal classes -/
noncomputable def dgS (I : Finset (Finset Cell)) (f : Finset Cell → Tup) : ℤ := ∑ Q ∈ I.filter (fun Q => (f Q).c = (f Q).a), ((f Q).a : ℤ)
open Classical in
/-- the pieces with the second class -/
noncomputable def secS (n : ℕ) (I : Finset (Finset Cell)) (f : Finset Cell → Tup) : Finset (Finset Cell) := I.filter fun Q => Sec n (f Q)
/-- the cost of a steep step -/
noncomputable def kap (n : ℕ) (I : Finset (Finset Cell)) (f : Finset Cell → Tup) : ℤ := 2 * dgS I f + 2 * (secS n I f).card

theorem dgS_nonneg : 0 ≤ dgS I f := sum_nonneg fun _ _ => by positivity
theorem kap_nonneg : 0 ≤ kap n I f := by unfold kap; have := dgS_nonneg (I := I) (f := f); positivity

/-- **Lemma 9.6 (iii)**: the cost of the class `(m/2, m/2)` -/
theorem steep_cost (hn : 50 ≤ n) (hB : Best n I f) : GQ I f (pp n) (2 * pp n - 2) ≤ GQ I f (pp n - 1) (2 * pp n - 2) + kap n I f := by
  classical
  have hp := pp_spec hn
  have e : kap n I f = ∑ Q ∈ I, ((if (f Q).c = (f Q).a then 2 * ((f Q).a : ℤ) else 0) + if Sec n (f Q) then 2 else 0) := by
    unfold kap dgS secS
    rw [sum_add_distrib, ← sum_filter, ← sum_filter, sum_const, mul_sum, nsmul_eq_mul]; ring
  rw [e]; unfold GQ; rw [← sum_add_distrib]
  refine sum_le_sum fun Q hQ => ?_
  have sh := hB.shapef hQ
  have cc := class_cases hn sh
  have ca : ((f Q).c : ℤ) ≤ (f Q).a := by exact_mod_cast sh.ca
  have np : (50 : ℤ) ≤ pp n := by omega
  have key : pp n * ((f Q).a + (f Q).c) ≤ (2 * pp n - 2) * (f Q).a + ((if (f Q).c = (f Q).a then 2 * ((f Q).a : ℤ) else 0) + if Sec n (f Q) then 2 else 0) := by
    by_cases h1 : (f Q).c = (f Q).a
    · have : ¬ Sec n (f Q) := fun h => by have := h.1; have := h.2; omega
      rw [ite_eq_left h1, ite_eq_right this, h1]; linarith
    · rw [ite_eq_right h1]
      by_cases h2 : Sec n (f Q)
      · rw [ite_eq_left h2, h2.1, h2.2]; linarith
      · rw [ite_eq_right h2]
        have : ¬ ((pp n - 2) * (f Q).a < pp n * (f Q).c) := fun h => (cc h).elim h1 h2
        linarith
  have z : (0 : ℤ) ≤ (if (f Q).c = (f Q).a then 2 * ((f Q).a : ℤ) else 0) + if Sec n (f Q) then 2 else 0 := by
    refine add_nonneg ?_ ?_ <;> split_ifs <;> positivity
  unfold mx
  have base := le_max_right ((pp n - 1) * (((f Q).a : ℤ) + (f Q).c)) ((2 * pp n - 2) * (f Q).a)
  exact max_le (by linarith) (by linarith)

/-- a gain for the diagonal classes -/
theorem diag_gain {a : ℤ} (ha : 0 ≤ a) : GQ I f a (2 * a) + 2 * dgS I f ≤ GQ I f (a + 1) (2 * a) := by
  classical
  unfold dgS; rw [mul_sum]
  refine GQ_gain (by linarith) le_rfl (filter_subset _ _) _ fun Q hQ => ?_
  have h := (mem_filter.mp hQ).2
  unfold mx; rw [h]
  have : (0 : ℤ) ≤ (f Q).a := by positivity
  rw [max_eq_left (by nlinarith), max_eq_left (by nlinarith)]; nlinarith

/-- pieces with a diagonal class that are not bad -/
theorem diag_deficit (hB : Best n I f) {P : Finset Cell} (hP : P ∈ I) (h : (f P).c = (f P).a) (h0 : 0 < (f P).a) :
    ∃ t ∈ Opts P, gW I f (f P) + 2 * dgS I f ≤ gW I f t := by
  have hO : f P ∈ Opts P := by
    rcases hB.sel.mem P hP with e | e
    · rw [e] at h0; simp [nul] at h0
    · exact e
  obtain ⟨t, t1, t2, t3⟩ := improve (hB.reps.poly P hP).2 hO h0 (.inl h)
  refine ⟨t, t1, ?_⟩
  rw [gW_GQ, gW_GQ, h, ← two_mul]
  exact (diag_gain (by positivity)).trans (GQ_mono (by exact_mod_cast t2) (by rw [h] at t3; push_cast [two_mul] at *; exact_mod_cast t3))

/-! ### Standard use -/

/-- a steep piece in standard use -/
structure StdE (n : ℕ) (f : Finset Cell → Tup) (P : Finset Cell) : Prop where
  opts : SteepOpts n P
  a : ((f P).a : ℤ) = pp n
  c : ((f P).c : ℤ) = pp n - 2
  D : (f P).D = 0

theorem not_bad_of_card (hn : 50 ≤ n) (hB : Best n I f) {S : Finset (Finset Cell)} (hS : S ⊆ I) (h : 530 * n ^ 3 < S.card) :
    ∃ P ∈ S, ∀ t ∈ Op P, gW I f t ≤ gW I f (f P) + sig n := by
  classical
  by_contra hcon; push Not at hcon
  have := card_le_card (s := S) (t := I.filter fun P => IsBad n I f P) fun P hP => mem_filter.mpr ⟨hS hP, hcon P hP⟩
  have := few_bad hn hB; omega

/-- few steep pieces use the null option -/
theorem few_null (hn : 50 ≤ n) (hB : Best n I f) {S : Finset (Finset Cell)} (hS : S ⊆ I) (h1 : ∀ P ∈ S, SteepOpts n P) (h2 : ∀ P ∈ S, f P = nul) : S.card ≤ 50 := by
  classical
  by_contra hcon; push Not at hcon
  obtain ⟨p1, p2, p3, p4, p5⟩ := pp_spec hn
  have ex : ∀ P ∈ S, ∃ t ∈ Op P, (t.a : ℤ) = pp n ∧ (t.c : ℤ) = pp n - 2 ∧ t.D = 0 := by
    intro P hP
    obtain ⟨t1, h, _, _, _, _, _, _, ⟨a, b, c⟩, _⟩ := (h1 P hP).ex
    exact ⟨t1, .inr h, a, by rw [b, p4], c⟩
  choose! e e1 e2 e3 e4 using ex
  obtain ⟨y, hy, hyc⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to (s := S) (t := range 2) (f := fun P => (e P).B) (n := 25)
    (fun P hP => mem_range.mpr (by have := (hB.shape (hS hP) (e1 P hP)).B; omega)) (by rw [card_range]; omega)
  obtain ⟨C, hC, cC⟩ := exists_subset_card_eq (n := 26) (s := S.filter fun P => (e P).B = y) (by omega)
  have CS : C ⊆ S := hC.trans (filter_subset _ _)
  have B : ∀ P ∈ C, (e P).B = y := fun P hP => (mem_filter.mp (hC hP)).2
  have key := hB.exch (CS.trans hS) e (fun P hP => e1 P (CS hP))
    (sum_eq_zero fun P hP => by rw [e4 P (CS hP), h2 P (CS hP)]; simp [nul])
    (by rw [sum_congr rfl fun P hP => show (((e P).B : ℤ) - (f P).B) = y by rw [B P hP, h2 P (CS hP)]; simp [nul], sum_const, cC, nsmul_eq_mul]; exact ⟨13 * y, by push_cast; ring⟩)
  have r1 : (0 : ℤ) ≤ ∑ P ∈ C, (gW I f (e P) - gW I f (f P)) := sum_nonneg fun P hP => by
    rw [h2 P (CS hP), gW_nul, sub_zero, gW_GQ]
    exact sum_nonneg fun Q _ => le_max_of_le_left (by positivity)
  have r2 : ∑ P ∈ C, ∑ Q ∈ C, (n : ℤ) ^ 2 ≤ ∑ P ∈ C, ∑ Q ∈ C, RR (f P) (e P) (f Q) (e Q) := by
    refine sum_le_sum fun P hP => sum_le_sum fun Q hQ => ?_
    unfold RR; rw [h2 P (CS hP), h2 Q (CS hQ), (pT_nul _).1, (pT_nul _).1, (pT_nul _).2, sub_zero, sub_zero, add_zero]
    unfold pT; refine le_max_of_le_left ?_
    rw [e2 P (CS hP), e2 Q (CS hQ), e3 Q (CS hQ)]; nlinarith
  have r3 : ∑ P ∈ C, (-((n : ℤ) ^ 2 + 2 * ((n : ℤ) + 1) ^ 2)) ≤ ∑ P ∈ C, ((e P).d - (f P).d) := sum_le_sum fun P hP => by
    have := (hB.shape (hS (CS hP)) (e1 P (CS hP))).lo
    rw [h2 P (CS hP)]; simp only [nul]; linarith
  simp only [sum_const, cC, nsmul_eq_mul] at r2 r3
  push_cast at r2 r3
  have hn' : (50 : ℤ) ≤ n := by exact_mod_cast hn
  nlinarith

open Classical in
noncomputable def stdS (n : ℕ) (I : Finset (Finset Cell)) (f : Finset Cell → Tup) : Finset (Finset Cell) := I.filter fun P => StdE n f P

theorem pow_big (hn : 50 ≤ n) : 50 * (n : ℤ) ^ 3 ≤ (n : ℤ) ^ 4 ∧ 2500 * (n : ℤ) ^ 2 ≤ (n : ℤ) ^ 4 ∧ 125000 * (n : ℤ) ≤ (n : ℤ) ^ 4 ∧ 6250000 ≤ (n : ℤ) ^ 4 := by
  have hn' : (50 : ℤ) ≤ n := by exact_mod_cast hn
  obtain ⟨m, hm⟩ : ∃ m : ℤ, (n : ℤ) = 50 + m := ⟨n - 50, by ring⟩
  have m0 : 0 ≤ m := by linarith
  rw [hm]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [← sub_nonneg] <;> ring_nf <;> positivity

/-- **Lemma 9.6 (i)** -/
theorem many_std (hn : 50 ≤ n) (hB : Best n I f) : 12800 * (n : ℤ) ^ 4 ≤ (stdS n I f).card := by
  classical
  obtain ⟨p1, p2, p3, p4, p5⟩ := pp_spec hn
  have p0 : 2 * (((n + 1) / 2 : ℕ) : ℤ) = pp n := rfl
  obtain ⟨J, j1, j2, j3⟩ := many_steep hn hB.reps
  set Nu := J.filter fun P => f P = nul with hNu
  set Dg := J.filter fun P => 0 < (f P).a ∧ (f P).c = (f P).a with hDg
  set Fl := J.filter fun P => (f P).c < (f P).a ∧ ((f P).a : ℤ) + (f P).c ≤ 2 * pp n - 4 with hFl
  have cov : J ⊆ Nu ∪ (Dg ∪ (Fl ∪ stdS n I f)) := by
    intro P hP
    have hI := j1 hP
    rcases hB.sel.mem P hI with e | e
    · exact mem_union_left _ (mem_filter.mpr ⟨hP, e⟩)
    refine mem_union_right _ ?_
    have a0 := (opts_shape (hB.reps.poly P hI) e).2
    have ca := (hB.shapef hI).ca
    by_cases hd : (f P).c = (f P).a
    · exact mem_union_left _ (mem_filter.mpr ⟨hP, a0, hd⟩)
    refine mem_union_right _ ?_
    obtain ⟨a1, h | h | h⟩ := (j2 P hP).all _ e
    · exact mem_union_right _ (mem_filter.mpr ⟨hI, j2 P hP, h.1, by rw [h.2.1, p4], h.2.2⟩)
    · exact absurd h.1 hd
    · exact mem_union_left _ (mem_filter.mpr ⟨hP, by omega, by omega⟩)
  have c0 := (card_le_card cov).trans ((card_union_le _ _).trans (Nat.add_le_add_left ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _)) _))
  have c1 : Nu.card ≤ 50 := few_null hn hB ((filter_subset _ _).trans j1) (fun P hP => j2 P (mem_filter.mp hP).1) fun P hP => (mem_filter.mp hP).2
  have q4 : (0 : ℤ) ≤ (n : ℤ) ^ 4 := by positivity
  have q3 : (0 : ℤ) ≤ (n : ℤ) ^ 3 := by positivity
  have c2 : (Dg.card : ℤ) ≤ 530 * (n : ℤ) ^ 3 + 67 * (n : ℤ) ^ 4 := by
    by_cases h : Dg.card ≤ 530 * n ^ 3
    · have : (Dg.card : ℤ) ≤ 530 * (n : ℤ) ^ 3 := by exact_mod_cast h
      linarith
    push Not at h
    obtain ⟨P, hP, hb⟩ := not_bad_of_card hn hB ((filter_subset _ _).trans j1) h
    obtain ⟨hP1, hP2, hP3⟩ := mem_filter.mp hP
    obtain ⟨t, t1, t2⟩ := diag_deficit hB (j1 hP1) hP3 hP2
    have := hb t (.inr t1)
    have d : (Dg.card : ℤ) ≤ dgS I f := by
      have : ∑ Q ∈ Dg, (1 : ℤ) ≤ ∑ Q ∈ Dg, ((f Q).a : ℤ) := sum_le_sum fun Q hQ => by have := (mem_filter.mp hQ).2.1; omega
      rw [sum_const, nsmul_eq_mul, mul_one] at this
      refine this.trans (sum_le_sum_of_subset_of_nonneg (fun Q hQ => ?_) fun _ _ _ => by positivity)
      obtain ⟨a, b, c⟩ := mem_filter.mp hQ; exact mem_filter.mpr ⟨j1 a, c⟩
    unfold sig at this; linarith
  have c3 : (Fl.card : ℤ) ≤ 530 * (n : ℤ) ^ 3 + 134 * (n : ℤ) ^ 4 := by
    by_cases h : Fl.card ≤ 530 * n ^ 3
    · have : (Fl.card : ℤ) ≤ 530 * (n : ℤ) ^ 3 := by exact_mod_cast h
      linarith
    push Not at h
    obtain ⟨P, hP, hb⟩ := not_bad_of_card hn hB ((filter_subset _ _).trans j1) h
    obtain ⟨hP1, hP2, hP3⟩ := mem_filter.mp hP
    obtain ⟨t1, ht, _, _, _, _, _, _, ⟨a, b, c⟩, _⟩ := (j2 P hP1).ex
    have d := hb t1 (.inr ht)
    have al := ((j2 P hP1).all (f P) (by
      rcases hB.sel.mem P (j1 hP1) with e | e
      · rw [e] at hP2; simp [nul] at hP2
      · exact e)).1
    rw [p0] at a al; rw [p4] at b
    rw [gW_GQ, gW_GQ, a, b] at d
    have g1 : GQ I f (f P).a ((f P).a + (f P).c) ≤ GQ I f (pp n) (2 * pp n - 4) := GQ_mono al hP3
    have g2 : GQ I f (pp n) (2 * pp n - 4) + ∑ Q ∈ Fl, (1 : ℤ) ≤ GQ I f (pp n) (pp n + (pp n - 2)) := by
      refine GQ_gain le_rfl (by linarith) ((filter_subset _ _).trans j1) _ fun Q hQ => ?_
      obtain ⟨q1, q2, q3⟩ := mem_filter.mp hQ
      have qp := (hB.shapef (j1 q1)).par
      unfold mx
      generalize pp n = p at *
      obtain ⟨j, hj⟩ : ∃ j : ℕ, (f Q).a = (f Q).c + 2 * (j + 1) := ⟨((f Q).a - (f Q).c) / 2 - 1, by omega⟩
      have hj' : ((f Q).a : ℤ) = (f Q).c + 2 * (j + 1) := by exact_mod_cast hj
      have jp : 0 ≤ (p - 1) * (j : ℤ) := mul_nonneg (by omega) (by positivity)
      have k0 : (0 : ℤ) ≤ (f Q).c := by positivity
      rw [hj'] at q3 ⊢
      have j0 : (0 : ℤ) ≤ j := by positivity
      generalize ((f Q).c : ℤ) = c at *; generalize (j : ℤ) = j' at *
      have k1 : p * (c + 2 * (j' + 1) + c) + 1 ≤ (p + (p - 2)) * (c + 2 * (j' + 1)) := by linarith
      have k2 : (2 * p - 4) * (c + 2 * (j' + 1)) + 1 ≤ (p + (p - 2)) * (c + 2 * (j' + 1)) := by linarith
      rw [← max_add_add_right]
      exact le_max_of_le_right (max_le k1 k2)
    rw [sum_const, nsmul_eq_mul, mul_one] at g2
    unfold sig at d; linarith
  have j3' : 13100 * (n : ℤ) ^ 4 ≤ J.card := by exact_mod_cast j3
  have c0' : (J.card : ℤ) ≤ Nu.card + (Dg.card + (Fl.card + (stdS n I f).card)) := by exact_mod_cast c0
  have c1' : (Nu.card : ℤ) ≤ 50 := by exact_mod_cast c1
  obtain ⟨b1, _, _, b4⟩ := pow_big hn
  linarith

theorem std_mem {P : Finset Cell} : P ∈ stdS n I f ↔ P ∈ I ∧ StdE n f P := by classical exact mem_filter
theorem std_sub : stdS n I f ⊆ I := fun _ h => (std_mem.mp h).1

/-- the second class is far from optimal -/
theorem sec_deficit (hn : 50 ≤ n) (hB : Best n I f) {P : Finset Cell} (hP : P ∈ I) (h : Sec n (f P)) :
    ∃ t ∈ Opts P, gW I f (f P) + 1225000 * (n : ℤ) ^ 4 ≤ gW I f t := by
  classical
  obtain ⟨p1, p2, p3, p4, p5⟩ := pp_spec hn
  have hs := many_std hn hB
  have h1 := h.1; have h2 := h.2
  have hO : f P ∈ Opts P := by
    rcases hB.sel.mem P hP with e | e
    · rw [e] at h1; simp only [nul] at h1; push_cast at h1; omega
    · exact e
  obtain ⟨t, t1, t2, t3⟩ := improve (hB.reps.poly P hP).2 hO (by omega) (.inr (by omega))
  refine ⟨t, t1, ?_⟩
  rw [gW_GQ, gW_GQ, h1, h2]
  have g : GQ I f (pp n + 1) (pp n + 1 + (pp n - 1)) + ∑ Q ∈ stdS n I f, (2 * pp n - 4) ≤ GQ I f (pp n + 2) (pp n + 1 + (pp n - 1)) := by
    refine GQ_gain (by linarith) le_rfl std_sub _ fun Q hQ => ?_
    have st := (mem_filter.mp hQ).2
    unfold mx; rw [st.a, st.c, ← max_add_add_right]
    refine le_max_of_le_left (max_le ?_ ?_) <;> nlinarith
  have g2 : GQ I f (pp n + 2) (pp n + 1 + (pp n - 1)) ≤ GQ I f t.a (t.a + t.c) := GQ_mono (by omega) (by omega)
  rw [sum_const, nsmul_eq_mul] at g
  have : 12800 * (n : ℤ) ^ 4 * 96 ≤ (stdS n I f).card * (2 * pp n - 4) := mul_le_mul hs (by omega) (by norm_num) (by positivity)
  linarith [show (0 : ℤ) ≤ (n : ℤ) ^ 4 by positivity]

/-- **Lemma 9.6 (ii)**: the rough bound for the cost of a steep step -/
theorem kap_rough (hn : 50 ≤ n) (hB : Best n I f) : kap n I f ≤ 1082 * (n : ℤ) ^ 4 := by
  classical
  have q4 : (0 : ℤ) ≤ (n : ℤ) ^ 4 := by positivity
  obtain ⟨b1, _, _, b4⟩ := pow_big hn
  have h1 : (secS n I f).card ≤ 530 * n ^ 3 := by
    by_contra h; push Not at h
    obtain ⟨P, hP, hb⟩ := not_bad_of_card hn hB (filter_subset _ _) h
    obtain ⟨t, t1, t2⟩ := sec_deficit hn hB (mem_filter.mp hP).1 (mem_filter.mp hP).2
    have := hb t (.inr t1); unfold sig at this; linarith
  have h1' : ((secS n I f).card : ℤ) ≤ 530 * (n : ℤ) ^ 3 := by exact_mod_cast h1
  have h2 : dgS I f ≤ 530 * (n : ℤ) ^ 4 := by
    set S := I.filter fun P => 0 < (f P).a ∧ (f P).c = (f P).a with hS
    by_cases h : S.card ≤ 530 * n ^ 3
    · have h' : (S.card : ℤ) ≤ 530 * (n : ℤ) ^ 3 := by exact_mod_cast h
      have e : dgS I f = ∑ Q ∈ S, ((f Q).a : ℤ) := by
        unfold dgS; symm
        refine sum_subset (fun Q hQ => ?_) fun Q hQ hQ' => ?_
        · obtain ⟨a, b, c⟩ := mem_filter.mp hQ; exact mem_filter.mpr ⟨a, c⟩
        · obtain ⟨a, b⟩ := mem_filter.mp hQ
          by_contra h0; exact hQ' (mem_filter.mpr ⟨a, by omega, b⟩)
      have : ∑ Q ∈ S, ((f Q).a : ℤ) ≤ ∑ Q ∈ S, (n : ℤ) := sum_le_sum fun Q hQ => by
        obtain ⟨a, b, c⟩ := mem_filter.mp hQ
        have := (hB.shapef a).size; omega
      rw [sum_const, nsmul_eq_mul] at this
      rw [e]
      calc _ ≤ _ := this
        _ ≤ 530 * (n : ℤ) ^ 3 * n := by gcongr
        _ = _ := by ring
    · push Not at h
      obtain ⟨P, hP, hb⟩ := not_bad_of_card hn hB (filter_subset _ _) h
      obtain ⟨hP1, hP2, hP3⟩ := mem_filter.mp hP
      obtain ⟨t, t1, t2⟩ := diag_deficit hB hP1 hP3 hP2
      have := hb t (.inr t1); unfold sig at this; linarith
  unfold kap; linarith

/-- `2 T` is large -/
theorem TT_big (hn : 50 ≤ n) (hB : Best n I f) : 12800 * (n : ℤ) ^ 5 ≤ TT I f := by
  obtain ⟨p1, p2, p3, p4, p5⟩ := pp_spec hn
  have hs := many_std hn hB
  have : ∑ Q ∈ stdS n I f, pp n ≤ TT I f :=
    (sum_le_sum fun Q hQ => by rw [(std_mem.mp hQ).2.a]).trans (sum_le_sum_of_subset_of_nonneg std_sub fun _ _ _ => by positivity)
  rw [sum_const, nsmul_eq_mul] at this
  have h2 : 12800 * (n : ℤ) ^ 4 * n ≤ (stdS n I f).card * pp n := mul_le_mul hs p1 (by positivity) (by positivity)
  linarith [show 12800 * (n : ℤ) ^ 4 * n = 12800 * (n : ℤ) ^ 5 by ring]

end Fences.GE

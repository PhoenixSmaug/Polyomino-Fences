import Fences.Ring

/-!
# A closed chain of pieces has a region

`Cyc.region`: pieces `P 0, ..., P (N-1)` with options `(a i, k i)`; the outgoing edge of each piece is the incoming edge of the next one, and the
cells on the left of the edges between them (the facing edges) are free. Then the facing edges form a closed walk along the
union of the pieces, and there is a region whose area is given by the polygon of the midpoints and the numbers `d` of the options.
-/

namespace Fences
open Finset

theorem nxt_same {Q F : Finset Cell} (hQF : Q ⊆ F) {d : Dart} (h2 : lc (nxt Q d) ∉ F) : nxt F d = nxt Q d := by
  have h2' : quad (dest d) (nd Q (dest d) d.2) ∉ F := h2
  unfold nxt; congr 1
  unfold nd at h2' ⊢
  by_cases a : quad (dest d) (d.2 + 3) ∈ Q
  · by_cases b : quad (dest d) d.2 ∈ Q
    · simp [a, b, hQF a, hQF b]
    · simp only [a, b, not_true_eq_false, not_false_eq_true, ite_false, ite_true] at h2'
      simp [a, b, hQF a, h2']
  · simp only [a, not_false_eq_true, ite_true] at h2'
    simp [a, h2']

theorem nxt_junction {Q Q' F : Finset Cell} (hQF : Q ⊆ F) (hQF' : Q' ⊆ F) {d : Dart} (h1 : lc d ∉ F) (hb : Bd Q' (rev (nxt Q d)))
    (h2 : lc (nxt Q' (rev (nxt Q d))) ∉ F) : nxt F d = nxt Q' (rev (nxt Q d)) := by
  have hv : dest (rev (nxt Q d)) = dest d := by rw [dest_rev]; rfl
  have hr : (rev (nxt Q d)).2 = nd Q (dest d) d.2 + 2 := rfl
  have b1 : quad (dest d) (nd Q (dest d) d.2) ∈ Q' := by have := hb.1; rw [rc_rev] at this; exact this
  rw [lc_dest] at h1
  have h2' : quad (dest d) (nd Q' (dest d) (nd Q (dest d) d.2 + 2)) ∉ F := by
    have : lc (nxt Q' (rev (nxt Q d))) = quad (dest (rev (nxt Q d))) (nd Q' (dest (rev (nxt Q d))) (rev (nxt Q d)).2) := rfl
    rw [this, hv, hr] at h2; exact h2
  have e0 : nxt Q' (rev (nxt Q d)) = (dest d, nd Q' (dest d) (nd Q (dest d) d.2 + 2)) := by
    show (dest (rev (nxt Q d)), nd Q' (dest (rev (nxt Q d))) (rev (nxt Q d)).2) = _
    rw [hv, hr]
  rw [e0]; unfold nxt; congr 1
  generalize dest d = v at *
  generalize d.2 = h at *
  clear e0 hr hv hb h2
  have f1 : ∀ h : Fin 4, h + 3 + 2 = h + 1 := by decide
  have f2 : ∀ h : Fin 4, h + 1 + 3 = h := by decide
  have f3 : ∀ h : Fin 4, h + 2 + 3 = h + 1 := by decide
  by_cases a : quad v (h + 3) ∈ Q
  · by_cases b : quad v h ∈ Q
    · have e : nd Q v h = h + 1 := by simp [nd, a, b]
      rw [e] at b1; exact absurd (hQF' b1) h1
    · have e : nd Q v h = h := by simp [nd, a, b]
      rw [e] at b1 ⊢
      have : nd Q' v (h + 2) = h + 1 := by unfold nd; rw [f3, ite_eq_left (fun hh => h1 (hQF' hh))]
      rw [this]; simp [nd, hQF a, hQF' b1]
  · have e : nd Q v h = h + 3 := by simp [nd, a]
    rw [e] at b1 h2' ⊢
    rw [f1] at h2' ⊢
    by_cases b : quad v h ∈ Q'
    · have : nd Q' v (h + 1) = h + 1 := by
        unfold nd; rw [f2, ite_eq_right (not_not.mpr b), ite_eq_left (fun hh => h1 (hQF' hh))]
      rw [this]; simp [nd, hQF' b1, hQF' b]
    · have e2 : nd Q' v (h + 1) = h := by unfold nd; rw [f2, ite_eq_left b]
      rw [e2] at h2' ⊢; simp [nd, hQF' b1, h2']

structure Cyc (N : ℕ) (P : ℕ → Finset Cell) (a : ℕ → Dart) (k : ℕ → ℕ) (F : Finset Cell) : Prop where
  pos : 0 < N
  sub : ∀ i < N, P i ⊆ F
  bd : ∀ i < N, Bd (P i) (a i)
  two : ∀ i < N, 2 ≤ k i
  ne : ∀ i < N, ∀ j, 1 ≤ j → j < k i → It (P i) (a i) j ≠ a i
  link : ∀ i < N, rev (It (P i) (a i) (k i)) = a ((i + 1) % N)
  dis : ∀ i < N, ∀ j < N, i ≠ j → Disjoint (P i) (P j)
  free : ∀ i < N, ∀ j, 1 ≤ j → j < k i → lc (It (P i) (a i) j) ∉ F

theorem It_cancel' {P : Finset Cell} {a : Dart} (h : Bd P a) (i j : ℕ) (e : It P a (i + j) = It P a j) : It P a i = a := by
  induction j with
  | zero => exact e
  | succ j ih =>
      rw [← Nat.add_assoc, It_succ, It_succ] at e
      exact ih (nxt_inj (h.It _) (h.It _) e)

theorem sum_rot (N : ℕ) (f : ℕ → ℤ) : ∑ i ∈ range N, f ((i + 1) % N) = ∑ i ∈ range N, f i := by
  cases N with
  | zero => simp
  | succ M =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ', Nat.mod_self]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi; rw [Nat.mod_eq_of_lt (by omega)]

theorem Cyc.region {N : ℕ} {P : ℕ → Finset Cell} {a : ℕ → Dart} {k : ℕ → ℕ} {F : Finset Cell} (h : Cyc N P a k F) (hF : Connected Adj4 F)
    {A : ℕ} (hA0 : 0 < A) (hA : ∑ i ∈ range N, (det (mid (a i)) (mid (a ((i + 1) % N))) + optd (P i) (a i) (k i)) = 8 * A) :
    ∃ R : Finset Cell, (∀ p ∈ R, p ∉ F) ∧ Connected Adj8 R ∧ (∀ p ∈ R, ∀ q, Adj8 p q → q ∉ F → q ∈ R) ∧ R.card = A := by
  classical
  let O := (range N).biUnion fun i => (Ico 1 (k i)).image (It (P i) (a i))
  have hO : ∀ d, d ∈ O ↔ ∃ i < N, ∃ j, 1 ≤ j ∧ j < k i ∧ It (P i) (a i) j = d := by
    intro d; simp only [O, mem_biUnion, mem_range, mem_image, mem_Ico, and_assoc]
  have hbdP : ∀ i < N, ∀ j, Bd (P i) (It (P i) (a i) j) := fun i hi j => (h.bd i hi).It j
  have hmod : ∀ i, (i + 1) % N < N := fun i => Nat.mod_lt _ h.pos
  -- the rule for `F` along the facing edges
  have step1 : ∀ i < N, ∀ j, 1 ≤ j → j + 1 < k i → nxt F (It (P i) (a i) j) = It (P i) (a i) (j + 1) := by
    intro i hi j h1 h2
    rw [It_succ]; exact nxt_same (h.sub i hi) (by rw [← It_succ]; exact h.free i hi _ (by omega) h2)
  have step2 : ∀ i < N, ∀ j, 1 ≤ j → j + 1 = k i → nxt F (It (P i) (a i) j) = It (P ((i + 1) % N)) (a ((i + 1) % N)) 1 := by
    intro i hi j h1 h2
    have e : rev (nxt (P i) (It (P i) (a i) j)) = a ((i + 1) % N) := by rw [← It_succ, h2]; exact h.link i hi
    have := nxt_junction (h.sub i hi) (h.sub _ (hmod i)) (h.free i hi j h1 (by omega)) (by rw [e]; exact h.bd _ (hmod i))
      (by rw [e]; exact h.free _ (hmod i) 1 le_rfl (by have := h.two _ (hmod i); omega))
    rw [this, e]; rfl
  have hcl : ∀ d ∈ O, nxt F d ∈ O := by
    intro d hd
    obtain ⟨i, hi, j, h1, h2, rfl⟩ := (hO d).mp hd
    by_cases hj : j + 1 = k i
    · rw [step2 i hi j h1 hj]
      exact (hO _).mpr ⟨_, hmod i, 1, le_rfl, by have := h.two _ (hmod i); omega, rfl⟩
    · rw [step1 i hi j h1 (by omega)]
      exact (hO _).mpr ⟨i, hi, j + 1, by omega, by omega, rfl⟩
  have hbd : ∀ d ∈ O, Bd F d := by
    intro d hd
    obtain ⟨i, hi, j, h1, h2, rfl⟩ := (hO d).mp hd
    exact ⟨h.sub i hi (hbdP i hi j).1, h.free i hi j h1 h2⟩
  have hz : It (P 0) (a 0) 1 ∈ O := (hO _).mpr ⟨0, h.pos, 1, le_rfl, by have := h.two 0 h.pos; omega, rfl⟩
  have horb : ∀ d ∈ O, ∃ j, It F (It (P 0) (a 0) 1) j = d := by
    have inner : ∀ i < N, (∃ m, It F (It (P 0) (a 0) 1) m = It (P i) (a i) 1) → ∀ j, 1 ≤ j → j < k i → ∃ m, It F (It (P 0) (a 0) 1) m = It (P i) (a i) j := by
      intro i hi h0 j h1
      induction j, h1 using Nat.le_induction with
      | base => intro _; exact h0
      | succ j h1 ih =>
          intro h2
          obtain ⟨m, hm⟩ := ih (by omega)
          exact ⟨m + 1, by rw [It_succ, hm, step1 i hi j h1 h2]⟩
    have outer : ∀ i, i < N → ∃ m, It F (It (P 0) (a 0) 1) m = It (P i) (a i) 1 := by
      intro i; induction i with
      | zero => intro _; exact ⟨0, rfl⟩
      | succ i ih =>
          intro hi
          have h2 := h.two i (by omega)
          obtain ⟨m, hm⟩ := inner i (by omega) (ih (by omega)) (k i - 1) (by omega) (by omega)
          refine ⟨m + 1, ?_⟩
          rw [It_succ, hm, step2 i (by omega) _ (by omega) (by omega), Nat.mod_eq_of_lt hi]
    intro d hd
    obtain ⟨i, hi, j, h1, h2, rfl⟩ := (hO d).mp hd
    exact inner i hi (outer i hi) j h1 h2
  -- the signed area
  have hsum : ∑ d ∈ O, det d.1 (dest d) = ∑ i ∈ range N, ∑ j ∈ range (k i - 1), det (It (P i) (a i) (j + 1)).1 (dest (It (P i) (a i) (j + 1))) := by
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      rw [Finset.sum_image]
      · have := h.two i hi
        rw [Finset.sum_Ico_eq_sum_range]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [add_comm 1 j]
      · have key : ∀ x y, 1 ≤ x → x < y → y < k i → It (P i) (a i) x ≠ It (P i) (a i) y := by
          intro x y h1 h2 h3 e
          refine h.ne i hi (y - x) (by omega) (by omega) (It_cancel' (h.bd i hi) _ x ?_)
          rw [show y - x + x = y by omega]; exact e.symm
        intro x hx y hy e
        simp only [coe_Ico, Set.mem_Ico] at hx hy
        rcases lt_trichotomy x y with hl | hl | hl
        · exact absurd e (key x y hx.1 hl hy.2)
        · exact hl
        · exact absurd e.symm (key y x hy.1 hl hx.2)
    · intro i hi j hj hij
      simp only [coe_range, Set.mem_Iio] at hi hj
      rw [Function.onFun, Finset.disjoint_left]
      intro d h1 h2
      obtain ⟨x, _, rfl⟩ := mem_image.mp h1
      obtain ⟨y, _, e⟩ := mem_image.mp h2
      have hr := (hbdP j hj y).1; rw [e] at hr
      exact Finset.disjoint_left.mp (h.dis i hi j hj hij) (hbdP i hi x).1 hr
  have harea : 4 * ∑ d ∈ O, det d.1 (dest d) = 8 * A := by
    rw [hsum, ← hA, Finset.mul_sum]
    have e : ∀ i ∈ range N, 4 * ∑ j ∈ range (k i - 1), det (It (P i) (a i) (j + 1)).1 (dest (It (P i) (a i) (j + 1))) =
        (det (mid (a i)) (mid (a ((i + 1) % N))) + optd (P i) (a i) (k i)) +
          (det (dest (a i) + dest (a i)) (mid (a i)) - det (dest (a ((i + 1) % N)) + dest (a ((i + 1) % N))) (mid (a ((i + 1) % N)))) := by
      intro i hi; rw [mem_range] at hi
      have h2 := h.two i hi
      have h3 := opt_area (P i) (a i) (k i) (by omega)
      have h4 : mid (a ((i + 1) % N)) = mid (It (P i) (a i) (k i)) := by rw [← h.link i hi, mid_rev]
      have h5 : dest (a ((i + 1) % N)) = dest (It (P i) (a i) (k i - 1)) := by
        rw [← h.link i hi, dest_rev, ← It_start, Nat.sub_add_cancel (by omega)]
      rw [h4, h5, h3, Finset.mul_sum, det_swap (mid (a i))]; ring
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      sum_rot N fun i => det (dest (a i) + dest (a i)) (mid (a i)), sub_self, add_zero]
  obtain ⟨R, r1, r2, r3, r4⟩ := region_of_orbit hF hbd hcl hz horb (by
    have : (0 : ℤ) < A := by exact_mod_cast hA0
    omega)
  exact ⟨R, r1, r2, r3, by omega⟩

end Fences

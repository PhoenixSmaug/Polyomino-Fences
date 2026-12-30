import Fences.Gk2

/-!
# Clean pieces, part 3: pieces in standard position

`Std a c Q`: `Q` contains `s = (0,0)` and `t = (a-1,c)`, these are the only cells in the columns `0` and `a-1`, and the other cells are not too far apart.
-/

namespace Fences
open Finset

structure Std (a c : ℕ) (Q : Finset Cell) : Prop where
  s : ((0, 0) : Cell) ∈ Q
  t : (((a : ℤ) - 1, (c : ℤ)) : Cell) ∈ Q
  col : ∀ p ∈ Q, 0 ≤ p.1 ∧ p.1 ≤ (a : ℤ) - 1
  col0 : ∀ p ∈ Q, p.1 = 0 → p.2 = 0
  col1 : ∀ p ∈ Q, p.1 = (a : ℤ) - 1 → p.2 = c
  far : c + 2 ≤ a → ∀ p ∈ Q, ∀ q ∈ Q, p.1 ≤ q.1 → q.2 - p.2 ≤ (a : ℤ) - 2 ∧ p.2 - q.2 ≤ (a : ℤ) - 2 ∧ q.1 - p.1 + (q.2 - p.2) ≤ a + c - 1 ∧ q.1 - p.1 + (p.2 - q.2) ≤ a + c - 1
  far' : c + 1 = a → ∀ p ∈ Q, 0 ≤ p.2 ∧ p.2 ≤ c

/-- a pair of edges of maximal weight: left edge of `s` and right edge of `t` (`g = 2`), or lower edge of `s` and upper edge of `t` (`g = 3`) -/
def Ends (a c : ℕ) (d e : Dart) : Prop :=
  rc d = (0, 0) ∧ rc e = ((a : ℤ) - 1, (c : ℤ)) ∧ ((nrm d = (-1, 0) ∧ nrm e = (1, 0)) ∨ c + 1 = a ∧ nrm d = (0, -1) ∧ nrm e = (0, 1))

theorem bnd_first {x : Vec} {A S : ℤ} (h1 : -A ≤ x.1 ∧ x.1 ≤ A) (h2 : -A ≤ x.2 ∧ x.2 ≤ A) (h3 : x.1 + x.2 ≤ S) (h4 : x.1 - x.2 ≤ S) (h5 : -x.1 + x.2 ≤ S) (h6 : -x.1 - x.2 ≤ S) :
    cA x ≤ A ∧ cA x + cC x ≤ S := by
  refine ⟨max_le (abs_le.mpr h1) (abs_le.mpr h2), ?_⟩
  rw [cAC]
  rcases abs_cases x.1 with ⟨h, _⟩ | ⟨h, _⟩ <;> rcases abs_cases x.2 with ⟨h', _⟩ | ⟨h', _⟩ <;> rw [h, h'] <;> linarith

theorem nrm_cases (d : Dart) : nrm d = (1, 0) ∨ nrm d = (0, 1) ∨ nrm d = (-1, 0) ∨ nrm d = (0, -1) := by
  unfold nrm; generalize d.2 + 1 = h; revert h; decide

/-- all pairs of edges, the first one not to the right of the second one -/
theorem Std.pairs_le {a c : ℕ} {Q : Finset Cell} (h : Std a c Q) (ha : 3 ≤ a) (hca : c < a) (_hc : c + 1 = a → 1 ≤ c) {d e : Dart} (hd : rc d ∈ Q) (he : rc e ∈ Q)
    (hle : (rc d).1 ≤ (rc e).1) :
    (cA (mid e - mid d) ≤ 2 * a - 1 ∧ cA (mid e - mid d) + cC (mid e - mid d) ≤ 2 * ((a : ℤ) + c)) ∨
    (c + 1 = a ∧ cA (mid e - mid d) ≤ 2 * a ∧ cA (mid e - mid d) + cC (mid e - mid d) ≤ 2 * ((a : ℤ) + c) - 2) ∨ Ends a c d e := by
  obtain ⟨⟨p1, p2⟩, ep⟩ : ∃ p, p = rc d := ⟨_, rfl⟩
  obtain ⟨⟨q1, q2⟩, eq⟩ : ∃ p, p = rc e := ⟨_, rfl⟩
  have a1 := h.col _ hd; have a2 := h.col0 _ hd; have a3 := h.col1 _ hd
  have b1 := h.col _ he; have b2 := h.col0 _ he; have b3 := h.col1 _ he
  have c1 := fun hh => h.far hh _ hd _ he hle
  have c2 := fun hh => h.far' hh _ hd
  have c3 := fun hh => h.far' hh _ he
  have x1 : (mid e - mid d).1 = 2 * (q1 - p1) + ((nrm e).1 - (nrm d).1) := by rw [mid_eq, mid_eq, ← ep, ← eq]; simp [ce]; ring
  have x2 : (mid e - mid d).2 = 2 * (q2 - p2) + ((nrm e).2 - (nrm d).2) := by rw [mid_eq, mid_eq, ← ep, ← eq]; simp [ce]; ring
  unfold Ends
  rw [← ep] at a1 a2 a3 c1 c2 hle ⊢; rw [← eq] at b1 b2 b3 c1 c3 hle ⊢
  simp only at a1 a2 a3 b1 b2 b3 c1 c2 c3 hle
  generalize mid e - mid d = x at *
  -- the arithmetic
  have key : ((-(2 * (a : ℤ) - 1) ≤ x.1 ∧ x.1 ≤ 2 * a - 1) ∧ (-(2 * (a : ℤ) - 1) ≤ x.2 ∧ x.2 ≤ 2 * a - 1) ∧ x.1 + x.2 ≤ 2 * ((a : ℤ) + c) ∧
        x.1 - x.2 ≤ 2 * ((a : ℤ) + c) ∧ -x.1 + x.2 ≤ 2 * ((a : ℤ) + c) ∧ -x.1 - x.2 ≤ 2 * ((a : ℤ) + c)) ∨
      (c + 1 = a ∧ (-(2 * (a : ℤ)) ≤ x.1 ∧ x.1 ≤ 2 * a) ∧ (-(2 * (a : ℤ)) ≤ x.2 ∧ x.2 ≤ 2 * a) ∧ x.1 + x.2 ≤ 2 * ((a : ℤ) + c) - 2 ∧
        x.1 - x.2 ≤ 2 * ((a : ℤ) + c) - 2 ∧ -x.1 + x.2 ≤ 2 * ((a : ℤ) + c) - 2 ∧ -x.1 - x.2 ≤ 2 * ((a : ℤ) + c) - 2) ∨
      ((p1 = 0 ∧ p2 = 0) ∧ (q1 = (a : ℤ) - 1 ∧ q2 = c) ∧ ((nrm d = (-1, 0) ∧ nrm e = (1, 0)) ∨ c + 1 = a ∧ nrm d = (0, -1) ∧ nrm e = (0, 1))) := by
    by_cases hst : p1 = 0 ∧ q1 = (a : ℤ) - 1
    · obtain ⟨rfl, rfl⟩ := hst
      have a2 := a2 rfl; have b3 := b3 rfl
      subst a2; subst b3
      clear c1 c2 c3 a3 b2 a1 b1 hle
      rcases nrm_cases d with hn | hn | hn | hn <;> rcases nrm_cases e with hm | hm | hm | hm <;> rw [hn, hm] at x1 x2 ⊢ <;>
        simp only [Prod.mk.injEq] at x1 x2 ⊢ <;> first | omega | (right; right; simp; done) | (rcases eq_or_ne (c + 1) a with hq | hq <;> [(right; right; simp [hq]; done); (left; omega)])
    · have hh : q1 - p1 ≤ (a : ℤ) - 2 := by omega
      have hN : (-2 ≤ (nrm e).1 - (nrm d).1 ∧ (nrm e).1 - (nrm d).1 ≤ 2) ∧ (-2 ≤ (nrm e).2 - (nrm d).2 ∧ (nrm e).2 - (nrm d).2 ≤ 2) ∧
          (-2 ≤ (nrm e).1 - (nrm d).1 + ((nrm e).2 - (nrm d).2) ∧ (nrm e).1 - (nrm d).1 + ((nrm e).2 - (nrm d).2) ≤ 2) ∧
          (-2 ≤ (nrm e).1 - (nrm d).1 - ((nrm e).2 - (nrm d).2) ∧ (nrm e).1 - (nrm d).1 - ((nrm e).2 - (nrm d).2) ≤ 2) := by
        rcases nrm_cases d with hn | hn | hn | hn <;> rcases nrm_cases e with hm | hm | hm | hm <;> rw [hn, hm] <;> norm_num
      generalize (nrm e).1 - (nrm d).1 = N1 at *
      generalize (nrm e).2 - (nrm d).2 = N2 at *
      clear a2 a3 b2 b3 a1 b1 hst hd he ep eq
      rcases lt_or_eq_of_le (Nat.succ_le_of_lt hca) with hcc | hcc
      · have c1 := c1 hcc
        clear c2 c3
        left; refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> omega
      · have c2 := c2 hcc; have c3 := c3 hcc
        clear c1
        right; left; refine ⟨hcc, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> omega
  rcases key with ⟨k1, k2, k3, k4, k5, k6⟩ | ⟨k0, k1, k2, k3, k4, k5, k6⟩ | ⟨⟨k1, k2⟩, ⟨k3, k4⟩, k5⟩
  · exact .inl (bnd_first k1 k2 k3 k4 k5 k6)
  · exact .inr (.inl ⟨k0, bnd_first k1 k2 k3 k4 k5 k6⟩)
  · exact .inr (.inr ⟨by rw [k1, k2], by rw [k3, k4], k5⟩)

theorem cA_swap (x y : Vec) : cA (x - y) = cA (y - x) ∧ cC (x - y) = cC (y - x) := by
  have := cls_neg (x - y); rw [neg_sub] at this
  exact ⟨(congrArg Prod.fst this).symm, (congrArg Prod.snd this).symm⟩

theorem Std.pairs {a c : ℕ} {Q : Finset Cell} (h : Std a c Q) (ha : 3 ≤ a) (hca : c < a) (hc : c + 1 = a → 1 ≤ c) {d e : Dart} (hd : rc d ∈ Q) (he : rc e ∈ Q) :
    (cA (mid e - mid d) ≤ 2 * a - 1 ∧ cA (mid e - mid d) + cC (mid e - mid d) ≤ 2 * ((a : ℤ) + c)) ∨
    (c + 1 = a ∧ cA (mid e - mid d) ≤ 2 * a ∧ cA (mid e - mid d) + cC (mid e - mid d) ≤ 2 * ((a : ℤ) + c) - 2) ∨ Ends a c d e ∨ Ends a c e d := by
  rcases le_total (rc d).1 (rc e).1 with hh | hh
  · have := h.pairs_le ha hca hc hd he hh; tauto
  · have := h.pairs_le ha hca hc he hd hh
    rw [(cA_swap (mid e) (mid d)).1, (cA_swap (mid e) (mid d)).2]; tauto

theorem nrm_inj {d e : Dart} (h : rc d = rc e) (h' : nrm d = nrm e) : d = e := by
  refine dart_eq h ?_
  have : ∀ x y : Fin 4, dir (x + 1) = dir (y + 1) → x = y := by decide
  exact this _ _ h'

theorem Ends.cls {a c : ℕ} (ha : 1 ≤ a) (hca : c < a) {d e : Dart} (h : Ends a c d e) : cls (mid e - mid d) = (2 * (a : ℤ), 2 * (c : ℤ)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have ⟨k1, k2, k3⟩ := cls_mk (a := 2 * (a : ℤ)) (c := 2 * (c : ℤ)) (by omega) (by omega)
  rcases h3 with ⟨h3, h4⟩ | ⟨h5, h3, h4⟩
  · have : mid e - mid d = (2 * (a : ℤ), 2 * (c : ℤ)) := by
      rw [mid_eq, mid_eq, h1, h2, h3, h4]; ext <;> simp [ce]; ring
    rw [this, k1]
  · have : mid e - mid d = (2 * (c : ℤ), 2 * (a : ℤ)) := by
      rw [mid_eq, mid_eq, h1, h2, h3, h4]; ext <;> simp [ce]; all_goals (subst h5; push_cast; ring)
    rw [this, ← k1]
    have := cls_sym true false false (2 * (a : ℤ), 2 * (c : ℤ))
    simpa [sym] using this

theorem Ends.unique {a c : ℕ} (ha : 2 ≤ a) {d e e' : Dart} (h : Ends a c d e ∨ Ends a c e d) (h' : Ends a c d e' ∨ Ends a c e' d) : e' = e := by
  have hne : ((0, 0) : Cell) ≠ ((a : ℤ) - 1, (c : ℤ)) := by
    intro h; have := congrArg Prod.fst h; simp only at this; omega
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> rcases h' with ⟨h1', h2', h3'⟩ | ⟨h1', h2', h3'⟩
  · refine nrm_inj (by rw [h2, h2']) ?_
    rcases h3 with ⟨a1, a2⟩ | ⟨-, a1, a2⟩ <;> rcases h3' with ⟨b1, b2⟩ | ⟨-, b1, b2⟩ <;> rw [a2, b2] <;> rw [a1] at b1 <;> simp at b1
  · exact absurd (h1.symm.trans h2') hne
  · exact absurd (h1'.symm.trans h2) hne
  · refine nrm_inj (by rw [h1, h1']) ?_
    rcases h3 with ⟨a1, a2⟩ | ⟨-, a1, a2⟩ <;> rcases h3' with ⟨b1, b2⟩ | ⟨-, b1, b2⟩ <;> rw [a1, b1] <;> rw [a2] at b2 <;> simp at b2

/-- **pieces in standard position are clean** (Lemma 10.4) -/
theorem Std.clean {n a c : ℕ} {Q : Finset Cell} (h : Std a c Q) (hn : 50 ≤ n) (ha : 3 ≤ a) (hca : c < a) {L : List Vec}
    (hL : 100 * n ^ 2 ≤ L.countP fun v => cls v = steepC n) (hs : c * ((n + 1) / 2) < a * ((n - 1) / 2))
    (hflat : c + 1 = a → ∃ b : ℕ, 0 < b ∧ 36 * n ^ 2 < 4 * b * L.countP fun v => cls v = (2 * (b : ℤ), 0)) :
    Clean n L (2 * (a : ℤ), 2 * (c : ℤ)) Q := by
  have key : ∀ d e, OuterBd Q d → OuterBd Q e → GG L (2 * (a : ℤ), 2 * (c : ℤ)) ≤ GG L (mid e - mid d) + 36 * (n : ℤ) ^ 2 → Ends a c d e ∨ Ends a c e d := by
    intro d e hd he hG
    rcases h.pairs ha hca (by omega) hd.1.1 he.1.1 with ⟨h1, h2⟩ | ⟨h0, h1, h2⟩ | hh
    · exact absurd (GG_gap hn hL hca hs h1 h2) (not_lt.mpr hG)
    · obtain ⟨b, hb, hb'⟩ := hflat h0
      exact absurd (GG_gap' hb hb' hca (by omega) h1 h2) (not_lt.mpr hG)
    · exact hh
  have hcls : ∀ d e, Ends a c d e ∨ Ends a c e d → cls (mid e - mid d) = (2 * (a : ℤ), 2 * (c : ℤ)) := by
    rintro d e (hh | hh)
    · exact hh.cls (by omega) hca
    · rw [← cls_neg, neg_sub]; exact hh.cls (by omega) hca
  constructor
  · -- the left edge of `s` and the right edge of `t`
    have r1 : rc (rdart (0, 0) 1) = (0, 0) := rc_rdart _ _
    have r2 : rc (rdart ((a : ℤ) - 1, (c : ℤ)) 3) = ((a : ℤ) - 1, (c : ℤ)) := rc_rdart _ _
    have n1 : nrm (rdart (0, 0) 1) = (-1, 0) := rfl
    have n2 : nrm (rdart ((a : ℤ) - 1, (c : ℤ)) 3) = (1, 0) := rfl
    have o1 : OuterBd Q (rdart (0, 0) 1) := by
      refine RayFree.outer (fun i hi => ?_) (by rw [r1]; exact h.s)
      have := (h.col _ hi).1; unfold rayC at this; rw [lc_eq, r1, n1] at this; simp at this; omega
    have o2 : OuterBd Q (rdart ((a : ℤ) - 1, (c : ℤ)) 3) := by
      refine RayFree.outer (fun i hi => ?_) (by rw [r2]; exact h.t)
      have := (h.col _ hi).2; unfold rayC at this; rw [lc_eq, r2, n2] at this; simp at this; omega
    refine ⟨_, _, o1, o2, fun hh => ?_, hcls _ _ (.inl ⟨r1, r2, .inl ⟨n1, n2⟩⟩)⟩
    have := congrArg Prod.snd hh; rw [rdart_dir, rdart_dir] at this; exact absurd this (by decide)
  · intro d e hd he _ hG
    have h1 := key d e hd he hG
    exact ⟨hcls d e h1, fun e' he' _ hG' => Ends.unique (by omega) h1 (key d e' hd he' hG')⟩

end Fences

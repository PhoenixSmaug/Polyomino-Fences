import Fences.Gu1

/-! # The linear bound (`LinearStatement`), and the norm of a reference vector in terms of the displacement of two cells -/

namespace Fences.GU
open Finset

/-- `p` vectors `(1,0)`, `q` vectors `(1,1)`, `r` vectors `(2,1)` -/
def LL (p q r : ℕ) : List Vec := List.replicate p (1, 0) ++ List.replicate q (1, 1) ++ List.replicate r (2, 1)

theorem LL_sum (p q r : ℕ) (f : Vec → ℤ) : ((LL p q r).map f).sum = p * f (1, 0) + q * f (1, 1) + r * f (2, 1) := by
  simp [LL, List.map_append, List.map_replicate, List.sum_replicate, add_assoc]

theorem phi_LL (p q r : ℕ) (v : Vec) : ((LL p q r).map fun w => phi v w).sum = nrm p q r (cA v) (cC v) := by
  rw [LL_sum]
  have h1 : 0 ≤ cA v := by unfold cA; positivity
  have h2 : 0 ≤ cC v := by unfold cC; positivity
  have h3 : cC v ≤ cA v := by unfold cA cC; exact min_le_max
  have e1 : phi v (1, 0) = cA v + cC v := by
    unfold phi; rw [show cA (1, 0) = 1 by decide, show cC (1, 0) = 0 by decide, max_eq_right (by linarith)]; ring
  have e2 : phi v (1, 1) = 2 * cA v := by
    unfold phi; rw [show cA (1, 1) = 1 by decide, show cC (1, 1) = 1 by decide, max_eq_left (by linarith)]; ring
  have e3 : phi v (2, 1) = max (3 * cA v) (2 * (cA v + cC v)) := by
    unfold phi; rw [show cA (2, 1) = 2 by decide, show cC (2, 1) = 1 by decide]; congr 1 <;> ring
  rw [e1, e2, e3]; unfold nrm; ring

theorem Phi_LL (p q r : ℕ) : Phi (LL p q r) = nrmH p q r := by
  unfold Phi; simp only [phi_LL]; rw [LL_sum]
  rw [show cA (1, 0) = 1 by decide, show cC (1, 0) = 0 by decide, show cA (1, 1) = 1 by decide, show cC (1, 1) = 1 by decide,
    show cA (2, 1) = 2 by decide, show cC (2, 1) = 1 by decide]; rfl

theorem nrmH_nonneg (p q r : ℕ) : 0 ≤ nrmH p q r := by unfold nrmH nrm; positivity

theorem linear_statement : LinearStatement := by
  classical
  intro p q r n F R h hF hR hbig h0 hh
  obtain ⟨l, hl, hnd, hm, hs, h8⟩ := fence_selection hF hR hbig
  have e1 := area2_le_Phi _ hs
  have e2 := Phi_mul_le (l.map fun x => optV x.1 x.2.1 x.2.2) (LL p q r)
  rw [Phi_LL] at e2
  have e3 : Gsum (l.map fun x => optV x.1 x.2.1 x.2.2) (LL p q r) ≤ 2 * ∑ P ∈ F, h P := by
    unfold Gsum; simp only [phi_LL]; rw [List.map_map]
    refine (List.sum_le_sum (g := fun x => 2 * h x.1) fun x hx => hh _ (hm x hx) _ _ (hl.options x hx).2).trans ?_
    have : (l.map fun x => 2 * h x.1) = (l.map fun x => x.1).map fun P => 2 * h P := by rw [List.map_map]; rfl
    rw [this, ← List.sum_toFinset _ hnd, mul_sum]
    refine sum_le_sum_of_subset_of_nonneg (fun P hP => ?_) fun P hP _ => by have := h0 P hP; linarith
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hP)
    exact hm x hx
  have e4 : (l.map fun x => optd x.1 x.2.1 x.2.2).sum ≤ (n : ℤ) ^ 2 * F.card := by
    refine (List.sum_le_sum (g := fun _ => (n : ℤ) ^ 2) fun x hx =>
      (correction_statement n _ _ _ (hl.options x hx).1 (hl.options x hx).2).1).trans ?_
    rw [List.map_const', List.sum_replicate, nsmul_eq_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have : (l.map fun x => x.1).toFinset ⊆ F := fun P hP => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hP); exact hm x hx
    have := card_le_card this
    rw [List.toFinset_card_of_nodup hnd, List.length_map] at this; exact_mod_cast this
  have e5 := Gsum_nonneg (l.map fun x => optV x.1 x.2.1 x.2.2) (LL p q r)
  have e6 := pow_le_pow_left₀ e5 e3 2
  have hH := nrmH_nonneg p q r
  have e7 : 64 * (R.card : ℤ) ≤ Phi (l.map fun x => optV x.1 x.2.1 x.2.2) + 8 * (n ^ 2 * F.card) := by linarith
  have e8 := mul_le_mul_of_nonneg_left e7 hH
  nlinarith

/-! ### Displacements -/

theorem mid_diff (d e : Dart) : |(mid d - mid e).1| ≤ 2 * |(rc d).1 - (rc e).1| + 2 ∧ |(mid d - mid e).2| ≤ 2 * |(rc d).2 - (rc e).2| + 2 ∧
    |(mid d - mid e).1| + |(mid d - mid e).2| ≤ 2 * (|(rc d).1 - (rc e).1| + |(rc d).2 - (rc e).2|) + 2 := by
  have key : ∀ d : Dart, ∃ a b : ℤ, |a| + |b| ≤ 1 ∧ (mid d).1 = 2 * (rc d).1 + 1 + a ∧ (mid d).2 = 2 * (rc d).2 + 1 + b := by
    rintro ⟨⟨x, y⟩, h⟩
    fin_cases h
    · exact ⟨0, 1, by norm_num, by simp [rc, quad, mid, dest, dir]; ring, by simp [rc, quad, mid, dest, dir]; ring⟩
    · exact ⟨-1, 0, by norm_num, by simp [rc, quad, mid, dest, dir]; ring, by simp [rc, quad, mid, dest, dir]; ring⟩
    · exact ⟨0, -1, by norm_num, by simp [rc, quad, mid, dest, dir]; ring, by simp [rc, quad, mid, dest, dir]; ring⟩
    · exact ⟨1, 0, by norm_num, by simp [rc, quad, mid, dest, dir]; ring, by simp [rc, quad, mid, dest, dir]; ring⟩
  obtain ⟨a, b, h1, h2, h3⟩ := key d
  obtain ⟨a', b', h1', h2', h3'⟩ := key e
  have e1 : (mid d - mid e).1 = 2 * ((rc d).1 - (rc e).1) + (a - a') := by rw [Prod.fst_sub, h2, h2']; ring
  have e2 : (mid d - mid e).2 = 2 * ((rc d).2 - (rc e).2) + (b - b') := by rw [Prod.snd_sub, h3, h3']; ring
  have f1 := abs_add_le (2 * ((rc d).1 - (rc e).1)) (a - a')
  have f2 := abs_add_le (2 * ((rc d).2 - (rc e).2)) (b - b')
  rw [abs_mul, abs_two] at f1 f2
  have g1 := abs_sub a a'; have g2 := abs_sub b b'
  have := abs_nonneg a; have := abs_nonneg b; have := abs_nonneg a'; have := abs_nonneg b'
  rw [e1, e2]; refine ⟨by linarith, by linarith, by linarith⟩

/-- the norm of the vector of an option whose cells have the displacement `(X,Y)` or less -/
theorem nrm_option (p q r : ℕ) {P : Finset Cell} {e : Dart} {k : ℕ} (h : IsOuterOpt P e k) {X Y : ℤ}
    (hb : ∀ c ∈ P, ∀ d ∈ P, max |c.1 - d.1| |c.2 - d.2| ≤ X ∧ |c.1 - d.1| + |c.2 - d.2| ≤ X + Y) :
    nrm p q r (cA (optV P e k)) (cC (optV P e k)) ≤ 2 * nrm p q r (X + 1) Y := by
  have h1 := hb _ (h.1.bd.It k).1 _ h.1.bd.1
  obtain ⟨m1, m2, m3⟩ := mid_diff (It P e k) e
  have a1 := le_max_left |(rc (It P e k)).1 - (rc e).1| |(rc (It P e k)).2 - (rc e).2|
  have a2 := le_max_right |(rc (It P e k)).1 - (rc e).1| |(rc (It P e k)).2 - (rc e).2|
  have b1 : cA (optV P e k) ≤ 2 * (X + 1) := by unfold cA optV; exact max_le (by linarith) (by linarith)
  have b2 : cA (optV P e k) + cC (optV P e k) ≤ 2 * (X + 1 + Y) := by
    unfold cA cC; rw [max_add_min]; unfold optV; linarith
  unfold nrm
  have c1 := mul_le_mul_of_nonneg_left b2 (Int.natCast_nonneg p)
  have c2 := mul_le_mul_of_nonneg_left b1 (Int.natCast_nonneg q)
  have c3 : max (3 * cA (optV P e k)) (2 * (cA (optV P e k) + cC (optV P e k))) ≤ 2 * max (3 * (X + 1)) (2 * (X + 1 + Y)) :=
    max_le (by linarith [le_max_left (3 * (X + 1)) (2 * (X + 1 + Y))]) (by linarith [le_max_right (3 * (X + 1)) (2 * (X + 1 + Y))])
  have c4 := mul_le_mul_of_nonneg_left c3 (Int.natCast_nonneg r)
  linarith

/-! ### The norm `2x + y` -/

theorem stat_ge {P : Finset Cell} {c d : Cell} (hc : c ∈ P) (hd : d ∈ P) :
    2 * max (c.1 - d.1).natAbs (c.2 - d.2).natAbs + min (c.1 - d.1).natAbs (c.2 - d.2).natAbs ≤ stat P :=
  (le_sup (f := fun d : Cell => 2 * max (c.1 - d.1).natAbs (c.2 - d.2).natAbs + min (c.1 - d.1).natAbs (c.2 - d.2).natAbs) hd).trans
    (le_sup (f := fun c : Cell => P.sup fun d => 2 * max (c.1 - d.1).natAbs (c.2 - d.2).natAbs + min (c.1 - d.1).natAbs (c.2 - d.2).natAbs) hc)

theorem stat_option {P : Finset Cell} {e : Dart} {k : ℕ} (h : IsOuterOpt P e k) :
    nrm 2 1 0 (cA (optV P e k)) (cC (optV P e k)) ≤ 2 * (2 * ((stat P : ℤ) + 2)) := by
  have h1 := stat_ge (h.1.bd.It k).1 h.1.bd.1
  obtain ⟨m1, m2, m3⟩ := mid_diff (It P e k) e
  have h2 : 2 * max |(rc (It P e k)).1 - (rc e).1| |(rc (It P e k)).2 - (rc e).2| + min |(rc (It P e k)).1 - (rc e).1| |(rc (It P e k)).2 - (rc e).2|
      ≤ (stat P : ℤ) := by
    rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]; exact_mod_cast h1
  unfold cA cC nrm optV
  rw [max_add_min]
  have h3 := max_add_min |(rc (It P e k)).1 - (rc e).1| |(rc (It P e k)).2 - (rc e).2|
  have h4 : max |(mid (It P e k) - mid e).1| |(mid (It P e k) - mid e).2| ≤ 2 * max |(rc (It P e k)).1 - (rc e).1| |(rc (It P e k)).2 - (rc e).2| + 2 :=
    max_le (m1.trans (by linarith [le_max_left |(rc (It P e k)).1 - (rc e).1| |(rc (It P e k)).2 - (rc e).2|]))
      (m2.trans (by linarith [le_max_right |(rc (It P e k)).1 - (rc e).1| |(rc (It P e k)).2 - (rc e).2|]))
  push_cast
  linarith

/-- **the bound with the statistic `stat`**: `56 |R| ≤ G² + 7 n² A`, `G = ∑ (stat P + 2)` -/
theorem stat_bound {n : ℕ} {F : Finset (Finset Cell)} {R : Finset Cell} (hF : IsFence n F) (hR : IsRegion F R) (hbig : 4 * n ^ 2 < R.card) :
    56 * R.card ≤ (∑ P ∈ F, (stat P + 2)) ^ 2 + 7 * n ^ 2 * F.card := by
  have := linear_statement 2 1 0 n F R (fun P => 2 * ((stat P : ℤ) + 2)) hF hR hbig (fun P _ => by positivity) fun P _ e k h => by
    exact_mod_cast stat_option h
  rw [show nrmH ((2 : ℕ) : ℤ) ((1 : ℕ) : ℤ) ((0 : ℕ) : ℤ) = 14 by decide, ← mul_sum] at this
  zify; push_cast at this ⊢; nlinarith

end Fences.GU

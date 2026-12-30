import Fences.Gu9

/-! # The bound for one `n` as a computation (used for `12 ≤ n ≤ 100`) -/

namespace Fences.GU
open Finset

/-! ### Last step, for all `n ≥ 12` -/

/-- from the bound `S G ≤ U A` for `G = ∑ (stat P + 2)` -/
theorem finish {n S U N : ℕ} (hS : 0 < S) (h10 : 80 ≤ N) (hN : N ≤ a n) (hnum : 25 * (U * U * N + 56 * n ^ 2 * S ^ 2) ≤ 56 * n ^ 2 * S ^ 2 * N)
    {F : Finset (Finset Cell)} (hF : IsFence n F) (hG : S * ∑ P ∈ F, (stat P + 2) ≤ U * F.card) {R : Finset Cell} (hR : IsRegion F R) :
    25 * R.card ≤ n ^ 2 * F.card ^ 2 := by
  have hA : N ≤ 8 * F.card := hN.trans (a_le hF)
  by_cases hbig : 4 * n ^ 2 < R.card
  · have h1 := stat_bound hF hR hbig
    set G := ∑ P ∈ F, (stat P + 2)
    set A := F.card
    have h2 : 25 * (U * U) ≤ 56 * n ^ 2 * S ^ 2 := by
      refine le_of_mul_le_mul_right ?_ (show 0 < N by omega)
      calc 25 * (U * U) * N ≤ 25 * (U * U * N + 56 * n ^ 2 * S ^ 2) := by nlinarith [Nat.zero_le (56 * n ^ 2 * S ^ 2)]
        _ ≤ _ := hnum
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le h2
    have h3 : 1400 * n ^ 2 * S ^ 2 ≤ e * N := by
      have : 25 * (U * U * N + 56 * n ^ 2 * S ^ 2) ≤ (25 * (U * U) + e) * N := he ▸ hnum
      nlinarith
    have h4 : 175 * n ^ 2 * S ^ 2 ≤ e * A := by nlinarith [Nat.mul_le_mul_left e hA]
    have h5 := Nat.mul_le_mul hG hG
    refine le_of_mul_le_mul_left ?_ (show 0 < 56 * S ^ 2 by positivity)
    calc 56 * S ^ 2 * (25 * R.card) = 25 * S ^ 2 * (56 * R.card) := by ring
      _ ≤ 25 * S ^ 2 * (G ^ 2 + 7 * n ^ 2 * A) := Nat.mul_le_mul_left _ h1
      _ = 25 * (S * G * (S * G)) + 175 * n ^ 2 * S ^ 2 * A := by ring
      _ ≤ 25 * (U * A * (U * A)) + e * A * A := by have := Nat.mul_le_mul_right A h4; omega
      _ = (25 * (U * U) + e) * A ^ 2 := by ring
      _ = 56 * S ^ 2 * (n ^ 2 * A ^ 2) := by rw [← he]; ring
  · push Not at hbig
    have h10 : 100 ≤ F.card ^ 2 := by nlinarith
    have := Nat.mul_le_mul_left (n ^ 2) h10
    nlinarith

theorem sum_split (F : Finset (Finset Cell)) (t : ℕ) : ∑ P ∈ F, (stat P + 2) ≤ t * F.card + ∑ P ∈ F, (stat P + 2 - t) := by
  rw [card_eq_sum_ones, mul_sum, ← sum_add_distrib]; exact sum_le_sum fun P _ => by omega

/-! ### Evaluation of numbers -/

/-- `k t`, where the kernel evaluates `t` first -/
noncomputable def frc {β : Type} (t : ℕ) (k : ℕ → β) : β := Nat.rec (k 0) (fun m _ => k (Nat.succ m)) t
theorem frc_eq {β : Type} (t : ℕ) (k : ℕ → β) : frc t k = k t := by cases t <;> rfl

/-- the twelve sums `Wt X j x y`, `y ≠ x + 2` -/
structure St where
  s0 : ℕ
  s1 : ℕ
  s2 : ℕ
  s3 : ℕ
  t01 : ℕ
  t03 : ℕ
  t10 : ℕ
  t12 : ℕ
  t21 : ℕ
  t23 : ℕ
  t30 : ℕ
  t32 : ℕ

structure St.OK (X j : ℕ) (S : St) : Prop where
  s0 : S.s0 = Wt X j 0 0
  s1 : S.s1 = Wt X j 1 1
  s2 : S.s2 = Wt X j 2 2
  s3 : S.s3 = Wt X j 3 3
  t01 : S.t01 = Wt X j 0 1
  t03 : S.t03 = Wt X j 0 3
  t10 : S.t10 = Wt X j 1 0
  t12 : S.t12 = Wt X j 1 2
  t21 : S.t21 = Wt X j 2 1
  t23 : S.t23 = Wt X j 2 3
  t30 : S.t30 = Wt X j 3 0
  t32 : S.t32 = Wt X j 3 2

def St.tot (S : St) : ℕ := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add S.s0 S.s1) S.s2) S.s3) S.t01) S.t03) S.t10) S.t12) S.t21) S.t23) S.t30) S.t32

theorem Wt_opp (X j : ℕ) (x : Fin 4) : Wt X j x (x + 2) = 0 := by
  cases j with
  | zero => rw [Wt_zero]; simp
  | succ j => rw [Wt_succ]; simp

theorem St.OK.tot {X j : ℕ} {S : St} (h : S.OK X j) : S.tot = ∑ w ∈ pth (j + 2), X ^ exw w := by
  have o0 := Wt_opp X j 0; have o1 := Wt_opp X j 1; have o2 := Wt_opp X j 2; have o3 := Wt_opp X j 3
  rw [show (0 : Fin 4) + 2 = 2 by decide] at o0; rw [show (1 : Fin 4) + 2 = 3 by decide] at o1
  rw [show (2 : Fin 4) + 2 = 0 by decide] at o2; rw [show (3 : Fin 4) + 2 = 1 by decide] at o3
  rw [pth_Wt]; simp only [Fin.sum_univ_four, o0, o1, o2, o3, ← h.s0, ← h.s1, ← h.s2, ← h.s3, ← h.t01, ← h.t03, ← h.t10, ← h.t12, ← h.t21, ← h.t23, ← h.t30, ← h.t32]
  unfold St.tot; simp only [Nat.add_eq]; ring

def ini (X : ℕ) : St := ⟨X ^ 8, X ^ 6, 1, X ^ 2, X ^ 7, X ^ 5, X ^ 7, X ^ 3, X ^ 3, X, X ^ 5, X⟩
theorem ini_ok (X : ℕ) : (ini X).OK X 0 := by
  constructor <;> rw [Wt_zero, ite_eq_left (by decide)] <;> simp [ini, ex]

/-- one more step -/
noncomputable def nx {β : Type} (X : ℕ) (S : St) (k : St → β) : β :=
  frc (Nat.mul (Nat.pow X 4) (Nat.add (Nat.add S.s0 S.t01) S.t03)) fun s0 =>
  frc (Nat.mul (Nat.pow X 3) (Nat.add (Nat.add S.s1 S.t10) S.t12)) fun s1 =>
  frc (Nat.add (Nat.add S.s2 S.t21) S.t23) fun s2 =>
  frc (Nat.mul X (Nat.add (Nat.add S.s3 S.t30) S.t32)) fun s3 =>
  frc (Nat.mul (Nat.pow X 4) (Nat.add S.s1 S.t10)) fun t01 =>
  frc (Nat.mul (Nat.pow X 4) (Nat.add S.s3 S.t30)) fun t03 =>
  frc (Nat.mul (Nat.pow X 3) (Nat.add S.s0 S.t01)) fun t10 =>
  frc (Nat.mul (Nat.pow X 3) (Nat.add S.s2 S.t21)) fun t12 =>
  frc (Nat.add S.s1 S.t12) fun t21 =>
  frc (Nat.add S.s3 S.t32) fun t23 =>
  frc (Nat.mul X (Nat.add S.s0 S.t03)) fun t30 =>
  frc (Nat.mul X (Nat.add S.s2 S.t23)) fun t32 => k ⟨s0, s1, s2, s3, t01, t03, t10, t12, t21, t23, t30, t32⟩

theorem nx_ok {X j : ℕ} {S : St} (h : S.OK X j) : ∃ S' : St, S'.OK X (j + 1) ∧ ∀ {β : Type} (k : St → β), nx X S k = k S' := by
  refine ⟨_, ?_, fun k => by unfold nx; simp only [frc_eq]; rfl⟩
  have o0 := Wt_opp X j 0; have o1 := Wt_opp X j 1; have o2 := Wt_opp X j 2; have o3 := Wt_opp X j 3
  rw [show (0 : Fin 4) + 2 = 2 by decide] at o0; rw [show (1 : Fin 4) + 2 = 3 by decide] at o1
  rw [show (2 : Fin 4) + 2 = 0 by decide] at o2; rw [show (3 : Fin 4) + 2 = 1 by decide] at o3
  constructor <;> rw [Wt_succ, ite_eq_left (by decide), Fin.sum_univ_four] <;>
    simp only [o0, o1, o2, o3, h.s0, h.s1, h.s2, h.s3, h.t01, h.t03, h.t10, h.t12, h.t21, h.t23, h.t30, h.t32, ex, Nat.add_eq, Nat.mul_eq, Nat.pow_eq] <;>
    simp (decide := true) <;> first | (left; ring) | ring

/-! ### Paths with a large end point -/

/-- `∑ (digit s) (m + s)` over the first `q` digits (base `2^256`) -/
noncomputable def wsm (q : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (fun _ _ => 0) (fun _ ih N m => Nat.add (Nat.mul (Nat.mod N (2 ^ 256)) m) (frc (Nat.div N (2 ^ 256)) fun N' => ih N' (Nat.succ m))) q
theorem wsm_eq (q : ℕ) : ∀ N m, wsm q N m = ∑ s ∈ range q, (N >>> (256 * s)) % 2 ^ 256 * (m + s) := by
  induction q with
  | zero => intro N m; rfl
  | succ q ih =>
      intro N m
      have : wsm (q + 1) N m = N % 2 ^ 256 * m + frc (N / 2 ^ 256) fun N' => wsm q N' (m + 1) := rfl
      rw [this, frc_eq, ih, sum_range_succ', add_comm]
      congr 1
      refine sum_congr rfl fun s _ => ?_
      rw [show 256 * (s + 1) = 256 + 256 * s by ring, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow N 256]; ring

theorem pth_card_lt {L : ℕ} (h : L ≤ 127) : (pth L).card < 2 ^ 256 := by
  have h1 : ∀ j, (aw j).length = 4 ^ j := fun j => by
    induction j with
    | zero => rfl
    | succ j ih => simp only [aw, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append, List.length_map, ih]; ring
  have h2 : (pth L).card ≤ (aw L).toFinset.card := card_le_card fun w hw => List.mem_toFinset.mpr (mem_aw.mpr (mem_pth.mp hw).1)
  have h3 := (h2.trans (List.toFinset_card_le _)).trans_eq (h1 L)
  refine lt_of_le_of_lt h3 ?_
  rw [show (2 : ℕ) ^ 256 = 4 ^ 128 by norm_num]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)

theorem digit_pth {L : ℕ} (h : L ≤ 127) (i : ℕ) : ((∑ w ∈ pth L, (2 ^ 256) ^ exw w) >>> (256 * i)) % 2 ^ 256 = ((pth L).filter fun w => exw w = i).card := by
  classical
  have := digit 256 i ((pth L).toList.map exw) (by rw [List.length_map, length_toList]; exact pth_card_lt h)
  rw [List.map_map] at this
  have e : ((pth L).toList.map ((fun x => 2 ^ (256 * x)) ∘ exw)).sum = ∑ w ∈ pth L, (2 ^ 256) ^ exw w := by
    rw [← Finset.sum_map_toList]; exact congrArg List.sum (List.map_congr_left fun w _ => by simp only [Function.comp]; rw [pow_mul])
  rw [e] at this; rw [this, List.count_eq_countP, List.countP_map, List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((nodup_toList _).filter _)]
  congr 1; ext w; simp [mem_filter]

/-- the sum over the paths in `PathStatement` -/
theorem ends_sum {L t : ℕ} (h : L ≤ 127) (ht : 1 ≤ t) : ∑ᶠ w ∈ paths L, (ends w + 2 - t).toNat =
    wsm (2 * L + 2 - t) ((∑ w ∈ pth L, (2 ^ 256) ^ exw w) >>> (256 * (2 * L + t - 1))) 1 := by
  classical
  rw [finsum_mem_eq_finite_toFinset_sum _ (paths_finite L), wsm_eq]
  have e1 : ∀ s, ((∑ w ∈ pth L, (2 ^ 256) ^ exw w) >>> (256 * (2 * L + t - 1))) >>> (256 * s) % 2 ^ 256 = ((pth L).filter fun w => exw w = 2 * L + t - 1 + s).card := fun s => by
    rw [← Nat.shiftRight_add, ← Nat.mul_add]; exact digit_pth h _
  simp only [e1]
  change ∑ w ∈ pth L, _ = _
  have e2 : ∀ w ∈ pth L, (ends w + 2 - t).toNat = ∑ s ∈ range (2 * L + 2 - t), if exw w = 2 * L + t - 1 + s then 1 + s else 0 := fun w hw => by
    have h1 := exw_ends w; have h2 := exw_le w; rw [(mem_pth.mp hw).1] at h1 h2
    by_cases h3 : 2 * L + t - 1 ≤ exw w
    · rw [sum_eq_single (exw w - (2 * L + t - 1)) (fun s _ hs => ite_eq_right (by omega)) (fun hs => by rw [mem_range] at hs; omega), ite_eq_left (by omega)]; omega
    · rw [sum_eq_zero fun s _ => ite_eq_right (by omega)]; omega
  rw [sum_congr rfl e2, sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [← sum_filter, sum_const, smul_eq_mul]

/-! ### Attached polyominoes -/

def SS : ℕ := 2 ^ 256

/-- `∑ (S C(r,k) cmb k m / al (ℓ + k) + 1)`, `f` terms from `k` on; `c`, `d`: the current binomial coefficients -/
noncomputable def rr (r m ℓ f : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (fun _ _ _ => 0) (fun _ ih k c d => Nat.add (Nat.succ (Nat.div (Nat.mul SS (Nat.mul c d)) (al (Nat.add ℓ k))))
    (frc (Nat.div (Nat.mul c (Nat.sub r k)) (Nat.succ k)) fun c' =>
      frc (Nat.div (Nat.mul d (Nat.mul (Nat.add m k) (Nat.sub m k))) (Nat.mul (Nat.mul 2 k) (Nat.succ (Nat.mul 2 k)))) fun d' => ih (Nat.succ k) c' d')) f

theorem choose_two (N q : ℕ) (h : q ≤ N) : (N + 1).choose (q + 2) = N.choose q * ((N + 1) * (N - q)) / ((q + 1) * (q + 2)) := by
  symm; refine Nat.div_eq_of_eq_mul_left (by positivity) ?_
  have h1 := Nat.choose_succ_right_eq N q
  have h2 := Nat.add_one_mul_choose_eq N (q + 1)
  calc N.choose q * ((N + 1) * (N - q)) = (N + 1) * (N.choose q * (N - q)) := by ring
    _ = (N + 1) * (N.choose (q + 1) * (q + 1)) := by rw [h1]
    _ = ((N + 1) * N.choose (q + 1)) * (q + 1) := by ring
    _ = _ := by rw [h2]; ring

theorem rr_eq (r m ℓ f : ℕ) : ∀ k, 1 ≤ k → k + f ≤ m + 1 → rr r m ℓ f k (r.choose k) (cmb k m) =
    ∑ i ∈ range f, (SS * (r.choose (k + i) * cmb (k + i) m) / al (ℓ + (k + i)) + 1) := by
  induction f with
  | zero => intro k _ _; rfl
  | succ f ih =>
      intro k hk hf
      have e : rr r m ℓ (f + 1) k (r.choose k) (cmb k m) = (SS * (r.choose k * cmb k m) / al (ℓ + k) + 1) +
          frc (r.choose k * (r - k) / (k + 1)) fun c' => frc (cmb k m * ((m + k) * (m - k)) / (2 * k * (2 * k + 1))) fun d' => rr r m ℓ f (k + 1) c' d' := rfl
      have e1 : r.choose k * (r - k) / (k + 1) = r.choose (k + 1) := by
        rw [← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (Nat.succ_pos k)]
      rw [e, frc_eq, frc_eq, e1, sum_range_succ', add_comm]
      congr 1
      rcases f with _ | f
      · rfl
      have e2 : cmb k m * ((m + k) * (m - k)) / (2 * k * (2 * k + 1)) = cmb (k + 1) m := by
        have := choose_two (m + k - 1) (2 * k - 1) (by omega)
        unfold cmb
        rw [ite_eq_right (by omega), ite_eq_right (by omega), show m + (k + 1) - 1 = m + k - 1 + 1 by omega, show 2 * (k + 1) - 1 = 2 * k - 1 + 2 by omega, this,
          show m + k - 1 + 1 = m + k by omega, show m + k - 1 - (2 * k - 1) = m - k by omega, show 2 * k - 1 + 1 = 2 * k by omega, show 2 * k - 1 + 2 = 2 * k + 1 by omega]
      rw [e2, ih (k + 1) (by omega) (by omega)]
      exact sum_congr rfl fun i _ => by rw [show k + 1 + i = k + (i + 1) by ring]

/-- bound for `S dec (2 ℓ + 2) m / a (ℓ + m)` -/
noncomputable def RR (m ℓ : ℕ) : ℕ :=
  cond (Nat.beq m 0) (Nat.succ (Nat.div SS (al ℓ))) (rr (Nat.succ (Nat.succ (Nat.mul 2 ℓ))) m ℓ m 1 (Nat.succ (Nat.succ (Nat.mul 2 ℓ))) m)

theorem RR_bound (m ℓ : ℕ) (hℓ : 1 ≤ ℓ) : SS * dec (2 * ℓ + 2) m ≤ a (ℓ + m) * RR m ℓ := by
  have h1 := dec_bound (2 * ℓ + 2) ℓ m hℓ
  have key : ∀ c k : ℕ, (SS : ℚ) * ((c : ℚ) / a (ℓ + k)) ≤ ((SS * c / al (ℓ + k) + 1 : ℕ) : ℚ) := fun c k => by
    have p1 : (0 : ℚ) < al (ℓ + k) := by exact_mod_cast al_pos _
    have p2 : (al (ℓ + k) : ℚ) ≤ a (ℓ + k) := by exact_mod_cast al_le _ (by omega)
    have h2 : (c : ℚ) / a (ℓ + k) ≤ c / al (ℓ + k) := div_le_div_of_nonneg_left (by positivity) p1 p2
    have h3 : (SS : ℚ) * (c / al (ℓ + k)) ≤ ((SS * c / al (ℓ + k) + 1 : ℕ) : ℚ) := by
      rw [← mul_div_assoc, div_le_iff₀ p1]
      have := (Nat.lt_div_mul_add (a := SS * c) (al_pos (ℓ + k))).le
      have h4 : SS * c ≤ (SS * c / al (ℓ + k) + 1) * al (ℓ + k) := by rw [add_mul, one_mul]; exact this
      exact_mod_cast h4
    exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans h3
  have h5 : (SS : ℚ) * ∑ k ∈ range (m + 1), (((2 * ℓ + 2).choose k * cmb k m : ℕ) : ℚ) / a (ℓ + k) ≤ RR m ℓ := by
    rw [mul_sum]
    unfold RR
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have := key 1 0
      simp only [zero_add, range_one, sum_singleton, Nat.choose_zero_right, one_mul]
      rw [show cmb 0 0 = 1 from rfl]; rw [Nat.mul_one] at this; exact this
    · have e : Nat.beq m 0 = false := by cases m with
        | zero => omega
        | succ m => rfl
      rw [e, Bool.cond_false]
      have e2 := rr_eq (2 * ℓ + 2) m ℓ m 1 le_rfl (by omega)
      rw [Nat.choose_one_right, cmb_one] at e2
      have e3 : rr (Nat.succ (Nat.succ (Nat.mul 2 ℓ))) m ℓ m 1 (Nat.succ (Nat.succ (Nat.mul 2 ℓ))) m = rr (2 * ℓ + 2) m ℓ m 1 (2 * ℓ + 2) m := rfl
      rw [e3, e2, sum_range_succ', Nat.cast_sum]
      have e4 : cmb 0 m = 0 := by unfold cmb; rw [ite_eq_left rfl, ite_eq_right (by omega)]
      rw [e4]; simp only [Nat.mul_zero, Nat.cast_zero, zero_div, mul_zero, add_zero]
      exact sum_le_sum fun k _ => by rw [show 1 + k = k + 1 by ring]; exact key _ _
  have h6 : (SS : ℚ) * dec (2 * ℓ + 2) m ≤ a (ℓ + m) * RR m ℓ := by
    calc (SS : ℚ) * dec (2 * ℓ + 2) m ≤ SS * (a (ℓ + m) * ∑ k ∈ range (m + 1), (((2 * ℓ + 2).choose k * cmb k m : ℕ) : ℚ) / a (ℓ + k)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = a (ℓ + m) * (SS * ∑ k ∈ range (m + 1), (((2 * ℓ + 2).choose k * cmb k m : ℕ) : ℚ) / a (ℓ + k)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h5 (by positivity)
  exact_mod_cast h6

/-! ### The whole sum -/

/-- one term: paths with `j + 2` steps, `j + 3` cells, `m` cells attached -/
noncomputable def trm (t j m : ℕ) (S : St) : ℕ :=
  frc (Nat.sub (Nat.add (Nat.mul 2 (Nat.add j 2)) 2) t) fun q =>
    cond (Nat.beq q 0) 0 (Nat.mul (wsm q (Nat.shiftRight S.tot (Nat.mul 256 (Nat.sub (Nat.add (Nat.mul 2 (Nat.add j 2)) t) 1))) 1) (RR m (Nat.add j 3)))
/-- the terms with `m`, `m - 1`, …, `0` attached cells -/
noncomputable def lp (t m : ℕ) : ℕ → St → ℕ :=
  Nat.rec (fun j S => trm t j 0 S) (fun m ih j S => Nat.add (trm t j (Nat.succ m) S) (nx (2 ^ 256) S fun S' => ih (Nat.succ j) S')) m

/-- the function of `ℓ` in `PathStatement` -/
noncomputable def pt (n t ℓ : ℕ) : ℕ := (∑ᶠ w ∈ paths (ℓ - 1), (ends w + 2 - t).toNat) * dec (2 * ℓ + 2) (n - ℓ)

theorem trm_bound {t j m : ℕ} (ht : 1 ≤ t) (hj : j ≤ 120) {S : St} (h : S.OK (2 ^ 256) j) : SS * pt (j + 3 + m) t (j + 3) ≤ a (j + 3 + m) * trm t j m S := by
  unfold trm; rw [frc_eq]
  unfold pt; rw [show j + 3 - 1 = j + 2 by omega, ends_sum (by omega) ht, ← h.tot, Nat.add_sub_cancel_left]
  have e : Nat.sub (Nat.add (Nat.mul 2 (Nat.add j 2)) 2) t = 2 * (j + 2) + 2 - t := rfl
  rw [e]
  have e' : Nat.shiftRight S.tot (Nat.mul 256 (Nat.sub (Nat.add (Nat.mul 2 (Nat.add j 2)) t) 1)) = S.tot >>> (256 * (2 * (j + 2) + t - 1)) := rfl
  rw [e']
  generalize 2 * (j + 2) + 2 - t = q
  cases q with
  | zero => rw [show wsm 0 _ 1 = 0 from rfl]; simp
  | succ q =>
      rw [show Nat.beq (q + 1) 0 = false from rfl, Bool.cond_false]
      have := Nat.mul_le_mul_left (wsm (q + 1) (S.tot >>> (256 * (2 * (j + 2) + t - 1))) 1) (RR_bound m (j + 3) (by omega))
      rw [Nat.mul_eq]
      calc _ = wsm (q + 1) (S.tot >>> (256 * (2 * (j + 2) + t - 1))) 1 * (SS * dec (2 * (j + 3) + 2) m) := by ring
        _ ≤ _ := this
        _ = _ := by rw [show Nat.add j 3 = j + 3 from rfl]; ring

theorem lp_bound {t : ℕ} (ht : 1 ≤ t) (m : ℕ) : ∀ (j : ℕ) (S : St), j + m ≤ 120 → S.OK (2 ^ 256) j →
    SS * ∑ i ∈ range (m + 1), pt (j + 3 + m) t (j + 3 + i) ≤ a (j + 3 + m) * lp t m j S := by
  induction m with
  | zero => intro j S hj h; rw [sum_range_one]; exact trm_bound ht (by omega) h
  | succ m ih =>
      intro j S hj h
      obtain ⟨S', h', hn⟩ := nx_ok h
      have e : lp t (m + 1) j S = trm t j (m + 1) S + nx (2 ^ 256) S fun S' => lp t m (j + 1) S' := rfl
      rw [e, hn, sum_range_succ', Nat.mul_add, Nat.mul_add, add_comm]
      refine Nat.add_le_add (trm_bound ht (by omega) h) ?_
      have := ih (j + 1) S' (by omega) h'
      rw [show j + 1 + 3 + m = j + 3 + (m + 1) by ring] at this
      refine le_trans (le_of_eq ?_) this
      congr 1; exact sum_congr rfl fun i _ => by rw [show j + 3 + (i + 1) = j + 1 + 3 + i by ring]

/-- the check for one `n`, with the threshold `t` -/
noncomputable def chk (n t : ℕ) : Bool :=
  frc (Nat.add (Nat.mul SS t) (Nat.mul 8 (lp t (Nat.sub n 3) 0 (ini (2 ^ 256))))) fun U =>
    Nat.ble (Nat.mul 25 (Nat.add (Nat.mul (Nat.mul U U) (al n)) (Nat.mul (Nat.mul 56 (Nat.pow n 2)) (Nat.pow SS 2)))) (Nat.mul (Nat.mul (Nat.mul 56 (Nat.pow n 2)) (Nat.pow SS 2)) (al n))

theorem path_le_two {t : ℕ} (ht : 4 ≤ t) : ∑ᶠ w ∈ paths (2 - 1), (ends w + 2 - t).toNat = 0 := by
  rw [finsum_mem_eq_finite_toFinset_sum _ (paths_finite _)]
  refine sum_eq_zero fun w hw => ?_
  have h := (mem_pth.mp (show w ∈ pth (2 - 1) from hw)).1
  have h1 := exw_ends w; have h2 := exw_le w; rw [h] at h1 h2; omega

theorem finite_bound {n t : ℕ} (h12 : 12 ≤ n) (hn : n ≤ 120) (ht : 4 ≤ t) (hc : chk n t = true) {F : Finset (Finset Cell)} (hF : IsFence n F) {R : Finset Cell} (hR : IsRegion F R) :
    25 * R.card ≤ n ^ 2 * F.card ^ 2 := by
  unfold chk at hc; rw [frc_eq] at hc
  have hc := Nat.le_of_ble_eq_true hc
  obtain ⟨m, rfl⟩ : ∃ m, n = 0 + 3 + m := ⟨n - 3, by omega⟩
  rw [show Nat.sub (0 + 3 + m) 3 = m by change 0 + 3 + m - 3 = m; omega] at hc
  have h80 : 80 ≤ al (0 + 3 + m) := by
    have e : al (0 + 3 + m) = 1903890 ^ ((0 + 3 + m - 2) / 12) * tb (0 + 3 + m - 12 * ((0 + 3 + m - 2) / 12)) := rfl
    rcases Nat.lt_or_ge (0 + 3 + m) 14 with h | h
    · have : m = 9 ∨ m = 10 := by omega
      rcases this with rfl | rfl <;> decide +kernel
    · have h1 : 1903890 ^ 1 ≤ 1903890 ^ ((0 + 3 + m - 2) / 12) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 : 0 < tb (0 + 3 + m - 12 * ((0 + 3 + m - 2) / 12)) := by
        have h : 0 + 3 + m - 12 * ((0 + 3 + m - 2) / 12) ≤ 13 := by omega
        generalize 0 + 3 + m - 12 * ((0 + 3 + m - 2) / 12) = i at h
        interval_cases i <;> decide
      rw [e]; nlinarith
  refine finish (S := SS) (by unfold SS; positivity) h80 (al_le _ (by omega)) hc hF ?_ hR
  have h1 := path_statement _ t F (by omega) hF
  have h2 := lp_bound (t := t) (by omega) m 0 _ (by omega) (ini_ok (2 ^ 256))
  have e : ∑ ℓ ∈ Icc 2 (0 + 3 + m), pt (0 + 3 + m) t ℓ = ∑ i ∈ range (m + 1), pt (0 + 3 + m) t (0 + 3 + i) := by
    have e1 : Icc 2 (0 + 3 + m) = insert 2 ((range (m + 1)).image fun i => 0 + 3 + i) := by
      ext x; simp only [mem_Icc, mem_insert, mem_image, mem_range]; constructor
      · intro h; by_cases h2 : x = 2
        · exact .inl h2
        · exact .inr ⟨x - 3, by omega, by omega⟩
      · rintro (rfl | ⟨i, _, rfl⟩) <;> omega
    rw [e1, sum_insert (by simp only [mem_image, mem_range, not_exists, not_and]; omega), sum_image fun _ _ _ _ h => by omega]
    have : pt (0 + 3 + m) t 2 = 0 := by unfold pt; rw [path_le_two ht, Nat.zero_mul]
    rw [this, zero_add]
  have h3 : SS * ∑ P ∈ F, (stat P + 2 - t) ≤ 8 * F.card * lp t m 0 (ini (2 ^ 256)) := by
    refine (Nat.mul_le_mul_left SS h1).trans ?_
    change SS * ∑ ℓ ∈ Icc 2 (0 + 3 + m), pt (0 + 3 + m) t ℓ ≤ _
    rw [e]; exact h2.trans (Nat.mul_le_mul_right _ (a_le hF))
  calc SS * ∑ P ∈ F, (stat P + 2) ≤ SS * (t * F.card + ∑ P ∈ F, (stat P + 2 - t)) := Nat.mul_le_mul_left _ (sum_split F t)
    _ = SS * t * F.card + SS * ∑ P ∈ F, (stat P + 2 - t) := by ring
    _ ≤ SS * t * F.card + 8 * F.card * lp t m 0 (ini (2 ^ 256)) := Nat.add_le_add_left h3 _
    _ = (SS * t + 8 * lp t m 0 (ini (2 ^ 256))) * F.card := by ring

end Fences.GU

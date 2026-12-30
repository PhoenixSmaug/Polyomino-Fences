import Fences.Gc1
import Fences.Linear

/-!
# Bound of the loss from the ranges of the partial sums

Thresholds at the multiples `τ/N` (`unitThresholds`). `Xs N τ l k` is the sum of the first coordinates (in the frame of the arc) of the vectors of `l` in arc `k`
with slope at most `τ/N`, `Ys` the sum of the second coordinates.
-/

namespace Fences
open Finset

def Xs (N τ : ℕ) (l : List Vec) (k : Fin 4) : ℤ := (l.map fun v => if arc v = k ∧ cC v * N ≤ τ * cA v then cA v else 0).sum
def Ys (N τ : ℕ) (l : List Vec) (k : Fin 4) : ℤ := (l.map fun v => if arc v = k ∧ cC v * N ≤ τ * cA v then cB v else 0).sum
/-- second coordinate of the sum of all vectors of arc `k`, with the sign with which it occurs in the last term of the loss identity -/
def Wsum (l : List Vec) : ℤ := (l.map fun v => if arc v = 0 ∨ arc v = 2 then cB v else - cB v).sum

theorem Xs_append (N τ : ℕ) (l m : List Vec) (k : Fin 4) : Xs N τ (l ++ m) k = Xs N τ l k + Xs N τ m k := by simp [Xs]
theorem Ys_append (N τ : ℕ) (l m : List Vec) (k : Fin 4) : Ys N τ (l ++ m) k = Ys N τ l k + Ys N τ m k := by simp [Ys]
theorem Wsum_append (l m : List Vec) : Wsum (l ++ m) = Wsum l + Wsum m := by simp [Wsum]
theorem Xs_perm {l m : List Vec} (h : l.Perm m) (N τ : ℕ) (k : Fin 4) : Xs N τ l k = Xs N τ m k := (h.map _).sum_eq
theorem Ys_perm {l m : List Vec} (h : l.Perm m) (N τ : ℕ) (k : Fin 4) : Ys N τ l k = Ys N τ m k := (h.map _).sum_eq
theorem Wsum_perm {l m : List Vec} (h : l.Perm m) : Wsum l = Wsum m := (h.map _).sum_eq

theorem fin_sum_cast (l : List Vec) (f : Vec → ℤ) (g : Vec → ℚ) (h : ∀ v, g v = f v) : ∑ i : Fin l.length, g l[i] = ((l.map f).sum : ℤ) := by
  rw [list_sum_fin]; push_cast; exact Finset.sum_congr rfl fun i _ => h _

theorem xs_unit (N : ℕ) (hN : 0 < N) (l : List Vec) (τ : Fin N) (k : Fin 4) : xs (unitThresholds N hN) l τ k = (Xs N τ l k : ℤ) := by
  unfold xs Xs
  refine fin_sum_cast l _ (fun v => ind k v * (unitThresholds N hN).I τ v * cA v) fun v => ?_
  simp only [ind, unitThresholds]; by_cases h1 : arc v = k <;> by_cases h2 : cC v * N ≤ (τ : ℕ) * cA v <;> simp [h1, h2]

theorem ys_unit (N : ℕ) (hN : 0 < N) (l : List Vec) (τ : Fin N) (k : Fin 4) : ys (unitThresholds N hN) l τ k = (Ys N τ l k : ℤ) := by
  unfold ys Ys
  refine fin_sum_cast l _ (fun v => ind k v * (unitThresholds N hN).I τ v * cB v) fun v => ?_
  simp only [ind, unitThresholds]; by_cases h1 : arc v = k <;> by_cases h2 : cC v * N ≤ (τ : ℕ) * cA v <;> simp [h1, h2]

theorem Wsum_eq (l : List Vec) : Ysum l 0 - Ysum l 1 + Ysum l 2 - Ysum l 3 = (Wsum l : ℤ) := by
  unfold Ysum Wsum
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine fin_sum_cast l _ (fun v => ind 0 v * cB v - ind 1 v * cB v + ind 2 v * cB v - ind 3 v * cB v) fun v => ?_
  simp only [ind]; generalize arc v = k; fin_cases k <;> simp

/-- the ranges: `x`-sums of two arcs differ by at most `r`, `y`-sums are at most `h` -/
structure GcBd (N τ : ℕ) (l : List Vec) (r h : ℤ) : Prop where
  x : ∀ k k', Xs N τ l k - Xs N τ l k' ≤ r
  y : ∀ k, |Ys N τ l k| ≤ h

theorem GcBd.append {N τ : ℕ} {l m : List Vec} {r h r' h' : ℤ} (a : GcBd N τ l r h) (b : GcBd N τ m r' h') : GcBd N τ (l ++ m) (r + r') (h + h') := by
  constructor
  · intro k k'; rw [Xs_append, Xs_append]; have := a.x k k'; have := b.x k k'; linarith
  · intro k; rw [Ys_append]; exact (abs_add_le _ _).trans (add_le_add (a.y k) (b.y k))

theorem GcBd.perm {N τ : ℕ} {l m : List Vec} {r h : ℤ} (a : GcBd N τ l r h) (p : l.Perm m) : GcBd N τ m r h :=
  ⟨fun k k' => by rw [← Xs_perm p, ← Xs_perm p]; exact a.x k k', fun k => by rw [← Ys_perm p]; exact a.y k⟩

theorem GcBd.mono {N τ : ℕ} {l : List Vec} {r h r' h' : ℤ} (a : GcBd N τ l r h) (hr : r ≤ r') (hh : h ≤ h') : GcBd N τ l r' h' :=
  ⟨fun k k' => (a.x k k').trans hr, fun k => (a.y k).trans hh⟩

theorem four_sq (x : Fin 4 → ℚ) (r : ℚ) (h : ∀ k k', x k - x k' ≤ r) : 4 * ∑ k, x k ^ 2 - (∑ k, x k) ^ 2 ≤ 4 * r ^ 2 := by
  have m : ∃ c, ∀ k, c ≤ x k ∧ x k ≤ c + r := by
    obtain ⟨k0, _, hk⟩ := Finset.exists_min_image (univ : Finset (Fin 4)) x ⟨0, by simp⟩
    exact ⟨x k0, fun k => ⟨hk k (by simp), by linarith [h k k0]⟩⟩
  obtain ⟨c, hc⟩ := m
  -- centre c + r/2: every deviation is at most r/2
  have s : ∀ k, (x k - (c + r / 2)) ^ 2 ≤ (r / 2) ^ 2 := fun k => by
    rw [← sub_nonneg]
    have : (r / 2) ^ 2 - (x k - (c + r / 2)) ^ 2 = (x k - c) * (c + r - x k) := by ring
    rw [this]; exact mul_nonneg (by linarith [(hc k).1]) (by linarith [(hc k).2])
  have e : 4 * ∑ k, x k ^ 2 - (∑ k, x k) ^ 2 = 4 * ∑ k, (x k - (c + r / 2)) ^ 2 - (∑ k, (x k - (c + r / 2))) ^ 2 := by
    simp only [Fin.sum_univ_four]; ring
  rw [e]
  have := sq_nonneg (∑ k, (x k - (c + r / 2)))
  have := Finset.sum_le_sum fun k (_ : k ∈ (univ : Finset (Fin 4))) => s k
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  push_cast at this; nlinarith

/-- number of thresholds from the slope `C/A` on -/
theorem count_high (N A C : ℕ) (hA : 0 < A) (hC : C ≤ A) :
    (A : ℚ) * ∑ τ ∈ range N, (if C * N ≤ τ * A then (1 : ℚ) else 0) ≤ (A - C) * N := by
  obtain ⟨m, h1, h2⟩ : ∃ m, C * N ≤ m * A ∧ ∀ τ, C * N ≤ τ * A → m ≤ τ := by
    have : ∃ m, C * N ≤ m * A := ⟨C * N, Nat.le_mul_of_pos_right _ hA⟩
    classical exact ⟨Nat.find this, Nat.find_spec this, fun τ h => Nat.find_min' this h⟩
  have hm : m ≤ N := h2 N (by rw [mul_comm]; exact Nat.mul_le_mul_left _ hC)
  rw [Finset.sum_boole]
  have : (range N).filter (fun τ => C * N ≤ τ * A) ⊆ Finset.Ico m N := fun τ h => by
    simp only [mem_filter, mem_range, mem_Ico] at h ⊢; exact ⟨h2 τ h.2, h.1⟩
  have c := Finset.card_le_card this
  rw [Nat.card_Ico] at c
  have c' : ((#((range N).filter (fun τ => C * N ≤ τ * A)) : ℕ) : ℚ) ≤ N - m := by rw [← Nat.cast_sub hm]; exact_mod_cast c
  have h1' : (C * N : ℚ) ≤ m * A := by exact_mod_cast h1
  have hA' : (0 : ℚ) ≤ A := by positivity
  nlinarith [mul_le_mul_of_nonneg_left c' hA']

theorem dt_le {N : ℕ} (hN : 0 < N) (τ : Fin N) (h : (τ : ℕ) ≠ 0) : (unitThresholds N hN).dt τ * ((τ : ℕ) : ℚ) ^ 2 ≤ N ^ 2 := by
  have t : (0 : ℚ) < (τ : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero h
  simp only [unitThresholds, h, ite_false]
  have : (N : ℚ) * (N / (τ : ℕ) - N / ((τ : ℕ) + 1)) * ((τ : ℕ) : ℚ) ^ 2 = N ^ 2 * (((τ : ℕ) : ℚ) / ((τ : ℕ) + 1)) := by field_simp; ring
  rw [this]
  exact mul_le_of_le_one_right (by positivity) (by rw [div_le_one (by positivity)]; linarith)

/-! ### Euclidean norms of the deviations -/

theorem tri {ι : Type} [Fintype ι] (f g : ι → ℚ) {r s : ℚ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hf : ∑ i, f i ^ 2 ≤ r ^ 2) (hg : ∑ i, g i ^ 2 ≤ s ^ 2) :
    ∑ i, (f i + g i) ^ 2 ≤ (r + s) ^ 2 := by
  have cs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset ι) f g
  have f0 : 0 ≤ ∑ i, f i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have g0 : 0 ≤ ∑ i, g i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 : (∑ i, f i * g i) ^ 2 ≤ (r * s) ^ 2 := cs.trans (by rw [mul_pow]; exact mul_le_mul hf hg g0 (sq_nonneg r))
  have h2 : ∑ i, f i * g i ≤ r * s := (abs_le_of_sq_le_sq' h1 (mul_nonneg hr hs)).2
  have e : ∑ i, (f i + g i) ^ 2 = ∑ i, f i ^ 2 + 2 * ∑ i, f i * g i + ∑ i, g i ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [e]; nlinarith

/-- the six differences of four numbers -/
def dif6 (x : Fin 4 → ℚ) : Fin 6 → ℚ := ![x 0 - x 1, x 0 - x 2, x 0 - x 3, x 1 - x 2, x 1 - x 3, x 2 - x 3]
theorem dif6_sq (x : Fin 4 → ℚ) : ∑ i, dif6 x i ^ 2 = 4 * ∑ k, x k ^ 2 - (∑ k, x k) ^ 2 := by
  simp [dif6, Fin.sum_univ_succ]; ring
theorem tri4 (x y : Fin 4 → ℚ) {r s : ℚ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hx : 4 * ∑ k, x k ^ 2 - (∑ k, x k) ^ 2 ≤ r ^ 2) (hy : 4 * ∑ k, y k ^ 2 - (∑ k, y k) ^ 2 ≤ s ^ 2) :
    4 * ∑ k, (x k + y k) ^ 2 - (∑ k, (x k + y k)) ^ 2 ≤ (r + s) ^ 2 := by
  rw [← dif6_sq] at hx hy ⊢
  refine le_trans (le_of_eq ?_) (tri _ _ hr hs hx hy)
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1; fin_cases i <;> simp [dif6] <;> ring

/-- `r / 4` bounds the Euclidean norm of the deviations of the `x`-sums from their mean (up to the units), `h` that of the `y`-sums -/
structure GcQ (N τ : ℕ) (l : List Vec) (r h : ℚ) : Prop where
  r0 : 0 ≤ r
  h0 : 0 ≤ h
  x : 4 * ∑ k, (Xs N τ l k : ℚ) ^ 2 - (∑ k, (Xs N τ l k : ℚ)) ^ 2 ≤ r ^ 2
  y : ∑ k, (Ys N τ l k : ℚ) ^ 2 ≤ h ^ 2

theorem GcQ.append {N τ : ℕ} {l m : List Vec} {r h r' h' : ℚ} (a : GcQ N τ l r h) (b : GcQ N τ m r' h') : GcQ N τ (l ++ m) (r + r') (h + h') := by
  refine ⟨add_nonneg a.r0 b.r0, add_nonneg a.h0 b.h0, ?_, ?_⟩
  · simp only [Xs_append]; push_cast; exact tri4 _ _ a.r0 b.r0 a.x b.x
  · simp only [Ys_append]; push_cast; exact tri _ _ a.h0 b.h0 a.y b.y

theorem GcQ.perm {N τ : ℕ} {l m : List Vec} {r h : ℚ} (a : GcQ N τ l r h) (p : l.Perm m) : GcQ N τ m r h :=
  ⟨a.r0, a.h0, by simp only [← Xs_perm p]; exact a.x, by simp only [← Ys_perm p]; exact a.y⟩

theorem GcQ.mono {N τ : ℕ} {l : List Vec} {r h r' h' : ℚ} (a : GcQ N τ l r h) (hr : r ≤ r') (hh : h ≤ h') : GcQ N τ l r' h' :=
  ⟨a.r0.trans hr, a.h0.trans hh, a.x.trans (pow_le_pow_left₀ a.r0 hr 2), a.y.trans (pow_le_pow_left₀ a.h0 hh 2)⟩

/-- from ranges to norms -/
theorem toQ {N τ : ℕ} {l : List Vec} {r : ℤ} {h : ℚ} (hx : ∀ k k', Xs N τ l k - Xs N τ l k' ≤ r) (hy : ∀ k, |(Ys N τ l k : ℚ)| ≤ h) : GcQ N τ l (2 * r) (2 * h) := by
  have r0 : (0 : ℚ) ≤ r := by have := hx 0 0; rw [sub_self] at this; exact_mod_cast this
  have h0 : 0 ≤ h := (abs_nonneg _).trans (hy 0)
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · refine (four_sq (fun k => (Xs N τ l k : ℚ)) r fun k k' => by exact_mod_cast hx k k').trans (le_of_eq (by ring))
  · have := Finset.sum_le_sum fun k (_ : k ∈ (univ : Finset (Fin 4))) => sq_le_sq' (abs_le.mp (hy k)).1 (abs_le.mp (hy k)).2
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    push_cast at this; linarith

theorem GcBd.toQ0 {N τ : ℕ} {l : List Vec} (b : GcBd N τ l 0 0) : GcQ N τ l 0 0 := by
  have := toQ (h := 0) b.x fun k => by exact_mod_cast b.y k
  simpa using this

/-- **Bound of the loss** by `6.75 n²`. `(A, C)` is the class `(α, β)`, doubled. Three ranges of slopes: below `1/3`, up to `C/A`, and above. -/
theorem loss_le (n A C : ℕ) (hn : 50 ≤ n) (hA : n ≤ A) (hC : A = C + 2) (B : Fin 4 → List Vec) (hB : FourArcs B) (l : List Vec)
    (hl : l = B 0 ++ B 1 ++ (B 2 ++ B 3)) (h0 : l.sum = 0)
    (low1 : ∀ N τ : ℕ, 0 < N → 3 * τ < N → GcQ N τ l (4 * n) (4 * n * τ / N))
    (low2 : ∀ N τ : ℕ, 0 < N → N ≤ 3 * τ → τ * A < C * N → GcQ N τ l (12.49 * n) (7.25 * n * τ / N))
    (high : ∀ N τ : ℕ, 0 < N → τ < N → GcQ N τ l (37.4 * n) (17.2 * n))
    (hW : |Wsum l| ≤ 4 * n + 1) : Phi l + 32 * n ≤ 8 * area2 l + 432 * (n : ℤ) ^ 2 := by
  obtain ⟨N, hN, hd⟩ := exists_denominator l
  let θ := unitThresholds N hN
  have key := lossEq θ l h0 hd (by subst hl; exact sorted_halves B hB h0)
  have Nq : (0 : ℚ) < N := by exact_mod_cast hN
  have nq : (50 : ℚ) ≤ n := by exact_mod_cast hn
  have Aq : (n : ℚ) ≤ A := by exact_mod_cast hA
  have Cq : (A : ℚ) = C + 2 := by exact_mod_cast hC
  have n2 : (0 : ℚ) ≤ (n : ℚ) ^ 2 := sq_nonneg _
  -- the second term for a bound proportional to the slope
  have ylow : ∀ (τ : Fin N) (c : ℚ), 0 ≤ c → ∑ k, ys θ l τ k ^ 2 ≤ (c * n * (τ : ℕ) / N) ^ 2 → θ.dt τ * ∑ k, ys θ l τ k ^ 2 ≤ c ^ 2 * (n : ℚ) ^ 2 := by
    intro τ c hc hy
    refine (mul_le_mul_of_nonneg_left hy (θ.dt_nonneg τ)).trans ?_
    by_cases t0 : (τ : ℕ) = 0
    · have : θ.dt τ = 0 := by simp [θ, unitThresholds, t0]
      rw [this, zero_mul]; positivity
    have d : θ.dt τ * ((τ : ℕ) : ℚ) ^ 2 ≤ N ^ 2 := dt_le hN τ t0
    have e : θ.dt τ * (c * n * (τ : ℕ) / N) ^ 2 = c ^ 2 * (n : ℚ) ^ 2 * ((θ.dt τ * ((τ : ℕ) : ℚ) ^ 2) / N ^ 2) := by field_simp
    rw [e]
    exact mul_le_of_le_one_right (by positivity) (by rw [div_le_one (by positivity)]; exact d)
  have step : ∀ τ : Fin N, (4 * ∑ k, xs θ l τ k ^ 2 - (∑ k, xs θ l τ k) ^ 2) + 4 * (θ.dt τ * ∑ k, ys θ l τ k ^ 2)
      ≤ 80 * (n : ℚ) ^ 2 + 287 * (n : ℚ) ^ 2 * (if 1 * N ≤ (τ : ℕ) * 3 then (1 : ℚ) else 0) + 2320 * (n : ℚ) ^ 2 * (if C * N ≤ (τ : ℕ) * A then (1 : ℚ) else 0) := by
    intro τ
    have conv : ∀ {r h : ℚ}, GcQ N τ l r h → 4 * ∑ k, xs θ l τ k ^ 2 - (∑ k, xs θ l τ k) ^ 2 ≤ r ^ 2 ∧ ∑ k, ys θ l τ k ^ 2 ≤ h ^ 2 := by
      intro r h b; simp only [θ, xs_unit, ys_unit]; exact ⟨b.x, b.y⟩
    by_cases c : C * N ≤ (τ : ℕ) * A
    · have c1 : 1 * N ≤ (τ : ℕ) * 3 := by
        have : A * N ≤ (τ * 3) * A := by nlinarith
        have : N * A ≤ (τ * 3) * A := by linarith
        rw [one_mul]; exact Nat.le_of_mul_le_mul_right this (by omega)
      obtain ⟨x, y⟩ := conv (high N τ hN τ.2)
      have t0 : (τ : ℕ) ≠ 0 := by
        rintro h; rw [h, zero_mul] at c1; omega
      have d := dt_le hN τ t0
      have tq : (0 : ℚ) < (τ : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero t0
      have c' : (C * N : ℚ) ≤ (τ : ℕ) * A := by exact_mod_cast c
      -- N ≤ (25/24) τ
      have r : (24 * N : ℚ) ≤ 25 * (τ : ℕ) := by
        have h24 : (24 * A : ℚ) ≤ 25 * C := by linarith
        have Cp : (0 : ℚ) < C := by linarith
        have : (24 * N * C : ℚ) ≤ 25 * (τ : ℕ) * C := by nlinarith
        exact le_of_mul_le_mul_right this Cp
      have d2 : 576 * θ.dt τ ≤ 625 := by
        have : (24 * N : ℚ) ^ 2 ≤ (25 * (τ : ℕ)) ^ 2 := pow_le_pow_left₀ (by positivity) r 2
        have p : (0 : ℚ) < ((τ : ℕ) : ℚ) ^ 2 := by positivity
        refine le_of_mul_le_mul_right ?_ p
        have d' : θ.dt τ * ((τ : ℕ) : ℚ) ^ 2 ≤ N ^ 2 := d
        nlinarith
      have y2 : θ.dt τ * ∑ k, ys θ l τ k ^ 2 ≤ 625 / 576 * (17.2 * n) ^ 2 :=
        mul_le_mul (by linarith) y (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
      rw [ite_eq_left c, ite_eq_left c1]; norm_num at x y2 ⊢; nlinarith
    · rw [ite_eq_right c]
      by_cases c1 : 1 * N ≤ (τ : ℕ) * 3
      · obtain ⟨x, y⟩ := conv (low2 N τ hN (by omega) (by omega))
        have y2 := ylow τ _ (by norm_num) y
        rw [ite_eq_left c1]; norm_num at x y2 ⊢; nlinarith
      · obtain ⟨x, y⟩ := conv (low1 N τ hN (by omega))
        have y2 := ylow τ _ (by norm_num) y
        rw [ite_eq_right c1]; norm_num at x y2 ⊢; nlinarith
  have tot := Finset.sum_le_sum fun τ (_ : τ ∈ (univ : Finset (Fin N))) => step τ
  have ch := count_high N A C (by omega) (by omega)
  have ch1 := count_high N 3 1 (by omega) (by omega)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at tot
  rw [Fin.sum_univ_eq_sum_range (fun τ => if C * N ≤ τ * A then (1 : ℚ) else 0) N, Fin.sum_univ_eq_sum_range (fun τ => if 1 * N ≤ τ * 3 then (1 : ℚ) else 0) N] at tot
  set H := ∑ τ ∈ range N, (if C * N ≤ τ * A then (1 : ℚ) else 0) with hH
  set H' := ∑ τ ∈ range N, (if 1 * N ≤ τ * 3 then (1 : ℚ) else 0) with hH'
  have H0 : 0 ≤ H := Finset.sum_nonneg fun τ _ => by split_ifs <;> norm_num
  have H1 : (n : ℚ) * H ≤ 2 * N := by
    have := mul_le_mul_of_nonneg_right Aq H0
    have e : (A - C : ℚ) = 2 := by linarith
    rw [e] at ch; linarith
  have eds : ∑ j, θ.ds j * (4 * ∑ k, xs θ l j k ^ 2 - (∑ k, xs θ l j k) ^ 2) = ∑ j, (4 * ∑ k, xs θ l j k ^ 2 - (∑ k, xs θ l j k) ^ 2) :=
    Finset.sum_congr rfl fun j _ => one_mul _
  rw [eds, Wsum_eq] at key
  have W2 : ((Wsum l : ℤ) : ℚ) ^ 2 ≤ (4 * n + 1) ^ 2 := by
    have := abs_le.mp hW; refine sq_le_sq' ?_ ?_ <;> [exact_mod_cast this.1; exact_mod_cast this.2]
  have eQ : θ.Q = N := rfl
  rw [eQ] at key
  simp only [card_univ, Fintype.card_fin, nsmul_eq_mul] at tot
  have nH : (n : ℚ) ^ 2 * H ≤ 2 * N * n := by nlinarith
  have nH' : (n : ℚ) ^ 2 * H' ≤ (n : ℚ) ^ 2 * (2 / 3 * N) := mul_le_mul_of_nonneg_left (by push_cast at ch1; linarith) n2
  have fin : (N : ℚ) * (Phi l + 32 * n) ≤ N * (8 * area2 l + 432 * (n : ℚ) ^ 2) := by
    have w := mul_le_mul_of_nonneg_left W2 Nq.le
    have q : (N : ℚ) * n * 50 ≤ N * n * n := mul_le_mul_of_nonneg_left nq (by positivity)
    have q1 : (N : ℚ) * 50 ≤ N * n := mul_le_mul_of_nonneg_left nq Nq.le
    nlinarith
  exact_mod_cast le_of_mul_le_mul_left fin Nq

end Fences

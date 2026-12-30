import Fences.GrF

/-!
# The ring lemma
-/

namespace Fences
open Finset

variable {n N : ℕ} {P : ℕ → Finset Cell} {a : ℕ → Dart} {k : ℕ → ℕ} {s t : ℕ → ℕ}

theorem cyc_all {N : ℕ} {p : ℕ → Prop} (hs : ∀ i < N, p i → p ((i + 1) % N)) {x : ℕ} (hx : x < N) (h : p x) : ∀ i < N, p i := by
  have up : ∀ y, y < N → p y → ∀ m, y + m < N → p (y + m) := by
    intro y _ hy m
    induction m with
    | zero => exact fun _ => hy
    | succ m ih =>
      intro hm
      have := hs _ (by omega) (ih (by omega))
      rwa [Nat.mod_eq_of_lt (by omega)] at this
  have h1 : p (N - 1) := by have := up x hx h (N - 1 - x) (by omega); rwa [show x + (N - 1 - x) = N - 1 by omega] at this
  have h0 : p 0 := by
    have := hs _ (by omega) h1
    rwa [Nat.sub_add_cancel (by omega), Nat.mod_self] at this
  intro i hi
  have := up 0 (by omega) h0 i (by omega); rwa [Nat.zero_add] at this

/-- **The kept walk goes around one region.** -/
theorem Cut.region (c : Cut N P a k s t) (h : IsRing n N P a k)
    (hadj : ∀ i < N, ∀ j < N, i ≠ j → j ≠ (i + 1) % N → i ≠ (j + 1) % N → ∀ c ∈ P i, ∀ d ∈ P j, ¬ Adj4 c d)
    (hpos : 0 < ar (Kp N P a s t).val) : ∃ R, IsRegion ((range N).image P) R ∧ ar (Kp N P a s t).val = 2 * R.card := by
  classical
  have h0 : 0 < N := by have := h.four; omega
  obtain ⟨u, hL⟩ := c.loop_Kp h
  obtain ⟨D, d1, d2, d3, -, d5⟩ := hL.inside (by obtain ⟨x, hx⟩ := (h.piece 0 h0).2.1; exact ⟨x, mem_cov.mpr ⟨0, h0, hx⟩⟩)
  obtain ⟨d5, d6⟩ := d5 hpos
  have memK : ∀ i < N, ∀ j, t i + 1 ≤ j → j < s i → It (P i) (a i) j ∈ Kp N P a s t := fun i hi j h1 h2 => Fences.mem_Ch.mpr ⟨i, hi, j, h1, h2, rfl⟩
  have lD : ∀ d ∈ Kp N P a s t, lc d ∈ D := by
    intro d hd
    refine d6 _ ?_
    obtain ⟨i, hi, j, h1, h2, rfl⟩ := Fences.mem_Ch.mp hd
    have := hL.jump (d := It (P i) (a i) j) (mem_cov.mpr ⟨i, hi, (h.bd hi j).1⟩)
      (fun h' => by obtain ⟨m, hm, h'⟩ := mem_cov.mp h'; exact c.free h hadj hi hm h1 h2 h')
    rwa [ite_eq_left (Finset.mem_val.mpr hd)] at this
  obtain ⟨x0, hx0⟩ : D.Nonempty := by rw [← Finset.card_pos]; omega
  obtain ⟨d0, hd0, _⟩ := d3 x0 hx0
  rw [Finset.mem_val] at hd0
  let Rch : Cell → Prop := Relation.ReflTransGen (fun a b => a ∈ D ∧ b ∈ D ∧ Adj8 a b) (lc d0)
  let G : Cell → Prop := fun v => ∃ q, quad v q ∈ D ∧ Rch (quad v q)
  have near : ∀ v q q', quad v q ∈ D → quad v q' ∈ D → Rch (quad v q) → Rch (quad v q') := by
    intro v q q' h1 h2 h3
    rcases adj8_vertex' v q q' with e | e
    · rw [← e]; exact h3
    · exact h3.tail ⟨h1, h2, e⟩
  have stp : ∀ d ∈ Kp N P a s t, G d.1 → Rch (lc d) ∧ G (dest d) := by
    rintro d hd ⟨q, q1, q2⟩
    have h1 := lD d hd
    have h2 : Rch (lc d) := near d.1 q d.2 q1 h1 q2
    exact ⟨h2, d.2 + 1, by rw [← lc_dest]; exact h1, by rw [← lc_dest]; exact h2⟩
  have run : ∀ i < N, ∀ x, t i + 1 ≤ x → G (It (P i) (a i) x).1 → ∀ y, x ≤ y → y ≤ s i → G (It (P i) (a i) y).1 := by
    intro i hi x hx hG y hxy
    induction y, hxy using Nat.le_induction with
    | base => exact fun _ => hG
    | succ y hy ih => intro h2; rw [It_start]; exact (stp _ (memK i hi y (by omega) (by omega)) (ih (by omega))).2
  have nx : ∀ i < N, G (It (P i) (a i) (s i)).1 → G (It (P ((i + 1) % N)) (a ((i + 1) % N)) (t ((i + 1) % N) + 1)).1 := fun i hi hG => by
    rw [c.next_start hi]; exact hG
  have all : ∀ i < N, G (It (P i) (a i) (t i + 1)).1 := by
    obtain ⟨i0, hi0, j0, h1, h2, e0⟩ := Fences.mem_Ch.mp hd0
    have g0 : G (It (P i0) (a i0) (j0 + 1)).1 := by
      rw [It_start, e0]
      exact ⟨d0.2 + 1, by rw [← lc_dest]; exact lD d0 hd0, by rw [← lc_dest]⟩
    exact cyc_all (p := fun i => G (It (P i) (a i) (t i + 1)).1) (fun i hi hG => nx i hi (run i hi _ le_rfl hG _ (c.cross h hi) le_rfl)) (h.lt i0)
      (nx i0 hi0 (run i0 hi0 _ (Nat.succ_le_succ (Nat.le_of_succ_le h1)) g0 _ h2 le_rfl))
  have reach : ∀ d ∈ Kp N P a s t, Rch (lc d) := by
    intro d hd
    obtain ⟨i, hi, j, h1, h2, e⟩ := Fences.mem_Ch.mp hd
    have := run i hi _ le_rfl (all i hi) j h1 h2.le
    rw [e] at this; exact (stp d hd this).1
  have sy : ∀ a b, (a ∈ D ∧ b ∈ D ∧ Adj8 a b) → (b ∈ D ∧ a ∈ D ∧ Adj8 b a) := fun a b h => ⟨h.2.1, h.1, adj8_symm h.2.2⟩
  have toD : ∀ x ∈ D, Rch x := by
    intro x hx
    obtain ⟨d, hd, _, _, hr⟩ := d3 x hx
    exact (reach d (Finset.mem_val.mp hd)).trans (rtg_symm sy hr)
  exact ⟨D, ⟨fun p hp => (d1 p hp).1, ⟨⟨x0, hx0⟩, fun p hp q hq => (rtg_symm sy (toD p hp)).trans (toD q hq)⟩, d2⟩, d5⟩

/-- the ring lemma for any ring with a positive total area; neither the number of pieces nor the sizes of the pockets matter -/
theorem IsRing.ring_region (h : IsRing n N P a k)
    (hadj : ∀ i < N, ∀ j < N, i ≠ j → j ≠ (i + 1) % N → i ≠ (j + 1) % N → ∀ c ∈ P i, ∀ d ∈ P j, ¬ Adj4 c d)
    (hpos : 0 < ringArea8 N P a k) : ∃ R, IsRegion ((range N).image P) R ∧
      ringArea8 N P a k - 8 * ∑ i ∈ range N, ((pocket (P i) (P ((i + 1) % N))).ncard : ℤ) ≤ 8 * (R.card : ℤ) := by
  obtain ⟨s, t, c⟩ := h.exists_cut
  have ha := c.area h
  have hle : ∑ i ∈ range N, ar (Lp N P a k s t i).val ≤ 2 * ∑ i ∈ range N, ((pocket (P i) (P ((i + 1) % N))).ncard : ℤ) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i hi => (c.loop_area h (mem_range.mp hi)).1
  by_cases hK : 0 < ar (Kp N P a s t).val
  · obtain ⟨R, hR, e⟩ := c.region h hadj hK
    exact ⟨R, hR, by omega⟩
  · have : ∃ i ∈ range N, 0 < ar (Lp N P a k s t i).val := by
      by_contra hcon; push Not at hcon
      have := Finset.sum_nonpos hcon; omega
    obtain ⟨i, hi, hi'⟩ := this
    obtain ⟨R, hR⟩ := (c.loop_area h (mem_range.mp hi)).2 hi'
    exact ⟨R, hR, by have : (0 : ℤ) ≤ R.card := Nat.cast_nonneg _; omega⟩

theorem IsRing.connected (h : IsRing n N P a k) : Connected Adj4 (cover ((range N).image P)) := by
  have h0 : 0 < N := by have := h.four; omega
  let rel : Cell → Cell → Prop := fun a b => a ∈ cover ((range N).image P) ∧ b ∈ cover ((range N).image P) ∧ Adj4 a b
  have one : ∀ i < N, ∀ p ∈ P i, ∀ q ∈ P i, Relation.ReflTransGen rel p q := fun i hi p hp q hq =>
    rtg_mono (fun a b hab => ⟨mem_cov.mpr ⟨i, hi, hab.1⟩, mem_cov.mpr ⟨i, hi, hab.2.1⟩, hab.2.2⟩) ((h.piece i hi).2.2 p hp q hq)
  obtain ⟨p0, hp0⟩ := (h.piece 0 h0).2.1
  have all : ∀ i, i < N → ∀ p ∈ P i, Relation.ReflTransGen rel p0 p := by
    intro i; induction i with
    | zero => exact fun hi p hp => one 0 hi _ hp0 _ hp
    | succ i ih =>
      intro hi p hp
      have hi2 : i < N := by omega
      have h1 := h.lc_out hi2
      rw [Nat.mod_eq_of_lt hi] at h1
      have h2 := (h.bd hi2 (k i)).1
      exact ((ih hi2 _ h2).tail ⟨mem_cov.mpr ⟨i, hi2, h2⟩, mem_cov.mpr ⟨_, hi, h1⟩, adj4_rl _⟩).trans (one _ hi _ h1 _ hp)
  refine ⟨⟨p0, mem_cov.mpr ⟨0, h0, hp0⟩⟩, fun p hp q hq => ?_⟩
  obtain ⟨i, hi, hp⟩ := mem_cov.mp hp
  obtain ⟨j, hj, hq⟩ := mem_cov.mp hq
  exact (rtg_symm (fun a b h => ⟨h.2.1, h.1, adj4_symm h.2.2⟩) (all i hi p hp)).trans (all j hj q hq)

theorem IsRing.fence (h : IsRing n N P a k) (hex : ∀ Q, IsPolyomino n Q → ∃! i, i < N ∧ Congruent Q (P i)) : IsFence n ((range N).image P) := by
  refine ⟨?_, ?_, ?_, h.connected⟩
  · intro Q hQ; obtain ⟨i, hi, rfl⟩ := mem_image.mp hQ; exact h.piece i (mem_range.mp hi)
  · intro Q hQ
    obtain ⟨i, ⟨hi, hc⟩, hu⟩ := hex Q hQ
    refine ⟨P i, ⟨mem_image.mpr ⟨i, mem_range.mpr hi, rfl⟩, hc⟩, ?_⟩
    rintro R ⟨hR, hc'⟩
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hR
    rw [hu j ⟨mem_range.mp hj, hc'⟩]
  · intro Q hQ R hR hne
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hQ
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hR
    exact h.disjoint i (mem_range.mp hi) j (mem_range.mp hj) (fun e => hne (by rw [e]))

theorem congruent_one {A B : Finset Cell} (hA : A.card = 1) (hB : B.card = 1) : Congruent A B := by
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hA
  obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp hB
  exact ⟨false, false, false, y - x, by simp [sym]⟩

/-- the ring lemma, given the bounds for the corrections -/
theorem ring_statement_of_correction : CorrectionStatement → RingStatement := by
  intro hc n N P a k h _ hex hadj harea
  refine ⟨h.fence hex, h.ring_region hadj ?_⟩
  have hN := h.four
  have hn : 2 ≤ n := by
    by_contra hcon
    have h1 := h.piece 0 (by omega); have h2 := h.piece 1 (by omega)
    have h3 := Finset.card_pos.mpr h1.2.1
    have hc1 : (P 0).card = 1 := by have := h1.1; omega
    have hc2 : (P 1).card = 1 := by have := h1.1; have := h2.1; omega
    obtain ⟨i, _, hu⟩ := hex (P 0) h1
    have e0 := hu 0 ⟨by omega, congruent_one hc1 hc1⟩
    have e1 := hu 1 ⟨by omega, congruent_one hc1 hc2⟩
    omega
  have hs : ∑ i ∈ range N, (-((n : ℤ) ^ 2 + 2 * ((n : ℤ) + 1) ^ 2)) ≤ ∑ i ∈ range N, optd (P i) (a i) (k i) :=
    Finset.sum_le_sum fun i hi => (hc n (P i) (a i) (k i) (h.piece i (mem_range.mp hi)) (h.opt i (mem_range.mp hi))).2
  rw [Finset.sum_const, card_range, nsmul_eq_mul] at hs
  unfold ringArea8
  rw [Finset.sum_add_distrib]
  have hn' : (2 : ℤ) ≤ n := by exact_mod_cast hn
  have h5 : 0 ≤ (N : ℤ) * (8 * (n : ℤ) ^ 2 - ((n : ℤ) ^ 2 + 2 * ((n : ℤ) + 1) ^ 2)) := mul_nonneg (Nat.cast_nonneg _) (by nlinarith)
  linarith

end Fences

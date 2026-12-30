import Fences.Gk8b

/-!
# Clean pieces, part 9: `CleanStatement` (Lemmas 10.2 to 10.6)
-/

namespace Fences
open Finset

theorem cnt_mono {l : List (Finset Cell × Dart × ℕ)} {w : Vec} {p q : Finset Cell × Dart × ℕ → Prop} (h : ∀ y ∈ l, cls (optV y.1 y.2.1 y.2.2) = w → p y → q y) :
    cnt l w p ≤ cnt l w q := by
  classical
  unfold cnt
  exact List.countP_mono_left fun y hy hh => by
    simp only [decide_eq_true_eq] at hh ⊢; exact ⟨hh.1, h y hy hh.1 hh.2⟩

theorem mu2_ge (L : List Vec) (e : Vec) {a c : ℕ} (hd : det (2 * (a : ℤ), 2 * (c : ℤ)) (cls e) = 0) :
    2 * (a : ℤ) * ((L.countP fun v => cls v = (2 * (a : ℤ), 2 * (c : ℤ)) : ℕ) : ℤ) ≤ mu2 L e := by
  have h := sum_gain (L.filter fun v => det (cls v) (cls e) = 0) (fun _ => 0) cA (fun v => cls v = (2 * (a : ℤ), 2 * (c : ℤ))) (2 * a)
    (fun v _ => cA_nonneg v) (fun v _ hv => by
      have hv : cls v = (2 * (a : ℤ), 2 * (c : ℤ)) := by simpa using hv
      have : cA v = 2 * a := congrArg Prod.fst hv
      omega)
  rw [List.countP_filter] at h
  have e1 : (L.countP fun v => decide (cls v = (2 * (a : ℤ), 2 * (c : ℤ))) && decide (det (cls v) (cls e) = 0)) =
      L.countP fun v => cls v = (2 * (a : ℤ), 2 * (c : ℤ)) := by
    refine List.countP_congr fun v _ => ?_
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun h => h.1, fun h => ⟨h, by rw [h]; exact hd⟩⟩
  rw [e1] at h
  simpa [mu2] using h

theorem many {n a c : ℕ} {l : List (Finset Cell × Dart × ℕ)} (hn : 50 ≤ n) (ha : a ≤ n) (h : 36 * n ^ 2 < a * cln n l a c) : 24 ≤ cln n l a c := by
  by_contra hc
  have h1 : a * cln n l a c ≤ n * 23 := Nat.mul_le_mul ha (by omega)
  nlinarith

/-- the first alternative of `HasClean.slope` -/
theorem first_alt {n a c : ℕ} {l : List (Finset Cell × Dart × ℕ)} (hn : 50 ≤ n) (ha : a ≤ n) (h : 36 * n ^ 2 < a * cln n l a c) {e : Vec}
    (hd : det (2 * (a : ℤ), 2 * (c : ℤ)) (cls e) = 0) :
    ∃ w, det w (cls e) = 0 ∧ 24 ≤ cnt l w (fun _ => True) ∧ 16 ≤ cnt l w (fun z => IsCleanOpt n (vecs l) z.1 z.2.1 z.2.2) ∧ 72 * (n : ℤ) ^ 2 < mu2 (vecs l) e := by
  have h1 := many hn ha h
  refine ⟨_, hd, h1.trans (cnt_mono fun _ _ _ _ => trivial), le_trans (by omega) h1, ?_⟩
  refine lt_of_lt_of_le ?_ (mu2_ge (vecs l) e hd)
  have h2 := h.trans_le (Nat.mul_le_mul_left a (cln_le (n := n) l a c))
  have h3 : 36 * (n : ℤ) ^ 2 < a * (((vecs l).countP fun v => cls v = (2 * (a : ℤ), 2 * (c : ℤ)) : ℕ) : ℤ) := by exact_mod_cast h2
  linarith

/-- slopes below the steep one -/
theorem below_steep {n x z : ℕ} (hn : 50 ≤ n) (h : z < x) (hs : x + z ≤ n) (hne : ¬ (x = (n + 1) / 2 ∧ z = (n - 1) / 2)) :
    z * ((n + 1) / 2) < x * ((n - 1) / 2) := by
  obtain ⟨α, β, ha, hb, h3, h4, h5, h6, -⟩ := steep_nums hn
  rw [← ha, ← hb] at hne ⊢
  subst h3
  obtain ⟨d, rfl⟩ : ∃ d, x = z + d := ⟨x - z, by omega⟩
  have : z < d * β := by
    rcases Nat.lt_or_ge 1 d with h | h
    · have := Nat.mul_le_mul_right β h; omega
    · obtain rfl : d = 1 := by omega
      omega
  nlinarith

theorem HasClean.of_good {n : ℕ} {l : List (Finset Cell × Dart × ℕ)} {X : Finset Cell} (hn : 50 ≤ n) (hG : IsGood n l X) : HasClean n l := by
  constructor
  · intro h h1 h2 h3
    obtain ⟨a, c, ha, hc⟩ : ∃ a c : ℕ, n + h = 2 * a ∧ n - h = 2 * c := ⟨(n + h) / 2, (n - h) / 2, by omega, by omega⟩
    have e : (((n : ℤ) + h, (n : ℤ) - h) : Vec) = (2 * (a : ℤ), 2 * (c : ℤ)) := by ext <;> simp only <;> omega
    rw [e]
    have hb := below_steep hn (x := a) (z := c) (by omega) (by omega) (by omega)
    have := many hn (by omega) (hG.enough hn (by omega) (by omega) (by omega) (.inl (by omega)) hb (by omega) (by omega))
    refine le_trans (by omega) (this.trans (cnt_mono fun y hy hV _ => ?_))
    have e1 : cA (optV y.1 y.2.1 y.2.2) = 2 * (a : ℤ) := congrArg Prod.fst hV
    have e2 : cC (optV y.1 y.2.1 y.2.2) = 2 * (c : ℤ) := congrArg Prod.snd hV
    exact (hG.typeE hy (by omega) (by rw [hV]; intro h; have := congrArg Prod.fst h; simp only at this; omega)).2.1
  · intro y hy hD hlt hne
    obtain ⟨o1, o2⟩ := hG.sel.options y hy
    have hE : TypeE y.1 y.2.1 y.2.2 := (hG.type y hy).resolve_right fun h => by rcases h.1 with h | h <;> omega
    obtain ⟨x, z, hV, hzx, hx, hs⟩ := hE.class o1 o2
    have e1 : cA (optV y.1 y.2.1 y.2.2) = 2 * (x : ℤ) := congrArg Prod.fst hV
    have e2 : cC (optV y.1 y.2.1 y.2.2) = 2 * (z : ℤ) := congrArg Prod.snd hV
    have hzx' : z < x := by omega
    have hb := below_steep hn hzx' hs (by rintro ⟨rfl, rfl⟩; exact hne hV)
    rcases Nat.eq_zero_or_pos z with rfl | hz
    · left
      exact first_alt hn (by omega) (hG.n40 hn) (by rw [hV]; simp [det])
    set k := n / (x + z) with hk
    have k1 : 1 ≤ k := (Nat.one_le_div_iff (by omega)).mpr hs
    have k2 : k * (x + z) ≤ n := Nat.div_mul_le_self _ _
    have k3 : n < (k + 1) * (x + z) := by rw [mul_comm]; exact Nat.lt_mul_div_succ n (by omega)
    have k4 : n < 2 * (k * x + k * z) := by nlinarith
    have k5 : k * x + k * z ≤ n := by rw [← mul_add]; exact k2
    have k6 : 1 ≤ k * z := Nat.mul_pos k1 hz
    have k7 : k * z < k * x := Nat.mul_lt_mul_of_pos_left hzx' k1
    have k8 : k * z * ((n + 1) / 2) < k * x * ((n - 1) / 2) := by rw [mul_assoc, mul_assoc]; exact Nat.mul_lt_mul_of_pos_left hb k1
    clear_value k
    -- the two special classes
    have special : ∀ c, (c = 1 ∨ c = 2 ∧ n % 2 = 1) → x = n - c → z = c →
        ((∀ z ∈ l, det (cls (optV z.1 z.2.1 z.2.2)) (cls (optV y.1 y.2.1 y.2.2)) = 0 → cls (optV z.1 z.2.1 z.2.2) = cls (optV y.1 y.2.1 y.2.2)) ∧
        cnt l (cls (optV y.1 y.2.1 y.2.2)) (fun z => ¬ IsCleanOpt n (vecs l) z.1 z.2.1 z.2.2) + 16 ≤
          cnt l (cls (optV y.1 y.2.1 y.2.2)) (fun z => IsCleanOpt n (vecs l) z.1 z.2.1 z.2.2)) := by
      rintro c hc rfl rfl
      rw [hV]; exact ⟨hG.lonely hn hc, hG.top hn (by tauto)⟩
    by_cases s1 : k * z = 1 ∧ k * x + 1 = n
    · right
      obtain rfl : k = 1 := Nat.dvd_one.mp ⟨z, s1.1.symm⟩
      obtain rfl : z = 1 := by omega
      exact special 1 (.inl rfl) (by omega) rfl
    by_cases s2 : k * z = 2 ∧ k * x + 2 = n
    · by_cases hodd : n % 2 = 1
      · right
        have : k = 1 ∧ z = 2 := by
          have hk2 : k ≤ 2 := by nlinarith
          obtain rfl | rfl : k = 1 ∨ k = 2 := by omega
          · omega
          · omega
        obtain ⟨rfl, rfl⟩ := this
        exact special 2 (.inr ⟨rfl, hodd⟩) (by omega) rfl
      · left
        obtain ⟨a, ha⟩ : ∃ a, k * x = 2 * a := ⟨k * x / 2, by omega⟩
        refine first_alt (a := a) (c := 1) hn (by omega) (hG.enough hn le_rfl (by omega) (by omega) (.inr ⟨rfl, by omega⟩) (below_steep hn (by omega) (by omega) (by omega))
          (by omega) (by omega)) ?_
        rw [hV]; simp only [det]
        have h1 : k * (a * z) = k * x := by rw [ha, ← mul_assoc, mul_comm k a, mul_assoc, s2.1, mul_comm]
        have h2 : a * z = x := Nat.eq_of_mul_eq_mul_left k1 h1
        have h3 : (a : ℤ) * z = x := by exact_mod_cast h2
        push_cast; linarith
    · left
      refine first_alt (a := k * x) (c := k * z) hn (by omega) (hG.enough hn k6 k7 k5 (.inl k4) k8 s1 s2) ?_
      rw [hV]; simp only [det]; push_cast; ring

/-- **Lemmas 10.2 to 10.6** -/
theorem clean_statement : CleanStatement := fun _ _ _ hn hG => HasClean.of_good hn hG

end Fences

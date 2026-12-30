import Fences.Gk6

/-!
# Clean pieces, part 7a: the numbers

`Num n a c`: there is a family of pieces with the class `(a, c)` that is large enough.
-/

namespace Fences
open Finset

def Num (n a c : ℕ) : Prop := ∃ κ k r i0 len H q, FamOK n a c k r i0 len H q ∧ (κ = 4 ∨ κ = 2 ∧ 0 < c ∧ c + 2 ≤ a) ∧
  κ * (36 * n ^ 2 + a) < a * ((a - 3 + k).choose k * (a - 2 - len).choose r)

theorem ch1 (N : ℕ) : (N + 1).choose 1 = N + 1 := Nat.choose_one_right _
theorem ch_mul (N k : ℕ) : (N + k).choose k * k.factorial = (N + 1).ascFactorial k := by
  rw [Nat.ascFactorial_eq_factorial_mul_choose, mul_comm]
theorem ch2 (N : ℕ) : (N + 2).choose 2 * 2 = (N + 1) * (N + 2) := by have := ch_mul N 2; simp [Nat.ascFactorial, Nat.factorial] at this; linarith
theorem ch3 (N : ℕ) : (N + 3).choose 3 * 6 = (N + 1) * (N + 2) * (N + 3) := by have := ch_mul N 3; simp [Nat.ascFactorial, Nat.factorial] at this; linarith
theorem ch4 (N : ℕ) : (N + 4).choose 4 * 24 = (N + 1) * (N + 2) * (N + 3) * (N + 4) := by have := ch_mul N 4; simp [Nat.ascFactorial, Nat.factorial] at this; linarith
theorem ch5 (N : ℕ) : (N + 5).choose 5 * 120 = (N + 1) * (N + 2) * (N + 3) * (N + 4) * (N + 5) := by
  have := ch_mul N 5; simp [Nat.ascFactorial, Nat.factorial] at this; linarith
theorem ch7 (N : ℕ) : (N + 7).choose 7 * 5040 = (N + 1) * (N + 2) * (N + 3) * (N + 4) * (N + 5) * (N + 6) * (N + 7) := by
  have := ch_mul N 7; simp [Nat.ascFactorial, Nat.factorial] at this; linarith

theorem num_ge10 {n a c : ℕ} (hn : 50 ≤ n) (hc : 10 ≤ c) (hca : c < a) (h1 : a + c ≤ n) (h2 : n < 2 * (a + c)) : Num n a c := by
  refine ⟨4, 7, 0, 2, a - 3, 3, n - a - c, ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, fun i _ _ => by omega⟩, .inl rfl, ?_⟩
  obtain ⟨x, rfl⟩ : ∃ x, a = x + 14 := ⟨a - 14, by omega⟩
  have hs : n ^ 2 ≤ (4 * x + 53) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h := ch7 (x + 11)
  rw [show x + 14 - 3 + 7 = x + 11 + 7 by omega, Nat.choose_zero_right, mul_one]
  generalize (x + 11 + 7).choose 7 = C at *
  have key : 5040 * (4 * (36 * (4 * x + 53) ^ 2 + (x + 14))) < (x + 14) * (C * 5040) := by
    rw [h]; ring_nf; omega
  nlinarith

theorem num_59 {n a c : ℕ} (hn : 50 ≤ n) (hc : 5 ≤ c) (hc' : c ≤ 9) (hca : c < a) (h1 : a + c ≤ n) (h2 : n < 2 * (a + c)) : Num n a c := by
  refine ⟨2, 5, 0, a / 2 - 2, 5, a / 2 - 2, n - a - c, ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, fun i _ _ => by omega⟩,
    .inr ⟨rfl, by omega, by omega⟩, ?_⟩
  obtain ⟨x, rfl⟩ : ∃ x, a = x + 17 := ⟨a - 17, by omega⟩
  have hs : n ^ 2 ≤ (2 * x + 51) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h := ch5 (x + 14)
  rw [show x + 17 - 3 + 5 = x + 14 + 5 by omega, Nat.choose_zero_right, mul_one]
  generalize (x + 14 + 5).choose 5 = C at *
  have key : 120 * (2 * (36 * (2 * x + 51) ^ 2 + (x + 17))) < (x + 17) * (C * 120) := by
    rw [h]; ring_nf; omega
  nlinarith

theorem num_4 {n a : ℕ} (hn : 50 ≤ n) (h1 : a + 4 ≤ n) (h2 : n < 2 * (a + 4)) : Num n a 4 := by
  refine ⟨2, 4, 0, a / 2 - 1, 3, a / 2 - 1, n - a - 4, ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, fun i _ _ => by omega⟩,
    .inr ⟨rfl, by omega, by omega⟩, ?_⟩
  obtain ⟨x, rfl⟩ : ∃ x, a = x + 22 := ⟨a - 22, by omega⟩
  have hs : n ^ 2 ≤ (2 * x + 51) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h := ch4 (x + 19)
  rw [show x + 22 - 3 + 4 = x + 19 + 4 by omega, Nat.choose_zero_right, mul_one]
  generalize (x + 19 + 4).choose 4 = C at *
  have key : 24 * (2 * (36 * (2 * x + 51) ^ 2 + (x + 22))) < (x + 22) * (C * 24) := by
    rw [h]; ring_nf; omega
  nlinarith

theorem num_3 {n a : ℕ} (hn : 50 ≤ n) (h1 : a + 3 ≤ n) (h2 : n < 2 * (a + 3)) : Num n a 3 := by
  rcases Nat.eq_or_lt_of_le h1 with h0 | h0
  · refine ⟨2, 3, 0, 1, 0, 0, 0, ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, fun i _ _ => by omega⟩,
      .inr ⟨rfl, by omega, by omega⟩, ?_⟩
    obtain ⟨x, rfl⟩ : ∃ x, a = x + 47 := ⟨a - 47, by omega⟩
    obtain rfl : n = x + 50 := by omega
    have h := ch3 (x + 44)
    rw [show x + 47 - 3 + 3 = x + 44 + 3 by omega, Nat.choose_zero_right, mul_one]
    generalize (x + 44 + 3).choose 3 = C at *
    have key : 6 * (2 * (36 * (x + 50) ^ 2 + (x + 47))) < (x + 47) * (C * 6) := by
      rw [h]; ring_nf; omega
    nlinarith
  · refine ⟨2, 3, 1, a / 2 - 1, 3, a / 2 - 1, n - a - 3 - 1, ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, fun i _ _ => by omega⟩,
      .inr ⟨rfl, by omega, by omega⟩, ?_⟩
    obtain ⟨x, rfl⟩ : ∃ x, a = x + 23 := ⟨a - 23, by omega⟩
    have hs : n ^ 2 ≤ (2 * x + 51) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h := ch3 (x + 20)
    rw [show x + 23 - 3 + 3 = x + 20 + 3 by omega, Nat.choose_one_right, show x + 23 - 2 - 3 = x + 18 by omega]
    generalize (x + 20 + 3).choose 3 = C at *
    have key : 6 * (2 * (36 * (2 * x + 51) ^ 2 + (x + 23))) < (x + 23) * ((C * 6) * (x + 18)) := by
      rw [h]; ring_nf; omega
    nlinarith

theorem num_2 {n a : ℕ} (hn : 50 ≤ n) (h1 : a + 2 < n) (h2 : n < 2 * (a + 2)) : Num n a 2 := by
  rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt h1) with h0 | h0
  · refine ⟨2, 2, 1, 1, 0, 0, 0, ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, fun i _ _ => by omega⟩,
      .inr ⟨rfl, by omega, by omega⟩, ?_⟩
    obtain ⟨x, rfl⟩ : ∃ x, a = x + 47 := ⟨a - 47, by omega⟩
    obtain rfl : n = x + 50 := by omega
    have h := ch2 (x + 44)
    rw [show x + 47 - 3 + 2 = x + 44 + 2 by omega, Nat.choose_one_right, show x + 47 - 2 - 0 = x + 45 by omega]
    generalize (x + 44 + 2).choose 2 = C at *
    have key : 2 * (2 * (36 * (x + 50) ^ 2 + (x + 47))) < (x + 47) * ((C * 2) * (x + 45)) := by
      rw [h]; ring_nf; omega
    nlinarith
  · refine ⟨2, 2, 2, a / 2 - 1, 3, a / 2 - 1, n - a - 2 - 2, ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, fun i _ _ => by omega⟩,
      .inr ⟨rfl, by omega, by omega⟩, ?_⟩
    obtain ⟨x, rfl⟩ : ∃ x, a = x + 24 := ⟨a - 24, by omega⟩
    have hs : n ^ 2 ≤ (2 * x + 51) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h := ch2 (x + 21)
    have h' := ch2 (x + 17)
    rw [show x + 24 - 3 + 2 = x + 21 + 2 by omega, show x + 24 - 2 - 3 = x + 17 + 2 by omega]
    generalize (x + 21 + 2).choose 2 = C at *
    generalize (x + 17 + 2).choose 2 = D at *
    have key : 4 * (2 * (36 * (2 * x + 51) ^ 2 + (x + 24))) < (x + 24) * ((C * 2) * (D * 2)) := by
      rw [h, h']; ring_nf; omega
    nlinarith

theorem num_1 {n a : ℕ} (hn : 50 ≤ n) (h1 : a + 3 ≤ n) (h2 : n ≤ 2 * a + 2) : Num n a 1 := by
  rcases Nat.eq_or_lt_of_le h1 with h0 | h0
  · refine ⟨2, 1, 2, 1, 0, 0, 0, ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, fun i _ _ => by omega⟩,
      .inr ⟨rfl, by omega, by omega⟩, ?_⟩
    obtain ⟨x, rfl⟩ : ∃ x, a = x + 47 := ⟨a - 47, by omega⟩
    obtain rfl : n = x + 50 := by omega
    have h := ch2 (x + 43)
    rw [Nat.choose_one_right, show x + 47 - 3 + 1 = x + 45 by omega, show x + 47 - 2 - 0 = x + 43 + 2 by omega]
    generalize (x + 43 + 2).choose 2 = C at *
    have key : 2 * (2 * (36 * (x + 50) ^ 2 + (x + 47))) < (x + 47) * ((x + 45) * (C * 2)) := by
      rw [h]; ring_nf; omega
    nlinarith
  · refine ⟨2, 1, 3, a / 2 - 1, 3, a / 2 - 1, n - a - 1 - 3, ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, fun i _ _ => by omega⟩,
      .inr ⟨rfl, by omega, by omega⟩, ?_⟩
    obtain ⟨x, rfl⟩ : ∃ x, a = x + 24 := ⟨a - 24, by omega⟩
    have hs : n ^ 2 ≤ (2 * x + 50) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h := ch3 (x + 16)
    rw [Nat.choose_one_right, show x + 24 - 3 + 1 = x + 22 by omega, show x + 24 - 2 - 3 = x + 16 + 3 by omega]
    generalize (x + 16 + 3).choose 3 = C at *
    have key : 6 * (2 * (36 * (2 * x + 50) ^ 2 + (x + 24))) < (x + 24) * ((x + 22) * (C * 6)) := by
      rw [h]; ring_nf; omega
    nlinarith

theorem num_0 {n : ℕ} (hn : 50 ≤ n) : Num n (n - 4) 0 := by
  refine ⟨4, 0, 4, 1, 0, 0, 0, ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, fun i _ _ => by omega⟩, .inl rfl, ?_⟩
  obtain ⟨x, rfl⟩ : ∃ x, n = x + 50 := ⟨n - 50, by omega⟩
  have h := ch4 (x + 40)
  rw [Nat.choose_zero_right, one_mul, show x + 50 - 4 - 2 - 0 = x + 40 + 4 by omega, show x + 50 - 4 = x + 46 by omega]
  generalize (x + 40 + 4).choose 4 = C at *
  have key : 24 * (4 * (36 * (x + 50) ^ 2 + (x + 46))) < (x + 46) * (C * 24) := by
    rw [h]; ring_nf; omega
  nlinarith

/-- all classes with `2 (a + c) > n`, except `(n-2, 1)`, `(n-1, 1)`, `(n-2, 2)` and the classes `(a, 0)` -/
theorem num_all {n a c : ℕ} (hn : 50 ≤ n) (hc : 1 ≤ c) (hca : c < a) (h1 : a + c ≤ n) (h2 : n < 2 * (a + c)) (e1 : c = 1 → a + 3 ≤ n) (e2 : c = 2 → a + 2 < n) : Num n a c := by
  rcases Nat.lt_or_ge c 5 with h | h
  · obtain rfl | rfl | rfl | rfl : c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 := by omega
    · exact num_1 hn (e1 rfl) (by omega)
    · exact num_2 hn (e2 rfl) h2
    · exact num_3 hn h1 h2
    · exact num_4 hn h1 h2
  · rcases Nat.lt_or_ge c 10 with h' | h'
    · exact num_59 hn h (by omega) hca h1 h2
    · exact num_ge10 hn h' hca h1 h2

end Fences

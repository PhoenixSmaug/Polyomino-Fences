import Fences.Gu10

/-! # `12 ≤ n ≤ 100`, evaluated by the kernel -/

set_option maxRecDepth 100000
set_option Elab.async false
namespace Fences.GU
open Finset

/-- the thresholds for `n = 12, 13, …`; they need not be trusted -/
def thr : List ℕ := [17, 18, 20, 21, 23, 24, 25, 27, 28, 29, 31, 32, 33, 34, 36, 37, 39, 40, 42, 43, 44, 46, 47, 48, 49, 51, 52, 53, 55, 56, 58, 59, 61, 62, 63, 65, 66, 67, 68, 70, 71, 73, 74, 75, 77, 78, 80, 81, 82, 83, 85, 86, 87, 89, 90, 92, 93, 94, 96, 97, 98, 100, 101, 102, 104, 105, 106, 108, 109, 111, 112, 113, 115, 116, 117, 119, 120, 121, 123, 124, 126, 127, 128, 130, 131, 132, 134, 135, 136]

theorem chk_all : ((List.range 89).all fun i => Nat.ble 4 (thr.getD i 0) && chk (i + 12) (thr.getD i 0)) = true := by decide +kernel

theorem upper_mid {n : ℕ} (h12 : 12 ≤ n) (hn : n ≤ 100) {F : Finset (Finset Cell)} (hF : IsFence n F) {R : Finset Cell} (hR : IsRegion F R) :
    25 * R.card ≤ n ^ 2 * F.card ^ 2 := by
  have := List.all_eq_true.mp chk_all (n - 12) (List.mem_range.mpr (by omega))
  rw [Bool.and_eq_true, show n - 12 + 12 = n by omega] at this
  exact finite_bound h12 (by omega) (Nat.le_of_ble_eq_true this.1) this.2 hF hR

end Fences.GU

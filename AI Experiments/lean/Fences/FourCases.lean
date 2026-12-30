import Fences.FourArc
import Fences.FourData

/-!
# The three exact searches (`native_decide`; build with LIB=1, see mklib.sh)

Each theorem says: no closed sequence of vectors with these classes and multiplicities reaches the target,
`8 area2 + 8 d < 64 T` (`area2` = twice the area in doubled coordinates = 8 times the area).
-/

namespace Fences
open FourData

theorem excl4_21 : excl4 M21 d21 T21 lam21 = true := by native_decide

/-- n = 21, target 959361321970614636251 -/
theorem case_21 {vs : List Vec} (h0 : vs.sum = 0) (hM : HasClasses vs M21) :
    8 * area2 vs + 8 * (-391813391240) < 64 * 959361321970614636251 := by
  have := excl4_sound excl4_21 h0 hM
  simpa only [d21, T21, Nat.cast_ofNat] using this

theorem excl4_17a : excl4 M17a d17a T17a lam17a = true := by native_decide

/-- n = 17, target 14627764259598026 -/
theorem case_17a {vs : List Vec} (h0 : vs.sum = 0) (hM : HasClasses vs M17a) :
    8 * area2 vs + 8 * (-1556166244) < 64 * 14627764259598026 := by
  have := excl4_sound excl4_17a h0 hM
  simpa only [d17a, T17a, Nat.cast_ofNat] using this

theorem excl4_17b : excl4 M17b d17b T17b lam17b = true := by native_decide

/-- n = 17, target 14627764259598026 -/
theorem case_17b {vs : List Vec} (h0 : vs.sum = 0) (hM : HasClasses vs M17b) :
    8 * area2 vs + 8 * (-1556166292) < 64 * 14627764259598026 := by
  have := excl4_sound excl4_17b h0 hM
  simpa only [d17b, T17b, Nat.cast_ofNat] using this

end Fences

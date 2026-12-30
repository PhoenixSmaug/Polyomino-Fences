import Fences.UpperParts
import Fences.FastUpper
import Fences.LowerArr
import Fences.LayFinal
import Fences.FourArc
import Fences.G5
import Fences.G6
import Fences.UpperBig
import Fences.FinalBig

/-! The theorems that do not use `native_decide`: n = 5, 6 written out, and the general theorems. Every line must print only
`propext`, `Classical.choice`, `Quot.sound`. -/

open Fences
example : IsGreatest {a | ∃ F, IsFence 5 F ∧ IsArea F a} 128 := goal_5_kernel
example : IsGreatest {a | ∃ F, IsFence 6 F ∧ IsArea F a} 1597 := goal_6_kernel
#print axioms goal_5_kernel
#print axioms goal_6_kernel
#print axioms model
#print axioms area2_le_halves
#print axioms area2_le_Phi
#print axioms Phi_mul_le
#print axioms lossBound
#print axioms excl_sound
#print axioms upper_bound
#print axioms upper_bound_big
#print axioms optimal_of_checks_big
#print axioms excl4_sound
#print axioms upper_bound_parts
#print axioms Fast.upper_bound_fast
#print axioms lower_bound_arr
#print axioms Lay.lower_bound_lay

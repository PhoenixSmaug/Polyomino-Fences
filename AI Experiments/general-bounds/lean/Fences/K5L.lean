import Fences.Kernel
import Fences.K5U

/-! The fence for n = 5, checked in small steps by the kernel (no `native_decide`). Written by ../../lean/gen/stageL.sh; the literals need not be trusted. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option linter.all false
namespace Fences.K5
def p0 : List Cell := [(7, (-14)), (6, (-15)), (8, (-15)), (7, (-15)), (7, (-16))]
theorem hp0 : (decide (p0.length = 5) && connL p0 && (shift0 p0).all fun c => (shift0 p0).all fun e => decide (c.1 - e.1 ≤ 15) && decide (c.2 - e.2 ≤ 15)) = true := by decide +kernel
theorem hc0 : canon (shift0 p0) = 1133906004033 := by decide +kernel
def p1 : List Cell := [(10, (-14)), (11, (-14)), (9, (-15)), (10, (-15)), (11, (-15))]
theorem hp1 : (decide (p1.length = 5) && connL p1 && (shift0 p1).all fun c => (shift0 p1).all fun e => decide (c.1 - e.1 ≤ 15) && decide (c.2 - e.2 ≤ 15)) = true := by decide +kernel
theorem hc1 : canon (shift0 p1) = 1075871777 := by decide +kernel
def p2 : List Cell := [(3, (-14)), (3, (-15)), (5, (-15)), (4, (-15)), (4, (-16))]
theorem hp2 : (decide (p2.length = 5) && connL p2 && (shift0 p2).all fun c => (shift0 p2).all fun e => decide (c.1 - e.1 ≤ 15) && decide (c.2 - e.2 ≤ 15)) = true := by decide +kernel
theorem hc2 : canon (shift0 p2) = 1108379713 := by decide +kernel
def p3 : List Cell := [(14, (-12)), (13, (-12)), (13, (-13)), (12, (-14)), (13, (-14))]
theorem hp3 : (decide (p3.length = 5) && connL p3 && (shift0 p3).all fun c => (shift0 p3).all fun e => decide (c.1 - e.1 ≤ 15) && decide (c.2 - e.2 ≤ 15)) = true := by decide +kernel
theorem hc3 : canon (shift0 p3) = 1108411458 := by decide +kernel
def p4 : List Cell := [(1, (-11)), (1, (-12)), (1, (-13)), (1, (-14)), (2, (-14))]
theorem hp4 : (decide (p4.length = 5) && connL p4 && (shift0 p4).all fun c => (shift0 p4).all fun e => decide (c.1 - e.1 ≤ 15) && decide (c.2 - e.2 ≤ 15)) = true := by decide +kernel
theorem hc4 : canon (shift0 p4) = 1075842080 := by decide +kernel
def p5 : List Cell := [(14, (-9)), (15, (-9)), (15, (-10)), (14, (-11)), (15, (-11))]
theorem hp5 : (decide (p5.length = 5) && connL p5 && (shift0 p5).all fun c => (shift0 p5).all fun e => decide (c.1 - e.1 ≤ 15) && decide (c.2 - e.2 ≤ 15)) = true := by decide +kernel
theorem hc5 : canon (shift0 p5) = 1075871778 := by decide +kernel
def p6 : List Cell := [(1, (-6)), (1, (-7)), (1, (-8)), (1, (-9)), (1, (-10))]
theorem hp6 : (decide (p6.length = 5) && connL p6 && (shift0 p6).all fun c => (shift0 p6).all fun e => decide (c.1 - e.1 ≤ 15) && decide (c.2 - e.2 ≤ 15)) = true := by decide +kernel
theorem hc6 : canon (shift0 p6) = 1075842052 := by decide +kernel
def p7 : List Cell := [(13, (-5)), (13, (-6)), (14, (-6)), (14, (-7)), (14, (-8))]
theorem hp7 : (decide (p7.length = 5) && connL p7 && (shift0 p7).all fun c => (shift0 p7).all fun e => decide (c.1 - e.1 ≤ 15) && decide (c.2 - e.2 ≤ 15)) = true := by decide +kernel
theorem hc7 : canon (shift0 p7) = 1075873827 := by decide +kernel
def p8 : List Cell := [(3, (-3)), (2, (-3)), (2, (-4)), (1, (-4)), (1, (-5))]
theorem hp8 : (decide (p8.length = 5) && connL p8 && (shift0 p8).all fun c => (shift0 p8).all fun e => decide (c.1 - e.1 ≤ 15) && decide (c.2 - e.2 ≤ 15)) = true := by decide +kernel
theorem hc8 : canon (shift0 p8) = 1108379714 := by decide +kernel
def p9 : List Cell := [(11, (-2)), (12, (-2)), (13, (-2)), (13, (-3)), (13, (-4))]
theorem hp9 : (decide (p9.length = 5) && connL p9 && (shift0 p9).all fun c => (shift0 p9).all fun e => decide (c.1 - e.1 ≤ 15) && decide (c.2 - e.2 ≤ 15)) = true := by decide +kernel
theorem hc9 : canon (shift0 p9) = 1075871808 := by decide +kernel
def p10 : List Cell := [(4, (-1)), (6, (-2)), (5, (-2)), (4, (-2)), (4, (-3))]
theorem hp10 : (decide (p10.length = 5) && connL p10 && (shift0 p10).all fun c => (shift0 p10).all fun e => decide (c.1 - e.1 ≤ 15) && decide (c.2 - e.2 ≤ 15)) = true := by decide +kernel
theorem hc10 : canon (shift0 p10) = 1075872833 := by decide +kernel
def p11 : List Cell := [(8, (-1)), (7, (-2)), (8, (-2)), (9, (-2)), (10, (-2))]
theorem hp11 : (decide (p11.length = 5) && connL p11 && (shift0 p11).all fun c => (shift0 p11).all fun e => decide (c.1 - e.1 ≤ 15) && decide (c.2 - e.2 ≤ 15)) = true := by decide +kernel
theorem hc11 : canon (shift0 p11) = 1075842081 := by decide +kernel
def ps : List (List Cell) := [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11]
def ppar : Array Nat := #[0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
def w : Wit where
  y0 := (-16)
  rows := [[⟨4, 4, false⟩, ⟨7, 7, false⟩], [⟨3, 11, false⟩], [⟨1, 3, false⟩, ⟨4, 6, true⟩, ⟨7, 7, false⟩, ⟨8, 9, true⟩, ⟨10, 13, false⟩], [⟨1, 1, false⟩, ⟨2, 12, true⟩, ⟨13, 13, false⟩], [⟨1, 1, false⟩, ⟨2, 12, true⟩, ⟨13, 14, false⟩], [⟨1, 1, false⟩, ⟨2, 13, true⟩, ⟨14, 15, false⟩], [⟨1, 1, false⟩, ⟨2, 14, true⟩, ⟨15, 15, false⟩], [⟨1, 1, false⟩, ⟨2, 13, true⟩, ⟨14, 15, false⟩], [⟨1, 1, false⟩, ⟨2, 13, true⟩, ⟨14, 14, false⟩], [⟨1, 1, false⟩, ⟨2, 13, true⟩, ⟨14, 14, false⟩], [⟨1, 1, false⟩, ⟨2, 12, true⟩, ⟨13, 14, false⟩], [⟨1, 1, false⟩, ⟨2, 12, true⟩, ⟨13, 13, false⟩], [⟨1, 2, false⟩, ⟨3, 12, true⟩, ⟨13, 13, false⟩], [⟨2, 4, false⟩, ⟨5, 12, true⟩, ⟨13, 13, false⟩], [⟨4, 13, false⟩], [⟨4, 4, false⟩, ⟨8, 8, false⟩]]
  tree := #[⟨(-10), 2, 14⟩, ⟨(-11), 2, 13⟩, ⟨(-9), 2, 13⟩, ⟨(-12), 2, 12⟩, ⟨(-8), 2, 13⟩, ⟨(-13), 2, 12⟩, ⟨(-7), 2, 13⟩, ⟨(-14), 4, 6⟩, ⟨(-14), 8, 9⟩, ⟨(-6), 2, 12⟩, ⟨(-5), 2, 12⟩, ⟨(-4), 3, 12⟩, ⟨(-3), 5, 12⟩]
  par := #[0, 0, 0, 1, 2, 3, 4, 5, 5, 6, 9, 10, 11]
theorem hall : (ps.all fun p => decide (p.length = 5) && connL p && (shift0 p).all fun c => (shift0 p).all fun e => decide (c.1 - e.1 ≤ 15) && decide (c.2 - e.2 ≤ 15)) = true := by
  simp only [ps, List.all_cons, List.all_nil, Bool.and_true, hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8, hp9, hp10, hp11]
theorem hkeys : (ps.map fun p => canon (shift0 p)).Perm (repsN 5) := by
  rw [show repsN 5 = _ from hks]
  simp only [ps, List.map_cons, List.map_nil, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11]
  exact List.isPerm_iff.mp (by decide +kernel)
theorem lower : ∃ F, IsFence 5 F ∧ ∃ R, IsRegion F R ∧ R.card = 128 :=
  lower_core (ps := ps) (ppar := ppar) (w := w) (by decide) (by decide) hall hkeys (by decide +kernel) (List.isPerm_iff.mp (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (List.isPerm_iff.mp (by decide +kernel)) (by decide +kernel)
end Fences.K5

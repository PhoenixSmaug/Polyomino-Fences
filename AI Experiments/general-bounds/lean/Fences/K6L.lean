import Fences.Kernel
import Fences.K6U

/-! The fence for n = 6, checked in small steps by the kernel (no `native_decide`). Written by ../../lean/gen/stageL.sh; the literals need not be trusted. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option linter.all false
namespace Fences.K6
def p0 : List Cell := [(26, (-46)), (27, (-46)), (29, (-46)), (28, (-46)), (27, (-47)), (28, (-47))]
theorem hp0 : (decide (p0.length = 6) && connL p0 && (shift0 p0).all fun c => (shift0 p0).all fun e => decide (c.1 - e.1 ≤ 15) && decide (c.2 - e.2 ≤ 15)) = true := by decide +kernel
theorem hc0 : canon (shift0 p0) = 1101662290978 := by decide +kernel
def p1 : List Cell := [(32, (-45)), (33, (-45)), (30, (-46)), (31, (-46)), (32, (-46)), (33, (-46))]
theorem hp1 : (decide (p1.length = 6) && connL p1 && (shift0 p1).all fun c => (shift0 p1).all fun e => decide (c.1 - e.1 ≤ 15) && decide (c.2 - e.2 ≤ 15)) = true := by decide +kernel
theorem hc1 : canon (shift0 p1) = 1101662289953 := by decide +kernel
def p2 : List Cell := [(21, (-46)), (22, (-46)), (25, (-46)), (24, (-46)), (23, (-46)), (23, (-47))]
theorem hp2 : (decide (p2.length = 6) && connL p2 && (shift0 p2).all fun c => (shift0 p2).all fun e => decide (c.1 - e.1 ≤ 15) && decide (c.2 - e.2 ≤ 15)) = true := by decide +kernel
theorem hc2 : canon (shift0 p2) = 1101662261282 := by decide +kernel
def p3 : List Cell := [(35, (-44)), (36, (-44)), (34, (-45)), (36, (-45)), (35, (-45)), (35, (-46))]
theorem hp3 : (decide (p3.length = 6) && connL p3 && (shift0 p3).all fun c => (shift0 p3).all fun e => decide (c.1 - e.1 ≤ 15) && decide (c.2 - e.2 ≤ 15)) = true := by decide +kernel
theorem hc3 : canon (shift0 p3) = 1133906004033 := by decide +kernel
def p4 : List Cell := [(17, (-45)), (17, (-46)), (20, (-46)), (19, (-46)), (18, (-46)), (18, (-47))]
theorem hp4 : (decide (p4.length = 6) && connL p4 && (shift0 p4).all fun c => (shift0 p4).all fun e => decide (c.1 - e.1 ≤ 15) && decide (c.2 - e.2 ≤ 15)) = true := by decide +kernel
theorem hc4 : canon (shift0 p4) = 1134980826209 := by decide +kernel
def p5 : List Cell := [(40, (-42)), (40, (-43)), (37, (-44)), (38, (-44)), (39, (-44)), (40, (-44))]
theorem hp5 : (decide (p5.length = 6) && connL p5 && (shift0 p5).all fun c => (shift0 p5).all fun e => decide (c.1 - e.1 ≤ 15) && decide (c.2 - e.2 ≤ 15)) = true := by decide +kernel
theorem hc5 : canon (shift0 p5) = 1101662289984 := by decide +kernel
def p6 : List Cell := [(13, (-44)), (14, (-44)), (15, (-44)), (14, (-45)), (15, (-45)), (16, (-45))]
theorem hp6 : (decide (p6.length = 6) && connL p6 && (shift0 p6).all fun c => (shift0 p6).all fun e => decide (c.1 - e.1 ≤ 15) && decide (c.2 - e.2 ≤ 15)) = true := by decide +kernel
theorem hc6 : canon (shift0 p6) = 1101693749283 := by decide +kernel
def p7 : List Cell := [(43, (-40)), (41, (-42)), (41, (-41)), (42, (-41)), (43, (-41)), (43, (-42))]
theorem hp7 : (decide (p7.length = 6) && connL p7 && (shift0 p7).all fun c => (shift0 p7).all fun e => decide (c.1 - e.1 ≤ 15) && decide (c.2 - e.2 ≤ 15)) = true := by decide +kernel
theorem hc7 : canon (shift0 p7) = 1101693780033 := by decide +kernel
def p8 : List Cell := [(9, (-42)), (10, (-42)), (10, (-43)), (11, (-43)), (11, (-44)), (12, (-44))]
theorem hp8 : (decide (p8.length = 6) && connL p8 && (shift0 p8).all fun c => (shift0 p8).all fun e => decide (c.1 - e.1 ≤ 15) && decide (c.2 - e.2 ≤ 15)) = true := by decide +kernel
theorem hc8 : canon (shift0 p8) = 1134980827203 := by decide +kernel
def p9 : List Cell := [(45, (-36)), (45, (-37)), (45, (-38)), (44, (-38)), (43, (-38)), (43, (-39))]
theorem hp9 : (decide (p9.length = 6) && connL p9 && (shift0 p9).all fun c => (shift0 p9).all fun e => decide (c.1 - e.1 ≤ 15) && decide (c.2 - e.2 ≤ 15)) = true := by decide +kernel
theorem hc9 : canon (shift0 p9) = 1101694830659 := by decide +kernel
def p10 : List Cell := [(6, (-40)), (7, (-40)), (6, (-41)), (7, (-41)), (7, (-42)), (8, (-42))]
theorem hp10 : (decide (p10.length = 6) && connL p10 && (shift0 p10).all fun c => (shift0 p10).all fun e => decide (c.1 - e.1 ≤ 15) && decide (c.2 - e.2 ≤ 15)) = true := by decide +kernel
theorem hc10 : canon (shift0 p10) = 1133906004034 := by decide +kernel
def p11 : List Cell := [(46, (-32)), (47, (-33)), (46, (-33)), (46, (-34)), (45, (-35)), (46, (-35))]
theorem hp11 : (decide (p11.length = 6) && connL p11 && (shift0 p11).all fun c => (shift0 p11).all fun e => decide (c.1 - e.1 ≤ 15) && decide (c.2 - e.2 ≤ 15)) = true := by decide +kernel
theorem hc11 : canon (shift0 p11) = 1135013333089 := by decide +kernel
def p12 : List Cell := [(4, (-36)), (4, (-37)), (5, (-37)), (5, (-38)), (5, (-39)), (6, (-39))]
theorem hp12 : (decide (p12.length = 6) && connL p12 && (shift0 p12).all fun c => (shift0 p12).all fun e => decide (c.1 - e.1 ≤ 15) && decide (c.2 - e.2 ≤ 15)) = true := by decide +kernel
theorem hc12 : canon (shift0 p12) = 1134980795459 := by decide +kernel
def p13 : List Cell := [(47, (-27)), (47, (-28)), (47, (-29)), (47, (-30)), (46, (-30)), (46, (-31))]
theorem hp13 : (decide (p13.length = 6) && connL p13 && (shift0 p13).all fun c => (shift0 p13).all fun e => decide (c.1 - e.1 ≤ 15) && decide (c.2 - e.2 ≤ 15)) = true := by decide +kernel
theorem hc13 : canon (shift0 p13) = 1101662293028 := by decide +kernel
def p14 : List Cell := [(3, (-32)), (3, (-33)), (4, (-33)), (4, (-34)), (3, (-35)), (4, (-35))]
theorem hp14 : (decide (p14.length = 6) && connL p14 && (shift0 p14).all fun c => (shift0 p14).all fun e => decide (c.1 - e.1 ≤ 15) && decide (c.2 - e.2 ≤ 15)) = true := by decide +kernel
theorem hc14 : canon (shift0 p14) = 1101692700707 := by decide +kernel
def p15 : List Cell := [(47, (-21)), (47, (-22)), (47, (-23)), (47, (-24)), (47, (-25)), (47, (-26))]
theorem hp15 : (decide (p15.length = 6) && connL p15 && (shift0 p15).all fun c => (shift0 p15).all fun e => decide (c.1 - e.1 ≤ 15) && decide (c.2 - e.2 ≤ 15)) = true := by decide +kernel
theorem hc15 : canon (shift0 p15) = 1101662261253 := by decide +kernel
def p16 : List Cell := [(2, (-27)), (2, (-28)), (2, (-29)), (2, (-30)), (2, (-31)), (3, (-31))]
theorem hp16 : (decide (p16.length = 6) && connL p16 && (shift0 p16).all fun c => (shift0 p16).all fun e => decide (c.1 - e.1 ≤ 15) && decide (c.2 - e.2 ≤ 15)) = true := by decide +kernel
theorem hc16 : canon (shift0 p16) = 1101662261280 := by decide +kernel
def p17 : List Cell := [(46, (-17)), (46, (-18)), (47, (-18)), (48, (-19)), (47, (-19)), (47, (-20))]
theorem hp17 : (decide (p17.length = 6) && connL p17 && (shift0 p17).all fun c => (shift0 p17).all fun e => decide (c.1 - e.1 ≤ 15) && decide (c.2 - e.2 ≤ 15)) = true := by decide +kernel
theorem hc17 : canon (shift0 p17) = 1134980795458 := by decide +kernel
def p18 : List Cell := [(2, (-23)), (2, (-24)), (1, (-25)), (3, (-25)), (2, (-25)), (2, (-26))]
theorem hp18 : (decide (p18.length = 6) && connL p18 && (shift0 p18).all fun c => (shift0 p18).all fun e => decide (c.1 - e.1 ≤ 15) && decide (c.2 - e.2 ≤ 15)) = true := by decide +kernel
theorem hc18 : canon (shift0 p18) = 1161119748099137 := by decide +kernel
def p19 : List Cell := [(45, (-13)), (44, (-14)), (45, (-14)), (46, (-14)), (46, (-15)), (46, (-16))]
theorem hp19 : (decide (p19.length = 6) && connL p19 && (shift0 p19).all fun c => (shift0 p19).all fun e => decide (c.1 - e.1 ≤ 15) && decide (c.2 - e.2 ≤ 15)) = true := by decide +kernel
theorem hc19 : canon (shift0 p19) = 1101694798914 := by decide +kernel
def p20 : List Cell := [(3, (-18)), (3, (-19)), (3, (-20)), (2, (-20)), (2, (-21)), (2, (-22))]
theorem hp20 : (decide (p20.length = 6) && connL p20 && (shift0 p20).all fun c => (shift0 p20).all fun e => decide (c.1 - e.1 ≤ 15) && decide (c.2 - e.2 ≤ 15)) = true := by decide +kernel
theorem hc20 : canon (shift0 p20) = 1101694798884 := by decide +kernel
def p21 : List Cell := [(43, (-9)), (44, (-9)), (44, (-10)), (44, (-11)), (44, (-12)), (45, (-12))]
theorem hp21 : (decide (p21.length = 6) && connL p21 && (shift0 p21).all fun c => (shift0 p21).all fun e => decide (c.1 - e.1 ≤ 15) && decide (c.2 - e.2 ≤ 15)) = true := by decide +kernel
theorem hc21 : canon (shift0 p21) = 1135013364834 := by decide +kernel
def p22 : List Cell := [(4, (-14)), (3, (-14)), (3, (-15)), (3, (-16)), (3, (-17)), (4, (-17))]
theorem hp22 : (decide (p22.length = 6) && connL p22 && (shift0 p22).all fun c => (shift0 p22).all fun e => decide (c.1 - e.1 ≤ 15) && decide (c.2 - e.2 ≤ 15)) = true := by decide +kernel
theorem hc22 : canon (shift0 p22) = 1101662289955 := by decide +kernel
def p23 : List Cell := [(41, (-6)), (42, (-6)), (43, (-6)), (42, (-7)), (43, (-7)), (43, (-8))]
theorem hp23 : (decide (p23.length = 6) && connL p23 && (shift0 p23).all fun c => (shift0 p23).all fun e => decide (c.1 - e.1 ≤ 15) && decide (c.2 - e.2 ≤ 15)) = true := by decide +kernel
theorem hc23 : canon (shift0 p23) = 1101692699712 := by decide +kernel
def p24 : List Cell := [(5, (-11)), (4, (-11)), (3, (-12)), (4, (-12)), (4, (-13)), (5, (-13))]
theorem hp24 : (decide (p24.length = 6) && connL p24 && (shift0 p24).all fun c => (shift0 p24).all fun e => decide (c.1 - e.1 ≤ 15) && decide (c.2 - e.2 ≤ 15)) = true := by decide +kernel
theorem hc24 : canon (shift0 p24) = 1134980825153 := by decide +kernel
def p25 : List Cell := [(37, (-4)), (38, (-4)), (39, (-4)), (39, (-5)), (40, (-5)), (40, (-6))]
theorem hp25 : (decide (p25.length = 6) && connL p25 && (shift0 p25).all fun c => (shift0 p25).all fun e => decide (c.1 - e.1 ≤ 15) && decide (c.2 - e.2 ≤ 15)) = true := by decide +kernel
theorem hc25 : canon (shift0 p25) = 1101694798915 := by decide +kernel
def p26 : List Cell := [(4, (-8)), (7, (-8)), (6, (-8)), (5, (-8)), (5, (-9)), (5, (-10))]
theorem hp26 : (decide (p26.length = 6) && connL p26 && (shift0 p26).all fun c => (shift0 p26).all fun e => decide (c.1 - e.1 ≤ 15) && decide (c.2 - e.2 ≤ 15)) = true := by decide +kernel
theorem hc26 : canon (shift0 p26) = 1101662291009 := by decide +kernel
def p27 : List Cell := [(36, (-2)), (33, (-3)), (34, (-3)), (35, (-3)), (36, (-3)), (36, (-4))]
theorem hp27 : (decide (p27.length = 6) && connL p27 && (shift0 p27).all fun c => (shift0 p27).all fun e => decide (c.1 - e.1 ≤ 15) && decide (c.2 - e.2 ≤ 15)) = true := by decide +kernel
theorem hc27 : canon (shift0 p27) = 1101693781089 := by decide +kernel
def p28 : List Cell := [(9, (-5)), (8, (-5)), (7, (-5)), (7, (-6)), (7, (-7)), (8, (-7))]
theorem hp28 : (decide (p28.length = 6) && connL p28 && (shift0 p28).all fun c => (shift0 p28).all fun e => decide (c.1 - e.1 ≤ 15) && decide (c.2 - e.2 ≤ 15)) = true := by decide +kernel
theorem hc28 : canon (shift0 p28) = 1101692700736 := by decide +kernel
def p29 : List Cell := [(29, (-2)), (30, (-3)), (30, (-2)), (31, (-2)), (32, (-2)), (32, (-3))]
theorem hp29 : (decide (p29.length = 6) && connL p29 && (shift0 p29).all fun c => (shift0 p29).all fun e => decide (c.1 - e.1 ≤ 15) && decide (c.2 - e.2 ≤ 15)) = true := by decide +kernel
theorem hc29 : canon (shift0 p29) = 1101662289954 := by decide +kernel
def p30 : List Cell := [(10, (-3)), (11, (-3)), (12, (-4)), (11, (-4)), (10, (-4)), (10, (-5))]
theorem hp30 : (decide (p30.length = 6) && connL p30 && (shift0 p30).all fun c => (shift0 p30).all fun e => decide (c.1 - e.1 ≤ 15) && decide (c.2 - e.2 ≤ 15)) = true := by decide +kernel
theorem hc30 : canon (shift0 p30) = 1101692699713 := by decide +kernel
def p31 : List Cell := [(27, (-1)), (25, (-2)), (28, (-2)), (27, (-2)), (26, (-2)), (26, (-3))]
theorem hp31 : (decide (p31.length = 6) && connL p31 && (shift0 p31).all fun c => (shift0 p31).all fun e => decide (c.1 - e.1 ≤ 15) && decide (c.2 - e.2 ≤ 15)) = true := by decide +kernel
theorem hc31 : canon (shift0 p31) = 1161119748099138 := by decide +kernel
def p32 : List Cell := [(13, (-3)), (14, (-3)), (15, (-3)), (13, (-4)), (14, (-4)), (15, (-4))]
theorem hp32 : (decide (p32.length = 6) && connL p32 && (shift0 p32).all fun c => (shift0 p32).all fun e => decide (c.1 - e.1 ≤ 15) && decide (c.2 - e.2 ≤ 15)) = true := by decide +kernel
theorem hc32 : canon (shift0 p32) = 1101692699682 := by decide +kernel
def p33 : List Cell := [(21, (-1)), (20, (-2)), (21, (-2)), (22, (-2)), (23, (-2)), (24, (-2))]
theorem hp33 : (decide (p33.length = 6) && connL p33 && (shift0 p33).all fun c => (shift0 p33).all fun e => decide (c.1 - e.1 ≤ 15) && decide (c.2 - e.2 ≤ 15)) = true := by decide +kernel
theorem hc33 : canon (shift0 p33) = 1101662261281 := by decide +kernel
def p34 : List Cell := [(17, (-1)), (19, (-2)), (18, (-2)), (17, (-2)), (16, (-3)), (17, (-3))]
theorem hp34 : (decide (p34.length = 6) && connL p34 && (shift0 p34).all fun c => (shift0 p34).all fun e => decide (c.1 - e.1 ≤ 15) && decide (c.2 - e.2 ≤ 15)) = true := by decide +kernel
theorem hc34 : canon (shift0 p34) = 1134980795457 := by decide +kernel
def ps : List (List Cell) := [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, p30, p31, p32, p33, p34]
def ppar : Array Nat := #[0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32]
def w : Wit where
  y0 := (-47)
  rows := [[⟨18, 18, false⟩, ⟨23, 23, false⟩, ⟨27, 28, false⟩], [⟨17, 33, false⟩, ⟨35, 35, false⟩], [⟨14, 17, false⟩, ⟨18, 31, true⟩, ⟨32, 36, false⟩], [⟨11, 15, false⟩, ⟨16, 34, true⟩, ⟨35, 40, false⟩], [⟨10, 11, false⟩, ⟨12, 39, true⟩, ⟨40, 40, false⟩], [⟨7, 10, false⟩, ⟨11, 39, true⟩, ⟨40, 41, false⟩, ⟨43, 43, false⟩], [⟨6, 7, false⟩, ⟨8, 40, true⟩, ⟨41, 43, false⟩], [⟨6, 7, false⟩, ⟨8, 42, true⟩, ⟨43, 43, false⟩], [⟨5, 6, false⟩, ⟨7, 42, true⟩, ⟨43, 43, false⟩], [⟨5, 5, false⟩, ⟨6, 42, true⟩, ⟨43, 45, false⟩], [⟨4, 5, false⟩, ⟨6, 44, true⟩, ⟨45, 45, false⟩], [⟨4, 4, false⟩, ⟨5, 44, true⟩, ⟨45, 45, false⟩], [⟨3, 4, false⟩, ⟨5, 44, true⟩, ⟨45, 46, false⟩], [⟨4, 4, false⟩, ⟨5, 45, true⟩, ⟨46, 46, false⟩], [⟨3, 4, false⟩, ⟨5, 45, true⟩, ⟨46, 47, false⟩], [⟨3, 3, false⟩, ⟨4, 45, true⟩, ⟨46, 46, false⟩], [⟨2, 3, false⟩, ⟨4, 45, true⟩, ⟨46, 46, false⟩], [⟨2, 2, false⟩, ⟨3, 45, true⟩, ⟨46, 47, false⟩], [⟨2, 2, false⟩, ⟨3, 46, true⟩, ⟨47, 47, false⟩], [⟨2, 2, false⟩, ⟨3, 46, true⟩, ⟨47, 47, false⟩], [⟨2, 2, false⟩, ⟨3, 46, true⟩, ⟨47, 47, false⟩], [⟨2, 2, false⟩, ⟨3, 46, true⟩, ⟨47, 47, false⟩], [⟨1, 3, false⟩, ⟨4, 46, true⟩, ⟨47, 47, false⟩], [⟨2, 2, false⟩, ⟨3, 46, true⟩, ⟨47, 47, false⟩], [⟨2, 2, false⟩, ⟨3, 46, true⟩, ⟨47, 47, false⟩], [⟨2, 2, false⟩, ⟨3, 46, true⟩, ⟨47, 47, false⟩], [⟨2, 2, false⟩, ⟨3, 46, true⟩, ⟨47, 47, false⟩], [⟨2, 3, false⟩, ⟨4, 46, true⟩, ⟨47, 47, false⟩], [⟨3, 3, false⟩, ⟨4, 46, true⟩, ⟨47, 48, false⟩], [⟨3, 3, false⟩, ⟨4, 45, true⟩, ⟨46, 47, false⟩], [⟨3, 4, false⟩, ⟨5, 45, true⟩, ⟨46, 46, false⟩], [⟨3, 3, false⟩, ⟨4, 45, true⟩, ⟨46, 46, false⟩], [⟨3, 3, false⟩, ⟨4, 45, true⟩, ⟨46, 46, false⟩], [⟨3, 4, false⟩, ⟨5, 43, true⟩, ⟨44, 46, false⟩], [⟨4, 5, false⟩, ⟨6, 44, true⟩, ⟨45, 45, false⟩], [⟨3, 4, false⟩, ⟨5, 43, true⟩, ⟨44, 45, false⟩], [⟨4, 5, false⟩, ⟨6, 43, true⟩, ⟨44, 44, false⟩], [⟨5, 5, false⟩, ⟨6, 43, true⟩, ⟨44, 44, false⟩], [⟨5, 5, false⟩, ⟨6, 42, true⟩, ⟨43, 44, false⟩], [⟨4, 7, false⟩, ⟨8, 42, true⟩, ⟨43, 43, false⟩], [⟨7, 8, false⟩, ⟨9, 41, true⟩, ⟨42, 43, false⟩], [⟨7, 7, false⟩, ⟨8, 39, true⟩, ⟨40, 43, false⟩], [⟨7, 10, false⟩, ⟨11, 38, true⟩, ⟨39, 40, false⟩], [⟨10, 15, false⟩, ⟨16, 35, true⟩, ⟨36, 39, false⟩], [⟨10, 11, false⟩, ⟨13, 17, false⟩, ⟨18, 25, true⟩, ⟨26, 26, false⟩, ⟨27, 29, true⟩, ⟨30, 30, false⟩, ⟨31, 31, true⟩, ⟨32, 36, false⟩], [⟨17, 32, false⟩, ⟨36, 36, false⟩], [⟨17, 17, false⟩, ⟨21, 21, false⟩, ⟨27, 27, false⟩]]
  tree := #[⟨(-29), 3, 46⟩, ⟨(-30), 3, 45⟩, ⟨(-28), 3, 46⟩, ⟨(-31), 4, 45⟩, ⟨(-27), 3, 46⟩, ⟨(-32), 4, 45⟩, ⟨(-26), 3, 46⟩, ⟨(-33), 5, 45⟩, ⟨(-25), 4, 46⟩, ⟨(-34), 5, 45⟩, ⟨(-24), 3, 46⟩, ⟨(-35), 5, 44⟩, ⟨(-23), 3, 46⟩, ⟨(-36), 5, 44⟩, ⟨(-22), 3, 46⟩, ⟨(-37), 6, 44⟩, ⟨(-21), 3, 46⟩, ⟨(-38), 6, 42⟩, ⟨(-20), 4, 46⟩, ⟨(-39), 7, 42⟩, ⟨(-19), 4, 46⟩, ⟨(-40), 8, 42⟩, ⟨(-18), 4, 45⟩, ⟨(-41), 8, 40⟩, ⟨(-17), 5, 45⟩, ⟨(-42), 11, 39⟩, ⟨(-16), 4, 45⟩, ⟨(-43), 12, 39⟩, ⟨(-15), 4, 45⟩, ⟨(-44), 16, 34⟩, ⟨(-14), 5, 43⟩, ⟨(-45), 18, 31⟩, ⟨(-13), 6, 44⟩, ⟨(-12), 5, 43⟩, ⟨(-11), 6, 43⟩, ⟨(-10), 6, 43⟩, ⟨(-9), 6, 42⟩, ⟨(-8), 8, 42⟩, ⟨(-7), 9, 41⟩, ⟨(-6), 8, 39⟩, ⟨(-5), 11, 38⟩, ⟨(-4), 16, 35⟩, ⟨(-3), 18, 25⟩, ⟨(-3), 27, 29⟩, ⟨(-3), 31, 31⟩]
  par := #[0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 41, 41]
theorem hall : (ps.all fun p => decide (p.length = 6) && connL p && (shift0 p).all fun c => (shift0 p).all fun e => decide (c.1 - e.1 ≤ 15) && decide (c.2 - e.2 ≤ 15)) = true := by
  simp only [ps, List.all_cons, List.all_nil, Bool.and_true, hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8, hp9, hp10, hp11, hp12, hp13, hp14, hp15, hp16, hp17, hp18, hp19, hp20, hp21, hp22, hp23, hp24, hp25, hp26, hp27, hp28, hp29, hp30, hp31, hp32, hp33, hp34]
theorem hkeys : (ps.map fun p => canon (shift0 p)).Perm (repsN 6) := by
  rw [show repsN 6 = _ from hks]
  simp only [ps, List.map_cons, List.map_nil, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13, hc14, hc15, hc16, hc17, hc18, hc19, hc20, hc21, hc22, hc23, hc24, hc25, hc26, hc27, hc28, hc29, hc30, hc31, hc32, hc33, hc34]
  exact List.isPerm_iff.mp (by decide +kernel)
theorem lower : ∃ F, IsFence 6 F ∧ ∃ R, IsRegion F R ∧ R.card = 1597 :=
  lower_core (ps := ps) (ppar := ppar) (w := w) (by decide) (by decide) hall hkeys (by decide +kernel) (List.isPerm_iff.mp (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (List.isPerm_iff.mp (by decide +kernel)) (by decide +kernel)
end Fences.K6

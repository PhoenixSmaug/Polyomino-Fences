import Fences.Gu2

/-! # The numbers of fixed polyominoes, counted by the kernel. Generated file; the literals need not be trusted. -/

set_option maxRecDepth 100000
set_option linter.all false
set_option Elab.async false
namespace Fences.GU
theorem d13_394 : cnt 7 [19, 82, 51] 8462480741665266363006975 = 11319 := by decide +kernel
theorem d13_397 : cnt 6 [146, 113, 115, 83, 51] 89202980866814648603764347188602694393135103 = 15617 := by decide +kernel
theorem d13_398 : cnt 7 [83, 51] 20769187452273197812704285077012479 = 6065 := by decide +kernel
theorem d13_396 : cnt 7 [114, 83, 51] 20769187452273197812704285077012479 = 21682 := cnt_node (fun _ => rfl) d13_397 d13_398
theorem d13_399 : cnt 8 [51] 8462480741665266362482687 = 12388 := by decide +kernel
theorem d13_395 : cnt 8 [82, 51] 8462480741665266362482687 = 34070 := cnt_node (fun _ => rfl) d13_396 d13_399
theorem d13_393 : cnt 8 [18, 82, 51] 8462480741665266362482687 = 45389 := cnt_node (fun _ => rfl) d13_394 d13_395
theorem d13_400 : cnt 9 [] 3626777460954949849710591 = 0 := by decide +kernel
theorem d13_392 : cnt 9 [50] 3626777460954949849710591 = 45389 := cnt_node (fun _ => rfl) d13_393 d13_400
theorem d13_401 : cnt 10 [] 1208925820599791593455615 = 0 := by decide +kernel
theorem d13_402 : cnt 11 [] 281474976972799 = 0 := by decide +kernel
end Fences.GU

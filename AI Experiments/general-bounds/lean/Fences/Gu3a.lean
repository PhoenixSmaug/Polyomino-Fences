import Fences.Gu2

/-! # The numbers of fixed polyominoes, counted by the kernel. Generated file; the literals need not be trusted. -/

set_option maxRecDepth 100000
set_option linter.all false
set_option Elab.async false
namespace Fences.GU
theorem d0_1 : cnt 0 [17, 48] 281474976972799 = 2 := by decide +kernel
theorem d0_2 : cnt 1 [17, 48] 281474976972799 = 6 := by decide +kernel
theorem d0_3 : cnt 2 [17, 48] 281474976972799 = 19 := by decide +kernel
theorem d0_4 : cnt 3 [17, 48] 281474976972799 = 63 := by decide +kernel
theorem d0_5 : cnt 4 [17, 48] 281474976972799 = 216 := by decide +kernel
theorem d0_6 : cnt 5 [17, 48] 281474976972799 = 760 := by decide +kernel
theorem d0_7 : cnt 6 [17, 48] 281474976972799 = 2725 := by decide +kernel
theorem d0_8 : cnt 7 [17, 48] 281474976972799 = 9910 := by decide +kernel
theorem d0_10 : cnt 7 [49, 18, 48] 844424930656255 = 15478 := by decide +kernel
theorem d0_13 : cnt 6 [112, 79, 81, 47, 49] 5192296862766067998166860859441151 = 13782 := by decide +kernel
theorem d0_14 : cnt 7 [47, 49] 1208925820599791593455615 = 7186 := by decide +kernel
theorem d0_12 : cnt 7 [80, 47, 49] 1208925820599791593455615 = 20968 := cnt_node (fun _ => rfl) d0_13 d0_14
theorem d0_15 : cnt 8 [] 281474976972799 = 0 := by decide +kernel
theorem d0_11 : cnt 8 [48] 281474976972799 = 20968 := cnt_node (fun _ => rfl) d0_12 d0_15
theorem d0_9 : cnt 8 [17, 48] 281474976972799 = 36446 := cnt_node (fun _ => rfl) d0_10 d0_11
theorem d0_18 : cnt 6 [113, 80, 82, 50, 18, 48] 10384593725532135996333721718882303 = 19303 := by decide +kernel
theorem d0_19 : cnt 7 [50, 18, 48] 2417851641199583186911231 = 10581 := by decide +kernel
theorem d0_17 : cnt 7 [81, 50, 18, 48] 2417851641199583186911231 = 29884 := cnt_node (fun _ => rfl) d0_18 d0_19
theorem d0_21 : cnt 7 [50, 19, 48] 1970324838023167 = 16240 := by decide +kernel
theorem d0_22 : cnt 8 [48] 844424930656255 = 10865 := by decide +kernel
theorem d0_20 : cnt 8 [18, 48] 844424930656255 = 27105 := cnt_node (fun _ => rfl) d0_21 d0_22
theorem d0_16 : cnt 8 [49, 18, 48] 844424930656255 = 56989 := cnt_node (fun _ => rfl) d0_17 d0_20
theorem d0_27 : cnt 5 [176, 143, 145, 111, 113, 79, 81, 47, 49] 95780971382170661860426909201372474999933562089897983 = 16111 := by decide +kernel
theorem d0_28 : cnt 6 [111, 113, 79, 81, 47, 49] 22300745216703662150638855342141463188471807 = 14621 := by decide +kernel
theorem d0_26 : cnt 6 [144, 111, 113, 79, 81, 47, 49] 22300745216703662150638855342141463188471807 = 30732 := cnt_node (fun _ => rfl) d0_27 d0_28
theorem d0_30 : cnt 6 [111, 78, 81, 47, 49] 7788445292335713267335766317727743 = 12528 := by decide +kernel
theorem d0_31 : cnt 7 [81, 47, 49] 5192296862766067998166860859441151 = 8679 := by decide +kernel
theorem d0_29 : cnt 7 [79, 81, 47, 49] 5192296862766067998166860859441151 = 21207 := cnt_node (fun _ => rfl) d0_30 d0_31
theorem d0_25 : cnt 7 [112, 79, 81, 47, 49] 5192296862766067998166860859441151 = 51939 := cnt_node (fun _ => rfl) d0_26 d0_29
theorem d0_33 : cnt 7 [79, 46, 49] 1813388730477474924986367 = 16809 := by decide +kernel
theorem d0_34 : cnt 8 [49] 1208925820599791593455615 = 9531 := by decide +kernel
theorem d0_32 : cnt 8 [47, 49] 1208925820599791593455615 = 26340 := cnt_node (fun _ => rfl) d0_33 d0_34
theorem d0_24 : cnt 8 [80, 47, 49] 1208925820599791593455615 = 78279 := cnt_node (fun _ => rfl) d0_25 d0_32
theorem d0_35 : cnt 9 [] 281474976972799 = 0 := by decide +kernel
theorem d0_23 : cnt 9 [48] 281474976972799 = 78279 := cnt_node (fun _ => rfl) d0_24 d0_35
end Fences.GU

import Fences.Gu3a
import Fences.Gu3b
import Fences.Gu3c
import Fences.Gu3d
import Fences.Gu3e
import Fences.Gu3f
import Fences.Gu3g
import Fences.Gu3h
import Fences.Gu3i
import Fences.Gu3j
import Fences.Gu3k
import Fences.Gu3l
import Fences.Gu3m
import Fences.Gu3n

/-! # The numbers of fixed polyominoes, counted by the kernel. Generated file; the literals need not be trusted. -/

set_option maxRecDepth 100000
set_option linter.all false
set_option Elab.async false
namespace Fences.GU
theorem a2 : a 2 = 2 := (a_cnt (by norm_num) (by norm_num)).trans d0_1
theorem a3 : a 3 = 6 := (a_cnt (by norm_num) (by norm_num)).trans d0_2
theorem a4 : a 4 = 19 := (a_cnt (by norm_num) (by norm_num)).trans d0_3
theorem a5 : a 5 = 63 := (a_cnt (by norm_num) (by norm_num)).trans d0_4
theorem a6 : a 6 = 216 := (a_cnt (by norm_num) (by norm_num)).trans d0_5
theorem a7 : a 7 = 760 := (a_cnt (by norm_num) (by norm_num)).trans d0_6
theorem a8 : a 8 = 2725 := (a_cnt (by norm_num) (by norm_num)).trans d0_7
theorem a9 : a 9 = 9910 := (a_cnt (by norm_num) (by norm_num)).trans d0_8
theorem a10 : a 10 = 36446 := (a_cnt (by norm_num) (by norm_num)).trans d0_9
theorem e403 : cnt 9 [17, 48] 281474976972799 = 135268 := cnt_node (fun _ => rfl) d0_16 d0_23
theorem a11 : a 11 = 135268 := (a_cnt (by norm_num) (by norm_num)).trans e403
theorem e404 : cnt 9 [49, 18, 48] 844424930656255 = 211709 := cnt_node (fun _ => rfl) d1_36 d1_53
theorem e405 : cnt 8 [112, 79, 81, 47, 49] 5192296862766067998166860859441151 = 196567 := cnt_node (fun _ => rfl) d2_72 d2_87
theorem e406 : cnt 9 [80, 47, 49] 1208925820599791593455615 = 294152 := cnt_node (fun _ => rfl) e405 d3_100
theorem e407 : cnt 10 [48] 281474976972799 = 294152 := cnt_node (fun _ => rfl) e406 d3_117
theorem e408 : cnt 10 [17, 48] 281474976972799 = 505861 := cnt_node (fun _ => rfl) e404 e407
theorem a12 : a 12 = 505861 := (a_cnt (by norm_num) (by norm_num)).trans e408
theorem e409 : cnt 7 [145, 112, 114, 80, 82, 50, 18, 48] 44601490433407324301277710684282926376943615 = 163504 := cnt_node (fun _ => rfl) d3_118 d4_131
theorem e410 : cnt 8 [113, 80, 82, 50, 18, 48] 10384593725532135996333721718882303 = 274599 := cnt_node (fun _ => rfl) e409 d4_142
theorem e411 : cnt 9 [50, 18, 48] 2417851641199583186911231 = 142032 := cnt_node (fun _ => rfl) d5_157 d5_170
theorem e412 : cnt 9 [81, 50, 18, 48] 2417851641199583186911231 = 416631 := cnt_node (fun _ => rfl) e410 e411
theorem e413 : cnt 9 [50, 19, 48] 1970324838023167 = 223005 := cnt_node (fun _ => rfl) d6_179 d6_196
theorem e414 : cnt 8 [112, 79, 81, 47] 5192296862766067998166860859703295 = 128484 := cnt_node (fun _ => rfl) d7_213 d7_224
theorem e415 : cnt 9 [80, 47] 1208925820599791593717759 = 152713 := cnt_node (fun _ => rfl) e414 d7_229
theorem e416 : cnt 10 [48] 844424930656255 = 152713 := cnt_node (fun _ => rfl) e415 d7_234
theorem e417 : cnt 10 [18, 48] 844424930656255 = 375718 := cnt_node (fun _ => rfl) e413 e416
theorem e418 : cnt 10 [49, 18, 48] 844424930656255 = 792349 := cnt_node (fun _ => rfl) e412 e417
theorem e419 : cnt 6 [208, 175, 177, 143, 145, 111, 113, 79, 81, 47, 49] 411376139665534910181208091618256258439292251348756515768238079 = 126909 := cnt_node (fun _ => rfl) d7_235 d8_244
theorem e420 : cnt 7 [143, 145, 111, 113, 79, 81, 47, 49] 95780971382170661860426909201372474999933562089897983 = 126825 := cnt_node (fun _ => rfl) d8_253 d8_262
theorem e421 : cnt 7 [176, 143, 145, 111, 113, 79, 81, 47, 49] 95780971382170661860426909201372474999933562089897983 = 253734 := cnt_node (fun _ => rfl) e419 e420
theorem e422 : cnt 8 [111, 113, 79, 81, 47, 49] 22300745216703662150638855342141463188471807 = 201992 := cnt_node (fun _ => rfl) d9_271 d9_288
theorem e423 : cnt 8 [144, 111, 113, 79, 81, 47, 49] 22300745216703662150638855342141463188471807 = 455726 := cnt_node (fun _ => rfl) e421 e422
theorem e424 : cnt 8 [111, 78, 81, 47, 49] 7788445292335713267335766317727743 = 176435 := cnt_node (fun _ => rfl) d10_301 d10_314
theorem e425 : cnt 9 [79, 81, 47, 49] 5192296862766067998166860859441151 = 291163 := cnt_node (fun _ => rfl) e424 d11_329
theorem e426 : cnt 9 [112, 79, 81, 47, 49] 5192296862766067998166860859441151 = 746889 := cnt_node (fun _ => rfl) e423 e425
theorem e427 : cnt 8 [111, 78, 46, 49] 2596148431383033999646380383272959 = 137807 := cnt_node (fun _ => rfl) d11_346 d12_359
theorem e428 : cnt 9 [79, 46, 49] 1813388730477474924986367 = 234123 := cnt_node (fun _ => rfl) e427 d12_364
theorem e429 : cnt 9 [81, 50] 3626777460954949849710591 = 130529 := cnt_node (fun _ => rfl) d12_381 d13_392
theorem e430 : cnt 10 [49] 1208925820599791593455615 = 130529 := cnt_node (fun _ => rfl) e429 d13_401
theorem e431 : cnt 10 [47, 49] 1208925820599791593455615 = 364652 := cnt_node (fun _ => rfl) e428 e430
theorem e432 : cnt 10 [80, 47, 49] 1208925820599791593455615 = 1111541 := cnt_node (fun _ => rfl) e426 e431
theorem e433 : cnt 11 [48] 281474976972799 = 1111541 := cnt_node (fun _ => rfl) e432 d13_402
theorem e434 : cnt 11 [17, 48] 281474976972799 = 1903890 := cnt_node (fun _ => rfl) e418 e433
theorem a13 : a 13 = 1903890 := (a_cnt (by norm_num) (by norm_num)).trans e434
end Fences.GU

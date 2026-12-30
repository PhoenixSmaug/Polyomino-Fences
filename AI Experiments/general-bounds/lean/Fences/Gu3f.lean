import Fences.Gu2

/-! # The numbers of fixed polyominoes, counted by the kernel. Generated file; the literals need not be trusted. -/

set_option maxRecDepth 100000
set_option linter.all false
set_option Elab.async false
namespace Fences.GU
theorem d5_160 : cnt 5 [178, 145, 147, 113, 115, 83, 51, 18, 48] 383123885528682647441707636805489900000015723335778303 = 18211 := by decide +kernel
theorem d5_161 : cnt 6 [113, 115, 83, 51, 18, 48] 89202980866814648602555421368847327730073599 = 17122 := by decide +kernel
theorem d5_159 : cnt 6 [146, 113, 115, 83, 51, 18, 48] 89202980866814648602555421368847327730073599 = 35333 := cnt_node (fun _ => rfl) d5_160 d5_161
theorem d5_162 : cnt 7 [83, 51, 18, 48] 20769187451064271992948918413950975 = 19039 := by decide +kernel
theorem d5_158 : cnt 7 [114, 83, 51, 18, 48] 20769187451064271992948918413950975 = 54372 := cnt_node (fun _ => rfl) d5_159 d5_162
theorem d5_165 : cnt 6 [20, 83, 52, 18, 48] 16924961483330532726013951 = 8370 := by decide +kernel
theorem d5_167 : cnt 6 [115, 84, 52, 18, 48] 41538374904546395625408570154024959 = 13624 := by decide +kernel
theorem d5_168 : cnt 7 [52, 18, 48] 16924961483330532724965375 = 11399 := by decide +kernel
theorem d5_166 : cnt 7 [83, 52, 18, 48] 16924961483330532724965375 = 25023 := cnt_node (fun _ => rfl) d5_167 d5_168
theorem d5_164 : cnt 7 [19, 83, 52, 18, 48] 16924961483330532724965375 = 33393 := cnt_node (fun _ => rfl) d5_165 d5_166
theorem d5_169 : cnt 8 [18, 48] 7253554921909899699421183 = 9712 := by decide +kernel
theorem d5_163 : cnt 8 [51, 18, 48] 7253554921909899699421183 = 43105 := cnt_node (fun _ => rfl) d5_164 d5_169
theorem d5_157 : cnt 8 [82, 51, 18, 48] 7253554921909899699421183 = 97477 := cnt_node (fun _ => rfl) d5_158 d5_163
theorem d5_172 : cnt 7 [51, 20, 48] 2417851643451383002169343 = 13721 := by decide +kernel
theorem d5_173 : cnt 8 [48] 2417851641199583187435519 = 6584 := by decide +kernel
theorem d5_171 : cnt 8 [19, 48] 2417851641199583187435519 = 20305 := cnt_node (fun _ => rfl) d5_172 d5_173
theorem d5_176 : cnt 7 [112, 79, 47] 5192296862766067999292760766545919 = 17877 := by decide +kernel
theorem d5_177 : cnt 8 [47] 3626777460954949849972735 = 6373 := by decide +kernel
theorem d5_175 : cnt 8 [80, 47] 3626777460954949849972735 = 24250 := cnt_node (fun _ => rfl) d5_176 d5_177
theorem d5_178 : cnt 9 [] 2417851641199583186911231 = 0 := by decide +kernel
theorem d5_174 : cnt 9 [48] 2417851641199583186911231 = 24250 := cnt_node (fun _ => rfl) d5_175 d5_178
theorem d5_170 : cnt 9 [18, 48] 2417851641199583186911231 = 44555 := cnt_node (fun _ => rfl) d5_171 d5_174
end Fences.GU

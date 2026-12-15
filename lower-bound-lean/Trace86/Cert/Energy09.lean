module

public import Trace86.Cert.Tree

@[expose] public section

namespace Trace86.Cert

open Trace86.Fmm

private theorem eb54_s0 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5159; r.1 = true ∧ (-290783064608708883609) ≤ r.2.1 := by decide +kernel
private theorem eb54_s1 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5166; r.1 = true ∧ (-23290496040994408710565) ≤ r.2.1 := by decide +kernel
private theorem eb54_s2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 5159 5166; r.1 = true ∧ (-4386873766823884287960) ≤ r.2.1 := by decide +kernel
private theorem eb54_s3 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5158; r.1 = true ∧ (-27968152872427001882134) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 5158 5159 5166 (-290783064608708883609) (-23290496040994408710565) (-4386873766823884287960) (by decide +kernel) eb54_s0 eb54_s1 eb54_s2
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb54_s4 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5175; r.1 = true ∧ (-495712028720247681654172) ≤ r.2.1 := by decide +kernel
private theorem eb54_s5 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5182; r.1 = true ∧ (-3487342911939813431586150) ≤ r.2.1 := by decide +kernel
private theorem eb54_s6 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 5175 5182; r.1 = true ∧ (-2121439329937855829508712) ≤ r.2.1 := by decide +kernel
private theorem eb54_s7 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5174; r.1 = true ∧ (-6104494270597916942749034) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 5174 5175 5182 (-495712028720247681654172) (-3487342911939813431586150) (-2121439329937855829508712) (by decide +kernel) eb54_s4 eb54_s5 eb54_s6
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb54_s8 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 5158 5174; r.1 = true ∧ (-634131612855777089187742) ≤ r.2.1 := by decide +kernel
private theorem eb54_s9 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 5157; r.1 = true ∧ (-6766594036326121033818910) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 5157 5158 5174 (-27968152872427001882134) (-6104494270597916942749034) (-634131612855777089187742) (by decide +kernel) eb54_s3 eb54_s7 eb54_s8
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb54_s10 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5192; r.1 = true ∧ (-9754624066982760736982362) ≤ r.2.1 := by decide +kernel
private theorem eb54_s11 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5199; r.1 = true ∧ (-62701347356512802614090404) ≤ r.2.1 := by decide +kernel
private theorem eb54_s12 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 5192 5199; r.1 = true ∧ (-37427245275368217837194724) ≤ r.2.1 := by decide +kernel
private theorem eb54_s13 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5191; r.1 = true ∧ (-109883216698863781188267490) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 5191 5192 5199 (-9754624066982760736982362) (-62701347356512802614090404) (-37427245275368217837194724) (by decide +kernel) eb54_s10 eb54_s11 eb54_s12
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb54_s14 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5208; r.1 = true ∧ (-48892934073547703226089360) ≤ r.2.1 := by decide +kernel
private theorem eb54_s15 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5215; r.1 = true ∧ (-10196535061067291179437655) ≤ r.2.1 := by decide +kernel
private theorem eb54_s16 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 5208 5215; r.1 = true ∧ (-34003750743485721866583250) ≤ r.2.1 := by decide +kernel
private theorem eb54_s17 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5207; r.1 = true ∧ (-93093219878100716272110265) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 5207 5208 5215 (-48892934073547703226089360) (-10196535061067291179437655) (-34003750743485721866583250) (by decide +kernel) eb54_s14 eb54_s15 eb54_s16
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb54_s18 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 5191 5207; r.1 = true ∧ (-148871766517431051779259758) ≤ r.2.1 := by decide +kernel
private theorem eb54_s19 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 5190; r.1 = true ∧ (-351848203094395549239637513) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 5190 5191 5207 (-109883216698863781188267490) (-93093219878100716272110265) (-148871766517431051779259758) (by decide +kernel) eb54_s13 eb54_s17 eb54_s18
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb54_s20 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 5157 5190; r.1 = true ∧ (-67889929236648471221006230) ≤ r.2.1 := by decide +kernel
private theorem eb54_s21 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 5156; r.1 = true ∧ (-426504726367370141494462653) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 5156 5157 5190 (-6766594036326121033818910) (-351848203094395549239637513) (-67889929236648471221006230) (by decide +kernel) eb54_s9 eb54_s19 eb54_s20
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb54_s22 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5226; r.1 = true ∧ (-2683157009816302506334792) ≤ r.2.1 := by decide +kernel
private theorem eb54_s23 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5233; r.1 = true ∧ (-452227835388000224777612) ≤ r.2.1 := by decide +kernel
private theorem eb54_s24 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 5226 5233; r.1 = true ∧ (-1783563797511639939173174) ≤ r.2.1 := by decide +kernel
private theorem eb54_s25 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5225; r.1 = true ∧ (-4918948642715942670285578) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 5225 5226 5233 (-2683157009816302506334792) (-452227835388000224777612) (-1783563797511639939173174) (by decide +kernel) eb54_s22 eb54_s23 eb54_s24
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb54_s26 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5241; r.1 = true ∧ (-4179153304731778703037) ≤ r.2.1 := by decide +kernel
private theorem eb54_s27 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 5225 5241; r.1 = true ∧ (-215767970988715701688530) ≤ r.2.1 := by decide +kernel
private theorem eb54_s28 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 5224; r.1 = true ∧ (-5138895767009390150677145) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 5224 5225 5241 (-4918948642715942670285578) (-4179153304731778703037) (-215767970988715701688530) (by decide +kernel) eb54_s25 eb54_s26 eb54_s27
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb54_s29 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5258; r.1 = true ∧ (-6033392117166339632434) ≤ r.2.1 := by decide +kernel
private theorem eb54_s30 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5275; r.1 = true ∧ (-45035838561636680985704) ≤ r.2.1 := by decide +kernel
private theorem eb54_s31 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5282; r.1 = true ∧ (-1062288495201169559553761) ≤ r.2.1 := by decide +kernel
private theorem eb54_s32 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 5275 5282; r.1 = true ∧ (-354713964478676914496650) ≤ r.2.1 := by decide +kernel
private theorem eb54_s33 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5274; r.1 = true ∧ (-1462038298241483155036115) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 5274 5275 5282 (-45035838561636680985704) (-1062288495201169559553761) (-354713964478676914496650) (by decide +kernel) eb54_s30 eb54_s31 eb54_s32
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb54_s34 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 5258 5274; r.1 = true ∧ (-147750672685122411007476) ≤ r.2.1 := by decide +kernel
private theorem eb54_s35 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 5257; r.1 = true ∧ (-1615822363043771905676025) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 5257 5258 5274 (-6033392117166339632434) (-1462038298241483155036115) (-147750672685122411007476) (by decide +kernel) eb54_s29 eb54_s33 eb54_s34
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb54_s36 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 5224 5257; r.1 = true ∧ (-4358551016223401321848146) ≤ r.2.1 := by decide +kernel
private theorem eb54_s37 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 5223; r.1 = true ∧ (-11113269146276563378201316) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 5223 5224 5257 (-5138895767009390150677145) (-1615822363043771905676025) (-4358551016223401321848146) (by decide +kernel) eb54_s28 eb54_s35 eb54_s36
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb54_s38 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 5156 5223; r.1 = true ∧ (-96017067571119483123294974) ≤ r.2.1 := by decide +kernel
private theorem eb54_s39 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 5155; r.1 = true ∧ (-533635063084766187995958943) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 5155 5156 5223 (-426504726367370141494462653) (-11113269146276563378201316) (-96017067571119483123294974) (by decide +kernel) eb54_s21 eb54_s37 eb54_s38
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb54_s40 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5294; r.1 = true ∧ (-4596935265592268463279190) ≤ r.2.1 := by decide +kernel
private theorem eb54_s41 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5301; r.1 = true ∧ (-7130217964388523262239858) ≤ r.2.1 := by decide +kernel
private theorem eb54_s42 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 5294 5301; r.1 = true ∧ (-9061116090618902850791866) ≤ r.2.1 := by decide +kernel
private theorem eb54_s43 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5293; r.1 = true ∧ (-20788269320599694576310914) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 5293 5294 5301 (-4596935265592268463279190) (-7130217964388523262239858) (-9061116090618902850791866) (by decide +kernel) eb54_s40 eb54_s41 eb54_s42
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb54_s44 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5310; r.1 = true ∧ (-1359395606062243711492360) ≤ r.2.1 := by decide +kernel
private theorem eb54_s45 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5317; r.1 = true ∧ (-556198565675219566506348) ≤ r.2.1 := by decide +kernel
private theorem eb54_s46 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 5310 5317; r.1 = true ∧ (-1409483018508102017794560) ≤ r.2.1 := by decide +kernel
private theorem eb54_s47 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5309; r.1 = true ∧ (-3325077190245565295793268) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 5309 5310 5317 (-1359395606062243711492360) (-556198565675219566506348) (-1409483018508102017794560) (by decide +kernel) eb54_s44 eb54_s45 eb54_s46
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb54_s48 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 5293 5309; r.1 = true ∧ (-12860095737936322182074500) ≤ r.2.1 := by decide +kernel
private theorem eb54_s49 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 5292; r.1 = true ∧ (-36973442248781582054178682) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 5292 5293 5309 (-20788269320599694576310914) (-3325077190245565295793268) (-12860095737936322182074500) (by decide +kernel) eb54_s43 eb54_s47 eb54_s48
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb54_s50 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5326; r.1 = true ∧ (-2742410286423780052344) ≤ r.2.1 := by decide +kernel
private theorem eb54_s51 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5342; r.1 = true ∧ (-9977044754509289482) ≤ r.2.1 := by decide +kernel
private theorem eb54_s52 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 5326 5342; r.1 = true ∧ (-248373228710056916174) ≤ r.2.1 := by decide +kernel
private theorem eb54_s53 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 5325; r.1 = true ∧ (-3000760559888346258000) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 5325 5326 5342 (-2742410286423780052344) (-9977044754509289482) (-248373228710056916174) (by decide +kernel) eb54_s50 eb54_s51 eb54_s52
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb54_s54 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 5292 5325; r.1 = true ∧ (-455057497141858420776936) ≤ r.2.1 := by decide +kernel
private theorem eb54_s55 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 5291; r.1 = true ∧ (-37431500506483328821213618) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 5291 5292 5325 (-36973442248781582054178682) (-3000760559888346258000) (-455057497141858420776936) (by decide +kernel) eb54_s49 eb54_s53 eb54_s54
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb54_s56 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5360; r.1 = true ∧ (-12327054249765488543) ≤ r.2.1 := by decide +kernel
private theorem eb54_s57 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5376; r.1 = true ∧ (-2985869475745187802128) ≤ r.2.1 := by decide +kernel
private theorem eb54_s58 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 5360 5376; r.1 = true ∧ (-312940743433469511802) ≤ r.2.1 := by decide +kernel
private theorem eb54_s59 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 5359; r.1 = true ∧ (-3311137273428422802473) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 5359 5360 5376 (-12327054249765488543) (-2985869475745187802128) (-312940743433469511802) (by decide +kernel) eb54_s56 eb54_s57 eb54_s58
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb54_s60 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5394; r.1 = true ∧ (-75283699613458223425188) ≤ r.2.1 := by decide +kernel
private theorem eb54_s61 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5401; r.1 = true ∧ (-689758028708561988336654) ≤ r.2.1 := by decide +kernel
private theorem eb54_s62 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 5394 5401; r.1 = true ∧ (-369348670617910241111056) ≤ r.2.1 := by decide +kernel
private theorem eb54_s63 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5393; r.1 = true ∧ (-1134390398939930452872898) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 5393 5394 5401 (-75283699613458223425188) (-689758028708561988336654) (-369348670617910241111056) (by decide +kernel) eb54_s60 eb54_s61 eb54_s62
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb54_s64 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5410; r.1 = true ∧ (-4278673035173402285508300) ≤ r.2.1 := by decide +kernel
private theorem eb54_s65 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5417; r.1 = true ∧ (-21140453284090202442252046) ≤ r.2.1 := by decide +kernel
private theorem eb54_s66 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 5410 5417; r.1 = true ∧ (-14684906040533192533290272) ≤ r.2.1 := by decide +kernel
private theorem eb54_s67 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5409; r.1 = true ∧ (-40104032359796797261050618) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 5409 5410 5417 (-4278673035173402285508300) (-21140453284090202442252046) (-14684906040533192533290272) (by decide +kernel) eb54_s64 eb54_s65 eb54_s66
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb54_s68 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 5393 5409; r.1 = true ∧ (-10064725615849548080307306) ≤ r.2.1 := by decide +kernel
private theorem eb54_s69 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 5392; r.1 = true ∧ (-51303148374586275794230822) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 5392 5393 5409 (-1134390398939930452872898) (-40104032359796797261050618) (-10064725615849548080307306) (by decide +kernel) eb54_s63 eb54_s67 eb54_s68
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb54_s70 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 5359 5392; r.1 = true ∧ (-550541893101555506559320) ≤ r.2.1 := by decide +kernel
private theorem eb54_s71 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 5358; r.1 = true ∧ (-51857001404961259723592615) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 5358 5359 5392 (-3311137273428422802473) (-51303148374586275794230822) (-550541893101555506559320) (by decide +kernel) eb54_s59 eb54_s69 eb54_s70
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb54_s72 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 5291 5358; r.1 = true ∧ (-46515433297546906982369828) ≤ r.2.1 := by decide +kernel
private theorem eb54_s73 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 5290; r.1 = true ∧ (-135803935208991495527176061) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 5290 5291 5358 (-37431500506483328821213618) (-51857001404961259723592615) (-46515433297546906982369828) (by decide +kernel) eb54_s55 eb54_s71 eb54_s72
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb54_s74 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 5155 5291; r.1 = true ∧ (-194473858936254791750156964) ≤ r.2.1 := by decide +kernel
private theorem eb54_s75 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 5155 5358; r.1 = true ∧ (-162658376758933178051573504) ≤ r.2.1 := by decide +kernel
private theorem eb54_s76 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 5155 5290; r.1 = true ∧ (-357132235695187969801730468) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 62 5155 5290 5291 5358 (-194473858936254791750156964) (-162658376758933178051573504) (by decide +kernel) eb54_s74 eb54_s75
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
def energyBlock54Lo : Int := (-1026571233988945653324865472)
theorem energyBlock54_ok : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 64 5154; r.1 = true ∧ energyBlock54Lo ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 63 5154 5155 5290 (-533635063084766187995958943) (-135803935208991495527176061) (-357132235695187969801730468) (by decide +kernel) eb54_s39 eb54_s73 eb54_s76
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

private theorem eb00_s0 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 9; r.1 = true ∧ (-16251891304027600632) ≤ r.2.1 := by decide +kernel
private theorem eb00_s1 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 25; r.1 = true ∧ (-15197833780756500832) ≤ r.2.1 := by decide +kernel
private theorem eb00_s2 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 32; r.1 = true ∧ (-29703337848305692061847) ≤ r.2.1 := by decide +kernel
private theorem eb00_s3 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 25 32; r.1 = true ∧ (-1089247496693870560414) ≤ r.2.1 := by decide +kernel
private theorem eb00_s4 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 24; r.1 = true ∧ (-30807783178780319123093) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 24 25 32 (-15197833780756500832) (-29703337848305692061847) (-1089247496693870560414) (by decide +kernel) eb00_s1 eb00_s2 eb00_s3
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb00_s5 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 9 24; r.1 = true ∧ (-1200842658173299622176) ≤ r.2.1 := by decide +kernel
private theorem eb00_s6 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 8; r.1 = true ∧ (-32024877728257646345901) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 8 9 24 (-16251891304027600632) (-30807783178780319123093) (-1200842658173299622176) (by decide +kernel) eb00_s0 eb00_s4 eb00_s5
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb00_s7 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 42; r.1 = true ∧ (-1691870070001854955893363) ≤ r.2.1 := by decide +kernel
private theorem eb00_s8 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 49; r.1 = true ∧ (-19371961454926415083395523) ≤ r.2.1 := by decide +kernel
private theorem eb00_s9 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 42 49; r.1 = true ∧ (-9220024239695840116803976) ≤ r.2.1 := by decide +kernel
private theorem eb00_s10 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 41; r.1 = true ∧ (-30283855764624110156092862) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 41 42 49 (-1691870070001854955893363) (-19371961454926415083395523) (-9220024239695840116803976) (by decide +kernel) eb00_s7 eb00_s8 eb00_s9
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb00_s11 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 58; r.1 = true ∧ (-32892038162887927675506004) ≤ r.2.1 := by decide +kernel
private theorem eb00_s12 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 65; r.1 = true ∧ (-124570555313208029743672421) ≤ r.2.1 := by decide +kernel
private theorem eb00_s13 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 58 65; r.1 = true ∧ (-101653315616801415142955868) ≤ r.2.1 := by decide +kernel
private theorem eb00_s14 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 57; r.1 = true ∧ (-259115909092897372562134293) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 57 58 65 (-32892038162887927675506004) (-124570555313208029743672421) (-101653315616801415142955868) (by decide +kernel) eb00_s11 eb00_s12 eb00_s13
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb00_s15 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 41 57; r.1 = true ∧ (-138076652594420478154628922) ≤ r.2.1 := by decide +kernel
private theorem eb00_s16 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 40; r.1 = true ∧ (-427476417451941960872856077) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 40 41 57 (-30283855764624110156092862) (-259115909092897372562134293) (-138076652594420478154628922) (by decide +kernel) eb00_s10 eb00_s14 eb00_s15
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb00_s17 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 8 40; r.1 = true ∧ (-5010844938399646433844310) ≤ r.2.1 := by decide +kernel
private theorem eb00_s18 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 7; r.1 = true ∧ (-432519287268069864953046288) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 7 8 40 (-32024877728257646345901) (-427476417451941960872856077) (-5010844938399646433844310) (by decide +kernel) eb00_s6 eb00_s16 eb00_s17
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb00_s19 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 76; r.1 = true ∧ (-207519442466456892363647913) ≤ r.2.1 := by decide +kernel
private theorem eb00_s20 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 83; r.1 = true ∧ (-174200936028032643132893927) ≤ r.2.1 := by decide +kernel
private theorem eb00_s21 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 76 83; r.1 = true ∧ (-299828385058827295933273592) ≤ r.2.1 := by decide +kernel
private theorem eb00_s22 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 75; r.1 = true ∧ (-681548763553316831429815432) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 75 76 83 (-207519442466456892363647913) (-174200936028032643132893927) (-299828385058827295933273592) (by decide +kernel) eb00_s19 eb00_s20 eb00_s21
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb00_s23 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 92; r.1 = true ∧ (-13440626603639990058239195) ≤ r.2.1 := by decide +kernel
private theorem eb00_s24 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 99; r.1 = true ∧ (-3515231510687789536450955) ≤ r.2.1 := by decide +kernel
private theorem eb00_s25 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 92 99; r.1 = true ∧ (-11400588164237356241207972) ≤ r.2.1 := by decide +kernel
private theorem eb00_s26 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 91; r.1 = true ∧ (-28356446278565135835898122) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 91 92 99 (-13440626603639990058239195) (-3515231510687789536450955) (-11400588164237356241207972) (by decide +kernel) eb00_s23 eb00_s24 eb00_s25
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb00_s27 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 75 91; r.1 = true ∧ (-211778759336284443829456464) ≤ r.2.1 := by decide +kernel
private theorem eb00_s28 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 74; r.1 = true ∧ (-921683969168166411095170018) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 74 75 91 (-681548763553316831429815432) (-28356446278565135835898122) (-211778759336284443829456464) (by decide +kernel) eb00_s22 eb00_s26 eb00_s27
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb00_s29 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 109; r.1 = true ∧ (-227847077977288549571927) ≤ r.2.1 := by decide +kernel
private theorem eb00_s30 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 116; r.1 = true ∧ (-5875473180560260612000) ≤ r.2.1 := by decide +kernel
private theorem eb00_s31 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 109 116; r.1 = true ∧ (-62313533995890225920314) ≤ r.2.1 := by decide +kernel
private theorem eb00_s32 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 108; r.1 = true ∧ (-296036085153739036104241) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 108 109 116 (-227847077977288549571927) (-5875473180560260612000) (-62313533995890225920314) (by decide +kernel) eb00_s29 eb00_s30 eb00_s31
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb00_s33 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 124; r.1 = true ∧ (-68895324832010605019) ≤ r.2.1 := by decide +kernel
private theorem eb00_s34 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 108 124; r.1 = true ∧ (-7739877592979383217474) ≤ r.2.1 := by decide +kernel
private theorem eb00_s35 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 107; r.1 = true ∧ (-303844858071550429926734) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 107 108 124 (-296036085153739036104241) (-68895324832010605019) (-7739877592979383217474) (by decide +kernel) eb00_s32 eb00_s33 eb00_s34
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb00_s36 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 74 107; r.1 = true ∧ (-23072189142953968827716788) ≤ r.2.1 := by decide +kernel
private theorem eb00_s37 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 73; r.1 = true ∧ (-945060003169191930352813540) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 73 74 107 (-921683969168166411095170018) (-303844858071550429926734) (-23072189142953968827716788) (by decide +kernel) eb00_s28 eb00_s35 eb00_s36
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb00_s38 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 7 73; r.1 = true ∧ (-976407745051748689799899588) ≤ r.2.1 := by decide +kernel
private theorem eb00_s39 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 6; r.1 = true ∧ (-2353987035489010485105759416) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 6 7 73 (-432519287268069864953046288) (-945060003169191930352813540) (-976407745051748689799899588) (by decide +kernel) eb00_s18 eb00_s37 eb00_s38
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb00_s40 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 143; r.1 = true ∧ (-36158570563124485940) ≤ r.2.1 := by decide +kernel
private theorem eb00_s41 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 160; r.1 = true ∧ (-1051786733780022603806) ≤ r.2.1 := by decide +kernel
private theorem eb00_s42 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 167; r.1 = true ∧ (-20623067295074324257384) ≤ r.2.1 := by decide +kernel
private theorem eb00_s43 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 160 167; r.1 = true ∧ (-8109906637633109536760) ≤ r.2.1 := by decide +kernel
private theorem eb00_s44 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 159; r.1 = true ∧ (-29784760666487456397950) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 159 160 167 (-1051786733780022603806) (-20623067295074324257384) (-8109906637633109536760) (by decide +kernel) eb00_s41 eb00_s42 eb00_s43
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb00_s45 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 143 159; r.1 = true ∧ (-1787609594541726000880) ≤ r.2.1 := by decide +kernel
private theorem eb00_s46 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 142; r.1 = true ∧ (-31608528831592306884770) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 142 143 159 (-36158570563124485940) (-29784760666487456397950) (-1787609594541726000880) (by decide +kernel) eb00_s40 eb00_s44 eb00_s45
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb00_s47 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 177; r.1 = true ∧ (-187177845900422176907339) ≤ r.2.1 := by decide +kernel
private theorem eb00_s48 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 184; r.1 = true ∧ (-604680945335394232877815) ≤ r.2.1 := by decide +kernel
private theorem eb00_s49 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 177 184; r.1 = true ∧ (-576414910741997417690622) ≤ r.2.1 := by decide +kernel
private theorem eb00_s50 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 176; r.1 = true ∧ (-1368273701977813827475776) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 176 177 184 (-187177845900422176907339) (-604680945335394232877815) (-576414910741997417690622) (by decide +kernel) eb00_s47 eb00_s48 eb00_s49
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb00_s51 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 193; r.1 = true ∧ (-118930692652366982774491) ≤ r.2.1 := by decide +kernel
private theorem eb00_s52 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 200; r.1 = true ∧ (-4858728206928351413411) ≤ r.2.1 := by decide +kernel
private theorem eb00_s53 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 193 200; r.1 = true ∧ (-41147312958118011563010) ≤ r.2.1 := by decide +kernel
private theorem eb00_s54 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 192; r.1 = true ∧ (-164936733817413345750912) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 192 193 200 (-118930692652366982774491) (-4858728206928351413411) (-41147312958118011563010) (by decide +kernel) eb00_s51 eb00_s52 eb00_s53
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb00_s55 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 176 192; r.1 = true ∧ (-806513293864543205278106) ≤ r.2.1 := by decide +kernel
private theorem eb00_s56 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 175; r.1 = true ∧ (-2339723729659770378504794) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 175 176 192 (-1368273701977813827475776) (-164936733817413345750912) (-806513293864543205278106) (by decide +kernel) eb00_s50 eb00_s54 eb00_s55
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb00_s57 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 142 175; r.1 = true ∧ (-450766254933282415388434) ≤ r.2.1 := by decide +kernel
private theorem eb00_s58 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 141; r.1 = true ∧ (-2822098513424645100777998) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 141 142 175 (-31608528831592306884770) (-2339723729659770378504794) (-450766254933282415388434) (by decide +kernel) eb00_s46 eb00_s56 eb00_s57
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb00_s59 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 210; r.1 = true ∧ (-43997454069317619578) ≤ r.2.1 := by decide +kernel
private theorem eb00_s60 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 226; r.1 = true ∧ (-16204299807583496747) ≤ r.2.1 := by decide +kernel
private theorem eb00_s61 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 210 226; r.1 = true ∧ (-44202482769467950726) ≤ r.2.1 := by decide +kernel
private theorem eb00_s62 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 209; r.1 = true ∧ (-104404236646369067051) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 209 210 226 (-43997454069317619578) (-16204299807583496747) (-44202482769467950726) (by decide +kernel) eb00_s59 eb00_s60 eb00_s61
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb00_s63 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 243; r.1 = true ∧ (-33339599238046440056) ≤ r.2.1 := by decide +kernel
private theorem eb00_s64 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 260; r.1 = true ∧ (-2097164138071532854426) ≤ r.2.1 := by decide +kernel
private theorem eb00_s65 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 267; r.1 = true ∧ (-38311083453390443070953) ≤ r.2.1 := by decide +kernel
private theorem eb00_s66 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 260 267; r.1 = true ∧ (-15490011497824098871742) ≤ r.2.1 := by decide +kernel
private theorem eb00_s67 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 259; r.1 = true ∧ (-55898259089286074797121) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 259 260 267 (-2097164138071532854426) (-38311083453390443070953) (-15490011497824098871742) (by decide +kernel) eb00_s64 eb00_s65 eb00_s66
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb00_s68 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 243 259; r.1 = true ∧ (-2318631200569999647958) ≤ r.2.1 := by decide +kernel
private theorem eb00_s69 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 242; r.1 = true ∧ (-58250229889094120885135) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 242 243 259 (-33339599238046440056) (-55898259089286074797121) (-2318631200569999647958) (by decide +kernel) eb00_s63 eb00_s67 eb00_s68
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb00_s70 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 209 242; r.1 = true ∧ (-3566720716966554351104) ≤ r.2.1 := by decide +kernel
private theorem eb00_s71 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 208; r.1 = true ∧ (-61921354842707044303290) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 208 209 242 (-104404236646369067051) (-58250229889094120885135) (-3566720716966554351104) (by decide +kernel) eb00_s62 eb00_s69 eb00_s70
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb00_s72 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 141 208; r.1 = true ∧ (-590074045035152431688906) ≤ r.2.1 := by decide +kernel
private theorem eb00_s73 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 140; r.1 = true ∧ (-3474093913302504576770194) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 140 141 208 (-2822098513424645100777998) (-61921354842707044303290) (-590074045035152431688906) (by decide +kernel) eb00_s58 eb00_s71 eb00_s72
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb00_s74 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 6 140; r.1 = true ∧ (-126650408691190055425299972) ≤ r.2.1 := by decide +kernel
def energyBlock00Lo : Int := (-2484111538093503045107829582)
theorem energyBlock00_ok : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 64 5; r.1 = true ∧ energyBlock00Lo ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 63 5 6 140 (-2353987035489010485105759416) (-3474093913302504576770194) (-126650408691190055425299972) (by decide +kernel) eb00_s39 eb00_s73 eb00_s74
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

private theorem eb21_s0 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 1087 2172; r.1 = true ∧ (-5267196389021549006923712594) ≤ r.2.1 := by decide +kernel
private theorem eb21_s1 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 1629 2172; r.1 = true ∧ (-1051652229891158798339892356) ≤ r.2.1 := by decide +kernel
private theorem eb21_s2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 58 1900 2174; r.1 = true ∧ (-1451637806940734447143761922) ≤ r.2.1 := by decide +kernel
private theorem eb21_s3 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 55 2035 2177; r.1 = true ∧ (-198306022037243790831693102) ≤ r.2.1 := by decide +kernel
private theorem eb21_s4 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 55 2035 2192; r.1 = true ∧ (-422842046977262722245379974) ≤ r.2.1 := by decide +kernel
private theorem eb21_s5 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 56 2035 2176; r.1 = true ∧ (-621148069014506513077073076) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 55 2035 2176 2177 2192 (-198306022037243790831693102) (-422842046977262722245379974) (by decide +kernel) eb21_s3 eb21_s4
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb21_s6 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 56 2035 2208; r.1 = true ∧ (-81079292131644837530421532) ≤ r.2.1 := by decide +kernel
private theorem eb21_s7 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 57 2035 2175; r.1 = true ∧ (-702227361146151350607494608) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 56 2035 2175 2176 2208 (-621148069014506513077073076) (-81079292131644837530421532) (by decide +kernel) eb21_s5 eb21_s6
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb21_s8 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 57 2035 2241; r.1 = true ∧ (-775670554428083974391720) ≤ r.2.1 := by decide +kernel
private theorem eb21_s9 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 58 2035 2174; r.1 = true ∧ (-703003031700579434581886328) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 57 2035 2174 2175 2241 (-702227361146151350607494608) (-775670554428083974391720) (by decide +kernel) eb21_s7 eb21_s8
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb21_s10 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 1899 2174; r.1 = true ∧ (-2154640838641313881725648250) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 58 1899 2174 1900 2035 (-1451637806940734447143761922) (-703003031700579434581886328) (by decide +kernel) eb21_s2 eb21_s9
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb21_s11 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 1899 2308; r.1 = true ∧ (-196807453406219274368790090) ≤ r.2.1 := by decide +kernel
private theorem eb21_s12 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 1899 2173; r.1 = true ∧ (-2351448292047533156094438340) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 59 1899 2173 2174 2308 (-2154640838641313881725648250) (-196807453406219274368790090) (by decide +kernel) eb21_s10 eb21_s11
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb21_s13 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 1899 2443; r.1 = true ∧ (-1975223769405730009934724316) ≤ r.2.1 := by decide +kernel
private theorem eb21_s14 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 1899 2172; r.1 = true ∧ (-4326672061453263166029162656) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 60 1899 2172 2173 2443 (-2351448292047533156094438340) (-1975223769405730009934724316) (by decide +kernel) eb21_s12 eb21_s13
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb21_s15 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 1628 2172; r.1 = true ∧ (-5378324291344421964369055012) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 61 1628 2172 1629 1899 (-1051652229891158798339892356) (-4326672061453263166029162656) (by decide +kernel) eb21_s1 eb21_s14
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb21_s16 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 1086 2172; r.1 = true ∧ (-10645520680365970971292767606) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 62 1086 2172 1087 1628 (-5267196389021549006923712594) (-5378324291344421964369055012) (by decide +kernel) eb21_s0 eb21_s15
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb21_s17 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 1086 2713; r.1 = true ∧ (-6952623936007562020294948030) ≤ r.2.1 := by decide +kernel
def energyBlock21Lo : Int := (-17598144616373532991587715636)
theorem energyBlock21_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 1086 2171; r.1 = true ∧ energyBlock21Lo ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 63 1086 2171 2172 2713 (-10645520680365970971292767606) (-6952623936007562020294948030) (by decide +kernel) eb21_s16 eb21_s17
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

private theorem eb29_s0 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 2174 2443; r.1 = true ∧ (-2019209385565257455923651618) ≤ r.2.1 := by decide +kernel
private theorem eb29_s1 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 2309 2445; r.1 = true ∧ (-41107161572602130824997878) ≤ r.2.1 := by decide +kernel
private theorem eb29_s2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 2376 2445; r.1 = true ∧ (-52430908735002231358556718) ≤ r.2.1 := by decide +kernel
private theorem eb29_s3 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 2308 2445; r.1 = true ∧ (-93538070307604362183554596) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 60 2308 2445 2309 2376 (-41107161572602130824997878) (-52430908735002231358556718) (by decide +kernel) eb29_s1 eb29_s2
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb29_s4 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 2308 2511; r.1 = true ∧ (-175291761753903088336111900) ≤ r.2.1 := by decide +kernel
private theorem eb29_s5 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 2308 2444; r.1 = true ∧ (-268829832061507450519666496) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 61 2308 2444 2445 2511 (-93538070307604362183554596) (-175291761753903088336111900) (by decide +kernel) eb29_s3 eb29_s4
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb29_s6 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 2308 2578; r.1 = true ∧ (-27604088983545793951253808) ≤ r.2.1 := by decide +kernel
private theorem eb29_s7 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 2308 2443; r.1 = true ∧ (-296433921045053244470920304) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 62 2308 2443 2444 2578 (-268829832061507450519666496) (-27604088983545793951253808) (by decide +kernel) eb29_s5 eb29_s6
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
def energyBlock29Lo : Int := (-2315643306610310700394571922)
theorem energyBlock29_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 2173 2443; r.1 = true ∧ energyBlock29Lo ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 63 2173 2443 2174 2308 (-2019209385565257455923651618) (-296433921045053244470920304) (by decide +kernel) eb29_s0 eb29_s7
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

end Trace86.Cert

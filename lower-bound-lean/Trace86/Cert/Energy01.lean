module

public import Trace86.Cert.Tree

@[expose] public section

namespace Trace86.Cert

open Trace86.Fmm

private theorem eb72_s0 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7057; r.1 = true ∧ (-16650275659005297182) ≤ r.2.1 := by decide +kernel
private theorem eb72_s1 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7072; r.1 = true ∧ (-8471252480205573822796) ≤ r.2.1 := by decide +kernel
private theorem eb72_s2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 7057 7072; r.1 = true ∧ (-630540596118445507188) ≤ r.2.1 := by decide +kernel
private theorem eb72_s3 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 7056; r.1 = true ∧ (-9118443351983024627166) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 7056 7057 7072 (-16650275659005297182) (-8471252480205573822796) (-630540596118445507188) (by decide +kernel) eb72_s0 eb72_s1 eb72_s2
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb72_s4 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7090; r.1 = true ∧ (-234201034091060019032998) ≤ r.2.1 := by decide +kernel
private theorem eb72_s5 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7097; r.1 = true ∧ (-3457514699419121919044404) ≤ r.2.1 := by decide +kernel
private theorem eb72_s6 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 7090 7097; r.1 = true ∧ (-1414573796971218348465834) ≤ r.2.1 := by decide +kernel
private theorem eb72_s7 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7089; r.1 = true ∧ (-5106289530481400286543236) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 7089 7090 7097 (-234201034091060019032998) (-3457514699419121919044404) (-1414573796971218348465834) (by decide +kernel) eb72_s4 eb72_s5 eb72_s6
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb72_s8 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7106; r.1 = true ∧ (-12162612611225202690163735) ≤ r.2.1 := by decide +kernel
private theorem eb72_s9 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7113; r.1 = true ∧ (-22328031762702987891905249) ≤ r.2.1 := by decide +kernel
private theorem eb72_s10 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 7106 7113; r.1 = true ∧ (-24874710918884692849421680) ≤ r.2.1 := by decide +kernel
private theorem eb72_s11 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7105; r.1 = true ∧ (-59365355292812883431490664) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 7105 7106 7113 (-12162612611225202690163735) (-22328031762702987891905249) (-24874710918884692849421680) (by decide +kernel) eb72_s8 eb72_s9 eb72_s10
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb72_s12 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 7089 7105; r.1 = true ∧ (-25496675141687705579641004) ≤ r.2.1 := by decide +kernel
private theorem eb72_s13 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 7088; r.1 = true ∧ (-89968319964981989297674904) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 7088 7089 7105 (-5106289530481400286543236) (-59365355292812883431490664) (-25496675141687705579641004) (by decide +kernel) eb72_s7 eb72_s11 eb72_s12
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb72_s14 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 7056 7088; r.1 = true ∧ (-1165418818302084673726308) ≤ r.2.1 := by decide +kernel
private theorem eb72_s15 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 7055; r.1 = true ∧ (-91142857226636056996028378) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 7055 7056 7088 (-9118443351983024627166) (-89968319964981989297674904) (-1165418818302084673726308) (by decide +kernel) eb72_s3 eb72_s13 eb72_s14
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb72_s16 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7124; r.1 = true ∧ (-17862975553118887748177358) ≤ r.2.1 := by decide +kernel
private theorem eb72_s17 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7131; r.1 = true ∧ (-10420912524744437104090052) ≤ r.2.1 := by decide +kernel
private theorem eb72_s18 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 7124 7131; r.1 = true ∧ (-20709932324615680758076172) ≤ r.2.1 := by decide +kernel
private theorem eb72_s19 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7123; r.1 = true ∧ (-48993820402479005610343582) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 7123 7124 7131 (-17862975553118887748177358) (-10420912524744437104090052) (-20709932324615680758076172) (by decide +kernel) eb72_s16 eb72_s17 eb72_s18
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb72_s20 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7140; r.1 = true ∧ (-1835474277659155474469072) ≤ r.2.1 := by decide +kernel
private theorem eb72_s21 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7147; r.1 = true ∧ (-144299156096411061225790) ≤ r.2.1 := by decide +kernel
private theorem eb72_s22 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 7140 7147; r.1 = true ∧ (-820648765732134270181354) ≤ r.2.1 := by decide +kernel
private theorem eb72_s23 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7139; r.1 = true ∧ (-2800422199487700805876216) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 7139 7140 7147 (-1835474277659155474469072) (-144299156096411061225790) (-820648765732134270181354) (by decide +kernel) eb72_s20 eb72_s21 eb72_s22
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb72_s24 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 7123 7139; r.1 = true ∧ (-17151054975828944290708812) ≤ r.2.1 := by decide +kernel
private theorem eb72_s25 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 7122; r.1 = true ∧ (-68945297577795650706928610) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 7122 7123 7139 (-48993820402479005610343582) (-2800422199487700805876216) (-17151054975828944290708812) (by decide +kernel) eb72_s19 eb72_s23 eb72_s24
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb72_s26 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7156; r.1 = true ∧ (-10755506594307713086479) ≤ r.2.1 := by decide +kernel
private theorem eb72_s27 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7172; r.1 = true ∧ (-24285694205766315440) ≤ r.2.1 := by decide +kernel
private theorem eb72_s28 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 7156 7172; r.1 = true ∧ (-873518599417231773256) ≤ r.2.1 := by decide +kernel
private theorem eb72_s29 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 7155; r.1 = true ∧ (-11653310887930711175175) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 7155 7156 7172 (-10755506594307713086479) (-24285694205766315440) (-873518599417231773256) (by decide +kernel) eb72_s26 eb72_s27 eb72_s28
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb72_s30 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 7122 7155; r.1 = true ∧ (-1166017526728930669192472) ≤ r.2.1 := by decide +kernel
private theorem eb72_s31 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 7121; r.1 = true ∧ (-70122968415412512087296257) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 7121 7122 7155 (-68945297577795650706928610) (-11653310887930711175175) (-1166017526728930669192472) (by decide +kernel) eb72_s25 eb72_s29 eb72_s30
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb72_s32 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 7055 7121; r.1 = true ∧ (-113875685610187967785517470) ≤ r.2.1 := by decide +kernel
private theorem eb72_s33 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 7054; r.1 = true ∧ (-275141511252236536868842105) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 7054 7055 7121 (-91142857226636056996028378) (-70122968415412512087296257) (-113875685610187967785517470) (by decide +kernel) eb72_s15 eb72_s31 eb72_s32
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb72_s34 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7191; r.1 = true ∧ (-6387745062215784083426) ≤ r.2.1 := by decide +kernel
private theorem eb72_s35 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7208; r.1 = true ∧ (-127074719009679005248324) ≤ r.2.1 := by decide +kernel
private theorem eb72_s36 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7215; r.1 = true ∧ (-1315232278717052346131319) ≤ r.2.1 := by decide +kernel
private theorem eb72_s37 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 7208 7215; r.1 = true ∧ (-656942977363170487692300) ≤ r.2.1 := by decide +kernel
private theorem eb72_s38 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7207; r.1 = true ∧ (-2099249975089901839071943) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 7207 7208 7215 (-127074719009679005248324) (-1315232278717052346131319) (-656942977363170487692300) (by decide +kernel) eb72_s35 eb72_s36 eb72_s37
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb72_s39 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 7191 7207; r.1 = true ∧ (-177003272199455744519610) ≤ r.2.1 := by decide +kernel
private theorem eb72_s40 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 7190; r.1 = true ∧ (-2282640992351573367674979) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 7190 7191 7207 (-6387745062215784083426) (-2099249975089901839071943) (-177003272199455744519610) (by decide +kernel) eb72_s34 eb72_s38 eb72_s39
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb72_s41 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7225; r.1 = true ∧ (-4290443207901386867469033) ≤ r.2.1 := by decide +kernel
private theorem eb72_s42 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7232; r.1 = true ∧ (-15174711756773882065277747) ≤ r.2.1 := by decide +kernel
private theorem eb72_s43 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 7225 7232; r.1 = true ∧ (-12337991326603419310715666) ≤ r.2.1 := by decide +kernel
private theorem eb72_s44 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7224; r.1 = true ∧ (-31803146291278688243462446) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 7224 7225 7232 (-4290443207901386867469033) (-15174711756773882065277747) (-12337991326603419310715666) (by decide +kernel) eb72_s41 eb72_s42 eb72_s43
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb72_s45 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7241; r.1 = true ∧ (-16770898717862760185573429) ≤ r.2.1 := by decide +kernel
private theorem eb72_s46 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7248; r.1 = true ∧ (-20305057762546977121450005) ≤ r.2.1 := by decide +kernel
private theorem eb72_s47 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 7241 7248; r.1 = true ∧ (-27727387727934029786883294) ≤ r.2.1 := by decide +kernel
private theorem eb72_s48 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7240; r.1 = true ∧ (-64803344208343767093906728) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 7240 7241 7248 (-16770898717862760185573429) (-20305057762546977121450005) (-27727387727934029786883294) (by decide +kernel) eb72_s45 eb72_s46 eb72_s47
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb72_s49 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 7224 7240; r.1 = true ∧ (-65851511245329999626568780) ≤ r.2.1 := by decide +kernel
private theorem eb72_s50 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 7223; r.1 = true ∧ (-162458001744952454963937954) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 7223 7224 7240 (-31803146291278688243462446) (-64803344208343767093906728) (-65851511245329999626568780) (by decide +kernel) eb72_s44 eb72_s48 eb72_s49
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb72_s51 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 7190 7223; r.1 = true ∧ (-26273034608808705252864164) ≤ r.2.1 := by decide +kernel
private theorem eb72_s52 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 7189; r.1 = true ∧ (-191013677346112733584477097) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 7189 7190 7223 (-2282640992351573367674979) (-162458001744952454963937954) (-26273034608808705252864164) (by decide +kernel) eb72_s40 eb72_s50 eb72_s51
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb72_s53 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7259; r.1 = true ∧ (-15929383568553798276553342) ≤ r.2.1 := by decide +kernel
private theorem eb72_s54 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7266; r.1 = true ∧ (-19023537051041989270057061) ≤ r.2.1 := by decide +kernel
private theorem eb72_s55 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 7259 7266; r.1 = true ∧ (-26158961928892080246521650) ≤ r.2.1 := by decide +kernel
private theorem eb72_s56 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7258; r.1 = true ∧ (-61111882548487867793132053) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 7258 7259 7266 (-15929383568553798276553342) (-19023537051041989270057061) (-26158961928892080246521650) (by decide +kernel) eb72_s53 eb72_s54 eb72_s55
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb72_s57 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7275; r.1 = true ∧ (-14564375938866837070310039) ≤ r.2.1 := by decide +kernel
private theorem eb72_s58 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7282; r.1 = true ∧ (-16513970020900534814253785) ≤ r.2.1 := by decide +kernel
private theorem eb72_s59 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 7275 7282; r.1 = true ∧ (-23317880077611541862596056) ≤ r.2.1 := by decide +kernel
private theorem eb72_s60 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7274; r.1 = true ∧ (-54396226037378913747159880) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 7274 7275 7282 (-14564375938866837070310039) (-16513970020900534814253785) (-23317880077611541862596056) (by decide +kernel) eb72_s57 eb72_s58 eb72_s59
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb72_s61 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 7258 7274; r.1 = true ∧ (-82665928230378892654007230) ≤ r.2.1 := by decide +kernel
private theorem eb72_s62 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 7257; r.1 = true ∧ (-198174036816245674194299163) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 7257 7258 7274 (-61111882548487867793132053) (-54396226037378913747159880) (-82665928230378892654007230) (by decide +kernel) eb72_s56 eb72_s60 eb72_s61
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb72_s63 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7292; r.1 = true ∧ (-11034728305302955292520978) ≤ r.2.1 := by decide +kernel
private theorem eb72_s64 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7299; r.1 = true ∧ (-2441404628312829369649027) ≤ r.2.1 := by decide +kernel
private theorem eb72_s65 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 7292 7299; r.1 = true ∧ (-7895549056050518398188584) ≤ r.2.1 := by decide +kernel
private theorem eb72_s66 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7291; r.1 = true ∧ (-21371681989666303060358589) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 7291 7292 7299 (-11034728305302955292520978) (-2441404628312829369649027) (-7895549056050518398188584) (by decide +kernel) eb72_s63 eb72_s64 eb72_s65
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb72_s67 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7308; r.1 = true ∧ (-681138361360459458026741) ≤ r.2.1 := by decide +kernel
private theorem eb72_s68 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7315; r.1 = true ∧ (-20701350912083312680649) ≤ r.2.1 := by decide +kernel
private theorem eb72_s69 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 7308 7315; r.1 = true ∧ (-185700199768615766828152) ≤ r.2.1 := by decide +kernel
private theorem eb72_s70 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7307; r.1 = true ∧ (-887539912041158537535542) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 7307 7308 7315 (-681138361360459458026741) (-20701350912083312680649) (-185700199768615766828152) (by decide +kernel) eb72_s67 eb72_s68 eb72_s69
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb72_s71 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 7291 7307; r.1 = true ∧ (-6414355873936484990587064) ≤ r.2.1 := by decide +kernel
private theorem eb72_s72 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 7290; r.1 = true ∧ (-28673577775643946588481195) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 7290 7291 7307 (-21371681989666303060358589) (-887539912041158537535542) (-6414355873936484990587064) (by decide +kernel) eb72_s66 eb72_s70 eb72_s71
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb72_s73 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 7257 7290; r.1 = true ∧ (-103841030106324861141428902) ≤ r.2.1 := by decide +kernel
private theorem eb72_s74 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 7256; r.1 = true ∧ (-330688644698214481924209260) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 7256 7257 7290 (-198174036816245674194299163) (-28673577775643946588481195) (-103841030106324861141428902) (by decide +kernel) eb72_s62 eb72_s72 eb72_s73
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb72_s75 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 7189 7256; r.1 = true ∧ (-332554078352683693130038716) ≤ r.2.1 := by decide +kernel
private theorem eb72_s76 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 7188; r.1 = true ∧ (-854256400397010908638725073) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 7188 7189 7256 (-191013677346112733584477097) (-330688644698214481924209260) (-332554078352683693130038716) (by decide +kernel) eb72_s52 eb72_s74 eb72_s75
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb72_s77 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 7055 7189; r.1 = true ∧ (-145392196828017107596558218) ≤ r.2.1 := by decide +kernel
private theorem eb72_s78 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 7121 7189; r.1 = true ∧ (-157520028818700612909437346) ≤ r.2.1 := by decide +kernel
private theorem eb72_s79 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 7054 7189; r.1 = true ∧ (-302912225646717720505995564) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 61 7054 7189 7055 7121 (-145392196828017107596558218) (-157520028818700612909437346) (by decide +kernel) eb72_s77 eb72_s78
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb72_s80 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 7054 7256; r.1 = true ∧ (-295966906292108454916588464) ≤ r.2.1 := by decide +kernel
private theorem eb72_s81 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 7054 7188; r.1 = true ∧ (-598879131938826175422584028) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 62 7054 7188 7189 7256 (-302912225646717720505995564) (-295966906292108454916588464) (by decide +kernel) eb72_s79 eb72_s80
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
def energyBlock72Lo : Int := (-1728277043588073620930151206)
theorem energyBlock72_ok : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 64 7053; r.1 = true ∧ energyBlock72Lo ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 63 7053 7054 7188 (-275141511252236536868842105) (-854256400397010908638725073) (-598879131938826175422584028) (by decide +kernel) eb72_s33 eb72_s76 eb72_s81
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

private theorem eb39_s0 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3261; r.1 = true ∧ (-732337555386701100) ≤ r.2.1 := by decide +kernel
private theorem eb39_s1 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3276; r.1 = true ∧ (-782415600345519036) ≤ r.2.1 := by decide +kernel
private theorem eb39_s2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 3261 3276; r.1 = true ∧ (-1084349772208109978) ≤ r.2.1 := by decide +kernel
private theorem eb39_s3 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 3260; r.1 = true ∧ (-2599102927940330114) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 3260 3261 3276 (-732337555386701100) (-782415600345519036) (-1084349772208109978) (by decide +kernel) eb39_s0 eb39_s1 eb39_s2
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb39_s4 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3293; r.1 = true ∧ (-774461154100978765) ≤ r.2.1 := by decide +kernel
private theorem eb39_s5 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3309; r.1 = true ∧ (-792460023277532880) ≤ r.2.1 := by decide +kernel
private theorem eb39_s6 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 3293 3309; r.1 = true ∧ (-1119063273095562798) ≤ r.2.1 := by decide +kernel
private theorem eb39_s7 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 3292; r.1 = true ∧ (-2685984450474074443) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 3292 3293 3309 (-774461154100978765) (-792460023277532880) (-1119063273095562798) (by decide +kernel) eb39_s4 eb39_s5 eb39_s6
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb39_s8 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 3260 3292; r.1 = true ∧ (-3528617747892251634) ≤ r.2.1 := by decide +kernel
private theorem eb39_s9 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 3259; r.1 = true ∧ (-8813705126306656191) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 3259 3260 3292 (-2599102927940330114) (-2685984450474074443) (-3528617747892251634) (by decide +kernel) eb39_s3 eb39_s7 eb39_s8
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb39_s10 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3327; r.1 = true ∧ (-841040892427836972) ≤ r.2.1 := by decide +kernel
private theorem eb39_s11 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3343; r.1 = true ∧ (-937846307804933799) ≤ r.2.1 := by decide +kernel
private theorem eb39_s12 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 3327 3343; r.1 = true ∧ (-1269209886945180166) ≤ r.2.1 := by decide +kernel
private theorem eb39_s13 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 3326; r.1 = true ∧ (-3048097087177950937) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 3326 3327 3343 (-841040892427836972) (-937846307804933799) (-1269209886945180166) (by decide +kernel) eb39_s10 eb39_s11 eb39_s12
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb39_s14 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3360; r.1 = true ∧ (-1131040486054613833) ≤ r.2.1 := by decide +kernel
private theorem eb39_s15 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3376; r.1 = true ∧ (-1617829263641022392) ≤ r.2.1 := by decide +kernel
private theorem eb39_s16 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 3360 3376; r.1 = true ∧ (-1926846007260953576) ≤ r.2.1 := by decide +kernel
private theorem eb39_s17 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 3359; r.1 = true ∧ (-4675715756956589801) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 3359 3360 3376 (-1131040486054613833) (-1617829263641022392) (-1926846007260953576) (by decide +kernel) eb39_s14 eb39_s15 eb39_s16
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb39_s18 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 3326 3359; r.1 = true ∧ (-5001839245815590982) ≤ r.2.1 := by decide +kernel
private theorem eb39_s19 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 3325; r.1 = true ∧ (-12725652089950131720) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 3325 3326 3359 (-3048097087177950937) (-4675715756956589801) (-5001839245815590982) (by decide +kernel) eb39_s13 eb39_s17 eb39_s18
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb39_s20 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 3259 3325; r.1 = true ∧ (-12531651604889165782) ≤ r.2.1 := by decide +kernel
private theorem eb39_s21 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 3258; r.1 = true ∧ (-34071008821145953693) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 3258 3259 3325 (-8813705126306656191) (-12725652089950131720) (-12531651604889165782) (by decide +kernel) eb39_s9 eb39_s19 eb39_s20
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb39_s22 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3395; r.1 = true ∧ (-4710065042931334096) ≤ r.2.1 := by decide +kernel
private theorem eb39_s23 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3411; r.1 = true ∧ (-24355473060874371055) ≤ r.2.1 := by decide +kernel
private theorem eb39_s24 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 3395 3411; r.1 = true ∧ (-16463445216338481828) ≤ r.2.1 := by decide +kernel
private theorem eb39_s25 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 3394; r.1 = true ∧ (-45528983320144186979) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 3394 3395 3411 (-4710065042931334096) (-24355473060874371055) (-16463445216338481828) (by decide +kernel) eb39_s22 eb39_s23 eb39_s24
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb39_s26 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3429; r.1 = true ∧ (-2059549761668977769102) ≤ r.2.1 := by decide +kernel
private theorem eb39_s27 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3436; r.1 = true ∧ (-87789812321581184682393) ≤ r.2.1 := by decide +kernel
private theorem eb39_s28 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 3429 3436; r.1 = true ∧ (-21568579523508003607972) ≤ r.2.1 := by decide +kernel
private theorem eb39_s29 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3428; r.1 = true ∧ (-111417941606758166059467) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 3428 3429 3436 (-2059549761668977769102) (-87789812321581184682393) (-21568579523508003607972) (by decide +kernel) eb39_s26 eb39_s27 eb39_s28
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb39_s30 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3445; r.1 = true ∧ (-2987927515937072393360970) ≤ r.2.1 := by decide +kernel
private theorem eb39_s31 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3452; r.1 = true ∧ (-26128786569589479927726274) ≤ r.2.1 := by decide +kernel
private theorem eb39_s32 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 3445 3452; r.1 = true ∧ (-13300127110727373829959718) ≤ r.2.1 := by decide +kernel
private theorem eb39_s33 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3444; r.1 = true ∧ (-42416841196253926151046962) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 3444 3445 3452 (-2987927515937072393360970) (-26128786569589479927726274) (-13300127110727373829959718) (by decide +kernel) eb39_s30 eb39_s31 eb39_s32
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb39_s34 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 3428 3444; r.1 = true ∧ (-3017708378758020343466884) ≤ r.2.1 := by decide +kernel
private theorem eb39_s35 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 3427; r.1 = true ∧ (-45545967516618704660573313) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 3427 3428 3444 (-111417941606758166059467) (-42416841196253926151046962) (-3017708378758020343466884) (by decide +kernel) eb39_s29 eb39_s33 eb39_s34
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb39_s36 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 3394 3427; r.1 = true ∧ (-62309775453126192404708) ≤ r.2.1 := by decide +kernel
private theorem eb39_s37 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 3393; r.1 = true ∧ (-45608322821055150997165000) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 3393 3394 3427 (-45528983320144186979) (-45545967516618704660573313) (-62309775453126192404708) (by decide +kernel) eb39_s25 eb39_s35 eb39_s36
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb39_s38 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3463; r.1 = true ∧ (-34101286942654418106221362) ≤ r.2.1 := by decide +kernel
private theorem eb39_s39 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3470; r.1 = true ∧ (-54802946359784388063082091) ≤ r.2.1 := by decide +kernel
private theorem eb39_s40 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 3463 3470; r.1 = true ∧ (-64977717433232929244345970) ≤ r.2.1 := by decide +kernel
private theorem eb39_s41 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3462; r.1 = true ∧ (-153881950735671735413649423) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 3462 3463 3470 (-34101286942654418106221362) (-54802946359784388063082091) (-64977717433232929244345970) (by decide +kernel) eb39_s38 eb39_s39 eb39_s40
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb39_s42 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3479; r.1 = true ∧ (-35339490496049834286645704) ≤ r.2.1 := by decide +kernel
private theorem eb39_s43 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3486; r.1 = true ∧ (-10607129595255939779271159) ≤ r.2.1 := by decide +kernel
private theorem eb39_s44 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 3479 3486; r.1 = true ∧ (-29843128683313066421726436) ≤ r.2.1 := by decide +kernel
private theorem eb39_s45 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3478; r.1 = true ∧ (-75789748774618840487643299) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 3478 3479 3486 (-35339490496049834286645704) (-10607129595255939779271159) (-29843128683313066421726436) (by decide +kernel) eb39_s42 eb39_s43 eb39_s44
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb39_s46 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 3462 3478; r.1 = true ∧ (-157924562520577601953015872) ≤ r.2.1 := by decide +kernel
private theorem eb39_s47 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 3461; r.1 = true ∧ (-387596262030868177854308594) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 3461 3462 3478 (-153881950735671735413649423) (-75789748774618840487643299) (-157924562520577601953015872) (by decide +kernel) eb39_s41 eb39_s45 eb39_s46
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb39_s48 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3496; r.1 = true ∧ (-2974949643035752288303976) ≤ r.2.1 := by decide +kernel
private theorem eb39_s49 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3503; r.1 = true ∧ (-264823592913495633627533) ≤ r.2.1 := by decide +kernel
private theorem eb39_s50 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 3496 3503; r.1 = true ∧ (-1435090387872101588385388) ≤ r.2.1 := by decide +kernel
private theorem eb39_s51 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3495; r.1 = true ∧ (-4674863623821349510316897) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 3495 3496 3503 (-2974949643035752288303976) (-264823592913495633627533) (-1435090387872101588385388) (by decide +kernel) eb39_s48 eb39_s49 eb39_s50
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb39_s52 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3511; r.1 = true ∧ (-4159159508009291446411) ≤ r.2.1 := by decide +kernel
private theorem eb39_s53 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 3495 3511; r.1 = true ∧ (-211833652647946818180654) ≤ r.2.1 := by decide +kernel
private theorem eb39_s54 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 3494; r.1 = true ∧ (-4890856435977305619943962) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 3494 3495 3511 (-4674863623821349510316897) (-4159159508009291446411) (-211833652647946818180654) (by decide +kernel) eb39_s51 eb39_s52 eb39_s53
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb39_s55 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 3461 3494; r.1 = true ∧ (-60031723236597499706593258) ≤ r.2.1 := by decide +kernel
private theorem eb39_s56 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 3460; r.1 = true ∧ (-452518841703442983180845814) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 3460 3461 3494 (-387596262030868177854308594) (-4890856435977305619943962) (-60031723236597499706593258) (by decide +kernel) eb39_s47 eb39_s54 eb39_s55
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb39_s57 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 3393 3460; r.1 = true ∧ (-199715005668293964774187562) ≤ r.2.1 := by decide +kernel
private theorem eb39_s58 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 3392; r.1 = true ∧ (-697842170192792098952198376) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 3392 3393 3460 (-45608322821055150997165000) (-452518841703442983180845814) (-199715005668293964774187562) (by decide +kernel) eb39_s37 eb39_s56 eb39_s57
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb39_s59 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 3258 3392; r.1 = true ∧ (-155863533916475007603850) ≤ r.2.1 := by decide +kernel
def energyBlock39Lo : Int := (-697998067797717395105755919)
theorem energyBlock39_ok : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 64 3257; r.1 = true ∧ energyBlock39Lo ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 63 3257 3258 3392 (-34071008821145953693) (-697842170192792098952198376) (-155863533916475007603850) (by decide +kernel) eb39_s21 eb39_s58 eb39_s59
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

private theorem eb46_s0 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 3256 4341; r.1 = true ∧ (-2902297386337901707295091798) ≤ r.2.1 := by decide +kernel
private theorem eb46_s1 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 3798 4342; r.1 = true ∧ (-1587193692360194248160711964) ≤ r.2.1 := by decide +kernel
private theorem eb46_s2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 4069 4343; r.1 = true ∧ (-62710139609561511278870536) ≤ r.2.1 := by decide +kernel
private theorem eb46_s3 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 57 4205 4344; r.1 = true ∧ (-209822869555220805156687688) ≤ r.2.1 := by decide +kernel
private theorem eb46_s4 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 55 4273 4345; r.1 = true ∧ (-288330575141378780412380612) ≤ r.2.1 := by decide +kernel
private theorem eb46_s5 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 55 4306 4345; r.1 = true ∧ (-9870759345423576863726964) ≤ r.2.1 := by decide +kernel
private theorem eb46_s6 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 56 4272 4345; r.1 = true ∧ (-298201334486802357276107576) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 55 4272 4345 4273 4306 (-288330575141378780412380612) (-9870759345423576863726964) (by decide +kernel) eb46_s4 eb46_s5
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb46_s7 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 56 4272 4411; r.1 = true ∧ (-198287120541928440290901492) ≤ r.2.1 := by decide +kernel
private theorem eb46_s8 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 57 4272 4344; r.1 = true ∧ (-496488455028730797567009068) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 56 4272 4344 4345 4411 (-298201334486802357276107576) (-198287120541928440290901492) (by decide +kernel) eb46_s6 eb46_s7
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb46_s9 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 58 4204 4344; r.1 = true ∧ (-706311324583951602723696756) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 57 4204 4344 4205 4272 (-209822869555220805156687688) (-496488455028730797567009068) (by decide +kernel) eb46_s3 eb46_s8
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb46_s10 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 58 4204 4478; r.1 = true ∧ (-391853119524347459633208628) ≤ r.2.1 := by decide +kernel
private theorem eb46_s11 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 4204 4343; r.1 = true ∧ (-1098164444108299062356905384) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 58 4204 4343 4344 4478 (-706311324583951602723696756) (-391853119524347459633208628) (by decide +kernel) eb46_s9 eb46_s10
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb46_s12 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 4068 4343; r.1 = true ∧ (-1160874583717860573635775920) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 59 4068 4343 4069 4204 (-62710139609561511278870536) (-1098164444108299062356905384) (by decide +kernel) eb46_s2 eb46_s11
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb46_s13 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 4068 4613; r.1 = true ∧ (-816128705132038075916394696) ≤ r.2.1 := by decide +kernel
private theorem eb46_s14 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 4068 4342; r.1 = true ∧ (-1977003288849898649552170616) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 60 4068 4342 4343 4613 (-1160874583717860573635775920) (-816128705132038075916394696) (by decide +kernel) eb46_s12 eb46_s13
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb46_s15 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 3797 4342; r.1 = true ∧ (-3564196981210092897712882580) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 61 3797 4342 3798 4068 (-1587193692360194248160711964) (-1977003288849898649552170616) (by decide +kernel) eb46_s1 eb46_s14
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb46_s16 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 3797 4883; r.1 = true ∧ (-1976630644369896346940554488) ≤ r.2.1 := by decide +kernel
private theorem eb46_s17 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 3797 4341; r.1 = true ∧ (-5540827625579989244653437068) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 62 3797 4341 4342 4883 (-3564196981210092897712882580) (-1976630644369896346940554488) (by decide +kernel) eb46_s15 eb46_s16
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
def energyBlock46Lo : Int := (-8443125011917890951948528866)
theorem energyBlock46_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 3255 4341; r.1 = true ∧ energyBlock46Lo ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 63 3255 4341 3256 3797 (-2902297386337901707295091798) (-5540827625579989244653437068) (by decide +kernel) eb46_s0 eb46_s17
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

private theorem eb82_s0 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 8138 8408; r.1 = true ∧ (-147316907784619011790025340) ≤ r.2.1 := by decide +kernel
private theorem eb82_s1 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 8273 8409; r.1 = true ∧ (-102361454818850805670761248) ≤ r.2.1 := by decide +kernel
private theorem eb82_s2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 8340 8409; r.1 = true ∧ (-52937642725073925137561454) ≤ r.2.1 := by decide +kernel
private theorem eb82_s3 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 8272 8409; r.1 = true ∧ (-155299097543924730808322702) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 60 8272 8409 8273 8340 (-102361454818850805670761248) (-52937642725073925137561454) (by decide +kernel) eb82_s1 eb82_s2
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb82_s4 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 8272 8476; r.1 = true ∧ (-173400894724759609097463042) ≤ r.2.1 := by decide +kernel
private theorem eb82_s5 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 8272 8408; r.1 = true ∧ (-328699992268684339905785744) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 61 8272 8408 8409 8476 (-155299097543924730808322702) (-173400894724759609097463042) (by decide +kernel) eb82_s3 eb82_s4
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb82_s6 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 8137 8408; r.1 = true ∧ (-476016900053303351695811084) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 62 8137 8408 8138 8272 (-147316907784619011790025340) (-328699992268684339905785744) (by decide +kernel) eb82_s0 eb82_s5
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb82_s7 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 8137 8543; r.1 = true ∧ (-140838526360742562313308984) ≤ r.2.1 := by decide +kernel
def energyBlock82Lo : Int := (-616855426414045914009120068)
theorem energyBlock82_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 8137 8407; r.1 = true ∧ energyBlock82Lo ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 63 8137 8407 8408 8543 (-476016900053303351695811084) (-140838526360742562313308984) (by decide +kernel) eb82_s6 eb82_s7
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

def energyBlock25Lo : Int := 16431230503755894267741411464
theorem energyBlock25_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 1086 6510; r.1 = true ∧ energyBlock25Lo ≤ r.2.1 := by decide +kernel

end Trace86.Cert

module

public import Trace86.Cert.Tree

@[expose] public section

namespace Trace86.Cert

open Trace86.Fmm

private theorem eb72_s0 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7057; r.1 = true ∧ (-16650275692896965450) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb72_s1 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7072; r.1 = true ∧ (-8471252480279002441538) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb72_s2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 7057 7072; r.1 = true ∧ (-630540596653856902876) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb72_s3 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 7056; r.1 = true ∧ (-9118443352625756309864) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 7056 7057 7072 (-16650275692896965450) (-8471252480279002441538) (-630540596653856902876) (by decide +kernel) eb72_s0 eb72_s1 eb72_s2
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb72_s4 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7090; r.1 = true ∧ (-234201034091182588313596) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb72_s5 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7097; r.1 = true ∧ (-3457514699419275941083244) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb72_s6 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 7090 7097; r.1 = true ∧ (-1414573796971953136070666) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb72_s7 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7089; r.1 = true ∧ (-5106289530482411665467506) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 7089 7090 7097 (-234201034091182588313596) (-3457514699419275941083244) (-1414573796971953136070666) (by decide +kernel) eb72_s4 eb72_s5 eb72_s6
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb72_s8 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7106; r.1 = true ∧ (-12162612611225356043731871) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb72_s9 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7113; r.1 = true ∧ (-22328031762703217927876489) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb72_s10 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 7106 7113; r.1 = true ∧ (-24874710918885728448859914) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb72_s11 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7105; r.1 = true ∧ (-59365355292814302420468274) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 7105 7106 7113 (-12162612611225356043731871) (-22328031762703217927876489) (-24874710918885728448859914) (by decide +kernel) eb72_s8 eb72_s9 eb72_s10
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb72_s12 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 7089 7105; r.1 = true ∧ (-25496675141690636646117472) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb72_s13 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 7088; r.1 = true ∧ (-89968319964987350732053252) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 7088 7089 7105 (-5106289530482411665467506) (-59365355292814302420468274) (-25496675141690636646117472) (by decide +kernel) eb72_s7 eb72_s11 eb72_s12
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb72_s14 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 7056 7088; r.1 = true ∧ (-1165418818310245493246710) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb72_s15 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 7055; r.1 = true ∧ (-91142857226650221981609826) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 7055 7056 7088 (-9118443352625756309864) (-89968319964987350732053252) (-1165418818310245493246710) (by decide +kernel) eb72_s3 eb72_s13 eb72_s14
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb72_s16 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7124; r.1 = true ∧ (-17862975553119041106177278) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb72_s17 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7131; r.1 = true ∧ (-10420912524744632576607756) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb72_s18 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 7124 7131; r.1 = true ∧ (-20709932324616716364072160) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb72_s19 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7123; r.1 = true ∧ (-48993820402480390046857194) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 7123 7124 7131 (-17862975553119041106177278) (-10420912524744632576607756) (-20709932324616716364072160) (by decide +kernel) eb72_s16 eb72_s17 eb72_s18
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb72_s20 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7140; r.1 = true ∧ (-1835474277659385729483670) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb72_s21 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7147; r.1 = true ∧ (-144299156096583094148294) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb72_s22 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 7140 7147; r.1 = true ∧ (-820648765733345033831626) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb72_s23 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7139; r.1 = true ∧ (-2800422199489313857463590) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 7139 7140 7147 (-1835474277659385729483670) (-144299156096583094148294) (-820648765733345033831626) (by decide +kernel) eb72_s20 eb72_s21 eb72_s22
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb72_s24 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 7123 7139; r.1 = true ∧ (-17151054975832104178716422) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb72_s25 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 7122; r.1 = true ∧ (-68945297577801808083037206) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 7122 7123 7139 (-48993820402480390046857194) (-2800422199489313857463590) (-17151054975832104178716422) (by decide +kernel) eb72_s19 eb72_s23 eb72_s24
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb72_s26 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7156; r.1 = true ∧ (-10755506595387333225831) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb72_s27 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7172; r.1 = true ∧ (-24285694214716950952) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb72_s28 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 7156 7172; r.1 = true ∧ (-873518599677281008906) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb72_s29 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 7155; r.1 = true ∧ (-11653310889279331185689) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 7155 7156 7172 (-10755506595387333225831) (-24285694214716950952) (-873518599677281008906) (by decide +kernel) eb72_s26 eb72_s27 eb72_s28
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb72_s30 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 7122 7155; r.1 = true ∧ (-1166017526737475864667890) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb72_s31 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 7121; r.1 = true ∧ (-70122968415428563278890785) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 7121 7122 7155 (-68945297577801808083037206) (-11653310889279331185689) (-1166017526737475864667890) (by decide +kernel) eb72_s25 eb72_s29 eb72_s30
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb72_s32 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 7055 7121; r.1 = true ∧ (-113875685610198891637184018) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb72_s33 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 7054; r.1 = true ∧ (-275141511252277676897684629) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 7054 7055 7121 (-91142857226650221981609826) (-70122968415428563278890785) (-113875685610198891637184018) (by decide +kernel) eb72_s15 eb72_s31 eb72_s32
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb72_s34 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7191; r.1 = true ∧ (-6387745062871855430890) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb72_s35 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7208; r.1 = true ∧ (-127074719009840140876608) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb72_s36 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7215; r.1 = true ∧ (-1315232278717397393454163) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb72_s37 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 7208 7215; r.1 = true ∧ (-656942977363883491863226) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb72_s38 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7207; r.1 = true ∧ (-2099249975091121026193997) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 7207 7208 7215 (-127074719009840140876608) (-1315232278717397393454163) (-656942977363883491863226) (by decide +kernel) eb72_s35 eb72_s36 eb72_s37
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb72_s39 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 7191 7207; r.1 = true ∧ (-177003272201835530415074) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb72_s40 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 7190; r.1 = true ∧ (-2282640992355828412039961) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 7190 7191 7207 (-6387745062871855430890) (-2099249975091121026193997) (-177003272201835530415074) (by decide +kernel) eb72_s34 eb72_s38 eb72_s39
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb72_s41 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7225; r.1 = true ∧ (-4290443207901540436981013) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb72_s42 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7232; r.1 = true ∧ (-15174711756773959630238853) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb72_s43 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 7225 7232; r.1 = true ∧ (-12337991326604347678084012) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb72_s44 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7224; r.1 = true ∧ (-31803146291279847745303878) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 7224 7225 7232 (-4290443207901540436981013) (-15174711756773959630238853) (-12337991326604347678084012) (by decide +kernel) eb72_s41 eb72_s42 eb72_s43
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb72_s45 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7241; r.1 = true ∧ (-16770898717862913543376997) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb72_s46 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7248; r.1 = true ∧ (-20305057762547207156849151) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb72_s47 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 7241 7248; r.1 = true ∧ (-27727387727935218300363658) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb72_s48 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7240; r.1 = true ∧ (-64803344208345339000589806) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 7240 7241 7248 (-16770898717862913543376997) (-20305057762547207156849151) (-27727387727935218300363658) (by decide +kernel) eb72_s45 eb72_s46 eb72_s47
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb72_s49 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 7224 7240; r.1 = true ∧ (-65851511245333222553919608) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb72_s50 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 7223; r.1 = true ∧ (-162458001744958409299813292) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 7223 7224 7240 (-31803146291279847745303878) (-64803344208345339000589806) (-65851511245333222553919608) (by decide +kernel) eb72_s44 eb72_s48 eb72_s49
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb72_s51 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 7190 7223; r.1 = true ∧ (-26273034608816850607120108) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb72_s52 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 7189; r.1 = true ∧ (-191013677346131088318973361) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 7189 7190 7223 (-2282640992355828412039961) (-162458001744958409299813292) (-26273034608816850607120108) (by decide +kernel) eb72_s40 eb72_s50 eb72_s51
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb72_s53 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7259; r.1 = true ∧ (-15929383568553951634214294) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb72_s54 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7266; r.1 = true ∧ (-19023537051042219305084695) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb72_s55 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 7259 7266; r.1 = true ∧ (-26158961928893268759694586) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb72_s56 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7258; r.1 = true ∧ (-61111882548489439698993575) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 7258 7259 7266 (-15929383568553951634214294) (-19023537051042219305084695) (-26158961928893268759694586) (by decide +kernel) eb72_s53 eb72_s54 eb72_s55
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb72_s57 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7275; r.1 = true ∧ (-14564375938866990427747549) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb72_s58 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7282; r.1 = true ∧ (-16513970020900764849329487) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb72_s59 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 7275 7282; r.1 = true ∧ (-23317880077612619362141982) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb72_s60 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7274; r.1 = true ∧ (-54396226037380374639219018) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 7274 7275 7282 (-14564375938866990427747549) (-16513970020900764849329487) (-23317880077612619362141982) (by decide +kernel) eb72_s57 eb72_s58 eb72_s59
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb72_s61 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 7258 7274; r.1 = true ∧ (-82665928230382192696340582) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb72_s62 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 7257; r.1 = true ∧ (-198174036816252007034553175) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 7257 7258 7274 (-61111882548489439698993575) (-54396226037380374639219018) (-82665928230382192696340582) (by decide +kernel) eb72_s56 eb72_s60 eb72_s61
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb72_s63 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7292; r.1 = true ∧ (-11034728305303108649338990) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb72_s64 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7299; r.1 = true ∧ (-2441404628313101512954041) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb72_s65 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 7292 7299; r.1 = true ∧ (-7895549056051783836187744) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb72_s66 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7291; r.1 = true ∧ (-21371681989667993998480775) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 7291 7292 7299 (-11034728305303108649338990) (-2441404628313101512954041) (-7895549056051783836187744) (by decide +kernel) eb72_s63 eb72_s64 eb72_s65
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb72_s67 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7308; r.1 = true ∧ (-681138361360575133240063) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb72_s68 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7315; r.1 = true ∧ (-20701350912355897512407) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb72_s69 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 7308 7315; r.1 = true ∧ (-185700199769495930772956) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb72_s70 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7307; r.1 = true ∧ (-887539912042426961525426) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 7307 7308 7315 (-681138361360575133240063) (-20701350912355897512407) (-185700199769495930772956) (by decide +kernel) eb72_s67 eb72_s68 eb72_s69
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb72_s71 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 7291 7307; r.1 = true ∧ (-6414355873939301369499026) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb72_s72 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 7290; r.1 = true ∧ (-28673577775649722329505227) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 7290 7291 7307 (-21371681989667993998480775) (-887539912042426961525426) (-6414355873939301369499026) (by decide +kernel) eb72_s66 eb72_s70 eb72_s71
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb72_s73 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 7257 7290; r.1 = true ∧ (-103841030106331503201322522) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb72_s74 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 7256; r.1 = true ∧ (-330688644698233232565380924) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 7256 7257 7290 (-198174036816252007034553175) (-28673577775649722329505227) (-103841030106331503201322522) (by decide +kernel) eb72_s62 eb72_s72 eb72_s73
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb72_s75 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 7189 7256; r.1 = true ∧ (-332554078352700391231295572) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb72_s76 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 7188; r.1 = true ∧ (-854256400397064712115649857) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 7188 7189 7256 (-191013677346131088318973361) (-330688644698233232565380924) (-332554078352700391231295572) (by decide +kernel) eb72_s52 eb72_s74 eb72_s75
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb72_s77 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 7055 7189; r.1 = true ∧ (-145392196828024543671030506) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb72_s78 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 7121 7189; r.1 = true ∧ (-157520028818724014544474272) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb72_s79 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 7054 7189; r.1 = true ∧ (-302912225646748558215504778) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 61 7054 7189 7055 7121 (-145392196828024543671030506) (-157520028818724014544474272) (by decide +kernel) eb72_s77 eb72_s78
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb72_s80 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 7054 7256; r.1 = true ∧ (-295966906292127105678431846) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb72_s81 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 7054 7188; r.1 = true ∧ (-598879131938875663893936624) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 62 7054 7188 7189 7256 (-302912225646748558215504778) (-295966906292127105678431846) (by decide +kernel) eb72_s79 eb72_s80
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
def energyBlock72Lo : Int := (-1728277043588218052907271110)
theorem energyBlock72_ok : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 64 7053; r.1 = true ∧ energyBlock72Lo ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 63 7053 7054 7188 (-275141511252277676897684629) (-854256400397064712115649857) (-598879131938875663893936624) (by decide +kernel) eb72_s33 eb72_s76 eb72_s81
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

private theorem eb39_s0 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3261; r.1 = true ∧ (-732337557299931670) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb39_s1 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3276; r.1 = true ∧ (-782415602482897322) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb39_s2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 3261 3276; r.1 = true ∧ (-1084349779306725340) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb39_s3 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 3260; r.1 = true ∧ (-2599102939089554332) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 3260 3261 3276 (-732337557299931670) (-782415602482897322) (-1084349779306725340) (by decide +kernel) eb39_s0 eb39_s1 eb39_s2
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb39_s4 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3293; r.1 = true ∧ (-774461156238356935) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb39_s5 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3309; r.1 = true ∧ (-792460025414910964) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb39_s6 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 3293 3309; r.1 = true ∧ (-1119063286069425606) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb39_s7 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 3292; r.1 = true ∧ (-2685984467722693505) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 3292 3293 3309 (-774461156238356935) (-792460025414910964) (-1119063286069425606) (by decide +kernel) eb39_s4 eb39_s5 eb39_s6
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb39_s8 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 3260 3292; r.1 = true ∧ (-3528617779454870966) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb39_s9 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 3259; r.1 = true ∧ (-8813705186267118803) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 3259 3260 3292 (-2599102939089554332) (-2685984467722693505) (-3528617779454870966) (by decide +kernel) eb39_s3 eb39_s7 eb39_s8
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb39_s10 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3327; r.1 = true ∧ (-841040894879293092) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb39_s11 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3343; r.1 = true ∧ (-937846310256390001) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb39_s12 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 3327 3343; r.1 = true ∧ (-1269209894492076506) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb39_s13 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 3326; r.1 = true ∧ (-3048097099627759599) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 3326 3327 3343 (-841040894879293092) (-937846310256390001) (-1269209894492076506) (by decide +kernel) eb39_s10 eb39_s11 eb39_s12
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb39_s14 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3360; r.1 = true ∧ (-1131040488506070095) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb39_s15 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3376; r.1 = true ∧ (-1617829266301961034) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb39_s16 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 3360 3376; r.1 = true ∧ (-1926846020668432672) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb39_s17 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 3359; r.1 = true ∧ (-4675715775476463801) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 3359 3360 3376 (-1131040488506070095) (-1617829266301961034) (-1926846020668432672) (by decide +kernel) eb39_s14 eb39_s15 eb39_s16
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb39_s18 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 3326 3359; r.1 = true ∧ (-5001839425881709198) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb39_s19 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 3325; r.1 = true ∧ (-12725652300985932598) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 3325 3326 3359 (-3048097099627759599) (-4675715775476463801) (-5001839425881709198) (by decide +kernel) eb39_s13 eb39_s17 eb39_s18
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb39_s20 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 3259 3325; r.1 = true ∧ (-12531652008796186240) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb39_s21 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 3258; r.1 = true ∧ (-34071009496049237641) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 3258 3259 3325 (-8813705186267118803) (-12725652300985932598) (-12531652008796186240) (by decide +kernel) eb39_s9 eb39_s19 eb39_s20
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb39_s22 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3395; r.1 = true ∧ (-4710065046713959196) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb39_s23 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3411; r.1 = true ∧ (-24355473092067135217) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb39_s24 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 3395 3411; r.1 = true ∧ (-16463445294938180784) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb39_s25 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 3394; r.1 = true ∧ (-45528983433719275197) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 3394 3395 3411 (-4710065046713959196) (-24355473092067135217) (-16463445294938180784) (by decide +kernel) eb39_s22 eb39_s23 eb39_s24
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb39_s26 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3429; r.1 = true ∧ (-2059549761899680849934) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb39_s27 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3436; r.1 = true ∧ (-87789812321926674162209) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb39_s28 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 3429 3436; r.1 = true ∧ (-21568579524204012491398) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb39_s29 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3428; r.1 = true ∧ (-111417941608030367503541) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 3428 3429 3436 (-2059549761899680849934) (-87789812321926674162209) (-21568579524204012491398) (by decide +kernel) eb39_s26 eb39_s27 eb39_s28
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb39_s30 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3445; r.1 = true ∧ (-2987927515937264083797468) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb39_s31 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3452; r.1 = true ∧ (-26128786569589709964548584) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb39_s32 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 3445 3452; r.1 = true ∧ (-13300127110728198055022168) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb39_s33 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3444; r.1 = true ∧ (-42416841196255172103368220) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 3444 3445 3452 (-2987927515937264083797468) (-26128786569589709964548584) (-13300127110728198055022168) (by decide +kernel) eb39_s30 eb39_s31 eb39_s32
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb39_s34 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 3428 3444; r.1 = true ∧ (-3017708378761158357200916) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb39_s35 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 3427; r.1 = true ∧ (-45545967516624360828072677) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 3427 3428 3444 (-111417941608030367503541) (-42416841196255172103368220) (-3017708378761158357200916) (by decide +kernel) eb39_s29 eb39_s33 eb39_s34
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb39_s36 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 3394 3427; r.1 = true ∧ (-62309775461638021278286) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb39_s37 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 3393; r.1 = true ∧ (-45608322821069432568626160) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 3393 3394 3427 (-45528983433719275197) (-45545967516624360828072677) (-62309775461638021278286) (by decide +kernel) eb39_s25 eb39_s35 eb39_s36
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb39_s38 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3463; r.1 = true ∧ (-34101286942654571467147654) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb39_s39 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3470; r.1 = true ∧ (-54802946359784618104408017) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb39_s40 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 3463 3470; r.1 = true ∧ (-64977717433234041521201618) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb39_s41 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3462; r.1 = true ∧ (-153881950735673231092757289) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 3462 3463 3470 (-34101286942654571467147654) (-54802946359784618104408017) (-64977717433234041521201618) (by decide +kernel) eb39_s38 eb39_s39 eb39_s40
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb39_s42 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3479; r.1 = true ∧ (-35339490496049987644983940) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb39_s43 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3486; r.1 = true ∧ (-10607129595256170032583249) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb39_s44 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 3479 3486; r.1 = true ∧ (-29843128683314074584447942) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb39_s45 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3478; r.1 = true ∧ (-75789748774620232262015131) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 3478 3479 3486 (-35339490496049987644983940) (-10607129595256170032583249) (-29843128683314074584447942) (by decide +kernel) eb39_s42 eb39_s43 eb39_s44
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb39_s46 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 3462 3478; r.1 = true ∧ (-157924562520580706744818940) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb39_s47 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 3461; r.1 = true ∧ (-387596262030874170099591360) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 3461 3462 3478 (-153881950735673231092757289) (-75789748774620232262015131) (-157924562520580706744818940) (by decide +kernel) eb39_s41 eb39_s45 eb39_s46
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb39_s48 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3496; r.1 = true ∧ (-2974949643035906084168806) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb39_s49 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3503; r.1 = true ∧ (-264823592913855357310981) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb39_s50 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 3496 3503; r.1 = true ∧ (-1435090387872954500432328) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb39_s51 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3495; r.1 = true ∧ (-4674863623822715941912115) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 3495 3496 3503 (-2974949643035906084168806) (-264823592913855357310981) (-1435090387872954500432328) (by decide +kernel) eb39_s48 eb39_s49 eb39_s50
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb39_s52 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3511; r.1 = true ∧ (-4159159508580864829187) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb39_s53 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 3495 3511; r.1 = true ∧ (-211833652651432492741612) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb39_s54 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 3494; r.1 = true ∧ (-4890856435982729299482914) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 3494 3495 3511 (-4674863623822715941912115) (-4159159508580864829187) (-211833652651432492741612) (by decide +kernel) eb39_s51 eb39_s52 eb39_s53
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb39_s55 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 3461 3494; r.1 = true ∧ (-60031723236606418492166042) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb39_s56 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 3460; r.1 = true ∧ (-452518841703463317891240316) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 3460 3461 3494 (-387596262030874170099591360) (-4890856435982729299482914) (-60031723236606418492166042) (by decide +kernel) eb39_s47 eb39_s54 eb39_s55
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb39_s57 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 3393 3460; r.1 = true ∧ (-199715005668306392205314396) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb39_s58 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 3392; r.1 = true ∧ (-697842170192839142665180872) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 3392 3393 3460 (-45608322821069432568626160) (-452518841703463317891240316) (-199715005668306392205314396) (by decide +kernel) eb39_s37 eb39_s56 eb39_s57
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb39_s59 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 3258 3392; r.1 = true ∧ (-155863533937927951283708) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
def energyBlock39Lo : Int := (-697998067797786566665702221)
theorem energyBlock39_ok : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 64 3257; r.1 = true ∧ energyBlock39Lo ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 63 3257 3258 3392 (-34071009496049237641) (-697842170192839142665180872) (-155863533937927951283708) (by decide +kernel) eb39_s21 eb39_s58 eb39_s59
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

private theorem eb46_s0 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 3256 4341; r.1 = true ∧ (-2902297386338094734610748892) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb46_s1 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 3798 4342; r.1 = true ∧ (-1587193692360260358478706734) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb46_s2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 4069 4343; r.1 = true ∧ (-62710139609584145180996788) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb46_s3 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 57 4205 4344; r.1 = true ∧ (-209822869555234042947553762) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb46_s4 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 55 4273 4345; r.1 = true ∧ (-288330575141400003762813558) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb46_s5 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 55 4306 4345; r.1 = true ∧ (-9870759345432849694920336) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb46_s6 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 56 4272 4345; r.1 = true ∧ (-298201334486832853457733894) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 55 4272 4345 4273 4306 (-288330575141400003762813558) (-9870759345432849694920336) (by decide +kernel) eb46_s4 eb46_s5
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb46_s7 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 56 4272 4411; r.1 = true ∧ (-198287120541934567570041472) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb46_s8 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 57 4272 4344; r.1 = true ∧ (-496488455028767421027775366) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 56 4272 4344 4345 4411 (-298201334486832853457733894) (-198287120541934567570041472) (by decide +kernel) eb46_s6 eb46_s7
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb46_s9 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 58 4204 4344; r.1 = true ∧ (-706311324584001463975329128) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 57 4204 4344 4205 4272 (-209822869555234042947553762) (-496488455028767421027775366) (by decide +kernel) eb46_s3 eb46_s8
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb46_s10 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 58 4204 4478; r.1 = true ∧ (-391853119524374011808751828) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb46_s11 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 4204 4343; r.1 = true ∧ (-1098164444108375475784080956) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 58 4204 4343 4344 4478 (-706311324584001463975329128) (-391853119524374011808751828) (by decide +kernel) eb46_s9 eb46_s10
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb46_s12 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 4068 4343; r.1 = true ∧ (-1160874583717959620965077744) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 59 4068 4343 4069 4204 (-62710139609584145180996788) (-1098164444108375475784080956) (by decide +kernel) eb46_s2 eb46_s11
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb46_s13 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 4068 4613; r.1 = true ∧ (-816128705132100855124661384) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb46_s14 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 4068 4342; r.1 = true ∧ (-1977003288850060476089739128) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 60 4068 4342 4343 4613 (-1160874583717959620965077744) (-816128705132100855124661384) (by decide +kernel) eb46_s12 eb46_s13
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb46_s15 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 3797 4342; r.1 = true ∧ (-3564196981210320834568445862) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 61 3797 4342 3798 4068 (-1587193692360260358478706734) (-1977003288850060476089739128) (by decide +kernel) eb46_s1 eb46_s14
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb46_s16 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 3797 4883; r.1 = true ∧ (-1976630644370002161530443904) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb46_s17 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 3797 4341; r.1 = true ∧ (-5540827625580322996098889766) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 62 3797 4341 4342 4883 (-3564196981210320834568445862) (-1976630644370002161530443904) (by decide +kernel) eb46_s15 eb46_s16
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
def energyBlock46Lo : Int := (-8443125011918417730709638658)
theorem energyBlock46_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 3255 4341; r.1 = true ∧ energyBlock46Lo ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 63 3255 4341 3256 3797 (-2902297386338094734610748892) (-5540827625580322996098889766) (by decide +kernel) eb46_s0 eb46_s17
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

private theorem eb82_s0 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 8138 8408; r.1 = true ∧ (-147316907784637728925113134) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb82_s1 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 8273 8409; r.1 = true ∧ (-102361454818864622734650948) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb82_s2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 8340 8409; r.1 = true ∧ (-52937642725096914672574896) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb82_s3 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 8272 8409; r.1 = true ∧ (-155299097543961537407225844) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 60 8272 8409 8273 8340 (-102361454818864622734650948) (-52937642725096914672574896) (by decide +kernel) eb82_s1 eb82_s2
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb82_s4 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 8272 8476; r.1 = true ∧ (-173400894724783126541396568) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb82_s5 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 8272 8408; r.1 = true ∧ (-328699992268744663948622412) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 61 8272 8408 8409 8476 (-155299097543961537407225844) (-173400894724783126541396568) (by decide +kernel) eb82_s3 eb82_s4
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb82_s6 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 8137 8408; r.1 = true ∧ (-476016900053382392873735546) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 62 8137 8408 8138 8272 (-147316907784637728925113134) (-328699992268744663948622412) (by decide +kernel) eb82_s0 eb82_s5
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb82_s7 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 8137 8543; r.1 = true ∧ (-140838526360767360551593250) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
def energyBlock82Lo : Int := (-616855426414149753425328796)
theorem energyBlock82_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 8137 8407; r.1 = true ∧ energyBlock82Lo ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 63 8137 8407 8408 8543 (-476016900053382392873735546) (-140838526360767360551593250) (by decide +kernel) eb82_s6 eb82_s7
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

def energyBlock25Lo : Int := 16431230503755811141418289114
theorem energyBlock25_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 1086 6510; r.1 = true ∧ energyBlock25Lo ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)

end Trace86.Cert

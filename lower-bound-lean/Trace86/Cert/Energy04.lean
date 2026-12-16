module

public import Trace86.Cert.Tree
import Trace86.Cert.Energy03

@[expose] public section

namespace Trace86.Cert

open Trace86.Fmm

private theorem eb81_s0 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 8411; r.1 = true ∧ (-43225357365903762385) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb81_s1 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8428; r.1 = true ∧ (-4227441391459724983899) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb81_s2 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8435; r.1 = true ∧ (-492065077266645887556756) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb81_s3 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 8428 8435; r.1 = true ∧ (-70474162117758751647676) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb81_s4 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 8427; r.1 = true ∧ (-566766680775864364188331) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 8427 8428 8435 (-4227441391459724983899) (-492065077266645887556756) (-70474162117758751647676) (by decide +kernel) eb81_s1 eb81_s2 eb81_s3
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb81_s5 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 8411 8427; r.1 = true ∧ (-7377901607460621128540) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb81_s6 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 8410; r.1 = true ∧ (-574187807740690889079256) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 8410 8411 8427 (-43225357365903762385) (-566766680775864364188331) (-7377901607460621128540) (by decide +kernel) eb81_s0 eb81_s4 eb81_s5
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb81_s7 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8445; r.1 = true ∧ (-2764866517845336022780196) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb81_s8 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8452; r.1 = true ∧ (-4226288598849953342974868) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb81_s9 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 8445 8452; r.1 = true ∧ (-5153232472893202550666226) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb81_s10 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 8444; r.1 = true ∧ (-12144387589588491916421290) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 8444 8445 8452 (-2764866517845336022780196) (-4226288598849953342974868) (-5153232472893202550666226) (by decide +kernel) eb81_s7 eb81_s8 eb81_s9
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb81_s11 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8461; r.1 = true ∧ (-3254512767237379111408775) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb81_s12 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8468; r.1 = true ∧ (-3835785799456159819878393) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb81_s13 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 8461 8468; r.1 = true ∧ (-5309111106200892294413530) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb81_s14 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 8460; r.1 = true ∧ (-12399409672894431225700698) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 8460 8461 8468 (-3254512767237379111408775) (-3835785799456159819878393) (-5309111106200892294413530) (by decide +kernel) eb81_s11 eb81_s12 eb81_s13
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb81_s15 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 8444 8460; r.1 = true ∧ (-17621369579873841286831460) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb81_s16 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 8443; r.1 = true ∧ (-42165166842356764428953448) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 8443 8444 8460 (-12144387589588491916421290) (-12399409672894431225700698) (-17621369579873841286831460) (by decide +kernel) eb81_s10 eb81_s14 eb81_s15
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb81_s17 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 8410 8443; r.1 = true ∧ (-6644132980659618836491366) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb81_s18 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 8409; r.1 = true ∧ (-49383487630757074154524070) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 8409 8410 8443 (-574187807740690889079256) (-42165166842356764428953448) (-6644132980659618836491366) (by decide +kernel) eb81_s6 eb81_s16 eb81_s17
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb81_s19 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8479; r.1 = true ∧ (-2936388684717844363871617) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb81_s20 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8486; r.1 = true ∧ (-3442153764636225134791739) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb81_s21 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 8479 8486; r.1 = true ∧ (-4777271566730628454947720) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb81_s22 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 8478; r.1 = true ∧ (-11155814016084697953611076) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 8478 8479 8486 (-2936388684717844363871617) (-3442153764636225134791739) (-4777271566730628454947720) (by decide +kernel) eb81_s19 eb81_s20 eb81_s21
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb81_s23 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8495; r.1 = true ∧ (-2619964247607331063246182) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb81_s24 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8502; r.1 = true ∧ (-3051932049387807858703867) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb81_s25 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 8495 8502; r.1 = true ∧ (-4249156753626099847827324) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb81_s26 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 8494; r.1 = true ∧ (-9921053050621238769777373) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 8494 8495 8502 (-2619964247607331063246182) (-3051932049387807858703867) (-4249156753626099847827324) (by decide +kernel) eb81_s23 eb81_s24 eb81_s25
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb81_s27 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 8478 8494; r.1 = true ∧ (-15066973634667028589469872) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb81_s28 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 8477; r.1 = true ∧ (-36143840701372965312858321) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 8477 8478 8494 (-11155814016084697953611076) (-9921053050621238769777373) (-15066973634667028589469872) (by decide +kernel) eb81_s22 eb81_s26 eb81_s27
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb81_s29 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8512; r.1 = true ∧ (-2306668518810925845883673) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb81_s30 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8519; r.1 = true ∧ (-2665781264822202985243040) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb81_s31 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 8512 8519; r.1 = true ∧ (-3726362725313956926898706) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb81_s32 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 8511; r.1 = true ∧ (-8698812508947085758025419) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 8511 8512 8519 (-2306668518810925845883673) (-2665781264822202985243040) (-3726362725313956926898706) (by decide +kernel) eb81_s29 eb81_s30 eb81_s31
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb81_s33 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8528; r.1 = true ∧ (-1996768523061692951823816) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb81_s34 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8535; r.1 = true ∧ (-2283874353889285581425513) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb81_s35 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 8528 8535; r.1 = true ∧ (-3209203651783536165011478) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb81_s36 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 8527; r.1 = true ∧ (-7489846528734514698260807) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 8527 8528 8535 (-1996768523061692951823816) (-2283874353889285581425513) (-3209203651783536165011478) (by decide +kernel) eb81_s33 eb81_s34 eb81_s35
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb81_s37 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 8511 8527; r.1 = true ∧ (-11561010816205137667028390) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb81_s38 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 8510; r.1 = true ∧ (-27749669853886738123314616) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 8510 8511 8527 (-8698812508947085758025419) (-7489846528734514698260807) (-11561010816205137667028390) (by decide +kernel) eb81_s32 eb81_s36 eb81_s37
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb81_s39 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 8477 8510; r.1 = true ∧ (-42406751094888170675968264) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb81_s40 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 8476; r.1 = true ∧ (-106300261650147874112141201) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 8476 8477 8510 (-36143840701372965312858321) (-27749669853886738123314616) (-42406751094888170675968264) (by decide +kernel) eb81_s28 eb81_s38 eb81_s39
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb81_s41 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 8409 8476; r.1 = true ∧ (-92045022076148048866515088) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb81_s42 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 8408; r.1 = true ∧ (-247728771357052997133180359) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 8408 8409 8476 (-49383487630757074154524070) (-106300261650147874112141201) (-92045022076148048866515088) (by decide +kernel) eb81_s18 eb81_s40 eb81_s41
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb81_s43 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8547; r.1 = true ∧ (-1690321465921342166155159) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb81_s44 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8554; r.1 = true ∧ (-1906272189346260980270977) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb81_s45 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 8547 8554; r.1 = true ∧ (-2697733314344894694131808) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb81_s46 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 8546; r.1 = true ∧ (-6294326969612497840557944) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 8546 8547 8554 (-1690321465921342166155159) (-1906272189346260980270977) (-2697733314344894694131808) (by decide +kernel) eb81_s43 eb81_s44 eb81_s45
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb81_s47 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8563; r.1 = true ∧ (-1387334980299135370768310) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb81_s48 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8570; r.1 = true ∧ (-1532944371954037580381073) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb81_s49 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 8563 8570; r.1 = true ∧ (-2191864484099019919346818) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb81_s50 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 8562; r.1 = true ∧ (-5112143836352192870496201) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 8562 8563 8570 (-1387334980299135370768310) (-1532944371954037580381073) (-2191864484099019919346818) (by decide +kernel) eb81_s47 eb81_s48 eb81_s49
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb81_s51 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 8546 8562; r.1 = true ∧ (-8126200583769976823344662) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb81_s52 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 8545; r.1 = true ∧ (-19532671389734667534398807) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 8545 8546 8562 (-6294326969612497840557944) (-5112143836352192870496201) (-8126200583769976823344662) (by decide +kernel) eb81_s46 eb81_s50 eb81_s51
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb81_s53 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8580; r.1 = true ∧ (-1087795883217577919470601) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb81_s54 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8587; r.1 = true ∧ (-1163856400169718097834454) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb81_s55 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 8580 8587; r.1 = true ∧ (-1691409497302812695031708) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb81_s56 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 8579; r.1 = true ∧ (-3943061780690108712336763) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 8579 8580 8587 (-1087795883217577919470601) (-1163856400169718097834454) (-1691409497302812695031708) (by decide +kernel) eb81_s53 eb81_s54 eb81_s55
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb81_s57 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8596; r.1 = true ∧ (-791648073792516988464575) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb81_s58 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8603; r.1 = true ∧ (-798890141727052084257790) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb81_s59 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 8596 8603; r.1 = true ∧ (-1195835904554305470131826) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb81_s60 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 8595; r.1 = true ∧ (-2786374120073874542854191) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 8595 8596 8603 (-791648073792516988464575) (-798890141727052084257790) (-1195835904554305470131826) (by decide +kernel) eb81_s57 eb81_s58 eb81_s59
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb81_s61 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 8579 8595; r.1 = true ∧ (-4751750427859768740081424) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb81_s62 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 8578; r.1 = true ∧ (-11481186328623751995272378) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 8578 8579 8595 (-3943061780690108712336763) (-2786374120073874542854191) (-4751750427859768740081424) (by decide +kernel) eb81_s56 eb81_s60 eb81_s61
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb81_s63 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 8545 8578; r.1 = true ∧ (-20100614394589801948515678) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb81_s64 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 8544; r.1 = true ∧ (-51114472112948221478186863) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 8544 8545 8578 (-19532671389734667534398807) (-11481186328623751995272378) (-20100614394589801948515678) (by decide +kernel) eb81_s52 eb81_s62 eb81_s63
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb81_s65 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8614; r.1 = true ∧ (-498785389998038941218350) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb81_s66 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8621; r.1 = true ∧ (-437700225782121314027991) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb81_s67 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 8614 8621; r.1 = true ∧ (-703271462192549174461054) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb81_s68 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 8613; r.1 = true ∧ (-1639757077972709429707395) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 8613 8614 8621 (-498785389998038941218350) (-437700225782121314027991) (-703271462192549174461054) (by decide +kernel) eb81_s65 eb81_s66 eb81_s67
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb81_s69 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8630; r.1 = true ∧ (-208536355328077839059192) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb81_s70 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8637; r.1 = true ∧ (-58039031003561541666679) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb81_s71 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 8630 8637; r.1 = true ∧ (-166966321013556556250642) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb81_s72 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 8629; r.1 = true ∧ (-433541707345195936976513) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 8629 8630 8637 (-208536355328077839059192) (-58039031003561541666679) (-166966321013556556250642) (by decide +kernel) eb81_s69 eb81_s70 eb81_s71
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb81_s73 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 8613 8629; r.1 = true ∧ (-1219454758087873375489586) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb81_s74 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 8612; r.1 = true ∧ (-3292753543405778742173494) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 8612 8613 8629 (-1639757077972709429707395) (-433541707345195936976513) (-1219454758087873375489586) (by decide +kernel) eb81_s68 eb81_s72 eb81_s73
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb81_s75 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 8646; r.1 = true ∧ (-1062551699161629859621) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb81_s76 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 8662; r.1 = true ∧ (-12943609645977785864) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb81_s77 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 8646 8662; r.1 = true ∧ (-185194009705471905514) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb81_s78 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 8645; r.1 = true ∧ (-1260689318513079550999) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 8645 8646 8662 (-1062551699161629859621) (-12943609645977785864) (-185194009705471905514) (by decide +kernel) eb81_s75 eb81_s76 eb81_s77
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb81_s79 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 8612 8645; r.1 = true ∧ (-80977538146622171015890) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb81_s80 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 8611; r.1 = true ∧ (-3374991770870913992740383) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 8611 8612 8645 (-3292753543405778742173494) (-1260689318513079550999) (-80977538146622171015890) (by decide +kernel) eb81_s74 eb81_s78 eb81_s79
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb81_s81 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 8544 8611; r.1 = true ∧ (-16317304633344752179825650) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb81_s82 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 8543; r.1 = true ∧ (-70806768517163887650752896) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 8543 8544 8611 (-51114472112948221478186863) (-3374991770870913992740383) (-16317304633344752179825650) (by decide +kernel) eb81_s64 eb81_s80 eb81_s81
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb81_s83 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 8408 8543; r.1 = true ∧ (-149403071689358488144720680) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
def energyBlock81Lo : Int := (-467938611563575372928653935)
theorem energyBlock81_ok : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 64 8407; r.1 = true ∧ energyBlock81Lo ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 63 8407 8408 8543 (-247728771357052997133180359) (-70806768517163887650752896) (-149403071689358488144720680) (by decide +kernel) eb81_s42 eb81_s82 eb81_s83
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

private theorem eb43_s0 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4072; r.1 = true ∧ (-10213207819277592445) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb43_s1 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4088; r.1 = true ∧ (-4275340312593555925) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb43_s2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 4072 4088; r.1 = true ∧ (-9248841744888388734) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb43_s3 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 4071; r.1 = true ∧ (-23737389876759537104) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 4071 4072 4088 (-10213207819277592445) (-4275340312593555925) (-9248841744888388734) (by decide +kernel) eb43_s0 eb43_s1 eb43_s2
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb43_s4 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4105; r.1 = true ∧ (-3838863025082706110) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb43_s5 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4121; r.1 = true ∧ (-8142478336244765297) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb43_s6 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 4105 4121; r.1 = true ∧ (-7609178914512135512) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb43_s7 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 4104; r.1 = true ∧ (-19590520275839606919) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 4104 4105 4121 (-3838863025082706110) (-8142478336244765297) (-7609178914512135512) (by decide +kernel) eb43_s4 eb43_s5 eb43_s6
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb43_s8 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 4071 4104; r.1 = true ∧ (-24911523227203665884) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb43_s9 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 4070; r.1 = true ∧ (-68239433379802809907) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 4070 4071 4104 (-23737389876759537104) (-19590520275839606919) (-24911523227203665884) (by decide +kernel) eb43_s3 eb43_s7 eb43_s8
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb43_s10 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4139; r.1 = true ∧ (-103943713326831396612) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb43_s11 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4156; r.1 = true ∧ (-4354743036148592150766) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb43_s12 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4163; r.1 = true ∧ (-261665174127029902414519) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb43_s13 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 4156 4163; r.1 = true ∧ (-53834139221231707786910) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb43_s14 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4155; r.1 = true ∧ (-319854056384410202352195) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 4155 4156 4163 (-4354743036148592150766) (-261665174127029902414519) (-53834139221231707786910) (by decide +kernel) eb43_s11 eb43_s12 eb43_s13
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb43_s15 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 4139 4155; r.1 = true ∧ (-8849681109210298453544) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb43_s16 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 4138; r.1 = true ∧ (-328807681206947332202351) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 4138 4139 4155 (-103943713326831396612) (-319854056384410202352195) (-8849681109210298453544) (by decide +kernel) eb43_s10 eb43_s14 eb43_s15
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb43_s17 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4173; r.1 = true ∧ (-1000044495361857644951973) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb43_s18 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4180; r.1 = true ∧ (-298369416815234026328447) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb43_s19 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 4173 4180; r.1 = true ∧ (-889594660880737633697020) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb43_s20 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4172; r.1 = true ∧ (-2188008573057829304977440) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 4172 4173 4180 (-1000044495361857644951973) (-298369416815234026328447) (-889594660880737633697020) (by decide +kernel) eb43_s17 eb43_s18 eb43_s19
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb43_s21 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4188; r.1 = true ∧ (-9752343466984003723958) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb43_s22 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 4172 4188; r.1 = true ∧ (-225613016637597324097628) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb43_s23 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 4171; r.1 = true ∧ (-2423373933162410632799026) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 4171 4172 4188 (-2188008573057829304977440) (-9752343466984003723958) (-225613016637597324097628) (by decide +kernel) eb43_s20 eb43_s21 eb43_s22
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb43_s24 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 4138 4171; r.1 = true ∧ (-1426474570862163677140488) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb43_s25 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 4137; r.1 = true ∧ (-4178656185231521642141865) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 4137 4138 4171 (-328807681206947332202351) (-2423373933162410632799026) (-1426474570862163677140488) (by decide +kernel) eb43_s16 eb43_s23 eb43_s24
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb43_s26 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 4070 4137; r.1 = true ∧ (-22685872748108974038822) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb43_s27 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 4069; r.1 = true ∧ (-4201410297413010418990594) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 4069 4070 4137 (-68239433379802809907) (-4178656185231521642141865) (-22685872748108974038822) (by decide +kernel) eb43_s9 eb43_s25 eb43_s26
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb43_s28 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4207; r.1 = true ∧ (-22859352109253660281) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb43_s29 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4223; r.1 = true ∧ (-1183351665119038330027) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb43_s30 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 4207 4223; r.1 = true ∧ (-255870430102195202514) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb43_s31 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 4206; r.1 = true ∧ (-1462081447330487192822) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 4206 4207 4223 (-22859352109253660281) (-1183351665119038330027) (-255870430102195202514) (by decide +kernel) eb43_s28 eb43_s29 eb43_s30
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb43_s32 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4241; r.1 = true ∧ (-85962655066980011708772) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb43_s33 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4248; r.1 = true ∧ (-1455723843042555831103781) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb43_s34 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 4241 4248; r.1 = true ∧ (-570978839660025688484870) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb43_s35 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4240; r.1 = true ∧ (-2112665337769561531297423) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 4240 4241 4248 (-85962655066980011708772) (-1455723843042555831103781) (-570978839660025688484870) (by decide +kernel) eb43_s32 eb43_s33 eb43_s34
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb43_s36 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4257; r.1 = true ∧ (-3004736462552122298959697) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb43_s37 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4264; r.1 = true ∧ (-44085821481524546652571660) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb43_s38 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 4257 4264; r.1 = true ∧ (-17430800984741651748792276) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb43_s39 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4256; r.1 = true ∧ (-64521358928818320700323633) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 4256 4257 4264 (-3004736462552122298959697) (-44085821481524546652571660) (-17430800984741651748792276) (by decide +kernel) eb43_s36 eb43_s37 eb43_s38
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb43_s40 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 4240 4256; r.1 = true ∧ (-17313050586153955312968130) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb43_s41 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 4239; r.1 = true ∧ (-83947074852741837544589186) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 4239 4240 4256 (-2112665337769561531297423) (-64521358928818320700323633) (-17313050586153955312968130) (by decide +kernel) eb43_s35 eb43_s39 eb43_s40
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb43_s42 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 4206 4239; r.1 = true ∧ (-459173500322574494636966) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb43_s43 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 4205; r.1 = true ∧ (-84407710434511742526418974) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 4205 4206 4239 (-1462081447330487192822) (-83947074852741837544589186) (-459173500322574494636966) (by decide +kernel) eb43_s31 eb43_s41 eb43_s42
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb43_s44 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4275; r.1 = true ∧ (-60398434083351074012522330) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb43_s45 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4282; r.1 = true ∧ (-45106851251900702025727808) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb43_s46 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 4275 4282; r.1 = true ∧ (-79186978953697661911458228) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb43_s47 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4274; r.1 = true ∧ (-184692264288949437949708366) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 4274 4275 4282 (-60398434083351074012522330) (-45106851251900702025727808) (-79186978953697661911458228) (by decide +kernel) eb43_s44 eb43_s45 eb43_s46
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb43_s48 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4291; r.1 = true ∧ (-7267194284073576760363877) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb43_s49 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4298; r.1 = true ∧ (-1117909353028835573898947) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb43_s50 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 4291 4298; r.1 = true ∧ (-4563658162676203868823800) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb43_s51 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4290; r.1 = true ∧ (-12948761799778616203086624) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 4290 4291 4298 (-7267194284073576760363877) (-1117909353028835573898947) (-4563658162676203868823800) (by decide +kernel) eb43_s48 eb43_s49 eb43_s50
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb43_s52 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 4274 4290; r.1 = true ∧ (-71747508007911735391333970) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb43_s53 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 4273; r.1 = true ∧ (-269388534096639789544128960) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 4273 4274 4290 (-184692264288949437949708366) (-12948761799778616203086624) (-71747508007911735391333970) (by decide +kernel) eb43_s47 eb43_s51 eb43_s52
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb43_s54 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4308; r.1 = true ∧ (-236323010219435118559011) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb43_s55 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4315; r.1 = true ∧ (-10096506021158600629214) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb43_s56 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 4308 4315; r.1 = true ∧ (-81346217464906498324422) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb43_s57 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4307; r.1 = true ∧ (-327765733705500217512647) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 4307 4308 4315 (-236323010219435118559011) (-10096506021158600629214) (-81346217464906498324422) (by decide +kernel) eb43_s54 eb43_s55 eb43_s56
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb43_s58 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4323; r.1 = true ∧ (-261472882779095285753) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb43_s59 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 4307 4323; r.1 = true ∧ (-14824303392787498833086) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb43_s60 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 4306; r.1 = true ∧ (-342851509981066811631486) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 4306 4307 4323 (-327765733705500217512647) (-261472882779095285753) (-14824303392787498833086) (by decide +kernel) eb43_s57 eb43_s58 eb43_s59
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb43_s61 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 4273 4306; r.1 = true ∧ (-12930551224948551090685918) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb43_s62 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 4272; r.1 = true ∧ (-282661936831569407446446364) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 4272 4273 4306 (-269388534096639789544128960) (-342851509981066811631486) (-12930551224948551090685918) (by decide +kernel) eb43_s53 eb43_s60 eb43_s61
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb43_s63 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 4205 4272; r.1 = true ∧ (-223441758898723619141369688) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb43_s64 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 4204; r.1 = true ∧ (-590511406164804769114235026) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 4204 4205 4272 (-84407710434511742526418974) (-282661936831569407446446364) (-223441758898723619141369688) (by decide +kernel) eb43_s43 eb43_s62 eb43_s63
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb43_s65 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 4069 4204; r.1 = true ∧ (-65988822913407691557436194) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
def energyBlock43Lo : Int := (-660701639375625471090661814)
theorem energyBlock43_ok : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 64 4068; r.1 = true ∧ energyBlock43Lo ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 63 4068 4069 4204 (-4201410297413010418990594) (-590511406164804769114235026) (-65988822913407691557436194) (by decide +kernel) eb43_s27 eb43_s64 eb43_s65
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

private theorem eb41_s0 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 3258 3527; r.1 = true ∧ (-166708925748660966596162) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb41_s1 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 3393 3527; r.1 = true ∧ (-240258290391592002941143120) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb41_s2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 3460 3528; r.1 = true ∧ (-312748263749802529610975880) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb41_s3 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 3460 3662; r.1 = true ∧ (-710845004354251210883147962) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb41_s4 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 3460 3527; r.1 = true ∧ (-1023593268104053740494123842) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 61 3460 3527 3528 3662 (-312748263749802529610975880) (-710845004354251210883147962) (by decide +kernel) eb41_s2 eb41_s3
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb41_s5 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 3392 3527; r.1 = true ∧ (-1263851558495645743435266962) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 62 3392 3527 3393 3460 (-240258290391592002941143120) (-1023593268104053740494123842) (by decide +kernel) eb41_s1 eb41_s4
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
def energyBlock41Lo : Int := (-1264018267421394404401863124)
theorem energyBlock41_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 3257 3527; r.1 = true ∧ energyBlock41Lo ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 63 3257 3527 3258 3392 (-166708925748660966596162) (-1263851558495645743435266962) (by decide +kernel) eb41_s0 eb41_s5
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

def energyBlock47Lo : Int := 613747819190640118010869442
theorem energyBlock47_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 3255 5425; r.1 = true ∧ energyBlock47Lo ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)

def energyBlock58Lo : Int := 6391701504297026688747291528
theorem energyBlock58_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 4341 6510; r.1 = true ∧ energyBlock58Lo ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)

def energyBlock22Lo : Int := 953096211639293254321547118
theorem energyBlock22_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 1086 3255; r.1 = true ∧ energyBlock22Lo ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)

def energyBlock35Lo : Int := 3367339558970298380235806240
theorem energyBlock35_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 2171 4341; r.1 = true ∧ energyBlock35Lo ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)

def energyBlock09Lo : Int := 3059254841431644088540310970
theorem energyBlock09_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 3 3255; r.1 = true ∧ energyBlock09Lo ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)

def energyBlock36Lo : Int := 5606833059538542871476809750
theorem energyBlock36_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 2171 5425; r.1 = true ∧ energyBlock36Lo ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)

def energyBlock37Lo : Int := 15992331379475279899042839000
theorem energyBlock37_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 2171 6510; r.1 = true ∧ energyBlock37Lo ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)

def energyBlock11Lo : Int := 8056690985780445544617987376
theorem energyBlock11_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 3 5425; r.1 = true ∧ energyBlock11Lo ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)

def energyBlock26Lo : Int := 15514070294330116331688171060
theorem energyBlock26_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 1086 7594; r.1 = true ∧ energyBlock26Lo ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)

end Trace86.Cert

module

public import Trace86.Cert.Tree

@[expose] public section

namespace Trace86.Cert

open Trace86.Fmm

private theorem eb69_s0 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6517; r.1 = true ∧ (-562546044947522971046303) ≤ r.2.1 := by decide +kernel
private theorem eb69_s1 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6524; r.1 = true ∧ (-3489035943101990216207618) ≤ r.2.1 := by decide +kernel
private theorem eb69_s2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 6517 6524; r.1 = true ∧ (-2232737688343462876264928) ≤ r.2.1 := by decide +kernel
private theorem eb69_s3 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6516; r.1 = true ∧ (-6284319676392976063518849) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 6516 6517 6524 (-562546044947522971046303) (-3489035943101990216207618) (-2232737688343462876264928) (by decide +kernel) eb69_s0 eb69_s1 eb69_s2
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb69_s4 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6532; r.1 = true ∧ (-7020841864005560356867035) ≤ r.2.1 := by decide +kernel
private theorem eb69_s5 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6539; r.1 = true ∧ (-30808616222235697171701974) ≤ r.2.1 := by decide +kernel
private theorem eb69_s6 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 6532 6539; r.1 = true ∧ (-22275615948744914810883894) ≤ r.2.1 := by decide +kernel
private theorem eb69_s7 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6531; r.1 = true ∧ (-60105074034986172339452903) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 6531 6532 6539 (-7020841864005560356867035) (-30808616222235697171701974) (-22275615948744914810883894) (by decide +kernel) eb69_s4 eb69_s5 eb69_s6
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb69_s8 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 6516 6531; r.1 = true ∧ (-28750310142651691175530786) ≤ r.2.1 := by decide +kernel
private theorem eb69_s9 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 6515; r.1 = true ∧ (-95139703854030839578502538) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 6515 6516 6531 (-6284319676392976063518849) (-60105074034986172339452903) (-28750310142651691175530786) (by decide +kernel) eb69_s3 eb69_s7 eb69_s8
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb69_s10 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6549; r.1 = true ∧ (-24456313064482401819034731) ≤ r.2.1 := by decide +kernel
private theorem eb69_s11 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6556; r.1 = true ∧ (-29527889824498009349203438) ≤ r.2.1 := by decide +kernel
private theorem eb69_s12 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 6549 6556; r.1 = true ∧ (-40380378684807687691256026) ≤ r.2.1 := by decide +kernel
private theorem eb69_s13 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6548; r.1 = true ∧ (-94364581573788098859494195) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 6548 6549 6556 (-24456313064482401819034731) (-29527889824498009349203438) (-40380378684807687691256026) (by decide +kernel) eb69_s10 eb69_s11 eb69_s12
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb69_s14 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6565; r.1 = true ∧ (-22950598160278620661419823) ≤ r.2.1 := by decide +kernel
private theorem eb69_s15 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6572; r.1 = true ∧ (-26924896507680387614621570) ≤ r.2.1 := by decide +kernel
private theorem eb69_s16 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 6565 6572; r.1 = true ∧ (-37360378972374332463247666) ≤ r.2.1 := by decide +kernel
private theorem eb69_s17 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6564; r.1 = true ∧ (-87235873640333340739289059) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 6564 6565 6572 (-22950598160278620661419823) (-26924896507680387614621570) (-37360378972374332463247666) (by decide +kernel) eb69_s14 eb69_s15 eb69_s16
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb69_s18 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 6548 6564; r.1 = true ∧ (-130016996404851210969686316) ≤ r.2.1 := by decide +kernel
private theorem eb69_s19 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 6547; r.1 = true ∧ (-311617451618972650568469570) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 6547 6548 6564 (-94364581573788098859494195) (-87235873640333340739289059) (-130016996404851210969686316) (by decide +kernel) eb69_s13 eb69_s17 eb69_s18
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb69_s20 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 6515 6547; r.1 = true ∧ (-237050835959428516557368518) ≤ r.2.1 := by decide +kernel
private theorem eb69_s21 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 6514; r.1 = true ∧ (-643807991432432006704340626) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 6514 6515 6547 (-95139703854030839578502538) (-311617451618972650568469570) (-237050835959428516557368518) (by decide +kernel) eb69_s9 eb69_s19 eb69_s20
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb69_s22 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6583; r.1 = true ∧ (-20035727903869889689944256) ≤ r.2.1 := by decide +kernel
private theorem eb69_s23 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6590; r.1 = true ∧ (-21799627452935619080742073) ≤ r.2.1 := by decide +kernel
private theorem eb69_s24 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 6583 6590; r.1 = true ∧ (-31429569486853116311976612) ≤ r.2.1 := by decide +kernel
private theorem eb69_s25 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6582; r.1 = true ∧ (-73264924843658625082662941) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 6582 6583 6590 (-20035727903869889689944256) (-21799627452935619080742073) (-31429569486853116311976612) (by decide +kernel) eb69_s22 eb69_s23 eb69_s24
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb69_s26 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6599; r.1 = true ∧ (-13961193776865774783519207) ≤ r.2.1 := by decide +kernel
private theorem eb69_s27 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6606; r.1 = true ∧ (-7793252518830791901968807) ≤ r.2.1 := by decide +kernel
private theorem eb69_s28 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 6599 6606; r.1 = true ∧ (-15803803538751477578922696) ≤ r.2.1 := by decide +kernel
private theorem eb69_s29 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6598; r.1 = true ∧ (-37558249834448044264410710) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 6598 6599 6606 (-13961193776865774783519207) (-7793252518830791901968807) (-15803803538751477578922696) (by decide +kernel) eb69_s26 eb69_s27 eb69_s28
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb69_s30 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 6582 6598; r.1 = true ∧ (-75810144862624140016845318) ≤ r.2.1 := by decide +kernel
private theorem eb69_s31 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 6581; r.1 = true ∧ (-186633319540730809363918969) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 6581 6582 6598 (-73264924843658625082662941) (-37558249834448044264410710) (-75810144862624140016845318) (by decide +kernel) eb69_s25 eb69_s29 eb69_s30
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb69_s32 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6616; r.1 = true ∧ (-678177524132367181511643) ≤ r.2.1 := by decide +kernel
private theorem eb69_s33 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6623; r.1 = true ∧ (-16467559636756885842246) ≤ r.2.1 := by decide +kernel
private theorem eb69_s34 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 6616 6623; r.1 = true ∧ (-164076738324552203692312) ≤ r.2.1 := by decide +kernel
private theorem eb69_s35 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6615; r.1 = true ∧ (-858721822093676271046201) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 6615 6616 6623 (-678177524132367181511643) (-16467559636756885842246) (-164076738324552203692312) (by decide +kernel) eb69_s32 eb69_s33 eb69_s34
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb69_s36 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6631; r.1 = true ∧ (-443868154109485078481) ≤ r.2.1 := by decide +kernel
private theorem eb69_s37 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 6615 6631; r.1 = true ∧ (-28804450918350649927636) ≤ r.2.1 := by decide +kernel
private theorem eb69_s38 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 6614; r.1 = true ∧ (-887970141166136406052318) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 6614 6615 6631 (-858721822093676271046201) (-443868154109485078481) (-28804450918350649927636) (by decide +kernel) eb69_s35 eb69_s36 eb69_s37
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb69_s39 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 6581 6614; r.1 = true ∧ (-16935338107217240469128036) ≤ r.2.1 := by decide +kernel
private theorem eb69_s40 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 6580; r.1 = true ∧ (-204456627789114186239099323) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 6580 6581 6614 (-186633319540730809363918969) (-887970141166136406052318) (-16935338107217240469128036) (by decide +kernel) eb69_s31 eb69_s38 eb69_s39
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb69_s41 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 6514 6580; r.1 = true ∧ (-475053375719804092446128890) ≤ r.2.1 := by decide +kernel
private theorem eb69_s42 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 6513; r.1 = true ∧ (-1323317994941350285389568839) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 6513 6514 6580 (-643807991432432006704340626) (-204456627789114186239099323) (-475053375719804092446128890) (by decide +kernel) eb69_s21 eb69_s40 eb69_s41
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb69_s43 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6650; r.1 = true ∧ (-4067463375990446347) ≤ r.2.1 := by decide +kernel
private theorem eb69_s44 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6666; r.1 = true ∧ (-2375452241706107951) ≤ r.2.1 := by decide +kernel
private theorem eb69_s45 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 6650 6666; r.1 = true ∧ (-4369126416884552826) ≤ r.2.1 := by decide +kernel
private theorem eb69_s46 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 6649; r.1 = true ∧ (-10812042034581107124) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 6649 6650 6666 (-4067463375990446347) (-2375452241706107951) (-4369126416884552826) (by decide +kernel) eb69_s43 eb69_s44 eb69_s45
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb69_s47 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6683; r.1 = true ∧ (-2218691540387475777) ≤ r.2.1 := by decide +kernel
private theorem eb69_s48 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6699; r.1 = true ∧ (-2848040938325675077) ≤ r.2.1 := by decide +kernel
private theorem eb69_s49 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 6683 6699; r.1 = true ∧ (-3578263741095508032) ≤ r.2.1 := by decide +kernel
private theorem eb69_s50 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 6682; r.1 = true ∧ (-8644996219808658886) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 6682 6683 6699 (-2218691540387475777) (-2848040938325675077) (-3578263741095508032) (by decide +kernel) eb69_s47 eb69_s48 eb69_s49
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb69_s51 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 6649 6682; r.1 = true ∧ (-12553591122299899180) ≤ r.2.1 := by decide +kernel
private theorem eb69_s52 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 6648; r.1 = true ∧ (-32010629376689665190) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 6648 6649 6682 (-10812042034581107124) (-8644996219808658886) (-12553591122299899180) (by decide +kernel) eb69_s46 eb69_s50 eb69_s51
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb69_s53 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6717; r.1 = true ∧ (-8556752719989773047) ≤ r.2.1 := by decide +kernel
private theorem eb69_s54 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6733; r.1 = true ∧ (-9471069885030013581022) ≤ r.2.1 := by decide +kernel
private theorem eb69_s55 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 6717 6733; r.1 = true ∧ (-457275301429363922900) ≤ r.2.1 := by decide +kernel
private theorem eb69_s56 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 6716; r.1 = true ∧ (-9936901939179367276969) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 6716 6717 6733 (-8556752719989773047) (-9471069885030013581022) (-457275301429363922900) (by decide +kernel) eb69_s53 eb69_s54 eb69_s55
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb69_s57 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6751; r.1 = true ∧ (-549007889310598908122699) ≤ r.2.1 := by decide +kernel
private theorem eb69_s58 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6758; r.1 = true ∧ (-9919712658992113554223572) ≤ r.2.1 := by decide +kernel
private theorem eb69_s59 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 6751 6758; r.1 = true ∧ (-3496060953866252971118238) ≤ r.2.1 := by decide +kernel
private theorem eb69_s60 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6750; r.1 = true ∧ (-13964781502168965433464509) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 6750 6751 6758 (-549007889310598908122699) (-9919712658992113554223572) (-3496060953866252971118238) (by decide +kernel) eb69_s57 eb69_s58 eb69_s59
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb69_s61 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6767; r.1 = true ∧ (-12702561046977096632793272) ≤ r.2.1 := by decide +kernel
private theorem eb69_s62 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6774; r.1 = true ∧ (-19183991304694308254303126) ≤ r.2.1 := by decide +kernel
private theorem eb69_s63 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 6767 6774; r.1 = true ∧ (-23469734058138477371034798) ≤ r.2.1 := by decide +kernel
private theorem eb69_s64 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6766; r.1 = true ∧ (-55356286409809882258131196) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 6766 6767 6774 (-12702561046977096632793272) (-19183991304694308254303126) (-23469734058138477371034798) (by decide +kernel) eb69_s61 eb69_s62 eb69_s63
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb69_s65 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 6750 6766; r.1 = true ∧ (-40443795048024744436462772) ≤ r.2.1 := by decide +kernel
private theorem eb69_s66 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 6749; r.1 = true ∧ (-109764862960003592128058477) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 6749 6750 6766 (-13964781502168965433464509) (-55356286409809882258131196) (-40443795048024744436462772) (by decide +kernel) eb69_s60 eb69_s64 eb69_s65
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb69_s67 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 6716 6749; r.1 = true ∧ (-1277083770337133004459844) ≤ r.2.1 := by decide +kernel
private theorem eb69_s68 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 6715; r.1 = true ∧ (-111051883632279904499795290) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 6715 6716 6749 (-9936901939179367276969) (-109764862960003592128058477) (-1277083770337133004459844) (by decide +kernel) eb69_s56 eb69_s66 eb69_s67
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb69_s69 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 6648 6715; r.1 = true ∧ (-66462824563198031906532) ≤ r.2.1 := by decide +kernel
private theorem eb69_s70 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 6647; r.1 = true ∧ (-111118378467472479221367012) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 6647 6648 6715 (-32010629376689665190) (-111051883632279904499795290) (-66462824563198031906532) (by decide +kernel) eb69_s52 eb69_s68 eb69_s69
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb69_s71 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 6513 6647; r.1 = true ∧ (-256686462720644962580796532) ≤ r.2.1 := by decide +kernel
def energyBlock69Lo : Int := (-1691122836129467727191732383)
theorem energyBlock69_ok : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 64 6512; r.1 = true ∧ energyBlock69Lo ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 63 6512 6513 6647 (-1323317994941350285389568839) (-111118378467472479221367012) (-256686462720644962580796532) (by decide +kernel) eb69_s42 eb69_s70 eb69_s71
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

private theorem eb01_s0 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 280; r.1 = true ∧ (-569323528483033013365666) ≤ r.2.1 := by decide +kernel
private theorem eb01_s1 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 287; r.1 = true ∧ (-5877237963042291843899517) ≤ r.2.1 := by decide +kernel
private theorem eb01_s2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 280 287; r.1 = true ∧ (-3050253177482167780921244) ≤ r.2.1 := by decide +kernel
private theorem eb01_s3 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 279; r.1 = true ∧ (-9496814669007492638186427) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 279 280 287 (-569323528483033013365666) (-5877237963042291843899517) (-3050253177482167780921244) (by decide +kernel) eb01_s0 eb01_s1 eb01_s2
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb01_s4 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 295; r.1 = true ∧ (-23804687840898832788264665) ≤ r.2.1 := by decide +kernel
private theorem eb01_s5 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 302; r.1 = true ∧ (-24361601873468765130102073) ≤ r.2.1 := by decide +kernel
private theorem eb01_s6 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 295 302; r.1 = true ∧ (-39518330752268628364822556) ≤ r.2.1 := by decide +kernel
private theorem eb01_s7 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 294; r.1 = true ∧ (-87684620466636226283189294) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 294 295 302 (-23804687840898832788264665) (-24361601873468765130102073) (-39518330752268628364822556) (by decide +kernel) eb01_s4 eb01_s5 eb01_s6
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb01_s8 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 279 294; r.1 = true ∧ (-46429163767581060839147038) ≤ r.2.1 := by decide +kernel
private theorem eb01_s9 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 278; r.1 = true ∧ (-143610598903224779760522759) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 278 279 294 (-9496814669007492638186427) (-87684620466636226283189294) (-46429163767581060839147038) (by decide +kernel) eb01_s3 eb01_s7 eb01_s8
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb01_s10 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 312; r.1 = true ∧ (-1554497485186824191400107) ≤ r.2.1 := by decide +kernel
private theorem eb01_s11 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 319; r.1 = true ∧ (-194050683384455796219367) ≤ r.2.1 := by decide +kernel
private theorem eb01_s12 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 312 319; r.1 = true ∧ (-932030117741119766947842) ≤ r.2.1 := by decide +kernel
private theorem eb01_s13 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 311; r.1 = true ∧ (-2680578286312399754567316) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 311 312 319 (-1554497485186824191400107) (-194050683384455796219367) (-932030117741119766947842) (by decide +kernel) eb01_s10 eb01_s11 eb01_s12
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb01_s14 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 327; r.1 = true ∧ (-1651907242054279247685) ≤ r.2.1 := by decide +kernel
private theorem eb01_s15 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 311 327; r.1 = true ∧ (-105823870323776742377818) ≤ r.2.1 := by decide +kernel
private theorem eb01_s16 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 310; r.1 = true ∧ (-2788054063878230776192819) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 310 311 327 (-2680578286312399754567316) (-1651907242054279247685) (-105823870323776742377818) (by decide +kernel) eb01_s13 eb01_s14 eb01_s15
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb01_s17 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 278 310; r.1 = true ∧ (-31274309582224266170704758) ≤ r.2.1 := by decide +kernel
private theorem eb01_s18 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 277; r.1 = true ∧ (-177672962549327276707420336) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 277 278 310 (-143610598903224779760522759) (-2788054063878230776192819) (-31274309582224266170704758) (by decide +kernel) eb01_s9 eb01_s16 eb01_s17
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb01_s19 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 345; r.1 = true ∧ (-21959352661562513878) ≤ r.2.1 := by decide +kernel
private theorem eb01_s20 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 361; r.1 = true ∧ (-1888238636611230504880) ≤ r.2.1 := by decide +kernel
private theorem eb01_s21 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 345 361; r.1 = true ∧ (-332415422016973943360) ≤ r.2.1 := by decide +kernel
private theorem eb01_s22 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 344; r.1 = true ∧ (-2242613411289766962118) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 344 345 361 (-21959352661562513878) (-1888238636611230504880) (-332415422016973943360) (by decide +kernel) eb01_s19 eb01_s20 eb01_s21
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb01_s23 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 379; r.1 = true ∧ (-242592041930231537978059) ≤ r.2.1 := by decide +kernel
private theorem eb01_s24 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 386; r.1 = true ∧ (-13155654275617111975390575) ≤ r.2.1 := by decide +kernel
private theorem eb01_s25 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 379 386; r.1 = true ∧ (-2902239210973937037818270) ≤ r.2.1 := by decide +kernel
private theorem eb01_s26 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 378; r.1 = true ∧ (-16300485528521280551186904) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 378 379 386 (-242592041930231537978059) (-13155654275617111975390575) (-2902239210973937037818270) (by decide +kernel) eb01_s23 eb01_s24 eb01_s25
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb01_s27 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 395; r.1 = true ∧ (-37645943248134387820600853) ≤ r.2.1 := by decide +kernel
private theorem eb01_s28 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 402; r.1 = true ∧ (-61544030426747198918620492) ≤ r.2.1 := by decide +kernel
private theorem eb01_s29 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 395 402; r.1 = true ∧ (-78064305056873130529556988) ≤ r.2.1 := by decide +kernel
private theorem eb01_s30 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 394; r.1 = true ∧ (-177254278731754717268778333) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 394 395 402 (-37645943248134387820600853) (-61544030426747198918620492) (-78064305056873130529556988) (by decide +kernel) eb01_s27 eb01_s28 eb01_s29
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb01_s31 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 378 394; r.1 = true ∧ (-85202091626272573567170652) ≤ r.2.1 := by decide +kernel
private theorem eb01_s32 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 377; r.1 = true ∧ (-278756855886548571387135889) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 377 378 394 (-16300485528521280551186904) (-177254278731754717268778333) (-85202091626272573567170652) (by decide +kernel) eb01_s26 eb01_s30 eb01_s31
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb01_s33 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 344 377; r.1 = true ∧ (-1087711898108836395926292) ≤ r.2.1 := by decide +kernel
private theorem eb01_s34 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 343; r.1 = true ∧ (-279846810398068697550024299) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 343 344 377 (-2242613411289766962118) (-278756855886548571387135889) (-1087711898108836395926292) (by decide +kernel) eb01_s22 eb01_s32 eb01_s33
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb01_s35 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 277 344; r.1 = true ∧ (-870801444027245096779932) ≤ r.2.1 := by decide +kernel
private theorem eb01_s36 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 277 377; r.1 = true ∧ (-346962668537605935939024438) ≤ r.2.1 := by decide +kernel
private theorem eb01_s37 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 277 343; r.1 = true ∧ (-347833469981633181035804370) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 61 277 343 344 377 (-870801444027245096779932) (-346962668537605935939024438) (by decide +kernel) eb01_s35 eb01_s36
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb01_s38 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 276; r.1 = true ∧ (-805353242929029155293249005) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 276 277 343 (-177672962549327276707420336) (-279846810398068697550024299) (-347833469981633181035804370) (by decide +kernel) eb01_s18 eb01_s34 eb01_s37
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb01_s39 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 414; r.1 = true ∧ (-6745875901818542458131752) ≤ r.2.1 := by decide +kernel
private theorem eb01_s40 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 421; r.1 = true ∧ (-1567038643151441070352776) ≤ r.2.1 := by decide +kernel
private theorem eb01_s41 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 414 421; r.1 = true ∧ (-5442013102039119817941176) ≤ r.2.1 := by decide +kernel
private theorem eb01_s42 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 413; r.1 = true ∧ (-13754927647009103346425704) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 413 414 421 (-6745875901818542458131752) (-1567038643151441070352776) (-5442013102039119817941176) (by decide +kernel) eb01_s39 eb01_s40 eb01_s41
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb01_s43 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 430; r.1 = true ∧ (-106330971835196107809905) ≤ r.2.1 := by decide +kernel
private theorem eb01_s44 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 437; r.1 = true ∧ (-6791364623915927205475) ≤ r.2.1 := by decide +kernel
private theorem eb01_s45 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 430 437; r.1 = true ∧ (-46424227509689843147320) ≤ r.2.1 := by decide +kernel
private theorem eb01_s46 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 429; r.1 = true ∧ (-159546563968801878162700) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 429 430 437 (-106330971835196107809905) (-6791364623915927205475) (-46424227509689843147320) (by decide +kernel) eb01_s43 eb01_s44 eb01_s45
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb01_s47 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 413 429; r.1 = true ∧ (-2392108191580637494946108) ≤ r.2.1 := by decide +kernel
private theorem eb01_s48 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 412; r.1 = true ∧ (-16306582402558542719534512) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 412 413 429 (-13754927647009103346425704) (-159546563968801878162700) (-2392108191580637494946108) (by decide +kernel) eb01_s42 eb01_s46 eb01_s47
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb01_s49 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 446; r.1 = true ∧ (-123052722210809955644) ≤ r.2.1 := by decide +kernel
private theorem eb01_s50 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 462; r.1 = true ∧ (-18699275022291026728) ≤ r.2.1 := by decide +kernel
private theorem eb01_s51 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 446 462; r.1 = true ∧ (-81483864271703811862) ≤ r.2.1 := by decide +kernel
private theorem eb01_s52 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 445; r.1 = true ∧ (-223235861504804794234) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 445 446 462 (-123052722210809955644) (-18699275022291026728) (-81483864271703811862) (by decide +kernel) eb01_s49 eb01_s50 eb01_s51
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb01_s53 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 412 445; r.1 = true ∧ (-93912432997890584433310) ≤ r.2.1 := by decide +kernel
private theorem eb01_s54 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 411; r.1 = true ∧ (-16400718071417938108762056) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 411 412 445 (-16306582402558542719534512) (-223235861504804794234) (-93912432997890584433310) (by decide +kernel) eb01_s48 eb01_s52 eb01_s53
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb01_s55 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 480; r.1 = true ∧ (-281522698530089917193) ≤ r.2.1 := by decide +kernel
private theorem eb01_s56 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 497; r.1 = true ∧ (-8308216082712983649984) ≤ r.2.1 := by decide +kernel
private theorem eb01_s57 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 504; r.1 = true ∧ (-487394736972197854878635) ≤ r.2.1 := by decide +kernel
private theorem eb01_s58 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 497 504; r.1 = true ∧ (-107209327554258505961976) ≤ r.2.1 := by decide +kernel
private theorem eb01_s59 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 496; r.1 = true ∧ (-602912280609169344490595) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 496 497 504 (-8308216082712983649984) (-487394736972197854878635) (-107209327554258505961976) (by decide +kernel) eb01_s56 eb01_s57 eb01_s58
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb01_s60 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 480 496; r.1 = true ∧ (-21246050706246467102148) ≤ r.2.1 := by decide +kernel
private theorem eb01_s61 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 479; r.1 = true ∧ (-624439854013945901509936) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 479 480 496 (-281522698530089917193) (-602912280609169344490595) (-21246050706246467102148) (by decide +kernel) eb01_s55 eb01_s59 eb01_s60
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb01_s62 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 514; r.1 = true ∧ (-5184729473108373779618769) ≤ r.2.1 := by decide +kernel
private theorem eb01_s63 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 521; r.1 = true ∧ (-3239802459733702953451303) ≤ r.2.1 := by decide +kernel
private theorem eb01_s64 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 514 521; r.1 = true ∧ (-6883245918534990034425148) ≤ r.2.1 := by decide +kernel
private theorem eb01_s65 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 513; r.1 = true ∧ (-15307777851377066767495220) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 513 514 521 (-5184729473108373779618769) (-3239802459733702953451303) (-6883245918534990034425148) (by decide +kernel) eb01_s62 eb01_s63 eb01_s64
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb01_s66 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 530; r.1 = true ∧ (-95480290841392535013581) ≤ r.2.1 := by decide +kernel
private theorem eb01_s67 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 537; r.1 = true ∧ (-2725253906111756485212) ≤ r.2.1 := by decide +kernel
private theorem eb01_s68 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 530 537; r.1 = true ∧ (-27673404805627334779060) ≤ r.2.1 := by decide +kernel
private theorem eb01_s69 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 529; r.1 = true ∧ (-125878949553131626277853) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 529 530 537 (-95480290841392535013581) (-2725253906111756485212) (-27673404805627334779060) (by decide +kernel) eb01_s66 eb01_s67 eb01_s68
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb01_s70 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 513 529; r.1 = true ∧ (-2226873002160772942115698) ≤ r.2.1 := by decide +kernel
private theorem eb01_s71 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 512; r.1 = true ∧ (-17660529803090971335888771) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 512 513 529 (-15307777851377066767495220) (-125878949553131626277853) (-2226873002160772942115698) (by decide +kernel) eb01_s65 eb01_s69 eb01_s70
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb01_s72 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 479 512; r.1 = true ∧ (-5421037934297375902475110) ≤ r.2.1 := by decide +kernel
private theorem eb01_s73 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 478; r.1 = true ∧ (-23706007591402293139873817) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 478 479 512 (-624439854013945901509936) (-17660529803090971335888771) (-5421037934297375902475110) (by decide +kernel) eb01_s61 eb01_s71 eb01_s72
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb01_s74 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 411 478; r.1 = true ∧ (-31696016477445411644450856) ≤ r.2.1 := by decide +kernel
private theorem eb01_s75 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 410; r.1 = true ∧ (-71802742140265642893086729) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 410 411 478 (-16400718071417938108762056) (-23706007591402293139873817) (-31696016477445411644450856) (by decide +kernel) eb01_s54 eb01_s73 eb01_s74
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb01_s76 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 276 410; r.1 = true ∧ (-369337817321423164118132342) ≤ r.2.1 := by decide +kernel
def energyBlock01Lo : Int := (-1246493802390717962304468076)
theorem energyBlock01_ok : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 64 275; r.1 = true ∧ energyBlock01Lo ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 63 275 276 410 (-805353242929029155293249005) (-71802742140265642893086729) (-369337817321423164118132342) (by decide +kernel) eb01_s38 eb01_s75 eb01_s76
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

private theorem eb45_s0 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 3257 3797; r.1 = true ∧ (-1209035138970327622393167342) ≤ r.2.1 := by decide +kernel
private theorem eb45_s1 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 3528 3799; r.1 = true ∧ (-298059037809717003807538438) ≤ r.2.1 := by decide +kernel
private theorem eb45_s2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 3662 3800; r.1 = true ∧ (-77360102986599725764903184) ≤ r.2.1 := by decide +kernel
private theorem eb45_s3 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 3662 3866; r.1 = true ∧ (-1050212718092769984554117908) ≤ r.2.1 := by decide +kernel
private theorem eb45_s4 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 3662 3799; r.1 = true ∧ (-1127572821079369710319021092) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 59 3662 3799 3800 3866 (-77360102986599725764903184) (-1050212718092769984554117908) (by decide +kernel) eb45_s2 eb45_s3
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb45_s5 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 3527 3799; r.1 = true ∧ (-1425631858889086714126559530) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 60 3527 3799 3528 3662 (-298059037809717003807538438) (-1127572821079369710319021092) (by decide +kernel) eb45_s1 eb45_s4
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb45_s6 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 3527 3933; r.1 = true ∧ (-275065150799771316478175656) ≤ r.2.1 := by decide +kernel
private theorem eb45_s7 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 3527 3798; r.1 = true ∧ (-1700697009688858030604735186) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 61 3527 3798 3799 3933 (-1425631858889086714126559530) (-275065150799771316478175656) (by decide +kernel) eb45_s5 eb45_s6
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb45_s8 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 3527 4068; r.1 = true ∧ (-601418709992492330181222152) ≤ r.2.1 := by decide +kernel
private theorem eb45_s9 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 3527 3797; r.1 = true ∧ (-2302115719681350360785957338) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 62 3527 3797 3798 4068 (-1700697009688858030604735186) (-601418709992492330181222152) (by decide +kernel) eb45_s7 eb45_s8
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
def energyBlock45Lo : Int := (-3511150858651677983179124680)
theorem energyBlock45_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 3256 3797; r.1 = true ∧ energyBlock45Lo ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 63 3256 3797 3257 3527 (-1209035138970327622393167342) (-2302115719681350360785957338) (by decide +kernel) eb45_s0 eb45_s9
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

def energyBlock19Lo : Int := (-670144607932546783931328626)
theorem energyBlock19_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 1629 1899; r.1 = true ∧ energyBlock19Lo ≤ r.2.1 := by decide +kernel

end Trace86.Cert

module

public import Trace86.Cert.Tree
import Trace86.Cert.Energy07

@[expose] public section

namespace Trace86.Cert

open Trace86.Fmm

private theorem eb69_s0 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6517; r.1 = true ∧ (-562546044947676774620929) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb69_s1 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6524; r.1 = true ∧ (-3489035943102182132509420) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb69_s2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 6517 6524; r.1 = true ∧ (-2232737688344168984599936) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb69_s3 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6516; r.1 = true ∧ (-6284319676394027891730285) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 6516 6517 6524 (-562546044947676774620929) (-3489035943102182132509420) (-2232737688344168984599936) (by decide +kernel) eb69_s0 eb69_s1 eb69_s2
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb69_s4 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6532; r.1 = true ∧ (-7020841864005713712858427) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb69_s5 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6539; r.1 = true ∧ (-30808616222235927208972772) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb69_s6 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 6532 6539; r.1 = true ∧ (-22275615948746027105141990) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb69_s7 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6531; r.1 = true ∧ (-60105074034987668026973189) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 6531 6532 6539 (-7020841864005713712858427) (-30808616222235927208972772) (-22275615948746027105141990) (by decide +kernel) eb69_s4 eb69_s5 eb69_s6
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb69_s8 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 6516 6531; r.1 = true ∧ (-28750310142654977982532234) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb69_s9 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 6515; r.1 = true ∧ (-95139703854036673901235708) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 6515 6516 6531 (-6284319676394027891730285) (-60105074034987668026973189) (-28750310142654977982532234) (by decide +kernel) eb69_s3 eb69_s7 eb69_s8
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb69_s10 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6549; r.1 = true ∧ (-24456313064482555178161281) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb69_s11 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6556; r.1 = true ∧ (-29527889824498239386182694) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb69_s12 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 6549 6556; r.1 = true ∧ (-40380378684808799967048854) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb69_s13 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6548; r.1 = true ∧ (-94364581573789594531392829) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 6548 6549 6556 (-24456313064482555178161281) (-29527889824498239386182694) (-40380378684808799967048854) (by decide +kernel) eb69_s10 eb69_s11 eb69_s12
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb69_s14 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6565; r.1 = true ∧ (-22950598160278774020294381) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb69_s15 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6572; r.1 = true ∧ (-26924896507680617651346990) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb69_s16 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 6565 6572; r.1 = true ∧ (-37360378972375520977506178) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb69_s17 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6564; r.1 = true ∧ (-87235873640334912649147549) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 6564 6565 6572 (-22950598160278774020294381) (-26924896507680617651346990) (-37360378972375520977506178) (by decide +kernel) eb69_s14 eb69_s15 eb69_s16
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb69_s18 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 6548 6564; r.1 = true ∧ (-130016996404854761171430556) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb69_s19 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 6547; r.1 = true ∧ (-311617451618979268351970934) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 6547 6548 6564 (-94364581573789594531392829) (-87235873640334912649147549) (-130016996404854761171430556) (by decide +kernel) eb69_s13 eb69_s17 eb69_s18
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb69_s20 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 6515 6547; r.1 = true ∧ (-237050835959435183167854612) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb69_s21 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 6514; r.1 = true ∧ (-643807991432451125421061254) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 6514 6515 6547 (-95139703854036673901235708) (-311617451618979268351970934) (-237050835959435183167854612) (by decide +kernel) eb69_s9 eb69_s19 eb69_s20
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb69_s22 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6583; r.1 = true ∧ (-20035727903870043048330920) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb69_s23 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6590; r.1 = true ∧ (-21799627452935849116657603) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb69_s24 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 6583 6590; r.1 = true ∧ (-31429569486854304825729786) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb69_s25 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6582; r.1 = true ∧ (-73264924843660196990718309) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 6582 6583 6590 (-20035727903870043048330920) (-21799627452935849116657603) (-31429569486854304825729786) (by decide +kernel) eb69_s22 eb69_s23 eb69_s24
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb69_s26 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6599; r.1 = true ∧ (-13961193776865928140886585) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb69_s27 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6606; r.1 = true ∧ (-7793252518831136946849181) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb69_s28 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 6599 6606; r.1 = true ∧ (-15803803538752402182478190) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb69_s29 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6598; r.1 = true ∧ (-37558249834449467270213956) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 6598 6599 6606 (-13961193776865928140886585) (-7793252518831136946849181) (-15803803538752402182478190) (by decide +kernel) eb69_s26 eb69_s27 eb69_s28
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb69_s30 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 6582 6598; r.1 = true ∧ (-75810144862627651888568546) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb69_s31 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 6581; r.1 = true ∧ (-186633319540737316149500811) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 6581 6582 6598 (-73264924843660196990718309) (-37558249834449467270213956) (-75810144862627651888568546) (by decide +kernel) eb69_s25 eb69_s29 eb69_s30
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb69_s32 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6616; r.1 = true ∧ (-678177524132444744039159) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb69_s33 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6623; r.1 = true ∧ (-16467559637029470217138) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb69_s34 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 6616 6623; r.1 = true ∧ (-164076738325432367323350) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb69_s35 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6615; r.1 = true ∧ (-858721822094906581579647) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 6615 6616 6623 (-678177524132444744039159) (-16467559637029470217138) (-164076738325432367323350) (by decide +kernel) eb69_s32 eb69_s33 eb69_s34
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb69_s36 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6631; r.1 = true ∧ (-443868154563115785951) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb69_s37 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 6615 6631; r.1 = true ∧ (-28804450920683082350520) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb69_s38 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 6614; r.1 = true ∧ (-887970141170152779716118) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 6614 6615 6631 (-858721822094906581579647) (-443868154563115785951) (-28804450920683082350520) (by decide +kernel) eb69_s35 eb69_s36 eb69_s37
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb69_s39 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 6581 6614; r.1 = true ∧ (-16935338107224128732552388) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb69_s40 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 6580; r.1 = true ∧ (-204456627789131597661769317) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 6580 6581 6614 (-186633319540737316149500811) (-887970141170152779716118) (-16935338107224128732552388) (by decide +kernel) eb69_s31 eb69_s38 eb69_s39
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb69_s41 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 6514 6580; r.1 = true ∧ (-475053375719821117432672850) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb69_s42 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 6513; r.1 = true ∧ (-1323317994941403840515503421) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 6513 6514 6580 (-643807991432451125421061254) (-204456627789131597661769317) (-475053375719821117432672850) (by decide +kernel) eb69_s21 eb69_s40 eb69_s41
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb69_s43 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6650; r.1 = true ∧ (-4067463379280123873) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb69_s44 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6666; r.1 = true ∧ (-2375452244995493921) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb69_s45 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 6650 6666; r.1 = true ∧ (-4369126499855783036) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb69_s46 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 6649; r.1 = true ∧ (-10812042124131400830) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 6649 6650 6666 (-4067463379280123873) (-2375452244995493921) (-4369126499855783036) (by decide +kernel) eb69_s43 eb69_s44 eb69_s45
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb69_s47 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6683; r.1 = true ∧ (-2218691543676861961) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb69_s48 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6699; r.1 = true ∧ (-2848040941615060985) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb69_s49 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 6683 6699; r.1 = true ∧ (-3578263754502987544) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb69_s50 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 6682; r.1 = true ∧ (-8644996239794910490) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 6682 6683 6699 (-2218691543676861961) (-2848040941615060985) (-3578263754502987544) (by decide +kernel) eb69_s47 eb69_s48 eb69_s49
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb69_s51 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 6649 6682; r.1 = true ∧ (-12553591315939712930) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb69_s52 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 6648; r.1 = true ∧ (-32010629679866024250) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 6648 6649 6682 (-10812042124131400830) (-8644996239794910490) (-12553591315939712930) (by decide +kernel) eb69_s46 eb69_s50 eb69_s51
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb69_s53 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6717; r.1 = true ∧ (-8556752726121400579) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb69_s54 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6733; r.1 = true ∧ (-9471069885407810387238) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb69_s55 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 6717 6733; r.1 = true ∧ (-457275302913864441492) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb69_s56 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 6716; r.1 = true ∧ (-9936901941047796229309) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 6716 6717 6733 (-8556752726121400579) (-9471069885407810387238) (-457275302913864441492) (by decide +kernel) eb69_s53 eb69_s54 eb69_s55
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb69_s57 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6751; r.1 = true ∧ (-549007889310676470641919) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb69_s58 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6758; r.1 = true ∧ (-9919712658992267355267982) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb69_s59 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 6751 6758; r.1 = true ∧ (-3496060953867042440113226) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb69_s60 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6750; r.1 = true ∧ (-13964781502169986266023127) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 6750 6751 6758 (-549007889310676470641919) (-9919712658992267355267982) (-3496060953867042440113226) (by decide +kernel) eb69_s57 eb69_s58 eb69_s59
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb69_s61 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6767; r.1 = true ∧ (-12702561046977249989879350) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb69_s62 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6774; r.1 = true ∧ (-19183991304694538289781330) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb69_s63 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 6767 6774; r.1 = true ∧ (-23469734058139665883303790) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb69_s64 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6766; r.1 = true ∧ (-55356286409811454162964470) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 6766 6767 6774 (-12702561046977249989879350) (-19183991304694538289781330) (-23469734058139665883303790) (by decide +kernel) eb69_s61 eb69_s62 eb69_s63
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb69_s65 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 6750 6766; r.1 = true ∧ (-40443795048027521933707946) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb69_s66 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 6749; r.1 = true ∧ (-109764862960008962362695543) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 6749 6750 6766 (-13964781502169986266023127) (-55356286409811454162964470) (-40443795048027521933707946) (by decide +kernel) eb69_s60 eb69_s64 eb69_s65
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb69_s67 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 6716 6749; r.1 = true ∧ (-1277083770345137628379518) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb69_s68 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 6715; r.1 = true ∧ (-111051883632295147787304370) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 6715 6716 6749 (-9936901941047796229309) (-109764862960008962362695543) (-1277083770345137628379518) (by decide +kernel) eb69_s56 eb69_s66 eb69_s67
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb69_s69 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 6648 6715; r.1 = true ∧ (-66462824570189474742476) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb69_s70 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 6647; r.1 = true ∧ (-111118378467495017128071096) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 6647 6648 6715 (-32010629679866024250) (-111051883632295147787304370) (-66462824570189474742476) (by decide +kernel) eb69_s52 eb69_s68 eb69_s69
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb69_s71 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 6513 6647; r.1 = true ∧ (-256686462720679998262918066) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
def energyBlock69Lo : Int := (-1691122836129578855906492583)
theorem energyBlock69_ok : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 64 6512; r.1 = true ∧ energyBlock69Lo ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 63 6512 6513 6647 (-1323317994941403840515503421) (-111118378467495017128071096) (-256686462720679998262918066) (by decide +kernel) eb69_s42 eb69_s70 eb69_s71
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

private theorem eb01_s0 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 280; r.1 = true ∧ (-569323528483224955589226) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb01_s1 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 287; r.1 = true ∧ (-5877237963042445200113799) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb01_s2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 280 287; r.1 = true ∧ (-3050253177483141408266328) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb01_s3 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 279; r.1 = true ∧ (-9496814669008811563969353) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 279 280 287 (-569323528483224955589226) (-5877237963042445200113799) (-3050253177483141408266328) (by decide +kernel) eb01_s0 eb01_s1 eb01_s2
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb01_s4 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 295; r.1 = true ∧ (-23804687840898986146209533) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb01_s5 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 302; r.1 = true ∧ (-24361601873469033731306353) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb01_s6 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 295 302; r.1 = true ∧ (-39518330752269855239604698) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb01_s7 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 294; r.1 = true ∧ (-87684620466637875117120584) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 294 295 302 (-23804687840898986146209533) (-24361601873469033731306353) (-39518330752269855239604698) (by decide +kernel) eb01_s4 eb01_s5 eb01_s6
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb01_s8 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 279 294; r.1 = true ∧ (-46429163767583949151142824) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb01_s9 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 278; r.1 = true ∧ (-143610598903230635832232761) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 278 279 294 (-9496814669008811563969353) (-87684620466637875117120584) (-46429163767583949151142824) (by decide +kernel) eb01_s3 eb01_s7 eb01_s8
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb01_s10 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 312; r.1 = true ∧ (-1554497485186939871042749) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb01_s11 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 319; r.1 = true ∧ (-194050683384844061833441) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb01_s12 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 312 319; r.1 = true ∧ (-932030117741923238425188) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb01_s13 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 311; r.1 = true ∧ (-2680578286313707171301378) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 311 312 319 (-1554497485186939871042749) (-194050683384844061833441) (-932030117741923238425188) (by decide +kernel) eb01_s10 eb01_s11 eb01_s12
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb01_s14 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 327; r.1 = true ∧ (-1651907242942704905287) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb01_s15 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 311 327; r.1 = true ∧ (-105823870325689029257598) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb01_s16 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 310; r.1 = true ∧ (-2788054063882338905464263) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 310 311 327 (-2680578286313707171301378) (-1651907242942704905287) (-105823870325689029257598) (by decide +kernel) eb01_s13 eb01_s14 eb01_s15
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb01_s17 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 278 310; r.1 = true ∧ (-31274309582228892819612058) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb01_s18 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 277; r.1 = true ∧ (-177672962549341867557309082) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 277 278 310 (-143610598903230635832232761) (-2788054063882338905464263) (-31274309582228892819612058) (by decide +kernel) eb01_s9 eb01_s16 eb01_s17
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb01_s19 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 345; r.1 = true ∧ (-21959352668069990758) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb01_s20 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 361; r.1 = true ∧ (-1888238637072199603640) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb01_s21 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 345 361; r.1 = true ∧ (-332415422548555056806) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb01_s22 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 344; r.1 = true ∧ (-2242613412288824651204) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 344 345 361 (-21959352668069990758) (-1888238637072199603640) (-332415422548555056806) (by decide +kernel) eb01_s19 eb01_s20 eb01_s21
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb01_s23 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 379; r.1 = true ∧ (-242592041930385847866135) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb01_s24 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 386; r.1 = true ∧ (-13155654275617349566911809) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb01_s25 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 379 386; r.1 = true ∧ (-2902239210975339069272958) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb01_s26 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 378; r.1 = true ∧ (-16300485528523074484050902) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 378 379 386 (-242592041930385847866135) (-13155654275617349566911809) (-2902239210975339069272958) (by decide +kernel) eb01_s23 eb01_s24 eb01_s25
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb01_s27 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 395; r.1 = true ∧ (-37645943248134541181185391) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb01_s28 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 402; r.1 = true ∧ (-61544030426747467296116416) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb01_s29 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 395 402; r.1 = true ∧ (-78064305056874280718561790) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb01_s30 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 394; r.1 = true ∧ (-177254278731756289195863597) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 394 395 402 (-37645943248134541181185391) (-61544030426747467296116416) (-78064305056874280718561790) (by decide +kernel) eb01_s27 eb01_s28 eb01_s29
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb01_s31 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 378 394; r.1 = true ∧ (-85202091626275655270838348) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb01_s32 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 377; r.1 = true ∧ (-278756855886555018950752847) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 377 378 394 (-16300485528523074484050902) (-177254278731756289195863597) (-85202091626275655270838348) (by decide +kernel) eb01_s26 eb01_s30 eb01_s31
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb01_s33 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 344 377; r.1 = true ∧ (-1087711898118039171823214) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb01_s34 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 343; r.1 = true ∧ (-279846810398085346947227265) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 343 344 377 (-2242613412288824651204) (-278756855886555018950752847) (-1087711898118039171823214) (by decide +kernel) eb01_s22 eb01_s32 eb01_s33
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb01_s35 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 277 344; r.1 = true ∧ (-870801444036453639990598) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb01_s36 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 277 377; r.1 = true ∧ (-346962668537625305158969866) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb01_s37 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 277 343; r.1 = true ∧ (-347833469981661758798960464) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 61 277 343 344 377 (-870801444036453639990598) (-346962668537625305158969866) (by decide +kernel) eb01_s35 eb01_s36
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb01_s38 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 276; r.1 = true ∧ (-805353242929088973303496811) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 276 277 343 (-177672962549341867557309082) (-279846810398085346947227265) (-347833469981661758798960464) (by decide +kernel) eb01_s18 eb01_s34 eb01_s37
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb01_s39 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 414; r.1 = true ∧ (-6745875901818734158213348) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb01_s40 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 421; r.1 = true ∧ (-1567038643151640543231806) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb01_s41 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 414 421; r.1 = true ∧ (-5442013102040511181019876) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb01_s42 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 413; r.1 = true ∧ (-13754927647010885882465030) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 413 414 421 (-6745875901818734158213348) (-1567038643151640543231806) (-5442013102040511181019876) (by decide +kernel) eb01_s39 eb01_s40 eb01_s41
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb01_s43 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 430; r.1 = true ∧ (-106330971835541408891231) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb01_s44 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 437; r.1 = true ∧ (-6791364624203005846631) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb01_s45 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 430 437; r.1 = true ∧ (-46424227510128901447072) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb01_s46 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 429; r.1 = true ∧ (-159546563969873316184934) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 429 430 437 (-106330971835541408891231) (-6791364624203005846631) (-46424227510128901447072) (by decide +kernel) eb01_s43 eb01_s44 eb01_s45
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb01_s47 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 413 429; r.1 = true ∧ (-2392108191582938370433038) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb01_s48 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 412; r.1 = true ∧ (-16306582402563697569083002) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 412 413 429 (-13754927647010885882465030) (-159546563969873316184934) (-2392108191582938370433038) (by decide +kernel) eb01_s42 eb01_s46 eb01_s47
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb01_s49 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 446; r.1 = true ∧ (-123052722321089701638) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb01_s50 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 462; r.1 = true ∧ (-18699275028816119206) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb01_s51 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 446 462; r.1 = true ∧ (-81483864418170341770) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb01_s52 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 445; r.1 = true ∧ (-223235861768076162614) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 445 446 462 (-123052722321089701638) (-18699275028816119206) (-81483864418170341770) (by decide +kernel) eb01_s49 eb01_s50 eb01_s51
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb01_s53 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 412 445; r.1 = true ∧ (-93912433004387305874328) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb01_s54 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 411; r.1 = true ∧ (-16400718071429852951119944) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 411 412 445 (-16306582402563697569083002) (-223235861768076162614) (-93912433004387305874328) (by decide +kernel) eb01_s48 eb01_s52 eb01_s53
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb01_s55 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 480; r.1 = true ∧ (-281522699590763970615) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb01_s56 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 497; r.1 = true ∧ (-8308216083023777969094) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb01_s57 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 504; r.1 = true ∧ (-487394736972543461795987) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb01_s58 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 497 504; r.1 = true ∧ (-107209327555639418038474) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb01_s59 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 496; r.1 = true ∧ (-602912280611206657803555) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 496 497 504 (-8308216083023777969094) (-487394736972543461795987) (-107209327555639418038474) (by decide +kernel) eb01_s56 eb01_s57 eb01_s58
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb01_s60 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 480 496; r.1 = true ∧ (-21246050707949246718264) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb01_s61 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 479; r.1 = true ∧ (-624439854018746668492434) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 479 480 496 (-281522699590763970615) (-602912280611206657803555) (-21246050707949246718264) (by decide +kernel) eb01_s55 eb01_s59 eb01_s60
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb01_s62 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 514; r.1 = true ∧ (-5184729473108451124361591) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb01_s63 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 521; r.1 = true ∧ (-3239802459733975102501197) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb01_s64 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 514 521; r.1 = true ∧ (-6883245918535803830015838) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb01_s65 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 513; r.1 = true ∧ (-15307777851378230056878626) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 513 514 521 (-5184729473108451124361591) (-3239802459733975102501197) (-6883245918535803830015838) (by decide +kernel) eb01_s62 eb01_s63 eb01_s64
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb01_s66 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 530; r.1 = true ∧ (-95480290841630941059015) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb01_s67 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 537; r.1 = true ∧ (-2725253906358642505278) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb01_s68 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 530 537; r.1 = true ∧ (-27673404806569984848948) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb01_s69 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 529; r.1 = true ∧ (-125878949554559568413241) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 529 530 537 (-95480290841630941059015) (-2725253906358642505278) (-27673404806569984848948) (by decide +kernel) eb01_s66 eb01_s67 eb01_s68
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb01_s70 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 513 529; r.1 = true ∧ (-2226873002163589256619382) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb01_s71 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 512; r.1 = true ∧ (-17660529803096378881911249) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 512 513 529 (-15307777851378230056878626) (-125878949554559568413241) (-2226873002163589256619382) (by decide +kernel) eb01_s65 eb01_s69 eb01_s70
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb01_s72 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 479 512; r.1 = true ∧ (-5421037934301110527768636) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb01_s73 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 478; r.1 = true ∧ (-23706007591416236078172319) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 478 479 512 (-624439854018746668492434) (-17660529803096378881911249) (-5421037934301110527768636) (by decide +kernel) eb01_s61 eb01_s71 eb01_s72
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb01_s74 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 411 478; r.1 = true ∧ (-31696016477463515389209580) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb01_s75 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 410; r.1 = true ∧ (-71802742140309604418501843) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 410 411 478 (-16400718071429852951119944) (-23706007591416236078172319) (-31696016477463515389209580) (by decide +kernel) eb01_s54 eb01_s73 eb01_s74
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb01_s76 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 276 410; r.1 = true ∧ (-369337817321463577465821226) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
def energyBlock01Lo : Int := (-1246493802390862155187819880)
theorem energyBlock01_ok : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 64 275; r.1 = true ∧ energyBlock01Lo ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 63 275 276 410 (-805353242929088973303496811) (-71802742140309604418501843) (-369337817321463577465821226) (by decide +kernel) eb01_s38 eb01_s75 eb01_s76
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

private theorem eb45_s0 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 3257 3797; r.1 = true ∧ (-1209035138970434627074600880) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb45_s1 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 3528 3799; r.1 = true ∧ (-298059037809737353214322942) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb45_s2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 3662 3800; r.1 = true ∧ (-77360102986616573158393162) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb45_s3 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 3662 3866; r.1 = true ∧ (-1050212718092790903883669456) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb45_s4 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 3662 3799; r.1 = true ∧ (-1127572821079407477042062618) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 59 3662 3799 3800 3866 (-77360102986616573158393162) (-1050212718092790903883669456) (by decide +kernel) eb45_s2 eb45_s3
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb45_s5 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 3527 3799; r.1 = true ∧ (-1425631858889144830256385560) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 60 3527 3799 3528 3662 (-298059037809737353214322942) (-1127572821079407477042062618) (by decide +kernel) eb45_s1 eb45_s4
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb45_s6 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 3527 3933; r.1 = true ∧ (-275065150799787043579886246) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb45_s7 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 3527 3798; r.1 = true ∧ (-1700697009688931873836271806) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 61 3527 3798 3799 3933 (-1425631858889144830256385560) (-275065150799787043579886246) (by decide +kernel) eb45_s5 eb45_s6
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb45_s8 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 3527 4068; r.1 = true ∧ (-601418709992530144490575760) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb45_s9 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 3527 3797; r.1 = true ∧ (-2302115719681462018326847566) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 62 3527 3797 3798 4068 (-1700697009688931873836271806) (-601418709992530144490575760) (by decide +kernel) eb45_s7 eb45_s8
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
def energyBlock45Lo : Int := (-3511150858651896645401448446)
theorem energyBlock45_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 3256 3797; r.1 = true ∧ energyBlock45Lo ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 63 3256 3797 3257 3527 (-1209035138970434627074600880) (-2302115719681462018326847566) (by decide +kernel) eb45_s0 eb45_s9
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

def energyBlock19Lo : Int := (-670144607932604962351869224)
theorem energyBlock19_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 1629 1899; r.1 = true ∧ energyBlock19Lo ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)

end Trace86.Cert

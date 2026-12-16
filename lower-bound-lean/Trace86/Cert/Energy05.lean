module

public import Trace86.Cert.Tree
import Trace86.Cert.Energy15

@[expose] public section

namespace Trace86.Cert

open Trace86.Fmm

private theorem eb15_s0 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1362; r.1 = true ∧ (-14517036145410491722898) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb15_s1 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1377; r.1 = true ∧ (-21732515495895230918) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb15_s2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 1362 1377; r.1 = true ∧ (-961994114491466156390) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb15_s3 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 1361; r.1 = true ∧ (-15500762775397853110206) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 1361 1362 1377 (-14517036145410491722898) (-21732515495895230918) (-961994114491466156390) (by decide +kernel) eb15_s0 eb15_s1 eb15_s2
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb15_s4 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1394; r.1 = true ∧ (-19641709128982481485) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb15_s5 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1411; r.1 = true ∧ (-6237631776731474528979) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb15_s6 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1418; r.1 = true ∧ (-165426324399650657978055) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb15_s7 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 1411 1418; r.1 = true ∧ (-53974130788207821388690) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb15_s8 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1410; r.1 = true ∧ (-225638086964589953895724) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 1410 1411 1418 (-6237631776731474528979) (-165426324399650657978055) (-53974130788207821388690) (by decide +kernel) eb15_s5 eb15_s6 eb15_s7
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb15_s9 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 1394 1410; r.1 = true ∧ (-3513088856698129093852) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb15_s10 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 1393; r.1 = true ∧ (-229170817530417065471061) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 1393 1394 1410 (-19641709128982481485) (-225638086964589953895724) (-3513088856698129093852) (by decide +kernel) eb15_s4 eb15_s8 eb15_s9
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb15_s11 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 1361 1393; r.1 = true ∧ (-58972922594315169087552) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb15_s12 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 1360; r.1 = true ∧ (-303644502900130087668819) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 1360 1361 1393 (-15500762775397853110206) (-229170817530417065471061) (-58972922594315169087552) (by decide +kernel) eb15_s3 eb15_s10 eb15_s11
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb15_s13 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1429; r.1 = true ∧ (-2885105026342790823773675) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb15_s14 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1436; r.1 = true ∧ (-17788001946195414338367947) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb15_s15 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 1429 1436; r.1 = true ∧ (-11644880458149367676539450) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb15_s16 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1428; r.1 = true ∧ (-32317987430687572838681072) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 1428 1429 1436 (-2885105026342790823773675) (-17788001946195414338367947) (-11644880458149367676539450) (by decide +kernel) eb15_s13 eb15_s14 eb15_s15
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb15_s17 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1445; r.1 = true ∧ (-38266348119427008158993404) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb15_s18 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1452; r.1 = true ∧ (-119236248720679351766010827) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb15_s19 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 1445 1452; r.1 = true ∧ (-106810877927832145298137964) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb15_s20 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1444; r.1 = true ∧ (-264313474767938505223142195) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 1444 1445 1452 (-38266348119427008158993404) (-119236248720679351766010827) (-106810877927832145298137964) (by decide +kernel) eb15_s17 eb15_s18 eb15_s19
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb15_s21 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 1428 1444; r.1 = true ∧ (-143403593097806655186321816) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb15_s22 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 1427; r.1 = true ∧ (-440035055296432733248145083) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 1427 1428 1444 (-32317987430687572838681072) (-264313474767938505223142195) (-143403593097806655186321816) (by decide +kernel) eb15_s16 eb15_s20 eb15_s21
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb15_s23 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1462; r.1 = true ∧ (-11916089292191412143286933) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb15_s24 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1469; r.1 = true ∧ (-3604140354349411418899718) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb15_s25 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 1462 1469; r.1 = true ∧ (-10791544752962314699567116) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb15_s26 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1461; r.1 = true ∧ (-26311774399503138261753767) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 1461 1462 1469 (-11916089292191412143286933) (-3604140354349411418899718) (-10791544752962314699567116) (by decide +kernel) eb15_s23 eb15_s24 eb15_s25
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb15_s27 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1478; r.1 = true ∧ (-270946260036377111006584) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb15_s28 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1485; r.1 = true ∧ (-33991087178865197919703) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb15_s29 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 1478 1485; r.1 = true ∧ (-164271452048093051501654) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb15_s30 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1477; r.1 = true ∧ (-469208799263335360427941) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 1477 1478 1485 (-270946260036377111006584) (-33991087178865197919703) (-164271452048093051501654) (by decide +kernel) eb15_s27 eb15_s28 eb15_s29
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb15_s31 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 1461 1477; r.1 = true ∧ (-5582850798862244576043646) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb15_s32 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 1460; r.1 = true ∧ (-32363833997628718198225354) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 1460 1461 1477 (-26311774399503138261753767) (-469208799263335360427941) (-5582850798862244576043646) (by decide +kernel) eb15_s26 eb15_s30 eb15_s31
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb15_s33 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 1427 1460; r.1 = true ∧ (-182122542128481526792888016) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb15_s34 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 1426; r.1 = true ∧ (-654521431422542978239258453) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 1426 1427 1460 (-440035055296432733248145083) (-32363833997628718198225354) (-182122542128481526792888016) (by decide +kernel) eb15_s22 eb15_s32 eb15_s33
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb15_s35 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 1360 1426; r.1 = true ∧ (-20331637355782932561977400) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb15_s36 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 1359; r.1 = true ∧ (-675156713281226040888904672) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 1359 1360 1426 (-303644502900130087668819) (-654521431422542978239258453) (-20331637355782932561977400) (by decide +kernel) eb15_s12 eb15_s34 eb15_s35
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb15_s37 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1496; r.1 = true ∧ (-2467952119033880699866) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb15_s38 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1512; r.1 = true ∧ (-3199932264946918481783) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb15_s39 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 1496 1512; r.1 = true ∧ (-4069090629520903365396) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb15_s40 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 1495; r.1 = true ∧ (-9736975013501702547045) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 1495 1496 1512 (-2467952119033880699866) (-3199932264946918481783) (-4069090629520903365396) (by decide +kernel) eb15_s37 eb15_s38 eb15_s39
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb15_s41 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1530; r.1 = true ∧ (-257319875512633011244768) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb15_s42 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1537; r.1 = true ∧ (-2834225281086324795965294) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb15_s43 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 1530 1537; r.1 = true ∧ (-1425612563424849646030096) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb15_s44 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1529; r.1 = true ∧ (-4517157720023807453240158) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 1529 1530 1537 (-257319875512633011244768) (-2834225281086324795965294) (-1425612563424849646030096) (by decide +kernel) eb15_s41 eb15_s42 eb15_s43
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb15_s45 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1546; r.1 = true ∧ (-18133955954651519342635369) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb15_s46 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1553; r.1 = true ∧ (-106253773856258203246923156) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb15_s47 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 1546 1553; r.1 = true ∧ (-69534280604991911742187966) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb15_s48 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1545; r.1 = true ∧ (-193922010415901634331746491) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 1545 1546 1553 (-18133955954651519342635369) (-106253773856258203246923156) (-69534280604991911742187966) (by decide +kernel) eb15_s45 eb15_s46 eb15_s47
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb15_s49 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 1529 1545; r.1 = true ∧ (-45367445786490926229170874) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb15_s50 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 1528; r.1 = true ∧ (-243806613922416368014157523) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 1528 1529 1545 (-4517157720023807453240158) (-193922010415901634331746491) (-45367445786490926229170874) (by decide +kernel) eb15_s44 eb15_s48 eb15_s49
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb15_s51 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 1495 1528; r.1 = true ∧ (-2197461652120180351399380) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb15_s52 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 1494; r.1 = true ∧ (-246013812549550050068103948) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 1494 1495 1528 (-9736975013501702547045) (-243806613922416368014157523) (-2197461652120180351399380) (by decide +kernel) eb15_s40 eb15_s50 eb15_s51
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb15_s53 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1564; r.1 = true ∧ (-417471117932268574141860071) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb15_s54 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1571; r.1 = true ∧ (-590738278627158172490550475) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb15_s55 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 1564 1571; r.1 = true ∧ (-749224831144693272126758022) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb15_s56 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1563; r.1 = true ∧ (-1757434227704120018759168568) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 1563 1564 1571 (-417471117932268574141860071) (-590738278627158172490550475) (-749224831144693272126758022) (by decide +kernel) eb15_s53 eb15_s54 eb15_s55
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb15_s57 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1580; r.1 = true ∧ (-143293372199284005740022578) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb15_s58 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1587; r.1 = true ∧ (-32108446449544848101239385) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb15_s59 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 1580 1587; r.1 = true ∧ (-106042380018758436236880190) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb15_s60 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1579; r.1 = true ∧ (-281444198667587290078142153) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 1579 1580 1587 (-143293372199284005740022578) (-32108446449544848101239385) (-106042380018758436236880190) (by decide +kernel) eb15_s57 eb15_s58 eb15_s59
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb15_s61 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 1563 1579; r.1 = true ∧ (-1025513051463323122495381506) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb15_s62 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 1562; r.1 = true ∧ (-3064391477835030431332692227) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 1562 1563 1579 (-1757434227704120018759168568) (-281444198667587290078142153) (-1025513051463323122495381506) (by decide +kernel) eb15_s56 eb15_s60 eb15_s61
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb15_s63 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1597; r.1 = true ∧ (-2754728035760890181648261) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb15_s64 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1604; r.1 = true ∧ (-207816068677006996629151) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb15_s65 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 1597 1604; r.1 = true ∧ (-1253730934344818397899222) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb15_s66 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1596; r.1 = true ∧ (-4216275038782715576176634) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 1596 1597 1604 (-2754728035760890181648261) (-207816068677006996629151) (-1253730934344818397899222) (by decide +kernel) eb15_s63 eb15_s64 eb15_s65
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb15_s67 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1612; r.1 = true ∧ (-10554835866702485345253) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb15_s68 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 1596 1612; r.1 = true ∧ (-333792895294058801796940) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb15_s69 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 1595; r.1 = true ∧ (-4560622769943476863318827) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 1595 1596 1612 (-4216275038782715576176634) (-10554835866702485345253) (-333792895294058801796940) (by decide +kernel) eb15_s66 eb15_s67 eb15_s68
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb15_s70 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 1562 1595; r.1 = true ∧ (-154839440554161355767596906) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb15_s71 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 1561; r.1 = true ∧ (-3223791541159135263963607960) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 1561 1562 1595 (-3064391477835030431332692227) (-4560622769943476863318827) (-154839440554161355767596906) (by decide +kernel) eb15_s62 eb15_s69 eb15_s70
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb15_s72 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 1494 1561; r.1 = true ∧ (-1270391030028692156704359768) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb15_s73 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 1493; r.1 = true ∧ (-4740196383737377470736071676) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 1493 1494 1561 (-246013812549550050068103948) (-3223791541159135263963607960) (-1270391030028692156704359768) (by decide +kernel) eb15_s52 eb15_s71 eb15_s72
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb15_s74 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 1360 1494; r.1 = true ∧ (-9339191803544151408244908) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb15_s75 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 1427 1494; r.1 = true ∧ (-467924381995152140024609616) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb15_s76 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 1460 1494; r.1 = true ∧ (-136829661004949419122622282) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb15_s77 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 1426 1494; r.1 = true ∧ (-604754043000101559147231898) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 60 1426 1494 1427 1460 (-467924381995152140024609616) (-136829661004949419122622282) (by decide +kernel) eb15_s75 eb15_s76
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb15_s78 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 1359 1494; r.1 = true ∧ (-614093234803645710555476806) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 61 1359 1494 1360 1426 (-9339191803544151408244908) (-604754043000101559147231898) (by decide +kernel) eb15_s74 eb15_s77
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb15_s79 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 1359 1561; r.1 = true ∧ (-1906982856445398391861675108) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb15_s80 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 1359 1493; r.1 = true ∧ (-2521076091249044102417151914) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 62 1359 1493 1494 1561 (-614093234803645710555476806) (-1906982856445398391861675108) (by decide +kernel) eb15_s78 eb15_s79
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
def energyBlock15Lo : Int := (-7936429188267647614042128262)
theorem energyBlock15_ok : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 64 1358; r.1 = true ∧ energyBlock15Lo ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 63 1358 1359 1493 (-675156713281226040888904672) (-4740196383737377470736071676) (-2521076091249044102417151914) (by decide +kernel) eb15_s36 eb15_s73 eb15_s80
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

private theorem eb14_s0 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1093; r.1 = true ∧ (-300892879357211999199388) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb14_s1 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1100; r.1 = true ∧ (-1769984930413756369390004) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb14_s2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 1093 1100; r.1 = true ∧ (-1228460742908135559926532) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb14_s3 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1092; r.1 = true ∧ (-3299338552679103928515924) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 1092 1093 1100 (-300892879357211999199388) (-1769984930413756369390004) (-1228460742908135559926532) (by decide +kernel) eb14_s0 eb14_s1 eb14_s2
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb14_s4 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1108; r.1 = true ∧ (-3237292211465028865123757) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb14_s5 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1115; r.1 = true ∧ (-2315946319992963905582039) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb14_s6 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 1108 1115; r.1 = true ∧ (-4568445922361608973351480) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb14_s7 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1107; r.1 = true ∧ (-10121684453819601744057276) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 1107 1108 1115 (-3237292211465028865123757) (-2315946319992963905582039) (-4568445922361608973351480) (by decide +kernel) eb14_s4 eb14_s5 eb14_s6
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb14_s8 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 1092 1107; r.1 = true ∧ (-9540022765671499987087914) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb14_s9 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 1091; r.1 = true ∧ (-22961045772170205659661114) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 1091 1092 1107 (-3299338552679103928515924) (-10121684453819601744057276) (-9540022765671499987087914) (by decide +kernel) eb14_s3 eb14_s7 eb14_s8
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb14_s10 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1125; r.1 = true ∧ (-149747970011009295652568) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb14_s11 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1132; r.1 = true ∧ (-8536740884154353184955) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb14_s12 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 1125 1132; r.1 = true ∧ (-60445382805216406388496) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb14_s13 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1124; r.1 = true ∧ (-218730093700380055226019) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 1124 1125 1132 (-149747970011009295652568) (-8536740884154353184955) (-60445382805216406388496) (by decide +kernel) eb14_s10 eb14_s11 eb14_s12
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb14_s14 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1140; r.1 = true ∧ (-63095771283690762533) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb14_s15 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 1124 1140; r.1 = true ∧ (-6326414104840682567350) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb14_s16 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 1123; r.1 = true ∧ (-225119603576504428555902) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 1123 1124 1140 (-218730093700380055226019) (-63095771283690762533) (-6326414104840682567350) (by decide +kernel) eb14_s13 eb14_s14 eb14_s15
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb14_s17 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 1091 1123; r.1 = true ∧ (-3591065120814697073691024) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb14_s18 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 1090; r.1 = true ∧ (-26777230496561407161908040) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 1090 1091 1123 (-22961045772170205659661114) (-225119603576504428555902) (-3591065120814697073691024) (by decide +kernel) eb14_s9 eb14_s16 eb14_s17
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb14_s19 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1158; r.1 = true ∧ (-16626350998410143219) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb14_s20 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1174; r.1 = true ∧ (-2312599627351170174387) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb14_s21 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 1158 1174; r.1 = true ∧ (-335922198937473574632) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb14_s22 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 1157; r.1 = true ∧ (-2665148177287053892238) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 1157 1158 1174 (-16626350998410143219) (-2312599627351170174387) (-335922198937473574632) (by decide +kernel) eb14_s19 eb14_s20 eb14_s21
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb14_s23 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1192; r.1 = true ∧ (-123325439817486822243577) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb14_s24 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1199; r.1 = true ∧ (-1379719223897987475730576) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb14_s25 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 1192 1199; r.1 = true ∧ (-683187043313184478506834) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb14_s26 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1191; r.1 = true ∧ (-2186231707028658776480987) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 1191 1192 1199 (-123325439817486822243577) (-1379719223897987475730576) (-683187043313184478506834) (by decide +kernel) eb14_s23 eb14_s24 eb14_s25
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb14_s27 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1208; r.1 = true ∧ (-1856591745638254830581636) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb14_s28 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1215; r.1 = true ∧ (-1239798495721786795007520) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb14_s29 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 1208 1215; r.1 = true ∧ (-2518734959874624441459882) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb14_s30 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1207; r.1 = true ∧ (-5615125201234666067049038) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 1207 1208 1215 (-1856591745638254830581636) (-1239798495721786795007520) (-2518734959874624441459882) (by decide +kernel) eb14_s27 eb14_s28 eb14_s29
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb14_s31 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 1191 1207; r.1 = true ∧ (-5766757347200508352501118) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb14_s32 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 1190; r.1 = true ∧ (-13568114255463833196031143) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 1190 1191 1207 (-2186231707028658776480987) (-5615125201234666067049038) (-5766757347200508352501118) (by decide +kernel) eb14_s26 eb14_s30 eb14_s31
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb14_s33 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 1157 1190; r.1 = true ∧ (-283670029838931397262290) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb14_s34 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 1156; r.1 = true ∧ (-13854449433480051647185671) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 1156 1157 1190 (-2665148177287053892238) (-13568114255463833196031143) (-283670029838931397262290) (by decide +kernel) eb14_s22 eb14_s32 eb14_s33
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb14_s35 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 1090 1156; r.1 = true ∧ (-23384046534186693632206304) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb14_s36 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 1089; r.1 = true ∧ (-64015726464228152441300015) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 1089 1090 1156 (-26777230496561407161908040) (-13854449433480051647185671) (-23384046534186693632206304) (by decide +kernel) eb14_s18 eb14_s34 eb14_s35
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb14_s37 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1226; r.1 = true ∧ (-34847328272068804309704) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb14_s38 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1242; r.1 = true ∧ (-26259711195895552388) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb14_s39 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 1226 1242; r.1 = true ∧ (-1631685981167458497372) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb14_s40 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 1225; r.1 = true ∧ (-36505273964432158359464) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 1225 1226 1242 (-34847328272068804309704) (-26259711195895552388) (-1631685981167458497372) (by decide +kernel) eb14_s37 eb14_s38 eb14_s39
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb14_s41 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1259; r.1 = true ∧ (-9519354027956575536) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb14_s42 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1275; r.1 = true ∧ (-15286129041958179475) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb14_s43 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 1259 1275; r.1 = true ∧ (-17711097256719772120) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb14_s44 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 1258; r.1 = true ∧ (-42516580326634527131) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 1258 1259 1275 (-9519354027956575536) (-15286129041958179475) (-17711097256719772120) (by decide +kernel) eb14_s41 eb14_s42 eb14_s43
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb14_s45 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 1225 1258; r.1 = true ∧ (-1316526675961885535254) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb14_s46 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 1224; r.1 = true ∧ (-37864317220720678421849) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 1224 1225 1258 (-36505273964432158359464) (-42516580326634527131) (-1316526675961885535254) (by decide +kernel) eb14_s40 eb14_s44 eb14_s45
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb14_s47 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1293; r.1 = true ∧ (-5892632675413838490026) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb14_s48 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1310; r.1 = true ∧ (-90377582553456700462553) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb14_s49 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1317; r.1 = true ∧ (-1425244619637539861658202) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb14_s50 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 1310 1317; r.1 = true ∧ (-590078894130704908790718) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb14_s51 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1309; r.1 = true ∧ (-2105701096321701470911473) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 1309 1310 1317 (-90377582553456700462553) (-1425244619637539861658202) (-590078894130704908790718) (by decide +kernel) eb14_s48 eb14_s49 eb14_s50
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb14_s52 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 1293 1309; r.1 = true ∧ (-174925022235412987795610) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb14_s53 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 1292; r.1 = true ∧ (-2286518751232528297197109) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 1292 1293 1309 (-5892632675413838490026) (-2105701096321701470911473) (-174925022235412987795610) (by decide +kernel) eb14_s47 eb14_s51 eb14_s52
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb14_s54 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1327; r.1 = true ∧ (-4174406730934119575832155) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb14_s55 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1334; r.1 = true ∧ (-9151647648519155602961441) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb14_s56 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 1327 1334; r.1 = true ∧ (-10097112413483113383257816) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb14_s57 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1326; r.1 = true ∧ (-23423166792936388562051412) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 1326 1327 1334 (-4174406730934119575832155) (-9151647648519155602961441) (-10097112413483113383257816) (by decide +kernel) eb14_s54 eb14_s55 eb14_s56
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb14_s58 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1343; r.1 = true ∧ (-2449932761354560379966178) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb14_s59 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1350; r.1 = true ∧ (-615183705838780277198900) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb14_s60 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 1343 1350; r.1 = true ∧ (-2038228393367023323536012) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb14_s61 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1342; r.1 = true ∧ (-5103344860560363980701090) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 1342 1343 1350 (-2449932761354560379966178) (-615183705838780277198900) (-2038228393367023323536012) (by decide +kernel) eb14_s58 eb14_s59 eb14_s60
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb14_s62 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 1326 1342; r.1 = true ∧ (-17659828926318178051953932) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb14_s63 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 1325; r.1 = true ∧ (-46186340579814930594706434) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 1325 1326 1342 (-23423166792936388562051412) (-5103344860560363980701090) (-17659828926318178051953932) (by decide +kernel) eb14_s57 eb14_s61 eb14_s62
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb14_s64 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 1292 1325; r.1 = true ∧ (-16234621210480458753199404) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb14_s65 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 1291; r.1 = true ∧ (-64707480541527917645102947) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 1291 1292 1325 (-2286518751232528297197109) (-46186340579814930594706434) (-16234621210480458753199404) (by decide +kernel) eb14_s53 eb14_s63 eb14_s64
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb14_s66 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 1224 1291; r.1 = true ∧ (-1458217325952142591430434) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb14_s67 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 1223; r.1 = true ∧ (-66203562184700780914955230) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 1223 1224 1291 (-37864317220720678421849) (-64707480541527917645102947) (-1458217325952142591430434) (by decide +kernel) eb14_s46 eb14_s65 eb14_s66
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb14_s68 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 1089 1223; r.1 = true ∧ (-69344600795183009313681710) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
def energyBlock14Lo : Int := (-199563889444111942669936955)
theorem energyBlock14_ok : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 64 1088; r.1 = true ∧ energyBlock14Lo ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 63 1088 1089 1223 (-64015726464228152441300015) (-66203562184700780914955230) (-69344600795183009313681710) (by decide +kernel) eb14_s36 eb14_s67 eb14_s68
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

private theorem eb02_s0 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 6 275; r.1 = true ∧ (-2462862975884644945860708458) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb02_s1 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 140 275; r.1 = true ∧ (-92838410230141130911995112) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
def energyBlock02Lo : Int := (-2555701386114786076772703570)
theorem energyBlock02_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 5 275; r.1 = true ∧ energyBlock02Lo ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 63 5 275 6 140 (-2462862975884644945860708458) (-92838410230141130911995112) (by decide +kernel) eb02_s0 eb02_s1
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

def energyBlock66Lo : Int := (-738571294342193414183023328)
theorem energyBlock66_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 5426 5967; r.1 = true ∧ energyBlock66Lo ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)

def energyBlock49Lo : Int := 9685404659430989206664553120
theorem energyBlock49_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 3255 7594; r.1 = true ∧ energyBlock49Lo ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)

def energyBlock13Lo : Int := 17973782732101164645464318802
theorem energyBlock13_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 3 7594; r.1 = true ∧ energyBlock13Lo ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)

end Trace86.Cert

module

public import Trace86.Cert.Tree

@[expose] public section

namespace Trace86.Cert

open Trace86.Fmm

private theorem eb15_s0 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1362; r.1 = true ∧ (-14517036144559943149194) ≤ r.2.1 := by decide +kernel
private theorem eb15_s1 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1377; r.1 = true ∧ (-21732515070740775308) ≤ r.2.1 := by decide +kernel
private theorem eb15_s2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 1362 1377; r.1 = true ∧ (-961994113872952140332) ≤ r.2.1 := by decide +kernel
private theorem eb15_s3 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 1361; r.1 = true ∧ (-15500762773503636064834) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 1361 1362 1377 (-14517036144559943149194) (-21732515070740775308) (-961994113872952140332) (by decide +kernel) eb15_s0 eb15_s1 eb15_s2
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb15_s4 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1394; r.1 = true ∧ (-19641709087010282205) ≤ r.2.1 := by decide +kernel
private theorem eb15_s5 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1411; r.1 = true ∧ (-6237631776577410522903) ≤ r.2.1 := by decide +kernel
private theorem eb15_s6 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1418; r.1 = true ∧ (-165426324399305599419131) ≤ r.2.1 := by decide +kernel
private theorem eb15_s7 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 1411 1418; r.1 = true ∧ (-53974130787394237342584) ≤ r.2.1 := by decide +kernel
private theorem eb15_s8 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1410; r.1 = true ∧ (-225638086963277247284618) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 1410 1411 1418 (-6237631776577410522903) (-165426324399305599419131) (-53974130787394237342584) (by decide +kernel) eb15_s5 eb15_s6 eb15_s7
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb15_s9 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 1394 1410; r.1 = true ∧ (-3513088856115461268546) ≤ r.2.1 := by decide +kernel
private theorem eb15_s10 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 1393; r.1 = true ∧ (-229170817528479718835369) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 1393 1394 1410 (-19641709087010282205) (-225638086963277247284618) (-3513088856115461268546) (by decide +kernel) eb15_s4 eb15_s8 eb15_s9
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb15_s11 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 1361 1393; r.1 = true ∧ (-58972922593846666697416) ≤ r.2.1 := by decide +kernel
private theorem eb15_s12 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 1360; r.1 = true ∧ (-303644502895830021597619) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 1360 1361 1393 (-15500762773503636064834) (-229170817528479718835369) (-58972922593846666697416) (by decide +kernel) eb15_s3 eb15_s10 eb15_s11
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb15_s13 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1429; r.1 = true ∧ (-2885105026342713256376073) ≤ r.2.1 := by decide +kernel
private theorem eb15_s14 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1436; r.1 = true ∧ (-17788001946195107400056571) ≤ r.2.1 := by decide +kernel
private theorem eb15_s15 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 1429 1436; r.1 = true ∧ (-11644880458148293522689438) ≤ r.2.1 := by decide +kernel
private theorem eb15_s16 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1428; r.1 = true ∧ (-32317987430686114179122082) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 1428 1429 1436 (-2885105026342713256376073) (-17788001946195107400056571) (-11644880458148293522689438) (by decide +kernel) eb15_s13 eb15_s14 eb15_s15
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb15_s17 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1445; r.1 = true ∧ (-38266348119426893147081922) ≤ r.2.1 := by decide +kernel
private theorem eb15_s18 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1452; r.1 = true ∧ (-119236248720679117941845073) ≤ r.2.1 := by decide +kernel
private theorem eb15_s19 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 1445 1452; r.1 = true ∧ (-106810877927831071340663230) ≤ r.2.1 := by decide +kernel
private theorem eb15_s20 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1444; r.1 = true ∧ (-264313474767937082429590225) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 1444 1445 1452 (-38266348119426893147081922) (-119236248720679117941845073) (-106810877927831071340663230) (by decide +kernel) eb15_s17 eb15_s18 eb15_s19
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb15_s21 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 1428 1444; r.1 = true ∧ (-143403593097803699581939370) ≤ r.2.1 := by decide +kernel
private theorem eb15_s22 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 1427; r.1 = true ∧ (-440035055296426896190651677) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 1427 1428 1444 (-32317987430686114179122082) (-264313474767937082429590225) (-143403593097803699581939370) (by decide +kernel) eb15_s16 eb15_s20 eb15_s21
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb15_s23 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1462; r.1 = true ∧ (-11916089292191373135950039) ≤ r.2.1 := by decide +kernel
private theorem eb15_s24 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1469; r.1 = true ∧ (-3604140354349143053901760) ≤ r.2.1 := by decide +kernel
private theorem eb15_s25 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 1462 1469; r.1 = true ∧ (-10791544752961236977099340) ≤ r.2.1 := by decide +kernel
private theorem eb15_s26 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1461; r.1 = true ∧ (-26311774399501753166951139) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 1461 1462 1469 (-11916089292191373135950039) (-3604140354349143053901760) (-10791544752961236977099340) (by decide +kernel) eb15_s23 eb15_s24 eb15_s25
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb15_s27 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1478; r.1 = true ∧ (-270946260036185196617602) ≤ r.2.1 := by decide +kernel
private theorem eb15_s28 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1485; r.1 = true ∧ (-33991087178439285695681) ≤ r.2.1 := by decide +kernel
private theorem eb15_s29 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 1478 1485; r.1 = true ∧ (-164271452047046316216902) ≤ r.2.1 := by decide +kernel
private theorem eb15_s30 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1477; r.1 = true ∧ (-469208799261670798530185) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 1477 1478 1485 (-270946260036185196617602) (-33991087178439285695681) (-164271452047046316216902) (by decide +kernel) eb15_s27 eb15_s28 eb15_s29
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb15_s31 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 1461 1477; r.1 = true ∧ (-5582850798859096536463780) ≤ r.2.1 := by decide +kernel
private theorem eb15_s32 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 1460; r.1 = true ∧ (-32363833997622520501945104) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 1460 1461 1477 (-26311774399501753166951139) (-469208799261670798530185) (-5582850798859096536463780) (by decide +kernel) eb15_s26 eb15_s30 eb15_s31
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb15_s33 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 1427 1460; r.1 = true ∧ (-182122542128473746558828086) ≤ r.2.1 := by decide +kernel
private theorem eb15_s34 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 1426; r.1 = true ∧ (-654521431422523163251424867) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 1426 1427 1460 (-440035055296426896190651677) (-32363833997622520501945104) (-182122542128473746558828086) (by decide +kernel) eb15_s22 eb15_s32 eb15_s33
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb15_s35 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 1360 1426; r.1 = true ∧ (-20331637355772269526226514) ≤ r.2.1 := by decide +kernel
private theorem eb15_s36 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 1359; r.1 = true ∧ (-675156713281191262799249000) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 1359 1360 1426 (-303644502895830021597619) (-654521431422523163251424867) (-20331637355772269526226514) (by decide +kernel) eb15_s12 eb15_s34 eb15_s35
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb15_s37 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1496; r.1 = true ∧ (-2467952118728946051856) ≤ r.2.1 := by decide +kernel
private theorem eb15_s38 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1512; r.1 = true ∧ (-3199932264091247213921) ≤ r.2.1 := by decide +kernel
private theorem eb15_s39 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 1496 1512; r.1 = true ∧ (-4069090629346239532912) ≤ r.2.1 := by decide +kernel
private theorem eb15_s40 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 1495; r.1 = true ∧ (-9736975012166432798689) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 1495 1496 1512 (-2467952118728946051856) (-3199932264091247213921) (-4069090629346239532912) (by decide +kernel) eb15_s37 eb15_s38 eb15_s39
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb15_s41 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1530; r.1 = true ∧ (-257319875512510099990758) ≤ r.2.1 := by decide +kernel
private theorem eb15_s42 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1537; r.1 = true ∧ (-2834225281086170559594858) ≤ r.2.1 := by decide +kernel
private theorem eb15_s43 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 1530 1537; r.1 = true ∧ (-1425612563424167662641964) ≤ r.2.1 := by decide +kernel
private theorem eb15_s44 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1529; r.1 = true ∧ (-4517157720022848322227580) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 1529 1530 1537 (-257319875512510099990758) (-2834225281086170559594858) (-1425612563424167662641964) (by decide +kernel) eb15_s41 eb15_s42 eb15_s43
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb15_s45 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1546; r.1 = true ∧ (-18133955954651327421935187) ≤ r.2.1 := by decide +kernel
private theorem eb15_s46 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1553; r.1 = true ∧ (-106253773856258049652285096) ≤ r.2.1 := by decide +kernel
private theorem eb15_s47 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 1546 1553; r.1 = true ∧ (-69534280604990861707532958) ≤ r.2.1 := by decide +kernel
private theorem eb15_s48 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1545; r.1 = true ∧ (-193922010415900238781753241) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 1545 1546 1553 (-18133955954651327421935187) (-106253773856258049652285096) (-69534280604990861707532958) (by decide +kernel) eb15_s45 eb15_s46 eb15_s47
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb15_s49 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 1529 1545; r.1 = true ∧ (-45367445786486243496676710) ≤ r.2.1 := by decide +kernel
private theorem eb15_s50 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 1528; r.1 = true ∧ (-243806613922409330600657531) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 1528 1529 1545 (-4517157720022848322227580) (-193922010415900238781753241) (-45367445786486243496676710) (by decide +kernel) eb15_s44 eb15_s48 eb15_s49
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb15_s51 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 1495 1528; r.1 = true ∧ (-2197461652110291507388038) ≤ r.2.1 := by decide +kernel
private theorem eb15_s52 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 1494; r.1 = true ∧ (-246013812549531788540844258) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 1494 1495 1528 (-9736975012166432798689) (-243806613922409330600657531) (-2197461652110291507388038) (by decide +kernel) eb15_s40 eb15_s50 eb15_s51
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb15_s53 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1564; r.1 = true ∧ (-417471117932268458972590453) ≤ r.2.1 := by decide +kernel
private theorem eb15_s54 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1571; r.1 = true ∧ (-590738278627158018925700785) ≤ r.2.1 := by decide +kernel
private theorem eb15_s55 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 1564 1571; r.1 = true ∧ (-749224831144692236451097926) ≤ r.2.1 := by decide +kernel
private theorem eb15_s56 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1563; r.1 = true ∧ (-1757434227704118714349389164) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 1563 1564 1571 (-417471117932268458972590453) (-590738278627158018925700785) (-749224831144692236451097926) (by decide +kernel) eb15_s53 eb15_s54 eb15_s55
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb15_s57 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1580; r.1 = true ∧ (-143293372199283929026826464) ≤ r.2.1 := by decide +kernel
private theorem eb15_s58 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1587; r.1 = true ∧ (-32108446449544656188707927) ≤ r.2.1 := by decide +kernel
private theorem eb15_s59 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 1580 1587; r.1 = true ∧ (-106042380018757167027354016) ≤ r.2.1 := by decide +kernel
private theorem eb15_s60 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1579; r.1 = true ∧ (-281444198667585752242888407) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 1579 1580 1587 (-143293372199283929026826464) (-32108446449544656188707927) (-106042380018757167027354016) (by decide +kernel) eb15_s57 eb15_s58 eb15_s59
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb15_s61 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 1563 1579; r.1 = true ∧ (-1025513051463319324640301688) ≤ r.2.1 := by decide +kernel
private theorem eb15_s62 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 1562; r.1 = true ∧ (-3064391477835023791232579259) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 1562 1563 1579 (-1757434227704118714349389164) (-281444198667585752242888407) (-1025513051463319324640301688) (by decide +kernel) eb15_s56 eb15_s60 eb15_s61
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb15_s63 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1597; r.1 = true ∧ (-2754728035760812841215133) ≤ r.2.1 := by decide +kernel
private theorem eb15_s64 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1604; r.1 = true ∧ (-207816068676776064663667) ≤ r.2.1 := by decide +kernel
private theorem eb15_s65 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 1597 1604; r.1 = true ∧ (-1253730934343618281937008) ≤ r.2.1 := by decide +kernel
private theorem eb15_s66 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1596; r.1 = true ∧ (-4216275038781207187815808) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 1596 1597 1604 (-2754728035760812841215133) (-207816068676776064663667) (-1253730934343618281937008) (by decide +kernel) eb15_s63 eb15_s64 eb15_s65
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb15_s67 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1612; r.1 = true ∧ (-10554835865935756362573) ≤ r.2.1 := by decide +kernel
private theorem eb15_s68 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 1596 1612; r.1 = true ∧ (-333792895291909160513888) ≤ r.2.1 := by decide +kernel
private theorem eb15_s69 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 1595; r.1 = true ∧ (-4560622769939052104692269) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 1595 1596 1612 (-4216275038781207187815808) (-10554835865935756362573) (-333792895291909160513888) (by decide +kernel) eb15_s66 eb15_s67 eb15_s68
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb15_s70 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 1562 1595; r.1 = true ∧ (-154839440554150778306248742) ≤ r.2.1 := by decide +kernel
private theorem eb15_s71 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 1561; r.1 = true ∧ (-3223791541159113621643520270) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 1561 1562 1595 (-3064391477835023791232579259) (-4560622769939052104692269) (-154839440554150778306248742) (by decide +kernel) eb15_s62 eb15_s69 eb15_s70
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb15_s72 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 1494 1561; r.1 = true ∧ (-1270391030028681125491826802) ≤ r.2.1 := by decide +kernel
private theorem eb15_s73 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 1493; r.1 = true ∧ (-4740196383737326535676191330) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 1493 1494 1561 (-246013812549531788540844258) (-3223791541159113621643520270) (-1270391030028681125491826802) (by decide +kernel) eb15_s52 eb15_s71 eb15_s72
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb15_s74 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 1360 1494; r.1 = true ∧ (-9339191803539820596922982) ≤ r.2.1 := by decide +kernel
private theorem eb15_s75 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 1427 1494; r.1 = true ∧ (-467924381995143167369761286) ≤ r.2.1 := by decide +kernel
private theorem eb15_s76 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 1460 1494; r.1 = true ∧ (-136829661004930528083924466) ≤ r.2.1 := by decide +kernel
private theorem eb15_s77 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 1426 1494; r.1 = true ∧ (-604754043000073695453685752) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 60 1426 1494 1427 1460 (-467924381995143167369761286) (-136829661004930528083924466) (by decide +kernel) eb15_s75 eb15_s76
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb15_s78 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 1359 1494; r.1 = true ∧ (-614093234803613516050608734) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 61 1359 1494 1360 1426 (-9339191803539820596922982) (-604754043000073695453685752) (by decide +kernel) eb15_s74 eb15_s77
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb15_s79 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 1359 1561; r.1 = true ∧ (-1906982856445369334154981542) ≤ r.2.1 := by decide +kernel
private theorem eb15_s80 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 1359 1493; r.1 = true ∧ (-2521076091248982850205590276) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 62 1359 1493 1494 1561 (-614093234803613516050608734) (-1906982856445369334154981542) (by decide +kernel) eb15_s78 eb15_s79
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
def energyBlock15Lo : Int := (-7936429188267500648681030606)
theorem energyBlock15_ok : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 64 1358; r.1 = true ∧ energyBlock15Lo ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 63 1358 1359 1493 (-675156713281191262799249000) (-4740196383737326535676191330) (-2521076091248982850205590276) (by decide +kernel) eb15_s36 eb15_s73 eb15_s80
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

private theorem eb14_s0 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1093; r.1 = true ∧ (-300892879357089191708116) ≤ r.2.1 := by decide +kernel
private theorem eb14_s1 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1100; r.1 = true ∧ (-1769984930413602792020366) ≤ r.2.1 := by decide +kernel
private theorem eb14_s2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 1093 1100; r.1 = true ∧ (-1228460742907391327430132) ≤ r.2.1 := by decide +kernel
private theorem eb14_s3 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1092; r.1 = true ∧ (-3299338552678083311158614) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 1092 1093 1100 (-300892879357089191708116) (-1769984930413602792020366) (-1228460742907391327430132) (by decide +kernel) eb14_s0 eb14_s1 eb14_s2
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb14_s4 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1108; r.1 = true ∧ (-3237292211464798835910293) ≤ r.2.1 := by decide +kernel
private theorem eb14_s5 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1115; r.1 = true ∧ (-2315946319992618865547699) ≤ r.2.1 := by decide +kernel
private theorem eb14_s6 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 1108 1115; r.1 = true ∧ (-4568445922360905971376838) ≤ r.2.1 := by decide +kernel
private theorem eb14_s7 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1107; r.1 = true ∧ (-10121684453818323672834830) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 1107 1108 1115 (-3237292211464798835910293) (-2315946319992618865547699) (-4568445922360905971376838) (by decide +kernel) eb14_s4 eb14_s5 eb14_s6
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb14_s8 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 1092 1107; r.1 = true ∧ (-9540022765668956317373240) ≤ r.2.1 := by decide +kernel
private theorem eb14_s9 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 1091; r.1 = true ∧ (-22961045772165363301366684) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 1091 1092 1107 (-3299338552678083311158614) (-10121684453818323672834830) (-9540022765668956317373240) (by decide +kernel) eb14_s3 eb14_s7 eb14_s8
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb14_s10 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1125; r.1 = true ∧ (-149747970010855267105120) ≤ r.2.1 := by decide +kernel
private theorem eb14_s11 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1132; r.1 = true ∧ (-8536740883881705083891) ≤ r.2.1 := by decide +kernel
private theorem eb14_s12 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 1125 1132; r.1 = true ∧ (-60445382804701202509064) ≤ r.2.1 := by decide +kernel
private theorem eb14_s13 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1124; r.1 = true ∧ (-218730093699438174698075) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 1124 1125 1132 (-149747970010855267105120) (-8536740883881705083891) (-60445382804701202509064) (by decide +kernel) eb14_s10 eb14_s11 eb14_s12
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb14_s14 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1140; r.1 = true ∧ (-63095771208879479687) ≤ r.2.1 := by decide +kernel
private theorem eb14_s15 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 1124 1140; r.1 = true ∧ (-6326414102421017873142) ≤ r.2.1 := by decide +kernel
private theorem eb14_s16 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 1123; r.1 = true ∧ (-225119603573068072050904) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 1123 1124 1140 (-218730093699438174698075) (-63095771208879479687) (-6326414102421017873142) (by decide +kernel) eb14_s13 eb14_s14 eb14_s15
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb14_s17 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 1091 1123; r.1 = true ∧ (-3591065120809487783204264) ≤ r.2.1 := by decide +kernel
private theorem eb14_s18 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 1090; r.1 = true ∧ (-26777230496547919156621852) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 1090 1091 1123 (-22961045772165363301366684) (-225119603573068072050904) (-3591065120809487783204264) (by decide +kernel) eb14_s9 eb14_s16 eb14_s17
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb14_s19 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1158; r.1 = true ∧ (-16626350960540967937) ≤ r.2.1 := by decide +kernel
private theorem eb14_s20 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1174; r.1 = true ∧ (-2312599626674878444073) ≤ r.2.1 := by decide +kernel
private theorem eb14_s21 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 1158 1174; r.1 = true ∧ (-335922197607937815236) ≤ r.2.1 := by decide +kernel
private theorem eb14_s22 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 1157; r.1 = true ∧ (-2665148175243357227246) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 1157 1158 1174 (-16626350960540967937) (-2312599626674878444073) (-335922197607937815236) (by decide +kernel) eb14_s19 eb14_s20 eb14_s21
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb14_s23 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1192; r.1 = true ∧ (-123325439817364021717685) ≤ r.2.1 := by decide +kernel
private theorem eb14_s24 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1199; r.1 = true ∧ (-1379719223897829899020214) ≤ r.2.1 := by decide +kernel
private theorem eb14_s25 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 1192 1199; r.1 = true ∧ (-683187043312363795353026) ≤ r.2.1 := by decide +kernel
private theorem eb14_s26 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1191; r.1 = true ∧ (-2186231707027557716090925) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 1191 1192 1199 (-123325439817364021717685) (-1379719223897829899020214) (-683187043312363795353026) (by decide +kernel) eb14_s23 eb14_s24 eb14_s25
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb14_s27 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1208; r.1 = true ∧ (-1856591745638177267929178) ≤ r.2.1 := by decide +kernel
private theorem eb14_s28 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1215; r.1 = true ∧ (-1239798495721587332083096) ≤ r.2.1 := by decide +kernel
private theorem eb14_s29 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 1208 1215; r.1 = true ∧ (-2518734959873769646890610) ≤ r.2.1 := by decide +kernel
private theorem eb14_s30 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1207; r.1 = true ∧ (-5615125201233534246902884) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 1207 1208 1215 (-1856591745638177267929178) (-1239798495721587332083096) (-2518734959873769646890610) (by decide +kernel) eb14_s27 eb14_s28 eb14_s29
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb14_s31 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 1191 1207; r.1 = true ∧ (-5766757347198027145491530) ≤ r.2.1 := by decide +kernel
private theorem eb14_s32 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 1190; r.1 = true ∧ (-13568114255459119108485339) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 1190 1191 1207 (-2186231707027557716090925) (-5615125201233534246902884) (-5766757347198027145491530) (by decide +kernel) eb14_s26 eb14_s30 eb14_s31
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb14_s33 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 1157 1190; r.1 = true ∧ (-283670029831581944380904) ≤ r.2.1 := by decide +kernel
private theorem eb14_s34 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 1156; r.1 = true ∧ (-13854449433465944410093489) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 1156 1157 1190 (-2665148175243357227246) (-13568114255459119108485339) (-283670029831581944380904) (by decide +kernel) eb14_s22 eb14_s32 eb14_s33
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb14_s35 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 1090 1156; r.1 = true ∧ (-23384046534177308085954920) ≤ r.2.1 := by decide +kernel
private theorem eb14_s36 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 1089; r.1 = true ∧ (-64015726464191171652670261) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 1089 1090 1156 (-26777230496547919156621852) (-13854449433465944410093489) (-23384046534177308085954920) (by decide +kernel) eb14_s18 eb14_s34 eb14_s35
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb14_s37 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1226; r.1 = true ∧ (-34847328271022819151642) ≤ r.2.1 := by decide +kernel
private theorem eb14_s38 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1242; r.1 = true ∧ (-26259710954356308240) ≤ r.2.1 := by decide +kernel
private theorem eb14_s39 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 1226 1242; r.1 = true ∧ (-1631685979689894930982) ≤ r.2.1 := by decide +kernel
private theorem eb14_s40 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 1225; r.1 = true ∧ (-36505273961667070390864) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 1225 1226 1242 (-34847328271022819151642) (-26259710954356308240) (-1631685979689894930982) (by decide +kernel) eb14_s37 eb14_s38 eb14_s39
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb14_s41 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1259; r.1 = true ∧ (-9519354021599794014) ≤ r.2.1 := by decide +kernel
private theorem eb14_s42 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1275; r.1 = true ∧ (-15286129032681342069) ≤ r.2.1 := by decide +kernel
private theorem eb14_s43 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 1259 1275; r.1 = true ∧ (-17711097172664869476) ≤ r.2.1 := by decide +kernel
private theorem eb14_s44 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 1258; r.1 = true ∧ (-42516580226946005559) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 1258 1259 1275 (-9519354021599794014) (-15286129032681342069) (-17711097172664869476) (by decide +kernel) eb14_s41 eb14_s42 eb14_s43
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb14_s45 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 1225 1258; r.1 = true ∧ (-1316526675520447839298) ≤ r.2.1 := by decide +kernel
private theorem eb14_s46 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 1224; r.1 = true ∧ (-37864317217414464235721) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 1224 1225 1258 (-36505273961667070390864) (-42516580226946005559) (-1316526675520447839298) (by decide +kernel) eb14_s40 eb14_s44 eb14_s45
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb14_s47 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1293; r.1 = true ∧ (-5892632675098199235080) ≤ r.2.1 := by decide +kernel
private theorem eb14_s48 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1310; r.1 = true ∧ (-90377582553379133096493) ≤ r.2.1 := by decide +kernel
private theorem eb14_s49 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1317; r.1 = true ∧ (-1425244619637309384328770) ≤ r.2.1 := by decide +kernel
private theorem eb14_s50 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 1310 1317; r.1 = true ∧ (-590078894129730398574042) ≤ r.2.1 := by decide +kernel
private theorem eb14_s51 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1309; r.1 = true ∧ (-2105701096320418915999305) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 1309 1310 1317 (-90377582553379133096493) (-1425244619637309384328770) (-590078894129730398574042) (by decide +kernel) eb14_s48 eb14_s49 eb14_s50
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb14_s52 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 1293 1309; r.1 = true ∧ (-174925022232422841546534) ≤ r.2.1 := by decide +kernel
private theorem eb14_s53 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 1292; r.1 = true ∧ (-2286518751227939956780919) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 1292 1293 1309 (-5892632675098199235080) (-2105701096320418915999305) (-174925022232422841546534) (by decide +kernel) eb14_s47 eb14_s51 eb14_s52
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb14_s54 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1327; r.1 = true ∧ (-4174406730933966220275727) ≤ r.2.1 := by decide +kernel
private theorem eb14_s55 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1334; r.1 = true ∧ (-9151647648518925349900463) ≤ r.2.1 := by decide +kernel
private theorem eb14_s56 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 1327 1334; r.1 = true ∧ (-10097112413482115881424276) ≤ r.2.1 := by decide +kernel
private theorem eb14_s57 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1326; r.1 = true ∧ (-23423166792935007451600466) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 1326 1327 1334 (-4174406730933966220275727) (-9151647648518925349900463) (-10097112413482115881424276) (by decide +kernel) eb14_s54 eb14_s55 eb14_s56
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb14_s58 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1343; r.1 = true ∧ (-2449932761354445363457896) ≤ r.2.1 := by decide +kernel
private theorem eb14_s59 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1350; r.1 = true ∧ (-615183705838618694240696) ≤ r.2.1 := by decide +kernel
private theorem eb14_s60 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 1343 1350; r.1 = true ∧ (-2038228393366014920819182) ≤ r.2.1 := by decide +kernel
private theorem eb14_s61 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1342; r.1 = true ∧ (-5103344860559078978517774) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 1342 1343 1350 (-2449932761354445363457896) (-615183705838618694240696) (-2038228393366014920819182) (by decide +kernel) eb14_s58 eb14_s59 eb14_s60
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb14_s62 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 1326 1342; r.1 = true ∧ (-17659828926315038477116148) ≤ r.2.1 := by decide +kernel
private theorem eb14_s63 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 1325; r.1 = true ∧ (-46186340579809124907234388) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 1325 1326 1342 (-23423166792935007451600466) (-5103344860559078978517774) (-17659828926315038477116148) (by decide +kernel) eb14_s57 eb14_s61 eb14_s62
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb14_s64 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 1292 1325; r.1 = true ∧ (-16234621210475024072740806) ≤ r.2.1 := by decide +kernel
private theorem eb14_s65 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 1291; r.1 = true ∧ (-64707480541512088936756113) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 1291 1292 1325 (-2286518751227939956780919) (-46186340579809124907234388) (-16234621210475024072740806) (by decide +kernel) eb14_s53 eb14_s63 eb14_s64
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb14_s66 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 1224 1291; r.1 = true ∧ (-1458217325941098228806286) ≤ r.2.1 := by decide +kernel
private theorem eb14_s67 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 1223; r.1 = true ∧ (-66203562184670601629798120) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 1223 1224 1291 (-37864317217414464235721) (-64707480541512088936756113) (-1458217325941098228806286) (by decide +kernel) eb14_s46 eb14_s65 eb14_s66
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb14_s68 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 1089 1223; r.1 = true ∧ (-69344600795154838067942776) ≤ r.2.1 := by decide +kernel
def energyBlock14Lo : Int := (-199563889444016611350411157)
theorem energyBlock14_ok : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 64 1088; r.1 = true ∧ energyBlock14Lo ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 63 1088 1089 1223 (-64015726464191171652670261) (-66203562184670601629798120) (-69344600795154838067942776) (by decide +kernel) eb14_s36 eb14_s67 eb14_s68
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

private theorem eb02_s0 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 6 275; r.1 = true ∧ (-2462862975884578963660783900) ≤ r.2.1 := by decide +kernel
private theorem eb02_s1 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 140 275; r.1 = true ∧ (-92838410230093188001875716) ≤ r.2.1 := by decide +kernel
def energyBlock02Lo : Int := (-2555701386114672151662659616)
theorem energyBlock02_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 5 275; r.1 = true ∧ energyBlock02Lo ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 63 5 275 6 140 (-2462862975884578963660783900) (-92838410230093188001875716) (by decide +kernel) eb02_s0 eb02_s1
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

def energyBlock66Lo : Int := (-738571294342063036356074076)
theorem energyBlock66_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 5426 5967; r.1 = true ∧ energyBlock66Lo ≤ r.2.1 := by decide +kernel

def energyBlock49Lo : Int := 9685404659431113856685586962
theorem energyBlock49_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 3255 7594; r.1 = true ∧ energyBlock49Lo ≤ r.2.1 := by decide +kernel

def energyBlock13Lo : Int := 17973782732101247733765145902
theorem energyBlock13_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 3 7594; r.1 = true ∧ energyBlock13Lo ≤ r.2.1 := by decide +kernel

end Trace86.Cert

module

public import Trace86.Cert.Tree
import Trace86.Cert.Energy00

@[expose] public section

namespace Trace86.Cert

open Trace86.Fmm

private theorem eb77_s0 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7601; r.1 = true ∧ (-12489094071134840350133786) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb77_s1 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7608; r.1 = true ∧ (-12451775798652020300438687) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb77_s2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 7601 7608; r.1 = true ∧ (-18806430337397953686188234) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb77_s3 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7600; r.1 = true ∧ (-43747300207184814336760707) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 7600 7601 7608 (-12489094071134840350133786) (-12451775798652020300438687) (-18806430337397953686188234) (by decide +kernel) eb77_s0 eb77_s1 eb77_s2
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb77_s4 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7616; r.1 = true ∧ (-12351638563430880343149267) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb77_s5 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7623; r.1 = true ∧ (-15119327270883491609530201) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb77_s6 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 7616 7623; r.1 = true ∧ (-20532422484882734691035638) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb77_s7 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7615; r.1 = true ∧ (-48003388319197106643715106) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 7615 7616 7623 (-12351638563430880343149267) (-15119327270883491609530201) (-20532422484882734691035638) (by decide +kernel) eb77_s4 eb77_s5 eb77_s6
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb77_s8 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 7600 7615; r.1 = true ∧ (-65794408435727095067316282) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb77_s9 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 7599; r.1 = true ∧ (-157545096962109016047792095) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 7599 7600 7615 (-43747300207184814336760707) (-48003388319197106643715106) (-65794408435727095067316282) (by decide +kernel) eb77_s3 eb77_s7 eb77_s8
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb77_s10 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7633; r.1 = true ∧ (-12019343504751245207414223) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb77_s11 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7640; r.1 = true ∧ (-14636733241626381661337527) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb77_s12 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 7633 7640; r.1 = true ∧ (-19928567652782375935319550) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb77_s13 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7632; r.1 = true ∧ (-46584644399160002804071300) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 7632 7633 7640 (-12019343504751245207414223) (-14636733241626381661337527) (-19928567652782375935319550) (by decide +kernel) eb77_s10 eb77_s11 eb77_s12
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb77_s14 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7649; r.1 = true ∧ (-11581608540379503142679454) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb77_s15 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7656; r.1 = true ∧ (-14036014649515068139148125) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb77_s16 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 7649 7656; r.1 = true ∧ (-19157002700838199387973054) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb77_s17 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7648; r.1 = true ∧ (-44774625890732770669800633) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 7648 7649 7656 (-11581608540379503142679454) (-14036014649515068139148125) (-19157002700838199387973054) (by decide +kernel) eb77_s14 eb77_s15 eb77_s16
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb77_s18 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 7632 7648; r.1 = true ∧ (-65408334285135136089973110) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb77_s19 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 7631; r.1 = true ∧ (-156767604575027909563845043) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 7631 7632 7648 (-46584644399160002804071300) (-44774625890732770669800633) (-65408334285135136089973110) (by decide +kernel) eb77_s13 eb77_s17 eb77_s18
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb77_s20 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 7599 7631; r.1 = true ∧ (-210795219343113548236175494) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb77_s21 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 7598; r.1 = true ∧ (-525107920880250473847812632) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 7598 7599 7631 (-157545096962109016047792095) (-156767604575027909563845043) (-210795219343113548236175494) (by decide +kernel) eb77_s9 eb77_s19 eb77_s20
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb77_s22 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7667; r.1 = true ∧ (-11043371863132445013333367) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb77_s23 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7674; r.1 = true ∧ (-13271610685490644614452333) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb77_s24 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 7667 7674; r.1 = true ∧ (-18191322375302885398046674) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb77_s25 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7666; r.1 = true ∧ (-42506304923925975025832374) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 7666 7667 7674 (-11043371863132445013333367) (-13271610685490644614452333) (-18191322375302885398046674) (by decide +kernel) eb77_s22 eb77_s23 eb77_s24
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb77_s26 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7683; r.1 = true ∧ (-2269447324107899502952651) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb77_s27 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7690; r.1 = true ∧ (-525353335748235653197752) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb77_s28 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 7683 7690; r.1 = true ∧ (-1727704668805402188517894) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb77_s29 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7682; r.1 = true ∧ (-4522505328661537344668297) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 7682 7683 7690 (-2269447324107899502952651) (-525353335748235653197752) (-1727704668805402188517894) (by decide +kernel) eb77_s26 eb77_s27 eb77_s28
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb77_s30 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 7666 7682; r.1 = true ∧ (-20146556404363393216783126) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb77_s31 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 7665; r.1 = true ∧ (-67175366656950905587283797) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 7665 7666 7682 (-42506304923925975025832374) (-4522505328661537344668297) (-20146556404363393216783126) (by decide +kernel) eb77_s25 eb77_s29 eb77_s30
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb77_s32 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7699; r.1 = true ∧ (-7469053956354817250468) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb77_s33 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7715; r.1 = true ∧ (-31582644511866155892) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb77_s34 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 7699 7715; r.1 = true ∧ (-721042430481887798166) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb77_s35 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 7698; r.1 = true ∧ (-8221679031348571204526) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 7698 7699 7715 (-7469053956354817250468) (-31582644511866155892) (-721042430481887798166) (by decide +kernel) eb77_s32 eb77_s33 eb77_s34
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb77_s36 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 7665 7698; r.1 = true ∧ (-948023469637893374460518) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb77_s37 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 7664; r.1 = true ∧ (-68131611805620147532948841) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 7664 7665 7698 (-67175366656950905587283797) (-8221679031348571204526) (-948023469637893374460518) (by decide +kernel) eb77_s31 eb77_s35 eb77_s36
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb77_s38 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 7598 7664; r.1 = true ∧ (-240105448383504212905578908) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb77_s39 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 7597; r.1 = true ∧ (-833344981069374834286340381) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 7597 7598 7664 (-525107920880250473847812632) (-68131611805620147532948841) (-240105448383504212905578908) (by decide +kernel) eb77_s21 eb77_s37 eb77_s38
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb77_s40 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7734; r.1 = true ∧ (-32982430124663493298860) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb77_s41 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7751; r.1 = true ∧ (-537031914803996439335671) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb77_s42 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7758; r.1 = true ∧ (-10980087853430667754756247) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb77_s43 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 7751 7758; r.1 = true ∧ (-3653543668603409102992342) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb77_s44 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7750; r.1 = true ∧ (-15170663436838073297084260) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 7750 7751 7758 (-537031914803996439335671) (-10980087853430667754756247) (-3653543668603409102992342) (by decide +kernel) eb77_s41 eb77_s42 eb77_s43
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb77_s45 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 7734 7750; r.1 = true ∧ (-1002243131186998346192002) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb77_s46 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 7733; r.1 = true ∧ (-16205888998149735136575122) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 7733 7734 7750 (-32982430124663493298860) (-15170663436838073297084260) (-1002243131186998346192002) (by decide +kernel) eb77_s40 eb77_s44 eb77_s45
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb77_s47 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7768; r.1 = true ∧ (-9301727035584787059652750) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb77_s48 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7775; r.1 = true ∧ (-10446834923548260295522234) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb77_s49 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 7768 7775; r.1 = true ∧ (-14821800390580161158530250) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb77_s50 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7767; r.1 = true ∧ (-34570362349713208513705234) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 7767 7768 7775 (-9301727035584787059652750) (-10446834923548260295522234) (-14821800390580161158530250) (by decide +kernel) eb77_s47 eb77_s48 eb77_s49
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb77_s51 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7784; r.1 = true ∧ (-6968115028628646473003938) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb77_s52 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7791; r.1 = true ∧ (-3466508644842489811196118) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb77_s53 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 7784 7791; r.1 = true ∧ (-7461245024814906972258222) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb77_s54 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7783; r.1 = true ∧ (-17895868698286043256458278) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 7783 7784 7791 (-6968115028628646473003938) (-3466508644842489811196118) (-7461245024814906972258222) (by decide +kernel) eb77_s51 eb77_s52 eb77_s53
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb77_s55 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 7767 7783; r.1 = true ∧ (-35991159157254599769842392) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb77_s56 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 7766; r.1 = true ∧ (-88457390205253851540005904) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 7766 7767 7783 (-34570362349713208513705234) (-17895868698286043256458278) (-35991159157254599769842392) (by decide +kernel) eb77_s50 eb77_s54 eb77_s55
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb77_s57 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 7733 7766; r.1 = true ∧ (-53189893426680082946573602) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb77_s58 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 7732; r.1 = true ∧ (-157853172630083669623154628) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 7732 7733 7766 (-16205888998149735136575122) (-88457390205253851540005904) (-53189893426680082946573602) (by decide +kernel) eb77_s46 eb77_s56 eb77_s57
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb77_s59 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7802; r.1 = true ∧ (-134320802952845545298351) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb77_s60 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7809; r.1 = true ∧ (-5538558772893455573174) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb77_s61 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 7802 7809; r.1 = true ∧ (-43427434397510182844536) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb77_s62 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7801; r.1 = true ∧ (-183286796123249183716061) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 7801 7802 7809 (-134320802952845545298351) (-5538558772893455573174) (-43427434397510182844536) (by decide +kernel) eb77_s59 eb77_s60 eb77_s61
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb77_s63 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7817; r.1 = true ∧ (-106329624828542813054) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb77_s64 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 7801 7817; r.1 = true ∧ (-6671002569838686660580) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb77_s65 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 7800; r.1 = true ∧ (-190064128317916413189695) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 7800 7801 7817 (-183286796123249183716061) (-106329624828542813054) (-6671002569838686660580) (by decide +kernel) eb77_s62 eb77_s63 eb77_s64
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb77_s66 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7834; r.1 = true ∧ (-7924485887842453746) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb77_s67 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7850; r.1 = true ∧ (-4694807150670198445) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb77_s68 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 7834 7850; r.1 = true ∧ (-8364476318029485254) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb77_s69 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 7833; r.1 = true ∧ (-20983769356542137445) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 7833 7834 7850 (-7924485887842453746) (-4694807150670198445) (-8364476318029485254) (by decide +kernel) eb77_s66 eb77_s67 eb77_s68
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb77_s70 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 7800 7833; r.1 = true ∧ (-2899117503354937410920) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb77_s71 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 7799; r.1 = true ∧ (-192984229590627892738060) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 7799 7800 7833 (-190064128317916413189695) (-20983769356542137445) (-2899117503354937410920) (by decide +kernel) eb77_s65 eb77_s69 eb77_s70
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb77_s72 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 7732 7799; r.1 = true ∧ (-6897103632125312506602960) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb77_s73 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 7731; r.1 = true ∧ (-164943260491799610022495648) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 7731 7732 7799 (-157853172630083669623154628) (-192984229590627892738060) (-6897103632125312506602960) (by decide +kernel) eb77_s58 eb77_s71 eb77_s72
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb77_s74 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 7598 7731; r.1 = true ∧ (-301617444906328663180677234) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb77_s75 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 7664 7733; r.1 = true ∧ (-46094619627077603434154884) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb77_s76 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 7664 7766; r.1 = true ∧ (-91952716808827708015470598) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb77_s77 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 7664 7732; r.1 = true ∧ (-138047336435905311449625482) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 60 7664 7732 7733 7766 (-46094619627077603434154884) (-91952716808827708015470598) (by decide +kernel) eb77_s75 eb77_s76
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb77_s78 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 7664 7799; r.1 = true ∧ (-2862200969086110825869190) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb77_s79 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 7664 7731; r.1 = true ∧ (-140909537404991422275494672) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 61 7664 7731 7732 7799 (-138047336435905311449625482) (-2862200969086110825869190) (by decide +kernel) eb77_s77 eb77_s78
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb77_s80 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 7597 7731; r.1 = true ∧ (-442526982311320085456171906) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 62 7597 7731 7598 7664 (-301617444906328663180677234) (-140909537404991422275494672) (by decide +kernel) eb77_s74 eb77_s79
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
def energyBlock77Lo : Int := (-1440815223872494529765007935)
theorem energyBlock77_ok : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 64 7596; r.1 = true ∧ energyBlock77Lo ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 63 7596 7597 7731 (-833344981069374834286340381) (-164943260491799610022495648) (-442526982311320085456171906) (by decide +kernel) eb77_s39 eb77_s73 eb77_s80
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

private theorem eb64_s0 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6243; r.1 = true ∧ (-5442497293190718646353) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb64_s1 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6250; r.1 = true ∧ (-101101264775542086774986) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb64_s2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 6243 6250; r.1 = true ∧ (-38705137200326248097284) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb64_s3 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6242; r.1 = true ∧ (-145248899269059053518623) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 6242 6243 6250 (-5442497293190718646353) (-101101264775542086774986) (-38705137200326248097284) (by decide +kernel) eb64_s0 eb64_s1 eb64_s2
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb64_s4 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6259; r.1 = true ∧ (-929649770778590058520866) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb64_s5 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6266; r.1 = true ∧ (-4192972767333190249534719) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb64_s6 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 6259 6266; r.1 = true ∧ (-3131133419284055152987560) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb64_s7 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6258; r.1 = true ∧ (-8253755957395835461043145) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 6258 6259 6266 (-929649770778590058520866) (-4192972767333190249534719) (-3131133419284055152987560) (by decide +kernel) eb64_s4 eb64_s5 eb64_s6
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb64_s8 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 6242 6258; r.1 = true ∧ (-1674400169016006584529914) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb64_s9 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 6241; r.1 = true ∧ (-10073405025680901099091682) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 6241 6242 6258 (-145248899269059053518623) (-8253755957395835461043145) (-1674400169016006584529914) (by decide +kernel) eb64_s3 eb64_s7 eb64_s8
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb64_s10 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6276; r.1 = true ∧ (-18719231142058418878312561) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb64_s11 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6283; r.1 = true ∧ (-30651806397049637140022306) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb64_s12 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 6276 6283; r.1 = true ∧ (-36102787998723209115701328) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb64_s13 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6275; r.1 = true ∧ (-85473825537831265134036195) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 6275 6276 6283 (-18719231142058418878312561) (-30651806397049637140022306) (-36102787998723209115701328) (by decide +kernel) eb64_s10 eb64_s11 eb64_s12
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb64_s14 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6292; r.1 = true ∧ (-22262362232433811465810017) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb64_s15 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6299; r.1 = true ∧ (-4769251642189606394089767) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb64_s16 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 6292 6299; r.1 = true ∧ (-15753621594110179609226028) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb64_s17 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6291; r.1 = true ∧ (-42785235468733597469125812) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 6291 6292 6299 (-22262362232433811465810017) (-4769251642189606394089767) (-15753621594110179609226028) (by decide +kernel) eb64_s14 eb64_s15 eb64_s16
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb64_s18 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 6275 6291; r.1 = true ∧ (-88121443107435782490001658) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb64_s19 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 6274; r.1 = true ∧ (-216380504114000645093163665) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 6274 6275 6291 (-85473825537831265134036195) (-42785235468733597469125812) (-88121443107435782490001658) (by decide +kernel) eb64_s13 eb64_s17 eb64_s18
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb64_s20 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 6241 6274; r.1 = true ∧ (-65277571195747914535672460) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb64_s21 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 6240; r.1 = true ∧ (-291731480335429460727927807) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 6240 6241 6274 (-10073405025680901099091682) (-216380504114000645093163665) (-65277571195747914535672460) (by decide +kernel) eb64_s9 eb64_s19 eb64_s20
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb64_s22 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6310; r.1 = true ∧ (-640490937832951880021591) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb64_s23 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6317; r.1 = true ∧ (-149046350722387877874656) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb64_s24 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 6310 6317; r.1 = true ∧ (-507298052336414166858430) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb64_s25 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6309; r.1 = true ∧ (-1296835340891753924754677) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 6309 6310 6317 (-640490937832951880021591) (-149046350722387877874656) (-507298052336414166858430) (by decide +kernel) eb64_s22 eb64_s23 eb64_s24
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb64_s26 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6325; r.1 = true ∧ (-7263361634328421799685) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb64_s27 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 6309 6325; r.1 = true ∧ (-152120834118566433947708) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb64_s28 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 6308; r.1 = true ∧ (-1456219536644648780502070) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 6308 6309 6325 (-1296835340891753924754677) (-7263361634328421799685) (-152120834118566433947708) (by decide +kernel) eb64_s25 eb64_s26 eb64_s27
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb64_s29 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6342; r.1 = true ∧ (-38968708672775283170) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb64_s30 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6359; r.1 = true ∧ (-3628607979217854041591) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb64_s31 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6366; r.1 = true ∧ (-30078253524030546369153) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb64_s32 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 6359 6366; r.1 = true ∧ (-17707452681054170249294) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb64_s33 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6358; r.1 = true ∧ (-51414314184302570660038) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 6358 6359 6366 (-3628607979217854041591) (-30078253524030546369153) (-17707452681054170249294) (by decide +kernel) eb64_s30 eb64_s31 eb64_s32
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb64_s34 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 6342 6358; r.1 = true ∧ (-2409272176130451118904) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb64_s35 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 6341; r.1 = true ∧ (-53862555069105797062112) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 6341 6342 6358 (-38968708672775283170) (-51414314184302570660038) (-2409272176130451118904) (by decide +kernel) eb64_s29 eb64_s33 eb64_s34
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb64_s36 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 6308 6341; r.1 = true ∧ (-408135930432230523497904) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb64_s37 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 6307; r.1 = true ∧ (-1918218022145985101062086) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 6307 6308 6341 (-1456219536644648780502070) (-53862555069105797062112) (-408135930432230523497904) (by decide +kernel) eb64_s28 eb64_s35 eb64_s36
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb64_s38 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 6240 6307; r.1 = true ∧ (-31802339100027096952888560) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb64_s39 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 6239; r.1 = true ∧ (-325452037457602542781878453) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 6239 6240 6307 (-291731480335429460727927807) (-1918218022145985101062086) (-31802339100027096952888560) (by decide +kernel) eb64_s21 eb64_s37 eb64_s38
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb64_s40 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6377; r.1 = true ∧ (-24716834635105735982575) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb64_s41 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6393; r.1 = true ∧ (-28837828609633124573) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb64_s42 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 6377 6393; r.1 = true ∧ (-1420512196871187252526) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb64_s43 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 6376; r.1 = true ∧ (-26166184660586556359674) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 6376 6377 6393 (-24716834635105735982575) (-28837828609633124573) (-1420512196871187252526) (by decide +kernel) eb64_s40 eb64_s41 eb64_s42
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb64_s44 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6410; r.1 = true ∧ (-2035395157884934343610) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb64_s45 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6427; r.1 = true ∧ (-49296113609397669149777) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb64_s46 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6434; r.1 = true ∧ (-357812103457170842342655) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb64_s47 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 6427 6434; r.1 = true ∧ (-219291772731700186365926) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb64_s48 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6426; r.1 = true ∧ (-626399989798268697858358) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 6426 6427 6434 (-49296113609397669149777) (-357812103457170842342655) (-219291772731700186365926) (by decide +kernel) eb64_s45 eb64_s46 eb64_s47
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb64_s49 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 6410 6426; r.1 = true ∧ (-56215047726698630817204) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb64_s50 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 6409; r.1 = true ∧ (-684650432682852263019172) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 6409 6410 6426 (-2035395157884934343610) (-626399989798268697858358) (-56215047726698630817204) (by decide +kernel) eb64_s44 eb64_s48 eb64_s49
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb64_s51 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 6376 6409; r.1 = true ∧ (-193718263938379438687088) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb64_s52 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 6375; r.1 = true ∧ (-904534881281818258065934) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 6375 6376 6409 (-26166184660586556359674) (-684650432682852263019172) (-193718263938379438687088) (by decide +kernel) eb64_s43 eb64_s50 eb64_s51
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb64_s53 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6444; r.1 = true ∧ (-51064552214382018691960) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb64_s54 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6460; r.1 = true ∧ (-35114711540805172042) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb64_s55 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 6444 6460; r.1 = true ∧ (-2253945221940724428064) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb64_s56 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 6443; r.1 = true ∧ (-53353612147863548292066) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 6443 6444 6460 (-51064552214382018691960) (-35114711540805172042) (-2253945221940724428064) (by decide +kernel) eb64_s53 eb64_s54 eb64_s55
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb64_s57 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6477; r.1 = true ∧ (-31296925460200062549) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb64_s58 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6494; r.1 = true ∧ (-1167037373821522534455) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb64_s59 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6501; r.1 = true ∧ (-50587750585527633215496) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb64_s60 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 6494 6501; r.1 = true ∧ (-12781744568028003004234) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb64_s61 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6493; r.1 = true ∧ (-64536532527377158754185) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 6493 6494 6501 (-1167037373821522534455) (-50587750585527633215496) (-12781744568028003004234) (by decide +kernel) eb64_s58 eb64_s59 eb64_s60
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb64_s62 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 6477 6493; r.1 = true ∧ (-2361249074978979244118) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb64_s63 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 6476; r.1 = true ∧ (-66929078527816338060852) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 6476 6477 6493 (-31296925460200062549) (-64536532527377158754185) (-2361249074978979244118) (by decide +kernel) eb64_s57 eb64_s61 eb64_s62
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb64_s64 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 6443 6476; r.1 = true ∧ (-86318723949166944572482) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb64_s65 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 6442; r.1 = true ∧ (-206601414624846830925400) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 6442 6443 6476 (-53353612147863548292066) (-66929078527816338060852) (-86318723949166944572482) (by decide +kernel) eb64_s56 eb64_s63 eb64_s64
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb64_s66 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 6375 6442; r.1 = true ∧ (-709064467137831953258854) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb64_s67 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 6374; r.1 = true ∧ (-1820200763044497042250188) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 6374 6375 6442 (-904534881281818258065934) (-206601414624846830925400) (-709064467137831953258854) (by decide +kernel) eb64_s52 eb64_s65 eb64_s66
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb64_s68 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 6239 6374; r.1 = true ∧ (-31610041342140669071391474) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
def energyBlock64Lo : Int := (-358882279562787708895520115)
theorem energyBlock64_ok : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 64 6238; r.1 = true ∧ energyBlock64Lo ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 63 6238 6239 6374 (-325452037457602542781878453) (-1820200763044497042250188) (-31610041342140669071391474) (by decide +kernel) eb64_s39 eb64_s67 eb64_s68
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

private theorem eb75_s0 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 6512 7052; r.1 = true ∧ (-551568531792792972923901652) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb75_s1 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 6783 7053; r.1 = true ∧ (-1025735975985818224972569100) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb75_s2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 6918 7054; r.1 = true ∧ (-277736568501835068053455026) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb75_s3 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 6985 7054; r.1 = true ∧ (-281189365916026662261016384) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb75_s4 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 6917 7054; r.1 = true ∧ (-558925934417861730314471410) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 59 6917 7054 6918 6985 (-277736568501835068053455026) (-281189365916026662261016384) (by decide +kernel) eb75_s2 eb75_s3
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb75_s5 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 6917 7188; r.1 = true ∧ (-726216178214094817338364356) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb75_s6 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 6917 7053; r.1 = true ∧ (-1285142112631956547652835766) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 60 6917 7053 7054 7188 (-558925934417861730314471410) (-726216178214094817338364356) (by decide +kernel) eb75_s4 eb75_s5
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb75_s7 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 6782 7053; r.1 = true ∧ (-2310878088617774772625404866) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 61 6782 7053 6783 6917 (-1025735975985818224972569100) (-1285142112631956547652835766) (by decide +kernel) eb75_s1 eb75_s6
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb75_s8 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 6782 7323; r.1 = true ∧ (-290709666016265451624813732) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb75_s9 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 6782 7052; r.1 = true ∧ (-2601587754634040224250218598) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 62 6782 7052 7053 7323 (-2310878088617774772625404866) (-290709666016265451624813732) (by decide +kernel) eb75_s7 eb75_s8
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
def energyBlock75Lo : Int := (-3153156286426833197174120250)
theorem energyBlock75_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 6511 7052; r.1 = true ∧ energyBlock75Lo ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 63 6511 7052 6512 6782 (-551568531792792972923901652) (-2601587754634040224250218598) (by decide +kernel) eb75_s0 eb75_s9
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

def energyBlock68Lo : Int := 4657632156162025973734085198
theorem energyBlock68_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 5425 7594; r.1 = true ∧ energyBlock68Lo ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)

def energyBlock08Lo : Int := (-10142535594019884370645586706)
theorem energyBlock08_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 3 2171; r.1 = true ∧ energyBlock08Lo ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)

def energyBlock48Lo : Int := 8131529390689925455076328500
theorem energyBlock48_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 3255 6510; r.1 = true ∧ energyBlock48Lo ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)

def energyBlock23Lo : Int := 5903515334983693215341681014
theorem energyBlock23_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 1086 4341; r.1 = true ∧ energyBlock23Lo ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)

def energyBlock59Lo : Int := 10526610200309681704029839926
theorem energyBlock59_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 4341 7594; r.1 = true ∧ energyBlock59Lo ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)

def energyBlock24Lo : Int := 6453073801968100628927179974
theorem energyBlock24_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 1086 5425; r.1 = true ∧ energyBlock24Lo ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)

end Trace86.Cert

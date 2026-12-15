module

public import Trace86.Cert.Tree

@[expose] public section

namespace Trace86.Cert

open Trace86.Fmm

private theorem eb77_s0 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7601; r.1 = true ∧ (-12489094071134686993070266) ≤ r.2.1 := by decide +kernel
private theorem eb77_s1 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7608; r.1 = true ∧ (-12451775798651866943380929) ≤ r.2.1 := by decide +kernel
private theorem eb77_s2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 7601 7608; r.1 = true ∧ (-18806430337397109320895714) ≤ r.2.1 := by decide +kernel
private theorem eb77_s3 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7600; r.1 = true ∧ (-43747300207183663257346909) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 7600 7601 7608 (-12489094071134686993070266) (-12451775798651866943380929) (-18806430337397109320895714) (by decide +kernel) eb77_s0 eb77_s1 eb77_s2
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb77_s4 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7616; r.1 = true ∧ (-12351638563430726986108073) ≤ r.2.1 := by decide +kernel
private theorem eb77_s5 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7623; r.1 = true ∧ (-15119327270883261574722101) ≤ r.2.1 := by decide +kernel
private theorem eb77_s6 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 7616 7623; r.1 = true ∧ (-20532422484881809657488002) ≤ r.2.1 := by decide +kernel
private theorem eb77_s7 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7615; r.1 = true ∧ (-48003388319195798218318176) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 7615 7616 7623 (-12351638563430726986108073) (-15119327270883261574722101) (-20532422484881809657488002) (by decide +kernel) eb77_s4 eb77_s5 eb77_s6
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb77_s8 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 7600 7615; r.1 = true ∧ (-65794408435723743885545758) ≤ r.2.1 := by decide +kernel
private theorem eb77_s9 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 7599; r.1 = true ∧ (-157545096962103205361210843) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 7599 7600 7615 (-43747300207183663257346909) (-48003388319195798218318176) (-65794408435723743885545758) (by decide +kernel) eb77_s3 eb77_s7 eb77_s8
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb77_s10 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7633; r.1 = true ∧ (-12019343504751091850419053) ≤ r.2.1 := by decide +kernel
private theorem eb77_s11 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7640; r.1 = true ∧ (-14636733241626151626601101) ≤ r.2.1 := by decide +kernel
private theorem eb77_s12 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 7633 7640; r.1 = true ∧ (-19928567652781450902323372) ≤ r.2.1 := by decide +kernel
private theorem eb77_s13 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7632; r.1 = true ∧ (-46584644399158694379343526) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 7632 7633 7640 (-12019343504751091850419053) (-14636733241626151626601101) (-19928567652781450902323372) (by decide +kernel) eb77_s10 eb77_s11 eb77_s12
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb77_s14 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7649; r.1 = true ∧ (-11581608540379349785758928) ≤ r.2.1 := by decide +kernel
private theorem eb77_s15 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7656; r.1 = true ∧ (-14036014649514838104522919) ≤ r.2.1 := by decide +kernel
private theorem eb77_s16 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 7649 7656; r.1 = true ∧ (-19157002700837274354741838) ≤ r.2.1 := by decide +kernel
private theorem eb77_s17 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7648; r.1 = true ∧ (-44774625890731462245023685) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 7648 7649 7656 (-11581608540379349785758928) (-14036014649514838104522919) (-19157002700837274354741838) (by decide +kernel) eb77_s14 eb77_s15 eb77_s16
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb77_s18 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 7632 7648; r.1 = true ∧ (-65408334285131697352360412) ≤ r.2.1 := by decide +kernel
private theorem eb77_s19 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 7631; r.1 = true ∧ (-156767604575021853976727623) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 7631 7632 7648 (-46584644399158694379343526) (-44774625890731462245023685) (-65408334285131697352360412) (by decide +kernel) eb77_s13 eb77_s17 eb77_s18
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb77_s20 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 7599 7631; r.1 = true ∧ (-210795219343103399784260282) ≤ r.2.1 := by decide +kernel
private theorem eb77_s21 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 7598; r.1 = true ∧ (-525107920880228459122198748) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 7598 7599 7631 (-157545096962103205361210843) (-156767604575021853976727623) (-210795219343103399784260282) (by decide +kernel) eb77_s9 eb77_s19 eb77_s20
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb77_s22 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7667; r.1 = true ∧ (-11043371863132291656514811) ≤ r.2.1 := by decide +kernel
private theorem eb77_s23 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7674; r.1 = true ∧ (-13271610685490414579937951) ≤ r.2.1 := by decide +kernel
private theorem eb77_s24 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 7667 7674; r.1 = true ∧ (-18191322375301960364062370) ≤ r.2.1 := by decide +kernel
private theorem eb77_s25 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7666; r.1 = true ∧ (-42506304923924666600515132) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 7666 7667 7674 (-11043371863132291656514811) (-13271610685490414579937951) (-18191322375301960364062370) (by decide +kernel) eb77_s22 eb77_s23 eb77_s24
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb77_s26 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7683; r.1 = true ∧ (-2269447324107707581165931) ≤ r.2.1 := by decide +kernel
private theorem eb77_s27 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7690; r.1 = true ∧ (-525353335748074303729302) ≤ r.2.1 := by decide +kernel
private theorem eb77_s28 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 7683 7690; r.1 = true ∧ (-1727704668804716408049272) ≤ r.2.1 := by decide +kernel
private theorem eb77_s29 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7682; r.1 = true ∧ (-4522505328660498292944505) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 7682 7683 7690 (-2269447324107707581165931) (-525353335748074303729302) (-1727704668804716408049272) (by decide +kernel) eb77_s26 eb77_s27 eb77_s28
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb77_s30 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 7666 7682; r.1 = true ∧ (-20146556404360495681060770) ≤ r.2.1 := by decide +kernel
private theorem eb77_s31 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 7665; r.1 = true ∧ (-67175366656945660574520407) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 7665 7666 7682 (-42506304923924666600515132) (-4522505328660498292944505) (-20146556404360495681060770) (by decide +kernel) eb77_s25 eb77_s29 eb77_s30
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb77_s32 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7699; r.1 = true ∧ (-7469053955719031297280) ≤ r.2.1 := by decide +kernel
private theorem eb77_s33 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7715; r.1 = true ∧ (-31582644502423295604) ≤ r.2.1 := by decide +kernel
private theorem eb77_s34 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 7699 7715; r.1 = true ∧ (-721042430287743526394) ≤ r.2.1 := by decide +kernel
private theorem eb77_s35 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 7698; r.1 = true ∧ (-8221679030509198119278) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 7698 7699 7715 (-7469053955719031297280) (-31582644502423295604) (-721042430287743526394) (by decide +kernel) eb77_s32 eb77_s33 eb77_s34
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb77_s36 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 7665 7698; r.1 = true ∧ (-948023469630380313020792) ≤ r.2.1 := by decide +kernel
private theorem eb77_s37 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 7664; r.1 = true ∧ (-68131611805606550085660477) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 7664 7665 7698 (-67175366656945660574520407) (-8221679030509198119278) (-948023469630380313020792) (by decide +kernel) eb77_s31 eb77_s35 eb77_s36
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb77_s38 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 7598 7664; r.1 = true ∧ (-240105448383489893903598880) ≤ r.2.1 := by decide +kernel
private theorem eb77_s39 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 7597; r.1 = true ∧ (-833344981069324903111458105) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 7597 7598 7664 (-525107920880228459122198748) (-68131611805606550085660477) (-240105448383489893903598880) (by decide +kernel) eb77_s21 eb77_s37 eb77_s38
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb77_s40 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7734; r.1 = true ∧ (-32982430123551977497294) ≤ r.2.1 := by decide +kernel
private theorem eb77_s41 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7751; r.1 = true ∧ (-537031914803727841143195) ≤ r.2.1 := by decide +kernel
private theorem eb77_s42 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7758; r.1 = true ∧ (-10980087853430399394938989) ≤ r.2.1 := by decide +kernel
private theorem eb77_s43 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 7751 7758; r.1 = true ∧ (-3653543668602351713749006) ≤ r.2.1 := by decide +kernel
private theorem eb77_s44 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7750; r.1 = true ∧ (-15170663436836478949831190) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 7750 7751 7758 (-537031914803727841143195) (-10980087853430399394938989) (-3653543668602351713749006) (by decide +kernel) eb77_s41 eb77_s42 eb77_s43
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb77_s45 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 7734 7750; r.1 = true ∧ (-1002243131183919010013066) ≤ r.2.1 := by decide +kernel
private theorem eb77_s46 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 7733; r.1 = true ∧ (-16205888998143949937341550) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 7733 7734 7750 (-32982430123551977497294) (-15170663436836478949831190) (-1002243131183919010013066) (by decide +kernel) eb77_s40 eb77_s44 eb77_s45
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb77_s47 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7768; r.1 = true ∧ (-9301727035584633703179564) ≤ r.2.1 := by decide +kernel
private theorem eb77_s48 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7775; r.1 = true ∧ (-10446834923548106494533794) ≤ r.2.1 := by decide +kernel
private theorem eb77_s49 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 7768 7775; r.1 = true ∧ (-14821800390579236124127760) ≤ r.2.1 := by decide +kernel
private theorem eb77_s50 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7767; r.1 = true ∧ (-34570362349711976321841118) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 7767 7768 7775 (-9301727035584633703179564) (-10446834923548106494533794) (-14821800390579236124127760) (by decide +kernel) eb77_s47 eb77_s48 eb77_s49
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb77_s51 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7784; r.1 = true ∧ (-6968115028628493116862302) ≤ r.2.1 := by decide +kernel
private theorem eb77_s52 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7791; r.1 = true ∧ (-3466508644842221223997276) ≤ r.2.1 := by decide +kernel
private theorem eb77_s53 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 7784 7791; r.1 = true ∧ (-7461245024813982374877960) ≤ r.2.1 := by decide +kernel
private theorem eb77_s54 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7783; r.1 = true ∧ (-17895868698284696715737538) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 7783 7784 7791 (-6968115028628493116862302) (-3466508644842221223997276) (-7461245024813982374877960) (by decide +kernel) eb77_s51 eb77_s52 eb77_s53
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb77_s55 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 7767 7783; r.1 = true ∧ (-35991159157251293825542474) ≤ r.2.1 := by decide +kernel
private theorem eb77_s56 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 7766; r.1 = true ∧ (-88457390205247966863121130) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 7766 7767 7783 (-34570362349711976321841118) (-17895868698284696715737538) (-35991159157251293825542474) (by decide +kernel) eb77_s50 eb77_s54 eb77_s55
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb77_s57 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 7733 7766; r.1 = true ∧ (-53189893426674343260893906) ≤ r.2.1 := by decide +kernel
private theorem eb77_s58 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 7732; r.1 = true ∧ (-157853172630066260061356586) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 7732 7733 7766 (-16205888998143949937341550) (-88457390205247966863121130) (-53189893426674343260893906) (by decide +kernel) eb77_s46 eb77_s56 eb77_s57
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb77_s59 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7802; r.1 = true ∧ (-134320802952646290022527) ≤ r.2.1 := by decide +kernel
private theorem eb77_s60 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7809; r.1 = true ∧ (-5538558772697094635296) ≤ r.2.1 := by decide +kernel
private theorem eb77_s61 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 7802 7809; r.1 = true ∧ (-43427434396655137234340) ≤ r.2.1 := by decide +kernel
private theorem eb77_s62 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7801; r.1 = true ∧ (-183286796121998521892163) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 7801 7802 7809 (-134320802952646290022527) (-5538558772697094635296) (-43427434396655137234340) (by decide +kernel) eb77_s59 eb77_s60 eb77_s61
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb77_s63 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7817; r.1 = true ∧ (-106329624388966769276) ≤ r.2.1 := by decide +kernel
private theorem eb77_s64 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 7801 7817; r.1 = true ∧ (-6671002568476367445140) ≤ r.2.1 := by decide +kernel
private theorem eb77_s65 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 7800; r.1 = true ∧ (-190064128314863856106579) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 7800 7801 7817 (-183286796121998521892163) (-106329624388966769276) (-6671002568476367445140) (by decide +kernel) eb77_s62 eb77_s63 eb77_s64
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb77_s66 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7834; r.1 = true ∧ (-7924485880288518668) ≤ r.2.1 := by decide +kernel
private theorem eb77_s67 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7850; r.1 = true ∧ (-4694807145091709953) ≤ r.2.1 := by decide +kernel
private theorem eb77_s68 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 7834 7850; r.1 = true ∧ (-8364476234743905314) ≤ r.2.1 := by decide +kernel
private theorem eb77_s69 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 7833; r.1 = true ∧ (-20983769260124133935) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 7833 7834 7850 (-7924485880288518668) (-4694807145091709953) (-8364476234743905314) (by decide +kernel) eb77_s66 eb77_s67 eb77_s68
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb77_s70 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 7800 7833; r.1 = true ∧ (-2899117499324789394732) ≤ r.2.1 := by decide +kernel
private theorem eb77_s71 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 7799; r.1 = true ∧ (-192984229583448769635246) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 7799 7800 7833 (-190064128314863856106579) (-20983769260124133935) (-2899117499324789394732) (by decide +kernel) eb77_s65 eb77_s69 eb77_s70
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb77_s72 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 7732 7799; r.1 = true ∧ (-6897103632112881274315546) ≤ r.2.1 := by decide +kernel
private theorem eb77_s73 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 7731; r.1 = true ∧ (-164943260491762590105307378) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 7731 7732 7799 (-157853172630066260061356586) (-192984229583448769635246) (-6897103632112881274315546) (by decide +kernel) eb77_s58 eb77_s71 eb77_s72
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb77_s74 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 7598 7731; r.1 = true ∧ (-301617444906302273923346396) ≤ r.2.1 := by decide +kernel
private theorem eb77_s75 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 7664 7733; r.1 = true ∧ (-46094619627061144001294636) ≤ r.2.1 := by decide +kernel
private theorem eb77_s76 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 7664 7766; r.1 = true ∧ (-91952716808817930994628566) ≤ r.2.1 := by decide +kernel
private theorem eb77_s77 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 7664 7732; r.1 = true ∧ (-138047336435879074995923202) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 60 7664 7732 7733 7766 (-46094619627061144001294636) (-91952716808817930994628566) (by decide +kernel) eb77_s75 eb77_s76
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb77_s78 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 7664 7799; r.1 = true ∧ (-2862200969078442654945766) ≤ r.2.1 := by decide +kernel
private theorem eb77_s79 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 7664 7731; r.1 = true ∧ (-140909537404957517650868968) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 61 7664 7731 7732 7799 (-138047336435879074995923202) (-2862200969078442654945766) (by decide +kernel) eb77_s77 eb77_s78
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb77_s80 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 7597 7731; r.1 = true ∧ (-442526982311259791574215364) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 62 7597 7731 7598 7664 (-301617444906302273923346396) (-140909537404957517650868968) (by decide +kernel) eb77_s74 eb77_s79
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
def energyBlock77Lo : Int := (-1440815223872347284790980847)
theorem energyBlock77_ok : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 64 7596; r.1 = true ∧ energyBlock77Lo ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 63 7596 7597 7731 (-833344981069324903111458105) (-164943260491762590105307378) (-442526982311259791574215364) (by decide +kernel) eb77_s39 eb77_s73 eb77_s80
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

private theorem eb64_s0 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6243; r.1 = true ∧ (-5442497292960014606291) ≤ r.2.1 := by decide +kernel
private theorem eb64_s1 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6250; r.1 = true ∧ (-101101264775196597294706) ≤ r.2.1 := by decide +kernel
private theorem eb64_s2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 6243 6250; r.1 = true ∧ (-38705137199699814311044) ≤ r.2.1 := by decide +kernel
private theorem eb64_s3 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6242; r.1 = true ∧ (-145248899267856426212041) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 6242 6243 6250 (-5442497292960014606291) (-101101264775196597294706) (-38705137199699814311044) (by decide +kernel) eb64_s0 eb64_s1 eb64_s2
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb64_s4 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6259; r.1 = true ∧ (-929649770778512496006272) ≤ r.2.1 := by decide +kernel
private theorem eb64_s5 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6266; r.1 = true ∧ (-4192972767332959780018333) ≤ r.2.1 := by decide +kernel
private theorem eb64_s6 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 6259 6266; r.1 = true ∧ (-3131133419283119445339772) ≤ r.2.1 := by decide +kernel
private theorem eb64_s7 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6258; r.1 = true ∧ (-8253755957394591721364377) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 6258 6259 6266 (-929649770778512496006272) (-4192972767332959780018333) (-3131133419283119445339772) (by decide +kernel) eb64_s4 eb64_s5 eb64_s6
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb64_s8 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 6242 6258; r.1 = true ∧ (-1674400169013008041178448) ≤ r.2.1 := by decide +kernel
private theorem eb64_s9 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 6241; r.1 = true ∧ (-10073405025675456188754866) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 6241 6242 6258 (-145248899267856426212041) (-8253755957394591721364377) (-1674400169013008041178448) (by decide +kernel) eb64_s3 eb64_s7 eb64_s8
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb64_s10 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6276; r.1 = true ∧ (-18719231142058265297677825) ≤ r.2.1 := by decide +kernel
private theorem eb64_s11 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6283; r.1 = true ∧ (-30651806397049407102711526) ≤ r.2.1 := by decide +kernel
private theorem eb64_s12 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 6276 6283; r.1 = true ∧ (-36102787998722096847121652) ≤ r.2.1 := by decide +kernel
private theorem eb64_s13 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6275; r.1 = true ∧ (-85473825537829769247511003) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 6275 6276 6283 (-18719231142058265297677825) (-30651806397049407102711526) (-36102787998722096847121652) (by decide +kernel) eb64_s10 eb64_s11 eb64_s12
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb64_s14 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6292; r.1 = true ∧ (-22262362232433658114495133) ≤ r.2.1 := by decide +kernel
private theorem eb64_s15 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6299; r.1 = true ∧ (-4769251642189299464250995) ≤ r.2.1 := by decide +kernel
private theorem eb64_s16 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 6292 6299; r.1 = true ∧ (-15753621594109018062302996) ≤ r.2.1 := by decide +kernel
private theorem eb64_s17 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6291; r.1 = true ∧ (-42785235468731975641049124) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 6291 6292 6299 (-22262362232433658114495133) (-4769251642189299464250995) (-15753621594109018062302996) (by decide +kernel) eb64_s14 eb64_s15 eb64_s16
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb64_s18 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 6275 6291; r.1 = true ∧ (-88121443107432712930221602) ≤ r.2.1 := by decide +kernel
private theorem eb64_s19 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 6274; r.1 = true ∧ (-216380504113994457818781729) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 6274 6275 6291 (-85473825537829769247511003) (-42785235468731975641049124) (-88121443107432712930221602) (by decide +kernel) eb64_s13 eb64_s17 eb64_s18
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb64_s20 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 6241 6274; r.1 = true ∧ (-65277571195742377936906476) ≤ r.2.1 := by decide +kernel
private theorem eb64_s21 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 6240; r.1 = true ∧ (-291731480335412291944443071) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 6240 6241 6274 (-10073405025675456188754866) (-216380504113994457818781729) (-65277571195742377936906476) (by decide +kernel) eb64_s9 eb64_s19 eb64_s20
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb64_s22 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6310; r.1 = true ∧ (-640490937832759967957101) ≤ r.2.1 := by decide +kernel
private theorem eb64_s23 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6317; r.1 = true ∧ (-149046350722035269384644) ≤ r.2.1 := by decide +kernel
private theorem eb64_s24 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 6310 6317; r.1 = true ∧ (-507298052335586139674762) ≤ r.2.1 := by decide +kernel
private theorem eb64_s25 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6309; r.1 = true ∧ (-1296835340890381377016507) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 6309 6310 6317 (-640490937832759967957101) (-149046350722035269384644) (-507298052335586139674762) (by decide +kernel) eb64_s22 eb64_s23 eb64_s24
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb64_s26 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6325; r.1 = true ∧ (-7263361633333023283363) ≤ r.2.1 := by decide +kernel
private theorem eb64_s27 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 6309 6325; r.1 = true ∧ (-152120834115732822196436) ≤ r.2.1 := by decide +kernel
private theorem eb64_s28 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 6308; r.1 = true ∧ (-1456219536639447222496306) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 6308 6309 6325 (-1296835340890381377016507) (-7263361633333023283363) (-152120834115732822196436) (by decide +kernel) eb64_s25 eb64_s26 eb64_s27
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb64_s29 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6342; r.1 = true ∧ (-38968708662924963186) ≤ r.2.1 := by decide +kernel
private theorem eb64_s30 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6359; r.1 = true ∧ (-3628607979170443891337) ≤ r.2.1 := by decide +kernel
private theorem eb64_s31 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6366; r.1 = true ∧ (-30078253523948979390355) ≤ r.2.1 := by decide +kernel
private theorem eb64_s32 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 6359 6366; r.1 = true ∧ (-17707452680414944858812) ≤ r.2.1 := by decide +kernel
private theorem eb64_s33 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6358; r.1 = true ∧ (-51414314183534368140504) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 6358 6359 6366 (-3628607979170443891337) (-30078253523948979390355) (-17707452680414944858812) (by decide +kernel) eb64_s30 eb64_s31 eb64_s32
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb64_s34 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 6342 6358; r.1 = true ∧ (-2409272174612735090846) ≤ r.2.1 := by decide +kernel
private theorem eb64_s35 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 6341; r.1 = true ∧ (-53862555066810028194536) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 6341 6342 6358 (-38968708662924963186) (-51414314183534368140504) (-2409272174612735090846) (by decide +kernel) eb64_s29 eb64_s33 eb64_s34
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb64_s36 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 6308 6341; r.1 = true ∧ (-408135930426900065792666) ≤ r.2.1 := by decide +kernel
private theorem eb64_s37 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 6307; r.1 = true ∧ (-1918218022133157316483508) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 6307 6308 6341 (-1456219536639447222496306) (-53862555066810028194536) (-408135930426900065792666) (by decide +kernel) eb64_s28 eb64_s35 eb64_s36
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb64_s38 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 6240 6307; r.1 = true ∧ (-31802339100011700396609644) ≤ r.2.1 := by decide +kernel
private theorem eb64_s39 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 6239; r.1 = true ∧ (-325452037457557149657536223) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 6239 6240 6307 (-291731480335412291944443071) (-1918218022133157316483508) (-31802339100011700396609644) (by decide +kernel) eb64_s21 eb64_s37 eb64_s38
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb64_s40 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6377; r.1 = true ∧ (-24716834633771493340329) ≤ r.2.1 := by decide +kernel
private theorem eb64_s41 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6393; r.1 = true ∧ (-28837828600683195421) ≤ r.2.1 := by decide +kernel
private theorem eb64_s42 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 6377 6393; r.1 = true ∧ (-1420512195137244932626) ≤ r.2.1 := by decide +kernel
private theorem eb64_s43 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 6376; r.1 = true ∧ (-26166184657509421468376) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 6376 6377 6393 (-24716834633771493340329) (-28837828600683195421) (-1420512195137244932626) (by decide +kernel) eb64_s40 eb64_s41 eb64_s42
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb64_s44 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6410; r.1 = true ∧ (-2035395157812116975056) ≤ r.2.1 := by decide +kernel
private theorem eb64_s45 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6427; r.1 = true ∧ (-49296113609320102691609) ≤ r.2.1 := by decide +kernel
private theorem eb64_s46 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6434; r.1 = true ∧ (-357812103457051166633597) ≤ r.2.1 := by decide +kernel
private theorem eb64_s47 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 6427 6434; r.1 = true ∧ (-219291772731025296349772) ≤ r.2.1 := by decide +kernel
private theorem eb64_s48 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6426; r.1 = true ∧ (-626399989797396565674978) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 6426 6427 6434 (-49296113609320102691609) (-357812103457051166633597) (-219291772731025296349772) (by decide +kernel) eb64_s45 eb64_s46 eb64_s47
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb64_s49 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 6410 6426; r.1 = true ∧ (-56215047724939099931862) ≤ r.2.1 := by decide +kernel
private theorem eb64_s50 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 6409; r.1 = true ∧ (-684650432680147782581896) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 6409 6410 6426 (-2035395157812116975056) (-626399989797396565674978) (-56215047724939099931862) (by decide +kernel) eb64_s44 eb64_s48 eb64_s49
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb64_s51 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 6376 6409; r.1 = true ∧ (-193718263936591784756620) ≤ r.2.1 := by decide +kernel
private theorem eb64_s52 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 6375; r.1 = true ∧ (-904534881274248988806892) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 6375 6376 6409 (-26166184657509421468376) (-684650432680147782581896) (-193718263936591784756620) (by decide +kernel) eb64_s43 eb64_s50 eb64_s51
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb64_s53 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6444; r.1 = true ∧ (-51064552213023636949736) ≤ r.2.1 := by decide +kernel
private theorem eb64_s54 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6460; r.1 = true ∧ (-35114711531100399800) ≤ r.2.1 := by decide +kernel
private theorem eb64_s55 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 6444 6460; r.1 = true ∧ (-2253945220599890144988) ≤ r.2.1 := by decide +kernel
private theorem eb64_s56 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 6443; r.1 = true ∧ (-53353612145154627494524) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 6443 6444 6460 (-51064552213023636949736) (-35114711531100399800) (-2253945220599890144988) (by decide +kernel) eb64_s53 eb64_s54 eb64_s55
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb64_s57 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6477; r.1 = true ∧ (-31296925450315983717) ≤ r.2.1 := by decide +kernel
private theorem eb64_s58 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6494; r.1 = true ∧ (-1167037373768044419543) ≤ r.2.1 := by decide +kernel
private theorem eb64_s59 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6501; r.1 = true ∧ (-50587750585296708442404) ≤ r.2.1 := by decide +kernel
private theorem eb64_s60 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 6494 6501; r.1 = true ∧ (-12781744567620036892562) ≤ r.2.1 := by decide +kernel
private theorem eb64_s61 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6493; r.1 = true ∧ (-64536532526684789754509) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 6493 6494 6501 (-1167037373768044419543) (-50587750585296708442404) (-12781744567620036892562) (by decide +kernel) eb64_s58 eb64_s59 eb64_s60
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb64_s62 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 6477 6493; r.1 = true ∧ (-2361249073046144523790) ≤ r.2.1 := by decide +kernel
private theorem eb64_s63 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 6476; r.1 = true ∧ (-66929078525181250262016) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 6476 6477 6493 (-31296925450315983717) (-64536532526684789754509) (-2361249073046144523790) (by decide +kernel) eb64_s57 eb64_s61 eb64_s62
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb64_s64 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 6443 6476; r.1 = true ∧ (-86318723945698878534204) ≤ r.2.1 := by decide +kernel
private theorem eb64_s65 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 6442; r.1 = true ∧ (-206601414616034756290744) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 6442 6443 6476 (-53353612145154627494524) (-66929078525181250262016) (-86318723945698878534204) (by decide +kernel) eb64_s56 eb64_s63 eb64_s64
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb64_s66 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 6375 6442; r.1 = true ∧ (-709064467130239660194654) ≤ r.2.1 := by decide +kernel
private theorem eb64_s67 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 6374; r.1 = true ∧ (-1820200763020523405292290) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 6374 6375 6442 (-904534881274248988806892) (-206601414616034756290744) (-709064467130239660194654) (by decide +kernel) eb64_s52 eb64_s65 eb64_s66
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb64_s68 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 6239 6374; r.1 = true ∧ (-31610041342092585149925342) ≤ r.2.1 := by decide +kernel
def energyBlock64Lo : Int := (-358882279562670258212753855)
theorem energyBlock64_ok : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 64 6238; r.1 = true ∧ energyBlock64Lo ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 63 6238 6239 6374 (-325452037457557149657536223) (-1820200763020523405292290) (-31610041342092585149925342) (by decide +kernel) eb64_s39 eb64_s67 eb64_s68
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

private theorem eb75_s0 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 6512 7052; r.1 = true ∧ (-551568531792725828662373208) ≤ r.2.1 := by decide +kernel
private theorem eb75_s1 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 6783 7053; r.1 = true ∧ (-1025735975985770633721121770) ≤ r.2.1 := by decide +kernel
private theorem eb75_s2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 6918 7054; r.1 = true ∧ (-277736568501821097068253824) ≤ r.2.1 := by decide +kernel
private theorem eb75_s3 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 6985 7054; r.1 = true ∧ (-281189365915996572789948266) ≤ r.2.1 := by decide +kernel
private theorem eb75_s4 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 6917 7054; r.1 = true ∧ (-558925934417817669858202090) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 59 6917 7054 6918 6985 (-277736568501821097068253824) (-281189365915996572789948266) (by decide +kernel) eb75_s2 eb75_s3
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb75_s5 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 6917 7188; r.1 = true ∧ (-726216178214061316808294356) ≤ r.2.1 := by decide +kernel
private theorem eb75_s6 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 6917 7053; r.1 = true ∧ (-1285142112631878986666496446) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 60 6917 7053 7054 7188 (-558925934417817669858202090) (-726216178214061316808294356) (by decide +kernel) eb75_s4 eb75_s5
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb75_s7 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 6782 7053; r.1 = true ∧ (-2310878088617649620387618216) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 61 6782 7053 6783 6917 (-1025735975985770633721121770) (-1285142112631878986666496446) (by decide +kernel) eb75_s1 eb75_s6
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb75_s8 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 6782 7323; r.1 = true ∧ (-290709666016211236677127302) ≤ r.2.1 := by decide +kernel
private theorem eb75_s9 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 6782 7052; r.1 = true ∧ (-2601587754633860857064745518) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 62 6782 7052 7053 7323 (-2310878088617649620387618216) (-290709666016211236677127302) (by decide +kernel) eb75_s7 eb75_s8
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
def energyBlock75Lo : Int := (-3153156286426586685727118726)
theorem energyBlock75_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 6511 7052; r.1 = true ∧ energyBlock75Lo ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 63 6511 7052 6512 6782 (-551568531792725828662373208) (-2601587754633860857064745518) (by decide +kernel) eb75_s0 eb75_s9
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

def energyBlock68Lo : Int := 4657632156162254222481577612
theorem energyBlock68_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 5425 7594; r.1 = true ∧ energyBlock68Lo ≤ r.2.1 := by decide +kernel

def energyBlock08Lo : Int := (-10142535594019635340478791616)
theorem energyBlock08_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 3 2171; r.1 = true ∧ energyBlock08Lo ≤ r.2.1 := by decide +kernel

def energyBlock48Lo : Int := 8131529390690112256687734086
theorem energyBlock48_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 3255 6510; r.1 = true ∧ energyBlock48Lo ≤ r.2.1 := by decide +kernel

def energyBlock23Lo : Int := 5903515334983817864794165526
theorem energyBlock23_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 1086 4341; r.1 = true ∧ energyBlock23Lo ≤ r.2.1 := by decide +kernel

def energyBlock59Lo : Int := 10526610200309806354016467830
theorem energyBlock59_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 4341 7594; r.1 = true ∧ energyBlock59Lo ≤ r.2.1 := by decide +kernel

def energyBlock24Lo : Int := 6453073801968183754606935954
theorem energyBlock24_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 1086 5425; r.1 = true ∧ energyBlock24Lo ≤ r.2.1 := by decide +kernel

end Trace86.Cert

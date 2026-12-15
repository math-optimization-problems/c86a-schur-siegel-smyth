module

public import Trace86.Cert.Tree

@[expose] public section

namespace Trace86.Cert

open Trace86.Fmm

private theorem eb40_s0 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3531; r.1 = true ∧ (-48311016015948165056331) ≤ r.2.1 := by decide +kernel
private theorem eb40_s1 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3547; r.1 = true ∧ (-799175173760142607908485) ≤ r.2.1 := by decide +kernel
private theorem eb40_s2 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3554; r.1 = true ∧ (-5169021347186717051160458) ≤ r.2.1 := by decide +kernel
private theorem eb40_s3 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 3547 3554; r.1 = true ∧ (-3266883078468902235449898) ≤ r.2.1 := by decide +kernel
private theorem eb40_s4 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3546; r.1 = true ∧ (-9235079599415761894518841) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 3546 3547 3554 (-799175173760142607908485) (-5169021347186717051160458) (-3266883078468902235449898) (by decide +kernel) eb40_s1 eb40_s2 eb40_s3
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb40_s5 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 3531 3546; r.1 = true ∧ (-1021255422589325002439266) ≤ r.2.1 := by decide +kernel
private theorem eb40_s6 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 3530; r.1 = true ∧ (-10304646038021035062014438) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 3530 3531 3546 (-48311016015948165056331) (-9235079599415761894518841) (-1021255422589325002439266) (by decide +kernel) eb40_s0 eb40_s4 eb40_s5
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb40_s7 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3564; r.1 = true ∧ (-7183783245979869981774465) ≤ r.2.1 := by decide +kernel
private theorem eb40_s8 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3571; r.1 = true ∧ (-3744469857329097474755685) ≤ r.2.1 := by decide +kernel
private theorem eb40_s9 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 3564 3571; r.1 = true ∧ (-8298327026478699419145338) ≤ r.2.1 := by decide +kernel
private theorem eb40_s10 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3563; r.1 = true ∧ (-19226580129787666875675488) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 3563 3564 3571 (-7183783245979869981774465) (-3744469857329097474755685) (-8298327026478699419145338) (by decide +kernel) eb40_s7 eb40_s8 eb40_s9
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb40_s11 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3580; r.1 = true ∧ (-461710626246115396557614) ≤ r.2.1 := by decide +kernel
private theorem eb40_s12 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3587; r.1 = true ∧ (-19528698025215115355129) ≤ r.2.1 := by decide +kernel
private theorem eb40_s13 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 3580 3587; r.1 = true ∧ (-156755649287514289948648) ≤ r.2.1 := by decide +kernel
private theorem eb40_s14 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3579; r.1 = true ∧ (-637994973558844801861391) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 3579 3580 3587 (-461710626246115396557614) (-19528698025215115355129) (-156755649287514289948648) (by decide +kernel) eb40_s11 eb40_s12 eb40_s13
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb40_s15 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 3563 3579; r.1 = true ∧ (-5417582872542520326074356) ≤ r.2.1 := by decide +kernel
private theorem eb40_s16 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 3562; r.1 = true ∧ (-25282157975889032003611235) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 3562 3563 3579 (-19226580129787666875675488) (-637994973558844801861391) (-5417582872542520326074356) (by decide +kernel) eb40_s10 eb40_s14 eb40_s15
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb40_s17 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 3530 3562; r.1 = true ∧ (-25162642652211476374336000) ≤ r.2.1 := by decide +kernel
private theorem eb40_s18 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 3529; r.1 = true ∧ (-60749446666121543439961673) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 3529 3530 3562 (-10304646038021035062014438) (-25282157975889032003611235) (-25162642652211476374336000) (by decide +kernel) eb40_s6 eb40_s16 eb40_s17
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb40_s19 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3597; r.1 = true ∧ (-434618972258855187768) ≤ r.2.1 := by decide +kernel
private theorem eb40_s20 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3613; r.1 = true ∧ (-76641190101448072162) ≤ r.2.1 := by decide +kernel
private theorem eb40_s21 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 3597 3613; r.1 = true ∧ (-262519272041368230422) ≤ r.2.1 := by decide +kernel
private theorem eb40_s22 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 3596; r.1 = true ∧ (-773779434401671490352) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 3596 3597 3613 (-434618972258855187768) (-76641190101448072162) (-262519272041368230422) (by decide +kernel) eb40_s19 eb40_s20 eb40_s21
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb40_s23 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3631; r.1 = true ∧ (-2896265334051737595121) ≤ r.2.1 := by decide +kernel
private theorem eb40_s24 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3638; r.1 = true ∧ (-42685043661971852763631) ≤ r.2.1 := by decide +kernel
private theorem eb40_s25 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 3631 3638; r.1 = true ∧ (-18885404644030625902316) ≤ r.2.1 := by decide +kernel
private theorem eb40_s26 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3630; r.1 = true ∧ (-64466713640054216261068) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 3630 3631 3638 (-2896265334051737595121) (-42685043661971852763631) (-18885404644030625902316) (by decide +kernel) eb40_s23 eb40_s24 eb40_s25
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb40_s27 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3647; r.1 = true ∧ (-529723466241403960674697) ≤ r.2.1 := by decide +kernel
private theorem eb40_s28 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3654; r.1 = true ∧ (-6188351062672701516885810) ≤ r.2.1 := by decide +kernel
private theorem eb40_s29 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 3647 3654; r.1 = true ∧ (-2892460049223672903407034) ≤ r.2.1 := by decide +kernel
private theorem eb40_s30 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3646; r.1 = true ∧ (-9610534578137778380967541) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 3646 3647 3654 (-529723466241403960674697) (-6188351062672701516885810) (-2892460049223672903407034) (by decide +kernel) eb40_s27 eb40_s28 eb40_s29
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb40_s31 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 3630 3646; r.1 = true ∧ (-1208076110300402717775750) ≤ r.2.1 := by decide +kernel
private theorem eb40_s32 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 3629; r.1 = true ∧ (-10883077402078235315004359) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 3629 3630 3646 (-64466713640054216261068) (-9610534578137778380967541) (-1208076110300402717775750) (by decide +kernel) eb40_s26 eb40_s30 eb40_s31
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb40_s33 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 3596 3629; r.1 = true ∧ (-135285382426805898908032) ≤ r.2.1 := by decide +kernel
private theorem eb40_s34 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 3595; r.1 = true ∧ (-11019136563939442885402743) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 3595 3596 3629 (-773779434401671490352) (-10883077402078235315004359) (-135285382426805898908032) (by decide +kernel) eb40_s22 eb40_s32 eb40_s33
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb40_s35 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 3529 3595; r.1 = true ∧ (-38507055782654975484794784) ≤ r.2.1 := by decide +kernel
private theorem eb40_s36 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 3528; r.1 = true ∧ (-110275639012715961810159200) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 3528 3529 3595 (-60749446666121543439961673) (-11019136563939442885402743) (-38507055782654975484794784) (by decide +kernel) eb40_s18 eb40_s34 eb40_s35
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb40_s37 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3666; r.1 = true ∧ (-27889815943317079309895131) ≤ r.2.1 := by decide +kernel
private theorem eb40_s38 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3673; r.1 = true ∧ (-84819230002209992216194910) ≤ r.2.1 := by decide +kernel
private theorem eb40_s39 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 3666 3673; r.1 = true ∧ (-73584649346057721950877510) ≤ r.2.1 := by decide +kernel
private theorem eb40_s40 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3665; r.1 = true ∧ (-186293695291584793476967551) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 3665 3666 3673 (-27889815943317079309895131) (-84819230002209992216194910) (-73584649346057721950877510) (by decide +kernel) eb40_s37 eb40_s38 eb40_s39
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb40_s41 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3682; r.1 = true ∧ (-15381979130411492640632956) ≤ r.2.1 := by decide +kernel
private theorem eb40_s42 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3689; r.1 = true ∧ (-5467812845742592736380666) ≤ r.2.1 := by decide +kernel
private theorem eb40_s43 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 3682 3689; r.1 = true ∧ (-14503063607500326943101230) ≤ r.2.1 := by decide +kernel
private theorem eb40_s44 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3681; r.1 = true ∧ (-35352855583654412320114852) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 3681 3682 3689 (-15381979130411492640632956) (-5467812845742592736380666) (-14503063607500326943101230) (by decide +kernel) eb40_s41 eb40_s42 eb40_s43
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb40_s45 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 3665 3681; r.1 = true ∧ (-119859449339005689679175014) ≤ r.2.1 := by decide +kernel
private theorem eb40_s46 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 3664; r.1 = true ∧ (-341506000214244895476257417) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 3664 3665 3681 (-186293695291584793476967551) (-35352855583654412320114852) (-119859449339005689679175014) (by decide +kernel) eb40_s40 eb40_s44 eb40_s45
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb40_s47 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3699; r.1 = true ∧ (-838274155583209869221070) ≤ r.2.1 := by decide +kernel
private theorem eb40_s48 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3706; r.1 = true ∧ (-62143109392028783609395) ≤ r.2.1 := by decide +kernel
private theorem eb40_s49 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 3699 3706; r.1 = true ∧ (-376694624932722312095678) ≤ r.2.1 := by decide +kernel
private theorem eb40_s50 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3698; r.1 = true ∧ (-1277111889907960964926143) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 3698 3699 3706 (-838274155583209869221070) (-62143109392028783609395) (-376694624932722312095678) (by decide +kernel) eb40_s47 eb40_s48 eb40_s49
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb40_s51 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3714; r.1 = true ∧ (-373190762315806497300) ≤ r.2.1 := by decide +kernel
private theorem eb40_s52 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 3698 3714; r.1 = true ∧ (-33632378053263064597440) ≤ r.2.1 := by decide +kernel
private theorem eb40_s53 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 3697; r.1 = true ∧ (-1311117458723539836020883) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 3697 3698 3714 (-1277111889907960964926143) (-373190762315806497300) (-33632378053263064597440) (by decide +kernel) eb40_s50 eb40_s51 eb40_s52
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb40_s54 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 3664 3697; r.1 = true ∧ (-28919831190596555641950104) ≤ r.2.1 := by decide +kernel
private theorem eb40_s55 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 3663; r.1 = true ∧ (-371736948863564990954228404) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 3663 3664 3697 (-341506000214244895476257417) (-1311117458723539836020883) (-28919831190596555641950104) (by decide +kernel) eb40_s46 eb40_s53 eb40_s54
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb40_s56 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3732; r.1 = true ∧ (-62115488926456002344) ≤ r.2.1 := by decide +kernel
private theorem eb40_s57 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3749; r.1 = true ∧ (-3110248027883520984104) ≤ r.2.1 := by decide +kernel
private theorem eb40_s58 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3756; r.1 = true ∧ (-33161428509021373373631) ≤ r.2.1 := by decide +kernel
private theorem eb40_s59 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 3749 3756; r.1 = true ∧ (-17349083685732510270730) ≤ r.2.1 := by decide +kernel
private theorem eb40_s60 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3748; r.1 = true ∧ (-53620760222637404628465) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 3748 3749 3756 (-3110248027883520984104) (-33161428509021373373631) (-17349083685732510270730) (by decide +kernel) eb40_s57 eb40_s58 eb40_s59
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb40_s61 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 3732 3748; r.1 = true ∧ (-3129977605218137500856) ≤ r.2.1 := by decide +kernel
private theorem eb40_s62 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 3731; r.1 = true ∧ (-56812853316781998131665) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 3731 3732 3748 (-62115488926456002344) (-53620760222637404628465) (-3129977605218137500856) (by decide +kernel) eb40_s56 eb40_s60 eb40_s61
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb40_s63 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3766; r.1 = true ∧ (-296737548033980427351952) ≤ r.2.1 := by decide +kernel
private theorem eb40_s64 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3773; r.1 = true ∧ (-5484583875948755935082161) ≤ r.2.1 := by decide +kernel
private theorem eb40_s65 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 3766 3773; r.1 = true ∧ (-2036926730385802603677078) ≤ r.2.1 := by decide +kernel
private theorem eb40_s66 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3765; r.1 = true ∧ (-7818248154368538966111191) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 3765 3766 3773 (-296737548033980427351952) (-5484583875948755935082161) (-2036926730385802603677078) (by decide +kernel) eb40_s63 eb40_s64 eb40_s65
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb40_s67 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3782; r.1 = true ∧ (-19965994073487972937085334) ≤ r.2.1 := by decide +kernel
private theorem eb40_s68 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3789; r.1 = true ∧ (-24135401034081090937715435) ≤ r.2.1 := by decide +kernel
private theorem eb40_s69 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 3782 3789; r.1 = true ∧ (-34209198538580607515895890) ≤ r.2.1 := by decide +kernel
private theorem eb40_s70 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3781; r.1 = true ∧ (-78310593646149671390696659) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 3781 3782 3789 (-19965994073487972937085334) (-24135401034081090937715435) (-34209198538580607515895890) (by decide +kernel) eb40_s67 eb40_s68 eb40_s69
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb40_s71 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 3765 3781; r.1 = true ∧ (-37485989166293282984810188) ≤ r.2.1 := by decide +kernel
private theorem eb40_s72 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 3764; r.1 = true ∧ (-123614830966811493341618038) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 3764 3765 3781 (-7818248154368538966111191) (-78310593646149671390696659) (-37485989166293282984810188) (by decide +kernel) eb40_s66 eb40_s70 eb40_s71
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb40_s73 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 3731 3764; r.1 = true ∧ (-3611881383391820120792978) ≤ r.2.1 := by decide +kernel
private theorem eb40_s74 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 3730; r.1 = true ∧ (-127283525203520095460542681) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 3730 3731 3764 (-56812853316781998131665) (-123614830966811493341618038) (-3611881383391820120792978) (by decide +kernel) eb40_s62 eb40_s72 eb40_s73
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb40_s75 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 3664 3730; r.1 = true ∧ (-290721716403719467919267552) ≤ r.2.1 := by decide +kernel
private theorem eb40_s76 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 3697 3730; r.1 = true ∧ (-18219870751534710351844396) ≤ r.2.1 := by decide +kernel
private theorem eb40_s77 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 3663 3730; r.1 = true ∧ (-308941587155254178271111948) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 61 3663 3730 3664 3697 (-290721716403719467919267552) (-18219870751534710351844396) (by decide +kernel) eb40_s75 eb40_s76
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb40_s78 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 3662; r.1 = true ∧ (-807962061222339264685883033) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 3662 3663 3730 (-371736948863564990954228404) (-127283525203520095460542681) (-308941587155254178271111948) (by decide +kernel) eb40_s55 eb40_s74 eb40_s77
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb40_s79 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 3528 3662; r.1 = true ∧ (-412895866118140813175076744) ≤ r.2.1 := by decide +kernel
def energyBlock40Lo : Int := (-1331133566353196039671118977)
theorem energyBlock40_ok : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 64 3527; r.1 = true ∧ energyBlock40Lo ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 63 3527 3528 3662 (-110275639012715961810159200) (-807962061222339264685883033) (-412895866118140813175076744) (by decide +kernel) eb40_s36 eb40_s78 eb40_s79
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

private theorem eb63_s0 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5972; r.1 = true ∧ (-5314277148161052863) ≤ r.2.1 := by decide +kernel
private theorem eb63_s1 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5987; r.1 = true ∧ (-185647146528675941407) ≤ r.2.1 := by decide +kernel
private theorem eb63_s2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 5972 5987; r.1 = true ∧ (-48642080248321906854) ≤ r.2.1 := by decide +kernel
private theorem eb63_s3 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 5971; r.1 = true ∧ (-239603503925158901124) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 5971 5972 5987 (-5314277148161052863) (-185647146528675941407) (-48642080248321906854) (by decide +kernel) eb63_s0 eb63_s1 eb63_s2
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb63_s4 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6005; r.1 = true ∧ (-4367221607660162521732) ≤ r.2.1 := by decide +kernel
private theorem eb63_s5 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6012; r.1 = true ∧ (-368637232746314875646238) ≤ r.2.1 := by decide +kernel
private theorem eb63_s6 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 6005 6012; r.1 = true ∧ (-61678449584766576791174) ≤ r.2.1 := by decide +kernel
private theorem eb63_s7 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6004; r.1 = true ∧ (-434682903938741614959144) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 6004 6005 6012 (-4367221607660162521732) (-368637232746314875646238) (-61678449584766576791174) (by decide +kernel) eb63_s4 eb63_s5 eb63_s6
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb63_s8 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6021; r.1 = true ∧ (-2707970757135917948922615) ≤ r.2.1 := by decide +kernel
private theorem eb63_s9 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6028; r.1 = true ∧ (-9313348236676532387556294) ≤ r.2.1 := by decide +kernel
private theorem eb63_s10 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 6021 6028; r.1 = true ∧ (-7631721143057333124567790) ≤ r.2.1 := by decide +kernel
private theorem eb63_s11 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6020; r.1 = true ∧ (-19653040136869783461046699) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 6020 6021 6028 (-2707970757135917948922615) (-9313348236676532387556294) (-7631721143057333124567790) (by decide +kernel) eb63_s8 eb63_s9 eb63_s10
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb63_s12 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 6004 6020; r.1 = true ∧ (-4228946596478414379719352) ≤ r.2.1 := by decide +kernel
private theorem eb63_s13 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 6003; r.1 = true ∧ (-24316669637286939455725195) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 6003 6004 6020 (-434682903938741614959144) (-19653040136869783461046699) (-4228946596478414379719352) (by decide +kernel) eb63_s7 eb63_s11 eb63_s12
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb63_s14 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 5971 6003; r.1 = true ∧ (-98856452877515754913658) ≤ r.2.1 := by decide +kernel
private theorem eb63_s15 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 5970; r.1 = true ∧ (-24415765693668380369539977) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 5970 5971 6003 (-239603503925158901124) (-24316669637286939455725195) (-98856452877515754913658) (by decide +kernel) eb63_s3 eb63_s13 eb63_s14
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb63_s16 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6039; r.1 = true ∧ (-2272153041572471027797764) ≤ r.2.1 := by decide +kernel
private theorem eb63_s17 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6046; r.1 = true ∧ (-160917000722829442599274) ≤ r.2.1 := by decide +kernel
private theorem eb63_s18 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 6039 6046; r.1 = true ∧ (-952641960798967944731972) ≤ r.2.1 := by decide +kernel
private theorem eb63_s19 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6038; r.1 = true ∧ (-3385712003094268415129010) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 6038 6039 6046 (-2272153041572471027797764) (-160917000722829442599274) (-952641960798967944731972) (by decide +kernel) eb63_s16 eb63_s17 eb63_s18
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb63_s20 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6054; r.1 = true ∧ (-1510864186424252529758) ≤ r.2.1 := by decide +kernel
private theorem eb63_s21 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 6038 6054; r.1 = true ∧ (-103552975150379530682422) ≤ r.2.1 := by decide +kernel
private theorem eb63_s22 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 6037; r.1 = true ∧ (-3490775842431072198341190) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 6037 6038 6054 (-3385712003094268415129010) (-1510864186424252529758) (-103552975150379530682422) (by decide +kernel) eb63_s19 eb63_s20 eb63_s21
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb63_s23 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6071; r.1 = true ∧ (-12404872785431277864) ≤ r.2.1 := by decide +kernel
private theorem eb63_s24 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6087; r.1 = true ∧ (-16357210422393374242) ≤ r.2.1 := by decide +kernel
private theorem eb63_s25 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 6071 6087; r.1 = true ∧ (-20800337208528114660) ≤ r.2.1 := by decide +kernel
private theorem eb63_s26 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 6070; r.1 = true ∧ (-49562420416352766766) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 6070 6071 6087 (-12404872785431277864) (-16357210422393374242) (-20800337208528114660) (by decide +kernel) eb63_s23 eb63_s24 eb63_s25
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb63_s27 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 6037 6070; r.1 = true ∧ (-19658596938538642699534) ≤ r.2.1 := by decide +kernel
private theorem eb63_s28 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 6036; r.1 = true ∧ (-3510484001790027193807490) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 6036 6037 6070 (-3490775842431072198341190) (-49562420416352766766) (-19658596938538642699534) (by decide +kernel) eb63_s22 eb63_s26 eb63_s27
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb63_s29 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 5970 6036; r.1 = true ∧ (-13841221718691607448813610) ≤ r.2.1 := by decide +kernel
private theorem eb63_s30 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 5969; r.1 = true ∧ (-41767471414150015012161077) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 5969 5970 6036 (-24415765693668380369539977) (-3510484001790027193807490) (-13841221718691607448813610) (by decide +kernel) eb63_s15 eb63_s28 eb63_s29
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb63_s31 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6107; r.1 = true ∧ (-678179257426078143415) ≤ r.2.1 := by decide +kernel
private theorem eb63_s32 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6114; r.1 = true ∧ (-31904720733053906056061) ≤ r.2.1 := by decide +kernel
private theorem eb63_s33 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 6107 6114; r.1 = true ∧ (-7656053320525935238238) ≤ r.2.1 := by decide +kernel
private theorem eb63_s34 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6106; r.1 = true ∧ (-40238953311005919437714) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 6106 6107 6114 (-678179257426078143415) (-31904720733053906056061) (-7656053320525935238238) (by decide +kernel) eb63_s31 eb63_s32 eb63_s33
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb63_s35 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6123; r.1 = true ∧ (-761541877796026079732899) ≤ r.2.1 := by decide +kernel
private theorem eb63_s36 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6130; r.1 = true ∧ (-5484835028033419475906694) ≤ r.2.1 := by decide +kernel
private theorem eb63_s37 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 6123 6130; r.1 = true ∧ (-3194574306586998887575840) ≤ r.2.1 := by decide +kernel
private theorem eb63_s38 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6122; r.1 = true ∧ (-9440951212416444443215433) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 6122 6123 6130 (-761541877796026079732899) (-5484835028033419475906694) (-3194574306586998887575840) (by decide +kernel) eb63_s35 eb63_s36 eb63_s37
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb63_s39 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 6106 6122; r.1 = true ∧ (-909387346697265269537028) ≤ r.2.1 := by decide +kernel
private theorem eb63_s40 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 6105; r.1 = true ∧ (-10390577512424715632190175) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 6105 6106 6122 (-40238953311005919437714) (-9440951212416444443215433) (-909387346697265269537028) (by decide +kernel) eb63_s34 eb63_s38 eb63_s39
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb63_s41 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6140; r.1 = true ∧ (-14456609360052265694166185) ≤ r.2.1 := by decide +kernel
private theorem eb63_s42 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6147; r.1 = true ∧ (-25342542757532784404998182) ≤ r.2.1 := by decide +kernel
private theorem eb63_s43 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 6140 6147; r.1 = true ∧ (-28843060572263679652706462) ≤ r.2.1 := by decide +kernel
private theorem eb63_s44 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6139; r.1 = true ∧ (-68642212689848729751870829) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 6139 6140 6147 (-14456609360052265694166185) (-25342542757532784404998182) (-28843060572263679652706462) (by decide +kernel) eb63_s41 eb63_s42 eb63_s43
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb63_s45 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6156; r.1 = true ∧ (-21638763687275817493785892) ≤ r.2.1 := by decide +kernel
private theorem eb63_s46 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6163; r.1 = true ∧ (-8617263124350252204174573) ≤ r.2.1 := by decide +kernel
private theorem eb63_s47 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 6156 6163; r.1 = true ∧ (-20812090612396315358864894) ≤ r.2.1 := by decide +kernel
private theorem eb63_s48 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6155; r.1 = true ∧ (-51068117424022385056825359) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 6155 6156 6163 (-21638763687275817493785892) (-8617263124350252204174573) (-20812090612396315358864894) (by decide +kernel) eb63_s45 eb63_s46 eb63_s47
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb63_s49 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 6139 6155; r.1 = true ∧ (-86082569471266922488684726) ≤ r.2.1 := by decide +kernel
private theorem eb63_s50 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 6138; r.1 = true ∧ (-205792899585138037297380914) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 6138 6139 6155 (-68642212689848729751870829) (-51068117424022385056825359) (-86082569471266922488684726) (by decide +kernel) eb63_s44 eb63_s48 eb63_s49
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb63_s51 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 6105 6138; r.1 = true ∧ (-64160899544457326868723516) ≤ r.2.1 := by decide +kernel
private theorem eb63_s52 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 6104; r.1 = true ∧ (-280344376642020079798294605) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 6104 6105 6138 (-10390577512424715632190175) (-205792899585138037297380914) (-64160899544457326868723516) (by decide +kernel) eb63_s40 eb63_s50 eb63_s51
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb63_s53 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6174; r.1 = true ∧ (-292795485593611265761651) ≤ r.2.1 := by decide +kernel
private theorem eb63_s54 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6181; r.1 = true ∧ (-26429007788757769371508) ≤ r.2.1 := by decide +kernel
private theorem eb63_s55 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 6174 6181; r.1 = true ∧ (-144190238110115315243202) ≤ r.2.1 := by decide +kernel
private theorem eb63_s56 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6173; r.1 = true ∧ (-463414731492484350376361) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 6173 6174 6181 (-292795485593611265761651) (-26429007788757769371508) (-144190238110115315243202) (by decide +kernel) eb63_s53 eb63_s54 eb63_s55
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb63_s57 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6189; r.1 = true ∧ (-999912437270091129880) ≤ r.2.1 := by decide +kernel
private theorem eb63_s58 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 6173 6189; r.1 = true ∧ (-33669111171572442625414) ≤ r.2.1 := by decide +kernel
private theorem eb63_s59 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 6172; r.1 = true ∧ (-498083755101326884131655) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 6172 6173 6189 (-463414731492484350376361) (-999912437270091129880) (-33669111171572442625414) (by decide +kernel) eb63_s56 eb63_s57 eb63_s58
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb63_s60 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6206; r.1 = true ∧ (-12957131268224889811) ≤ r.2.1 := by decide +kernel
private theorem eb63_s61 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6222; r.1 = true ∧ (-120248628759605829123) ≤ r.2.1 := by decide +kernel
private theorem eb63_s62 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 6206 6222; r.1 = true ∧ (-57994096648579699898) ≤ r.2.1 := by decide +kernel
private theorem eb63_s63 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 6205; r.1 = true ∧ (-191199856676410418832) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 6205 6206 6222 (-12957131268224889811) (-120248628759605829123) (-57994096648579699898) (by decide +kernel) eb63_s60 eb63_s61 eb63_s62
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb63_s64 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 6172 6205; r.1 = true ∧ (-12603186582249082746738) ≤ r.2.1 := by decide +kernel
private theorem eb63_s65 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 6171; r.1 = true ∧ (-510878141540252377297225) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 6171 6172 6205 (-498083755101326884131655) (-191199856676410418832) (-12603186582249082746738) (by decide +kernel) eb63_s59 eb63_s63 eb63_s64
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb63_s66 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 6104 6171; r.1 = true ∧ (-15580582017152595230692326) ≤ r.2.1 := by decide +kernel
private theorem eb63_s67 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 6103; r.1 = true ∧ (-296435836800712927406284156) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 6103 6104 6171 (-280344376642020079798294605) (-510878141540252377297225) (-15580582017152595230692326) (by decide +kernel) eb63_s52 eb63_s65 eb63_s66
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb63_s68 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 5969 6103; r.1 = true ∧ (-140694872207595458700045330) ≤ r.2.1 := by decide +kernel
def energyBlock63Lo : Int := (-478898180422458401118490563)
theorem energyBlock63_ok : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 64 5968; r.1 = true ∧ energyBlock63Lo ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 63 5968 5969 6103 (-41767471414150015012161077) (-296435836800712927406284156) (-140694872207595458700045330) (by decide +kernel) eb63_s30 eb63_s67 eb63_s68
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

private theorem eb52_s0 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 4344 4614; r.1 = true ∧ (-657167261791887327244061550) ≤ r.2.1 := by decide +kernel
private theorem eb52_s1 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 4478 4616; r.1 = true ∧ (-115123440313689315169028256) ≤ r.2.1 := by decide +kernel
private theorem eb52_s2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 4478 4648; r.1 = true ∧ (-480440423582811774010229232) ≤ r.2.1 := by decide +kernel
private theorem eb52_s3 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 4478 4615; r.1 = true ∧ (-595563863896501089179257488) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 60 4478 4615 4616 4648 (-115123440313689315169028256) (-480440423582811774010229232) (by decide +kernel) eb52_s1 eb52_s2
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb52_s4 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 4478 4681; r.1 = true ∧ (-18509698975989755874720354) ≤ r.2.1 := by decide +kernel
private theorem eb52_s5 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 4478 4614; r.1 = true ∧ (-614073562872490845053977842) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 61 4478 4614 4615 4681 (-595563863896501089179257488) (-18509698975989755874720354) (by decide +kernel) eb52_s3 eb52_s4
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb52_s6 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 4343 4614; r.1 = true ∧ (-1271240824664378172298039392) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 62 4343 4614 4344 4478 (-657167261791887327244061550) (-614073562872490845053977842) (by decide +kernel) eb52_s0 eb52_s5
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb52_s7 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 4343 4748; r.1 = true ∧ (-250302462311427707754745892) ≤ r.2.1 := by decide +kernel
def energyBlock52Lo : Int := (-1521543286975805880052785284)
theorem energyBlock52_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 4343 4613; r.1 = true ∧ energyBlock52Lo ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 63 4343 4613 4614 4748 (-1271240824664378172298039392) (-250302462311427707754745892) (by decide +kernel) eb52_s6 eb52_s7
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

private theorem eb62_s0 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 5428 5698; r.1 = true ∧ (-52082872084900199881555960) ≤ r.2.1 := by decide +kernel
private theorem eb62_s1 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 5563 5698; r.1 = true ∧ (-88159322751667829199949626) ≤ r.2.1 := by decide +kernel
private theorem eb62_s2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 5631 5698; r.1 = true ∧ (-156053228545010016066723024) ≤ r.2.1 := by decide +kernel
private theorem eb62_s3 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 5664 5698; r.1 = true ∧ (-78075675240306991407242142) ≤ r.2.1 := by decide +kernel
private theorem eb62_s4 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 5630 5698; r.1 = true ∧ (-234128903785317007473965166) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 60 5630 5698 5631 5664 (-156053228545010016066723024) (-78075675240306991407242142) (by decide +kernel) eb62_s2 eb62_s3
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb62_s5 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 5562 5698; r.1 = true ∧ (-322288226536984836673914792) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 61 5562 5698 5563 5630 (-88159322751667829199949626) (-234128903785317007473965166) (by decide +kernel) eb62_s1 eb62_s4
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb62_s6 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 5427 5698; r.1 = true ∧ (-374371098621885036555470752) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 62 5427 5698 5428 5562 (-52082872084900199881555960) (-322288226536984836673914792) (by decide +kernel) eb62_s0 eb62_s5
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb62_s7 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 5427 5832; r.1 = true ∧ (-290287937140615539823774) ≤ r.2.1 := by decide +kernel
def energyBlock62Lo : Int := (-374661386559025652095294526)
theorem energyBlock62_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 5427 5697; r.1 = true ∧ energyBlock62Lo ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 63 5427 5697 5698 5832 (-374371098621885036555470752) (-290287937140615539823774) (by decide +kernel) eb62_s6 eb62_s7
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

end Trace86.Cert

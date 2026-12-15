module

public import Trace86.Cert.Tree

@[expose] public section

namespace Trace86.Cert

open Trace86.Fmm

private theorem eb03_s0 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 550; r.1 = true ∧ (-127325152848283395630) ≤ r.2.1 := by decide +kernel
private theorem eb03_s1 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 565; r.1 = true ∧ (-23762696776553357639) ≤ r.2.1 := by decide +kernel
private theorem eb03_s2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 550 565; r.1 = true ∧ (-92620347431990212288) ≤ r.2.1 := by decide +kernel
private theorem eb03_s3 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 549; r.1 = true ∧ (-243708197056826965557) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 549 550 565 (-127325152848283395630) (-23762696776553357639) (-92620347431990212288) (by decide +kernel) eb03_s0 eb03_s1 eb03_s2
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb03_s4 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 582; r.1 = true ∧ (-914097622722612396604) ≤ r.2.1 := by decide +kernel
private theorem eb03_s5 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 599; r.1 = true ∧ (-60827189200535246691963) ≤ r.2.1 := by decide +kernel
private theorem eb03_s6 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 606; r.1 = true ∧ (-1004274319202492210125108) ≤ r.2.1 := by decide +kernel
private theorem eb03_s7 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 599 606; r.1 = true ∧ (-419016448535925041355188) ≤ r.2.1 := by decide +kernel
private theorem eb03_s8 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 598; r.1 = true ∧ (-1484117956938952498172259) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 598 599 606 (-60827189200535246691963) (-1004274319202492210125108) (-419016448535925041355188) (by decide +kernel) eb03_s5 eb03_s6 eb03_s7
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb03_s9 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 582 598; r.1 = true ∧ (-59089852116264466858638) ≤ r.2.1 := by decide +kernel
private theorem eb03_s10 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 581; r.1 = true ∧ (-1544121906677939577427501) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 581 582 598 (-914097622722612396604) (-1484117956938952498172259) (-59089852116264466858638) (by decide +kernel) eb03_s4 eb03_s8 eb03_s9
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb03_s11 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 549 581; r.1 = true ∧ (-30712118239427241817228) ≤ r.2.1 := by decide +kernel
private theorem eb03_s12 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 548; r.1 = true ∧ (-1575077733114423646210286) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 548 549 581 (-243708197056826965557) (-1544121906677939577427501) (-30712118239427241817228) (by decide +kernel) eb03_s3 eb03_s10 eb03_s11
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb03_s13 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 617; r.1 = true ∧ (-6703754838964737409827266) ≤ r.2.1 := by decide +kernel
private theorem eb03_s14 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 624; r.1 = true ∧ (-148305717420688283118432957) ≤ r.2.1 := by decide +kernel
private theorem eb03_s15 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 617 624; r.1 = true ∧ (-49758879273198976425593718) ≤ r.2.1 := by decide +kernel
private theorem eb03_s16 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 616; r.1 = true ∧ (-204768351532851996953853941) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 616 617 624 (-6703754838964737409827266) (-148305717420688283118432957) (-49758879273198976425593718) (by decide +kernel) eb03_s13 eb03_s14 eb03_s15
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb03_s17 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 633; r.1 = true ∧ (-98299817848230834735838191) ≤ r.2.1 := by decide +kernel
private theorem eb03_s18 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 640; r.1 = true ∧ (-17661717209181096696203085) ≤ r.2.1 := by decide +kernel
private theorem eb03_s19 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 633 640; r.1 = true ∧ (-67014995907333828584557994) ≤ r.2.1 := by decide +kernel
private theorem eb03_s20 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 632; r.1 = true ∧ (-182976530964745760016599270) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 632 633 640 (-98299817848230834735838191) (-17661717209181096696203085) (-67014995907333828584557994) (by decide +kernel) eb03_s17 eb03_s18 eb03_s19
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb03_s21 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 616 632; r.1 = true ∧ (-305921375852178965734970004) ≤ r.2.1 := by decide +kernel
private theorem eb03_s22 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 615; r.1 = true ∧ (-693666258349776722705423215) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 615 616 632 (-204768351532851996953853941) (-182976530964745760016599270) (-305921375852178965734970004) (by decide +kernel) eb03_s16 eb03_s20 eb03_s21
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb03_s23 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 650; r.1 = true ∧ (-2000914875193728904047792) ≤ r.2.1 := by decide +kernel
private theorem eb03_s24 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 657; r.1 = true ∧ (-101811701933279932907378) ≤ r.2.1 := by decide +kernel
private theorem eb03_s25 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 650 657; r.1 = true ∧ (-757013980964317140104096) ≤ r.2.1 := by decide +kernel
private theorem eb03_s26 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 649; r.1 = true ∧ (-2859740558091325977059266) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 649 650 657 (-2000914875193728904047792) (-101811701933279932907378) (-757013980964317140104096) (by decide +kernel) eb03_s23 eb03_s24 eb03_s25
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb03_s27 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 665; r.1 = true ∧ (-2116473836327834883551) ≤ r.2.1 := by decide +kernel
private theorem eb03_s28 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 649 665; r.1 = true ∧ (-123994907997199830198538) ≤ r.2.1 := by decide +kernel
private theorem eb03_s29 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 648; r.1 = true ∧ (-2985851939924853642141355) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 648 649 665 (-2859740558091325977059266) (-2116473836327834883551) (-123994907997199830198538) (by decide +kernel) eb03_s26 eb03_s27 eb03_s28
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb03_s30 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 615 648; r.1 = true ∧ (-67069747948072540231645466) ≤ r.2.1 := by decide +kernel
private theorem eb03_s31 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 614; r.1 = true ∧ (-763721858237774116579210036) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 614 615 648 (-693666258349776722705423215) (-2985851939924853642141355) (-67069747948072540231645466) (by decide +kernel) eb03_s22 eb03_s29 eb03_s30
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb03_s32 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 548 614; r.1 = true ∧ (-50039864882395397646943022) ≤ r.2.1 := by decide +kernel
private theorem eb03_s33 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 547; r.1 = true ∧ (-815336800853283937872363344) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 547 548 614 (-1575077733114423646210286) (-763721858237774116579210036) (-50039864882395397646943022) (by decide +kernel) eb03_s12 eb03_s31 eb03_s32
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb03_s34 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 684; r.1 = true ∧ (-17056136039261822333) ≤ r.2.1 := by decide +kernel
private theorem eb03_s35 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 700; r.1 = true ∧ (-9570587344864237007016) ≤ r.2.1 := by decide +kernel
private theorem eb03_s36 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 684 700; r.1 = true ∧ (-658061801009508479806) ≤ r.2.1 := by decide +kernel
private theorem eb03_s37 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 683; r.1 = true ∧ (-10245705281913007309155) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 683 684 700 (-17056136039261822333) (-9570587344864237007016) (-658061801009508479806) (by decide +kernel) eb03_s34 eb03_s35 eb03_s36
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb03_s38 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 718; r.1 = true ∧ (-156388953571589968470825) ≤ r.2.1 := by decide +kernel
private theorem eb03_s39 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 725; r.1 = true ∧ (-2279910271999347573883334) ≤ r.2.1 := by decide +kernel
private theorem eb03_s40 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 718 725; r.1 = true ∧ (-1002346606184256198712290) ≤ r.2.1 := by decide +kernel
private theorem eb03_s41 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 717; r.1 = true ∧ (-3438645831755193741066449) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 717 718 725 (-156388953571589968470825) (-2279910271999347573883334) (-1002346606184256198712290) (by decide +kernel) eb03_s38 eb03_s39 eb03_s40
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb03_s42 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 734; r.1 = true ∧ (-19933344853674965636818498) ≤ r.2.1 := by decide +kernel
private theorem eb03_s43 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 741; r.1 = true ∧ (-94835908612058426950774104) ≤ r.2.1 := by decide +kernel
private theorem eb03_s44 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 734 741; r.1 = true ∧ (-69980240503475773742481492) ≤ r.2.1 := by decide +kernel
private theorem eb03_s45 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 733; r.1 = true ∧ (-184749493969209166330074094) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 733 734 741 (-19933344853674965636818498) (-94835908612058426950774104) (-69980240503475773742481492) (by decide +kernel) eb03_s42 eb03_s43 eb03_s44
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb03_s46 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 717 733; r.1 = true ∧ (-39224575812837463187600420) ≤ r.2.1 := by decide +kernel
private theorem eb03_s47 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 716; r.1 = true ∧ (-227412715613801823258740963) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 716 717 733 (-3438645831755193741066449) (-184749493969209166330074094) (-39224575812837463187600420) (by decide +kernel) eb03_s41 eb03_s45 eb03_s46
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb03_s48 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 683 716; r.1 = true ∧ (-2162880306752013472705972) ≤ r.2.1 := by decide +kernel
private theorem eb03_s49 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 682; r.1 = true ∧ (-229585841625835749738756090) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 682 683 716 (-10245705281913007309155) (-227412715613801823258740963) (-2162880306752013472705972) (by decide +kernel) eb03_s37 eb03_s47 eb03_s48
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb03_s50 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 752; r.1 = true ∧ (-150926599538817990015254038) ≤ r.2.1 := by decide +kernel
private theorem eb03_s51 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 759; r.1 = true ∧ (-44310064127914060954918416) ≤ r.2.1 := by decide +kernel
private theorem eb03_s52 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 752 759; r.1 = true ∧ (-130471669308288437303288934) ≤ r.2.1 := by decide +kernel
private theorem eb03_s53 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 751; r.1 = true ∧ (-325708332975020488273461388) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 751 752 759 (-150926599538817990015254038) (-44310064127914060954918416) (-130471669308288437303288934) (by decide +kernel) eb03_s50 eb03_s51 eb03_s52
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb03_s54 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 768; r.1 = true ∧ (-6003194679339065921123108) ≤ r.2.1 := by decide +kernel
private theorem eb03_s55 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 775; r.1 = true ∧ (-1672690489434501977818748) ≤ r.2.1 := by decide +kernel
private theorem eb03_s56 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 768 775; r.1 = true ∧ (-5308586070032007915812374) ≤ r.2.1 := by decide +kernel
private theorem eb03_s57 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 767; r.1 = true ∧ (-12984471238805575814754230) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 767 768 775 (-6003194679339065921123108) (-1672690489434501977818748) (-5308586070032007915812374) (by decide +kernel) eb03_s54 eb03_s55 eb03_s56
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb03_s58 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 751 767; r.1 = true ∧ (-100684593594279308064687526) ≤ r.2.1 := by decide +kernel
private theorem eb03_s59 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 750; r.1 = true ∧ (-439377397808105372152903144) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 750 751 767 (-325708332975020488273461388) (-12984471238805575814754230) (-100684593594279308064687526) (by decide +kernel) eb03_s53 eb03_s57 eb03_s58
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb03_s60 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 784; r.1 = true ∧ (-57842305311637921850128) ≤ r.2.1 := by decide +kernel
private theorem eb03_s61 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 800; r.1 = true ∧ (-41309602295859000118) ≤ r.2.1 := by decide +kernel
private theorem eb03_s62 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 784 800; r.1 = true ∧ (-2674113358798148053818) ≤ r.2.1 := by decide +kernel
private theorem eb03_s63 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 783; r.1 = true ∧ (-60557728272731928904064) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 783 784 800 (-57842305311637921850128) (-41309602295859000118) (-2674113358798148053818) (by decide +kernel) eb03_s60 eb03_s61 eb03_s62
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb03_s64 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 750 783; r.1 = true ∧ (-7171226980635052341080692) ≤ r.2.1 := by decide +kernel
private theorem eb03_s65 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 749; r.1 = true ∧ (-446609182517013156422887900) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 749 750 783 (-439377397808105372152903144) (-60557728272731928904064) (-7171226980635052341080692) (by decide +kernel) eb03_s59 eb03_s63 eb03_s64
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb03_s66 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 682 749; r.1 = true ∧ (-498841664119610648885141586) ≤ r.2.1 := by decide +kernel
private theorem eb03_s67 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 681; r.1 = true ∧ (-1175036688262459555046785576) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 681 682 749 (-229585841625835749738756090) (-446609182517013156422887900) (-498841664119610648885141586) (by decide +kernel) eb03_s49 eb03_s65 eb03_s66
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb03_s68 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 547 682; r.1 = true ∧ (-640553757324666827099215648) ≤ r.2.1 := by decide +kernel
private theorem eb03_s69 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 547 749; r.1 = true ∧ (-798347528283268765527243104) ≤ r.2.1 := by decide +kernel
private theorem eb03_s70 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 547 681; r.1 = true ∧ (-1438901285607935592626458752) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 62 547 681 682 749 (-640553757324666827099215648) (-798347528283268765527243104) (by decide +kernel) eb03_s68 eb03_s69
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
def energyBlock03Lo : Int := (-3429274774723679085545607672)
theorem energyBlock03_ok : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 64 546; r.1 = true ∧ energyBlock03Lo ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 63 546 547 681 (-815336800853283937872363344) (-1175036688262459555046785576) (-1438901285607935592626458752) (by decide +kernel) eb03_s33 eb03_s67 eb03_s70
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

private theorem eb50_s0 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4347; r.1 = true ∧ (-23309025098493301890) ≤ r.2.1 := by decide +kernel
private theorem eb50_s1 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4363; r.1 = true ∧ (-561284520282616896200) ≤ r.2.1 := by decide +kernel
private theorem eb50_s2 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4370; r.1 = true ∧ (-15211825893095206666751) ≤ r.2.1 := by decide +kernel
private theorem eb50_s3 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 4363 4370; r.1 = true ∧ (-4989174154855625920870) ≤ r.2.1 := by decide +kernel
private theorem eb50_s4 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4362; r.1 = true ∧ (-20762284568233449483821) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 4362 4363 4370 (-561284520282616896200) (-15211825893095206666751) (-4989174154855625920870) (by decide +kernel) eb50_s1 eb50_s2 eb50_s3
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb50_s5 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 4347 4362; r.1 = true ∧ (-1194186072089255194080) ≤ r.2.1 := by decide +kernel
private theorem eb50_s6 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 4346; r.1 = true ∧ (-21979779665421197979791) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 4346 4347 4362 (-23309025098493301890) (-20762284568233449483821) (-1194186072089255194080) (by decide +kernel) eb50_s0 eb50_s4 eb50_s5
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb50_s7 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4380; r.1 = true ∧ (-190391779733775278801782) ≤ r.2.1 := by decide +kernel
private theorem eb50_s8 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4387; r.1 = true ∧ (-1813793142856691419154503) ≤ r.2.1 := by decide +kernel
private theorem eb50_s9 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 4380 4387; r.1 = true ∧ (-960572722034612383544380) ≤ r.2.1 := by decide +kernel
private theorem eb50_s10 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4379; r.1 = true ∧ (-2964757644625079081500665) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 4379 4380 4387 (-190391779733775278801782) (-1813793142856691419154503) (-960572722034612383544380) (by decide +kernel) eb50_s7 eb50_s8 eb50_s9
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb50_s11 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4396; r.1 = true ∧ (-17443929325898482268493411) ≤ r.2.1 := by decide +kernel
private theorem eb50_s12 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4403; r.1 = true ∧ (-55722465869714397396422080) ≤ r.2.1 := by decide +kernel
private theorem eb50_s13 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 4396 4403; r.1 = true ∧ (-47816473591961180326040410) ≤ r.2.1 := by decide +kernel
private theorem eb50_s14 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4395; r.1 = true ∧ (-120982868787574059990955901) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 4395 4396 4403 (-17443929325898482268493411) (-55722465869714397396422080) (-47816473591961180326040410) (by decide +kernel) eb50_s11 eb50_s12 eb50_s13
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb50_s15 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 4379 4395; r.1 = true ∧ (-27833050105423715509118630) ≤ r.2.1 := by decide +kernel
private theorem eb50_s16 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 4378; r.1 = true ∧ (-151780676537622854581575196) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 4378 4379 4395 (-2964757644625079081500665) (-120982868787574059990955901) (-27833050105423715509118630) (by decide +kernel) eb50_s10 eb50_s14 eb50_s15
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb50_s17 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 4346 4378; r.1 = true ∧ (-2414744519917703572656002) ≤ r.2.1 := by decide +kernel
private theorem eb50_s18 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 4345; r.1 = true ∧ (-154217400837205979352210989) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 4345 4346 4378 (-21979779665421197979791) (-151780676537622854581575196) (-2414744519917703572656002) (by decide +kernel) eb50_s6 eb50_s16 eb50_s17
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb50_s19 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4414; r.1 = true ∧ (-35919521755265395148139712) ≤ r.2.1 := by decide +kernel
private theorem eb50_s20 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4421; r.1 = true ∧ (-14822900498207100400629680) ≤ r.2.1 := by decide +kernel
private theorem eb50_s21 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 4414 4421; r.1 = true ∧ (-35791913134752846314587460) ≤ r.2.1 := by decide +kernel
private theorem eb50_s22 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4413; r.1 = true ∧ (-86534335388225341863356852) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 4413 4414 4421 (-35919521755265395148139712) (-14822900498207100400629680) (-35791913134752846314587460) (by decide +kernel) eb50_s19 eb50_s20 eb50_s21
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb50_s23 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4430; r.1 = true ∧ (-843830059519384051868845) ≤ r.2.1 := by decide +kernel
private theorem eb50_s24 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4437; r.1 = true ∧ (-58057865680259003801182) ≤ r.2.1 := by decide +kernel
private theorem eb50_s25 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 4430 4437; r.1 = true ∧ (-363674006828708332120510) ≤ r.2.1 := by decide +kernel
private theorem eb50_s26 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4429; r.1 = true ∧ (-1265561932028351387790537) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 4429 4430 4437 (-843830059519384051868845) (-58057865680259003801182) (-363674006828708332120510) (by decide +kernel) eb50_s23 eb50_s24 eb50_s25
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb50_s27 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 4413 4429; r.1 = true ∧ (-15479785489294778963473392) ≤ r.2.1 := by decide +kernel
private theorem eb50_s28 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 4412; r.1 = true ∧ (-103279682809548472214620781) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 4412 4413 4429 (-86534335388225341863356852) (-1265561932028351387790537) (-15479785489294778963473392) (by decide +kernel) eb50_s22 eb50_s26 eb50_s27
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb50_s29 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4446; r.1 = true ∧ (-682109209590852768145) ≤ r.2.1 := by decide +kernel
private theorem eb50_s30 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4462; r.1 = true ∧ (-14030990465737326939) ≤ r.2.1 := by decide +kernel
private theorem eb50_s31 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 4446 4462; r.1 = true ∧ (-159800328196672532424) ≤ r.2.1 := by decide +kernel
private theorem eb50_s32 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 4445; r.1 = true ∧ (-855940528253262627508) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 4445 4446 4462 (-682109209590852768145) (-14030990465737326939) (-159800328196672532424) (by decide +kernel) eb50_s29 eb50_s30 eb50_s31
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb50_s33 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 4412 4445; r.1 = true ∧ (-396483997761006633197042) ≤ r.2.1 := by decide +kernel
private theorem eb50_s34 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 4411; r.1 = true ∧ (-103677022747837732110445331) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 4411 4412 4445 (-103279682809548472214620781) (-855940528253262627508) (-396483997761006633197042) (by decide +kernel) eb50_s28 eb50_s32 eb50_s33
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb50_s35 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 4345 4411; r.1 = true ∧ (-187038623467648479843074908) ≤ r.2.1 := by decide +kernel
private theorem eb50_s36 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 4344; r.1 = true ∧ (-444933047052692191305731228) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 4344 4345 4411 (-154217400837205979352210989) (-103677022747837732110445331) (-187038623467648479843074908) (by decide +kernel) eb50_s18 eb50_s34 eb50_s35
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb50_s37 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4481; r.1 = true ∧ (-52804088900502527966) ≤ r.2.1 := by decide +kernel
private theorem eb50_s38 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4498; r.1 = true ∧ (-3772479825204456911673) ≤ r.2.1 := by decide +kernel
private theorem eb50_s39 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4505; r.1 = true ∧ (-106833478039876235906963) ≤ r.2.1 := by decide +kernel
private theorem eb50_s40 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 4498 4505; r.1 = true ∧ (-33438671886763655246622) ≤ r.2.1 := by decide +kernel
private theorem eb50_s41 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4497; r.1 = true ∧ (-144044629751844348065258) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 4497 4498 4505 (-3772479825204456911673) (-106833478039876235906963) (-33438671886763655246622) (by decide +kernel) eb50_s38 eb50_s39 eb50_s40
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb50_s42 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 4481 4497; r.1 = true ∧ (-4587612320793727801804) ≤ r.2.1 := by decide +kernel
private theorem eb50_s43 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 4480; r.1 = true ∧ (-148685046161538578395028) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 4480 4481 4497 (-52804088900502527966) (-144044629751844348065258) (-4587612320793727801804) (by decide +kernel) eb50_s37 eb50_s41 eb50_s42
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb50_s44 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4515; r.1 = true ∧ (-897261677021876782858205) ≤ r.2.1 := by decide +kernel
private theorem eb50_s45 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4522; r.1 = true ∧ (-4013299875972268633302310) ≤ r.2.1 := by decide +kernel
private theorem eb50_s46 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 4515 4522; r.1 = true ∧ (-3074412014668747148385040) ≤ r.2.1 := by decide +kernel
private theorem eb50_s47 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4514; r.1 = true ∧ (-7984973567662892564545555) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 4514 4515 4522 (-897261677021876782858205) (-4013299875972268633302310) (-3074412014668747148385040) (by decide +kernel) eb50_s44 eb50_s45 eb50_s46
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb50_s48 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4531; r.1 = true ∧ (-17618647619670839576307982) ≤ r.2.1 := by decide +kernel
private theorem eb50_s49 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4538; r.1 = true ∧ (-36192426152704605675430097) ≤ r.2.1 := by decide +kernel
private theorem eb50_s50 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 4531 4538; r.1 = true ∧ (-39125288874402844308321938) ≤ r.2.1 := by decide +kernel
private theorem eb50_s51 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4530; r.1 = true ∧ (-92936362646778289560060017) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 4530 4531 4538 (-17618647619670839576307982) (-36192426152704605675430097) (-39125288874402844308321938) (by decide +kernel) eb50_s48 eb50_s49 eb50_s50
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb50_s52 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 4514 4530; r.1 = true ∧ (-41064223896132406653522990) ≤ r.2.1 := by decide +kernel
private theorem eb50_s53 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 4513; r.1 = true ∧ (-141985560110573588778128562) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 4513 4514 4530 (-7984973567662892564545555) (-92936362646778289560060017) (-41064223896132406653522990) (by decide +kernel) eb50_s47 eb50_s51 eb50_s52
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb50_s54 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 4480 4513; r.1 = true ∧ (-6377047820655269066527552) ≤ r.2.1 := by decide +kernel
private theorem eb50_s55 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 4479; r.1 = true ∧ (-148511292977390396423051142) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 4479 4480 4513 (-148685046161538578395028) (-141985560110573588778128562) (-6377047820655269066527552) (by decide +kernel) eb50_s43 eb50_s53 eb50_s54
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb50_s56 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4549; r.1 = true ∧ (-5578609200972618489932702) ≤ r.2.1 := by decide +kernel
private theorem eb50_s57 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4556; r.1 = true ∧ (-3202969929419247290192542) ≤ r.2.1 := by decide +kernel
private theorem eb50_s58 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 4549 4556; r.1 = true ∧ (-6811979896726952116234968) ≤ r.2.1 := by decide +kernel
private theorem eb50_s59 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4548; r.1 = true ∧ (-15593559027118817896360212) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 4548 4549 4556 (-5578609200972618489932702) (-3202969929419247290192542) (-6811979896726952116234968) (by decide +kernel) eb50_s56 eb50_s57 eb50_s58
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb50_s60 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4565; r.1 = true ∧ (-185422056760291054926741) ≤ r.2.1 := by decide +kernel
private theorem eb50_s61 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4572; r.1 = true ∧ (-5116820288246114011393) ≤ r.2.1 := by decide +kernel
private theorem eb50_s62 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 4565 4572; r.1 = true ∧ (-51219868908735132045686) ≤ r.2.1 := by decide +kernel
private theorem eb50_s63 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4564; r.1 = true ∧ (-241758745957272300983820) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 4564 4565 4572 (-185422056760291054926741) (-5116820288246114011393) (-51219868908735132045686) (by decide +kernel) eb50_s60 eb50_s61 eb50_s62
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb50_s64 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 4548 4564; r.1 = true ∧ (-2995235619127531254024864) ≤ r.2.1 := by decide +kernel
private theorem eb50_s65 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 4547; r.1 = true ∧ (-18830553392203621451368896) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 4547 4548 4564 (-15593559027118817896360212) (-241758745957272300983820) (-2995235619127531254024864) (by decide +kernel) eb50_s59 eb50_s63 eb50_s64
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb50_s66 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4581; r.1 = true ∧ (-114278120906795662826) ≤ r.2.1 := by decide +kernel
private theorem eb50_s67 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4597; r.1 = true ∧ (-23541199667791068971) ≤ r.2.1 := by decide +kernel
private theorem eb50_s68 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 4581 4597; r.1 = true ∧ (-77291901549952705592) ≤ r.2.1 := by decide +kernel
private theorem eb50_s69 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 4580; r.1 = true ∧ (-215111222124539437389) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 4580 4581 4597 (-114278120906795662826) (-23541199667791068971) (-77291901549952705592) (by decide +kernel) eb50_s66 eb50_s67 eb50_s68
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb50_s70 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 4547 4580; r.1 = true ∧ (-95167703446222355178988) ≤ r.2.1 := by decide +kernel
private theorem eb50_s71 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 4546; r.1 = true ∧ (-18925936206871968345985273) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 4546 4547 4580 (-18830553392203621451368896) (-215111222124539437389) (-95167703446222355178988) (by decide +kernel) eb50_s65 eb50_s69 eb50_s70
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb50_s72 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 4479 4546; r.1 = true ∧ (-78968456388131227967618230) ≤ r.2.1 := by decide +kernel
private theorem eb50_s73 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 4478; r.1 = true ∧ (-246405685572393592736654645) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 4478 4479 4546 (-148511292977390396423051142) (-18925936206871968345985273) (-78968456388131227967618230) (by decide +kernel) eb50_s55 eb50_s71 eb50_s72
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb50_s74 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 4344 4478; r.1 = true ∧ (-446798049918264931804923204) ≤ r.2.1 := by decide +kernel
def energyBlock50Lo : Int := (-1138136782543350715847309077)
theorem energyBlock50_ok : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 64 4343; r.1 = true ∧ energyBlock50Lo ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 63 4343 4344 4478 (-444933047052692191305731228) (-246405685572393592736654645) (-446798049918264931804923204) (by decide +kernel) eb50_s36 eb50_s73 eb50_s74
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

private theorem eb20_s0 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 1088 1629; r.1 = true ∧ (-237534295809962650554790612) ≤ r.2.1 := by decide +kernel
private theorem eb20_s1 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 1359 1630; r.1 = true ∧ (-283656158322216683025668034) ≤ r.2.1 := by decide +kernel
private theorem eb20_s2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 1494 1630; r.1 = true ∧ (-176233515655762523762668114) ≤ r.2.1 := by decide +kernel
private theorem eb20_s3 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 58 1562 1630; r.1 = true ∧ (-903657141954696296010992826) ≤ r.2.1 := by decide +kernel
private theorem eb20_s4 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 58 1595 1630; r.1 = true ∧ (-38187812540441646323815398) ≤ r.2.1 := by decide +kernel
private theorem eb20_s5 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 1561 1630; r.1 = true ∧ (-941844954495137942334808224) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 58 1561 1630 1562 1595 (-903657141954696296010992826) (-38187812540441646323815398) (by decide +kernel) eb20_s3 eb20_s4
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb20_s6 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 1493 1630; r.1 = true ∧ (-1118078470150900466097476338) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 59 1493 1630 1494 1561 (-176233515655762523762668114) (-941844954495137942334808224) (by decide +kernel) eb20_s2 eb20_s5
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb20_s7 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 1358 1630; r.1 = true ∧ (-1401734628473117149123144372) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 60 1358 1630 1359 1493 (-283656158322216683025668034) (-1118078470150900466097476338) (by decide +kernel) eb20_s1 eb20_s6
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb20_s8 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 1358 1764; r.1 = true ∧ (-968572758787383479835714486) ≤ r.2.1 := by decide +kernel
private theorem eb20_s9 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 1358 1629; r.1 = true ∧ (-2370307387260500628958858858) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 61 1358 1629 1630 1764 (-1401734628473117149123144372) (-968572758787383479835714486) (by decide +kernel) eb20_s7 eb20_s8
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb20_s10 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 1087 1629; r.1 = true ∧ (-2607841683070463279513649470) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 62 1087 1629 1088 1358 (-237534295809962650554790612) (-2370307387260500628958858858) (by decide +kernel) eb20_s0 eb20_s9
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb20_s11 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 1087 1899; r.1 = true ∧ (-3279449072253224974123157580) ≤ r.2.1 := by decide +kernel
def energyBlock20Lo : Int := (-5887290755323688253636807050)
theorem energyBlock20_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 1087 1628; r.1 = true ∧ energyBlock20Lo ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 63 1087 1628 1629 1899 (-2607841683070463279513649470) (-3279449072253224974123157580) (by decide +kernel) eb20_s10 eb20_s11
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

def energyBlock44Lo : Int := (-805554876890670852333861640)
theorem energyBlock44_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 3798 4068; r.1 = true ∧ energyBlock44Lo ≤ r.2.1 := by decide +kernel

end Trace86.Cert

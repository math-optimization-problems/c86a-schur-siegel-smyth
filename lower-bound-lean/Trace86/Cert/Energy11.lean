module

public import Trace86.Cert.Tree
import Trace86.Cert.Energy06

@[expose] public section

namespace Trace86.Cert

open Trace86.Fmm

private theorem eb03_s0 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 550; r.1 = true ∧ (-127325153302424058820) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb03_s1 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 565; r.1 = true ∧ (-23762696783452632421) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb03_s2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 550 565; r.1 = true ∧ (-92620348162669430070) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb03_s3 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 549; r.1 = true ∧ (-243708198248546121311) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 549 550 565 (-127325153302424058820) (-23762696783452632421) (-92620348162669430070) (by decide +kernel) eb03_s0 eb03_s1 eb03_s2
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb03_s4 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 582; r.1 = true ∧ (-914097623058414310860) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb03_s5 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 599; r.1 = true ∧ (-60827189200842966650093) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb03_s6 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 606; r.1 = true ∧ (-1004274319202684574621886) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb03_s7 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 599 606; r.1 = true ∧ (-419016448536589817649114) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb03_s8 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 598; r.1 = true ∧ (-1484117956940117358921093) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 598 599 606 (-60827189200842966650093) (-1004274319202684574621886) (-419016448536589817649114) (by decide +kernel) eb03_s5 eb03_s6 eb03_s7
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb03_s9 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 582 598; r.1 = true ∧ (-59089852118377674192838) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb03_s10 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 581; r.1 = true ∧ (-1544121906681553447424791) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 581 582 598 (-914097623058414310860) (-1484117956940117358921093) (-59089852118377674192838) (by decide +kernel) eb03_s4 eb03_s8 eb03_s9
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb03_s11 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 549 581; r.1 = true ∧ (-30712118243220039257164) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb03_s12 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 548; r.1 = true ∧ (-1575077733123022032803266) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 548 549 581 (-243708198248546121311) (-1544121906681553447424791) (-30712118243220039257164) (by decide +kernel) eb03_s3 eb03_s10 eb03_s11
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb03_s13 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 617; r.1 = true ∧ (-6703754838964890765508644) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb03_s14 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 624; r.1 = true ∧ (-148305717420688513401285349) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb03_s15 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 617 624; r.1 = true ∧ (-49758879273200309339187776) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb03_s16 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 616; r.1 = true ∧ (-204768351532853713505981769) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 616 617 624 (-6703754838964890765508644) (-148305717420688513401285349) (-49758879273200309339187776) (by decide +kernel) eb03_s13 eb03_s14 eb03_s15
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb03_s17 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 633; r.1 = true ∧ (-98299817848230949757723301) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb03_s18 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 640; r.1 = true ∧ (-17661717209181326945720657) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb03_s19 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 633 640; r.1 = true ∧ (-67014995907335132571608540) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb03_s20 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 632; r.1 = true ∧ (-182976530964747409275052498) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 632 633 640 (-98299817848230949757723301) (-17661717209181326945720657) (-67014995907335132571608540) (by decide +kernel) eb03_s17 eb03_s18 eb03_s19
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb03_s21 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 616 632; r.1 = true ∧ (-305921375852180726641485346) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb03_s22 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 615; r.1 = true ∧ (-693666258349781849422519613) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 615 616 632 (-204768351532853713505981769) (-182976530964747409275052498) (-305921375852180726641485346) (by decide +kernel) eb03_s16 eb03_s20 eb03_s21
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb03_s23 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 650; r.1 = true ∧ (-2000914875193844373003262) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb03_s24 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 657; r.1 = true ∧ (-101811701933633118746248) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb03_s25 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 650 657; r.1 = true ∧ (-757013980965249521284170) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb03_s26 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 649; r.1 = true ∧ (-2859740558092727013033680) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 649 650 657 (-2000914875193844373003262) (-101811701933633118746248) (-757013980965249521284170) (by decide +kernel) eb03_s23 eb03_s24 eb03_s25
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb03_s27 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 665; r.1 = true ∧ (-2116473837015743452965) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb03_s28 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 649 665; r.1 = true ∧ (-123994908000280489912784) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb03_s29 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 648; r.1 = true ∧ (-2985851939930023246399429) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 648 649 665 (-2859740558092727013033680) (-2116473837015743452965) (-123994908000280489912784) (by decide +kernel) eb03_s26 eb03_s27 eb03_s28
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb03_s30 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 615 648; r.1 = true ∧ (-67069747948079335858703560) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb03_s31 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 614; r.1 = true ∧ (-763721858237791208527622602) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 614 615 648 (-693666258349781849422519613) (-2985851939930023246399429) (-67069747948079335858703560) (by decide +kernel) eb03_s22 eb03_s29 eb03_s30
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb03_s32 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 548 614; r.1 = true ∧ (-50039864882411447944933686) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb03_s33 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 547; r.1 = true ∧ (-815336800853325678505359554) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 547 548 614 (-1575077733123022032803266) (-763721858237791208527622602) (-50039864882411447944933686) (by decide +kernel) eb03_s12 eb03_s31 eb03_s32
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb03_s34 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 684; r.1 = true ∧ (-17056136043702822483) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb03_s35 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 700; r.1 = true ∧ (-9570587345586432882798) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb03_s36 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 684 700; r.1 = true ∧ (-658061802279914511414) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb03_s37 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 683; r.1 = true ∧ (-10245705283910050216695) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 683 684 700 (-17056136043702822483) (-9570587345586432882798) (-658061802279914511414) (by decide +kernel) eb03_s34 eb03_s35 eb03_s36
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb03_s38 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 718; r.1 = true ∧ (-156388953571866047929949) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb03_s39 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 725; r.1 = true ∧ (-2279910271999547059632054) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb03_s40 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 718 725; r.1 = true ∧ (-1002346606185261473553828) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb03_s41 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 717; r.1 = true ∧ (-3438645831756674581115831) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 717 718 725 (-156388953571866047929949) (-2279910271999547059632054) (-1002346606185261473553828) (by decide +kernel) eb03_s38 eb03_s39 eb03_s40
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb03_s42 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 734; r.1 = true ∧ (-19933344853675118986829348) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb03_s43 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 741; r.1 = true ∧ (-94835908612058656984565336) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb03_s44 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 734 741; r.1 = true ∧ (-69980240503476924143868904) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb03_s45 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 733; r.1 = true ∧ (-184749493969210700115263588) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 733 734 741 (-19933344853675118986829348) (-94835908612058656984565336) (-69980240503476924143868904) (by decide +kernel) eb03_s42 eb03_s43 eb03_s44
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb03_s46 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 717 733; r.1 = true ∧ (-39224575812840463489199278) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb03_s47 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 716; r.1 = true ∧ (-227412715613807838185578697) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 716 717 733 (-3438645831756674581115831) (-184749493969210700115263588) (-39224575812840463489199278) (by decide +kernel) eb03_s41 eb03_s45 eb03_s46
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb03_s48 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 683 716; r.1 = true ∧ (-2162880306762038982906572) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb03_s49 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 682; r.1 = true ∧ (-229585841625853787218701964) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 682 683 716 (-10245705283910050216695) (-227412715613807838185578697) (-2162880306762038982906572) (by decide +kernel) eb03_s37 eb03_s47 eb03_s48
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb03_s50 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 752; r.1 = true ∧ (-150926599538818105284251406) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb03_s51 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 759; r.1 = true ∧ (-44310064127914329327209200) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb03_s52 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 752 759; r.1 = true ∧ (-130471669308289741083183644) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb03_s53 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 751; r.1 = true ∧ (-325708332975022175694644250) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 751 752 759 (-150926599538818105284251406) (-44310064127914329327209200) (-130471669308289741083183644) (by decide +kernel) eb03_s50 eb03_s51 eb03_s52
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb03_s54 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 768; r.1 = true ∧ (-6003194679339219276753070) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb03_s55 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 775; r.1 = true ∧ (-1672690489434812469860604) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb03_s56 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 768 775; r.1 = true ∧ (-5308586070033092769696880) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb03_s57 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 767; r.1 = true ∧ (-12984471238807124516310554) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 767 768 775 (-6003194679339219276753070) (-1672690489434812469860604) (-5308586070033092769696880) (by decide +kernel) eb03_s54 eb03_s55 eb03_s56
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb03_s58 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 751 767; r.1 = true ∧ (-100684593594282944307009340) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb03_s59 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 750; r.1 = true ∧ (-439377397808112244517964144) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 750 751 767 (-325708332975022175694644250) (-12984471238807124516310554) (-100684593594282944307009340) (by decide +kernel) eb03_s53 eb03_s57 eb03_s58
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb03_s60 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 784; r.1 = true ∧ (-57842305312951353432580) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb03_s61 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 800; r.1 = true ∧ (-41309602726337134864) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb03_s62 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 784 800; r.1 = true ∧ (-2674113360632449275824) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb03_s63 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 783; r.1 = true ∧ (-60557728276310139843268) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 783 784 800 (-57842305312951353432580) (-41309602726337134864) (-2674113360632449275824) (by decide +kernel) eb03_s60 eb03_s61 eb03_s62
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb03_s64 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 750 783; r.1 = true ∧ (-7171226980644162308653648) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb03_s65 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 749; r.1 = true ∧ (-446609182517032716966461060) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 749 750 783 (-439377397808112244517964144) (-60557728276310139843268) (-7171226980644162308653648) (by decide +kernel) eb03_s59 eb03_s63 eb03_s64
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb03_s66 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 682 749; r.1 = true ∧ (-498841664119621656051633608) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb03_s67 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 681; r.1 = true ∧ (-1175036688262508160236796632) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 681 682 749 (-229585841625853787218701964) (-446609182517032716966461060) (-498841664119621656051633608) (by decide +kernel) eb03_s49 eb03_s65 eb03_s66
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb03_s68 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 547 682; r.1 = true ∧ (-640553757324701733646622438) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb03_s69 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 547 749; r.1 = true ∧ (-798347528283281185016896828) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb03_s70 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 547 681; r.1 = true ∧ (-1438901285607982918663519266) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 62 547 681 682 749 (-640553757324701733646622438) (-798347528283281185016896828) (by decide +kernel) eb03_s68 eb03_s69
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
def energyBlock03Lo : Int := (-3429274774723816757405675452)
theorem energyBlock03_ok : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 64 546; r.1 = true ∧ energyBlock03Lo ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 63 546 547 681 (-815336800853325678505359554) (-1175036688262508160236796632) (-1438901285607982918663519266) (by decide +kernel) eb03_s33 eb03_s67 eb03_s70
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

private theorem eb50_s0 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4347; r.1 = true ∧ (-23309025102953531492) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb50_s1 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4363; r.1 = true ∧ (-561284520291321645612) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb50_s2 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4370; r.1 = true ∧ (-15211825893225341129671) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb50_s3 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 4363 4370; r.1 = true ∧ (-4989174155317821605518) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb50_s4 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4362; r.1 = true ∧ (-20762284568834484380801) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 4362 4363 4370 (-561284520291321645612) (-15211825893225341129671) (-4989174155317821605518) (by decide +kernel) eb50_s1 eb50_s2 eb50_s3
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb50_s5 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 4347 4362; r.1 = true ∧ (-1194186072620089234334) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb50_s6 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 4346; r.1 = true ∧ (-21979779666557527146627) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 4346 4347 4362 (-23309025102953531492) (-20762284568834484380801) (-1194186072620089234334) (by decide +kernel) eb50_s0 eb50_s4 eb50_s5
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb50_s7 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4380; r.1 = true ∧ (-190391779733974530623798) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb50_s8 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4387; r.1 = true ∧ (-1813793142856967358554819) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb50_s9 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 4380 4387; r.1 = true ∧ (-960572722035639229155396) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb50_s10 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4379; r.1 = true ∧ (-2964757644626581118334013) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 4379 4380 4387 (-190391779733974530623798) (-1813793142856967358554819) (-960572722035639229155396) (by decide +kernel) eb50_s7 eb50_s8 eb50_s9
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb50_s11 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4396; r.1 = true ∧ (-17443929325898635618590083) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb50_s12 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4403; r.1 = true ∧ (-55722465869714665777951366) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb50_s13 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 4396 4403; r.1 = true ∧ (-47816473591962369301890500) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb50_s14 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4395; r.1 = true ∧ (-120982868787575670698431949) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 4395 4396 4403 (-17443929325898635618590083) (-55722465869714665777951366) (-47816473591962369301890500) (by decide +kernel) eb50_s11 eb50_s12 eb50_s13
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb50_s15 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 4379 4395; r.1 = true ∧ (-27833050105427771006729038) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb50_s16 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 4378; r.1 = true ∧ (-151780676537630022823495000) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 4378 4379 4395 (-2964757644626581118334013) (-120982868787575670698431949) (-27833050105427771006729038) (by decide +kernel) eb50_s10 eb50_s14 eb50_s15
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb50_s17 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 4346 4378; r.1 = true ∧ (-2414744519926960202478074) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb50_s18 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 4345; r.1 = true ∧ (-154217400837223540553119701) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 4345 4346 4378 (-21979779666557527146627) (-151780676537630022823495000) (-2414744519926960202478074) (by decide +kernel) eb50_s6 eb50_s16 eb50_s17
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb50_s19 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4414; r.1 = true ∧ (-35919521755265472054853952) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb50_s20 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4421; r.1 = true ∧ (-14822900498207368767601250) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb50_s21 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 4414 4421; r.1 = true ∧ (-35791913134754038840879522) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb50_s22 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4413; r.1 = true ∧ (-86534335388226879663334724) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 4413 4414 4421 (-35919521755265472054853952) (-14822900498207368767601250) (-35791913134754038840879522) (by decide +kernel) eb50_s19 eb50_s20 eb50_s21
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb50_s23 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4430; r.1 = true ∧ (-843830059519614317498425) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb50_s24 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4437; r.1 = true ∧ (-58057865680469377421086) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb50_s25 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 4430 4437; r.1 = true ∧ (-363674006829570923470852) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb50_s26 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4429; r.1 = true ∧ (-1265561932029654618390363) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 4429 4430 4437 (-843830059519614317498425) (-58057865680469377421086) (-363674006829570923470852) (by decide +kernel) eb50_s23 eb50_s24 eb50_s25
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb50_s27 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 4413 4429; r.1 = true ∧ (-15479785489298087132292936) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb50_s28 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 4412; r.1 = true ∧ (-103279682809554621414018023) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 4412 4413 4429 (-86534335388226879663334724) (-1265561932029654618390363) (-15479785489298087132292936) (by decide +kernel) eb50_s22 eb50_s26 eb50_s27
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb50_s29 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4446; r.1 = true ∧ (-682109210210817213901) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb50_s30 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4462; r.1 = true ∧ (-14030990502137860493) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb50_s31 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 4446 4462; r.1 = true ∧ (-159800328414252429132) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb50_s32 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 4445; r.1 = true ∧ (-855940529127207503526) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 4445 4446 4462 (-682109210210817213901) (-14030990502137860493) (-159800328414252429132) (by decide +kernel) eb50_s29 eb50_s30 eb50_s31
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb50_s33 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 4412 4445; r.1 = true ∧ (-396483997768343275713874) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb50_s34 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 4411; r.1 = true ∧ (-103677022747852091897235423) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 4411 4412 4445 (-103279682809554621414018023) (-855940529127207503526) (-396483997768343275713874) (by decide +kernel) eb50_s28 eb50_s32 eb50_s33
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb50_s35 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 4345 4411; r.1 = true ∧ (-187038623467659364768673962) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb50_s36 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 4344; r.1 = true ∧ (-444933047052734997219029086) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 4344 4345 4411 (-154217400837223540553119701) (-103677022747852091897235423) (-187038623467659364768673962) (by decide +kernel) eb50_s18 eb50_s34 eb50_s35
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb50_s37 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4481; r.1 = true ∧ (-52804088936150132148) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb50_s38 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4498; r.1 = true ∧ (-3772479825435166924329) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb50_s39 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4505; r.1 = true ∧ (-106833478040259845354397) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb50_s40 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 4498 4505; r.1 = true ∧ (-33438671887577460655540) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb50_s41 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4497; r.1 = true ∧ (-144044629753272472934266) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 4497 4498 4505 (-3772479825435166924329) (-106833478040259845354397) (-33438671887577460655540) (by decide +kernel) eb50_s38 eb50_s39 eb50_s40
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb50_s42 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 4481 4497; r.1 = true ∧ (-4587612322477503967186) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb50_s43 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 4480; r.1 = true ∧ (-148685046164686127033600) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 4480 4481 4497 (-52804088936150132148) (-144044629753272472934266) (-4587612322477503967186) (by decide +kernel) eb50_s37 eb50_s41 eb50_s42
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb50_s44 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4515; r.1 = true ∧ (-897261677021992465836859) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb50_s45 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4522; r.1 = true ∧ (-4013299875972536993274386) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb50_s46 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 4515 4522; r.1 = true ∧ (-3074412014669203989362254) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb50_s47 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4514; r.1 = true ∧ (-7984973567663733448473499) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 4514 4515 4522 (-897261677021992465836859) (-4013299875972536993274386) (-3074412014669203989362254) (by decide +kernel) eb50_s44 eb50_s45 eb50_s46
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb50_s48 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4531; r.1 = true ∧ (-17618647619670992926442682) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb50_s49 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4538; r.1 = true ∧ (-36192426152704835711545887) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb50_s50 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 4531 4538; r.1 = true ∧ (-39125288874403956388381372) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb50_s51 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4530; r.1 = true ∧ (-92936362646779785026369941) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 4530 4531 4538 (-17618647619670992926442682) (-36192426152704835711545887) (-39125288874403956388381372) (by decide +kernel) eb50_s48 eb50_s49 eb50_s50
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb50_s52 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 4514 4530; r.1 = true ∧ (-41064223896136111457867448) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb50_s53 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 4513; r.1 = true ∧ (-141985560110579629932710888) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 4513 4514 4530 (-7984973567663733448473499) (-92936362646779785026369941) (-41064223896136111457867448) (by decide +kernel) eb50_s47 eb50_s51 eb50_s52
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb50_s54 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 4480 4513; r.1 = true ∧ (-6377047820665222625034480) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb50_s55 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 4479; r.1 = true ∧ (-148511292977409538684778968) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 4479 4480 4513 (-148685046164686127033600) (-141985560110579629932710888) (-6377047820665222625034480) (by decide +kernel) eb50_s43 eb50_s53 eb50_s54
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb50_s56 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4549; r.1 = true ∧ (-5578609200972771845619366) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb50_s57 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4556; r.1 = true ∧ (-3202969929419481322083970) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb50_s58 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 4549 4556; r.1 = true ∧ (-6811979896727876928055748) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb50_s59 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4548; r.1 = true ∧ (-15593559027120130095759084) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 4548 4549 4556 (-5578609200972771845619366) (-3202969929419481322083970) (-6811979896727876928055748) (by decide +kernel) eb50_s56 eb50_s57 eb50_s58
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb50_s60 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4565; r.1 = true ∧ (-185422056760521540943033) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb50_s61 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4572; r.1 = true ∧ (-5116820288518728363453) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb50_s62 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 4565 4572; r.1 = true ∧ (-51219868909462924962378) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb50_s63 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4564; r.1 = true ∧ (-241758745958503194268864) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 4564 4565 4572 (-185422056760521540943033) (-5116820288518728363453) (-51219868909462924962378) (by decide +kernel) eb50_s60 eb50_s61 eb50_s62
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb50_s64 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 4548 4564; r.1 = true ∧ (-2995235619130402728595658) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb50_s65 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 4547; r.1 = true ∧ (-18830553392209036018623606) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 4547 4548 4564 (-15593559027120130095759084) (-241758745958503194268864) (-2995235619130402728595658) (by decide +kernel) eb50_s59 eb50_s63 eb50_s64
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb50_s66 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4581; r.1 = true ∧ (-114278121352681632844) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb50_s67 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4597; r.1 = true ∧ (-23541199677601546335) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb50_s68 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 4581 4597; r.1 = true ∧ (-77291901622692033160) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb50_s69 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 4580; r.1 = true ∧ (-215111222652975212339) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 4580 4581 4597 (-114278121352681632844) (-23541199677601546335) (-77291901622692033160) (by decide +kernel) eb50_s66 eb50_s67 eb50_s68
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb50_s70 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 4547 4580; r.1 = true ∧ (-95167703453172599924778) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb50_s71 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 4546; r.1 = true ∧ (-18925936206884861593760723) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 4546 4547 4580 (-18830553392209036018623606) (-215111222652975212339) (-95167703453172599924778) (by decide +kernel) eb50_s65 eb50_s69 eb50_s70
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb50_s72 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 4479 4546; r.1 = true ∧ (-78968456388139724829438638) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb50_s73 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 4478; r.1 = true ∧ (-246405685572434125107978329) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 4478 4479 4546 (-148511292977409538684778968) (-18925936206884861593760723) (-78968456388139724829438638) (by decide +kernel) eb50_s55 eb50_s71 eb50_s72
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb50_s74 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 4344 4478; r.1 = true ∧ (-446798049918306033015811006) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
def energyBlock50Lo : Int := (-1138136782543475155342818421)
theorem energyBlock50_ok : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 64 4343; r.1 = true ∧ energyBlock50Lo ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 63 4343 4344 4478 (-444933047052734997219029086) (-246405685572434125107978329) (-446798049918306033015811006) (by decide +kernel) eb50_s36 eb50_s73 eb50_s74
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

private theorem eb20_s0 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 1088 1629; r.1 = true ∧ (-237534295809995052408644864) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb20_s1 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 1359 1630; r.1 = true ∧ (-283656158322225094280953874) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb20_s2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 1494 1630; r.1 = true ∧ (-176233515655770230347180532) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb20_s3 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 58 1562 1630; r.1 = true ∧ (-903657141954730020706307680) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb20_s4 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 58 1595 1630; r.1 = true ∧ (-38187812540458446026234052) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb20_s5 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 1561 1630; r.1 = true ∧ (-941844954495188466732541732) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 58 1561 1630 1562 1595 (-903657141954730020706307680) (-38187812540458446026234052) (by decide +kernel) eb20_s3 eb20_s4
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb20_s6 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 1493 1630; r.1 = true ∧ (-1118078470150958697079722264) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 59 1493 1630 1494 1561 (-176233515655770230347180532) (-941844954495188466732541732) (by decide +kernel) eb20_s2 eb20_s5
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb20_s7 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 1358 1630; r.1 = true ∧ (-1401734628473183791360676138) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 60 1358 1630 1359 1493 (-283656158322225094280953874) (-1118078470150958697079722264) (by decide +kernel) eb20_s1 eb20_s6
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb20_s8 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 1358 1764; r.1 = true ∧ (-968572758787431853581041112) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb20_s9 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 1358 1629; r.1 = true ∧ (-2370307387260615644941717250) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 61 1358 1629 1630 1764 (-1401734628473183791360676138) (-968572758787431853581041112) (by decide +kernel) eb20_s7 eb20_s8
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb20_s10 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 1087 1629; r.1 = true ∧ (-2607841683070610697350362114) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 62 1087 1629 1088 1358 (-237534295809995052408644864) (-2370307387260615644941717250) (by decide +kernel) eb20_s0 eb20_s9
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb20_s11 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 1087 1899; r.1 = true ∧ (-3279449072253284479355575018) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
def energyBlock20Lo : Int := (-5887290755323895176705937132)
theorem energyBlock20_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 1087 1628; r.1 = true ∧ energyBlock20Lo ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 63 1087 1628 1629 1899 (-2607841683070610697350362114) (-3279449072253284479355575018) (by decide +kernel) eb20_s10 eb20_s11
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

def energyBlock44Lo : Int := (-805554876890729957392854230)
theorem energyBlock44_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 3798 4068; r.1 = true ∧ energyBlock44Lo ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)

end Trace86.Cert

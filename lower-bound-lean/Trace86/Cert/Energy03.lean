module

public import Trace86.Cert.Tree
import Trace86.Cert.Energy13

@[expose] public section

namespace Trace86.Cert

open Trace86.Fmm

private theorem eb60_s0 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5432; r.1 = true ∧ (-17077138933031557893854289) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb60_s1 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5439; r.1 = true ∧ (-2133138664248219565778423) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb60_s2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 5432 5439; r.1 = true ∧ (-9387725031363376341792984) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb60_s3 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5431; r.1 = true ∧ (-28598002628643153801425696) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 5431 5432 5439 (-17077138933031557893854289) (-2133138664248219565778423) (-9387725031363376341792984) (by decide +kernel) eb60_s0 eb60_s1 eb60_s2
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb60_s4 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5447; r.1 = true ∧ (-306487518957083269083770) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb60_s5 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5454; r.1 = true ∧ (-15224331754695289125121) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb60_s6 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 5447 5454; r.1 = true ∧ (-112798244534182182598460) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb60_s7 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5446; r.1 = true ∧ (-434510095245960740807351) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 5446 5447 5454 (-306487518957083269083770) (-15224331754695289125121) (-112798244534182182598460) (by decide +kernel) eb60_s4 eb60_s5 eb60_s6
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb60_s8 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 5431 5446; r.1 = true ∧ (-5292090474480185997160324) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb60_s9 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 5430; r.1 = true ∧ (-34324603198369300539393371) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 5430 5431 5446 (-28598002628643153801425696) (-434510095245960740807351) (-5292090474480185997160324) (by decide +kernel) eb60_s3 eb60_s7 eb60_s8
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb60_s10 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5463; r.1 = true ∧ (-498537795378125435541) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb60_s11 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5479; r.1 = true ∧ (-18657641287757205929) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb60_s12 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 5463 5479; r.1 = true ∧ (-149232635374501821472) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb60_s13 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 5462; r.1 = true ∧ (-666428072040384462942) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 5462 5463 5479 (-498537795378125435541) (-18657641287757205929) (-149232635374501821472) (by decide +kernel) eb60_s10 eb60_s11 eb60_s12
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb60_s14 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 5430 5462; r.1 = true ∧ (-211362415884768163526928) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb60_s15 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 5429; r.1 = true ∧ (-34536632042326109087383241) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 5429 5430 5462 (-34324603198369300539393371) (-666428072040384462942) (-211362415884768163526928) (by decide +kernel) eb60_s9 eb60_s13 eb60_s14
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb60_s16 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5497; r.1 = true ∧ (-3103556130548751131966) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb60_s17 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5514; r.1 = true ∧ (-80987027998931233987624) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb60_s18 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5521; r.1 = true ∧ (-6211339750649258525276766) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb60_s19 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 5514 5521; r.1 = true ∧ (-1099327314488158835276630) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb60_s20 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5513; r.1 = true ∧ (-7391654093136348594541020) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 5513 5514 5521 (-80987027998931233987624) (-6211339750649258525276766) (-1099327314488158835276630) (by decide +kernel) eb60_s17 eb60_s18 eb60_s19
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb60_s21 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 5497 5513; r.1 = true ∧ (-221796104345134955173296) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb60_s22 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 5496; r.1 = true ∧ (-7616553753612032300846282) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 5496 5497 5513 (-3103556130548751131966) (-7391654093136348594541020) (-221796104345134955173296) (by decide +kernel) eb60_s16 eb60_s20 eb60_s21
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb60_s23 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5531; r.1 = true ∧ (-6970003023281247120671234) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb60_s24 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5538; r.1 = true ∧ (-1452025441060873678946597) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb60_s25 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 5531 5538; r.1 = true ∧ (-5059332556322564816729398) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb60_s26 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5530; r.1 = true ∧ (-13481361020664685616347229) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 5530 5531 5538 (-6970003023281247120671234) (-1452025441060873678946597) (-5059332556322564816729398) (by decide +kernel) eb60_s23 eb60_s24 eb60_s25
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb60_s27 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5547; r.1 = true ∧ (-62500001262950403218242) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb60_s28 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5554; r.1 = true ∧ (-2671915488726833481316) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb60_s29 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 5547 5554; r.1 = true ∧ (-21741037688916728845614) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb60_s30 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5546; r.1 = true ∧ (-86912954440593965545172) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 5546 5547 5554 (-62500001262950403218242) (-2671915488726833481316) (-21741037688916728845614) (by decide +kernel) eb60_s27 eb60_s28 eb60_s29
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb60_s31 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 5530 5546; r.1 = true ∧ (-1633548462827358695537960) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb60_s32 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 5529; r.1 = true ∧ (-15201822437932638277430361) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 5529 5530 5546 (-13481361020664685616347229) (-86912954440593965545172) (-1633548462827358695537960) (by decide +kernel) eb60_s26 eb60_s30 eb60_s31
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb60_s33 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 5496 5529; r.1 = true ∧ (-16829590230144656681669972) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb60_s34 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 5495; r.1 = true ∧ (-39647966421689327259946615) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 5495 5496 5529 (-7616553753612032300846282) (-15201822437932638277430361) (-16829590230144656681669972) (by decide +kernel) eb60_s22 eb60_s32 eb60_s33
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb60_s35 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 5429 5495; r.1 = true ∧ (-54022041782218415622401152) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb60_s36 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 5428; r.1 = true ∧ (-128206640246233851969731008) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 5428 5429 5495 (-34536632042326109087383241) (-39647966421689327259946615) (-54022041782218415622401152) (by decide +kernel) eb60_s15 eb60_s34 eb60_s35
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb60_s37 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5565; r.1 = true ∧ (-29992112449875954746) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb60_s38 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5582; r.1 = true ∧ (-5501953708269572524842) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb60_s39 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5589; r.1 = true ∧ (-234184961686357940441035) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb60_s40 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 5582 5589; r.1 = true ∧ (-59183962786967278422800) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb60_s41 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5581; r.1 = true ∧ (-298870878181594791388677) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 5581 5582 5589 (-5501953708269572524842) (-234184961686357940441035) (-59183962786967278422800) (by decide +kernel) eb60_s38 eb60_s39 eb60_s40
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb60_s42 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 5565 5581; r.1 = true ∧ (-4929763790358140287718) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb60_s43 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 5564; r.1 = true ∧ (-303830634084402807631141) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 5564 5565 5581 (-29992112449875954746) (-298870878181594791388677) (-4929763790358140287718) (by decide +kernel) eb60_s37 eb60_s41 eb60_s42
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb60_s44 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5599; r.1 = true ∧ (-2527956812030551062927044) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb60_s45 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5606; r.1 = true ∧ (-14670182549873718778952533) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb60_s46 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 5599 5606; r.1 = true ∧ (-9525242889881110002849314) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb60_s47 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5598; r.1 = true ∧ (-26723382251785379844728891) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 5598 5599 5606 (-2527956812030551062927044) (-14670182549873718778952533) (-9525242889881110002849314) (by decide +kernel) eb60_s44 eb60_s45 eb60_s46
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb60_s48 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5615; r.1 = true ∧ (-28375509805365568321804498) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb60_s49 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5622; r.1 = true ∧ (-49688791605540446659842426) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb60_s50 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 5615 5622; r.1 = true ∧ (-56678364142407739698127890) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb60_s51 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5614; r.1 = true ∧ (-134742665553313754679774814) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 5614 5615 5622 (-28375509805365568321804498) (-49688791605540446659842426) (-56678364142407739698127890) (by decide +kernel) eb60_s48 eb60_s49 eb60_s50
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb60_s52 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 5598 5614; r.1 = true ∧ (-88044820185703696403183704) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb60_s53 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 5597; r.1 = true ∧ (-249510867990802830927687409) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 5597 5598 5614 (-26723382251785379844728891) (-134742665553313754679774814) (-88044820185703696403183704) (by decide +kernel) eb60_s47 eb60_s51 eb60_s52
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb60_s54 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 5564 5597; r.1 = true ∧ (-11516438975673510341285336) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb60_s55 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 5563; r.1 = true ∧ (-261331137600560744076603886) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 5563 5564 5597 (-303830634084402807631141) (-249510867990802830927687409) (-11516438975673510341285336) (by decide +kernel) eb60_s43 eb60_s53 eb60_s54
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb60_s56 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5633; r.1 = true ∧ (-38187530376650446407904204) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb60_s57 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5640; r.1 = true ∧ (-44407712152435084336608106) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb60_s58 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 5633 5640; r.1 = true ∧ (-61889277231232422759817704) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb60_s59 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5632; r.1 = true ∧ (-144484519760317953504330014) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 5632 5633 5640 (-38187530376650446407904204) (-44407712152435084336608106) (-61889277231232422759817704) (by decide +kernel) eb60_s56 eb60_s57 eb60_s58
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb60_s60 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5649; r.1 = true ∧ (-33021241170659002073842589) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb60_s61 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5656; r.1 = true ∧ (-36699867650868539171301583) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb60_s62 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 5649 5656; r.1 = true ∧ (-52332662866936646183388784) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb60_s63 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5648; r.1 = true ∧ (-122053771688464187428532956) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 5648 5649 5656 (-33021241170659002073842589) (-36699867650868539171301583) (-52332662866936646183388784) (by decide +kernel) eb60_s60 eb60_s61 eb60_s62
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb60_s64 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 5632 5648; r.1 = true ∧ (-190363013761719062328267520) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb60_s65 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 5631; r.1 = true ∧ (-456901305210501203261130490) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 5631 5632 5648 (-144484519760317953504330014) (-122053771688464187428532956) (-190363013761719062328267520) (by decide +kernel) eb60_s59 eb60_s63 eb60_s64
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb60_s66 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5666; r.1 = true ∧ (-25485328979077132388522000) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb60_s67 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5673; r.1 = true ∧ (-8366100857109309672877293) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb60_s68 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 5666 5673; r.1 = true ∧ (-22201581732204590740006930) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb60_s69 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5665; r.1 = true ∧ (-56053011568391032801406223) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 5665 5666 5673 (-25485328979077132388522000) (-8366100857109309672877293) (-22201581732204590740006930) (by decide +kernel) eb60_s66 eb60_s67 eb60_s68
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb60_s70 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5682; r.1 = true ∧ (-1004386054962404689570660) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb60_s71 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5689; r.1 = true ∧ (-76396847986656884690213) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb60_s72 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 5682 5689; r.1 = true ∧ (-447044527664868423155664) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb60_s73 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5681; r.1 = true ∧ (-1527827430613929997416537) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 5681 5682 5689 (-1004386054962404689570660) (-76396847986656884690213) (-447044527664868423155664) (by decide +kernel) eb60_s70 eb60_s71 eb60_s72
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb60_s74 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 5665 5681; r.1 = true ∧ (-13455714700777930600192154) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb60_s75 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 5664; r.1 = true ∧ (-71036553699782893399014914) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 5664 5665 5681 (-56053011568391032801406223) (-1527827430613929997416537) (-13455714700777930600192154) (by decide +kernel) eb60_s69 eb60_s73 eb60_s74
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb60_s76 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 5631 5664; r.1 = true ∧ (-246539603516425883493149850) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb60_s77 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 5630; r.1 = true ∧ (-774477462426709980153295254) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 5630 5631 5664 (-456901305210501203261130490) (-71036553699782893399014914) (-246539603516425883493149850) (by decide +kernel) eb60_s65 eb60_s75 eb60_s76
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb60_s78 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 5563 5630; r.1 = true ∧ (-601892792102573599601602408) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb60_s79 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 5562; r.1 = true ∧ (-1637701392129844323831501548) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 5562 5563 5630 (-261331137600560744076603886) (-774477462426709980153295254) (-601892792102573599601602408) (by decide +kernel) eb60_s55 eb60_s77 eb60_s78
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb60_s80 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 5428 5564; r.1 = true ∧ (-8361252165778260275782740) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb60_s81 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 5428 5597; r.1 = true ∧ (-248760370428255590660430644) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb60_s82 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 5428 5563; r.1 = true ∧ (-257121622594033850936213384) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 61 5428 5563 5564 5597 (-8361252165778260275782740) (-248760370428255590660430644) (by decide +kernel) eb60_s80 eb60_s81
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb60_s83 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 5428 5630; r.1 = true ∧ (-328520097399956345294311878) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb60_s84 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 5428 5562; r.1 = true ∧ (-585641719993990196230525262) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 62 5428 5562 5563 5630 (-257121622594033850936213384) (-328520097399956345294311878) (by decide +kernel) eb60_s82 eb60_s83
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
def energyBlock60Lo : Int := (-2351549752370068372031757818)
theorem energyBlock60_ok : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 64 5427; r.1 = true ∧ energyBlock60Lo ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 63 5427 5428 5562 (-128206640246233851969731008) (-1637701392129844323831501548) (-585641719993990196230525262) (by decide +kernel) eb60_s36 eb60_s79 eb60_s84
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

private theorem eb17_s0 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1633; r.1 = true ∧ (-21296047062412690410) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb17_s1 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1648; r.1 = true ∧ (-618083193550298982010) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb17_s2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 1633 1648; r.1 = true ∧ (-187064207013802099664) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb17_s3 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 1632; r.1 = true ∧ (-826443447626513772084) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 1632 1633 1648 (-21296047062412690410) (-618083193550298982010) (-187064207013802099664) (by decide +kernel) eb17_s0 eb17_s1 eb17_s2
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb17_s4 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1666; r.1 = true ∧ (-50672668367048871727051) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb17_s5 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1673; r.1 = true ∧ (-1072353693589051419201966) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb17_s6 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 1666 1673; r.1 = true ∧ (-389159098075747721585202) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb17_s7 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1665; r.1 = true ∧ (-1512185460031848012514219) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 1665 1666 1673 (-50672668367048871727051) (-1072353693589051419201966) (-389159098075747721585202) (by decide +kernel) eb17_s4 eb17_s5 eb17_s6
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb17_s8 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1682; r.1 = true ∧ (-13368353742922221537833573) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb17_s9 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1689; r.1 = true ∧ (-24866519714665784254202205) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb17_s10 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 1682 1689; r.1 = true ∧ (-29365265384578411914824094) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb17_s11 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1681; r.1 = true ∧ (-67600138842166417706859872) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 1681 1682 1689 (-13368353742922221537833573) (-24866519714665784254202205) (-29365265384578411914824094) (by decide +kernel) eb17_s8 eb17_s9 eb17_s10
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb17_s12 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 1665 1681; r.1 = true ∧ (-15672194845907186756930736) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb17_s13 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 1664; r.1 = true ∧ (-84784519148105452476304827) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 1664 1665 1681 (-1512185460031848012514219) (-67600138842166417706859872) (-15672194845907186756930736) (by decide +kernel) eb17_s7 eb17_s11 eb17_s12
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb17_s14 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 1632 1664; r.1 = true ∧ (-372003121097831186307506) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb17_s15 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 1631; r.1 = true ∧ (-85157348712650910176384417) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 1631 1632 1664 (-826443447626513772084) (-84784519148105452476304827) (-372003121097831186307506) (by decide +kernel) eb17_s3 eb17_s13 eb17_s14
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb17_s16 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1700; r.1 = true ∧ (-4195909858110391460658966) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb17_s17 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1707; r.1 = true ∧ (-476834056555242845376591) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb17_s18 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 1700 1707; r.1 = true ∧ (-2328019675841265838839232) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb17_s19 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1699; r.1 = true ∧ (-7000763590506900144874789) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 1699 1700 1707 (-4195909858110391460658966) (-476834056555242845376591) (-2328019675841265838839232) (by decide +kernel) eb17_s16 eb17_s17 eb17_s18
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb17_s20 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1715; r.1 = true ∧ (-22160640652348207421923) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb17_s21 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 1699 1715; r.1 = true ∧ (-616702132816156379286354) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb17_s22 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 1698; r.1 = true ∧ (-7639626363975404731583066) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 1698 1699 1715 (-7000763590506900144874789) (-22160640652348207421923) (-616702132816156379286354) (by decide +kernel) eb17_s19 eb17_s20 eb17_s21
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb17_s23 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1732; r.1 = true ∧ (-33515096205880503792) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb17_s24 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1749; r.1 = true ∧ (-1103061088056566537247) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb17_s25 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1756; r.1 = true ∧ (-238143846775004617019466) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb17_s26 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 1749 1756; r.1 = true ∧ (-26685800626162009728052) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb17_s27 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1748; r.1 = true ∧ (-265932708489223193284765) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 1748 1749 1756 (-1103061088056566537247) (-238143846775004617019466) (-26685800626162009728052) (by decide +kernel) eb17_s24 eb17_s25 eb17_s26
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb17_s28 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 1732 1748; r.1 = true ∧ (-5082342820822966843674) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb17_s29 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 1731; r.1 = true ∧ (-271048566406252040632231) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 1731 1732 1748 (-33515096205880503792) (-265932708489223193284765) (-5082342820822966843674) (by decide +kernel) eb17_s23 eb17_s27 eb17_s28
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb17_s30 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 1698 1731; r.1 = true ∧ (-2202889052747289547808410) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb17_s31 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 1697; r.1 = true ∧ (-10113563983128946320023707) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 1697 1698 1731 (-7639626363975404731583066) (-271048566406252040632231) (-2202889052747289547808410) (by decide +kernel) eb17_s22 eb17_s29 eb17_s30
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb17_s32 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 1631 1697; r.1 = true ∧ (-46176791153498457837568866) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb17_s33 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 1630; r.1 = true ∧ (-141447703849278314333976990) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 1630 1631 1697 (-85157348712650910176384417) (-10113563983128946320023707) (-46176791153498457837568866) (by decide +kernel) eb17_s15 eb17_s31 eb17_s32
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb17_s34 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1768; r.1 = true ∧ (-2249904156482827757144212) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb17_s35 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1775; r.1 = true ∧ (-17073359829321980564527220) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb17_s36 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 1768 1775; r.1 = true ∧ (-9959235404502039446114208) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb17_s37 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1767; r.1 = true ∧ (-29282499390306847767785640) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 1767 1768 1775 (-2249904156482827757144212) (-17073359829321980564527220) (-9959235404502039446114208) (by decide +kernel) eb17_s34 eb17_s35 eb17_s36
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb17_s38 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1784; r.1 = true ∧ (-5360659912614251736316941) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb17_s39 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1791; r.1 = true ∧ (-2761553763775305557811536) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb17_s40 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 1784 1791; r.1 = true ∧ (-6253411283814933514556058) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb17_s41 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1783; r.1 = true ∧ (-14375624960204490808684535) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 1783 1784 1791 (-5360659912614251736316941) (-2761553763775305557811536) (-6253411283814933514556058) (by decide +kernel) eb17_s38 eb17_s39 eb17_s40
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb17_s42 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 1767 1783; r.1 = true ∧ (-32616411443046156107710356) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb17_s43 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 1766; r.1 = true ∧ (-76274535793557494684180531) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 1766 1767 1783 (-29282499390306847767785640) (-14375624960204490808684535) (-32616411443046156107710356) (by decide +kernel) eb17_s37 eb17_s41 eb17_s42
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb17_s44 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1801; r.1 = true ∧ (-108251247405958345550198) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb17_s45 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1808; r.1 = true ∧ (-2254287284186931323512) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb17_s46 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 1801 1808; r.1 = true ∧ (-25693833732749575266436) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb17_s47 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1800; r.1 = true ∧ (-136199368422894852140146) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 1800 1801 1808 (-108251247405958345550198) (-2254287284186931323512) (-25693833732749575266436) (by decide +kernel) eb17_s44 eb17_s45 eb17_s46
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb17_s48 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1816; r.1 = true ∧ (-20044287606514271944) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb17_s49 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 1800 1816; r.1 = true ∧ (-2735369308403565260002) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb17_s50 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 1799; r.1 = true ∧ (-138954782018904931672092) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 1799 1800 1816 (-136199368422894852140146) (-20044287606514271944) (-2735369308403565260002) (by decide +kernel) eb17_s47 eb17_s48 eb17_s49
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb17_s51 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 1766 1799; r.1 = true ∧ (-4727412266522798843816942) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb17_s52 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 1765; r.1 = true ∧ (-81140902842099198459669565) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 1765 1766 1799 (-76274535793557494684180531) (-138954782018904931672092) (-4727412266522798843816942) (by decide +kernel) eb17_s43 eb17_s50 eb17_s51
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb17_s53 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1834; r.1 = true ∧ (-5138849161841191394) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb17_s54 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1850; r.1 = true ∧ (-3312253292996001676) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb17_s55 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 1834 1850; r.1 = true ∧ (-5794000590089578698) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb17_s56 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 1833; r.1 = true ∧ (-14245103044926771768) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 1833 1834 1850 (-5138849161841191394) (-3312253292996001676) (-5794000590089578698) (by decide +kernel) eb17_s53 eb17_s54 eb17_s55
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb17_s57 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1867; r.1 = true ∧ (-5864987879205691012) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb17_s58 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1883; r.1 = true ∧ (-17616039270442228917) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb17_s59 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 1867 1883; r.1 = true ∧ (-14836961732312788672) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb17_s60 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 1866; r.1 = true ∧ (-38317988881960708601) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 1866 1867 1883 (-5864987879205691012) (-17616039270442228917) (-14836961732312788672) (by decide +kernel) eb17_s57 eb17_s58 eb17_s59
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb17_s61 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 1833 1866; r.1 = true ∧ (-26352296435055725196) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb17_s62 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 1832; r.1 = true ∧ (-78915388361943205565) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 1832 1833 1866 (-14245103044926771768) (-38317988881960708601) (-26352296435055725196) (by decide +kernel) eb17_s56 eb17_s60 eb17_s61
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb17_s63 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 1765 1832; r.1 = true ∧ (-88768351136828372887954) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb17_s64 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 1764; r.1 = true ∧ (-81229750108624388775763084) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 1764 1765 1832 (-81140902842099198459669565) (-78915388361943205565) (-88768351136828372887954) (by decide +kernel) eb17_s52 eb17_s62 eb17_s63
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb17_s65 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 1630 1765; r.1 = true ∧ (-164012386823937868051724902) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb17_s66 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 1630 1832; r.1 = true ∧ (-107606120892574014115998) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb17_s67 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 1630 1764; r.1 = true ∧ (-164119992944830442065840900) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 62 1630 1764 1765 1832 (-164012386823937868051724902) (-107606120892574014115998) (by decide +kernel) eb17_s65 eb17_s66
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
def energyBlock17Lo : Int := (-386797446902733145175580974)
theorem energyBlock17_ok : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 64 1629; r.1 = true ∧ energyBlock17Lo ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 63 1629 1630 1764 (-141447703849278314333976990) (-81229750108624388775763084) (-164119992944830442065840900) (by decide +kernel) eb17_s33 eb17_s64 eb17_s67
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

private theorem eb57_s0 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 4342 5426; r.1 = true ∧ (-1102914164168529483448906288) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb57_s1 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 4884 5427; r.1 = true ∧ (-1676621596580001856716723892) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb57_s2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 5154 5428; r.1 = true ∧ (-424607770357001224793158438) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb57_s3 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 5154 5562; r.1 = true ∧ (-1284492268958673209145517308) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb57_s4 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 5154 5427; r.1 = true ∧ (-1709100039315674433938675746) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 59 5154 5427 5428 5562 (-424607770357001224793158438) (-1284492268958673209145517308) (by decide +kernel) eb57_s2 eb57_s3
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb57_s5 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 4883 5427; r.1 = true ∧ (-3385721635895676290655399638) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 60 4883 5427 4884 5154 (-1676621596580001856716723892) (-1709100039315674433938675746) (by decide +kernel) eb57_s1 eb57_s4
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb57_s6 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 4883 5697; r.1 = true ∧ (-262720102100621568353080344) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb57_s7 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 4883 5426; r.1 = true ∧ (-3648441737996297859008479982) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 61 4883 5426 5427 5697 (-3385721635895676290655399638) (-262720102100621568353080344) (by decide +kernel) eb57_s5 eb57_s6
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb57_s8 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 4341 5426; r.1 = true ∧ (-4751355902164827342457386270) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 62 4341 5426 4342 4883 (-1102914164168529483448906288) (-3648441737996297859008479982) (by decide +kernel) eb57_s0 eb57_s7
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb57_s9 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 4341 5967; r.1 = true ∧ (-134481770973207312365421962) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
def energyBlock57Lo : Int := (-4885837673138034654822808232)
theorem energyBlock57_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 4341 5425; r.1 = true ∧ energyBlock57Lo ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 63 4341 5425 5426 5967 (-4751355902164827342457386270) (-134481770973207312365421962) (by decide +kernel) eb57_s8 eb57_s9
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

private theorem eb71_s0 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 6513 6782; r.1 = true ∧ (-1091134186083189068536384072) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb71_s1 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 6647 6783; r.1 = true ∧ (-448971247299581860126280834) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb71_s2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 6647 6917; r.1 = true ∧ (-208747467788751769447174314) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb71_s3 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 6647 6782; r.1 = true ∧ (-657718715088333629573455148) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 62 6647 6782 6783 6917 (-448971247299581860126280834) (-208747467788751769447174314) (by decide +kernel) eb71_s1 eb71_s2
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
def energyBlock71Lo : Int := (-1748852901171522698109839220)
theorem energyBlock71_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 6512 6782; r.1 = true ∧ energyBlock71Lo ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 63 6512 6782 6513 6647 (-1091134186083189068536384072) (-657718715088333629573455148) (by decide +kernel) eb71_s0 eb71_s3
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

end Trace86.Cert

module

public import Trace86.Cert.Tree

@[expose] public section

namespace Trace86.Cert

open Trace86.Fmm

private theorem eb60_s0 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5432; r.1 = true ∧ (-17077138933031365972636803) ≤ r.2.1 := by decide +kernel
private theorem eb60_s1 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5439; r.1 = true ∧ (-2133138664248142003055021) ≤ r.2.1 := by decide +kernel
private theorem eb60_s2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 5432 5439; r.1 = true ∧ (-9387725031362034214502390) ≤ r.2.1 := by decide +kernel
private theorem eb60_s3 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5431; r.1 = true ∧ (-28598002628641542190194214) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 5431 5432 5439 (-17077138933031365972636803) (-2133138664248142003055021) (-9387725031362034214502390) (by decide +kernel) eb60_s0 eb60_s1 eb60_s2
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb60_s4 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5447; r.1 = true ∧ (-306487518956922133502160) ≤ r.2.1 := by decide +kernel
private theorem eb60_s5 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5454; r.1 = true ∧ (-15224331754311458031369) ≤ r.2.1 := by decide +kernel
private theorem eb60_s6 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 5447 5454; r.1 = true ∧ (-112798244533436923838924) ≤ r.2.1 := by decide +kernel
private theorem eb60_s7 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5446; r.1 = true ∧ (-434510095244670515372453) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 5446 5447 5454 (-306487518956922133502160) (-15224331754311458031369) (-112798244533436923838924) (by decide +kernel) eb60_s4 eb60_s5 eb60_s6
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb60_s8 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 5431 5446; r.1 = true ∧ (-5292090474476741050987326) ≤ r.2.1 := by decide +kernel
private theorem eb60_s9 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 5430; r.1 = true ∧ (-34324603198362953756553993) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 5430 5431 5446 (-28598002628641542190194214) (-434510095244670515372453) (-5292090474476741050987326) (by decide +kernel) eb60_s3 eb60_s7 eb60_s8
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb60_s10 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5463; r.1 = true ∧ (-498537794761109080879) ≤ r.2.1 := by decide +kernel
private theorem eb60_s11 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5479; r.1 = true ∧ (-18657641281369049655) ≤ r.2.1 := by decide +kernel
private theorem eb60_s12 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 5463 5479; r.1 = true ∧ (-149232635272073484900) ≤ r.2.1 := by decide +kernel
private theorem eb60_s13 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 5462; r.1 = true ∧ (-666428071314551615434) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 5462 5463 5479 (-498537794761109080879) (-18657641281369049655) (-149232635272073484900) (by decide +kernel) eb60_s10 eb60_s11 eb60_s12
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb60_s14 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 5430 5462; r.1 = true ∧ (-211362415877862957979132) ≤ r.2.1 := by decide +kernel
private theorem eb60_s15 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 5429; r.1 = true ∧ (-34536632042312131266148559) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 5429 5430 5462 (-34324603198362953756553993) (-666428071314551615434) (-211362415877862957979132) (by decide +kernel) eb60_s9 eb60_s13 eb60_s14
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb60_s16 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5497; r.1 = true ∧ (-3103556130278604571002) ≤ r.2.1 := by decide +kernel
private theorem eb60_s17 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5514; r.1 = true ∧ (-80987027998853667596146) ≤ r.2.1 := by decide +kernel
private theorem eb60_s18 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5521; r.1 = true ∧ (-6211339750648982599784876) ≤ r.2.1 := by decide +kernel
private theorem eb60_s19 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 5514 5521; r.1 = true ∧ (-1099327314487388920033102) ≤ r.2.1 := by decide +kernel
private theorem eb60_s20 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5513; r.1 = true ∧ (-7391654093135225187414124) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 5513 5514 5521 (-80987027998853667596146) (-6211339750648982599784876) (-1099327314487388920033102) (by decide +kernel) eb60_s17 eb60_s18 eb60_s19
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb60_s21 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 5497 5513; r.1 = true ∧ (-221796104343271823864970) ≤ r.2.1 := by decide +kernel
private theorem eb60_s22 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 5496; r.1 = true ∧ (-7616553753608775615850096) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 5496 5497 5513 (-3103556130278604571002) (-7391654093135225187414124) (-221796104343271823864970) (by decide +kernel) eb60_s16 eb60_s20 eb60_s21
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb60_s23 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5531; r.1 = true ∧ (-6970003023281055197767054) ≤ r.2.1 := by decide +kernel
private theorem eb60_s24 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5538; r.1 = true ∧ (-1452025441060601535885119) ≤ r.2.1 := by decide +kernel
private theorem eb60_s25 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 5531 5538; r.1 = true ∧ (-5059332556321628886083310) ≤ r.2.1 := by decide +kernel
private theorem eb60_s26 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5530; r.1 = true ∧ (-13481361020663285619735483) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 5530 5531 5538 (-6970003023281055197767054) (-1452025441060601535885119) (-5059332556321628886083310) (by decide +kernel) eb60_s23 eb60_s24 eb60_s25
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb60_s27 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5547; r.1 = true ∧ (-62500001262827605790916) ≤ r.2.1 := by decide +kernel
private theorem eb60_s28 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5554; r.1 = true ∧ (-2671915488381062745912) ≤ r.2.1 := by decide +kernel
private theorem eb60_s29 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 5547 5554; r.1 = true ∧ (-21741037687880426158892) ≤ r.2.1 := by decide +kernel
private theorem eb60_s30 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5546; r.1 = true ∧ (-86912954439089094695720) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 5546 5547 5554 (-62500001262827605790916) (-2671915488381062745912) (-21741037687880426158892) (by decide +kernel) eb60_s27 eb60_s28 eb60_s29
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb60_s31 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 5530 5546; r.1 = true ∧ (-1633548462823752350009290) ≤ r.2.1 := by decide +kernel
private theorem eb60_s32 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 5529; r.1 = true ∧ (-15201822437926127064440493) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 5529 5530 5546 (-13481361020663285619735483) (-86912954439089094695720) (-1633548462823752350009290) (by decide +kernel) eb60_s26 eb60_s30 eb60_s31
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb60_s33 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 5496 5529; r.1 = true ∧ (-16829590230140660550899436) ≤ r.2.1 := by decide +kernel
private theorem eb60_s34 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 5495; r.1 = true ∧ (-39647966421675563231190025) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 5495 5496 5529 (-7616553753608775615850096) (-15201822437926127064440493) (-16829590230140660550899436) (by decide +kernel) eb60_s22 eb60_s32 eb60_s33
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb60_s35 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 5429 5495; r.1 = true ∧ (-54022041782199033640658810) ≤ r.2.1 := by decide +kernel
private theorem eb60_s36 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 5428; r.1 = true ∧ (-128206640246186728137997394) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 5428 5429 5495 (-34536632042312131266148559) (-39647966421675563231190025) (-54022041782199033640658810) (by decide +kernel) eb60_s15 eb60_s34 eb60_s35
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb60_s37 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5565; r.1 = true ∧ (-29992112421702031176) ≤ r.2.1 := by decide +kernel
private theorem eb60_s38 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5582; r.1 = true ∧ (-5501953708153642244522) ≤ r.2.1 := by decide +kernel
private theorem eb60_s39 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5589; r.1 = true ∧ (-234184961686151573180827) ≤ r.2.1 := by decide +kernel
private theorem eb60_s40 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 5582 5589; r.1 = true ∧ (-59183962786063007080306) ≤ r.2.1 := by decide +kernel
private theorem eb60_s41 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5581; r.1 = true ∧ (-298870878180368222505655) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 5581 5582 5589 (-5501953708153642244522) (-234184961686151573180827) (-59183962786063007080306) (by decide +kernel) eb60_s38 eb60_s39 eb60_s40
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb60_s42 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 5565 5581; r.1 = true ∧ (-4929763789373044847206) ≤ r.2.1 := by decide +kernel
private theorem eb60_s43 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 5564; r.1 = true ∧ (-303830634082162969384037) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 5564 5565 5581 (-29992112421702031176) (-298870878180368222505655) (-4929763789373044847206) (by decide +kernel) eb60_s37 eb60_s41 eb60_s42
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb60_s44 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5599; r.1 = true ∧ (-2527956812030359141233900) ≤ r.2.1 := by decide +kernel
private theorem eb60_s45 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5606; r.1 = true ∧ (-14670182549873488744501599) ≤ r.2.1 := by decide +kernel
private theorem eb60_s46 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 5599 5606; r.1 = true ∧ (-9525242889880393452532458) ≤ r.2.1 := by decide +kernel
private theorem eb60_s47 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5598; r.1 = true ∧ (-26723382251784241338267957) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 5598 5599 5606 (-2527956812030359141233900) (-14670182549873488744501599) (-9525242889880393452532458) (by decide +kernel) eb60_s44 eb60_s45 eb60_s46
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb60_s48 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5615; r.1 = true ∧ (-28375509805365414964928112) ≤ r.2.1 := by decide +kernel
private theorem eb60_s49 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5622; r.1 = true ∧ (-49688791605540216619438304) ≤ r.2.1 := by decide +kernel
private theorem eb60_s50 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 5615 5622; r.1 = true ∧ (-56678364142406773227426950) ≤ r.2.1 := by decide +kernel
private theorem eb60_s51 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5614; r.1 = true ∧ (-134742665553312404811793366) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 5614 5615 5622 (-28375509805365414964928112) (-49688791605540216619438304) (-56678364142406773227426950) (by decide +kernel) eb60_s48 eb60_s49 eb60_s50
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb60_s52 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 5598 5614; r.1 = true ∧ (-88044820185700702110618568) ≤ r.2.1 := by decide +kernel
private theorem eb60_s53 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 5597; r.1 = true ∧ (-249510867990797348260679891) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 5597 5598 5614 (-26723382251784241338267957) (-134742665553312404811793366) (-88044820185700702110618568) (by decide +kernel) eb60_s47 eb60_s51 eb60_s52
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb60_s54 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 5564 5597; r.1 = true ∧ (-11516438975665382259363594) ≤ r.2.1 := by decide +kernel
private theorem eb60_s55 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 5563; r.1 = true ∧ (-261331137600544893489427522) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 5563 5564 5597 (-303830634082162969384037) (-249510867990797348260679891) (-11516438975665382259363594) (by decide +kernel) eb60_s43 eb60_s53 eb60_s54
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb60_s56 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5633; r.1 = true ∧ (-38187530376650293046391672) ≤ r.2.1 := by decide +kernel
private theorem eb60_s57 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5640; r.1 = true ∧ (-44407712152434854297055036) ≤ r.2.1 := by decide +kernel
private theorem eb60_s58 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 5633 5640; r.1 = true ∧ (-61889277231231310483246514) ≤ r.2.1 := by decide +kernel
private theorem eb60_s59 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5632; r.1 = true ∧ (-144484519760316457826693222) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 5632 5633 5640 (-38187530376650293046391672) (-44407712152434854297055036) (-61889277231231310483246514) (by decide +kernel) eb60_s56 eb60_s57 eb60_s58
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb60_s60 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5649; r.1 = true ∧ (-33021241170658848713200133) ≤ r.2.1 := by decide +kernel
private theorem eb60_s61 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5656; r.1 = true ∧ (-36699867650868309132984583) ≤ r.2.1 := by decide +kernel
private theorem eb60_s62 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 5649 5656; r.1 = true ∧ (-52332662866935533906663856) ≤ r.2.1 := by decide +kernel
private theorem eb60_s63 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5648; r.1 = true ∧ (-122053771688462691752848572) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 5648 5649 5656 (-33021241170658848713200133) (-36699867650868309132984583) (-52332662866935533906663856) (by decide +kernel) eb60_s60 eb60_s61 eb60_s62
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb60_s64 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 5632 5648; r.1 = true ∧ (-190363013761715512124070008) ≤ r.2.1 := by decide +kernel
private theorem eb60_s65 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 5631; r.1 = true ∧ (-456901305210494661703611802) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 5631 5632 5648 (-144484519760316457826693222) (-122053771688462691752848572) (-190363013761715512124070008) (by decide +kernel) eb60_s59 eb60_s63 eb60_s64
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb60_s66 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5666; r.1 = true ∧ (-25485328979076979029164418) ≤ r.2.1 := by decide +kernel
private theorem eb60_s67 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5673; r.1 = true ∧ (-8366100857109041305977819) ≤ r.2.1 := by decide +kernel
private theorem eb60_s68 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 5666 5673; r.1 = true ∧ (-22201581732203593246515944) ≤ r.2.1 := by decide +kernel
private theorem eb60_s69 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5665; r.1 = true ∧ (-56053011568389613581658181) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 5665 5666 5673 (-25485328979076979029164418) (-8366100857109041305977819) (-22201581732203593246515944) (by decide +kernel) eb60_s66 eb60_s67 eb60_s68
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb60_s70 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5682; r.1 = true ∧ (-1004386054962327127004712) ≤ r.2.1 := by decide +kernel
private theorem eb60_s71 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5689; r.1 = true ∧ (-76396847986460969579811) ≤ r.2.1 := by decide +kernel
private theorem eb60_s72 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 5682 5689; r.1 = true ∧ (-447044527663848344878622) ≤ r.2.1 := by decide +kernel
private theorem eb60_s73 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5681; r.1 = true ∧ (-1527827430612636441463145) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 5681 5682 5689 (-1004386054962327127004712) (-76396847986460969579811) (-447044527663848344878622) (by decide +kernel) eb60_s70 eb60_s71 eb60_s72
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb60_s74 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 5665 5681; r.1 = true ∧ (-13455714700774590427483342) ≤ r.2.1 := by decide +kernel
private theorem eb60_s75 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 5664; r.1 = true ∧ (-71036553699776840450604668) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 5664 5665 5681 (-56053011568389613581658181) (-1527827430612636441463145) (-13455714700774590427483342) (by decide +kernel) eb60_s69 eb60_s73 eb60_s74
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb60_s76 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 5631 5664; r.1 = true ∧ (-246539603516419443364415272) ≤ r.2.1 := by decide +kernel
private theorem eb60_s77 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 5630; r.1 = true ∧ (-774477462426690945518631742) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 5630 5631 5664 (-456901305210494661703611802) (-71036553699776840450604668) (-246539603516419443364415272) (by decide +kernel) eb60_s65 eb60_s75 eb60_s76
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb60_s78 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 5563 5630; r.1 = true ∧ (-601892792102556587015329206) ≤ r.2.1 := by decide +kernel
private theorem eb60_s79 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 5562; r.1 = true ∧ (-1637701392129792426023388470) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 5562 5563 5630 (-261331137600544893489427522) (-774477462426690945518631742) (-601892792102556587015329206) (by decide +kernel) eb60_s55 eb60_s77 eb60_s78
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb60_s80 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 5428 5564; r.1 = true ∧ (-8361252165764053444173498) ≤ r.2.1 := by decide +kernel
private theorem eb60_s81 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 5428 5597; r.1 = true ∧ (-248760370428231407588750584) ≤ r.2.1 := by decide +kernel
private theorem eb60_s82 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 5428 5563; r.1 = true ∧ (-257121622593995461032924082) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 61 5428 5563 5564 5597 (-8361252165764053444173498) (-248760370428231407588750584) (by decide +kernel) eb60_s80 eb60_s81
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb60_s83 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 5428 5630; r.1 = true ∧ (-328520097399927742564002338) ≤ r.2.1 := by decide +kernel
private theorem eb60_s84 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 5428 5562; r.1 = true ∧ (-585641719993923203596926420) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 62 5428 5562 5563 5630 (-257121622593995461032924082) (-328520097399927742564002338) (by decide +kernel) eb60_s82 eb60_s83
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
def energyBlock60Lo : Int := (-2351549752369902357758312284)
theorem energyBlock60_ok : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 64 5427; r.1 = true ∧ energyBlock60Lo ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 63 5427 5428 5562 (-128206640246186728137997394) (-1637701392129792426023388470) (-585641719993923203596926420) (by decide +kernel) eb60_s36 eb60_s79 eb60_s84
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

private theorem eb17_s0 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1633; r.1 = true ∧ (-21296047057064537770) ≤ r.2.1 := by decide +kernel
private theorem eb17_s1 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1648; r.1 = true ∧ (-618083193210303059936) ≤ r.2.1 := by decide +kernel
private theorem eb17_s2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 1633 1648; r.1 = true ∧ (-187064206293552790132) ≤ r.2.1 := by decide +kernel
private theorem eb17_s3 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 1632; r.1 = true ∧ (-826443446560920387838) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 1632 1633 1648 (-21296047057064537770) (-618083193210303059936) (-187064206293552790132) (by decide +kernel) eb17_s0 eb17_s1 eb17_s2
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb17_s4 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1666; r.1 = true ∧ (-50672668366818235394937) ≤ r.2.1 := by decide +kernel
private theorem eb17_s5 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1673; r.1 = true ∧ (-1072353693588782382900292) ≤ r.2.1 := by decide +kernel
private theorem eb17_s6 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 1666 1673; r.1 = true ∧ (-389159098074960584140586) ≤ r.2.1 := by decide +kernel
private theorem eb17_s7 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1665; r.1 = true ∧ (-1512185460030561202435815) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 1665 1666 1673 (-50672668366818235394937) (-1072353693588782382900292) (-389159098074960584140586) (by decide +kernel) eb17_s4 eb17_s5 eb17_s6
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb17_s8 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1682; r.1 = true ∧ (-13368353742922029618441939) ≤ r.2.1 := by decide +kernel
private theorem eb17_s9 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1689; r.1 = true ∧ (-24866519714665592342599397) ≤ r.2.1 := by decide +kernel
private theorem eb17_s10 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 1682 1689; r.1 = true ∧ (-29365265384577556885201106) ≤ r.2.1 := by decide +kernel
private theorem eb17_s11 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1681; r.1 = true ∧ (-67600138842165178846242442) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 1681 1682 1689 (-13368353742922029618441939) (-24866519714665592342599397) (-29365265384577556885201106) (by decide +kernel) eb17_s8 eb17_s9 eb17_s10
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb17_s12 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 1665 1681; r.1 = true ∧ (-15672194845903847404315586) ≤ r.2.1 := by decide +kernel
private theorem eb17_s13 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 1664; r.1 = true ∧ (-84784519148099587452993843) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 1664 1665 1681 (-1512185460030561202435815) (-67600138842165178846242442) (-15672194845903847404315586) (by decide +kernel) eb17_s7 eb17_s11 eb17_s12
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb17_s14 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 1632 1664; r.1 = true ∧ (-372003121087734963960816) ≤ r.2.1 := by decide +kernel
private theorem eb17_s15 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 1631; r.1 = true ∧ (-85157348712633883337342497) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 1631 1632 1664 (-826443446560920387838) (-84784519148099587452993843) (-372003121087734963960816) (by decide +kernel) eb17_s3 eb17_s13 eb17_s14
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb17_s16 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1700; r.1 = true ∧ (-4195909858110314116017854) ≤ r.2.1 := by decide +kernel
private theorem eb17_s17 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1707; r.1 = true ∧ (-476834056555012148290769) ≤ r.2.1 := by decide +kernel
private theorem eb17_s18 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 1700 1707; r.1 = true ∧ (-2328019675840330114268482) ≤ r.2.1 := by decide +kernel
private theorem eb17_s19 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1699; r.1 = true ∧ (-7000763590505656378577105) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 1699 1700 1707 (-4195909858110314116017854) (-476834056555012148290769) (-2328019675840330114268482) (by decide +kernel) eb17_s16 eb17_s17 eb17_s18
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb17_s20 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1715; r.1 = true ∧ (-22160640651192840518625) ≤ r.2.1 := by decide +kernel
private theorem eb17_s21 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 1699 1715; r.1 = true ∧ (-616702132813477076249778) ≤ r.2.1 := by decide +kernel
private theorem eb17_s22 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 1698; r.1 = true ∧ (-7639626363970326295345508) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 1698 1699 1715 (-7000763590505656378577105) (-22160640651192840518625) (-616702132813477076249778) (by decide +kernel) eb17_s19 eb17_s20 eb17_s21
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb17_s23 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1732; r.1 = true ∧ (-33515096196857026612) ≤ r.2.1 := by decide +kernel
private theorem eb17_s24 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1749; r.1 = true ∧ (-1103061088046997485237) ≤ r.2.1 := by decide +kernel
private theorem eb17_s25 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1756; r.1 = true ∧ (-238143846774621205580064) ≤ r.2.1 := by decide +kernel
private theorem eb17_s26 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 1749 1756; r.1 = true ∧ (-26685800625816912640410) ≤ r.2.1 := by decide +kernel
private theorem eb17_s27 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1748; r.1 = true ∧ (-265932708488485115705711) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 1748 1749 1756 (-1103061088046997485237) (-238143846774621205580064) (-26685800625816912640410) (by decide +kernel) eb17_s24 eb17_s25 eb17_s26
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb17_s28 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 1732 1748; r.1 = true ∧ (-5082342819175774212936) ≤ r.2.1 := by decide +kernel
private theorem eb17_s29 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 1731; r.1 = true ∧ (-271048566403857746945259) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 1731 1732 1748 (-33515096196857026612) (-265932708488485115705711) (-5082342819175774212936) (by decide +kernel) eb17_s23 eb17_s27 eb17_s28
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb17_s30 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 1698 1731; r.1 = true ∧ (-2202889052741642912226128) ≤ r.2.1 := by decide +kernel
private theorem eb17_s31 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 1697; r.1 = true ∧ (-10113563983115826954516895) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 1697 1698 1731 (-7639626363970326295345508) (-271048566403857746945259) (-2202889052741642912226128) (by decide +kernel) eb17_s22 eb17_s29 eb17_s30
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb17_s32 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 1631 1697; r.1 = true ∧ (-46176791153489910352959076) ≤ r.2.1 := by decide +kernel
private theorem eb17_s33 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 1630; r.1 = true ∧ (-141447703849239620644818468) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 1630 1631 1697 (-85157348712633883337342497) (-10113563983115826954516895) (-46176791153489910352959076) (by decide +kernel) eb17_s15 eb17_s31 eb17_s32
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb17_s34 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1768; r.1 = true ∧ (-2249904156482635841045728) ≤ r.2.1 := by decide +kernel
private theorem eb17_s35 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1775; r.1 = true ∧ (-17073359829321750529863724) ≤ r.2.1 := by decide +kernel
private theorem eb17_s36 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 1768 1775; r.1 = true ∧ (-9959235404501065834637528) ≤ r.2.1 := by decide +kernel
private theorem eb17_s37 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1767; r.1 = true ∧ (-29282499390305452205546980) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 1767 1768 1775 (-2249904156482635841045728) (-17073359829321750529863724) (-9959235404501065834637528) (by decide +kernel) eb17_s34 eb17_s35 eb17_s36
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb17_s38 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1784; r.1 = true ∧ (-5360659912614174617564157) ≤ r.2.1 := by decide +kernel
private theorem eb17_s39 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1791; r.1 = true ∧ (-2761553763775227772790782) ≤ r.2.1 := by decide +kernel
private theorem eb17_s40 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 1784 1791; r.1 = true ∧ (-6253411283813973262318764) ≤ r.2.1 := by decide +kernel
private theorem eb17_s41 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1783; r.1 = true ∧ (-14375624960203375652673703) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 1783 1784 1791 (-5360659912614174617564157) (-2761553763775227772790782) (-6253411283813973262318764) (by decide +kernel) eb17_s38 eb17_s39 eb17_s40
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb17_s42 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 1767 1783; r.1 = true ∧ (-32616411443043640111082732) ≤ r.2.1 := by decide +kernel
private theorem eb17_s43 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 1766; r.1 = true ∧ (-76274535793552467969303415) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 1766 1767 1783 (-29282499390305452205546980) (-14375624960203375652673703) (-32616411443043640111082732) (by decide +kernel) eb17_s37 eb17_s41 eb17_s42
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb17_s44 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1801; r.1 = true ∧ (-108251247405766207227540) ≤ r.2.1 := by decide +kernel
private theorem eb17_s45 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1808; r.1 = true ∧ (-2254287283987236631188) ≤ r.2.1 := by decide +kernel
private theorem eb17_s46 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 1801 1808; r.1 = true ∧ (-25693833732195807759132) ≤ r.2.1 := by decide +kernel
private theorem eb17_s47 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1800; r.1 = true ∧ (-136199368421949251617860) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 1800 1801 1808 (-108251247405766207227540) (-2254287283987236631188) (-25693833732195807759132) (by decide +kernel) eb17_s44 eb17_s45 eb17_s46
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb17_s48 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1816; r.1 = true ∧ (-20044287179175907224) ≤ r.2.1 := by decide +kernel
private theorem eb17_s49 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 1800 1816; r.1 = true ∧ (-2735369306178403842088) ≤ r.2.1 := by decide +kernel
private theorem eb17_s50 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 1799; r.1 = true ∧ (-138954782015306831367172) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 1799 1800 1816 (-136199368421949251617860) (-20044287179175907224) (-2735369306178403842088) (by decide +kernel) eb17_s47 eb17_s48 eb17_s49
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb17_s51 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 1766 1799; r.1 = true ∧ (-4727412266517459522592826) ≤ r.2.1 := by decide +kernel
private theorem eb17_s52 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 1765; r.1 = true ∧ (-81140902842085234323263413) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 1765 1766 1799 (-76274535793552467969303415) (-138954782015306831367172) (-4727412266517459522592826) (by decide +kernel) eb17_s43 eb17_s50 eb17_s51
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb17_s53 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1834; r.1 = true ∧ (-5138849156262557576) ≤ r.2.1 := by decide +kernel
private theorem eb17_s54 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1850; r.1 = true ∧ (-3312253287417512916) ≤ r.2.1 := by decide +kernel
private theorem eb17_s55 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 1834 1850; r.1 = true ∧ (-5794000506803962896) ≤ r.2.1 := by decide +kernel
private theorem eb17_s56 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 1833; r.1 = true ∧ (-14245102950484033388) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 1833 1834 1850 (-5138849156262557576) (-3312253287417512916) (-5794000506803962896) (by decide +kernel) eb17_s53 eb17_s54 eb17_s55
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb17_s57 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1867; r.1 = true ∧ (-5864987873133818350) ≤ r.2.1 := by decide +kernel
private theorem eb17_s58 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1883; r.1 = true ∧ (-17616039209840416107) ≤ r.2.1 := by decide +kernel
private theorem eb17_s59 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 1867 1883; r.1 = true ∧ (-14836961658673940614) ≤ r.2.1 := by decide +kernel
private theorem eb17_s60 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 1866; r.1 = true ∧ (-38317988741648175071) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 1866 1867 1883 (-5864987873133818350) (-17616039209840416107) (-14836961658673940614) (by decide +kernel) eb17_s57 eb17_s58 eb17_s59
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb17_s61 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 1833 1866; r.1 = true ∧ (-26352296123337915480) ≤ r.2.1 := by decide +kernel
private theorem eb17_s62 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 1832; r.1 = true ∧ (-78915387815470123939) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 1832 1833 1866 (-14245102950484033388) (-38317988741648175071) (-26352296123337915480) (by decide +kernel) eb17_s56 eb17_s60 eb17_s61
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb17_s63 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 1765 1832; r.1 = true ∧ (-88768351127880800495670) ≤ r.2.1 := by decide +kernel
private theorem eb17_s64 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 1764; r.1 = true ∧ (-81229750108600930593883022) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 1764 1765 1832 (-81140902842085234323263413) (-78915387815470123939) (-88768351127880800495670) (by decide +kernel) eb17_s52 eb17_s62 eb17_s63
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb17_s65 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 1630 1765; r.1 = true ∧ (-164012386823909976241377412) ≤ r.2.1 := by decide +kernel
private theorem eb17_s66 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 1630 1832; r.1 = true ∧ (-107606120885555539717358) ≤ r.2.1 := by decide +kernel
private theorem eb17_s67 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 1630 1764; r.1 = true ∧ (-164119992944795531781094770) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 62 1630 1764 1765 1832 (-164012386823909976241377412) (-107606120885555539717358) (by decide +kernel) eb17_s65 eb17_s66
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
def energyBlock17Lo : Int := (-386797446902636083019796260)
theorem energyBlock17_ok : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 64 1629; r.1 = true ∧ energyBlock17Lo ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 63 1629 1630 1764 (-141447703849239620644818468) (-81229750108600930593883022) (-164119992944795531781094770) (by decide +kernel) eb17_s33 eb17_s64 eb17_s67
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

private theorem eb57_s0 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 4342 5426; r.1 = true ∧ (-1102914164168425960807333038) ≤ r.2.1 := by decide +kernel
private theorem eb57_s1 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 4884 5427; r.1 = true ∧ (-1676621596579947404473626002) ≤ r.2.1 := by decide +kernel
private theorem eb57_s2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 5154 5428; r.1 = true ∧ (-424607770356946347426596900) ≤ r.2.1 := by decide +kernel
private theorem eb57_s3 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 5154 5562; r.1 = true ∧ (-1284492268958612533672259658) ≤ r.2.1 := by decide +kernel
private theorem eb57_s4 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 5154 5427; r.1 = true ∧ (-1709100039315558881098856558) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 59 5154 5427 5428 5562 (-424607770356946347426596900) (-1284492268958612533672259658) (by decide +kernel) eb57_s2 eb57_s3
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb57_s5 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 4883 5427; r.1 = true ∧ (-3385721635895506285572482560) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 60 4883 5427 4884 5154 (-1676621596579947404473626002) (-1709100039315558881098856558) (by decide +kernel) eb57_s1 eb57_s4
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb57_s6 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 4883 5697; r.1 = true ∧ (-262720102100535254705909216) ≤ r.2.1 := by decide +kernel
private theorem eb57_s7 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 4883 5426; r.1 = true ∧ (-3648441737996041540278391776) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 61 4883 5426 5427 5697 (-3385721635895506285572482560) (-262720102100535254705909216) (by decide +kernel) eb57_s5 eb57_s6
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb57_s8 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 4341 5426; r.1 = true ∧ (-4751355902164467501085724814) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 62 4341 5426 4342 4883 (-1102914164168425960807333038) (-3648441737996041540278391776) (by decide +kernel) eb57_s0 eb57_s7
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb57_s9 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 4341 5967; r.1 = true ∧ (-134481770973072387865271192) ≤ r.2.1 := by decide +kernel
def energyBlock57Lo : Int := (-4885837673137539888950996006)
theorem energyBlock57_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 4341 5425; r.1 = true ∧ energyBlock57Lo ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 63 4341 5425 5426 5967 (-4751355902164467501085724814) (-134481770973072387865271192) (by decide +kernel) eb57_s8 eb57_s9
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

private theorem eb71_s0 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 6513 6782; r.1 = true ∧ (-1091134186083158576511359842) ≤ r.2.1 := by decide +kernel
private theorem eb71_s1 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 6647 6783; r.1 = true ∧ (-448971247299550943099297516) ≤ r.2.1 := by decide +kernel
private theorem eb71_s2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 6647 6917; r.1 = true ∧ (-208747467788734552221242444) ≤ r.2.1 := by decide +kernel
private theorem eb71_s3 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 6647 6782; r.1 = true ∧ (-657718715088285495320539960) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 62 6647 6782 6783 6917 (-448971247299550943099297516) (-208747467788734552221242444) (by decide +kernel) eb71_s1 eb71_s2
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
def energyBlock71Lo : Int := (-1748852901171444071831899802)
theorem energyBlock71_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 6512 6782; r.1 = true ∧ energyBlock71Lo ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 63 6512 6782 6513 6647 (-1091134186083158576511359842) (-657718715088285495320539960) (by decide +kernel) eb71_s0 eb71_s3
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

end Trace86.Cert

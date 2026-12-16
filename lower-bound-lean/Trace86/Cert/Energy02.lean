module

public import Trace86.Cert.Tree
import Trace86.Cert.Energy12

@[expose] public section

namespace Trace86.Cert

open Trace86.Fmm

private theorem eb80_s0 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8142; r.1 = true ∧ (-35125105129954477218094) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb80_s1 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8149; r.1 = true ∧ (-74874446500083519025761) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb80_s2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 8142 8149; r.1 = true ∧ (-84991450809565338128066) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb80_s3 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 8141; r.1 = true ∧ (-194991002439603334371921) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 8141 8142 8149 (-35125105129954477218094) (-74874446500083519025761) (-84991450809565338128066) (by decide +kernel) eb80_s0 eb80_s1 eb80_s2
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb80_s4 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 8156; r.1 = true ∧ (-4986224098559600377366) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb80_s5 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 8141 8156; r.1 = true ∧ (-50265711904398507476256) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb80_s6 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 8140; r.1 = true ∧ (-250242938442561442225543) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 8140 8141 8156 (-194991002439603334371921) (-4986224098559600377366) (-50265711904398507476256) (by decide +kernel) eb80_s3 eb80_s4 eb80_s5
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb80_s7 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 8173; r.1 = true ∧ (-20256605673388100454) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb80_s8 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8190; r.1 = true ∧ (-713929188664955493171) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb80_s9 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8197; r.1 = true ∧ (-34358171161713213935519) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb80_s10 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 8190 8197; r.1 = true ∧ (-8167143797355898403758) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb80_s11 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 8189; r.1 = true ∧ (-43239244147734067832448) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 8189 8190 8197 (-713929188664955493171) (-34358171161713213935519) (-8167143797355898403758) (by decide +kernel) eb80_s8 eb80_s9 eb80_s10
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb80_s12 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 8173 8189; r.1 = true ∧ (-1462784448709141066018) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb80_s13 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 8172; r.1 = true ∧ (-44722285202116596998920) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 8172 8173 8189 (-20256605673388100454) (-43239244147734067832448) (-1462784448709141066018) (by decide +kernel) eb80_s7 eb80_s11 eb80_s12
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb80_s14 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 8140 8172; r.1 = true ∧ (-149858750041797822952024) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb80_s15 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 8139; r.1 = true ∧ (-444823973686475862176487) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 8139 8140 8172 (-250242938442561442225543) (-44722285202116596998920) (-149858750041797822952024) (by decide +kernel) eb80_s6 eb80_s13 eb80_s14
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb80_s16 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8208; r.1 = true ∧ (-272528961269982482271243) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb80_s17 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8215; r.1 = true ∧ (-2248510940943461354194513) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb80_s18 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 8208 8215; r.1 = true ∧ (-1222465486639259131952404) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb80_s19 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 8207; r.1 = true ∧ (-3743505388852702968418160) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 8207 8208 8215 (-272528961269982482271243) (-2248510940943461354194513) (-1222465486639259131952404) (by decide +kernel) eb80_s16 eb80_s17 eb80_s18
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb80_s20 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8224; r.1 = true ∧ (-6455772981390678050082425) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb80_s21 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8231; r.1 = true ∧ (-7832600952872767470071808) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb80_s22 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 8224 8231; r.1 = true ∧ (-10684817967499430372412456) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb80_s23 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 8223; r.1 = true ∧ (-24973191901762875892566689) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 8223 8224 8231 (-6455772981390678050082425) (-7832600952872767470071808) (-10684817967499430372412456) (by decide +kernel) eb80_s20 eb80_s21 eb80_s22
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb80_s24 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 8207 8223; r.1 = true ∧ (-14091990874038873759775882) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb80_s25 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 8206; r.1 = true ∧ (-42808688164654452620760731) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 8206 8207 8223 (-3743505388852702968418160) (-24973191901762875892566689) (-14091990874038873759775882) (by decide +kernel) eb80_s19 eb80_s23 eb80_s24
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb80_s26 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8241; r.1 = true ∧ (-6163739674305797204068685) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb80_s27 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8248; r.1 = true ∧ (-7435609661176433088065142) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb80_s28 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 8241 8248; r.1 = true ∧ (-10171859967405832342322332) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb80_s29 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 8240; r.1 = true ∧ (-23771209302888062634456159) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 8240 8241 8248 (-6163739674305797204068685) (-7435609661176433088065142) (-10171859967405832342322332) (by decide +kernel) eb80_s26 eb80_s27 eb80_s28
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb80_s30 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8257; r.1 = true ∧ (-5834671229488113096241666) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb80_s31 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8264; r.1 = true ∧ (-7022887547348546696414649) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb80_s32 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 8257 8264; r.1 = true ∧ (-9618052994717353683010598) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb80_s33 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 8256; r.1 = true ∧ (-22475611771554013475666913) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 8256 8257 8264 (-5834671229488113096241666) (-7022887547348546696414649) (-9618052994717353683010598) (by decide +kernel) eb80_s30 eb80_s31 eb80_s32
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb80_s34 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 8240 8256; r.1 = true ∧ (-33101469076200501210621388) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb80_s35 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 8239; r.1 = true ∧ (-79348290150642577320744460) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 8239 8240 8256 (-23771209302888062634456159) (-22475611771554013475666913) (-33101469076200501210621388) (by decide +kernel) eb80_s29 eb80_s33 eb80_s34
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb80_s36 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 8206 8239; r.1 = true ∧ (-79524753424235789766206584) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb80_s37 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 8205; r.1 = true ∧ (-201681731739532819707711775) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 8205 8206 8239 (-42808688164654452620760731) (-79348290150642577320744460) (-79524753424235789766206584) (by decide +kernel) eb80_s25 eb80_s35 eb80_s36
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb80_s38 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 8139 8205; r.1 = true ∧ (-11759986848685286646676302) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb80_s39 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 8138; r.1 = true ∧ (-213886542561904582216564564) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 8138 8139 8205 (-444823973686475862176487) (-201681731739532819707711775) (-11759986848685286646676302) (by decide +kernel) eb80_s15 eb80_s37 eb80_s38
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb80_s40 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8276; r.1 = true ∧ (-5499450368241760906534692) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb80_s41 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8283; r.1 = true ∧ (-6606154515651523086949519) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb80_s42 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 8276 8283; r.1 = true ∧ (-9056434494984610238674410) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb80_s43 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 8275; r.1 = true ∧ (-21162039378877894232158621) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 8275 8276 8283 (-5499450368241760906534692) (-6606154515651523086949519) (-9056434494984610238674410) (by decide +kernel) eb80_s40 eb80_s41 eb80_s42
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb80_s44 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8292; r.1 = true ∧ (-5162736770818999053143911) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb80_s45 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8299; r.1 = true ∧ (-6188962320144653431366591) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb80_s46 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 8292 8299; r.1 = true ∧ (-8493266071183160754922846) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb80_s47 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 8291; r.1 = true ∧ (-19844965162146813239433348) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 8291 8292 8299 (-5162736770818999053143911) (-6188962320144653431366591) (-8493266071183160754922846) (by decide +kernel) eb80_s44 eb80_s45 eb80_s46
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb80_s48 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 8275 8291; r.1 = true ∧ (-29347198886018143296144904) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb80_s49 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 8274; r.1 = true ∧ (-70354203427042850767736873) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 8274 8275 8291 (-21162039378877894232158621) (-19844965162146813239433348) (-29347198886018143296144904) (by decide +kernel) eb80_s43 eb80_s47 eb80_s48
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb80_s50 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8309; r.1 = true ∧ (-4826417396957140177593549) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb80_s51 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8316; r.1 = true ∧ (-5772911740237803375739530) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb80_s52 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 8309 8316; r.1 = true ∧ (-7931196440206314008898746) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb80_s53 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 8308; r.1 = true ∧ (-18530525577401257562231825) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 8308 8309 8316 (-4826417396957140177593549) (-5772911740237803375739530) (-7931196440206314008898746) (by decide +kernel) eb80_s50 eb80_s51 eb80_s52
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb80_s54 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8325; r.1 = true ∧ (-4491349062710516856606666) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb80_s55 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8332; r.1 = true ∧ (-5358333898751855179790070) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb80_s56 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 8325 8332; r.1 = true ∧ (-7371163308433871292810796) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb80_s57 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 8324; r.1 = true ∧ (-17220846269896243329207532) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 8324 8325 8332 (-4491349062710516856606666) (-5358333898751855179790070) (-7371163308433871292810796) (by decide +kernel) eb80_s54 eb80_s55 eb80_s56
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb80_s58 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 8308 8324; r.1 = true ∧ (-25582199840238391671483446) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb80_s59 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 8307; r.1 = true ∧ (-61333571687535892562922803) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 8307 8308 8324 (-18530525577401257562231825) (-17220846269896243329207532) (-25582199840238391671483446) (by decide +kernel) eb80_s53 eb80_s57 eb80_s58
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb80_s60 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 8274 8307; r.1 = true ∧ (-87911773404030580262725978) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb80_s61 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 8273; r.1 = true ∧ (-219599548518609323593385654) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 8273 8274 8307 (-70354203427042850767736873) (-61333571687535892562922803) (-87911773404030580262725978) (by decide +kernel) eb80_s49 eb80_s59 eb80_s60
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb80_s62 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8343; r.1 = true ∧ (-4156531498066067537978111) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb80_s63 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8350; r.1 = true ∧ (-4937673518263042976423913) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb80_s64 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 8343 8350; r.1 = true ∧ (-6807307327225368663910456) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb80_s65 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 8342; r.1 = true ∧ (-15901512343554479178312480) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 8342 8343 8350 (-4156531498066067537978111) (-4937673518263042976423913) (-6807307327225368663910456) (by decide +kernel) eb80_s62 eb80_s63 eb80_s64
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb80_s66 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8359; r.1 = true ∧ (-2592347486223232310798107) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb80_s67 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8366; r.1 = true ∧ (-345853045622157397631393) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb80_s68 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 8359 8366; r.1 = true ∧ (-1456570637936960273272164) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb80_s69 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 8358; r.1 = true ∧ (-4394771169782349981701664) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 8358 8359 8366 (-2592347486223232310798107) (-345853045622157397631393) (-1456570637936960273272164) (by decide +kernel) eb80_s66 eb80_s67 eb80_s68
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb80_s70 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 8342 8358; r.1 = true ∧ (-12159215352913531793788462) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb80_s71 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 8341; r.1 = true ∧ (-32455498866250360953802606) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 8341 8342 8358 (-15901512343554479178312480) (-4394771169782349981701664) (-12159215352913531793788462) (by decide +kernel) eb80_s65 eb80_s69 eb80_s70
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb80_s72 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 8375; r.1 = true ∧ (-3887535177648597708525) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb80_s73 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 8391; r.1 = true ∧ (-19038861542765013728) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb80_s74 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 8375 8391; r.1 = true ∧ (-456835817599245539070) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb80_s75 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 8374; r.1 = true ∧ (-4363409856790608261323) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 8374 8375 8391 (-3887535177648597708525) (-19038861542765013728) (-456835817599245539070) (by decide +kernel) eb80_s72 eb80_s73 eb80_s74
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb80_s76 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 8341 8374; r.1 = true ∧ (-473701253635030987268950) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb80_s77 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 8340; r.1 = true ∧ (-32933563529742182549332879) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 8340 8341 8374 (-32455498866250360953802606) (-4363409856790608261323) (-473701253635030987268950) (by decide +kernel) eb80_s71 eb80_s75 eb80_s76
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb80_s78 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 8273 8340; r.1 = true ∧ (-107145115869781331762151222) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb80_s79 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 8272; r.1 = true ∧ (-359678227918132837904869755) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 8272 8273 8340 (-219599548518609323593385654) (-32933563529742182549332879) (-107145115869781331762151222) (by decide +kernel) eb80_s61 eb80_s77 eb80_s78
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb80_s80 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 8138 8272; r.1 = true ∧ (-329136162842183563134343092) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
def energyBlock80Lo : Int := (-902700933322220983255777411)
theorem energyBlock80_ok : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 64 8137; r.1 = true ∧ energyBlock80Lo ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 63 8137 8138 8272 (-213886542561904582216564564) (-359678227918132837904869755) (-329136162842183563134343092) (by decide +kernel) eb80_s39 eb80_s79 eb80_s80
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

private theorem eb73_s0 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7327; r.1 = true ∧ (-348814545768045527353) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb73_s1 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7343; r.1 = true ∧ (-7372505690785486542) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb73_s2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 7327 7343; r.1 = true ∧ (-74948207765281940612) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb73_s3 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 7326; r.1 = true ∧ (-431135259224112954507) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 7326 7327 7343 (-348814545768045527353) (-7372505690785486542) (-74948207765281940612) (by decide +kernel) eb73_s0 eb73_s1 eb73_s2
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb73_s4 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7360; r.1 = true ∧ (-6055769604389740379) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb73_s5 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7376; r.1 = true ∧ (-564427605702843891261) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb73_s6 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 7360 7376; r.1 = true ∧ (-73277861705575003618) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb73_s7 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 7359; r.1 = true ∧ (-643761237012808635258) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 7359 7360 7376 (-6055769604389740379) (-564427605702843891261) (-73277861705575003618) (by decide +kernel) eb73_s4 eb73_s5 eb73_s6
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb73_s8 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 7326 7359; r.1 = true ∧ (-396085056942022529244) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb73_s9 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 7325; r.1 = true ∧ (-1470981553178944119009) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 7325 7326 7359 (-431135259224112954507) (-643761237012808635258) (-396085056942022529244) (by decide +kernel) eb73_s3 eb73_s7 eb73_s8
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb73_s10 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7395; r.1 = true ∧ (-27407649558239230581962) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb73_s11 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7402; r.1 = true ∧ (-1012250384824583836725938) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb73_s12 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 7395 7402; r.1 = true ∧ (-257995107844575641565268) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb73_s13 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7394; r.1 = true ∧ (-1297653142227398708873168) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 7394 7395 7402 (-27407649558239230581962) (-1012250384824583836725938) (-257995107844575641565268) (by decide +kernel) eb73_s10 eb73_s11 eb73_s12
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb73_s14 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7411; r.1 = true ∧ (-81248436537335939591701) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb73_s15 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7418; r.1 = true ∧ (-2415345427972440953855) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb73_s16 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 7411 7418; r.1 = true ∧ (-22888184437688053674416) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb73_s17 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7410; r.1 = true ∧ (-106551966402996434219972) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 7410 7411 7418 (-81248436537335939591701) (-2415345427972440953855) (-22888184437688053674416) (by decide +kernel) eb73_s14 eb73_s15 eb73_s16
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb73_s18 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 7394 7410; r.1 = true ∧ (-587116206717458255544958) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb73_s19 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 7393; r.1 = true ∧ (-1991321315347853398638098) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 7393 7394 7410 (-1297653142227398708873168) (-106551966402996434219972) (-587116206717458255544958) (by decide +kernel) eb73_s13 eb73_s17 eb73_s18
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb73_s20 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7427; r.1 = true ∧ (-24373862625790151995) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb73_s21 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7443; r.1 = true ∧ (-15770561985258936219175) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb73_s22 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 7427 7443; r.1 = true ∧ (-962387934125204981478) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb73_s23 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 7426; r.1 = true ∧ (-16757323782009931352648) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 7426 7427 7443 (-24373862625790151995) (-15770561985258936219175) (-962387934125204981478) (by decide +kernel) eb73_s20 eb73_s21 eb73_s22
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb73_s24 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 7393 7426; r.1 = true ∧ (-254230070936657694756488) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb73_s25 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 7392; r.1 = true ∧ (-2262308710066521024747234) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 7392 7393 7426 (-1991321315347853398638098) (-16757323782009931352648) (-254230070936657694756488) (by decide +kernel) eb73_s19 eb73_s23 eb73_s24
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb73_s26 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 7325 7392; r.1 = true ∧ (-81259281293937195266396) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb73_s27 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 7324; r.1 = true ∧ (-2345038972913637164132639) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 7324 7325 7392 (-1470981553178944119009) (-2262308710066521024747234) (-81259281293937195266396) (by decide +kernel) eb73_s9 eb73_s25 eb73_s26
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb73_s28 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7463; r.1 = true ∧ (-293994553506753977406316) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb73_s29 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7470; r.1 = true ∧ (-3189943137715091081099503) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb73_s30 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 7463 7470; r.1 = true ∧ (-1506809494226278421044794) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb73_s31 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7462; r.1 = true ∧ (-4990747185448123479550613) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 7462 7463 7470 (-293994553506753977406316) (-3189943137715091081099503) (-1506809494226278421044794) (by decide +kernel) eb73_s28 eb73_s29 eb73_s30
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb73_s32 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7479; r.1 = true ∧ (-652692852575727612960853) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb73_s33 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7486; r.1 = true ∧ (-25317996286946784992344) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb73_s34 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 7479 7486; r.1 = true ∧ (-204025688887225792119530) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb73_s35 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7478; r.1 = true ∧ (-882036537749900190072727) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 7478 7479 7486 (-652692852575727612960853) (-25317996286946784992344) (-204025688887225792119530) (by decide +kernel) eb73_s32 eb73_s33 eb73_s34
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb73_s36 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 7462 7478; r.1 = true ∧ (-3256682185689085389141508) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb73_s37 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 7461; r.1 = true ∧ (-9129465908887109058764848) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 7461 7462 7478 (-4990747185448123479550613) (-882036537749900190072727) (-3256682185689085389141508) (by decide +kernel) eb73_s31 eb73_s35 eb73_s36
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb73_s38 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7495; r.1 = true ∧ (-1040272876651767755505) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb73_s39 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7511; r.1 = true ∧ (-14074512467927596361) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb73_s40 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 7495 7511; r.1 = true ∧ (-199998764974254409666) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb73_s41 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 7494; r.1 = true ∧ (-1254346154093949761532) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 7494 7495 7511 (-1040272876651767755505) (-14074512467927596361) (-199998764974254409666) (by decide +kernel) eb73_s38 eb73_s39 eb73_s40
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb73_s42 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 7461 7494; r.1 = true ∧ (-149753866353839574205292) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb73_s43 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 7460; r.1 = true ∧ (-9280474121395042582731672) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 7460 7461 7494 (-9129465908887109058764848) (-1254346154093949761532) (-149753866353839574205292) (by decide +kernel) eb73_s37 eb73_s41 eb73_s42
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb73_s44 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7529; r.1 = true ∧ (-16763832718165047894) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb73_s45 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7545; r.1 = true ∧ (-24659228797586206641815) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb73_s46 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 7529 7545; r.1 = true ∧ (-1068928644789564859732) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb73_s47 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 7528; r.1 = true ∧ (-25744921275093936549441) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 7528 7529 7545 (-16763832718165047894) (-24659228797586206641815) (-1068928644789564859732) (by decide +kernel) eb73_s44 eb73_s45 eb73_s46
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb73_s48 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7563; r.1 = true ∧ (-427412329258683543043588) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb73_s49 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7570; r.1 = true ∧ (-4889995946348922097240105) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb73_s50 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 7563 7570; r.1 = true ∧ (-2238873965956714725687798) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb73_s51 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7562; r.1 = true ∧ (-7556282241564320365971491) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 7562 7563 7570 (-427412329258683543043588) (-4889995946348922097240105) (-2238873965956714725687798) (by decide +kernel) eb73_s48 eb73_s49 eb73_s50
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb73_s52 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7579; r.1 = true ∧ (-11977713501876649299913928) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb73_s53 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7586; r.1 = true ∧ (-15365102422675397345836655) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb73_s54 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 7579 7586; r.1 = true ∧ (-20389514445205665656075686) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb73_s55 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7578; r.1 = true ∧ (-47732330369757712301826269) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 7578 7579 7586 (-11977713501876649299913928) (-15365102422675397345836655) (-20389514445205665656075686) (by decide +kernel) eb73_s52 eb73_s53 eb73_s54
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb73_s56 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 7562 7578; r.1 = true ∧ (-27698523323540090829479868) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb73_s57 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 7561; r.1 = true ∧ (-82987135934862123497277628) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 7561 7562 7578 (-7556282241564320365971491) (-47732330369757712301826269) (-27698523323540090829479868) (by decide +kernel) eb73_s51 eb73_s55 eb73_s56
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb73_s58 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 7528 7561; r.1 = true ∧ (-1883290262982316794845102) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb73_s59 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 7527; r.1 = true ∧ (-84896171119119534228672171) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 7527 7528 7561 (-25744921275093936549441) (-82987135934862123497277628) (-1883290262982316794845102) (by decide +kernel) eb73_s47 eb73_s57 eb73_s58
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb73_s60 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 7460 7527; r.1 = true ∧ (-35143922973311316765836428) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb73_s61 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 7459; r.1 = true ∧ (-129320568213825893577240271) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 7459 7460 7527 (-9280474121395042582731672) (-84896171119119534228672171) (-35143922973311316765836428) (by decide +kernel) eb73_s43 eb73_s59 eb73_s60
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb73_s62 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 7324 7459; r.1 = true ∧ (-22215423551969488360932436) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
def energyBlock73Lo : Int := (-153881030738709019102305346)
theorem energyBlock73_ok : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 64 7323; r.1 = true ∧ energyBlock73Lo ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 63 7323 7324 7459 (-2345038972913637164132639) (-129320568213825893577240271) (-22215423551969488360932436) (by decide +kernel) eb73_s27 eb73_s61 eb73_s62
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

private theorem eb83_s0 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 7596 8137; r.1 = true ∧ (-482550340326062623683325864) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb83_s1 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 7867 8138; r.1 = true ∧ (-73862548888054277830772326) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb83_s2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 8002 8138; r.1 = true ∧ (-296910346198080642406763606) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb83_s3 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 8069 8138; r.1 = true ∧ (-12603182158694535739369346) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb83_s4 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 8001 8138; r.1 = true ∧ (-309513528356775178146132952) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 59 8001 8138 8002 8069 (-296910346198080642406763606) (-12603182158694535739369346) (by decide +kernel) eb83_s2 eb83_s3
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb83_s5 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 7866 8138; r.1 = true ∧ (-383376077244829455976905278) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 60 7866 8138 7867 8001 (-73862548888054277830772326) (-309513528356775178146132952) (by decide +kernel) eb83_s1 eb83_s4
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb83_s6 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 7866 8272; r.1 = true ∧ (-329889889319099816127224240) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb83_s7 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 7866 8137; r.1 = true ∧ (-713265966563929272104129518) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 61 7866 8137 8138 8272 (-383376077244829455976905278) (-329889889319099816127224240) (by decide +kernel) eb83_s5 eb83_s6
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb83_s8 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 7595 8137; r.1 = true ∧ (-1195816306889991895787455382) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 62 7595 8137 7596 7866 (-482550340326062623683325864) (-713265966563929272104129518) (by decide +kernel) eb83_s0 eb83_s7
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb83_s9 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 7595 8407; r.1 = true ∧ (-276106915792325305520881374) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
def energyBlock83Lo : Int := (-1471923222682317201308336756)
theorem energyBlock83_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 7595 8136; r.1 = true ∧ energyBlock83Lo ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 63 7595 8136 8137 8407 (-1195816306889991895787455382) (-276106915792325305520881374) (by decide +kernel) eb83_s8 eb83_s9
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

def energyBlock74Lo : Int := (-444110854932042771519969060)
theorem energyBlock74_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 7053 7323; r.1 = true ∧ energyBlock74Lo ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)

end Trace86.Cert

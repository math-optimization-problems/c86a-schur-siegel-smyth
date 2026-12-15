module

public import Trace86.Cert.Tree

@[expose] public section

namespace Trace86.Cert

open Trace86.Fmm

private theorem eb80_s0 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8142; r.1 = true ∧ (-35125105129724222644838) ≤ r.2.1 := by decide +kernel
private theorem eb80_s1 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8149; r.1 = true ∧ (-74874446499776575978957) ≤ r.2.1 := by decide +kernel
private theorem eb80_s2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 8142 8149; r.1 = true ∧ (-84991450808752647386574) ≤ r.2.1 := by decide +kernel
private theorem eb80_s3 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 8141; r.1 = true ∧ (-194991002438253446010369) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 8141 8142 8149 (-35125105129724222644838) (-74874446499776575978957) (-84991450808752647386574) (by decide +kernel) eb80_s0 eb80_s1 eb80_s2
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb80_s4 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 8156; r.1 = true ∧ (-4986224097855142850746) ≤ r.2.1 := by decide +kernel
private theorem eb80_s5 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 8141 8156; r.1 = true ∧ (-50265711903014759228886) ≤ r.2.1 := by decide +kernel
private theorem eb80_s6 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 8140; r.1 = true ∧ (-250242938439123348090001) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 8140 8141 8156 (-194991002438253446010369) (-4986224097855142850746) (-50265711903014759228886) (by decide +kernel) eb80_s3 eb80_s4 eb80_s5
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb80_s7 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 8173; r.1 = true ∧ (-20256605646009501554) ≤ r.2.1 := by decide +kernel
private theorem eb80_s8 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8190; r.1 = true ∧ (-713929188618391263883) ≤ r.2.1 := by decide +kernel
private theorem eb80_s9 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8197; r.1 = true ∧ (-34358171161329600358005) ≤ r.2.1 := by decide +kernel
private theorem eb80_s10 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 8190 8197; r.1 = true ∧ (-8167143796656508802680) ≤ r.2.1 := by decide +kernel
private theorem eb80_s11 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 8189; r.1 = true ∧ (-43239244146604500424568) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 8189 8190 8197 (-713929188618391263883) (-34358171161329600358005) (-8167143796656508802680) (by decide +kernel) eb80_s8 eb80_s9 eb80_s10
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb80_s12 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 8173 8189; r.1 = true ∧ (-1462784447692722601218) ≤ r.2.1 := by decide +kernel
private theorem eb80_s13 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 8172; r.1 = true ∧ (-44722285199943232527340) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 8172 8173 8189 (-20256605646009501554) (-43239244146604500424568) (-1462784447692722601218) (by decide +kernel) eb80_s7 eb80_s11 eb80_s12
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb80_s14 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 8140 8172; r.1 = true ∧ (-149858750038376811242594) ≤ r.2.1 := by decide +kernel
private theorem eb80_s15 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 8139; r.1 = true ∧ (-444823973677443391859935) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 8139 8140 8172 (-250242938439123348090001) (-44722285199943232527340) (-149858750038376811242594) (by decide +kernel) eb80_s6 eb80_s13 eb80_s14
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb80_s16 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8208; r.1 = true ∧ (-272528961269828460684071) ≤ r.2.1 := by decide +kernel
private theorem eb80_s17 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8215; r.1 = true ∧ (-2248510940943185414112439) ≤ r.2.1 := by decide +kernel
private theorem eb80_s18 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 8208 8215; r.1 = true ∧ (-1222465486638155591291132) ≤ r.2.1 := by decide +kernel
private theorem eb80_s19 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 8207; r.1 = true ∧ (-3743505388851169466087642) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 8207 8208 8215 (-272528961269828460684071) (-2248510940943185414112439) (-1222465486638155591291132) (by decide +kernel) eb80_s16 eb80_s17 eb80_s18
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb80_s20 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8224; r.1 = true ∧ (-6455772981390524694059903) ≤ r.2.1 := by decide +kernel
private theorem eb80_s21 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8231; r.1 = true ∧ (-7832600952872613669467682) ≤ r.2.1 := by decide +kernel
private theorem eb80_s22 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 8224 8231; r.1 = true ∧ (-10684817967498505340255898) ≤ r.2.1 := by decide +kernel
private theorem eb80_s23 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 8223; r.1 = true ∧ (-24973191901761643703783483) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 8223 8224 8231 (-6455772981390524694059903) (-7832600952872613669467682) (-10684817967498505340255898) (by decide +kernel) eb80_s20 eb80_s21 eb80_s22
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb80_s24 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 8207 8223; r.1 = true ∧ (-14091990874036662170109970) ≤ r.2.1 := by decide +kernel
private theorem eb80_s25 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 8206; r.1 = true ∧ (-42808688164649475339981095) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 8206 8207 8223 (-3743505388851169466087642) (-24973191901761643703783483) (-14091990874036662170109970) (by decide +kernel) eb80_s19 eb80_s23 eb80_s24
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb80_s26 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8241; r.1 = true ∧ (-6163739674305643848331781) ≤ r.2.1 := by decide +kernel
private theorem eb80_s27 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8248; r.1 = true ∧ (-7435609661176279287518584) ≤ r.2.1 := by decide +kernel
private theorem eb80_s28 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 8241 8248; r.1 = true ∧ (-10171859967404907309428706) ≤ r.2.1 := by decide +kernel
private theorem eb80_s29 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 8240; r.1 = true ∧ (-23771209302886830445279071) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 8240 8241 8248 (-6163739674305643848331781) (-7435609661176279287518584) (-10171859967404907309428706) (by decide +kernel) eb80_s26 eb80_s27 eb80_s28
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb80_s30 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8257; r.1 = true ∧ (-5834671229487959740320030) ≤ r.2.1 := by decide +kernel
private theorem eb80_s31 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8264; r.1 = true ∧ (-7022887547348392895939509) ≤ r.2.1 := by decide +kernel
private theorem eb80_s32 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 8257 8264; r.1 = true ∧ (-9618052994716428649161908) ≤ r.2.1 := by decide +kernel
private theorem eb80_s33 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 8256; r.1 = true ∧ (-22475611771552781285421447) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 8256 8257 8264 (-5834671229487959740320030) (-7022887547348392895939509) (-9618052994716428649161908) (by decide +kernel) eb80_s30 eb80_s31 eb80_s32
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb80_s34 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 8240 8256; r.1 = true ∧ (-33101469076197569452217884) ≤ r.2.1 := by decide +kernel
private theorem eb80_s35 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 8239; r.1 = true ∧ (-79348290150637181182918402) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 8239 8240 8256 (-23771209302886830445279071) (-22475611771552781285421447) (-33101469076197569452217884) (by decide +kernel) eb80_s29 eb80_s33 eb80_s34
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb80_s36 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 8206 8239; r.1 = true ∧ (-79524753424228181519844702) ≤ r.2.1 := by decide +kernel
private theorem eb80_s37 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 8205; r.1 = true ∧ (-201681731739514838042744199) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 8205 8206 8239 (-42808688164649475339981095) (-79348290150637181182918402) (-79524753424228181519844702) (by decide +kernel) eb80_s25 eb80_s35 eb80_s36
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb80_s38 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 8139 8205; r.1 = true ∧ (-11759986848662280304779610) ≤ r.2.1 := by decide +kernel
private theorem eb80_s39 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 8138; r.1 = true ∧ (-213886542561854561739383744) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 8138 8139 8205 (-444823973677443391859935) (-201681731739514838042744199) (-11759986848662280304779610) (by decide +kernel) eb80_s15 eb80_s37 eb80_s38
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb80_s40 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8276; r.1 = true ∧ (-5499450368241607550670666) ≤ r.2.1 := by decide +kernel
private theorem eb80_s41 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8283; r.1 = true ∧ (-6606154515651369286541355) ≤ r.2.1 := by decide +kernel
private theorem eb80_s42 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 8276 8283; r.1 = true ∧ (-9056434494983685207135588) ≤ r.2.1 := by decide +kernel
private theorem eb80_s43 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 8275; r.1 = true ∧ (-21162039378876662044347609) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 8275 8276 8283 (-5499450368241607550670666) (-6606154515651369286541355) (-9056434494983685207135588) (by decide +kernel) eb80_s40 eb80_s41 eb80_s42
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb80_s44 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8292; r.1 = true ∧ (-5162736770818845697337743) ≤ r.2.1 := by decide +kernel
private theorem eb80_s45 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8299; r.1 = true ∧ (-6188962320144499631025015) ≤ r.2.1 := by decide +kernel
private theorem eb80_s46 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 8292 8299; r.1 = true ∧ (-8493266071182235720886450) ≤ r.2.1 := by decide +kernel
private theorem eb80_s47 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 8291; r.1 = true ∧ (-19844965162145581049249208) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 8291 8292 8299 (-5162736770818845697337743) (-6188962320144499631025015) (-8493266071182235720886450) (by decide +kernel) eb80_s44 eb80_s45 eb80_s46
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb80_s48 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 8275 8291; r.1 = true ∧ (-29347198886015211541029036) ≤ r.2.1 := by decide +kernel
private theorem eb80_s49 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 8274; r.1 = true ∧ (-70354203427037454634625853) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 8274 8275 8291 (-21162039378876662044347609) (-19844965162145581049249208) (-29347198886015211541029036) (by decide +kernel) eb80_s43 eb80_s47 eb80_s48
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb80_s50 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8309; r.1 = true ∧ (-4826417396956986821840051) ≤ r.2.1 := by decide +kernel
private theorem eb80_s51 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8316; r.1 = true ∧ (-5772911740237649575456028) ≤ r.2.1 := by decide +kernel
private theorem eb80_s52 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 8309 8316; r.1 = true ∧ (-7931196440205388976239372) ≤ r.2.1 := by decide +kernel
private theorem eb80_s53 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 8308; r.1 = true ∧ (-18530525577400025373535451) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 8308 8309 8316 (-4826417396956986821840051) (-5772911740237649575456028) (-7931196440205388976239372) (by decide +kernel) eb80_s50 eb80_s51 eb80_s52
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb80_s54 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8325; r.1 = true ∧ (-4491349062710363500910762) ≤ r.2.1 := by decide +kernel
private theorem eb80_s55 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8332; r.1 = true ∧ (-5358333898751701379627394) ≤ r.2.1 := by decide +kernel
private theorem eb80_s56 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 8325 8332; r.1 = true ∧ (-7371163308432946259412722) ≤ r.2.1 := by decide +kernel
private theorem eb80_s57 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 8324; r.1 = true ∧ (-17220846269895011139950878) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 8324 8325 8332 (-4491349062710363500910762) (-5358333898751701379627394) (-7371163308432946259412722) (by decide +kernel) eb80_s54 eb80_s55 eb80_s56
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb80_s58 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 8308 8324; r.1 = true ∧ (-25582199840235071058355688) ≤ r.2.1 := by decide +kernel
private theorem eb80_s59 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 8307; r.1 = true ∧ (-61333571687530107571842017) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 8307 8308 8324 (-18530525577400025373535451) (-17220846269895011139950878) (-25582199840235071058355688) (by decide +kernel) eb80_s53 eb80_s57 eb80_s58
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb80_s60 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 8274 8307; r.1 = true ∧ (-87911773404022162491942778) ≤ r.2.1 := by decide +kernel
private theorem eb80_s61 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 8273; r.1 = true ∧ (-219599548518589724698410648) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 8273 8274 8307 (-70354203427037454634625853) (-61333571687530107571842017) (-87911773404022162491942778) (by decide +kernel) eb80_s49 eb80_s59 eb80_s60
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb80_s62 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8343; r.1 = true ∧ (-4156531498065914182344849) ≤ r.2.1 := by decide +kernel
private theorem eb80_s63 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8350; r.1 = true ∧ (-4937673518262889176283793) ≤ r.2.1 := by decide +kernel
private theorem eb80_s64 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 8343 8350; r.1 = true ∧ (-6807307327224443631102878) ≤ r.2.1 := by decide +kernel
private theorem eb80_s65 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 8342; r.1 = true ∧ (-15901512343553246989731520) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 8342 8343 8350 (-4156531498065914182344849) (-4937673518262889176283793) (-6807307327224443631102878) (by decide +kernel) eb80_s62 eb80_s63 eb80_s64
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb80_s66 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8359; r.1 = true ∧ (-2592347486223078514915085) ≤ r.2.1 := by decide +kernel
private theorem eb80_s67 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8366; r.1 = true ∧ (-345853045621947027012053) ≤ r.2.1 := by decide +kernel
private theorem eb80_s68 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 8359 8366; r.1 = true ∧ (-1456570637936267614164956) ≤ r.2.1 := by decide +kernel
private theorem eb80_s69 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 8358; r.1 = true ∧ (-4394771169781293156092094) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 8358 8359 8366 (-2592347486223078514915085) (-345853045621947027012053) (-1456570637936267614164956) (by decide +kernel) eb80_s66 eb80_s67 eb80_s68
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb80_s70 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 8342 8358; r.1 = true ∧ (-12159215352911053456027650) ≤ r.2.1 := by decide +kernel
private theorem eb80_s71 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 8341; r.1 = true ∧ (-32455498866245593601851264) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 8341 8342 8358 (-15901512343553246989731520) (-4394771169781293156092094) (-12159215352911053456027650) (by decide +kernel) eb80_s65 eb80_s69 eb80_s70
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb80_s72 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 8375; r.1 = true ∧ (-3887535177406550634381) ≤ r.2.1 := by decide +kernel
private theorem eb80_s73 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 8391; r.1 = true ∧ (-19038861515268109924) ≤ r.2.1 := by decide +kernel
private theorem eb80_s74 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 8375 8391; r.1 = true ∧ (-456835817367112202478) ≤ r.2.1 := by decide +kernel
private theorem eb80_s75 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 8374; r.1 = true ∧ (-4363409856288930946783) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 8374 8375 8391 (-3887535177406550634381) (-19038861515268109924) (-456835817367112202478) (by decide +kernel) eb80_s72 eb80_s73 eb80_s74
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb80_s76 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 8341 8374; r.1 = true ∧ (-473701253627318205074014) ≤ r.2.1 := by decide +kernel
private theorem eb80_s77 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 8340; r.1 = true ∧ (-32933563529729200737872061) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 8340 8341 8374 (-32455498866245593601851264) (-4363409856288930946783) (-473701253627318205074014) (by decide +kernel) eb80_s71 eb80_s75 eb80_s76
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb80_s78 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 8273 8340; r.1 = true ∧ (-107145115869766830526372736) ≤ r.2.1 := by decide +kernel
private theorem eb80_s79 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 8272; r.1 = true ∧ (-359678227918085755962655445) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 8272 8273 8340 (-219599548518589724698410648) (-32933563529729200737872061) (-107145115869766830526372736) (by decide +kernel) eb80_s61 eb80_s77 eb80_s78
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb80_s80 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 8138 8272; r.1 = true ∧ (-329136162842147699781834370) ≤ r.2.1 := by decide +kernel
def energyBlock80Lo : Int := (-902700933322088017483873559)
theorem energyBlock80_ok : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 64 8137; r.1 = true ∧ energyBlock80Lo ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 63 8137 8138 8272 (-213886542561854561739383744) (-359678227918085755962655445) (-329136162842147699781834370) (by decide +kernel) eb80_s39 eb80_s79 eb80_s80
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

private theorem eb73_s0 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7327; r.1 = true ∧ (-348814545550568464089) ≤ r.2.1 := by decide +kernel
private theorem eb73_s1 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7343; r.1 = true ∧ (-7372505686060962466) ≤ r.2.1 := by decide +kernel
private theorem eb73_s2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 7327 7343; r.1 = true ∧ (-74948207632278492440) ≤ r.2.1 := by decide +kernel
private theorem eb73_s3 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 7326; r.1 = true ∧ (-431135258868907918995) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 7326 7327 7343 (-348814545550568464089) (-7372505686060962466) (-74948207632278492440) (by decide +kernel) eb73_s0 eb73_s1 eb73_s2
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb73_s4 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7360; r.1 = true ∧ (-6055769598811105647) ≤ r.2.1 := by decide +kernel
private theorem eb73_s5 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7376; r.1 = true ∧ (-564427605386982855945) ≤ r.2.1 := by decide +kernel
private theorem eb73_s6 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 7360 7376; r.1 = true ∧ (-73277861673075753484) ≤ r.2.1 := by decide +kernel
private theorem eb73_s7 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 7359; r.1 = true ∧ (-643761236658869715076) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 7359 7360 7376 (-6055769598811105647) (-564427605386982855945) (-73277861673075753484) (by decide +kernel) eb73_s4 eb73_s5 eb73_s6
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb73_s8 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 7326 7359; r.1 = true ∧ (-396085055194437880550) ≤ r.2.1 := by decide +kernel
private theorem eb73_s9 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 7325; r.1 = true ∧ (-1470981550722215514621) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 7325 7326 7359 (-431135258868907918995) (-643761236658869715076) (-396085055194437880550) (by decide +kernel) eb73_s3 eb73_s7 eb73_s8
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb73_s10 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7395; r.1 = true ∧ (-27407649558039751142440) ≤ r.2.1 := by decide +kernel
private theorem eb73_s11 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7402; r.1 = true ∧ (-1012250384824422481833718) ≤ r.2.1 := by decide +kernel
private theorem eb73_s12 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 7395 7402; r.1 = true ∧ (-257995107843832071621344) ≤ r.2.1 := by decide +kernel
private theorem eb73_s13 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7394; r.1 = true ∧ (-1297653142226294304597502) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 7394 7395 7402 (-27407649558039751142440) (-1012250384824422481833718) (-257995107843832071621344) (by decide +kernel) eb73_s10 eb73_s11 eb73_s12
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb73_s14 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7411; r.1 = true ∧ (-81248436537143801496543) ≤ r.2.1 := by decide +kernel
private theorem eb73_s15 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7418; r.1 = true ∧ (-2415345427665061840173) ≤ r.2.1 := by decide +kernel
private theorem eb73_s16 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 7411 7418; r.1 = true ∧ (-22888184436998788278972) ≤ r.2.1 := by decide +kernel
private theorem eb73_s17 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7410; r.1 = true ∧ (-106551966401807651615688) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 7410 7411 7418 (-81248436537143801496543) (-2415345427665061840173) (-22888184436998788278972) (by decide +kernel) eb73_s14 eb73_s15 eb73_s16
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb73_s18 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 7394 7410; r.1 = true ∧ (-587116206715879966525590) ≤ r.2.1 := by decide +kernel
private theorem eb73_s19 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 7393; r.1 = true ∧ (-1991321315343981922738780) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 7393 7394 7410 (-1297653142226294304597502) (-106551966401807651615688) (-587116206715879966525590) (by decide +kernel) eb73_s13 eb73_s17 eb73_s18
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb73_s20 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7427; r.1 = true ∧ (-24373862598411150469) ≤ r.2.1 := by decide +kernel
private theorem eb73_s21 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7443; r.1 = true ∧ (-15770561984443677942427) ≤ r.2.1 := by decide +kernel
private theorem eb73_s22 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 7427 7443; r.1 = true ∧ (-962387932993514205670) ≤ r.2.1 := by decide +kernel
private theorem eb73_s23 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 7426; r.1 = true ∧ (-16757323780035603298566) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 7426 7427 7443 (-24373862598411150469) (-15770561984443677942427) (-962387932993514205670) (by decide +kernel) eb73_s20 eb73_s21 eb73_s22
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb73_s24 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 7393 7426; r.1 = true ∧ (-254230070931398298658838) ≤ r.2.1 := by decide +kernel
private theorem eb73_s25 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 7392; r.1 = true ∧ (-2262308710055415824696184) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 7392 7393 7426 (-1991321315343981922738780) (-16757323780035603298566) (-254230070931398298658838) (by decide +kernel) eb73_s19 eb73_s23 eb73_s24
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb73_s26 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 7325 7392; r.1 = true ∧ (-81259281285844104618078) ≤ r.2.1 := by decide +kernel
private theorem eb73_s27 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 7324; r.1 = true ∧ (-2345038972891982144828883) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 7324 7325 7392 (-1470981550722215514621) (-2262308710055415824696184) (-81259281285844104618078) (by decide +kernel) eb73_s9 eb73_s25 eb73_s26
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb73_s28 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7463; r.1 = true ∧ (-293994553506593065379080) ≤ r.2.1 := by decide +kernel
private theorem eb73_s29 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7470; r.1 = true ∧ (-3189943137714860831230051) ≤ r.2.1 := by decide +kernel
private theorem eb73_s30 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 7463 7470; r.1 = true ∧ (-1506809494225398275354076) ≤ r.2.1 := by decide +kernel
private theorem eb73_s31 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7462; r.1 = true ∧ (-4990747185446852171963207) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 7462 7463 7470 (-293994553506593065379080) (-3189943137714860831230051) (-1506809494225398275354076) (by decide +kernel) eb73_s28 eb73_s29 eb73_s30
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb73_s32 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7479; r.1 = true ∧ (-652692852575535700854971) ≤ r.2.1 := by decide +kernel
private theorem eb73_s33 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7486; r.1 = true ∧ (-25317996286774761495408) ≤ r.2.1 := by decide +kernel
private theorem eb73_s34 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 7479 7486; r.1 = true ∧ (-204025688886422317317744) ≤ r.2.1 := by decide +kernel
private theorem eb73_s35 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7478; r.1 = true ∧ (-882036537748732779668123) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 7478 7479 7486 (-652692852575535700854971) (-25317996286774761495408) (-204025688886422317317744) (by decide +kernel) eb73_s32 eb73_s33 eb73_s34
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb73_s36 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 7462 7478; r.1 = true ∧ (-3256682185686927447951458) ≤ r.2.1 := by decide +kernel
private theorem eb73_s37 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 7461; r.1 = true ∧ (-9129465908882512399582788) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 7461 7462 7478 (-4990747185446852171963207) (-882036537748732779668123) (-3256682185686927447951458) (by decide +kernel) eb73_s31 eb73_s35 eb73_s36
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb73_s38 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7495; r.1 = true ∧ (-1040272876295331168783) ≤ r.2.1 := by decide +kernel
private theorem eb73_s39 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7511; r.1 = true ∧ (-14074512459724366145) ≤ r.2.1 := by decide +kernel
private theorem eb73_s40 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 7495 7511; r.1 = true ∧ (-199998763735039118126) ≤ r.2.1 := by decide +kernel
private theorem eb73_s41 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 7494; r.1 = true ∧ (-1254346152490094653054) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 7494 7495 7511 (-1040272876295331168783) (-14074512459724366145) (-199998763735039118126) (by decide +kernel) eb73_s38 eb73_s39 eb73_s40
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb73_s42 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 7461 7494; r.1 = true ∧ (-149753866349229325485320) ≤ r.2.1 := by decide +kernel
private theorem eb73_s43 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 7460; r.1 = true ∧ (-9280474121384231819721162) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 7460 7461 7494 (-9129465908882512399582788) (-1254346152490094653054) (-149753866349229325485320) (by decide +kernel) eb73_s37 eb73_s41 eb73_s42
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb73_s44 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7529; r.1 = true ∧ (-16763832680971936616) ≤ r.2.1 := by decide +kernel
private theorem eb73_s45 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7545; r.1 = true ∧ (-24659228796298544719221) ≤ r.2.1 := by decide +kernel
private theorem eb73_s46 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 7529 7545; r.1 = true ∧ (-1068928642152361766940) ≤ r.2.1 := by decide +kernel
private theorem eb73_s47 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 7528; r.1 = true ∧ (-25744921271131878422777) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 7528 7529 7545 (-16763832680971936616) (-24659228796298544719221) (-1068928642152361766940) (by decide +kernel) eb73_s44 eb73_s45 eb73_s46
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb73_s48 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7563; r.1 = true ∧ (-427412329258605984447078) ≤ r.2.1 := by decide +kernel
private theorem eb73_s49 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7570; r.1 = true ∧ (-4889995946348722619464873) ≤ r.2.1 := by decide +kernel
private theorem eb73_s50 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 7563 7570; r.1 = true ∧ (-2238873965955556303609294) ≤ r.2.1 := by decide +kernel
private theorem eb73_s51 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7562; r.1 = true ∧ (-7556282241562884907521245) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 7562 7563 7570 (-427412329258605984447078) (-4889995946348722619464873) (-2238873965955556303609294) (by decide +kernel) eb73_s48 eb73_s49 eb73_s50
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb73_s52 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7579; r.1 = true ∧ (-11977713501876495942937762) ≤ r.2.1 := by decide +kernel
private theorem eb73_s53 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7586; r.1 = true ∧ (-15365102422675167310988327) ≤ r.2.1 := by decide +kernel
private theorem eb73_s54 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 7579 7586; r.1 = true ∧ (-20389514445204740622400386) ≤ r.2.1 := by decide +kernel
private theorem eb73_s55 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7578; r.1 = true ∧ (-47732330369756403876326475) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 7578 7579 7586 (-11977713501876495942937762) (-15365102422675167310988327) (-20389514445204740622400386) (by decide +kernel) eb73_s52 eb73_s53 eb73_s54
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb73_s56 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 7562 7578; r.1 = true ∧ (-27698523323537984026143662) ≤ r.2.1 := by decide +kernel
private theorem eb73_s57 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 7561; r.1 = true ∧ (-82987135934857272809991382) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 7561 7562 7578 (-7556282241562884907521245) (-47732330369756403876326475) (-27698523323537984026143662) (by decide +kernel) eb73_s51 eb73_s55 eb73_s56
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb73_s58 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 7528 7561; r.1 = true ∧ (-1883290262973896438955052) ≤ r.2.1 := by decide +kernel
private theorem eb73_s59 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 7527; r.1 = true ∧ (-84896171119102301127369211) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 7527 7528 7561 (-25744921271131878422777) (-82987135934857272809991382) (-1883290262973896438955052) (by decide +kernel) eb73_s47 eb73_s57 eb73_s58
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb73_s60 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 7460 7527; r.1 = true ∧ (-35143922973294399851608110) ≤ r.2.1 := by decide +kernel
private theorem eb73_s61 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 7459; r.1 = true ∧ (-129320568213780932798698483) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 7459 7460 7527 (-9280474121384231819721162) (-84896171119102301127369211) (-35143922973294399851608110) (by decide +kernel) eb73_s43 eb73_s59 eb73_s60
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb73_s62 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 7324 7459; r.1 = true ∧ (-22215423551925825708292146) ≤ r.2.1 := by decide +kernel
def energyBlock73Lo : Int := (-153881030738598740651819512)
theorem energyBlock73_ok : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 64 7323; r.1 = true ∧ energyBlock73Lo ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 63 7323 7324 7459 (-2345038972891982144828883) (-129320568213780932798698483) (-22215423551925825708292146) (by decide +kernel) eb73_s27 eb73_s61 eb73_s62
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

private theorem eb83_s0 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 7596 8137; r.1 = true ∧ (-482550340326000076378215048) ≤ r.2.1 := by decide +kernel
private theorem eb83_s1 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 7867 8138; r.1 = true ∧ (-73862548888036026936243916) ≤ r.2.1 := by decide +kernel
private theorem eb83_s2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 8002 8138; r.1 = true ∧ (-296910346198046971127089654) ≤ r.2.1 := by decide +kernel
private theorem eb83_s3 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 8069 8138; r.1 = true ∧ (-12603182158664474826316206) ≤ r.2.1 := by decide +kernel
private theorem eb83_s4 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 8001 8138; r.1 = true ∧ (-309513528356711445953405860) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 59 8001 8138 8002 8069 (-296910346198046971127089654) (-12603182158664474826316206) (by decide +kernel) eb83_s2 eb83_s3
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb83_s5 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 7866 8138; r.1 = true ∧ (-383376077244747472889649776) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 60 7866 8138 7867 8001 (-73862548888036026936243916) (-309513528356711445953405860) (by decide +kernel) eb83_s1 eb83_s4
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb83_s6 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 7866 8272; r.1 = true ∧ (-329889889319066116687125268) ≤ r.2.1 := by decide +kernel
private theorem eb83_s7 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 7866 8137; r.1 = true ∧ (-713265966563813589576775044) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 61 7866 8137 8138 8272 (-383376077244747472889649776) (-329889889319066116687125268) (by decide +kernel) eb83_s5 eb83_s6
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb83_s8 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 7595 8137; r.1 = true ∧ (-1195816306889813665954990092) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 62 7595 8137 7596 7866 (-482550340326000076378215048) (-713265966563813589576775044) (by decide +kernel) eb83_s0 eb83_s7
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb83_s9 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 7595 8407; r.1 = true ∧ (-276106915792226796107557974) ≤ r.2.1 := by decide +kernel
def energyBlock83Lo : Int := (-1471923222682040462062548066)
theorem energyBlock83_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 7595 8136; r.1 = true ∧ energyBlock83Lo ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 63 7595 8136 8137 8407 (-1195816306889813665954990092) (-276106915792226796107557974) (by decide +kernel) eb83_s8 eb83_s9
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

def energyBlock74Lo : Int := (-444110854931952296848602002)
theorem energyBlock74_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 7053 7323; r.1 = true ∧ energyBlock74Lo ≤ r.2.1 := by decide +kernel

end Trace86.Cert

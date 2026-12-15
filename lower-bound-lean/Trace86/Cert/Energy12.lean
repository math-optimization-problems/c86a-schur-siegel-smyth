module

public import Trace86.Cert.Tree

@[expose] public section

namespace Trace86.Cert

open Trace86.Fmm

private theorem eb42_s0 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3803; r.1 = true ∧ (-2990443046900146260441125) ≤ r.2.1 := by decide +kernel
private theorem eb42_s1 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3810; r.1 = true ∧ (-103836646737096800135132) ≤ r.2.1 := by decide +kernel
private theorem eb42_s2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 3803 3810; r.1 = true ∧ (-893249867097712174674664) ≤ r.2.1 := by decide +kernel
private theorem eb42_s3 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3802; r.1 = true ∧ (-3987529560734955235250921) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 3802 3803 3810 (-2990443046900146260441125) (-103836646737096800135132) (-893249867097712174674664) (by decide +kernel) eb42_s0 eb42_s1 eb42_s2
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb42_s4 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3817; r.1 = true ∧ (-2554958185526718553760) ≤ r.2.1 := by decide +kernel
private theorem eb42_s5 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 3802 3817; r.1 = true ∧ (-151945654784553148446744) ≤ r.2.1 := by decide +kernel
private theorem eb42_s6 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 3801; r.1 = true ∧ (-4142030173705035102251425) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 3801 3802 3817 (-3987529560734955235250921) (-2554958185526718553760) (-151945654784553148446744) (by decide +kernel) eb42_s3 eb42_s4 eb42_s5
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb42_s7 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3834; r.1 = true ∧ (-19095498480889515737) ≤ r.2.1 := by decide +kernel
private theorem eb42_s8 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3850; r.1 = true ∧ (-236733058669233996795) ≤ r.2.1 := by decide +kernel
private theorem eb42_s9 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 3834 3850; r.1 = true ∧ (-98665600522016977008) ≤ r.2.1 := by decide +kernel
private theorem eb42_s10 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 3833; r.1 = true ∧ (-354494157672140489540) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 3833 3834 3850 (-19095498480889515737) (-236733058669233996795) (-98665600522016977008) (by decide +kernel) eb42_s7 eb42_s8 eb42_s9
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb42_s11 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 3801 3833; r.1 = true ∧ (-51571402798065016946492) ≤ r.2.1 := by decide +kernel
private theorem eb42_s12 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 3800; r.1 = true ∧ (-4193956070660772259687457) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 3800 3801 3833 (-4142030173705035102251425) (-354494157672140489540) (-51571402798065016946492) (by decide +kernel) eb42_s6 eb42_s10 eb42_s11
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb42_s13 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3869; r.1 = true ∧ (-48545213289392588207568) ≤ r.2.1 := by decide +kernel
private theorem eb42_s14 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3876; r.1 = true ∧ (-916553964894103986493446) ≤ r.2.1 := by decide +kernel
private theorem eb42_s15 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 3869 3876; r.1 = true ∧ (-345323641171536150585014) ≤ r.2.1 := by decide +kernel
private theorem eb42_s16 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3868; r.1 = true ∧ (-1310422819355032725286028) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 3868 3869 3876 (-48545213289392588207568) (-916553964894103986493446) (-345323641171536150585014) (by decide +kernel) eb42_s13 eb42_s14 eb42_s15
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb42_s17 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3885; r.1 = true ∧ (-2902305090674690675879401) ≤ r.2.1 := by decide +kernel
private theorem eb42_s18 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3892; r.1 = true ∧ (-19500529055597799139664747) ≤ r.2.1 := by decide +kernel
private theorem eb42_s19 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 3885 3892; r.1 = true ∧ (-11816040387936103597873044) ≤ r.2.1 := by decide +kernel
private theorem eb42_s20 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3884; r.1 = true ∧ (-34218874534208593413417192) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 3884 3885 3892 (-2902305090674690675879401) (-19500529055597799139664747) (-11816040387936103597873044) (by decide +kernel) eb42_s17 eb42_s18 eb42_s19
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb42_s21 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 3868 3884; r.1 = true ∧ (-10292451813093234969931022) ≤ r.2.1 := by decide +kernel
private theorem eb42_s22 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 3867; r.1 = true ∧ (-45821749166656861108634242) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 3867 3868 3884 (-1310422819355032725286028) (-34218874534208593413417192) (-10292451813093234969931022) (by decide +kernel) eb42_s16 eb42_s20 eb42_s21
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb42_s23 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3902; r.1 = true ∧ (-70192346979239504640246282) ≤ r.2.1 := by decide +kernel
private theorem eb42_s24 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3909; r.1 = true ∧ (-83257166879971810703067436) ≤ r.2.1 := by decide +kernel
private theorem eb42_s25 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 3902 3909; r.1 = true ∧ (-114921505060552409885484202) ≤ r.2.1 := by decide +kernel
private theorem eb42_s26 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3901; r.1 = true ∧ (-268371018919763725228797920) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 3901 3902 3909 (-70192346979239504640246282) (-83257166879971810703067436) (-114921505060552409885484202) (by decide +kernel) eb42_s23 eb42_s24 eb42_s25
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb42_s27 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3918; r.1 = true ∧ (-42025598129939865112729861) ≤ r.2.1 := by decide +kernel
private theorem eb42_s28 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3925; r.1 = true ∧ (-10576536927245313612747776) ≤ r.2.1 := by decide +kernel
private theorem eb42_s29 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 3918 3925; r.1 = true ∧ (-32429734816522770890062560) ≤ r.2.1 := by decide +kernel
private theorem eb42_s30 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3917; r.1 = true ∧ (-85031869873707949615540197) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 3917 3918 3925 (-42025598129939865112729861) (-10576536927245313612747776) (-32429734816522770890062560) (by decide +kernel) eb42_s27 eb42_s28 eb42_s29
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb42_s31 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 3901 3917; r.1 = true ∧ (-219542973656551978405832636) ≤ r.2.1 := by decide +kernel
private theorem eb42_s32 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 3900; r.1 = true ∧ (-572945862450023653250170753) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 3900 3901 3917 (-268371018919763725228797920) (-85031869873707949615540197) (-219542973656551978405832636) (by decide +kernel) eb42_s26 eb42_s30 eb42_s31
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb42_s33 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 3867 3900; r.1 = true ∧ (-228564344578653564802242572) ≤ r.2.1 := by decide +kernel
private theorem eb42_s34 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 3866; r.1 = true ∧ (-847331956195334079161047567) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 3866 3867 3900 (-45821749166656861108634242) (-572945862450023653250170753) (-228564344578653564802242572) (by decide +kernel) eb42_s22 eb42_s32 eb42_s33
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb42_s35 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 3800 3866; r.1 = true ∧ (-74105939045481167073315108) ≤ r.2.1 := by decide +kernel
private theorem eb42_s36 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 3799; r.1 = true ∧ (-925631851311476018494050132) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 3799 3800 3866 (-4193956070660772259687457) (-847331956195334079161047567) (-74105939045481167073315108) (by decide +kernel) eb42_s12 eb42_s34 eb42_s35
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb42_s37 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3937; r.1 = true ∧ (-3037321755359261619688120) ≤ r.2.1 := by decide +kernel
private theorem eb42_s38 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3944; r.1 = true ∧ (-579443375862730134221938) ≤ r.2.1 := by decide +kernel
private theorem eb42_s39 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 3937 3944; r.1 = true ∧ (-2149110695720451831241012) ≤ r.2.1 := by decide +kernel
private theorem eb42_s40 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3936; r.1 = true ∧ (-5765875826942443585151070) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 3936 3937 3944 (-3037321755359261619688120) (-579443375862730134221938) (-2149110695720451831241012) (by decide +kernel) eb42_s37 eb42_s38 eb42_s39
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb42_s41 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3952; r.1 = true ∧ (-6854495153209911705418) ≤ r.2.1 := by decide +kernel
private theorem eb42_s42 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 3936 3952; r.1 = true ∧ (-299115516609860471521014) ≤ r.2.1 := by decide +kernel
private theorem eb42_s43 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 3935; r.1 = true ∧ (-6071845838705513968377502) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 3935 3936 3952 (-5765875826942443585151070) (-6854495153209911705418) (-299115516609860471521014) (by decide +kernel) eb42_s40 eb42_s41 eb42_s42
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb42_s44 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3969; r.1 = true ∧ (-25197901146244442418) ≤ r.2.1 := by decide +kernel
private theorem eb42_s45 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3985; r.1 = true ∧ (-8522786985201227549938) ≤ r.2.1 := by decide +kernel
private theorem eb42_s46 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 3969 3985; r.1 = true ∧ (-793155933773779740566) ≤ r.2.1 := by decide +kernel
private theorem eb42_s47 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 3968; r.1 = true ∧ (-9341140820121251732922) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 3968 3969 3985 (-25197901146244442418) (-8522786985201227549938) (-793155933773779740566) (by decide +kernel) eb42_s44 eb42_s45 eb42_s46
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb42_s48 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 3935 3968; r.1 = true ∧ (-328951188694339014232476) ≤ r.2.1 := by decide +kernel
private theorem eb42_s49 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 3934; r.1 = true ∧ (-6410138168219974234342900) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 3934 3935 3968 (-6071845838705513968377502) (-9341140820121251732922) (-328951188694339014232476) (by decide +kernel) eb42_s43 eb42_s47 eb42_s48
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb42_s50 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4004; r.1 = true ∧ (-70073883479539981232190) ≤ r.2.1 := by decide +kernel
private theorem eb42_s51 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4011; r.1 = true ∧ (-761187573044111716712930) ≤ r.2.1 := by decide +kernel
private theorem eb42_s52 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 4004 4011; r.1 = true ∧ (-379257361794603370607344) ≤ r.2.1 := by decide +kernel
private theorem eb42_s53 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4003; r.1 = true ∧ (-1210518818318255068552464) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 4003 4004 4011 (-70073883479539981232190) (-761187573044111716712930) (-379257361794603370607344) (by decide +kernel) eb42_s50 eb42_s51 eb42_s52
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb42_s54 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4020; r.1 = true ∧ (-6177327305277719700691696) ≤ r.2.1 := by decide +kernel
private theorem eb42_s55 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4027; r.1 = true ∧ (-6101148354952125119578933) ≤ r.2.1 := by decide +kernel
private theorem eb42_s56 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 4020 4027; r.1 = true ∧ (-9696756943736860336205064) ≤ r.2.1 := by decide +kernel
private theorem eb42_s57 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4019; r.1 = true ∧ (-21975232603966705156475693) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 4019 4020 4027 (-6177327305277719700691696) (-6101148354952125119578933) (-9696756943736860336205064) (by decide +kernel) eb42_s54 eb42_s55 eb42_s56
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb42_s58 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 4003 4019; r.1 = true ∧ (-7931362560811829753691222) ≤ r.2.1 := by decide +kernel
private theorem eb42_s59 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 4002; r.1 = true ∧ (-31117113983096789978719379) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 4002 4003 4019 (-1210518818318255068552464) (-21975232603966705156475693) (-7931362560811829753691222) (by decide +kernel) eb42_s53 eb42_s57 eb42_s58
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb42_s60 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4037; r.1 = true ∧ (-527511191333493431796213) ≤ r.2.1 := by decide +kernel
private theorem eb42_s61 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4044; r.1 = true ∧ (-14705843030296509604024) ≤ r.2.1 := by decide +kernel
private theorem eb42_s62 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 4037 4044; r.1 = true ∧ (-140450106191737335216378) ≤ r.2.1 := by decide +kernel
private theorem eb42_s63 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4036; r.1 = true ∧ (-682667140555527276616615) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 4036 4037 4044 (-527511191333493431796213) (-14705843030296509604024) (-140450106191737335216378) (by decide +kernel) eb42_s60 eb42_s61 eb42_s62
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb42_s64 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4052; r.1 = true ∧ (-347501765586487510452) ≤ r.2.1 := by decide +kernel
private theorem eb42_s65 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 4036 4052; r.1 = true ∧ (-23121763961265944469168) ≤ r.2.1 := by decide +kernel
private theorem eb42_s66 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 4035; r.1 = true ∧ (-706136406282379708596235) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 4035 4036 4052 (-682667140555527276616615) (-347501765586487510452) (-23121763961265944469168) (by decide +kernel) eb42_s63 eb42_s64 eb42_s65
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb42_s67 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 4002 4035; r.1 = true ∧ (-7015188503643846476605372) ≤ r.2.1 := by decide +kernel
private theorem eb42_s68 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 4001; r.1 = true ∧ (-38838438893023016163920986) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 4001 4002 4035 (-31117113983096789978719379) (-706136406282379708596235) (-7015188503643846476605372) (by decide +kernel) eb42_s59 eb42_s66 eb42_s67
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb42_s69 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 3934 4001; r.1 = true ∧ (-23231882523108975391249034) ≤ r.2.1 := by decide +kernel
private theorem eb42_s70 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 3933; r.1 = true ∧ (-68480459584351965789512920) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 3933 3934 4001 (-6410138168219974234342900) (-38838438893023016163920986) (-23231882523108975391249034) (by decide +kernel) eb42_s49 eb42_s68 eb42_s69
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb42_s71 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 3799 3933; r.1 = true ∧ (-345739158993451268981967460) ≤ r.2.1 := by decide +kernel
def energyBlock42Lo : Int := (-1339851469889279253265530512)
theorem energyBlock42_ok : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 64 3798; r.1 = true ∧ energyBlock42Lo ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 63 3798 3799 3933 (-925631851311476018494050132) (-68480459584351965789512920) (-345739158993451268981967460) (by decide +kernel) eb42_s36 eb42_s70 eb42_s71
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

private theorem eb31_s0 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2989; r.1 = true ∧ (-19898400779560734623514267) ≤ r.2.1 := by decide +kernel
private theorem eb31_s1 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2996; r.1 = true ∧ (-123987407664472150643499930) ≤ r.2.1 := by decide +kernel
private theorem eb31_s2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 2989 2996; r.1 = true ∧ (-75963095783382443264499536) ≤ r.2.1 := by decide +kernel
private theorem eb31_s3 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2988; r.1 = true ∧ (-219848904227415328531513733) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 2988 2989 2996 (-19898400779560734623514267) (-123987407664472150643499930) (-75963095783382443264499536) (by decide +kernel) eb31_s0 eb31_s1 eb31_s2
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb31_s4 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3005; r.1 = true ∧ (-124612829212242409282364198) ≤ r.2.1 := by decide +kernel
private theorem eb31_s5 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3012; r.1 = true ∧ (-63467979096107820965781772) ≤ r.2.1 := by decide +kernel
private theorem eb31_s6 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 3005 3012; r.1 = true ∧ (-134923635142662956297757474) ≤ r.2.1 := by decide +kernel
private theorem eb31_s7 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3004; r.1 = true ∧ (-323004443451013186545903444) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 3004 3005 3012 (-124612829212242409282364198) (-63467979096107820965781772) (-134923635142662956297757474) (by decide +kernel) eb31_s4 eb31_s5 eb31_s6
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb31_s8 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 2988 3004; r.1 = true ∧ (-392192690258410008958704990) ≤ r.2.1 := by decide +kernel
private theorem eb31_s9 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 2987; r.1 = true ∧ (-935046037936838524036122167) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 2987 2988 3004 (-219848904227415328531513733) (-323004443451013186545903444) (-392192690258410008958704990) (by decide +kernel) eb31_s3 eb31_s7 eb31_s8
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb31_s10 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3022; r.1 = true ∧ (-7471377781190750319534963) ≤ r.2.1 := by decide +kernel
private theorem eb31_s11 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3029; r.1 = true ∧ (-1764372899825904928793031) ≤ r.2.1 := by decide +kernel
private theorem eb31_s12 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 3022 3029; r.1 = true ∧ (-5855084149176539308456792) ≤ r.2.1 := by decide +kernel
private theorem eb31_s13 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3021; r.1 = true ∧ (-15090834830193194556784786) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 3021 3022 3029 (-7471377781190750319534963) (-1764372899825904928793031) (-5855084149176539308456792) (by decide +kernel) eb31_s10 eb31_s11 eb31_s12
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb31_s14 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3037; r.1 = true ∧ (-39360200386477954445413) ≤ r.2.1 := by decide +kernel
private theorem eb31_s15 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 3021 3037; r.1 = true ∧ (-1162071983981392490396680) ≤ r.2.1 := by decide +kernel
private theorem eb31_s16 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 3020; r.1 = true ∧ (-16292267014561065001626879) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 3020 3021 3037 (-15090834830193194556784786) (-39360200386477954445413) (-1162071983981392490396680) (by decide +kernel) eb31_s13 eb31_s14 eb31_s15
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb31_s17 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 2987 3020; r.1 = true ∧ (-169937596064474663058552106) ≤ r.2.1 := by decide +kernel
private theorem eb31_s18 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 2986; r.1 = true ∧ (-1121275901015874252096301152) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 2986 2987 3020 (-935046037936838524036122167) (-16292267014561065001626879) (-169937596064474663058552106) (by decide +kernel) eb31_s9 eb31_s16 eb31_s17
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb31_s19 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3055; r.1 = true ∧ (-25571561772215751771) ≤ r.2.1 := by decide +kernel
private theorem eb31_s20 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3071; r.1 = true ∧ (-1713385697019858082691) ≤ r.2.1 := by decide +kernel
private theorem eb31_s21 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 3055 3071; r.1 = true ∧ (-338687420934021544250) ≤ r.2.1 := by decide +kernel
private theorem eb31_s22 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 3054; r.1 = true ∧ (-2077644679726095378712) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 3054 3055 3071 (-25571561772215751771) (-1713385697019858082691) (-338687420934021544250) (by decide +kernel) eb31_s19 eb31_s20 eb31_s21
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb31_s23 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3089; r.1 = true ∧ (-48583068511487572226174) ≤ r.2.1 := by decide +kernel
private theorem eb31_s24 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3096; r.1 = true ∧ (-1293361335506838744327708) ≤ r.2.1 := by decide +kernel
private theorem eb31_s25 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 3089 3096; r.1 = true ∧ (-409441498241193110336178) ≤ r.2.1 := by decide +kernel
private theorem eb31_s26 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3088; r.1 = true ∧ (-1751385902259519426890060) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 3088 3089 3096 (-48583068511487572226174) (-1293361335506838744327708) (-409441498241193110336178) (by decide +kernel) eb31_s23 eb31_s24 eb31_s25
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb31_s27 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3105; r.1 = true ∧ (-6407858312192359913789048) ≤ r.2.1 := by decide +kernel
private theorem eb31_s28 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3112; r.1 = true ∧ (-46805375446582784204263048) ≤ r.2.1 := by decide +kernel
private theorem eb31_s29 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 3105 3112; r.1 = true ∧ (-26704923924429051666118318) ≤ r.2.1 := by decide +kernel
private theorem eb31_s30 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3104; r.1 = true ∧ (-79918157683204195784170414) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 3104 3105 3112 (-6407858312192359913789048) (-46805375446582784204263048) (-26704923924429051666118318) (by decide +kernel) eb31_s27 eb31_s28 eb31_s29
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb31_s31 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 3088 3104; r.1 = true ∧ (-17665989563752144896936422) ≤ r.2.1 := by decide +kernel
private theorem eb31_s32 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 3087; r.1 = true ∧ (-99335533149215860107996896) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 3087 3088 3104 (-1751385902259519426890060) (-79918157683204195784170414) (-17665989563752144896936422) (by decide +kernel) eb31_s26 eb31_s30 eb31_s31
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb31_s33 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 3054 3087; r.1 = true ∧ (-607546227424284008887200) ≤ r.2.1 := by decide +kernel
private theorem eb31_s34 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 3053; r.1 = true ∧ (-99945157021319870212262808) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 3053 3054 3087 (-2077644679726095378712) (-99335533149215860107996896) (-607546227424284008887200) (by decide +kernel) eb31_s22 eb31_s32 eb31_s33
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb31_s35 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 2987 3053; r.1 = true ∧ (-401636307504237764463783856) ≤ r.2.1 := by decide +kernel
private theorem eb31_s36 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 3020 3053; r.1 = true ∧ (-59974820656510055296593552) ≤ r.2.1 := by decide +kernel
private theorem eb31_s37 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 2986 3053; r.1 = true ∧ (-461611128160747819760377408) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 61 2986 3053 2987 3020 (-401636307504237764463783856) (-59974820656510055296593552) (by decide +kernel) eb31_s35 eb31_s36
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb31_s38 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 2985; r.1 = true ∧ (-1682832186197941942068941368) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 2985 2986 3053 (-1121275901015874252096301152) (-99945157021319870212262808) (-461611128160747819760377408) (by decide +kernel) eb31_s18 eb31_s34 eb31_s37
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb31_s39 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3124; r.1 = true ∧ (-30243344277155840806650214) ≤ r.2.1 := by decide +kernel
private theorem eb31_s40 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3131; r.1 = true ∧ (-4052706432441523300019937) ≤ r.2.1 := by decide +kernel
private theorem eb31_s41 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 3124 3131; r.1 = true ∧ (-16944395748871849496600530) ≤ r.2.1 := by decide +kernel
private theorem eb31_s42 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3123; r.1 = true ∧ (-51240446458469213603270681) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 3123 3124 3131 (-30243344277155840806650214) (-4052706432441523300019937) (-16944395748871849496600530) (by decide +kernel) eb31_s39 eb31_s40 eb31_s41
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb31_s43 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3140; r.1 = true ∧ (-1310641404303292510118661) ≤ r.2.1 := by decide +kernel
private theorem eb31_s44 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3147; r.1 = true ∧ (-96580489749967403867901) ≤ r.2.1 := by decide +kernel
private theorem eb31_s45 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 3140 3147; r.1 = true ∧ (-566056141837865327637832) ≤ r.2.1 := by decide +kernel
private theorem eb31_s46 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3139; r.1 = true ∧ (-1973278035891125241624394) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 3139 3140 3147 (-1310641404303292510118661) (-96580489749967403867901) (-566056141837865327637832) (by decide +kernel) eb31_s43 eb31_s44 eb31_s45
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb31_s47 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 3123 3139; r.1 = true ∧ (-14954465883267773132193566) ≤ r.2.1 := by decide +kernel
private theorem eb31_s48 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 3122; r.1 = true ∧ (-68168190377628111977088641) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 3122 3123 3139 (-51240446458469213603270681) (-1973278035891125241624394) (-14954465883267773132193566) (by decide +kernel) eb31_s42 eb31_s46 eb31_s47
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb31_s49 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3156; r.1 = true ∧ (-1622647376026651751818) ≤ r.2.1 := by decide +kernel
private theorem eb31_s50 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3172; r.1 = true ∧ (-9459513704189328851) ≤ r.2.1 := by decide +kernel
private theorem eb31_s51 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 3156 3172; r.1 = true ∧ (-204090659719741596280) ≤ r.2.1 := by decide +kernel
private theorem eb31_s52 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 3155; r.1 = true ∧ (-1836197549450582676949) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 3155 3156 3172 (-1622647376026651751818) (-9459513704189328851) (-204090659719741596280) (by decide +kernel) eb31_s49 eb31_s50 eb31_s51
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb31_s53 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 3122 3155; r.1 = true ∧ (-455609153631298586930284) ≤ r.2.1 := by decide +kernel
private theorem eb31_s54 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 3121; r.1 = true ∧ (-68625635728808861146695874) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 3121 3122 3155 (-68168190377628111977088641) (-1836197549450582676949) (-455609153631298586930284) (by decide +kernel) eb31_s48 eb31_s52 eb31_s53
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb31_s55 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3190; r.1 = true ∧ (-2564064538570572344) ≤ r.2.1 := by decide +kernel
private theorem eb31_s56 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3206; r.1 = true ∧ (-1338771414869230080) ≤ r.2.1 := by decide +kernel
private theorem eb31_s57 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 3190 3206; r.1 = true ∧ (-2622005766842043426) ≤ r.2.1 := by decide +kernel
private theorem eb31_s58 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 3189; r.1 = true ∧ (-6524841720281845850) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 3189 3190 3206 (-2564064538570572344) (-1338771414869230080) (-2622005766842043426) (by decide +kernel) eb31_s55 eb31_s56 eb31_s57
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb31_s59 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3223; r.1 = true ∧ (-1028763377275731054) ≤ r.2.1 := by decide +kernel
private theorem eb31_s60 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3239; r.1 = true ∧ (-887614546437590636) ≤ r.2.1 := by decide +kernel
private theorem eb31_s61 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 3223 3239; r.1 = true ∧ (-1365196428765662354) ≤ r.2.1 := by decide +kernel
private theorem eb31_s62 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 3222; r.1 = true ∧ (-3281574352478984044) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 3222 3223 3239 (-1028763377275731054) (-887614546437590636) (-1365196428765662354) (by decide +kernel) eb31_s59 eb31_s60 eb31_s61
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb31_s63 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 3189 3222; r.1 = true ∧ (-6072785984940739116) ≤ r.2.1 := by decide +kernel
private theorem eb31_s64 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 3188; r.1 = true ∧ (-15879202057701569010) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 3188 3189 3222 (-6524841720281845850) (-3281574352478984044) (-6072785984940739116) (by decide +kernel) eb31_s58 eb31_s62 eb31_s63
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb31_s65 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 3121 3188; r.1 = true ∧ (-41258938587203047289796) ≤ r.2.1 := by decide +kernel
private theorem eb31_s66 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 3120; r.1 = true ∧ (-68666910546598121895554680) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 3120 3121 3188 (-68625635728808861146695874) (-15879202057701569010) (-41258938587203047289796) (by decide +kernel) eb31_s54 eb31_s64 eb31_s65
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb31_s67 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 2985 3120; r.1 = true ∧ (-456196334218768531507415044) ≤ r.2.1 := by decide +kernel
def energyBlock31Lo : Int := (-2207695430963308595471911092)
theorem energyBlock31_ok : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 64 2984; r.1 = true ∧ energyBlock31Lo ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 63 2984 2985 3120 (-1682832186197941942068941368) (-68666910546598121895554680) (-456196334218768531507415044) (by decide +kernel) eb31_s38 eb31_s66 eb31_s67
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

private theorem eb33_s0 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 2173 2714; r.1 = true ∧ (-1447727630135531045272559264) ≤ r.2.1 := by decide +kernel
private theorem eb33_s1 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 2444 2715; r.1 = true ∧ (-1671105261221078343970569658) ≤ r.2.1 := by decide +kernel
private theorem eb33_s2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 57 2578 2718; r.1 = true ∧ (-31023085978131757961427016) ≤ r.2.1 := by decide +kernel
private theorem eb33_s3 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 57 2578 2733; r.1 = true ∧ (-136888025213365064246816818) ≤ r.2.1 := by decide +kernel
private theorem eb33_s4 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 58 2578 2717; r.1 = true ∧ (-167911111191496822208243834) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 57 2578 2717 2718 2733 (-31023085978131757961427016) (-136888025213365064246816818) (by decide +kernel) eb33_s2 eb33_s3
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb33_s5 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 58 2578 2749; r.1 = true ∧ (-114004093804862701288217360) ≤ r.2.1 := by decide +kernel
private theorem eb33_s6 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 2578 2716; r.1 = true ∧ (-281915204996359523496461194) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 58 2578 2716 2717 2749 (-167911111191496822208243834) (-114004093804862701288217360) (by decide +kernel) eb33_s4 eb33_s5
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb33_s7 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 2578 2782; r.1 = true ∧ (-2483547999664800841498972) ≤ r.2.1 := by decide +kernel
private theorem eb33_s8 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 2578 2715; r.1 = true ∧ (-284398752996024324337960166) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 59 2578 2715 2716 2782 (-281915204996359523496461194) (-2483547999664800841498972) (by decide +kernel) eb33_s6 eb33_s7
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb33_s9 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 2443 2715; r.1 = true ∧ (-1955504014217102668308529824) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 60 2443 2715 2444 2578 (-1671105261221078343970569658) (-284398752996024324337960166) (by decide +kernel) eb33_s1 eb33_s8
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb33_s10 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 2443 2849; r.1 = true ∧ (-619203783221698822057983532) ≤ r.2.1 := by decide +kernel
private theorem eb33_s11 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 2443 2714; r.1 = true ∧ (-2574707797438801490366513356) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 61 2443 2714 2715 2849 (-1955504014217102668308529824) (-619203783221698822057983532) (by decide +kernel) eb33_s9 eb33_s10
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb33_s12 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 2172 2714; r.1 = true ∧ (-4022435427574332535639072620) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 62 2172 2714 2173 2443 (-1447727630135531045272559264) (-2574707797438801490366513356) (by decide +kernel) eb33_s0 eb33_s11
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb33_s13 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 2172 2984; r.1 = true ∧ (-3432225061333407778468617600) ≤ r.2.1 := by decide +kernel
def energyBlock33Lo : Int := (-7454660488907740314107690220)
theorem energyBlock33_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 2172 2713; r.1 = true ∧ energyBlock33Lo ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 63 2172 2713 2714 2984 (-4022435427574332535639072620) (-3432225061333407778468617600) (by decide +kernel) eb33_s12 eb33_s13
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

private theorem eb56_s0 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 4343 4885; r.1 = true ∧ (-900375165696165555594844148) ≤ r.2.1 := by decide +kernel
private theorem eb56_s1 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 4614 4886; r.1 = true ∧ (-947660369094466365877471728) ≤ r.2.1 := by decide +kernel
private theorem eb56_s2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 4748 4886; r.1 = true ∧ (-378653672364626258437684838) ≤ r.2.1 := by decide +kernel
private theorem eb56_s3 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 4613 4886; r.1 = true ∧ (-1326314041459092624315156566) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 59 4613 4886 4614 4748 (-947660369094466365877471728) (-378653672364626258437684838) (by decide +kernel) eb56_s1 eb56_s2
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb56_s4 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 4613 4952; r.1 = true ∧ (-2914960588149206789388914) ≤ r.2.1 := by decide +kernel
private theorem eb56_s5 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 4613 4885; r.1 = true ∧ (-1329229002047241831104545480) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 60 4613 4885 4886 4952 (-1326314041459092624315156566) (-2914960588149206789388914) (by decide +kernel) eb56_s3 eb56_s4
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb56_s6 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 4342 4885; r.1 = true ∧ (-2229604167743407386699389628) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 61 4342 4885 4343 4613 (-900375165696165555594844148) (-1329229002047241831104545480) (by decide +kernel) eb56_s0 eb56_s5
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb56_s7 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 4342 5019; r.1 = true ∧ (-953090915703147963018155432) ≤ r.2.1 := by decide +kernel
private theorem eb56_s8 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 4342 4884; r.1 = true ∧ (-3182695083446555349717545060) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 62 4342 4884 4885 5019 (-2229604167743407386699389628) (-953090915703147963018155432) (by decide +kernel) eb56_s6 eb56_s7
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb56_s9 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 4342 5154; r.1 = true ∧ (-1049720061530992721838429264) ≤ r.2.1 := by decide +kernel
def energyBlock56Lo : Int := (-4232415144977548071555974324)
theorem energyBlock56_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 4342 4883; r.1 = true ∧ energyBlock56Lo ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 63 4342 4883 4884 5154 (-3182695083446555349717545060) (-1049720061530992721838429264) (by decide +kernel) eb56_s8 eb56_s9
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

end Trace86.Cert

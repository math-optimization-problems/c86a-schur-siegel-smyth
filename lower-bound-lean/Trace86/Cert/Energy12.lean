module

public import Trace86.Cert.Tree
import Trace86.Cert.Energy08

@[expose] public section

namespace Trace86.Cert

open Trace86.Fmm

private theorem eb42_s0 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3803; r.1 = true ∧ (-2990443046900300056349559) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb42_s1 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3810; r.1 = true ∧ (-103836646737250592381940) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb42_s2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 3803 3810; r.1 = true ∧ (-893249867098560872988100) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb42_s3 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3802; r.1 = true ∧ (-3987529560736111521719599) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 3802 3803 3810 (-2990443046900300056349559) (-103836646737250592381940) (-893249867098560872988100) (by decide +kernel) eb42_s0 eb42_s1 eb42_s2
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb42_s4 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3817; r.1 = true ∧ (-2554958186327761592666) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb42_s5 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 3802 3817; r.1 = true ∧ (-151945654786341384723568) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb42_s6 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 3801; r.1 = true ∧ (-4142030173708780668035833) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 3801 3802 3817 (-3987529560736111521719599) (-2554958186327761592666) (-151945654786341384723568) (by decide +kernel) eb42_s3 eb42_s4 eb42_s5
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb42_s7 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3834; r.1 = true ∧ (-19095498487531178331) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb42_s8 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3850; r.1 = true ∧ (-236733059052450016005) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb42_s9 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 3834 3850; r.1 = true ∧ (-98665600697822672994) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb42_s10 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 3833; r.1 = true ∧ (-354494158237803867330) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 3833 3834 3850 (-19095498487531178331) (-236733059052450016005) (-98665600697822672994) (by decide +kernel) eb42_s7 eb42_s8 eb42_s9
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb42_s11 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 3801 3833; r.1 = true ∧ (-51571402801540649247526) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb42_s12 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 3800; r.1 = true ∧ (-4193956070668559121150689) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 3800 3801 3833 (-4142030173708780668035833) (-354494158237803867330) (-51571402801540649247526) (by decide +kernel) eb42_s6 eb42_s10 eb42_s11
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb42_s13 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3869; r.1 = true ∧ (-48545213289591838423018) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb42_s14 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3876; r.1 = true ∧ (-916553964894372802447560) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb42_s15 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 3869 3876; r.1 = true ∧ (-345323641172211034854506) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb42_s16 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3868; r.1 = true ∧ (-1310422819356175675725084) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 3868 3869 3876 (-48545213289591838423018) (-916553964894372802447560) (-345323641172211034854506) (by decide +kernel) eb42_s13 eb42_s14 eb42_s15
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb42_s17 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3885; r.1 = true ∧ (-2902305090674767794185357) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb42_s18 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3892; r.1 = true ∧ (-19500529055598029395840823) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb42_s19 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 3885 3892; r.1 = true ∧ (-11816040387936897052825596) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb42_s20 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3884; r.1 = true ∧ (-34218874534209694242851776) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 3884 3885 3892 (-2902305090674767794185357) (-19500529055598029395840823) (-11816040387936897052825596) (by decide +kernel) eb42_s17 eb42_s18 eb42_s19
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb42_s21 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 3868 3884; r.1 = true ∧ (-10292451813097145122637034) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb42_s22 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 3867; r.1 = true ∧ (-45821749166663015041213894) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 3867 3868 3884 (-1310422819356175675725084) (-34218874534209694242851776) (-10292451813097145122637034) (by decide +kernel) eb42_s16 eb42_s20 eb42_s21
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb42_s23 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3902; r.1 = true ∧ (-70192346979239658007247840) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb42_s24 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3909; r.1 = true ∧ (-83257166879972040748884048) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb42_s25 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 3902 3909; r.1 = true ∧ (-114921505060553522163034246) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb42_s26 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3901; r.1 = true ∧ (-268371018919765220919166134) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 3901 3902 3909 (-70192346979239658007247840) (-83257166879972040748884048) (-114921505060553522163034246) (by decide +kernel) eb42_s23 eb42_s24 eb42_s25
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb42_s27 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3918; r.1 = true ∧ (-42025598129940018472444297) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb42_s28 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3925; r.1 = true ∧ (-10576536927245543866185050) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb42_s29 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 3918 3925; r.1 = true ∧ (-32429734816523779053412670) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb42_s30 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3917; r.1 = true ∧ (-85031869873709341392042017) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 3917 3918 3925 (-42025598129940018472444297) (-10576536927245543866185050) (-32429734816523779053412670) (by decide +kernel) eb42_s27 eb42_s28 eb42_s29
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb42_s31 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 3901 3917; r.1 = true ∧ (-219542973656555559171245408) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb42_s32 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 3900; r.1 = true ∧ (-572945862450030121482453559) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 3900 3901 3917 (-268371018919765220919166134) (-85031869873709341392042017) (-219542973656555559171245408) (by decide +kernel) eb42_s26 eb42_s30 eb42_s31
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb42_s33 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 3867 3900; r.1 = true ∧ (-228564344578659366336474488) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb42_s34 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 3866; r.1 = true ∧ (-847331956195352502860141941) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 3866 3867 3900 (-45821749166663015041213894) (-572945862450030121482453559) (-228564344578659366336474488) (by decide +kernel) eb42_s22 eb42_s32 eb42_s33
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb42_s35 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 3800 3866; r.1 = true ∧ (-74105939045504842940372422) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb42_s36 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 3799; r.1 = true ∧ (-925631851311525904921665052) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 3799 3800 3866 (-4193956070668559121150689) (-847331956195352502860141941) (-74105939045504842940372422) (by decide +kernel) eb42_s12 eb42_s34 eb42_s35
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb42_s37 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3937; r.1 = true ∧ (-3037321755359338964204310) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb42_s38 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3944; r.1 = true ∧ (-579443375862929828240658) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb42_s39 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 3937 3944; r.1 = true ∧ (-2149110695721460233822394) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb42_s40 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3936; r.1 = true ∧ (-5765875826943729026267362) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 3936 3937 3944 (-3037321755359338964204310) (-579443375862929828240658) (-2149110695721460233822394) (by decide +kernel) eb42_s37 eb42_s38 eb42_s39
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb42_s41 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3952; r.1 = true ∧ (-6854495153945191719098) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb42_s42 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 3936 3952; r.1 = true ∧ (-299115516612653576365526) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb42_s43 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 3935; r.1 = true ∧ (-6071845838710327794351986) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 3935 3936 3952 (-5765875826943729026267362) (-6854495153945191719098) (-299115516612653576365526) (by decide +kernel) eb42_s40 eb42_s41 eb42_s42
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb42_s44 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3969; r.1 = true ∧ (-25197901177674254934) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb42_s45 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3985; r.1 = true ∧ (-8522786985732009750544) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb42_s46 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 3969 3985; r.1 = true ∧ (-793155935430405069824) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb42_s47 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 3968; r.1 = true ∧ (-9341140822340089075302) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 3968 3969 3985 (-25197901177674254934) (-8522786985732009750544) (-793155935430405069824) (by decide +kernel) eb42_s44 eb42_s45 eb42_s46
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb42_s48 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 3935 3968; r.1 = true ∧ (-328951188698917272301864) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb42_s49 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 3934; r.1 = true ∧ (-6410138168231585155729152) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 3934 3935 3968 (-6071845838710327794351986) (-9341140822340089075302) (-328951188698917272301864) (by decide +kernel) eb42_s43 eb42_s47 eb42_s48
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb42_s50 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4004; r.1 = true ∧ (-70073883479662780886710) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb42_s51 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4011; r.1 = true ∧ (-761187573044456997941248) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb42_s52 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 4004 4011; r.1 = true ∧ (-379257361795438277579240) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb42_s53 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4003; r.1 = true ∧ (-1210518818319558056407198) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 4003 4004 4011 (-70073883479662780886710) (-761187573044456997941248) (-379257361795438277579240) (by decide +kernel) eb42_s50 eb42_s51 eb42_s52
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb42_s54 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4020; r.1 = true ∧ (-6177327305277911622999792) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb42_s55 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4027; r.1 = true ∧ (-6101148354952470164855853) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb42_s56 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 4020 4027; r.1 = true ∧ (-9696756943737715372598708) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb42_s57 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4019; r.1 = true ∧ (-21975232603968097160454353) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 4019 4020 4027 (-6177327305277911622999792) (-6101148354952470164855853) (-9696756943737715372598708) (by decide +kernel) eb42_s54 eb42_s55 eb42_s56
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb42_s58 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 4003 4019; r.1 = true ∧ (-7931362560814084038732196) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb42_s59 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 4002; r.1 = true ∧ (-31117113983101739255593747) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 4002 4003 4019 (-1210518818319558056407198) (-21975232603968097160454353) (-7931362560814084038732196) (by decide +kernel) eb42_s53 eb42_s57 eb42_s58
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb42_s60 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4037; r.1 = true ∧ (-527511191333570994306391) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb42_s61 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4044; r.1 = true ∧ (-14705843030454285424112) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb42_s62 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 4037 4044; r.1 = true ∧ (-140450106192617500300548) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb42_s63 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4036; r.1 = true ∧ (-682667140556642780031051) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 4036 4037 4044 (-527511191333570994306391) (-14705843030454285424112) (-140450106192617500300548) (by decide +kernel) eb42_s60 eb42_s61 eb42_s62
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb42_s64 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4052; r.1 = true ∧ (-347501765986049927046) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb42_s65 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 4036 4052; r.1 = true ∧ (-23121763963170351089774) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb42_s66 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 4035; r.1 = true ∧ (-706136406285799181047871) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 4035 4036 4052 (-682667140556642780031051) (-347501765986049927046) (-23121763963170351089774) (by decide +kernel) eb42_s63 eb42_s64 eb42_s65
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb42_s67 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 4002 4035; r.1 = true ∧ (-7015188503646532314642064) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb42_s68 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 4001; r.1 = true ∧ (-38838438893034070751283682) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 4001 4002 4035 (-31117113983101739255593747) (-706136406285799181047871) (-7015188503646532314642064) (by decide +kernel) eb42_s59 eb42_s66 eb42_s67
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb42_s69 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 3934 4001; r.1 = true ∧ (-23231882523129218838067276) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb42_s70 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 3933; r.1 = true ∧ (-68480459584394874745080110) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 3933 3934 4001 (-6410138168231585155729152) (-38838438893034070751283682) (-23231882523129218838067276) (by decide +kernel) eb42_s49 eb42_s68 eb42_s69
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb42_s71 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 3799 3933; r.1 = true ∧ (-345739158993489899916484448) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
def energyBlock42Lo : Int := (-1339851469889410679583229610)
theorem energyBlock42_ok : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 64 3798; r.1 = true ∧ energyBlock42Lo ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 63 3798 3799 3933 (-925631851311525904921665052) (-68480459584394874745080110) (-345739158993489899916484448) (by decide +kernel) eb42_s36 eb42_s70 eb42_s71
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

private theorem eb31_s0 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2989; r.1 = true ∧ (-19898400779560811526706257) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb31_s1 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2996; r.1 = true ∧ (-123987407664472342575142172) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb31_s2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 2989 2996; r.1 = true ∧ (-75963095783383708922842426) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb31_s3 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2988; r.1 = true ∧ (-219848904227416863024690855) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 2988 2989 2996 (-19898400779560811526706257) (-123987407664472342575142172) (-75963095783383708922842426) (by decide +kernel) eb31_s0 eb31_s1 eb31_s2
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb31_s4 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3005; r.1 = true ∧ (-124612829212242485981492862) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb31_s5 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3012; r.1 = true ∧ (-63467979096108089345602748) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb31_s6 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 3005 3012; r.1 = true ∧ (-134923635142663887990865336) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb31_s7 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3004; r.1 = true ∧ (-323004443451014463317960946) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 3004 3005 3012 (-124612829212242485981492862) (-63467979096108089345602748) (-134923635142663887990865336) (by decide +kernel) eb31_s4 eb31_s5 eb31_s6
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb31_s8 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 2988 3004; r.1 = true ∧ (-392192690258413537379028056) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb31_s9 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 2987; r.1 = true ∧ (-935046037936844863721679857) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 2987 2988 3004 (-219848904227416863024690855) (-323004443451014463317960946) (-392192690258413537379028056) (by decide +kernel) eb31_s3 eb31_s7 eb31_s8
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb31_s10 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3022; r.1 = true ∧ (-7471377781190903675478883) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb31_s11 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3029; r.1 = true ∧ (-1764372899826326662541223) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb31_s12 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 3022 3029; r.1 = true ∧ (-5855084149177290877074056) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb31_s13 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3021; r.1 = true ∧ (-15090834830194521215094162) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 3021 3022 3029 (-7471377781190903675478883) (-1764372899826326662541223) (-5855084149177290877074056) (by decide +kernel) eb31_s10 eb31_s11 eb31_s12
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb31_s14 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3037; r.1 = true ∧ (-39360200387743224376151) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb31_s15 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 3021 3037; r.1 = true ∧ (-1162071983983925910196360) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb31_s16 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 3020; r.1 = true ∧ (-16292267014566190349666673) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 3020 3021 3037 (-15090834830194521215094162) (-39360200387743224376151) (-1162071983983925910196360) (by decide +kernel) eb31_s13 eb31_s14 eb31_s15
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb31_s17 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 2987 3020; r.1 = true ∧ (-169937596064483250918773142) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb31_s18 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 2986; r.1 = true ∧ (-1121275901015894304990119672) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 2986 2987 3020 (-935046037936844863721679857) (-16292267014566190349666673) (-169937596064483250918773142) (by decide +kernel) eb31_s9 eb31_s16 eb31_s17
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb31_s19 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3055; r.1 = true ∧ (-25571561799597576077) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb31_s20 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3071; r.1 = true ∧ (-1713385697397618166451) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb31_s21 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 3055 3071; r.1 = true ∧ (-338687422061572546486) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb31_s22 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 3054; r.1 = true ∧ (-2077644681258788289014) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 3054 3055 3071 (-25571561799597576077) (-1713385697397618166451) (-338687422061572546486) (by decide +kernel) eb31_s19 eb31_s20 eb31_s21
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb31_s23 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3089; r.1 = true ∧ (-48583068511679719153988) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb31_s24 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3096; r.1 = true ∧ (-1293361335507184021175730) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb31_s25 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 3089 3096; r.1 = true ∧ (-409441498242035136014146) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb31_s26 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3088; r.1 = true ∧ (-1751385902260898876343864) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 3088 3089 3096 (-48583068511679719153988) (-1293361335507184021175730) (-409441498242035136014146) (by decide +kernel) eb31_s23 eb31_s24 eb31_s25
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb31_s27 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3105; r.1 = true ∧ (-6407858312192513269595220) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb31_s28 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3112; r.1 = true ∧ (-46805375446583091228781678) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb31_s29 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 3105 3112; r.1 = true ∧ (-26704923924430286553763516) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb31_s30 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3104; r.1 = true ∧ (-79918157683205891052140414) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 3104 3105 3112 (-6407858312192513269595220) (-46805375446583091228781678) (-26704923924430286553763516) (by decide +kernel) eb31_s27 eb31_s28 eb31_s29
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb31_s31 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 3088 3104; r.1 = true ∧ (-17665989563755763724817602) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb31_s32 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 3087; r.1 = true ∧ (-99335533149222553653301880) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 3087 3088 3104 (-1751385902260898876343864) (-79918157683205891052140414) (-17665989563755763724817602) (by decide +kernel) eb31_s26 eb31_s30 eb31_s31
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb31_s33 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 3054 3087; r.1 = true ∧ (-607546227432062857759230) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb31_s34 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 3053; r.1 = true ∧ (-99945157021335875299350124) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 3053 3054 3087 (-2077644681258788289014) (-99335533149222553653301880) (-607546227432062857759230) (by decide +kernel) eb31_s22 eb31_s32 eb31_s33
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb31_s35 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 2987 3053; r.1 = true ∧ (-401636307504251240744689362) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb31_s36 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 3020 3053; r.1 = true ∧ (-59974820656524990235213990) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb31_s37 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 2986 3053; r.1 = true ∧ (-461611128160776230979903352) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 61 2986 3053 2987 3020 (-401636307504251240744689362) (-59974820656524990235213990) (by decide +kernel) eb31_s35 eb31_s36
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb31_s38 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 2985; r.1 = true ∧ (-1682832186198006411269373148) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 2985 2986 3053 (-1121275901015894304990119672) (-99945157021335875299350124) (-461611128160776230979903352) (by decide +kernel) eb31_s18 eb31_s34 eb31_s37
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb31_s39 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3124; r.1 = true ∧ (-30243344277155994164162004) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb31_s40 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3131; r.1 = true ∧ (-4052706432441601085083467) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb31_s41 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 3124 3131; r.1 = true ∧ (-16944395748872969549354514) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb31_s42 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3123; r.1 = true ∧ (-51240446458470564798599985) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 3123 3124 3131 (-30243344277155994164162004) (-4052706432441601085083467) (-16944395748872969549354514) (by decide +kernel) eb31_s39 eb31_s40 eb31_s41
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb31_s43 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3140; r.1 = true ∧ (-1310641404303446092359535) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb31_s44 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3147; r.1 = true ∧ (-96580489750351214912459) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb31_s45 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 3140 3147; r.1 = true ∧ (-566056141838599434828796) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb31_s46 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3139; r.1 = true ∧ (-1973278035892396742100790) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 3139 3140 3147 (-1310641404303446092359535) (-96580489750351214912459) (-566056141838599434828796) (by decide +kernel) eb31_s43 eb31_s44 eb31_s45
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb31_s47 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 3123 3139; r.1 = true ∧ (-14954465883270927495482158) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb31_s48 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 3122; r.1 = true ∧ (-68168190377633889036182933) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 3122 3123 3139 (-51240446458470564798599985) (-1973278035892396742100790) (-14954465883270927495482158) (by decide +kernel) eb31_s42 eb31_s46 eb31_s47
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb31_s49 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3156; r.1 = true ∧ (-1622647376289034827818) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb31_s50 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3172; r.1 = true ∧ (-9459513738898334109) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb31_s51 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 3156 3172; r.1 = true ∧ (-204090659937673206176) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb31_s52 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 3155; r.1 = true ∧ (-1836197549965606368103) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 3155 3156 3172 (-1622647376289034827818) (-9459513738898334109) (-204090659937673206176) (by decide +kernel) eb31_s49 eb31_s50 eb31_s51
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb31_s53 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 3122 3155; r.1 = true ∧ (-455609153639575287252414) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb31_s54 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 3121; r.1 = true ∧ (-68625635728823429929803450) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 3121 3122 3155 (-68168190377633889036182933) (-1836197549965606368103) (-455609153639575287252414) (by decide +kernel) eb31_s48 eb31_s52 eb31_s53
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb31_s55 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3190; r.1 = true ∧ (-2564064541859666922) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb31_s56 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3206; r.1 = true ∧ (-1338771417530168908) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb31_s57 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 3190 3206; r.1 = true ∧ (-2622005780339176048) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb31_s58 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 3189; r.1 = true ∧ (-6524841739729011878) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 3189 3190 3206 (-2564064541859666922) (-1338771417530168908) (-2622005780339176048) (by decide +kernel) eb31_s55 eb31_s56 eb31_s57
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb31_s59 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3223; r.1 = true ∧ (-1028763379727187238) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb31_s60 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3239; r.1 = true ∧ (-887614548889046614) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb31_s61 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 3223 3239; r.1 = true ∧ (-1365196436312558490) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb31_s62 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 3222; r.1 = true ∧ (-3281574364928792342) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 3222 3223 3239 (-1028763379727187238) (-887614548889046614) (-1365196436312558490) (by decide +kernel) eb31_s59 eb31_s60 eb31_s61
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb31_s63 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 3189 3222; r.1 = true ∧ (-6072786170867444606) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb31_s64 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 3188; r.1 = true ∧ (-15879202275525248826) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 3188 3189 3222 (-6524841739729011878) (-3281574364928792342) (-6072786170867444606) (by decide +kernel) eb31_s58 eb31_s62 eb31_s63
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb31_s65 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 3121 3188; r.1 = true ∧ (-41258938597413657520712) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb31_s66 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 3120; r.1 = true ∧ (-68666910546623119112572988) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 3120 3121 3188 (-68625635728823429929803450) (-15879202275525248826) (-41258938597413657520712) (by decide +kernel) eb31_s54 eb31_s64 eb31_s65
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb31_s67 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 2985 3120; r.1 = true ∧ (-456196334218799478726832974) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
def energyBlock31Lo : Int := (-2207695430963429009108779110)
theorem energyBlock31_ok : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 64 2984; r.1 = true ∧ energyBlock31Lo ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 63 2984 2985 3120 (-1682832186198006411269373148) (-68666910546623119112572988) (-456196334218799478726832974) (by decide +kernel) eb31_s38 eb31_s66 eb31_s67
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

private theorem eb33_s0 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 2173 2714; r.1 = true ∧ (-1447727630135582182188455656) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb33_s1 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 2444 2715; r.1 = true ∧ (-1671105261221112534980900870) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb33_s2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 57 2578 2718; r.1 = true ∧ (-31023085978145297447877292) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb33_s3 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 57 2578 2733; r.1 = true ∧ (-136888025213385840915217962) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb33_s4 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 58 2578 2717; r.1 = true ∧ (-167911111191531138363095254) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 57 2578 2717 2718 2733 (-31023085978145297447877292) (-136888025213385840915217962) (by decide +kernel) eb33_s2 eb33_s3
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb33_s5 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 58 2578 2749; r.1 = true ∧ (-114004093804869508711969516) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb33_s6 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 2578 2716; r.1 = true ∧ (-281915204996400647075064770) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 58 2578 2716 2717 2749 (-167911111191531138363095254) (-114004093804869508711969516) (by decide +kernel) eb33_s4 eb33_s5
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb33_s7 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 2578 2782; r.1 = true ∧ (-2483547999672545758121110) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb33_s8 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 2578 2715; r.1 = true ∧ (-284398752996073192833185880) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 59 2578 2715 2716 2782 (-281915204996400647075064770) (-2483547999672545758121110) (by decide +kernel) eb33_s6 eb33_s7
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb33_s9 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 2443 2715; r.1 = true ∧ (-1955504014217185727814086750) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 60 2443 2715 2444 2578 (-1671105261221112534980900870) (-284398752996073192833185880) (by decide +kernel) eb33_s1 eb33_s8
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb33_s10 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 2443 2849; r.1 = true ∧ (-619203783221734188629072304) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb33_s11 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 2443 2714; r.1 = true ∧ (-2574707797438919916443159054) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 61 2443 2714 2715 2849 (-1955504014217185727814086750) (-619203783221734188629072304) (by decide +kernel) eb33_s9 eb33_s10
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb33_s12 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 2172 2714; r.1 = true ∧ (-4022435427574502098631614710) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 62 2172 2714 2173 2443 (-1447727630135582182188455656) (-2574707797438919916443159054) (by decide +kernel) eb33_s0 eb33_s11
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb33_s13 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 2172 2984; r.1 = true ∧ (-3432225061333516650637366576) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
def energyBlock33Lo : Int := (-7454660488908018749268981286)
theorem energyBlock33_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 2172 2713; r.1 = true ∧ energyBlock33Lo ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 63 2172 2713 2714 2984 (-4022435427574502098631614710) (-3432225061333516650637366576) (by decide +kernel) eb33_s12 eb33_s13
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

private theorem eb56_s0 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 4343 4885; r.1 = true ∧ (-900375165696213099229185728) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb56_s1 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 4614 4886; r.1 = true ∧ (-947660369094482101972134920) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb56_s2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 4748 4886; r.1 = true ∧ (-378653672364651930573249292) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb56_s3 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 4613 4886; r.1 = true ∧ (-1326314041459134032545384212) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 59 4613 4886 4614 4748 (-947660369094482101972134920) (-378653672364651930573249292) (by decide +kernel) eb56_s1 eb56_s2
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb56_s4 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 4613 4952; r.1 = true ∧ (-2914960588169796122203148) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb56_s5 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 4613 4885; r.1 = true ∧ (-1329229002047303828667587360) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 60 4613 4885 4886 4952 (-1326314041459134032545384212) (-2914960588169796122203148) (by decide +kernel) eb56_s3 eb56_s4
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb56_s6 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 4342 4885; r.1 = true ∧ (-2229604167743516927896773088) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 61 4342 4885 4343 4613 (-900375165696213099229185728) (-1329229002047303828667587360) (by decide +kernel) eb56_s0 eb56_s5
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb56_s7 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 4342 5019; r.1 = true ∧ (-953090915703194394598239806) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb56_s8 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 4342 4884; r.1 = true ∧ (-3182695083446711322495012894) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 62 4342 4884 4885 5019 (-2229604167743516927896773088) (-953090915703194394598239806) (by decide +kernel) eb56_s6 eb56_s7
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb56_s9 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 4342 5154; r.1 = true ∧ (-1049720061531049659205254166) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
def energyBlock56Lo : Int := (-4232415144977760981700267060)
theorem energyBlock56_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 4342 4883; r.1 = true ∧ energyBlock56Lo ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 63 4342 4883 4884 5154 (-3182695083446711322495012894) (-1049720061531049659205254166) (by decide +kernel) eb56_s8 eb56_s9
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

end Trace86.Cert

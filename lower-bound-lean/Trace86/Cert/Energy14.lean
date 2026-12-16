module

public import Trace86.Cert.Tree
import Trace86.Cert.Energy04

@[expose] public section

namespace Trace86.Cert

open Trace86.Fmm

private theorem eb78_s0 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7870; r.1 = true ∧ (-10136449351582823241) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb78_s1 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7885; r.1 = true ∧ (-4509183122477115933137) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb78_s2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 7870 7885; r.1 = true ∧ (-346455475688598460344) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb78_s3 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 7869; r.1 = true ∧ (-4865775047517297216722) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 7869 7870 7885 (-10136449351582823241) (-4509183122477115933137) (-346455475688598460344) (by decide +kernel) eb78_s0 eb78_s1 eb78_s2
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb78_s4 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7903; r.1 = true ∧ (-259439458242526792468645) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb78_s5 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7910; r.1 = true ∧ (-1542390209943134079626427) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb78_s6 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 7903 7910; r.1 = true ∧ (-984884807812854237660960) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb78_s7 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7902; r.1 = true ∧ (-2786714475998515109756032) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 7902 7903 7910 (-259439458242526792468645) (-1542390209943134079626427) (-984884807812854237660960) (by decide +kernel) eb78_s4 eb78_s5 eb78_s6
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb78_s8 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7919; r.1 = true ∧ (-80376904248240831033789) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb78_s9 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7926; r.1 = true ∧ (-2798007361084873718321) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb78_s10 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 7919 7926; r.1 = true ∧ (-24425821795702362902198) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb78_s11 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7918; r.1 = true ∧ (-107600733405028067654308) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 7918 7919 7926 (-80376904248240831033789) (-2798007361084873718321) (-24425821795702362902198) (by decide +kernel) eb78_s8 eb78_s9 eb78_s10
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb78_s12 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 7902 7918; r.1 = true ∧ (-837609790013288026505870) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb78_s13 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 7901; r.1 = true ∧ (-3731924999416831203916210) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 7901 7902 7918 (-2786714475998515109756032) (-107600733405028067654308) (-837609790013288026505870) (by decide +kernel) eb78_s7 eb78_s11 eb78_s12
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb78_s14 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 7869 7901; r.1 = true ∧ (-192144659748045042542728) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb78_s15 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 7868; r.1 = true ∧ (-3928935434212393543675660) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 7868 7869 7901 (-4865775047517297216722) (-3731924999416831203916210) (-192144659748045042542728) (by decide +kernel) eb78_s3 eb78_s13 eb78_s14
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb78_s16 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7936; r.1 = true ∧ (-39646604302506702575) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb78_s17 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7952; r.1 = true ∧ (-1529424854439598108384) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb78_s18 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 7936 7952; r.1 = true ∧ (-328150086474640270452) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb78_s19 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 7935; r.1 = true ∧ (-1897221545216745081411) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 7935 7936 7952 (-39646604302506702575) (-1529424854439598108384) (-328150086474640270452) (by decide +kernel) eb78_s16 eb78_s17 eb78_s18
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb78_s20 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7970; r.1 = true ∧ (-26599418329117738042377) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb78_s21 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7977; r.1 = true ∧ (-408500782627467058945535) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb78_s22 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 7970 7977; r.1 = true ∧ (-166945327196695073223968) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb78_s23 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7969; r.1 = true ∧ (-602045528153279870211880) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 7969 7970 7977 (-26599418329117738042377) (-408500782627467058945535) (-166945327196695073223968) (by decide +kernel) eb78_s20 eb78_s21 eb78_s22
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb78_s24 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7986; r.1 = true ∧ (-3950409955415154765027306) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb78_s25 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7993; r.1 = true ∧ (-8544559393320171544279576) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb78_s26 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 7986 7993; r.1 = true ∧ (-8772871179947452034245700) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb78_s27 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7985; r.1 = true ∧ (-21267840528682778343552582) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 7985 7986 7993 (-3950409955415154765027306) (-8544559393320171544279576) (-8772871179947452034245700) (by decide +kernel) eb78_s24 eb78_s25 eb78_s26
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb78_s28 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 7969 7985; r.1 = true ∧ (-5160047932857273571227516) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb78_s29 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 7968; r.1 = true ∧ (-27029933989693331784991978) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 7968 7969 7985 (-602045528153279870211880) (-21267840528682778343552582) (-5160047932857273571227516) (by decide +kernel) eb78_s23 eb78_s27 eb78_s28
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb78_s30 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 7935 7968; r.1 = true ∧ (-299712584811643876309896) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb78_s31 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 7934; r.1 = true ∧ (-27331543796050192406383285) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 7934 7935 7968 (-1897221545216745081411) (-27029933989693331784991978) (-299712584811643876309896) (by decide +kernel) eb78_s19 eb78_s29 eb78_s30
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb78_s32 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 7868 7934; r.1 = true ∧ (-14470372992395125484277378) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb78_s33 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 7867; r.1 = true ∧ (-45730852222657711434336323) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 7867 7868 7934 (-3928935434212393543675660) (-27331543796050192406383285) (-14470372992395125484277378) (by decide +kernel) eb78_s15 eb78_s31 eb78_s32
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb78_s34 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8005; r.1 = true ∧ (-7242124725698536624615862) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb78_s35 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8012; r.1 = true ∧ (-9132882860257076393483356) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb78_s36 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 8005 8012; r.1 = true ∧ (-12220549174792511530257270) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb78_s37 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 8004; r.1 = true ∧ (-28595556760748124548356488) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 8004 8005 8012 (-7242124725698536624615862) (-9132882860257076393483356) (-12220549174792511530257270) (by decide +kernel) eb78_s34 eb78_s35 eb78_s36
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb78_s38 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8021; r.1 = true ∧ (-7387593361997822903251669) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb78_s39 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8028; r.1 = true ∧ (-9093268054970103838279314) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb78_s40 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 8021 8028; r.1 = true ∧ (-12314970859546857899666338) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb78_s41 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 8020; r.1 = true ∧ (-28795832276514784641197321) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 8020 8021 8028 (-7387593361997822903251669) (-9093268054970103838279314) (-12314970859546857899666338) (by decide +kernel) eb78_s38 eb78_s39 eb78_s40
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb78_s42 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 8004 8020; r.1 = true ∧ (-41116453432910649477958290) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb78_s43 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 8003; r.1 = true ∧ (-98507842470173558667512099) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 8003 8004 8020 (-28595556760748124548356488) (-28795832276514784641197321) (-41116453432910649477958290) (by decide +kernel) eb78_s37 eb78_s41 eb78_s42
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb78_s44 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8038; r.1 = true ∧ (-7248314239919425550248390) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb78_s45 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8045; r.1 = true ∧ (-8833414718692183144062744) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb78_s46 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 8038 8045; r.1 = true ∧ (-12022733878463603565862468) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb78_s47 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 8037; r.1 = true ∧ (-28104462837075212260173602) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 8037 8038 8045 (-7248314239919425550248390) (-8833414718692183144062744) (-12022733878463603565862468) (by decide +kernel) eb78_s44 eb78_s45 eb78_s46
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb78_s48 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8054; r.1 = true ∧ (-6977077352592194987179318) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb78_s49 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8061; r.1 = true ∧ (-5256732449194293962953842) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb78_s50 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 8054 8061; r.1 = true ∧ (-9167678684495543804681852) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb78_s51 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 8053; r.1 = true ∧ (-21401488486282032754815012) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 8053 8054 8061 (-6977077352592194987179318) (-5256732449194293962953842) (-9167678684495543804681852) (by decide +kernel) eb78_s48 eb78_s49 eb78_s50
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb78_s52 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 8037 8053; r.1 = true ∧ (-35296799486399691184340364) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb78_s53 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 8036; r.1 = true ∧ (-84802750809756936199328978) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 8036 8037 8053 (-28104462837075212260173602) (-21401488486282032754815012) (-35296799486399691184340364) (by decide +kernel) eb78_s47 eb78_s51 eb78_s52
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb78_s54 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 8003 8036; r.1 = true ∧ (-122898253291128214901964730) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb78_s55 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 8002; r.1 = true ∧ (-306208846571058709768805807) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 8002 8003 8036 (-98507842470173558667512099) (-84802750809756936199328978) (-122898253291128214901964730) (by decide +kernel) eb78_s43 eb78_s53 eb78_s54
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb78_s56 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8072; r.1 = true ∧ (-321717890394877077947982) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb78_s57 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8079; r.1 = true ∧ (-17091050186192023381858) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb78_s58 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 8072 8079; r.1 = true ∧ (-119257123314617989920808) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb78_s59 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 8071; r.1 = true ∧ (-458066063895687091250648) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 8071 8072 8079 (-321717890394877077947982) (-17091050186192023381858) (-119257123314617989920808) (by decide +kernel) eb78_s56 eb78_s57 eb78_s58
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb78_s60 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 8087; r.1 = true ∧ (-600352700090307033104) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb78_s61 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 8071 8087; r.1 = true ∧ (-25365182714583102835094) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb78_s62 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 8070; r.1 = true ∧ (-484031599310360501118846) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 8070 8071 8087 (-458066063895687091250648) (-600352700090307033104) (-25365182714583102835094) (by decide +kernel) eb78_s59 eb78_s60 eb78_s61
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb78_s63 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 8104; r.1 = true ∧ (-20970832803534702431) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb78_s64 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 8120; r.1 = true ∧ (-3549813382446029785692) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb78_s65 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 8104 8120; r.1 = true ∧ (-457747079986308661812) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb78_s66 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 8103; r.1 = true ∧ (-4028531295235873149935) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 8103 8104 8120 (-20970832803534702431) (-3549813382446029785692) (-457747079986308661812) (by decide +kernel) eb78_s63 eb78_s64 eb78_s65
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb78_s67 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 8070 8103; r.1 = true ∧ (-58184944384432335821032) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb78_s68 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 8069; r.1 = true ∧ (-546245074990028710089813) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 8069 8070 8103 (-484031599310360501118846) (-4028531295235873149935) (-58184944384432335821032) (by decide +kernel) eb78_s62 eb78_s66 eb78_s67
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb78_s69 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 8002 8069; r.1 = true ∧ (-15560651262329169420674378) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb78_s70 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 8001; r.1 = true ∧ (-322315742908377907899569998) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 8001 8002 8069 (-306208846571058709768805807) (-546245074990028710089813) (-15560651262329169420674378) (by decide +kernel) eb78_s55 eb78_s68 eb78_s69
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb78_s71 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 7867 8001; r.1 = true ∧ (-155937395264768894180318878) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
def energyBlock78Lo : Int := (-523983990395804513514225199)
theorem energyBlock78_ok : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 64 7866; r.1 = true ∧ energyBlock78Lo ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 63 7866 7867 8001 (-45730852222657711434336323) (-322315742908377907899569998) (-155937395264768894180318878) (by decide +kernel) eb78_s33 eb78_s70 eb78_s71
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

private theorem eb53_s0 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4889; r.1 = true ∧ (-56958245732669548190471394) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb53_s1 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4896; r.1 = true ∧ (-58432175366412856732019929) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb53_s2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 4889 4896; r.1 = true ∧ (-87072175230567947666461560) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb53_s3 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4888; r.1 = true ∧ (-202462596329650352588952883) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 4888 4889 4896 (-56958245732669548190471394) (-58432175366412856732019929) (-87072175230567947666461560) (by decide +kernel) eb53_s0 eb53_s1 eb53_s2
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb53_s4 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4904; r.1 = true ∧ (-56293782831833675879021949) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb53_s5 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4911; r.1 = true ∧ (-62602651793870625102034478) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb53_s6 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 4904 4911; r.1 = true ∧ (-89296422757078444495575076) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb53_s7 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4903; r.1 = true ∧ (-208192857382782745476631503) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 4903 4904 4911 (-56293782831833675879021949) (-62602651793870625102034478) (-89296422757078444495575076) (by decide +kernel) eb53_s4 eb53_s5 eb53_s6
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb53_s8 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 4888 4903; r.1 = true ∧ (-295657168178664345654663618) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb53_s9 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 4887; r.1 = true ∧ (-706312621891097443720248004) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 4887 4888 4903 (-202462596329650352588952883) (-208192857382782745476631503) (-295657168178664345654663618) (by decide +kernel) eb53_s3 eb53_s7 eb53_s8
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb53_s10 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4921; r.1 = true ∧ (-27324284742214930778842621) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb53_s11 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4928; r.1 = true ∧ (-4012694794612801292070538) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb53_s12 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 4921 4928; r.1 = true ∧ (-16065329259471258788331206) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb53_s13 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4920; r.1 = true ∧ (-47402308796298990859244365) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 4920 4921 4928 (-27324284742214930778842621) (-4012694794612801292070538) (-16065329259471258788331206) (by decide +kernel) eb53_s10 eb53_s11 eb53_s12
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb53_s14 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4937; r.1 = true ∧ (-2149454416664625067235704) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb53_s15 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4944; r.1 = true ∧ (-291618164059674976693546) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb53_s16 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 4937 4944; r.1 = true ∧ (-1263172751255107996009294) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb53_s17 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4936; r.1 = true ∧ (-3704245331979408039938544) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 4936 4937 4944 (-2149454416664625067235704) (-291618164059674976693546) (-1263172751255107996009294) (by decide +kernel) eb53_s14 eb53_s15 eb53_s16
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb53_s18 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 4920 4936; r.1 = true ∧ (-19935855373563321308229450) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb53_s19 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 4919; r.1 = true ∧ (-71042409501841720207412359) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 4919 4920 4936 (-47402308796298990859244365) (-3704245331979408039938544) (-19935855373563321308229450) (by decide +kernel) eb53_s13 eb53_s17 eb53_s18
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb53_s20 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 4887 4919; r.1 = true ∧ (-309822635249633401500903884) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb53_s21 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 4886; r.1 = true ∧ (-1087177666642572565428564247) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 4886 4887 4919 (-706312621891097443720248004) (-71042409501841720207412359) (-309822635249633401500903884) (by decide +kernel) eb53_s9 eb53_s19 eb53_s20
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb53_s22 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4954; r.1 = true ∧ (-14764532224441446905215) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb53_s23 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4970; r.1 = true ∧ (-19859497507646651225) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb53_s24 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 4954 4970; r.1 = true ∧ (-890351982428220716180) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb53_s25 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 4953; r.1 = true ∧ (-15674743704377314272620) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 4953 4954 4970 (-14764532224441446905215) (-19859497507646651225) (-890351982428220716180) (by decide +kernel) eb53_s22 eb53_s23 eb53_s24
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb53_s26 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4987; r.1 = true ∧ (-6808317312582499100) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb53_s27 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5003; r.1 = true ∧ (-4395515284635773415) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb53_s28 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 4987 5003; r.1 = true ∧ (-7505580357932427836) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb53_s29 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 4986; r.1 = true ∧ (-18709412955150700351) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 4986 4987 5003 (-6808317312582499100) (-4395515284635773415) (-7505580357932427836) (by decide +kernel) eb53_s26 eb53_s27 eb53_s28
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb53_s30 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 4953 4986; r.1 = true ∧ (-755534008121999873752) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb53_s31 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 4952; r.1 = true ∧ (-16448987125454464846723) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 4952 4953 4986 (-15674743704377314272620) (-18709412955150700351) (-755534008121999873752) (by decide +kernel) eb53_s25 eb53_s29 eb53_s30
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb53_s32 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 4886 4952; r.1 = true ∧ (-4814322131539953072286554) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb53_s33 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 4885; r.1 = true ∧ (-1092008437761237972965697524) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 4885 4886 4952 (-1087177666642572565428564247) (-16448987125454464846723) (-4814322131539953072286554) (by decide +kernel) eb53_s21 eb53_s31 eb53_s32
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb53_s34 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5022; r.1 = true ∧ (-7862104103598042409) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb53_s35 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5038; r.1 = true ∧ (-43545166363937995646) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb53_s36 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 5022 5038; r.1 = true ∧ (-28706110030281268948) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb53_s37 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 5021; r.1 = true ∧ (-80113380497817307003) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 5021 5022 5038 (-7862104103598042409) (-43545166363937995646) (-28706110030281268948) (by decide +kernel) eb53_s34 eb53_s35 eb53_s36
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb53_s38 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5056; r.1 = true ∧ (-6402734880547527297102) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb53_s39 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5063; r.1 = true ∧ (-440806383937922670404354) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb53_s40 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 5056 5063; r.1 = true ∧ (-84004879645230765474134) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb53_s41 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5055; r.1 = true ∧ (-531213998463700963175590) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 5055 5056 5063 (-6402734880547527297102) (-440806383937922670404354) (-84004879645230765474134) (by decide +kernel) eb53_s38 eb53_s39 eb53_s40
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb53_s42 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5072; r.1 = true ∧ (-2559722361063344738177026) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb53_s43 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5079; r.1 = true ∧ (-21594127167080024926645240) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb53_s44 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 5072 5079; r.1 = true ∧ (-11395697728883220034780854) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb53_s45 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5071; r.1 = true ∧ (-35549547257026589699603120) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 5071 5072 5079 (-2559722361063344738177026) (-21594127167080024926645240) (-11395697728883220034780854) (by decide +kernel) eb53_s42 eb53_s43 eb53_s44
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb53_s46 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 5055 5071; r.1 = true ∧ (-6406248977836882302382546) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb53_s47 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 5054; r.1 = true ∧ (-42487010233327172965161256) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 5054 5055 5071 (-531213998463700963175590) (-35549547257026589699603120) (-6406248977836882302382546) (by decide +kernel) eb53_s41 eb53_s45 eb53_s46
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb53_s48 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 5021 5054; r.1 = true ∧ (-81247258760168489967282) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb53_s49 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 5020; r.1 = true ∧ (-42568337605467839272435541) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 5020 5021 5054 (-80113380497817307003) (-42487010233327172965161256) (-81247258760168489967282) (by decide +kernel) eb53_s37 eb53_s47 eb53_s48
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb53_s50 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5090; r.1 = true ∧ (-42435997263950341914747930) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb53_s51 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5097; r.1 = true ∧ (-59544661904259240715818043) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb53_s52 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 5090 5097; r.1 = true ∧ (-75586471188991101914110364) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb53_s53 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5089; r.1 = true ∧ (-177567130357200684544676337) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 5089 5090 5097 (-42435997263950341914747930) (-59544661904259240715818043) (-75586471188991101914110364) (by decide +kernel) eb53_s50 eb53_s51 eb53_s52
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb53_s54 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5106; r.1 = true ∧ (-25290678193214263317249154) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb53_s55 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5113; r.1 = true ∧ (-3921741012801054484866054) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb53_s56 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 5106 5113; r.1 = true ∧ (-15436369602783107535159170) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb53_s57 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5105; r.1 = true ∧ (-44648788808798425337274378) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 5105 5106 5113 (-25290678193214263317249154) (-3921741012801054484866054) (-15436369602783107535159170) (by decide +kernel) eb53_s54 eb53_s55 eb53_s56
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb53_s58 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 5089 5105; r.1 = true ∧ (-130140539059004033988816066) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb53_s59 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 5088; r.1 = true ∧ (-352356458225003143870766781) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 5088 5089 5105 (-177567130357200684544676337) (-44648788808798425337274378) (-130140539059004033988816066) (by decide +kernel) eb53_s53 eb53_s57 eb53_s58
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb53_s60 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5123; r.1 = true ∧ (-695896741487644741224904) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb53_s61 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5130; r.1 = true ∧ (-53836365685495063669132) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb53_s62 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 5123 5130; r.1 = true ∧ (-318893503128567355747674) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb53_s63 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5122; r.1 = true ∧ (-1068626610301707160641710) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 5122 5123 5130 (-695896741487644741224904) (-53836365685495063669132) (-318893503128567355747674) (by decide +kernel) eb53_s60 eb53_s61 eb53_s62
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb53_s64 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5138; r.1 = true ∧ (-598821506512221660173) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb53_s65 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 5122 5138; r.1 = true ∧ (-40061500782487534943108) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb53_s66 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 5121; r.1 = true ∧ (-1109286932590706917244991) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 5121 5122 5138 (-1068626610301707160641710) (-598821506512221660173) (-40061500782487534943108) (by decide +kernel) eb53_s63 eb53_s64 eb53_s65
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb53_s67 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 5088 5121; r.1 = true ∧ (-26498753629425926614265812) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb53_s68 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 5087; r.1 = true ∧ (-379964498787019777402277584) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 5087 5088 5121 (-352356458225003143870766781) (-1109286932590706917244991) (-26498753629425926614265812) (by decide +kernel) eb53_s59 eb53_s66 eb53_s67
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb53_s69 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 5020 5087; r.1 = true ∧ (-179916419039142167578234044) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb53_s70 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 5019; r.1 = true ∧ (-602449255431629784252947169) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 5019 5020 5087 (-42568337605467839272435541) (-379964498787019777402277584) (-179916419039142167578234044) (by decide +kernel) eb53_s49 eb53_s68 eb53_s69
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb53_s71 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 4885 5019; r.1 = true ∧ (-735548592983511904480293646) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
def energyBlock53Lo : Int := (-2430006286176379661698938339)
theorem energyBlock53_ok : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 64 4884; r.1 = true ∧ energyBlock53Lo ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 63 4884 4885 5019 (-1092008437761237972965697524) (-602449255431629784252947169) (-735548592983511904480293646) (by decide +kernel) eb53_s33 eb53_s70 eb53_s71
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

private theorem eb55_s0 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 4885 5154; r.1 = true ∧ (-785148125602614594333825630) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb55_s1 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 5020 5155; r.1 = true ∧ (-151166402063386892156504666) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb55_s2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 5087 5157; r.1 = true ∧ (-68998826857759134627298408) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb55_s3 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 5087 5190; r.1 = true ∧ (-482922960789064079210863620) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb55_s4 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 5087 5156; r.1 = true ∧ (-551921787646823213838162028) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 59 5087 5156 5157 5190 (-68998826857759134627298408) (-482922960789064079210863620) (by decide +kernel) eb55_s2 eb55_s3
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb55_s5 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 5087 5223; r.1 = true ∧ (-61708300002249424985074034) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb55_s6 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 5087 5155; r.1 = true ∧ (-613630087649072638823236062) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 60 5087 5155 5156 5223 (-551921787646823213838162028) (-61708300002249424985074034) (by decide +kernel) eb55_s4 eb55_s5
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb55_s7 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 5019 5155; r.1 = true ∧ (-764796489712459530979740728) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 61 5019 5155 5020 5087 (-151166402063386892156504666) (-613630087649072638823236062) (by decide +kernel) eb55_s1 eb55_s6
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb55_s8 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 5019 5290; r.1 = true ∧ (-279468455604373137225443252) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb55_s9 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 5019 5154; r.1 = true ∧ (-1044264945316832668205183980) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 62 5019 5154 5155 5290 (-764796489712459530979740728) (-279468455604373137225443252) (by decide +kernel) eb55_s7 eb55_s8
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
def energyBlock55Lo : Int := (-1829413070919447262539009610)
theorem energyBlock55_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 4884 5154; r.1 = true ∧ energyBlock55Lo ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 63 4884 5154 4885 5019 (-785148125602614594333825630) (-1044264945316832668205183980) (by decide +kernel) eb55_s0 eb55_s9
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

def energyBlock79Lo : Int := (-677725869469681331421740456)
theorem energyBlock79_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 7596 7866; r.1 = true ∧ energyBlock79Lo ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)

end Trace86.Cert

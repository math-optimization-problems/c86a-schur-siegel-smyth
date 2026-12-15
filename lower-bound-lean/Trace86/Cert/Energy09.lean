module

public import Trace86.Cert.Tree

@[expose] public section

namespace Trace86.Cert

open Trace86.Fmm

private theorem eb54_s0 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5159; r.1 = true ∧ (-290783064616562357857) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb54_s1 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5166; r.1 = true ∧ (-23290496041169997864915) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb54_s2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 5159 5166; r.1 = true ∧ (-4386873767329264206498) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb54_s3 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5158; r.1 = true ∧ (-27968152873115824429270) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 5158 5159 5166 (-290783064616562357857) (-23290496041169997864915) (-4386873767329264206498) (by decide +kernel) eb54_s0 eb54_s1 eb54_s2
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb54_s4 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5175; r.1 = true ∧ (-495712028720439597520964) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb54_s5 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5182; r.1 = true ∧ (-3487342911939967668116896) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb54_s6 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 5175 5182; r.1 = true ∧ (-2121439329939059474556680) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb54_s7 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5174; r.1 = true ∧ (-6104494270599466740194540) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 5174 5175 5182 (-495712028720439597520964) (-3487342911939967668116896) (-2121439329939059474556680) (by decide +kernel) eb54_s4 eb54_s5 eb54_s6
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb54_s8 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 5158 5174; r.1 = true ∧ (-634131612858800749938636) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb54_s9 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 5157; r.1 = true ∧ (-6766594036331383314562446) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 5157 5158 5174 (-27968152873115824429270) (-6104494270599466740194540) (-634131612858800749938636) (by decide +kernel) eb54_s3 eb54_s7 eb54_s8
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb54_s10 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5192; r.1 = true ∧ (-9754624066982952424504360) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb54_s11 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5199; r.1 = true ∧ (-62701347356513032656560636) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb54_s12 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 5192 5199; r.1 = true ∧ (-37427245275369156888925620) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb54_s13 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5191; r.1 = true ∧ (-109883216698865141969990616) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 5191 5192 5199 (-9754624066982952424504360) (-62701347356513032656560636) (-37427245275369156888925620) (by decide +kernel) eb54_s10 eb54_s11 eb54_s12
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb54_s14 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5208; r.1 = true ∧ (-48892934073547856589404048) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb54_s15 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5215; r.1 = true ∧ (-10196535061067597880498827) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb54_s16 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 5208 5215; r.1 = true ∧ (-34003750743486810509360060) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb54_s17 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5207; r.1 = true ∧ (-93093219878102264979262935) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 5207 5208 5215 (-48892934073547856589404048) (-10196535061067597880498827) (-34003750743486810509360060) (by decide +kernel) eb54_s14 eb54_s15 eb54_s16
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb54_s18 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 5191 5207; r.1 = true ∧ (-148871766517433884512629276) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb54_s19 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 5190; r.1 = true ∧ (-351848203094401291461882827) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 5190 5191 5207 (-109883216698865141969990616) (-93093219878102264979262935) (-148871766517433884512629276) (by decide +kernel) eb54_s13 eb54_s17 eb54_s18
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb54_s20 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 5157 5190; r.1 = true ∧ (-67889929236656462634146376) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb54_s21 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 5156; r.1 = true ∧ (-426504726367389137410591649) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 5156 5157 5190 (-6766594036331383314562446) (-351848203094401291461882827) (-67889929236656462634146376) (by decide +kernel) eb54_s9 eb54_s19 eb54_s20
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb54_s22 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5226; r.1 = true ∧ (-2683157009816379850799772) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb54_s23 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5233; r.1 = true ∧ (-452227835388283494433036) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb54_s24 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 5226 5233; r.1 = true ∧ (-1783563797512467753092542) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb54_s25 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5225; r.1 = true ∧ (-4918948642717131098325350) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 5225 5226 5233 (-2683157009816379850799772) (-452227835388283494433036) (-1783563797512467753092542) (by decide +kernel) eb54_s22 eb54_s23 eb54_s24
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb54_s26 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5241; r.1 = true ∧ (-4179153305623181925377) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb54_s27 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 5225 5241; r.1 = true ∧ (-215767970991116827232824) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb54_s28 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 5224; r.1 = true ∧ (-5138895767013871107483551) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 5224 5225 5241 (-4918948642717131098325350) (-4179153305623181925377) (-215767970991116827232824) (by decide +kernel) eb54_s25 eb54_s26 eb54_s27
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb54_s29 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5258; r.1 = true ∧ (-6033392117929685538862) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb54_s30 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5275; r.1 = true ∧ (-45035838561981734150248) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb54_s31 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5282; r.1 = true ∧ (-1062288495201323582829021) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb54_s32 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 5275 5282; r.1 = true ∧ (-354713964479873003218246) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb54_s33 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5274; r.1 = true ∧ (-1462038298243178320197515) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 5274 5275 5282 (-45035838561981734150248) (-1062288495201323582829021) (-354713964479873003218246) (by decide +kernel) eb54_s30 eb54_s31 eb54_s32
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb54_s34 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 5258 5274; r.1 = true ∧ (-147750672687416023363836) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb54_s35 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 5257; r.1 = true ∧ (-1615822363048524029100213) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 5257 5258 5274 (-6033392117929685538862) (-1462038298243178320197515) (-147750672687416023363836) (by decide +kernel) eb54_s29 eb54_s33 eb54_s34
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb54_s36 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 5224 5257; r.1 = true ∧ (-4358551016228484179620978) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb54_s37 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 5223; r.1 = true ∧ (-11113269146290879316204742) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 5223 5224 5257 (-5138895767013871107483551) (-1615822363048524029100213) (-4358551016228484179620978) (by decide +kernel) eb54_s28 eb54_s35 eb54_s36
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb54_s38 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 5156 5223; r.1 = true ∧ (-96017067571134666780848408) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb54_s39 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 5155; r.1 = true ∧ (-533635063084814683507644799) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 5155 5156 5223 (-426504726367389137410591649) (-11113269146290879316204742) (-96017067571134666780848408) (by decide +kernel) eb54_s21 eb54_s37 eb54_s38
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb54_s40 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5294; r.1 = true ∧ (-4596935265592383702442614) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb54_s41 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5301; r.1 = true ∧ (-7130217964388680828630242) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb54_s42 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 5294 5301; r.1 = true ∧ (-9061116090619900120566980) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb54_s43 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5293; r.1 = true ∧ (-20788269320600964651639836) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 5293 5294 5301 (-4596935265592383702442614) (-7130217964388680828630242) (-9061116090619900120566980) (by decide +kernel) eb54_s40 eb54_s41 eb54_s42
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb54_s44 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5310; r.1 = true ∧ (-1359395606062473977313210) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb54_s45 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5317; r.1 = true ∧ (-556198565675419260366684) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb54_s46 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 5310 5317; r.1 = true ∧ (-1409483018509022833120556) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb54_s47 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5309; r.1 = true ∧ (-3325077190246916070800450) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 5309 5310 5317 (-1359395606062473977313210) (-556198565675419260366684) (-1409483018509022833120556) (by decide +kernel) eb54_s44 eb54_s45 eb54_s46
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb54_s48 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 5293 5309; r.1 = true ∧ (-12860095737938888058471054) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb54_s49 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 5292; r.1 = true ∧ (-36973442248786768780911340) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 5292 5293 5309 (-20788269320600964651639836) (-3325077190246916070800450) (-12860095737938888058471054) (by decide +kernel) eb54_s43 eb54_s47 eb54_s48
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb54_s50 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5326; r.1 = true ∧ (-2742410287109800003992) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb54_s51 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5342; r.1 = true ∧ (-9977044759222281522) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb54_s52 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 5326 5342; r.1 = true ∧ (-248373229561699087626) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb54_s53 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 5325; r.1 = true ∧ (-3000760561430721373140) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 5325 5326 5342 (-2742410287109800003992) (-9977044759222281522) (-248373229561699087626) (by decide +kernel) eb54_s50 eb54_s51 eb54_s52
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb54_s54 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 5292 5325; r.1 = true ∧ (-455057497147952971041110) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb54_s55 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 5291; r.1 = true ∧ (-37431500506496152473325590) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 5291 5292 5325 (-36973442248786768780911340) (-3000760561430721373140) (-455057497147952971041110) (by decide +kernel) eb54_s49 eb54_s53 eb54_s54
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb54_s56 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5360; r.1 = true ∧ (-12327054287451531515) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb54_s57 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5376; r.1 = true ∧ (-2985869476522327013476) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb54_s58 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 5360 5376; r.1 = true ∧ (-312940744747942794104) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb54_s59 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 5359; r.1 = true ∧ (-3311137275557721339095) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 5359 5360 5376 (-12327054287451531515) (-2985869476522327013476) (-312940744747942794104) (by decide +kernel) eb54_s56 eb54_s57 eb54_s58
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb54_s60 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5394; r.1 = true ∧ (-75283699613726813890612) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb54_s61 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5401; r.1 = true ∧ (-689758028708792443974332) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb54_s62 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 5394 5401; r.1 = true ∧ (-369348670618692588741064) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb54_s63 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5393; r.1 = true ∧ (-1134390398941211846606008) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 5393 5394 5401 (-75283699613726813890612) (-689758028708792443974332) (-369348670618692588741064) (by decide +kernel) eb54_s60 eb54_s61 eb54_s62
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb54_s64 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5410; r.1 = true ∧ (-4278673035173555640952690) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb54_s65 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5417; r.1 = true ∧ (-21140453284090471044562246) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb54_s66 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 5410 5417; r.1 = true ∧ (-14684906040534152785368530) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb54_s67 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5409; r.1 = true ∧ (-40104032359798179470883466) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 5409 5410 5417 (-4278673035173555640952690) (-21140453284090471044562246) (-14684906040534152785368530) (by decide +kernel) eb54_s64 eb54_s65 eb54_s66
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb54_s68 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 5393 5409; r.1 = true ∧ (-10064725615851876942805120) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb54_s69 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 5392; r.1 = true ∧ (-51303148374591268260294594) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 5392 5393 5409 (-1134390398941211846606008) (-40104032359798179470883466) (-10064725615851876942805120) (by decide +kernel) eb54_s63 eb54_s67 eb54_s68
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb54_s70 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 5359 5392; r.1 = true ∧ (-550541893108331724771548) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb54_s71 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 5358; r.1 = true ∧ (-51857001404975157706405237) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 5358 5359 5392 (-3311137275557721339095) (-51303148374591268260294594) (-550541893108331724771548) (by decide +kernel) eb54_s59 eb54_s69 eb54_s70
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb54_s72 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 5291 5358; r.1 = true ∧ (-46515433297559378606843240) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb54_s73 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 5290; r.1 = true ∧ (-135803935209030688786574067) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 5290 5291 5358 (-37431500506496152473325590) (-51857001404975157706405237) (-46515433297559378606843240) (by decide +kernel) eb54_s55 eb54_s71 eb54_s72
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb54_s74 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 5155 5291; r.1 = true ∧ (-194473858936284147698933504) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb54_s75 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 5155 5358; r.1 = true ∧ (-162658376758943513784998786) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb54_s76 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 5155 5290; r.1 = true ∧ (-357132235695227661483932290) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 62 5155 5290 5291 5358 (-194473858936284147698933504) (-162658376758943513784998786) (by decide +kernel) eb54_s74 eb54_s75
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
def energyBlock54Lo : Int := (-1026571233989073033778151156)
theorem energyBlock54_ok : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 64 5154; r.1 = true ∧ energyBlock54Lo ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 63 5154 5155 5290 (-533635063084814683507644799) (-135803935209030688786574067) (-357132235695227661483932290) (by decide +kernel) eb54_s39 eb54_s73 eb54_s76
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

private theorem eb00_s0 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 9; r.1 = true ∧ (-16251891339054689292) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb00_s1 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 25; r.1 = true ∧ (-15197833781605240142) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb00_s2 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 32; r.1 = true ∧ (-29703337848468129671355) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb00_s3 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 25 32; r.1 = true ∧ (-1089247497368721699370) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb00_s4 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 24; r.1 = true ∧ (-30807783179618456610867) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 24 25 32 (-15197833781605240142) (-29703337848468129671355) (-1089247497368721699370) (by decide +kernel) eb00_s1 eb00_s2 eb00_s3
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb00_s5 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 9 24; r.1 = true ∧ (-1200842660035409897132) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb00_s6 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 8; r.1 = true ∧ (-32024877730992921197291) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 8 9 24 (-16251891339054689292) (-30807783179618456610867) (-1200842660035409897132) (by decide +kernel) eb00_s0 eb00_s4 eb00_s5
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb00_s7 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 42; r.1 = true ∧ (-1691870070001932519341199) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb00_s8 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 49; r.1 = true ∧ (-19371961454926645341523519) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb00_s9 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 42 49; r.1 = true ∧ (-9220024239696921620383682) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb00_s10 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 41; r.1 = true ∧ (-30283855764625499481248400) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 41 42 49 (-1691870070001932519341199) (-19371961454926645341523519) (-9220024239696921620383682) (by decide +kernel) eb00_s7 eb00_s8 eb00_s9
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb00_s11 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 58; r.1 = true ∧ (-32892038162888081257824790) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb00_s12 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 65; r.1 = true ∧ (-124570555313208260018819769) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb00_s13 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 58 65; r.1 = true ∧ (-101653315616802458296450598) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb00_s14 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 57; r.1 = true ∧ (-259115909092898799573095157) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 57 58 65 (-32892038162888081257824790) (-124570555313208260018819769) (-101653315616802458296450598) (by decide +kernel) eb00_s11 eb00_s12 eb00_s13
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb00_s15 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 41 57; r.1 = true ∧ (-138076652594423528017529512) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb00_s16 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 40; r.1 = true ∧ (-427476417451947827071873069) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 40 41 57 (-30283855764625499481248400) (-259115909092898799573095157) (-138076652594423528017529512) (by decide +kernel) eb00_s10 eb00_s14 eb00_s15
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb00_s17 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 8 40; r.1 = true ∧ (-5010844938408876535674996) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb00_s18 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 7; r.1 = true ∧ (-432519287268087696528745356) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 7 8 40 (-32024877730992921197291) (-427476417451947827071873069) (-5010844938408876535674996) (by decide +kernel) eb00_s6 eb00_s16 eb00_s17
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb00_s19 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 76; r.1 = true ∧ (-207519442466457007432883377) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb00_s20 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 83; r.1 = true ∧ (-174200936028032876988504039) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb00_s21 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 76 83; r.1 = true ∧ (-299828385058828265552437874) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb00_s22 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 75; r.1 = true ∧ (-681548763553318149973825290) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 75 76 83 (-207519442466457007432883377) (-174200936028032876988504039) (-299828385058828265552437874) (by decide +kernel) eb00_s19 eb00_s20 eb00_s21
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb00_s23 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 92; r.1 = true ∧ (-13440626603640143637383875) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb00_s24 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 99; r.1 = true ∧ (-3515231510688100259856997) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb00_s25 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 92 99; r.1 = true ∧ (-11400588164238222170817766) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb00_s26 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 91; r.1 = true ∧ (-28356446278566466068058638) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 91 92 99 (-13440626603640143637383875) (-3515231510688100259856997) (-11400588164238222170817766) (by decide +kernel) eb00_s23 eb00_s24 eb00_s25
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb00_s27 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 75 91; r.1 = true ∧ (-211778759336289192402582104) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb00_s28 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 74; r.1 = true ∧ (-921683969168173808444466032) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 74 75 91 (-681548763553318149973825290) (-28356446278566466068058638) (-211778759336289192402582104) (by decide +kernel) eb00_s22 eb00_s26 eb00_s27
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb00_s29 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 109; r.1 = true ∧ (-227847077977442515484883) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb00_s30 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 116; r.1 = true ∧ (-5875473180840499948470) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb00_s31 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 109 116; r.1 = true ∧ (-62313533996875745145468) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb00_s32 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 108; r.1 = true ∧ (-296036085155158760578821) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 108 109 116 (-227847077977442515484883) (-5875473180840499948470) (-62313533996875745145468) (by decide +kernel) eb00_s29 eb00_s30 eb00_s31
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb00_s33 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 124; r.1 = true ∧ (-68895324882354501545) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb00_s34 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 108 124; r.1 = true ∧ (-7739877594337898034914) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb00_s35 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 107; r.1 = true ∧ (-303844858074379013115280) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 107 108 124 (-296036085155158760578821) (-68895324882354501545) (-7739877594337898034914) (by decide +kernel) eb00_s32 eb00_s33 eb00_s34
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb00_s36 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 74 107; r.1 = true ∧ (-23072189142960887264821854) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb00_s37 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 73; r.1 = true ∧ (-945060003169209074722403166) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 73 74 107 (-921683969168173808444466032) (-303844858074379013115280) (-23072189142960887264821854) (by decide +kernel) eb00_s28 eb00_s35 eb00_s36
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb00_s38 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 7 73; r.1 = true ∧ (-976407745051759409217731434) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb00_s39 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 6; r.1 = true ∧ (-2353987035489056180468879956) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 6 7 73 (-432519287268087696528745356) (-945060003169209074722403166) (-976407745051759409217731434) (by decide +kernel) eb00_s18 eb00_s37 eb00_s38
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb00_s40 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 143; r.1 = true ∧ (-36158570634098222416) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb00_s41 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 160; r.1 = true ∧ (-1051786733846389638580) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb00_s42 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 167; r.1 = true ∧ (-20623067295232957251008) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb00_s43 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 160 167; r.1 = true ∧ (-8109906638293675589386) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb00_s44 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 159; r.1 = true ∧ (-29784760667373022478974) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 159 160 167 (-1051786733846389638580) (-20623067295232957251008) (-8109906638293675589386) (by decide +kernel) eb00_s41 eb00_s42 eb00_s43
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb00_s45 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 143 159; r.1 = true ∧ (-1787609596381181766476) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb00_s46 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 142; r.1 = true ∧ (-31608528834388302467866) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 142 143 159 (-36158570634098222416) (-29784760667373022478974) (-1787609596381181766476) (by decide +kernel) eb00_s40 eb00_s44 eb00_s45
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb00_s47 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 177; r.1 = true ∧ (-187177845900621449754777) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb00_s48 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 184; r.1 = true ∧ (-604680945335551818298619) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb00_s49 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 177 184; r.1 = true ∧ (-576414910742734763737954) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb00_s50 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 176; r.1 = true ∧ (-1368273701978908031791350) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 176 177 184 (-187177845900621449754777) (-604680945335551818298619) (-576414910742734763737954) (by decide +kernel) eb00_s47 eb00_s48 eb00_s49
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb00_s51 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 193; r.1 = true ∧ (-118930692652566421879225) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb00_s52 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 200; r.1 = true ∧ (-4858728207054278828041) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb00_s53 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 193 200; r.1 = true ∧ (-41147312959025240945566) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb00_s54 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 192; r.1 = true ∧ (-164936733818645941652832) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 192 193 200 (-118930692652566421879225) (-4858728207054278828041) (-41147312959025240945566) (by decide +kernel) eb00_s51 eb00_s52 eb00_s53
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb00_s55 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 176 192; r.1 = true ∧ (-806513293866702269268160) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb00_s56 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 175; r.1 = true ∧ (-2339723729664256242712342) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 175 176 192 (-1368273701978908031791350) (-164936733818645941652832) (-806513293866702269268160) (by decide +kernel) eb00_s50 eb00_s54 eb00_s55
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb00_s57 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 142 175; r.1 = true ∧ (-450766254937483492271090) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb00_s58 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 141; r.1 = true ∧ (-2822098513436128037451298) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 141 142 175 (-31608528834388302467866) (-2339723729664256242712342) (-450766254937483492271090) (by decide +kernel) eb00_s46 eb00_s56 eb00_s57
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb00_s59 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 210; r.1 = true ∧ (-43997454108683349360) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb00_s60 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 226; r.1 = true ∧ (-16204299815631346621) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb00_s61 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 210 226; r.1 = true ∧ (-44202483754910280026) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb00_s62 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 209; r.1 = true ∧ (-104404237679224976007) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 209 210 226 (-43997454108683349360) (-16204299815631346621) (-44202483754910280026) (by decide +kernel) eb00_s59 eb00_s60 eb00_s61
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb00_s63 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 243; r.1 = true ∧ (-33339599299220597358) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb00_s64 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 260; r.1 = true ∧ (-2097164138124959006668) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb00_s65 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 267; r.1 = true ∧ (-38311083453774354980753) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb00_s66 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 260 267; r.1 = true ∧ (-15490011498286808933678) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb00_s67 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 259; r.1 = true ∧ (-55898259090186122921099) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 259 260 267 (-2097164138124959006668) (-38311083453774354980753) (-15490011498286808933678) (by decide +kernel) eb00_s64 eb00_s65 eb00_s66
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb00_s68 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 243 259; r.1 = true ∧ (-2318631202928394210750) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb00_s69 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 242; r.1 = true ∧ (-58250229892413737729207) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 242 243 259 (-33339599299220597358) (-55898259090186122921099) (-2318631202928394210750) (by decide +kernel) eb00_s63 eb00_s67 eb00_s68
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb00_s70 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 209 242; r.1 = true ∧ (-3566720718537889084196) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb00_s71 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 208; r.1 = true ∧ (-61921354848630851789410) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 208 209 242 (-104404237679224976007) (-58250229892413737729207) (-3566720718537889084196) (by decide +kernel) eb00_s62 eb00_s69 eb00_s70
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb00_s72 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 141 208; r.1 = true ∧ (-590074045044103387690590) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb00_s73 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 140; r.1 = true ∧ (-3474093913328862276931298) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 140 141 208 (-2822098513436128037451298) (-61921354848630851789410) (-590074045044103387690590) (by decide +kernel) eb00_s58 eb00_s71 eb00_s72
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb00_s74 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 6 140; r.1 = true ∧ (-126650408691255393787207464) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
def energyBlock00Lo : Int := (-2484111538093640436533018718)
theorem energyBlock00_ok : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 64 5; r.1 = true ∧ energyBlock00Lo ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 63 5 6 140 (-2353987035489056180468879956) (-3474093913328862276931298) (-126650408691255393787207464) (by decide +kernel) eb00_s39 eb00_s73 eb00_s74
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

private theorem eb21_s0 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 1087 2172; r.1 = true ∧ (-5267196389021647276807665558) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb21_s1 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 1629 2172; r.1 = true ∧ (-1051652229891241199385622902) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb21_s2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 58 1900 2174; r.1 = true ∧ (-1451637806940764498287253938) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb21_s3 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 55 2035 2177; r.1 = true ∧ (-198306022037261580623303136) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb21_s4 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 55 2035 2192; r.1 = true ∧ (-422842046977277870592016114) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb21_s5 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 56 2035 2176; r.1 = true ∧ (-621148069014539451215319250) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 55 2035 2176 2177 2192 (-198306022037261580623303136) (-422842046977277870592016114) (by decide +kernel) eb21_s3 eb21_s4
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb21_s6 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 56 2035 2208; r.1 = true ∧ (-81079292131651278887056686) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb21_s7 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 57 2035 2175; r.1 = true ∧ (-702227361146190730102375936) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 56 2035 2175 2176 2208 (-621148069014539451215319250) (-81079292131651278887056686) (by decide +kernel) eb21_s5 eb21_s6
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb21_s8 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 57 2035 2241; r.1 = true ∧ (-775670554428795675348080) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb21_s9 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 58 2035 2174; r.1 = true ∧ (-703003031700619525777724016) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 57 2035 2174 2175 2241 (-702227361146190730102375936) (-775670554428795675348080) (by decide +kernel) eb21_s7 eb21_s8
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb21_s10 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 1899 2174; r.1 = true ∧ (-2154640838641384024064977954) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 58 1899 2174 1900 2035 (-1451637806940764498287253938) (-703003031700619525777724016) (by decide +kernel) eb21_s2 eb21_s9
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb21_s11 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 1899 2308; r.1 = true ∧ (-196807453406247645902111438) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb21_s12 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 1899 2173; r.1 = true ∧ (-2351448292047631669967089392) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 59 1899 2173 2174 2308 (-2154640838641384024064977954) (-196807453406247645902111438) (by decide +kernel) eb21_s10 eb21_s11
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb21_s13 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 1899 2443; r.1 = true ∧ (-1975223769405774839000071230) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb21_s14 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 1899 2172; r.1 = true ∧ (-4326672061453406508967160622) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 60 1899 2172 2173 2443 (-2351448292047631669967089392) (-1975223769405774839000071230) (by decide +kernel) eb21_s12 eb21_s13
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb21_s15 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 1628 2172; r.1 = true ∧ (-5378324291344647708352783524) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 61 1628 2172 1629 1899 (-1051652229891241199385622902) (-4326672061453406508967160622) (by decide +kernel) eb21_s1 eb21_s14
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb21_s16 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 1086 2172; r.1 = true ∧ (-10645520680366294985160449082) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 62 1086 2172 1087 1628 (-5267196389021647276807665558) (-5378324291344647708352783524) (by decide +kernel) eb21_s0 eb21_s15
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb21_s17 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 1086 2713; r.1 = true ∧ (-6952623936007771924249841014) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
def energyBlock21Lo : Int := (-17598144616374066909410290096)
theorem energyBlock21_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 1086 2171; r.1 = true ∧ energyBlock21Lo ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 63 1086 2171 2172 2713 (-10645520680366294985160449082) (-6952623936007771924249841014) (by decide +kernel) eb21_s16 eb21_s17
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

private theorem eb29_s0 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 2174 2443; r.1 = true ∧ (-2019209385565288709063860702) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb29_s1 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 2309 2445; r.1 = true ∧ (-41107161572607872449562474) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb29_s2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 2376 2445; r.1 = true ∧ (-52430908735032078970001408) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb29_s3 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 2308 2445; r.1 = true ∧ (-93538070307639951419563882) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 60 2308 2445 2309 2376 (-41107161572607872449562474) (-52430908735032078970001408) (by decide +kernel) eb29_s1 eb29_s2
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb29_s4 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 2308 2511; r.1 = true ∧ (-175291761753923126523897496) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb29_s5 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 2308 2444; r.1 = true ∧ (-268829832061563077943461378) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 61 2308 2444 2445 2511 (-93538070307639951419563882) (-175291761753923126523897496) (by decide +kernel) eb29_s3 eb29_s4
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb29_s6 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 2308 2578; r.1 = true ∧ (-27604088983556146160467692) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb29_s7 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 2308 2443; r.1 = true ∧ (-296433921045119224103929070) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 62 2308 2443 2444 2578 (-268829832061563077943461378) (-27604088983556146160467692) (by decide +kernel) eb29_s5 eb29_s6
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
def energyBlock29Lo : Int := (-2315643306610407933167789772)
theorem energyBlock29_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 2173 2443; r.1 = true ∧ energyBlock29Lo ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 63 2173 2443 2174 2308 (-2019209385565288709063860702) (-296433921045119224103929070) (by decide +kernel) eb29_s0 eb29_s7
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

end Trace86.Cert

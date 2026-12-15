module

public import Trace86.Cert.Tree

@[expose] public section

namespace Trace86.Cert

open Trace86.Fmm

private theorem eb81_s0 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 8411; r.1 = true ∧ (-43225356906153221641) ≤ r.2.1 := by decide +kernel
private theorem eb81_s1 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8428; r.1 = true ∧ (-4227441391229692838325) ≤ r.2.1 := by decide +kernel
private theorem eb81_s2 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8435; r.1 = true ∧ (-492065077266446413500038) ≤ r.2.1 := by decide +kernel
private theorem eb81_s3 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 8428 8435; r.1 = true ∧ (-70474162117099867329500) ≤ r.2.1 := by decide +kernel
private theorem eb81_s4 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 8427; r.1 = true ∧ (-566766680774775973667863) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 8427 8428 8435 (-4227441391229692838325) (-492065077266446413500038) (-70474162117099867329500) (by decide +kernel) eb81_s1 eb81_s2 eb81_s3
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb81_s5 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 8411 8427; r.1 = true ∧ (-7377901605546505861226) ≤ r.2.1 := by decide +kernel
private theorem eb81_s6 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 8410; r.1 = true ∧ (-574187807737228632750730) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 8410 8411 8427 (-43225356906153221641) (-566766680774775973667863) (-7377901605546505861226) (by decide +kernel) eb81_s0 eb81_s4 eb81_s5
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb81_s7 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8445; r.1 = true ∧ (-2764866517845258678217326) ≤ r.2.1 := by decide +kernel
private theorem eb81_s8 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8452; r.1 = true ∧ (-4226288598849761427834516) ≤ r.2.1 := by decide +kernel
private theorem eb81_s9 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 8445 8452; r.1 = true ∧ (-5153232472892205283610850) ≤ r.2.1 := by decide +kernel
private theorem eb81_s10 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 8444; r.1 = true ∧ (-12144387589587225389662692) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 8444 8445 8452 (-2764866517845258678217326) (-4226288598849761427834516) (-5153232472892205283610850) (by decide +kernel) eb81_s7 eb81_s8 eb81_s9
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb81_s11 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8461; r.1 = true ∧ (-3254512767237225755930661) ≤ r.2.1 := by decide +kernel
private theorem eb81_s12 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8468; r.1 = true ∧ (-3835785799455929788289923) ≤ r.2.1 := by decide +kernel
private theorem eb81_s13 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 8461 8468; r.1 = true ∧ (-5309111106199971253623034) ≤ r.2.1 := by decide +kernel
private theorem eb81_s14 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 8460; r.1 = true ∧ (-12399409672893126797843618) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 8460 8461 8468 (-3254512767237225755930661) (-3835785799455929788289923) (-5309111106199971253623034) (by decide +kernel) eb81_s11 eb81_s12 eb81_s13
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb81_s15 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 8444 8460; r.1 = true ∧ (-17621369579870636362791756) ≤ r.2.1 := by decide +kernel
private theorem eb81_s16 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 8443; r.1 = true ∧ (-42165166842350988550298066) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 8443 8444 8460 (-12144387589587225389662692) (-12399409672893126797843618) (-17621369579870636362791756) (by decide +kernel) eb81_s10 eb81_s14 eb81_s15
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb81_s17 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 8410 8443; r.1 = true ∧ (-6644132980652895298682142) ≤ r.2.1 := by decide +kernel
private theorem eb81_s18 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 8409; r.1 = true ∧ (-49383487630741112481730938) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 8409 8410 8443 (-574187807737228632750730) (-42165166842350988550298066) (-6644132980652895298682142) (by decide +kernel) eb81_s6 eb81_s16 eb81_s17
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb81_s19 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8479; r.1 = true ∧ (-2936388684717691008443041) ≤ r.2.1 := by decide +kernel
private theorem eb81_s20 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8486; r.1 = true ∧ (-3442153764635995103277117) ≤ r.2.1 := by decide +kernel
private theorem eb81_s21 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 8479 8486; r.1 = true ∧ (-4777271566729707413662834) ≤ r.2.1 := by decide +kernel
private theorem eb81_s22 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 8478; r.1 = true ∧ (-11155814016083393525382992) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 8478 8479 8486 (-2936388684717691008443041) (-3442153764635995103277117) (-4777271566729707413662834) (by decide +kernel) eb81_s19 eb81_s20 eb81_s21
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb81_s23 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8495; r.1 = true ∧ (-2619964247607177707887396) ≤ r.2.1 := by decide +kernel
private theorem eb81_s24 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8502; r.1 = true ∧ (-3051932049387577827242035) ≤ r.2.1 := by decide +kernel
private theorem eb81_s25 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 8495 8502; r.1 = true ∧ (-4249156753625178807263520) ≤ r.2.1 := by decide +kernel
private theorem eb81_s26 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 8494; r.1 = true ∧ (-9921053050619934342392951) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 8494 8495 8502 (-2619964247607177707887396) (-3051932049387577827242035) (-4249156753625178807263520) (by decide +kernel) eb81_s23 eb81_s24 eb81_s25
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb81_s27 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 8478 8494; r.1 = true ∧ (-15066973634663792649857038) ≤ r.2.1 := by decide +kernel
private theorem eb81_s28 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 8477; r.1 = true ∧ (-36143840701367120517632981) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 8477 8478 8494 (-11155814016083393525382992) (-9921053050619934342392951) (-15066973634663792649857038) (by decide +kernel) eb81_s22 eb81_s26 eb81_s27
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb81_s29 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8512; r.1 = true ∧ (-2306668518810772490558231) ≤ r.2.1 := by decide +kernel
private theorem eb81_s30 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8519; r.1 = true ∧ (-2665781264821972953859036) ≤ r.2.1 := by decide +kernel
private theorem eb81_s31 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 8512 8519; r.1 = true ∧ (-3726362725313035886523710) ≤ r.2.1 := by decide +kernel
private theorem eb81_s32 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 8511; r.1 = true ∧ (-8698812508945781330940977) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 8511 8512 8519 (-2306668518810772490558231) (-2665781264821972953859036) (-3726362725313035886523710) (by decide +kernel) eb81_s29 eb81_s30 eb81_s31
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb81_s33 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8528; r.1 = true ∧ (-1996768523061539596567050) ≤ r.2.1 := by decide +kernel
private theorem eb81_s34 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8535; r.1 = true ∧ (-2283874353888940533900365) ≤ r.2.1 := by decide +kernel
private theorem eb81_s35 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 8528 8535; r.1 = true ∧ (-3209203651782576786276054) ≤ r.2.1 := by decide +kernel
private theorem eb81_s36 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 8527; r.1 = true ∧ (-7489846528733056916743469) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 8527 8528 8535 (-1996768523061539596567050) (-2283874353888940533900365) (-3209203651782576786276054) (by decide +kernel) eb81_s33 eb81_s34 eb81_s35
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb81_s37 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 8511 8527; r.1 = true ∧ (-11561010816201901730070096) ≤ r.2.1 := by decide +kernel
private theorem eb81_s38 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 8510; r.1 = true ∧ (-27749669853880739977754542) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 8510 8511 8527 (-8698812508945781330940977) (-7489846528733056916743469) (-11561010816201901730070096) (by decide +kernel) eb81_s32 eb81_s36 eb81_s37
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb81_s39 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 8477 8510; r.1 = true ∧ (-42406751094879588628532836) ≤ r.2.1 := by decide +kernel
private theorem eb81_s40 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 8476; r.1 = true ∧ (-106300261650127449123920359) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 8476 8477 8510 (-36143840701367120517632981) (-27749669853880739977754542) (-42406751094879588628532836) (by decide +kernel) eb81_s28 eb81_s38 eb81_s39
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb81_s41 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 8409 8476; r.1 = true ∧ (-92045022076131457780427110) ≤ r.2.1 := by decide +kernel
private theorem eb81_s42 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 8408; r.1 = true ∧ (-247728771357000019386078407) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 8408 8409 8476 (-49383487630741112481730938) (-106300261650127449123920359) (-92045022076131457780427110) (by decide +kernel) eb81_s18 eb81_s40 eb81_s41
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb81_s43 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8547; r.1 = true ∧ (-1690321465921112133487601) ≤ r.2.1 := by decide +kernel
private theorem eb81_s44 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8554; r.1 = true ∧ (-1906272189345915932950603) ≤ r.2.1 := by decide +kernel
private theorem eb81_s45 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 8547 8554; r.1 = true ∧ (-2697733314343896976608634) ≤ r.2.1 := by decide +kernel
private theorem eb81_s46 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 8546; r.1 = true ∧ (-6294326969610925043046838) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 8546 8547 8554 (-1690321465921112133487601) (-1906272189345915932950603) (-2697733314343896976608634) (by decide +kernel) eb81_s43 eb81_s44 eb81_s45
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb81_s47 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8563; r.1 = true ∧ (-1387334980298905338152842) ≤ r.2.1 := by decide +kernel
private theorem eb81_s48 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8570; r.1 = true ∧ (-1532944371953692532977447) ≤ r.2.1 := by decide +kernel
private theorem eb81_s49 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 8563 8570; r.1 = true ∧ (-2191864484098022201422506) ≤ r.2.1 := by decide +kernel
private theorem eb81_s50 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 8562; r.1 = true ∧ (-5112143836350620072552795) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 8562 8563 8570 (-1387334980298905338152842) (-1532944371953692532977447) (-2191864484098022201422506) (by decide +kernel) eb81_s47 eb81_s48 eb81_s49
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb81_s51 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 8546 8562; r.1 = true ∧ (-8126200583766664213203050) ≤ r.2.1 := by decide +kernel
private theorem eb81_s52 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 8545; r.1 = true ∧ (-19532671389728209328802683) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 8545 8546 8562 (-6294326969610925043046838) (-5112143836350620072552795) (-8126200583766664213203050) (by decide +kernel) eb81_s46 eb81_s50 eb81_s51
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb81_s53 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8580; r.1 = true ∧ (-1087795883217347886906621) ≤ r.2.1 := by decide +kernel
private theorem eb81_s54 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8587; r.1 = true ∧ (-1163856400169373050485484) ≤ r.2.1 := by decide +kernel
private theorem eb81_s55 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 8580 8587; r.1 = true ∧ (-1691409497301814977400500) ≤ r.2.1 := by decide +kernel
private theorem eb81_s56 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 8579; r.1 = true ∧ (-3943061780688535914792605) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 8579 8580 8587 (-1087795883217347886906621) (-1163856400169373050485484) (-1691409497301814977400500) (by decide +kernel) eb81_s53 eb81_s54 eb81_s55
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb81_s57 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8596; r.1 = true ∧ (-791648073792363188972659) ≤ r.2.1 := by decide +kernel
private theorem eb81_s58 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8603; r.1 = true ∧ (-798890141726745153473430) ≤ r.2.1 := by decide +kernel
private theorem eb81_s59 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 8596 8603; r.1 = true ∧ (-1195835904553383984910602) ≤ r.2.1 := by decide +kernel
private theorem eb81_s60 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 8595; r.1 = true ∧ (-2786374120072492327356691) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 8595 8596 8603 (-791648073792363188972659) (-798890141726745153473430) (-1195835904553383984910602) (by decide +kernel) eb81_s57 eb81_s58 eb81_s59
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb81_s61 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 8579 8595; r.1 = true ∧ (-4751750427856858971402726) ≤ r.2.1 := by decide +kernel
private theorem eb81_s62 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 8578; r.1 = true ∧ (-11481186328617887213552022) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 8578 8579 8595 (-3943061780688535914792605) (-2786374120072492327356691) (-4751750427856858971402726) (by decide +kernel) eb81_s56 eb81_s60 eb81_s61
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb81_s63 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 8545 8578; r.1 = true ∧ (-20100614394581449504486386) ≤ r.2.1 := by decide +kernel
private theorem eb81_s64 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 8544; r.1 = true ∧ (-51114472112927546046841091) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 8544 8545 8578 (-19532671389728209328802683) (-11481186328617887213552022) (-20100614394581449504486386) (by decide +kernel) eb81_s52 eb81_s62 eb81_s63
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb81_s65 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8614; r.1 = true ∧ (-498785389997885141787484) ≤ r.2.1 := by decide +kernel
private theorem eb81_s66 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8621; r.1 = true ∧ (-437700225781814383362555) ≤ r.2.1 := by decide +kernel
private theorem eb81_s67 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 8614 8621; r.1 = true ∧ (-703271462191551445561564) ≤ r.2.1 := by decide +kernel
private theorem eb81_s68 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 8613; r.1 = true ∧ (-1639757077971250970711603) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 8613 8614 8621 (-498785389997885141787484) (-437700225781814383362555) (-703271462191551445561564) (by decide +kernel) eb81_s65 eb81_s66 eb81_s67
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb81_s69 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8630; r.1 = true ∧ (-208536355328000272736052) ≤ r.2.1 := by decide +kernel
private theorem eb81_s70 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8637; r.1 = true ∧ (-58039031003438302016681) ≤ r.2.1 := by decide +kernel
private theorem eb81_s71 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 8630 8637; r.1 = true ∧ (-166966321013031463763014) ≤ r.2.1 := by decide +kernel
private theorem eb81_s72 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 8629; r.1 = true ∧ (-433541707344470038515747) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 8629 8630 8637 (-208536355328000272736052) (-58039031003438302016681) (-166966321013031463763014) (by decide +kernel) eb81_s69 eb81_s70 eb81_s71
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb81_s73 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 8613 8629; r.1 = true ∧ (-1219454758085582494475880) ≤ r.2.1 := by decide +kernel
private theorem eb81_s74 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 8612; r.1 = true ∧ (-3292753543401303503703230) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 8612 8613 8629 (-1639757077971250970711603) (-433541707344470038515747) (-1219454758085582494475880) (by decide +kernel) eb81_s68 eb81_s72 eb81_s73
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb81_s75 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 8646; r.1 = true ∧ (-1062551698671677933027) ≤ r.2.1 := by decide +kernel
private theorem eb81_s76 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 8662; r.1 = true ∧ (-12943609609531650240) ≤ r.2.1 := by decide +kernel
private theorem eb81_s77 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 8646 8662; r.1 = true ∧ (-185194009138214129982) ≤ r.2.1 := by decide +kernel
private theorem eb81_s78 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 8645; r.1 = true ∧ (-1260689317419423713249) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 8645 8646 8662 (-1062551698671677933027) (-12943609609531650240) (-185194009138214129982) (by decide +kernel) eb81_s75 eb81_s76 eb81_s77
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb81_s79 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 8612 8645; r.1 = true ∧ (-80977538140507210934348) ≤ r.2.1 := by decide +kernel
private theorem eb81_s80 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 8611; r.1 = true ∧ (-3374991770859230138350827) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 8611 8612 8645 (-3292753543401303503703230) (-1260689317419423713249) (-80977538140507210934348) (by decide +kernel) eb81_s74 eb81_s78 eb81_s79
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb81_s81 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 8544 8611; r.1 = true ∧ (-16317304633331013485849716) ≤ r.2.1 := by decide +kernel
private theorem eb81_s82 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 8543; r.1 = true ∧ (-70806768517117789671041634) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 8543 8544 8611 (-51114472112927546046841091) (-3374991770859230138350827) (-16317304633331013485849716) (by decide +kernel) eb81_s64 eb81_s80 eb81_s81
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb81_s83 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 8408 8543; r.1 = true ∧ (-149403071689315972031442928) ≤ r.2.1 := by decide +kernel
def energyBlock81Lo : Int := (-467938611563433781088562969)
theorem energyBlock81_ok : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 64 8407; r.1 = true ∧ energyBlock81Lo ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 63 8407 8408 8543 (-247728771357000019386078407) (-70806768517117789671041634) (-149403071689315972031442928) (by decide +kernel) eb81_s42 eb81_s82 eb81_s83
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

private theorem eb43_s0 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4072; r.1 = true ∧ (-10213207810958367843) ≤ r.2.1 := by decide +kernel
private theorem eb43_s1 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4088; r.1 = true ∧ (-4275340307015067075) ≤ r.2.1 := by decide +kernel
private theorem eb43_s2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 4072 4088; r.1 = true ∧ (-9248841721643208490) ≤ r.2.1 := by decide +kernel
private theorem eb43_s3 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 4071; r.1 = true ∧ (-23737389839616643408) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 4071 4072 4088 (-10213207810958367843) (-4275340307015067075) (-9248841721643208490) (by decide +kernel) eb43_s0 eb43_s1 eb43_s2
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb43_s4 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4105; r.1 = true ∧ (-3838863019504217490) ≤ r.2.1 := by decide +kernel
private theorem eb43_s5 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4121; r.1 = true ∧ (-8142478305806372523) ≤ r.2.1 := by decide +kernel
private theorem eb43_s6 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 4105 4121; r.1 = true ∧ (-7609178900984536190) ≤ r.2.1 := by decide +kernel
private theorem eb43_s7 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 4104; r.1 = true ∧ (-19590520226295126203) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 4104 4105 4121 (-3838863019504217490) (-8142478305806372523) (-7609178900984536190) (by decide +kernel) eb43_s4 eb43_s5 eb43_s6
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb43_s8 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 4071 4104; r.1 = true ∧ (-24911522963775729860) ≤ r.2.1 := by decide +kernel
private theorem eb43_s9 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 4070; r.1 = true ∧ (-68239433029687499471) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 4070 4071 4104 (-23737389839616643408) (-19590520226295126203) (-24911522963775729860) (by decide +kernel) eb43_s3 eb43_s7 eb43_s8
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb43_s10 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4139; r.1 = true ∧ (-103943713280066785074) ≤ r.2.1 := by decide +kernel
private theorem eb43_s11 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4156; r.1 = true ∧ (-4354743035956676712564) ≤ r.2.1 := by decide +kernel
private theorem eb43_s12 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4163; r.1 = true ∧ (-261665174126761086550053) ≤ r.2.1 := by decide +kernel
private theorem eb43_s13 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 4156 4163; r.1 = true ∧ (-53834139220650274092194) ≤ r.2.1 := by decide +kernel
private theorem eb43_s14 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4155; r.1 = true ∧ (-319854056383368037354811) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 4155 4156 4163 (-4354743035956676712564) (-261665174126761086550053) (-53834139220650274092194) (by decide +kernel) eb43_s11 eb43_s12 eb43_s13
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb43_s15 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 4139 4155; r.1 = true ∧ (-8849681107333600537286) ≤ r.2.1 := by decide +kernel
private theorem eb43_s16 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 4138; r.1 = true ∧ (-328807681203981704677171) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 4138 4139 4155 (-103943713280066785074) (-319854056383368037354811) (-8849681107333600537286) (by decide +kernel) eb43_s10 eb43_s14 eb43_s15
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb43_s17 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4173; r.1 = true ∧ (-1000044495361703845462073) ≤ r.2.1 := by decide +kernel
private theorem eb43_s18 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4180; r.1 = true ∧ (-298369416814850641833453) ≤ r.2.1 := by decide +kernel
private theorem eb43_s19 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 4173 4180; r.1 = true ∧ (-889594660879690888275320) ≤ r.2.1 := by decide +kernel
private theorem eb43_s20 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4172; r.1 = true ∧ (-2188008573056245375570846) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 4172 4173 4180 (-1000044495361703845462073) (-298369416814850641833453) (-889594660879690888275320) (by decide +kernel) eb43_s17 eb43_s18 eb43_s19
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb43_s21 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4188; r.1 = true ∧ (-9752343465928570676290) ≤ r.2.1 := by decide +kernel
private theorem eb43_s22 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 4172 4188; r.1 = true ∧ (-225613016634961390861692) ≤ r.2.1 := by decide +kernel
private theorem eb43_s23 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 4171; r.1 = true ∧ (-2423373933157135337108828) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 4171 4172 4188 (-2188008573056245375570846) (-9752343465928570676290) (-225613016634961390861692) (by decide +kernel) eb43_s20 eb43_s21 eb43_s22
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb43_s24 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 4138 4171; r.1 = true ∧ (-1426474570859624551505144) ≤ r.2.1 := by decide +kernel
private theorem eb43_s25 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 4137; r.1 = true ∧ (-4178656185220741593291143) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 4137 4138 4171 (-328807681203981704677171) (-2423373933157135337108828) (-1426474570859624551505144) (by decide +kernel) eb43_s16 eb43_s23 eb43_s24
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb43_s26 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 4070 4137; r.1 = true ∧ (-22685872735940907238284) ≤ r.2.1 := by decide +kernel
private theorem eb43_s27 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 4069; r.1 = true ∧ (-4201410297389712188028898) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 4069 4070 4137 (-68239433029687499471) (-4178656185220741593291143) (-22685872735940907238284) (by decide +kernel) eb43_s9 eb43_s25 eb43_s26
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb43_s28 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4207; r.1 = true ∧ (-22859352082383235987) ≤ r.2.1 := by decide +kernel
private theorem eb43_s29 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4223; r.1 = true ∧ (-1183351664553186794241) ≤ r.2.1 := by decide +kernel
private theorem eb43_s30 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 4207 4223; r.1 = true ∧ (-255870429404278935442) ≤ r.2.1 := by decide +kernel
private theorem eb43_s31 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 4206; r.1 = true ∧ (-1462081446039848965670) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 4206 4207 4223 (-22859352082383235987) (-1183351664553186794241) (-255870429404278935442) (by decide +kernel) eb43_s28 eb43_s29 eb43_s30
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb43_s32 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4241; r.1 = true ∧ (-85962655066749524428334) ≤ r.2.1 := by decide +kernel
private theorem eb43_s33 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4248; r.1 = true ∧ (-1455723843042363470735195) ≤ r.2.1 := by decide +kernel
private theorem eb43_s34 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 4241 4248; r.1 = true ∧ (-570978839659114096315296) ≤ r.2.1 := by decide +kernel
private theorem eb43_s35 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4240; r.1 = true ∧ (-2112665337768227091478825) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 4240 4241 4248 (-85962655066749524428334) (-1455723843042363470735195) (-570978839659114096315296) (by decide +kernel) eb43_s32 eb43_s33 eb43_s34
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb43_s36 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4257; r.1 = true ∧ (-3004736462551968943621415) ≤ r.2.1 := by decide +kernel
private theorem eb43_s37 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4264; r.1 = true ∧ (-44085821481524392848656272) ≤ r.2.1 := by decide +kernel
private theorem eb43_s38 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 4257 4264; r.1 = true ∧ (-17430800984740148683278098) ≤ r.2.1 := by decide +kernel
private theorem eb43_s39 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4256; r.1 = true ∧ (-64521358928816510475555785) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 4256 4257 4264 (-3004736462551968943621415) (-44085821481524392848656272) (-17430800984740148683278098) (by decide +kernel) eb43_s36 eb43_s37 eb43_s38
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb43_s40 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 4240 4256; r.1 = true ∧ (-17313050586151084377107386) ≤ r.2.1 := by decide +kernel
private theorem eb43_s41 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 4239; r.1 = true ∧ (-83947074852735821944141996) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 4239 4240 4256 (-2112665337768227091478825) (-64521358928816510475555785) (-17313050586151084377107386) (by decide +kernel) eb43_s35 eb43_s39 eb43_s40
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb43_s42 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 4206 4239; r.1 = true ∧ (-459173500313986688913512) ≤ r.2.1 := by decide +kernel
private theorem eb43_s43 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 4205; r.1 = true ∧ (-84407710434495848482021178) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 4205 4206 4239 (-1462081446039848965670) (-83947074852735821944141996) (-459173500313986688913512) (by decide +kernel) eb43_s31 eb43_s41 eb43_s42
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb43_s44 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4275; r.1 = true ∧ (-60398434083350920647111850) ≤ r.2.1 := by decide +kernel
private theorem eb43_s45 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4282; r.1 = true ∧ (-45106851251900433649066952) ≤ r.2.1 := by decide +kernel
private theorem eb43_s46 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 4275 4282; r.1 = true ∧ (-79186978953696626299632106) ≤ r.2.1 := by decide +kernel
private theorem eb43_s47 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4274; r.1 = true ∧ (-184692264288947980595810908) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 4274 4275 4282 (-60398434083350920647111850) (-45106851251900433649066952) (-79186978953696626299632106) (by decide +kernel) eb43_s44 eb43_s45 eb43_s46
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb43_s48 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4291; r.1 = true ∧ (-7267194284073461306275171) ≤ r.2.1 := by decide +kernel
private theorem eb43_s49 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4298; r.1 = true ∧ (-1117909353028601547549847) ≤ r.2.1 := by decide +kernel
private theorem eb43_s50 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 4291 4298; r.1 = true ∧ (-4563658162674697247627954) ≤ r.2.1 := by decide +kernel
private theorem eb43_s51 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4290; r.1 = true ∧ (-12948761799776760101452972) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 4290 4291 4298 (-7267194284073461306275171) (-1117909353028601547549847) (-4563658162674697247627954) (by decide +kernel) eb43_s48 eb43_s49 eb43_s50
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb43_s52 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 4274 4290; r.1 = true ∧ (-71747508007908446445598762) ≤ r.2.1 := by decide +kernel
private theorem eb43_s53 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 4273; r.1 = true ∧ (-269388534096633187142862642) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 4273 4274 4290 (-184692264288947980595810908) (-12948761799776760101452972) (-71747508007908446445598762) (by decide +kernel) eb43_s47 eb43_s51 eb43_s52
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb43_s54 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4308; r.1 = true ∧ (-236323010219357556033309) ≤ r.2.1 := by decide +kernel
private theorem eb43_s55 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4315; r.1 = true ∧ (-10096506020847646342060) ≤ r.2.1 := by decide +kernel
private theorem eb43_s56 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 4308 4315; r.1 = true ∧ (-81346217464241710036514) ≤ r.2.1 := by decide +kernel
private theorem eb43_s57 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4307; r.1 = true ∧ (-327765733704446912411883) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 4307 4308 4315 (-236323010219357556033309) (-10096506020847646342060) (-81346217464241710036514) (by decide +kernel) eb43_s54 eb43_s55 eb43_s56
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb43_s58 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4323; r.1 = true ∧ (-261472882366159820943) ≤ r.2.1 := by decide +kernel
private theorem eb43_s59 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 4307 4323; r.1 = true ∧ (-14824303391702209100976) ≤ r.2.1 := by decide +kernel
private theorem eb43_s60 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 4306; r.1 = true ∧ (-342851509978515281333802) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 4306 4307 4323 (-327765733704446912411883) (-261472882366159820943) (-14824303391702209100976) (by decide +kernel) eb43_s57 eb43_s58 eb43_s59
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb43_s61 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 4273 4306; r.1 = true ∧ (-12930551224939943919597848) ≤ r.2.1 := by decide +kernel
private theorem eb43_s62 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 4272; r.1 = true ∧ (-282661936831551646343794292) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 4272 4273 4306 (-269388534096633187142862642) (-342851509978515281333802) (-12930551224939943919597848) (by decide +kernel) eb43_s53 eb43_s60 eb43_s61
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb43_s63 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 4205 4272; r.1 = true ∧ (-223441758898712987231799652) ≤ r.2.1 := by decide +kernel
private theorem eb43_s64 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 4204; r.1 = true ∧ (-590511406164760482057615122) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 4204 4205 4272 (-84407710434495848482021178) (-282661936831551646343794292) (-223441758898712987231799652) (by decide +kernel) eb43_s43 eb43_s62 eb43_s63
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb43_s65 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 4069 4204; r.1 = true ∧ (-65988822913362334124113638) ≤ r.2.1 := by decide +kernel
def energyBlock43Lo : Int := (-660701639375512528369757658)
theorem energyBlock43_ok : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 64 4068; r.1 = true ∧ energyBlock43Lo ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 63 4068 4069 4204 (-4201410297389712188028898) (-590511406164760482057615122) (-65988822913362334124113638) (by decide +kernel) eb43_s27 eb43_s64 eb43_s65
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

private theorem eb41_s0 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 3258 3527; r.1 = true ∧ (-166708925723089749210866) ≤ r.2.1 := by decide +kernel
private theorem eb41_s1 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 3393 3527; r.1 = true ∧ (-240258290391577188655121896) ≤ r.2.1 := by decide +kernel
private theorem eb41_s2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 3460 3528; r.1 = true ∧ (-312748263749760268160135002) ≤ r.2.1 := by decide +kernel
private theorem eb41_s3 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 3460 3662; r.1 = true ∧ (-710845004354234037447424662) ≤ r.2.1 := by decide +kernel
private theorem eb41_s4 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 3460 3527; r.1 = true ∧ (-1023593268103994305607559664) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 61 3460 3527 3528 3662 (-312748263749760268160135002) (-710845004354234037447424662) (by decide +kernel) eb41_s2 eb41_s3
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb41_s5 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 3392 3527; r.1 = true ∧ (-1263851558495571494262681560) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 62 3392 3527 3393 3460 (-240258290391577188655121896) (-1023593268103994305607559664) (by decide +kernel) eb41_s1 eb41_s4
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
def energyBlock41Lo : Int := (-1264018267421294584011892426)
theorem energyBlock41_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 3257 3527; r.1 = true ∧ energyBlock41Lo ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 63 3257 3527 3258 3392 (-166708925723089749210866) (-1263851558495571494262681560) (by decide +kernel) eb41_s0 eb41_s5
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

def energyBlock47Lo : Int := 613747819190899346302650334
theorem energyBlock47_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 3255 5425; r.1 = true ∧ energyBlock47Lo ≤ r.2.1 := by decide +kernel

def energyBlock58Lo : Int := 6391701504297260075336763770
theorem energyBlock58_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 4341 6510; r.1 = true ∧ energyBlock58Lo ≤ r.2.1 := by decide +kernel

def energyBlock22Lo : Int := 953096211639506050965297392
theorem energyBlock22_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 1086 3255; r.1 = true ∧ energyBlock22Lo ≤ r.2.1 := by decide +kernel

def energyBlock35Lo : Int := 3367339558970505924212657002
theorem energyBlock35_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 2171 4341; r.1 = true ∧ energyBlock35Lo ≤ r.2.1 := by decide +kernel

def energyBlock09Lo : Int := 3059254841431763075440451016
theorem energyBlock09_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 3 3255; r.1 = true ∧ energyBlock09Lo ≤ r.2.1 := by decide +kernel

def energyBlock36Lo : Int := 5606833059538709045070961072
theorem energyBlock36_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 2171 5425; r.1 = true ∧ energyBlock36Lo ≤ r.2.1 := by decide +kernel

def energyBlock37Lo : Int := 15992331379475404549284621780
theorem energyBlock37_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 2171 6510; r.1 = true ∧ energyBlock37Lo ≤ r.2.1 := by decide +kernel

def energyBlock11Lo : Int := 8056690985780528632127535246
theorem energyBlock11_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 3 5425; r.1 = true ∧ energyBlock11Lo ≤ r.2.1 := by decide +kernel

def energyBlock26Lo : Int := 15514070294330199458154775878
theorem energyBlock26_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 1086 7594; r.1 = true ∧ energyBlock26Lo ≤ r.2.1 := by decide +kernel

end Trace86.Cert

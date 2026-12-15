module

public import Trace86.Cert.Tree

@[expose] public section

namespace Trace86.Cert

open Trace86.Fmm

private theorem eb04_s0 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 820; r.1 = true ∧ (-17926918187619545582) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb04_s1 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 836; r.1 = true ∧ (-467816601164988641968) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb04_s2 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 843; r.1 = true ∧ (-25782587529863549773145) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb04_s3 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 836 843; r.1 = true ∧ (-5997601705520485011816) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb04_s4 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 835; r.1 = true ∧ (-32248005836549023426929) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 835 836 843 (-467816601164988641968) (-25782587529863549773145) (-5997601705520485011816) (by decide +kernel) eb04_s1 eb04_s2 eb04_s3
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb04_s5 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 820 835; r.1 = true ∧ (-1313960772333948421268) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb04_s6 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 819; r.1 = true ∧ (-33579893527070591393779) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 819 820 835 (-17926918187619545582) (-32248005836549023426929) (-1313960772333948421268) (by decide +kernel) eb04_s0 eb04_s4 eb04_s5
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb04_s7 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 853; r.1 = true ∧ (-413697416375831003745915) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb04_s8 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 860; r.1 = true ∧ (-9797940264906553316726978) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb04_s9 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 853 860; r.1 = true ∧ (-3309481787526385579129622) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb04_s10 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 852; r.1 = true ∧ (-13521119468808769899602515) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 852 853 860 (-413697416375831003745915) (-9797940264906553316726978) (-3309481787526385579129622) (by decide +kernel) eb04_s7 eb04_s8 eb04_s9
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb04_s11 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 869; r.1 = true ∧ (-46300378682608071752421407) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb04_s12 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 876; r.1 = true ∧ (-275532493825137704011976038) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb04_s13 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 869 876; r.1 = true ∧ (-177539581957971420479249872) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb04_s14 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 868; r.1 = true ∧ (-499372454465717196243647317) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 868 869 876 (-46300378682608071752421407) (-275532493825137704011976038) (-177539581957971420479249872) (by decide +kernel) eb04_s11 eb04_s12 eb04_s13
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb04_s15 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 852 868; r.1 = true ∧ (-125193550593570062012710394) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb04_s16 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 851; r.1 = true ∧ (-638087124528096028155960226) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 851 852 868 (-13521119468808769899602515) (-499372454465717196243647317) (-125193550593570062012710394) (by decide +kernel) eb04_s10 eb04_s14 eb04_s15
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb04_s17 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 819 851; r.1 = true ∧ (-6254396675999925648658556) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb04_s18 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 818; r.1 = true ∧ (-644375101097623024396012561) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 818 819 851 (-33579893527070591393779) (-638087124528096028155960226) (-6254396675999925648658556) (by decide +kernel) eb04_s6 eb04_s16 eb04_s17
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb04_s19 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 887; r.1 = true ∧ (-42877193216928837473557110) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb04_s20 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 894; r.1 = true ∧ (-11443862549816608714465724) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb04_s21 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 887 894; r.1 = true ∧ (-36045740380705988816060470) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb04_s22 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 886; r.1 = true ∧ (-90366796147451435004083304) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 886 887 894 (-42877193216928837473557110) (-11443862549816608714465724) (-36045740380705988816060470) (by decide +kernel) eb04_s19 eb04_s20 eb04_s21
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb04_s23 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 903; r.1 = true ∧ (-1354509522064755157528262) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb04_s24 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 910; r.1 = true ∧ (-35470342975913589388906) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb04_s25 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 903 910; r.1 = true ∧ (-366820199677569700934352) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb04_s26 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 902; r.1 = true ∧ (-1756800064718238447851520) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 902 903 910 (-1354509522064755157528262) (-35470342975913589388906) (-366820199677569700934352) (by decide +kernel) eb04_s23 eb04_s24 eb04_s25
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb04_s27 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 886 902; r.1 = true ∧ (-19779004233766831088542464) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb04_s28 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 885; r.1 = true ∧ (-111902600445936504540477288) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 885 886 902 (-90366796147451435004083304) (-1756800064718238447851520) (-19779004233766831088542464) (by decide +kernel) eb04_s22 eb04_s26 eb04_s27
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb04_s29 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 919; r.1 = true ∧ (-292105323928762213094) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb04_s30 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 935; r.1 = true ∧ (-66503765816734257184) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb04_s31 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 919 935; r.1 = true ∧ (-206252164147903593748) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb04_s32 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 918; r.1 = true ∧ (-564861253893400064026) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 918 919 935 (-292105323928762213094) (-66503765816734257184) (-206252164147903593748) (by decide +kernel) eb04_s29 eb04_s30 eb04_s31
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb04_s33 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 885 918; r.1 = true ∧ (-370832887923208492052258) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb04_s34 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 884; r.1 = true ∧ (-112273998195113606432593572) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 884 885 918 (-111902600445936504540477288) (-564861253893400064026) (-370832887923208492052258) (by decide +kernel) eb04_s28 eb04_s32 eb04_s33
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb04_s35 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 818 884; r.1 = true ∧ (-414189376341118825533688942) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb04_s36 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 817; r.1 = true ∧ (-1170838475633855456362295075) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 817 818 884 (-644375101097623024396012561) (-112273998195113606432593572) (-414189376341118825533688942) (by decide +kernel) eb04_s18 eb04_s34 eb04_s35
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb04_s37 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 955; r.1 = true ∧ (-1486436278926239458464) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb04_s38 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 962; r.1 = true ∧ (-159496726400625135731507) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb04_s39 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 955 962; r.1 = true ∧ (-25954329089611348190432) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb04_s40 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 954; r.1 = true ∧ (-186937491769162723380403) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 954 955 962 (-1486436278926239458464) (-159496726400625135731507) (-25954329089611348190432) (by decide +kernel) eb04_s37 eb04_s38 eb04_s39
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb04_s41 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 971; r.1 = true ∧ (-2106054118740878438525522) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb04_s42 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 978; r.1 = true ∧ (-12870265445290772718208810) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb04_s43 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 971 978; r.1 = true ∧ (-8603478537389924699305282) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb04_s44 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 970; r.1 = true ∧ (-23579798101421575856039614) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 970 971 978 (-2106054118740878438525522) (-12870265445290772718208810) (-8603478537389924699305282) (by decide +kernel) eb04_s41 eb04_s42 eb04_s43
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb04_s45 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 954 970; r.1 = true ∧ (-3330918657947492254667714) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb04_s46 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 953; r.1 = true ∧ (-27097654251138230834087731) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 953 954 970 (-186937491769162723380403) (-23579798101421575856039614) (-3330918657947492254667714) (by decide +kernel) eb04_s40 eb04_s44 eb04_s45
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb04_s47 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 988; r.1 = true ∧ (-149636771631007638105611132) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb04_s48 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 995; r.1 = true ∧ (-51686187893975529866493834) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb04_s49 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 988 995; r.1 = true ∧ (-139583287114102062724856450) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb04_s50 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 987; r.1 = true ∧ (-340906246639085230696961416) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 987 988 995 (-149636771631007638105611132) (-51686187893975529866493834) (-139583287114102062724856450) (by decide +kernel) eb04_s47 eb04_s48 eb04_s49
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb04_s51 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1004; r.1 = true ∧ (-5945156539540159908773834) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb04_s52 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1011; r.1 = true ∧ (-2368959785537862585315594) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb04_s53 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 1004 1011; r.1 = true ∧ (-6253709315280749007054904) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb04_s54 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1003; r.1 = true ∧ (-14567825640358771501144332) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 1003 1004 1011 (-5945156539540159908773834) (-2368959785537862585315594) (-6253709315280749007054904) (by decide +kernel) eb04_s51 eb04_s52 eb04_s53
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb04_s55 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 987 1003; r.1 = true ∧ (-108290840085622794630553376) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb04_s56 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 986; r.1 = true ∧ (-463764912365066796828659124) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 986 987 1003 (-340906246639085230696961416) (-14567825640358771501144332) (-108290840085622794630553376) (by decide +kernel) eb04_s50 eb04_s54 eb04_s55
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb04_s57 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 953 986; r.1 = true ∧ (-172211547149661073451653336) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb04_s58 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 952; r.1 = true ∧ (-663074113765866101114400191) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 952 953 986 (-27097654251138230834087731) (-463764912365066796828659124) (-172211547149661073451653336) (by decide +kernel) eb04_s46 eb04_s56 eb04_s57
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb04_s59 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1022; r.1 = true ∧ (-36052718052333570654283) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb04_s60 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1029; r.1 = true ∧ (-1825332811741540337726) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb04_s61 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 1022 1029; r.1 = true ∧ (-14030409499154582370384) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb04_s62 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1021; r.1 = true ∧ (-51908460363229693362393) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 1021 1022 1029 (-36052718052333570654283) (-1825332811741540337726) (-14030409499154582370384) (by decide +kernel) eb04_s59 eb04_s60 eb04_s61
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb04_s63 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1037; r.1 = true ∧ (-30956552003132799756) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb04_s64 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 1021 1037; r.1 = true ∧ (-2206335254217637083930) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb04_s65 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 1020; r.1 = true ∧ (-54145752169450463246079) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 1020 1021 1037 (-51908460363229693362393) (-30956552003132799756) (-2206335254217637083930) (by decide +kernel) eb04_s62 eb04_s63 eb04_s64
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb04_s66 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1054; r.1 = true ∧ (-75893337779970936351) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb04_s67 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1071; r.1 = true ∧ (-1210115813457396203843) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb04_s68 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1078; r.1 = true ∧ (-24522158296998089384187) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb04_s69 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 1071 1078; r.1 = true ∧ (-9425562462384292375588) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb04_s70 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1070; r.1 = true ∧ (-35157836572839777963618) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 1070 1071 1078 (-1210115813457396203843) (-24522158296998089384187) (-9425562462384292375588) (by decide +kernel) eb04_s67 eb04_s68 eb04_s69
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb04_s71 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 1054 1070; r.1 = true ∧ (-2816943497756887484368) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb04_s72 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 1053; r.1 = true ∧ (-38050673408376636384337) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 1053 1054 1070 (-75893337779970936351) (-35157836572839777963618) (-2816943497756887484368) (by decide +kernel) eb04_s66 eb04_s70 eb04_s71
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb04_s73 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 1020 1053; r.1 = true ∧ (-68694985133191673015418) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb04_s74 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 1019; r.1 = true ∧ (-160891410711018772645834) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 1019 1020 1053 (-54145752169450463246079) (-38050673408376636384337) (-68694985133191673015418) (by decide +kernel) eb04_s65 eb04_s72 eb04_s73
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb04_s75 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 952 1019; r.1 = true ∧ (-14571567572379558614125766) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb04_s76 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 951; r.1 = true ∧ (-677806572748956678501171791) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 951 952 1019 (-663074113765866101114400191) (-160891410711018772645834) (-14571567572379558614125766) (by decide +kernel) eb04_s58 eb04_s74 eb04_s75
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb04_s77 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 818 951; r.1 = true ∧ (-916831198482265655530892804) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb04_s78 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 884 953; r.1 = true ∧ (-86838052100884297270733206) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb04_s79 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 884 986; r.1 = true ∧ (-328820805677811387411660580) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb04_s80 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 884 952; r.1 = true ∧ (-415658857778695684682393786) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 60 884 952 953 986 (-86838052100884297270733206) (-328820805677811387411660580) (by decide +kernel) eb04_s78 eb04_s79
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb04_s81 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 884 1019; r.1 = true ∧ (-4370135175370525139360154) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb04_s82 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 884 951; r.1 = true ∧ (-420028992954066209821753940) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 61 884 951 952 1019 (-415658857778695684682393786) (-4370135175370525139360154) (by decide +kernel) eb04_s80 eb04_s81
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb04_s83 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 817 951; r.1 = true ∧ (-1336860191436331865352646744) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 62 817 951 818 884 (-916831198482265655530892804) (-420028992954066209821753940) (by decide +kernel) eb04_s77 eb04_s82
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
def energyBlock04Lo : Int := (-3185505239819144000216113610)
theorem energyBlock04_ok : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 64 816; r.1 = true ∧ energyBlock04Lo ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 63 816 817 951 (-1170838475633855456362295075) (-677806572748956678501171791) (-1336860191436331865352646744) (by decide +kernel) eb04_s36 eb04_s76 eb04_s83
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

private theorem eb51_s0 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4617; r.1 = true ∧ (-77952816209368601158736) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb51_s1 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4633; r.1 = true ∧ (-2027132152437052495969318) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb51_s2 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4640; r.1 = true ∧ (-13593078242644682419486138) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb51_s3 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 4633 4640; r.1 = true ∧ (-8312108578074834206068470) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb51_s4 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4632; r.1 = true ∧ (-23932318973156569121523926) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 4632 4633 4640 (-2027132152437052495969318) (-13593078242644682419486138) (-8312108578074834206068470) (by decide +kernel) eb51_s1 eb51_s2 eb51_s3
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb51_s5 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 4617 4632; r.1 = true ∧ (-2032647336406986991343150) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb51_s6 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 4616; r.1 = true ∧ (-26042919125772924714025812) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 4616 4617 4632 (-77952816209368601158736) (-23932318973156569121523926) (-2032647336406986991343150) (by decide +kernel) eb51_s0 eb51_s4 eb51_s5
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb51_s7 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4650; r.1 = true ∧ (-48170751293493706723995900) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb51_s8 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4657; r.1 = true ∧ (-84330360555049632769499434) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb51_s9 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 4650 4657; r.1 = true ∧ (-96218323667445224986874472) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb51_s10 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4649; r.1 = true ∧ (-228719435515988564480369806) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 4649 4650 4657 (-48170751293493706723995900) (-84330360555049632769499434) (-96218323667445224986874472) (by decide +kernel) eb51_s7 eb51_s8 eb51_s9
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb51_s11 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4666; r.1 = true ∧ (-62188142080213299641517816) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb51_s12 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4673; r.1 = true ∧ (-8719173033711527225532629) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb51_s13 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 4666 4673; r.1 = true ∧ (-35400415706618566102587456) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb51_s14 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4665; r.1 = true ∧ (-106307730820543392969637901) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 4665 4666 4673 (-62188142080213299641517816) (-8719173033711527225532629) (-35400415706618566102587456) (by decide +kernel) eb51_s11 eb51_s12 eb51_s13
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb51_s15 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 4649 4665; r.1 = true ∧ (-227591642216882237780427524) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb51_s16 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 4648; r.1 = true ∧ (-562618808553414195230435231) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 4648 4649 4665 (-228719435515988564480369806) (-106307730820543392969637901) (-227591642216882237780427524) (by decide +kernel) eb51_s10 eb51_s14 eb51_s15
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb51_s17 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 4616 4648; r.1 = true ∧ (-169619775512392599674828826) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb51_s18 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 4615; r.1 = true ∧ (-758281503191579719619289869) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 4615 4616 4648 (-26042919125772924714025812) (-562618808553414195230435231) (-169619775512392599674828826) (by decide +kernel) eb51_s6 eb51_s16 eb51_s17
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb51_s19 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4684; r.1 = true ∧ (-1067493044280997009986580) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb51_s20 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4691; r.1 = true ∧ (-89188712632798062342108) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb51_s21 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 4684 4691; r.1 = true ∧ (-504360626817173715912336) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb51_s22 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4683; r.1 = true ∧ (-1661042383730968788241024) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 4683 4684 4691 (-1067493044280997009986580) (-89188712632798062342108) (-504360626817173715912336) (by decide +kernel) eb51_s19 eb51_s20 eb51_s21
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb51_s23 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4699; r.1 = true ∧ (-4174598173847690973524) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb51_s24 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 4683 4699; r.1 = true ∧ (-129487463748004486561846) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb51_s25 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 4682; r.1 = true ∧ (-1794704445652820965776394) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 4682 4683 4699 (-1661042383730968788241024) (-4174598173847690973524) (-129487463748004486561846) (by decide +kernel) eb51_s22 eb51_s23 eb51_s24
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb51_s26 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4716; r.1 = true ∧ (-22953366964498170613) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb51_s27 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4732; r.1 = true ∧ (-5416388122175256527995) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb51_s28 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 4716 4732; r.1 = true ∧ (-541094420088778238102) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb51_s29 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 4715; r.1 = true ∧ (-5980435909228532936710) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 4715 4716 4732 (-22953366964498170613) (-5416388122175256527995) (-541094420088778238102) (by decide +kernel) eb51_s26 eb51_s27 eb51_s28
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb51_s30 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 4682 4715; r.1 = true ∧ (-149975304733934521312154) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb51_s31 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 4681; r.1 = true ∧ (-1950660186295984020025258) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 4681 4682 4715 (-1794704445652820965776394) (-5980435909228532936710) (-149975304733934521312154) (by decide +kernel) eb51_s25 eb51_s29 eb51_s30
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb51_s32 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 4615 4681; r.1 = true ∧ (-50156618254710854595882126) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb51_s33 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 4614; r.1 = true ∧ (-810388781632586558235197253) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 4614 4615 4681 (-758281503191579719619289869) (-1950660186295984020025258) (-50156618254710854595882126) (by decide +kernel) eb51_s18 eb51_s31 eb51_s32
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb51_s34 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4752; r.1 = true ∧ (-50871682905642429344690) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb51_s35 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4759; r.1 = true ∧ (-1245922724576834639747920) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb51_s36 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 4752 4759; r.1 = true ∧ (-406252538106048837939232) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb51_s37 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4751; r.1 = true ∧ (-1703046945588525907031842) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 4751 4752 4759 (-50871682905642429344690) (-1245922724576834639747920) (-406252538106048837939232) (by decide +kernel) eb51_s34 eb51_s35 eb51_s36
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb51_s38 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4768; r.1 = true ∧ (-515797937646713700002880) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb51_s39 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4775; r.1 = true ∧ (-8813309346065673021977) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb51_s40 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 4768 4775; r.1 = true ∧ (-107723598142762269904268) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb51_s41 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4767; r.1 = true ∧ (-632334845135541642929125) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 4767 4768 4775 (-515797937646713700002880) (-8813309346065673021977) (-107723598142762269904268) (by decide +kernel) eb51_s38 eb51_s39 eb51_s40
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb51_s42 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 4751 4767; r.1 = true ∧ (-1687774505550045264722884) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb51_s43 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 4750; r.1 = true ∧ (-4023156296274112814683851) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 4750 4751 4767 (-1703046945588525907031842) (-632334845135541642929125) (-1687774505550045264722884) (by decide +kernel) eb51_s37 eb51_s41 eb51_s42
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb51_s44 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4784; r.1 = true ∧ (-313569924803663915391) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb51_s45 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4800; r.1 = true ∧ (-10427980683953331626) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb51_s46 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 4784 4800; r.1 = true ∧ (-91737437090149509280) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb51_s47 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 4783; r.1 = true ∧ (-415735342577766756297) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 4783 4784 4800 (-313569924803663915391) (-10427980683953331626) (-91737437090149509280) (by decide +kernel) eb51_s44 eb51_s45 eb51_s46
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb51_s48 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 4750 4783; r.1 = true ∧ (-61060787615755703837922) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb51_s49 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 4749; r.1 = true ∧ (-4084632819232446285278070) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 4749 4750 4783 (-4023156296274112814683851) (-415735342577766756297) (-61060787615755703837922) (by decide +kernel) eb51_s43 eb51_s47 eb51_s48
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb51_s50 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4818; r.1 = true ∧ (-10506875872380435972) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb51_s51 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4834; r.1 = true ∧ (-318743215700497072675) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb51_s52 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 4818 4834; r.1 = true ∧ (-86310577940364161570) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb51_s53 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 4817; r.1 = true ∧ (-415560669513241670217) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 4817 4818 4834 (-10506875872380435972) (-318743215700497072675) (-86310577940364161570) (by decide +kernel) eb51_s50 eb51_s51 eb51_s52
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb51_s54 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4852; r.1 = true ∧ (-34925027646176477855665) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb51_s55 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4859; r.1 = true ∧ (-1460020775725422558584351) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb51_s56 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 4852 4859; r.1 = true ∧ (-358292557356846575143090) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb51_s57 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4851; r.1 = true ∧ (-1853238360728445611583106) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 4851 4852 4859 (-34925027646176477855665) (-1460020775725422558584351) (-358292557356846575143090) (by decide +kernel) eb51_s54 eb51_s55 eb51_s56
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb51_s58 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4868; r.1 = true ∧ (-4469571670090523996719596) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb51_s59 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4875; r.1 = true ∧ (-17368061555599015945301494) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb51_s60 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 4868 4875; r.1 = true ∧ (-13782961825113533051970380) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb51_s61 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4867; r.1 = true ∧ (-35620595050803072993991470) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 4867 4868 4875 (-4469571670090523996719596) (-17368061555599015945301494) (-13782961825113533051970380) (by decide +kernel) eb51_s58 eb51_s59 eb51_s60
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb51_s62 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 4851 4867; r.1 = true ∧ (-12383990741530698401642020) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb51_s63 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 4850; r.1 = true ∧ (-49857824153062217007216596) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 4850 4851 4867 (-1853238360728445611583106) (-35620595050803072993991470) (-12383990741530698401642020) (by decide +kernel) eb51_s57 eb51_s61 eb51_s62
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb51_s64 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 4817 4850; r.1 = true ∧ (-198200671307657651804700) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb51_s65 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 4816; r.1 = true ∧ (-50056440385039387900691513) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 4816 4817 4850 (-415560669513241670217) (-49857824153062217007216596) (-198200671307657651804700) (by decide +kernel) eb51_s53 eb51_s63 eb51_s64
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb51_s66 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 4749 4816; r.1 = true ∧ (-14958743005541957800491712) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb51_s67 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 4748; r.1 = true ∧ (-69099816209813791986461295) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 4748 4749 4816 (-4084632819232446285278070) (-50056440385039387900691513) (-14958743005541957800491712) (by decide +kernel) eb51_s49 eb51_s65 eb51_s66
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb51_s68 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 4615 4748; r.1 = true ∧ (-273795124679078848072653896) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb51_s69 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 4681 4748; r.1 = true ∧ (-13829199315946296633158188) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb51_s70 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 4614 4748; r.1 = true ∧ (-287624323995025144705812084) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 62 4614 4748 4615 4681 (-273795124679078848072653896) (-13829199315946296633158188) (by decide +kernel) eb51_s68 eb51_s69
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
def energyBlock51Lo : Int := (-1167112921837425494927470632)
theorem energyBlock51_ok : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 64 4613; r.1 = true ∧ energyBlock51Lo ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 63 4613 4614 4748 (-810388781632586558235197253) (-69099816209813791986461295) (-287624323995025144705812084) (by decide +kernel) eb51_s33 eb51_s67 eb51_s70
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

private theorem eb67_s0 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 5426 6511; r.1 = true ∧ (-39049876149829361374636230) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb67_s1 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 5968 6513; r.1 = true ∧ (-715851396499841977468389338) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb67_s2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 56 6239 6515; r.1 = true ∧ (-225934722647449443239369418) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb67_s3 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 56 6374 6515; r.1 = true ∧ (-18773665960748440172611902) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb67_s4 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 57 6238 6515; r.1 = true ∧ (-244708388608197883411981320) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 56 6238 6515 6239 6374 (-225934722647449443239369418) (-18773665960748440172611902) (by decide +kernel) eb67_s2 eb67_s3
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb67_s5 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 57 6238 6547; r.1 = true ∧ (-365650478954963529967823536) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb67_s6 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 58 6238 6514; r.1 = true ∧ (-610358867563161413379804856) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 57 6238 6514 6515 6547 (-244708388608197883411981320) (-365650478954963529967823536) (by decide +kernel) eb67_s4 eb67_s5
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb67_s7 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 58 6238 6580; r.1 = true ∧ (-230321008631304314515973758) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb67_s8 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 6238 6513; r.1 = true ∧ (-840679876194465727895778614) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 58 6238 6513 6514 6580 (-610358867563161413379804856) (-230321008631304314515973758) (by decide +kernel) eb67_s6 eb67_s7
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb67_s9 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 5967 6513; r.1 = true ∧ (-1556531272694307705364167952) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 59 5967 6513 5968 6238 (-715851396499841977468389338) (-840679876194465727895778614) (by decide +kernel) eb67_s1 eb67_s8
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb67_s10 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 5967 6647; r.1 = true ∧ (-165017435953249096216924646) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb67_s11 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 5967 6512; r.1 = true ∧ (-1721548708647556801581092598) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 60 5967 6512 6513 6647 (-1556531272694307705364167952) (-165017435953249096216924646) (by decide +kernel) eb67_s9 eb67_s10
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb67_s12 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 5967 6782; r.1 = true ∧ (-665811260229229206267250904) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb67_s13 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 5967 6511; r.1 = true ∧ (-2387359968876786007848343502) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 61 5967 6511 6512 6782 (-1721548708647556801581092598) (-665811260229229206267250904) (by decide +kernel) eb67_s11 eb67_s12
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb67_s14 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 5425 6511; r.1 = true ∧ (-2426409845026615369222979732) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 62 5425 6511 5426 5967 (-39049876149829361374636230) (-2387359968876786007848343502) (by decide +kernel) eb67_s0 eb67_s13
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb67_s15 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 5425 7052; r.1 = true ∧ 656291379022094282492688550 ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
def energyBlock67Lo : Int := (-1770118466004521086730291182)
theorem energyBlock67_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 5425 6510; r.1 = true ∧ energyBlock67Lo ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 63 5425 6510 6511 7052 (-2426409845026615369222979732) 656291379022094282492688550 (by decide +kernel) eb67_s14 eb67_s15
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

private theorem eb65_s0 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 5969 6238; r.1 = true ∧ (-106965208014711493916736904) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb65_s1 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 6104 6238; r.1 = true ∧ (-394013219304927681950383582) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb65_s2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 6171 6238; r.1 = true ∧ (-15839697776145880074613076) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb65_s3 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 6103 6238; r.1 = true ∧ (-409852917081073562024996658) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 62 6103 6238 6104 6171 (-394013219304927681950383582) (-15839697776145880074613076) (by decide +kernel) eb65_s1 eb65_s2
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
def energyBlock65Lo : Int := (-516818125095785055941733562)
theorem energyBlock65_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 5968 6238; r.1 = true ∧ energyBlock65Lo ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 63 5968 6238 5969 6103 (-106965208014711493916736904) (-409852917081073562024996658) (by decide +kernel) eb65_s0 eb65_s3
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

end Trace86.Cert

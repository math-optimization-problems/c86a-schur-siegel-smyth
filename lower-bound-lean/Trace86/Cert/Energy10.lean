module

public import Trace86.Cert.Tree

@[expose] public section

namespace Trace86.Cert

open Trace86.Fmm

private theorem eb04_s0 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 820; r.1 = true ∧ (-17926918182457178078) ≤ r.2.1 := by decide +kernel
private theorem eb04_s1 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 836; r.1 = true ∧ (-467816601141549567534) ≤ r.2.1 := by decide +kernel
private theorem eb04_s2 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 843; r.1 = true ∧ (-25782587529516119856499) ≤ r.2.1 := by decide +kernel
private theorem eb04_s3 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 836 843; r.1 = true ∧ (-5997601704737906577866) ≤ r.2.1 := by decide +kernel
private theorem eb04_s4 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 835; r.1 = true ∧ (-32248005835395576001899) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 835 836 843 (-467816601141549567534) (-25782587529516119856499) (-5997601704737906577866) (by decide +kernel) eb04_s1 eb04_s2 eb04_s3
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb04_s5 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 820 835; r.1 = true ∧ (-1313960771764423651812) ≤ r.2.1 := by decide +kernel
private theorem eb04_s6 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 819; r.1 = true ∧ (-33579893525342456831789) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 819 820 835 (-17926918182457178078) (-32248005835395576001899) (-1313960771764423651812) (by decide +kernel) eb04_s0 eb04_s4 eb04_s5
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb04_s7 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 853; r.1 = true ∧ (-413697416375676934814857) ≤ r.2.1 := by decide +kernel
private theorem eb04_s8 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 860; r.1 = true ∧ (-9797940264906208036384298) ≤ r.2.1 := by decide +kernel
private theorem eb04_s9 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 853 860; r.1 = true ∧ (-3309481787525289623515100) ≤ r.2.1 := by decide +kernel
private theorem eb04_s10 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 852; r.1 = true ∧ (-13521119468807174594714255) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 852 853 860 (-413697416375676934814857) (-9797940264906208036384298) (-3309481787525289623515100) (by decide +kernel) eb04_s7 eb04_s8 eb04_s9
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb04_s11 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 869; r.1 = true ∧ (-46300378682607956459644747) ≤ r.2.1 := by decide +kernel
private theorem eb04_s12 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 876; r.1 = true ∧ (-275532493825137550353435126) ≤ r.2.1 := by decide +kernel
private theorem eb04_s13 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 869 876; r.1 = true ∧ (-177539581957970596229967080) ≤ r.2.1 := by decide +kernel
private theorem eb04_s14 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 868; r.1 = true ∧ (-499372454465716103043046953) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 868 869 876 (-46300378682607956459644747) (-275532493825137550353435126) (-177539581957970596229967080) (by decide +kernel) eb04_s11 eb04_s12 eb04_s13
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb04_s15 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 852 868; r.1 = true ∧ (-125193550593566060123403930) ≤ r.2.1 := by decide +kernel
private theorem eb04_s16 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 851; r.1 = true ∧ (-638087124528089337761165138) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 851 852 868 (-13521119468807174594714255) (-499372454465716103043046953) (-125193550593566060123403930) (by decide +kernel) eb04_s10 eb04_s14 eb04_s15
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb04_s17 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 819 851; r.1 = true ∧ (-6254396675989337238825964) ≤ r.2.1 := by decide +kernel
private theorem eb04_s18 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 818; r.1 = true ∧ (-644375101097604017456822891) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 818 819 851 (-33579893525342456831789) (-638087124528089337761165138) (-6254396675989337238825964) (by decide +kernel) eb04_s6 eb04_s16 eb04_s17
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb04_s19 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 887; r.1 = true ∧ (-42877193216928607428403660) ≤ r.2.1 := by decide +kernel
private theorem eb04_s20 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 894; r.1 = true ∧ (-11443862549816413242303106) ≤ r.2.1 := by decide +kernel
private theorem eb04_s21 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 887 894; r.1 = true ∧ (-36045740380704903985937734) ≤ r.2.1 := by decide +kernel
private theorem eb04_s22 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 886; r.1 = true ∧ (-90366796147449924656644500) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 886 887 894 (-42877193216928607428403660) (-11443862549816413242303106) (-36045740380704903985937734) (by decide +kernel) eb04_s19 eb04_s20 eb04_s21
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb04_s23 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 903; r.1 = true ∧ (-1354509522064601350910534) ≤ r.2.1 := by decide +kernel
private theorem eb04_s24 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 910; r.1 = true ∧ (-35470342975842992528680) ≤ r.2.1 := by decide +kernel
private theorem eb04_s25 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 903 910; r.1 = true ∧ (-366820199676755343749592) ≤ r.2.1 := by decide +kernel
private theorem eb04_s26 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 902; r.1 = true ∧ (-1756800064717199687188806) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 902 903 910 (-1354509522064601350910534) (-35470342975842992528680) (-366820199676755343749592) (by decide +kernel) eb04_s23 eb04_s24 eb04_s25
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb04_s27 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 886 902; r.1 = true ∧ (-19779004233763881717267874) ≤ r.2.1 := by decide +kernel
private theorem eb04_s28 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 885; r.1 = true ∧ (-111902600445931006061101180) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 885 886 902 (-90366796147449924656644500) (-1756800064717199687188806) (-19779004233763881717267874) (by decide +kernel) eb04_s22 eb04_s26 eb04_s27
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb04_s29 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 919; r.1 = true ∧ (-292105323847981754190) ≤ r.2.1 := by decide +kernel
private theorem eb04_s30 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 935; r.1 = true ∧ (-66503765250068169876) ≤ r.2.1 := by decide +kernel
private theorem eb04_s31 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 919 935; r.1 = true ∧ (-206252164127283881118) ≤ r.2.1 := by decide +kernel
private theorem eb04_s32 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 918; r.1 = true ∧ (-564861253225333805184) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 918 919 935 (-292105323847981754190) (-66503765250068169876) (-206252164127283881118) (by decide +kernel) eb04_s29 eb04_s30 eb04_s31
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb04_s33 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 885 918; r.1 = true ∧ (-370832887918091153045338) ≤ r.2.1 := by decide +kernel
private theorem eb04_s34 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 884; r.1 = true ∧ (-112273998195102322547951702) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 884 885 918 (-111902600445931006061101180) (-564861253225333805184) (-370832887918091153045338) (by decide +kernel) eb04_s28 eb04_s32 eb04_s33
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb04_s35 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 818 884; r.1 = true ∧ (-414189376341109180274268300) ≤ r.2.1 := by decide +kernel
private theorem eb04_s36 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 817; r.1 = true ∧ (-1170838475633815520279042893) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 817 818 884 (-644375101097604017456822891) (-112273998195102322547951702) (-414189376341109180274268300) (by decide +kernel) eb04_s18 eb04_s34 eb04_s35
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb04_s37 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 955; r.1 = true ∧ (-1486436278768095700812) ≤ r.2.1 := by decide +kernel
private theorem eb04_s38 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 962; r.1 = true ∧ (-159496726400164011010753) ≤ r.2.1 := by decide +kernel
private theorem eb04_s39 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 955 962; r.1 = true ∧ (-25954329088630124075128) ≤ r.2.1 := by decide +kernel
private theorem eb04_s40 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 954; r.1 = true ∧ (-186937491767562230786693) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 954 955 962 (-1486436278768095700812) (-159496726400164011010753) (-25954329088630124075128) (by decide +kernel) eb04_s37 eb04_s38 eb04_s39
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb04_s41 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 971; r.1 = true ∧ (-2106054118740762977424360) ≤ r.2.1 := by decide +kernel
private theorem eb04_s42 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 978; r.1 = true ∧ (-12870265445290542687971932) ≤ r.2.1 := by decide +kernel
private theorem eb04_s43 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 971 978; r.1 = true ∧ (-8603478537388957084674162) ≤ r.2.1 := by decide +kernel
private theorem eb04_s44 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 970; r.1 = true ∧ (-23579798101420262750070454) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 970 971 978 (-2106054118740762977424360) (-12870265445290542687971932) (-8603478537388957084674162) (by decide +kernel) eb04_s41 eb04_s42 eb04_s43
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb04_s45 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 954 970; r.1 = true ∧ (-3330918657945193871654354) ≤ r.2.1 := by decide +kernel
private theorem eb04_s46 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 953; r.1 = true ∧ (-27097654251133018852511501) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 953 954 970 (-186937491767562230786693) (-23579798101420262750070454) (-3330918657945193871654354) (by decide +kernel) eb04_s40 eb04_s44 eb04_s45
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb04_s47 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 988; r.1 = true ∧ (-149636771631007484505904566) ≤ r.2.1 := by decide +kernel
private theorem eb04_s48 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 995; r.1 = true ∧ (-51686187893975261490278062) ≤ r.2.1 := by decide +kernel
private theorem eb04_s49 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 988 995; r.1 = true ∧ (-139583287114100977640165188) ≤ r.2.1 := by decide +kernel
private theorem eb04_s50 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 987; r.1 = true ∧ (-340906246639083723636347816) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 987 988 995 (-149636771631007484505904566) (-51686187893975261490278062) (-139583287114100977640165188) (by decide +kernel) eb04_s47 eb04_s48 eb04_s49
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb04_s51 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1004; r.1 = true ∧ (-5945156539540044669990858) ≤ r.2.1 := by decide +kernel
private theorem eb04_s52 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1011; r.1 = true ∧ (-2368959785537701226182656) ≤ r.2.1 := by decide +kernel
private theorem eb04_s53 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 1004 1011; r.1 = true ∧ (-6253709315279817294634672) ≤ r.2.1 := by decide +kernel
private theorem eb04_s54 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1003; r.1 = true ∧ (-14567825640357563190808186) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 1003 1004 1011 (-5945156539540044669990858) (-2368959785537701226182656) (-6253709315279817294634672) (by decide +kernel) eb04_s51 eb04_s52 eb04_s53
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb04_s55 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 987 1003; r.1 = true ∧ (-108290840085618776967991980) ≤ r.2.1 := by decide +kernel
private theorem eb04_s56 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 986; r.1 = true ∧ (-463764912365060063795147982) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 986 987 1003 (-340906246639083723636347816) (-14567825640357563190808186) (-108290840085618776967991980) (by decide +kernel) eb04_s50 eb04_s54 eb04_s55
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb04_s57 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 953 986; r.1 = true ∧ (-172211547149655777501690696) ≤ r.2.1 := by decide +kernel
private theorem eb04_s58 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 952; r.1 = true ∧ (-663074113765848860149350179) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 952 953 986 (-27097654251133018852511501) (-463764912365060063795147982) (-172211547149655777501690696) (by decide +kernel) eb04_s46 eb04_s56 eb04_s57
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb04_s59 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1022; r.1 = true ∧ (-36052718052217926642019) ≤ r.2.1 := by decide +kernel
private theorem eb04_s60 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1029; r.1 = true ∧ (-1825332811646786919738) ≤ r.2.1 := by decide +kernel
private theorem eb04_s61 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 1022 1029; r.1 = true ∧ (-14030409498549382318412) ≤ r.2.1 := by decide +kernel
private theorem eb04_s62 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1021; r.1 = true ∧ (-51908460362414095880169) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 1021 1022 1029 (-36052718052217926642019) (-1825332811646786919738) (-14030409498549382318412) (by decide +kernel) eb04_s59 eb04_s60 eb04_s61
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb04_s63 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1037; r.1 = true ∧ (-30956551965537776256) ≤ r.2.1 := by decide +kernel
private theorem eb04_s64 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 1021 1037; r.1 = true ∧ (-2206335253979698744168) ≤ r.2.1 := by decide +kernel
private theorem eb04_s65 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 1020; r.1 = true ∧ (-54145752168359332400593) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 1020 1021 1037 (-51908460362414095880169) (-30956551965537776256) (-2206335253979698744168) (by decide +kernel) eb04_s62 eb04_s63 eb04_s64
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb04_s66 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1054; r.1 = true ∧ (-75893337703000422135) ≤ r.2.1 := by decide +kernel
private theorem eb04_s67 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1071; r.1 = true ∧ (-1210115813300026601349) ≤ r.2.1 := by decide +kernel
private theorem eb04_s68 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1078; r.1 = true ∧ (-24522158296614030662131) ≤ r.2.1 := by decide +kernel
private theorem eb04_s69 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 1071 1078; r.1 = true ∧ (-9425562461924587140906) ≤ r.2.1 := by decide +kernel
private theorem eb04_s70 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1070; r.1 = true ∧ (-35157836571838644404386) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 1070 1071 1078 (-1210115813300026601349) (-24522158296614030662131) (-9425562461924587140906) (by decide +kernel) eb04_s67 eb04_s68 eb04_s69
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb04_s71 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 1054 1070; r.1 = true ∧ (-2816943496804920441458) ≤ r.2.1 := by decide +kernel
private theorem eb04_s72 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 1053; r.1 = true ∧ (-38050673406346565267979) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 1053 1054 1070 (-75893337703000422135) (-35157836571838644404386) (-2816943496804920441458) (by decide +kernel) eb04_s66 eb04_s70 eb04_s71
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb04_s73 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 1020 1053; r.1 = true ∧ (-68694985131049779702044) ≤ r.2.1 := by decide +kernel
private theorem eb04_s74 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 1019; r.1 = true ∧ (-160891410705755677370616) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 1019 1020 1053 (-54145752168359332400593) (-38050673406346565267979) (-68694985131049779702044) (by decide +kernel) eb04_s65 eb04_s72 eb04_s73
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb04_s75 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 952 1019; r.1 = true ∧ (-14571567572361464045051926) ≤ r.2.1 := by decide +kernel
private theorem eb04_s76 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 951; r.1 = true ∧ (-677806572748916079871772721) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 951 952 1019 (-663074113765848860149350179) (-160891410705755677370616) (-14571567572361464045051926) (by decide +kernel) eb04_s58 eb04_s74 eb04_s75
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb04_s77 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 818 951; r.1 = true ∧ (-916831198482249004268139744) ≤ r.2.1 := by decide +kernel
private theorem eb04_s78 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 884 953; r.1 = true ∧ (-86838052100866036331946822) ≤ r.2.1 := by decide +kernel
private theorem eb04_s79 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 884 986; r.1 = true ∧ (-328820805677801091025424028) ≤ r.2.1 := by decide +kernel
private theorem eb04_s80 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 884 952; r.1 = true ∧ (-415658857778667127357370850) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 60 884 952 953 986 (-86838052100866036331946822) (-328820805677801091025424028) (by decide +kernel) eb04_s78 eb04_s79
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb04_s81 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 884 1019; r.1 = true ∧ (-4370135175370055263533748) ≤ r.2.1 := by decide +kernel
private theorem eb04_s82 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 884 951; r.1 = true ∧ (-420028992954037182620904598) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 61 884 951 952 1019 (-415658857778667127357370850) (-4370135175370055263533748) (by decide +kernel) eb04_s80 eb04_s81
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb04_s83 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 817 951; r.1 = true ∧ (-1336860191436286186889044342) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 62 817 951 818 884 (-916831198482249004268139744) (-420028992954037182620904598) (by decide +kernel) eb04_s77 eb04_s82
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
def energyBlock04Lo : Int := (-3185505239819017787039859956)
theorem energyBlock04_ok : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 64 816; r.1 = true ∧ energyBlock04Lo ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 63 816 817 951 (-1170838475633815520279042893) (-677806572748916079871772721) (-1336860191436286186889044342) (by decide +kernel) eb04_s36 eb04_s76 eb04_s83
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

private theorem eb51_s0 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4617; r.1 = true ∧ (-77952816208642706667006) ≤ r.2.1 := by decide +kernel
private theorem eb51_s1 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4633; r.1 = true ∧ (-2027132152436898695567332) ≤ r.2.1 := by decide +kernel
private theorem eb51_s2 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4640; r.1 = true ∧ (-13593078242644528840128982) ≤ r.2.1 := by decide +kernel
private theorem eb51_s3 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 4633 4640; r.1 = true ∧ (-8312108578073783242127938) ≤ r.2.1 := by decide +kernel
private theorem eb51_s4 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4632; r.1 = true ∧ (-23932318973155210777824252) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 4632 4633 4640 (-2027132152436898695567332) (-13593078242644528840128982) (-8312108578073783242127938) (by decide +kernel) eb51_s1 eb51_s2 eb51_s3
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb51_s5 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 4617 4632; r.1 = true ∧ (-2032647336404638796356274) ≤ r.2.1 := by decide +kernel
private theorem eb51_s6 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 4616; r.1 = true ∧ (-26042919125768492280847532) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 4616 4617 4632 (-77952816208642706667006) (-23932318973155210777824252) (-2032647336404638796356274) (by decide +kernel) eb51_s0 eb51_s4 eb51_s5
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb51_s7 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4650; r.1 = true ∧ (-48170751293493553363060212) ≤ r.2.1 := by decide +kernel
private theorem eb51_s8 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4657; r.1 = true ∧ (-84330360555049402723527278) ≤ r.2.1 := by decide +kernel
private theorem eb51_s9 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 4650 4657; r.1 = true ∧ (-96218323667444112712495020) ≤ r.2.1 := by decide +kernel
private theorem eb51_s10 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4649; r.1 = true ∧ (-228719435515987068799082510) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 4649 4650 4657 (-48170751293493553363060212) (-84330360555049402723527278) (-96218323667444112712495020) (by decide +kernel) eb51_s7 eb51_s8 eb51_s9
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb51_s11 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4666; r.1 = true ∧ (-62188142080213146275778572) ≤ r.2.1 := by decide +kernel
private theorem eb51_s12 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4673; r.1 = true ∧ (-8719173033711331753512139) ≤ r.2.1 := by decide +kernel
private theorem eb51_s13 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 4666 4673; r.1 = true ∧ (-35400415706617404564966866) ≤ r.2.1 := by decide +kernel
private theorem eb51_s14 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4665; r.1 = true ∧ (-106307730820541882594257577) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 4665 4666 4673 (-62188142080213146275778572) (-8719173033711331753512139) (-35400415706617404564966866) (by decide +kernel) eb51_s11 eb51_s12 eb51_s13
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb51_s15 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 4649 4665; r.1 = true ∧ (-227591642216878723249365242) ≤ r.2.1 := by decide +kernel
private theorem eb51_s16 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 4648; r.1 = true ∧ (-562618808553407674642705329) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 4648 4649 4665 (-228719435515987068799082510) (-106307730820541882594257577) (-227591642216878723249365242) (by decide +kernel) eb51_s10 eb51_s14 eb51_s15
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb51_s17 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 4616 4648; r.1 = true ∧ (-169619775512384517554256676) ≤ r.2.1 := by decide +kernel
private theorem eb51_s18 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 4615; r.1 = true ∧ (-758281503191560684477809537) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 4615 4616 4648 (-26042919125768492280847532) (-562618808553407674642705329) (-169619775512384517554256676) (by decide +kernel) eb51_s6 eb51_s16 eb51_s17
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb51_s19 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4684; r.1 = true ∧ (-1067493044280843206396856) ≤ r.2.1 := by decide +kernel
private theorem eb51_s20 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4691; r.1 = true ∧ (-89188712632442121156480) ≤ r.2.1 := by decide +kernel
private theorem eb51_s21 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 4684 4691; r.1 = true ∧ (-504360626816501378824670) ≤ r.2.1 := by decide +kernel
private theorem eb51_s22 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4683; r.1 = true ∧ (-1661042383729786706378006) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 4683 4684 4691 (-1067493044280843206396856) (-89188712632442121156480) (-504360626816501378824670) (by decide +kernel) eb51_s19 eb51_s20 eb51_s21
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb51_s23 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4699; r.1 = true ∧ (-4174598172931468668164) ≤ r.2.1 := by decide +kernel
private theorem eb51_s24 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 4683 4699; r.1 = true ∧ (-129487463745511372023914) ≤ r.2.1 := by decide +kernel
private theorem eb51_s25 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 4682; r.1 = true ∧ (-1794704445648229547070084) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 4682 4683 4699 (-1661042383729786706378006) (-4174598172931468668164) (-129487463745511372023914) (by decide +kernel) eb51_s22 eb51_s23 eb51_s24
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb51_s26 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4716; r.1 = true ∧ (-22953366936760138519) ≤ r.2.1 := by decide +kernel
private theorem eb51_s27 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4732; r.1 = true ∧ (-5416388121450757601235) ≤ r.2.1 := by decide +kernel
private theorem eb51_s28 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 4716 4732; r.1 = true ∧ (-541094419489327969196) ≤ r.2.1 := by decide +kernel
private theorem eb51_s29 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 4715; r.1 = true ∧ (-5980435907876845708950) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 4715 4716 4732 (-22953366936760138519) (-5416388121450757601235) (-541094419489327969196) (by decide +kernel) eb51_s26 eb51_s27 eb51_s28
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb51_s30 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 4682 4715; r.1 = true ∧ (-149975304727314275211528) ≤ r.2.1 := by decide +kernel
private theorem eb51_s31 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 4681; r.1 = true ∧ (-1950660186283420667990562) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 4681 4682 4715 (-1794704445648229547070084) (-5980435907876845708950) (-149975304727314275211528) (by decide +kernel) eb51_s25 eb51_s29 eb51_s30
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb51_s32 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 4615 4681; r.1 = true ∧ (-50156618254695714089648052) ≤ r.2.1 := by decide +kernel
private theorem eb51_s33 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 4614; r.1 = true ∧ (-810388781632539819235448151) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 4614 4615 4681 (-758281503191560684477809537) (-1950660186283420667990562) (-50156618254695714089648052) (by decide +kernel) eb51_s18 eb51_s31 eb51_s32
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb51_s34 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4752; r.1 = true ∧ (-50871682905366723441148) ≤ r.2.1 := by decide +kernel
private theorem eb51_s35 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4759; r.1 = true ∧ (-1245922724576673282333176) ≤ r.2.1 := by decide +kernel
private theorem eb51_s36 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 4752 4759; r.1 = true ∧ (-406252538105415067811486) ≤ r.2.1 := by decide +kernel
private theorem eb51_s37 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4751; r.1 = true ∧ (-1703046945587455073585810) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 4751 4752 4759 (-50871682905366723441148) (-1245922724576673282333176) (-406252538105415067811486) (by decide +kernel) eb51_s34 eb51_s35 eb51_s36
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb51_s38 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4768; r.1 = true ∧ (-515797937646552564324840) ≤ r.2.1 := by decide +kernel
private theorem eb51_s39 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4775; r.1 = true ∧ (-8813309345865756936921) ≤ r.2.1 := by decide +kernel
private theorem eb51_s40 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 4768 4775; r.1 = true ∧ (-107723598141708417794484) ≤ r.2.1 := by decide +kernel
private theorem eb51_s41 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4767; r.1 = true ∧ (-632334845134126739056245) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 4767 4768 4775 (-515797937646552564324840) (-8813309345865756936921) (-107723598141708417794484) (by decide +kernel) eb51_s38 eb51_s39 eb51_s40
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb51_s42 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 4751 4767; r.1 = true ∧ (-1687774505547958503397166) ≤ r.2.1 := by decide +kernel
private theorem eb51_s43 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 4750; r.1 = true ∧ (-4023156296269540316039221) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 4750 4751 4767 (-1703046945587455073585810) (-632334845134126739056245) (-1687774505547958503397166) (by decide +kernel) eb51_s37 eb51_s41 eb51_s42
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb51_s44 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4784; r.1 = true ∧ (-313569924351187498827) ≤ r.2.1 := by decide +kernel
private theorem eb51_s45 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4800; r.1 = true ∧ (-10427980675750685024) ≤ r.2.1 := by decide +kernel
private theorem eb51_s46 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 4784 4800; r.1 = true ∧ (-91737436928494153608) ≤ r.2.1 := by decide +kernel
private theorem eb51_s47 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 4783; r.1 = true ∧ (-415735341955432337459) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 4783 4784 4800 (-313569924351187498827) (-10427980675750685024) (-91737436928494153608) (by decide +kernel) eb51_s44 eb51_s45 eb51_s46
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb51_s48 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 4750 4783; r.1 = true ∧ (-61060787609886051546128) ≤ r.2.1 := by decide +kernel
private theorem eb51_s49 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 4749; r.1 = true ∧ (-4084632819221381799922808) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 4749 4750 4783 (-4023156296269540316039221) (-415735341955432337459) (-61060787609886051546128) (by decide +kernel) eb51_s43 eb51_s47 eb51_s48
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb51_s50 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4818; r.1 = true ∧ (-10506875865934293148) ≤ r.2.1 := by decide +kernel
private theorem eb51_s51 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4834; r.1 = true ∧ (-318743214740626849817) ≤ r.2.1 := by decide +kernel
private theorem eb51_s52 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 4818 4834; r.1 = true ∧ (-86310577073101814248) ≤ r.2.1 := by decide +kernel
private theorem eb51_s53 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 4817; r.1 = true ∧ (-415560667679662957213) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 4817 4818 4834 (-10506875865934293148) (-318743214740626849817) (-86310577073101814248) (by decide +kernel) eb51_s50 eb51_s51 eb51_s52
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb51_s54 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4852; r.1 = true ∧ (-34925027645945775586341) ≤ r.2.1 := by decide +kernel
private theorem eb51_s55 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4859; r.1 = true ∧ (-1460020775725154213299961) ≤ r.2.1 := by decide +kernel
private theorem eb51_s56 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 4852 4859; r.1 = true ∧ (-358292557355969978703298) ≤ r.2.1 := by decide +kernel
private theorem eb51_s57 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4851; r.1 = true ∧ (-1853238360727069967589600) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 4851 4852 4859 (-34925027645945775586341) (-1460020775725154213299961) (-358292557355969978703298) (by decide +kernel) eb51_s54 eb51_s55 eb51_s56
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb51_s58 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4868; r.1 = true ∧ (-4469571670090408757530674) ≤ r.2.1 := by decide +kernel
private theorem eb51_s59 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4875; r.1 = true ∧ (-17368061555598747342375966) ≤ r.2.1 := by decide +kernel
private theorem eb51_s60 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 4868 4875; r.1 = true ∧ (-13782961825112305754246488) ≤ r.2.1 := by decide +kernel
private theorem eb51_s61 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4867; r.1 = true ∧ (-35620595050801461854153128) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 4867 4868 4875 (-4469571670090408757530674) (-17368061555598747342375966) (-13782961825112305754246488) (by decide +kernel) eb51_s58 eb51_s59 eb51_s60
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb51_s62 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 4851 4867; r.1 = true ∧ (-12383990741528126099639164) ≤ r.2.1 := by decide +kernel
private theorem eb51_s63 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 4850; r.1 = true ∧ (-49857824153056657921381892) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 4850 4851 4867 (-1853238360727069967589600) (-35620595050801461854153128) (-12383990741528126099639164) (by decide +kernel) eb51_s57 eb51_s61 eb51_s62
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb51_s64 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 4817 4850; r.1 = true ∧ (-198200671300308991215176) ≤ r.2.1 := by decide +kernel
private theorem eb51_s65 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 4816; r.1 = true ∧ (-50056440385024646575554281) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 4816 4817 4850 (-415560667679662957213) (-49857824153056657921381892) (-198200671300308991215176) (by decide +kernel) eb51_s53 eb51_s63 eb51_s64
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb51_s66 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 4749 4816; r.1 = true ∧ (-14958743005526968811900460) ≤ r.2.1 := by decide +kernel
private theorem eb51_s67 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 4748; r.1 = true ∧ (-69099816209772997187377549) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 4748 4749 4816 (-4084632819221381799922808) (-50056440385024646575554281) (-14958743005526968811900460) (by decide +kernel) eb51_s49 eb51_s65 eb51_s66
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb51_s68 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 4615 4748; r.1 = true ∧ (-273795124679049037681454080) ≤ r.2.1 := by decide +kernel
private theorem eb51_s69 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 4681 4748; r.1 = true ∧ (-13829199315926129657258004) ≤ r.2.1 := by decide +kernel
private theorem eb51_s70 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 4614 4748; r.1 = true ∧ (-287624323994975167338712084) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 62 4614 4748 4615 4681 (-273795124679049037681454080) (-13829199315926129657258004) (by decide +kernel) eb51_s68 eb51_s69
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
def energyBlock51Lo : Int := (-1167112921837287983761537784)
theorem energyBlock51_ok : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 64 4613; r.1 = true ∧ energyBlock51Lo ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 63 4613 4614 4748 (-810388781632539819235448151) (-69099816209772997187377549) (-287624323994975167338712084) (by decide +kernel) eb51_s33 eb51_s67 eb51_s70
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

private theorem eb67_s0 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 5426 6511; r.1 = true ∧ (-39049876149702402419106548) ≤ r.2.1 := by decide +kernel
private theorem eb67_s1 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 5968 6513; r.1 = true ∧ (-715851396499794859424613200) ≤ r.2.1 := by decide +kernel
private theorem eb67_s2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 56 6239 6515; r.1 = true ∧ (-225934722647427194687303850) ≤ r.2.1 := by decide +kernel
private theorem eb67_s3 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 56 6374 6515; r.1 = true ∧ (-18773665960709695110132904) ≤ r.2.1 := by decide +kernel
private theorem eb67_s4 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 57 6238 6515; r.1 = true ∧ (-244708388608136889797436754) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 56 6238 6515 6239 6374 (-225934722647427194687303850) (-18773665960709695110132904) (by decide +kernel) eb67_s2 eb67_s3
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb67_s5 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 57 6238 6547; r.1 = true ∧ (-365650478954937708447403626) ≤ r.2.1 := by decide +kernel
private theorem eb67_s6 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 58 6238 6514; r.1 = true ∧ (-610358867563074598244840380) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 57 6238 6514 6515 6547 (-244708388608136889797436754) (-365650478954937708447403626) (by decide +kernel) eb67_s4 eb67_s5
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb67_s7 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 58 6238 6580; r.1 = true ∧ (-230321008631275520030592324) ≤ r.2.1 := by decide +kernel
private theorem eb67_s8 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 6238 6513; r.1 = true ∧ (-840679876194350118275432704) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 58 6238 6513 6514 6580 (-610358867563074598244840380) (-230321008631275520030592324) (by decide +kernel) eb67_s6 eb67_s7
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb67_s9 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 5967 6513; r.1 = true ∧ (-1556531272694144977700045904) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 59 5967 6513 5968 6238 (-715851396499794859424613200) (-840679876194350118275432704) (by decide +kernel) eb67_s1 eb67_s8
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb67_s10 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 5967 6647; r.1 = true ∧ (-165017435953197335055055816) ≤ r.2.1 := by decide +kernel
private theorem eb67_s11 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 5967 6512; r.1 = true ∧ (-1721548708647342312755101720) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 60 5967 6512 6513 6647 (-1556531272694144977700045904) (-165017435953197335055055816) (by decide +kernel) eb67_s9 eb67_s10
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb67_s12 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 5967 6782; r.1 = true ∧ (-665811260229173645979057658) ≤ r.2.1 := by decide +kernel
private theorem eb67_s13 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 5967 6511; r.1 = true ∧ (-2387359968876515958734159378) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 61 5967 6511 6512 6782 (-1721548708647342312755101720) (-665811260229173645979057658) (by decide +kernel) eb67_s11 eb67_s12
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb67_s14 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 5425 6511; r.1 = true ∧ (-2426409845026218361153265926) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 62 5425 6511 5426 5967 (-39049876149702402419106548) (-2387359968876515958734159378) (by decide +kernel) eb67_s0 eb67_s13
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb67_s15 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 5425 7052; r.1 = true ∧ 656291379022249911529204100 ≤ r.2.1 := by decide +kernel
def energyBlock67Lo : Int := (-1770118466003968449624061826)
theorem energyBlock67_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 5425 6510; r.1 = true ∧ energyBlock67Lo ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 63 5425 6510 6511 7052 (-2426409845026218361153265926) 656291379022249911529204100 (by decide +kernel) eb67_s14 eb67_s15
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

private theorem eb65_s0 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 5969 6238; r.1 = true ∧ (-106965208014699772682646756) ≤ r.2.1 := by decide +kernel
private theorem eb65_s1 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 6104 6238; r.1 = true ∧ (-394013219304910815455871516) ≤ r.2.1 := by decide +kernel
private theorem eb65_s2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 6171 6238; r.1 = true ∧ (-15839697776123062313029016) ≤ r.2.1 := by decide +kernel
private theorem eb65_s3 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 6103 6238; r.1 = true ∧ (-409852917081033877768900532) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 62 6103 6238 6104 6171 (-394013219304910815455871516) (-15839697776123062313029016) (by decide +kernel) eb65_s1 eb65_s2
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
def energyBlock65Lo : Int := (-516818125095733650451547288)
theorem energyBlock65_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 5968 6238; r.1 = true ∧ energyBlock65Lo ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 63 5968 6238 5969 6103 (-106965208014699772682646756) (-409852917081033877768900532) (by decide +kernel) eb65_s0 eb65_s3
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

end Trace86.Cert

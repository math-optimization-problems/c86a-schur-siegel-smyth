module

public import Trace86.Cert.Tree

@[expose] public section

namespace Trace86.Cert

open Trace86.Fmm

private theorem eb30_s0 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2719; r.1 = true ∧ (-843499042617889336058971) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb30_s1 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2726; r.1 = true ∧ (-4681002206486388958871026) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb30_s2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 2719 2726; r.1 = true ∧ (-3267413763355928030614210) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb30_s3 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2718; r.1 = true ∧ (-8791915012460206325544207) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 2718 2719 2726 (-843499042617889336058971) (-4681002206486388958871026) (-3267413763355928030614210) (by decide +kernel) eb30_s0 eb30_s1 eb30_s2
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb30_s4 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2734; r.1 = true ∧ (-14990178130240773956445926) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb30_s5 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2741; r.1 = true ∧ (-122450954977858806646827772) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb30_s6 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 2734 2741; r.1 = true ∧ (-66098101175173247948902682) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb30_s7 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2733; r.1 = true ∧ (-203539234283272828552176380) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 2733 2734 2741 (-14990178130240773956445926) (-122450954977858806646827772) (-66098101175173247948902682) (by decide +kernel) eb30_s4 eb30_s5 eb30_s6
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb30_s8 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 2718 2733; r.1 = true ∧ (-63785231513332267894857344) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb30_s9 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 2717; r.1 = true ∧ (-276116380809065302772577931) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 2717 2718 2733 (-8791915012460206325544207) (-203539234283272828552176380) (-63785231513332267894857344) (by decide +kernel) eb30_s3 eb30_s7 eb30_s8
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb30_s10 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2751; r.1 = true ∧ (-64769606259667621934498352) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb30_s11 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2758; r.1 = true ∧ (-18321084628075003484088194) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb30_s12 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 2751 2758; r.1 = true ∧ (-53887553620107720275432646) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb30_s13 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2750; r.1 = true ∧ (-136978244507850345694019192) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 2750 2751 2758 (-64769606259667621934498352) (-18321084628075003484088194) (-53887553620107720275432646) (by decide +kernel) eb30_s10 eb30_s11 eb30_s12
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb30_s14 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2767; r.1 = true ∧ (-3946846472413197716682633) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb30_s15 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2774; r.1 = true ∧ (-2511973695161007155960437) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb30_s16 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 2767 2774; r.1 = true ∧ (-5146053248758400713760942) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb30_s17 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2766; r.1 = true ∧ (-11604873416332605586404012) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 2766 2767 2774 (-3946846472413197716682633) (-2511973695161007155960437) (-5146053248758400713760942) (by decide +kernel) eb30_s14 eb30_s15 eb30_s16
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb30_s18 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 2750 2766; r.1 = true ∧ (-60946801424513163384281706) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb30_s19 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 2749; r.1 = true ∧ (-209529919348696114664704910) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 2749 2750 2766 (-136978244507850345694019192) (-11604873416332605586404012) (-60946801424513163384281706) (by decide +kernel) eb30_s13 eb30_s17 eb30_s18
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb30_s20 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 2717 2749; r.1 = true ∧ (-361284050596566622259164168) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb30_s21 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 2716; r.1 = true ∧ (-846930350754328039696447009) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 2716 2717 2749 (-276116380809065302772577931) (-209529919348696114664704910) (-361284050596566622259164168) (by decide +kernel) eb30_s9 eb30_s19 eb30_s20
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb30_s22 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2785; r.1 = true ∧ (-109237991308821794397237) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb30_s23 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2792; r.1 = true ∧ (-8587663216007132140065) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb30_s24 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 2785 2792; r.1 = true ∧ (-51344518650559008374262) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb30_s25 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2784; r.1 = true ∧ (-169170173175387934911564) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 2784 2785 2792 (-109237991308821794397237) (-8587663216007132140065) (-51344518650559008374262) (by decide +kernel) eb30_s22 eb30_s23 eb30_s24
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb30_s26 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2800; r.1 = true ∧ (-70751903763286688471) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb30_s27 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 2784 2800; r.1 = true ∧ (-5532445832727298768790) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb30_s28 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 2783; r.1 = true ∧ (-174773370911878520368825) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 2783 2784 2800 (-169170173175387934911564) (-70751903763286688471) (-5532445832727298768790) (by decide +kernel) eb30_s25 eb30_s26 eb30_s27
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb30_s29 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2817; r.1 = true ∧ (-12499306203915934837) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb30_s30 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2833; r.1 = true ∧ (-23719575896267361185) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb30_s31 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 2817 2833; r.1 = true ∧ (-23948789837235070178) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb30_s32 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 2816; r.1 = true ∧ (-60167671937418366200) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 2816 2817 2833 (-12499306203915934837) (-23719575896267361185) (-23948789837235070178) (by decide +kernel) eb30_s29 eb30_s30 eb30_s31
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb30_s33 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 2783 2816; r.1 = true ∧ (-4296669159924581960870) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb30_s34 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 2782; r.1 = true ∧ (-179130207743740520695895) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 2782 2783 2816 (-174773370911878520368825) (-60167671937418366200) (-4296669159924581960870) (by decide +kernel) eb30_s28 eb30_s32 eb30_s33
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb30_s35 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 2716 2782; r.1 = true ∧ (-16079179616099627079961920) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb30_s36 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 2715; r.1 = true ∧ (-863188660578171407297104824) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 2715 2716 2782 (-846930350754328039696447009) (-179130207743740520695895) (-16079179616099627079961920) (by decide +kernel) eb30_s21 eb30_s34 eb30_s35
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb30_s37 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2853; r.1 = true ∧ (-2143584782081776167357) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb30_s38 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2860; r.1 = true ∧ (-78316084684936635596271) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb30_s39 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 2853 2860; r.1 = true ∧ (-21520796757580412443700) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb30_s40 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2852; r.1 = true ∧ (-101980466224598824207328) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 2852 2853 2860 (-2143584782081776167357) (-78316084684936635596271) (-21520796757580412443700) (by decide +kernel) eb30_s37 eb30_s38 eb30_s39
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb30_s41 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2869; r.1 = true ∧ (-1271586121968582328667508) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb30_s42 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2876; r.1 = true ∧ (-5305552821381564709171944) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb30_s43 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 2869 2876; r.1 = true ∧ (-4216679516007416518932414) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb30_s44 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2868; r.1 = true ∧ (-10793818459357563556771866) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 2868 2869 2876 (-1271586121968582328667508) (-5305552821381564709171944) (-4216679516007416518932414) (by decide +kernel) eb30_s41 eb30_s42 eb30_s43
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb30_s45 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 2852 2868; r.1 = true ∧ (-1627904071933185118822102) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb30_s46 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 2851; r.1 = true ∧ (-12523702997515347499801296) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 2851 2852 2868 (-101980466224598824207328) (-10793818459357563556771866) (-1627904071933185118822102) (by decide +kernel) eb30_s40 eb30_s44 eb30_s45
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb30_s47 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2886; r.1 = true ∧ (-11075507367535717269477747) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb30_s48 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2893; r.1 = true ∧ (-19169975403609052128608142) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb30_s49 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 2886 2893; r.1 = true ∧ (-23230650261903533364049916) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb30_s50 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2885; r.1 = true ∧ (-53476133033048302762135805) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 2885 2886 2893 (-11075507367535717269477747) (-19169975403609052128608142) (-23230650261903533364049916) (by decide +kernel) eb30_s47 eb30_s48 eb30_s49
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb30_s51 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2902; r.1 = true ∧ (-1696688038552453116599467) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb30_s52 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2909; r.1 = true ∧ (-207182964755000871223700) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb30_s53 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 2902 2909; r.1 = true ∧ (-980317708310402152474646) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb30_s54 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2901; r.1 = true ∧ (-2884188711617856140297813) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 2901 2902 2909 (-1696688038552453116599467) (-207182964755000871223700) (-980317708310402152474646) (by decide +kernel) eb30_s51 eb30_s52 eb30_s53
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb30_s55 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 2885 2901; r.1 = true ∧ (-19281431906701091976995438) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb30_s56 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 2884; r.1 = true ∧ (-75641753651367250879429056) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 2884 2885 2901 (-53476133033048302762135805) (-2884188711617856140297813) (-19281431906701091976995438) (by decide +kernel) eb30_s50 eb30_s54 eb30_s55
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb30_s57 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 2851 2884; r.1 = true ∧ (-47826485070155266633513790) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb30_s58 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 2850; r.1 = true ∧ (-135991941719037865012744142) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 2850 2851 2884 (-12523702997515347499801296) (-75641753651367250879429056) (-47826485070155266633513790) (by decide +kernel) eb30_s46 eb30_s56 eb30_s57
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb30_s59 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2919; r.1 = true ∧ (-1767756596774906020475) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb30_s60 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2935; r.1 = true ∧ (-18108334982102465319) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb30_s61 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 2919 2935; r.1 = true ∧ (-303294297814190218714) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb30_s62 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 2918; r.1 = true ∧ (-2089159229571198704508) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 2918 2919 2935 (-1767756596774906020475) (-18108334982102465319) (-303294297814190218714) (by decide +kernel) eb30_s59 eb30_s60 eb30_s61
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb30_s63 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2952; r.1 = true ∧ (-8514589767590143746646) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb30_s64 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2969; r.1 = true ∧ (-107718066578833900092516) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb30_s65 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2976; r.1 = true ∧ (-3024516147629807125686275) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb30_s66 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 2969 2976; r.1 = true ∧ (-925052645960951424894572) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb30_s67 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2968; r.1 = true ∧ (-4057286860169592450673363) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 2968 2969 2976 (-107718066578833900092516) (-3024516147629807125686275) (-925052645960951424894572) (by decide +kernel) eb30_s64 eb30_s65 eb30_s66
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb30_s68 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 2952 2968; r.1 = true ∧ (-289778491180121360105034) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb30_s69 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 2951; r.1 = true ∧ (-4355579941117303954525043) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 2951 2952 2968 (-8514589767590143746646) (-4057286860169592450673363) (-289778491180121360105034) (by decide +kernel) eb30_s63 eb30_s67 eb30_s68
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb30_s70 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 2918 2951; r.1 = true ∧ (-122457112391279097265794) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb30_s71 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 2917; r.1 = true ∧ (-4480126212738154250495345) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 2917 2918 2951 (-2089159229571198704508) (-4355579941117303954525043) (-122457112391279097265794) (by decide +kernel) eb30_s62 eb30_s69 eb30_s70
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb30_s72 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 2850 2917; r.1 = true ∧ (-34377138278639702659484038) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb30_s73 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 2849; r.1 = true ∧ (-174849206210415721922723525) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 2849 2850 2917 (-135991941719037865012744142) (-4480126212738154250495345) (-34377138278639702659484038) (by decide +kernel) eb30_s58 eb30_s71 eb30_s72
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb30_s74 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 2715 2849; r.1 = true ∧ (-466015908176853856038443606) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
def energyBlock30Lo : Int := (-1504053774965440985258271955)
theorem energyBlock30_ok : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 64 2714; r.1 = true ∧ energyBlock30Lo ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 63 2714 2715 2849 (-863188660578171407297104824) (-174849206210415721922723525) (-466015908176853856038443606) (by decide +kernel) eb30_s36 eb30_s73 eb30_s74
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

private theorem eb28_s0 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2447; r.1 = true ∧ (-25809903144754818529) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb28_s1 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2462; r.1 = true ∧ (-2309717061716991245825) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb28_s2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 2447 2462; r.1 = true ∧ (-384983994189711940598) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb28_s3 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 2446; r.1 = true ∧ (-2720510959051458004952) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 2446 2447 2462 (-25809903144754818529) (-2309717061716991245825) (-384983994189711940598) (by decide +kernel) eb28_s0 eb28_s1 eb28_s2
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb28_s4 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2480; r.1 = true ∧ (-304743000129562987072344) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb28_s5 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2487; r.1 = true ∧ (-6673930148109205221388471) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb28_s6 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 2480 2487; r.1 = true ∧ (-2303810390509674829777702) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb28_s7 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2479; r.1 = true ∧ (-9282483538748443038238517) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 2479 2480 2487 (-304743000129562987072344) (-6673930148109205221388471) (-2303810390509674829777702) (by decide +kernel) eb28_s4 eb28_s5 eb28_s6
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb28_s8 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2496; r.1 = true ∧ (-16744995373999044833644916) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb28_s9 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2503; r.1 = true ∧ (-65658811378046564189704793) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb28_s10 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 2496 2503; r.1 = true ∧ (-52144138573092921037502876) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb28_s11 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2495; r.1 = true ∧ (-134547945325138530060852585) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 2495 2496 2503 (-16744995373999044833644916) (-65658811378046564189704793) (-52144138573092921037502876) (by decide +kernel) eb28_s8 eb28_s9 eb28_s10
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb28_s12 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 2479 2495; r.1 = true ∧ (-54236461262769259632147412) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb28_s13 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 2478; r.1 = true ∧ (-198066890126656232731238514) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 2478 2479 2495 (-9282483538748443038238517) (-134547945325138530060852585) (-54236461262769259632147412) (by decide +kernel) eb28_s7 eb28_s11 eb28_s12
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb28_s14 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 2446 2478; r.1 = true ∧ (-976165669299513637575740) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb28_s15 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 2445; r.1 = true ∧ (-199045776306914797826819206) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 2445 2446 2478 (-2720510959051458004952) (-198066890126656232731238514) (-976165669299513637575740) (by decide +kernel) eb28_s3 eb28_s13 eb28_s14
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb28_s16 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2514; r.1 = true ∧ (-241557107582917593621723283) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb28_s17 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2521; r.1 = true ∧ (-162444863662428833714754368) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb28_s18 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 2514 2521; r.1 = true ∧ (-300319347404274249601403942) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb28_s19 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2513; r.1 = true ∧ (-704321318649620676937881593) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 2513 2514 2521 (-241557107582917593621723283) (-162444863662428833714754368) (-300319347404274249601403942) (by decide +kernel) eb28_s16 eb28_s17 eb28_s18
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb28_s20 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2530; r.1 = true ∧ (-22442616477209916701432059) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb28_s21 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2537; r.1 = true ∧ (-3513542932707524755766693) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb28_s22 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 2530 2537; r.1 = true ∧ (-14242417520048050125557838) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb28_s23 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2529; r.1 = true ∧ (-40198576929965491582756590) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 2529 2530 2537 (-22442616477209916701432059) (-3513542932707524755766693) (-14242417520048050125557838) (by decide +kernel) eb28_s20 eb28_s21 eb28_s22
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb28_s24 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 2513 2529; r.1 = true ∧ (-245645363264487900799514020) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb28_s25 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 2512; r.1 = true ∧ (-990165258844074069320152203) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 2512 2513 2529 (-704321318649620676937881593) (-40198576929965491582756590) (-245645363264487900799514020) (by decide +kernel) eb28_s19 eb28_s23 eb28_s24
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb28_s26 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2547; r.1 = true ∧ (-212734958786394658731315) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb28_s27 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2554; r.1 = true ∧ (-12871262303402794389741) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb28_s28 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 2547 2554; r.1 = true ∧ (-88584167089755591333264) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb28_s29 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2546; r.1 = true ∧ (-314190388179553044454320) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 2546 2547 2554 (-212734958786394658731315) (-12871262303402794389741) (-88584167089755591333264) (by decide +kernel) eb28_s26 eb28_s27 eb28_s28
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb28_s30 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2562; r.1 = true ∧ (-578911266123948871139) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb28_s31 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 2546 2562; r.1 = true ∧ (-22121904871938571110736) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb28_s32 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 2545; r.1 = true ∧ (-336891204317615564436195) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 2545 2546 2562 (-314190388179553044454320) (-578911266123948871139) (-22121904871938571110736) (by decide +kernel) eb28_s29 eb28_s30 eb28_s31
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb28_s33 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 2512 2545; r.1 = true ∧ (-23721994248961047489728698) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb28_s34 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 2511; r.1 = true ∧ (-1014224144297352732374317096) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 2511 2512 2545 (-990165258844074069320152203) (-336891204317615564436195) (-23721994248961047489728698) (by decide +kernel) eb28_s25 eb28_s32 eb28_s33
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb28_s35 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 2445 2511; r.1 = true ∧ (-653876052519095017378234014) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb28_s36 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 2444; r.1 = true ∧ (-1867145973123362547579370316) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 2444 2445 2511 (-199045776306914797826819206) (-1014224144297352732374317096) (-653876052519095017378234014) (by decide +kernel) eb28_s15 eb28_s34 eb28_s35
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb28_s37 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2581; r.1 = true ∧ (-23586417879484414286) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb28_s38 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2598; r.1 = true ∧ (-378092098790303998021) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb28_s39 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2605; r.1 = true ∧ (-29078001868373310533408) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb28_s40 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 2598 2605; r.1 = true ∧ (-5636666266808254620642) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb28_s41 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2597; r.1 = true ∧ (-35092760233971869152071) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 2597 2598 2605 (-378092098790303998021) (-29078001868373310533408) (-5636666266808254620642) (by decide +kernel) eb28_s38 eb28_s39 eb28_s40
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb28_s42 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 2581 2597; r.1 = true ∧ (-1568817398744905968038) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb28_s43 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 2580; r.1 = true ∧ (-36685164050596259534395) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 2580 2581 2597 (-23586417879484414286) (-35092760233971869152071) (-1568817398744905968038) (by decide +kernel) eb28_s37 eb28_s41 eb28_s42
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb28_s44 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2615; r.1 = true ∧ (-326421008358991722374344) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb28_s45 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2622; r.1 = true ∧ (-3483259987445055200833910) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb28_s46 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 2615 2622; r.1 = true ∧ (-1754515767045233149437194) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb28_s47 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2614; r.1 = true ∧ (-5564196762849280072645448) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 2614 2615 2622 (-326421008358991722374344) (-3483259987445055200833910) (-1754515767045233149437194) (by decide +kernel) eb28_s44 eb28_s45 eb28_s46
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb28_s48 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2631; r.1 = true ∧ (-7268265016742921584532825) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb28_s49 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2638; r.1 = true ∧ (-1581946899546732942862080) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb28_s50 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 2631 2638; r.1 = true ∧ (-5545579028622868650632296) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb28_s51 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2630; r.1 = true ∧ (-14395790944912523178027201) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 2630 2631 2638 (-7268265016742921584532825) (-1581946899546732942862080) (-5545579028622868650632296) (by decide +kernel) eb28_s48 eb28_s49 eb28_s50
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb28_s52 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 2614 2630; r.1 = true ∧ (-14493069809516849702385770) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb28_s53 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 2613; r.1 = true ∧ (-34453057517278652953058419) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 2613 2614 2630 (-5564196762849280072645448) (-14395790944912523178027201) (-14493069809516849702385770) (by decide +kernel) eb28_s47 eb28_s51 eb28_s52
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb28_s54 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 2580 2613; r.1 = true ∧ (-1672700676857632254578440) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb28_s55 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 2579; r.1 = true ∧ (-36162443358186881467171254) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 2579 2580 2613 (-36685164050596259534395) (-34453057517278652953058419) (-1672700676857632254578440) (by decide +kernel) eb28_s43 eb28_s53 eb28_s54
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb28_s56 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2649; r.1 = true ∧ (-146483564375040368111907) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb28_s57 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2656; r.1 = true ∧ (-10037169592875609745453) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb28_s58 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 2649 2656; r.1 = true ∧ (-65194512743721247363782) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb28_s59 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2648; r.1 = true ∧ (-221715246711637225221142) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 2648 2649 2656 (-146483564375040368111907) (-10037169592875609745453) (-65194512743721247363782) (by decide +kernel) eb28_s56 eb28_s57 eb28_s58
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb28_s60 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2664; r.1 = true ∧ (-330238638469763335372) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb28_s61 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 2648 2664; r.1 = true ∧ (-14153712776271126858058) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb28_s62 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 2647; r.1 = true ∧ (-236199198126378115414572) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 2647 2648 2664 (-221715246711637225221142) (-330238638469763335372) (-14153712776271126858058) (by decide +kernel) eb28_s59 eb28_s60 eb28_s61
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb28_s63 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2681; r.1 = true ∧ (-70221647279768455757) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb28_s64 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2698; r.1 = true ∧ (-3793754224915242100377) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb28_s65 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2705; r.1 = true ∧ (-165172146149711684103365) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb28_s66 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 2698 2705; r.1 = true ∧ (-42101936362025599129382) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb28_s67 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2697; r.1 = true ∧ (-211067836736652525333124) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 2697 2698 2705 (-3793754224915242100377) (-165172146149711684103365) (-42101936362025599129382) (by decide +kernel) eb28_s64 eb28_s65 eb28_s66
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb28_s68 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 2681 2697; r.1 = true ∧ (-6457432370612151902274) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb28_s69 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 2680; r.1 = true ∧ (-217595490754544445691155) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 2680 2681 2697 (-70221647279768455757) (-211067836736652525333124) (-6457432370612151902274) (by decide +kernel) eb28_s63 eb28_s67 eb28_s68
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb28_s70 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 2647 2680; r.1 = true ∧ (-348412846740863113865940) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb28_s71 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 2646; r.1 = true ∧ (-802207535621785674971667) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 2646 2647 2680 (-236199198126378115414572) (-217595490754544445691155) (-348412846740863113865940) (by decide +kernel) eb28_s62 eb28_s69 eb28_s70
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb28_s72 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 2579 2646; r.1 = true ∧ (-8502749516920318673077690) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb28_s73 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 2578; r.1 = true ∧ (-45467400410728985815220611) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 2578 2579 2646 (-36162443358186881467171254) (-802207535621785674971667) (-8502749516920318673077690) (by decide +kernel) eb28_s55 eb28_s71 eb28_s72
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb28_s74 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 2445 2578; r.1 = true ∧ (-96012072539403268866986694) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb28_s75 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 2512 2578; r.1 = true ∧ (-300160791367469137083515264) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb28_s76 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 2545 2578; r.1 = true ∧ (-5781564452804292906651866) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb28_s77 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 2511 2578; r.1 = true ∧ (-305942355820273429990167130) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 61 2511 2578 2512 2545 (-300160791367469137083515264) (-5781564452804292906651866) (by decide +kernel) eb28_s75 eb28_s76
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb28_s78 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 2444 2578; r.1 = true ∧ (-401954428359676698857153824) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 62 2444 2578 2445 2511 (-96012072539403268866986694) (-305942355820273429990167130) (by decide +kernel) eb28_s74 eb28_s77
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
def energyBlock28Lo : Int := (-2314567801893768232251744751)
theorem energyBlock28_ok : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 64 2443; r.1 = true ∧ energyBlock28Lo ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 63 2443 2444 2578 (-1867145973123362547579370316) (-45467400410728985815220611) (-401954428359676698857153824) (by decide +kernel) eb28_s36 eb28_s73 eb28_s78
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

private theorem eb76_s0 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 6511 7595; r.1 = true ∧ (-337806616675685838626788604) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb76_s1 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 7053 7596; r.1 = true ∧ (-1012547565207195920764545130) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb76_s2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 58 7323 7598; r.1 = true ∧ (-364249203287871577159144242) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb76_s3 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 58 7323 7664; r.1 = true ∧ (-79024934706165995157223526) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb76_s4 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 7323 7597; r.1 = true ∧ (-443274137994037572316367768) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 58 7323 7597 7598 7664 (-364249203287871577159144242) (-79024934706165995157223526) (by decide +kernel) eb76_s2 eb76_s3
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb76_s5 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 7323 7731; r.1 = true ∧ (-109184657834913541654050096) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb76_s6 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 7323 7596; r.1 = true ∧ (-552458795828951113970417864) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 59 7323 7596 7597 7731 (-443274137994037572316367768) (-109184657834913541654050096) (by decide +kernel) eb76_s4 eb76_s5
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb76_s7 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 7052 7596; r.1 = true ∧ (-1565006361036147034734962994) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 60 7052 7596 7053 7323 (-1012547565207195920764545130) (-552458795828951113970417864) (by decide +kernel) eb76_s1 eb76_s6
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb76_s8 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 7052 7866; r.1 = true ∧ (-313551126890969800796669786) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb76_s9 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 7052 7595; r.1 = true ∧ (-1878557487927116835531632780) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 61 7052 7595 7596 7866 (-1565006361036147034734962994) (-313551126890969800796669786) (by decide +kernel) eb76_s7 eb76_s8
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb76_s10 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 6510 7595; r.1 = true ∧ (-2216364104602802674158421384) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 62 6510 7595 6511 7052 (-337806616675685838626788604) (-1878557487927116835531632780) (by decide +kernel) eb76_s0 eb76_s9
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb76_s11 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 6510 8136; r.1 = true ∧ 1678667528401642831289768072 ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
def energyBlock76Lo : Int := (-537696576201159842868653312)
theorem energyBlock76_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 6510 7594; r.1 = true ∧ energyBlock76Lo ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 63 6510 7594 7595 8136 (-2216364104602802674158421384) 1678667528401642831289768072 (by decide +kernel) eb76_s10 eb76_s11
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

private theorem eb32_s0 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 2715 2985; r.1 = true ∧ (-1284729768784058616698462678) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb32_s1 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 2849 2985; r.1 = true ∧ (-741828129178236738594627346) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb32_s2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 2714 2985; r.1 = true ∧ (-2026557897962295355293090024) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 62 2714 2985 2715 2849 (-1284729768784058616698462678) (-741828129178236738594627346) (by decide +kernel) eb32_s0 eb32_s1
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb32_s3 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 2714 3120; r.1 = true ∧ (-282975331747422323852150688) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
def energyBlock32Lo : Int := (-2309533229709717679145240712)
theorem energyBlock32_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 2714 2984; r.1 = true ∧ energyBlock32Lo ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 63 2714 2984 2985 3120 (-2026557897962295355293090024) (-282975331747422323852150688) (by decide +kernel) eb32_s2 eb32_s3
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

end Trace86.Cert

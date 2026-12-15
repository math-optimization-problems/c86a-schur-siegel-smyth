module

public import Trace86.Cert.Tree

@[expose] public section

namespace Trace86.Cert

open Trace86.Fmm

private theorem eb30_s0 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2719; r.1 = true ∧ (-843499042617735536626075) ≤ r.2.1 := by decide +kernel
private theorem eb30_s1 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2726; r.1 = true ∧ (-4681002206486235603365964) ≤ r.2.1 := by decide +kernel
private theorem eb30_s2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 2719 2726; r.1 = true ∧ (-3267413763355221920910450) ≤ r.2.1 := by decide +kernel
private theorem eb30_s3 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2718; r.1 = true ∧ (-8791915012459193060902489) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 2718 2719 2726 (-843499042617735536626075) (-4681002206486235603365964) (-3267413763355221920910450) (by decide +kernel) eb30_s0 eb30_s1 eb30_s2
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb30_s4 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2734; r.1 = true ∧ (-14990178130240582272115942) ≤ r.2.1 := by decide +kernel
private theorem eb30_s5 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2741; r.1 = true ∧ (-122450954977858576370272560) ≤ r.2.1 := by decide +kernel
private theorem eb30_s6 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 2734 2741; r.1 = true ∧ (-66098101175171745113092806) ≤ r.2.1 := by decide +kernel
private theorem eb30_s7 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2733; r.1 = true ∧ (-203539234283270903755481308) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 2733 2734 2741 (-14990178130240582272115942) (-122450954977858576370272560) (-66098101175171745113092806) (by decide +kernel) eb30_s4 eb30_s5 eb30_s6
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb30_s8 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 2718 2733; r.1 = true ∧ (-63785231513328447753913638) ≤ r.2.1 := by decide +kernel
private theorem eb30_s9 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 2717; r.1 = true ∧ (-276116380809058544570297435) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 2717 2718 2733 (-8791915012459193060902489) (-203539234283270903755481308) (-63785231513328447753913638) (by decide +kernel) eb30_s3 eb30_s7 eb30_s8
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb30_s10 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2751; r.1 = true ∧ (-64769606259667506460343110) ≤ r.2.1 := by decide +kernel
private theorem eb30_s11 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2758; r.1 = true ∧ (-18321084628074769444594210) ≤ r.2.1 := by decide +kernel
private theorem eb30_s12 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 2751 2758; r.1 = true ∧ (-53887553620106531515173256) ≤ r.2.1 := by decide +kernel
private theorem eb30_s13 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2750; r.1 = true ∧ (-136978244507848807420110576) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 2750 2751 2758 (-64769606259667506460343110) (-18321084628074769444594210) (-53887553620106531515173256) (by decide +kernel) eb30_s10 eb30_s11 eb30_s12
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb30_s14 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2767; r.1 = true ∧ (-3946846472413082255416591) ≤ r.2.1 := by decide +kernel
private theorem eb30_s15 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2774; r.1 = true ∧ (-2511973695160734775571111) ≤ r.2.1 := by decide +kernel
private theorem eb30_s16 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 2767 2774; r.1 = true ∧ (-5146053248757621916983108) ≤ r.2.1 := by decide +kernel
private theorem eb30_s17 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2766; r.1 = true ∧ (-11604873416331438947970810) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 2766 2767 2774 (-3946846472413082255416591) (-2511973695160734775571111) (-5146053248757621916983108) (by decide +kernel) eb30_s14 eb30_s15 eb30_s16
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb30_s18 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 2750 2766; r.1 = true ∧ (-60946801424509040834866302) ≤ r.2.1 := by decide +kernel
private theorem eb30_s19 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 2749; r.1 = true ∧ (-209529919348689287202947688) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 2749 2750 2766 (-136978244507848807420110576) (-11604873416331438947970810) (-60946801424509040834866302) (by decide +kernel) eb30_s13 eb30_s17 eb30_s18
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb30_s20 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 2717 2749; r.1 = true ∧ (-361284050596562806414543108) ≤ r.2.1 := by decide +kernel
private theorem eb30_s21 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 2716; r.1 = true ∧ (-846930350754310638187788231) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 2716 2717 2749 (-276116380809058544570297435) (-209529919348689287202947688) (-361284050596562806414543108) (by decide +kernel) eb30_s9 eb30_s19 eb30_s20
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb30_s22 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2785; r.1 = true ∧ (-109237991308667772500709) ≤ r.2.1 := by decide +kernel
private theorem eb30_s23 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2792; r.1 = true ∧ (-8587663215616164076889) ≤ r.2.1 := by decide +kernel
private theorem eb30_s24 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 2785 2792; r.1 = true ∧ (-51344518649877447252988) ≤ r.2.1 := by decide +kernel
private theorem eb30_s25 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2784; r.1 = true ∧ (-169170173174161383830586) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 2784 2785 2792 (-109237991308667772500709) (-8587663215616164076889) (-51344518649877447252988) (by decide +kernel) eb30_s22 eb30_s23 eb30_s24
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb30_s26 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2800; r.1 = true ∧ (-70751903726673336749) ≤ r.2.1 := by decide +kernel
private theorem eb30_s27 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 2784 2800; r.1 = true ∧ (-5532445831451530323236) ≤ r.2.1 := by decide +kernel
private theorem eb30_s28 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 2783; r.1 = true ∧ (-174773370909339587490571) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 2783 2784 2800 (-169170173174161383830586) (-70751903726673336749) (-5532445831451530323236) (by decide +kernel) eb30_s25 eb30_s26 eb30_s27
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb30_s29 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2817; r.1 = true ∧ (-12499306198474491737) ≤ r.2.1 := by decide +kernel
private theorem eb30_s30 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2833; r.1 = true ∧ (-23719575886730941711) ≤ r.2.1 := by decide +kernel
private theorem eb30_s31 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 2817 2833; r.1 = true ∧ (-23948789764675159352) ≤ r.2.1 := by decide +kernel
private theorem eb30_s32 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 2816; r.1 = true ∧ (-60167671849880592800) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 2816 2817 2833 (-12499306198474491737) (-23719575886730941711) (-23948789764675159352) (by decide +kernel) eb30_s29 eb30_s30 eb30_s31
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb30_s33 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 2783 2816; r.1 = true ∧ (-4296669156063246372164) ≤ r.2.1 := by decide +kernel
private theorem eb30_s34 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 2782; r.1 = true ∧ (-179130207737252714455535) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 2782 2783 2816 (-174773370909339587490571) (-60167671849880592800) (-4296669156063246372164) (by decide +kernel) eb30_s28 eb30_s32 eb30_s33
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb30_s35 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 2716 2782; r.1 = true ∧ (-16079179616084513960328684) ≤ r.2.1 := by decide +kernel
private theorem eb30_s36 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 2715; r.1 = true ∧ (-863188660578132404862572450) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 2715 2716 2782 (-846930350754310638187788231) (-179130207737252714455535) (-16079179616084513960328684) (by decide +kernel) eb30_s21 eb30_s34 eb30_s35
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb30_s37 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2853; r.1 = true ∧ (-2143584781851066128473) ≤ r.2.1 := by decide +kernel
private theorem eb30_s38 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2860; r.1 = true ∧ (-78316084684629475417461) ≤ r.2.1 := by decide +kernel
private theorem eb30_s39 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 2853 2860; r.1 = true ∧ (-21520796756898841862628) ≤ r.2.1 := by decide +kernel
private theorem eb30_s40 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2852; r.1 = true ∧ (-101980466223379383408562) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 2852 2853 2860 (-2143584781851066128473) (-78316084684629475417461) (-21520796756898841862628) (by decide +kernel) eb30_s37 eb30_s38 eb30_s39
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb30_s41 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2869; r.1 = true ∧ (-1271586121968390412484036) ≤ r.2.1 := by decide +kernel
private theorem eb30_s42 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2876; r.1 = true ∧ (-5305552821381372800754232) ≤ r.2.1 := by decide +kernel
private theorem eb30_s43 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 2869 2876; r.1 = true ∧ (-4216679516006564824894338) ≤ r.2.1 := by decide +kernel
private theorem eb30_s44 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2868; r.1 = true ∧ (-10793818459356328038132606) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 2868 2869 2876 (-1271586121968390412484036) (-5305552821381372800754232) (-4216679516006564824894338) (by decide +kernel) eb30_s41 eb30_s42 eb30_s43
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb30_s45 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 2852 2868; r.1 = true ∧ (-1627904071931004719631178) ≤ r.2.1 := by decide +kernel
private theorem eb30_s46 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 2851; r.1 = true ∧ (-12523702997510712141172346) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 2851 2852 2868 (-101980466223379383408562) (-10793818459356328038132606) (-1627904071931004719631178) (by decide +kernel) eb30_s40 eb30_s44 eb30_s45
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb30_s47 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2886; r.1 = true ∧ (-11075507367535525347880939) ≤ r.2.1 := by decide +kernel
private theorem eb30_s48 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2893; r.1 = true ∧ (-19169975403608860211260288) ≤ r.2.1 := by decide +kernel
private theorem eb30_s49 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 2886 2893; r.1 = true ∧ (-23230650261902643106023202) ≤ r.2.1 := by decide +kernel
private theorem eb30_s50 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2885; r.1 = true ∧ (-53476133033047028665164429) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 2885 2886 2893 (-11075507367535525347880939) (-19169975403608860211260288) (-23230650261902643106023202) (by decide +kernel) eb30_s47 eb30_s48 eb30_s49
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb30_s51 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2902; r.1 = true ∧ (-1696688038552375553912185) ≤ r.2.1 := by decide +kernel
private theorem eb30_s52 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2909; r.1 = true ∧ (-207182964754655376411162) ≤ r.2.1 := by decide +kernel
private theorem eb30_s53 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 2902 2909; r.1 = true ∧ (-980317708309490781025392) ≤ r.2.1 := by decide +kernel
private theorem eb30_s54 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2901; r.1 = true ∧ (-2884188711616521711348739) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 2901 2902 2909 (-1696688038552375553912185) (-207182964754655376411162) (-980317708309490781025392) (by decide +kernel) eb30_s51 eb30_s52 eb30_s53
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb30_s55 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 2885 2901; r.1 = true ∧ (-19281431906698906450500910) ≤ r.2.1 := by decide +kernel
private theorem eb30_s56 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 2884; r.1 = true ∧ (-75641753651362456827014078) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 2884 2885 2901 (-53476133033047028665164429) (-2884188711616521711348739) (-19281431906698906450500910) (by decide +kernel) eb30_s50 eb30_s54 eb30_s55
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb30_s57 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 2851 2884; r.1 = true ∧ (-47826485070148604731103190) ≤ r.2.1 := by decide +kernel
private theorem eb30_s58 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 2850; r.1 = true ∧ (-135991941719021773699289614) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 2850 2851 2884 (-12523702997510712141172346) (-75641753651362456827014078) (-47826485070148604731103190) (by decide +kernel) eb30_s46 eb30_s56 eb30_s57
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb30_s59 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2919; r.1 = true ∧ (-1767756596161239313835) ≤ r.2.1 := by decide +kernel
private theorem eb30_s60 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2935; r.1 = true ∧ (-18108334535707761757) ≤ r.2.1 := by decide +kernel
private theorem eb30_s61 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 2919 2935; r.1 = true ∧ (-303294296925025792756) ≤ r.2.1 := by decide +kernel
private theorem eb30_s62 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 2918; r.1 = true ∧ (-2089159227621972868348) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 2918 2919 2935 (-1767756596161239313835) (-18108334535707761757) (-303294296925025792756) (by decide +kernel) eb30_s59 eb30_s60 eb30_s61
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb30_s63 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2952; r.1 = true ∧ (-8514589767316734053662) ≤ r.2.1 := by decide +kernel
private theorem eb30_s64 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2969; r.1 = true ∧ (-107718066578527190430858) ≤ r.2.1 := by decide +kernel
private theorem eb30_s65 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2976; r.1 = true ∧ (-3024516147629531189194201) ≤ r.2.1 := by decide +kernel
private theorem eb30_s66 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 2969 2976; r.1 = true ∧ (-925052645960140414685040) ≤ r.2.1 := by decide +kernel
private theorem eb30_s67 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2968; r.1 = true ∧ (-4057286860168198794310099) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 2968 2969 2976 (-107718066578527190430858) (-3024516147629531189194201) (-925052645960140414685040) (by decide +kernel) eb30_s64 eb30_s65 eb30_s66
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb30_s68 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 2952 2968; r.1 = true ∧ (-289778491177380296522932) ≤ r.2.1 := by decide +kernel
private theorem eb30_s69 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 2951; r.1 = true ∧ (-4355579941112895824886693) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 2951 2952 2968 (-8514589767316734053662) (-4057286860168198794310099) (-289778491177380296522932) (by decide +kernel) eb30_s63 eb30_s67 eb30_s68
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb30_s70 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 2918 2951; r.1 = true ∧ (-122457112389493852087858) ≤ r.2.1 := by decide +kernel
private theorem eb30_s71 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 2917; r.1 = true ∧ (-4480126212730011649842899) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 2917 2918 2951 (-2089159227621972868348) (-4355579941112895824886693) (-122457112389493852087858) (by decide +kernel) eb30_s62 eb30_s69 eb30_s70
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb30_s72 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 2850 2917; r.1 = true ∧ (-34377138278621765934757182) ≤ r.2.1 := by decide +kernel
private theorem eb30_s73 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 2849; r.1 = true ∧ (-174849206210373551283889695) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 2849 2850 2917 (-135991941719021773699289614) (-4480126212730011649842899) (-34377138278621765934757182) (by decide +kernel) eb30_s58 eb30_s71 eb30_s72
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb30_s74 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 2715 2849; r.1 = true ∧ (-466015908176819587129582022) ≤ r.2.1 := by decide +kernel
def energyBlock30Lo : Int := (-1504053774965325543276044167)
theorem energyBlock30_ok : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 64 2714; r.1 = true ∧ energyBlock30Lo ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 63 2714 2715 2849 (-863188660578132404862572450) (-174849206210373551283889695) (-466015908176819587129582022) (by decide +kernel) eb30_s36 eb30_s73 eb30_s74
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

private theorem eb28_s0 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2447; r.1 = true ∧ (-25809903138916682867) ≤ r.2.1 := by decide +kernel
private theorem eb28_s1 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2462; r.1 = true ∧ (-2309717061259961884723) ≤ r.2.1 := by decide +kernel
private theorem eb28_s2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 2447 2462; r.1 = true ∧ (-384983994074140367152) ≤ r.2.1 := by decide +kernel
private theorem eb28_s3 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 2446; r.1 = true ∧ (-2720510958473018934742) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 2446 2447 2462 (-25809903138916682867) (-2309717061259961884723) (-384983994074140367152) (by decide +kernel) eb28_s0 eb28_s1 eb28_s2
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb28_s4 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2480; r.1 = true ∧ (-304743000129440180074712) ≤ r.2.1 := by decide +kernel
private theorem eb28_s5 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2487; r.1 = true ∧ (-6673930148109005743571667) ≤ r.2.1 := by decide +kernel
private theorem eb28_s6 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 2480 2487; r.1 = true ∧ (-2303810390508762802634582) ≤ r.2.1 := by decide +kernel
private theorem eb28_s7 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2479; r.1 = true ∧ (-9282483538747208726280961) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 2479 2480 2487 (-304743000129440180074712) (-6673930148109005743571667) (-2303810390508762802634582) (by decide +kernel) eb28_s4 eb28_s5 eb28_s6
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb28_s8 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2496; r.1 = true ∧ (-16744995373998891476395154) ≤ r.2.1 := by decide +kernel
private theorem eb28_s9 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2503; r.1 = true ∧ (-65658811378046257460748705) ≤ r.2.1 := by decide +kernel
private theorem eb28_s10 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 2496 2503; r.1 = true ∧ (-52144138573091787185444600) ≤ r.2.1 := by decide +kernel
private theorem eb28_s11 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2495; r.1 = true ∧ (-134547945325136936122588459) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 2495 2496 2503 (-16744995373998891476395154) (-65658811378046257460748705) (-52144138573091787185444600) (by decide +kernel) eb28_s8 eb28_s9 eb28_s10
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb28_s12 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 2479 2495; r.1 = true ∧ (-54236461262766288247236820) ≤ r.2.1 := by decide +kernel
private theorem eb28_s13 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 2478; r.1 = true ∧ (-198066890126650433096106240) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 2478 2479 2495 (-9282483538747208726280961) (-134547945325136936122588459) (-54236461262766288247236820) (by decide +kernel) eb28_s7 eb28_s11 eb28_s12
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb28_s14 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 2446 2478; r.1 = true ∧ (-976165669292519851092384) ≤ r.2.1 := by decide +kernel
private theorem eb28_s15 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 2445; r.1 = true ∧ (-199045776306901425966133366) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 2445 2446 2478 (-2720510958473018934742) (-198066890126650433096106240) (-976165669292519851092384) (by decide +kernel) eb28_s3 eb28_s13 eb28_s14
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb28_s16 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2514; r.1 = true ∧ (-241557107582917516855407933) ≤ r.2.1 := by decide +kernel
private theorem eb28_s17 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2521; r.1 = true ∧ (-162444863662428603645817064) ≤ r.2.1 := by decide +kernel
private theorem eb28_s18 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 2514 2521; r.1 = true ∧ (-300319347404273279968269010) ≤ r.2.1 := by decide +kernel
private theorem eb28_s19 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2513; r.1 = true ∧ (-704321318649619400469494007) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 2513 2514 2521 (-241557107582917516855407933) (-162444863662428603645817064) (-300319347404273279968269010) (by decide +kernel) eb28_s16 eb28_s17 eb28_s18
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb28_s20 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2530; r.1 = true ∧ (-22442616477209801681573479) ≤ r.2.1 := by decide +kernel
private theorem eb28_s21 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2537; r.1 = true ∧ (-3513542932707367180439471) ≤ r.2.1 := by decide +kernel
private theorem eb28_s22 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 2530 2537; r.1 = true ∧ (-14242417520047069177332376) ≤ r.2.1 := by decide +kernel
private theorem eb28_s23 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2529; r.1 = true ∧ (-40198576929964238039345326) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 2529 2530 2537 (-22442616477209801681573479) (-3513542932707367180439471) (-14242417520047069177332376) (by decide +kernel) eb28_s20 eb28_s21 eb28_s22
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb28_s24 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 2513 2529; r.1 = true ∧ (-245645363264483798803629870) ≤ r.2.1 := by decide +kernel
private theorem eb28_s25 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 2512; r.1 = true ∧ (-990165258844067437312469203) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 2512 2513 2529 (-704321318649619400469494007) (-40198576929964238039345326) (-245645363264483798803629870) (by decide +kernel) eb28_s19 eb28_s23 eb28_s24
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb28_s26 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2547; r.1 = true ∧ (-212734958786317094298873) ≤ r.2.1 := by decide +kernel
private theorem eb28_s27 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2554; r.1 = true ∧ (-12871262303206597587775) ≤ r.2.1 := by decide +kernel
private theorem eb28_s28 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 2547 2554; r.1 = true ∧ (-88584167089090796551038) ≤ r.2.1 := by decide +kernel
private theorem eb28_s29 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2546; r.1 = true ∧ (-314190388178614488437686) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 2546 2547 2554 (-212734958786317094298873) (-12871262303206597587775) (-88584167089090796551038) (by decide +kernel) eb28_s26 eb28_s27 eb28_s28
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb28_s30 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2562; r.1 = true ∧ (-578911266063752770655) ≤ r.2.1 := by decide +kernel
private theorem eb28_s31 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 2546 2562; r.1 = true ∧ (-22121904869430502449556) ≤ r.2.1 := by decide +kernel
private theorem eb28_s32 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 2545; r.1 = true ∧ (-336891204314108743657897) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 2545 2546 2562 (-314190388178614488437686) (-578911266063752770655) (-22121904869430502449556) (by decide +kernel) eb28_s29 eb28_s30 eb28_s31
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb28_s33 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 2512 2545; r.1 = true ∧ (-23721994248952339116050092) ≤ r.2.1 := by decide +kernel
private theorem eb28_s34 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 2511; r.1 = true ∧ (-1014224144297333885172177192) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 2511 2512 2545 (-990165258844067437312469203) (-336891204314108743657897) (-23721994248952339116050092) (by decide +kernel) eb28_s25 eb28_s32 eb28_s33
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb28_s35 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 2445 2511; r.1 = true ∧ (-653876052519087081620886278) ≤ r.2.1 := by decide +kernel
private theorem eb28_s36 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 2444; r.1 = true ∧ (-1867145973123322392759196836) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 2444 2445 2511 (-199045776306901425966133366) (-1014224144297333885172177192) (-653876052519087081620886278) (by decide +kernel) eb28_s15 eb28_s34 eb28_s35
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb28_s37 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2581; r.1 = true ∧ (-23586417843777268700) ≤ r.2.1 := by decide +kernel
private theorem eb28_s38 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2598; r.1 = true ∧ (-378092098781238998911) ≤ r.2.1 := by decide +kernel
private theorem eb28_s39 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2605; r.1 = true ∧ (-29078001868027271644968) ≤ r.2.1 := by decide +kernel
private theorem eb28_s40 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 2598 2605; r.1 = true ∧ (-5636666266278543840734) ≤ r.2.1 := by decide +kernel
private theorem eb28_s41 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2597; r.1 = true ∧ (-35092760233087054484613) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 2597 2598 2605 (-378092098781238998911) (-29078001868027271644968) (-5636666266278543840734) (by decide +kernel) eb28_s38 eb28_s39 eb28_s40
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb28_s42 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 2581 2597; r.1 = true ∧ (-1568817396859029462942) ≤ r.2.1 := by decide +kernel
private theorem eb28_s43 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 2580; r.1 = true ∧ (-36685164047789861216255) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 2580 2581 2597 (-23586417843777268700) (-35092760233087054484613) (-1568817396859029462942) (by decide +kernel) eb28_s37 eb28_s41 eb28_s42
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb28_s44 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2615; r.1 = true ∧ (-326421008358914155785854) ≤ r.2.1 := by decide +kernel
private theorem eb28_s45 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2622; r.1 = true ∧ (-3483259987444786597097546) ≤ r.2.1 := by decide +kernel
private theorem eb28_s46 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 2615 2622; r.1 = true ∧ (-1754515767044206751560010) ≤ r.2.1 := by decide +kernel
private theorem eb28_s47 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2614; r.1 = true ∧ (-5564196762847907504443410) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 2614 2615 2622 (-326421008358914155785854) (-3483259987444786597097546) (-1754515767044206751560010) (by decide +kernel) eb28_s44 eb28_s45 eb28_s46
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb28_s48 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2631; r.1 = true ∧ (-7268265016742806345035811) ≤ r.2.1 := by decide +kernel
private theorem eb28_s49 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2638; r.1 = true ∧ (-1581946899546422449421146) ≤ r.2.1 := by decide +kernel
private theorem eb28_s50 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 2631 2638; r.1 = true ∧ (-5545579028622259552306760) ≤ r.2.1 := by decide +kernel
private theorem eb28_s51 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2630; r.1 = true ∧ (-14395790944911488346763717) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 2630 2631 2638 (-7268265016742806345035811) (-1581946899546422449421146) (-5545579028622259552306760) (by decide +kernel) eb28_s48 eb28_s49 eb28_s50
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb28_s52 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 2614 2630; r.1 = true ∧ (-14493069809515424445330278) ≤ r.2.1 := by decide +kernel
private theorem eb28_s53 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 2613; r.1 = true ∧ (-34453057517274820296537405) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 2613 2614 2630 (-5564196762847907504443410) (-14395790944911488346763717) (-14493069809515424445330278) (by decide +kernel) eb28_s47 eb28_s51 eb28_s52
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb28_s54 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 2580 2613; r.1 = true ∧ (-1672700676850673580854442) ≤ r.2.1 := by decide +kernel
private theorem eb28_s55 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 2579; r.1 = true ∧ (-36162443358173283738608102) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 2579 2580 2613 (-36685164047789861216255) (-34453057517274820296537405) (-1672700676850673580854442) (by decide +kernel) eb28_s43 eb28_s53 eb28_s54
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb28_s56 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2649; r.1 = true ∧ (-146483564374809883536757) ≤ r.2.1 := by decide +kernel
private theorem eb28_s57 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2656; r.1 = true ∧ (-10037169592453532551539) ≤ r.2.1 := by decide +kernel
private theorem eb28_s58 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 2649 2656; r.1 = true ∧ (-65194512743226152280404) ≤ r.2.1 := by decide +kernel
private theorem eb28_s59 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2648; r.1 = true ∧ (-221715246710489568368700) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 2648 2649 2656 (-146483564374809883536757) (-10037169592453532551539) (-65194512743226152280404) (by decide +kernel) eb28_s56 eb28_s57 eb28_s58
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb28_s60 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2664; r.1 = true ∧ (-330238638243693217830) ≤ r.2.1 := by decide +kernel
private theorem eb28_s61 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 2648 2664; r.1 = true ∧ (-14153712773875402094652) ≤ r.2.1 := by decide +kernel
private theorem eb28_s62 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 2647; r.1 = true ∧ (-236199198122608663681182) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 2647 2648 2664 (-221715246710489568368700) (-330238638243693217830) (-14153712773875402094652) (by decide +kernel) eb28_s59 eb28_s60 eb28_s61
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb28_s63 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2681; r.1 = true ∧ (-70221646819173475737) ≤ r.2.1 := by decide +kernel
private theorem eb28_s64 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2698; r.1 = true ∧ (-3793754224798620043823) ≤ r.2.1 := by decide +kernel
private theorem eb28_s65 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2705; r.1 = true ∧ (-165172146149328062887075) ≤ r.2.1 := by decide +kernel
private theorem eb28_s66 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 2698 2705; r.1 = true ∧ (-42101936361197556601820) ≤ r.2.1 := by decide +kernel
private theorem eb28_s67 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2697; r.1 = true ∧ (-211067836735324239532718) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 2697 2698 2705 (-3793754224798620043823) (-165172146149328062887075) (-42101936361197556601820) (by decide +kernel) eb28_s64 eb28_s65 eb28_s66
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb28_s68 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 2681 2697; r.1 = true ∧ (-6457432367635955523192) ≤ r.2.1 := by decide +kernel
private theorem eb28_s69 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 2680; r.1 = true ∧ (-217595490749779368531647) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 2680 2681 2697 (-70221646819173475737) (-211067836735324239532718) (-6457432367635955523192) (by decide +kernel) eb28_s63 eb28_s67 eb28_s68
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb28_s70 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 2647 2680; r.1 = true ∧ (-348412846735902887593832) ≤ r.2.1 := by decide +kernel
private theorem eb28_s71 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 2646; r.1 = true ∧ (-802207535608290919806661) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 2646 2647 2680 (-236199198122608663681182) (-217595490749779368531647) (-348412846735902887593832) (by decide +kernel) eb28_s62 eb28_s69 eb28_s70
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb28_s72 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 2579 2646; r.1 = true ∧ (-8502749516903544934604416) ≤ r.2.1 := by decide +kernel
private theorem eb28_s73 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 2578; r.1 = true ∧ (-45467400410685119593019179) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 2578 2579 2646 (-36162443358173283738608102) (-802207535608290919806661) (-8502749516903544934604416) (by decide +kernel) eb28_s55 eb28_s71 eb28_s72
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb28_s74 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 2445 2578; r.1 = true ∧ (-96012072539395562284113726) ≤ r.2.1 := by decide +kernel
private theorem eb28_s75 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 2512 2578; r.1 = true ∧ (-300160791367435660569333282) ≤ r.2.1 := by decide +kernel
private theorem eb28_s76 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 2545 2578; r.1 = true ∧ (-5781564452794568944581554) ≤ r.2.1 := by decide +kernel
private theorem eb28_s77 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 2511 2578; r.1 = true ∧ (-305942355820230229513914836) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 61 2511 2578 2512 2545 (-300160791367435660569333282) (-5781564452794568944581554) (by decide +kernel) eb28_s75 eb28_s76
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb28_s78 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 2444 2578; r.1 = true ∧ (-401954428359625791798028562) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 62 2444 2578 2445 2511 (-96012072539395562284113726) (-305942355820230229513914836) (by decide +kernel) eb28_s74 eb28_s77
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
def energyBlock28Lo : Int := (-2314567801893633304150244577)
theorem energyBlock28_ok : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 64 2443; r.1 = true ∧ energyBlock28Lo ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 63 2443 2444 2578 (-1867145973123322392759196836) (-45467400410685119593019179) (-401954428359625791798028562) (by decide +kernel) eb28_s36 eb28_s73 eb28_s78
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

private theorem eb76_s0 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 6511 7595; r.1 = true ∧ (-337806616675558599357546520) ≤ r.2.1 := by decide +kernel
private theorem eb76_s1 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 7053 7596; r.1 = true ∧ (-1012547565207134306715389704) ≤ r.2.1 := by decide +kernel
private theorem eb76_s2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 58 7323 7598; r.1 = true ∧ (-364249203287825734457431702) ≤ r.2.1 := by decide +kernel
private theorem eb76_s3 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 58 7323 7664; r.1 = true ∧ (-79024934706153597297323698) ≤ r.2.1 := by decide +kernel
private theorem eb76_s4 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 7323 7597; r.1 = true ∧ (-443274137993979331754755400) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 58 7323 7597 7598 7664 (-364249203287825734457431702) (-79024934706153597297323698) (by decide +kernel) eb76_s2 eb76_s3
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb76_s5 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 7323 7731; r.1 = true ∧ (-109184657834886715583632146) ≤ r.2.1 := by decide +kernel
private theorem eb76_s6 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 7323 7596; r.1 = true ∧ (-552458795828866047338387546) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 59 7323 7596 7597 7731 (-443274137993979331754755400) (-109184657834886715583632146) (by decide +kernel) eb76_s4 eb76_s5
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb76_s7 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 7052 7596; r.1 = true ∧ (-1565006361036000354053777250) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 60 7052 7596 7053 7323 (-1012547565207134306715389704) (-552458795828866047338387546) (by decide +kernel) eb76_s1 eb76_s6
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb76_s8 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 7052 7866; r.1 = true ∧ (-313551126890901676348781728) ≤ r.2.1 := by decide +kernel
private theorem eb76_s9 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 7052 7595; r.1 = true ∧ (-1878557487926902030402558978) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 61 7052 7595 7596 7866 (-1565006361036000354053777250) (-313551126890901676348781728) (by decide +kernel) eb76_s7 eb76_s8
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb76_s10 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 6510 7595; r.1 = true ∧ (-2216364104602460629760105498) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 62 6510 7595 6511 7052 (-337806616675558599357546520) (-1878557487926902030402558978) (by decide +kernel) eb76_s0 eb76_s9
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb76_s11 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 6510 8136; r.1 = true ∧ 1678667528401844892138950272 ≤ r.2.1 := by decide +kernel
def energyBlock76Lo : Int := (-537696576200615737621155226)
theorem energyBlock76_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 6510 7594; r.1 = true ∧ energyBlock76Lo ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 63 6510 7594 7595 8136 (-2216364104602460629760105498) 1678667528401844892138950272 (by decide +kernel) eb76_s10 eb76_s11
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

private theorem eb32_s0 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 2715 2985; r.1 = true ∧ (-1284729768784033225953984078) ≤ r.2.1 := by decide +kernel
private theorem eb32_s1 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 2849 2985; r.1 = true ∧ (-741828129178183492379435664) ≤ r.2.1 := by decide +kernel
private theorem eb32_s2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 2714 2985; r.1 = true ∧ (-2026557897962216718333419742) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 62 2714 2985 2715 2849 (-1284729768784033225953984078) (-741828129178183492379435664) (by decide +kernel) eb32_s0 eb32_s1
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb32_s3 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 2714 3120; r.1 = true ∧ (-282975331747386443173941210) ≤ r.2.1 := by decide +kernel
def energyBlock32Lo : Int := (-2309533229709603161507360952)
theorem energyBlock32_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 2714 2984; r.1 = true ∧ energyBlock32Lo ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 63 2714 2984 2985 3120 (-2026557897962216718333419742) (-282975331747386443173941210) (by decide +kernel) eb32_s2 eb32_s3
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

end Trace86.Cert

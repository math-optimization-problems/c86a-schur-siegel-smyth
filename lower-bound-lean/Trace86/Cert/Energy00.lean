module

public import Trace86.Cert.Tree

@[expose] public section

namespace Trace86.Cert

open Trace86.Fmm

private theorem eb70_s0 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6787; r.1 = true ∧ (-17259786525340841396943999) ≤ r.2.1 := by decide +kernel
private theorem eb70_s1 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6794; r.1 = true ∧ (-18358321674265456772566628) ≤ r.2.1 := by decide +kernel
private theorem eb70_s2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 6787 6794; r.1 = true ∧ (-26850376008432412612888970) ≤ r.2.1 := by decide +kernel
private theorem eb70_s3 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6786; r.1 = true ∧ (-62468484208038710782399597) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 6786 6787 6794 (-17259786525340841396943999) (-18358321674265456772566628) (-26850376008432412612888970) (by decide +kernel) eb70_s0 eb70_s1 eb70_s2
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb70_s4 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6802; r.1 = true ∧ (-19101646180083475540394174) ≤ r.2.1 := by decide +kernel
private theorem eb70_s5 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6809; r.1 = true ∧ (-24319622521225294976217227) ≤ r.2.1 := by decide +kernel
private theorem eb70_s6 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 6802 6809; r.1 = true ∧ (-32383181947900039871208300) ≤ r.2.1 := by decide +kernel
private theorem eb70_s7 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6801; r.1 = true ∧ (-75804450649208810387819701) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 6801 6802 6809 (-19101646180083475540394174) (-24319622521225294976217227) (-32383181947900039871208300) (by decide +kernel) eb70_s4 eb70_s5 eb70_s6
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb70_s8 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 6786 6801; r.1 = true ∧ (-98849945338754096687680522) ≤ r.2.1 := by decide +kernel
private theorem eb70_s9 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 6785; r.1 = true ∧ (-237122880196001617857899820) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 6785 6786 6801 (-62468484208038710782399597) (-75804450649208810387819701) (-98849945338754096687680522) (by decide +kernel) eb70_s3 eb70_s7 eb70_s8
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb70_s10 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6819; r.1 = true ∧ (-19963714338056316323131872) ≤ r.2.1 := by decide +kernel
private theorem eb70_s11 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6826; r.1 = true ∧ (-24985926131369856823102168) ≤ r.2.1 := by decide +kernel
private theorem eb70_s12 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 6819 6826; r.1 = true ∧ (-33555666691127863074899708) ≤ r.2.1 := by decide +kernel
private theorem eb70_s13 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6818; r.1 = true ∧ (-78505307160554036221133748) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 6818 6819 6826 (-19963714338056316323131872) (-24985926131369856823102168) (-33555666691127863074899708) (by decide +kernel) eb70_s10 eb70_s11 eb70_s12
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb70_s14 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6835; r.1 = true ∧ (-20265145976279176533961280) ≤ r.2.1 := by decide +kernel
private theorem eb70_s15 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6842; r.1 = true ∧ (-25141279159318528566875267) ≤ r.2.1 := by decide +kernel
private theorem eb70_s16 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 6835 6842; r.1 = true ∧ (-33912946808003876096218756) ≤ r.2.1 := by decide +kernel
private theorem eb70_s17 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6834; r.1 = true ∧ (-79319371943601581197055303) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 6834 6835 6842 (-20265145976279176533961280) (-25141279159318528566875267) (-33912946808003876096218756) (by decide +kernel) eb70_s14 eb70_s15 eb70_s16
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb70_s18 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 6818 6834; r.1 = true ∧ (-113026158319782099098203318) ≤ r.2.1 := by decide +kernel
private theorem eb70_s19 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 6817; r.1 = true ∧ (-270850837423937716516392369) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 6817 6818 6834 (-78505307160554036221133748) (-79319371943601581197055303) (-113026158319782099098203318) (by decide +kernel) eb70_s13 eb70_s17 eb70_s18
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb70_s20 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 6785 6817; r.1 = true ∧ (-340404923010589281420800274) ≤ r.2.1 := by decide +kernel
private theorem eb70_s21 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 6784; r.1 = true ∧ (-848378640630528615795092463) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 6784 6785 6817 (-237122880196001617857899820) (-270850837423937716516392369) (-340404923010589281420800274) (by decide +kernel) eb70_s9 eb70_s19 eb70_s20
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb70_s22 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6853; r.1 = true ∧ (-20243052703002262374704504) ≤ r.2.1 := by decide +kernel
private theorem eb70_s23 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6860; r.1 = true ∧ (-6295061736656169395752452) ≤ r.2.1 := by decide +kernel
private theorem eb70_s24 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 6853 6860; r.1 = true ∧ (-17198157617505631952763634) ≤ r.2.1 := by decide +kernel
private theorem eb70_s25 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6852; r.1 = true ∧ (-43736272057164063723220590) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 6852 6853 6860 (-20243052703002262374704504) (-6295061736656169395752452) (-17198157617505631952763634) (by decide +kernel) eb70_s22 eb70_s23 eb70_s24
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb70_s26 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6869; r.1 = true ∧ (-556857385115837547047734) ≤ r.2.1 := by decide +kernel
private theorem eb70_s27 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6876; r.1 = true ∧ (-35201284053078535529949) ≤ r.2.1 := by decide +kernel
private theorem eb70_s28 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 6869 6876; r.1 = true ∧ (-227654096482469359243290) ≤ r.2.1 := by decide +kernel
private theorem eb70_s29 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6868; r.1 = true ∧ (-819712765651385441820973) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 6868 6869 6876 (-556857385115837547047734) (-35201284053078535529949) (-227654096482469359243290) (by decide +kernel) eb70_s26 eb70_s27 eb70_s28
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb70_s30 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 6852 6868; r.1 = true ∧ (-8704475164920991291518010) ≤ r.2.1 := by decide +kernel
private theorem eb70_s31 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 6851; r.1 = true ∧ (-53260459987736440456559573) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 6851 6852 6868 (-43736272057164063723220590) (-819712765651385441820973) (-8704475164920991291518010) (by decide +kernel) eb70_s25 eb70_s29 eb70_s30
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb70_s32 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6885; r.1 = true ∧ (-3842611585872032328223) ≤ r.2.1 := by decide +kernel
private theorem eb70_s33 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6901; r.1 = true ∧ (-28372022506656077898) ≤ r.2.1 := by decide +kernel
private theorem eb70_s34 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 6885 6901; r.1 = true ∧ (-541753118576570548504) ≤ r.2.1 := by decide +kernel
private theorem eb70_s35 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 6884; r.1 = true ∧ (-4412736726955258954625) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 6884 6885 6901 (-3842611585872032328223) (-28372022506656077898) (-541753118576570548504) (by decide +kernel) eb70_s32 eb70_s33 eb70_s34
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb70_s36 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 6851 6884; r.1 = true ∧ (-639758726394695092348316) ≤ r.2.1 := by decide +kernel
private theorem eb70_s37 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 6850; r.1 = true ∧ (-53904631450858090807862514) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 6850 6851 6884 (-53260459987736440456559573) (-4412736726955258954625) (-639758726394695092348316) (by decide +kernel) eb70_s31 eb70_s35 eb70_s36
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb70_s38 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 6784 6850; r.1 = true ∧ (-272959763864838416543459930) ≤ r.2.1 := by decide +kernel
private theorem eb70_s39 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 6783; r.1 = true ∧ (-1175243035946225123146414907) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 6783 6784 6850 (-848378640630528615795092463) (-53904631450858090807862514) (-272959763864838416543459930) (by decide +kernel) eb70_s21 eb70_s37 eb70_s38
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb70_s40 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6921; r.1 = true ∧ (-549911164276751629552) ≤ r.2.1 := by decide +kernel
private theorem eb70_s41 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6928; r.1 = true ∧ (-16476569420039428581876) ≤ r.2.1 := by decide +kernel
private theorem eb70_s42 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 6921 6928; r.1 = true ∧ (-5074072448630603583408) ≤ r.2.1 := by decide +kernel
private theorem eb70_s43 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6920; r.1 = true ∧ (-22100553032946783794836) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 6920 6921 6928 (-549911164276751629552) (-16476569420039428581876) (-5074072448630603583408) (by decide +kernel) eb70_s40 eb70_s41 eb70_s42
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb70_s44 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6937; r.1 = true ∧ (-113473265008129730081466) ≤ r.2.1 := by decide +kernel
private theorem eb70_s45 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6944; r.1 = true ∧ (-2538554468550116625979488) ≤ r.2.1 := by decide +kernel
private theorem eb70_s46 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 6937 6944; r.1 = true ∧ (-847571840786089520843580) ≤ r.2.1 := by decide +kernel
private theorem eb70_s47 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6936; r.1 = true ∧ (-3499599574344335876904534) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 6936 6937 6944 (-113473265008129730081466) (-2538554468550116625979488) (-847571840786089520843580) (by decide +kernel) eb70_s44 eb70_s45 eb70_s46
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb70_s48 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 6920 6936; r.1 = true ∧ (-425927913241987858916216) ≤ r.2.1 := by decide +kernel
private theorem eb70_s49 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 6919; r.1 = true ∧ (-3947628040619270519615586) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 6919 6920 6936 (-22100553032946783794836) (-3499599574344335876904534) (-425927913241987858916216) (by decide +kernel) eb70_s43 eb70_s47 eb70_s48
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb70_s50 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6954; r.1 = true ∧ (-15694585770672627722595293) ≤ r.2.1 := by decide +kernel
private theorem eb70_s51 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6961; r.1 = true ∧ (-24697093665593186779002739) ≤ r.2.1 := by decide +kernel
private theorem eb70_s52 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 6954 6961; r.1 = true ∧ (-29669781457898779701721318) ≤ r.2.1 := by decide +kernel
private theorem eb70_s53 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6953; r.1 = true ∧ (-70061460894164594203319350) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 6953 6954 6961 (-15694585770672627722595293) (-24697093665593186779002739) (-29669781457898779701721318) (by decide +kernel) eb70_s50 eb70_s51 eb70_s52
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb70_s54 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6970; r.1 = true ∧ (-19768888262879886027980527) ≤ r.2.1 := by decide +kernel
private theorem eb70_s55 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6977; r.1 = true ∧ (-24257669240980775290712803) ≤ r.2.1 := by decide +kernel
private theorem eb70_s56 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 6970 6977; r.1 = true ∧ (-32901658763703528437190398) ≤ r.2.1 := by decide +kernel
private theorem eb70_s57 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6969; r.1 = true ∧ (-76928216267564189755883728) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 6969 6970 6977 (-19768888262879886027980527) (-24257669240980775290712803) (-32901658763703528437190398) (by decide +kernel) eb70_s54 eb70_s55 eb70_s56
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb70_s58 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 6953 6969; r.1 = true ∧ (-105392638775156993305732918) ≤ r.2.1 := by decide +kernel
private theorem eb70_s59 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 6952; r.1 = true ∧ (-252382315936885777264935996) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 6952 6953 6969 (-70061460894164594203319350) (-76928216267564189755883728) (-105392638775156993305732918) (by decide +kernel) eb70_s53 eb70_s57 eb70_s58
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb70_s60 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 6919 6952; r.1 = true ∧ (-42535142648934145228171442) ≤ r.2.1 := by decide +kernel
private theorem eb70_s61 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 6918; r.1 = true ∧ (-298865086626439193012723024) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 6918 6919 6952 (-3947628040619270519615586) (-252382315936885777264935996) (-42535142648934145228171442) (by decide +kernel) eb70_s49 eb70_s59 eb70_s60
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb70_s62 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6988; r.1 = true ∧ (-19345785424532340467202728) ≤ r.2.1 := by decide +kernel
private theorem eb70_s63 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6995; r.1 = true ∧ (-23580132329771673349537877) ≤ r.2.1 := by decide +kernel
private theorem eb70_s64 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 6988 6995; r.1 = true ∧ (-32092453829529587224356292) ≤ r.2.1 := by decide +kernel
private theorem eb70_s65 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6987; r.1 = true ∧ (-75018371583833601041096897) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 6987 6988 6995 (-19345785424532340467202728) (-23580132329771673349537877) (-32092453829529587224356292) (by decide +kernel) eb70_s62 eb70_s63 eb70_s64
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb70_s66 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7004; r.1 = true ∧ (-18220005839902720432047746) ≤ r.2.1 := by decide +kernel
private theorem eb70_s67 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7011; r.1 = true ∧ (-2456012122303256375642714) ≤ r.2.1 := by decide +kernel
private theorem eb70_s68 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 7004 7011; r.1 = true ∧ (-10187847663698771154584312) ≤ r.2.1 := by decide +kernel
private theorem eb70_s69 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7003; r.1 = true ∧ (-30863865625904747962274772) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 7003 7004 7011 (-18220005839902720432047746) (-2456012122303256375642714) (-10187847663698771154584312) (by decide +kernel) eb70_s66 eb70_s67 eb70_s68
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb70_s70 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 6987 7003; r.1 = true ∧ (-69897585509088111670801826) ≤ r.2.1 := by decide +kernel
private theorem eb70_s71 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 6986; r.1 = true ∧ (-175779822718826460674173495) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 6986 6987 7003 (-75018371583833601041096897) (-30863865625904747962274772) (-69897585509088111670801826) (by decide +kernel) eb70_s65 eb70_s69 eb70_s70
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb70_s72 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7021; r.1 = true ∧ (-71349871627169832942539) ≤ r.2.1 := by decide +kernel
private theorem eb70_s73 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7028; r.1 = true ∧ (-4698355610515519500550) ≤ r.2.1 := by decide +kernel
private theorem eb70_s74 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 7021 7028; r.1 = true ∧ (-30308618319941768533746) ≤ r.2.1 := by decide +kernel
private theorem eb70_s75 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7020; r.1 = true ∧ (-106356845557627120976835) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 7020 7021 7028 (-71349871627169832942539) (-4698355610515519500550) (-30308618319941768533746) (by decide +kernel) eb70_s72 eb70_s73 eb70_s74
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb70_s76 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7036; r.1 = true ∧ (-82283632090835081318) ≤ r.2.1 := by decide +kernel
private theorem eb70_s77 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 7020 7036; r.1 = true ∧ (-4817766861599962696932) ≤ r.2.1 := by decide +kernel
private theorem eb70_s78 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 7019; r.1 = true ∧ (-111256896051317918755085) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 7019 7020 7036 (-106356845557627120976835) (-82283632090835081318) (-4817766861599962696932) (by decide +kernel) eb70_s75 eb70_s76 eb70_s77
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb70_s79 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 6986 7019; r.1 = true ∧ (-5686945718380781635909604) ≤ r.2.1 := by decide +kernel
private theorem eb70_s80 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 6985; r.1 = true ∧ (-181578025333258560228838184) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 6985 6986 7019 (-175779822718826460674173495) (-111256896051317918755085) (-5686945718380781635909604) (by decide +kernel) eb70_s71 eb70_s78 eb70_s79
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb70_s81 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 6918 6985; r.1 = true ∧ (-313677915608398911692405896) ≤ r.2.1 := by decide +kernel
private theorem eb70_s82 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 6917; r.1 = true ∧ (-794121027568096664933967104) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 6917 6918 6985 (-298865086626439193012723024) (-181578025333258560228838184) (-313677915608398911692405896) (by decide +kernel) eb70_s61 eb70_s80 eb70_s81
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb70_s83 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 6784 6917; r.1 = true ∧ (-884412814914849284497898122) ≤ r.2.1 := by decide +kernel
private theorem eb70_s84 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 6850 6919; r.1 = true ∧ (-20737449088819074727049162) ≤ r.2.1 := by decide +kernel
private theorem eb70_s85 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 6850 6952; r.1 = true ∧ (-150092538109047283301397626) ≤ r.2.1 := by decide +kernel
private theorem eb70_s86 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 6850 6918; r.1 = true ∧ (-170829987197866358028446788) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 60 6850 6918 6919 6952 (-20737449088819074727049162) (-150092538109047283301397626) (by decide +kernel) eb70_s84 eb70_s85
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb70_s87 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 6850 6985; r.1 = true ∧ (-90778756173623642958960692) ≤ r.2.1 := by decide +kernel
private theorem eb70_s88 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 6850 6917; r.1 = true ∧ (-261608743371490000987407480) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 61 6850 6917 6918 6985 (-170829987197866358028446788) (-90778756173623642958960692) (by decide +kernel) eb70_s86 eb70_s87
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb70_s89 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 6783 6917; r.1 = true ∧ (-1146021558286339285485305602) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 62 6783 6917 6784 6850 (-884412814914849284497898122) (-261608743371490000987407480) (by decide +kernel) eb70_s83 eb70_s88
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
def energyBlock70Lo : Int := (-3115385621800661073565687613)
theorem energyBlock70_ok : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 64 6782; r.1 = true ∧ energyBlock70Lo ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 63 6782 6783 6917 (-1175243035946225123146414907) (-794121027568096664933967104) (-1146021558286339285485305602) (by decide +kernel) eb70_s39 eb70_s82 eb70_s89
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

private theorem eb61_s0 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5701; r.1 = true ∧ (-3678067817003791471429) ≤ r.2.1 := by decide +kernel
private theorem eb61_s1 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5716; r.1 = true ∧ (-21618232849731349360) ≤ r.2.1 := by decide +kernel
private theorem eb61_s2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 5701 5716; r.1 = true ∧ (-483364941809749370726) ≤ r.2.1 := by decide +kernel
private theorem eb61_s3 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 5700; r.1 = true ∧ (-4183050991663272191515) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 5700 5701 5716 (-3678067817003791471429) (-21618232849731349360) (-483364941809749370726) (by decide +kernel) eb61_s0 eb61_s1 eb61_s2
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb61_s4 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5733; r.1 = true ∧ (-119771003111398458779) ≤ r.2.1 := by decide +kernel
private theorem eb61_s5 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5750; r.1 = true ∧ (-3064379832224764687430) ≤ r.2.1 := by decide +kernel
private theorem eb61_s6 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5757; r.1 = true ∧ (-233588464352731264696618) ≤ r.2.1 := by decide +kernel
private theorem eb61_s7 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 5750 5757; r.1 = true ∧ (-43187209272284141739276) ≤ r.2.1 := by decide +kernel
private theorem eb61_s8 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5749; r.1 = true ∧ (-279840053457240171123324) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 5749 5750 5757 (-3064379832224764687430) (-233588464352731264696618) (-43187209272284141739276) (by decide +kernel) eb61_s5 eb61_s6 eb61_s7
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb61_s9 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 5733 5749; r.1 = true ∧ (-9108041663128309991032) ≤ r.2.1 := by decide +kernel
private theorem eb61_s10 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 5732; r.1 = true ∧ (-289067866123479879573135) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 5732 5733 5749 (-119771003111398458779) (-279840053457240171123324) (-9108041663128309991032) (by decide +kernel) eb61_s4 eb61_s8 eb61_s9
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb61_s11 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 5700 5732; r.1 = true ∧ (-49189129416888582151068) ≤ r.2.1 := by decide +kernel
private theorem eb61_s12 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 5699; r.1 = true ∧ (-342440046532031733915718) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 5699 5700 5732 (-4183050991663272191515) (-289067866123479879573135) (-49189129416888582151068) (by decide +kernel) eb61_s3 eb61_s10 eb61_s11
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb61_s13 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5768; r.1 = true ∧ (-2461917994784268246868888) ≤ r.2.1 := by decide +kernel
private theorem eb61_s14 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5775; r.1 = true ∧ (-12720452579690889552151503) ≤ r.2.1 := by decide +kernel
private theorem eb61_s15 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 5768 5775; r.1 = true ∧ (-8567660430764281888533186) ≤ r.2.1 := by decide +kernel
private theorem eb61_s16 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5767; r.1 = true ∧ (-23750031005239439687553577) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 5767 5768 5775 (-2461917994784268246868888) (-12720452579690889552151503) (-8567660430764281888533186) (by decide +kernel) eb61_s13 eb61_s14 eb61_s15
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb61_s17 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5784; r.1 = true ∧ (-1757624108288881507711445) ≤ r.2.1 := by decide +kernel
private theorem eb61_s18 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5791; r.1 = true ∧ (-32544279568373767276267) ≤ r.2.1 := by decide +kernel
private theorem eb61_s19 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 5784 5791; r.1 = true ∧ (-364398331827079802558544) ≤ r.2.1 := by decide +kernel
private theorem eb61_s20 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5783; r.1 = true ∧ (-2154566719684335077546256) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 5783 5784 5791 (-1757624108288881507711445) (-32544279568373767276267) (-364398331827079802558544) (by decide +kernel) eb61_s17 eb61_s18 eb61_s19
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb61_s21 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 5767 5783; r.1 = true ∧ (-10635146485164518849330664) ≤ r.2.1 := by decide +kernel
private theorem eb61_s22 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 5766; r.1 = true ∧ (-36539744210088293614430497) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 5766 5767 5783 (-23750031005239439687553577) (-2154566719684335077546256) (-10635146485164518849330664) (by decide +kernel) eb61_s16 eb61_s20 eb61_s21
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb61_s23 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5800; r.1 = true ∧ (-137356295529777242324) ≤ r.2.1 := by decide +kernel
private theorem eb61_s24 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5816; r.1 = true ∧ (-4569307311764187107) ≤ r.2.1 := by decide +kernel
private theorem eb61_s25 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 5800 5816; r.1 = true ∧ (-36833127303651447372) ≤ r.2.1 := by decide +kernel
private theorem eb61_s26 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 5799; r.1 = true ∧ (-178758730145192876803) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 5799 5800 5816 (-137356295529777242324) (-4569307311764187107) (-36833127303651447372) (by decide +kernel) eb61_s23 eb61_s24 eb61_s25
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb61_s27 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 5766 5799; r.1 = true ∧ (-105403683300014460060132) ≤ r.2.1 := by decide +kernel
private theorem eb61_s28 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 5765; r.1 = true ∧ (-36645326652118453267367432) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 5765 5766 5799 (-36539744210088293614430497) (-178758730145192876803) (-105403683300014460060132) (by decide +kernel) eb61_s22 eb61_s26 eb61_s27
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb61_s29 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 5699 5765; r.1 = true ∧ (-5149952039924978990731798) ≤ r.2.1 := by decide +kernel
private theorem eb61_s30 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 5698; r.1 = true ∧ (-42137718738575463992014948) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 5698 5699 5765 (-342440046532031733915718) (-36645326652118453267367432) (-5149952039924978990731798) (by decide +kernel) eb61_s12 eb61_s28 eb61_s29
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb61_s31 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5835; r.1 = true ∧ (-1812179936052005388) ≤ r.2.1 := by decide +kernel
private theorem eb61_s32 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5851; r.1 = true ∧ (-1316578906767474359) ≤ r.2.1 := by decide +kernel
private theorem eb61_s33 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 5835 5851; r.1 = true ∧ (-2201068647998248210) ≤ r.2.1 := by decide +kernel
private theorem eb61_s34 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 5834; r.1 = true ∧ (-5329827490817727957) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 5834 5835 5851 (-1812179936052005388) (-1316578906767474359) (-2201068647998248210) (by decide +kernel) eb61_s31 eb61_s32 eb61_s33
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb61_s35 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5868; r.1 = true ∧ (-1135400510017576313) ≤ r.2.1 := by decide +kernel
private theorem eb61_s36 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5884; r.1 = true ∧ (-1068221363439318908) ≤ r.2.1 := by decide +kernel
private theorem eb61_s37 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 5868 5884; r.1 = true ∧ (-1573628508702593126) ≤ r.2.1 := by decide +kernel
private theorem eb61_s38 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 5867; r.1 = true ∧ (-3777250382159488347) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 5867 5868 5884 (-1135400510017576313) (-1068221363439318908) (-1573628508702593126) (by decide +kernel) eb61_s35 eb61_s36 eb61_s37
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb61_s39 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 5834 5867; r.1 = true ∧ (-5943831573794995970) ≤ r.2.1 := by decide +kernel
private theorem eb61_s40 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 5833; r.1 = true ∧ (-15050909446772212274) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 5833 5834 5867 (-5329827490817727957) (-3777250382159488347) (-5943831573794995970) (by decide +kernel) eb61_s34 eb61_s38 eb61_s39
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb61_s41 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5902; r.1 = true ∧ (-1072136382914253452) ≤ r.2.1 := by decide +kernel
private theorem eb61_s42 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5918; r.1 = true ∧ (-1149683081068005690) ≤ r.2.1 := by decide +kernel
private theorem eb61_s43 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 5902 5918; r.1 = true ∧ (-1586353515134326772) ≤ r.2.1 := by decide +kernel
private theorem eb61_s44 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 5901; r.1 = true ∧ (-3808172979116585914) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 5901 5902 5918 (-1072136382914253452) (-1149683081068005690) (-1586353515134326772) (by decide +kernel) eb61_s41 eb61_s42 eb61_s43
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb61_s45 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5935; r.1 = true ∧ (-1353375794228518624) ≤ r.2.1 := by decide +kernel
private theorem eb61_s46 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5951; r.1 = true ∧ (-1944499023998681004) ≤ r.2.1 := by decide +kernel
private theorem eb61_s47 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 5935 5951; r.1 = true ∧ (-2310191379189663190) ≤ r.2.1 := by decide +kernel
private theorem eb61_s48 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 5934; r.1 = true ∧ (-5608066197416862818) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 5934 5935 5951 (-1353375794228518624) (-1944499023998681004) (-2310191379189663190) (by decide +kernel) eb61_s45 eb61_s46 eb61_s47
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb61_s49 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 5901 5934; r.1 = true ∧ (-6114680039795912704) ≤ r.2.1 := by decide +kernel
private theorem eb61_s50 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 5900; r.1 = true ∧ (-15530919216329361436) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 5900 5901 5934 (-3808172979116585914) (-5608066197416862818) (-6114680039795912704) (by decide +kernel) eb61_s44 eb61_s48 eb61_s49
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb61_s51 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 5833 5900; r.1 = true ∧ (-17855623891688097258) ≤ r.2.1 := by decide +kernel
private theorem eb61_s52 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 5832; r.1 = true ∧ (-48437452554789670968) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 5832 5833 5900 (-15050909446772212274) (-15530919216329361436) (-17855623891688097258) (by decide +kernel) eb61_s40 eb61_s50 eb61_s51
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb61_s53 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 5698 5832; r.1 = true ∧ (-44725335143690839854812) ≤ r.2.1 := by decide +kernel
def energyBlock61Lo : Int := (-42182492511171709621540728)
theorem energyBlock61_ok : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 64 5697; r.1 = true ∧ energyBlock61Lo ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 63 5697 5698 5832 (-42137718738575463992014948) (-48437452554789670968) (-44725335143690839854812) (by decide +kernel) eb61_s30 eb61_s52 eb61_s53
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

private theorem eb06_s0 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 5 546; r.1 = true ∧ (-3583666598932943139978860196) ≤ r.2.1 := by decide +kernel
private theorem eb06_s1 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 276 547; r.1 = true ∧ (-1147073991734488834411045586) ≤ r.2.1 := by decide +kernel
private theorem eb06_s2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 410 548; r.1 = true ∧ (-16476506205252245372745424) ≤ r.2.1 := by decide +kernel
private theorem eb06_s3 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 410 614; r.1 = true ∧ (-352148534492811958148645826) ≤ r.2.1 := by decide +kernel
private theorem eb06_s4 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 410 547; r.1 = true ∧ (-368625040698064203521391250) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 59 410 547 548 614 (-16476506205252245372745424) (-352148534492811958148645826) (by decide +kernel) eb06_s2 eb06_s3
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb06_s5 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 275 547; r.1 = true ∧ (-1515699032432553037932436836) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 60 275 547 276 410 (-1147073991734488834411045586) (-368625040698064203521391250) (by decide +kernel) eb06_s1 eb06_s4
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb06_s6 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 275 681; r.1 = true ∧ (-1504525338709062565214303776) ≤ r.2.1 := by decide +kernel
private theorem eb06_s7 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 275 546; r.1 = true ∧ (-3020224371141615603146740612) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 61 275 546 547 681 (-1515699032432553037932436836) (-1504525338709062565214303776) (by decide +kernel) eb06_s5 eb06_s6
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb06_s8 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 4 546; r.1 = true ∧ (-6603890970074558743125600808) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 62 4 546 5 275 (-3583666598932943139978860196) (-3020224371141615603146740612) (by decide +kernel) eb06_s0 eb06_s7
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb06_s9 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 4 816; r.1 = true ∧ (-5055843659761565935765205832) ≤ r.2.1 := by decide +kernel
def energyBlock06Lo : Int := (-11659734629836124678890806640)
theorem energyBlock06_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 4 545; r.1 = true ∧ energyBlock06Lo ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 63 4 545 546 816 (-6603890970074558743125600808) (-5055843659761565935765205832) (by decide +kernel) eb06_s8 eb06_s9
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

private theorem eb05_s0 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 547 817; r.1 = true ∧ (-1169007751993544420713553046) ≤ r.2.1 := by decide +kernel
private theorem eb05_s1 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 682 818; r.1 = true ∧ (-490333094643073164446746144) ≤ r.2.1 := by decide +kernel
private theorem eb05_s2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 749 819; r.1 = true ∧ (-5210326459923738233821976) ≤ r.2.1 := by decide +kernel
private theorem eb05_s3 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 749 851; r.1 = true ∧ (-810345950808962380536097748) ≤ r.2.1 := by decide +kernel
private theorem eb05_s4 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 749 818; r.1 = true ∧ (-815556277268886118769919724) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 59 749 818 819 851 (-5210326459923738233821976) (-810345950808962380536097748) (by decide +kernel) eb05_s2 eb05_s3
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb05_s5 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 681 818; r.1 = true ∧ (-1305889371911959283216665868) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 60 681 818 682 749 (-490333094643073164446746144) (-815556277268886118769919724) (by decide +kernel) eb05_s1 eb05_s4
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb05_s6 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 681 884; r.1 = true ∧ (-442957588291305105043855332) ≤ r.2.1 := by decide +kernel
private theorem eb05_s7 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 681 817; r.1 = true ∧ (-1748846960203264388260521200) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 61 681 817 818 884 (-1305889371911959283216665868) (-442957588291305105043855332) (by decide +kernel) eb05_s5 eb05_s6
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb05_s8 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 546 817; r.1 = true ∧ (-2917854712196808808974074246) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 62 546 817 547 681 (-1169007751993544420713553046) (-1748846960203264388260521200) (by decide +kernel) eb05_s0 eb05_s7
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb05_s9 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 546 951; r.1 = true ∧ (-1844582807678339324236551792) ≤ r.2.1 := by decide +kernel
def energyBlock05Lo : Int := (-4762437519875148133210626038)
theorem energyBlock05_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 546 816; r.1 = true ∧ energyBlock05Lo ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 63 546 816 817 951 (-2917854712196808808974074246) (-1844582807678339324236551792) (by decide +kernel) eb05_s8 eb05_s9
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

private theorem eb16_s0 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 1088 1359; r.1 = true ∧ (-467384788684212734691434252) ≤ r.2.1 := by decide +kernel
private theorem eb16_s1 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 1088 1493; r.1 = true ∧ (-1101688988000543640048521804) ≤ r.2.1 := by decide +kernel
def energyBlock16Lo : Int := (-1569073776684756374739956056)
theorem energyBlock16_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 1088 1358; r.1 = true ∧ energyBlock16Lo ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 63 1088 1358 1359 1493 (-467384788684212734691434252) (-1101688988000543640048521804) (by decide +kernel) eb16_s0 eb16_s1
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

end Trace86.Cert

module

public import Trace86.Cert.Tree
import Trace86.Cert.Energy09

@[expose] public section

namespace Trace86.Cert

open Trace86.Fmm

private theorem eb70_s0 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6787; r.1 = true ∧ (-17259786525340994754845765) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb70_s1 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6794; r.1 = true ∧ (-18358321674265610130635636) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb70_s2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 6787 6794; r.1 = true ∧ (-26850376008433486120532850) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb70_s3 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6786; r.1 = true ∧ (-62468484208040091006014251) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 6786 6787 6794 (-17259786525340994754845765) (-18358321674265610130635636) (-26850376008433486120532850) (by decide +kernel) eb70_s0 eb70_s1 eb70_s2
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb70_s4 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6802; r.1 = true ∧ (-19101646180083628898602248) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb70_s5 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6809; r.1 = true ∧ (-24319622521225525012503161) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb70_s6 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 6802 6809; r.1 = true ∧ (-32383181947901228385339946) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb70_s7 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6801; r.1 = true ∧ (-75804450649210382296445355) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 6801 6802 6809 (-19101646180083628898602248) (-24319622521225525012503161) (-32383181947901228385339946) (by decide +kernel) eb70_s4 eb70_s5 eb70_s6
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb70_s8 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 6786 6801; r.1 = true ∧ (-98849945338757830367652586) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb70_s9 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 6785; r.1 = true ∧ (-237122880196008303670112192) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 6785 6786 6801 (-62468484208040091006014251) (-75804450649210382296445355) (-98849945338757830367652586) (by decide +kernel) eb70_s3 eb70_s7 eb70_s8
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb70_s10 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6819; r.1 = true ∧ (-19963714338056469681483038) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb70_s11 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6826; r.1 = true ∧ (-24985926131370086859496128) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb70_s12 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 6819 6826; r.1 = true ∧ (-33555666691129051589044104) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb70_s13 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6818; r.1 = true ∧ (-78505307160555608130023270) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 6818 6819 6826 (-19963714338056469681483038) (-24985926131370086859496128) (-33555666691129051589044104) (by decide +kernel) eb70_s10 eb70_s11 eb70_s12
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb70_s14 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6835; r.1 = true ∧ (-20265145976279329892361614) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb70_s15 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6842; r.1 = true ∧ (-25141279159318758603297327) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb70_s16 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 6835 6842; r.1 = true ∧ (-33912946808005064610152306) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb70_s17 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6834; r.1 = true ∧ (-79319371943603153105811247) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 6834 6835 6842 (-20265145976279329892361614) (-25141279159318758603297327) (-33912946808005064610152306) (by decide +kernel) eb70_s14 eb70_s15 eb70_s16
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb70_s18 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 6818 6834; r.1 = true ∧ (-113026158319785649300455838) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb70_s19 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 6817; r.1 = true ∧ (-270850837423944410536290355) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 6817 6818 6834 (-78505307160555608130023270) (-79319371943603153105811247) (-113026158319785649300455838) (by decide +kernel) eb70_s13 eb70_s17 eb70_s18
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb70_s20 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 6785 6817; r.1 = true ∧ (-340404923010599541340796616) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb70_s21 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 6784; r.1 = true ∧ (-848378640630552255547199163) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 6784 6785 6817 (-237122880196008303670112192) (-270850837423944410536290355) (-340404923010599541340796616) (by decide +kernel) eb70_s9 eb70_s19 eb70_s20
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb70_s22 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6853; r.1 = true ∧ (-20243052703002415733106652) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb70_s23 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6860; r.1 = true ∧ (-6295061736656437761104750) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb70_s24 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 6853 6860; r.1 = true ∧ (-17198157617506678690662430) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb70_s25 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6852; r.1 = true ∧ (-43736272057165532184873832) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 6852 6853 6860 (-20243052703002415733106652) (-6295061736656437761104750) (-17198157617506678690662430) (by decide +kernel) eb70_s22 eb70_s23 eb70_s24
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb70_s26 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6869; r.1 = true ∧ (-556857385116029464210046) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb70_s27 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6876; r.1 = true ∧ (-35201284053194879756603) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb70_s28 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 6869 6876; r.1 = true ∧ (-227654096483638249887798) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb70_s29 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6868; r.1 = true ∧ (-819712765652862593854447) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 6868 6869 6876 (-556857385116029464210046) (-35201284053194879756603) (-227654096483638249887798) (by decide +kernel) eb70_s26 eb70_s27 eb70_s28
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb70_s30 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 6852 6868; r.1 = true ∧ (-8704475164924474375885846) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb70_s31 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 6851; r.1 = true ∧ (-53260459987742869154614125) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 6851 6852 6868 (-43736272057165532184873832) (-819712765652862593854447) (-8704475164924474375885846) (by decide +kernel) eb70_s25 eb70_s29 eb70_s30
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb70_s32 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6885; r.1 = true ∧ (-3842611586502506224411) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb70_s33 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6901; r.1 = true ∧ (-28372022514299350246) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb70_s34 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 6885 6901; r.1 = true ∧ (-541753118798173929420) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb70_s35 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 6884; r.1 = true ∧ (-4412736727814979504077) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 6884 6885 6901 (-3842611586502506224411) (-28372022514299350246) (-541753118798173929420) (by decide +kernel) eb70_s32 eb70_s33 eb70_s34
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb70_s36 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 6851 6884; r.1 = true ∧ (-639758726402346252567650) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb70_s37 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 6850; r.1 = true ∧ (-53904631450873030386685852) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 6850 6851 6884 (-53260459987742869154614125) (-4412736727814979504077) (-639758726402346252567650) (by decide +kernel) eb70_s31 eb70_s35 eb70_s36
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb70_s38 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 6784 6850; r.1 = true ∧ (-272959763864855731661317474) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb70_s39 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 6783; r.1 = true ∧ (-1175243035946281017595202489) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 6783 6784 6850 (-848378640630552255547199163) (-53904631450873030386685852) (-272959763864855731661317474) (by decide +kernel) eb70_s21 eb70_s37 eb70_s38
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb70_s40 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6921; r.1 = true ∧ (-549911164284773210064) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb70_s41 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6928; r.1 = true ∧ (-16476569420169555197900) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb70_s42 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 6921 6928; r.1 = true ∧ (-5074072449092795989028) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb70_s43 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6920; r.1 = true ∧ (-22100553033547124396992) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 6920 6921 6928 (-549911164284773210064) (-16476569420169555197900) (-5074072449092795989028) (by decide +kernel) eb70_s40 eb70_s41 eb70_s42
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb70_s44 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6937; r.1 = true ∧ (-113473265008290638070292) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb70_s45 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6944; r.1 = true ∧ (-2538554468550316103120338) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb70_s46 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 6937 6944; r.1 = true ∧ (-847571840786994449075004) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb70_s47 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6936; r.1 = true ∧ (-3499599574345601190265634) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 6936 6937 6944 (-113473265008290638070292) (-2538554468550316103120338) (-847571840786994449075004) (by decide +kernel) eb70_s44 eb70_s45 eb70_s46
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb70_s48 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 6920 6936; r.1 = true ∧ (-425927913243661966634782) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb70_s49 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 6919; r.1 = true ∧ (-3947628040622810281297408) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 6919 6920 6936 (-22100553033547124396992) (-3499599574345601190265634) (-425927913243661966634782) (by decide +kernel) eb70_s43 eb70_s47 eb70_s48
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb70_s50 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6954; r.1 = true ∧ (-15694585770672781302605047) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb70_s51 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6961; r.1 = true ∧ (-24697093665593416815350127) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb70_s52 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 6954 6961; r.1 = true ∧ (-29669781457899891970761910) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb70_s53 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6953; r.1 = true ∧ (-70061460894166090088717084) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 6953 6954 6961 (-15694585770672781302605047) (-24697093665593416815350127) (-29669781457899891970761910) (by decide +kernel) eb70_s50 eb70_s51 eb70_s52
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb70_s54 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6970; r.1 = true ∧ (-19768888262880039386235439) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb70_s55 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6977; r.1 = true ∧ (-24257669240981005327000801) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb70_s56 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 6970 6977; r.1 = true ∧ (-32901658763704716951112564) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb70_s57 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6969; r.1 = true ∧ (-76928216267565761664348804) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 6969 6970 6977 (-19768888262880039386235439) (-24257669240981005327000801) (-32901658763704716951112564) (by decide +kernel) eb70_s54 eb70_s55 eb70_s56
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb70_s58 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 6953 6969; r.1 = true ∧ (-105392638775160466826002714) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb70_s59 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 6952; r.1 = true ∧ (-252382315936892318579068602) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 6952 6953 6969 (-70061460894166090088717084) (-76928216267565761664348804) (-105392638775160466826002714) (by decide +kernel) eb70_s53 eb70_s57 eb70_s58
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb70_s60 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 6919 6952; r.1 = true ∧ (-42535142648943368997086056) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb70_s61 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 6918; r.1 = true ∧ (-298865086626458497857452066) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 6918 6919 6952 (-3947628040622810281297408) (-252382315936892318579068602) (-42535142648943368997086056) (by decide +kernel) eb70_s49 eb70_s59 eb70_s60
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb70_s62 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6988; r.1 = true ∧ (-19345785424532493825447568) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb70_s63 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6995; r.1 = true ∧ (-23580132329771903385715071) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb70_s64 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 6988 6995; r.1 = true ∧ (-32092453829530775739276734) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb70_s65 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6987; r.1 = true ∧ (-75018371583835172950439373) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 6987 6988 6995 (-19345785424532493825447568) (-23580132329771903385715071) (-32092453829530775739276734) (by decide +kernel) eb70_s62 eb70_s63 eb70_s64
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb70_s66 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7004; r.1 = true ∧ (-18220005839902873790131546) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb70_s67 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7011; r.1 = true ∧ (-2456012122303452291006632) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb70_s68 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 7004 7011; r.1 = true ∧ (-10187847663699859792257302) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb70_s69 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7003; r.1 = true ∧ (-30863865625906185873395480) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 7003 7004 7011 (-18220005839902873790131546) (-2456012122303452291006632) (-10187847663699859792257302) (by decide +kernel) eb70_s66 eb70_s67 eb70_s68
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb70_s70 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 6987 7003; r.1 = true ∧ (-69897585509090868617444586) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb70_s71 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 6986; r.1 = true ∧ (-175779822718832227441279439) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 6986 6987 7003 (-75018371583835172950439373) (-30863865625906185873395480) (-69897585509090868617444586) (by decide +kernel) eb70_s65 eb70_s69 eb70_s70
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb70_s72 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7021; r.1 = true ∧ (-71349871627438432197417) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb70_s73 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7028; r.1 = true ∧ (-4698355610673966504032) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb70_s74 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 7021 7028; r.1 = true ∧ (-30308618321064981405414) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb70_s75 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7020; r.1 = true ∧ (-106356845559177380106863) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 7020 7021 7028 (-71349871627438432197417) (-4698355610673966504032) (-30308618321064981405414) (by decide +kernel) eb70_s72 eb70_s73 eb70_s74
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb70_s76 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7036; r.1 = true ∧ (-82283632152580060590) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb70_s77 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 7020 7036; r.1 = true ∧ (-4817766863403838663102) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb70_s78 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 7019; r.1 = true ∧ (-111256896054733798830555) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 7019 7020 7036 (-106356845559177380106863) (-82283632152580060590) (-4817766863403838663102) (by decide +kernel) eb70_s75 eb70_s76 eb70_s77
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb70_s79 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 6986 7019; r.1 = true ∧ (-5686945718389630531149386) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb70_s80 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 6985; r.1 = true ∧ (-181578025333276591771259380) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 6985 6986 7019 (-175779822718832227441279439) (-111256896054733798830555) (-5686945718389630531149386) (by decide +kernel) eb70_s71 eb70_s78 eb70_s79
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb70_s81 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 6918 6985; r.1 = true ∧ (-313677915608411828072155958) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb70_s82 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 6917; r.1 = true ∧ (-794121027568146917700867404) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 6917 6918 6985 (-298865086626458497857452066) (-181578025333276591771259380) (-313677915608411828072155958) (by decide +kernel) eb70_s61 eb70_s80 eb70_s81
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb70_s83 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 6784 6917; r.1 = true ∧ (-884412814914877126120769168) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb70_s84 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 6850 6919; r.1 = true ∧ (-20737449088833256966818844) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb70_s85 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 6850 6952; r.1 = true ∧ (-150092538109057850501324358) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb70_s86 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 6850 6918; r.1 = true ∧ (-170829987197891107468143202) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 60 6850 6918 6919 6952 (-20737449088833256966818844) (-150092538109057850501324358) (by decide +kernel) eb70_s84 eb70_s85
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb70_s87 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 6850 6985; r.1 = true ∧ (-90778756173632886920661544) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb70_s88 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 6850 6917; r.1 = true ∧ (-261608743371523994388804746) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 61 6850 6917 6918 6985 (-170829987197891107468143202) (-90778756173632886920661544) (by decide +kernel) eb70_s86 eb70_s87
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb70_s89 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 6783 6917; r.1 = true ∧ (-1146021558286401120509573914) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 62 6783 6917 6784 6850 (-884412814914877126120769168) (-261608743371523994388804746) (by decide +kernel) eb70_s83 eb70_s88
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
def energyBlock70Lo : Int := (-3115385621800829055805643807)
theorem energyBlock70_ok : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 64 6782; r.1 = true ∧ energyBlock70Lo ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 63 6782 6783 6917 (-1175243035946281017595202489) (-794121027568146917700867404) (-1146021558286401120509573914) (by decide +kernel) eb70_s39 eb70_s82 eb70_s89
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

private theorem eb61_s0 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5701; r.1 = true ∧ (-3678067817293595565113) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb61_s1 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5716; r.1 = true ∧ (-21618232885416906984) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb61_s2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 5701 5716; r.1 = true ∧ (-483364942643274637314) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb61_s3 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 5700; r.1 = true ∧ (-4183050992822287109411) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 5700 5701 5716 (-3678067817293595565113) (-21618232885416906984) (-483364942643274637314) (by decide +kernel) eb61_s0 eb61_s1 eb61_s2
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb61_s4 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5733; r.1 = true ∧ (-119771003362444359071) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb61_s5 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5750; r.1 = true ∧ (-3064379832493587671592) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb61_s6 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5757; r.1 = true ∧ (-233588464353114880301908) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb61_s7 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 5750 5757; r.1 = true ∧ (-43187209272930926433136) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb61_s8 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5749; r.1 = true ∧ (-279840053458539394406636) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 5749 5750 5757 (-3064379832493587671592) (-233588464353114880301908) (-43187209272930926433136) (by decide +kernel) eb61_s5 eb61_s6 eb61_s7
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb61_s9 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 5733 5749; r.1 = true ∧ (-9108041664419730293280) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb61_s10 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 5732; r.1 = true ∧ (-289067866126321569058987) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 5732 5733 5749 (-119771003362444359071) (-279840053458539394406636) (-9108041664419730293280) (by decide +kernel) eb61_s4 eb61_s8 eb61_s9
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb61_s11 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 5700 5732; r.1 = true ∧ (-49189129419068064314636) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb61_s12 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 5699; r.1 = true ∧ (-342440046538211920483034) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 5699 5700 5732 (-4183050992822287109411) (-289067866126321569058987) (-49189129419068064314636) (by decide +kernel) eb61_s3 eb61_s10 eb61_s11
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb61_s13 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5768; r.1 = true ∧ (-2461917994784498512100704) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb61_s14 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5775; r.1 = true ∧ (-12720452579691157912578493) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb61_s15 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 5768 5775; r.1 = true ∧ (-8567660430765209597967480) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb61_s16 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5767; r.1 = true ∧ (-23750031005240866022646677) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 5767 5768 5775 (-2461917994784498512100704) (-12720452579691157912578493) (-8567660430765209597967480) (by decide +kernel) eb61_s13 eb61_s14 eb61_s15
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb61_s17 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5784; r.1 = true ∧ (-1757624108289035308049707) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb61_s18 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5791; r.1 = true ∧ (-32544279568757382631667) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb61_s19 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 5784 5791; r.1 = true ∧ (-364398331828095545644908) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb61_s20 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5783; r.1 = true ∧ (-2154566719685888236326282) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 5783 5784 5791 (-1757624108289035308049707) (-32544279568757382631667) (-364398331828095545644908) (by decide +kernel) eb61_s17 eb61_s18 eb61_s19
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb61_s21 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 5767 5783; r.1 = true ∧ (-10635146485165965110055136) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb61_s22 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 5766; r.1 = true ∧ (-36539744210092719369028095) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 5766 5767 5783 (-23750031005240866022646677) (-2154566719685888236326282) (-10635146485165965110055136) (by decide +kernel) eb61_s16 eb61_s20 eb61_s21
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb61_s23 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5800; r.1 = true ∧ (-137356295982026349070) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb61_s24 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5816; r.1 = true ∧ (-4569307315173110847) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb61_s25 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 5800 5816; r.1 = true ∧ (-36833128981108298158) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb61_s26 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 5799; r.1 = true ∧ (-178758732278307758075) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 5799 5800 5816 (-137356295982026349070) (-4569307315173110847) (-36833128981108298158) (by decide +kernel) eb61_s23 eb61_s24 eb61_s25
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb61_s27 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 5766 5799; r.1 = true ∧ (-105403683306208427767712) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb61_s28 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 5765; r.1 = true ∧ (-36645326652131206104553882) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 5765 5766 5799 (-36539744210092719369028095) (-178758732278307758075) (-105403683306208427767712) (by decide +kernel) eb61_s22 eb61_s26 eb61_s27
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb61_s29 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 5699 5765; r.1 = true ∧ (-5149952039940680587895500) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb61_s30 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 5698; r.1 = true ∧ (-42137718738610098612932416) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 5698 5699 5765 (-342440046538211920483034) (-36645326652131206104553882) (-5149952039940680587895500) (by decide +kernel) eb61_s12 eb61_s28 eb61_s29
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb61_s31 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5835; r.1 = true ∧ (-1812179939341100024) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb61_s32 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5851; r.1 = true ∧ (-1316578909218930617) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb61_s33 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 5835 5851; r.1 = true ∧ (-2201068661405728000) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb61_s34 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 5834; r.1 = true ∧ (-5329827509965758641) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 5834 5835 5851 (-1812179939341100024) (-1316578909218930617) (-2201068661405728000) (by decide +kernel) eb61_s31 eb61_s32 eb61_s33
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb61_s35 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5868; r.1 = true ∧ (-1135400512469032525) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb61_s36 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5884; r.1 = true ∧ (-1068221365890775110) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb61_s37 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 5868 5884; r.1 = true ∧ (-1573628516249489608) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb61_s38 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 5867; r.1 = true ∧ (-3777250394609297243) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 5867 5868 5884 (-1135400512469032525) (-1068221365890775110) (-1573628516249489608) (by decide +kernel) eb61_s35 eb61_s36 eb61_s37
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb61_s39 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 5834 5867; r.1 = true ∧ (-5943831759721678302) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb61_s40 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 5833; r.1 = true ∧ (-15050909664296734186) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 5833 5834 5867 (-5329827509965758641) (-3777250394609297243) (-5943831759721678302) (by decide +kernel) eb61_s34 eb61_s38 eb61_s39
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb61_s41 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5902; r.1 = true ∧ (-1072136385365709574) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb61_s42 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5918; r.1 = true ∧ (-1149683083519461864) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb61_s43 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 5902 5918; r.1 = true ∧ (-1586353522681223082) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb61_s44 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 5901; r.1 = true ∧ (-3808172991566394520) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 5901 5902 5918 (-1072136385365709574) (-1149683083519461864) (-1586353522681223082) (by decide +kernel) eb61_s41 eb61_s42 eb61_s43
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb61_s45 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5935; r.1 = true ∧ (-1353375796679974712) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb61_s46 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5951; r.1 = true ∧ (-1944499027288067110) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb61_s47 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 5935 5951; r.1 = true ∧ (-2310191392686794972) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb61_s48 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 5934; r.1 = true ∧ (-5608066216654836794) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 5934 5935 5951 (-1353375796679974712) (-1944499027288067110) (-2310191392686794972) (by decide +kernel) eb61_s45 eb61_s46 eb61_s47
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb61_s49 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 5901 5934; r.1 = true ∧ (-6114680225722591738) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb61_s50 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 5900; r.1 = true ∧ (-15530919433943823052) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 5900 5901 5934 (-3808172991566394520) (-5608066216654836794) (-6114680225722591738) (by decide +kernel) eb61_s44 eb61_s48 eb61_s49
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb61_s51 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 5833 5900; r.1 = true ∧ (-17855624447490498400) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb61_s52 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 5832; r.1 = true ∧ (-48437453545731055638) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 5832 5833 5900 (-15050909664296734186) (-15530919433943823052) (-17855624447490498400) (by decide +kernel) eb61_s40 eb61_s50 eb61_s51
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb61_s53 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 5698 5832; r.1 = true ∧ (-44725335160678262108536) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
def energyBlock61Lo : Int := (-42182492511224322606096590)
theorem energyBlock61_ok : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 64 5697; r.1 = true ∧ energyBlock61Lo ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 63 5697 5698 5832 (-42137718738610098612932416) (-48437453545731055638) (-44725335160678262108536) (by decide +kernel) eb61_s30 eb61_s52 eb61_s53
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

private theorem eb06_s0 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 5 546; r.1 = true ∧ (-3583666598933005680660656918) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb06_s1 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 276 547; r.1 = true ∧ (-1147073991734514307438033460) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb06_s2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 410 548; r.1 = true ∧ (-16476506205270156551550458) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb06_s3 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 410 614; r.1 = true ∧ (-352148534492848827578755786) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb06_s4 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 410 547; r.1 = true ∧ (-368625040698118984130306244) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 59 410 547 548 614 (-16476506205270156551550458) (-352148534492848827578755786) (by decide +kernel) eb06_s2 eb06_s3
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb06_s5 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 275 547; r.1 = true ∧ (-1515699032432633291568339704) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 60 275 547 276 410 (-1147073991734514307438033460) (-368625040698118984130306244) (by decide +kernel) eb06_s1 eb06_s4
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb06_s6 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 275 681; r.1 = true ∧ (-1504525338709093862631913996) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb06_s7 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 275 546; r.1 = true ∧ (-3020224371141727154200253700) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 61 275 546 547 681 (-1515699032432633291568339704) (-1504525338709093862631913996) (by decide +kernel) eb06_s5 eb06_s6
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb06_s8 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 4 546; r.1 = true ∧ (-6603890970074732834860910618) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 62 4 546 5 275 (-3583666598933005680660656918) (-3020224371141727154200253700) (by decide +kernel) eb06_s0 eb06_s7
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb06_s9 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 4 816; r.1 = true ∧ (-5055843659761654346004484230) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
def energyBlock06Lo : Int := (-11659734629836387180865394848)
theorem energyBlock06_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 4 545; r.1 = true ∧ energyBlock06Lo ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 63 4 545 546 816 (-6603890970074732834860910618) (-5055843659761654346004484230) (by decide +kernel) eb06_s8 eb06_s9
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

private theorem eb05_s0 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 547 817; r.1 = true ∧ (-1169007751993565464467578076) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb05_s1 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 682 818; r.1 = true ∧ (-490333094643081275736106728) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb05_s2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 749 819; r.1 = true ∧ (-5210326459931462425115194) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb05_s3 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 749 851; r.1 = true ∧ (-810345950808986081133910862) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb05_s4 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 749 818; r.1 = true ∧ (-815556277268917543559026056) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 59 749 818 819 851 (-5210326459931462425115194) (-810345950808986081133910862) (by decide +kernel) eb05_s2 eb05_s3
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb05_s5 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 681 818; r.1 = true ∧ (-1305889371911998819295132784) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 60 681 818 682 749 (-490333094643081275736106728) (-815556277268917543559026056) (by decide +kernel) eb05_s1 eb05_s4
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb05_s6 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 681 884; r.1 = true ∧ (-442957588291319486654073900) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb05_s7 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 681 817; r.1 = true ∧ (-1748846960203318305949206684) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 61 681 817 818 884 (-1305889371911998819295132784) (-442957588291319486654073900) (by decide +kernel) eb05_s5 eb05_s6
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb05_s8 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 546 817; r.1 = true ∧ (-2917854712196883770416784760) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 62 546 817 547 681 (-1169007751993565464467578076) (-1748846960203318305949206684) (by decide +kernel) eb05_s0 eb05_s7
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb05_s9 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 546 951; r.1 = true ∧ (-1844582807678365450512352816) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
def energyBlock05Lo : Int := (-4762437519875249220929137576)
theorem energyBlock05_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 546 816; r.1 = true ∧ energyBlock05Lo ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 63 546 816 817 951 (-2917854712196883770416784760) (-1844582807678365450512352816) (by decide +kernel) eb05_s8 eb05_s9
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

private theorem eb16_s0 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 1088 1359; r.1 = true ∧ (-467384788684265887144201716) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb16_s1 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 1088 1493; r.1 = true ∧ (-1101688988000588870357103048) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
def energyBlock16Lo : Int := (-1569073776684854757501304764)
theorem energyBlock16_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 1088 1358; r.1 = true ∧ energyBlock16Lo ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 63 1088 1358 1359 1493 (-467384788684265887144201716) (-1101688988000588870357103048) (by decide +kernel) eb16_s0 eb16_s1
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

end Trace86.Cert

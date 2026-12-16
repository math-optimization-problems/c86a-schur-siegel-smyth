module

public import Trace86.Cert.Tree
import Trace86.Cert.Energy01

@[expose] public section

namespace Trace86.Cert

open Trace86.Fmm

private theorem eb40_s0 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3531; r.1 = true ∧ (-48311016016798215637863) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb40_s1 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3547; r.1 = true ∧ (-799175173760220170424457) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb40_s2 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3554; r.1 = true ∧ (-5169021347186909180647322) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb40_s3 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 3547 3554; r.1 = true ∧ (-3266883078469906845987578) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb40_s4 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3546; r.1 = true ∧ (-9235079599417036197059357) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 3546 3547 3554 (-799175173760220170424457) (-5169021347186909180647322) (-3266883078469906845987578) (by decide +kernel) eb40_s1 eb40_s2 eb40_s3
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb40_s5 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 3531 3546; r.1 = true ∧ (-1021255422591628223787292) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb40_s6 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 3530; r.1 = true ∧ (-10304646038025462636484512) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 3530 3531 3546 (-48311016016798215637863) (-9235079599417036197059357) (-1021255422591628223787292) (by decide +kernel) eb40_s0 eb40_s4 eb40_s5
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb40_s7 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3564; r.1 = true ∧ (-7183783245979985221327299) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb40_s8 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3571; r.1 = true ∧ (-3744469857329366061832333) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb40_s9 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 3564 3571; r.1 = true ∧ (-8298327026479635130567272) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb40_s10 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3563; r.1 = true ∧ (-19226580129788986413726904) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 3563 3564 3571 (-7183783245979985221327299) (-3744469857329366061832333) (-8298327026479635130567272) (by decide +kernel) eb40_s7 eb40_s8 eb40_s9
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb40_s11 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3580; r.1 = true ∧ (-461710626246307313336856) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb40_s12 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3587; r.1 = true ∧ (-19528698025609627607201) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb40_s13 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 3580 3587; r.1 = true ∧ (-156755649288530025854080) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb40_s14 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3579; r.1 = true ∧ (-637994973560446966798137) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 3579 3580 3587 (-461710626246307313336856) (-19528698025609627607201) (-156755649288530025854080) (by decide +kernel) eb40_s11 eb40_s12 eb40_s13
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb40_s15 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 3563 3579; r.1 = true ∧ (-5417582872545383047553726) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb40_s16 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 3562; r.1 = true ∧ (-25282157975894816428078767) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 3562 3563 3579 (-19226580129788986413726904) (-637994973560446966798137) (-5417582872545383047553726) (by decide +kernel) eb40_s10 eb40_s14 eb40_s15
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb40_s17 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 3530 3562; r.1 = true ∧ (-25162642652216116124043670) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb40_s18 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 3529; r.1 = true ∧ (-60749446666136395188606949) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 3529 3530 3562 (-10304646038025462636484512) (-25282157975894816428078767) (-25162642652216116124043670) (by decide +kernel) eb40_s6 eb40_s16 eb40_s17
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb40_s19 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3597; r.1 = true ∧ (-434618973133810424930) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb40_s20 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3613; r.1 = true ∧ (-76641190173190889096) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb40_s21 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 3597 3613; r.1 = true ∧ (-262519272091719333314) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb40_s22 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 3596; r.1 = true ∧ (-773779435398720647340) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 3596 3597 3613 (-434618973133810424930) (-76641190173190889096) (-262519272091719333314) (by decide +kernel) eb40_s19 eb40_s20 eb40_s21
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb40_s23 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3631; r.1 = true ∧ (-2896265334167460527161) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb40_s24 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3638; r.1 = true ∧ (-42685043662279013888631) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb40_s25 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 3631 3638; r.1 = true ∧ (-18885404644819651421422) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb40_s26 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3630; r.1 = true ∧ (-64466713641266125837214) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 3630 3631 3638 (-2896265334167460527161) (-42685043662279013888631) (-18885404644819651421422) (by decide +kernel) eb40_s23 eb40_s24 eb40_s25
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb40_s27 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3647; r.1 = true ∧ (-529723466241557765598467) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb40_s28 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3654; r.1 = true ∧ (-6188351062672855317036934) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb40_s29 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 3647 3654; r.1 = true ∧ (-2892460049224761322086056) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb40_s30 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3646; r.1 = true ∧ (-9610534578139174404721457) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 3646 3647 3654 (-529723466241557765598467) (-6188351062672855317036934) (-2892460049224761322086056) (by decide +kernel) eb40_s27 eb40_s28 eb40_s29
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb40_s31 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 3630 3646; r.1 = true ∧ (-1208076110303953500162162) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb40_s32 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 3629; r.1 = true ∧ (-10883077402084394030720833) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 3629 3630 3646 (-64466713641266125837214) (-9610534578139174404721457) (-1208076110303953500162162) (by decide +kernel) eb40_s26 eb40_s30 eb40_s31
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb40_s33 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 3596 3629; r.1 = true ∧ (-135285382433347478599772) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb40_s34 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 3595; r.1 = true ∧ (-11019136563953140229967945) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 3595 3596 3629 (-773779435398720647340) (-10883077402084394030720833) (-135285382433347478599772) (by decide +kernel) eb40_s22 eb40_s32 eb40_s33
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb40_s35 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 3529 3595; r.1 = true ∧ (-38507055782671276546937600) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb40_s36 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 3528; r.1 = true ∧ (-110275639012760811965512494) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 3528 3529 3595 (-60749446666136395188606949) (-11019136563953140229967945) (-38507055782671276546937600) (by decide +kernel) eb40_s18 eb40_s34 eb40_s35
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb40_s37 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3666; r.1 = true ∧ (-27889815943317232669975401) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb40_s38 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3673; r.1 = true ∧ (-84819230002210222262245834) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb40_s39 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 3666 3673; r.1 = true ∧ (-73584649346058761556578766) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb40_s40 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3665; r.1 = true ∧ (-186293695291586216488800001) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 3665 3666 3673 (-27889815943317232669975401) (-84819230002210222262245834) (-73584649346058761556578766) (by decide +kernel) eb40_s37 eb40_s38 eb40_s39
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb40_s41 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3682; r.1 = true ∧ (-15381979130411646221256302) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb40_s42 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3689; r.1 = true ∧ (-5467812845742861111061886) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb40_s43 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 3682 3689; r.1 = true ∧ (-14503063607501519704428624) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb40_s44 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3681; r.1 = true ∧ (-35352855583656027036746812) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 3681 3682 3689 (-15381979130411646221256302) (-5467812845742861111061886) (-14503063607501519704428624) (by decide +kernel) eb40_s41 eb40_s42 eb40_s43
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb40_s45 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 3665 3681; r.1 = true ∧ (-119859449339008610886437702) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb40_s46 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 3664; r.1 = true ∧ (-341506000214250854411984515) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 3664 3665 3681 (-186293695291586216488800001) (-35352855583656027036746812) (-119859449339008610886437702) (by decide +kernel) eb40_s40 eb40_s44 eb40_s45
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb40_s47 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3699; r.1 = true ∧ (-838274155583440135225406) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb40_s48 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3706; r.1 = true ∧ (-62143109392492871701275) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb40_s49 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 3699 3706; r.1 = true ∧ (-376694624933679593092270) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb40_s50 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3698; r.1 = true ∧ (-1277111889909612600018951) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 3698 3699 3706 (-838274155583440135225406) (-62143109392492871701275) (-376694624933679593092270) (by decide +kernel) eb40_s47 eb40_s48 eb40_s49
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb40_s51 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3714; r.1 = true ∧ (-373190762758847806542) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb40_s52 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 3698 3714; r.1 = true ∧ (-33632378056483223994550) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb40_s53 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 3697; r.1 = true ∧ (-1311117458728854671820043) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 3697 3698 3714 (-1277111889909612600018951) (-373190762758847806542) (-33632378056483223994550) (by decide +kernel) eb40_s50 eb40_s51 eb40_s52
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb40_s54 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 3664 3697; r.1 = true ∧ (-28919831190604767419647756) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb40_s55 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 3663; r.1 = true ∧ (-371736948863584476503452314) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 3663 3664 3697 (-341506000214250854411984515) (-1311117458728854671820043) (-28919831190604767419647756) (by decide +kernel) eb40_s46 eb40_s53 eb40_s54
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb40_s56 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3732; r.1 = true ∧ (-62115488971111365144) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb40_s57 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3749; r.1 = true ∧ (-3110248027999269906548) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb40_s58 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3756; r.1 = true ∧ (-33161428509213732947981) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb40_s59 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 3749 3756; r.1 = true ∧ (-17349083686278045000046) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb40_s60 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3748; r.1 = true ∧ (-53620760223491047854575) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 3748 3749 3756 (-3110248027999269906548) (-33161428509213732947981) (-17349083686278045000046) (by decide +kernel) eb40_s57 eb40_s58 eb40_s59
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb40_s61 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 3732 3748; r.1 = true ∧ (-3129977606908899403450) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb40_s62 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 3731; r.1 = true ∧ (-56812853319371058623169) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 3731 3732 3748 (-62115488971111365144) (-53620760223491047854575) (-3129977606908899403450) (by decide +kernel) eb40_s56 eb40_s60 eb40_s61
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb40_s63 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3766; r.1 = true ∧ (-296737548034134448948366) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb40_s64 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3773; r.1 = true ∧ (-5484583875948948072390709) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb40_s65 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 3766 3773; r.1 = true ∧ (-2036926730386929368291806) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb40_s66 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3765; r.1 = true ∧ (-7818248154370011889630881) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 3765 3766 3773 (-296737548034134448948366) (-5484583875948948072390709) (-2036926730386929368291806) (by decide +kernel) eb40_s63 eb40_s64 eb40_s65
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb40_s67 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3782; r.1 = true ∧ (-19965994073488126295059100) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb40_s68 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 3789; r.1 = true ∧ (-24135401034081320972894573) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb40_s69 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 3782 3789; r.1 = true ∧ (-34209198538581796029946564) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb40_s70 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 3781; r.1 = true ∧ (-78310593646151243297900237) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 3781 3782 3789 (-19965994073488126295059100) (-24135401034081320972894573) (-34209198538581796029946564) (by decide +kernel) eb40_s67 eb40_s68 eb40_s69
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb40_s71 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 3765 3781; r.1 = true ∧ (-37485989166295762080911830) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb40_s72 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 3764; r.1 = true ∧ (-123614830966817017268442948) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 3764 3765 3781 (-7818248154370011889630881) (-78310593646151243297900237) (-37485989166295762080911830) (by decide +kernel) eb40_s66 eb40_s70 eb40_s71
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb40_s73 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 3731 3764; r.1 = true ∧ (-3611881383400135668787522) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb40_s74 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 3730; r.1 = true ∧ (-127283525203536523995853639) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 3730 3731 3764 (-56812853319371058623169) (-123614830966817017268442948) (-3611881383400135668787522) (by decide +kernel) eb40_s62 eb40_s72 eb40_s73
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb40_s75 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 3664 3730; r.1 = true ∧ (-290721716403734249930424324) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb40_s76 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 3697 3730; r.1 = true ∧ (-18219870751547932966332096) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb40_s77 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 3663 3730; r.1 = true ∧ (-308941587155282182896756420) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 61 3663 3730 3664 3697 (-290721716403734249930424324) (-18219870751547932966332096) (by decide +kernel) eb40_s75 eb40_s76
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb40_s78 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 3662; r.1 = true ∧ (-807962061222403183396062373) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 3662 3663 3730 (-371736948863584476503452314) (-127283525203536523995853639) (-308941587155282182896756420) (by decide +kernel) eb40_s55 eb40_s74 eb40_s77
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb40_s79 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 3528 3662; r.1 = true ∧ (-412895866118183925919190720) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
def energyBlock40Lo : Int := (-1331133566353347921280765587)
theorem energyBlock40_ok : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 64 3527; r.1 = true ∧ energyBlock40Lo ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 63 3527 3528 3662 (-110275639012760811965512494) (-807962061222403183396062373) (-412895866118183925919190720) (by decide +kernel) eb40_s36 eb40_s78 eb40_s79
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

private theorem eb63_s0 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5972; r.1 = true ∧ (-5314277151570093197) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb63_s1 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5987; r.1 = true ∧ (-185647146668319669709) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb63_s2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 5972 5987; r.1 = true ∧ (-48642082514050554668) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb63_s3 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 5971; r.1 = true ∧ (-239603506333940317574) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 5971 5972 5987 (-5314277151570093197) (-185647146668319669709) (-48642082514050554668) (by decide +kernel) eb63_s0 eb63_s1 eb63_s2
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb63_s4 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6005; r.1 = true ∧ (-4367221607814628504046) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb63_s5 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6012; r.1 = true ∧ (-368637232746393104687018) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb63_s6 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 6005 6012; r.1 = true ∧ (-61678449585747695117548) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb63_s7 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6004; r.1 = true ∧ (-434682903939955428308612) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 6004 6005 6012 (-4367221607814628504046) (-368637232746393104687018) (-61678449585747695117548) (by decide +kernel) eb63_s4 eb63_s5 eb63_s6
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb63_s8 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6021; r.1 = true ∧ (-2707970757136109865191151) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb63_s9 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6028; r.1 = true ∧ (-9313348236676800987916680) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb63_s10 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 6021 6028; r.1 = true ∧ (-7631721143058222933288492) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb63_s11 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6020; r.1 = true ∧ (-19653040136871133786396323) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 6020 6021 6028 (-2707970757136109865191151) (-9313348236676800987916680) (-7631721143058222933288492) (by decide +kernel) eb63_s8 eb63_s9 eb63_s10
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb63_s12 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 6004 6020; r.1 = true ∧ (-4228946596481103712175602) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb63_s13 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 6003; r.1 = true ∧ (-24316669637292192926880537) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 6003 6004 6020 (-434682903939955428308612) (-19653040136871133786396323) (-4228946596481103712175602) (by decide +kernel) eb63_s7 eb63_s11 eb63_s12
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb63_s14 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 5971 6003; r.1 = true ∧ (-98856452882381247182440) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb63_s15 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 5970; r.1 = true ∧ (-24415765693680908114380551) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 5970 5971 6003 (-239603506333940317574) (-24316669637292192926880537) (-98856452882381247182440) (by decide +kernel) eb63_s3 eb63_s13 eb63_s14
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb63_s16 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6039; r.1 = true ∧ (-2272153041572548372248308) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb63_s17 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6046; r.1 = true ∧ (-160917000723174715094998) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb63_s18 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 6039 6046; r.1 = true ∧ (-952641960800014692514934) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb63_s19 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6038; r.1 = true ∧ (-3385712003095737779858240) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 6038 6039 6046 (-2272153041572548372248308) (-160917000723174715094998) (-952641960800014692514934) (by decide +kernel) eb63_s16 eb63_s17 eb63_s18
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb63_s20 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6054; r.1 = true ∧ (-1510864186846438968188) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb63_s21 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 6038 6054; r.1 = true ∧ (-103552975152391406522964) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb63_s22 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 6037; r.1 = true ∧ (-3490775842434975625349392) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 6037 6038 6054 (-3385712003095737779858240) (-1510864186846438968188) (-103552975152391406522964) (by decide +kernel) eb63_s19 eb63_s20 eb63_s21
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb63_s23 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6071; r.1 = true ∧ (-12404872793150014562) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb63_s24 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6087; r.1 = true ∧ (-16357210431069154590) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb63_s25 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 6071 6087; r.1 = true ∧ (-20800337223191614350) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb63_s26 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 6070; r.1 = true ∧ (-49562420447410783502) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 6070 6071 6087 (-12404872793150014562) (-16357210431069154590) (-20800337223191614350) (by decide +kernel) eb63_s23 eb63_s24 eb63_s25
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb63_s27 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 6037 6070; r.1 = true ∧ (-19658596941146799411966) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb63_s28 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 6036; r.1 = true ∧ (-3510484001796569835544860) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 6036 6037 6070 (-3490775842434975625349392) (-49562420447410783502) (-19658596941146799411966) (by decide +kernel) eb63_s22 eb63_s26 eb63_s27
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb63_s29 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 5970 6036; r.1 = true ∧ (-13841221718704502203015936) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb63_s30 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 5969; r.1 = true ∧ (-41767471414181980152941347) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 5969 5970 6036 (-24415765693680908114380551) (-3510484001796569835544860) (-13841221718704502203015936) (by decide +kernel) eb63_s15 eb63_s28 eb63_s29
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb63_s31 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6107; r.1 = true ∧ (-678179257472642873497) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb63_s32 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6114; r.1 = true ∧ (-31904720733475632637823) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb63_s33 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 6107 6114; r.1 = true ∧ (-7656053320988568364962) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb63_s34 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6106; r.1 = true ∧ (-40238953311936843876282) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 6106 6107 6114 (-678179257472642873497) (-31904720733475632637823) (-7656053320988568364962) (by decide +kernel) eb63_s31 eb63_s32 eb63_s33
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb63_s35 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6123; r.1 = true ∧ (-761541877796103642254665) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb63_s36 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6130; r.1 = true ∧ (-5484835028033573275733742) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb63_s37 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 6123 6130; r.1 = true ∧ (-3194574306588080190957390) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb63_s38 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6122; r.1 = true ∧ (-9440951212417757108945797) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 6122 6123 6130 (-761541877796103642254665) (-5484835028033573275733742) (-3194574306588080190957390) (by decide +kernel) eb63_s35 eb63_s36 eb63_s37
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb63_s39 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 6106 6122; r.1 = true ∧ (-909387346699812407999352) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb63_s40 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 6105; r.1 = true ∧ (-10390577512429506360821431) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 6105 6106 6122 (-40238953311936843876282) (-9440951212417757108945797) (-909387346699812407999352) (by decide +kernel) eb63_s34 eb63_s38 eb63_s39
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb63_s41 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6140; r.1 = true ∧ (-14456609360052419274017847) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb63_s42 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6147; r.1 = true ∧ (-25342542757533014441483788) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb63_s43 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 6140 6147; r.1 = true ∧ (-28843060572264791921522728) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb63_s44 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6139; r.1 = true ∧ (-68642212689850225637024363) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 6139 6140 6147 (-14456609360052419274017847) (-25342542757533014441483788) (-28843060572264791921522728) (by decide +kernel) eb63_s41 eb63_s42 eb63_s43
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb63_s45 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6156; r.1 = true ∧ (-21638763687275970852431490) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb63_s46 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6163; r.1 = true ∧ (-8617263124350486244787967) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb63_s47 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 6156 6163; r.1 = true ∧ (-20812090612397466230455894) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb63_s48 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6155; r.1 = true ∧ (-51068117424023923327675351) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 6155 6156 6163 (-21638763687275970852431490) (-8617263124350486244787967) (-20812090612397466230455894) (by decide +kernel) eb63_s45 eb63_s46 eb63_s47
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb63_s49 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 6139 6155; r.1 = true ∧ (-86082569471270134743043454) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb63_s50 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 6138; r.1 = true ∧ (-205792899585144283707743168) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 6138 6139 6155 (-68642212689850225637024363) (-51068117424023923327675351) (-86082569471270134743043454) (by decide +kernel) eb63_s44 eb63_s48 eb63_s49
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb63_s51 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 6105 6138; r.1 = true ∧ (-64160899544462963570518886) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb63_s52 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 6104; r.1 = true ∧ (-280344376642036753639083485) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 6104 6105 6138 (-10390577512429506360821431) (-205792899585144283707743168) (-64160899544462963570518886) (by decide +kernel) eb63_s40 eb63_s50 eb63_s51
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb63_s53 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6174; r.1 = true ∧ (-292795485593879640135991) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb63_s54 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 6181; r.1 = true ∧ (-26429007789106823896194) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb63_s55 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 6174 6181; r.1 = true ∧ (-144190238111057930610936) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb63_s56 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6173; r.1 = true ∧ (-463414731494044394643121) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 6173 6174 6181 (-292795485593879640135991) (-26429007789106823896194) (-144190238111057930610936) (by decide +kernel) eb63_s53 eb63_s54 eb63_s55
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb63_s57 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6189; r.1 = true ∧ (-999912437463509831880) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb63_s58 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 6173 6189; r.1 = true ∧ (-33669111174210841094466) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb63_s59 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 6172; r.1 = true ∧ (-498083755105718745569467) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 6172 6173 6189 (-463414731494044394643121) (-999912437463509831880) (-33669111174210841094466) (by decide +kernel) eb63_s56 eb63_s57 eb63_s58
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb63_s60 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6206; r.1 = true ∧ (-12957131272008389591) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb63_s61 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 6222; r.1 = true ∧ (-120248629073678859799) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb63_s62 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 6206 6222; r.1 = true ∧ (-57994096727297270162) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb63_s63 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 6205; r.1 = true ∧ (-191199857072984519552) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 6205 6206 6222 (-12957131272008389591) (-120248629073678859799) (-57994096727297270162) (by decide +kernel) eb63_s60 eb63_s61 eb63_s62
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb63_s64 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 6172 6205; r.1 = true ∧ (-12603186584761350670198) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb63_s65 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 6171; r.1 = true ∧ (-510878141547553080759217) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 6171 6172 6205 (-498083755105718745569467) (-191199857072984519552) (-12603186584761350670198) (by decide +kernel) eb63_s59 eb63_s63 eb63_s64
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb63_s66 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 6104 6171; r.1 = true ∧ (-15580582017166106253435530) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb63_s67 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 6103; r.1 = true ∧ (-296435836800750412973278232) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 6103 6104 6171 (-280344376642036753639083485) (-510878141547553080759217) (-15580582017166106253435530) (by decide +kernel) eb63_s52 eb63_s65 eb63_s66
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb63_s68 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 5969 6103; r.1 = true ∧ (-140694872207630258770945810) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
def energyBlock63Lo : Int := (-478898180422562651897165389)
theorem energyBlock63_ok : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 64 5968; r.1 = true ∧ energyBlock63Lo ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 63 5968 5969 6103 (-41767471414181980152941347) (-296435836800750412973278232) (-140694872207630258770945810) (by decide +kernel) eb63_s30 eb63_s67 eb63_s68
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

private theorem eb52_s0 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 4344 4614; r.1 = true ∧ (-657167261791917527143390210) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb52_s1 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 4478 4616; r.1 = true ∧ (-115123440313711654614898710) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb52_s2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 4478 4648; r.1 = true ∧ (-480440423582830088822851894) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb52_s3 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 4478 4615; r.1 = true ∧ (-595563863896541743437750604) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 60 4478 4615 4616 4648 (-115123440313711654614898710) (-480440423582830088822851894) (by decide +kernel) eb52_s1 eb52_s2
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb52_s4 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 4478 4681; r.1 = true ∧ (-18509698975997500867129434) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb52_s5 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 4478 4614; r.1 = true ∧ (-614073562872539244304880038) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 61 4478 4614 4615 4681 (-595563863896541743437750604) (-18509698975997500867129434) (by decide +kernel) eb52_s3 eb52_s4
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb52_s6 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 4343 4614; r.1 = true ∧ (-1271240824664456771448270248) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 62 4343 4614 4344 4478 (-657167261791917527143390210) (-614073562872539244304880038) (by decide +kernel) eb52_s0 eb52_s5
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb52_s7 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 4343 4748; r.1 = true ∧ (-250302462311466279229058650) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
def energyBlock52Lo : Int := (-1521543286975923050677328898)
theorem energyBlock52_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 4343 4613; r.1 = true ∧ energyBlock52Lo ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 63 4343 4613 4614 4748 (-1271240824664456771448270248) (-250302462311466279229058650) (by decide +kernel) eb52_s6 eb52_s7
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

private theorem eb62_s0 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 5428 5698; r.1 = true ∧ (-52082872084910475410700216) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb62_s1 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 5563 5698; r.1 = true ∧ (-88159322751675551903207528) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb62_s2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 5631 5698; r.1 = true ∧ (-156053228545024891221134398) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb62_s3 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 5664 5698; r.1 = true ∧ (-78075675240335183224674896) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb62_s4 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 5630 5698; r.1 = true ∧ (-234128903785360074445809294) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 60 5630 5698 5631 5664 (-156053228545024891221134398) (-78075675240335183224674896) (by decide +kernel) eb62_s2 eb62_s3
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb62_s5 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 5562 5698; r.1 = true ∧ (-322288226537035626349016822) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 61 5562 5698 5563 5630 (-88159322751675551903207528) (-234128903785360074445809294) (by decide +kernel) eb62_s1 eb62_s4
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb62_s6 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 5427 5698; r.1 = true ∧ (-374371098621946101759717038) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 62 5427 5698 5428 5562 (-52082872084910475410700216) (-322288226537035626349016822) (by decide +kernel) eb62_s0 eb62_s5
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb62_s7 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 5427 5832; r.1 = true ∧ (-290287937161672435632118) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
def energyBlock62Lo : Int := (-374661386559107774195349156)
theorem energyBlock62_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 5427 5697; r.1 = true ∧ energyBlock62Lo ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 63 5427 5697 5698 5832 (-374371098621946101759717038) (-290287937161672435632118) (by decide +kernel) eb62_s6 eb62_s7
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

end Trace86.Cert

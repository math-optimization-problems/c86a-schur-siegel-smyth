module

public import Trace86.Cert.Tree
import Trace86.Cert.Energy10

@[expose] public section

namespace Trace86.Cert

open Trace86.Fmm

private theorem eb18_s0 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1903; r.1 = true ∧ (-6189503031806425512026) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb18_s1 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1920; r.1 = true ∧ (-119212213157786506758693) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb18_s2 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1927; r.1 = true ∧ (-2037854396613010349326260) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb18_s3 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 1920 1927; r.1 = true ∧ (-793977524553019855455258) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb18_s4 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1919; r.1 = true ∧ (-2951044134323816711540211) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 1919 1920 1927 (-119212213157786506758693) (-2037854396613010349326260) (-793977524553019855455258) (by decide +kernel) eb18_s1 eb18_s2 eb18_s3
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb18_s5 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 1903 1919; r.1 = true ∧ (-206053133180046953144432) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb18_s6 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 1902; r.1 = true ∧ (-3163286770535670090196669) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 1902 1903 1919 (-6189503031806425512026) (-2951044134323816711540211) (-206053133180046953144432) (by decide +kernel) eb18_s0 eb18_s4 eb18_s5
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb18_s7 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1937; r.1 = true ∧ (-6710753590086380637464678) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb18_s8 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1944; r.1 = true ∧ (-49752043940049681063704344) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb18_s9 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 1937 1944; r.1 = true ∧ (-28474085865443962717838514) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb18_s10 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1936; r.1 = true ∧ (-84936883395580024419007536) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 1936 1937 1944 (-6710753590086380637464678) (-49752043940049681063704344) (-28474085865443962717838514) (by decide +kernel) eb18_s7 eb18_s8 eb18_s9
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb18_s11 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1953; r.1 = true ∧ (-42074498179377168892604046) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb18_s12 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1960; r.1 = true ∧ (-113874691975397128419808636) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb18_s13 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 1953 1960; r.1 = true ∧ (-107230421556481760474190264) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb18_s14 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1952; r.1 = true ∧ (-263179611711256057786602946) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 1952 1953 1960 (-42074498179377168892604046) (-113874691975397128419808636) (-107230421556481760474190264) (by decide +kernel) eb18_s11 eb18_s12 eb18_s13
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb18_s15 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 1936 1952; r.1 = true ∧ (-226103159012085930378805750) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb18_s16 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 1935; r.1 = true ∧ (-574219654118922012584416232) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 1935 1936 1952 (-84936883395580024419007536) (-263179611711256057786602946) (-226103159012085930378805750) (by decide +kernel) eb18_s10 eb18_s14 eb18_s15
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb18_s17 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 1902 1935; r.1 = true ∧ (-59785854495570600205503832) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb18_s18 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 1901; r.1 = true ∧ (-637168795385028282880116733) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 1901 1902 1935 (-3163286770535670090196669) (-574219654118922012584416232) (-59785854495570600205503832) (by decide +kernel) eb18_s6 eb18_s16 eb18_s17
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb18_s19 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1971; r.1 = true ∧ (-26334158935529510299571563) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb18_s20 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1978; r.1 = true ∧ (-5343549840535058858739213) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb18_s21 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 1971 1978; r.1 = true ∧ (-19018931231452951213042176) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb18_s22 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1970; r.1 = true ∧ (-50696640007517520371352952) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 1970 1971 1978 (-26334158935529510299571563) (-5343549840535058858739213) (-19018931231452951213042176) (by decide +kernel) eb18_s19 eb18_s20 eb18_s21
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb18_s23 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1987; r.1 = true ∧ (-565075348646454002694163) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb18_s24 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1994; r.1 = true ∧ (-39475403010879881152307) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb18_s25 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 1987 1994; r.1 = true ∧ (-251159601157644406217742) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb18_s26 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1986; r.1 = true ∧ (-855710352814978290064212) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 1986 1987 1994 (-565075348646454002694163) (-39475403010879881152307) (-251159601157644406217742) (by decide +kernel) eb18_s23 eb18_s24 eb18_s25
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb18_s27 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 1970 1986; r.1 = true ∧ (-10177380468346835929328342) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb18_s28 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 1969; r.1 = true ∧ (-61729730828679334590745506) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 1969 1970 1986 (-50696640007517520371352952) (-855710352814978290064212) (-10177380468346835929328342) (by decide +kernel) eb18_s22 eb18_s26 eb18_s27
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb18_s29 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2003; r.1 = true ∧ (-566743709798843662489) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb18_s30 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2019; r.1 = true ∧ (-84772230223206805951) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb18_s31 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 2003 2019; r.1 = true ∧ (-337141217235060851770) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb18_s32 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 2002; r.1 = true ∧ (-988657157257111320210) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 2002 2003 2019 (-566743709798843662489) (-84772230223206805951) (-337141217235060851770) (by decide +kernel) eb18_s29 eb18_s30 eb18_s31
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb18_s33 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 1969 2002; r.1 = true ∧ (-358449241071342949908922) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb18_s34 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 1968; r.1 = true ∧ (-62089168726907934651974638) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 1968 1969 2002 (-61729730828679334590745506) (-988657157257111320210) (-358449241071342949908922) (by decide +kernel) eb18_s28 eb18_s32 eb18_s33
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb18_s35 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 1901 1968; r.1 = true ∧ (-293577958096840013025709110) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb18_s36 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 1900; r.1 = true ∧ (-992835922208776230557800481) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 1900 1901 1968 (-637168795385028282880116733) (-62089168726907934651974638) (-293577958096840013025709110) (by decide +kernel) eb18_s18 eb18_s34 eb18_s35
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb18_s37 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2039; r.1 = true ∧ (-4377201110284758991861) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb18_s38 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2046; r.1 = true ∧ (-94879827223211846188105) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb18_s39 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 2039 2046; r.1 = true ∧ (-34718630733776471054006) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb18_s40 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2038; r.1 = true ∧ (-133975659067273076233972) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 2038 2039 2046 (-4377201110284758991861) (-94879827223211846188105) (-34718630733776471054006) (by decide +kernel) eb18_s37 eb18_s38 eb18_s39
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb18_s41 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2055; r.1 = true ∧ (-703272975659719337486295) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb18_s42 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2062; r.1 = true ∧ (-5485987854702513372083775) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb18_s43 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 2055 2062; r.1 = true ∧ (-3223765670077264182439194) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb18_s44 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2054; r.1 = true ∧ (-9413026500439496892009264) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 2054 2055 2062 (-703272975659719337486295) (-5485987854702513372083775) (-3223765670077264182439194) (by decide +kernel) eb18_s41 eb18_s42 eb18_s43
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb18_s45 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 2038 2054; r.1 = true ∧ (-1789172645910714782096522) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb18_s46 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 2037; r.1 = true ∧ (-11336174805417484750339758) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 2037 2038 2054 (-133975659067273076233972) (-9413026500439496892009264) (-1789172645910714782096522) (by decide +kernel) eb18_s40 eb18_s44 eb18_s45
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb18_s47 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2072; r.1 = true ∧ (-20359785092715482911577505) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb18_s48 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2079; r.1 = true ∧ (-13952909207630527420838833) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb18_s49 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 2072 2079; r.1 = true ∧ (-27138102617890444969639678) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb18_s50 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2071; r.1 = true ∧ (-61450796918236455302056016) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 2071 2072 2079 (-20359785092715482911577505) (-13952909207630527420838833) (-27138102617890444969639678) (by decide +kernel) eb18_s47 eb18_s48 eb18_s49
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb18_s51 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2088; r.1 = true ∧ (-2249084088751509157102277) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb18_s52 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2095; r.1 = true ∧ (-188597552707670689262422) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb18_s53 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 2088 2095; r.1 = true ∧ (-1080131179368052201425204) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb18_s54 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2087; r.1 = true ∧ (-3517812820827232047789903) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 2087 2088 2095 (-2249084088751509157102277) (-188597552707670689262422) (-1080131179368052201425204) (by decide +kernel) eb18_s51 eb18_s52 eb18_s53
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb18_s55 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 2071 2087; r.1 = true ∧ (-23026194563577300330976198) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb18_s56 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 2070; r.1 = true ∧ (-87994804302640987680822117) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 2070 2071 2087 (-61450796918236455302056016) (-3517812820827232047789903) (-23026194563577300330976198) (by decide +kernel) eb18_s50 eb18_s54 eb18_s55
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb18_s57 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 2037 2070; r.1 = true ∧ (-49386071066724825370020314) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb18_s58 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 2036; r.1 = true ∧ (-148717050174783297801182189) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 2036 2037 2070 (-11336174805417484750339758) (-87994804302640987680822117) (-49386071066724825370020314) (by decide +kernel) eb18_s46 eb18_s56 eb18_s57
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb18_s59 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2105; r.1 = true ∧ (-3119430485220192757962) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb18_s60 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2121; r.1 = true ∧ (-21189307562568663846) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb18_s61 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 2105 2121; r.1 = true ∧ (-417109449628024627506) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb18_s62 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 2104; r.1 = true ∧ (-3557729242410786049314) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 2104 2105 2121 (-3119430485220192757962) (-21189307562568663846) (-417109449628024627506) (by decide +kernel) eb18_s59 eb18_s60 eb18_s61
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb18_s63 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2138; r.1 = true ∧ (-7025355182850342245279) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb18_s64 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2155; r.1 = true ∧ (-51375769144770058544724) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb18_s65 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2162; r.1 = true ∧ (-1907714962697735552387438) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb18_s66 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 2155 2162; r.1 = true ∧ (-513749874834627032829276) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb18_s67 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2154; r.1 = true ∧ (-2472840606677132643761438) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 2154 2155 2162 (-51375769144770058544724) (-1907714962697735552387438) (-513749874834627032829276) (by decide +kernel) eb18_s64 eb18_s65 eb18_s66
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb18_s68 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 2138 2154; r.1 = true ∧ (-210034685541439836719702) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb18_s69 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 2137; r.1 = true ∧ (-2689900647401422822726419) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 2137 2138 2154 (-7025355182850342245279) (-2472840606677132643761438) (-210034685541439836719702) (by decide +kernel) eb18_s63 eb18_s67 eb18_s68
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb18_s70 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 2104 2137; r.1 = true ∧ (-142179628101308142143650) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb18_s71 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 2103; r.1 = true ∧ (-2835638004745141750919383) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 2103 2104 2137 (-3557729242410786049314) (-2689900647401422822726419) (-142179628101308142143650) (by decide +kernel) eb18_s62 eb18_s69 eb18_s70
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb18_s72 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 2036 2103; r.1 = true ∧ (-30205015275800036366745974) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb18_s73 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 2035; r.1 = true ∧ (-181757703455328475918847546) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 2035 2036 2103 (-148717050174783297801182189) (-2835638004745141750919383) (-30205015275800036366745974) (by decide +kernel) eb18_s58 eb18_s71 eb18_s72
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb18_s74 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 1901 2035; r.1 = true ∧ (-455226280190342407164971952) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb18_s75 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 1968 2035; r.1 = true ∧ (-161394148570096521505824188) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb18_s76 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 1900 2035; r.1 = true ∧ (-616620428760438928670796140) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 62 1900 2035 1901 1968 (-455226280190342407164971952) (-161394148570096521505824188) (by decide +kernel) eb18_s74 eb18_s75
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
def energyBlock18Lo : Int := (-1791214054424543635147444167)
theorem energyBlock18_ok : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 64 1899; r.1 = true ∧ energyBlock18Lo ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 63 1899 1900 2035 (-992835922208776230557800481) (-181757703455328475918847546) (-616620428760438928670796140) (by decide +kernel) eb18_s36 eb18_s73 eb18_s76
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

private theorem eb27_s0 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2178; r.1 = true ∧ (-5701511678292329118539048) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb27_s1 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2185; r.1 = true ∧ (-59377031854110509554794923) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb27_s2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 2178 2185; r.1 = true ∧ (-28954554417971442252587966) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb27_s3 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2177; r.1 = true ∧ (-94033097950374280925921937) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 2177 2178 2185 (-5701511678292329118539048) (-59377031854110509554794923) (-28954554417971442252587966) (by decide +kernel) eb27_s0 eb27_s1 eb27_s2
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb27_s4 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2193; r.1 = true ∧ (-211259794610014477679987378) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb27_s5 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2200; r.1 = true ∧ (-118433177930308781700642315) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb27_s6 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 2193 2200; r.1 = true ∧ (-241934108618562787895024020) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb27_s7 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2192; r.1 = true ∧ (-571627081158886047275653713) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 2192 2193 2200 (-211259794610014477679987378) (-118433177930308781700642315) (-241934108618562787895024020) (by decide +kernel) eb27_s4 eb27_s5 eb27_s6
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb27_s8 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 2177 2192; r.1 = true ∧ (-345262810728573114911711920) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb27_s9 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 2176; r.1 = true ∧ (-1010922989837833443113287570) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 2176 2177 2192 (-94033097950374280925921937) (-571627081158886047275653713) (-345262810728573114911711920) (by decide +kernel) eb27_s3 eb27_s7 eb27_s8
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb27_s10 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2210; r.1 = true ∧ (-13876757602842575371044313) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb27_s11 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2217; r.1 = true ∧ (-2798919013941756238426738) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb27_s12 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 2210 2217; r.1 = true ∧ (-10087518672631888822605748) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb27_s13 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2209; r.1 = true ∧ (-26763195289416220432076799) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 2209 2210 2217 (-13876757602842575371044313) (-2798919013941756238426738) (-10087518672631888822605748) (by decide +kernel) eb27_s10 eb27_s11 eb27_s12
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb27_s14 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2226; r.1 = true ∧ (-544455659132639910280768) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb27_s15 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2233; r.1 = true ∧ (-48666683735884571695710) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb27_s16 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 2226 2233; r.1 = true ∧ (-272615338049005164825112) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb27_s17 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2225; r.1 = true ∧ (-865737680917529646801590) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 2225 2226 2233 (-544455659132639910280768) (-48666683735884571695710) (-272615338049005164825112) (by decide +kernel) eb27_s14 eb27_s15 eb27_s16
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb27_s18 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 2209 2225; r.1 = true ∧ (-7600500938399660604579306) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb27_s19 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 2208; r.1 = true ∧ (-35229433908733410683457695) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 2208 2209 2225 (-26763195289416220432076799) (-865737680917529646801590) (-7600500938399660604579306) (by decide +kernel) eb27_s13 eb27_s17 eb27_s18
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb27_s20 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 2176 2208; r.1 = true ∧ (-271953594228723447229271730) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb27_s21 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 2175; r.1 = true ∧ (-1318106017975290301026016995) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 2175 2176 2208 (-1010922989837833443113287570) (-35229433908733410683457695) (-271953594228723447229271730) (by decide +kernel) eb27_s9 eb27_s19 eb27_s20
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb27_s22 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2243; r.1 = true ∧ (-1565554795950725274930) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb27_s23 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2259; r.1 = true ∧ (-16911987401688987212) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb27_s24 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 2243 2259; r.1 = true ∧ (-281285652282730741746) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb27_s25 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 2242; r.1 = true ∧ (-1863752435635145003888) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 2242 2243 2259 (-1565554795950725274930) (-16911987401688987212) (-281285652282730741746) (by decide +kernel) eb27_s22 eb27_s23 eb27_s24
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb27_s26 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2276; r.1 = true ∧ (-15685334766159505614) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb27_s27 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2292; r.1 = true ∧ (-670436037847239392322) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb27_s28 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 2276 2292; r.1 = true ∧ (-173756679527859425312) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb27_s29 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 2275; r.1 = true ∧ (-859878052141258323248) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 2275 2276 2292 (-15685334766159505614) (-670436037847239392322) (-173756679527859425312) (by decide +kernel) eb27_s26 eb27_s27 eb27_s28
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb27_s30 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 2242 2275; r.1 = true ∧ (-1503796843500963340640) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb27_s31 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 2241; r.1 = true ∧ (-4227427331277366667776) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 2241 2242 2275 (-1863752435635145003888) (-859878052141258323248) (-1503796843500963340640) (by decide +kernel) eb27_s25 eb27_s29 eb27_s30
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb27_s32 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 2175 2241; r.1 = true ∧ (-3091018491152007731351040) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb27_s33 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 2174; r.1 = true ∧ (-1321201263893773586124035811) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 2174 2175 2241 (-1318106017975290301026016995) (-4227427331277366667776) (-3091018491152007731351040) (by decide +kernel) eb27_s21 eb27_s31 eb27_s32
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb27_s34 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2312; r.1 = true ∧ (-11076813658773113164029) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb27_s35 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2319; r.1 = true ∧ (-217512590996142079032469) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb27_s36 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 2312 2319; r.1 = true ∧ (-82180440351433649707656) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb27_s37 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2311; r.1 = true ∧ (-310769845006348841904154) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 2311 2312 2319 (-11076813658773113164029) (-217512590996142079032469) (-82180440351433649707656) (by decide +kernel) eb27_s34 eb27_s35 eb27_s36
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb27_s38 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2328; r.1 = true ∧ (-1917611790663962266138061) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb27_s39 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2335; r.1 = true ∧ (-445931370172363363672888) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb27_s40 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 2328 2335; r.1 = true ∧ (-1527212688022649000805352) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb27_s41 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2327; r.1 = true ∧ (-3890755848858974630616301) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 2327 2328 2335 (-1917611790663962266138061) (-445931370172363363672888) (-1527212688022649000805352) (by decide +kernel) eb27_s38 eb27_s39 eb27_s40
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb27_s42 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 2311 2327; r.1 = true ∧ (-1797056392954416348937698) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb27_s43 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 2310; r.1 = true ∧ (-5998582086819739821458153) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 2310 2311 2327 (-310769845006348841904154) (-3890755848858974630616301) (-1797056392954416348937698) (by decide +kernel) eb27_s37 eb27_s41 eb27_s42
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb27_s44 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2345; r.1 = true ∧ (-28006092700017536384419) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb27_s45 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2352; r.1 = true ∧ (-168716655944628223175) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb27_s46 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 2345 2352; r.1 = true ∧ (-3650071728652133768386) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb27_s47 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2344; r.1 = true ∧ (-31824881084614298375980) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 2344 2345 2352 (-28006092700017536384419) (-168716655944628223175) (-3650071728652133768386) (by decide +kernel) eb27_s44 eb27_s45 eb27_s46
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb27_s48 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2360; r.1 = true ∧ (-13425512156805872634) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb27_s49 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 2344 2360; r.1 = true ∧ (-962524820390446509930) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb27_s50 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 2343; r.1 = true ∧ (-32800831417161550758544) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 2343 2344 2360 (-31824881084614298375980) (-13425512156805872634) (-962524820390446509930) (by decide +kernel) eb27_s47 eb27_s48 eb27_s49
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb27_s51 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 2310 2343; r.1 = true ∧ (-697013076830873402441170) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb27_s52 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 2309; r.1 = true ∧ (-6728395995067774774657867) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 2309 2310 2343 (-5998582086819739821458153) (-32800831417161550758544) (-697013076830873402441170) (by decide +kernel) eb27_s43 eb27_s50 eb27_s51
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb27_s53 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2378; r.1 = true ∧ (-212922604536522901712) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb27_s54 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2395; r.1 = true ∧ (-6111785404527442892021) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb27_s55 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2402; r.1 = true ∧ (-390193527572177555197837) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb27_s56 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 2395 2402; r.1 = true ∧ (-79668542827983051771974) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb27_s57 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2394; r.1 = true ∧ (-475973855804688049861832) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 2394 2395 2402 (-6111785404527442892021) (-390193527572177555197837) (-79668542827983051771974) (by decide +kernel) eb27_s54 eb27_s55 eb27_s56
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb27_s58 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 2378 2394; r.1 = true ∧ (-16021628997762720506694) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb27_s59 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 2377; r.1 = true ∧ (-492208407406987293270238) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 2377 2378 2394 (-212922604536522901712) (-475973855804688049861832) (-16021628997762720506694) (by decide +kernel) eb27_s53 eb27_s57 eb27_s58
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb27_s60 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2412; r.1 = true ∧ (-1847593462693880131258761) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb27_s61 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2419; r.1 = true ∧ (-249872908077967662413732) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb27_s62 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 2412 2419; r.1 = true ∧ (-1123504958035937168041278) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb27_s63 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2411; r.1 = true ∧ (-3220971328807784961713771) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 2411 2412 2419 (-1847593462693880131258761) (-249872908077967662413732) (-1123504958035937168041278) (by decide +kernel) eb27_s60 eb27_s61 eb27_s62
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb27_s64 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2427; r.1 = true ∧ (-15760058873797306668590) ≤ r.2.1 := energyDiagCert_ok (by decide +kernel)
private theorem eb27_s65 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 2411 2427; r.1 = true ∧ (-357043551338969403426238) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb27_s66 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 2410; r.1 = true ∧ (-3593774939020551671808599) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 2410 2411 2427 (-3220971328807784961713771) (-15760058873797306668590) (-357043551338969403426238) (by decide +kernel) eb27_s63 eb27_s64 eb27_s65
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb27_s67 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 2377 2410; r.1 = true ∧ (-2181156668924057424922512) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb27_s68 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 2376; r.1 = true ∧ (-6267140015351596390001349) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 2376 2377 2410 (-492208407406987293270238) (-3593774939020551671808599) (-2181156668924057424922512) (by decide +kernel) eb27_s59 eb27_s66 eb27_s67
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb27_s69 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 2309 2376; r.1 = true ∧ (-7280855865496579833037528) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb27_s70 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 2308; r.1 = true ∧ (-20276391875915950997696744) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 2308 2309 2376 (-6728395995067774774657867) (-6267140015351596390001349) (-7280855865496579833037528) (by decide +kernel) eb27_s52 eb27_s68 eb27_s69
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb27_s71 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 2175 2308; r.1 = true ∧ (-223137653015107516184048032) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb27_s72 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 2241 2308; r.1 = true ∧ (-420546462497688480132568) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb27_s73 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 2174 2308; r.1 = true ∧ (-223558199477605204664180600) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 62 2174 2308 2175 2241 (-223137653015107516184048032) (-420546462497688480132568) (by decide +kernel) eb27_s71 eb27_s72
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
def energyBlock27Lo : Int := (-1565035855247294741785913155)
theorem energyBlock27_ok : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 64 2173; r.1 = true ∧ energyBlock27Lo ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 63 2173 2174 2308 (-1321201263893773586124035811) (-20276391875915950997696744) (-223558199477605204664180600) (by decide +kernel) eb27_s33 eb27_s70 eb27_s73
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

private theorem eb07_s0 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 4 1088; r.1 = true ∧ (-1069002502394578749799302312) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb07_s1 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 546 1088; r.1 = true ∧ (-907255404521650438639617780) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb07_s2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 58 817 1089; r.1 = true ∧ (-340436510049765230447196152) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb07_s3 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 56 952 1090; r.1 = true ∧ (-198900784159480632821835978) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb07_s4 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 56 1019 1090; r.1 = true ∧ (-3312943823492581476109502) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb07_s5 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 57 951 1090; r.1 = true ∧ (-202213727982973214297945480) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 56 951 1090 952 1019 (-198900784159480632821835978) (-3312943823492581476109502) (by decide +kernel) eb07_s3 eb07_s4
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb07_s6 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 57 951 1156; r.1 = true ∧ (-115676942976701064540886056) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb07_s7 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 58 951 1089; r.1 = true ∧ (-317890670959674278838831536) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 57 951 1089 1090 1156 (-202213727982973214297945480) (-115676942976701064540886056) (by decide +kernel) eb07_s5 eb07_s6
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb07_s8 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 816 1089; r.1 = true ∧ (-658327181009439509286027688) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 58 816 1089 817 951 (-340436510049765230447196152) (-317890670959674278838831536) (by decide +kernel) eb07_s2 eb07_s7
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb07_s9 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 816 1223; r.1 = true ∧ (-446266093963991050167261888) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb07_s10 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 816 1088; r.1 = true ∧ (-1104593274973430559453289576) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 59 816 1088 1089 1223 (-658327181009439509286027688) (-446266093963991050167261888) (by decide +kernel) eb07_s8 eb07_s9
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb07_s11 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 545 1088; r.1 = true ∧ (-2011848679495080998092907356) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 60 545 1088 546 816 (-907255404521650438639617780) (-1104593274973430559453289576) (by decide +kernel) eb07_s1 eb07_s10
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb07_s12 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 3 1088; r.1 = true ∧ (-3080851181889659747892209668) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 61 3 1088 4 545 (-1069002502394578749799302312) (-2011848679495080998092907356) (by decide +kernel) eb07_s0 eb07_s11
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb07_s13 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 3 1358; r.1 = true ∧ (-14448361079006757024432551922) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
private theorem eb07_s14 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 3 1087; r.1 = true ∧ (-17529212260896416772324761590) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 62 3 1087 1088 1358 (-3080851181889659747892209668) (-14448361079006757024432551922) (by decide +kernel) eb07_s12 eb07_s13
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb07_s15 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 3 1628; r.1 = true ∧ (-6084465023660227793337938798) ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)
def energyBlock07Lo : Int := (-23613677284556644565662700388)
theorem energyBlock07_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 3 1086; r.1 = true ∧ energyBlock07Lo ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 63 3 1086 1087 1628 (-17529212260896416772324761590) (-6084465023660227793337938798) (by decide +kernel) eb07_s14 eb07_s15
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

def energyBlock34Lo : Int := (-2494346052978097367076522440)
theorem energyBlock34_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 2171 3255; r.1 = true ∧ energyBlock34Lo ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)

def energyBlock10Lo : Int := 8417151072115649875365868582
theorem energyBlock10_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 3 4341; r.1 = true ∧ energyBlock10Lo ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)

def energyBlock12Lo : Int := 19445245512164690090504144558
theorem energyBlock12_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 3 6510; r.1 = true ∧ energyBlock12Lo ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)

def energyBlock38Lo : Int := 15695729266233253267709819010
theorem energyBlock38_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 2171 7594; r.1 = true ∧ energyBlock38Lo ≤ r.2.1 := energyOffdiagCert_ok (by decide +kernel)

end Trace86.Cert

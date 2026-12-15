module

public import Trace86.Cert.Tree

@[expose] public section

namespace Trace86.Cert

open Trace86.Fmm

private theorem eb18_s0 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1903; r.1 = true ∧ (-6189503030761954820254) ≤ r.2.1 := by decide +kernel
private theorem eb18_s1 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1920; r.1 = true ∧ (-119212213157632485103577) ≤ r.2.1 := by decide +kernel
private theorem eb18_s2 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1927; r.1 = true ∧ (-2037854396612779652517446) ≤ r.2.1 := by decide +kernel
private theorem eb18_s3 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 1920 1927; r.1 = true ∧ (-793977524551823081728162) ≤ r.2.1 := by decide +kernel
private theorem eb18_s4 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1919; r.1 = true ∧ (-2951044134322235219349185) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 1919 1920 1927 (-119212213157632485103577) (-2037854396612779652517446) (-793977524551823081728162) (by decide +kernel) eb18_s1 eb18_s2 eb18_s3
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb18_s5 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 1903 1919; r.1 = true ∧ (-206053133178195707608660) ≤ r.2.1 := by decide +kernel
private theorem eb18_s6 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 1902; r.1 = true ∧ (-3163286770531192881778099) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 1902 1903 1919 (-6189503030761954820254) (-2951044134322235219349185) (-206053133178195707608660) (by decide +kernel) eb18_s0 eb18_s4 eb18_s5
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb18_s7 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1937; r.1 = true ∧ (-6710753590086227281549906) ≤ r.2.1 := by decide +kernel
private theorem eb18_s8 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1944; r.1 = true ∧ (-49752043940049451024062682) ≤ r.2.1 := by decide +kernel
private theorem eb18_s9 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 1937 1944; r.1 = true ∧ (-28474085865442812081429534) ≤ r.2.1 := by decide +kernel
private theorem eb18_s10 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1936; r.1 = true ∧ (-84936883395578490387042122) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 1936 1937 1944 (-6710753590086227281549906) (-49752043940049451024062682) (-28474085865442812081429534) (by decide +kernel) eb18_s7 eb18_s8 eb18_s9
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb18_s11 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1953; r.1 = true ∧ (-42074498179377053647106858) ≤ r.2.1 := by decide +kernel
private theorem eb18_s12 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1960; r.1 = true ∧ (-113874691975396936482453244) ≤ r.2.1 := by decide +kernel
private theorem eb18_s13 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 1953 1960; r.1 = true ∧ (-107230421556480648188939354) ≤ r.2.1 := by decide +kernel
private theorem eb18_s14 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1952; r.1 = true ∧ (-263179611711254638318499456) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 1952 1953 1960 (-42074498179377053647106858) (-113874691975396936482453244) (-107230421556480648188939354) (by decide +kernel) eb18_s11 eb18_s12 eb18_s13
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb18_s15 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 1936 1952; r.1 = true ∧ (-226103159012082599352900048) ≤ r.2.1 := by decide +kernel
private theorem eb18_s16 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 1935; r.1 = true ∧ (-574219654118915728058441626) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 1935 1936 1952 (-84936883395578490387042122) (-263179611711254638318499456) (-226103159012082599352900048) (by decide +kernel) eb18_s10 eb18_s14 eb18_s15
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb18_s17 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 1902 1935; r.1 = true ∧ (-59785854495561860728553092) ≤ r.2.1 := by decide +kernel
private theorem eb18_s18 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 1901; r.1 = true ∧ (-637168795385008781668772817) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 1901 1902 1935 (-3163286770531192881778099) (-574219654118915728058441626) (-59785854495561860728553092) (by decide +kernel) eb18_s6 eb18_s16 eb18_s17
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb18_s19 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1971; r.1 = true ∧ (-26334158935529356713688363) ≤ r.2.1 := by decide +kernel
private theorem eb18_s20 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1978; r.1 = true ∧ (-5343549840534790484076691) ≤ r.2.1 := by decide +kernel
private theorem eb18_s21 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 1971 1978; r.1 = true ∧ (-19018931231452038941754982) ≤ r.2.1 := by decide +kernel
private theorem eb18_s22 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1970; r.1 = true ∧ (-50696640007516186139520036) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 1970 1971 1978 (-26334158935529356713688363) (-5343549840534790484076691) (-19018931231452038941754982) (by decide +kernel) eb18_s19 eb18_s20 eb18_s21
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb18_s23 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1987; r.1 = true ∧ (-565075348646292866264237) ≤ r.2.1 := by decide +kernel
private theorem eb18_s24 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 1994; r.1 = true ∧ (-39475403010607205447997) ≤ r.2.1 := by decide +kernel
private theorem eb18_s25 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 1987 1994; r.1 = true ∧ (-251159601156882386718500) ≤ r.2.1 := by decide +kernel
private theorem eb18_s26 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 1986; r.1 = true ∧ (-855710352813782458430734) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 1986 1987 1994 (-565075348646292866264237) (-39475403010607205447997) (-251159601156882386718500) (by decide +kernel) eb18_s23 eb18_s24 eb18_s25
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb18_s27 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 1970 1986; r.1 = true ∧ (-10177380468343572222180932) ≤ r.2.1 := by decide +kernel
private theorem eb18_s28 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 1969; r.1 = true ∧ (-61729730828673540820131702) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 1969 1970 1986 (-50696640007516186139520036) (-855710352813782458430734) (-10177380468343572222180932) (by decide +kernel) eb18_s22 eb18_s26 eb18_s27
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb18_s29 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2003; r.1 = true ∧ (-566743709387761630815) ≤ r.2.1 := by decide +kernel
private theorem eb18_s30 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2019; r.1 = true ∧ (-84772230199780635475) ≤ r.2.1 := by decide +kernel
private theorem eb18_s31 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 2003 2019; r.1 = true ∧ (-337141216395573296822) ≤ r.2.1 := by decide +kernel
private theorem eb18_s32 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 2002; r.1 = true ∧ (-988657155983115563112) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 2002 2003 2019 (-566743709387761630815) (-84772230199780635475) (-337141216395573296822) (by decide +kernel) eb18_s29 eb18_s30 eb18_s31
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb18_s33 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 1969 2002; r.1 = true ∧ (-358449241062530479020612) ≤ r.2.1 := by decide +kernel
private theorem eb18_s34 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 1968; r.1 = true ∧ (-62089168726892054414715426) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 1968 1969 2002 (-61729730828673540820131702) (-988657155983115563112) (-358449241062530479020612) (by decide +kernel) eb18_s28 eb18_s32 eb18_s33
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb18_s35 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 1901 1968; r.1 = true ∧ (-293577958096829075777494236) ≤ r.2.1 := by decide +kernel
private theorem eb18_s36 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 1900; r.1 = true ∧ (-992835922208729911860982479) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 1900 1901 1968 (-637168795385008781668772817) (-62089168726892054414715426) (-293577958096829075777494236) (by decide +kernel) eb18_s18 eb18_s34 eb18_s35
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb18_s37 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2039; r.1 = true ∧ (-4377201110129943764199) ≤ r.2.1 := by decide +kernel
private theorem eb18_s38 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2046; r.1 = true ∧ (-94879827222828435900953) ≤ r.2.1 := by decide +kernel
private theorem eb18_s39 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 2039 2046; r.1 = true ∧ (-34718630732778738285106) ≤ r.2.1 := by decide +kernel
private theorem eb18_s40 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2038; r.1 = true ∧ (-133975659065737117950258) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 2038 2039 2046 (-4377201110129943764199) (-94879827222828435900953) (-34718630732778738285106) (by decide +kernel) eb18_s37 eb18_s38 eb18_s39
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb18_s41 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2055; r.1 = true ∧ (-703272975659527421525369) ≤ r.2.1 := by decide +kernel
private theorem eb18_s42 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2062; r.1 = true ∧ (-5485987854702321234776025) ≤ r.2.1 := by decide +kernel
private theorem eb18_s43 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 2055 2062; r.1 = true ∧ (-3223765670076297682100900) ≤ r.2.1 := by decide +kernel
private theorem eb18_s44 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2054; r.1 = true ∧ (-9413026500438146338402294) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 2054 2055 2062 (-703272975659527421525369) (-5485987854702321234776025) (-3223765670076297682100900) (by decide +kernel) eb18_s41 eb18_s42 eb18_s43
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb18_s45 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 2038 2054; r.1 = true ∧ (-1789172645907778697311294) ≤ r.2.1 := by decide +kernel
private theorem eb18_s46 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 2037; r.1 = true ∧ (-11336174805411662153663846) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 2037 2038 2054 (-133975659065737117950258) (-9413026500438146338402294) (-1789172645907778697311294) (by decide +kernel) eb18_s40 eb18_s44 eb18_s45
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb18_s47 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2072; r.1 = true ∧ (-20359785092715329553837929) ≤ r.2.1 := by decide +kernel
private theorem eb18_s48 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2079; r.1 = true ∧ (-13952909207630370064602177) ≤ r.2.1 := by decide +kernel
private theorem eb18_s49 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 2072 2079; r.1 = true ∧ (-27138102617889333122494566) ≤ r.2.1 := by decide +kernel
private theorem eb18_s50 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2071; r.1 = true ∧ (-61450796918235032740934672) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 2071 2072 2079 (-20359785092715329553837929) (-13952909207630370064602177) (-27138102617889333122494566) (by decide +kernel) eb18_s47 eb18_s48 eb18_s49
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb18_s51 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2088; r.1 = true ∧ (-2249084088751355579719487) ≤ r.2.1 := by decide +kernel
private theorem eb18_s52 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2095; r.1 = true ∧ (-188597552707279707816768) ≤ r.2.1 := by decide +kernel
private theorem eb18_s53 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 2088 2095; r.1 = true ∧ (-1080131179367081707953728) ≤ r.2.1 := by decide +kernel
private theorem eb18_s54 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2087; r.1 = true ∧ (-3517812820825716995489983) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 2087 2088 2095 (-2249084088751355579719487) (-188597552707279707816768) (-1080131179367081707953728) (by decide +kernel) eb18_s51 eb18_s52 eb18_s53
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb18_s55 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 2071 2087; r.1 = true ∧ (-23026194563574011389291416) ≤ r.2.1 := by decide +kernel
private theorem eb18_s56 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 2070; r.1 = true ∧ (-87994804302634761125716071) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 2070 2071 2087 (-61450796918235032740934672) (-3517812820825716995489983) (-23026194563574011389291416) (by decide +kernel) eb18_s50 eb18_s54 eb18_s55
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb18_s57 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 2037 2070; r.1 = true ∧ (-49386071066718611017614724) ≤ r.2.1 := by decide +kernel
private theorem eb18_s58 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 2036; r.1 = true ∧ (-148717050174765034296994641) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 2036 2037 2070 (-11336174805411662153663846) (-87994804302634761125716071) (-49386071066718611017614724) (by decide +kernel) eb18_s46 eb18_s56 eb18_s57
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb18_s59 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2105; r.1 = true ∧ (-3119430484318128110666) ≤ r.2.1 := by decide +kernel
private theorem eb18_s60 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2121; r.1 = true ∧ (-21189307555893837906) ≤ r.2.1 := by decide +kernel
private theorem eb18_s61 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 2105 2121; r.1 = true ∧ (-417109449433880532646) ≤ r.2.1 := by decide +kernel
private theorem eb18_s62 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 2104; r.1 = true ∧ (-3557729241307902481218) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 2104 2105 2121 (-3119430484318128110666) (-21189307555893837906) (-417109449433880532646) (by decide +kernel) eb18_s59 eb18_s60 eb18_s61
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb18_s63 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2138; r.1 = true ∧ (-7025355182387807652105) ≤ r.2.1 := by decide +kernel
private theorem eb18_s64 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2155; r.1 = true ∧ (-51375769144577908553544) ≤ r.2.1 := by decide +kernel
private theorem eb18_s65 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2162; r.1 = true ∧ (-1907714962697497747197066) ≤ r.2.1 := by decide +kernel
private theorem eb18_s66 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 2155 2162; r.1 = true ∧ (-513749874833548065797862) ≤ r.2.1 := by decide +kernel
private theorem eb18_s67 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2154; r.1 = true ∧ (-2472840606675623721548472) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 2154 2155 2162 (-51375769144577908553544) (-1907714962697497747197066) (-513749874833548065797862) (by decide +kernel) eb18_s64 eb18_s65 eb18_s66
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb18_s68 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 2138 2154; r.1 = true ∧ (-210034685539814651401680) ≤ r.2.1 := by decide +kernel
private theorem eb18_s69 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 2137; r.1 = true ∧ (-2689900647397826180602257) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 2137 2138 2154 (-7025355182387807652105) (-2472840606675623721548472) (-210034685539814651401680) (by decide +kernel) eb18_s63 eb18_s67 eb18_s68
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb18_s70 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 2104 2137; r.1 = true ∧ (-142179628096072746857930) ≤ r.2.1 := by decide +kernel
private theorem eb18_s71 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 2103; r.1 = true ∧ (-2835638004735206829941405) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 2103 2104 2137 (-3557729241307902481218) (-2689900647397826180602257) (-142179628096072746857930) (by decide +kernel) eb18_s62 eb18_s69 eb18_s70
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb18_s72 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 2036 2103; r.1 = true ∧ (-30205015275778593236838602) ≤ r.2.1 := by decide +kernel
private theorem eb18_s73 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 2035; r.1 = true ∧ (-181757703455278834363774648) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 2035 2036 2103 (-148717050174765034296994641) (-2835638004735206829941405) (-30205015275778593236838602) (by decide +kernel) eb18_s58 eb18_s71 eb18_s72
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb18_s74 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 1901 2035; r.1 = true ∧ (-455226280190319237269566328) ≤ r.2.1 := by decide +kernel
private theorem eb18_s75 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 1968 2035; r.1 = true ∧ (-161394148570070297992826230) ≤ r.2.1 := by decide +kernel
private theorem eb18_s76 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 1900 2035; r.1 = true ∧ (-616620428760389535262392558) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 62 1900 2035 1901 1968 (-455226280190319237269566328) (-161394148570070297992826230) (by decide +kernel) eb18_s74 eb18_s75
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
def energyBlock18Lo : Int := (-1791214054424398281487149685)
theorem energyBlock18_ok : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 64 1899; r.1 = true ∧ energyBlock18Lo ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 63 1899 1900 2035 (-992835922208729911860982479) (-181757703455278834363774648) (-616620428760389535262392558) (by decide +kernel) eb18_s36 eb18_s73 eb18_s76
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

private theorem eb27_s0 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2178; r.1 = true ∧ (-5701511678292175762919204) ≤ r.2.1 := by decide +kernel
private theorem eb27_s1 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2185; r.1 = true ∧ (-59377031854110317851287367) ≤ r.2.1 := by decide +kernel
private theorem eb27_s2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 2178 2185; r.1 = true ∧ (-28954554417970291752157032) ≤ r.2.1 := by decide +kernel
private theorem eb27_s3 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2177; r.1 = true ∧ (-94033097950372785366363603) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 2177 2178 2185 (-5701511678292175762919204) (-59377031854110317851287367) (-28954554417970291752157032) (by decide +kernel) eb27_s0 eb27_s1 eb27_s2
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb27_s4 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2193; r.1 = true ∧ (-211259794610014362592717244) ≤ r.2.1 := by decide +kernel
private theorem eb27_s5 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2200; r.1 = true ∧ (-118433177930308589996177937) ≤ r.2.1 := by decide +kernel
private theorem eb27_s6 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 2193 2200; r.1 = true ∧ (-241934108618561828706296782) ≤ r.2.1 := by decide +kernel
private theorem eb27_s7 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2192; r.1 = true ∧ (-571627081158884781295191963) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 2192 2193 2200 (-211259794610014362592717244) (-118433177930308589996177937) (-241934108618561828706296782) (by decide +kernel) eb27_s4 eb27_s5 eb27_s6
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb27_s8 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 2177 2192; r.1 = true ∧ (-345262810728569941449255626) ≤ r.2.1 := by decide +kernel
private theorem eb27_s9 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 2176; r.1 = true ∧ (-1010922989837827508110811192) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 2176 2177 2192 (-94033097950372785366363603) (-571627081158884781295191963) (-345262810728569941449255626) (by decide +kernel) eb27_s3 eb27_s7 eb27_s8
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb27_s10 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2210; r.1 = true ∧ (-13876757602842421791798511) ≤ r.2.1 := by decide +kernel
private theorem eb27_s11 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2217; r.1 = true ∧ (-2798919013941487447698460) ≤ r.2.1 := by decide +kernel
private theorem eb27_s12 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 2210 2217; r.1 = true ∧ (-10087518672630758313731238) ≤ r.2.1 := by decide +kernel
private theorem eb27_s13 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2209; r.1 = true ∧ (-26763195289414667553228209) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 2209 2210 2217 (-13876757602842421791798511) (-2798919013941487447698460) (-10087518672630758313731238) (by decide +kernel) eb27_s10 eb27_s11 eb27_s12
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb27_s14 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2226; r.1 = true ∧ (-544455659132562346995388) ≤ r.2.1 := by decide +kernel
private theorem eb27_s15 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2233; r.1 = true ∧ (-48666683735528618136130) ≤ r.2.1 := by decide +kernel
private theorem eb27_s16 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 2226 2233; r.1 = true ∧ (-272615338048319605505598) ≤ r.2.1 := by decide +kernel
private theorem eb27_s17 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2225; r.1 = true ∧ (-865737680916410570637116) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 2225 2226 2233 (-544455659132562346995388) (-48666683735528618136130) (-272615338048319605505598) (by decide +kernel) eb27_s14 eb27_s15 eb27_s16
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb27_s18 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 2209 2225; r.1 = true ∧ (-7600500938396345871033762) ≤ r.2.1 := by decide +kernel
private theorem eb27_s19 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 2208; r.1 = true ∧ (-35229433908727423994899087) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 2208 2209 2225 (-26763195289414667553228209) (-865737680916410570637116) (-7600500938396345871033762) (by decide +kernel) eb27_s13 eb27_s17 eb27_s18
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb27_s20 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 2176 2208; r.1 = true ∧ (-271953594228714591065611546) ≤ r.2.1 := by decide +kernel
private theorem eb27_s21 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 2175; r.1 = true ∧ (-1318106017975269523171321825) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 2175 2176 2208 (-1010922989837827508110811192) (-35229433908727423994899087) (-271953594228714591065611546) (by decide +kernel) eb27_s9 eb27_s19 eb27_s20
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb27_s22 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2243; r.1 = true ∧ (-1565554795330193208178) ≤ r.2.1 := by decide +kernel
private theorem eb27_s23 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2259; r.1 = true ∧ (-16911987393353107536) ≤ r.2.1 := by decide +kernel
private theorem eb27_s24 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 2243 2259; r.1 = true ∧ (-281285650652817671330) ≤ r.2.1 := by decide +kernel
private theorem eb27_s25 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 2242; r.1 = true ∧ (-1863752433376363987044) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 2242 2243 2259 (-1565554795330193208178) (-16911987393353107536) (-281285650652817671330) (by decide +kernel) eb27_s22 eb27_s23 eb27_s24
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb27_s26 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2276; r.1 = true ∧ (-15685334759936750634) ≤ r.2.1 := by decide +kernel
private theorem eb27_s27 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2292; r.1 = true ∧ (-670436037701984364660) ≤ r.2.1 := by decide +kernel
private theorem eb27_s28 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 2276 2292; r.1 = true ∧ (-173756678269481993674) ≤ r.2.1 := by decide +kernel
private theorem eb27_s29 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 2275; r.1 = true ∧ (-859878050731403108968) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 2275 2276 2292 (-15685334759936750634) (-670436037701984364660) (-173756678269481993674) (by decide +kernel) eb27_s26 eb27_s27 eb27_s28
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb27_s30 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 2242 2275; r.1 = true ∧ (-1503796842036726741488) ≤ r.2.1 := by decide +kernel
private theorem eb27_s31 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 2241; r.1 = true ∧ (-4227427326144493837500) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 2241 2242 2275 (-1863752433376363987044) (-859878050731403108968) (-1503796842036726741488) (by decide +kernel) eb27_s25 eb27_s29 eb27_s30
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb27_s32 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 2175 2241; r.1 = true ∧ (-3091018491132412791844950) ≤ r.2.1 := by decide +kernel
private theorem eb27_s33 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 2174; r.1 = true ∧ (-1321201263893728080457004275) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 2174 2175 2241 (-1318106017975269523171321825) (-4227427326144493837500) (-3091018491132412791844950) (by decide +kernel) eb27_s21 eb27_s31 eb27_s32
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb27_s34 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2312; r.1 = true ∧ (-11076813658504730456215) ≤ r.2.1 := by decide +kernel
private theorem eb27_s35 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2319; r.1 = true ∧ (-217512590995866369610469) ≤ r.2.1 := by decide +kernel
private theorem eb27_s36 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 2312 2319; r.1 = true ∧ (-82180440350689193471342) ≤ r.2.1 := by decide +kernel
private theorem eb27_s37 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2311; r.1 = true ∧ (-310769845005060293538026) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 2311 2312 2319 (-11076813658504730456215) (-217512590995866369610469) (-82180440350689193471342) (by decide +kernel) eb27_s34 eb27_s35 eb27_s36
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb27_s38 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2328; r.1 = true ∧ (-1917611790663846586939721) ≤ r.2.1 := by decide +kernel
private theorem eb27_s39 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2335; r.1 = true ∧ (-445931370172049093609954) ≤ r.2.1 := by decide +kernel
private theorem eb27_s40 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 2328 2335; r.1 = true ∧ (-1527212688022113247697126) ≤ r.2.1 := by decide +kernel
private theorem eb27_s41 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2327; r.1 = true ∧ (-3890755848858008928246801) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 2327 2328 2335 (-1917611790663846586939721) (-445931370172049093609954) (-1527212688022113247697126) (by decide +kernel) eb27_s38 eb27_s39 eb27_s40
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb27_s42 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 2311 2327; r.1 = true ∧ (-1797056392951966147856014) ≤ r.2.1 := by decide +kernel
private theorem eb27_s43 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 2310; r.1 = true ∧ (-5998582086815035369640841) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 2310 2311 2327 (-310769845005060293538026) (-3890755848858008928246801) (-1797056392951966147856014) (by decide +kernel) eb27_s37 eb27_s41 eb27_s42
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb27_s44 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2345; r.1 = true ∧ (-28006092699825403984007) ≤ r.2.1 := by decide +kernel
private theorem eb27_s45 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2352; r.1 = true ∧ (-168716655751823895835) ≤ r.2.1 := by decide +kernel
private theorem eb27_s46 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 2345 2352; r.1 = true ∧ (-3650071728231390476096) ≤ r.2.1 := by decide +kernel
private theorem eb27_s47 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2344; r.1 = true ∧ (-31824881083808618355938) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 2344 2345 2352 (-28006092699825403984007) (-168716655751823895835) (-3650071728231390476096) (by decide +kernel) eb27_s44 eb27_s45 eb27_s46
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb27_s48 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2360; r.1 = true ∧ (-13425512151631305770) ≤ r.2.1 := by decide +kernel
private theorem eb27_s49 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 2344 2360; r.1 = true ∧ (-962524820134793175048) ≤ r.2.1 := by decide +kernel
private theorem eb27_s50 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 2343; r.1 = true ∧ (-32800831416095042836756) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 2343 2344 2360 (-31824881083808618355938) (-13425512151631305770) (-962524820134793175048) (by decide +kernel) eb27_s47 eb27_s48 eb27_s49
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb27_s51 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 2310 2343; r.1 = true ∧ (-697013076823043651841188) ≤ r.2.1 := by decide +kernel
private theorem eb27_s52 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 2309; r.1 = true ∧ (-6728395995054174064318785) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 2309 2310 2343 (-5998582086815035369640841) (-32800831416095042836756) (-697013076823043651841188) (by decide +kernel) eb27_s43 eb27_s50 eb27_s51
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb27_s53 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2378; r.1 = true ∧ (-212922604383989452848) ≤ r.2.1 := by decide +kernel
private theorem eb27_s54 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2395; r.1 = true ∧ (-6111785404411757741051) ≤ r.2.1 := by decide +kernel
private theorem eb27_s55 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2402; r.1 = true ∧ (-390193527571824937601415) ≤ r.2.1 := by decide +kernel
private theorem eb27_s56 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 2395 2402; r.1 = true ∧ (-79668542826995441894824) ≤ r.2.1 := by decide +kernel
private theorem eb27_s57 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2394; r.1 = true ∧ (-475973855803232137237290) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 2394 2395 2402 (-6111785404411757741051) (-390193527571824937601415) (-79668542826995441894824) (by decide +kernel) eb27_s54 eb27_s55 eb27_s56
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb27_s58 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 2378 2394; r.1 = true ∧ (-16021628995144910367026) ≤ r.2.1 := by decide +kernel
private theorem eb27_s59 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 2377; r.1 = true ∧ (-492208407402761037057164) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 2377 2378 2394 (-212922604383989452848) (-475973855803232137237290) (-16021628995144910367026) (by decide +kernel) eb27_s53 eb27_s57 eb27_s58
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb27_s60 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2412; r.1 = true ∧ (-1847593462693726331574335) ≤ r.2.1 := by decide +kernel
private theorem eb27_s61 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 2419; r.1 = true ∧ (-249872908077660731540548) ≤ r.2.1 := by decide +kernel
private theorem eb27_s62 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 2412 2419; r.1 = true ∧ (-1123504958035025563241488) ≤ r.2.1 := by decide +kernel
private theorem eb27_s63 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2411; r.1 = true ∧ (-3220971328806412626356371) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 2411 2412 2419 (-1847593462693726331574335) (-249872908077660731540548) (-1123504958035025563241488) (by decide +kernel) eb27_s60 eb27_s61 eb27_s62
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb27_s64 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 2427; r.1 = true ∧ (-15760058873159741828210) ≤ r.2.1 := by decide +kernel
private theorem eb27_s65 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 2411 2427; r.1 = true ∧ (-357043551336016855585434) ≤ r.2.1 := by decide +kernel
private theorem eb27_s66 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 2410; r.1 = true ∧ (-3593774939015589223770015) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 2410 2411 2427 (-3220971328806412626356371) (-15760058873159741828210) (-357043551336016855585434) (by decide +kernel) eb27_s63 eb27_s64 eb27_s65
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb27_s67 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 2377 2410; r.1 = true ∧ (-2181156668919484026866574) ≤ r.2.1 := by decide +kernel
private theorem eb27_s68 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 2376; r.1 = true ∧ (-6267140015337834287693753) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 2376 2377 2410 (-492208407402761037057164) (-3593774939015589223770015) (-2181156668919484026866574) (by decide +kernel) eb27_s59 eb27_s66 eb27_s67
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb27_s69 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 2309 2376; r.1 = true ∧ (-7280855865483373067632974) ≤ r.2.1 := by decide +kernel
private theorem eb27_s70 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 2308; r.1 = true ∧ (-20276391875875381419645512) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 2308 2309 2376 (-6728395995054174064318785) (-6267140015337834287693753) (-7280855865483373067632974) (by decide +kernel) eb27_s52 eb27_s68 eb27_s69
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb27_s71 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 2175 2308; r.1 = true ∧ (-223137653015080620322304294) ≤ r.2.1 := by decide +kernel
private theorem eb27_s72 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 2241 2308; r.1 = true ∧ (-420546462485466229209172) ≤ r.2.1 := by decide +kernel
private theorem eb27_s73 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 2174 2308; r.1 = true ∧ (-223558199477566086551513466) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 62 2174 2308 2175 2241 (-223137653015080620322304294) (-420546462485466229209172) (by decide +kernel) eb27_s71 eb27_s72
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
def energyBlock27Lo : Int := (-1565035855247169548428163253)
theorem energyBlock27_ok : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 64 2173; r.1 = true ∧ energyBlock27Lo ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 63 2173 2174 2308 (-1321201263893728080457004275) (-20276391875875381419645512) (-223558199477566086551513466) (by decide +kernel) eb27_s33 eb27_s70 eb27_s73
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

private theorem eb07_s0 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 4 1088; r.1 = true ∧ (-1069002502394512079088088880) ≤ r.2.1 := by decide +kernel
private theorem eb07_s1 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 546 1088; r.1 = true ∧ (-907255404521594559550871470) ≤ r.2.1 := by decide +kernel
private theorem eb07_s2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 58 817 1089; r.1 = true ∧ (-340436510049744826682366496) ≤ r.2.1 := by decide +kernel
private theorem eb07_s3 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 56 952 1090; r.1 = true ∧ (-198900784159460204072597306) ≤ r.2.1 := by decide +kernel
private theorem eb07_s4 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 56 1019 1090; r.1 = true ∧ (-3312943823473505188173314) ≤ r.2.1 := by decide +kernel
private theorem eb07_s5 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 57 951 1090; r.1 = true ∧ (-202213727982933709260770620) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 56 951 1090 952 1019 (-198900784159460204072597306) (-3312943823473505188173314) (by decide +kernel) eb07_s3 eb07_s4
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb07_s6 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 57 951 1156; r.1 = true ∧ (-115676942976691350471829682) ≤ r.2.1 := by decide +kernel
private theorem eb07_s7 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 58 951 1089; r.1 = true ∧ (-317890670959625059732600302) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 57 951 1089 1090 1156 (-202213727982933709260770620) (-115676942976691350471829682) (by decide +kernel) eb07_s5 eb07_s6
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb07_s8 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 816 1089; r.1 = true ∧ (-658327181009369886414966798) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 58 816 1089 817 951 (-340436510049744826682366496) (-317890670959625059732600302) (by decide +kernel) eb07_s2 eb07_s7
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb07_s9 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 816 1223; r.1 = true ∧ (-446266093963952565814505396) ≤ r.2.1 := by decide +kernel
private theorem eb07_s10 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 816 1088; r.1 = true ∧ (-1104593274973322452229472194) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 59 816 1088 1089 1223 (-658327181009369886414966798) (-446266093963952565814505396) (by decide +kernel) eb07_s8 eb07_s9
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb07_s11 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 545 1088; r.1 = true ∧ (-2011848679494917011780343664) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 60 545 1088 546 816 (-907255404521594559550871470) (-1104593274973322452229472194) (by decide +kernel) eb07_s1 eb07_s10
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb07_s12 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 3 1088; r.1 = true ∧ (-3080851181889429090868432544) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 61 3 1088 4 545 (-1069002502394512079088088880) (-2011848679494917011780343664) (by decide +kernel) eb07_s0 eb07_s11
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb07_s13 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 3 1358; r.1 = true ∧ (-14448361079006571338379381590) ≤ r.2.1 := by decide +kernel
private theorem eb07_s14 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 3 1087; r.1 = true ∧ (-17529212260896000429247814134) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 62 3 1087 1088 1358 (-3080851181889429090868432544) (-14448361079006571338379381590) (by decide +kernel) eb07_s12 eb07_s13
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb07_s15 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 3 1628; r.1 = true ∧ (-6084465023660030869775373754) ≤ r.2.1 := by decide +kernel
def energyBlock07Lo : Int := (-23613677284556031299023187888)
theorem energyBlock07_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 3 1086; r.1 = true ∧ energyBlock07Lo ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 63 3 1086 1087 1628 (-17529212260896000429247814134) (-6084465023660030869775373754) (by decide +kernel) eb07_s14 eb07_s15
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

def energyBlock34Lo : Int := (-2494346052977790893969501962)
theorem energyBlock34_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 2171 3255; r.1 = true ∧ energyBlock34Lo ≤ r.2.1 := by decide +kernel

def energyBlock10Lo : Int := 8417151072115732962691380288
theorem energyBlock10_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 3 4341; r.1 = true ∧ energyBlock10Lo ≤ r.2.1 := by decide +kernel

def energyBlock12Lo : Int := 19445245512164773178678685780
theorem energyBlock12_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 3 6510; r.1 = true ∧ energyBlock12Lo ≤ r.2.1 := by decide +kernel

def energyBlock38Lo : Int := 15695729266233336394133979108
theorem energyBlock38_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 2171 7594; r.1 = true ∧ energyBlock38Lo ≤ r.2.1 := by decide +kernel

end Trace86.Cert

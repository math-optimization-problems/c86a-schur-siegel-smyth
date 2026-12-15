module

public import Trace86.Cert.Tree

@[expose] public section

namespace Trace86.Cert

open Trace86.Fmm

private theorem eb78_s0 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7870; r.1 = true ∧ (-10136449345598883995) ≤ r.2.1 := by decide +kernel
private theorem eb78_s1 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7885; r.1 = true ∧ (-4509183122206338636837) ≤ r.2.1 := by decide +kernel
private theorem eb78_s2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 7870 7885; r.1 = true ∧ (-346455474551711367602) ≤ r.2.1 := by decide +kernel
private theorem eb78_s3 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 7869; r.1 = true ∧ (-4865775046103648888434) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 7869 7870 7885 (-10136449345598883995) (-4509183122206338636837) (-346455474551711367602) (by decide +kernel) eb78_s0 eb78_s1 eb78_s2
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb78_s4 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7903; r.1 = true ∧ (-259439458242365879696247) ≤ r.2.1 := by decide +kernel
private theorem eb78_s5 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7910; r.1 = true ∧ (-1542390209942861709235089) ≤ r.2.1 := by decide +kernel
private theorem eb78_s6 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 7903 7910; r.1 = true ∧ (-984884807812176242826888) ≤ r.2.1 := by decide +kernel
private theorem eb78_s7 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7902; r.1 = true ∧ (-2786714475997403831758224) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 7902 7903 7910 (-259439458242365879696247) (-1542390209942861709235089) (-984884807812176242826888) (by decide +kernel) eb78_s4 eb78_s5 eb78_s6
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb78_s8 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7919; r.1 = true ∧ (-80376904248003236077891) ≤ r.2.1 := by decide +kernel
private theorem eb78_s9 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7926; r.1 = true ∧ (-2798007360777264991469) ≤ r.2.1 := by decide +kernel
private theorem eb78_s10 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 7919 7926; r.1 = true ∧ (-24425821794840216932020) ≤ r.2.1 := by decide +kernel
private theorem eb78_s11 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7918; r.1 = true ∧ (-107600733403620718001380) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 7918 7919 7926 (-80376904248003236077891) (-2798007360777264991469) (-24425821794840216932020) (by decide +kernel) eb78_s8 eb78_s9 eb78_s10
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb78_s12 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 7902 7918; r.1 = true ∧ (-837609790011296973223950) ≤ r.2.1 := by decide +kernel
private theorem eb78_s13 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 7901; r.1 = true ∧ (-3731924999412321522983554) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 7901 7902 7918 (-2786714475997403831758224) (-107600733403620718001380) (-837609790011296973223950) (by decide +kernel) eb78_s7 eb78_s11 eb78_s12
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb78_s14 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 7869 7901; r.1 = true ∧ (-192144659742308658653170) ≤ r.2.1 := by decide +kernel
private theorem eb78_s15 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 7868; r.1 = true ∧ (-3928935434200733830525158) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 7868 7869 7901 (-4865775046103648888434) (-3731924999412321522983554) (-192144659742308658653170) (by decide +kernel) eb78_s3 eb78_s13 eb78_s14
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb78_s16 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7936; r.1 = true ∧ (-39646603961338633911) ≤ r.2.1 := by decide +kernel
private theorem eb78_s17 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7952; r.1 = true ∧ (-1529424853834667217560) ≤ r.2.1 := by decide +kernel
private theorem eb78_s18 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 7936 7952; r.1 = true ∧ (-328150086333574760896) ≤ r.2.1 := by decide +kernel
private theorem eb78_s19 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 7935; r.1 = true ∧ (-1897221544129580612367) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 7935 7936 7952 (-39646603961338633911) (-1529424853834667217560) (-328150086333574760896) (by decide +kernel) eb78_s16 eb78_s17 eb78_s18
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb78_s20 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7970; r.1 = true ∧ (-26599418328925594587511) ≤ r.2.1 := by decide +kernel
private theorem eb78_s21 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7977; r.1 = true ∧ (-408500782627194687194563) ≤ r.2.1 := by decide +kernel
private theorem eb78_s22 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 7970 7977; r.1 = true ∧ (-166945327195797939715970) ≤ r.2.1 := by decide +kernel
private theorem eb78_s23 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7969; r.1 = true ∧ (-602045528151918221498044) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 7969 7970 7977 (-26599418328925594587511) (-408500782627194687194563) (-166945327195797939715970) (by decide +kernel) eb78_s20 eb78_s21 eb78_s22
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb78_s24 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7986; r.1 = true ∧ (-3950409955415039093186258) ≤ r.2.1 := by decide +kernel
private theorem eb78_s25 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 7993; r.1 = true ∧ (-8544559393320017743554520) ≤ r.2.1 := by decide +kernel
private theorem eb78_s26 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 7986 7993; r.1 = true ∧ (-8772871179946673249738136) ≤ r.2.1 := by decide +kernel
private theorem eb78_s27 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 7985; r.1 = true ∧ (-21267840528681730086478914) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 7985 7986 7993 (-3950409955415039093186258) (-8544559393320017743554520) (-8772871179946673249738136) (by decide +kernel) eb78_s24 eb78_s25 eb78_s26
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb78_s28 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 7969 7985; r.1 = true ∧ (-5160047932854466738706992) ≤ r.2.1 := by decide +kernel
private theorem eb78_s29 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 7968; r.1 = true ∧ (-27029933989688115046683950) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 7968 7969 7985 (-602045528151918221498044) (-21267840528681730086478914) (-5160047932854466738706992) (by decide +kernel) eb78_s23 eb78_s27 eb78_s28
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb78_s30 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 7935 7968; r.1 = true ∧ (-299712584804576360927378) ≤ r.2.1 := by decide +kernel
private theorem eb78_s31 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 7934; r.1 = true ∧ (-27331543796036820988223695) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 7934 7935 7968 (-1897221544129580612367) (-27029933989688115046683950) (-299712584804576360927378) (by decide +kernel) eb78_s19 eb78_s29 eb78_s30
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb78_s32 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 7868 7934; r.1 = true ∧ (-14470372992374088920929770) ≤ r.2.1 := by decide +kernel
private theorem eb78_s33 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 7867; r.1 = true ∧ (-45730852222611643739678623) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 7867 7868 7934 (-3928935434200733830525158) (-27331543796036820988223695) (-14470372992374088920929770) (by decide +kernel) eb78_s15 eb78_s31 eb78_s32
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb78_s34 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8005; r.1 = true ∧ (-7242124725698383268728726) ≤ r.2.1 := by decide +kernel
private theorem eb78_s35 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8012; r.1 = true ∧ (-9132882860256922592669492) ≤ r.2.1 := by decide +kernel
private theorem eb78_s36 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 8005 8012; r.1 = true ∧ (-12220549174791586496567948) ≤ r.2.1 := by decide +kernel
private theorem eb78_s37 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 8004; r.1 = true ∧ (-28595556760746892357966166) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 8004 8005 8012 (-7242124725698383268728726) (-9132882860256922592669492) (-12220549174791586496567948) (by decide +kernel) eb78_s34 eb78_s35 eb78_s36
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb78_s38 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8021; r.1 = true ∧ (-7387593361997669547064959) ≤ r.2.1 := by decide +kernel
private theorem eb78_s39 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8028; r.1 = true ∧ (-9093268054969950037456872) ≤ r.2.1 := by decide +kernel
private theorem eb78_s40 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 8021 8028; r.1 = true ∧ (-12314970859545932867212100) ≤ r.2.1 := by decide +kernel
private theorem eb78_s41 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 8020; r.1 = true ∧ (-28795832276513552451733931) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 8020 8021 8028 (-7387593361997669547064959) (-9093268054969950037456872) (-12314970859545932867212100) (by decide +kernel) eb78_s38 eb78_s39 eb78_s40
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb78_s42 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 8004 8020; r.1 = true ∧ (-41116453432907286971835286) ≤ r.2.1 := by decide +kernel
private theorem eb78_s43 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 8003; r.1 = true ∧ (-98507842470167731781535383) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 8003 8004 8020 (-28595556760746892357966166) (-28795832276513552451733931) (-41116453432907286971835286) (by decide +kernel) eb78_s37 eb78_s41 eb78_s42
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb78_s44 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8038; r.1 = true ∧ (-7248314239919272194079438) ≤ r.2.1 := by decide +kernel
private theorem eb78_s45 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8045; r.1 = true ∧ (-8833414718692029343275572) ≤ r.2.1 := by decide +kernel
private theorem eb78_s46 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 8038 8045; r.1 = true ∧ (-12022733878462678532662852) ≤ r.2.1 := by decide +kernel
private theorem eb78_s47 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 8037; r.1 = true ∧ (-28104462837073980070017862) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 8037 8038 8045 (-7248314239919272194079438) (-8833414718692029343275572) (-12022733878462678532662852) (by decide +kernel) eb78_s44 eb78_s45 eb78_s46
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb78_s48 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8054; r.1 = true ∧ (-6977077352592041631050870) ≤ r.2.1 := by decide +kernel
private theorem eb78_s49 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8061; r.1 = true ∧ (-5256732449193987262853658) ≤ r.2.1 := by decide +kernel
private theorem eb78_s50 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 8054 8061; r.1 = true ∧ (-9167678684494619207109330) ≤ r.2.1 := by decide +kernel
private theorem eb78_s51 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 8053; r.1 = true ∧ (-21401488486280648101013858) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 8053 8054 8061 (-6977077352592041631050870) (-5256732449193987262853658) (-9167678684494619207109330) (by decide +kernel) eb78_s48 eb78_s49 eb78_s50
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb78_s52 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 8037 8053; r.1 = true ∧ (-35296799486396385236527262) ≤ r.2.1 := by decide +kernel
private theorem eb78_s53 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 8036; r.1 = true ∧ (-84802750809751013407558982) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 8036 8037 8053 (-28104462837073980070017862) (-21401488486280648101013858) (-35296799486396385236527262) (by decide +kernel) eb78_s47 eb78_s51 eb78_s52
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb78_s54 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 8003 8036; r.1 = true ∧ (-122898253291119755238069432) ≤ r.2.1 := by decide +kernel
private theorem eb78_s55 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 8002; r.1 = true ∧ (-306208846571038500427163797) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 8002 8003 8036 (-98507842470167731781535383) (-84802750809751013407558982) (-122898253291119755238069432) (by decide +kernel) eb78_s43 eb78_s53 eb78_s54
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb78_s56 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8072; r.1 = true ∧ (-321717890394792406814882) ≤ r.2.1 := by decide +kernel
private theorem eb78_s57 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 8079; r.1 = true ∧ (-17091050186030668721398) ≤ r.2.1 := by decide +kernel
private theorem eb78_s58 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 8072 8079; r.1 = true ∧ (-119257123314160569144850) ≤ r.2.1 := by decide +kernel
private theorem eb78_s59 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 8071; r.1 = true ∧ (-458066063894983644681130) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 8071 8072 8079 (-321717890394792406814882) (-17091050186030668721398) (-119257123314160569144850) (by decide +kernel) eb78_s56 eb78_s57 eb78_s58
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb78_s60 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 8087; r.1 = true ∧ (-600352699448317257296) ≤ r.2.1 := by decide +kernel
private theorem eb78_s61 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 8071 8087; r.1 = true ∧ (-25365182713188170225100) ≤ r.2.1 := by decide +kernel
private theorem eb78_s62 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 8070; r.1 = true ∧ (-484031599307620132163526) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 8070 8071 8087 (-458066063894983644681130) (-600352699448317257296) (-25365182713188170225100) (by decide +kernel) eb78_s59 eb78_s60 eb78_s61
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb78_s63 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 8104; r.1 = true ∧ (-20970832795996064361) ≤ r.2.1 := by decide +kernel
private theorem eb78_s64 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 8120; r.1 = true ∧ (-3549813381660190765356) ≤ r.2.1 := by decide +kernel
private theorem eb78_s65 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 8104 8120; r.1 = true ∧ (-457747078737645813386) ≤ r.2.1 := by decide +kernel
private theorem eb78_s66 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 8103; r.1 = true ∧ (-4028531293193832643103) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 8103 8104 8120 (-20970832795996064361) (-3549813381660190765356) (-457747078737645813386) (by decide +kernel) eb78_s63 eb78_s64 eb78_s65
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb78_s67 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 8070 8103; r.1 = true ∧ (-58184944383054468478052) ≤ r.2.1 := by decide +kernel
private theorem eb78_s68 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 8069; r.1 = true ∧ (-546245074983868433284681) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 8069 8070 8103 (-484031599307620132163526) (-4028531293193832643103) (-58184944383054468478052) (by decide +kernel) eb78_s62 eb78_s66 eb78_s67
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb78_s69 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 8002 8069; r.1 = true ∧ (-15560651262312790928334508) ≤ r.2.1 := by decide +kernel
private theorem eb78_s70 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 8001; r.1 = true ∧ (-322315742908335159788782986) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 8001 8002 8069 (-306208846571038500427163797) (-546245074983868433284681) (-15560651262312790928334508) (by decide +kernel) eb78_s55 eb78_s68 eb78_s69
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb78_s71 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 7867 8001; r.1 = true ∧ (-155937395264736712410473172) ≤ r.2.1 := by decide +kernel
def energyBlock78Lo : Int := (-523983990395683515938934781)
theorem energyBlock78_ok : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 64 7866; r.1 = true ∧ energyBlock78Lo ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 63 7866 7867 8001 (-45730852222611643739678623) (-322315742908335159788782986) (-155937395264736712410473172) (by decide +kernel) eb78_s33 eb78_s70 eb78_s71
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

private theorem eb53_s0 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4889; r.1 = true ∧ (-56958245732669432942212508) ≤ r.2.1 := by decide +kernel
private theorem eb53_s1 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4896; r.1 = true ∧ (-58432175366412703367046025) ≤ r.2.1 := by decide +kernel
private theorem eb53_s2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 4889 4896; r.1 = true ∧ (-87072175230567064749872172) ≤ r.2.1 := by decide +kernel
private theorem eb53_s3 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4888; r.1 = true ∧ (-202462596329649201059130705) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 4888 4889 4896 (-56958245732669432942212508) (-58432175366412703367046025) (-87072175230567064749872172) (by decide +kernel) eb53_s0 eb53_s1 eb53_s2
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb53_s4 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4904; r.1 = true ∧ (-56293782831833560630895191) ≤ r.2.1 := by decide +kernel
private theorem eb53_s5 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4911; r.1 = true ∧ (-62602651793870395059479782) ≤ r.2.1 := by decide +kernel
private theorem eb53_s6 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 4904 4911; r.1 = true ∧ (-89296422757077370334839376) ≤ r.2.1 := by decide +kernel
private theorem eb53_s7 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4903; r.1 = true ∧ (-208192857382781326025214349) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 4903 4904 4911 (-56293782831833560630895191) (-62602651793870395059479782) (-89296422757077370334839376) (by decide +kernel) eb53_s4 eb53_s5 eb53_s6
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb53_s8 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 4888 4903; r.1 = true ∧ (-295657168178660625308245390) ≤ r.2.1 := by decide +kernel
private theorem eb53_s9 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 4887; r.1 = true ∧ (-706312621891091152392590444) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 4887 4888 4903 (-202462596329649201059130705) (-208192857382781326025214349) (-295657168178660625308245390) (by decide +kernel) eb53_s3 eb53_s7 eb53_s8
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb53_s10 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4921; r.1 = true ∧ (-27324284742214777422121223) ≤ r.2.1 := by decide +kernel
private theorem eb53_s11 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4928; r.1 = true ∧ (-4012694794612494584783986) ≤ r.2.1 := by decide +kernel
private theorem eb53_s12 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 4921 4928; r.1 = true ∧ (-16065329259470204729309218) ≤ r.2.1 := by decide +kernel
private theorem eb53_s13 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4920; r.1 = true ∧ (-47402308796297476736214427) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 4920 4921 4928 (-27324284742214777422121223) (-4012694794612494584783986) (-16065329259470204729309218) (by decide +kernel) eb53_s10 eb53_s11 eb53_s12
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb53_s14 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4937; r.1 = true ∧ (-2149454416664433155004586) ≤ r.2.1 := by decide +kernel
private theorem eb53_s15 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 4944; r.1 = true ∧ (-291618164059614189539352) ≤ r.2.1 := by decide +kernel
private theorem eb53_s16 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 4937 4944; r.1 = true ∧ (-1263172751254394328136342) ≤ r.2.1 := by decide +kernel
private theorem eb53_s17 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4936; r.1 = true ∧ (-3704245331978441672680280) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 4936 4937 4944 (-2149454416664433155004586) (-291618164059614189539352) (-1263172751254394328136342) (by decide +kernel) eb53_s14 eb53_s15 eb53_s16
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb53_s18 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 4920 4936; r.1 = true ∧ (-19935855373560332436282962) ≤ r.2.1 := by decide +kernel
private theorem eb53_s19 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 4919; r.1 = true ∧ (-71042409501836250845177669) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 4919 4920 4936 (-47402308796297476736214427) (-3704245331978441672680280) (-19935855373560332436282962) (by decide +kernel) eb53_s13 eb53_s17 eb53_s18
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb53_s20 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 4887 4919; r.1 = true ∧ (-309822635249626162875249608) ≤ r.2.1 := by decide +kernel
private theorem eb53_s21 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 4886; r.1 = true ∧ (-1087177666642553566113017721) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 4886 4887 4919 (-706312621891091152392590444) (-71042409501836250845177669) (-309822635249626162875249608) (by decide +kernel) eb53_s9 eb53_s19 eb53_s20
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb53_s22 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4954; r.1 = true ∧ (-14764532223603504130791) ≤ r.2.1 := by decide +kernel
private theorem eb53_s23 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4970; r.1 = true ∧ (-19859497073488108799) ≤ r.2.1 := by decide +kernel
private theorem eb53_s24 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 4954 4970; r.1 = true ∧ (-890351981824544072296) ≤ r.2.1 := by decide +kernel
private theorem eb53_s25 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 4953; r.1 = true ∧ (-15674743702501536311886) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 4953 4954 4970 (-14764532223603504130791) (-19859497073488108799) (-890351981824544072296) (by decide +kernel) eb53_s22 eb53_s23 eb53_s24
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb53_s26 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 4987; r.1 = true ∧ (-6808317308963947340) ≤ r.2.1 := by decide +kernel
private theorem eb53_s27 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5003; r.1 = true ∧ (-4395515279057284489) ≤ r.2.1 := by decide +kernel
private theorem eb53_s28 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 4987 5003; r.1 = true ∧ (-7505580274646924406) ≤ r.2.1 := by decide +kernel
private theorem eb53_s29 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 4986; r.1 = true ∧ (-18709412862668156235) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 4986 4987 5003 (-6808317308963947340) (-4395515279057284489) (-7505580274646924406) (by decide +kernel) eb53_s26 eb53_s27 eb53_s28
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb53_s30 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 4953 4986; r.1 = true ∧ (-755534005701557853982) ≤ r.2.1 := by decide +kernel
private theorem eb53_s31 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 4952; r.1 = true ∧ (-16448987121065762322103) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 4952 4953 4986 (-15674743702501536311886) (-18709412862668156235) (-755534005701557853982) (by decide +kernel) eb53_s25 eb53_s29 eb53_s30
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb53_s32 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 4886 4952; r.1 = true ∧ (-4814322131524061321371086) ≤ r.2.1 := by decide +kernel
private theorem eb53_s33 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 4885; r.1 = true ∧ (-1092008437761198693196710910) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 4885 4886 4952 (-1087177666642553566113017721) (-16448987121065762322103) (-4814322131524061321371086) (by decide +kernel) eb53_s21 eb53_s31 eb53_s32
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb53_s34 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5022; r.1 = true ∧ (-7862104095774577193) ≤ r.2.1 := by decide +kernel
private theorem eb53_s35 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5038; r.1 = true ∧ (-43545166300533328650) ≤ r.2.1 := by decide +kernel
private theorem eb53_s36 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 5022 5038; r.1 = true ∧ (-28706110000023890508) ≤ r.2.1 := by decide +kernel
private theorem eb53_s37 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 5021; r.1 = true ∧ (-80113380396331796351) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 5021 5022 5038 (-7862104095774577193) (-43545166300533328650) (-28706110000023890508) (by decide +kernel) eb53_s34 eb53_s35 eb53_s36
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb53_s38 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5056; r.1 = true ∧ (-6402734880278711600790) ≤ r.2.1 := by decide +kernel
private theorem eb53_s39 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5063; r.1 = true ∧ (-440806383937577393130096) ≤ r.2.1 := by decide +kernel
private theorem eb53_s40 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 5056 5063; r.1 = true ∧ (-84004879644426846907410) ≤ r.2.1 := by decide +kernel
private theorem eb53_s41 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5055; r.1 = true ∧ (-531213998462282951638296) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 5055 5056 5063 (-6402734880278711600790) (-440806383937577393130096) (-84004879644426846907410) (by decide +kernel) eb53_s38 eb53_s39 eb53_s40
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb53_s42 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5072; r.1 = true ∧ (-2559722361063229281103072) ≤ r.2.1 := by decide +kernel
private theorem eb53_s43 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5079; r.1 = true ∧ (-21594127167079871345350024) ≤ r.2.1 := by decide +kernel
private theorem eb53_s44 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 5072 5079; r.1 = true ∧ (-11395697728882023505560426) ≤ r.2.1 := by decide +kernel
private theorem eb53_s45 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5071; r.1 = true ∧ (-35549547257025124132013522) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 5071 5072 5079 (-2559722361063229281103072) (-21594127167079871345350024) (-11395697728882023505560426) (by decide +kernel) eb53_s42 eb53_s43 eb53_s44
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb53_s46 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 5055 5071; r.1 = true ∧ (-6406248977834200392266632) ≤ r.2.1 := by decide +kernel
private theorem eb53_s47 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 5054; r.1 = true ∧ (-42487010233321607475918450) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 5054 5055 5071 (-531213998462282951638296) (-35549547257025124132013522) (-6406248977834200392266632) (by decide +kernel) eb53_s41 eb53_s45 eb53_s46
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb53_s48 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 5021 5054; r.1 = true ∧ (-81247258752116642369500) ≤ r.2.1 := by decide +kernel
private theorem eb53_s49 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 5020; r.1 = true ∧ (-42568337605454120450084301) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 5020 5021 5054 (-80113380396331796351) (-42487010233321607475918450) (-81247258752116642369500) (by decide +kernel) eb53_s37 eb53_s47 eb53_s48
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb53_s50 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5090; r.1 = true ∧ (-42435997263950188552422008) ≤ r.2.1 := by decide +kernel
private theorem eb53_s51 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5097; r.1 = true ∧ (-59544661904259010673813685) ≤ r.2.1 := by decide +kernel
private theorem eb53_s52 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 5090 5097; r.1 = true ∧ (-75586471188989989637972376) ≤ r.2.1 := by decide +kernel
private theorem eb53_s53 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5089; r.1 = true ∧ (-177567130357199188864208069) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 5089 5090 5097 (-42435997263950188552422008) (-59544661904259010673813685) (-75586471188989989637972376) (by decide +kernel) eb53_s50 eb53_s51 eb53_s52
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb53_s54 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5106; r.1 = true ∧ (-25290678193214071394869962) ≤ r.2.1 := by decide +kernel
private theorem eb53_s55 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5113; r.1 = true ∧ (-3921741012800785885348974) ≤ r.2.1 := by decide +kernel
private theorem eb53_s56 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 5106 5113; r.1 = true ∧ (-15436369602781903875048834) ≤ r.2.1 := by decide +kernel
private theorem eb53_s57 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5105; r.1 = true ∧ (-44648788808796761155267770) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 5105 5106 5113 (-25290678193214071394869962) (-3921741012800785885348974) (-15436369602781903875048834) (by decide +kernel) eb53_s54 eb53_s55 eb53_s56
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb53_s58 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 5089 5105; r.1 = true ∧ (-130140539059001574992615508) ≤ r.2.1 := by decide +kernel
private theorem eb53_s59 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 5088; r.1 = true ∧ (-352356458224997525012091347) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 5088 5089 5105 (-177567130357199188864208069) (-44648788808796761155267770) (-130140539059001574992615508) (by decide +kernel) eb53_s53 eb53_s57 eb53_s58
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb53_s60 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5123; r.1 = true ∧ (-695896741487567178701290) ≤ r.2.1 := by decide +kernel
private theorem eb53_s61 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 59 5130; r.1 = true ∧ (-53836365685284702216246) ≤ r.2.1 := by decide +kernel
private theorem eb53_s62 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 5123 5130; r.1 = true ∧ (-318893503127881252619236) ≤ r.2.1 := by decide +kernel
private theorem eb53_s63 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5122; r.1 = true ∧ (-1068626610300733133536772) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 59 5122 5123 5130 (-695896741487567178701290) (-53836365685284702216246) (-318893503127881252619236) (by decide +kernel) eb53_s60 eb53_s61 eb53_s62
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb53_s64 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 60 5138; r.1 = true ∧ (-598821506270618048207) ≤ r.2.1 := by decide +kernel
private theorem eb53_s65 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 5122 5138; r.1 = true ∧ (-40061500780530102663638) ≤ r.2.1 := by decide +kernel
private theorem eb53_s66 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 61 5121; r.1 = true ∧ (-1109286932587533854248617) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 60 5121 5122 5138 (-1068626610300733133536772) (-598821506270618048207) (-40061500780530102663638) (by decide +kernel) eb53_s63 eb53_s64 eb53_s65
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb53_s67 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 5088 5121; r.1 = true ∧ (-26498753629415503276367252) ≤ r.2.1 := by decide +kernel
private theorem eb53_s68 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 62 5087; r.1 = true ∧ (-379964498787000562142707216) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 61 5087 5088 5121 (-352356458224997525012091347) (-1109286932587533854248617) (-26498753629415503276367252) (by decide +kernel) eb53_s59 eb53_s66 eb53_s67
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb53_s69 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 5020 5087; r.1 = true ∧ (-179916419039129643341556682) ≤ r.2.1 := by decide +kernel
private theorem eb53_s70 : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 63 5019; r.1 = true ∧ (-602449255431584325934348199) ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 62 5019 5020 5087 (-42568337605454120450084301) (-379964498787000562142707216) (-179916419039129643341556682) (by decide +kernel) eb53_s49 eb53_s68 eb53_s69
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb53_s71 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 4885 5019; r.1 = true ∧ (-735548592983483598054466282) ≤ r.2.1 := by decide +kernel
def energyBlock53Lo : Int := (-2430006286176266617185525391)
theorem energyBlock53_ok : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 64 4884; r.1 = true ∧ energyBlock53Lo ≤ r.2.1 := by
  have h := evalEnergyDiagFast_split getTree getKnot getHeight getSlope 63 4884 4885 5019 (-1092008437761198693196710910) (-602449255431584325934348199) (-735548592983483598054466282) (by decide +kernel) eb53_s33 eb53_s70 eb53_s71
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

private theorem eb55_s0 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 4885 5154; r.1 = true ∧ (-785148125602571369798650118) ≤ r.2.1 := by decide +kernel
private theorem eb55_s1 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 5020 5155; r.1 = true ∧ (-151166402063372741559527544) ≤ r.2.1 := by decide +kernel
private theorem eb55_s2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 5087 5157; r.1 = true ∧ (-68998826857742930188901086) ≤ r.2.1 := by decide +kernel
private theorem eb55_s3 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 59 5087 5190; r.1 = true ∧ (-482922960789047640681778502) ≤ r.2.1 := by decide +kernel
private theorem eb55_s4 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 5087 5156; r.1 = true ∧ (-551921787646790570870679588) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 59 5087 5156 5157 5190 (-68998826857742930188901086) (-482922960789047640681778502) (by decide +kernel) eb55_s2 eb55_s3
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb55_s5 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 60 5087 5223; r.1 = true ∧ (-61708300002245605166773786) ≤ r.2.1 := by decide +kernel
private theorem eb55_s6 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 61 5087 5155; r.1 = true ∧ (-613630087649036176037453374) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 60 5087 5155 5156 5223 (-551921787646790570870679588) (-61708300002245605166773786) (by decide +kernel) eb55_s4 eb55_s5
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb55_s7 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 5019 5155; r.1 = true ∧ (-764796489712408917596980918) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 61 5019 5155 5020 5087 (-151166402063372741559527544) (-613630087649036176037453374) (by decide +kernel) eb55_s1 eb55_s6
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
private theorem eb55_s8 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 62 5019 5290; r.1 = true ∧ (-279468455604348221210281184) ≤ r.2.1 := by decide +kernel
private theorem eb55_s9 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 63 5019 5154; r.1 = true ∧ (-1044264945316757138807262102) ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitB getTree getKnot getHeight getSlope 62 5019 5154 5155 5290 (-764796489712408917596980918) (-279468455604348221210281184) (by decide +kernel) eb55_s7 eb55_s8
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩
def energyBlock55Lo : Int := (-1829413070919328508605912220)
theorem energyBlock55_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 4884 5154; r.1 = true ∧ energyBlock55Lo ≤ r.2.1 := by
  have h := evalEnergyOffdiagFast_splitA getTree getKnot getHeight getSlope 63 4884 5154 4885 5019 (-785148125602571369798650118) (-1044264945316757138807262102) (by decide +kernel) eb55_s0 eb55_s9
  exact ⟨h.1, Int.le_trans (by decide +kernel) h.2⟩

def energyBlock79Lo : Int := (-677725869469600187769312028)
theorem energyBlock79_ok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 7596 7866; r.1 = true ∧ energyBlock79Lo ≤ r.2.1 := by decide +kernel

end Trace86.Cert

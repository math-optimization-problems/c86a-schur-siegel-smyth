module

public import Trace86.FmmNatFastSound3
public import Trace86.FmmEnergySound2

@[expose] public section

open Real AuxCore

namespace Trace86.Fmm

private lemma nat_add_eq_zero_iff5 {a b : ℕ} (h : Nat.add a b = 0) : a = 0 ∧ b = 0 := by
  change a + b = 0 at h; omega

private lemma list_eq_7 {α : Type*} {l : List α} (h : l.length = 7) :
    ∃ x0 x1 x2 x3 x4 x5 x6, l = [x0, x1, x2, x3, x4, x5, x6] := by
  cases l with | nil => simp at h | cons x0 l =>
  cases l with | nil => simp at h | cons x1 l =>
  cases l with | nil => simp at h | cons x2 l =>
  cases l with | nil => simp at h | cons x3 l =>
  cases l with | nil => simp at h | cons x4 l =>
  cases l with | nil => simp at h | cons x5 l =>
  cases l with | nil => simp at h | cons x6 l =>
  cases l with | cons _ _ => simp at h | nil =>
  exact ⟨x0, x1, x2, x3, x4, x5, x6, rfl⟩

private lemma energy_consts_ok :
    (List.range 14).all (fun i => decide (0 < binomDens14.getD (i + 1) 0)) = true ∧
    (9634213593615369365975678310686264293263346237440000 = 1 * binomDens14.getD 1 0 ∧ 9634213593615369365975678310686264293263346237439999 = 9634213593615369365975678310686264293263346237440000 - 1 ∧ 6962525309737012990175351474055491777865223702897839762771599108496094203849128017920000 = 722687455710044196936509156811612618 * 9634213593615369365975678310686264293263346237440000 ∧ 994646472819573284310764496293641680200912301594695434880927953786318994025066751066112 = (1 + 1) * MM_BIN) ∧
    (9634213593615369365975678310686264293263346237440000 = 2 * binomDens14.getD 2 0 ∧ 9634213593615369365975678310686264293263346237439999 = 9634213593615369365975678310686264293263346237440000 - 1 ∧ 10443787964605519485263027211083237657163621960731390278181720352057877012510345789440000 = 1084031183565066295404763735217418926 * 9634213593615369365975678310686264293263346237440000 ∧ 1491969709229359926466146744440462520301368452392043152321391930679478491037600126599168 = (2 + 1) * MM_BIN) ∧
    (4817106796807684682987839155343132146631673118720000 = 3 * binomDens14.getD 3 0 ∧ 4817106796807684682987839155343132146631673118719999 = 4817106796807684682987839155343132146631673118720000 - 1 ∧ 13925050619474025980350702948110983531644913421757256110604002440276527674539890442240000 = 2890749822840176787746036627246450467 * 4817106796807684682987839155343132146631673118720000 ∧ 1989292945639146568621528992587283360401824603189390869761855907572637988050133502132224 = (3 + 1) * MM_BIN) ∧
    (1605702265602561560995946385114377382210557706240000 = 4 * binomDens14.getD 4 0 ∧ 1605702265602561560995946385114377382210557706239999 = 1605702265602561560995946385114377382210557706240000 - 1 ∧ 17406313274342532475438378685138729406126204882783121943026284528495178336569435095040000 = 10840311835650662954047637352174189246 * 1605702265602561560995946385114377382210557706240000 ∧ 2486616182048933210776911240734104200502280753986738587202319884465797485062666877665280 = (4 + 1) * MM_BIN) ∧
    (401425566400640390248986596278594345552639426560000 = 5 * binomDens14.getD 5 0 ∧ 401425566400640390248986596278594345552639426559999 = 401425566400640390248986596278594345552639426560000 - 1 ∧ 20887575929211038970526054422166475284621752007815391677938432579499772454125374013440000 = 52033496811123182179428659290436108374 * 401425566400640390248986596278594345552639426560000 ∧ 2983939418458719852932293488880925040602736904784086304642783861358956982075200253198336 = (5 + 1) * MM_BIN) ∧
    (80285113280128078049797319255718869110527885312000 = 6 * binomDens14.getD 6 0 ∧ 80285113280128078049797319255718869110527885311999 = 80285113280128078049797319255718869110527885312000 - 1 ∧ 24368838584079545465613730159194221165044141851570735286045716292641619430333982179328000 = 303528731398218562713333845860877298844 * 80285113280128078049797319255718869110527885312000 ∧ 3481262654868506495087675737027745880703193055581434022083247838252116479087733628731392 = (6 + 1) * MM_BIN) ∧
    (13380852213354679674966219875953144851754647552000 = 7 * binomDens14.getD 7 0 ∧ 13380852213354679674966219875953144851754647551999 = 13380852213354679674966219875953144851754647552000 - 1 ∧ 27850101238948051960701405896221967045640482774099689729927560864170857289615400763392000 = 2081339872444927287177146371617444334921 * 13380852213354679674966219875953144851754647552000 ∧ 3978585891278293137243057985174566720803649206378781739523711815145275976100267004264448 = (7 + 1) * MM_BIN) ∧
    (1911550316193525667852317125136163550250663936000 = 8 * binomDens14.getD 8 0 ∧ 1911550316193525667852317125136163550250663935999 = 1911550316193525667852317125136163550250663936000 - 1 ∧ 31331363893816558455789081633249712926332401212438320457202021291956903326409352544256000 = 16390551495503802386520027676487374137496 * 1911550316193525667852317125136163550250663936000 ∧ 4475909127688079779398440233321387560904105357176129456964175792038435473112800379797504 = (8 + 1) * MM_BIN) ∧
    (238943789524190708481539640642020443781332992000 = 9 * binomDens14.getD 9 0 ∧ 238943789524190708481539640642020443781332991999 = 238943789524190708481539640642020443781332992000 - 1 ∧ 34812626548685064950876757370277458807032204795831249477856372527884136037848088313856000 = 145693791071144910102400246013221103444393 * 238943789524190708481539640642020443781332992000 ∧ 4973232364097866421553822481468208401004561507973477174404639768931594970125333755330560 = (9 + 1) * MM_BIN) ∧
    (26549309947132300942393293404668938197925888000 = 10 * binomDens14.getD 10 0 ∧ 26549309947132300942393293404668938197925887999 = 26549309947132300942393293404668938197925888000 - 1 ∧ 38293889203553571445964433107305204687735167747107887242322868565726524352932377264128000 = 1442368531604334610013762435530888924099481 * 26549309947132300942393293404668938197925888000 ∧ 5470555600507653063709204729615029241105017658770824891845103745824754467137867130863616 = (10 + 1) * MM_BIN) ∧
    (2654930994713230094239329340466893819792588800 = 11 * binomDens14.getD 11 0 ∧ 2654930994713230094239329340466893819792588799 = 2654930994713230094239329340466893819792588800 - 1 ∧ 41775151858422077941052108844332950568438321853416144359356149835281426284371691280793600 = 15734929435683650291059226569427879171994322 * 2654930994713230094239329340466893819792588800 ∧ 5967878836917439705864586977761850081205473809568172609285567722717913964150400506396672 = (11 + 1) * MM_BIN) ∧
    (241357363155748190385393576406081256344780800 = 12 * binomDens14.getD 12 0 ∧ 241357363155748190385393576406081256344780799 = 241357363155748190385393576406081256344780800 - 1 ∧ 45256414513290584436139784581360696449141509991112606436884275445330601473268149911552000 = 187507909108563499301789116619015560132932315 * 241357363155748190385393576406081256344780800 ∧ 6465202073327226348019969225908670921305929960365520326726031699611073461162933881929728 = (12 + 1) * MM_BIN) ∧
    (20113113596312349198782798033840104695398400 = 13 * binomDens14.getD 13 0 ∧ 20113113596312349198782798033840104695398399 = 20113113596312349198782798033840104695398400 - 1 ∧ 48737677168159090931227460318388442329844702815164536455189764371771718546909002570137600 = 2423179133095282144823120891691893392487125289 * 20113113596312349198782798033840104695398400 ∧ 6962525309737012990175351474055491761406386111162868044166495676504232958175467257462784 = (13 + 1) * MM_BIN) ∧
    (1547162584331719169137138310295392668876800 = 14 * binomDens14.getD 14 0 ∧ 1547162584331719169137138310295392668876799 = 1547162584331719169137138310295392668876800 - 1 ∧ 52218939823027597426315136055416188210547895835706114683623587778629401028064724176076800 = 33751423639541429874322040991422800823927816501 * 1547162584331719169137138310295392668876800 ∧ 7459848546146799632330733722202312601506842261960215761606959653397392455188000632995840 = (14 + 1) * MM_BIN) := by
  decide

private lemma sum14_alt_bounds5
    {l1 h1 x1 l2 h2 x2 l3 h3 x3 l4 h4 x4 l5 h5 x5 l6 h6 x6 l7 h7 x7
     l8 h8 x8 l9 h9 x9 l10 h10 x10 l11 h11 x11 l12 h12 x12 l13 h13 x13 l14 h14 x14 : ℝ}
    (t1 : l1 ≤ x1 ∧ x1 ≤ h1) (t2 : l2 ≤ x2 ∧ x2 ≤ h2) (t3 : l3 ≤ x3 ∧ x3 ≤ h3)
    (t4 : l4 ≤ x4 ∧ x4 ≤ h4) (t5 : l5 ≤ x5 ∧ x5 ≤ h5) (t6 : l6 ≤ x6 ∧ x6 ≤ h6)
    (t7 : l7 ≤ x7 ∧ x7 ≤ h7) (t8 : l8 ≤ x8 ∧ x8 ≤ h8) (t9 : l9 ≤ x9 ∧ x9 ≤ h9)
    (t10 : l10 ≤ x10 ∧ x10 ≤ h10) (t11 : l11 ≤ x11 ∧ x11 ≤ h11) (t12 : l12 ≤ x12 ∧ x12 ≤ h12)
    (t13 : l13 ≤ x13 ∧ x13 ≤ h13) (t14 : l14 ≤ x14 ∧ x14 ≤ h14) :
    (l1 + l3 + l5 + l7 + l9 + l11 + l13) - (h2 + h4 + h6 + h8 + h10 + h12 + h14) ≤
      x1 - x2 + x3 - x4 + x5 - x6 + x7 - x8 + x9 - x10 + x11 - x12 + x13 - x14 ∧
    x1 - x2 + x3 - x4 + x5 - x6 + x7 - x8 + x9 - x10 + x11 - x12 + x13 - x14 ≤
      (h1 + h3 + h5 + h7 + h9 + h11 + h13) - (l2 + l4 + l6 + l8 + l10 + l12 + l14) := by
  constructor
  · linarith [t1.1, t2.2, t3.1, t4.2, t5.1, t6.2, t7.1, t8.2, t9.1, t10.2, t11.1, t12.2, t13.1, t14.2]
  · linarith [t1.2, t2.1, t3.2, t4.1, t5.2, t6.1, t7.2, t8.1, t9.2, t10.1, t11.2, t12.1, t13.2, t14.1]

private lemma sum6_alt_bounds5
    {l1 h1 x1 l2 h2 x2 l3 h3 x3 l4 h4 x4 l5 h5 x5 l6 h6 x6 : ℝ}
    (t1 : l1 ≤ x1 ∧ x1 ≤ h1) (t2 : l2 ≤ x2 ∧ x2 ≤ h2) (t3 : l3 ≤ x3 ∧ x3 ≤ h3)
    (t4 : l4 ≤ x4 ∧ x4 ≤ h4) (t5 : l5 ≤ x5 ∧ x5 ≤ h5) (t6 : l6 ≤ x6 ∧ x6 ≤ h6) :
    (l1 + l3 + l5) - (h2 + h4 + h6) ≤ x1 - x2 + x3 - x4 + x5 - x6 ∧
    x1 - x2 + x3 - x4 + x5 - x6 ≤ (h1 + h3 + h5) - (l2 + l4 + l6) := by
  constructor
  · linarith [t1.1, t2.2, t3.1, t4.2, t5.1, t6.2]
  · linarith [t1.2, t2.1, t3.2, t4.1, t5.2, t6.1]

private lemma div_pow_step (x B : ℕ) : ∀ k : ℕ, Nat.div (x / B ^ k) B = x / B ^ (k + 1) := fun k => by
  change (x / B ^ k) / B = x / B ^ (k + 1); rw [Nat.div_div_eq_div_mul, pow_succ]

private lemma div_pow_1 (x B : ℕ) : Nat.div x B = x / B ^ 1 := by
  change x / B = x / B ^ 1; rw [pow_one]

private lemma energyStepNat_spec {k d0 d dm1 Q qkd kMM pL pR1 pR2 sA sB : ℕ} {T : ℝ}
    (hk : 0 < k) (hd0 : 0 < d0) (hd : d = k * d0) (hdm1 : dm1 = d - 1) (hqkd : qkd = Q * d)
    (habs : |T * (S : ℝ) * (d0 : ℝ) -
      ((((pL % B_BIN : ℕ) : ℤ) + (kMM : ℤ) - (M_BIN : ℤ) * (sA : ℤ) - (M_BIN : ℤ) * (sB : ℤ) : ℤ) : ℝ)| ≤
      ((Nat.add (pR1 % B_BIN) (pR2 % B_BIN) : ℕ) : ℝ))
    (hbad : (energyStepNat pL pR1 pR2 sA sB kMM qkd d dm1).1 = 0) :
    (((energyStepNat pL pR1 pR2 sA sB kMM qkd d dm1).2.1 : ℕ) : ℝ) - (Q : ℝ) ≤ (S : ℝ) * (T / (k : ℝ)) ∧
    (S : ℝ) * (T / (k : ℝ)) ≤ (((energyStepNat pL pR1 pR2 sA sB kMM qkd d dm1).2.2 : ℕ) : ℝ) - (Q : ℝ) := by
  subst hdm1
  exact energy_term_shift_spec hk hd0 hd hqkd habs hbad

private lemma tuple5_fst_zero5 {α β γ δ : Type} {t : ℕ × α × β × γ × δ} (h : t.1 = 0) :
    t = (0, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2) := by
  rcases t with ⟨b, a1, a2, a3, a4⟩; dsimp only at h ⊢; subst h; rfl

theorem unpack14EnergySum_spec {mA rA aA mB rB hBL sAs sBs : List ℕ} {aLP aLN aHP aHN : ℕ} {fa fb : ℕ → ℝ}
    (hmA : mA.length = 15) (hrA : rA.length = 15) (haA : aA.length = 15)
    (hmB : mB.length = 15) (hrB : rB.length = 15) (hhB : hBL.length = 15)
    (hsALen : sAs.length = 15) (hsBLen : sBs.length = 15)
    (hsA : ∀ k < 15, sAs.getD k 0 = ∑ i ∈ Finset.range (k + 1), mA.getD i 0)
    (hsB : ∀ k < 15, sBs.getD k 0 = ∑ j ∈ Finset.range (k + 1), mB.getD j 0)
    (hA : ∀ i < 15, mA.getD i 0 ≤ 2 * M_BIN ∧ rA.getD i 0 ≤ M_BIN ∧
      ((mA.getD i 0 : ℤ) - (M_BIN : ℤ)).natAbs = aA.getD i 0 ∧ aA.getD i 0 ≤ M_BIN ∧
      |(S : ℝ) * ((f14List.getD i 0 : ℝ) * fa i) - (((mA.getD i 0 : ℤ) - (M_BIN : ℤ) : ℤ) : ℝ)| ≤ (rA.getD i 0 : ℝ))
    (hB : ∀ j < 15, mB.getD j 0 ≤ 2 * M_BIN ∧ rB.getD j 0 ≤ M_BIN ∧
      hBL.getD j 0 = ((mB.getD j 0 : ℤ) - (M_BIN : ℤ)).natAbs + rB.getD j 0 ∧ hBL.getD j 0 ≤ 2 * M_BIN ∧
      |(S : ℝ) * ((f14List.getD j 0 : ℝ) * fb j) - (((mB.getD j 0 : ℤ) - (M_BIN : ℤ) : ℤ) : ℝ)| ≤ (rB.getD j 0 : ℝ))
    (hres : unpack14EnergySum (Nat.mul (packBase B_BIN mA) (packBase B_BIN mB))
              (Nat.mul (packBase B_BIN rA) (packBase B_BIN hBL))
              (Nat.mul (packBase B_BIN aA) (packBase B_BIN rB)) sAs sBs = some (aLP, aLN, aHP, aHN)) :
    let ser : ℝ := ∑ k ∈ Finset.range 14, (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) *
      ∑ r ∈ Finset.range (k + 2), ((Nat.choose (k + 1) r : ℕ) : ℝ) * (fa r * fb (k + 1 - r))
    ((aLP : ℝ) + (33940390623186167629470522353291270708627892809 : ℝ)) - ((aLN : ℝ) + (2439061893308843474624972859764911184701070384 : ℝ)) ≤ (S : ℝ) * ser ∧
    (S : ℝ) * ser ≤ ((aHP : ℝ) + (33940390623186167629470522353291270708627892809 : ℝ)) - ((aHN : ℝ) + (2439061893308843474624972859764911184701070384 : ℝ)) := by
  let pL0 := Nat.mul (packBase B_BIN mA) (packBase B_BIN mB)
  let pR10 := Nat.mul (packBase B_BIN rA) (packBase B_BIN hBL)
  let pR20 := Nat.mul (packBase B_BIN aA) (packBase B_BIN rB)
  delta unpack14EnergySum at hres; dsimp only at hres
  let u := unpack14EnergyCore pL0 pR10 pR20 sAs sBs
  cases hbq : Nat.beq u.1 0 with
  | false => rw [hbq] at hres; simp at hres
  | true =>
    rw [hbq] at hres; dsimp only at hres
    have hu0 : u.1 = 0 := Nat.beq_eq.mp hbq
    have hpair := Option.some.inj hres
    injection hpair with haLP hrest; injection hrest with haLN hrest; injection hrest with haHP haHN
    have heq : unpack14EnergyCore pL0 pR10 pR20 sAs sBs = (0, aLP, aLN, aHP, aHN) := by
      rw [← haLP, ← haLN, ← haHP, ← haHN]; exact tuple5_fst_zero5 hu0
    obtain ⟨sA0, sA1, sA2, sA3, sA4, sA5, sA6, sA7, sA8, sA9, sA10, sA11, sA12, sA13, sA14, rfl⟩ := list_eq_15 hsALen
    obtain ⟨sB0, sB1, sB2, sB3, sB4, sB5, sB6, sB7, sB8, sB9, sB10, sB11, sB12, sB13, sB14, rfl⟩ := list_eq_15 hsBLen
    delta unpack14EnergyCore at heq
    dsimp (config := { zeta := false }) only at heq
    extract_lets pL1 pR11 pR21 t1 pL2 pR12 pR22 t2 pL3 pR13 pR23 t3 pL4 pR14 pR24 t4
      pL5 pR15 pR25 t5 pL6 pR16 pR26 t6 pL7 pR17 pR27 t7 pL8 pR18 pR28 t8
      pL9 pR19 pR29 t9 pL10 pR110 pR210 t10 pL11 pR111 pR211 t11 pL12 pR112 pR212 t12
      pL13 pR113 pR213 t13 pL14 pR114 pR214 t14 badQ aLP' aLN' aHP' aHN' at heq
    injection heq with hbad hrest; injection hrest with haLP' hrest
    injection hrest with haLN' hrest; injection hrest with haHP' haHN'
    subst haLP' haLN' haHP' haHN'
    have hb1 : t1.1 = 0 := (nat_add_eq_zero_iff5 hbad).1; have hbad := (nat_add_eq_zero_iff5 hbad).2
    have hb2 : t2.1 = 0 := (nat_add_eq_zero_iff5 hbad).1; have hbad := (nat_add_eq_zero_iff5 hbad).2
    have hb3 : t3.1 = 0 := (nat_add_eq_zero_iff5 hbad).1; have hbad := (nat_add_eq_zero_iff5 hbad).2
    have hb4 : t4.1 = 0 := (nat_add_eq_zero_iff5 hbad).1; have hbad := (nat_add_eq_zero_iff5 hbad).2
    have hb5 : t5.1 = 0 := (nat_add_eq_zero_iff5 hbad).1; have hbad := (nat_add_eq_zero_iff5 hbad).2
    have hb6 : t6.1 = 0 := (nat_add_eq_zero_iff5 hbad).1; have hbad := (nat_add_eq_zero_iff5 hbad).2
    have hb7 : t7.1 = 0 := (nat_add_eq_zero_iff5 hbad).1; have hbad := (nat_add_eq_zero_iff5 hbad).2
    have hb8 : t8.1 = 0 := (nat_add_eq_zero_iff5 hbad).1; have hbad := (nat_add_eq_zero_iff5 hbad).2
    have hb9 : t9.1 = 0 := (nat_add_eq_zero_iff5 hbad).1; have hbad := (nat_add_eq_zero_iff5 hbad).2
    have hb10 : t10.1 = 0 := (nat_add_eq_zero_iff5 hbad).1; have hbad := (nat_add_eq_zero_iff5 hbad).2
    have hb11 : t11.1 = 0 := (nat_add_eq_zero_iff5 hbad).1; have hbad := (nat_add_eq_zero_iff5 hbad).2
    have hb12 : t12.1 = 0 := (nat_add_eq_zero_iff5 hbad).1; have hbad := (nat_add_eq_zero_iff5 hbad).2
    have hb13 : t13.1 = 0 := (nat_add_eq_zero_iff5 hbad).1; have hb14 : t14.1 = 0 := (nat_add_eq_zero_iff5 hbad).2
    have hL1 : pL1 = pL0 / B_BIN ^ 1 := div_pow_1 pL0 B_BIN
    have hL2 : pL2 = pL0 / B_BIN ^ 2 := by rw [show pL2 = Nat.div pL1 B_BIN from rfl, hL1, div_pow_step]
    have hL3 : pL3 = pL0 / B_BIN ^ 3 := by rw [show pL3 = Nat.div pL2 B_BIN from rfl, hL2, div_pow_step]
    have hL4 : pL4 = pL0 / B_BIN ^ 4 := by rw [show pL4 = Nat.div pL3 B_BIN from rfl, hL3, div_pow_step]
    have hL5 : pL5 = pL0 / B_BIN ^ 5 := by rw [show pL5 = Nat.div pL4 B_BIN from rfl, hL4, div_pow_step]
    have hL6 : pL6 = pL0 / B_BIN ^ 6 := by rw [show pL6 = Nat.div pL5 B_BIN from rfl, hL5, div_pow_step]
    have hL7 : pL7 = pL0 / B_BIN ^ 7 := by rw [show pL7 = Nat.div pL6 B_BIN from rfl, hL6, div_pow_step]
    have hL8 : pL8 = pL0 / B_BIN ^ 8 := by rw [show pL8 = Nat.div pL7 B_BIN from rfl, hL7, div_pow_step]
    have hL9 : pL9 = pL0 / B_BIN ^ 9 := by rw [show pL9 = Nat.div pL8 B_BIN from rfl, hL8, div_pow_step]
    have hL10 : pL10 = pL0 / B_BIN ^ 10 := by rw [show pL10 = Nat.div pL9 B_BIN from rfl, hL9, div_pow_step]
    have hL11 : pL11 = pL0 / B_BIN ^ 11 := by rw [show pL11 = Nat.div pL10 B_BIN from rfl, hL10, div_pow_step]
    have hL12 : pL12 = pL0 / B_BIN ^ 12 := by rw [show pL12 = Nat.div pL11 B_BIN from rfl, hL11, div_pow_step]
    have hL13 : pL13 = pL0 / B_BIN ^ 13 := by rw [show pL13 = Nat.div pL12 B_BIN from rfl, hL12, div_pow_step]
    have hL14 : pL14 = pL0 / B_BIN ^ 14 := by rw [show pL14 = Nat.div pL13 B_BIN from rfl, hL13, div_pow_step]
    have hR1_1 : pR11 = pR10 / B_BIN ^ 1 := div_pow_1 pR10 B_BIN
    have hR1_2 : pR12 = pR10 / B_BIN ^ 2 := by rw [show pR12 = Nat.div pR11 B_BIN from rfl, hR1_1, div_pow_step]
    have hR1_3 : pR13 = pR10 / B_BIN ^ 3 := by rw [show pR13 = Nat.div pR12 B_BIN from rfl, hR1_2, div_pow_step]
    have hR1_4 : pR14 = pR10 / B_BIN ^ 4 := by rw [show pR14 = Nat.div pR13 B_BIN from rfl, hR1_3, div_pow_step]
    have hR1_5 : pR15 = pR10 / B_BIN ^ 5 := by rw [show pR15 = Nat.div pR14 B_BIN from rfl, hR1_4, div_pow_step]
    have hR1_6 : pR16 = pR10 / B_BIN ^ 6 := by rw [show pR16 = Nat.div pR15 B_BIN from rfl, hR1_5, div_pow_step]
    have hR1_7 : pR17 = pR10 / B_BIN ^ 7 := by rw [show pR17 = Nat.div pR16 B_BIN from rfl, hR1_6, div_pow_step]
    have hR1_8 : pR18 = pR10 / B_BIN ^ 8 := by rw [show pR18 = Nat.div pR17 B_BIN from rfl, hR1_7, div_pow_step]
    have hR1_9 : pR19 = pR10 / B_BIN ^ 9 := by rw [show pR19 = Nat.div pR18 B_BIN from rfl, hR1_8, div_pow_step]
    have hR1_10 : pR110 = pR10 / B_BIN ^ 10 := by rw [show pR110 = Nat.div pR19 B_BIN from rfl, hR1_9, div_pow_step]
    have hR1_11 : pR111 = pR10 / B_BIN ^ 11 := by rw [show pR111 = Nat.div pR110 B_BIN from rfl, hR1_10, div_pow_step]
    have hR1_12 : pR112 = pR10 / B_BIN ^ 12 := by rw [show pR112 = Nat.div pR111 B_BIN from rfl, hR1_11, div_pow_step]
    have hR1_13 : pR113 = pR10 / B_BIN ^ 13 := by rw [show pR113 = Nat.div pR112 B_BIN from rfl, hR1_12, div_pow_step]
    have hR1_14 : pR114 = pR10 / B_BIN ^ 14 := by rw [show pR114 = Nat.div pR113 B_BIN from rfl, hR1_13, div_pow_step]
    have hR2_1 : pR21 = pR20 / B_BIN ^ 1 := div_pow_1 pR20 B_BIN
    have hR2_2 : pR22 = pR20 / B_BIN ^ 2 := by rw [show pR22 = Nat.div pR21 B_BIN from rfl, hR2_1, div_pow_step]
    have hR2_3 : pR23 = pR20 / B_BIN ^ 3 := by rw [show pR23 = Nat.div pR22 B_BIN from rfl, hR2_2, div_pow_step]
    have hR2_4 : pR24 = pR20 / B_BIN ^ 4 := by rw [show pR24 = Nat.div pR23 B_BIN from rfl, hR2_3, div_pow_step]
    have hR2_5 : pR25 = pR20 / B_BIN ^ 5 := by rw [show pR25 = Nat.div pR24 B_BIN from rfl, hR2_4, div_pow_step]
    have hR2_6 : pR26 = pR20 / B_BIN ^ 6 := by rw [show pR26 = Nat.div pR25 B_BIN from rfl, hR2_5, div_pow_step]
    have hR2_7 : pR27 = pR20 / B_BIN ^ 7 := by rw [show pR27 = Nat.div pR26 B_BIN from rfl, hR2_6, div_pow_step]
    have hR2_8 : pR28 = pR20 / B_BIN ^ 8 := by rw [show pR28 = Nat.div pR27 B_BIN from rfl, hR2_7, div_pow_step]
    have hR2_9 : pR29 = pR20 / B_BIN ^ 9 := by rw [show pR29 = Nat.div pR28 B_BIN from rfl, hR2_8, div_pow_step]
    have hR2_10 : pR210 = pR20 / B_BIN ^ 10 := by rw [show pR210 = Nat.div pR29 B_BIN from rfl, hR2_9, div_pow_step]
    have hR2_11 : pR211 = pR20 / B_BIN ^ 11 := by rw [show pR211 = Nat.div pR210 B_BIN from rfl, hR2_10, div_pow_step]
    have hR2_12 : pR212 = pR20 / B_BIN ^ 12 := by rw [show pR212 = Nat.div pR211 B_BIN from rfl, hR2_11, div_pow_step]
    have hR2_13 : pR213 = pR20 / B_BIN ^ 13 := by rw [show pR213 = Nat.div pR212 B_BIN from rfl, hR2_12, div_pow_step]
    have hR2_14 : pR214 = pR20 / B_BIN ^ 14 := by rw [show pR214 = Nat.div pR213 B_BIN from rfl, hR2_13, div_pow_step]
    have hcs := energy_consts_ok
    have hd0Pos : ∀ k, 1 ≤ k → k ≤ 14 → 0 < binomDens14.getD k 0 := fun k hk1 hk2 => by
      have h := List.all_eq_true.mp hcs.1 (k - 1) (List.mem_range.mpr (by omega))
      have hk : k - 1 + 1 = k := by omega
      simpa [hk] using h
    have hmk : ∀ (k pL pR1 pR2 sA sB kMM qkd d dm1 Q : ℕ) (t : ℕ × ℕ × ℕ),
        t = energyStepNat pL pR1 pR2 sA sB kMM qkd d dm1 → 1 ≤ k → k ≤ 14 →
        pL = pL0 / B_BIN ^ k → pR1 = pR10 / B_BIN ^ k → pR2 = pR20 / B_BIN ^ k →
        sA = ∑ i ∈ Finset.range (k + 1), mA.getD i 0 → sB = ∑ j ∈ Finset.range (k + 1), mB.getD j 0 →
        (d = k * binomDens14.getD k 0 ∧ dm1 = d - 1 ∧ qkd = Q * d ∧ kMM = (k + 1) * MM_BIN) →
        t.1 = 0 →
        ((t.2.1 : ℕ) : ℝ) - (Q : ℝ) ≤
          (S : ℝ) * ((∑ r ∈ Finset.range (k + 1), ((Nat.choose k r : ℕ) : ℝ) * (fa r * fb (k - r))) / (k : ℝ)) ∧
        (S : ℝ) * ((∑ r ∈ Finset.range (k + 1), ((Nat.choose k r : ℕ) : ℝ) * (fa r * fb (k - r))) / (k : ℝ)) ≤
          ((t.2.2 : ℕ) : ℝ) - (Q : ℝ) := by
      intro k pL pR1 pR2 sA sB kMM qkd d dm1 Q t ht hk1 hk2 hpL hpR1 hpR2 hsAk hsBk hc hbd
      subst ht
      have habs := binom_conv_abs_err (n := 15) (k := k) (by omega) (by omega) hmA hrA haA hmB hrB hhB hA hB
      exact energyStepNat_spec (by omega) (hd0Pos k hk1 hk2) hc.1 hc.2.1 hc.2.2.1
        (by rw [hpL, hpR1, hpR2, hsAk, hsBk, hc.2.2.2]; exact habs) hbd
    have ht1 := hmk 1 pL1 pR11 pR21 sA1 sB1 _ _ _ _ 722687455710044196936509156811612618 t1 rfl (by omega) (by omega) hL1 hR1_1 hR2_1 (by simpa using hsA 1 (by omega)) (by simpa using hsB 1 (by omega)) hcs.2.1 hb1
    have ht2 := hmk 2 pL2 pR12 pR22 sA2 sB2 _ _ _ _ 1084031183565066295404763735217418926 t2 rfl (by omega) (by omega) hL2 hR1_2 hR2_2 (by simpa using hsA 2 (by omega)) (by simpa using hsB 2 (by omega)) hcs.2.2.1 hb2
    have ht3 := hmk 3 pL3 pR13 pR23 sA3 sB3 _ _ _ _ 2890749822840176787746036627246450467 t3 rfl (by omega) (by omega) hL3 hR1_3 hR2_3 (by simpa using hsA 3 (by omega)) (by simpa using hsB 3 (by omega)) hcs.2.2.2.1 hb3
    have ht4 := hmk 4 pL4 pR14 pR24 sA4 sB4 _ _ _ _ 10840311835650662954047637352174189246 t4 rfl (by omega) (by omega) hL4 hR1_4 hR2_4 (by simpa using hsA 4 (by omega)) (by simpa using hsB 4 (by omega)) hcs.2.2.2.2.1 hb4
    have ht5 := hmk 5 pL5 pR15 pR25 sA5 sB5 _ _ _ _ 52033496811123182179428659290436108374 t5 rfl (by omega) (by omega) hL5 hR1_5 hR2_5 (by simpa using hsA 5 (by omega)) (by simpa using hsB 5 (by omega)) hcs.2.2.2.2.2.1 hb5
    have ht6 := hmk 6 pL6 pR16 pR26 sA6 sB6 _ _ _ _ 303528731398218562713333845860877298844 t6 rfl (by omega) (by omega) hL6 hR1_6 hR2_6 (by simpa using hsA 6 (by omega)) (by simpa using hsB 6 (by omega)) hcs.2.2.2.2.2.2.1 hb6
    have ht7 := hmk 7 pL7 pR17 pR27 sA7 sB7 _ _ _ _ 2081339872444927287177146371617444334921 t7 rfl (by omega) (by omega) hL7 hR1_7 hR2_7 (by simpa using hsA 7 (by omega)) (by simpa using hsB 7 (by omega)) hcs.2.2.2.2.2.2.2.1 hb7
    have ht8 := hmk 8 pL8 pR18 pR28 sA8 sB8 _ _ _ _ 16390551495503802386520027676487374137496 t8 rfl (by omega) (by omega) hL8 hR1_8 hR2_8 (by simpa using hsA 8 (by omega)) (by simpa using hsB 8 (by omega)) hcs.2.2.2.2.2.2.2.2.1 hb8
    have ht9 := hmk 9 pL9 pR19 pR29 sA9 sB9 _ _ _ _ 145693791071144910102400246013221103444393 t9 rfl (by omega) (by omega) hL9 hR1_9 hR2_9 (by simpa using hsA 9 (by omega)) (by simpa using hsB 9 (by omega)) hcs.2.2.2.2.2.2.2.2.2.1 hb9
    have ht10 := hmk 10 pL10 pR110 pR210 sA10 sB10 _ _ _ _ 1442368531604334610013762435530888924099481 t10 rfl (by omega) (by omega) hL10 hR1_10 hR2_10 (by simpa using hsA 10 (by omega)) (by simpa using hsB 10 (by omega)) hcs.2.2.2.2.2.2.2.2.2.2.1 hb10
    have ht11 := hmk 11 pL11 pR111 pR211 sA11 sB11 _ _ _ _ 15734929435683650291059226569427879171994322 t11 rfl (by omega) (by omega) hL11 hR1_11 hR2_11 (by simpa using hsA 11 (by omega)) (by simpa using hsB 11 (by omega)) hcs.2.2.2.2.2.2.2.2.2.2.2.1 hb11
    have ht12 := hmk 12 pL12 pR112 pR212 sA12 sB12 _ _ _ _ 187507909108563499301789116619015560132932315 t12 rfl (by omega) (by omega) hL12 hR1_12 hR2_12 (by simpa using hsA 12 (by omega)) (by simpa using hsB 12 (by omega)) hcs.2.2.2.2.2.2.2.2.2.2.2.2.1 hb12
    have ht13 := hmk 13 pL13 pR113 pR213 sA13 sB13 _ _ _ _ 2423179133095282144823120891691893392487125289 t13 rfl (by omega) (by omega) hL13 hR1_13 hR2_13 (by simpa using hsA 13 (by omega)) (by simpa using hsB 13 (by omega)) hcs.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hb13
    have ht14 := hmk 14 pL14 pR114 pR214 sA14 sB14 _ _ _ _ 33751423639541429874322040991422800823927816501 t14 rfl (by omega) (by omega) hL14 hR1_14 hR2_14 (by simpa using hsA 14 (by omega)) (by simpa using hsB 14 (by omega)) hcs.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hb14
    clear_value t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14
    have hcomb := sum14_alt_bounds5 ht1 ht2 ht3 ht4 ht5 ht6 ht7 ht8 ht9 ht10 ht11 ht12 ht13 ht14
    have hser_exp : (S : ℝ) * (∑ k ∈ Finset.range 14, (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) *
        ∑ r ∈ Finset.range (k + 2), ((Nat.choose (k + 1) r : ℕ) : ℝ) * (fa r * fb (k + 1 - r))) =
        (S : ℝ) * ((∑ r ∈ Finset.range 2, ((Nat.choose 1 r : ℕ) : ℝ) * (fa r * fb (1 - r))) / 1) -
        (S : ℝ) * ((∑ r ∈ Finset.range 3, ((Nat.choose 2 r : ℕ) : ℝ) * (fa r * fb (2 - r))) / 2) +
        (S : ℝ) * ((∑ r ∈ Finset.range 4, ((Nat.choose 3 r : ℕ) : ℝ) * (fa r * fb (3 - r))) / 3) -
        (S : ℝ) * ((∑ r ∈ Finset.range 5, ((Nat.choose 4 r : ℕ) : ℝ) * (fa r * fb (4 - r))) / 4) +
        (S : ℝ) * ((∑ r ∈ Finset.range 6, ((Nat.choose 5 r : ℕ) : ℝ) * (fa r * fb (5 - r))) / 5) -
        (S : ℝ) * ((∑ r ∈ Finset.range 7, ((Nat.choose 6 r : ℕ) : ℝ) * (fa r * fb (6 - r))) / 6) +
        (S : ℝ) * ((∑ r ∈ Finset.range 8, ((Nat.choose 7 r : ℕ) : ℝ) * (fa r * fb (7 - r))) / 7) -
        (S : ℝ) * ((∑ r ∈ Finset.range 9, ((Nat.choose 8 r : ℕ) : ℝ) * (fa r * fb (8 - r))) / 8) +
        (S : ℝ) * ((∑ r ∈ Finset.range 10, ((Nat.choose 9 r : ℕ) : ℝ) * (fa r * fb (9 - r))) / 9) -
        (S : ℝ) * ((∑ r ∈ Finset.range 11, ((Nat.choose 10 r : ℕ) : ℝ) * (fa r * fb (10 - r))) / 10) +
        (S : ℝ) * ((∑ r ∈ Finset.range 12, ((Nat.choose 11 r : ℕ) : ℝ) * (fa r * fb (11 - r))) / 11) -
        (S : ℝ) * ((∑ r ∈ Finset.range 13, ((Nat.choose 12 r : ℕ) : ℝ) * (fa r * fb (12 - r))) / 12) +
        (S : ℝ) * ((∑ r ∈ Finset.range 14, ((Nat.choose 13 r : ℕ) : ℝ) * (fa r * fb (13 - r))) / 13) -
        (S : ℝ) * ((∑ r ∈ Finset.range 15, ((Nat.choose 14 r : ℕ) : ℝ) * (fa r * fb (14 - r))) / 14) := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.reduceAdd,
        Nat.cast_ofNat, Nat.cast_one]
      ring
    have hqpos : (2439061893308843474624972859764911184701070384 : ℝ) = (722687455710044196936509156811612618 : ℝ) + (2890749822840176787746036627246450467 : ℝ) + (52033496811123182179428659290436108374 : ℝ) + (2081339872444927287177146371617444334921 : ℝ) + (145693791071144910102400246013221103444393 : ℝ) + (15734929435683650291059226569427879171994322 : ℝ) + (2423179133095282144823120891691893392487125289 : ℝ) := by norm_num
    have hqneg : (33940390623186167629470522353291270708627892809 : ℝ) = (1084031183565066295404763735217418926 : ℝ) + (10840311835650662954047637352174189246 : ℝ) + (303528731398218562713333845860877298844 : ℝ) + (16390551495503802386520027676487374137496 : ℝ) + (1442368531604334610013762435530888924099481 : ℝ) + (187507909108563499301789116619015560132932315 : ℝ) + (33751423639541429874322040991422800823927816501 : ℝ) := by norm_num
    dsimp only [aLP', aLN', aHP', aHN']
    rw [hser_exp]
    simp only [nat_add_eq, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at hcomb ⊢
    exact ⟨le_trans (le_of_eq (by rw [hqpos, hqneg]; ring)) hcomb.1,
           le_trans hcomb.2 (le_of_eq (by rw [hqpos, hqneg]; ring))⟩

theorem unpack6EnergySum_spec {mA rA aA mB rB hBL sAs sBs : List ℕ} {aLP aLN aHP aHN : ℕ} {fa fb : ℕ → ℝ}
    (hmA : mA.length = 7) (hrA : rA.length = 7) (haA : aA.length = 7)
    (hmB : mB.length = 7) (hrB : rB.length = 7) (hhB : hBL.length = 7)
    (hsALen : sAs.length = 7) (hsBLen : sBs.length = 7)
    (hsA : ∀ k < 7, sAs.getD k 0 = ∑ i ∈ Finset.range (k + 1), mA.getD i 0)
    (hsB : ∀ k < 7, sBs.getD k 0 = ∑ j ∈ Finset.range (k + 1), mB.getD j 0)
    (hA : ∀ i < 7, mA.getD i 0 ≤ 2 * M_BIN ∧ rA.getD i 0 ≤ M_BIN ∧
      ((mA.getD i 0 : ℤ) - (M_BIN : ℤ)).natAbs = aA.getD i 0 ∧ aA.getD i 0 ≤ M_BIN ∧
      |(S : ℝ) * ((f14List.getD i 0 : ℝ) * fa i) - (((mA.getD i 0 : ℤ) - (M_BIN : ℤ) : ℤ) : ℝ)| ≤ (rA.getD i 0 : ℝ))
    (hB : ∀ j < 7, mB.getD j 0 ≤ 2 * M_BIN ∧ rB.getD j 0 ≤ M_BIN ∧
      hBL.getD j 0 = ((mB.getD j 0 : ℤ) - (M_BIN : ℤ)).natAbs + rB.getD j 0 ∧ hBL.getD j 0 ≤ 2 * M_BIN ∧
      |(S : ℝ) * ((f14List.getD j 0 : ℝ) * fb j) - (((mB.getD j 0 : ℤ) - (M_BIN : ℤ) : ℤ) : ℝ)| ≤ (rB.getD j 0 : ℝ))
    (hres : unpack6EnergySum (Nat.mul (packBase B_BIN mA) (packBase B_BIN mB))
              (Nat.mul (packBase B_BIN rA) (packBase B_BIN hBL))
              (Nat.mul (packBase B_BIN aA) (packBase B_BIN rB)) sAs sBs = some (aLP, aLN, aHP, aHN)) :
    let ser : ℝ := ∑ k ∈ Finset.range 6, (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) *
      ∑ r ∈ Finset.range (k + 2), ((Nat.choose (k + 1) r : ℕ) : ℝ) * (fa r * fb (k + 1 - r))
    ((aLP : ℝ) + (315453074417434291962786246948268907016 : ℝ)) - ((aLN : ℝ) + (55646934089673403164111205074494171459 : ℝ)) ≤ (S : ℝ) * ser ∧
    (S : ℝ) * ser ≤ ((aHP : ℝ) + (315453074417434291962786246948268907016 : ℝ)) - ((aHN : ℝ) + (55646934089673403164111205074494171459 : ℝ)) := by
  let pL0 := Nat.mul (packBase B_BIN mA) (packBase B_BIN mB)
  let pR10 := Nat.mul (packBase B_BIN rA) (packBase B_BIN hBL)
  let pR20 := Nat.mul (packBase B_BIN aA) (packBase B_BIN rB)
  delta unpack6EnergySum at hres; dsimp only at hres
  let u := unpack6EnergyCore pL0 pR10 pR20 sAs sBs
  cases hbq : Nat.beq u.1 0 with
  | false => rw [hbq] at hres; simp at hres
  | true =>
    rw [hbq] at hres; dsimp only at hres
    have hu0 : u.1 = 0 := Nat.beq_eq.mp hbq
    have hpair := Option.some.inj hres
    injection hpair with haLP hrest; injection hrest with haLN hrest; injection hrest with haHP haHN
    have heq : unpack6EnergyCore pL0 pR10 pR20 sAs sBs = (0, aLP, aLN, aHP, aHN) := by
      rw [← haLP, ← haLN, ← haHP, ← haHN]; exact tuple5_fst_zero5 hu0
    obtain ⟨sA0, sA1, sA2, sA3, sA4, sA5, sA6, rfl⟩ := list_eq_7 hsALen
    obtain ⟨sB0, sB1, sB2, sB3, sB4, sB5, sB6, rfl⟩ := list_eq_7 hsBLen
    delta unpack6EnergyCore at heq
    dsimp (config := { zeta := false }) only at heq
    extract_lets pL1 pR11 pR21 t1 pL2 pR12 pR22 t2 pL3 pR13 pR23 t3 pL4 pR14 pR24 t4
      pL5 pR15 pR25 t5 pL6 pR16 pR26 t6 badQ aLP' aLN' aHP' aHN' at heq
    injection heq with hbad hrest; injection hrest with haLP' hrest
    injection hrest with haLN' hrest; injection hrest with haHP' haHN'
    subst haLP' haLN' haHP' haHN'
    have hb1 : t1.1 = 0 := (nat_add_eq_zero_iff5 hbad).1; have hbad := (nat_add_eq_zero_iff5 hbad).2
    have hb2 : t2.1 = 0 := (nat_add_eq_zero_iff5 hbad).1; have hbad := (nat_add_eq_zero_iff5 hbad).2
    have hb3 : t3.1 = 0 := (nat_add_eq_zero_iff5 hbad).1; have hbad := (nat_add_eq_zero_iff5 hbad).2
    have hb4 : t4.1 = 0 := (nat_add_eq_zero_iff5 hbad).1; have hbad := (nat_add_eq_zero_iff5 hbad).2
    have hb5 : t5.1 = 0 := (nat_add_eq_zero_iff5 hbad).1; have hb6 : t6.1 = 0 := (nat_add_eq_zero_iff5 hbad).2
    have hL1 : pL1 = pL0 / B_BIN ^ 1 := div_pow_1 pL0 B_BIN
    have hL2 : pL2 = pL0 / B_BIN ^ 2 := by rw [show pL2 = Nat.div pL1 B_BIN from rfl, hL1, div_pow_step]
    have hL3 : pL3 = pL0 / B_BIN ^ 3 := by rw [show pL3 = Nat.div pL2 B_BIN from rfl, hL2, div_pow_step]
    have hL4 : pL4 = pL0 / B_BIN ^ 4 := by rw [show pL4 = Nat.div pL3 B_BIN from rfl, hL3, div_pow_step]
    have hL5 : pL5 = pL0 / B_BIN ^ 5 := by rw [show pL5 = Nat.div pL4 B_BIN from rfl, hL4, div_pow_step]
    have hL6 : pL6 = pL0 / B_BIN ^ 6 := by rw [show pL6 = Nat.div pL5 B_BIN from rfl, hL5, div_pow_step]
    have hR1_1 : pR11 = pR10 / B_BIN ^ 1 := div_pow_1 pR10 B_BIN
    have hR1_2 : pR12 = pR10 / B_BIN ^ 2 := by rw [show pR12 = Nat.div pR11 B_BIN from rfl, hR1_1, div_pow_step]
    have hR1_3 : pR13 = pR10 / B_BIN ^ 3 := by rw [show pR13 = Nat.div pR12 B_BIN from rfl, hR1_2, div_pow_step]
    have hR1_4 : pR14 = pR10 / B_BIN ^ 4 := by rw [show pR14 = Nat.div pR13 B_BIN from rfl, hR1_3, div_pow_step]
    have hR1_5 : pR15 = pR10 / B_BIN ^ 5 := by rw [show pR15 = Nat.div pR14 B_BIN from rfl, hR1_4, div_pow_step]
    have hR1_6 : pR16 = pR10 / B_BIN ^ 6 := by rw [show pR16 = Nat.div pR15 B_BIN from rfl, hR1_5, div_pow_step]
    have hR2_1 : pR21 = pR20 / B_BIN ^ 1 := div_pow_1 pR20 B_BIN
    have hR2_2 : pR22 = pR20 / B_BIN ^ 2 := by rw [show pR22 = Nat.div pR21 B_BIN from rfl, hR2_1, div_pow_step]
    have hR2_3 : pR23 = pR20 / B_BIN ^ 3 := by rw [show pR23 = Nat.div pR22 B_BIN from rfl, hR2_2, div_pow_step]
    have hR2_4 : pR24 = pR20 / B_BIN ^ 4 := by rw [show pR24 = Nat.div pR23 B_BIN from rfl, hR2_3, div_pow_step]
    have hR2_5 : pR25 = pR20 / B_BIN ^ 5 := by rw [show pR25 = Nat.div pR24 B_BIN from rfl, hR2_4, div_pow_step]
    have hR2_6 : pR26 = pR20 / B_BIN ^ 6 := by rw [show pR26 = Nat.div pR25 B_BIN from rfl, hR2_5, div_pow_step]
    have hcs := energy_consts_ok
    have hd0Pos : ∀ k, 1 ≤ k → k ≤ 14 → 0 < binomDens14.getD k 0 := fun k hk1 hk2 => by
      have h := List.all_eq_true.mp hcs.1 (k - 1) (List.mem_range.mpr (by omega))
      have hk : k - 1 + 1 = k := by omega
      simpa [hk] using h
    have hmk : ∀ (k pL pR1 pR2 sA sB kMM qkd d dm1 Q : ℕ) (t : ℕ × ℕ × ℕ),
        t = energyStepNat pL pR1 pR2 sA sB kMM qkd d dm1 → 1 ≤ k → k ≤ 6 →
        pL = pL0 / B_BIN ^ k → pR1 = pR10 / B_BIN ^ k → pR2 = pR20 / B_BIN ^ k →
        sA = ∑ i ∈ Finset.range (k + 1), mA.getD i 0 → sB = ∑ j ∈ Finset.range (k + 1), mB.getD j 0 →
        (d = k * binomDens14.getD k 0 ∧ dm1 = d - 1 ∧ qkd = Q * d ∧ kMM = (k + 1) * MM_BIN) →
        t.1 = 0 →
        ((t.2.1 : ℕ) : ℝ) - (Q : ℝ) ≤
          (S : ℝ) * ((∑ r ∈ Finset.range (k + 1), ((Nat.choose k r : ℕ) : ℝ) * (fa r * fb (k - r))) / (k : ℝ)) ∧
        (S : ℝ) * ((∑ r ∈ Finset.range (k + 1), ((Nat.choose k r : ℕ) : ℝ) * (fa r * fb (k - r))) / (k : ℝ)) ≤
          ((t.2.2 : ℕ) : ℝ) - (Q : ℝ) := by
      intro k pL pR1 pR2 sA sB kMM qkd d dm1 Q t ht hk1 hk2 hpL hpR1 hpR2 hsAk hsBk hc hbd
      subst ht
      have habs := binom_conv_abs_err (n := 7) (k := k) (by omega) (by omega) hmA hrA haA hmB hrB hhB hA hB
      exact energyStepNat_spec (by omega) (hd0Pos k hk1 (by omega)) hc.1 hc.2.1 hc.2.2.1
        (by rw [hpL, hpR1, hpR2, hsAk, hsBk, hc.2.2.2]; exact habs) hbd
    have ht1 := hmk 1 pL1 pR11 pR21 sA1 sB1 _ _ _ _ 722687455710044196936509156811612618 t1 rfl (by omega) (by omega) hL1 hR1_1 hR2_1 (by simpa using hsA 1 (by omega)) (by simpa using hsB 1 (by omega)) hcs.2.1 hb1
    have ht2 := hmk 2 pL2 pR12 pR22 sA2 sB2 _ _ _ _ 1084031183565066295404763735217418926 t2 rfl (by omega) (by omega) hL2 hR1_2 hR2_2 (by simpa using hsA 2 (by omega)) (by simpa using hsB 2 (by omega)) hcs.2.2.1 hb2
    have ht3 := hmk 3 pL3 pR13 pR23 sA3 sB3 _ _ _ _ 2890749822840176787746036627246450467 t3 rfl (by omega) (by omega) hL3 hR1_3 hR2_3 (by simpa using hsA 3 (by omega)) (by simpa using hsB 3 (by omega)) hcs.2.2.2.1 hb3
    have ht4 := hmk 4 pL4 pR14 pR24 sA4 sB4 _ _ _ _ 10840311835650662954047637352174189246 t4 rfl (by omega) (by omega) hL4 hR1_4 hR2_4 (by simpa using hsA 4 (by omega)) (by simpa using hsB 4 (by omega)) hcs.2.2.2.2.1 hb4
    have ht5 := hmk 5 pL5 pR15 pR25 sA5 sB5 _ _ _ _ 52033496811123182179428659290436108374 t5 rfl (by omega) (by omega) hL5 hR1_5 hR2_5 (by simpa using hsA 5 (by omega)) (by simpa using hsB 5 (by omega)) hcs.2.2.2.2.2.1 hb5
    have ht6 := hmk 6 pL6 pR16 pR26 sA6 sB6 _ _ _ _ 303528731398218562713333845860877298844 t6 rfl (by omega) (by omega) hL6 hR1_6 hR2_6 (by simpa using hsA 6 (by omega)) (by simpa using hsB 6 (by omega)) hcs.2.2.2.2.2.2.1 hb6
    clear_value t1 t2 t3 t4 t5 t6
    have hcomb := sum6_alt_bounds5 ht1 ht2 ht3 ht4 ht5 ht6
    have hser_exp : (S : ℝ) * (∑ k ∈ Finset.range 6, (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) *
        ∑ r ∈ Finset.range (k + 2), ((Nat.choose (k + 1) r : ℕ) : ℝ) * (fa r * fb (k + 1 - r))) =
        (S : ℝ) * ((∑ r ∈ Finset.range 2, ((Nat.choose 1 r : ℕ) : ℝ) * (fa r * fb (1 - r))) / 1) -
        (S : ℝ) * ((∑ r ∈ Finset.range 3, ((Nat.choose 2 r : ℕ) : ℝ) * (fa r * fb (2 - r))) / 2) +
        (S : ℝ) * ((∑ r ∈ Finset.range 4, ((Nat.choose 3 r : ℕ) : ℝ) * (fa r * fb (3 - r))) / 3) -
        (S : ℝ) * ((∑ r ∈ Finset.range 5, ((Nat.choose 4 r : ℕ) : ℝ) * (fa r * fb (4 - r))) / 4) +
        (S : ℝ) * ((∑ r ∈ Finset.range 6, ((Nat.choose 5 r : ℕ) : ℝ) * (fa r * fb (5 - r))) / 5) -
        (S : ℝ) * ((∑ r ∈ Finset.range 7, ((Nat.choose 6 r : ℕ) : ℝ) * (fa r * fb (6 - r))) / 6) := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.reduceAdd,
        Nat.cast_ofNat, Nat.cast_one]
      ring
    have hqpos : (55646934089673403164111205074494171459 : ℝ) = (722687455710044196936509156811612618 : ℝ) + (2890749822840176787746036627246450467 : ℝ) + (52033496811123182179428659290436108374 : ℝ) := by norm_num
    have hqneg : (315453074417434291962786246948268907016 : ℝ) = (1084031183565066295404763735217418926 : ℝ) + (10840311835650662954047637352174189246 : ℝ) + (303528731398218562713333845860877298844 : ℝ) := by norm_num
    dsimp only [aLP', aLN', aHP', aHN']
    rw [hser_exp]
    simp only [nat_add_eq, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at hcomb ⊢
    exact ⟨le_trans (le_of_eq (by rw [hqpos, hqneg]; ring)) hcomb.1,
           le_trans hcomb.2 (le_of_eq (by rw [hqpos, hqneg]; ring))⟩

private lemma nat_pow_step_hi_r {x y : ℝ} {a b : ℕ} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (hx : x ≤ (a : ℝ) / (S : ℝ)) (hy : y ≤ (b : ℝ) / (S : ℝ)) :
    x * y ≤ ((Nat.div (Nat.add (Nat.mul a b) Sm1) S : ℕ) : ℝ) / (S : ℝ) :=
  nat_pow_mul_hi hx0 hy0 hx hy

private lemma energy_tail_bound {wAN wBN rhoHi rp P : ℕ} {ρ : ℝ}
    (hP : 0 < P) (hρ0 : 0 ≤ ρ) (hρHi : ρ ≤ (rhoHi : ℝ) / (S : ℝ))
    (hrhoLt : rhoHi < S) (hrp : ρ ^ P ≤ (rp : ℝ) / (S : ℝ)) :
    let ww := Nat.div (Nat.add (Nat.mul wAN wBN) Sm1) S
    let wwr := Nat.div (Nat.add (Nat.mul ww rp) Sm1) S
    let tDen := Nat.mul P (Nat.sub S rhoHi)
    let tail := Nat.div (Nat.add (Nat.mul wwr S) (Nat.sub tDen 1)) tDen
    (S : ℝ) * (((wAN : ℝ) / S) * ((wBN : ℝ) / S) * (ρ ^ P / ((P : ℝ) * (1 - ρ)))) ≤ (tail : ℝ) := by
  intro ww wwr tDen tail
  have hww : ((wAN : ℝ) / S) * ((wBN : ℝ) / S) ≤ (ww : ℝ) / S :=
    nat_pow_mul_hi (div_nonneg (Nat.cast_nonneg _) Sr_pos.le) (div_nonneg (Nat.cast_nonneg _) Sr_pos.le) le_rfl le_rfl
  have hwwr : ((wAN : ℝ) / S) * ((wBN : ℝ) / S) * ρ ^ P ≤ (wwr : ℝ) / S :=
    nat_pow_mul_hi (mul_nonneg (div_nonneg (Nat.cast_nonneg _) Sr_pos.le) (div_nonneg (Nat.cast_nonneg _) Sr_pos.le))
      (pow_nonneg hρ0 P) hww hrp
  have h1mPos : 0 < Nat.sub S rhoHi := by change 0 < S - rhoHi; omega
  have htDenPos : 0 < tDen := Nat.mul_pos hP h1mPos
  have htDenR : (0 : ℝ) < (tDen : ℝ) := by exact_mod_cast htDenPos
  have h1mCast : ((Nat.sub S rhoHi : ℕ) : ℝ) = (S : ℝ) - (rhoHi : ℝ) := by
    change ((S - rhoHi : ℕ) : ℝ) = _; rw [Nat.cast_sub hrhoLt.le]
  have h1mLe : (S : ℝ) - (rhoHi : ℝ) ≤ (S : ℝ) * (1 - ρ) := by
    have := (le_div_iff₀ Sr_pos).mp hρHi; linarith
  have h1mRPos : (0 : ℝ) < (S : ℝ) - (rhoHi : ℝ) := by rw [← h1mCast]; exact_mod_cast h1mPos
  have htDenLe : (tDen : ℝ) ≤ (P : ℝ) * ((S : ℝ) * (1 - ρ)) := by
    change ((P * Nat.sub S rhoHi : ℕ) : ℝ) ≤ _; rw [Nat.cast_mul, h1mCast]
    exact mul_le_mul_of_nonneg_left h1mLe (Nat.cast_nonneg P)
  have hceil : ((wwr * S : ℕ) : ℝ) ≤ (tail : ℝ) * (tDen : ℝ) := by
    exact_mod_cast (show wwr * S ≤ tail * tDen by
      change wwr * S ≤ ((wwr * S + (tDen - 1)) / tDen) * tDen
      have hdm := Nat.div_add_mod (wwr * S + (tDen - 1)) tDen
      have hlt := Nat.mod_lt (wwr * S + (tDen - 1)) htDenPos
      rw [Nat.mul_comm] at hdm; omega)
  have hPR : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
  have h1mρPos : 0 < 1 - ρ := by
    have : (0 : ℝ) < (S : ℝ) * (1 - ρ) := lt_of_lt_of_le h1mRPos h1mLe
    nlinarith [Sr_pos]
  have hStep1 : (S : ℝ) * (((wAN : ℝ) / S) * ((wBN : ℝ) / S) * (ρ ^ P / ((P : ℝ) * (1 - ρ)))) ≤
      ((wwr : ℝ) * (S : ℝ)) / (tDen : ℝ) := by
    have hlhs : (S : ℝ) * (((wAN : ℝ) / S) * ((wBN : ℝ) / S) * (ρ ^ P / ((P : ℝ) * (1 - ρ)))) =
        (((wAN : ℝ) / S) * ((wBN : ℝ) / S) * ρ ^ P * (S : ℝ)) * (S : ℝ) / ((P : ℝ) * ((S : ℝ) * (1 - ρ))) := by
      field_simp [Sr_pos.ne', hPR.ne', h1mρPos.ne']
    rw [hlhs]
    have hnum : ((wAN : ℝ) / S) * ((wBN : ℝ) / S) * ρ ^ P * (S : ℝ) ≤ (wwr : ℝ) :=
      (le_div_iff₀ Sr_pos).mp hwwr
    exact div_le_div₀ (mul_nonneg (Nat.cast_nonneg wwr) Sr_pos.le)
      (mul_le_mul_of_nonneg_right hnum Sr_pos.le) htDenR htDenLe
  exact hStep1.trans ((div_le_iff₀ htDenR).mpr (by push_cast at hceil; linarith))

private lemma tuple6_fst_zero5 {α β γ δ ε : Type} {t : ℕ × α × β × γ × δ × ε} (h : t.1 = 0) :
    t = (0, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2) := by
  rcases t with ⟨b, a1, a2, a3, a4, a5⟩; dsimp only at h ⊢; subst h; rfl

private lemma intSignAbs_sub_eq5 (a b : Int) :
    intSignAbs (Int.sub a b) = (decide (a < b), (a - b).natAbs) := by
  unfold intSignAbs
  cases h : Int.sub a b with
  | ofNat v =>
    have hZ : a - b = (v : ℤ) := h
    have hnot : ¬(a < b) := by omega
    simp [hnot, hZ]
  | negSucc v =>
    have hZ : a - b = Int.negSucc v := h
    have hlt : a < b := by omega
    simp [hlt, hZ]

private lemma energyTail15Nat_bound {wAN wBN rhoHi : ℕ} {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρHi : ρ ≤ (rhoHi : ℝ) / (S : ℝ)) (hrhoLt : rhoHi < S) :
    (S : ℝ) * (((wAN : ℝ) / S) * ((wBN : ℝ) / S) * (ρ ^ 15 / ((15 : ℝ) * (1 - ρ)))) ≤
      (energyTail15Nat wAN wBN rhoHi : ℝ) := by
  delta energyTail15Nat
  rw [Nat.ble_eq.mpr hrhoLt.le]; dsimp only
  let rp2 := Nat.div (Nat.add (Nat.mul rhoHi rhoHi) Sm1) S
  let rp3 := Nat.div (Nat.add (Nat.mul rp2 rhoHi) Sm1) S
  let rp6 := Nat.div (Nat.add (Nat.mul rp3 rp3) Sm1) S
  let rp12 := Nat.div (Nat.add (Nat.mul rp6 rp6) Sm1) S
  let rp := Nat.div (Nat.add (Nat.mul rp12 rp3) Sm1) S
  have hrp2 : ρ ^ 2 ≤ (rp2 : ℝ) / S := by rw [pow_two]; exact nat_pow_step_hi_r hρ0 hρ0 hρHi hρHi
  have hrp3 : ρ ^ 3 ≤ (rp3 : ℝ) / S := by rw [pow_succ]; exact nat_pow_step_hi_r (pow_nonneg hρ0 2) hρ0 hrp2 hρHi
  have hrp6 : ρ ^ 6 ≤ (rp6 : ℝ) / S := by rw [show (6 : ℕ) = 3 + 3 from rfl, pow_add]; exact nat_pow_step_hi_r (pow_nonneg hρ0 3) (pow_nonneg hρ0 3) hrp3 hrp3
  have hrp12 : ρ ^ 12 ≤ (rp12 : ℝ) / S := by rw [show (12 : ℕ) = 6 + 6 from rfl, pow_add]; exact nat_pow_step_hi_r (pow_nonneg hρ0 6) (pow_nonneg hρ0 6) hrp6 hrp6
  have hrp15 : ρ ^ 15 ≤ (rp : ℝ) / S := by rw [show (15 : ℕ) = 12 + 3 from rfl, pow_add]; exact nat_pow_step_hi_r (pow_nonneg hρ0 12) (pow_nonneg hρ0 3) hrp12 hrp3
  exact energy_tail_bound (wAN := wAN) (wBN := wBN) (P := 15) (by omega) hρ0 hρHi hrhoLt hrp15

private lemma energyTail7Nat_bound {wAN wBN rhoHi : ℕ} {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρHi : ρ ≤ (rhoHi : ℝ) / (S : ℝ)) (hrhoLt : rhoHi < S) :
    (S : ℝ) * (((wAN : ℝ) / S) * ((wBN : ℝ) / S) * (ρ ^ 7 / ((7 : ℝ) * (1 - ρ)))) ≤
      (energyTail7Nat wAN wBN rhoHi : ℝ) := by
  delta energyTail7Nat
  rw [Nat.ble_eq.mpr hrhoLt.le]; dsimp only
  let rp2 := Nat.div (Nat.add (Nat.mul rhoHi rhoHi) Sm1) S
  let rp4 := Nat.div (Nat.add (Nat.mul rp2 rp2) Sm1) S
  let rp6 := Nat.div (Nat.add (Nat.mul rp4 rp2) Sm1) S
  let rp7 := Nat.div (Nat.add (Nat.mul rp6 rhoHi) Sm1) S
  have hrp2 : ρ ^ 2 ≤ (rp2 : ℝ) / S := by rw [pow_two]; exact nat_pow_step_hi_r hρ0 hρ0 hρHi hρHi
  have hrp4 : ρ ^ 4 ≤ (rp4 : ℝ) / S := by rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add]; exact nat_pow_step_hi_r (pow_nonneg hρ0 2) (pow_nonneg hρ0 2) hrp2 hrp2
  have hrp6 : ρ ^ 6 ≤ (rp6 : ℝ) / S := by rw [show (6 : ℕ) = 4 + 2 from rfl, pow_add]; exact nat_pow_step_hi_r (pow_nonneg hρ0 4) (pow_nonneg hρ0 2) hrp4 hrp2
  have hrp7 : ρ ^ 7 ≤ (rp7 : ℝ) / S := by rw [show (7 : ℕ) = 6 + 1 from rfl, pow_add, pow_one]; exact nat_pow_step_hi_r (pow_nonneg hρ0 6) hρ0 hrp6 hρHi
  exact energy_tail_bound (wAN := wAN) (wBN := wBN) (P := 7) (by omega) hρ0 hρHi hrhoLt hrp7

private lemma evalM2LEnergyCoreNat_unpack {ad wAN wBN rhoHi aLo aHi bLo bHi : Nat} {negA : Bool} {MA MB : List Iv} {res : Iv}
    (hok : evalM2LEnergyCoreNat ad wAN wBN rhoHi aLo aHi bLo bHi negA MA MB = some res) :
    ∃ pa pra pma phA sAs pb prb pmB phb sBs aLP aLN aHP aHN,
      rhoHi < S ∧
      pack15IvPowBin aLo aHi negA MA = (0, pa, pra, pma, phA, sAs) ∧
      pack15IvPowBin bLo bHi (!negA) MB = (0, pb, prb, pmB, phb, sBs) ∧
      unpack14EnergySum (Nat.mul pa pb) (Nat.mul pra phb) (Nat.mul pma prb) sAs sBs = some (aLP, aLN, aHP, aHN) ∧
      let acc0 := ivMul (logDiv ad S) (ivMul (MA.headD ivZero) (MB.headD ivZero))
      let tail := energyTail15Nat wAN wBN rhoHi
      res = (Int.add acc0.1 (Int.sub (Int.ofNat (Nat.add aLP 33940390623186167629470522353291270708627892809)) (Int.ofNat (Nat.add (Nat.add aLN 2439061893308843474624972859764911184701070384) tail))),
             Int.add acc0.2 (Int.sub (Int.ofNat (Nat.add (Nat.add aHP 33940390623186167629470522353291270708627892809) tail)) (Int.ofNat (Nat.add aHN 2439061893308843474624972859764911184701070384)))) := by
  delta evalM2LEnergyCoreNat evalM2LEnergyCoreNatTail at hok
  generalize hpA : pack15IvPowBin aLo aHi negA MA = pA at hok
  generalize hpB : pack15IvPowBin bLo bHi (!negA) MB = pB at hok
  rcases pA with ⟨bA, pa, pra, pma, phA, sAs⟩
  rcases pB with ⟨bB, pb, prb, pmB, phb, sBs⟩
  dsimp only at hok
  cases hrhoBle : Nat.ble rhoHi Sm1 with
  | false => rw [hrhoBle] at hok; cases hok
  | true =>
    cases hgate : Nat.beq (Nat.add bA bB) 0 with
    | false => rw [hrhoBle, hgate] at hok; cases hok
    | true =>
      rw [hrhoBle, hgate] at hok; dsimp only at hok
      have hg0 : Nat.add bA bB = 0 := Nat.beq_eq.mp hgate
      have ⟨hbA, hbB⟩ := nat_add_eq_zero_iff5 hg0
      subst hbA hbB
      have hSm1Lt : Sm1 < S := by decide
      have hrhoLt : rhoHi < S := Nat.lt_of_le_of_lt (Nat.le_of_ble_eq_true hrhoBle) hSm1Lt
      cases hunp : unpack14EnergySum (Nat.mul pa pb) (Nat.mul pra phb) (Nat.mul pma prb) sAs sBs with
      | none => rw [hunp] at hok; cases hok
      | some q =>
        rcases q with ⟨aLP, aLN, aHP, aHN⟩
        rw [hunp] at hok; dsimp only at hok
        exact ⟨pa, pra, pma, phA, sAs, pb, prb, pmB, phb, sBs, aLP, aLN, aHP, aHN,
          hrhoLt, rfl, rfl, hunp, (Option.some.inj hok).symm⟩

private lemma evalM2LEnergyP6CoreNat_unpack {ad wAN wBN rhoHi aLo aHi bLo bHi : Nat} {negA : Bool} {MA MB : List Iv} {res : Iv}
    (hok : evalM2LEnergyP6CoreNat ad wAN wBN rhoHi aLo aHi bLo bHi negA MA MB = some res) :
    ∃ pa pra pma phA sAs pb prb pmB phb sBs aLP aLN aHP aHN,
      rhoHi < S ∧
      pack7IvPowBin aLo aHi negA MA = (0, pa, pra, pma, phA, sAs) ∧
      pack7IvPowBin bLo bHi (!negA) MB = (0, pb, prb, pmB, phb, sBs) ∧
      unpack6EnergySum (Nat.mul pa pb) (Nat.mul pra phb) (Nat.mul pma prb) sAs sBs = some (aLP, aLN, aHP, aHN) ∧
      let acc0 := ivMul (logDiv ad S) (ivMul (MA.headD ivZero) (MB.headD ivZero))
      let tail := energyTail7Nat wAN wBN rhoHi
      res = (Int.add acc0.1 (Int.sub (Int.ofNat (Nat.add aLP 315453074417434291962786246948268907016)) (Int.ofNat (Nat.add (Nat.add aLN 55646934089673403164111205074494171459) tail))),
             Int.add acc0.2 (Int.sub (Int.ofNat (Nat.add (Nat.add aHP 315453074417434291962786246948268907016) tail)) (Int.ofNat (Nat.add aHN 55646934089673403164111205074494171459)))) := by
  delta evalM2LEnergyP6CoreNat at hok
  cases hrhoBle : Nat.ble rhoHi Sm1 with
  | false => rw [hrhoBle] at hok; cases hok
  | true =>
    rw [hrhoBle] at hok; dsimp only at hok
    have hSm1Lt : Sm1 < S := by decide
    have hrhoLt : rhoHi < S := Nat.lt_of_le_of_lt (Nat.le_of_ble_eq_true hrhoBle) hSm1Lt
    cases htailBle : Nat.ble (energyTail7Nat wAN wBN rhoHi) 32000000000000 with
    | false => rw [htailBle] at hok; cases hok
    | true =>
      rw [htailBle] at hok; dsimp only at hok
      generalize hpA : pack7IvPowBin aLo aHi negA MA = pA at hok
      generalize hpB : pack7IvPowBin bLo bHi (!negA) MB = pB at hok
      rcases pA with ⟨bA, pa, pra, pma, phA, sAs⟩
      rcases pB with ⟨bB, pb, prb, pmB, phb, sBs⟩
      dsimp only at hok
      cases hgate : Nat.beq (Nat.add bA bB) 0 with
      | false => rw [hgate] at hok; cases hok
      | true =>
        rw [hgate] at hok; dsimp only at hok
        have hg0 : Nat.add bA bB = 0 := Nat.beq_eq.mp hgate
        have ⟨hbA, hbB⟩ := nat_add_eq_zero_iff5 hg0
        subst hbA hbB
        cases hunp : unpack6EnergySum (Nat.mul pa pb) (Nat.mul pra phb) (Nat.mul pma prb) sAs sBs with
        | none => rw [hunp] at hok; cases hok
        | some q =>
          rcases q with ⟨aLP, aLN, aHP, aHN⟩
          rw [hunp] at hok; dsimp only at hok
          exact ⟨pa, pra, pma, phA, sAs, pb, prb, pmB, phb, sBs, aLP, aLN, aHP, aHN,
            hrhoLt, rfl, rfl, hunp, (Option.some.inj hok).symm⟩

theorem evalM2LEnergyNatOpt_spec {N : ℕ} {e G : ℕ → ℝ} {getKnot : Nat → Int} {getHeight getSlope : Nat → Iv} {A B : NodeData} {res : Iv}
    (hD : DataValid N e G getKnot getHeight getSlope) (hA : NodeValid N e G A) (hB : NodeValid N e G B)
    (hAdBnd : (A.2.2.1 - B.2.2.1).natAbs < S * 2 ^ 128)
    (hres : evalM2LEnergyNatOpt A B = some res) :
    InIv (blockEnergy e G A.1 A.2.1 B.1 B.2.1) res := by
  have ⟨_, _, hAhPos, _, _, hAMlen, hAM, _, hAw0⟩ := hA
  have ⟨_, _, hBhPos, _, _, hBMlen, hBM, _, hBw0⟩ := hB
  cases hhAc : A.2.2.2.1 with | negSucc _ => rw [hhAc] at hAhPos; omega | ofNat hAN =>
  cases hhBc : B.2.2.2.1 with | negSucc _ => rw [hhBc] at hBhPos; omega | ofNat hBN =>
  cases hwAc : A.2.2.2.2.1 with | negSucc _ => rw [hwAc] at hAw0; omega | ofNat wAN =>
  cases hwBc : B.2.2.2.2.1 with | negSucc _ => rw [hwBc] at hBw0; omega | ofNat wBN =>
  have hANpos : 0 < hAN := Int.ofNat_lt.mp (by rwa [hhAc] at hAhPos)
  have hBNpos : 0 < hBN := Int.ofNat_lt.mp (by rwa [hhBc] at hBhPos)
  delta evalM2LEnergyNatOpt at hres
  rw [hhAc, hhBc, hwAc, hwBc, intSignAbs_sub_eq5] at hres; dsimp only at hres
  let negA : Bool := decide (A.2.2.1 < B.2.2.1)
  let ad : ℕ := (A.2.2.1 - B.2.2.1).natAbs
  have had_eq : ad = (A.2.2.1 - B.2.2.1).natAbs := rfl
  cases had0 : Nat.beq ad 0 with
  | true =>
    have had0' : Nat.beq (A.2.2.1 - B.2.2.1).natAbs 0 = true := had0
    rw [had0'] at hres; cases hres
  | false =>
    have had0' : Nat.beq (A.2.2.1 - B.2.2.1).natAbs 0 = false := had0
    rw [had0'] at hres; dsimp only at hres
    have hadPos : 0 < ad := by cases h : ad with | zero => rw [h] at had0; cases had0 | succ _ => exact Nat.succ_pos _
    obtain ⟨pa, pra, pma, phA, sAs, pb, prb, pmB, phb, sBs, aLP, aLN, aHP, aHN,
            hrhoLt, hpAEq, hpBEq, hunp, hresEq⟩ := evalM2LEnergyCoreNat_unpack hres
    let mA : ℝ := (A.2.2.1 : ℝ) / S; let hA_r : ℝ := (hAN : ℝ) / S
    let mB : ℝ := (B.2.2.1 : ℝ) / S; let hB_r : ℝ := (hBN : ℝ) / S
    let d : ℝ := mA - mB; let α : ℝ := hA_r / d; let β : ℝ := -hB_r / d; let ρ : ℝ := (hA_r + hB_r) / |d|
    have hd_eq : d = ((A.2.2.1 - B.2.2.1 : Int) : ℝ) / S := by dsimp [d, mA, mB]; push_cast; ring
    have hd_abs : |d| = (ad : ℝ) / S := by
      rw [hd_eq, abs_div, abs_of_pos Sr_pos, had_eq, ← Int.cast_abs, Int.abs_eq_natAbs]; rfl
    have hα_sign : (if negA then -((hAN : ℝ) / (ad : ℝ)) else (hAN : ℝ) / (ad : ℝ)) = α := by
      by_cases hlt : A.2.2.1 < B.2.2.1
      · have hnegT : negA = true := by simp [negA, hlt]
        have hR : ((A.2.2.1 - B.2.2.1 : Int) : ℝ) = -(ad : ℝ) := by
          have hZ : A.2.2.1 - B.2.2.1 = -((ad : ℕ) : ℤ) := by rw [had_eq]; omega
          rw [hZ]; push_cast; rfl
        simp only [hnegT, ↓reduceIte, α, hA_r, hd_eq, hR]; field_simp [Sr_pos.ne']
      · have hnegF : negA = false := by simp [negA, hlt]
        have hR : ((A.2.2.1 - B.2.2.1 : Int) : ℝ) = (ad : ℝ) := by
          have hZ : A.2.2.1 - B.2.2.1 = ((ad : ℕ) : ℤ) := by rw [had_eq]; omega
          exact_mod_cast hZ
        simp only [hnegF, Bool.false_eq_true, ↓reduceIte, α, hA_r, hd_eq, hR]; field_simp [Sr_pos.ne']
    have hβ_sign : (if !negA then -((hBN : ℝ) / (ad : ℝ)) else (hBN : ℝ) / (ad : ℝ)) = β := by
      by_cases hlt : A.2.2.1 < B.2.2.1
      · have hnegBF : (!negA) = false := by simp [negA, hlt]
        have hR : ((A.2.2.1 - B.2.2.1 : Int) : ℝ) = -(ad : ℝ) := by
          have hZ : A.2.2.1 - B.2.2.1 = -((ad : ℕ) : ℤ) := by rw [had_eq]; omega
          rw [hZ]; push_cast; rfl
        simp only [hnegBF, Bool.false_eq_true, ↓reduceIte, β, hB_r, hd_eq, hR]; field_simp [Sr_pos.ne']
      · have hnegBT : (!negA) = true := by simp [negA, hlt]
        have hR : ((A.2.2.1 - B.2.2.1 : Int) : ℝ) = (ad : ℝ) := by
          have hZ : A.2.2.1 - B.2.2.1 = ((ad : ℕ) : ℤ) := by rw [had_eq]; omega
          exact_mod_cast hZ
        simp only [hnegBT, ↓reduceIte, β, hB_r, hd_eq, hR]; field_simp [Sr_pos.ne']
    let rhoHi := Nat.div (Nat.add (Nat.mul (Nat.add hAN hBN) S) (Nat.sub ad 1)) ad
    have hρ_eq : ρ = ((Nat.add hAN hBN : ℕ) : ℝ) / (ad : ℝ) := by
      dsimp [ρ, hA_r, hB_r]; rw [hd_abs]; push_cast; field_simp [Sr_pos.ne']
    have hρ0 : 0 ≤ ρ := by rw [hρ_eq]; positivity
    have hρHi : ρ ≤ (rhoHi : ℝ) / S := by rw [hρ_eq]; exact (nat_div_scale_bounds hadPos).2
    have hsepNat : (A.2.2.2.1 + B.2.2.2.1).natAbs < (A.2.2.1 - B.2.2.1).natAbs := by
      have hρ1 : ρ < 1 := lt_of_le_of_lt hρHi ((div_lt_one Sr_pos).mpr (by exact_mod_cast hrhoLt))
      rw [hρ_eq, div_lt_one (by exact_mod_cast hadPos)] at hρ1
      have hlt : hAN + hBN < ad := by exact_mod_cast hρ1
      rw [hhAc, hhBc, ← had_eq]
      change ((hAN + hBN : ℕ) : ℤ).natAbs < ad
      simpa only [Int.natAbs_natCast] using hlt
    obtain ⟨haLo, haHi⟩ := nat_div_scale_bounds (hN := hAN) hadPos
    obtain ⟨hbLo, hbHi⟩ := nat_div_scale_bounds (hN := hBN) hadPos
    have hP14 : P_ORD = 14 := rfl
    obtain ⟨mA_, rA_, aA_, _, hmA, hrA, haA, _, hpa, hpra, hpma, _, hsAL, hsA, hAmr⟩ :=
      pack15IvPowBin_spec hAMlen (fun r hr => by simpa [hhAc] using hAM r (by omega)) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) haLo haHi hpAEq
    obtain ⟨mB_, rB_, aB_, hBL_, hmB, hrB, _, hhB, hpb, hprb, _, hphb, hsBL, hsB, hBmr⟩ :=
      pack15IvPowBin_spec hBMlen (fun r hr => by simpa [hhBc] using hBM r (by omega)) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hbLo hbHi hpBEq
    rw [hpa, hpb, hpra, hphb, hpma, hprb] at hunp
    obtain ⟨hserLo, hserHi⟩ := unpack14EnergySum_spec hmA hrA haA hmB hrB hhB hsAL hsBL hsA hsB
      (fun i hi => let ⟨c1, c2, c3, c4, _, _, c7⟩ := hAmr i hi; ⟨c1, c2, c3, c4, by rw [hα_sign] at c7; exact c7⟩)
      (fun j hj => let ⟨c1, c2, c3, _, c5, c6, c7⟩ := hBmr j hj; ⟨c1, c2, by rw [c5, c3], c6, by rw [hβ_sign] at c7; exact c7⟩) hunp
    have hAn := evalM2LEnergy_analytic_err_gen 14 hD hA hB hsepNat
    dsimp only at hAn
    rw [hhAc, hhBc, hwAc, hwBc] at hAn
    simp only [Int.ofNat_eq_natCast, Int.cast_natCast] at hAn
    have hS128 : S ≤ 2 ^ 128 := by decide
    have hlogd : InIv (Real.log |d|) (logDiv ad S) := by
      rw [hd_abs]; exact InIv_logRat hadPos S_pos (by rw [had_eq]; exact hAdBnd) (hS128.trans (Nat.le_mul_of_pos_left _ hadPos))
    have hm0A : InIv (blockNormMoment e G A.1 A.2.1 mA hA_r 0) (A.2.2.2.2.2.headD ivZero) := by
      have h0 := hAM 0 (Nat.zero_le _); rw [hhAc] at h0
      cases hc : A.2.2.2.2.2 with | nil => rw [hc] at hAMlen; simp [P_ORD] at hAMlen | cons x xs => simpa [hc] using h0
    have hm0B : InIv (blockNormMoment e G B.1 B.2.1 mB hB_r 0) (B.2.2.2.2.2.headD ivZero) := by
      have h0 := hBM 0 (Nat.zero_le _); rw [hhBc] at h0
      cases hc : B.2.2.2.2.2 with | nil => rw [hc] at hBMlen; simp [P_ORD] at hBMlen | cons x xs => simpa [hc] using h0
    let acc0 := ivMul (logDiv ad S) (ivMul (A.2.2.2.2.2.headD ivZero) (B.2.2.2.2.2.headD ivZero))
    have hacc0 : InIv (Real.log |d| * (blockNormMoment e G A.1 A.2.1 mA hA_r 0 * blockNormMoment e G B.1 B.2.1 mB hB_r 0)) acc0 :=
      InIv_mul hlogd (InIv_mul hm0A hm0B)
    let tail := energyTail15Nat wAN wBN rhoHi
    have htail : (S : ℝ) * (((wAN : ℝ) / S) * ((wBN : ℝ) / S) * (ρ ^ 15 / ((15 : ℝ) * (1 - ρ)))) ≤ (tail : ℝ) :=
      energyTail15Nat_bound hρ0 hρHi hrhoLt
    have hAnS : |(S : ℝ) * (blockEnergy e G A.1 A.2.1 B.1 B.2.1 -
        (blockNormMoment e G A.1 A.2.1 mA hA_r 0 * blockNormMoment e G B.1 B.2.1 mB hB_r 0 * Real.log |d| +
          ∑ k ∈ Finset.range 14, (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) *
            ∑ r ∈ Finset.range (k + 2), ((Nat.choose (k + 1) r : ℕ) : ℝ) *
              ((α ^ r * blockNormMoment e G A.1 A.2.1 mA hA_r r) *
               (β ^ (k + 1 - r) * blockNormMoment e G B.1 B.2.1 mB hB_r (k + 1 - r)))))| ≤ (tail : ℝ) := by
      rw [abs_mul, abs_of_pos Sr_pos]
      have h1 := mul_le_mul_of_nonneg_left hAn Sr_pos.le
      have h2 : (S : ℝ) * (((wAN : ℝ) / S) * ((wBN : ℝ) / S) * (ρ ^ (14 + 1) / (((14 + 1 : ℕ) : ℝ) * (1 - ρ)))) ≤ (tail : ℝ) := by
        simpa only [Nat.reduceAdd, Nat.cast_ofNat] using htail
      exact h1.trans (by simpa only [mul_comm, mul_left_comm, mul_assoc] using h2)
    have habs := abs_le.mp hAnS
    have hS_split : (S : ℝ) * (blockEnergy e G A.1 A.2.1 B.1 B.2.1 -
        (blockNormMoment e G A.1 A.2.1 mA hA_r 0 * blockNormMoment e G B.1 B.2.1 mB hB_r 0 * Real.log |d| +
          ∑ k ∈ Finset.range 14, (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) *
            ∑ r ∈ Finset.range (k + 2), ((Nat.choose (k + 1) r : ℕ) : ℝ) *
              ((α ^ r * blockNormMoment e G A.1 A.2.1 mA hA_r r) *
               (β ^ (k + 1 - r) * blockNormMoment e G B.1 B.2.1 mB hB_r (k + 1 - r))))) =
        (S : ℝ) * blockEnergy e G A.1 A.2.1 B.1 B.2.1 -
        (S : ℝ) * (Real.log |d| * (blockNormMoment e G A.1 A.2.1 mA hA_r 0 * blockNormMoment e G B.1 B.2.1 mB hB_r 0)) -
        (S : ℝ) * (∑ k ∈ Finset.range 14, (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) *
            ∑ r ∈ Finset.range (k + 2), ((Nat.choose (k + 1) r : ℕ) : ℝ) *
              ((α ^ r * blockNormMoment e G A.1 A.2.1 mA hA_r r) *
               (β ^ (k + 1 - r) * blockNormMoment e G B.1 B.2.1 mB hB_r (k + 1 - r)))) := by ring
    rw [hS_split] at habs
    rcases hacc0 with ⟨hacc0L, hacc0H⟩
    have hia : ∀ x y : ℤ, Int.add x y = x + y := fun _ _ => rfl
    have his : ∀ x y : ℤ, Int.sub x y = x - y := fun _ _ => rfl
    rw [hresEq]
    change (Int.add acc0.1 (Int.sub (Int.ofNat (Nat.add aLP 33940390623186167629470522353291270708627892809)) (Int.ofNat (Nat.add (Nat.add aLN 2439061893308843474624972859764911184701070384) tail))) : ℝ) ≤
        (S : ℝ) * blockEnergy e G A.1 A.2.1 B.1 B.2.1 ∧
      (S : ℝ) * blockEnergy e G A.1 A.2.1 B.1 B.2.1 ≤
        (Int.add acc0.2 (Int.sub (Int.ofNat (Nat.add (Nat.add aHP 33940390623186167629470522353291270708627892809) tail)) (Int.ofNat (Nat.add aHN 2439061893308843474624972859764911184701070384))) : ℝ)
    simp only [hia, his, nat_add_eq, Int.ofNat_eq_natCast] at hacc0L hacc0H hserLo hserHi habs ⊢
    push_cast
    constructor <;> linarith

theorem evalM2LEnergyP6NatOpt_spec {N : ℕ} {e G : ℕ → ℝ} {getKnot : Nat → Int} {getHeight getSlope : Nat → Iv} {A B : NodeData} {res : Iv}
    (hD : DataValid N e G getKnot getHeight getSlope) (hA : NodeValid N e G A) (hB : NodeValid N e G B)
    (hAdBnd : (A.2.2.1 - B.2.2.1).natAbs < S * 2 ^ 128)
    (hres : evalM2LEnergyP6NatOpt A B = some res) :
    InIv (blockEnergy e G A.1 A.2.1 B.1 B.2.1) res := by
  have ⟨_, _, hAhPos, _, _, hAMlen, hAM, _, hAw0⟩ := hA
  have ⟨_, _, hBhPos, _, _, hBMlen, hBM, _, hBw0⟩ := hB
  cases hhAc : A.2.2.2.1 with | negSucc _ => rw [hhAc] at hAhPos; omega | ofNat hAN =>
  cases hhBc : B.2.2.2.1 with | negSucc _ => rw [hhBc] at hBhPos; omega | ofNat hBN =>
  cases hwAc : A.2.2.2.2.1 with | negSucc _ => rw [hwAc] at hAw0; omega | ofNat wAN =>
  cases hwBc : B.2.2.2.2.1 with | negSucc _ => rw [hwBc] at hBw0; omega | ofNat wBN =>
  have hANpos : 0 < hAN := Int.ofNat_lt.mp (by rwa [hhAc] at hAhPos)
  have hBNpos : 0 < hBN := Int.ofNat_lt.mp (by rwa [hhBc] at hBhPos)
  delta evalM2LEnergyP6NatOpt at hres
  rw [hhAc, hhBc, hwAc, hwBc, intSignAbs_sub_eq5] at hres; dsimp only at hres
  let negA : Bool := decide (A.2.2.1 < B.2.2.1)
  let ad : ℕ := (A.2.2.1 - B.2.2.1).natAbs
  have had_eq : ad = (A.2.2.1 - B.2.2.1).natAbs := rfl
  cases had0 : Nat.beq ad 0 with
  | true =>
    have had0' : Nat.beq (A.2.2.1 - B.2.2.1).natAbs 0 = true := had0
    rw [had0'] at hres; cases hres
  | false =>
    have had0' : Nat.beq (A.2.2.1 - B.2.2.1).natAbs 0 = false := had0
    rw [had0'] at hres; dsimp only at hres
    have hadPos : 0 < ad := by cases h : ad with | zero => rw [h] at had0; cases had0 | succ _ => exact Nat.succ_pos _
    obtain ⟨pa, pra, pma, phA, sAs, pb, prb, pmB, phb, sBs, aLP, aLN, aHP, aHN,
            hrhoLt, hpAEq, hpBEq, hunp, hresEq⟩ := evalM2LEnergyP6CoreNat_unpack hres
    let mA : ℝ := (A.2.2.1 : ℝ) / S; let hA_r : ℝ := (hAN : ℝ) / S
    let mB : ℝ := (B.2.2.1 : ℝ) / S; let hB_r : ℝ := (hBN : ℝ) / S
    let d : ℝ := mA - mB; let α : ℝ := hA_r / d; let β : ℝ := -hB_r / d; let ρ : ℝ := (hA_r + hB_r) / |d|
    have hd_eq : d = ((A.2.2.1 - B.2.2.1 : Int) : ℝ) / S := by dsimp [d, mA, mB]; push_cast; ring
    have hd_abs : |d| = (ad : ℝ) / S := by
      rw [hd_eq, abs_div, abs_of_pos Sr_pos, had_eq, ← Int.cast_abs, Int.abs_eq_natAbs]; rfl
    have hα_sign : (if negA then -((hAN : ℝ) / (ad : ℝ)) else (hAN : ℝ) / (ad : ℝ)) = α := by
      by_cases hlt : A.2.2.1 < B.2.2.1
      · have hnegT : negA = true := by simp [negA, hlt]
        have hR : ((A.2.2.1 - B.2.2.1 : Int) : ℝ) = -(ad : ℝ) := by
          have hZ : A.2.2.1 - B.2.2.1 = -((ad : ℕ) : ℤ) := by rw [had_eq]; omega
          rw [hZ]; push_cast; rfl
        simp only [hnegT, ↓reduceIte, α, hA_r, hd_eq, hR]; field_simp [Sr_pos.ne']
      · have hnegF : negA = false := by simp [negA, hlt]
        have hR : ((A.2.2.1 - B.2.2.1 : Int) : ℝ) = (ad : ℝ) := by
          have hZ : A.2.2.1 - B.2.2.1 = ((ad : ℕ) : ℤ) := by rw [had_eq]; omega
          exact_mod_cast hZ
        simp only [hnegF, Bool.false_eq_true, ↓reduceIte, α, hA_r, hd_eq, hR]; field_simp [Sr_pos.ne']
    have hβ_sign : (if !negA then -((hBN : ℝ) / (ad : ℝ)) else (hBN : ℝ) / (ad : ℝ)) = β := by
      by_cases hlt : A.2.2.1 < B.2.2.1
      · have hnegBF : (!negA) = false := by simp [negA, hlt]
        have hR : ((A.2.2.1 - B.2.2.1 : Int) : ℝ) = -(ad : ℝ) := by
          have hZ : A.2.2.1 - B.2.2.1 = -((ad : ℕ) : ℤ) := by rw [had_eq]; omega
          rw [hZ]; push_cast; rfl
        simp only [hnegBF, Bool.false_eq_true, ↓reduceIte, β, hB_r, hd_eq, hR]; field_simp [Sr_pos.ne']
      · have hnegBT : (!negA) = true := by simp [negA, hlt]
        have hR : ((A.2.2.1 - B.2.2.1 : Int) : ℝ) = (ad : ℝ) := by
          have hZ : A.2.2.1 - B.2.2.1 = ((ad : ℕ) : ℤ) := by rw [had_eq]; omega
          exact_mod_cast hZ
        simp only [hnegBT, ↓reduceIte, β, hB_r, hd_eq, hR]; field_simp [Sr_pos.ne']
    let rhoHi := Nat.div (Nat.add (Nat.mul (Nat.add hAN hBN) S) (Nat.sub ad 1)) ad
    have hρ_eq : ρ = ((Nat.add hAN hBN : ℕ) : ℝ) / (ad : ℝ) := by
      dsimp [ρ, hA_r, hB_r]; rw [hd_abs]; push_cast; field_simp [Sr_pos.ne']
    have hρ0 : 0 ≤ ρ := by rw [hρ_eq]; positivity
    have hρHi : ρ ≤ (rhoHi : ℝ) / S := by rw [hρ_eq]; exact (nat_div_scale_bounds hadPos).2
    have hsepNat : (A.2.2.2.1 + B.2.2.2.1).natAbs < (A.2.2.1 - B.2.2.1).natAbs := by
      have hρ1 : ρ < 1 := lt_of_le_of_lt hρHi ((div_lt_one Sr_pos).mpr (by exact_mod_cast hrhoLt))
      rw [hρ_eq, div_lt_one (by exact_mod_cast hadPos)] at hρ1
      have hlt : hAN + hBN < ad := by exact_mod_cast hρ1
      rw [hhAc, hhBc, ← had_eq]
      change ((hAN + hBN : ℕ) : ℤ).natAbs < ad
      simpa only [Int.natAbs_natCast] using hlt
    obtain ⟨haLo, haHi⟩ := nat_div_scale_bounds (hN := hAN) hadPos
    obtain ⟨hbLo, hbHi⟩ := nat_div_scale_bounds (hN := hBN) hadPos
    have hP14 : P_ORD = 14 := rfl
    obtain ⟨mA_, rA_, aA_, _, hmA, hrA, haA, _, hpa, hpra, hpma, _, hsAL, hsA, hAmr⟩ :=
      pack7IvPowBin_spec (by omega) (fun r hr => by simpa [hhAc] using hAM r (by omega)) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) haLo haHi hpAEq
    obtain ⟨mB_, rB_, aB_, hBL_, hmB, hrB, _, hhB, hpb, hprb, _, hphb, hsBL, hsB, hBmr⟩ :=
      pack7IvPowBin_spec (by omega) (fun r hr => by simpa [hhBc] using hBM r (by omega)) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hbLo hbHi hpBEq
    rw [hpa, hpb, hpra, hphb, hpma, hprb] at hunp
    obtain ⟨hserLo, hserHi⟩ := unpack6EnergySum_spec hmA hrA haA hmB hrB hhB hsAL hsBL hsA hsB
      (fun i hi => let ⟨c1, c2, c3, c4, _, _, c7⟩ := hAmr i hi; ⟨c1, c2, c3, c4, by rw [hα_sign] at c7; exact c7⟩)
      (fun j hj => let ⟨c1, c2, c3, _, c5, c6, c7⟩ := hBmr j hj; ⟨c1, c2, by rw [c5, c3], c6, by rw [hβ_sign] at c7; exact c7⟩) hunp
    have hAn := evalM2LEnergy_analytic_err_gen 6 hD hA hB hsepNat
    dsimp only at hAn
    rw [hhAc, hhBc, hwAc, hwBc] at hAn
    simp only [Int.ofNat_eq_natCast, Int.cast_natCast] at hAn
    have hS128 : S ≤ 2 ^ 128 := by decide
    have hlogd : InIv (Real.log |d|) (logDiv ad S) := by
      rw [hd_abs]; exact InIv_logRat hadPos S_pos (by rw [had_eq]; exact hAdBnd) (hS128.trans (Nat.le_mul_of_pos_left _ hadPos))
    have hm0A : InIv (blockNormMoment e G A.1 A.2.1 mA hA_r 0) (A.2.2.2.2.2.headD ivZero) := by
      have h0 := hAM 0 (Nat.zero_le _); rw [hhAc] at h0
      cases hc : A.2.2.2.2.2 with | nil => rw [hc] at hAMlen; simp [P_ORD] at hAMlen | cons x xs => simpa [hc] using h0
    have hm0B : InIv (blockNormMoment e G B.1 B.2.1 mB hB_r 0) (B.2.2.2.2.2.headD ivZero) := by
      have h0 := hBM 0 (Nat.zero_le _); rw [hhBc] at h0
      cases hc : B.2.2.2.2.2 with | nil => rw [hc] at hBMlen; simp [P_ORD] at hBMlen | cons x xs => simpa [hc] using h0
    let acc0 := ivMul (logDiv ad S) (ivMul (A.2.2.2.2.2.headD ivZero) (B.2.2.2.2.2.headD ivZero))
    have hacc0 : InIv (Real.log |d| * (blockNormMoment e G A.1 A.2.1 mA hA_r 0 * blockNormMoment e G B.1 B.2.1 mB hB_r 0)) acc0 :=
      InIv_mul hlogd (InIv_mul hm0A hm0B)
    let tail := energyTail7Nat wAN wBN rhoHi
    have htail : (S : ℝ) * (((wAN : ℝ) / S) * ((wBN : ℝ) / S) * (ρ ^ 7 / ((7 : ℝ) * (1 - ρ)))) ≤ (tail : ℝ) :=
      energyTail7Nat_bound hρ0 hρHi hrhoLt
    have hAnS : |(S : ℝ) * (blockEnergy e G A.1 A.2.1 B.1 B.2.1 -
        (blockNormMoment e G A.1 A.2.1 mA hA_r 0 * blockNormMoment e G B.1 B.2.1 mB hB_r 0 * Real.log |d| +
          ∑ k ∈ Finset.range 6, (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) *
            ∑ r ∈ Finset.range (k + 2), ((Nat.choose (k + 1) r : ℕ) : ℝ) *
              ((α ^ r * blockNormMoment e G A.1 A.2.1 mA hA_r r) *
               (β ^ (k + 1 - r) * blockNormMoment e G B.1 B.2.1 mB hB_r (k + 1 - r)))))| ≤ (tail : ℝ) := by
      rw [abs_mul, abs_of_pos Sr_pos]
      have h1 := mul_le_mul_of_nonneg_left hAn Sr_pos.le
      have h2 : (S : ℝ) * (((wAN : ℝ) / S) * ((wBN : ℝ) / S) * (ρ ^ (6 + 1) / (((6 + 1 : ℕ) : ℝ) * (1 - ρ)))) ≤ (tail : ℝ) := by
        simpa only [Nat.reduceAdd, Nat.cast_ofNat] using htail
      exact h1.trans (by simpa only [mul_comm, mul_left_comm, mul_assoc] using h2)
    have habs := abs_le.mp hAnS
    have hS_split : (S : ℝ) * (blockEnergy e G A.1 A.2.1 B.1 B.2.1 -
        (blockNormMoment e G A.1 A.2.1 mA hA_r 0 * blockNormMoment e G B.1 B.2.1 mB hB_r 0 * Real.log |d| +
          ∑ k ∈ Finset.range 6, (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) *
            ∑ r ∈ Finset.range (k + 2), ((Nat.choose (k + 1) r : ℕ) : ℝ) *
              ((α ^ r * blockNormMoment e G A.1 A.2.1 mA hA_r r) *
               (β ^ (k + 1 - r) * blockNormMoment e G B.1 B.2.1 mB hB_r (k + 1 - r))))) =
        (S : ℝ) * blockEnergy e G A.1 A.2.1 B.1 B.2.1 -
        (S : ℝ) * (Real.log |d| * (blockNormMoment e G A.1 A.2.1 mA hA_r 0 * blockNormMoment e G B.1 B.2.1 mB hB_r 0)) -
        (S : ℝ) * (∑ k ∈ Finset.range 6, (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) *
            ∑ r ∈ Finset.range (k + 2), ((Nat.choose (k + 1) r : ℕ) : ℝ) *
              ((α ^ r * blockNormMoment e G A.1 A.2.1 mA hA_r r) *
               (β ^ (k + 1 - r) * blockNormMoment e G B.1 B.2.1 mB hB_r (k + 1 - r)))) := by ring
    rw [hS_split] at habs
    rcases hacc0 with ⟨hacc0L, hacc0H⟩
    have hia : ∀ x y : ℤ, Int.add x y = x + y := fun _ _ => rfl
    have his : ∀ x y : ℤ, Int.sub x y = x - y := fun _ _ => rfl
    rw [hresEq]
    change (Int.add acc0.1 (Int.sub (Int.ofNat (Nat.add aLP 315453074417434291962786246948268907016)) (Int.ofNat (Nat.add (Nat.add aLN 55646934089673403164111205074494171459) tail))) : ℝ) ≤
        (S : ℝ) * blockEnergy e G A.1 A.2.1 B.1 B.2.1 ∧
      (S : ℝ) * blockEnergy e G A.1 A.2.1 B.1 B.2.1 ≤
        (Int.add acc0.2 (Int.sub (Int.ofNat (Nat.add (Nat.add aHP 315453074417434291962786246948268907016) tail)) (Int.ofNat (Nat.add aHN 55646934089673403164111205074494171459))) : ℝ)
    simp only [hia, his, nat_add_eq, Int.ofNat_eq_natCast] at hacc0L hacc0H hserLo hserHi habs ⊢
    push_cast
    constructor <;> linarith

end Trace86.Fmm

module

public import Trace86.FmmTreeWalkFast

@[expose] public section

namespace Trace86.Fmm

open AuxCore

@[inline] def mulCeilSStrict (x y : Nat) : Nat :=
  Nat.shiftRight (Nat.add Sm1 (Nat.mul x y)) 100

@[inline] def mulFloorSStrict (x y : Nat) : Nat :=
  Nat.shiftRight (Nat.mul x y) 100

theorem mulCeilSStrict_eq (x y : Nat) : mulCeilSStrict x y = mulCeilS x y :=
  shiftRight100_eq _

theorem mulFloorSStrict_eq (x y : Nat) : mulFloorSStrict x y = mulFloorS x y :=
  shiftRight100_eq _

@[inline] def energyTailFromVarStrict (v rp rhoHi P : Nat) : Nat :=
  let vr := (mulCeilSStrict v rp); 
  let den := (Nat.mul (Nat.add P 1) (Nat.sub S rhoHi)); 
  Nat.div (Nat.add (Nat.mul S vr) (Nat.sub den 1)) den

theorem energyTailFromVarStrict_eq (v rp rhoHi P : Nat) :
    energyTailFromVarStrict v rp rhoHi P = energyTailFromVar v rp rhoHi P := by
  unfold energyTailFromVarStrict energyTailFromVar
  simp only [mulCeilSStrict_eq]

@[inline] def bias0E1NatStrict (M w : Nat) (l : Int) : Nat × Nat :=
  match l with
  | Int.ofNat a =>
    let mag := (Nat.mul w a); (Nat.sub mag M, Nat.add M mag)
  | Int.negSucc a =>
    let mag := (Nat.mul w (Nat.add a 1)); (Nat.sub mag M, Nat.sub M mag)

theorem bias0E1NatStrict_eq (M w : Nat) (l : Int) :
    bias0E1NatStrict M w l = bias0E1Nat M w l := by
  unfold bias0E1NatStrict bias0E1Nat
  cases l <;> rfl

@[inline] def biasScaledE1NatStrict (M w p : Nat) (neg : Bool) (l : Int) : Nat × Nat :=
  match l with
  | Int.ofNat a =>
    let mag := (Nat.mul w (Nat.shiftRight (Nat.mul a p) 100)); 
    match neg with
    | false => (Nat.sub mag M, Nat.add M mag)
    | true => (Nat.sub mag M, Nat.sub M mag)
  | Int.negSucc a =>
    let mag := (Nat.mul w (Nat.shiftRight (Nat.mul (Nat.add a 1) p) 100)); 
    match neg with
    | false => (Nat.sub mag M, Nat.sub M mag)
    | true => (Nat.sub mag M, Nat.add M mag)

theorem biasScaledE1NatStrict_eq (M w p : Nat) (neg : Bool) (l : Int) :
    biasScaledE1NatStrict M w p neg l = biasScaledE1Nat M w p neg l := by
  have hsh : ∀ n, Nat.shiftRight n 100 = Nat.div n S := shiftRight100_eq
  unfold biasScaledE1NatStrict biasScaledE1Nat
  cases l <;> simp only [hsh] <;> cases neg <;> rfl

@[inline] def e1NatStepStrict (M M2k Dk w sA sB : Nat) : Nat × Nat :=
  let pos := (Nat.add w M2k); 
  let neg := (Nat.mul M (Nat.add sA sB)); 
  match Nat.ble neg pos with
  | true => (Nat.div (Nat.sub pos neg) Dk, 0)
  | false => (0, Nat.div (Nat.sub neg pos) Dk)

theorem e1NatStepStrict_eq (M M2k Dk w sA sB : Nat) :
    e1NatStepStrict M M2k Dk w sA sB = e1NatStep M M2k Dk w sA sB := by
  unfold e1NatStepStrict e1NatStep
  dsimp only
  cases Nat.ble (Nat.mul M (Nat.add sA sB)) (Nat.add w M2k) <;> rfl

@[inline] def e1NatStepShift (M M2k odd tz w sA sB : Nat) : Nat × Nat :=
  let pos := Nat.add w M2k
  let neg := Nat.mul M (Nat.add sA sB)
  match Nat.ble neg pos with
  | true => (Nat.div (Nat.shiftRight (Nat.sub pos neg) tz) odd, 0)
  | false => (0, Nat.div (Nat.shiftRight (Nat.sub neg pos) tz) odd)

theorem e1NatStepShift_eq (M M2k odd tz w sA sB : Nat) :
    e1NatStepShift M M2k odd tz w sA sB = e1NatStep M M2k (Nat.mul odd (2 ^ tz)) w sA sB := by
  unfold e1NatStepShift e1NatStep
  dsimp only
  cases Nat.ble (Nat.mul M (Nat.add sA sB)) (Nat.add w M2k) <;>
    simp only [div_shiftRight_eq_div_mul]

@[inline] def divPosDiffPNShift (pn : Nat × Nat) (tz d : Nat) : Nat × Nat :=
  match Nat.ble pn.2 pn.1 with
  | true => (Nat.div (Nat.shiftRight (Nat.sub pn.1 pn.2) tz) d, 0)
  | false => (0, Nat.div (Nat.shiftRight (Nat.sub pn.2 pn.1) tz) d)

theorem divPosDiffPNShift_eq (pn : Nat × Nat) (tz d : Nat) :
    divPosDiffPNShift pn tz d = divPosDiffPN pn (Nat.mul d (2 ^ tz)) := by
  rcases pn with ⟨p, n⟩
  unfold divPosDiffPNShift divPosDiffPN
  dsimp only
  cases Nat.ble n p <;> simp only [div_shiftRight_eq_div_mul]

@[inline] def divPosDiffPNShiftOnly (pn : Nat × Nat) (tz : Nat) : Nat × Nat :=
  match Nat.ble pn.2 pn.1 with
  | true => (Nat.shiftRight (Nat.sub pn.1 pn.2) tz, 0)
  | false => (0, Nat.shiftRight (Nat.sub pn.2 pn.1) tz)

theorem divPosDiffPNShiftOnly_eq (pn : Nat × Nat) (tz : Nat) :
    divPosDiffPNShiftOnly pn tz = divPosDiffPN pn (2 ^ tz) := by
  rcases pn with ⟨p, n⟩
  unfold divPosDiffPNShiftOnly divPosDiffPN
  dsimp only
  cases Nat.ble n p <;> simp only [shiftRight_eq_div_pow2]

theorem logDivBiasedS_eq_S (a : Nat) : logDivBiasedS a = logDivBiased a S := logDivBiasedS_eq a

theorem pow2_253_eq : (2 ^ 253 : Nat) = B_E10 := by decide

theorem div_BE10_eq (p : Nat) : Nat.shiftRight p 253 = Nat.div p B_E10 := by
  rw [shiftRight_eq_div_pow2, pow2_253_eq]

theorem sub_shiftLeft_div_BE10 (p : Nat) :
    Nat.sub p (Nat.shiftLeft (Nat.div p B_E10) 253) = Nat.mod p B_E10 := by
  rw [← div_BE10_eq, sub_shiftLeft_shiftRight_eq_mod, pow2_253_eq]

theorem pow2_141_142_eq : 2 ^ 141 * 2 ^ 142 = B_E14 := by decide

theorem div_BE14_eq (p : Nat) : Nat.shiftRight p 283 = Nat.div p B_E14 := by
  rw [← pow2_141_142_eq]; exact shiftRight_add_eq_div_mul p 141 142

theorem sub_shiftLeft_div_BE14 (p : Nat) :
    Nat.sub p (Nat.shiftLeft (Nat.div p B_E14) 283) = Nat.mod p B_E14 := by
  rw [← div_BE14_eq, ← pow2_141_142_eq]; exact sub_shiftLeft_add_eq_mod_mul p 141 142

@[inline] def mkScaledSNStrict (l : Int) (p : Nat) (neg : Bool) : Bool × Nat :=
  match l with
  | Int.ofNat a => let v := (Nat.shiftRight (Nat.mul a p) 100); (neg, v)
  | Int.negSucc a => let v := (Nat.shiftRight (Nat.mul (Nat.add a 1) p) 100); (!neg, v)

theorem mkScaledSNStrict_eq (l : Int) (p : Nat) (neg : Bool) :
    mkScaledSNStrict l p neg = mkScaledSN l p neg := by
  have hsh : ∀ n, Nat.shiftRight n 100 = Nat.div n S := shiftRight100_eq
  unfold mkScaledSNStrict mkScaledSN
  cases l <;> simp only [hsh]

@[inline] def addSNProdStrict (acc : Nat × Nat) (a b : Bool × Nat) : Nat × Nat :=
  match Bool.xor a.1 b.1 with
  | false => (Nat.add acc.1 (Nat.mul a.2 b.2), acc.2)
  | true => (acc.1, Nat.add acc.2 (Nat.mul a.2 b.2))

theorem addSNProdStrict_eq (acc : Nat × Nat) (a b : Bool × Nat) :
    addSNProdStrict acc a b = addSNProd acc a b := by
  rcases acc with ⟨p, q⟩; rcases a with ⟨sa, va⟩; rcases b with ⟨sb, vb⟩
  unfold addSNProdStrict addSNProd
  dsimp only
  cases Bool.xor sa sb <;> rfl

@[inline] def addSNProdCStrict (acc : Nat × Nat) (c : Nat) (a b : Bool × Nat) : Nat × Nat :=
  match Bool.xor a.1 b.1 with
  | false => (Nat.add acc.1 (Nat.mul c (Nat.mul a.2 b.2)), acc.2)
  | true => (acc.1, Nat.add acc.2 (Nat.mul c (Nat.mul a.2 b.2)))

theorem addSNProdCStrict_eq (acc : Nat × Nat) (c : Nat) (a b : Bool × Nat) :
    addSNProdCStrict acc c a b = addSNProdC acc c a b := by
  rcases acc with ⟨p, q⟩; rcases a with ⟨sa, va⟩; rcases b with ⟨sb, vb⟩
  unfold addSNProdCStrict addSNProdC
  dsimp only
  cases Bool.xor sa sb <;> rfl

@[inline] def divPosDiffPNStrict (pn : Nat × Nat) (d : Nat) : Nat × Nat :=
  match Nat.ble pn.2 pn.1 with
  | true => (Nat.div (Nat.sub pn.1 pn.2) d, 0)
  | false => (0, Nat.div (Nat.sub pn.2 pn.1) d)

theorem divPosDiffPNStrict_eq (pn : Nat × Nat) (d : Nat) :
    divPosDiffPNStrict pn d = divPosDiffPN pn d := by
  rcases pn with ⟨p, n⟩
  unfold divPosDiffPNStrict divPosDiffPN
  cases Nat.ble n p <;> rfl

def evalSeriesNatP2Strict (a0 a1 a2 b0 b1 b2 : Bool × Nat) : Int :=
  let t1 := divPosDiffPNShiftOnly (addSNProdStrict (addSNProdStrict (0, 0) a1 b0) a0 b1) 100
  let t2 := divPosDiffPNShiftOnly (addSNProdStrict (addSNProdCStrict (addSNProdStrict (0, 0) a2 b0) 2 a1 b1) a0 b2) 101
  Int.sub (Int.ofNat (Nat.add t1.1 t2.2)) (Int.ofNat (Nat.add t1.2 t2.1))

theorem evalSeriesNatP2Strict_eq (a0 a1 a2 b0 b1 b2 : Bool × Nat) :
    evalSeriesNatP2Strict a0 a1 a2 b0 b1 b2 = evalSeriesNatP2 a0 a1 a2 b0 b1 b2 := by
  unfold evalSeriesNatP2Strict evalSeriesNatP2
  simp only [divPosDiffPNShiftOnly_eq, addSNProdStrict_eq, addSNProdCStrict_eq]
  rfl

def evalSeriesNatP4Strict (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : Bool × Nat) : Int :=
  let t1 := divPosDiffPNShiftOnly (addSNProdStrict (addSNProdStrict (0, 0) a1 b0) a0 b1) 100
  let t2 := divPosDiffPNShiftOnly (addSNProdStrict (addSNProdCStrict (addSNProdStrict (0, 0) a2 b0) 2 a1 b1) a0 b2) 101
  let t3 := divPosDiffPNShift (addSNProdStrict (addSNProdCStrict (addSNProdCStrict (addSNProdStrict (0, 0) a3 b0) 3 a2 b1) 3 a1 b2) a0 b3) 100 3
  let t4 := divPosDiffPNShiftOnly (addSNProdStrict (addSNProdCStrict (addSNProdCStrict (addSNProdCStrict (addSNProdStrict (0, 0) a4 b0) 4 a3 b1) 6 a2 b2) 4 a1 b3) a0 b4) 102
  Int.sub (Int.ofNat (Nat.add (Nat.add t1.1 t3.1) (Nat.add t2.2 t4.2)))
          (Int.ofNat (Nat.add (Nat.add t1.2 t3.2) (Nat.add t2.1 t4.1)))

theorem evalSeriesNatP4Strict_eq (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : Bool × Nat) :
    evalSeriesNatP4Strict a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 = evalSeriesNatP4 a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 := by
  unfold evalSeriesNatP4Strict evalSeriesNatP4
  simp only [divPosDiffPNShiftOnly_eq, divPosDiffPNShift_eq, addSNProdStrict_eq, addSNProdCStrict_eq]
  rfl

def evalSeriesNatP6Strict (a0 a1 a2 a3 a4 a5 a6 b0 b1 b2 b3 b4 b5 b6 : Bool × Nat) : Int :=
  let t1 := divPosDiffPNShiftOnly (addSNProdStrict (addSNProdStrict (0, 0) a1 b0) a0 b1) 100
  let t2 := divPosDiffPNShiftOnly (addSNProdStrict (addSNProdCStrict (addSNProdStrict (0, 0) a2 b0) 2 a1 b1) a0 b2) 101
  let t3 := divPosDiffPNShift (addSNProdStrict (addSNProdCStrict (addSNProdCStrict (addSNProdStrict (0, 0) a3 b0) 3 a2 b1) 3 a1 b2) a0 b3) 100 3
  let t4 := divPosDiffPNShiftOnly (addSNProdStrict (addSNProdCStrict (addSNProdCStrict (addSNProdCStrict (addSNProdStrict (0, 0) a4 b0) 4 a3 b1) 6 a2 b2) 4 a1 b3) a0 b4) 102
  let t5 := divPosDiffPNShift (addSNProdStrict (addSNProdCStrict (addSNProdCStrict (addSNProdCStrict (addSNProdCStrict (addSNProdStrict (0, 0) a5 b0) 5 a4 b1) 10 a3 b2) 10 a2 b3) 5 a1 b4) a0 b5) 100 5
  let t6 := divPosDiffPNShift (addSNProdStrict (addSNProdCStrict (addSNProdCStrict (addSNProdCStrict (addSNProdCStrict (addSNProdCStrict (addSNProdStrict (0, 0) a6 b0) 6 a5 b1) 15 a4 b2) 20 a3 b3) 15 a2 b4) 6 a1 b5) a0 b6) 101 3
  Int.sub (Int.ofNat (Nat.add (Nat.add t1.1 (Nat.add t3.1 t5.1)) (Nat.add t2.2 (Nat.add t4.2 t6.2))))
          (Int.ofNat (Nat.add (Nat.add t1.2 (Nat.add t3.2 t5.2)) (Nat.add t2.1 (Nat.add t4.1 t6.1))))

theorem evalSeriesNatP6Strict_eq (a0 a1 a2 a3 a4 a5 a6 b0 b1 b2 b3 b4 b5 b6 : Bool × Nat) :
    evalSeriesNatP6Strict a0 a1 a2 a3 a4 a5 a6 b0 b1 b2 b3 b4 b5 b6 =
    evalSeriesNatP6 a0 a1 a2 a3 a4 a5 a6 b0 b1 b2 b3 b4 b5 b6 := by
  unfold evalSeriesNatP6Strict evalSeriesNatP6
  simp only [divPosDiffPNShiftOnly_eq, divPosDiffPNShift_eq, addSNProdStrict_eq, addSNProdCStrict_eq]
  rfl

def finishEnergy1IntStrict (ad : Nat) (mA0 mB0 : Iv) (ser : Int) (totErr : Nat) : Iv :=
  let lg := logDivBiasedS ad
  match mA0.1, mA0.2, mB0.1, mB0.2 with
  | Int.ofNat aLo, Int.ofNat aHi, Int.ofNat bLo, Int.ofNat bHi =>
    let abLo := Nat.shiftRight (Nat.mul aLo bLo) 100
    let abHi := Nat.shiftRight (Nat.add (Nat.mul aHi bHi) Sm1) 100
    let accLo :=
      match Nat.ble LOG_BIAS lg.1 with
      | true => Int.ofNat (Nat.shiftRight (Nat.mul (Nat.sub lg.1 LOG_BIAS) abLo) 100)
      | false => Int.negOfNat (Nat.shiftRight (Nat.add (Nat.mul (Nat.sub LOG_BIAS lg.1) abHi) Sm1) 100)
    let accHi :=
      match Nat.ble LOG_BIAS lg.2 with
      | true => Int.ofNat (Nat.shiftRight (Nat.add (Nat.mul (Nat.sub lg.2 LOG_BIAS) abHi) Sm1) 100)
      | false => Int.negOfNat (Nat.shiftRight (Nat.mul (Nat.sub LOG_BIAS lg.2) abLo) 100)
    let eI := Int.ofNat totErr
    (Int.sub (Int.add accLo ser) eI, Int.add (Int.add accHi ser) eI)
  | _, _, _, _ =>
    let lgIv : Iv := (Int.sub (Int.ofNat lg.1) (Int.ofNat LOG_BIAS),
                      Int.sub (Int.ofNat lg.2) (Int.ofNat LOG_BIAS))
    let ac := ivMul lgIv (ivMul mA0 mB0)
    let eI := Int.ofNat totErr
    (Int.sub (Int.add ac.1 ser) eI, Int.add (Int.add ac.2 ser) eI)

theorem finishEnergy1IntStrict_eq (ad : Nat) (mA0 mB0 : Iv) (ser : Int) (totErr : Nat) :
    finishEnergy1IntStrict ad mA0 mB0 ser totErr = finishEnergy1Int ad mA0 mB0 ser totErr := by
  have hsh : ∀ n, Nat.shiftRight n 100 = Nat.div n S := shiftRight100_eq
  rcases mA0 with ⟨a1, a2⟩; rcases mB0 with ⟨b1, b2⟩
  unfold finishEnergy1IntStrict finishEnergy1Int
  dsimp only
  rw [logDivBiasedS_eq_S]
  cases logDivBiased ad S with | mk lg1 lg2 =>
  dsimp only
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> dsimp only
  all_goals
    try (simp only [hsh]; cases Nat.ble LOG_BIAS lg1 <;> cases Nat.ble LOG_BIAS lg2 <;> rfl)
    try rfl

def pack1NatE10Strict (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Nat) (neg : Bool)
    (l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 : Int) :
    Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat :=
  let _fp15 := (bias0E1NatStrict M_E10 3628800 l0); let b0 := _fp15.1; let q0 := _fp15.2; 
  let _fp16 := (biasScaledE1NatStrict M_E10 3628800 a1 neg l1); let b1 := _fp16.1; let q1 := _fp16.2; 
  let _fp17 := (biasScaledE1NatStrict M_E10 1814400 a2 false l2); let b2 := _fp17.1; let q2 := _fp17.2; 
  let _fp18 := (biasScaledE1NatStrict M_E10 604800 a3 neg l3); let b3 := _fp18.1; let q3 := _fp18.2; 
  let _fp19 := (biasScaledE1NatStrict M_E10 151200 a4 false l4); let b4 := _fp19.1; let q4 := _fp19.2; 
  let _fp20 := (biasScaledE1NatStrict M_E10 30240 a5 neg l5); let b5 := _fp20.1; let q5 := _fp20.2; 
  let _fp21 := (biasScaledE1NatStrict M_E10 5040 a6 false l6); let b6 := _fp21.1; let q6 := _fp21.2; 
  let _fp22 := (biasScaledE1NatStrict M_E10 720 a7 neg l7); let b7 := _fp22.1; let q7 := _fp22.2; 
  let _fp23 := (biasScaledE1NatStrict M_E10 90 a8 false l8); let b8 := _fp23.1; let q8 := _fp23.2; 
  let _fp24 := (biasScaledE1NatStrict M_E10 10 a9 neg l9); let b9 := _fp24.1; let q9 := _fp24.2; 
  let _fp25 := (biasScaledE1NatStrict M_E10 1 a10 false l10); let b10 := _fp25.1; let q10 := _fp25.2; 
  let bad := Nat.add b0 (Nat.add b1 (Nat.add b2 (Nat.add b3 (Nat.add b4
    (Nat.add b5 (Nat.add b6 (Nat.add b7 (Nat.add b8 (Nat.add b9 b10)))))))))
  let p := Nat.add q0 (Nat.mul B_E10 (Nat.add q1 (Nat.mul B_E10 (Nat.add q2
    (Nat.mul B_E10 (Nat.add q3 (Nat.mul B_E10 (Nat.add q4 (Nat.mul B_E10 (Nat.add q5
    (Nat.mul B_E10 (Nat.add q6 (Nat.mul B_E10 (Nat.add q7 (Nat.mul B_E10 (Nat.add q8
    (Nat.mul B_E10 (Nat.add q9 (Nat.mul B_E10 q10)))))))))))))))))))
  let s1 := (Nat.add q0 q1); 
  let s2 := (Nat.add s1 q2); 
  let s3 := (Nat.add s2 q3); 
  let s4 := (Nat.add s3 q4); 
  let s5 := (Nat.add s4 q5); 
  let s6 := (Nat.add s5 q6); 
  let s7 := (Nat.add s6 q7); 
  let s8 := (Nat.add s7 q8); 
  let s9 := (Nat.add s8 q9); 
  let s10 := (Nat.add s9 q10); 
  (bad, p, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10)

theorem pack1NatE10Strict_eq (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Nat) (neg : Bool)
    (l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 : Int) :
    pack1NatE10Strict a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 neg l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 =
    pack1NatE10 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 neg l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 := by
  unfold pack1NatE10Strict pack1NatE10
  simp only [bias0E1NatStrict_eq, biasScaledE1NatStrict_eq]

def unpack1IntE10Strict (pAB sA1 sA2 sA3 sA4 sA5 sA6 sA7 sA8 sA9 sA10
    sB1 sB2 sB3 sB4 sB5 sB6 sB7 sB8 sB9 sB10 : Nat) : Int :=
  let p1 := Nat.shiftRight pAB 253
  let p2 := Nat.shiftRight p1 253
  let t1 := e1NatStepShift M_E10 (Nat.mul 2 M2_E10) 200930625 116 (Nat.sub p1 (Nat.shiftLeft p2 253)) sA1 sB1
  let p3 := Nat.shiftRight p2 253
  let t2 := e1NatStepShift M_E10 (Nat.mul 3 M2_E10) 200930625 116 (Nat.sub p2 (Nat.shiftLeft p3 253)) sA2 sB2
  let p4 := Nat.shiftRight p3 253
  let t3 := e1NatStepShift M_E10 (Nat.mul 4 M2_E10) 200930625 115 (Nat.sub p3 (Nat.shiftLeft p4 253)) sA3 sB3
  let p5 := Nat.shiftRight p4 253
  let t4 := e1NatStepShift M_E10 (Nat.mul 5 M2_E10) 66976875 115 (Nat.sub p4 (Nat.shiftLeft p5 253)) sA4 sB4
  let p6 := Nat.shiftRight p5 253
  let t5 := e1NatStepShift M_E10 (Nat.mul 6 M2_E10) 66976875 113 (Nat.sub p5 (Nat.shiftLeft p6 253)) sA5 sB5
  let p7 := Nat.shiftRight p6 253
  let t6 := e1NatStepShift M_E10 (Nat.mul 7 M2_E10) 13395375 113 (Nat.sub p6 (Nat.shiftLeft p7 253)) sA6 sB6
  let p8 := Nat.shiftRight p7 253
  let t7 := e1NatStepShift M_E10 (Nat.mul 8 M2_E10) 4465125 112 (Nat.sub p7 (Nat.shiftLeft p8 253)) sA7 sB7
  let p9 := Nat.shiftRight p8 253
  let t8 := e1NatStepShift M_E10 (Nat.mul 9 M2_E10) 637875 112 (Nat.sub p8 (Nat.shiftLeft p9 253)) sA8 sB8
  let p10 := Nat.shiftRight p9 253
  let t9 := e1NatStepShift M_E10 (Nat.mul 10 M2_E10) 637875 109 (Nat.sub p9 (Nat.shiftLeft p10 253)) sA9 sB9
  let p11 := Nat.shiftRight p10 253
  let t10 := e1NatStepShift M_E10 (Nat.mul 11 M2_E10) 70875 109 (Nat.sub p10 (Nat.shiftLeft p11 253)) sA10 sB10
  let pos := Nat.add (Nat.add t1.1 (Nat.add t3.1 (Nat.add t5.1 (Nat.add t7.1 t9.1))))
                     (Nat.add t2.2 (Nat.add t4.2 (Nat.add t6.2 (Nat.add t8.2 t10.2))))
  let neg := Nat.add (Nat.add t1.2 (Nat.add t3.2 (Nat.add t5.2 (Nat.add t7.2 t9.2))))
                     (Nat.add t2.1 (Nat.add t4.1 (Nat.add t6.1 (Nat.add t8.1 t10.1))))
  Int.sub (Int.ofNat pos) (Int.ofNat neg)

theorem unpack1IntE10Strict_eq (pAB sA1 sA2 sA3 sA4 sA5 sA6 sA7 sA8 sA9 sA10
    sB1 sB2 sB3 sB4 sB5 sB6 sB7 sB8 sB9 sB10 : Nat) :
    unpack1IntE10Strict pAB sA1 sA2 sA3 sA4 sA5 sA6 sA7 sA8 sA9 sA10
      sB1 sB2 sB3 sB4 sB5 sB6 sB7 sB8 sB9 sB10 =
    unpack1IntE10 pAB sA1 sA2 sA3 sA4 sA5 sA6 sA7 sA8 sA9 sA10
      sB1 sB2 sB3 sB4 sB5 sB6 sB7 sB8 sB9 sB10 := by
  unfold unpack1IntE10Strict unpack1IntE10
  simp only [e1NatStepShift_eq, div_BE10_eq, sub_shiftLeft_div_BE10]
  try rfl

def pack1NatE14Strict (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : Nat) (neg : Bool)
    (l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 : Int) :
    Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat :=
  let _fp36 := (bias0E1NatStrict M_E14 87178291200 l0); let b0 := _fp36.1; let q0 := _fp36.2; 
  let _fp37 := (biasScaledE1NatStrict M_E14 87178291200 a1 neg l1); let b1 := _fp37.1; let q1 := _fp37.2; 
  let _fp38 := (biasScaledE1NatStrict M_E14 43589145600 a2 false l2); let b2 := _fp38.1; let q2 := _fp38.2; 
  let _fp39 := (biasScaledE1NatStrict M_E14 14529715200 a3 neg l3); let b3 := _fp39.1; let q3 := _fp39.2; 
  let _fp40 := (biasScaledE1NatStrict M_E14 3632428800 a4 false l4); let b4 := _fp40.1; let q4 := _fp40.2; 
  let _fp41 := (biasScaledE1NatStrict M_E14 726485760 a5 neg l5); let b5 := _fp41.1; let q5 := _fp41.2; 
  let _fp42 := (biasScaledE1NatStrict M_E14 121080960 a6 false l6); let b6 := _fp42.1; let q6 := _fp42.2; 
  let _fp43 := (biasScaledE1NatStrict M_E14 17297280 a7 neg l7); let b7 := _fp43.1; let q7 := _fp43.2; 
  let _fp44 := (biasScaledE1NatStrict M_E14 2162160 a8 false l8); let b8 := _fp44.1; let q8 := _fp44.2; 
  let _fp45 := (biasScaledE1NatStrict M_E14 240240 a9 neg l9); let b9 := _fp45.1; let q9 := _fp45.2; 
  let _fp46 := (biasScaledE1NatStrict M_E14 24024 a10 false l10); let b10 := _fp46.1; let q10 := _fp46.2; 
  let _fp47 := (biasScaledE1NatStrict M_E14 2184 a11 neg l11); let b11 := _fp47.1; let q11 := _fp47.2; 
  let _fp48 := (biasScaledE1NatStrict M_E14 182 a12 false l12); let b12 := _fp48.1; let q12 := _fp48.2; 
  let _fp49 := (biasScaledE1NatStrict M_E14 14 a13 neg l13); let b13 := _fp49.1; let q13 := _fp49.2; 
  let _fp50 := (biasScaledE1NatStrict M_E14 1 a14 false l14); let b14 := _fp50.1; let q14 := _fp50.2; 
  let bad := Nat.add b0 (Nat.add b1 (Nat.add b2 (Nat.add b3 (Nat.add b4
    (Nat.add b5 (Nat.add b6 (Nat.add b7 (Nat.add b8 (Nat.add b9
    (Nat.add b10 (Nat.add b11 (Nat.add b12 (Nat.add b13 b14)))))))))))))
  let p := Nat.add q0 (Nat.mul B_E14 (Nat.add q1 (Nat.mul B_E14 (Nat.add q2
    (Nat.mul B_E14 (Nat.add q3 (Nat.mul B_E14 (Nat.add q4 (Nat.mul B_E14 (Nat.add q5
    (Nat.mul B_E14 (Nat.add q6 (Nat.mul B_E14 (Nat.add q7 (Nat.mul B_E14 (Nat.add q8
    (Nat.mul B_E14 (Nat.add q9 (Nat.mul B_E14 (Nat.add q10 (Nat.mul B_E14 (Nat.add q11
    (Nat.mul B_E14 (Nat.add q12 (Nat.mul B_E14 (Nat.add q13 (Nat.mul B_E14 q14)))))))))))))))))))))))))))
  let s1 := (Nat.add q0 q1); 
  let s2 := (Nat.add s1 q2); 
  let s3 := (Nat.add s2 q3); 
  let s4 := (Nat.add s3 q4); 
  let s5 := (Nat.add s4 q5); 
  let s6 := (Nat.add s5 q6); 
  let s7 := (Nat.add s6 q7); 
  let s8 := (Nat.add s7 q8); 
  let s9 := (Nat.add s8 q9); 
  let s10 := (Nat.add s9 q10); 
  let s11 := (Nat.add s10 q11); 
  let s12 := (Nat.add s11 q12); 
  let s13 := (Nat.add s12 q13); 
  let s14 := (Nat.add s13 q14); 
  (bad, p, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14)

theorem pack1NatE14Strict_eq (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : Nat) (neg : Bool)
    (l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 : Int) :
    pack1NatE14Strict a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 neg
      l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 =
    pack1NatE14 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 neg
      l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 := by
  unfold pack1NatE14Strict pack1NatE14
  simp only [bias0E1NatStrict_eq, biasScaledE1NatStrict_eq]

def unpack1IntE14Strict (pAB sA1 sA2 sA3 sA4 sA5 sA6 sA7 sA8 sA9 sA10 sA11 sA12 sA13 sA14
    sB1 sB2 sB3 sB4 sB5 sB6 sB7 sB8 sB9 sB10 sB11 sB12 sB13 sB14 : Nat) : Int :=
  let p1 := Nat.shiftRight pAB 283
  let p2 := Nat.shiftRight p1 283
  let t1 := e1NatStepShift M_E14 (Nat.mul 2 M2_E14) 1811994184625625 122 (Nat.sub p1 (Nat.shiftLeft p2 283)) sA1 sB1
  let p3 := Nat.shiftRight p2 283
  let t2 := e1NatStepShift M_E14 (Nat.mul 3 M2_E14) 1811994184625625 122 (Nat.sub p2 (Nat.shiftLeft p3 283)) sA2 sB2
  let p4 := Nat.shiftRight p3 283
  let t3 := e1NatStepShift M_E14 (Nat.mul 4 M2_E14) 1811994184625625 121 (Nat.sub p3 (Nat.shiftLeft p4 283)) sA3 sB3
  let p5 := Nat.shiftRight p4 283
  let t4 := e1NatStepShift M_E14 (Nat.mul 5 M2_E14) 603998061541875 121 (Nat.sub p4 (Nat.shiftLeft p5 283)) sA4 sB4
  let p6 := Nat.shiftRight p5 283
  let t5 := e1NatStepShift M_E14 (Nat.mul 6 M2_E14) 603998061541875 119 (Nat.sub p5 (Nat.shiftLeft p6 283)) sA5 sB5
  let p7 := Nat.shiftRight p6 283
  let t6 := e1NatStepShift M_E14 (Nat.mul 7 M2_E14) 120799612308375 119 (Nat.sub p6 (Nat.shiftLeft p7 283)) sA6 sB6
  let p8 := Nat.shiftRight p7 283
  let t7 := e1NatStepShift M_E14 (Nat.mul 8 M2_E14) 40266537436125 118 (Nat.sub p7 (Nat.shiftLeft p8 283)) sA7 sB7
  let p9 := Nat.shiftRight p8 283
  let t8 := e1NatStepShift M_E14 (Nat.mul 9 M2_E14) 5752362490875 118 (Nat.sub p8 (Nat.shiftLeft p9 283)) sA8 sB8
  let p10 := Nat.shiftRight p9 283
  let t9 := e1NatStepShift M_E14 (Nat.mul 10 M2_E14) 5752362490875 115 (Nat.sub p9 (Nat.shiftLeft p10 283)) sA9 sB9
  let p11 := Nat.shiftRight p10 283
  let t10 := e1NatStepShift M_E14 (Nat.mul 11 M2_E14) 639151387875 115 (Nat.sub p10 (Nat.shiftLeft p11 283)) sA10 sB10
  let p12 := Nat.shiftRight p11 283
  let t11 := e1NatStepShift M_E14 (Nat.mul 12 M2_E14) 127830277575 114 (Nat.sub p11 (Nat.shiftLeft p12 283)) sA11 sB11
  let p13 := Nat.shiftRight p12 283
  let t12 := e1NatStepShift M_E14 (Nat.mul 13 M2_E14) 11620934325 114 (Nat.sub p12 (Nat.shiftLeft p13 283)) sA12 sB12
  let p14 := Nat.shiftRight p13 283
  let t13 := e1NatStepShift M_E14 (Nat.mul 14 M2_E14) 3873644775 112 (Nat.sub p13 (Nat.shiftLeft p14 283)) sA13 sB13
  let p15 := Nat.shiftRight p14 283
  let t14 := e1NatStepShift M_E14 (Nat.mul 15 M2_E14) 297972675 112 (Nat.sub p14 (Nat.shiftLeft p15 283)) sA14 sB14
  let pos := Nat.add (Nat.add t1.1 (Nat.add t3.1 (Nat.add t5.1 (Nat.add t7.1 (Nat.add t9.1 (Nat.add t11.1 t13.1))))))
                     (Nat.add t2.2 (Nat.add t4.2 (Nat.add t6.2 (Nat.add t8.2 (Nat.add t10.2 (Nat.add t12.2 t14.2))))))
  let neg := Nat.add (Nat.add t1.2 (Nat.add t3.2 (Nat.add t5.2 (Nat.add t7.2 (Nat.add t9.2 (Nat.add t11.2 t13.2))))))
                     (Nat.add t2.1 (Nat.add t4.1 (Nat.add t6.1 (Nat.add t8.1 (Nat.add t10.1 (Nat.add t12.1 t14.1))))))
  Int.sub (Int.ofNat pos) (Int.ofNat neg)

theorem unpack1IntE14Strict_eq (pAB sA1 sA2 sA3 sA4 sA5 sA6 sA7 sA8 sA9 sA10 sA11 sA12 sA13 sA14
    sB1 sB2 sB3 sB4 sB5 sB6 sB7 sB8 sB9 sB10 sB11 sB12 sB13 sB14 : Nat) :
    unpack1IntE14Strict pAB sA1 sA2 sA3 sA4 sA5 sA6 sA7 sA8 sA9 sA10 sA11 sA12 sA13 sA14
      sB1 sB2 sB3 sB4 sB5 sB6 sB7 sB8 sB9 sB10 sB11 sB12 sB13 sB14 =
    unpack1IntE14 pAB sA1 sA2 sA3 sA4 sA5 sA6 sA7 sA8 sA9 sA10 sA11 sA12 sA13 sA14
      sB1 sB2 sB3 sB4 sB5 sB6 sB7 sB8 sB9 sB10 sB11 sB12 sB13 sB14 := by
  unfold unpack1IntE14Strict unpack1IntE14
  simp only [e1NatStepShift_eq, div_BE14_eq, sub_shiftLeft_div_BE14]
  try rfl

def finishP10PackedStrict (ad tail eA eB : Nat) (ma0 mb0 : Iv)
    (pA pB : Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) : Option Iv :=
  match Nat.beq (Nat.add pA.1 pB.1) 0 with
  | false => none
  | true =>
    let ser := unpack1IntE10Strict (Nat.mul pA.2.1 pB.2.1)
      pA.2.2.1 pA.2.2.2.1 pA.2.2.2.2.1 pA.2.2.2.2.2.1 pA.2.2.2.2.2.2.1
      pA.2.2.2.2.2.2.2.1 pA.2.2.2.2.2.2.2.2.1 pA.2.2.2.2.2.2.2.2.2.1 pA.2.2.2.2.2.2.2.2.2.2.1 pA.2.2.2.2.2.2.2.2.2.2.2
      pB.2.2.1 pB.2.2.2.1 pB.2.2.2.2.1 pB.2.2.2.2.2.1 pB.2.2.2.2.2.2.1
      pB.2.2.2.2.2.2.2.1 pB.2.2.2.2.2.2.2.2.1 pB.2.2.2.2.2.2.2.2.2.1 pB.2.2.2.2.2.2.2.2.2.2.1 pB.2.2.2.2.2.2.2.2.2.2.2
    let totErr := Nat.add tail (Nat.add (Nat.mul 238 (Nat.add (Nat.add eA eB) 1)) 10)
    some (finishEnergy1IntStrict ad ma0 mb0 ser totErr)

theorem finishP10PackedStrict_eq (ad tail eA eB : Nat) (ma0 mb0 : Iv)
    (pA pB : Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) :
    finishP10PackedStrict ad tail eA eB ma0 mb0 pA pB = finishP10Packed ad tail eA eB ma0 mb0 pA pB := by
  rcases pA with ⟨bA, pvA, sA1, sA2, sA3, sA4, sA5, sA6, sA7, sA8, sA9, sA10⟩
  rcases pB with ⟨bB, pvB, sB1, sB2, sB3, sB4, sB5, sB6, sB7, sB8, sB9, sB10⟩
  unfold finishP10PackedStrict finishP10Packed
  dsimp only
  cases Nat.beq (Nat.add bA bB) 0 with
  | false => rfl
  | true => simp only [unpack1IntE10Strict_eq, finishEnergy1IntStrict_eq]

def finishP14PackedStrict (ad tail eA eB : Nat) (ma0 mb0 : Iv)
    (pA pB : Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) : Option Iv :=
  match Nat.beq (Nat.add pA.1 pB.1) 0 with
  | false => none
  | true =>
    let ser := unpack1IntE14Strict (Nat.mul pA.2.1 pB.2.1)
      pA.2.2.1 pA.2.2.2.1 pA.2.2.2.2.1 pA.2.2.2.2.2.1 pA.2.2.2.2.2.2.1 pA.2.2.2.2.2.2.2.1 pA.2.2.2.2.2.2.2.2.1
      pA.2.2.2.2.2.2.2.2.2.1 pA.2.2.2.2.2.2.2.2.2.2.1 pA.2.2.2.2.2.2.2.2.2.2.2.1 pA.2.2.2.2.2.2.2.2.2.2.2.2.1
      pA.2.2.2.2.2.2.2.2.2.2.2.2.2.1 pA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 pA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      pB.2.2.1 pB.2.2.2.1 pB.2.2.2.2.1 pB.2.2.2.2.2.1 pB.2.2.2.2.2.2.1 pB.2.2.2.2.2.2.2.1 pB.2.2.2.2.2.2.2.2.1
      pB.2.2.2.2.2.2.2.2.2.1 pB.2.2.2.2.2.2.2.2.2.2.1 pB.2.2.2.2.2.2.2.2.2.2.2.1 pB.2.2.2.2.2.2.2.2.2.2.2.2.1
      pB.2.2.2.2.2.2.2.2.2.2.2.2.2.1 pB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 pB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    let totErr := Nat.add tail (Nat.add (Nat.mul 2566 (Nat.add (Nat.add eA eB) 1)) 14)
    some (finishEnergy1IntStrict ad ma0 mb0 ser totErr)

theorem finishP14PackedStrict_eq (ad tail eA eB : Nat) (ma0 mb0 : Iv)
    (pA pB : Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) :
    finishP14PackedStrict ad tail eA eB ma0 mb0 pA pB = finishP14Packed ad tail eA eB ma0 mb0 pA pB := by
  rcases pA with ⟨bA, pvA, sA1, sA2, sA3, sA4, sA5, sA6, sA7, sA8, sA9, sA10, sA11, sA12, sA13, sA14⟩
  rcases pB with ⟨bB, pvB, sB1, sB2, sB3, sB4, sB5, sB6, sB7, sB8, sB9, sB10, sB11, sB12, sB13, sB14⟩
  unfold finishP14PackedStrict finishP14Packed
  dsimp only
  cases Nat.beq (Nat.add bA bB) 0 with
  | false => rfl
  | true => simp only [unpack1IntE14Strict_eq, finishEnergy1IntStrict_eq]

def evalM2LEnergy1IntP2Strict (ad a1 b1 tail : Nat) (negA : Bool) (ma0 ma1 ma2 mb0 mb1 mb2 : Iv) : Option Iv :=
  let wA := maxNat (ivWidthNat ma0) (maxNat (ivWidthNat ma1) (ivWidthNat ma2))
  let wB := maxNat (ivWidthNat mb0) (maxNat (ivWidthNat mb1) (ivWidthNat mb2))
  let eA := (Nat.add wA 5); 
  let eB := (Nat.add wB 5); 
  match Nat.ble (Nat.mul eA eB) S with
  | false => none
  | true =>
    let a2 := mulFloorSStrict a1 a1; let b2 := mulFloorSStrict b1 b1
    let _fp65 := (intToSN ma0.1); let sa0 := _fp65.1; let va0 := _fp65.2; let _fp66 := (mkScaledSNStrict ma1.1 a1 negA); let sa1 := _fp66.1; let va1 := _fp66.2; 
    let _fp67 := (mkScaledSNStrict ma2.1 a2 false); let sa2 := _fp67.1; let va2 := _fp67.2; 
    let _fp68 := (intToSN mb0.1); let sb0 := _fp68.1; let vb0 := _fp68.2; let _fp69 := (mkScaledSNStrict mb1.1 b1 (!negA)); let sb1 := _fp69.1; let vb1 := _fp69.2; 
    let _fp70 := (mkScaledSNStrict mb2.1 b2 false); let sb2 := _fp70.1; let vb2 := _fp70.2; 
    let ser := evalSeriesNatP2Strict (sa0, va0) (sa1, va1) (sa2, va2) (sb0, vb0) (sb1, vb1) (sb2, vb2)
    let totErr := Nat.add tail (Nat.add (Nat.mul 4 (Nat.add (Nat.add eA eB) 1)) 2)
    some (finishEnergy1IntStrict ad ma0 mb0 ser totErr)

theorem evalM2LEnergy1IntP2Strict_eq (ad a1 b1 tail : Nat) (negA : Bool) (ma0 ma1 ma2 mb0 mb1 mb2 : Iv) :
    evalM2LEnergy1IntP2Strict ad a1 b1 tail negA ma0 ma1 ma2 mb0 mb1 mb2 =
    evalM2LEnergy1IntP2 ad a1 b1 tail negA ma0 ma1 ma2 mb0 mb1 mb2 := by
  unfold evalM2LEnergy1IntP2Strict evalM2LEnergy1IntP2
  simp only [mulFloorSStrict_eq, mkScaledSNStrict_eq, evalSeriesNatP2Strict_eq, finishEnergy1IntStrict_eq]
  cases Nat.ble _ S <;> rfl

def evalM2LEnergy1IntP4Strict (ad a1 b1 tail : Nat) (negA : Bool)
    (ma0 ma1 ma2 ma3 ma4 mb0 mb1 mb2 mb3 mb4 : Iv) : Option Iv :=
  let wA := maxNat (ivWidthNat ma0) (maxNat (ivWidthNat ma1) (maxNat (ivWidthNat ma2) (maxNat (ivWidthNat ma3) (ivWidthNat ma4))))
  let wB := maxNat (ivWidthNat mb0) (maxNat (ivWidthNat mb1) (maxNat (ivWidthNat mb2) (maxNat (ivWidthNat mb3) (ivWidthNat mb4))))
  let eA := (Nat.add wA 9); 
  let eB := (Nat.add wB 9); 
  match Nat.ble (Nat.mul eA eB) S with
  | false => none
  | true =>
    let a2 := (mulFloorSStrict a1 a1); let a3 := (mulFloorSStrict a2 a1); let a4 := (mulFloorSStrict a3 a1); 
    let b2 := (mulFloorSStrict b1 b1); let b3 := (mulFloorSStrict b2 b1); let b4 := (mulFloorSStrict b3 b1); 
    let _fp71 := (intToSN ma0.1); let sa0 := _fp71.1; let va0 := _fp71.2; let _fp72 := (mkScaledSNStrict ma1.1 a1 negA); let sa1 := _fp72.1; let va1 := _fp72.2; 
    let _fp73 := (mkScaledSNStrict ma2.1 a2 false); let sa2 := _fp73.1; let va2 := _fp73.2; let _fp74 := (mkScaledSNStrict ma3.1 a3 negA); let sa3 := _fp74.1; let va3 := _fp74.2; 
    let _fp75 := (mkScaledSNStrict ma4.1 a4 false); let sa4 := _fp75.1; let va4 := _fp75.2; 
    let _fp76 := (intToSN mb0.1); let sb0 := _fp76.1; let vb0 := _fp76.2; let _fp77 := (mkScaledSNStrict mb1.1 b1 (!negA)); let sb1 := _fp77.1; let vb1 := _fp77.2; 
    let _fp78 := (mkScaledSNStrict mb2.1 b2 false); let sb2 := _fp78.1; let vb2 := _fp78.2; let _fp79 := (mkScaledSNStrict mb3.1 b3 (!negA)); let sb3 := _fp79.1; let vb3 := _fp79.2; 
    let _fp80 := (mkScaledSNStrict mb4.1 b4 false); let sb4 := _fp80.1; let vb4 := _fp80.2; 
    let ser := evalSeriesNatP4Strict (sa0, va0) (sa1, va1) (sa2, va2) (sa3, va3) (sa4, va4)
                                     (sb0, vb0) (sb1, vb1) (sb2, vb2) (sb3, vb3) (sb4, vb4)
    let totErr := Nat.add tail (Nat.add (Nat.mul 11 (Nat.add (Nat.add eA eB) 1)) 4)
    some (finishEnergy1IntStrict ad ma0 mb0 ser totErr)

theorem evalM2LEnergy1IntP4Strict_eq (ad a1 b1 tail : Nat) (negA : Bool)
    (ma0 ma1 ma2 ma3 ma4 mb0 mb1 mb2 mb3 mb4 : Iv) :
    evalM2LEnergy1IntP4Strict ad a1 b1 tail negA ma0 ma1 ma2 ma3 ma4 mb0 mb1 mb2 mb3 mb4 =
    evalM2LEnergy1IntP4 ad a1 b1 tail negA ma0 ma1 ma2 ma3 ma4 mb0 mb1 mb2 mb3 mb4 := by
  unfold evalM2LEnergy1IntP4Strict evalM2LEnergy1IntP4
  simp only [mulFloorSStrict_eq, mkScaledSNStrict_eq, evalSeriesNatP4Strict_eq, finishEnergy1IntStrict_eq]
  cases Nat.ble _ S <;> rfl

def evalM2LEnergy1IntP6Strict (ad a1 b1 tail : Nat) (negA : Bool)
    (ma0 ma1 ma2 ma3 ma4 ma5 ma6 mb0 mb1 mb2 mb3 mb4 mb5 mb6 : Iv) : Option Iv :=
  let wA := maxNat (ivWidthNat ma0) (maxNat (ivWidthNat ma1) (maxNat (ivWidthNat ma2) (maxNat (ivWidthNat ma3)
    (maxNat (ivWidthNat ma4) (maxNat (ivWidthNat ma5) (ivWidthNat ma6))))))
  let wB := maxNat (ivWidthNat mb0) (maxNat (ivWidthNat mb1) (maxNat (ivWidthNat mb2) (maxNat (ivWidthNat mb3)
    (maxNat (ivWidthNat mb4) (maxNat (ivWidthNat mb5) (ivWidthNat mb6))))))
  let eA := (Nat.add wA 13); 
  let eB := (Nat.add wB 13); 
  match Nat.ble (Nat.mul eA eB) S with
  | false => none
  | true =>
    let a2 := (mulFloorSStrict a1 a1); let a3 := (mulFloorSStrict a2 a1); 
    let a4 := (mulFloorSStrict a3 a1); let a5 := (mulFloorSStrict a4 a1); 
    let a6 := (mulFloorSStrict a5 a1); 
    let b2 := (mulFloorSStrict b1 b1); let b3 := (mulFloorSStrict b2 b1); 
    let b4 := (mulFloorSStrict b3 b1); let b5 := (mulFloorSStrict b4 b1); 
    let b6 := (mulFloorSStrict b5 b1); 
    let _fp81 := (intToSN ma0.1); let sa0 := _fp81.1; let va0 := _fp81.2; let _fp82 := (mkScaledSNStrict ma1.1 a1 negA); let sa1 := _fp82.1; let va1 := _fp82.2; 
    let _fp83 := (mkScaledSNStrict ma2.1 a2 false); let sa2 := _fp83.1; let va2 := _fp83.2; let _fp84 := (mkScaledSNStrict ma3.1 a3 negA); let sa3 := _fp84.1; let va3 := _fp84.2; 
    let _fp85 := (mkScaledSNStrict ma4.1 a4 false); let sa4 := _fp85.1; let va4 := _fp85.2; let _fp86 := (mkScaledSNStrict ma5.1 a5 negA); let sa5 := _fp86.1; let va5 := _fp86.2; 
    let _fp87 := (mkScaledSNStrict ma6.1 a6 false); let sa6 := _fp87.1; let va6 := _fp87.2; 
    let _fp88 := (intToSN mb0.1); let sb0 := _fp88.1; let vb0 := _fp88.2; let _fp89 := (mkScaledSNStrict mb1.1 b1 (!negA)); let sb1 := _fp89.1; let vb1 := _fp89.2; 
    let _fp90 := (mkScaledSNStrict mb2.1 b2 false); let sb2 := _fp90.1; let vb2 := _fp90.2; let _fp91 := (mkScaledSNStrict mb3.1 b3 (!negA)); let sb3 := _fp91.1; let vb3 := _fp91.2; 
    let _fp92 := (mkScaledSNStrict mb4.1 b4 false); let sb4 := _fp92.1; let vb4 := _fp92.2; let _fp93 := (mkScaledSNStrict mb5.1 b5 (!negA)); let sb5 := _fp93.1; let vb5 := _fp93.2; 
    let _fp94 := (mkScaledSNStrict mb6.1 b6 false); let sb6 := _fp94.1; let vb6 := _fp94.2; 
    let ser := evalSeriesNatP6Strict (sa0, va0) (sa1, va1) (sa2, va2) (sa3, va3) (sa4, va4) (sa5, va5) (sa6, va6)
                                     (sb0, vb0) (sb1, vb1) (sb2, vb2) (sb3, vb3) (sb4, vb4) (sb5, vb5) (sb6, vb6)
    let totErr := Nat.add tail (Nat.add (Nat.mul 28 (Nat.add (Nat.add eA eB) 1)) 6)
    some (finishEnergy1IntStrict ad ma0 mb0 ser totErr)

theorem evalM2LEnergy1IntP6Strict_eq (ad a1 b1 tail : Nat) (negA : Bool)
    (ma0 ma1 ma2 ma3 ma4 ma5 ma6 mb0 mb1 mb2 mb3 mb4 mb5 mb6 : Iv) :
    evalM2LEnergy1IntP6Strict ad a1 b1 tail negA ma0 ma1 ma2 ma3 ma4 ma5 ma6 mb0 mb1 mb2 mb3 mb4 mb5 mb6 =
    evalM2LEnergy1IntP6 ad a1 b1 tail negA ma0 ma1 ma2 ma3 ma4 ma5 ma6 mb0 mb1 mb2 mb3 mb4 mb5 mb6 := by
  unfold evalM2LEnergy1IntP6Strict evalM2LEnergy1IntP6
  simp only [mulFloorSStrict_eq, mkScaledSNStrict_eq, evalSeriesNatP6Strict_eq, finishEnergy1IntStrict_eq]
  cases Nat.ble _ S <;> rfl

def evalM2LEnergy1IntP10Strict (ad a1 b1 tail : Nat) (negA : Bool)
    (ma0 ma1 ma2 ma3 ma4 ma5 ma6 ma7 ma8 ma9 ma10
     mb0 mb1 mb2 mb3 mb4 mb5 mb6 mb7 mb8 mb9 mb10 : Iv) : Option Iv :=
  let wA := maxNat (ivWidthNat ma0) (maxNat (ivWidthNat ma1) (maxNat (ivWidthNat ma2) (maxNat (ivWidthNat ma3)
    (maxNat (ivWidthNat ma4) (maxNat (ivWidthNat ma5) (maxNat (ivWidthNat ma6) (maxNat (ivWidthNat ma7)
    (maxNat (ivWidthNat ma8) (maxNat (ivWidthNat ma9) (ivWidthNat ma10))))))))))
  let wB := maxNat (ivWidthNat mb0) (maxNat (ivWidthNat mb1) (maxNat (ivWidthNat mb2) (maxNat (ivWidthNat mb3)
    (maxNat (ivWidthNat mb4) (maxNat (ivWidthNat mb5) (maxNat (ivWidthNat mb6) (maxNat (ivWidthNat mb7)
    (maxNat (ivWidthNat mb8) (maxNat (ivWidthNat mb9) (ivWidthNat mb10))))))))))
  let eA := (Nat.add wA 21); 
  let eB := (Nat.add wB 21); 
  match Nat.ble (Nat.mul eA eB) S with
  | false => none
  | true =>
    let a2 := (mulFloorSStrict a1 a1); let a3 := (mulFloorSStrict a2 a1); 
    let a4 := (mulFloorSStrict a3 a1); let a5 := (mulFloorSStrict a4 a1); 
    let a6 := (mulFloorSStrict a5 a1); let a7 := (mulFloorSStrict a6 a1); 
    let a8 := (mulFloorSStrict a7 a1); let a9 := (mulFloorSStrict a8 a1); 
    let a10 := (mulFloorSStrict a9 a1); 
    let b2 := (mulFloorSStrict b1 b1); let b3 := (mulFloorSStrict b2 b1); 
    let b4 := (mulFloorSStrict b3 b1); let b5 := (mulFloorSStrict b4 b1); 
    let b6 := (mulFloorSStrict b5 b1); let b7 := (mulFloorSStrict b6 b1); 
    let b8 := (mulFloorSStrict b7 b1); let b9 := (mulFloorSStrict b8 b1); 
    let b10 := (mulFloorSStrict b9 b1); 
    finishP10PackedStrict ad tail eA eB ma0 mb0
      (pack1NatE10Strict a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 negA
        ma0.1 ma1.1 ma2.1 ma3.1 ma4.1 ma5.1 ma6.1 ma7.1 ma8.1 ma9.1 ma10.1)
      (pack1NatE10Strict b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 (!negA)
        mb0.1 mb1.1 mb2.1 mb3.1 mb4.1 mb5.1 mb6.1 mb7.1 mb8.1 mb9.1 mb10.1)

theorem evalM2LEnergy1IntP10Strict_eq (ad a1 b1 tail : Nat) (negA : Bool)
    (ma0 ma1 ma2 ma3 ma4 ma5 ma6 ma7 ma8 ma9 ma10
     mb0 mb1 mb2 mb3 mb4 mb5 mb6 mb7 mb8 mb9 mb10 : Iv) :
    evalM2LEnergy1IntP10Strict ad a1 b1 tail negA
      ma0 ma1 ma2 ma3 ma4 ma5 ma6 ma7 ma8 ma9 ma10
      mb0 mb1 mb2 mb3 mb4 mb5 mb6 mb7 mb8 mb9 mb10 =
    evalM2LEnergy1IntP10 ad a1 b1 tail negA
      ma0 ma1 ma2 ma3 ma4 ma5 ma6 ma7 ma8 ma9 ma10
      mb0 mb1 mb2 mb3 mb4 mb5 mb6 mb7 mb8 mb9 mb10 := by
  unfold evalM2LEnergy1IntP10Strict evalM2LEnergy1IntP10
  simp only [mulFloorSStrict_eq, finishP10PackedStrict_eq, pack1NatE10Strict_eq]
  cases Nat.ble _ S <;> rfl

def evalM2LEnergy1IntP14Strict (ad a1 b1 tail : Nat) (negA : Bool)
    (ma0 ma1 ma2 ma3 ma4 ma5 ma6 ma7 ma8 ma9 ma10 ma11 ma12 ma13 ma14
     mb0 mb1 mb2 mb3 mb4 mb5 mb6 mb7 mb8 mb9 mb10 mb11 mb12 mb13 mb14 : Iv) : Option Iv :=
  let wA := maxNat (ivWidthNat ma0) (maxNat (ivWidthNat ma1) (maxNat (ivWidthNat ma2) (maxNat (ivWidthNat ma3)
    (maxNat (ivWidthNat ma4) (maxNat (ivWidthNat ma5) (maxNat (ivWidthNat ma6) (maxNat (ivWidthNat ma7)
    (maxNat (ivWidthNat ma8) (maxNat (ivWidthNat ma9) (maxNat (ivWidthNat ma10) (maxNat (ivWidthNat ma11)
    (maxNat (ivWidthNat ma12) (maxNat (ivWidthNat ma13) (ivWidthNat ma14))))))))))))))
  let wB := maxNat (ivWidthNat mb0) (maxNat (ivWidthNat mb1) (maxNat (ivWidthNat mb2) (maxNat (ivWidthNat mb3)
    (maxNat (ivWidthNat mb4) (maxNat (ivWidthNat mb5) (maxNat (ivWidthNat mb6) (maxNat (ivWidthNat mb7)
    (maxNat (ivWidthNat mb8) (maxNat (ivWidthNat mb9) (maxNat (ivWidthNat mb10) (maxNat (ivWidthNat mb11)
    (maxNat (ivWidthNat mb12) (maxNat (ivWidthNat mb13) (ivWidthNat mb14))))))))))))))
  let eA := (Nat.add wA 29); 
  let eB := (Nat.add wB 29); 
  match Nat.ble (Nat.mul eA eB) S with
  | false => none
  | true =>
    let a2 := (mulFloorSStrict a1 a1); let a3 := (mulFloorSStrict a2 a1); 
    let a4 := (mulFloorSStrict a3 a1); let a5 := (mulFloorSStrict a4 a1); 
    let a6 := (mulFloorSStrict a5 a1); let a7 := (mulFloorSStrict a6 a1); 
    let a8 := (mulFloorSStrict a7 a1); let a9 := (mulFloorSStrict a8 a1); 
    let a10 := (mulFloorSStrict a9 a1); let a11 := (mulFloorSStrict a10 a1); 
    let a12 := (mulFloorSStrict a11 a1); let a13 := (mulFloorSStrict a12 a1); 
    let a14 := (mulFloorSStrict a13 a1); 
    let b2 := (mulFloorSStrict b1 b1); let b3 := (mulFloorSStrict b2 b1); 
    let b4 := (mulFloorSStrict b3 b1); let b5 := (mulFloorSStrict b4 b1); 
    let b6 := (mulFloorSStrict b5 b1); let b7 := (mulFloorSStrict b6 b1); 
    let b8 := (mulFloorSStrict b7 b1); let b9 := (mulFloorSStrict b8 b1); 
    let b10 := (mulFloorSStrict b9 b1); let b11 := (mulFloorSStrict b10 b1); 
    let b12 := (mulFloorSStrict b11 b1); let b13 := (mulFloorSStrict b12 b1); 
    let b14 := (mulFloorSStrict b13 b1); 
    finishP14PackedStrict ad tail eA eB ma0 mb0
      (pack1NatE14Strict a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 negA
        ma0.1 ma1.1 ma2.1 ma3.1 ma4.1 ma5.1 ma6.1 ma7.1 ma8.1 ma9.1 ma10.1 ma11.1 ma12.1 ma13.1 ma14.1)
      (pack1NatE14Strict b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 (!negA)
        mb0.1 mb1.1 mb2.1 mb3.1 mb4.1 mb5.1 mb6.1 mb7.1 mb8.1 mb9.1 mb10.1 mb11.1 mb12.1 mb13.1 mb14.1)

theorem evalM2LEnergy1IntP14Strict_eq (ad a1 b1 tail : Nat) (negA : Bool)
    (ma0 ma1 ma2 ma3 ma4 ma5 ma6 ma7 ma8 ma9 ma10 ma11 ma12 ma13 ma14
     mb0 mb1 mb2 mb3 mb4 mb5 mb6 mb7 mb8 mb9 mb10 mb11 mb12 mb13 mb14 : Iv) :
    evalM2LEnergy1IntP14Strict ad a1 b1 tail negA
      ma0 ma1 ma2 ma3 ma4 ma5 ma6 ma7 ma8 ma9 ma10 ma11 ma12 ma13 ma14
      mb0 mb1 mb2 mb3 mb4 mb5 mb6 mb7 mb8 mb9 mb10 mb11 mb12 mb13 mb14 =
    evalM2LEnergy1IntP14 ad a1 b1 tail negA
      ma0 ma1 ma2 ma3 ma4 ma5 ma6 ma7 ma8 ma9 ma10 ma11 ma12 ma13 ma14
      mb0 mb1 mb2 mb3 mb4 mb5 mb6 mb7 mb8 mb9 mb10 mb11 mb12 mb13 mb14 := by
  unfold evalM2LEnergy1IntP14Strict evalM2LEnergy1IntP14
  simp only [mulFloorSStrict_eq, finishP14PackedStrict_eq, pack1NatE14Strict_eq]
  cases Nat.ble _ S <;> rfl

def step3Stage14Strict (A B : NodeData) (ad hs a1 b1 t14 : Nat) (negA : Bool)
    (ma0 ma1 ma2 ma3 ma4 ma5 ma6 ma7 ma8 ma9 ma10 ma11 ma12 ma13 ma14
     mb0 mb1 mb2 mb3 mb4 mb5 mb6 mb7 mb8 mb9 mb10 mb11 mb12 mb13 mb14 : Iv) : Option Iv :=
  
  match Nat.ble t14 E_M2_THR with
  | true => evalM2LEnergy1IntP14Strict ad a1 b1 t14 negA
      ma0 ma1 ma2 ma3 ma4 ma5 ma6 ma7 ma8 ma9 ma10 ma11 ma12 ma13 ma14
      mb0 mb1 mb2 mb3 mb4 mb5 mb6 mb7 mb8 mb9 mb10 mb11 mb12 mb13 mb14
  | false =>
    match Nat.ble ad (Nat.mul 4 hs) with
    | true => none
    | false =>
      match evalM2LEnergy1IntP14Strict ad a1 b1 t14 negA
          ma0 ma1 ma2 ma3 ma4 ma5 ma6 ma7 ma8 ma9 ma10 ma11 ma12 ma13 ma14
          mb0 mb1 mb2 mb3 mb4 mb5 mb6 mb7 mb8 mb9 mb10 mb11 mb12 mb13 mb14 with
      | some r => some r
      | none => some (evalM2LEnergy A B)

theorem step3Stage14Strict_eq (A B : NodeData) (ad hs a1 b1 t14 : Nat) (negA : Bool)
    (ma0 ma1 ma2 ma3 ma4 ma5 ma6 ma7 ma8 ma9 ma10 ma11 ma12 ma13 ma14
     mb0 mb1 mb2 mb3 mb4 mb5 mb6 mb7 mb8 mb9 mb10 mb11 mb12 mb13 mb14 : Iv) :
    step3Stage14Strict A B ad hs a1 b1 t14 negA
      ma0 ma1 ma2 ma3 ma4 ma5 ma6 ma7 ma8 ma9 ma10 ma11 ma12 ma13 ma14
      mb0 mb1 mb2 mb3 mb4 mb5 mb6 mb7 mb8 mb9 mb10 mb11 mb12 mb13 mb14 =
    step3Stage14 A B ad hs a1 b1 t14 negA
      ma0 ma1 ma2 ma3 ma4 ma5 ma6 ma7 ma8 ma9 ma10 ma11 ma12 ma13 ma14
      mb0 mb1 mb2 mb3 mb4 mb5 mb6 mb7 mb8 mb9 mb10 mb11 mb12 mb13 mb14 := by
  unfold step3Stage14Strict step3Stage14
  simp only [evalM2LEnergy1IntP14Strict_eq]
  cases Nat.ble t14 E_M2_THR with
  | true => rfl
  | false =>
    cases Nat.ble ad (Nat.mul 4 hs) with
    | true => rfl
    | false => cases evalM2LEnergy1IntP14 ad a1 b1 t14 negA ma0 ma1 ma2 ma3 ma4 ma5 ma6 ma7 ma8 ma9 ma10 ma11 ma12 ma13 ma14 mb0 mb1 mb2 mb3 mb4 mb5 mb6 mb7 mb8 mb9 mb10 mb11 mb12 mb13 mb14 <;> rfl

@[inline] def tailLeThr (vr den : Nat) : Bool :=
  match Nat.beq den 0 with
  | true => true
  | false => Nat.ble (Nat.mul S vr) (Nat.mul E_M2_THR den)

theorem energyTailLe_eq (v rp rhoHi P : Nat) :
    tailLeThr (mulCeilSStrict v rp) (Nat.mul (Nat.add P 1) (Nat.sub S rhoHi)) =
    Nat.ble (energyTailFromVar v rp rhoHi P) E_M2_THR := by
  unfold tailLeThr energyTailFromVar
  rw [mulCeilSStrict_eq, ble_ceilDiv_eq]
  rfl

def step3Stage10Strict (A B : NodeData) (ad hs rhoHi a1 b1 v4 rp4 rp7 : Nat) (negA : Bool)
    (ma0 ma1 ma2 ma3 ma4 ma5 ma6 ma7 ma8 ma9 ma10 ma11 ma12 ma13 ma14
     mb0 mb1 mb2 mb3 mb4 mb5 mb6 mb7 mb8 mb9 mb10 mb11 mb12 mb13 mb14 : Iv) : Option Iv :=
  let vr := mulCeilSStrict v4 rp7
  let den := Nat.mul 11 (Nat.sub S rhoHi)
  match tailLeThr vr den with
  | true =>
    let t10 := Nat.div (Nat.add (Nat.mul S vr) (Nat.sub den 1)) den
    evalM2LEnergy1IntP10Strict ad a1 b1 t10 negA
      ma0 ma1 ma2 ma3 ma4 ma5 ma6 ma7 ma8 ma9 ma10
      mb0 mb1 mb2 mb3 mb4 mb5 mb6 mb7 mb8 mb9 mb10
  | false =>
    step3Stage14Strict A B ad hs a1 b1 (energyTailFromVarStrict v4 (mulCeilSStrict rp7 rp4) rhoHi 14) negA
      ma0 ma1 ma2 ma3 ma4 ma5 ma6 ma7 ma8 ma9 ma10 ma11 ma12 ma13 ma14
      mb0 mb1 mb2 mb3 mb4 mb5 mb6 mb7 mb8 mb9 mb10 mb11 mb12 mb13 mb14

theorem step3Stage10Strict_eq (A B : NodeData) (ad hs rhoHi a1 b1 v4 rp4 rp7 : Nat) (negA : Bool)
    (ma0 ma1 ma2 ma3 ma4 ma5 ma6 ma7 ma8 ma9 ma10 ma11 ma12 ma13 ma14
     mb0 mb1 mb2 mb3 mb4 mb5 mb6 mb7 mb8 mb9 mb10 mb11 mb12 mb13 mb14 : Iv) :
    step3Stage10Strict A B ad hs rhoHi a1 b1 v4 rp4 rp7 negA
      ma0 ma1 ma2 ma3 ma4 ma5 ma6 ma7 ma8 ma9 ma10 ma11 ma12 ma13 ma14
      mb0 mb1 mb2 mb3 mb4 mb5 mb6 mb7 mb8 mb9 mb10 mb11 mb12 mb13 mb14 =
    step3Stage10 A B ad hs rhoHi a1 b1 v4 rp4 rp7 negA
      ma0 ma1 ma2 ma3 ma4 ma5 ma6 ma7 ma8 ma9 ma10 ma11 ma12 ma13 ma14
      mb0 mb1 mb2 mb3 mb4 mb5 mb6 mb7 mb8 mb9 mb10 mb11 mb12 mb13 mb14 := by
  unfold step3Stage10Strict step3Stage10
  dsimp only
  have hle : tailLeThr (mulCeilSStrict v4 rp7) (Nat.mul 11 (Nat.sub S rhoHi)) =
      Nat.ble (energyTailFromVar v4 rp7 rhoHi 10) E_M2_THR := energyTailLe_eq v4 rp7 rhoHi 10
  rw [hle]
  cases Nat.ble (energyTailFromVar v4 rp7 rhoHi 10) E_M2_THR with
  | true =>
    simp only [evalM2LEnergy1IntP10Strict_eq, mulCeilSStrict_eq]; rfl
  | false =>
    simp only [step3Stage14Strict_eq, energyTailFromVarStrict_eq, mulCeilSStrict_eq]

def step3Stage6Strict (A B : NodeData) (ad hs rhoHi a1 b1 v4 rp2 rp3 : Nat) (negA : Bool)
    (ma0 ma1 ma2 ma3 ma4 ma5 ma6 ma7 ma8 ma9 ma10 ma11 ma12 ma13 ma14
     mb0 mb1 mb2 mb3 mb4 mb5 mb6 mb7 mb8 mb9 mb10 mb11 mb12 mb13 mb14 : Iv) : Option Iv :=
  let vr := mulCeilSStrict v4 rp3
  let den := Nat.mul 7 (Nat.sub S rhoHi)
  match tailLeThr vr den with
  | true =>
    let t6 := Nat.div (Nat.add (Nat.mul S vr) (Nat.sub den 1)) den
    evalM2LEnergy1IntP6Strict ad a1 b1 t6 negA ma0 ma1 ma2 ma3 ma4 ma5 ma6 mb0 mb1 mb2 mb3 mb4 mb5 mb6
  | false =>
    let rp4 := mulCeilSStrict rp2 rp2
    let rp7 := mulCeilSStrict rp4 rp3
    step3Stage10Strict A B ad hs rhoHi a1 b1 v4 rp4 rp7 negA
      ma0 ma1 ma2 ma3 ma4 ma5 ma6 ma7 ma8 ma9 ma10 ma11 ma12 ma13 ma14
      mb0 mb1 mb2 mb3 mb4 mb5 mb6 mb7 mb8 mb9 mb10 mb11 mb12 mb13 mb14

theorem step3Stage6Strict_eq (A B : NodeData) (ad hs rhoHi a1 b1 v4 rp2 rp3 : Nat) (negA : Bool)
    (ma0 ma1 ma2 ma3 ma4 ma5 ma6 ma7 ma8 ma9 ma10 ma11 ma12 ma13 ma14
     mb0 mb1 mb2 mb3 mb4 mb5 mb6 mb7 mb8 mb9 mb10 mb11 mb12 mb13 mb14 : Iv) :
    step3Stage6Strict A B ad hs rhoHi a1 b1 v4 rp2 rp3 negA
      ma0 ma1 ma2 ma3 ma4 ma5 ma6 ma7 ma8 ma9 ma10 ma11 ma12 ma13 ma14
      mb0 mb1 mb2 mb3 mb4 mb5 mb6 mb7 mb8 mb9 mb10 mb11 mb12 mb13 mb14 =
    step3Stage6 A B ad hs rhoHi a1 b1 v4 rp2 rp3 negA
      ma0 ma1 ma2 ma3 ma4 ma5 ma6 ma7 ma8 ma9 ma10 ma11 ma12 ma13 ma14
      mb0 mb1 mb2 mb3 mb4 mb5 mb6 mb7 mb8 mb9 mb10 mb11 mb12 mb13 mb14 := by
  unfold step3Stage6Strict step3Stage6
  dsimp only
  have hle : tailLeThr (mulCeilSStrict v4 rp3) (Nat.mul 7 (Nat.sub S rhoHi)) =
      Nat.ble (energyTailFromVar v4 rp3 rhoHi 6) E_M2_THR := energyTailLe_eq v4 rp3 rhoHi 6
  rw [hle]
  cases Nat.ble (energyTailFromVar v4 rp3 rhoHi 6) E_M2_THR with
  | true =>
    simp only [evalM2LEnergy1IntP6Strict_eq, mulCeilSStrict_eq]; rfl
  | false =>
    simp only [step3Stage10Strict_eq, mulCeilSStrict_eq]

def step3Stage4Strict (A B : NodeData) (ad hs rhoHi a1 b1 v4 : Nat) (negA : Bool)
    (ma0 ma1 ma2 ma3 ma4 ma5 ma6 ma7 ma8 ma9 ma10 ma11 ma12 ma13 ma14
     mb0 mb1 mb2 mb3 mb4 mb5 mb6 mb7 mb8 mb9 mb10 mb11 mb12 mb13 mb14 : Iv) : Option Iv :=
  let vr := mulCeilSStrict v4 rhoHi
  let den := Nat.mul 5 (Nat.sub S rhoHi)
  match tailLeThr vr den with
  | true =>
    let t4 := Nat.div (Nat.add (Nat.mul S vr) (Nat.sub den 1)) den
    evalM2LEnergy1IntP4Strict ad a1 b1 t4 negA ma0 ma1 ma2 ma3 ma4 mb0 mb1 mb2 mb3 mb4
  | false =>
    let rp2 := mulCeilSStrict rhoHi rhoHi
    let rp3 := mulCeilSStrict rp2 rhoHi
    step3Stage6Strict A B ad hs rhoHi a1 b1 v4 rp2 rp3 negA
      ma0 ma1 ma2 ma3 ma4 ma5 ma6 ma7 ma8 ma9 ma10 ma11 ma12 ma13 ma14
      mb0 mb1 mb2 mb3 mb4 mb5 mb6 mb7 mb8 mb9 mb10 mb11 mb12 mb13 mb14

theorem step3Stage4Strict_eq (A B : NodeData) (ad hs rhoHi a1 b1 v4 : Nat) (negA : Bool)
    (ma0 ma1 ma2 ma3 ma4 ma5 ma6 ma7 ma8 ma9 ma10 ma11 ma12 ma13 ma14
     mb0 mb1 mb2 mb3 mb4 mb5 mb6 mb7 mb8 mb9 mb10 mb11 mb12 mb13 mb14 : Iv) :
    step3Stage4Strict A B ad hs rhoHi a1 b1 v4 negA
      ma0 ma1 ma2 ma3 ma4 ma5 ma6 ma7 ma8 ma9 ma10 ma11 ma12 ma13 ma14
      mb0 mb1 mb2 mb3 mb4 mb5 mb6 mb7 mb8 mb9 mb10 mb11 mb12 mb13 mb14 =
    step3Stage4 A B ad hs rhoHi a1 b1 v4 negA
      ma0 ma1 ma2 ma3 ma4 ma5 ma6 ma7 ma8 ma9 ma10 ma11 ma12 ma13 ma14
      mb0 mb1 mb2 mb3 mb4 mb5 mb6 mb7 mb8 mb9 mb10 mb11 mb12 mb13 mb14 := by
  unfold step3Stage4Strict step3Stage4
  dsimp only
  have hle : tailLeThr (mulCeilSStrict v4 rhoHi) (Nat.mul 5 (Nat.sub S rhoHi)) =
      Nat.ble (energyTailFromVar v4 rhoHi rhoHi 4) E_M2_THR := energyTailLe_eq v4 rhoHi rhoHi 4
  rw [hle]
  cases Nat.ble (energyTailFromVar v4 rhoHi rhoHi 4) E_M2_THR with
  | true =>
    simp only [evalM2LEnergy1IntP4Strict_eq, mulCeilSStrict_eq]; rfl
  | false =>
    simp only [step3Stage6Strict_eq, mulCeilSStrict_eq]

def step3Stage2Strict (A B : NodeData) (ad hs rhoHi a1 b1 a2H b2H abH : Nat) (negA : Bool)
    (ma0 ma1 ma2 ma3 ma4 ma5 ma6 ma7 ma8 ma9 ma10 ma11 ma12 ma13 ma14
     mb0 mb1 mb2 mb3 mb4 mb5 mb6 mb7 mb8 mb9 mb10 mb11 mb12 mb13 mb14 : Iv) : Option Iv :=
  let mA0 := ivAbsHiNat ma0; let mA1 := ivAbsHiNat ma1; let mA2 := ivAbsHiNat ma2
  let mB0 := ivAbsHiNat mb0; let mB1 := ivAbsHiNat mb1; let mB2 := ivAbsHiNat mb2
  let v2 := Nat.add (mulCeilSStrict a2H (mulCeilSStrict mA2 mB0))
            (Nat.add (Nat.mul 2 (mulCeilSStrict abH (mulCeilSStrict mA1 mB1)))
                     (mulCeilSStrict b2H (mulCeilSStrict mA0 mB2)))
  let vr := mulCeilSStrict v2 rhoHi
  let den := Nat.mul 3 (Nat.sub S rhoHi)
  match tailLeThr vr den with
  | true =>
    let t2 := Nat.div (Nat.add (Nat.mul S vr) (Nat.sub den 1)) den
    evalM2LEnergy1IntP2Strict ad a1 b1 t2 negA ma0 ma1 ma2 mb0 mb1 mb2
  | false =>
    let mA3 := ivAbsHiNat ma3; let mA4 := ivAbsHiNat ma4
    let mB3 := ivAbsHiNat mb3; let mB4 := ivAbsHiNat mb4
    let a4H := mulCeilSStrict a2H a2H; let b4H := mulCeilSStrict b2H b2H
    let a3bH := mulCeilSStrict a2H abH; let a2b2H := mulCeilSStrict a2H b2H; let ab3H := mulCeilSStrict abH b2H
    let v4 := Nat.add (mulCeilSStrict a4H (mulCeilSStrict mA4 mB0))
              (Nat.add (Nat.mul 4 (mulCeilSStrict a3bH (mulCeilSStrict mA3 mB1)))
              (Nat.add (Nat.mul 6 (mulCeilSStrict a2b2H (mulCeilSStrict mA2 mB2)))
              (Nat.add (Nat.mul 4 (mulCeilSStrict ab3H (mulCeilSStrict mA1 mB3)))
                       (mulCeilSStrict b4H (mulCeilSStrict mA0 mB4)))))
    step3Stage4Strict A B ad hs rhoHi a1 b1 v4 negA
      ma0 ma1 ma2 ma3 ma4 ma5 ma6 ma7 ma8 ma9 ma10 ma11 ma12 ma13 ma14
      mb0 mb1 mb2 mb3 mb4 mb5 mb6 mb7 mb8 mb9 mb10 mb11 mb12 mb13 mb14

theorem step3Stage2Strict_eq (A B : NodeData) (ad hs rhoHi a1 b1 a2H b2H abH : Nat) (negA : Bool)
    (ma0 ma1 ma2 ma3 ma4 ma5 ma6 ma7 ma8 ma9 ma10 ma11 ma12 ma13 ma14
     mb0 mb1 mb2 mb3 mb4 mb5 mb6 mb7 mb8 mb9 mb10 mb11 mb12 mb13 mb14 : Iv) :
    step3Stage2Strict A B ad hs rhoHi a1 b1 a2H b2H abH negA
      ma0 ma1 ma2 ma3 ma4 ma5 ma6 ma7 ma8 ma9 ma10 ma11 ma12 ma13 ma14
      mb0 mb1 mb2 mb3 mb4 mb5 mb6 mb7 mb8 mb9 mb10 mb11 mb12 mb13 mb14 =
    step3Stage2 A B ad hs rhoHi a1 b1 a2H b2H abH negA
      ma0 ma1 ma2 ma3 ma4 ma5 ma6 ma7 ma8 ma9 ma10 ma11 ma12 ma13 ma14
      mb0 mb1 mb2 mb3 mb4 mb5 mb6 mb7 mb8 mb9 mb10 mb11 mb12 mb13 mb14 := by
  unfold step3Stage2Strict step3Stage2
  dsimp only
  have hle : tailLeThr
      (mulCeilSStrict
        (Nat.add (mulCeilSStrict a2H (mulCeilSStrict (ivAbsHiNat ma2) (ivAbsHiNat mb0)))
          (Nat.add (Nat.mul 2 (mulCeilSStrict abH (mulCeilSStrict (ivAbsHiNat ma1) (ivAbsHiNat mb1))))
            (mulCeilSStrict b2H (mulCeilSStrict (ivAbsHiNat ma0) (ivAbsHiNat mb2))))) rhoHi)
      (Nat.mul 3 (Nat.sub S rhoHi)) =
      Nat.ble (energyTailFromVar
        (Nat.add (mulCeilS a2H (mulCeilS (ivAbsHiNat ma2) (ivAbsHiNat mb0)))
          (Nat.add (Nat.mul 2 (mulCeilS abH (mulCeilS (ivAbsHiNat ma1) (ivAbsHiNat mb1))))
            (mulCeilS b2H (mulCeilS (ivAbsHiNat ma0) (ivAbsHiNat mb2))))) rhoHi rhoHi 2) E_M2_THR := by
    rw [energyTailLe_eq]; simp only [mulCeilSStrict_eq]
  rw [hle]
  cases Nat.ble (energyTailFromVar _ rhoHi rhoHi 2) E_M2_THR with
  | true =>
    simp only [evalM2LEnergy1IntP2Strict_eq, mulCeilSStrict_eq]; rfl
  | false =>
    simp only [step3Stage4Strict_eq, mulCeilSStrict_eq]

end Trace86.Fmm

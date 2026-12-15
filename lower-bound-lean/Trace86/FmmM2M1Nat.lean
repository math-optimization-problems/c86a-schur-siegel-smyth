module

public import Trace86.FmmEnergyStep3

@[expose] public section

namespace Trace86.Fmm

open AuxCore

def S2_M2M : Nat := Nat.mul 2 S

def ivMidRad (x : Iv) : Bool × Nat × Nat :=
  match x.1, x.2 with
  | Int.ofNat a, Int.ofNat b =>
    let w := Nat.sub b a
    (false, Nat.add a (Nat.div w 2), Nat.div (Nat.add w 1) 2)
  | Int.negSucc a, Int.negSucc b =>
    let w := Nat.sub a b
    (true, Nat.add (Nat.add b 1) (Nat.div w 2), Nat.div (Nat.add w 1) 2)
  | Int.negSucc a, Int.ofNat b =>
    let a1 := Nat.add a 1
    let w := Nat.add a1 b
    let half := Nat.div w 2
    let rad := Nat.div (Nat.add w 1) 2
    match Nat.ble a1 half with
    | true => (false, Nat.sub half a1, rad)
    | false => (true, Nat.sub a1 half, rad)
  | Int.ofNat _, Int.negSucc _ => (false, 0, 0)

def biasPurePowM2M (w a : Nat) (neg : Bool) : Nat × Nat :=
  let mag := Nat.mul w a
  match neg with
  | false => (Nat.sub mag M_E14, Nat.add M_E14 mag)
  | true => (Nat.sub mag M_E14, Nat.sub M_E14 mag)

def biasMidScaledM2M (w s : Nat) (mr : Bool × Nat × Nat) : Nat × Nat :=
  let mag := Nat.mul w (Nat.div (Nat.mul mr.2.1 s) S)
  match mr.1 with
  | false => (Nat.sub mag M_E14, Nat.add M_E14 mag)
  | true => (Nat.sub mag M_E14, Nat.sub M_E14 mag)

def biasMid0M2M (w : Nat) (mr : Bool × Nat × Nat) : Nat × Nat :=
  let mag := Nat.mul w mr.2.1
  match mr.1 with
  | false => (Nat.sub mag M_E14, Nat.add M_E14 mag)
  | true => (Nat.sub mag M_E14, Nat.sub M_E14 mag)

def m2m1Step (M2k Dk w sA sB err : Nat) : Iv :=
  let pos := Nat.add w M2k
  let neg := Nat.mul M_E14 (Nat.add sA sB)
  match Nat.ble neg pos with
  | true =>
    let q := Nat.div (Nat.sub pos neg) Dk
    (Int.sub (Int.ofNat q) (Int.ofNat err), Int.ofNat (Nat.add q err))
  | false =>
    let q := Nat.div (Nat.sub neg pos) Dk
    (Int.negOfNat (Nat.add q err), Int.sub (Int.ofNat err) (Int.ofNat q))

def packPurePowM2M14 (d1 : Nat) (neg : Bool) :
    Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat :=
  let a2 := mulFloorS d1 d1; let a3 := mulFloorS a2 d1; let a4 := mulFloorS a3 d1
  let a5 := mulFloorS a4 d1; let a6 := mulFloorS a5 d1; let a7 := mulFloorS a6 d1
  let a8 := mulFloorS a7 d1; let a9 := mulFloorS a8 d1; let a10 := mulFloorS a9 d1
  let a11 := mulFloorS a10 d1; let a12 := mulFloorS a11 d1; let a13 := mulFloorS a12 d1
  let a14 := mulFloorS a13 d1
  let q0 := biasPurePowM2M 87178291200 S false
  let q1 := biasPurePowM2M 87178291200 d1 neg
  let q2 := biasPurePowM2M 43589145600 a2 false
  let q3 := biasPurePowM2M 14529715200 a3 neg
  let q4 := biasPurePowM2M 3632428800 a4 false
  let q5 := biasPurePowM2M 726485760 a5 neg
  let q6 := biasPurePowM2M 121080960 a6 false
  let q7 := biasPurePowM2M 17297280 a7 neg
  let q8 := biasPurePowM2M 2162160 a8 false
  let q9 := biasPurePowM2M 240240 a9 neg
  let q10 := biasPurePowM2M 24024 a10 false
  let q11 := biasPurePowM2M 2184 a11 neg
  let q12 := biasPurePowM2M 182 a12 false
  let q13 := biasPurePowM2M 14 a13 neg
  let q14 := biasPurePowM2M 1 a14 false
  let bad := Nat.add q0.1 (Nat.add q1.1 (Nat.add q2.1 (Nat.add q3.1 (Nat.add q4.1
    (Nat.add q5.1 (Nat.add q6.1 (Nat.add q7.1 (Nat.add q8.1 (Nat.add q9.1
    (Nat.add q10.1 (Nat.add q11.1 (Nat.add q12.1 (Nat.add q13.1 q14.1)))))))))))))
  let p := Nat.add q0.2 (Nat.mul B_E14 (Nat.add q1.2 (Nat.mul B_E14 (Nat.add q2.2
    (Nat.mul B_E14 (Nat.add q3.2 (Nat.mul B_E14 (Nat.add q4.2 (Nat.mul B_E14 (Nat.add q5.2
    (Nat.mul B_E14 (Nat.add q6.2 (Nat.mul B_E14 (Nat.add q7.2 (Nat.mul B_E14 (Nat.add q8.2
    (Nat.mul B_E14 (Nat.add q9.2 (Nat.mul B_E14 (Nat.add q10.2 (Nat.mul B_E14 (Nat.add q11.2
    (Nat.mul B_E14 (Nat.add q12.2 (Nat.mul B_E14 (Nat.add q13.2 (Nat.mul B_E14 q14.2)))))))))))))))))))))))))))
  let s0 := q0.2
  let s1 := Nat.add s0 q1.2; let s2 := Nat.add s1 q2.2; let s3 := Nat.add s2 q3.2
  let s4 := Nat.add s3 q4.2; let s5 := Nat.add s4 q5.2; let s6 := Nat.add s5 q6.2
  let s7 := Nat.add s6 q7.2; let s8 := Nat.add s7 q8.2; let s9 := Nat.add s8 q9.2
  let s10 := Nat.add s9 q10.2; let s11 := Nat.add s10 q11.2; let s12 := Nat.add s11 q12.2
  let s13 := Nat.add s12 q13.2; let s14 := Nat.add s13 q14.2
  (bad, p, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14)

def packMidM2M14 (s1 : Nat)
    (mr0 mr1 mr2 mr3 mr4 mr5 mr6 mr7 mr8 mr9 mr10 mr11 mr12 mr13 mr14 : Bool × Nat × Nat) :
    Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat :=
  let b2 := mulFloorS s1 s1; let b3 := mulFloorS b2 s1; let b4 := mulFloorS b3 s1
  let b5 := mulFloorS b4 s1; let b6 := mulFloorS b5 s1; let b7 := mulFloorS b6 s1
  let b8 := mulFloorS b7 s1; let b9 := mulFloorS b8 s1; let b10 := mulFloorS b9 s1
  let b11 := mulFloorS b10 s1; let b12 := mulFloorS b11 s1; let b13 := mulFloorS b12 s1
  let b14 := mulFloorS b13 s1
  let q0 := biasMid0M2M 87178291200 mr0
  let q1 := biasMidScaledM2M 87178291200 s1 mr1
  let q2 := biasMidScaledM2M 43589145600 b2 mr2
  let q3 := biasMidScaledM2M 14529715200 b3 mr3
  let q4 := biasMidScaledM2M 3632428800 b4 mr4
  let q5 := biasMidScaledM2M 726485760 b5 mr5
  let q6 := biasMidScaledM2M 121080960 b6 mr6
  let q7 := biasMidScaledM2M 17297280 b7 mr7
  let q8 := biasMidScaledM2M 2162160 b8 mr8
  let q9 := biasMidScaledM2M 240240 b9 mr9
  let q10 := biasMidScaledM2M 24024 b10 mr10
  let q11 := biasMidScaledM2M 2184 b11 mr11
  let q12 := biasMidScaledM2M 182 b12 mr12
  let q13 := biasMidScaledM2M 14 b13 mr13
  let q14 := biasMidScaledM2M 1 b14 mr14
  let bad := Nat.add q0.1 (Nat.add q1.1 (Nat.add q2.1 (Nat.add q3.1 (Nat.add q4.1
    (Nat.add q5.1 (Nat.add q6.1 (Nat.add q7.1 (Nat.add q8.1 (Nat.add q9.1
    (Nat.add q10.1 (Nat.add q11.1 (Nat.add q12.1 (Nat.add q13.1 q14.1)))))))))))))
  let p := Nat.add q0.2 (Nat.mul B_E14 (Nat.add q1.2 (Nat.mul B_E14 (Nat.add q2.2
    (Nat.mul B_E14 (Nat.add q3.2 (Nat.mul B_E14 (Nat.add q4.2 (Nat.mul B_E14 (Nat.add q5.2
    (Nat.mul B_E14 (Nat.add q6.2 (Nat.mul B_E14 (Nat.add q7.2 (Nat.mul B_E14 (Nat.add q8.2
    (Nat.mul B_E14 (Nat.add q9.2 (Nat.mul B_E14 (Nat.add q10.2 (Nat.mul B_E14 (Nat.add q11.2
    (Nat.mul B_E14 (Nat.add q12.2 (Nat.mul B_E14 (Nat.add q13.2 (Nat.mul B_E14 q14.2)))))))))))))))))))))))))))
  let s0 := q0.2
  let t1 := Nat.add s0 q1.2; let t2 := Nat.add t1 q2.2; let t3 := Nat.add t2 q3.2
  let t4 := Nat.add t3 q4.2; let t5 := Nat.add t4 q5.2; let t6 := Nat.add t5 q6.2
  let t7 := Nat.add t6 q7.2; let t8 := Nat.add t7 q8.2; let t9 := Nat.add t8 q9.2
  let t10 := Nat.add t9 q10.2; let t11 := Nat.add t10 q11.2; let t12 := Nat.add t11 q12.2
  let t13 := Nat.add t12 q13.2; let t14 := Nat.add t13 q14.2
  (bad, p, s0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14)

def unpackM2M1Nat (rMax pAB sA0 sA1 sA2 sA3 sA4 sA5 sA6 sA7 sA8 sA9 sA10 sA11 sA12 sA13 sA14
    sB0 sB1 sB2 sB3 sB4 sB5 sB6 sB7 sB8 sB9 sB10 sB11 sB12 sB13 sB14 : Nat) : List Iv :=
  let r0 := m2m1Step M2_E14 9634213593615369365975678310686264293263346237440000 (Nat.mod pAB B_E14) sA0 sB0 (Nat.add rMax 115)
  let p1 := Nat.div pAB B_E14
  let r1 := m2m1Step (Nat.mul 2 M2_E14) 9634213593615369365975678310686264293263346237440000 (Nat.mod p1 B_E14) sA1 sB1 (Nat.add rMax 229)
  let p2 := Nat.div p1 B_E14
  let r2 := m2m1Step (Nat.mul 3 M2_E14) 4817106796807684682987839155343132146631673118720000 (Nat.mod p2 B_E14) sA2 sB2 (Nat.add rMax 457)
  let p3 := Nat.div p2 B_E14
  let r3 := m2m1Step (Nat.mul 4 M2_E14) 1605702265602561560995946385114377382210557706240000 (Nat.mod p3 B_E14) sA3 sB3 (Nat.add rMax 913)
  let p4 := Nat.div p3 B_E14
  let r4 := m2m1Step (Nat.mul 5 M2_E14) 401425566400640390248986596278594345552639426560000 (Nat.mod p4 B_E14) sA4 sB4 (Nat.add rMax 1825)
  let p5 := Nat.div p4 B_E14
  let r5 := m2m1Step (Nat.mul 6 M2_E14) 80285113280128078049797319255718869110527885312000 (Nat.mod p5 B_E14) sA5 sB5 (Nat.add rMax 3649)
  let p6 := Nat.div p5 B_E14
  let r6 := m2m1Step (Nat.mul 7 M2_E14) 13380852213354679674966219875953144851754647552000 (Nat.mod p6 B_E14) sA6 sB6 (Nat.add rMax 7297)
  let p7 := Nat.div p6 B_E14
  let r7 := m2m1Step (Nat.mul 8 M2_E14) 1911550316193525667852317125136163550250663936000 (Nat.mod p7 B_E14) sA7 sB7 (Nat.add rMax 14593)
  let p8 := Nat.div p7 B_E14
  let r8 := m2m1Step (Nat.mul 9 M2_E14) 238943789524190708481539640642020443781332992000 (Nat.mod p8 B_E14) sA8 sB8 (Nat.add rMax 29185)
  let p9 := Nat.div p8 B_E14
  let r9 := m2m1Step (Nat.mul 10 M2_E14) 26549309947132300942393293404668938197925888000 (Nat.mod p9 B_E14) sA9 sB9 (Nat.add rMax 58369)
  let p10 := Nat.div p9 B_E14
  let r10 := m2m1Step (Nat.mul 11 M2_E14) 2654930994713230094239329340466893819792588800 (Nat.mod p10 B_E14) sA10 sB10 (Nat.add rMax 116737)
  let p11 := Nat.div p10 B_E14
  let r11 := m2m1Step (Nat.mul 12 M2_E14) 241357363155748190385393576406081256344780800 (Nat.mod p11 B_E14) sA11 sB11 (Nat.add rMax 233473)
  let p12 := Nat.div p11 B_E14
  let r12 := m2m1Step (Nat.mul 13 M2_E14) 20113113596312349198782798033840104695398400 (Nat.mod p12 B_E14) sA12 sB12 (Nat.add rMax 466945)
  let p13 := Nat.div p12 B_E14
  let r13 := m2m1Step (Nat.mul 14 M2_E14) 1547162584331719169137138310295392668876800 (Nat.mod p13 B_E14) sA13 sB13 (Nat.add rMax 933889)
  let p14 := Nat.div p13 B_E14
  let r14 := m2m1Step (Nat.mul 15 M2_E14) 110511613166551369224081307878242333491200 (Nat.mod p14 B_E14) sA14 sB14 (Nat.add rMax 1867777)
  [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14]

def finishM2M1Packed (rMax : Nat)
    (pA pB : Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) :
    Option (List Iv) :=
  match Nat.beq (Nat.add pA.1 pB.1) 0 with
  | false => none
  | true =>
    some (unpackM2M1Nat rMax (Nat.mul pA.2.1 pB.2.1)
      pA.2.2.1 pA.2.2.2.1 pA.2.2.2.2.1 pA.2.2.2.2.2.1 pA.2.2.2.2.2.2.1
      pA.2.2.2.2.2.2.2.1 pA.2.2.2.2.2.2.2.2.1 pA.2.2.2.2.2.2.2.2.2.1
      pA.2.2.2.2.2.2.2.2.2.2.1 pA.2.2.2.2.2.2.2.2.2.2.2.1
      pA.2.2.2.2.2.2.2.2.2.2.2.2.1 pA.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      pA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 pA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      pA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      pB.2.2.1 pB.2.2.2.1 pB.2.2.2.2.1 pB.2.2.2.2.2.1 pB.2.2.2.2.2.2.1
      pB.2.2.2.2.2.2.2.1 pB.2.2.2.2.2.2.2.2.1 pB.2.2.2.2.2.2.2.2.2.1
      pB.2.2.2.2.2.2.2.2.2.2.1 pB.2.2.2.2.2.2.2.2.2.2.2.1
      pB.2.2.2.2.2.2.2.2.2.2.2.2.1 pB.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      pB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 pB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      pB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

def m2mCore1Nat (d1 s1 : Nat) (negD : Bool) (cM : List Iv) : Option (List Iv) :=
  match cM with
  | [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14] =>
    let mr0 := ivMidRad x0; let mr1 := ivMidRad x1; let mr2 := ivMidRad x2
    let mr3 := ivMidRad x3; let mr4 := ivMidRad x4; let mr5 := ivMidRad x5
    let mr6 := ivMidRad x6; let mr7 := ivMidRad x7; let mr8 := ivMidRad x8
    let mr9 := ivMidRad x9; let mr10 := ivMidRad x10; let mr11 := ivMidRad x11
    let mr12 := ivMidRad x12; let mr13 := ivMidRad x13; let mr14 := ivMidRad x14
    let rMax := maxNat mr0.2.2 (maxNat mr1.2.2 (maxNat mr2.2.2 (maxNat mr3.2.2
      (maxNat mr4.2.2 (maxNat mr5.2.2 (maxNat mr6.2.2 (maxNat mr7.2.2
      (maxNat mr8.2.2 (maxNat mr9.2.2 (maxNat mr10.2.2 (maxNat mr11.2.2
      (maxNat mr12.2.2 (maxNat mr13.2.2 mr14.2.2)))))))))))))
    let mMax := maxNat (Nat.add mr0.2.1 mr0.2.2) (maxNat (Nat.add mr1.2.1 mr1.2.2)
      (maxNat (Nat.add mr2.2.1 mr2.2.2) (maxNat (Nat.add mr3.2.1 mr3.2.2)
      (maxNat (Nat.add mr4.2.1 mr4.2.2) (maxNat (Nat.add mr5.2.1 mr5.2.2)
      (maxNat (Nat.add mr6.2.1 mr6.2.2) (maxNat (Nat.add mr7.2.1 mr7.2.2)
      (maxNat (Nat.add mr8.2.1 mr8.2.2) (maxNat (Nat.add mr9.2.1 mr9.2.2)
      (maxNat (Nat.add mr10.2.1 mr10.2.2) (maxNat (Nat.add mr11.2.1 mr11.2.2)
      (maxNat (Nat.add mr12.2.1 mr12.2.2) (maxNat (Nat.add mr13.2.1 mr13.2.2)
        (Nat.add mr14.2.1 mr14.2.2))))))))))))))
    match Nat.ble mMax S2_M2M && Nat.ble (Nat.mul 28 (Nat.add rMax 57)) S with
    | false => none
    | true =>
      finishM2M1Packed rMax
        (packPurePowM2M14 d1 negD)
        (packMidM2M14 s1 mr0 mr1 mr2 mr3 mr4 mr5 mr6 mr7 mr8 mr9 mr10 mr11 mr12 mr13 mr14)
  | _ => none

def m2mChildContrib1NatOpt (mP hP mC hC : Int) (cM : List Iv) : Option (List Iv) :=
  match hP, hC with
  | Int.ofNat hPN, Int.ofNat hCN =>
    match Nat.beq hPN 0 with
    | true => none
    | false =>
      let (negD, dmN) := match Int.sub mC mP with | Int.ofNat v => (false, v) | Int.negSucc v => (true, Nat.add v 1)
      match Nat.ble (Nat.add dmN hCN) hPN with
      | false => none
      | true =>
        m2mCore1Nat (Nat.div (Nat.mul dmN S) hPN) (Nat.div (Nat.mul hCN S) hPN) negD cM
  | _, _ => none

end Trace86.Fmm

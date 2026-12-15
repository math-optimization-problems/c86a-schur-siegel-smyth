module

public import Trace86.FmmStrictStep3

@[expose] public section

namespace Trace86.Fmm

open AuxCore

@[inline] def forceIv {α : Type} (x : Iv) (k : Iv → α) : α := k x
theorem forceIv_eq {α : Type} (x : Iv) (k : Iv → α) : forceIv x k = k x := rfl

@[inline] def forceBall {α : Type} (x : Ball) (k : Ball → α) : α := k x
theorem forceBall_eq {α : Type} (x : Ball) (k : Ball → α) : forceBall x k = k x := rfl

@[inline] def forceBall3 {α : Type} (x : Ball × Ball × Ball) (k : Ball → Ball → Ball → α) : α := k x.1 x.2.1 x.2.2
theorem forceBall3_eq {α : Type} (x : Ball × Ball × Ball) (k : Ball → Ball → Ball → α) : forceBall3 x k = k x.1 x.2.1 x.2.2 := rfl

@[inline] def forceNatPair {α : Type} (p : Nat × Nat) (k : Nat × Nat → α) : α := k p
theorem forceNatPair_eq {α : Type} (p : Nat × Nat) (k : Nat × Nat → α) : forceNatPair p k = k p := rfl

def checkEnergyRes (r : Bool × Iv) (C : Int) : Bool :=
  match r with
  | (ok, (lo, _)) => ok && decide (C ≤ lo)

theorem energy_of_check {r : Bool × Iv} {C : Int} (h : checkEnergyRes r C = true) :
    r.1 = true ∧ C ≤ r.2.1 := by
  rcases r with ⟨ok, ⟨lo, hi⟩⟩
  simp only [checkEnergyRes, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

@[inline] def ivMidRadStrict (x : Iv) : Bool × Nat × Nat :=
  match x.1, x.2 with
  | Int.ofNat a, Int.ofNat b =>
    let w := Nat.sub b a
    (false, Nat.add a (Nat.shiftRight w 1), Nat.shiftRight (Nat.add w 1) 1)
  | Int.negSucc a, Int.negSucc b =>
    let w := Nat.sub a b
    (true, Nat.add (Nat.add b 1) (Nat.shiftRight w 1), Nat.shiftRight (Nat.add w 1) 1)
  | Int.negSucc a, Int.ofNat b =>
    let a1 := Nat.add a 1
    let w := Nat.add a1 b
    let half := Nat.shiftRight w 1
    let rad := Nat.shiftRight (Nat.add w 1) 1
    match Nat.ble a1 half with
    | true => (false, Nat.sub half a1, rad)
    | false => (true, Nat.sub a1 half, rad)
  | Int.ofNat _, Int.negSucc _ => (false, 0, 0)

theorem ivMidRadStrict_eq (x : Iv) : ivMidRadStrict x = ivMidRad x := by
  have hsh1 : ∀ n, Nat.shiftRight n 1 = Nat.div n 2 := shiftRight1_eq
  rcases x with ⟨x1, x2⟩
  unfold ivMidRadStrict ivMidRad
  cases x1 <;> cases x2 <;> simp only [hsh1]
  cases Nat.ble _ _ <;> rfl

@[inline] def biasPurePowM2MStrict (w a : Nat) (neg : Bool) : Nat × Nat :=
  let mag := Nat.mul w a
  match neg with
  | false => (Nat.sub mag M_E14, Nat.add M_E14 mag)
  | true => (Nat.sub mag M_E14, Nat.sub M_E14 mag)

theorem biasPurePowM2MStrict_eq (w a : Nat) (neg : Bool) :
    biasPurePowM2MStrict w a neg = biasPurePowM2M w a neg := by
  unfold biasPurePowM2MStrict biasPurePowM2M; cases neg <;> rfl

@[inline] def biasMidScaledM2MStrict (w s : Nat) (mr : Bool × Nat × Nat) : Nat × Nat :=
  let mag := Nat.mul w (Nat.shiftRight (Nat.mul mr.2.1 s) 100)
  match mr.1 with
  | false => (Nat.sub mag M_E14, Nat.add M_E14 mag)
  | true => (Nat.sub mag M_E14, Nat.sub M_E14 mag)

theorem biasMidScaledM2MStrict_eq (w s : Nat) (mr : Bool × Nat × Nat) :
    biasMidScaledM2MStrict w s mr = biasMidScaledM2M w s mr := by
  have hsh : ∀ n, Nat.shiftRight n 100 = Nat.div n S := shiftRight100_eq
  rcases mr with ⟨sgn, mid, rad⟩
  unfold biasMidScaledM2MStrict biasMidScaledM2M
  simp only [hsh]; cases sgn <;> rfl

@[inline] def biasMid0M2MStrict (w : Nat) (mr : Bool × Nat × Nat) : Nat × Nat :=
  let mag := Nat.mul w mr.2.1
  match mr.1 with
  | false => (Nat.sub mag M_E14, Nat.add M_E14 mag)
  | true => (Nat.sub mag M_E14, Nat.sub M_E14 mag)

theorem biasMid0M2MStrict_eq (w : Nat) (mr : Bool × Nat × Nat) :
    biasMid0M2MStrict w mr = biasMid0M2M w mr := by
  rcases mr with ⟨sgn, mid, rad⟩
  unfold biasMid0M2MStrict biasMid0M2M
  cases sgn <;> rfl

@[inline] def m2m1StepStrict (M2k Dk w sA sB err : Nat) : Iv :=
  let pos := (Nat.add w M2k); 
  let neg := (Nat.mul M_E14 (Nat.add sA sB)); 
  match Nat.ble neg pos with
  | true =>
    let q := (Nat.div (Nat.sub pos neg) Dk); 
    (Int.sub (Int.ofNat q) (Int.ofNat err), Int.ofNat (Nat.add q err))
  | false =>
    let q := (Nat.div (Nat.sub neg pos) Dk); 
    (Int.negOfNat (Nat.add q err), Int.sub (Int.ofNat err) (Int.ofNat q))

theorem m2m1StepStrict_eq (M2k Dk w sA sB err : Nat) :
    m2m1StepStrict M2k Dk w sA sB err = m2m1Step M2k Dk w sA sB err := by
  unfold m2m1StepStrict m2m1Step
  dsimp only
  cases Nat.ble (Nat.mul M_E14 (Nat.add sA sB)) (Nat.add w M2k) <;> rfl

@[inline] def m2m1StepShift (M2k odd tz w sA sB err : Nat) : Iv :=
  let pos := Nat.add w M2k
  let neg := Nat.mul M_E14 (Nat.add sA sB)
  match Nat.ble neg pos with
  | true =>
    let q := Nat.div (Nat.shiftRight (Nat.sub pos neg) tz) odd
    (Int.sub (Int.ofNat q) (Int.ofNat err), Int.ofNat (Nat.add q err))
  | false =>
    let q := Nat.div (Nat.shiftRight (Nat.sub neg pos) tz) odd
    (Int.negOfNat (Nat.add q err), Int.sub (Int.ofNat err) (Int.ofNat q))

theorem m2m1StepShift_eq (M2k odd tz w sA sB err : Nat) :
    m2m1StepShift M2k odd tz w sA sB err = m2m1Step M2k (Nat.mul odd (2 ^ tz)) w sA sB err := by
  unfold m2m1StepShift m2m1Step
  dsimp only
  cases Nat.ble (Nat.mul M_E14 (Nat.add sA sB)) (Nat.add w M2k) <;>
    simp only [div_shiftRight_eq_div_mul]

def packPurePowM2M14Strict (d1 : Nat) (neg : Bool) :
    Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat :=
  let a2 := (mulFloorSStrict d1 d1); let a3 := (mulFloorSStrict a2 d1); 
  let a4 := (mulFloorSStrict a3 d1); let a5 := (mulFloorSStrict a4 d1); 
  let a6 := (mulFloorSStrict a5 d1); let a7 := (mulFloorSStrict a6 d1); 
  let a8 := (mulFloorSStrict a7 d1); let a9 := (mulFloorSStrict a8 d1); 
  let a10 := (mulFloorSStrict a9 d1); let a11 := (mulFloorSStrict a10 d1); 
  let a12 := (mulFloorSStrict a11 d1); let a13 := (mulFloorSStrict a12 d1); 
  let a14 := (mulFloorSStrict a13 d1); 
  let _fp1 := (biasPurePowM2MStrict 87178291200 S false); let b0 := _fp1.1; let q0 := _fp1.2; 
  let _fp2 := (biasPurePowM2MStrict 87178291200 d1 neg); let b1 := _fp2.1; let q1 := _fp2.2; 
  let _fp3 := (biasPurePowM2MStrict 43589145600 a2 false); let b2 := _fp3.1; let q2 := _fp3.2; 
  let _fp4 := (biasPurePowM2MStrict 14529715200 a3 neg); let b3 := _fp4.1; let q3 := _fp4.2; 
  let _fp5 := (biasPurePowM2MStrict 3632428800 a4 false); let b4 := _fp5.1; let q4 := _fp5.2; 
  let _fp6 := (biasPurePowM2MStrict 726485760 a5 neg); let b5 := _fp6.1; let q5 := _fp6.2; 
  let _fp7 := (biasPurePowM2MStrict 121080960 a6 false); let b6 := _fp7.1; let q6 := _fp7.2; 
  let _fp8 := (biasPurePowM2MStrict 17297280 a7 neg); let b7 := _fp8.1; let q7 := _fp8.2; 
  let _fp9 := (biasPurePowM2MStrict 2162160 a8 false); let b8 := _fp9.1; let q8 := _fp9.2; 
  let _fp10 := (biasPurePowM2MStrict 240240 a9 neg); let b9 := _fp10.1; let q9 := _fp10.2; 
  let _fp11 := (biasPurePowM2MStrict 24024 a10 false); let b10 := _fp11.1; let q10 := _fp11.2; 
  let _fp12 := (biasPurePowM2MStrict 2184 a11 neg); let b11 := _fp12.1; let q11 := _fp12.2; 
  let _fp13 := (biasPurePowM2MStrict 182 a12 false); let b12 := _fp13.1; let q12 := _fp13.2; 
  let _fp14 := (biasPurePowM2MStrict 14 a13 neg); let b13 := _fp14.1; let q13 := _fp14.2; 
  let _fp15 := (biasPurePowM2MStrict 1 a14 false); let b14 := _fp15.1; let q14 := _fp15.2; 
  let bad := Nat.add b0 (Nat.add b1 (Nat.add b2 (Nat.add b3 (Nat.add b4
    (Nat.add b5 (Nat.add b6 (Nat.add b7 (Nat.add b8 (Nat.add b9
    (Nat.add b10 (Nat.add b11 (Nat.add b12 (Nat.add b13 b14)))))))))))))
  let p := Nat.add q0 (Nat.mul B_E14 (Nat.add q1 (Nat.mul B_E14 (Nat.add q2
    (Nat.mul B_E14 (Nat.add q3 (Nat.mul B_E14 (Nat.add q4 (Nat.mul B_E14 (Nat.add q5
    (Nat.mul B_E14 (Nat.add q6 (Nat.mul B_E14 (Nat.add q7 (Nat.mul B_E14 (Nat.add q8
    (Nat.mul B_E14 (Nat.add q9 (Nat.mul B_E14 (Nat.add q10 (Nat.mul B_E14 (Nat.add q11
    (Nat.mul B_E14 (Nat.add q12 (Nat.mul B_E14 (Nat.add q13 (Nat.mul B_E14 q14)))))))))))))))))))))))))))
  let s1 := (Nat.add q0 q1); let s2 := (Nat.add s1 q2); 
  let s3 := (Nat.add s2 q3); let s4 := (Nat.add s3 q4); 
  let s5 := (Nat.add s4 q5); let s6 := (Nat.add s5 q6); 
  let s7 := (Nat.add s6 q7); let s8 := (Nat.add s7 q8); 
  let s9 := (Nat.add s8 q9); let s10 := (Nat.add s9 q10); 
  let s11 := (Nat.add s10 q11); let s12 := (Nat.add s11 q12); 
  let s13 := (Nat.add s12 q13); let s14 := (Nat.add s13 q14); 
  (bad, p, q0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14)

theorem packPurePowM2M14Strict_eq (d1 : Nat) (neg : Bool) :
    packPurePowM2M14Strict d1 neg = packPurePowM2M14 d1 neg := by
  unfold packPurePowM2M14Strict packPurePowM2M14
  simp only [mulFloorSStrict_eq, biasPurePowM2MStrict_eq]

def packMidM2M14Strict (s1 : Nat)
    (mr0 mr1 mr2 mr3 mr4 mr5 mr6 mr7 mr8 mr9 mr10 mr11 mr12 mr13 mr14 : Bool × Nat × Nat) :
    Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat :=
  let b2 := (mulFloorSStrict s1 s1); let b3 := (mulFloorSStrict b2 s1); 
  let b4 := (mulFloorSStrict b3 s1); let b5 := (mulFloorSStrict b4 s1); 
  let b6 := (mulFloorSStrict b5 s1); let b7 := (mulFloorSStrict b6 s1); 
  let b8 := (mulFloorSStrict b7 s1); let b9 := (mulFloorSStrict b8 s1); 
  let b10 := (mulFloorSStrict b9 s1); let b11 := (mulFloorSStrict b10 s1); 
  let b12 := (mulFloorSStrict b11 s1); let b13 := (mulFloorSStrict b12 s1); 
  let b14 := (mulFloorSStrict b13 s1); 
  let _fp16 := (biasMid0M2MStrict 87178291200 mr0); let d0 := _fp16.1; let q0 := _fp16.2; 
  let _fp17 := (biasMidScaledM2MStrict 87178291200 s1 mr1); let d1 := _fp17.1; let q1 := _fp17.2; 
  let _fp18 := (biasMidScaledM2MStrict 43589145600 b2 mr2); let d2 := _fp18.1; let q2 := _fp18.2; 
  let _fp19 := (biasMidScaledM2MStrict 14529715200 b3 mr3); let d3 := _fp19.1; let q3 := _fp19.2; 
  let _fp20 := (biasMidScaledM2MStrict 3632428800 b4 mr4); let d4 := _fp20.1; let q4 := _fp20.2; 
  let _fp21 := (biasMidScaledM2MStrict 726485760 b5 mr5); let d5 := _fp21.1; let q5 := _fp21.2; 
  let _fp22 := (biasMidScaledM2MStrict 121080960 b6 mr6); let d6 := _fp22.1; let q6 := _fp22.2; 
  let _fp23 := (biasMidScaledM2MStrict 17297280 b7 mr7); let d7 := _fp23.1; let q7 := _fp23.2; 
  let _fp24 := (biasMidScaledM2MStrict 2162160 b8 mr8); let d8 := _fp24.1; let q8 := _fp24.2; 
  let _fp25 := (biasMidScaledM2MStrict 240240 b9 mr9); let d9 := _fp25.1; let q9 := _fp25.2; 
  let _fp26 := (biasMidScaledM2MStrict 24024 b10 mr10); let d10 := _fp26.1; let q10 := _fp26.2; 
  let _fp27 := (biasMidScaledM2MStrict 2184 b11 mr11); let d11 := _fp27.1; let q11 := _fp27.2; 
  let _fp28 := (biasMidScaledM2MStrict 182 b12 mr12); let d12 := _fp28.1; let q12 := _fp28.2; 
  let _fp29 := (biasMidScaledM2MStrict 14 b13 mr13); let d13 := _fp29.1; let q13 := _fp29.2; 
  let _fp30 := (biasMidScaledM2MStrict 1 b14 mr14); let d14 := _fp30.1; let q14 := _fp30.2; 
  let bad := Nat.add d0 (Nat.add d1 (Nat.add d2 (Nat.add d3 (Nat.add d4
    (Nat.add d5 (Nat.add d6 (Nat.add d7 (Nat.add d8 (Nat.add d9
    (Nat.add d10 (Nat.add d11 (Nat.add d12 (Nat.add d13 d14)))))))))))))
  let p := Nat.add q0 (Nat.mul B_E14 (Nat.add q1 (Nat.mul B_E14 (Nat.add q2
    (Nat.mul B_E14 (Nat.add q3 (Nat.mul B_E14 (Nat.add q4 (Nat.mul B_E14 (Nat.add q5
    (Nat.mul B_E14 (Nat.add q6 (Nat.mul B_E14 (Nat.add q7 (Nat.mul B_E14 (Nat.add q8
    (Nat.mul B_E14 (Nat.add q9 (Nat.mul B_E14 (Nat.add q10 (Nat.mul B_E14 (Nat.add q11
    (Nat.mul B_E14 (Nat.add q12 (Nat.mul B_E14 (Nat.add q13 (Nat.mul B_E14 q14)))))))))))))))))))))))))))
  let t1 := (Nat.add q0 q1); let t2 := (Nat.add t1 q2); 
  let t3 := (Nat.add t2 q3); let t4 := (Nat.add t3 q4); 
  let t5 := (Nat.add t4 q5); let t6 := (Nat.add t5 q6); 
  let t7 := (Nat.add t6 q7); let t8 := (Nat.add t7 q8); 
  let t9 := (Nat.add t8 q9); let t10 := (Nat.add t9 q10); 
  let t11 := (Nat.add t10 q11); let t12 := (Nat.add t11 q12); 
  let t13 := (Nat.add t12 q13); let t14 := (Nat.add t13 q14); 
  (bad, p, q0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14)

theorem packMidM2M14Strict_eq (s1 : Nat)
    (mr0 mr1 mr2 mr3 mr4 mr5 mr6 mr7 mr8 mr9 mr10 mr11 mr12 mr13 mr14 : Bool × Nat × Nat) :
    packMidM2M14Strict s1 mr0 mr1 mr2 mr3 mr4 mr5 mr6 mr7 mr8 mr9 mr10 mr11 mr12 mr13 mr14 =
    packMidM2M14 s1 mr0 mr1 mr2 mr3 mr4 mr5 mr6 mr7 mr8 mr9 mr10 mr11 mr12 mr13 mr14 := by
  unfold packMidM2M14Strict packMidM2M14
  simp only [mulFloorSStrict_eq, biasMid0M2MStrict_eq, biasMidScaledM2MStrict_eq]

def unpackM2M1NatStrict (rMax pAB sA0 sA1 sA2 sA3 sA4 sA5 sA6 sA7 sA8 sA9 sA10 sA11 sA12 sA13 sA14
    sB0 sB1 sB2 sB3 sB4 sB5 sB6 sB7 sB8 sB9 sB10 sB11 sB12 sB13 sB14 : Nat) : List Iv :=
  let p0 := pAB
  let p1 := Nat.shiftRight p0 283
  let r0 := m2m1StepShift M2_E14 1811994184625625 122 (Nat.sub p0 (Nat.shiftLeft p1 283)) sA0 sB0 (Nat.add rMax 115)
  let p2 := Nat.shiftRight p1 283
  let r1 := m2m1StepShift (Nat.mul 2 M2_E14) 1811994184625625 122 (Nat.sub p1 (Nat.shiftLeft p2 283)) sA1 sB1 (Nat.add rMax 229)
  let p3 := Nat.shiftRight p2 283
  let r2 := m2m1StepShift (Nat.mul 3 M2_E14) 1811994184625625 121 (Nat.sub p2 (Nat.shiftLeft p3 283)) sA2 sB2 (Nat.add rMax 457)
  let p4 := Nat.shiftRight p3 283
  let r3 := m2m1StepShift (Nat.mul 4 M2_E14) 603998061541875 121 (Nat.sub p3 (Nat.shiftLeft p4 283)) sA3 sB3 (Nat.add rMax 913)
  let p5 := Nat.shiftRight p4 283
  let r4 := m2m1StepShift (Nat.mul 5 M2_E14) 603998061541875 119 (Nat.sub p4 (Nat.shiftLeft p5 283)) sA4 sB4 (Nat.add rMax 1825)
  let p6 := Nat.shiftRight p5 283
  let r5 := m2m1StepShift (Nat.mul 6 M2_E14) 120799612308375 119 (Nat.sub p5 (Nat.shiftLeft p6 283)) sA5 sB5 (Nat.add rMax 3649)
  let p7 := Nat.shiftRight p6 283
  let r6 := m2m1StepShift (Nat.mul 7 M2_E14) 40266537436125 118 (Nat.sub p6 (Nat.shiftLeft p7 283)) sA6 sB6 (Nat.add rMax 7297)
  let p8 := Nat.shiftRight p7 283
  let r7 := m2m1StepShift (Nat.mul 8 M2_E14) 5752362490875 118 (Nat.sub p7 (Nat.shiftLeft p8 283)) sA7 sB7 (Nat.add rMax 14593)
  let p9 := Nat.shiftRight p8 283
  let r8 := m2m1StepShift (Nat.mul 9 M2_E14) 5752362490875 115 (Nat.sub p8 (Nat.shiftLeft p9 283)) sA8 sB8 (Nat.add rMax 29185)
  let p10 := Nat.shiftRight p9 283
  let r9 := m2m1StepShift (Nat.mul 10 M2_E14) 639151387875 115 (Nat.sub p9 (Nat.shiftLeft p10 283)) sA9 sB9 (Nat.add rMax 58369)
  let p11 := Nat.shiftRight p10 283
  let r10 := m2m1StepShift (Nat.mul 11 M2_E14) 127830277575 114 (Nat.sub p10 (Nat.shiftLeft p11 283)) sA10 sB10 (Nat.add rMax 116737)
  let p12 := Nat.shiftRight p11 283
  let r11 := m2m1StepShift (Nat.mul 12 M2_E14) 11620934325 114 (Nat.sub p11 (Nat.shiftLeft p12 283)) sA11 sB11 (Nat.add rMax 233473)
  let p13 := Nat.shiftRight p12 283
  let r12 := m2m1StepShift (Nat.mul 13 M2_E14) 3873644775 112 (Nat.sub p12 (Nat.shiftLeft p13 283)) sA12 sB12 (Nat.add rMax 466945)
  let p14 := Nat.shiftRight p13 283
  let r13 := m2m1StepShift (Nat.mul 14 M2_E14) 297972675 112 (Nat.sub p13 (Nat.shiftLeft p14 283)) sA13 sB13 (Nat.add rMax 933889)
  let p15 := Nat.shiftRight p14 283
  let r14 := m2m1StepShift (Nat.mul 15 M2_E14) 42567525 111 (Nat.sub p14 (Nat.shiftLeft p15 283)) sA14 sB14 (Nat.add rMax 1867777)
  [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14]

theorem unpackM2M1NatStrict_eq (rMax pAB sA0 sA1 sA2 sA3 sA4 sA5 sA6 sA7 sA8 sA9 sA10 sA11 sA12 sA13 sA14
    sB0 sB1 sB2 sB3 sB4 sB5 sB6 sB7 sB8 sB9 sB10 sB11 sB12 sB13 sB14 : Nat) :
    unpackM2M1NatStrict rMax pAB sA0 sA1 sA2 sA3 sA4 sA5 sA6 sA7 sA8 sA9 sA10 sA11 sA12 sA13 sA14
      sB0 sB1 sB2 sB3 sB4 sB5 sB6 sB7 sB8 sB9 sB10 sB11 sB12 sB13 sB14 =
    unpackM2M1Nat rMax pAB sA0 sA1 sA2 sA3 sA4 sA5 sA6 sA7 sA8 sA9 sA10 sA11 sA12 sA13 sA14
      sB0 sB1 sB2 sB3 sB4 sB5 sB6 sB7 sB8 sB9 sB10 sB11 sB12 sB13 sB14 := by
  unfold unpackM2M1NatStrict unpackM2M1Nat
  simp only [m2m1StepShift_eq, div_BE14_eq, sub_shiftLeft_div_BE14]
  try rfl

def finishM2M1PackedStrict (rMax : Nat)
    (pA pB : Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) :
    Option (List Iv) :=
  match Nat.beq (Nat.add pA.1 pB.1) 0 with
  | false => none
  | true =>
    some (unpackM2M1NatStrict rMax (Nat.mul pA.2.1 pB.2.1)
      pA.2.2.1 pA.2.2.2.1 pA.2.2.2.2.1 pA.2.2.2.2.2.1 pA.2.2.2.2.2.2.1 pA.2.2.2.2.2.2.2.1 pA.2.2.2.2.2.2.2.2.1 pA.2.2.2.2.2.2.2.2.2.1
      pA.2.2.2.2.2.2.2.2.2.2.1 pA.2.2.2.2.2.2.2.2.2.2.2.1 pA.2.2.2.2.2.2.2.2.2.2.2.2.1 pA.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      pA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 pA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 pA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      pB.2.2.1 pB.2.2.2.1 pB.2.2.2.2.1 pB.2.2.2.2.2.1 pB.2.2.2.2.2.2.1 pB.2.2.2.2.2.2.2.1 pB.2.2.2.2.2.2.2.2.1 pB.2.2.2.2.2.2.2.2.2.1
      pB.2.2.2.2.2.2.2.2.2.2.1 pB.2.2.2.2.2.2.2.2.2.2.2.1 pB.2.2.2.2.2.2.2.2.2.2.2.2.1 pB.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      pB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 pB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 pB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)

theorem finishM2M1PackedStrict_eq (rMax : Nat)
    (pA pB : Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) :
    finishM2M1PackedStrict rMax pA pB = finishM2M1Packed rMax pA pB := by
  rcases pA with ⟨bA, pvA, sA0, sA1, sA2, sA3, sA4, sA5, sA6, sA7, sA8, sA9, sA10, sA11, sA12, sA13, sA14⟩
  rcases pB with ⟨bB, pvB, sB0, sB1, sB2, sB3, sB4, sB5, sB6, sB7, sB8, sB9, sB10, sB11, sB12, sB13, sB14⟩
  unfold finishM2M1PackedStrict finishM2M1Packed
  dsimp only
  cases Nat.beq (Nat.add bA bB) 0 with
  | false => rfl
  | true => simp only [unpackM2M1NatStrict_eq]

def m2mCore1NatStrict (d1 s1 : Nat) (negD : Bool) (cM : List Iv) : Option (List Iv) :=
  match cM with
  | [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14] =>
    let mr0 := (ivMidRadStrict x0); let mr1 := (ivMidRadStrict x1); 
    let mr2 := (ivMidRadStrict x2); let mr3 := (ivMidRadStrict x3); 
    let mr4 := (ivMidRadStrict x4); let mr5 := (ivMidRadStrict x5); 
    let mr6 := (ivMidRadStrict x6); let mr7 := (ivMidRadStrict x7); 
    let mr8 := (ivMidRadStrict x8); let mr9 := (ivMidRadStrict x9); 
    let mr10 := (ivMidRadStrict x10); let mr11 := (ivMidRadStrict x11); 
    let mr12 := (ivMidRadStrict x12); let mr13 := (ivMidRadStrict x13); 
    let mr14 := (ivMidRadStrict x14); 
    let rMax := (maxNat mr0.2.2 (maxNat mr1.2.2 (maxNat mr2.2.2 (maxNat mr3.2.2
      (maxNat mr4.2.2 (maxNat mr5.2.2 (maxNat mr6.2.2 (maxNat mr7.2.2
      (maxNat mr8.2.2 (maxNat mr9.2.2 (maxNat mr10.2.2 (maxNat mr11.2.2
      (maxNat mr12.2.2 (maxNat mr13.2.2 mr14.2.2)))))))))))))); 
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
      finishM2M1PackedStrict rMax
        (packPurePowM2M14Strict d1 negD)
        (packMidM2M14Strict s1 mr0 mr1 mr2 mr3 mr4 mr5 mr6 mr7 mr8 mr9 mr10 mr11 mr12 mr13 mr14)
  | _ => none

theorem m2mCore1NatStrict_eq (d1 s1 : Nat) (negD : Bool) (cM : List Iv) :
    m2mCore1NatStrict d1 s1 negD cM = m2mCore1Nat d1 s1 negD cM := by
  unfold m2mCore1NatStrict m2mCore1Nat
  have h1 : ivMidRadStrict = ivMidRad := funext ivMidRadStrict_eq
  have h2 : finishM2M1PackedStrict = finishM2M1Packed := funext fun a => funext fun b => funext (finishM2M1PackedStrict_eq a b)
  have h3 : packPurePowM2M14Strict = packPurePowM2M14 := funext fun a => funext (packPurePowM2M14Strict_eq a)
  have h4 : packMidM2M14Strict = packMidM2M14 := by
    funext s1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14
    exact packMidM2M14Strict_eq s1 m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14
  rw [h1, h2, h3, h4]
  rcases cM with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> rfl

def m2mChildContrib1NatStrict (mP hP mC hC : Int) (cM : List Iv) : Option (List Iv) :=
  match hP, hC with
  | Int.ofNat hPN, Int.ofNat hCN =>
    match Nat.beq hPN 0 with
    | true => none
    | false =>
      match Int.sub mC mP with
      | Int.ofNat dmN =>
        match Nat.ble (Nat.add dmN hCN) hPN with
        | false => none
        | true =>
          let d1 := (Nat.div (Nat.mul dmN S) hPN); 
          let s1 := (Nat.div (Nat.mul hCN S) hPN); 
          m2mCore1NatStrict d1 s1 false cM
      | Int.negSucc v =>
        let dmN := (Nat.add v 1); 
        match Nat.ble (Nat.add dmN hCN) hPN with
        | false => none
        | true =>
          let d1 := (Nat.div (Nat.mul dmN S) hPN); 
          let s1 := (Nat.div (Nat.mul hCN S) hPN); 
          m2mCore1NatStrict d1 s1 true cM
  | _, _ => none

theorem m2mChildContrib1NatStrict_eq (mP hP mC hC : Int) (cM : List Iv) :
    m2mChildContrib1NatStrict mP hP mC hC cM = m2mChildContrib1NatOpt mP hP mC hC cM := by
  unfold m2mChildContrib1NatStrict m2mChildContrib1NatOpt
  cases hP with
  | negSucc _ => rfl
  | ofNat hPN =>
    cases hC with
    | negSucc _ => rfl
    | ofNat hCN =>
      dsimp only
      cases Nat.beq hPN 0 with
      | true => rfl
      | false =>
        dsimp only
        cases Int.sub mC mP with
        | ofNat dmN =>
          dsimp only
          cases Nat.ble (Nat.add dmN hCN) hPN with
          | false => rfl
          | true => simp only [m2mCore1NatStrict_eq]
        | negSucc v =>
          dsimp only
          try dsimp only
          cases Nat.ble (Nat.add (Nat.add v 1) hCN) hPN with
          | false => rfl
          | true => simp only [m2mCore1NatStrict_eq]

def m2mChildContribFastStrict (mP hP mC hC : Int) (cM : List Iv) : List Iv :=
  match m2mChildContrib1NatStrict mP hP mC hC cM with
  | some r => r
  | none =>
    match m2mChildContribNatOpt mP hP mC hC cM with
    | some r => r
    | none => m2mChildContrib mP hP mC hC cM

theorem m2mChildContribFastStrict_eq (mP hP mC hC : Int) (cM : List Iv) :
    m2mChildContribFastStrict mP hP mC hC cM = m2mChildContribFast mP hP mC hC cM := by
  unfold m2mChildContribFastStrict m2mChildContribFast
  rw [m2mChildContrib1NatStrict_eq]
  cases m2mChildContrib1NatOpt mP hP mC hC cM <;> rfl

def checkInternalNodeStrict (getKnot : Nat → Int) (nd ndL ndR : NodeData) : Bool :=
  let lo := nd.1; let hi := nd.2.1; let loL := ndL.1; let hiL := ndL.2.1; let loR := ndR.1; let hiR := ndR.2.1
  match Nat.beq lo loL && Nat.beq hiL loR && Nat.beq hiR hi &&
        Nat.ble (Nat.add loL 1) hiL && Nat.ble (Nat.add loR 1) hiR with
  | false => false
  | true =>
    let mS := nd.2.2.1; let hS := nd.2.2.2.1
    match intLeFast 1 hS && intLeFast (Int.sub mS hS) (getKnot lo) &&
          intLeFast (getKnot hi) (Int.add mS hS) with
    | false => false
    | true =>
      let cL := m2mChildContribFastStrict mS hS ndL.2.2.1 ndL.2.2.2.1 ndL.2.2.2.2.2
      let cR := m2mChildContribFastStrict mS hS ndR.2.2.1 ndR.2.2.2.1 ndR.2.2.2.2.2
      let sumM := listIvAdd cL cR
      listIvContainsFast nd.2.2.2.2.2 sumM && intLeFast (Int.add ndL.2.2.2.2.1 ndR.2.2.2.2.1) nd.2.2.2.2.1

theorem checkInternalNodeStrict_eq (getKnot : Nat → Int) (nd ndL ndR : NodeData) :
    checkInternalNodeStrict getKnot nd ndL ndR = checkInternalNodeFast getKnot nd ndL ndR := by
  rcases nd with ⟨lo, hi, mS, hS, wHi, M⟩
  rcases ndL with ⟨loL, hiL, mL, hL, wL, ML⟩
  rcases ndR with ⟨loR, hiR, mR, hR, wR, MR⟩
  unfold checkInternalNodeStrict checkInternalNodeFast
  dsimp only
  cases Nat.beq lo loL && Nat.beq hiL loR && Nat.beq hiR hi &&
        Nat.ble (Nat.add loL 1) hiL && Nat.ble (Nat.add loR 1) hiR with
  | false => rfl
  | true =>
    cases intLeFast 1 hS && intLeFast (Int.sub mS hS) (getKnot lo) &&
          intLeFast (getKnot hi) (Int.add mS hS) with
    | false => rfl
    | true => simp only [m2mChildContribFastStrict_eq]

def ballAddStrict (x y : Ball) : Ball :=
  let e := Nat.add x.2.2 y.2.2
  match Bool.xor x.1 y.1 with
  | false => (x.1, Nat.add x.2.1 y.2.1, e)
  | true =>
    match Nat.ble y.2.1 x.2.1 with
    | true => (x.1, Nat.sub x.2.1 y.2.1, e)
    | false => (y.1, Nat.sub y.2.1 x.2.1, e)

theorem ballAddStrict_eq (x y : Ball) : ballAddStrict x y = ballAdd x y := by
  rcases x with ⟨xs, xm, xe⟩
  rcases y with ⟨ys, ym, ye⟩
  unfold ballAddStrict ballAdd; dsimp only
  cases Bool.xor xs ys with
  | false => rfl
  | true => cases Nat.ble ym xm <;> rfl

def ballSubStrict (x y : Ball) : Ball :=
  ballAddStrict x (!y.1, y.2.1, y.2.2)

theorem ballSubStrict_eq (x y : Ball) : ballSubStrict x y = ballSub x y := by
  rcases y with ⟨ys, ym, ye⟩
  simp only [ballSubStrict, ballSub, ballAddStrict_eq]

def ballMulStrict (x y : Ball) : Ball :=
  let m := Nat.shiftRight (Nat.mul x.2.1 y.2.1) 100
  let eNum := Nat.add (Nat.mul x.2.1 y.2.2) (Nat.mul (Nat.add y.2.1 y.2.2) x.2.2)
  (Bool.xor x.1 y.1, m, Nat.add 1 (Nat.shiftRight (Nat.add eNum Sm1) 100))

theorem ballMulStrict_eq (x y : Ball) : ballMulStrict x y = ballMul x y := by
  rcases x with ⟨xs, xm, xe⟩
  rcases y with ⟨ys, ym, ye⟩
  have hsh : ∀ n, Nat.shiftRight n 100 = Nat.div n S := shiftRight100_eq
  simp only [ballMulStrict, ballMul, hsh]

def ballBiasedDivStrict (bLo bHi bias den : Nat) : Ball :=
  let e := Nat.add 1 (Nat.div (Nat.add (Nat.sub bHi bLo) (Nat.sub den 1)) den)
  match Nat.ble bias bLo with
  | true => (false, Nat.div (Nat.sub bLo bias) den, e)
  | false => (true, Nat.div (Nat.sub bias bLo) den, e)

theorem ballBiasedDivStrict_eq (bLo bHi bias den : Nat) :
    ballBiasedDivStrict bLo bHi bias den = ballBiasedDiv bLo bHi bias den := rfl

def evalSegTripletBallStrict (tS : Int) (lg : Nat × Nat) : Ball × Ball × Ball :=
  let negT := match tS with | Int.ofNat _ => false | Int.negSucc _ => true
  let atVal := match tS with | Int.ofNat v => v | Int.negSucc v => Nat.add v 1
  match Nat.beq atVal 0 with
  | true => (ballZero, ballZero, ballZero)
  | false =>
    let t2m := Nat.shiftRight (Nat.mul atVal atVal) 100
    let t2B : Ball := (false, t2m, 1)
    let t3B := ballMulStrict t2B (negT, atVal, 0)
    let t4B := ballMulStrict t2B t2B
    let hkF := ballBiasedDivStrict (Nat.shiftRight lg.1 1) (Nat.shiftRight (Nat.add lg.2 1) 1) BIAS_34 1
    let ldF := ballBiasedDivStrict (Nat.mul 6 lg.1) (Nat.mul 6 lg.2) BIAS_LD6 36
    let lkF := ballBiasedDivStrict (Nat.mul 12 lg.1) (Nat.mul 12 lg.2) BIAS_LK12 288
    (ballMulStrict t2B hkF, ballMulStrict t3B ldF, ballMulStrict t4B lkF)

theorem evalSegTripletBallStrict_eq (tS : Int) (lg : Nat × Nat) :
    evalSegTripletBallStrict tS lg = evalSegTripletBall tS lg := by
  have hsh : ∀ n, Nat.shiftRight n 100 = Nat.div n S := shiftRight100_eq
  have hsh1 : ∀ n, Nat.shiftRight n 1 = Nat.div n 2 := shiftRight1_eq
  rcases lg with ⟨lg1, lg2⟩
  cases tS with
  | ofNat v =>
    simp only [evalSegTripletBallStrict, evalSegTripletBall,
      ballMulStrict_eq, ballBiasedDivStrict_eq, hsh, hsh1]
    cases Nat.beq v 0 <;> rfl
  | negSucc v =>
    simp only [evalSegTripletBallStrict, evalSegTripletBall,
      ballMulStrict_eq, ballBiasedDivStrict_eq, hsh, hsh1]
    cases Nat.beq (Nat.add v 1) 0 <;> rfl

def evalM2LEnergyStrict (A B : NodeData) : Option Iv :=
  match A.2.2.2.1 with
  | Int.negSucc _ => none
  | Int.ofNat hAN =>
    match B.2.2.2.1 with
    | Int.negSucc _ => none
    | Int.ofNat hBN =>
      let diff := Int.sub A.2.2.1 B.2.2.1
      let negA := match diff with | Int.ofNat _ => false | Int.negSucc _ => true
      let ad := match diff with | Int.ofNat v => v | Int.negSucc v => Nat.add v 1
      let hs := Nat.add hAN hBN
      match Nat.beq ad 0 with
      | true => none
      | false =>
        match Nat.ble (Nat.mul 5 ad) (Nat.mul 6 hs) with
        | true => none
        | false =>
          match A.2.2.2.2.1 with
          | Int.negSucc _ => none
          | Int.ofNat wAN =>
            match B.2.2.2.2.1 with
            | Int.negSucc _ => none
            | Int.ofNat wBN =>
              let adm1 := Nat.sub ad 1
              let rhoHi := Nat.div (Nat.add (Nat.mul S hs) adm1) ad
              match Nat.ble rhoHi Sm1 && Nat.ble wAN S && Nat.ble wBN S with
              | false => none
              | true =>
                match A.2.2.2.2.2 with
                | [ma0, ma1, ma2, ma3, ma4, ma5, ma6, ma7, ma8, ma9, ma10, ma11, ma12, ma13, ma14] =>
                  match B.2.2.2.2.2 with
                  | [mb0, mb1, mb2, mb3, mb4, mb5, mb6, mb7, mb8, mb9, mb10, mb11, mb12, mb13, mb14] =>
                    let shA := Nat.mul S hAN
                    let a1 := Nat.div shA ad
                    let aHi := cond (Nat.beq (Nat.mul a1 ad) shA) a1 (Nat.add a1 1)
                    let shB := Nat.mul S hBN
                    let b1 := Nat.div shB ad
                    let bHi := cond (Nat.beq (Nat.mul b1 ad) shB) b1 (Nat.add b1 1)
                    let a2H := mulCeilSStrict aHi aHi
                    let b2H := mulCeilSStrict bHi bHi
                    let abH := mulCeilSStrict aHi bHi
                    step3Stage2Strict A B
                                ad hs rhoHi a1 b1 a2H b2H abH negA
                                ma0 ma1 ma2 ma3 ma4 ma5 ma6 ma7 ma8 ma9 ma10 ma11 ma12 ma13 ma14
                                mb0 mb1 mb2 mb3 mb4 mb5 mb6 mb7 mb8 mb9 mb10 mb11 mb12 mb13 mb14
                  | _ => none
                | _ => none

theorem evalM2LEnergyStrict_eq (A B : NodeData) :
    evalM2LEnergyStrict A B = evalM2LEnergyFast A B := by
  rcases A with ⟨loA, hiA, mA, hA, wA, MA⟩
  rcases B with ⟨loB, hiB, mB, hB, wB, MB⟩
  unfold evalM2LEnergyStrict evalM2LEnergyFast evalM2LEnergyStep3Body
  cases hA with
  | negSucc _ => rfl
  | ofNat hAN =>
    cases hB with
    | negSucc _ => rfl
    | ofNat hBN =>
      dsimp only
      unfold intSignAbs
      cases Int.sub mA mB with
      | ofNat ad =>
        dsimp only
        cases had : Nat.beq ad 0 with
        | true => rfl
        | false =>
          cases Nat.ble (Nat.mul 5 ad) (Nat.mul 6 (Nat.add hAN hBN)) with
          | true => rfl
          | false =>
            cases wA with
            | negSucc _ => rfl
            | ofNat wAN =>
              cases wB with
              | negSucc _ => rfl
              | ofNat wBN =>
                dsimp only
                cases Nat.ble (Nat.div (Nat.add (Nat.mul S (Nat.add hAN hBN)) (Nat.sub ad 1)) ad) Sm1 &&
                      Nat.ble wAN S && Nat.ble wBN S with
                | false => rfl
                | true =>
                  rcases MA with _ | ⟨_, MA⟩; · rfl
                  rcases MA with _ | ⟨_, MA⟩; · rfl
                  rcases MA with _ | ⟨_, MA⟩; · rfl
                  rcases MA with _ | ⟨_, MA⟩; · rfl
                  rcases MA with _ | ⟨_, MA⟩; · rfl
                  rcases MA with _ | ⟨_, MA⟩; · rfl
                  rcases MA with _ | ⟨_, MA⟩; · rfl
                  rcases MA with _ | ⟨_, MA⟩; · rfl
                  rcases MA with _ | ⟨_, MA⟩; · rfl
                  rcases MA with _ | ⟨_, MA⟩; · rfl
                  rcases MA with _ | ⟨_, MA⟩; · rfl
                  rcases MA with _ | ⟨_, MA⟩; · rfl
                  rcases MA with _ | ⟨_, MA⟩; · rfl
                  rcases MA with _ | ⟨_, MA⟩; · rfl
                  rcases MA with _ | ⟨_, MA⟩; · rfl
                  cases MA with
                  | cons _ _ => rfl
                  | nil =>
                    cases MB with | nil => rfl | cons _ MB =>
                    cases MB with | nil => rfl | cons _ MB =>
                    cases MB with | nil => rfl | cons _ MB =>
                    cases MB with | nil => rfl | cons _ MB =>
                    cases MB with | nil => rfl | cons _ MB =>
                    cases MB with | nil => rfl | cons _ MB =>
                    cases MB with | nil => rfl | cons _ MB =>
                    cases MB with | nil => rfl | cons _ MB =>
                    cases MB with | nil => rfl | cons _ MB =>
                    cases MB with | nil => rfl | cons _ MB =>
                    cases MB with | nil => rfl | cons _ MB =>
                    cases MB with | nil => rfl | cons _ MB =>
                    cases MB with | nil => rfl | cons _ MB =>
                    cases MB with | nil => rfl | cons _ MB =>
                    cases MB with | nil => rfl | cons _ MB =>
                    cases MB with
                    | cons _ _ => rfl
                    | nil =>
                      have haHi := ceilDiv_of_floorDiv (Nat.mul S hAN) ad had
                      have hbHi := ceilDiv_of_floorDiv (Nat.mul S hBN) ad had
                      dsimp only
                      rw [haHi, hbHi]
                      simp only [mulCeilSStrict_eq, step3Stage2Strict_eq]
      | negSucc v =>
        dsimp only
        cases had : Nat.beq (Nat.add v 1) 0 with
        | true => rfl
        | false =>
          cases Nat.ble (Nat.mul 5 (Nat.add v 1)) (Nat.mul 6 (Nat.add hAN hBN)) with
          | true => rfl
          | false =>
            cases wA with
            | negSucc _ => rfl
            | ofNat wAN =>
              cases wB with
              | negSucc _ => rfl
              | ofNat wBN =>
                dsimp only
                cases Nat.ble (Nat.div (Nat.add (Nat.mul S (Nat.add hAN hBN)) (Nat.sub (Nat.add v 1) 1)) (Nat.add v 1)) Sm1 &&
                      Nat.ble wAN S && Nat.ble wBN S with
                | false => rfl
                | true =>
                  rcases MA with _ | ⟨_, MA⟩; · rfl
                  rcases MA with _ | ⟨_, MA⟩; · rfl
                  rcases MA with _ | ⟨_, MA⟩; · rfl
                  rcases MA with _ | ⟨_, MA⟩; · rfl
                  rcases MA with _ | ⟨_, MA⟩; · rfl
                  rcases MA with _ | ⟨_, MA⟩; · rfl
                  rcases MA with _ | ⟨_, MA⟩; · rfl
                  rcases MA with _ | ⟨_, MA⟩; · rfl
                  rcases MA with _ | ⟨_, MA⟩; · rfl
                  rcases MA with _ | ⟨_, MA⟩; · rfl
                  rcases MA with _ | ⟨_, MA⟩; · rfl
                  rcases MA with _ | ⟨_, MA⟩; · rfl
                  rcases MA with _ | ⟨_, MA⟩; · rfl
                  rcases MA with _ | ⟨_, MA⟩; · rfl
                  rcases MA with _ | ⟨_, MA⟩; · rfl
                  cases MA with
                  | cons _ _ => rfl
                  | nil =>
                    cases MB with | nil => rfl | cons _ MB =>
                    cases MB with | nil => rfl | cons _ MB =>
                    cases MB with | nil => rfl | cons _ MB =>
                    cases MB with | nil => rfl | cons _ MB =>
                    cases MB with | nil => rfl | cons _ MB =>
                    cases MB with | nil => rfl | cons _ MB =>
                    cases MB with | nil => rfl | cons _ MB =>
                    cases MB with | nil => rfl | cons _ MB =>
                    cases MB with | nil => rfl | cons _ MB =>
                    cases MB with | nil => rfl | cons _ MB =>
                    cases MB with | nil => rfl | cons _ MB =>
                    cases MB with | nil => rfl | cons _ MB =>
                    cases MB with | nil => rfl | cons _ MB =>
                    cases MB with | nil => rfl | cons _ MB =>
                    cases MB with | nil => rfl | cons _ MB =>
                    cases MB with
                    | cons _ _ => rfl
                    | nil =>
                      have haHi := ceilDiv_of_floorDiv (Nat.mul S hAN) (Nat.add v 1) had
                      have hbHi := ceilDiv_of_floorDiv (Nat.mul S hBN) (Nat.add v 1) had
                      dsimp only
                      rw [haHi, hbHi]
                      simp only [mulCeilSStrict_eq, step3Stage2Strict_eq]

end Trace86.Fmm

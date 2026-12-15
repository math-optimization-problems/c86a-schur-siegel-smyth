module

public import Trace86.FmmNatFast
public import Trace86.FmmPureNat
public import Trace86.FmmPanelStep2

@[expose] public section

namespace Trace86.Fmm

open AuxCore

def E_M2_THR : Nat := 280000000000000

def M_E10 : Nat := 10633823966279326983230456482242756608
def M2_E10 : Nat := 113078212145816597093331040047546785012958969400039613319782796882727665664
def B_E10 : Nat := 14474011154664524427946373126085988481658748083205070504932198000989141204992

def M_E14 : Nat := 348449143727040986586495598010130648530944
def M2_E14 : Nat := 121416805764108066932466369176469931665150427440758720078238275608681517825325531136
def B_E14 : Nat := 15541351137805832567355695254588151253139254712417116170014499277911234281641667985408

def ivAbsHiNat (x : Iv) : Nat :=
  let a := x.1.natAbs
  let b := x.2.natAbs
  match Nat.ble a b with | true => b | false => a

def ivWidthNat (x : Iv) : Nat :=
  match x.1, x.2 with
  | Int.ofNat a, Int.ofNat b => Nat.sub b a
  | Int.negSucc a, Int.negSucc b => Nat.sub a b
  | Int.negSucc a, Int.ofNat b => Nat.add (Nat.add a 1) b
  | Int.ofNat a, Int.negSucc b => Nat.add (Nat.add b 1) a

def maxNat (a b : Nat) : Nat :=
  match Nat.ble a b with | true => b | false => a

def mulCeilS (x y : Nat) : Nat :=
  Nat.div (Nat.add Sm1 (Nat.mul x y)) S

def mulFloorS (x y : Nat) : Nat :=
  Nat.div (Nat.mul x y) S

def mkScaled1Int (l : Int) (p : Nat) (neg : Bool) : Int :=
  let v := intDivPos (Int.mul l (Int.ofNat p)) S
  match neg with | false => v | true => Int.neg v

def bias0E1Nat (M w : Nat) (l : Int) : Nat × Nat :=
  match l with
  | Int.ofNat a =>
    let mag := Nat.mul w a
    (Nat.sub mag M, Nat.add M mag)
  | Int.negSucc a =>
    let mag := Nat.mul w (Nat.add a 1)
    (Nat.sub mag M, Nat.sub M mag)

def biasScaledE1Nat (M w p : Nat) (neg : Bool) (l : Int) : Nat × Nat :=
  match l with
  | Int.ofNat a =>
    let mag := Nat.mul w (Nat.div (Nat.mul a p) S)
    match neg with
    | false => (Nat.sub mag M, Nat.add M mag)
    | true => (Nat.sub mag M, Nat.sub M mag)
  | Int.negSucc a =>
    let mag := Nat.mul w (Nat.div (Nat.mul (Nat.add a 1) p) S)
    match neg with
    | false => (Nat.sub mag M, Nat.sub M mag)
    | true => (Nat.sub mag M, Nat.add M mag)

def e1NatStep (M M2k Dk w sA sB : Nat) : Nat × Nat :=
  let pos := Nat.add w M2k
  let neg := Nat.mul M (Nat.add sA sB)
  match Nat.ble neg pos with
  | true => (Nat.div (Nat.sub pos neg) Dk, 0)
  | false => (0, Nat.div (Nat.sub neg pos) Dk)

def biasE1Int (M w : Nat) (c : Int) : Nat × Nat :=
  let prod := Int.mul (Int.ofNat w) c
  match Int.add prod (Int.ofNat M) with
  | Int.negSucc _ => (1, 0)
  | Int.ofNat v =>
    match Nat.ble v (Nat.mul 2 M) with
    | true => (0, v)
    | false => (1, 0)

def e1IntStep (M M2k Dk w sA sB : Nat) : Int :=
  let sum := Int.sub (Int.add (Int.ofNat w) (Int.ofNat M2k)) (Int.ofNat (Nat.mul M (Nat.add sA sB)))
  intDivPos sum Dk

def evalSegAdjNat (getKnot : Nat → Int) (getHeight getSlope : Nat → Iv) (k1 : Nat) : Iv :=
  let k2 := Nat.add k1 1
  let a1 := getKnot k1; let b1 := getKnot k2; let b2 := getKnot (Nat.add k2 1)
  let u1 := getHeight k1; let v1 := getHeight k2; let v2 := getHeight (Nat.add k2 1)
  let m1 := getSlope k1; let m2 := getSlope k2
  let taA := Int.sub a1 b1; let tbB := Int.sub b1 b2; let taB := Int.sub a1 b2
  let aaA := taA.natAbs; let abB := tbB.natAbs; let aaB := taB.natAbs
  let lgaA := match Nat.beq aaA 0 with | true => (0, 0) | false => logDivBiased aaA S
  let lgbB := match Nat.beq abB 0 with
    | true => (0, 0)
    | false => match Nat.beq abB aaA with | true => lgaA | false => logDivBiased abB S
  let lgaB := match Nat.beq aaB 0 with
    | true => (0, 0)
    | false => match Nat.beq aaB aaA with
      | true => lgaA
      | false => match Nat.beq aaB abB with | true => lgbB | false => logDivBiased aaB S
  let (hkaA, ldaA, lkaA) := evalSegTripletBiased taA lgaA
  let (hkbB, ldbB, lkbB) := evalSegTripletBiased tbB lgbB
  let (hkaB, ldaB, lkaB) := evalSegTripletBiased taB lgaB
  let iHda := ivNeg (ivSub (ivMul u1 hkaA) (ivMul m1 ldaA))
  let iHka := ivNeg (ivSub (ivMul u1 ldaA) (ivMul m1 lkaA))
  let iHdb := ivSub (ivSub (ivMul v1 hkbB) (ivMul m1 ldbB)) (ivSub (ivMul u1 hkaB) (ivMul m1 ldaB))
  let iHkb := ivSub (ivSub (ivMul v1 ldbB) (ivMul m1 lkbB)) (ivSub (ivMul u1 ldaB) (ivMul m1 lkaB))
  ivAdd (ivSub (ivMul v1 iHda) (ivMul v2 iHdb)) (ivMul m2 (ivSub iHka iHkb))

abbrev Ball := Bool × Nat × Nat

def ballZero : Ball := (false, 0, 0)

def ivToBall (x : Iv) : Ball :=
  match x.1, x.2 with
  | Int.ofNat a, Int.ofNat b => (false, a, Nat.sub b a)
  | Int.negSucc a, Int.negSucc b => (true, Nat.add b 1, Nat.sub a b)
  | Int.negSucc a, Int.ofNat b => (false, 0, maxNat (Nat.add a 1) b)
  | Int.ofNat _, Int.negSucc _ => (false, 0, 0)

def ballToIv (x : Ball) : Iv :=
  match x.1 with
  | false => (Int.sub (Int.ofNat x.2.1) (Int.ofNat x.2.2), Int.ofNat (Nat.add x.2.1 x.2.2))
  | true => (Int.negOfNat (Nat.add x.2.1 x.2.2), Int.sub (Int.ofNat x.2.2) (Int.ofNat x.2.1))

def ballNeg (x : Ball) : Ball := (!x.1, x.2.1, x.2.2)

def ballAdd (x y : Ball) : Ball :=
  let e := Nat.add x.2.2 y.2.2
  match Bool.xor x.1 y.1 with
  | false => (x.1, Nat.add x.2.1 y.2.1, e)
  | true =>
    match Nat.ble y.2.1 x.2.1 with
    | true => (x.1, Nat.sub x.2.1 y.2.1, e)
    | false => (y.1, Nat.sub y.2.1 x.2.1, e)

def ballSub (x y : Ball) : Ball := ballAdd x (!y.1, y.2.1, y.2.2)

def ballMul (x y : Ball) : Ball :=
  let m := Nat.div (Nat.mul x.2.1 y.2.1) S
  let eNum := Nat.add (Nat.mul x.2.1 y.2.2) (Nat.mul (Nat.add y.2.1 y.2.2) x.2.2)
  (Bool.xor x.1 y.1, m, Nat.add 1 (Nat.div (Nat.add eNum Sm1) S))

def ballBiasedDiv (bLo bHi bias den : Nat) : Ball :=
  let e := Nat.add 1 (Nat.div (Nat.add (Nat.sub bHi bLo) (Nat.sub den 1)) den)
  match Nat.ble bias bLo with
  | true => (false, Nat.div (Nat.sub bLo bias) den, e)
  | false => (true, Nat.div (Nat.sub bias bLo) den, e)

def evalSegTripletBall (tS : Int) (lg : Nat × Nat) : Ball × Ball × Ball :=
  let (negT, atVal) := match tS with | Int.ofNat v => (false, v) | Int.negSucc v => (true, Nat.add v 1)
  match Nat.beq atVal 0 with
  | true => (ballZero, ballZero, ballZero)
  | false =>
    let t2B : Ball := (false, Nat.div (Nat.mul atVal atVal) S, 1)
    let t3B := ballMul t2B (negT, atVal, 0)
    let t4B := ballMul t2B t2B
    let hkF := ballBiasedDiv (Nat.div lg.1 2) (Nat.div (Nat.add lg.2 1) 2) BIAS_34 1
    let ldF := ballBiasedDiv (Nat.mul 6 lg.1) (Nat.mul 6 lg.2) BIAS_LD6 36
    let lkF := ballBiasedDiv (Nat.mul 12 lg.1) (Nat.mul 12 lg.2) BIAS_LK12 288
    (ballMul t2B hkF, ballMul t3B ldF, ballMul t4B lkF)

def evalSegAdjBall (getKnot : Nat → Int) (getHeight getSlope : Nat → Iv) (k1 : Nat) : Iv :=
  let k2 := Nat.add k1 1
  let a1 := getKnot k1; let b1 := getKnot k2; let b2 := getKnot (Nat.add k2 1)
  let u1 := ivToBall (getHeight k1); let v1 := ivToBall (getHeight k2); let v2 := ivToBall (getHeight (Nat.add k2 1))
  let m1 := ivToBall (getSlope k1); let m2 := ivToBall (getSlope k2)
  let taA := Int.sub a1 b1; let tbB := Int.sub b1 b2; let taB := Int.sub a1 b2
  let aaA := taA.natAbs; let abB := tbB.natAbs; let aaB := taB.natAbs
  let lgaA := match Nat.beq aaA 0 with | true => (0, 0) | false => logDivBiased aaA S
  let lgbB := match Nat.beq abB 0 with
    | true => (0, 0)
    | false => match Nat.beq abB aaA with | true => lgaA | false => logDivBiased abB S
  let lgaB := match Nat.beq aaB 0 with
    | true => (0, 0)
    | false => match Nat.beq aaB aaA with
      | true => lgaA
      | false => match Nat.beq aaB abB with | true => lgbB | false => logDivBiased aaB S
  let (hkaA, ldaA, lkaA) := evalSegTripletBall taA lgaA
  let (hkbB, ldbB, lkbB) := evalSegTripletBall tbB lgbB
  let (hkaB, ldaB, lkaB) := evalSegTripletBall taB lgaB
  let iHda := ballSub (ballMul m1 ldaA) (ballMul u1 hkaA)
  let iHka := ballSub (ballMul m1 lkaA) (ballMul u1 ldaA)
  let iHdb := ballSub (ballSub (ballMul v1 hkbB) (ballMul m1 ldbB)) (ballSub (ballMul u1 hkaB) (ballMul m1 ldaB))
  let iHkb := ballSub (ballSub (ballMul v1 ldbB) (ballMul m1 lkbB)) (ballSub (ballMul u1 ldaB) (ballMul m1 lkaB))
  ballToIv (ballAdd (ballSub (ballMul v1 iHda) (ballMul v2 iHdb)) (ballMul m2 (ballSub iHka iHkb)))

def evalSegPairBall (getKnot : Nat → Int) (getHeight getSlope : Nat → Iv) (k1 k2 : Nat) : Iv :=
  match Nat.beq k1 k2 with
  | true =>
    let a1 := getKnot k1; let b1 := getKnot (Nat.add k1 1)
    let u1 := getHeight k1; let v1 := getHeight (Nat.add k1 1)
    match evalSegSelfNat a1 b1 u1 v1 with
    | some r => r
    | none => evalSegPairFast getKnot getHeight getSlope k1 k2
  | false =>
    let a1 := getKnot k1; let b1 := getKnot (Nat.add k1 1)
    let a2 := getKnot k2; let b2 := getKnot (Nat.add k2 1)
    let u1 := ivToBall (getHeight k1); let v1 := ivToBall (getHeight (Nat.add k1 1)); let m1 := ivToBall (getSlope k1)
    let u2 := ivToBall (getHeight k2); let v2 := ivToBall (getHeight (Nat.add k2 1)); let m2 := ivToBall (getSlope k2)
    let tbA := Int.sub b1 a2; let taA := Int.sub a1 a2
    let tbB := Int.sub b1 b2; let taB := Int.sub a1 b2
    let abA := tbA.natAbs; let aaA := taA.natAbs; let abB := tbB.natAbs; let aaB := taB.natAbs
    let lgbA := match Nat.beq abA 0 with | true => (0, 0) | false => logDivBiased abA S
    let lgaA := match Nat.beq aaA 0 with | true => (0, 0) | false => logDivBiased aaA S
    let lgbB := match Nat.beq abB 0 with
      | true => (0, 0)
      | false => match Nat.beq abB abA with
        | true => lgbA
        | false => match Nat.beq abB aaA with | true => lgaA | false => logDivBiased abB S
    let lgaB := match Nat.beq aaB 0 with
      | true => (0, 0)
      | false => match Nat.beq aaB abA with
        | true => lgbA
        | false => match Nat.beq aaB aaA with
          | true => lgaA
          | false => match Nat.beq aaB abB with | true => lgbB | false => logDivBiased aaB S
    let (hkbA, ldbA, lkbA) := evalSegTripletBall tbA lgbA
    let (hkaA, ldaA, lkaA) := evalSegTripletBall taA lgaA
    let (hkbB, ldbB, lkbB) := evalSegTripletBall tbB lgbB
    let (hkaB, ldaB, lkaB) := evalSegTripletBall taB lgaB
    let iHda := ballSub (ballSub (ballMul v1 hkbA) (ballMul m1 ldbA)) (ballSub (ballMul u1 hkaA) (ballMul m1 ldaA))
    let iHka := ballSub (ballSub (ballMul v1 ldbA) (ballMul m1 lkbA)) (ballSub (ballMul u1 ldaA) (ballMul m1 lkaA))
    let iHdb := ballSub (ballSub (ballMul v1 hkbB) (ballMul m1 ldbB)) (ballSub (ballMul u1 hkaB) (ballMul m1 ldaB))
    let iHkb := ballSub (ballSub (ballMul v1 ldbB) (ballMul m1 lkbB)) (ballSub (ballMul u1 ldaB) (ballMul m1 lkaB))
    ballToIv (ballAdd (ballSub (ballMul u2 iHda) (ballMul v2 iHdb)) (ballMul m2 (ballSub iHka iHkb)))

def evalSegPairFast3 (getKnot : Nat → Int) (getHeight getSlope : Nat → Iv) (k1 k2 : Nat) : Iv :=
  match Nat.beq k2 (Nat.add k1 1) with
  | true => evalSegAdjBall getKnot getHeight getSlope k1
  | false => evalSegPairBall getKnot getHeight getSlope k1 k2

def energyTailFromVar (v rp rhoHi P : Nat) : Nat :=
  let vr := mulCeilS v rp
  let den := Nat.mul (Nat.add P 1) (Nat.sub S rhoHi)
  Nat.div (Nat.add (Nat.mul S vr) (Nat.sub den 1)) den

def finishEnergy1Int (ad : Nat) (mA0 mB0 : Iv) (ser : Int) (totErr : Nat) : Iv :=
  match logDivBiased ad S with
  | (lg1, lg2) =>
    match mA0, mB0 with
    | (Int.ofNat aLo, Int.ofNat aHi), (Int.ofNat bLo, Int.ofNat bHi) =>
      let abLo := Nat.div (Nat.mul aLo bLo) S
      let abHi := Nat.div (Nat.add (Nat.mul aHi bHi) Sm1) S
      let accLo :=
        match Nat.ble LOG_BIAS lg1 with
        | true => Int.ofNat (Nat.div (Nat.mul (Nat.sub lg1 LOG_BIAS) abLo) S)
        | false => Int.negOfNat (Nat.div (Nat.add (Nat.mul (Nat.sub LOG_BIAS lg1) abHi) Sm1) S)
      let accHi :=
        match Nat.ble LOG_BIAS lg2 with
        | true => Int.ofNat (Nat.div (Nat.add (Nat.mul (Nat.sub lg2 LOG_BIAS) abHi) Sm1) S)
        | false => Int.negOfNat (Nat.div (Nat.mul (Nat.sub LOG_BIAS lg2) abLo) S)
      let eI := Int.ofNat totErr
      (Int.sub (Int.add accLo ser) eI, Int.add (Int.add accHi ser) eI)
    | _, _ =>
      let lgIv : Iv := (Int.sub (Int.ofNat lg1) (Int.ofNat LOG_BIAS),
                        Int.sub (Int.ofNat lg2) (Int.ofNat LOG_BIAS))
      let acc0 := ivMul lgIv (ivMul mA0 mB0)
      let eI := Int.ofNat totErr
      (Int.sub (Int.add acc0.1 ser) eI, Int.add (Int.add acc0.2 ser) eI)

def intToSN (x : Int) : Bool × Nat :=
  match x with
  | Int.ofNat a => (false, a)
  | Int.negSucc a => (true, Nat.add a 1)

def mkScaledSN (l : Int) (p : Nat) (neg : Bool) : Bool × Nat :=
  match l with
  | Int.ofNat a => (neg, Nat.div (Nat.mul a p) S)
  | Int.negSucc a => (!neg, Nat.div (Nat.mul (Nat.add a 1) p) S)

def addSNProd (acc : Nat × Nat) (a b : Bool × Nat) : Nat × Nat :=
  let v := Nat.mul a.2 b.2
  match Bool.xor a.1 b.1 with
  | false => (Nat.add acc.1 v, acc.2)
  | true => (acc.1, Nat.add acc.2 v)

def addSNProdC (acc : Nat × Nat) (c : Nat) (a b : Bool × Nat) : Nat × Nat :=
  let v := Nat.mul c (Nat.mul a.2 b.2)
  match Bool.xor a.1 b.1 with
  | false => (Nat.add acc.1 v, acc.2)
  | true => (acc.1, Nat.add acc.2 v)

def divPosDiffPN (pn : Nat × Nat) (d : Nat) : Nat × Nat :=
  match Nat.ble pn.2 pn.1 with
  | true => (Nat.div (Nat.sub pn.1 pn.2) d, 0)
  | false => (0, Nat.div (Nat.sub pn.2 pn.1) d)

def evalSeriesNatP2 (a0 a1 a2 b0 b1 b2 : Bool × Nat) : Int :=
  let t1 := divPosDiffPN (addSNProd (addSNProd (0, 0) a1 b0) a0 b1) S
  let t2 := divPosDiffPN (addSNProd (addSNProdC (addSNProd (0, 0) a2 b0) 2 a1 b1) a0 b2) (Nat.mul 2 S)
  Int.sub (Int.ofNat (Nat.add t1.1 t2.2)) (Int.ofNat (Nat.add t1.2 t2.1))

def evalSeriesNatP4 (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : Bool × Nat) : Int :=
  let t1 := divPosDiffPN (addSNProd (addSNProd (0, 0) a1 b0) a0 b1) S
  let t2 := divPosDiffPN (addSNProd (addSNProdC (addSNProd (0, 0) a2 b0) 2 a1 b1) a0 b2) (Nat.mul 2 S)
  let t3 := divPosDiffPN (addSNProd (addSNProdC (addSNProdC (addSNProd (0, 0) a3 b0) 3 a2 b1) 3 a1 b2) a0 b3) (Nat.mul 3 S)
  let t4 := divPosDiffPN (addSNProd (addSNProdC (addSNProdC (addSNProdC (addSNProd (0, 0) a4 b0) 4 a3 b1) 6 a2 b2) 4 a1 b3) a0 b4) (Nat.mul 4 S)
  let pos := Nat.add (Nat.add t1.1 t3.1) (Nat.add t2.2 t4.2)
  let neg := Nat.add (Nat.add t1.2 t3.2) (Nat.add t2.1 t4.1)
  Int.sub (Int.ofNat pos) (Int.ofNat neg)

def evalSeriesNatP6 (a0 a1 a2 a3 a4 a5 a6 b0 b1 b2 b3 b4 b5 b6 : Bool × Nat) : Int :=
  let t1 := divPosDiffPN (addSNProd (addSNProd (0, 0) a1 b0) a0 b1) S
  let t2 := divPosDiffPN (addSNProd (addSNProdC (addSNProd (0, 0) a2 b0) 2 a1 b1) a0 b2) (Nat.mul 2 S)
  let t3 := divPosDiffPN (addSNProd (addSNProdC (addSNProdC (addSNProd (0, 0) a3 b0) 3 a2 b1) 3 a1 b2) a0 b3) (Nat.mul 3 S)
  let t4 := divPosDiffPN (addSNProd (addSNProdC (addSNProdC (addSNProdC (addSNProd (0, 0) a4 b0) 4 a3 b1) 6 a2 b2) 4 a1 b3) a0 b4) (Nat.mul 4 S)
  let t5 := divPosDiffPN (addSNProd (addSNProdC (addSNProdC (addSNProdC (addSNProdC (addSNProd (0, 0) a5 b0) 5 a4 b1) 10 a3 b2) 10 a2 b3) 5 a1 b4) a0 b5) (Nat.mul 5 S)
  let t6 := divPosDiffPN (addSNProd (addSNProdC (addSNProdC (addSNProdC (addSNProdC (addSNProdC (addSNProd (0, 0) a6 b0) 6 a5 b1) 15 a4 b2) 20 a3 b3) 15 a2 b4) 6 a1 b5) a0 b6) (Nat.mul 6 S)
  let pos := Nat.add (Nat.add t1.1 (Nat.add t3.1 t5.1)) (Nat.add t2.2 (Nat.add t4.2 t6.2))
  let neg := Nat.add (Nat.add t1.2 (Nat.add t3.2 t5.2)) (Nat.add t2.1 (Nat.add t4.1 t6.1))
  Int.sub (Int.ofNat pos) (Int.ofNat neg)

def evalSeries1IntP2 (cA0 cA1 cA2 cB0 cB1 cB2 : Int) : Int :=
  let t1 := Int.add (Int.mul cA1 cB0) (Int.mul cA0 cB1)
  let t2 := Int.add (Int.mul cA2 cB0) (Int.add (Int.mul 2 (Int.mul cA1 cB1)) (Int.mul cA0 cB2))
  Int.sub (intDivPos t1 S) (intDivPos t2 (Nat.mul 2 S))

def evalSeries1IntP4 (cA0 cA1 cA2 cA3 cA4 cB0 cB1 cB2 cB3 cB4 : Int) : Int :=
  let t1 := Int.add (Int.mul cA1 cB0) (Int.mul cA0 cB1)
  let t2 := Int.add (Int.mul cA2 cB0) (Int.add (Int.mul 2 (Int.mul cA1 cB1)) (Int.mul cA0 cB2))
  let t3 := Int.add (Int.mul cA3 cB0) (Int.add (Int.mul 3 (Int.mul cA2 cB1))
            (Int.add (Int.mul 3 (Int.mul cA1 cB2)) (Int.mul cA0 cB3)))
  let t4 := Int.add (Int.mul cA4 cB0) (Int.add (Int.mul 4 (Int.mul cA3 cB1))
            (Int.add (Int.mul 6 (Int.mul cA2 cB2)) (Int.add (Int.mul 4 (Int.mul cA1 cB3)) (Int.mul cA0 cB4))))
  Int.add (Int.sub (intDivPos t1 S) (intDivPos t2 (Nat.mul 2 S)))
          (Int.sub (intDivPos t3 (Nat.mul 3 S)) (intDivPos t4 (Nat.mul 4 S)))

def evalSeries1IntP6 (cA0 cA1 cA2 cA3 cA4 cA5 cA6 cB0 cB1 cB2 cB3 cB4 cB5 cB6 : Int) : Int :=
  let s14 := evalSeries1IntP4 cA0 cA1 cA2 cA3 cA4 cB0 cB1 cB2 cB3 cB4
  let t5 := Int.add (Int.mul cA5 cB0) (Int.add (Int.mul 5 (Int.mul cA4 cB1))
            (Int.add (Int.mul 10 (Int.mul cA3 cB2)) (Int.add (Int.mul 10 (Int.mul cA2 cB3))
            (Int.add (Int.mul 5 (Int.mul cA1 cB4)) (Int.mul cA0 cB5)))))
  let t6 := Int.add (Int.mul cA6 cB0) (Int.add (Int.mul 6 (Int.mul cA5 cB1))
            (Int.add (Int.mul 15 (Int.mul cA4 cB2)) (Int.add (Int.mul 20 (Int.mul cA3 cB3))
            (Int.add (Int.mul 15 (Int.mul cA2 cB4)) (Int.add (Int.mul 6 (Int.mul cA1 cB5)) (Int.mul cA0 cB6))))))
  Int.add s14 (Int.sub (intDivPos t5 (Nat.mul 5 S)) (intDivPos t6 (Nat.mul 6 S)))

def pack1NatE10 (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Nat) (neg : Bool)
    (l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 : Int) :
    Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat :=
  let q0 := bias0E1Nat M_E10 3628800 l0
  let q1 := biasScaledE1Nat M_E10 3628800 a1 neg l1
  let q2 := biasScaledE1Nat M_E10 1814400 a2 false l2
  let q3 := biasScaledE1Nat M_E10 604800 a3 neg l3
  let q4 := biasScaledE1Nat M_E10 151200 a4 false l4
  let q5 := biasScaledE1Nat M_E10 30240 a5 neg l5
  let q6 := biasScaledE1Nat M_E10 5040 a6 false l6
  let q7 := biasScaledE1Nat M_E10 720 a7 neg l7
  let q8 := biasScaledE1Nat M_E10 90 a8 false l8
  let q9 := biasScaledE1Nat M_E10 10 a9 neg l9
  let q10 := biasScaledE1Nat M_E10 1 a10 false l10
  let bad := Nat.add q0.1 (Nat.add q1.1 (Nat.add q2.1 (Nat.add q3.1 (Nat.add q4.1
    (Nat.add q5.1 (Nat.add q6.1 (Nat.add q7.1 (Nat.add q8.1 (Nat.add q9.1 q10.1)))))))))
  let p := Nat.add q0.2 (Nat.mul B_E10 (Nat.add q1.2 (Nat.mul B_E10 (Nat.add q2.2
    (Nat.mul B_E10 (Nat.add q3.2 (Nat.mul B_E10 (Nat.add q4.2 (Nat.mul B_E10 (Nat.add q5.2
    (Nat.mul B_E10 (Nat.add q6.2 (Nat.mul B_E10 (Nat.add q7.2 (Nat.mul B_E10 (Nat.add q8.2
    (Nat.mul B_E10 (Nat.add q9.2 (Nat.mul B_E10 q10.2)))))))))))))))))))
  let s1 := Nat.add q0.2 q1.2
  let s2 := Nat.add s1 q2.2
  let s3 := Nat.add s2 q3.2
  let s4 := Nat.add s3 q4.2
  let s5 := Nat.add s4 q5.2
  let s6 := Nat.add s5 q6.2
  let s7 := Nat.add s6 q7.2
  let s8 := Nat.add s7 q8.2
  let s9 := Nat.add s8 q9.2
  let s10 := Nat.add s9 q10.2
  (bad, p, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10)

def unpack1IntE10 (pAB sA1 sA2 sA3 sA4 sA5 sA6 sA7 sA8 sA9 sA10
    sB1 sB2 sB3 sB4 sB5 sB6 sB7 sB8 sB9 sB10 : Nat) : Int :=
  let p1 := Nat.div pAB B_E10
  let t1 := e1NatStep M_E10 (Nat.mul 2 M2_E10) 16692663247535031994686407343846394429440000 (Nat.mod p1 B_E10) sA1 sB1
  let p2 := Nat.div p1 B_E10
  let t2 := e1NatStep M_E10 (Nat.mul 3 M2_E10) 16692663247535031994686407343846394429440000 (Nat.mod p2 B_E10) sA2 sB2
  let p3 := Nat.div p2 B_E10
  let t3 := e1NatStep M_E10 (Nat.mul 4 M2_E10) 8346331623767515997343203671923197214720000 (Nat.mod p3 B_E10) sA3 sB3
  let p4 := Nat.div p3 B_E10
  let t4 := e1NatStep M_E10 (Nat.mul 5 M2_E10) 2782110541255838665781067890641065738240000 (Nat.mod p4 B_E10) sA4 sB4
  let p5 := Nat.div p4 B_E10
  let t5 := e1NatStep M_E10 (Nat.mul 6 M2_E10) 695527635313959666445266972660266434560000 (Nat.mod p5 B_E10) sA5 sB5
  let p6 := Nat.div p5 B_E10
  let t6 := e1NatStep M_E10 (Nat.mul 7 M2_E10) 139105527062791933289053394532053286912000 (Nat.mod p6 B_E10) sA6 sB6
  let p7 := Nat.div p6 B_E10
  let t7 := e1NatStep M_E10 (Nat.mul 8 M2_E10) 23184254510465322214842232422008881152000 (Nat.mod p7 B_E10) sA7 sB7
  let p8 := Nat.div p7 B_E10
  let t8 := e1NatStep M_E10 (Nat.mul 9 M2_E10) 3312036358637903173548890346001268736000 (Nat.mod p8 B_E10) sA8 sB8
  let p9 := Nat.div p8 B_E10
  let t9 := e1NatStep M_E10 (Nat.mul 10 M2_E10) 414004544829737896693611293250158592000 (Nat.mod p9 B_E10) sA9 sB9
  let p10 := Nat.div p9 B_E10
  let t10 := e1NatStep M_E10 (Nat.mul 11 M2_E10) 46000504981081988521512365916684288000 (Nat.mod p10 B_E10) sA10 sB10
  let pos := Nat.add (Nat.add t1.1 (Nat.add t3.1 (Nat.add t5.1 (Nat.add t7.1 t9.1))))
                     (Nat.add t2.2 (Nat.add t4.2 (Nat.add t6.2 (Nat.add t8.2 t10.2))))
  let neg := Nat.add (Nat.add t1.2 (Nat.add t3.2 (Nat.add t5.2 (Nat.add t7.2 t9.2))))
                     (Nat.add t2.1 (Nat.add t4.1 (Nat.add t6.1 (Nat.add t8.1 t10.1))))
  Int.sub (Int.ofNat pos) (Int.ofNat neg)

def pack1NatE14 (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : Nat) (neg : Bool)
    (l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 : Int) :
    Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat :=
  let q0 := bias0E1Nat M_E14 87178291200 l0
  let q1 := biasScaledE1Nat M_E14 87178291200 a1 neg l1
  let q2 := biasScaledE1Nat M_E14 43589145600 a2 false l2
  let q3 := biasScaledE1Nat M_E14 14529715200 a3 neg l3
  let q4 := biasScaledE1Nat M_E14 3632428800 a4 false l4
  let q5 := biasScaledE1Nat M_E14 726485760 a5 neg l5
  let q6 := biasScaledE1Nat M_E14 121080960 a6 false l6
  let q7 := biasScaledE1Nat M_E14 17297280 a7 neg l7
  let q8 := biasScaledE1Nat M_E14 2162160 a8 false l8
  let q9 := biasScaledE1Nat M_E14 240240 a9 neg l9
  let q10 := biasScaledE1Nat M_E14 24024 a10 false l10
  let q11 := biasScaledE1Nat M_E14 2184 a11 neg l11
  let q12 := biasScaledE1Nat M_E14 182 a12 false l12
  let q13 := biasScaledE1Nat M_E14 14 a13 neg l13
  let q14 := biasScaledE1Nat M_E14 1 a14 false l14
  let bad := Nat.add q0.1 (Nat.add q1.1 (Nat.add q2.1 (Nat.add q3.1 (Nat.add q4.1
    (Nat.add q5.1 (Nat.add q6.1 (Nat.add q7.1 (Nat.add q8.1 (Nat.add q9.1
    (Nat.add q10.1 (Nat.add q11.1 (Nat.add q12.1 (Nat.add q13.1 q14.1)))))))))))))
  let p := Nat.add q0.2 (Nat.mul B_E14 (Nat.add q1.2 (Nat.mul B_E14 (Nat.add q2.2
    (Nat.mul B_E14 (Nat.add q3.2 (Nat.mul B_E14 (Nat.add q4.2 (Nat.mul B_E14 (Nat.add q5.2
    (Nat.mul B_E14 (Nat.add q6.2 (Nat.mul B_E14 (Nat.add q7.2 (Nat.mul B_E14 (Nat.add q8.2
    (Nat.mul B_E14 (Nat.add q9.2 (Nat.mul B_E14 (Nat.add q10.2 (Nat.mul B_E14 (Nat.add q11.2
    (Nat.mul B_E14 (Nat.add q12.2 (Nat.mul B_E14 (Nat.add q13.2 (Nat.mul B_E14 q14.2)))))))))))))))))))))))))))
  let s1 := Nat.add q0.2 q1.2
  let s2 := Nat.add s1 q2.2
  let s3 := Nat.add s2 q3.2
  let s4 := Nat.add s3 q4.2
  let s5 := Nat.add s4 q5.2
  let s6 := Nat.add s5 q6.2
  let s7 := Nat.add s6 q7.2
  let s8 := Nat.add s7 q8.2
  let s9 := Nat.add s8 q9.2
  let s10 := Nat.add s9 q10.2
  let s11 := Nat.add s10 q11.2
  let s12 := Nat.add s11 q12.2
  let s13 := Nat.add s12 q13.2
  let s14 := Nat.add s13 q14.2
  (bad, p, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14)

def unpack1IntE14 (pAB sA1 sA2 sA3 sA4 sA5 sA6 sA7 sA8 sA9 sA10 sA11 sA12 sA13 sA14
    sB1 sB2 sB3 sB4 sB5 sB6 sB7 sB8 sB9 sB10 sB11 sB12 sB13 sB14 : Nat) : Int :=
  let p1 := Nat.div pAB B_E14
  let t1 := e1NatStep M_E14 (Nat.mul 2 M2_E14) 9634213593615369365975678310686264293263346237440000 (Nat.mod p1 B_E14) sA1 sB1
  let p2 := Nat.div p1 B_E14
  let t2 := e1NatStep M_E14 (Nat.mul 3 M2_E14) 9634213593615369365975678310686264293263346237440000 (Nat.mod p2 B_E14) sA2 sB2
  let p3 := Nat.div p2 B_E14
  let t3 := e1NatStep M_E14 (Nat.mul 4 M2_E14) 4817106796807684682987839155343132146631673118720000 (Nat.mod p3 B_E14) sA3 sB3
  let p4 := Nat.div p3 B_E14
  let t4 := e1NatStep M_E14 (Nat.mul 5 M2_E14) 1605702265602561560995946385114377382210557706240000 (Nat.mod p4 B_E14) sA4 sB4
  let p5 := Nat.div p4 B_E14
  let t5 := e1NatStep M_E14 (Nat.mul 6 M2_E14) 401425566400640390248986596278594345552639426560000 (Nat.mod p5 B_E14) sA5 sB5
  let p6 := Nat.div p5 B_E14
  let t6 := e1NatStep M_E14 (Nat.mul 7 M2_E14) 80285113280128078049797319255718869110527885312000 (Nat.mod p6 B_E14) sA6 sB6
  let p7 := Nat.div p6 B_E14
  let t7 := e1NatStep M_E14 (Nat.mul 8 M2_E14) 13380852213354679674966219875953144851754647552000 (Nat.mod p7 B_E14) sA7 sB7
  let p8 := Nat.div p7 B_E14
  let t8 := e1NatStep M_E14 (Nat.mul 9 M2_E14) 1911550316193525667852317125136163550250663936000 (Nat.mod p8 B_E14) sA8 sB8
  let p9 := Nat.div p8 B_E14
  let t9 := e1NatStep M_E14 (Nat.mul 10 M2_E14) 238943789524190708481539640642020443781332992000 (Nat.mod p9 B_E14) sA9 sB9
  let p10 := Nat.div p9 B_E14
  let t10 := e1NatStep M_E14 (Nat.mul 11 M2_E14) 26549309947132300942393293404668938197925888000 (Nat.mod p10 B_E14) sA10 sB10
  let p11 := Nat.div p10 B_E14
  let t11 := e1NatStep M_E14 (Nat.mul 12 M2_E14) 2654930994713230094239329340466893819792588800 (Nat.mod p11 B_E14) sA11 sB11
  let p12 := Nat.div p11 B_E14
  let t12 := e1NatStep M_E14 (Nat.mul 13 M2_E14) 241357363155748190385393576406081256344780800 (Nat.mod p12 B_E14) sA12 sB12
  let p13 := Nat.div p12 B_E14
  let t13 := e1NatStep M_E14 (Nat.mul 14 M2_E14) 20113113596312349198782798033840104695398400 (Nat.mod p13 B_E14) sA13 sB13
  let p14 := Nat.div p13 B_E14
  let t14 := e1NatStep M_E14 (Nat.mul 15 M2_E14) 1547162584331719169137138310295392668876800 (Nat.mod p14 B_E14) sA14 sB14
  let pos := Nat.add (Nat.add t1.1 (Nat.add t3.1 (Nat.add t5.1 (Nat.add t7.1 (Nat.add t9.1 (Nat.add t11.1 t13.1))))))
                     (Nat.add t2.2 (Nat.add t4.2 (Nat.add t6.2 (Nat.add t8.2 (Nat.add t10.2 (Nat.add t12.2 t14.2))))))
  let neg := Nat.add (Nat.add t1.2 (Nat.add t3.2 (Nat.add t5.2 (Nat.add t7.2 (Nat.add t9.2 (Nat.add t11.2 t13.2))))))
                     (Nat.add t2.1 (Nat.add t4.1 (Nat.add t6.1 (Nat.add t8.1 (Nat.add t10.1 (Nat.add t12.1 t14.1))))))
  Int.sub (Int.ofNat pos) (Int.ofNat neg)

def evalM2LEnergy1IntP2 (ad a1 b1 tail : Nat) (negA : Bool) (ma0 ma1 ma2 mb0 mb1 mb2 : Iv) : Option Iv :=
  let wA := maxNat (ivWidthNat ma0) (maxNat (ivWidthNat ma1) (ivWidthNat ma2))
  let wB := maxNat (ivWidthNat mb0) (maxNat (ivWidthNat mb1) (ivWidthNat mb2))
  let eA := Nat.add wA 5; let eB := Nat.add wB 5
  match Nat.ble (Nat.mul eA eB) S with
  | false => none
  | true =>
    let a2 := mulFloorS a1 a1; let b2 := mulFloorS b1 b1
    let cA0 := intToSN ma0.1; let cA1 := mkScaledSN ma1.1 a1 negA; let cA2 := mkScaledSN ma2.1 a2 false
    let cB0 := intToSN mb0.1; let cB1 := mkScaledSN mb1.1 b1 (!negA); let cB2 := mkScaledSN mb2.1 b2 false
    let ser := evalSeriesNatP2 cA0 cA1 cA2 cB0 cB1 cB2
    let totErr := Nat.add tail (Nat.add (Nat.mul 4 (Nat.add (Nat.add eA eB) 1)) 2)
    some (finishEnergy1Int ad ma0 mb0 ser totErr)

def evalM2LEnergy1IntP4 (ad a1 b1 tail : Nat) (negA : Bool)
    (ma0 ma1 ma2 ma3 ma4 mb0 mb1 mb2 mb3 mb4 : Iv) : Option Iv :=
  let wA := maxNat (ivWidthNat ma0) (maxNat (ivWidthNat ma1) (maxNat (ivWidthNat ma2) (maxNat (ivWidthNat ma3) (ivWidthNat ma4))))
  let wB := maxNat (ivWidthNat mb0) (maxNat (ivWidthNat mb1) (maxNat (ivWidthNat mb2) (maxNat (ivWidthNat mb3) (ivWidthNat mb4))))
  let eA := Nat.add wA 9; let eB := Nat.add wB 9
  match Nat.ble (Nat.mul eA eB) S with
  | false => none
  | true =>
    let a2 := mulFloorS a1 a1; let a3 := mulFloorS a2 a1; let a4 := mulFloorS a3 a1
    let b2 := mulFloorS b1 b1; let b3 := mulFloorS b2 b1; let b4 := mulFloorS b3 b1
    let cA0 := intToSN ma0.1; let cA1 := mkScaledSN ma1.1 a1 negA; let cA2 := mkScaledSN ma2.1 a2 false
    let cA3 := mkScaledSN ma3.1 a3 negA; let cA4 := mkScaledSN ma4.1 a4 false
    let cB0 := intToSN mb0.1; let cB1 := mkScaledSN mb1.1 b1 (!negA); let cB2 := mkScaledSN mb2.1 b2 false
    let cB3 := mkScaledSN mb3.1 b3 (!negA); let cB4 := mkScaledSN mb4.1 b4 false
    let ser := evalSeriesNatP4 cA0 cA1 cA2 cA3 cA4 cB0 cB1 cB2 cB3 cB4
    let totErr := Nat.add tail (Nat.add (Nat.mul 11 (Nat.add (Nat.add eA eB) 1)) 4)
    some (finishEnergy1Int ad ma0 mb0 ser totErr)

def evalM2LEnergy1IntP6 (ad a1 b1 tail : Nat) (negA : Bool)
    (ma0 ma1 ma2 ma3 ma4 ma5 ma6 mb0 mb1 mb2 mb3 mb4 mb5 mb6 : Iv) : Option Iv :=
  let wA := maxNat (ivWidthNat ma0) (maxNat (ivWidthNat ma1) (maxNat (ivWidthNat ma2) (maxNat (ivWidthNat ma3)
    (maxNat (ivWidthNat ma4) (maxNat (ivWidthNat ma5) (ivWidthNat ma6))))))
  let wB := maxNat (ivWidthNat mb0) (maxNat (ivWidthNat mb1) (maxNat (ivWidthNat mb2) (maxNat (ivWidthNat mb3)
    (maxNat (ivWidthNat mb4) (maxNat (ivWidthNat mb5) (ivWidthNat mb6))))))
  let eA := Nat.add wA 13; let eB := Nat.add wB 13
  match Nat.ble (Nat.mul eA eB) S with
  | false => none
  | true =>
    let a2 := mulFloorS a1 a1; let a3 := mulFloorS a2 a1; let a4 := mulFloorS a3 a1
    let a5 := mulFloorS a4 a1; let a6 := mulFloorS a5 a1
    let b2 := mulFloorS b1 b1; let b3 := mulFloorS b2 b1; let b4 := mulFloorS b3 b1
    let b5 := mulFloorS b4 b1; let b6 := mulFloorS b5 b1
    let cA0 := intToSN ma0.1; let cA1 := mkScaledSN ma1.1 a1 negA; let cA2 := mkScaledSN ma2.1 a2 false
    let cA3 := mkScaledSN ma3.1 a3 negA; let cA4 := mkScaledSN ma4.1 a4 false
    let cA5 := mkScaledSN ma5.1 a5 negA; let cA6 := mkScaledSN ma6.1 a6 false
    let cB0 := intToSN mb0.1; let cB1 := mkScaledSN mb1.1 b1 (!negA); let cB2 := mkScaledSN mb2.1 b2 false
    let cB3 := mkScaledSN mb3.1 b3 (!negA); let cB4 := mkScaledSN mb4.1 b4 false
    let cB5 := mkScaledSN mb5.1 b5 (!negA); let cB6 := mkScaledSN mb6.1 b6 false
    let ser := evalSeriesNatP6 cA0 cA1 cA2 cA3 cA4 cA5 cA6 cB0 cB1 cB2 cB3 cB4 cB5 cB6
    let totErr := Nat.add tail (Nat.add (Nat.mul 28 (Nat.add (Nat.add eA eB) 1)) 6)
    some (finishEnergy1Int ad ma0 mb0 ser totErr)

def finishP10Packed (ad tail eA eB : Nat) (ma0 mb0 : Iv)
    (pA pB : Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) : Option Iv :=
  match Nat.beq (Nat.add pA.1 pB.1) 0 with
  | false => none
  | true =>
    let ser := unpack1IntE10 (Nat.mul pA.2.1 pB.2.1)
      pA.2.2.1 pA.2.2.2.1 pA.2.2.2.2.1 pA.2.2.2.2.2.1 pA.2.2.2.2.2.2.1
      pA.2.2.2.2.2.2.2.1 pA.2.2.2.2.2.2.2.2.1 pA.2.2.2.2.2.2.2.2.2.1
      pA.2.2.2.2.2.2.2.2.2.2.1 pA.2.2.2.2.2.2.2.2.2.2.2
      pB.2.2.1 pB.2.2.2.1 pB.2.2.2.2.1 pB.2.2.2.2.2.1 pB.2.2.2.2.2.2.1
      pB.2.2.2.2.2.2.2.1 pB.2.2.2.2.2.2.2.2.1 pB.2.2.2.2.2.2.2.2.2.1
      pB.2.2.2.2.2.2.2.2.2.2.1 pB.2.2.2.2.2.2.2.2.2.2.2
    let totErr := Nat.add tail (Nat.add (Nat.mul 238 (Nat.add (Nat.add eA eB) 1)) 10)
    some (finishEnergy1Int ad ma0 mb0 ser totErr)

def evalM2LEnergy1IntP10 (ad a1 b1 tail : Nat) (negA : Bool)
    (ma0 ma1 ma2 ma3 ma4 ma5 ma6 ma7 ma8 ma9 ma10
     mb0 mb1 mb2 mb3 mb4 mb5 mb6 mb7 mb8 mb9 mb10 : Iv) : Option Iv :=
  let wA := maxNat (ivWidthNat ma0) (maxNat (ivWidthNat ma1) (maxNat (ivWidthNat ma2) (maxNat (ivWidthNat ma3)
    (maxNat (ivWidthNat ma4) (maxNat (ivWidthNat ma5) (maxNat (ivWidthNat ma6) (maxNat (ivWidthNat ma7)
    (maxNat (ivWidthNat ma8) (maxNat (ivWidthNat ma9) (ivWidthNat ma10))))))))))
  let wB := maxNat (ivWidthNat mb0) (maxNat (ivWidthNat mb1) (maxNat (ivWidthNat mb2) (maxNat (ivWidthNat mb3)
    (maxNat (ivWidthNat mb4) (maxNat (ivWidthNat mb5) (maxNat (ivWidthNat mb6) (maxNat (ivWidthNat mb7)
    (maxNat (ivWidthNat mb8) (maxNat (ivWidthNat mb9) (ivWidthNat mb10))))))))))
  let eA := Nat.add wA 21; let eB := Nat.add wB 21
  match Nat.ble (Nat.mul eA eB) S with
  | false => none
  | true =>
    let a2 := mulFloorS a1 a1; let a3 := mulFloorS a2 a1; let a4 := mulFloorS a3 a1; let a5 := mulFloorS a4 a1
    let a6 := mulFloorS a5 a1; let a7 := mulFloorS a6 a1; let a8 := mulFloorS a7 a1; let a9 := mulFloorS a8 a1
    let a10 := mulFloorS a9 a1
    let b2 := mulFloorS b1 b1; let b3 := mulFloorS b2 b1; let b4 := mulFloorS b3 b1; let b5 := mulFloorS b4 b1
    let b6 := mulFloorS b5 b1; let b7 := mulFloorS b6 b1; let b8 := mulFloorS b7 b1; let b9 := mulFloorS b8 b1
    let b10 := mulFloorS b9 b1
    finishP10Packed ad tail eA eB ma0 mb0
      (pack1NatE10 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 negA
        ma0.1 ma1.1 ma2.1 ma3.1 ma4.1 ma5.1 ma6.1 ma7.1 ma8.1 ma9.1 ma10.1)
      (pack1NatE10 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 (!negA)
        mb0.1 mb1.1 mb2.1 mb3.1 mb4.1 mb5.1 mb6.1 mb7.1 mb8.1 mb9.1 mb10.1)

def finishP14Packed (ad tail eA eB : Nat) (ma0 mb0 : Iv)
    (pA pB : Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) : Option Iv :=
  match Nat.beq (Nat.add pA.1 pB.1) 0 with
  | false => none
  | true =>
    let ser := unpack1IntE14 (Nat.mul pA.2.1 pB.2.1)
      pA.2.2.1 pA.2.2.2.1 pA.2.2.2.2.1 pA.2.2.2.2.2.1 pA.2.2.2.2.2.2.1
      pA.2.2.2.2.2.2.2.1 pA.2.2.2.2.2.2.2.2.1 pA.2.2.2.2.2.2.2.2.2.1
      pA.2.2.2.2.2.2.2.2.2.2.1 pA.2.2.2.2.2.2.2.2.2.2.2.1
      pA.2.2.2.2.2.2.2.2.2.2.2.2.1 pA.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      pA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 pA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      pB.2.2.1 pB.2.2.2.1 pB.2.2.2.2.1 pB.2.2.2.2.2.1 pB.2.2.2.2.2.2.1
      pB.2.2.2.2.2.2.2.1 pB.2.2.2.2.2.2.2.2.1 pB.2.2.2.2.2.2.2.2.2.1
      pB.2.2.2.2.2.2.2.2.2.2.1 pB.2.2.2.2.2.2.2.2.2.2.2.1
      pB.2.2.2.2.2.2.2.2.2.2.2.2.1 pB.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      pB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 pB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    let totErr := Nat.add tail (Nat.add (Nat.mul 2566 (Nat.add (Nat.add eA eB) 1)) 14)
    some (finishEnergy1Int ad ma0 mb0 ser totErr)

def evalM2LEnergy1IntP14 (ad a1 b1 tail : Nat) (negA : Bool)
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
  let eA := Nat.add wA 29; let eB := Nat.add wB 29
  match Nat.ble (Nat.mul eA eB) S with
  | false => none
  | true =>
    let a2 := mulFloorS a1 a1; let a3 := mulFloorS a2 a1; let a4 := mulFloorS a3 a1; let a5 := mulFloorS a4 a1
    let a6 := mulFloorS a5 a1; let a7 := mulFloorS a6 a1; let a8 := mulFloorS a7 a1; let a9 := mulFloorS a8 a1
    let a10 := mulFloorS a9 a1; let a11 := mulFloorS a10 a1; let a12 := mulFloorS a11 a1; let a13 := mulFloorS a12 a1
    let a14 := mulFloorS a13 a1
    let b2 := mulFloorS b1 b1; let b3 := mulFloorS b2 b1; let b4 := mulFloorS b3 b1; let b5 := mulFloorS b4 b1
    let b6 := mulFloorS b5 b1; let b7 := mulFloorS b6 b1; let b8 := mulFloorS b7 b1; let b9 := mulFloorS b8 b1
    let b10 := mulFloorS b9 b1; let b11 := mulFloorS b10 b1; let b12 := mulFloorS b11 b1; let b13 := mulFloorS b12 b1
    let b14 := mulFloorS b13 b1
    finishP14Packed ad tail eA eB ma0 mb0
      (pack1NatE14 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 negA
        ma0.1 ma1.1 ma2.1 ma3.1 ma4.1 ma5.1 ma6.1 ma7.1 ma8.1 ma9.1 ma10.1 ma11.1 ma12.1 ma13.1 ma14.1)
      (pack1NatE14 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 (!negA)
        mb0.1 mb1.1 mb2.1 mb3.1 mb4.1 mb5.1 mb6.1 mb7.1 mb8.1 mb9.1 mb10.1 mb11.1 mb12.1 mb13.1 mb14.1)

def step3Stage14 (A B : NodeData) (ad hs a1 b1 t14 : Nat) (negA : Bool)
    (ma0 ma1 ma2 ma3 ma4 ma5 ma6 ma7 ma8 ma9 ma10 ma11 ma12 ma13 ma14
     mb0 mb1 mb2 mb3 mb4 mb5 mb6 mb7 mb8 mb9 mb10 mb11 mb12 mb13 mb14 : Iv) : Option Iv :=
  match Nat.ble t14 E_M2_THR with
  | true => evalM2LEnergy1IntP14 ad a1 b1 t14 negA
      ma0 ma1 ma2 ma3 ma4 ma5 ma6 ma7 ma8 ma9 ma10 ma11 ma12 ma13 ma14
      mb0 mb1 mb2 mb3 mb4 mb5 mb6 mb7 mb8 mb9 mb10 mb11 mb12 mb13 mb14
  | false =>
    match Nat.ble ad (Nat.mul 4 hs) with
    | true => none
    | false =>
      match evalM2LEnergy1IntP14 ad a1 b1 t14 negA
          ma0 ma1 ma2 ma3 ma4 ma5 ma6 ma7 ma8 ma9 ma10 ma11 ma12 ma13 ma14
          mb0 mb1 mb2 mb3 mb4 mb5 mb6 mb7 mb8 mb9 mb10 mb11 mb12 mb13 mb14 with
      | some r => some r
      | none => some (evalM2LEnergy A B)

def step3Stage10 (A B : NodeData) (ad hs rhoHi a1 b1 v4 rp4 rp7 : Nat) (negA : Bool)
    (ma0 ma1 ma2 ma3 ma4 ma5 ma6 ma7 ma8 ma9 ma10 ma11 ma12 ma13 ma14
     mb0 mb1 mb2 mb3 mb4 mb5 mb6 mb7 mb8 mb9 mb10 mb11 mb12 mb13 mb14 : Iv) : Option Iv :=
  let t10 := energyTailFromVar v4 rp7 rhoHi 10
  match Nat.ble t10 E_M2_THR with
  | true => evalM2LEnergy1IntP10 ad a1 b1 t10 negA
      ma0 ma1 ma2 ma3 ma4 ma5 ma6 ma7 ma8 ma9 ma10
      mb0 mb1 mb2 mb3 mb4 mb5 mb6 mb7 mb8 mb9 mb10
  | false =>
    step3Stage14 A B ad hs a1 b1 (energyTailFromVar v4 (mulCeilS rp7 rp4) rhoHi 14) negA
      ma0 ma1 ma2 ma3 ma4 ma5 ma6 ma7 ma8 ma9 ma10 ma11 ma12 ma13 ma14
      mb0 mb1 mb2 mb3 mb4 mb5 mb6 mb7 mb8 mb9 mb10 mb11 mb12 mb13 mb14

def step3Stage6 (A B : NodeData) (ad hs rhoHi a1 b1 v4 rp2 rp3 : Nat) (negA : Bool)
    (ma0 ma1 ma2 ma3 ma4 ma5 ma6 ma7 ma8 ma9 ma10 ma11 ma12 ma13 ma14
     mb0 mb1 mb2 mb3 mb4 mb5 mb6 mb7 mb8 mb9 mb10 mb11 mb12 mb13 mb14 : Iv) : Option Iv :=
  let t6 := energyTailFromVar v4 rp3 rhoHi 6
  match Nat.ble t6 E_M2_THR with
  | true => evalM2LEnergy1IntP6 ad a1 b1 t6 negA ma0 ma1 ma2 ma3 ma4 ma5 ma6 mb0 mb1 mb2 mb3 mb4 mb5 mb6
  | false =>
    let rp4 := mulCeilS rp2 rp2
    step3Stage10 A B ad hs rhoHi a1 b1 v4 rp4 (mulCeilS rp4 rp3) negA
      ma0 ma1 ma2 ma3 ma4 ma5 ma6 ma7 ma8 ma9 ma10 ma11 ma12 ma13 ma14
      mb0 mb1 mb2 mb3 mb4 mb5 mb6 mb7 mb8 mb9 mb10 mb11 mb12 mb13 mb14

def step3Stage4 (A B : NodeData) (ad hs rhoHi a1 b1 v4 : Nat) (negA : Bool)
    (ma0 ma1 ma2 ma3 ma4 ma5 ma6 ma7 ma8 ma9 ma10 ma11 ma12 ma13 ma14
     mb0 mb1 mb2 mb3 mb4 mb5 mb6 mb7 mb8 mb9 mb10 mb11 mb12 mb13 mb14 : Iv) : Option Iv :=
  let t4 := energyTailFromVar v4 rhoHi rhoHi 4
  match Nat.ble t4 E_M2_THR with
  | true => evalM2LEnergy1IntP4 ad a1 b1 t4 negA ma0 ma1 ma2 ma3 ma4 mb0 mb1 mb2 mb3 mb4
  | false =>
    let rp2 := mulCeilS rhoHi rhoHi
    step3Stage6 A B ad hs rhoHi a1 b1 v4 rp2 (mulCeilS rp2 rhoHi) negA
      ma0 ma1 ma2 ma3 ma4 ma5 ma6 ma7 ma8 ma9 ma10 ma11 ma12 ma13 ma14
      mb0 mb1 mb2 mb3 mb4 mb5 mb6 mb7 mb8 mb9 mb10 mb11 mb12 mb13 mb14

def step3Stage2 (A B : NodeData) (ad hs rhoHi a1 b1 a2H b2H abH : Nat) (negA : Bool)
    (ma0 ma1 ma2 ma3 ma4 ma5 ma6 ma7 ma8 ma9 ma10 ma11 ma12 ma13 ma14
     mb0 mb1 mb2 mb3 mb4 mb5 mb6 mb7 mb8 mb9 mb10 mb11 mb12 mb13 mb14 : Iv) : Option Iv :=
  let mA0 := ivAbsHiNat ma0; let mA1 := ivAbsHiNat ma1; let mA2 := ivAbsHiNat ma2
  let mB0 := ivAbsHiNat mb0; let mB1 := ivAbsHiNat mb1; let mB2 := ivAbsHiNat mb2
  let v2 := Nat.add (mulCeilS a2H (mulCeilS mA2 mB0))
            (Nat.add (Nat.mul 2 (mulCeilS abH (mulCeilS mA1 mB1)))
                     (mulCeilS b2H (mulCeilS mA0 mB2)))
  let t2 := energyTailFromVar v2 rhoHi rhoHi 2
  match Nat.ble t2 E_M2_THR with
  | true => evalM2LEnergy1IntP2 ad a1 b1 t2 negA ma0 ma1 ma2 mb0 mb1 mb2
  | false =>
    let mA3 := ivAbsHiNat ma3; let mA4 := ivAbsHiNat ma4
    let mB3 := ivAbsHiNat mb3; let mB4 := ivAbsHiNat mb4
    let a4H := mulCeilS a2H a2H; let b4H := mulCeilS b2H b2H
    let a3bH := mulCeilS a2H abH; let a2b2H := mulCeilS a2H b2H; let ab3H := mulCeilS abH b2H
    let v4 := Nat.add (mulCeilS a4H (mulCeilS mA4 mB0))
              (Nat.add (Nat.mul 4 (mulCeilS a3bH (mulCeilS mA3 mB1)))
              (Nat.add (Nat.mul 6 (mulCeilS a2b2H (mulCeilS mA2 mB2)))
              (Nat.add (Nat.mul 4 (mulCeilS ab3H (mulCeilS mA1 mB3)))
                       (mulCeilS b4H (mulCeilS mA0 mB4)))))
    step3Stage4 A B ad hs rhoHi a1 b1 v4 negA
      ma0 ma1 ma2 ma3 ma4 ma5 ma6 ma7 ma8 ma9 ma10 ma11 ma12 ma13 ma14
      mb0 mb1 mb2 mb3 mb4 mb5 mb6 mb7 mb8 mb9 mb10 mb11 mb12 mb13 mb14

def evalM2LEnergyStep3Body (A B : NodeData) (hAN hBN wAN wBN ad : Nat) (negA : Bool) : Option Iv :=
  let hs := Nat.add hAN hBN
  let adm1 := Nat.sub ad 1
  let rhoHi := Nat.div (Nat.add (Nat.mul S hs) adm1) ad
  match Nat.ble rhoHi Sm1 && Nat.ble wAN S && Nat.ble wBN S with
  | false => none
  | true =>
    match A.2.2.2.2.2, B.2.2.2.2.2 with
    | [ma0, ma1, ma2, ma3, ma4, ma5, ma6, ma7, ma8, ma9, ma10, ma11, ma12, ma13, ma14],
      [mb0, mb1, mb2, mb3, mb4, mb5, mb6, mb7, mb8, mb9, mb10, mb11, mb12, mb13, mb14] =>
      let a1 := Nat.div (Nat.mul S hAN) ad
      let aHi := Nat.div (Nat.add (Nat.mul S hAN) adm1) ad
      let b1 := Nat.div (Nat.mul S hBN) ad
      let bHi := Nat.div (Nat.add (Nat.mul S hBN) adm1) ad
      step3Stage2 A B ad hs rhoHi a1 b1 (mulCeilS aHi aHi) (mulCeilS bHi bHi) (mulCeilS aHi bHi) negA
        ma0 ma1 ma2 ma3 ma4 ma5 ma6 ma7 ma8 ma9 ma10 ma11 ma12 ma13 ma14
        mb0 mb1 mb2 mb3 mb4 mb5 mb6 mb7 mb8 mb9 mb10 mb11 mb12 mb13 mb14
    | _, _ => none

end Trace86.Fmm

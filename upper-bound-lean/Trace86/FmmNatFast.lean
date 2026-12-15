module

public import Trace86.FmmCheck

@[expose] public section

namespace Trace86.Fmm

open AuxCore

def intSignAbs (z : Int) : Bool × Nat :=
  match z with
  | Int.ofNat v => (false, v)
  | Int.negSucc v => (true, Nat.add v 1)

def energyStepNat (pL pR1 pR2 sA sB kMM qkd d dm1 : Nat) : Nat × Nat × Nat :=
  let pos := Nat.add (Nat.add (Nat.mod pL B_BIN) kMM) qkd
  let neg := Nat.mul M_BIN (Nat.add sA sB)
  let rad := Nat.add (Nat.mod pR1 B_BIN) (Nat.mod pR2 B_BIN)
  let negR := Nat.add neg rad
  (Nat.sub negR pos, Nat.div (Nat.sub pos negR) d, Nat.div (Nat.add (Nat.sub (Nat.add pos rad) neg) dm1) d)

def natUnbiasIv (MA MB MAMB : Nat) (k1 d l pA pB rad : Nat) : Iv :=
  let pos := Nat.add l (Nat.mul k1 MAMB)
  let neg := Nat.add (Nat.mul MB pA) (Nat.mul MA pB)
  let negR := Nat.add neg rad
  let lo :=
    match Nat.ble negR pos with
    | true => Int.ofNat (Nat.div (Nat.sub pos negR) d)
    | false => Int.negSucc (Nat.div (Nat.sub (Nat.sub negR pos) 1) d)
  let posR := Nat.add pos rad
  let hi :=
    match Nat.ble neg posR with
    | true => Int.ofNat (Nat.div (Nat.add (Nat.sub posR neg) (Nat.sub d 1)) d)
    | false => Int.negOfNat (Nat.div (Nat.sub neg posR) d)
  (lo, hi)

def mrPos (M yLo yHi : Nat) : Nat × Nat × Nat × Nat :=
  let mid := Nat.div (Nat.add yLo yHi) 2
  let rad := Nat.sub yHi mid
  (Nat.add (Nat.sub mid M) (Nat.sub rad M), Nat.add M mid, rad, mid)

def mrNeg (M yLo yHi : Nat) : Nat × Nat × Nat × Nat :=
  let magMid := Nat.div (Nat.add (Nat.add yLo yHi) 1) 2
  let rad := Nat.sub magMid yLo
  (Nat.add (Nat.sub magMid M) (Nat.sub rad M), Nat.sub M magMid, rad, magMid)

def mrStraddle (M nH pH : Nat) : Nat × Nat × Nat × Nat :=
  match Nat.ble nH pH with
  | true =>
    let mid := Nat.div (Nat.sub pH nH) 2; let rad := Nat.sub pH mid
    (Nat.add (Nat.sub mid M) (Nat.sub rad M), Nat.add M mid, rad, mid)
  | false =>
    let magMid := Nat.div (Nat.add (Nat.sub nH pH) 1) 2; let rad := Nat.add pH magMid
    (Nat.add (Nat.sub magMid M) (Nat.sub rad M), Nat.sub M magMid, rad, magMid)

def ivMulNatPosMR (M c pLo pHi : Nat) (x : Iv) : Nat × Nat × Nat × Nat :=
  match x.1, x.2 with
  | Int.ofNat a, Int.ofNat b =>
    let r := mrPos M (Nat.mul (Nat.div (Nat.mul a pLo) S) c) (Nat.mul (Nat.div (Nat.add (Nat.mul b pHi) Sm1) S) c)
    (Nat.add (Nat.sub a b) r.1, r.2.1, r.2.2.1, r.2.2.2)
  | Int.negSucc a, Int.negSucc b =>
    let r := mrNeg M (Nat.mul (Nat.div (Nat.mul (Nat.add b 1) pLo) S) c) (Nat.mul (Nat.div (Nat.add (Nat.mul (Nat.add a 1) pHi) Sm1) S) c)
    (Nat.add (Nat.sub b a) r.1, r.2.1, r.2.2.1, r.2.2.2)
  | Int.negSucc a, Int.ofNat b =>
    mrStraddle M (Nat.mul (Nat.div (Nat.add (Nat.mul (Nat.add a 1) pHi) Sm1) S) c) (Nat.mul (Nat.div (Nat.add (Nat.mul b pHi) Sm1) S) c)
  | Int.ofNat _, Int.negSucc _ => (1, 0, 0, 0)

def ivMulNatNegMR (M c pLo pHi : Nat) (x : Iv) : Nat × Nat × Nat × Nat :=
  match x.1, x.2 with
  | Int.ofNat a, Int.ofNat b =>
    let r := mrNeg M (Nat.mul (Nat.div (Nat.mul a pLo) S) c) (Nat.mul (Nat.div (Nat.add (Nat.mul b pHi) Sm1) S) c)
    (Nat.add (Nat.sub a b) r.1, r.2.1, r.2.2.1, r.2.2.2)
  | Int.negSucc a, Int.negSucc b =>
    let r := mrPos M (Nat.mul (Nat.div (Nat.mul (Nat.add b 1) pLo) S) c) (Nat.mul (Nat.div (Nat.add (Nat.mul (Nat.add a 1) pHi) Sm1) S) c)
    (Nat.add (Nat.sub b a) r.1, r.2.1, r.2.2.1, r.2.2.2)
  | Int.negSucc a, Int.ofNat b =>
    mrStraddle M (Nat.mul (Nat.div (Nat.add (Nat.mul b pHi) Sm1) S) c) (Nat.mul (Nat.div (Nat.add (Nat.mul (Nat.add a 1) pHi) Sm1) S) c)
  | Int.ofNat _, Int.negSucc _ => (1, 0, 0, 0)

def ivMulNatMR (M c pLo pHi : Nat) (neg : Bool) (x : Iv) : Nat × Nat × Nat × Nat :=
  match neg with | false => ivMulNatPosMR M c pLo pHi x | true => ivMulNatNegMR M c pLo pHi x

def natIvPosMR (M c pLo pHi : Nat) : Nat × Nat × Nat × Nat :=
  let r := mrPos M (Nat.mul pLo c) (Nat.mul pHi c)
  (Nat.add (Nat.sub pLo pHi) r.1, r.2.1, r.2.2.1, r.2.2.2)

def natIvNegMR (M c pLo pHi : Nat) : Nat × Nat × Nat × Nat :=
  let r := mrNeg M (Nat.mul pLo c) (Nat.mul pHi c)
  (Nat.add (Nat.sub pLo pHi) r.1, r.2.1, r.2.2.1, r.2.2.2)

def natIvMR (M c pLo pHi : Nat) (neg : Bool) : Nat × Nat × Nat × Nat :=
  match neg with | false => natIvPosMR M c pLo pHi | true => natIvNegMR M c pLo pHi

def ivDivPowMulMR (M divPow2 c : Nat) (x : Iv) : Nat × Nat × Nat :=
  let dm1 := Nat.sub divPow2 1
  match x.1, x.2 with
  | Int.ofNat a, Int.ofNat b =>
    let r := mrPos M (Nat.mul (Nat.div a divPow2) c) (Nat.mul (Nat.div (Nat.add b dm1) divPow2) c)
    (Nat.add (Nat.sub a b) r.1, r.2.1, r.2.2.1)
  | Int.negSucc a, Int.negSucc b =>
    let r := mrNeg M (Nat.mul (Nat.div (Nat.add b 1) divPow2) c) (Nat.mul (Nat.add (Nat.div a divPow2) 1) c)
    (Nat.add (Nat.sub b a) r.1, r.2.1, r.2.2.1)
  | Int.negSucc a, Int.ofNat b =>
    let r := mrStraddle M (Nat.mul (Nat.add (Nat.div a divPow2) 1) c) (Nat.mul (Nat.div (Nat.add b dm1) divPow2) c)
    (r.1, r.2.1, r.2.2.1)
  | Int.ofNat _, Int.negSucc _ => (1, 0, 0)

def ivMulSignedNat1 (pLo pHi : Nat) (neg : Bool) (x : Iv) : Iv :=
  match x.1, x.2 with
  | Int.ofNat a, Int.ofNat b =>
    let yLo := Nat.div (Nat.mul a pLo) S; let yHi := Nat.div (Nat.add (Nat.mul b pHi) Sm1) S
    match neg with | true => (Int.negOfNat yHi, Int.negOfNat yLo) | false => (Int.ofNat yLo, Int.ofNat yHi)
  | Int.negSucc a, Int.negSucc b =>
    let yLo := Nat.div (Nat.mul (Nat.add b 1) pLo) S; let yHi := Nat.div (Nat.add (Nat.mul (Nat.add a 1) pHi) Sm1) S
    match neg with | true => (Int.ofNat yLo, Int.ofNat yHi) | false => (Int.negOfNat yHi, Int.negOfNat yLo)
  | Int.negSucc a, Int.ofNat b =>
    let nH := Nat.div (Nat.add (Nat.mul (Nat.add a 1) pHi) Sm1) S
    let pH := Nat.div (Nat.add (Nat.mul b pHi) Sm1) S
    match neg with | true => (Int.negOfNat pH, Int.ofNat nH) | false => (Int.negOfNat nH, Int.ofNat pH)
  | Int.ofNat a, Int.negSucc b =>
    let y := match neg with | true => (Int.negOfNat pHi, Int.negOfNat pLo) | false => (Int.ofNat pLo, Int.ofNat pHi)
    ivMul (Int.ofNat a, Int.negSucc b) y

def ivMulSignedNat2 (pLo pHi : Nat) (neg : Bool) (x : Iv) : Iv :=
  match x.1, x.2 with
  | Int.ofNat a, Int.ofNat b =>
    let yLo := Nat.mul 2 (Nat.div (Nat.mul a pLo) S); let yHi := Nat.mul 2 (Nat.div (Nat.add (Nat.mul b pHi) Sm1) S)
    match neg with | true => (Int.negOfNat yHi, Int.negOfNat yLo) | false => (Int.ofNat yLo, Int.ofNat yHi)
  | Int.negSucc a, Int.negSucc b =>
    let yLo := Nat.mul 2 (Nat.div (Nat.mul (Nat.add b 1) pLo) S); let yHi := Nat.mul 2 (Nat.div (Nat.add (Nat.mul (Nat.add a 1) pHi) Sm1) S)
    match neg with | true => (Int.ofNat yLo, Int.ofNat yHi) | false => (Int.negOfNat yHi, Int.negOfNat yLo)
  | Int.negSucc a, Int.ofNat b =>
    let nH := Nat.mul 2 (Nat.div (Nat.add (Nat.mul (Nat.add a 1) pHi) Sm1) S)
    let pH := Nat.mul 2 (Nat.div (Nat.add (Nat.mul b pHi) Sm1) S)
    match neg with | true => (Int.negOfNat pH, Int.ofNat nH) | false => (Int.negOfNat nH, Int.ofNat pH)
  | Int.ofNat a, Int.negSucc b =>
    let y := match neg with | true => (Int.negOfNat pHi, Int.negOfNat pLo) | false => (Int.ofNat pLo, Int.ofNat pHi)
    ivScaleInt (ivMul (Int.ofNat a, Int.negSucc b) y) 2

def pack15IvPowBin (pLo pHi : Nat) (neg : Bool) (xs : List Iv) : Nat × Nat × Nat × Nat × Nat × List Nat :=
  match xs with
  | [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14] =>
    let pl0 := S; let ph0 := S
    let pl1 := Nat.div (Nat.mul pl0 pLo) S; let ph1 := Nat.div (Nat.add (Nat.mul ph0 pHi) Sm1) S
    let pl2 := Nat.div (Nat.mul pl1 pLo) S; let ph2 := Nat.div (Nat.add (Nat.mul ph1 pHi) Sm1) S
    let pl3 := Nat.div (Nat.mul pl2 pLo) S; let ph3 := Nat.div (Nat.add (Nat.mul ph2 pHi) Sm1) S
    let pl4 := Nat.div (Nat.mul pl3 pLo) S; let ph4 := Nat.div (Nat.add (Nat.mul ph3 pHi) Sm1) S
    let pl5 := Nat.div (Nat.mul pl4 pLo) S; let ph5 := Nat.div (Nat.add (Nat.mul ph4 pHi) Sm1) S
    let pl6 := Nat.div (Nat.mul pl5 pLo) S; let ph6 := Nat.div (Nat.add (Nat.mul ph5 pHi) Sm1) S
    let pl7 := Nat.div (Nat.mul pl6 pLo) S; let ph7 := Nat.div (Nat.add (Nat.mul ph6 pHi) Sm1) S
    let pl8 := Nat.div (Nat.mul pl7 pLo) S; let ph8 := Nat.div (Nat.add (Nat.mul ph7 pHi) Sm1) S
    let pl9 := Nat.div (Nat.mul pl8 pLo) S; let ph9 := Nat.div (Nat.add (Nat.mul ph8 pHi) Sm1) S
    let pl10 := Nat.div (Nat.mul pl9 pLo) S; let ph10 := Nat.div (Nat.add (Nat.mul ph9 pHi) Sm1) S
    let pl11 := Nat.div (Nat.mul pl10 pLo) S; let ph11 := Nat.div (Nat.add (Nat.mul ph10 pHi) Sm1) S
    let pl12 := Nat.div (Nat.mul pl11 pLo) S; let ph12 := Nat.div (Nat.add (Nat.mul ph11 pHi) Sm1) S
    let pl13 := Nat.div (Nat.mul pl12 pLo) S; let ph13 := Nat.div (Nat.add (Nat.mul ph12 pHi) Sm1) S
    let pl14 := Nat.div (Nat.mul pl13 pLo) S; let ph14 := Nat.div (Nat.add (Nat.mul ph13 pHi) Sm1) S
    let q0 := ivMulNatPosMR M_BIN 87178291200 pl0 ph0 x0
    let q1 := ivMulNatMR M_BIN 87178291200 pl1 ph1 neg x1
    let q2 := ivMulNatPosMR M_BIN 43589145600 pl2 ph2 x2
    let q3 := ivMulNatMR M_BIN 14529715200 pl3 ph3 neg x3
    let q4 := ivMulNatPosMR M_BIN 3632428800 pl4 ph4 x4
    let q5 := ivMulNatMR M_BIN 726485760 pl5 ph5 neg x5
    let q6 := ivMulNatPosMR M_BIN 121080960 pl6 ph6 x6
    let q7 := ivMulNatMR M_BIN 17297280 pl7 ph7 neg x7
    let q8 := ivMulNatPosMR M_BIN 2162160 pl8 ph8 x8
    let q9 := ivMulNatMR M_BIN 240240 pl9 ph9 neg x9
    let q10 := ivMulNatPosMR M_BIN 24024 pl10 ph10 x10
    let q11 := ivMulNatMR M_BIN 2184 pl11 ph11 neg x11
    let q12 := ivMulNatPosMR M_BIN 182 pl12 ph12 x12
    let q13 := ivMulNatMR M_BIN 14 pl13 ph13 neg x13
    let q14 := ivMulNatPosMR M_BIN 1 pl14 ph14 x14
    let bad := Nat.add q0.1 (Nat.add q1.1 (Nat.add q2.1 (Nat.add q3.1 (Nat.add q4.1 (Nat.add q5.1 (Nat.add q6.1 (Nat.add q7.1 (Nat.add q8.1 (Nat.add q9.1 (Nat.add q10.1 (Nat.add q11.1 (Nat.add q12.1 (Nat.add q13.1 q14.1)))))))))))))
    let pa := Nat.add q0.2.1 (Nat.mul B_BIN (Nat.add q1.2.1 (Nat.mul B_BIN (Nat.add q2.2.1 (Nat.mul B_BIN (Nat.add q3.2.1 (Nat.mul B_BIN (Nat.add q4.2.1 (Nat.mul B_BIN (Nat.add q5.2.1 (Nat.mul B_BIN (Nat.add q6.2.1 (Nat.mul B_BIN (Nat.add q7.2.1 (Nat.mul B_BIN (Nat.add q8.2.1 (Nat.mul B_BIN (Nat.add q9.2.1 (Nat.mul B_BIN (Nat.add q10.2.1 (Nat.mul B_BIN (Nat.add q11.2.1 (Nat.mul B_BIN (Nat.add q12.2.1 (Nat.mul B_BIN (Nat.add q13.2.1 (Nat.mul B_BIN (q14.2.1))))))))))))))))))))))))))))
    let pra := Nat.add q0.2.2.1 (Nat.mul B_BIN (Nat.add q1.2.2.1 (Nat.mul B_BIN (Nat.add q2.2.2.1 (Nat.mul B_BIN (Nat.add q3.2.2.1 (Nat.mul B_BIN (Nat.add q4.2.2.1 (Nat.mul B_BIN (Nat.add q5.2.2.1 (Nat.mul B_BIN (Nat.add q6.2.2.1 (Nat.mul B_BIN (Nat.add q7.2.2.1 (Nat.mul B_BIN (Nat.add q8.2.2.1 (Nat.mul B_BIN (Nat.add q9.2.2.1 (Nat.mul B_BIN (Nat.add q10.2.2.1 (Nat.mul B_BIN (Nat.add q11.2.2.1 (Nat.mul B_BIN (Nat.add q12.2.2.1 (Nat.mul B_BIN (Nat.add q13.2.2.1 (Nat.mul B_BIN (q14.2.2.1))))))))))))))))))))))))))))
    let pma := Nat.add q0.2.2.2 (Nat.mul B_BIN (Nat.add q1.2.2.2 (Nat.mul B_BIN (Nat.add q2.2.2.2 (Nat.mul B_BIN (Nat.add q3.2.2.2 (Nat.mul B_BIN (Nat.add q4.2.2.2 (Nat.mul B_BIN (Nat.add q5.2.2.2 (Nat.mul B_BIN (Nat.add q6.2.2.2 (Nat.mul B_BIN (Nat.add q7.2.2.2 (Nat.mul B_BIN (Nat.add q8.2.2.2 (Nat.mul B_BIN (Nat.add q9.2.2.2 (Nat.mul B_BIN (Nat.add q10.2.2.2 (Nat.mul B_BIN (Nat.add q11.2.2.2 (Nat.mul B_BIN (Nat.add q12.2.2.2 (Nat.mul B_BIN (Nat.add q13.2.2.2 (Nat.mul B_BIN (q14.2.2.2))))))))))))))))))))))))))))
    let phb := Nat.add (Nat.add q0.2.2.2 q0.2.2.1) (Nat.mul B_BIN (Nat.add (Nat.add q1.2.2.2 q1.2.2.1) (Nat.mul B_BIN (Nat.add (Nat.add q2.2.2.2 q2.2.2.1) (Nat.mul B_BIN (Nat.add (Nat.add q3.2.2.2 q3.2.2.1) (Nat.mul B_BIN (Nat.add (Nat.add q4.2.2.2 q4.2.2.1) (Nat.mul B_BIN (Nat.add (Nat.add q5.2.2.2 q5.2.2.1) (Nat.mul B_BIN (Nat.add (Nat.add q6.2.2.2 q6.2.2.1) (Nat.mul B_BIN (Nat.add (Nat.add q7.2.2.2 q7.2.2.1) (Nat.mul B_BIN (Nat.add (Nat.add q8.2.2.2 q8.2.2.1) (Nat.mul B_BIN (Nat.add (Nat.add q9.2.2.2 q9.2.2.1) (Nat.mul B_BIN (Nat.add (Nat.add q10.2.2.2 q10.2.2.1) (Nat.mul B_BIN (Nat.add (Nat.add q11.2.2.2 q11.2.2.1) (Nat.mul B_BIN (Nat.add (Nat.add q12.2.2.2 q12.2.2.1) (Nat.mul B_BIN (Nat.add (Nat.add q13.2.2.2 q13.2.2.1) (Nat.mul B_BIN ((Nat.add q14.2.2.2 q14.2.2.1)))))))))))))))))))))))))))))
    let s0 := q0.2.1
    let s1 := Nat.add s0 q1.2.1
    let s2 := Nat.add s1 q2.2.1
    let s3 := Nat.add s2 q3.2.1
    let s4 := Nat.add s3 q4.2.1
    let s5 := Nat.add s4 q5.2.1
    let s6 := Nat.add s5 q6.2.1
    let s7 := Nat.add s6 q7.2.1
    let s8 := Nat.add s7 q8.2.1
    let s9 := Nat.add s8 q9.2.1
    let s10 := Nat.add s9 q10.2.1
    let s11 := Nat.add s10 q11.2.1
    let s12 := Nat.add s11 q12.2.1
    let s13 := Nat.add s12 q13.2.1
    let s14 := Nat.add s13 q14.2.1
    (bad, pa, pra, pma, phb, [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14])
  | _ => (1, 0, 0, 0, 0, [])

def pack15PurePowBin (pLo pHi : Nat) (neg : Bool) : Nat × Nat × Nat × Nat × List Nat :=
  match Nat.ble pLo pHi with
  | false => (1, 0, 0, 0, [])
  | true =>
    let pl0 := S; let ph0 := S
    let pl1 := Nat.div (Nat.mul pl0 pLo) S; let ph1 := Nat.div (Nat.add (Nat.mul ph0 pHi) Sm1) S
    let pl2 := Nat.div (Nat.mul pl1 pLo) S; let ph2 := Nat.div (Nat.add (Nat.mul ph1 pHi) Sm1) S
    let pl3 := Nat.div (Nat.mul pl2 pLo) S; let ph3 := Nat.div (Nat.add (Nat.mul ph2 pHi) Sm1) S
    let pl4 := Nat.div (Nat.mul pl3 pLo) S; let ph4 := Nat.div (Nat.add (Nat.mul ph3 pHi) Sm1) S
    let pl5 := Nat.div (Nat.mul pl4 pLo) S; let ph5 := Nat.div (Nat.add (Nat.mul ph4 pHi) Sm1) S
    let pl6 := Nat.div (Nat.mul pl5 pLo) S; let ph6 := Nat.div (Nat.add (Nat.mul ph5 pHi) Sm1) S
    let pl7 := Nat.div (Nat.mul pl6 pLo) S; let ph7 := Nat.div (Nat.add (Nat.mul ph6 pHi) Sm1) S
    let pl8 := Nat.div (Nat.mul pl7 pLo) S; let ph8 := Nat.div (Nat.add (Nat.mul ph7 pHi) Sm1) S
    let pl9 := Nat.div (Nat.mul pl8 pLo) S; let ph9 := Nat.div (Nat.add (Nat.mul ph8 pHi) Sm1) S
    let pl10 := Nat.div (Nat.mul pl9 pLo) S; let ph10 := Nat.div (Nat.add (Nat.mul ph9 pHi) Sm1) S
    let pl11 := Nat.div (Nat.mul pl10 pLo) S; let ph11 := Nat.div (Nat.add (Nat.mul ph10 pHi) Sm1) S
    let pl12 := Nat.div (Nat.mul pl11 pLo) S; let ph12 := Nat.div (Nat.add (Nat.mul ph11 pHi) Sm1) S
    let pl13 := Nat.div (Nat.mul pl12 pLo) S; let ph13 := Nat.div (Nat.add (Nat.mul ph12 pHi) Sm1) S
    let pl14 := Nat.div (Nat.mul pl13 pLo) S; let ph14 := Nat.div (Nat.add (Nat.mul ph13 pHi) Sm1) S
    let q0 := natIvPosMR M_BIN 87178291200 pl0 ph0
    let q1 := natIvMR M_BIN 87178291200 pl1 ph1 neg
    let q2 := natIvPosMR M_BIN 43589145600 pl2 ph2
    let q3 := natIvMR M_BIN 14529715200 pl3 ph3 neg
    let q4 := natIvPosMR M_BIN 3632428800 pl4 ph4
    let q5 := natIvMR M_BIN 726485760 pl5 ph5 neg
    let q6 := natIvPosMR M_BIN 121080960 pl6 ph6
    let q7 := natIvMR M_BIN 17297280 pl7 ph7 neg
    let q8 := natIvPosMR M_BIN 2162160 pl8 ph8
    let q9 := natIvMR M_BIN 240240 pl9 ph9 neg
    let q10 := natIvPosMR M_BIN 24024 pl10 ph10
    let q11 := natIvMR M_BIN 2184 pl11 ph11 neg
    let q12 := natIvPosMR M_BIN 182 pl12 ph12
    let q13 := natIvMR M_BIN 14 pl13 ph13 neg
    let q14 := natIvPosMR M_BIN 1 pl14 ph14
    let bad := Nat.add q0.1 (Nat.add q1.1 (Nat.add q2.1 (Nat.add q3.1 (Nat.add q4.1 (Nat.add q5.1 (Nat.add q6.1 (Nat.add q7.1 (Nat.add q8.1 (Nat.add q9.1 (Nat.add q10.1 (Nat.add q11.1 (Nat.add q12.1 (Nat.add q13.1 q14.1)))))))))))))
    let pa := Nat.add q0.2.1 (Nat.mul B_BIN (Nat.add q1.2.1 (Nat.mul B_BIN (Nat.add q2.2.1 (Nat.mul B_BIN (Nat.add q3.2.1 (Nat.mul B_BIN (Nat.add q4.2.1 (Nat.mul B_BIN (Nat.add q5.2.1 (Nat.mul B_BIN (Nat.add q6.2.1 (Nat.mul B_BIN (Nat.add q7.2.1 (Nat.mul B_BIN (Nat.add q8.2.1 (Nat.mul B_BIN (Nat.add q9.2.1 (Nat.mul B_BIN (Nat.add q10.2.1 (Nat.mul B_BIN (Nat.add q11.2.1 (Nat.mul B_BIN (Nat.add q12.2.1 (Nat.mul B_BIN (Nat.add q13.2.1 (Nat.mul B_BIN (q14.2.1))))))))))))))))))))))))))))
    let pra := Nat.add q0.2.2.1 (Nat.mul B_BIN (Nat.add q1.2.2.1 (Nat.mul B_BIN (Nat.add q2.2.2.1 (Nat.mul B_BIN (Nat.add q3.2.2.1 (Nat.mul B_BIN (Nat.add q4.2.2.1 (Nat.mul B_BIN (Nat.add q5.2.2.1 (Nat.mul B_BIN (Nat.add q6.2.2.1 (Nat.mul B_BIN (Nat.add q7.2.2.1 (Nat.mul B_BIN (Nat.add q8.2.2.1 (Nat.mul B_BIN (Nat.add q9.2.2.1 (Nat.mul B_BIN (Nat.add q10.2.2.1 (Nat.mul B_BIN (Nat.add q11.2.2.1 (Nat.mul B_BIN (Nat.add q12.2.2.1 (Nat.mul B_BIN (Nat.add q13.2.2.1 (Nat.mul B_BIN (q14.2.2.1))))))))))))))))))))))))))))
    let pma := Nat.add q0.2.2.2 (Nat.mul B_BIN (Nat.add q1.2.2.2 (Nat.mul B_BIN (Nat.add q2.2.2.2 (Nat.mul B_BIN (Nat.add q3.2.2.2 (Nat.mul B_BIN (Nat.add q4.2.2.2 (Nat.mul B_BIN (Nat.add q5.2.2.2 (Nat.mul B_BIN (Nat.add q6.2.2.2 (Nat.mul B_BIN (Nat.add q7.2.2.2 (Nat.mul B_BIN (Nat.add q8.2.2.2 (Nat.mul B_BIN (Nat.add q9.2.2.2 (Nat.mul B_BIN (Nat.add q10.2.2.2 (Nat.mul B_BIN (Nat.add q11.2.2.2 (Nat.mul B_BIN (Nat.add q12.2.2.2 (Nat.mul B_BIN (Nat.add q13.2.2.2 (Nat.mul B_BIN (q14.2.2.2))))))))))))))))))))))))))))
    let s0 := q0.2.1
    let s1 := Nat.add s0 q1.2.1
    let s2 := Nat.add s1 q2.2.1
    let s3 := Nat.add s2 q3.2.1
    let s4 := Nat.add s3 q4.2.1
    let s5 := Nat.add s4 q5.2.1
    let s6 := Nat.add s5 q6.2.1
    let s7 := Nat.add s6 q7.2.1
    let s8 := Nat.add s7 q8.2.1
    let s9 := Nat.add s8 q9.2.1
    let s10 := Nat.add s9 q10.2.1
    let s11 := Nat.add s10 q11.2.1
    let s12 := Nat.add s11 q12.2.1
    let s13 := Nat.add s12 q13.2.1
    let s14 := Nat.add s13 q14.2.1
    (bad, pa, pra, pma, [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14])

def unpack15BinomIv (pL pR1 pR2 : Nat) (sAs sBs : List Nat) : Option (List Iv) :=
  match sAs, sBs with
  | [sA0, sA1, sA2, sA3, sA4, sA5, sA6, sA7, sA8, sA9, sA10, sA11, sA12, sA13, sA14],
    [sB0, sB1, sB2, sB3, sB4, sB5, sB6, sB7, sB8, sB9, sB10, sB11, sB12, sB13, sB14] =>
    let r0 := natUnbiasIv M_BIN M_BIN MM_BIN 1 9634213593615369365975678310686264293263346237440000 (Nat.mod pL B_BIN) sA0 sB0 (Nat.add (Nat.mod pR1 B_BIN) (Nat.mod pR2 B_BIN))
    let pL := Nat.div pL B_BIN; let pR1 := Nat.div pR1 B_BIN; let pR2 := Nat.div pR2 B_BIN
    let r1 := natUnbiasIv M_BIN M_BIN MM_BIN 2 9634213593615369365975678310686264293263346237440000 (Nat.mod pL B_BIN) sA1 sB1 (Nat.add (Nat.mod pR1 B_BIN) (Nat.mod pR2 B_BIN))
    let pL := Nat.div pL B_BIN; let pR1 := Nat.div pR1 B_BIN; let pR2 := Nat.div pR2 B_BIN
    let r2 := natUnbiasIv M_BIN M_BIN MM_BIN 3 4817106796807684682987839155343132146631673118720000 (Nat.mod pL B_BIN) sA2 sB2 (Nat.add (Nat.mod pR1 B_BIN) (Nat.mod pR2 B_BIN))
    let pL := Nat.div pL B_BIN; let pR1 := Nat.div pR1 B_BIN; let pR2 := Nat.div pR2 B_BIN
    let r3 := natUnbiasIv M_BIN M_BIN MM_BIN 4 1605702265602561560995946385114377382210557706240000 (Nat.mod pL B_BIN) sA3 sB3 (Nat.add (Nat.mod pR1 B_BIN) (Nat.mod pR2 B_BIN))
    let pL := Nat.div pL B_BIN; let pR1 := Nat.div pR1 B_BIN; let pR2 := Nat.div pR2 B_BIN
    let r4 := natUnbiasIv M_BIN M_BIN MM_BIN 5 401425566400640390248986596278594345552639426560000 (Nat.mod pL B_BIN) sA4 sB4 (Nat.add (Nat.mod pR1 B_BIN) (Nat.mod pR2 B_BIN))
    let pL := Nat.div pL B_BIN; let pR1 := Nat.div pR1 B_BIN; let pR2 := Nat.div pR2 B_BIN
    let r5 := natUnbiasIv M_BIN M_BIN MM_BIN 6 80285113280128078049797319255718869110527885312000 (Nat.mod pL B_BIN) sA5 sB5 (Nat.add (Nat.mod pR1 B_BIN) (Nat.mod pR2 B_BIN))
    let pL := Nat.div pL B_BIN; let pR1 := Nat.div pR1 B_BIN; let pR2 := Nat.div pR2 B_BIN
    let r6 := natUnbiasIv M_BIN M_BIN MM_BIN 7 13380852213354679674966219875953144851754647552000 (Nat.mod pL B_BIN) sA6 sB6 (Nat.add (Nat.mod pR1 B_BIN) (Nat.mod pR2 B_BIN))
    let pL := Nat.div pL B_BIN; let pR1 := Nat.div pR1 B_BIN; let pR2 := Nat.div pR2 B_BIN
    let r7 := natUnbiasIv M_BIN M_BIN MM_BIN 8 1911550316193525667852317125136163550250663936000 (Nat.mod pL B_BIN) sA7 sB7 (Nat.add (Nat.mod pR1 B_BIN) (Nat.mod pR2 B_BIN))
    let pL := Nat.div pL B_BIN; let pR1 := Nat.div pR1 B_BIN; let pR2 := Nat.div pR2 B_BIN
    let r8 := natUnbiasIv M_BIN M_BIN MM_BIN 9 238943789524190708481539640642020443781332992000 (Nat.mod pL B_BIN) sA8 sB8 (Nat.add (Nat.mod pR1 B_BIN) (Nat.mod pR2 B_BIN))
    let pL := Nat.div pL B_BIN; let pR1 := Nat.div pR1 B_BIN; let pR2 := Nat.div pR2 B_BIN
    let r9 := natUnbiasIv M_BIN M_BIN MM_BIN 10 26549309947132300942393293404668938197925888000 (Nat.mod pL B_BIN) sA9 sB9 (Nat.add (Nat.mod pR1 B_BIN) (Nat.mod pR2 B_BIN))
    let pL := Nat.div pL B_BIN; let pR1 := Nat.div pR1 B_BIN; let pR2 := Nat.div pR2 B_BIN
    let r10 := natUnbiasIv M_BIN M_BIN MM_BIN 11 2654930994713230094239329340466893819792588800 (Nat.mod pL B_BIN) sA10 sB10 (Nat.add (Nat.mod pR1 B_BIN) (Nat.mod pR2 B_BIN))
    let pL := Nat.div pL B_BIN; let pR1 := Nat.div pR1 B_BIN; let pR2 := Nat.div pR2 B_BIN
    let r11 := natUnbiasIv M_BIN M_BIN MM_BIN 12 241357363155748190385393576406081256344780800 (Nat.mod pL B_BIN) sA11 sB11 (Nat.add (Nat.mod pR1 B_BIN) (Nat.mod pR2 B_BIN))
    let pL := Nat.div pL B_BIN; let pR1 := Nat.div pR1 B_BIN; let pR2 := Nat.div pR2 B_BIN
    let r12 := natUnbiasIv M_BIN M_BIN MM_BIN 13 20113113596312349198782798033840104695398400 (Nat.mod pL B_BIN) sA12 sB12 (Nat.add (Nat.mod pR1 B_BIN) (Nat.mod pR2 B_BIN))
    let pL := Nat.div pL B_BIN; let pR1 := Nat.div pR1 B_BIN; let pR2 := Nat.div pR2 B_BIN
    let r13 := natUnbiasIv M_BIN M_BIN MM_BIN 14 1547162584331719169137138310295392668876800 (Nat.mod pL B_BIN) sA13 sB13 (Nat.add (Nat.mod pR1 B_BIN) (Nat.mod pR2 B_BIN))
    let pL := Nat.div pL B_BIN; let pR1 := Nat.div pR1 B_BIN; let pR2 := Nat.div pR2 B_BIN
    let r14 := natUnbiasIv M_BIN M_BIN MM_BIN 15 110511613166551369224081307878242333491200 (Nat.mod pL B_BIN) sA14 sB14 (Nat.add (Nat.mod pR1 B_BIN) (Nat.mod pR2 B_BIN))
    some [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14]
  | _, _ => none

def unpack14EnergyCore (pL pR1 pR2 : Nat) (sAs sBs : List Nat) : Nat × Nat × Nat × Nat × Nat :=
  match sAs, sBs with
  | [_, sA1, sA2, sA3, sA4, sA5, sA6, sA7, sA8, sA9, sA10, sA11, sA12, sA13, sA14],
    [_, sB1, sB2, sB3, sB4, sB5, sB6, sB7, sB8, sB9, sB10, sB11, sB12, sB13, sB14] =>
    let pL1 := Nat.div pL B_BIN; let pR11 := Nat.div pR1 B_BIN; let pR21 := Nat.div pR2 B_BIN
    let t1 := energyStepNat pL1 pR11 pR21 sA1 sB1 994646472819573284310764496293641680200912301594695434880927953786318994025066751066112 6962525309737012990175351474055491777865223702897839762771599108496094203849128017920000 9634213593615369365975678310686264293263346237440000 9634213593615369365975678310686264293263346237439999
    let pL2 := Nat.div pL1 B_BIN; let pR12 := Nat.div pR11 B_BIN; let pR22 := Nat.div pR21 B_BIN
    let t2 := energyStepNat pL2 pR12 pR22 sA2 sB2 1491969709229359926466146744440462520301368452392043152321391930679478491037600126599168 10443787964605519485263027211083237657163621960731390278181720352057877012510345789440000 9634213593615369365975678310686264293263346237440000 9634213593615369365975678310686264293263346237439999
    let pL3 := Nat.div pL2 B_BIN; let pR13 := Nat.div pR12 B_BIN; let pR23 := Nat.div pR22 B_BIN
    let t3 := energyStepNat pL3 pR13 pR23 sA3 sB3 1989292945639146568621528992587283360401824603189390869761855907572637988050133502132224 13925050619474025980350702948110983531644913421757256110604002440276527674539890442240000 4817106796807684682987839155343132146631673118720000 4817106796807684682987839155343132146631673118719999
    let pL4 := Nat.div pL3 B_BIN; let pR14 := Nat.div pR13 B_BIN; let pR24 := Nat.div pR23 B_BIN
    let t4 := energyStepNat pL4 pR14 pR24 sA4 sB4 2486616182048933210776911240734104200502280753986738587202319884465797485062666877665280 17406313274342532475438378685138729406126204882783121943026284528495178336569435095040000 1605702265602561560995946385114377382210557706240000 1605702265602561560995946385114377382210557706239999
    let pL5 := Nat.div pL4 B_BIN; let pR15 := Nat.div pR14 B_BIN; let pR25 := Nat.div pR24 B_BIN
    let t5 := energyStepNat pL5 pR15 pR25 sA5 sB5 2983939418458719852932293488880925040602736904784086304642783861358956982075200253198336 20887575929211038970526054422166475284621752007815391677938432579499772454125374013440000 401425566400640390248986596278594345552639426560000 401425566400640390248986596278594345552639426559999
    let pL6 := Nat.div pL5 B_BIN; let pR16 := Nat.div pR15 B_BIN; let pR26 := Nat.div pR25 B_BIN
    let t6 := energyStepNat pL6 pR16 pR26 sA6 sB6 3481262654868506495087675737027745880703193055581434022083247838252116479087733628731392 24368838584079545465613730159194221165044141851570735286045716292641619430333982179328000 80285113280128078049797319255718869110527885312000 80285113280128078049797319255718869110527885311999
    let pL7 := Nat.div pL6 B_BIN; let pR17 := Nat.div pR16 B_BIN; let pR27 := Nat.div pR26 B_BIN
    let t7 := energyStepNat pL7 pR17 pR27 sA7 sB7 3978585891278293137243057985174566720803649206378781739523711815145275976100267004264448 27850101238948051960701405896221967045640482774099689729927560864170857289615400763392000 13380852213354679674966219875953144851754647552000 13380852213354679674966219875953144851754647551999
    let pL8 := Nat.div pL7 B_BIN; let pR18 := Nat.div pR17 B_BIN; let pR28 := Nat.div pR27 B_BIN
    let t8 := energyStepNat pL8 pR18 pR28 sA8 sB8 4475909127688079779398440233321387560904105357176129456964175792038435473112800379797504 31331363893816558455789081633249712926332401212438320457202021291956903326409352544256000 1911550316193525667852317125136163550250663936000 1911550316193525667852317125136163550250663935999
    let pL9 := Nat.div pL8 B_BIN; let pR19 := Nat.div pR18 B_BIN; let pR29 := Nat.div pR28 B_BIN
    let t9 := energyStepNat pL9 pR19 pR29 sA9 sB9 4973232364097866421553822481468208401004561507973477174404639768931594970125333755330560 34812626548685064950876757370277458807032204795831249477856372527884136037848088313856000 238943789524190708481539640642020443781332992000 238943789524190708481539640642020443781332991999
    let pL10 := Nat.div pL9 B_BIN; let pR110 := Nat.div pR19 B_BIN; let pR210 := Nat.div pR29 B_BIN
    let t10 := energyStepNat pL10 pR110 pR210 sA10 sB10 5470555600507653063709204729615029241105017658770824891845103745824754467137867130863616 38293889203553571445964433107305204687735167747107887242322868565726524352932377264128000 26549309947132300942393293404668938197925888000 26549309947132300942393293404668938197925887999
    let pL11 := Nat.div pL10 B_BIN; let pR111 := Nat.div pR110 B_BIN; let pR211 := Nat.div pR210 B_BIN
    let t11 := energyStepNat pL11 pR111 pR211 sA11 sB11 5967878836917439705864586977761850081205473809568172609285567722717913964150400506396672 41775151858422077941052108844332950568438321853416144359356149835281426284371691280793600 2654930994713230094239329340466893819792588800 2654930994713230094239329340466893819792588799
    let pL12 := Nat.div pL11 B_BIN; let pR112 := Nat.div pR111 B_BIN; let pR212 := Nat.div pR211 B_BIN
    let t12 := energyStepNat pL12 pR112 pR212 sA12 sB12 6465202073327226348019969225908670921305929960365520326726031699611073461162933881929728 45256414513290584436139784581360696449141509991112606436884275445330601473268149911552000 241357363155748190385393576406081256344780800 241357363155748190385393576406081256344780799
    let pL13 := Nat.div pL12 B_BIN; let pR113 := Nat.div pR112 B_BIN; let pR213 := Nat.div pR212 B_BIN
    let t13 := energyStepNat pL13 pR113 pR213 sA13 sB13 6962525309737012990175351474055491761406386111162868044166495676504232958175467257462784 48737677168159090931227460318388442329844702815164536455189764371771718546909002570137600 20113113596312349198782798033840104695398400 20113113596312349198782798033840104695398399
    let pL14 := Nat.div pL13 B_BIN; let pR114 := Nat.div pR113 B_BIN; let pR214 := Nat.div pR213 B_BIN
    let t14 := energyStepNat pL14 pR114 pR214 sA14 sB14 7459848546146799632330733722202312601506842261960215761606959653397392455188000632995840 52218939823027597426315136055416188210547895835706114683623587778629401028064724176076800 1547162584331719169137138310295392668876800 1547162584331719169137138310295392668876799
    let badQ := Nat.add t1.1 (Nat.add t2.1 (Nat.add t3.1 (Nat.add t4.1 (Nat.add t5.1 (Nat.add t6.1 (Nat.add t7.1 (Nat.add t8.1 (Nat.add t9.1 (Nat.add t10.1 (Nat.add t11.1 (Nat.add t12.1 (Nat.add t13.1 t14.1))))))))))))
    let aLP := Nat.add t1.2.1 (Nat.add t3.2.1 (Nat.add t5.2.1 (Nat.add t7.2.1 (Nat.add t9.2.1 (Nat.add t11.2.1 t13.2.1)))))
    let aLN := Nat.add t2.2.2 (Nat.add t4.2.2 (Nat.add t6.2.2 (Nat.add t8.2.2 (Nat.add t10.2.2 (Nat.add t12.2.2 t14.2.2)))))
    let aHP := Nat.add t1.2.2 (Nat.add t3.2.2 (Nat.add t5.2.2 (Nat.add t7.2.2 (Nat.add t9.2.2 (Nat.add t11.2.2 t13.2.2)))))
    let aHN := Nat.add t2.2.1 (Nat.add t4.2.1 (Nat.add t6.2.1 (Nat.add t8.2.1 (Nat.add t10.2.1 (Nat.add t12.2.1 t14.2.1)))))
    (badQ, aLP, aLN, aHP, aHN)
  | _, _ => (1, 0, 0, 0, 0)

def unpack14EnergySum (pL pR1 pR2 : Nat) (sAs sBs : List Nat) : Option (Nat × Nat × Nat × Nat) :=
  let u := unpack14EnergyCore pL pR1 pR2 sAs sBs
  match Nat.beq u.1 0 with | true => some (u.2.1, u.2.2.1, u.2.2.2.1, u.2.2.2.2) | false => none

def m2mCoreNat (dLo dHi sLo sHi : Nat) (negD : Bool) (cM : List Iv) : Option (List Iv) :=
  let (bA, pa, pra, pma, sAs) := pack15PurePowBin dLo dHi negD
  let (bB, pb, prb, _, phb, sBs) := pack15IvPowBin sLo sHi false cM
  match Nat.beq (Nat.add bA bB) 0 with
  | false => none
  | true => unpack15BinomIv (Nat.mul pa pb) (Nat.mul pra phb) (Nat.mul pma prb) sAs sBs

def m2mChildContribNatOpt (mP hP mC hC : Int) (cM : List Iv) : Option (List Iv) :=
  match hP, hC with
  | Int.ofNat hPN, Int.ofNat hCN =>
    match Nat.beq hPN 0 with
    | true => none
    | false =>
      let (negD, dmN) := match Int.sub mC mP with | Int.ofNat v => (false, v) | Int.negSucc v => (true, Nat.add v 1)
      let hPNm1 := Nat.sub hPN 1
      m2mCoreNat (Nat.div (Nat.mul dmN S) hPN) (Nat.div (Nat.add (Nat.mul dmN S) hPNm1) hPN)
                 (Nat.div (Nat.mul hCN S) hPN) (Nat.div (Nat.add (Nat.mul hCN S) hPNm1) hPN) negD cM
  | _, _ => none

def energyTail15Nat (wAN wBN rhoHi : Nat) : Nat :=
  match Nat.ble rhoHi S with
  | false => 0
  | true =>
    let rp2 := Nat.div (Nat.add (Nat.mul rhoHi rhoHi) Sm1) S
    let rp3 := Nat.div (Nat.add (Nat.mul rp2 rhoHi) Sm1) S
    let rp6 := Nat.div (Nat.add (Nat.mul rp3 rp3) Sm1) S
    let rp12 := Nat.div (Nat.add (Nat.mul rp6 rp6) Sm1) S
    let rp := Nat.div (Nat.add (Nat.mul rp12 rp3) Sm1) S
    let ww := Nat.div (Nat.add (Nat.mul wAN wBN) Sm1) S
    let wwr := Nat.div (Nat.add (Nat.mul ww rp) Sm1) S
    let tDen := Nat.mul 15 (Nat.sub S rhoHi)
    Nat.div (Nat.add (Nat.mul wwr S) (Nat.sub tDen 1)) tDen

def evalM2LEnergyCoreNatTail (ad rhoHi tail aLo aHi bLo bHi : Nat) (negA : Bool) (MA MB : List Iv) : Option Iv :=
  let pA := pack15IvPowBin aLo aHi negA MA
  let pB := pack15IvPowBin bLo bHi (!negA) MB
  match Nat.ble rhoHi Sm1, Nat.beq (Nat.add pA.1 pB.1) 0 with
  | true, true =>
    match unpack14EnergySum (Nat.mul pA.2.1 pB.2.1) (Nat.mul pA.2.2.1 pB.2.2.2.2.1) (Nat.mul pA.2.2.2.1 pB.2.2.1) pA.2.2.2.2.2 pB.2.2.2.2.2 with
    | none => none
    | some (aLP, aLN, aHP, aHN) =>
      let acc0 := ivMul (logDiv ad S) (ivMul (MA.headD ivZero) (MB.headD ivZero))
      let serLo := Int.sub (Int.ofNat (Nat.add aLP 33940390623186167629470522353291270708627892809)) (Int.ofNat (Nat.add (Nat.add aLN 2439061893308843474624972859764911184701070384) tail))
      let serHi := Int.sub (Int.ofNat (Nat.add (Nat.add aHP 33940390623186167629470522353291270708627892809) tail)) (Int.ofNat (Nat.add aHN 2439061893308843474624972859764911184701070384))
      some (Int.add acc0.1 serLo, Int.add acc0.2 serHi)
  | _, _ => none

def evalM2LEnergyCoreNat (ad wAN wBN rhoHi aLo aHi bLo bHi : Nat) (negA : Bool) (MA MB : List Iv) : Option Iv :=
  evalM2LEnergyCoreNatTail ad rhoHi (energyTail15Nat wAN wBN rhoHi) aLo aHi bLo bHi negA MA MB

def evalM2LEnergyNatOpt (A B : NodeData) : Option Iv :=
  match A.2.2.2.1, B.2.2.2.1, A.2.2.2.2.1, B.2.2.2.2.1 with
  | Int.ofNat hAN, Int.ofNat hBN, Int.ofNat wAN, Int.ofNat wBN =>
    let sa := intSignAbs (Int.sub A.2.2.1 B.2.2.1)
    match Nat.beq sa.2 0 with
    | true => none
    | false =>
      let adm1 := Nat.sub sa.2 1
      let rhoHi := Nat.div (Nat.add (Nat.mul (Nat.add hAN hBN) S) adm1) sa.2
      evalM2LEnergyCoreNat sa.2 wAN wBN rhoHi
        (Nat.div (Nat.mul hAN S) sa.2) (Nat.div (Nat.add (Nat.mul hAN S) adm1) sa.2)
        (Nat.div (Nat.mul hBN S) sa.2) (Nat.div (Nat.add (Nat.mul hBN S) adm1) sa.2)
        sa.1 A.2.2.2.2.2 B.2.2.2.2.2
  | _, _, _, _ => none

def pack15L2L (L : LocalPoly) : Nat × Nat × Nat × List Nat :=
  match L with
  | [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14] =>
    let q0 := ivDivPowMulMR MA_L2L 16384 87178291200 x14
    let q1 := ivDivPowMulMR MA_L2L 8192 6227020800 x13
    let q2 := ivDivPowMulMR MA_L2L 4096 479001600 x12
    let q3 := ivDivPowMulMR MA_L2L 2048 39916800 x11
    let q4 := ivDivPowMulMR MA_L2L 1024 3628800 x10
    let q5 := ivDivPowMulMR MA_L2L 512 362880 x9
    let q6 := ivDivPowMulMR MA_L2L 256 40320 x8
    let q7 := ivDivPowMulMR MA_L2L 128 5040 x7
    let q8 := ivDivPowMulMR MA_L2L 64 720 x6
    let q9 := ivDivPowMulMR MA_L2L 32 120 x5
    let q10 := ivDivPowMulMR MA_L2L 16 24 x4
    let q11 := ivDivPowMulMR MA_L2L 8 6 x3
    let q12 := ivDivPowMulMR MA_L2L 4 2 x2
    let q13 := ivDivPowMulMR MA_L2L 2 1 x1
    let q14 := ivDivPowMulMR MA_L2L 1 1 x0
    let bad := Nat.add q0.1 (Nat.add q1.1 (Nat.add q2.1 (Nat.add q3.1 (Nat.add q4.1 (Nat.add q5.1 (Nat.add q6.1 (Nat.add q7.1 (Nat.add q8.1 (Nat.add q9.1 (Nat.add q10.1 (Nat.add q11.1 (Nat.add q12.1 (Nat.add q13.1 q14.1)))))))))))))
    let pv := Nat.add q0.2.1 (Nat.mul B_L2L (Nat.add q1.2.1 (Nat.mul B_L2L (Nat.add q2.2.1 (Nat.mul B_L2L (Nat.add q3.2.1 (Nat.mul B_L2L (Nat.add q4.2.1 (Nat.mul B_L2L (Nat.add q5.2.1 (Nat.mul B_L2L (Nat.add q6.2.1 (Nat.mul B_L2L (Nat.add q7.2.1 (Nat.mul B_L2L (Nat.add q8.2.1 (Nat.mul B_L2L (Nat.add q9.2.1 (Nat.mul B_L2L (Nat.add q10.2.1 (Nat.mul B_L2L (Nat.add q11.2.1 (Nat.mul B_L2L (Nat.add q12.2.1 (Nat.mul B_L2L (Nat.add q13.2.1 (Nat.mul B_L2L (q14.2.1))))))))))))))))))))))))))))
    let prv := Nat.add q0.2.2 (Nat.mul B_L2L (Nat.add q1.2.2 (Nat.mul B_L2L (Nat.add q2.2.2 (Nat.mul B_L2L (Nat.add q3.2.2 (Nat.mul B_L2L (Nat.add q4.2.2 (Nat.mul B_L2L (Nat.add q5.2.2 (Nat.mul B_L2L (Nat.add q6.2.2 (Nat.mul B_L2L (Nat.add q7.2.2 (Nat.mul B_L2L (Nat.add q8.2.2 (Nat.mul B_L2L (Nat.add q9.2.2 (Nat.mul B_L2L (Nat.add q10.2.2 (Nat.mul B_L2L (Nat.add q11.2.2 (Nat.mul B_L2L (Nat.add q12.2.2 (Nat.mul B_L2L (Nat.add q13.2.2 (Nat.mul B_L2L (q14.2.2))))))))))))))))))))))))))))
    let s0 := q0.2.1
    let s1 := Nat.add s0 q1.2.1
    let s2 := Nat.add s1 q2.2.1
    let s3 := Nat.add s2 q3.2.1
    let s4 := Nat.add s3 q4.2.1
    let s5 := Nat.add s4 q5.2.1
    let s6 := Nat.add s5 q6.2.1
    let s7 := Nat.add s6 q7.2.1
    let s8 := Nat.add s7 q8.2.1
    let s9 := Nat.add s8 q9.2.1
    let s10 := Nat.add s9 q10.2.1
    let s11 := Nat.add s10 q11.2.1
    let s12 := Nat.add s11 q12.2.1
    let s13 := Nat.add s12 q13.2.1
    let s14 := Nat.add s13 q14.2.1
    (bad, pv, prv, [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14])
  | _ => (1, 0, 0, [])

def l2lShiftHalfNatOpt (L : LocalPoly) (sign : Int) : Option LocalPoly :=
  let (bad, pv, prv, sAs) := pack15L2L L
  match Nat.beq bad 0, sAs with
  | true, [sA0, sA1, sA2, sA3, sA4, sA5, sA6, sA7, sA8, sA9, sA10, sA11, sA12, sA13, sA14] =>
    let isNeg := match sign with | Int.negSucc _ => true | Int.ofNat _ => false
    let pL := Nat.mul pv (match isNeg with | true => l2lNegPacked | false => l2lPosPacked)
    let pR := Nat.mul prv l2lAbsPacked
    let o0 := natUnbiasIv MA_L2L MB_L2L MAMB_L2L 1 7600054456551997440000 (Nat.mod pL B_L2L) sA0 (match isNeg with | true => 362056198144 | false => 362056198144) (Nat.mod pR B_L2L)
    let pL := Nat.div pL B_L2L; let pR := Nat.div pR B_L2L
    let o1 := natUnbiasIv MA_L2L MB_L2L MAMB_L2L 2 542861032610856960000 (Nat.mod pL B_L2L) sA1 (match isNeg with | true => 549755813888 | false => 724112396288) (Nat.mod pR B_L2L)
    let pL := Nat.div pL B_L2L; let pR := Nat.div pR B_L2L
    let o2 := natUnbiasIv MA_L2L MB_L2L MAMB_L2L 3 41758540970065920000 (Nat.mod pL B_L2L) sA2 (match isNeg with | true => 868222866432 | false => 1042579448832) (Nat.mod pR B_L2L)
    let pL := Nat.div pL B_L2L; let pR := Nat.div pR B_L2L
    let o3 := natUnbiasIv MA_L2L MB_L2L MAMB_L2L 4 3479878414172160000 (Nat.mod pL B_L2L) sA3 (match isNeg with | true => 1128571058176 | false => 1331987070976) (Nat.mod pR B_L2L)
    let pL := Nat.div pL B_L2L; let pR := Nat.div pR B_L2L
    let o4 := natUnbiasIv MA_L2L MB_L2L MAMB_L2L 5 316352583106560000 (Nat.mod pL B_L2L) sA4 (match isNeg with | true => 1407081393920 | false => 1610497406720) (Nat.mod pR B_L2L)
    let pL := Nat.div pL B_L2L; let pR := Nat.div pR B_L2L
    let o5 := natUnbiasIv MA_L2L MB_L2L MAMB_L2L 6 31635258310656000 (Nat.mod pL B_L2L) sA5 (match isNeg with | true => 1681232815104 | false => 1886101799424) (Nat.mod pR B_L2L)
    let pL := Nat.div pL B_L2L; let pR := Nat.div pR B_L2L
    let o6 := natUnbiasIv MA_L2L MB_L2L MAMB_L2L 7 3515028701184000 (Nat.mod pL B_L2L) sA6 (match isNeg with | true => 1956231803008 | false => 2161100787328) (Nat.mod pR B_L2L)
    let pL := Nat.div pL B_L2L; let pR := Nat.div pR B_L2L
    let o7 := natUnbiasIv MA_L2L MB_L2L MAMB_L2L 8 439378587648000 (Nat.mod pL B_L2L) sA7 (match isNeg with | true => 2231092412672 | false => 2435995991552) (Nat.mod pR B_L2L)
    let pL := Nat.div pL B_L2L; let pR := Nat.div pR B_L2L
    let o8 := natUnbiasIv MA_L2L MB_L2L MAMB_L2L 9 62768369664000 (Nat.mod pL B_L2L) sA8 (match isNeg with | true => 2505972481776 | false => 2710876060656) (Nat.mod pR B_L2L)
    let pL := Nat.div pL B_L2L; let pR := Nat.div pR B_L2L
    let o9 := natUnbiasIv MA_L2L MB_L2L MAMB_L2L 10 10461394944000 (Nat.mod pL B_L2L) sA9 (match isNeg with | true => 2780850148480 | false => 2985754207840) (Nat.mod pR B_L2L)
    let pL := Nat.div pL B_L2L; let pR := Nat.div pR B_L2L
    let o10 := natUnbiasIv MA_L2L MB_L2L MAMB_L2L 11 2092278988800 (Nat.mod pL B_L2L) sA10 (match isNeg with | true => 3055728079448 | false => 3260632138808) (Nat.mod pR B_L2L)
    let pL := Nat.div pL B_L2L; let pR := Nat.div pR B_L2L
    let o11 := natUnbiasIv MA_L2L MB_L2L MAMB_L2L 12 523069747200 (Nat.mod pL B_L2L) sA11 (match isNeg with | true => 3330605984208 | false => 3535510047936) (Nat.mod pR B_L2L)
    let pL := Nat.div pL B_L2L; let pR := Nat.div pR B_L2L
    let o12 := natUnbiasIv MA_L2L MB_L2L MAMB_L2L 13 174356582400 (Nat.mod pL B_L2L) sA12 (match isNeg with | true => 3605483891334 | false => 3810387955062) (Nat.mod pR B_L2L)
    let pL := Nat.div pL B_L2L; let pR := Nat.div pR B_L2L
    let o13 := natUnbiasIv MA_L2L MB_L2L MAMB_L2L 14 87178291200 (Nat.mod pL B_L2L) sA13 (match isNeg with | true => 3880361798264 | false => 4085265862020) (Nat.mod pR B_L2L)
    let pL := Nat.div pL B_L2L; let pR := Nat.div pR B_L2L
    let o14 := natUnbiasIv MA_L2L MB_L2L MAMB_L2L 15 87178291200 (Nat.mod pL B_L2L) sA14 (match isNeg with | true => 4155239705209 | false => 4360143768965) (Nat.mod pR B_L2L)
    some [o14, o13, o12, o11, o10, o9, o8, o7, o6, o5, o4, o3, o2, o1, o0]
  | _, _ => none

def l2lShiftHalfBothNatOpt (L : LocalPoly) : Option (LocalPoly × LocalPoly) :=
  let (bad, pv, prv, sAs) := pack15L2L L
  match Nat.beq bad 0, sAs with
  | true, [sA0, sA1, sA2, sA3, sA4, sA5, sA6, sA7, sA8, sA9, sA10, sA11, sA12, sA13, sA14] =>
    let pLN := Nat.mul pv l2lNegPacked
    let pLP := Nat.mul pv l2lPosPacked
    let pR := Nat.mul prv l2lAbsPacked
    let r0 := Nat.mod pR B_L2L
    let n0 := natUnbiasIv MA_L2L MB_L2L MAMB_L2L 1 7600054456551997440000 (Nat.mod pLN B_L2L) sA0 362056198144 r0
    let p0 := natUnbiasIv MA_L2L MB_L2L MAMB_L2L 1 7600054456551997440000 (Nat.mod pLP B_L2L) sA0 362056198144 r0
    let pLN := Nat.div pLN B_L2L; let pLP := Nat.div pLP B_L2L; let pR := Nat.div pR B_L2L
    let r1 := Nat.mod pR B_L2L
    let n1 := natUnbiasIv MA_L2L MB_L2L MAMB_L2L 2 542861032610856960000 (Nat.mod pLN B_L2L) sA1 549755813888 r1
    let p1 := natUnbiasIv MA_L2L MB_L2L MAMB_L2L 2 542861032610856960000 (Nat.mod pLP B_L2L) sA1 724112396288 r1
    let pLN := Nat.div pLN B_L2L; let pLP := Nat.div pLP B_L2L; let pR := Nat.div pR B_L2L
    let r2 := Nat.mod pR B_L2L
    let n2 := natUnbiasIv MA_L2L MB_L2L MAMB_L2L 3 41758540970065920000 (Nat.mod pLN B_L2L) sA2 868222866432 r2
    let p2 := natUnbiasIv MA_L2L MB_L2L MAMB_L2L 3 41758540970065920000 (Nat.mod pLP B_L2L) sA2 1042579448832 r2
    let pLN := Nat.div pLN B_L2L; let pLP := Nat.div pLP B_L2L; let pR := Nat.div pR B_L2L
    let r3 := Nat.mod pR B_L2L
    let n3 := natUnbiasIv MA_L2L MB_L2L MAMB_L2L 4 3479878414172160000 (Nat.mod pLN B_L2L) sA3 1128571058176 r3
    let p3 := natUnbiasIv MA_L2L MB_L2L MAMB_L2L 4 3479878414172160000 (Nat.mod pLP B_L2L) sA3 1331987070976 r3
    let pLN := Nat.div pLN B_L2L; let pLP := Nat.div pLP B_L2L; let pR := Nat.div pR B_L2L
    let r4 := Nat.mod pR B_L2L
    let n4 := natUnbiasIv MA_L2L MB_L2L MAMB_L2L 5 316352583106560000 (Nat.mod pLN B_L2L) sA4 1407081393920 r4
    let p4 := natUnbiasIv MA_L2L MB_L2L MAMB_L2L 5 316352583106560000 (Nat.mod pLP B_L2L) sA4 1610497406720 r4
    let pLN := Nat.div pLN B_L2L; let pLP := Nat.div pLP B_L2L; let pR := Nat.div pR B_L2L
    let r5 := Nat.mod pR B_L2L
    let n5 := natUnbiasIv MA_L2L MB_L2L MAMB_L2L 6 31635258310656000 (Nat.mod pLN B_L2L) sA5 1681232815104 r5
    let p5 := natUnbiasIv MA_L2L MB_L2L MAMB_L2L 6 31635258310656000 (Nat.mod pLP B_L2L) sA5 1886101799424 r5
    let pLN := Nat.div pLN B_L2L; let pLP := Nat.div pLP B_L2L; let pR := Nat.div pR B_L2L
    let r6 := Nat.mod pR B_L2L
    let n6 := natUnbiasIv MA_L2L MB_L2L MAMB_L2L 7 3515028701184000 (Nat.mod pLN B_L2L) sA6 1956231803008 r6
    let p6 := natUnbiasIv MA_L2L MB_L2L MAMB_L2L 7 3515028701184000 (Nat.mod pLP B_L2L) sA6 2161100787328 r6
    let pLN := Nat.div pLN B_L2L; let pLP := Nat.div pLP B_L2L; let pR := Nat.div pR B_L2L
    let r7 := Nat.mod pR B_L2L
    let n7 := natUnbiasIv MA_L2L MB_L2L MAMB_L2L 8 439378587648000 (Nat.mod pLN B_L2L) sA7 2231092412672 r7
    let p7 := natUnbiasIv MA_L2L MB_L2L MAMB_L2L 8 439378587648000 (Nat.mod pLP B_L2L) sA7 2435995991552 r7
    let pLN := Nat.div pLN B_L2L; let pLP := Nat.div pLP B_L2L; let pR := Nat.div pR B_L2L
    let r8 := Nat.mod pR B_L2L
    let n8 := natUnbiasIv MA_L2L MB_L2L MAMB_L2L 9 62768369664000 (Nat.mod pLN B_L2L) sA8 2505972481776 r8
    let p8 := natUnbiasIv MA_L2L MB_L2L MAMB_L2L 9 62768369664000 (Nat.mod pLP B_L2L) sA8 2710876060656 r8
    let pLN := Nat.div pLN B_L2L; let pLP := Nat.div pLP B_L2L; let pR := Nat.div pR B_L2L
    let r9 := Nat.mod pR B_L2L
    let n9 := natUnbiasIv MA_L2L MB_L2L MAMB_L2L 10 10461394944000 (Nat.mod pLN B_L2L) sA9 2780850148480 r9
    let p9 := natUnbiasIv MA_L2L MB_L2L MAMB_L2L 10 10461394944000 (Nat.mod pLP B_L2L) sA9 2985754207840 r9
    let pLN := Nat.div pLN B_L2L; let pLP := Nat.div pLP B_L2L; let pR := Nat.div pR B_L2L
    let r10 := Nat.mod pR B_L2L
    let n10 := natUnbiasIv MA_L2L MB_L2L MAMB_L2L 11 2092278988800 (Nat.mod pLN B_L2L) sA10 3055728079448 r10
    let p10 := natUnbiasIv MA_L2L MB_L2L MAMB_L2L 11 2092278988800 (Nat.mod pLP B_L2L) sA10 3260632138808 r10
    let pLN := Nat.div pLN B_L2L; let pLP := Nat.div pLP B_L2L; let pR := Nat.div pR B_L2L
    let r11 := Nat.mod pR B_L2L
    let n11 := natUnbiasIv MA_L2L MB_L2L MAMB_L2L 12 523069747200 (Nat.mod pLN B_L2L) sA11 3330605984208 r11
    let p11 := natUnbiasIv MA_L2L MB_L2L MAMB_L2L 12 523069747200 (Nat.mod pLP B_L2L) sA11 3535510047936 r11
    let pLN := Nat.div pLN B_L2L; let pLP := Nat.div pLP B_L2L; let pR := Nat.div pR B_L2L
    let r12 := Nat.mod pR B_L2L
    let n12 := natUnbiasIv MA_L2L MB_L2L MAMB_L2L 13 174356582400 (Nat.mod pLN B_L2L) sA12 3605483891334 r12
    let p12 := natUnbiasIv MA_L2L MB_L2L MAMB_L2L 13 174356582400 (Nat.mod pLP B_L2L) sA12 3810387955062 r12
    let pLN := Nat.div pLN B_L2L; let pLP := Nat.div pLP B_L2L; let pR := Nat.div pR B_L2L
    let r13 := Nat.mod pR B_L2L
    let n13 := natUnbiasIv MA_L2L MB_L2L MAMB_L2L 14 87178291200 (Nat.mod pLN B_L2L) sA13 3880361798264 r13
    let p13 := natUnbiasIv MA_L2L MB_L2L MAMB_L2L 14 87178291200 (Nat.mod pLP B_L2L) sA13 4085265862020 r13
    let pLN := Nat.div pLN B_L2L; let pLP := Nat.div pLP B_L2L; let pR := Nat.div pR B_L2L
    let r14 := Nat.mod pR B_L2L
    let n14 := natUnbiasIv MA_L2L MB_L2L MAMB_L2L 15 87178291200 (Nat.mod pLN B_L2L) sA14 4155239705209 r14
    let p14 := natUnbiasIv MA_L2L MB_L2L MAMB_L2L 15 87178291200 (Nat.mod pLP B_L2L) sA14 4360143768965 r14
    some ([n14, n13, n12, n11, n10, n9, n8, n7, n6, n5, n4, n3, n2, n1, n0],
          [p14, p13, p12, p11, p10, p9, p8, p7, p6, p5, p4, p3, p2, p1, p0])
  | _, _ => none

def pack14PanelM2L (bLo bHi : Nat) (negB : Bool) (MB : List Iv) :
    Nat × Nat × Nat × Nat × Nat × Nat × Nat × List Nat :=
  match MB with
  | [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14] =>
    let bl0 := S; let bh0 := S
    let bl1 := Nat.div (Nat.mul bl0 bLo) S; let bh1 := Nat.div (Nat.add (Nat.mul bh0 bHi) Sm1) S
    let bl2 := Nat.div (Nat.mul bl1 bLo) S; let bh2 := Nat.div (Nat.add (Nat.mul bh1 bHi) Sm1) S
    let bl3 := Nat.div (Nat.mul bl2 bLo) S; let bh3 := Nat.div (Nat.add (Nat.mul bh2 bHi) Sm1) S
    let bl4 := Nat.div (Nat.mul bl3 bLo) S; let bh4 := Nat.div (Nat.add (Nat.mul bh3 bHi) Sm1) S
    let bl5 := Nat.div (Nat.mul bl4 bLo) S; let bh5 := Nat.div (Nat.add (Nat.mul bh4 bHi) Sm1) S
    let bl6 := Nat.div (Nat.mul bl5 bLo) S; let bh6 := Nat.div (Nat.add (Nat.mul bh5 bHi) Sm1) S
    let bl7 := Nat.div (Nat.mul bl6 bLo) S; let bh7 := Nat.div (Nat.add (Nat.mul bh6 bHi) Sm1) S
    let bl8 := Nat.div (Nat.mul bl7 bLo) S; let bh8 := Nat.div (Nat.add (Nat.mul bh7 bHi) Sm1) S
    let bl9 := Nat.div (Nat.mul bl8 bLo) S; let bh9 := Nat.div (Nat.add (Nat.mul bh8 bHi) Sm1) S
    let bl10 := Nat.div (Nat.mul bl9 bLo) S; let bh10 := Nat.div (Nat.add (Nat.mul bh9 bHi) Sm1) S
    let bl11 := Nat.div (Nat.mul bl10 bLo) S; let bh11 := Nat.div (Nat.add (Nat.mul bh10 bHi) Sm1) S
    let bl12 := Nat.div (Nat.mul bl11 bLo) S; let bh12 := Nat.div (Nat.add (Nat.mul bh11 bHi) Sm1) S
    let bl13 := Nat.div (Nat.mul bl12 bLo) S; let bh13 := Nat.div (Nat.add (Nat.mul bh12 bHi) Sm1) S
    let bl14 := Nat.div (Nat.mul bl13 bLo) S; let bh14 := Nat.div (Nat.add (Nat.mul bh13 bHi) Sm1) S
    let q0 := ivMulNatPosMR MA_M2L 87178291200 bl0 bh0 b0
    let q1 := ivMulNatMR MA_M2L 87178291200 bl1 bh1 negB b1
    let q2 := ivMulNatPosMR MA_M2L 43589145600 bl2 bh2 b2
    let q3 := ivMulNatMR MA_M2L 14529715200 bl3 bh3 negB b3
    let q4 := ivMulNatPosMR MA_M2L 3632428800 bl4 bh4 b4
    let q5 := ivMulNatMR MA_M2L 726485760 bl5 bh5 negB b5
    let q6 := ivMulNatPosMR MA_M2L 121080960 bl6 bh6 b6
    let q7 := ivMulNatMR MA_M2L 17297280 bl7 bh7 negB b7
    let q8 := ivMulNatPosMR MA_M2L 2162160 bl8 bh8 b8
    let q9 := ivMulNatMR MA_M2L 240240 bl9 bh9 negB b9
    let q10 := ivMulNatPosMR MA_M2L 24024 bl10 bh10 b10
    let q11 := ivMulNatMR MA_M2L 2184 bl11 bh11 negB b11
    let q12 := ivMulNatPosMR MA_M2L 182 bl12 bh12 b12
    let q13 := ivMulNatMR MA_M2L 14 bl13 bh13 negB b13
    let q14 := ivMulNatPosMR MA_M2L 1 bl14 bh14 b14
    let bad := Nat.add q0.1 (Nat.add q1.1 (Nat.add q2.1 (Nat.add q3.1 (Nat.add q4.1 (Nat.add q5.1 (Nat.add q6.1 (Nat.add q7.1 (Nat.add q8.1 (Nat.add q9.1 (Nat.add q10.1 (Nat.add q11.1 (Nat.add q12.1 (Nat.add q13.1 q14.1)))))))))))))
    let cLP := 0; let cLN := 0; let cHP := 0; let cHN := 0
    let qLo := Nat.div (Nat.sub (Nat.add q1.2.1 11417981541647679048466287755595961207934976000) (Nat.add MA_M2L q1.2.2.1)) 87178291200
    let qHi := Nat.div (Nat.add (Nat.sub (Nat.add (Nat.add q1.2.1 11417981541647679048466287755595961207934976000) q1.2.2.1) MA_M2L) 87178291199) 87178291200
    let cLP := Nat.add cLP qLo; let cHP := Nat.add cHP qHi
    let qLo := Nat.div (Nat.sub (Nat.add q2.2.1 11417981541647679048466287755595961207934976000) (Nat.add MA_M2L q2.2.2.1)) 87178291200
    let qHi := Nat.div (Nat.add (Nat.sub (Nat.add (Nat.add q2.2.1 11417981541647679048466287755595961207934976000) q2.2.2.1) MA_M2L) 87178291199) 87178291200
    let cLN := Nat.add cLN qHi; let cHN := Nat.add cHN qLo
    let qLo := Nat.div (Nat.sub (Nat.add q3.2.1 11417981541647679048466287755595961164345830400) (Nat.add MA_M2L q3.2.2.1)) 43589145600
    let qHi := Nat.div (Nat.add (Nat.sub (Nat.add (Nat.add q3.2.1 11417981541647679048466287755595961164345830400) q3.2.2.1) MA_M2L) 43589145599) 43589145600
    let cLP := Nat.add cLP qLo; let cHP := Nat.add cHP qHi
    let qLo := Nat.div (Nat.sub (Nat.add q4.2.1 11417981541647679048466287755595961106226969600) (Nat.add MA_M2L q4.2.2.1)) 14529715200
    let qHi := Nat.div (Nat.add (Nat.sub (Nat.add (Nat.add q4.2.1 11417981541647679048466287755595961106226969600) q4.2.2.1) MA_M2L) 14529715199) 14529715200
    let cLN := Nat.add cLN qHi; let cHN := Nat.add cHN qLo
    let qLo := Nat.div (Nat.sub (Nat.add q5.2.1 11417981541647679048466287755595961095329683200) (Nat.add MA_M2L q5.2.2.1)) 3632428800
    let qHi := Nat.div (Nat.add (Nat.sub (Nat.add (Nat.add q5.2.1 11417981541647679048466287755595961095329683200) q5.2.2.1) MA_M2L) 3632428799) 3632428800
    let cLP := Nat.add cLP qLo; let cHP := Nat.add cHP qHi
    let qLo := Nat.div (Nat.sub (Nat.add q6.2.1 11417981541647679048466287755595961092423740160) (Nat.add MA_M2L q6.2.2.1)) 726485760
    let qHi := Nat.div (Nat.add (Nat.sub (Nat.add (Nat.add q6.2.1 11417981541647679048466287755595961092423740160) q6.2.2.1) MA_M2L) 726485759) 726485760
    let cLN := Nat.add cLN qHi; let cHN := Nat.add cHN qLo
    let qLo := Nat.div (Nat.sub (Nat.add q7.2.1 11417981541647679048466287755595961091212930560) (Nat.add MA_M2L q7.2.2.1)) 121080960
    let qHi := Nat.div (Nat.add (Nat.sub (Nat.add (Nat.add q7.2.1 11417981541647679048466287755595961091212930560) q7.2.2.1) MA_M2L) 121080959) 121080960
    let cLP := Nat.add cLP qLo; let cHP := Nat.add cHP qHi
    let qLo := Nat.div (Nat.sub (Nat.add q8.2.1 11417981541647679048466287755595961091091849600) (Nat.add MA_M2L q8.2.2.1)) 17297280
    let qHi := Nat.div (Nat.add (Nat.sub (Nat.add (Nat.add q8.2.1 11417981541647679048466287755595961091091849600) q8.2.2.1) MA_M2L) 17297279) 17297280
    let cLN := Nat.add cLN qHi; let cHN := Nat.add cHN qLo
    let qLo := Nat.div (Nat.sub (Nat.add q9.2.1 11417981541647679048466287755595961091065903680) (Nat.add MA_M2L q9.2.2.1)) 2162160
    let qHi := Nat.div (Nat.add (Nat.sub (Nat.add (Nat.add q9.2.1 11417981541647679048466287755595961091065903680) q9.2.2.1) MA_M2L) 2162159) 2162160
    let cLP := Nat.add cLP qLo; let cHP := Nat.add cHP qHi
    let qLo := Nat.div (Nat.sub (Nat.add q10.2.1 11417981541647679048466287755595961091062300080) (Nat.add MA_M2L q10.2.2.1)) 240240
    let qHi := Nat.div (Nat.add (Nat.sub (Nat.add (Nat.add q10.2.1 11417981541647679048466287755595961091062300080) q10.2.2.1) MA_M2L) 240239) 240240
    let cLN := Nat.add cLN qHi; let cHN := Nat.add cHN qLo
    let qLo := Nat.div (Nat.sub (Nat.add q11.2.1 11417981541647679048466287755595961091062011792) (Nat.add MA_M2L q11.2.2.1)) 24024
    let qHi := Nat.div (Nat.add (Nat.sub (Nat.add (Nat.add q11.2.1 11417981541647679048466287755595961091062011792) q11.2.2.1) MA_M2L) 24023) 24024
    let cLP := Nat.add cLP qLo; let cHP := Nat.add cHP qHi
    let qLo := Nat.div (Nat.sub (Nat.add q12.2.1 11417981541647679048466287755595961091061976848) (Nat.add MA_M2L q12.2.2.1)) 2184
    let qHi := Nat.div (Nat.add (Nat.sub (Nat.add (Nat.add q12.2.1 11417981541647679048466287755595961091061976848) q12.2.2.1) MA_M2L) 2183) 2184
    let cLN := Nat.add cLN qHi; let cHN := Nat.add cHN qLo
    let qLo := Nat.div (Nat.sub (Nat.add q13.2.1 11417981541647679048466287755595961091061973208) (Nat.add MA_M2L q13.2.2.1)) 182
    let qHi := Nat.div (Nat.add (Nat.sub (Nat.add (Nat.add q13.2.1 11417981541647679048466287755595961091061973208) q13.2.2.1) MA_M2L) 181) 182
    let cLP := Nat.add cLP qLo; let cHP := Nat.add cHP qHi
    let qLo := Nat.div (Nat.sub (Nat.add q14.2.1 11417981541647679048466287755595961091061973012) (Nat.add MA_M2L q14.2.2.1)) 14
    let qHi := Nat.div (Nat.add (Nat.sub (Nat.add (Nat.add q14.2.1 11417981541647679048466287755595961091061973012) q14.2.2.1) MA_M2L) 13) 14
    let cLN := Nat.add cLN qHi; let cHN := Nat.add cHN qLo
    let pv := Nat.add q0.2.1 (Nat.mul B_M2L (Nat.add q1.2.1 (Nat.mul B_M2L (Nat.add q2.2.1 (Nat.mul B_M2L (Nat.add q3.2.1 (Nat.mul B_M2L (Nat.add q4.2.1 (Nat.mul B_M2L (Nat.add q5.2.1 (Nat.mul B_M2L (Nat.add q6.2.1 (Nat.mul B_M2L (Nat.add q7.2.1 (Nat.mul B_M2L (Nat.add q8.2.1 (Nat.mul B_M2L (Nat.add q9.2.1 (Nat.mul B_M2L (Nat.add q10.2.1 (Nat.mul B_M2L (Nat.add q11.2.1 (Nat.mul B_M2L (Nat.add q12.2.1 (Nat.mul B_M2L (q13.2.1))))))))))))))))))))))))))
    let prv := Nat.add q0.2.2.1 (Nat.mul B_M2L (Nat.add q1.2.2.1 (Nat.mul B_M2L (Nat.add q2.2.2.1 (Nat.mul B_M2L (Nat.add q3.2.2.1 (Nat.mul B_M2L (Nat.add q4.2.2.1 (Nat.mul B_M2L (Nat.add q5.2.2.1 (Nat.mul B_M2L (Nat.add q6.2.2.1 (Nat.mul B_M2L (Nat.add q7.2.2.1 (Nat.mul B_M2L (Nat.add q8.2.2.1 (Nat.mul B_M2L (Nat.add q9.2.2.1 (Nat.mul B_M2L (Nat.add q10.2.2.1 (Nat.mul B_M2L (Nat.add q11.2.2.1 (Nat.mul B_M2L (Nat.add q12.2.2.1 (Nat.mul B_M2L (q13.2.2.1))))))))))))))))))))))))))
    let s0 := q0.2.1
    let s1 := Nat.add s0 q1.2.1
    let s2 := Nat.add s1 q2.2.1
    let s3 := Nat.add s2 q3.2.1
    let s4 := Nat.add s3 q4.2.1
    let s5 := Nat.add s4 q5.2.1
    let s6 := Nat.add s5 q6.2.1
    let s7 := Nat.add s6 q7.2.1
    let s8 := Nat.add s7 q8.2.1
    let s9 := Nat.add s8 q9.2.1
    let s10 := Nat.add s9 q10.2.1
    let s11 := Nat.add s10 q11.2.1
    let s12 := Nat.add s11 q12.2.1
    let s13 := Nat.add s12 q13.2.1
    (bad, pv, prv, cLP, cLN, cHP, cHN, [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13])
  | _ => (1, 0, 0, 0, 0, 0, 0, [])

def unpack14PanelAdd (aLo aHi : Nat) (negB : Bool) (pL pR : Nat) (sAs : List Nat) (r0 : Iv) (Ltail : List Iv) : Option LocalPoly :=
  match sAs, Ltail with
  | [sA0, sA1, sA2, sA3, sA4, sA5, sA6, sA7, sA8, sA9, sA10, sA11, sA12, sA13],
    [l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14] =>
    let al1 := aLo; let ah1 := aHi
    let al2 := Nat.div (Nat.mul al1 aLo) S; let ah2 := Nat.div (Nat.add (Nat.mul ah1 aHi) Sm1) S
    let al3 := Nat.div (Nat.mul al2 aLo) S; let ah3 := Nat.div (Nat.add (Nat.mul ah2 aHi) Sm1) S
    let al4 := Nat.div (Nat.mul al3 aLo) S; let ah4 := Nat.div (Nat.add (Nat.mul ah3 aHi) Sm1) S
    let al5 := Nat.div (Nat.mul al4 aLo) S; let ah5 := Nat.div (Nat.add (Nat.mul ah4 aHi) Sm1) S
    let al6 := Nat.div (Nat.mul al5 aLo) S; let ah6 := Nat.div (Nat.add (Nat.mul ah5 aHi) Sm1) S
    let al7 := Nat.div (Nat.mul al6 aLo) S; let ah7 := Nat.div (Nat.add (Nat.mul ah6 aHi) Sm1) S
    let al8 := Nat.div (Nat.mul al7 aLo) S; let ah8 := Nat.div (Nat.add (Nat.mul ah7 aHi) Sm1) S
    let al9 := Nat.div (Nat.mul al8 aLo) S; let ah9 := Nat.div (Nat.add (Nat.mul ah8 aHi) Sm1) S
    let al10 := Nat.div (Nat.mul al9 aLo) S; let ah10 := Nat.div (Nat.add (Nat.mul ah9 aHi) Sm1) S
    let al11 := Nat.div (Nat.mul al10 aLo) S; let ah11 := Nat.div (Nat.add (Nat.mul ah10 aHi) Sm1) S
    let al12 := Nat.div (Nat.mul al11 aLo) S; let ah12 := Nat.div (Nat.add (Nat.mul ah11 aHi) Sm1) S
    let al13 := Nat.div (Nat.mul al12 aLo) S; let ah13 := Nat.div (Nat.add (Nat.mul ah12 aHi) Sm1) S
    let al14 := Nat.div (Nat.mul al13 aLo) S; let ah14 := Nat.div (Nat.add (Nat.mul ah13 aHi) Sm1) S
    let sj14 := natUnbiasIv MA_M2L MB_M2L MAMB_M2L 1 7600054456551997440000 (Nat.mod pL B_M2L) sA0 10952848384 (Nat.mod pR B_M2L)
    let r14 := ivAdd l14 (ivMulSignedNat2 al14 ah14 true sj14)
    let pL := Nat.div pL B_M2L; let pR := Nat.div pR B_M2L
    let sj13 := natUnbiasIv MA_M2L MB_M2L MAMB_M2L 2 542861032610856960000 (Nat.mod pL B_M2L) sA1 28611719168 (Nat.mod pR B_M2L)
    let r13 := ivAdd l13 (ivMulSignedNat2 al13 ah13 negB sj13)
    let pL := Nat.div pL B_M2L; let pR := Nat.div pR B_M2L
    let sj12 := natUnbiasIv MA_M2L MB_M2L MAMB_M2L 3 41758540970065920000 (Nat.mod pL B_M2L) sA2 45751671552 (Nat.mod pR B_M2L)
    let r12 := ivAdd l12 (ivMulSignedNat2 al12 ah12 true sj12)
    let pL := Nat.div pL B_M2L; let pR := Nat.div pR B_M2L
    let sj11 := natUnbiasIv MA_M2L MB_M2L MAMB_M2L 4 3479878414172160000 (Nat.mod pL B_M2L) sA3 62935169536 (Nat.mod pR B_M2L)
    let r11 := ivAdd l11 (ivMulSignedNat2 al11 ah11 negB sj11)
    let pL := Nat.div pL B_M2L; let pR := Nat.div pR B_M2L
    let sj10 := natUnbiasIv MA_M2L MB_M2L MAMB_M2L 5 316352583106560000 (Nat.mod pL B_M2L) sA4 80114675840 (Nat.mod pR B_M2L)
    let r10 := ivAdd l10 (ivMulSignedNat2 al10 ah10 true sj10)
    let pL := Nat.div pL B_M2L; let pR := Nat.div pR B_M2L
    let sj9 := natUnbiasIv MA_M2L MB_M2L MAMB_M2L 6 31635258310656000 (Nat.mod pL B_M2L) sA5 97294585344 (Nat.mod pR B_M2L)
    let r9 := ivAdd l9 (ivMulSignedNat2 al9 ah9 negB sj9)
    let pL := Nat.div pL B_M2L; let pR := Nat.div pR B_M2L
    let sj8 := natUnbiasIv MA_M2L MB_M2L MAMB_M2L 7 3515028701184000 (Nat.mod pL B_M2L) sA6 114474449488 (Nat.mod pR B_M2L)
    let r8 := ivAdd l8 (ivMulSignedNat2 al8 ah8 true sj8)
    let pL := Nat.div pL B_M2L; let pR := Nat.div pR B_M2L
    let sj7 := natUnbiasIv MA_M2L MB_M2L MAMB_M2L 8 439378587648000 (Nat.mod pL B_M2L) sA7 131654319392 (Nat.mod pR B_M2L)
    let r7 := ivAdd l7 (ivMulSignedNat2 al7 ah7 negB sj7)
    let pL := Nat.div pL B_M2L; let pR := Nat.div pR B_M2L
    let sj6 := natUnbiasIv MA_M2L MB_M2L MAMB_M2L 9 62768369664000 (Nat.mod pL B_M2L) sA8 148834188456 (Nat.mod pR B_M2L)
    let r6 := ivAdd l6 (ivMulSignedNat2 al6 ah6 true sj6)
    let pL := Nat.div pL B_M2L; let pR := Nat.div pR B_M2L
    let sj5 := natUnbiasIv MA_M2L MB_M2L MAMB_M2L 10 10461394944000 (Nat.mod pL B_M2L) sA9 166014057664 (Nat.mod pR B_M2L)
    let r5 := ivAdd l5 (ivMulSignedNat2 al5 ah5 negB sj5)
    let pL := Nat.div pL B_M2L; let pR := Nat.div pR B_M2L
    let sj4 := natUnbiasIv MA_M2L MB_M2L MAMB_M2L 11 2092278988800 (Nat.mod pL B_M2L) sA10 183193926842 (Nat.mod pR B_M2L)
    let r4 := ivAdd l4 (ivMulSignedNat2 al4 ah4 true sj4)
    let pL := Nat.div pL B_M2L; let pR := Nat.div pR B_M2L
    let sj3 := natUnbiasIv MA_M2L MB_M2L MAMB_M2L 12 523069747200 (Nat.mod pL B_M2L) sA11 200373796028 (Nat.mod pR B_M2L)
    let r3 := ivAdd l3 (ivMulSignedNat2 al3 ah3 negB sj3)
    let pL := Nat.div pL B_M2L; let pR := Nat.div pR B_M2L
    let sj2 := natUnbiasIv MA_M2L MB_M2L MAMB_M2L 13 174356582400 (Nat.mod pL B_M2L) sA12 217553665211 (Nat.mod pR B_M2L)
    let r2 := ivAdd l2 (ivMulSignedNat2 al2 ah2 true sj2)
    let pL := Nat.div pL B_M2L; let pR := Nat.div pR B_M2L
    let sj1 := natUnbiasIv MA_M2L MB_M2L MAMB_M2L 14 87178291200 (Nat.mod pL B_M2L) sA13 234733534396 (Nat.mod pR B_M2L)
    let r1 := ivAdd l1 (ivMulSignedNat2 al1 ah1 negB sj1)
    some [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14]
  | _, _ => none

def panelTail15Nat (wBN rhoHi : Nat) : Nat :=
  match Nat.ble rhoHi S with
  | false => 0
  | true =>
    let rp2 := Nat.div (Nat.add (Nat.mul rhoHi rhoHi) Sm1) S
    let rp3 := Nat.div (Nat.add (Nat.mul rp2 rhoHi) Sm1) S
    let rp6 := Nat.div (Nat.add (Nat.mul rp3 rp3) Sm1) S
    let rp12 := Nat.div (Nat.add (Nat.mul rp6 rp6) Sm1) S
    let rp := Nat.div (Nat.add (Nat.mul rp12 rp3) Sm1) S
    let wr := Nat.div (Nat.add (Nat.mul wBN rp) Sm1) S
    let tDen := Nat.mul 15 (Nat.sub S rhoHi)
    Nat.div (Nat.add (Nat.mul wr S) (Nat.sub tDen 1)) tDen

def addM2LToLocalCoreNatTail (ad rhoHi tail aLo aHi bLo bHi : Nat) (negB : Bool) (l0 : Iv) (lTail MB : List Iv) : Option LocalPoly :=
  let pk := pack14PanelM2L bLo bHi negB MB
  match Nat.ble rhoHi Sm1, Nat.beq pk.1 0 with
  | true, true =>
    let c0Init := ivMul (logDiv ad S) (MB.headD ivZero)
    let c0Lo := Int.add c0Init.1 (Int.sub (Int.ofNat (Nat.add pk.2.2.2.1 820846327776040012411901369543860969786994236)) (Int.ofNat (Nat.add (Nat.add pk.2.2.2.2.1 63216814932087208007449304202898163701306914) tail)))
    let c0Hi := Int.add c0Init.2 (Int.sub (Int.ofNat (Nat.add (Nat.add pk.2.2.2.2.2.1 820846327776040012411901369543860969786994236) tail)) (Int.ofNat (Nat.add pk.2.2.2.2.2.2.1 63216814932087208007449304202898163701306914)))
    let r0 := (Int.add l0.1 (Int.mul c0Hi (-2)), Int.add l0.2 (Int.mul c0Lo (-2)))
    unpack14PanelAdd aLo aHi negB (Nat.mul pk.2.1 m2lPacked) (Nat.mul pk.2.2.1 m2lAbsPacked) pk.2.2.2.2.2.2.2 r0 lTail
  | _, _ => none

def addM2LToLocalCoreNat (ad wBN rhoHi aLo aHi bLo bHi : Nat) (negB : Bool) (l0 : Iv) (lTail MB : List Iv) : Option LocalPoly :=
  addM2LToLocalCoreNatTail ad rhoHi (panelTail15Nat wBN rhoHi) aLo aHi bLo bHi negB l0 lTail MB

def addM2LToLocalNatOpt (L : LocalPoly) (mP hP : Int) (B : NodeData) : Option LocalPoly :=
  match L, hP, B.2.2.2.1, B.2.2.2.2.1 with
  | l0 :: lTail, Int.ofNat hPN, Int.ofNat hBN, Int.ofNat wBN =>
    let sa := intSignAbs (Int.sub mP B.2.2.1)
    match Nat.beq sa.2 0 with
    | true => none
    | false =>
      let adm1 := Nat.sub sa.2 1
      let rhoHi := Nat.div (Nat.add (Nat.mul (Nat.add hPN hBN) S) adm1) sa.2
      addM2LToLocalCoreNat sa.2 wBN rhoHi
        (Nat.div (Nat.mul hPN S) sa.2) (Nat.div (Nat.add (Nat.mul hPN S) adm1) sa.2)
        (Nat.div (Nat.mul hBN S) sa.2) (Nat.div (Nat.add (Nat.mul hBN S) adm1) sa.2)
        (!sa.1) l0 lTail B.2.2.2.2.2
  | _, _, _, _ => none

def pack7IvPowBin (pLo pHi : Nat) (neg : Bool) (xs : List Iv) : Nat × Nat × Nat × Nat × Nat × List Nat :=
  match xs with
  | x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: _ =>
    let pl0 := S; let ph0 := S
    let pl1 := Nat.div (Nat.mul pl0 pLo) S; let ph1 := Nat.div (Nat.add (Nat.mul ph0 pHi) Sm1) S
    let pl2 := Nat.div (Nat.mul pl1 pLo) S; let ph2 := Nat.div (Nat.add (Nat.mul ph1 pHi) Sm1) S
    let pl3 := Nat.div (Nat.mul pl2 pLo) S; let ph3 := Nat.div (Nat.add (Nat.mul ph2 pHi) Sm1) S
    let pl4 := Nat.div (Nat.mul pl3 pLo) S; let ph4 := Nat.div (Nat.add (Nat.mul ph3 pHi) Sm1) S
    let pl5 := Nat.div (Nat.mul pl4 pLo) S; let ph5 := Nat.div (Nat.add (Nat.mul ph4 pHi) Sm1) S
    let pl6 := Nat.div (Nat.mul pl5 pLo) S; let ph6 := Nat.div (Nat.add (Nat.mul ph5 pHi) Sm1) S
    let q0 := ivMulNatPosMR M_BIN 87178291200 pl0 ph0 x0
    let q1 := ivMulNatMR M_BIN 87178291200 pl1 ph1 neg x1
    let q2 := ivMulNatPosMR M_BIN 43589145600 pl2 ph2 x2
    let q3 := ivMulNatMR M_BIN 14529715200 pl3 ph3 neg x3
    let q4 := ivMulNatPosMR M_BIN 3632428800 pl4 ph4 x4
    let q5 := ivMulNatMR M_BIN 726485760 pl5 ph5 neg x5
    let q6 := ivMulNatPosMR M_BIN 121080960 pl6 ph6 x6
    let bad := Nat.add q0.1 (Nat.add q1.1 (Nat.add q2.1 (Nat.add q3.1 (Nat.add q4.1 (Nat.add q5.1 q6.1)))))
    let pa := Nat.add q0.2.1 (Nat.mul B_BIN (Nat.add q1.2.1 (Nat.mul B_BIN (Nat.add q2.2.1 (Nat.mul B_BIN (Nat.add q3.2.1 (Nat.mul B_BIN (Nat.add q4.2.1 (Nat.mul B_BIN (Nat.add q5.2.1 (Nat.mul B_BIN (q6.2.1))))))))))))
    let pra := Nat.add q0.2.2.1 (Nat.mul B_BIN (Nat.add q1.2.2.1 (Nat.mul B_BIN (Nat.add q2.2.2.1 (Nat.mul B_BIN (Nat.add q3.2.2.1 (Nat.mul B_BIN (Nat.add q4.2.2.1 (Nat.mul B_BIN (Nat.add q5.2.2.1 (Nat.mul B_BIN (q6.2.2.1))))))))))))
    let pma := Nat.add q0.2.2.2 (Nat.mul B_BIN (Nat.add q1.2.2.2 (Nat.mul B_BIN (Nat.add q2.2.2.2 (Nat.mul B_BIN (Nat.add q3.2.2.2 (Nat.mul B_BIN (Nat.add q4.2.2.2 (Nat.mul B_BIN (Nat.add q5.2.2.2 (Nat.mul B_BIN (q6.2.2.2))))))))))))
    let phb := Nat.add (Nat.add q0.2.2.2 q0.2.2.1) (Nat.mul B_BIN (Nat.add (Nat.add q1.2.2.2 q1.2.2.1) (Nat.mul B_BIN (Nat.add (Nat.add q2.2.2.2 q2.2.2.1) (Nat.mul B_BIN (Nat.add (Nat.add q3.2.2.2 q3.2.2.1) (Nat.mul B_BIN (Nat.add (Nat.add q4.2.2.2 q4.2.2.1) (Nat.mul B_BIN (Nat.add (Nat.add q5.2.2.2 q5.2.2.1) (Nat.mul B_BIN ((Nat.add q6.2.2.2 q6.2.2.1)))))))))))))
    let s0 := q0.2.1
    let s1 := Nat.add s0 q1.2.1
    let s2 := Nat.add s1 q2.2.1
    let s3 := Nat.add s2 q3.2.1
    let s4 := Nat.add s3 q4.2.1
    let s5 := Nat.add s4 q5.2.1
    let s6 := Nat.add s5 q6.2.1
    (bad, pa, pra, pma, phb, [s0, s1, s2, s3, s4, s5, s6])
  | _ => (1, 0, 0, 0, 0, [])

def unpack6EnergyCore (pL pR1 pR2 : Nat) (sAs sBs : List Nat) : Nat × Nat × Nat × Nat × Nat :=
  match sAs, sBs with
  | [_, sA1, sA2, sA3, sA4, sA5, sA6], [_, sB1, sB2, sB3, sB4, sB5, sB6] =>
    let pL1 := Nat.div pL B_BIN; let pR11 := Nat.div pR1 B_BIN; let pR21 := Nat.div pR2 B_BIN
    let t1 := energyStepNat pL1 pR11 pR21 sA1 sB1 994646472819573284310764496293641680200912301594695434880927953786318994025066751066112 6962525309737012990175351474055491777865223702897839762771599108496094203849128017920000 9634213593615369365975678310686264293263346237440000 9634213593615369365975678310686264293263346237439999
    let pL2 := Nat.div pL1 B_BIN; let pR12 := Nat.div pR11 B_BIN; let pR22 := Nat.div pR21 B_BIN
    let t2 := energyStepNat pL2 pR12 pR22 sA2 sB2 1491969709229359926466146744440462520301368452392043152321391930679478491037600126599168 10443787964605519485263027211083237657163621960731390278181720352057877012510345789440000 9634213593615369365975678310686264293263346237440000 9634213593615369365975678310686264293263346237439999
    let pL3 := Nat.div pL2 B_BIN; let pR13 := Nat.div pR12 B_BIN; let pR23 := Nat.div pR22 B_BIN
    let t3 := energyStepNat pL3 pR13 pR23 sA3 sB3 1989292945639146568621528992587283360401824603189390869761855907572637988050133502132224 13925050619474025980350702948110983531644913421757256110604002440276527674539890442240000 4817106796807684682987839155343132146631673118720000 4817106796807684682987839155343132146631673118719999
    let pL4 := Nat.div pL3 B_BIN; let pR14 := Nat.div pR13 B_BIN; let pR24 := Nat.div pR23 B_BIN
    let t4 := energyStepNat pL4 pR14 pR24 sA4 sB4 2486616182048933210776911240734104200502280753986738587202319884465797485062666877665280 17406313274342532475438378685138729406126204882783121943026284528495178336569435095040000 1605702265602561560995946385114377382210557706240000 1605702265602561560995946385114377382210557706239999
    let pL5 := Nat.div pL4 B_BIN; let pR15 := Nat.div pR14 B_BIN; let pR25 := Nat.div pR24 B_BIN
    let t5 := energyStepNat pL5 pR15 pR25 sA5 sB5 2983939418458719852932293488880925040602736904784086304642783861358956982075200253198336 20887575929211038970526054422166475284621752007815391677938432579499772454125374013440000 401425566400640390248986596278594345552639426560000 401425566400640390248986596278594345552639426559999
    let pL6 := Nat.div pL5 B_BIN; let pR16 := Nat.div pR15 B_BIN; let pR26 := Nat.div pR25 B_BIN
    let t6 := energyStepNat pL6 pR16 pR26 sA6 sB6 3481262654868506495087675737027745880703193055581434022083247838252116479087733628731392 24368838584079545465613730159194221165044141851570735286045716292641619430333982179328000 80285113280128078049797319255718869110527885312000 80285113280128078049797319255718869110527885311999
    let badQ := Nat.add t1.1 (Nat.add t2.1 (Nat.add t3.1 (Nat.add t4.1 (Nat.add t5.1 t6.1))))
    let aLP := Nat.add t1.2.1 (Nat.add t3.2.1 t5.2.1)
    let aLN := Nat.add t2.2.2 (Nat.add t4.2.2 t6.2.2)
    let aHP := Nat.add t1.2.2 (Nat.add t3.2.2 t5.2.2)
    let aHN := Nat.add t2.2.1 (Nat.add t4.2.1 t6.2.1)
    (badQ, aLP, aLN, aHP, aHN)
  | _, _ => (1, 0, 0, 0, 0)

def unpack6EnergySum (pL pR1 pR2 : Nat) (sAs sBs : List Nat) : Option (Nat × Nat × Nat × Nat) :=
  let u := unpack6EnergyCore pL pR1 pR2 sAs sBs
  match Nat.beq u.1 0 with | true => some (u.2.1, u.2.2.1, u.2.2.2.1, u.2.2.2.2) | false => none

def energyTail7Nat (wAN wBN rhoHi : Nat) : Nat :=
  match Nat.ble rhoHi S with
  | false => 0
  | true =>
    let rp2 := Nat.div (Nat.add (Nat.mul rhoHi rhoHi) Sm1) S
    let rp4 := Nat.div (Nat.add (Nat.mul rp2 rp2) Sm1) S
    let rp6 := Nat.div (Nat.add (Nat.mul rp4 rp2) Sm1) S
    let rp7 := Nat.div (Nat.add (Nat.mul rp6 rhoHi) Sm1) S
    let ww := Nat.div (Nat.add (Nat.mul wAN wBN) Sm1) S
    let wwr := Nat.div (Nat.add (Nat.mul ww rp7) Sm1) S
    let tDen := Nat.mul 7 (Nat.sub S rhoHi)
    Nat.div (Nat.add (Nat.mul wwr S) (Nat.sub tDen 1)) tDen

def evalM2LEnergyP6CoreNat (ad wAN wBN rhoHi aLo aHi bLo bHi : Nat) (negA : Bool) (MA MB : List Iv) : Option Iv :=
  match Nat.ble rhoHi Sm1 with
  | false => none
  | true =>
    let tail := energyTail7Nat wAN wBN rhoHi
    match Nat.ble tail 32000000000000 with
    | false => none
    | true =>
      let pA := pack7IvPowBin aLo aHi negA MA
      let pB := pack7IvPowBin bLo bHi (!negA) MB
      match Nat.beq (Nat.add pA.1 pB.1) 0 with
      | false => none
      | true =>
        match unpack6EnergySum (Nat.mul pA.2.1 pB.2.1) (Nat.mul pA.2.2.1 pB.2.2.2.2.1) (Nat.mul pA.2.2.2.1 pB.2.2.1) pA.2.2.2.2.2 pB.2.2.2.2.2 with
        | none => none
        | some (aLP, aLN, aHP, aHN) =>
          let acc0 := ivMul (logDiv ad S) (ivMul (MA.headD ivZero) (MB.headD ivZero))
          let serLo := Int.sub (Int.ofNat (Nat.add aLP 315453074417434291962786246948268907016)) (Int.ofNat (Nat.add (Nat.add aLN 55646934089673403164111205074494171459) tail))
          let serHi := Int.sub (Int.ofNat (Nat.add (Nat.add aHP 315453074417434291962786246948268907016) tail)) (Int.ofNat (Nat.add aHN 55646934089673403164111205074494171459))
          some (Int.add acc0.1 serLo, Int.add acc0.2 serHi)

def evalM2LEnergyP6NatOpt (A B : NodeData) : Option Iv :=
  match A.2.2.2.1, B.2.2.2.1, A.2.2.2.2.1, B.2.2.2.2.1 with
  | Int.ofNat hAN, Int.ofNat hBN, Int.ofNat wAN, Int.ofNat wBN =>
    let sa := intSignAbs (Int.sub A.2.2.1 B.2.2.1)
    match Nat.beq sa.2 0 with
    | true => none
    | false =>
      let adm1 := Nat.sub sa.2 1
      let rhoHi := Nat.div (Nat.add (Nat.mul (Nat.add hAN hBN) S) adm1) sa.2
      evalM2LEnergyP6CoreNat sa.2 wAN wBN rhoHi
        (Nat.div (Nat.mul hAN S) sa.2) (Nat.div (Nat.add (Nat.mul hAN S) adm1) sa.2)
        (Nat.div (Nat.mul hBN S) sa.2) (Nat.div (Nat.add (Nat.mul hBN S) adm1) sa.2)
        sa.1 A.2.2.2.2.2 B.2.2.2.2.2
  | _, _, _, _ => none

def evalSegTripletFast (tS : Int) (lg : Iv) : Iv × Iv × Iv :=
  let (negT, atVal) := match tS with | Int.ofNat v => (false, v) | Int.negSucc v => (true, Nat.add v 1)
  match Nat.beq atVal 0 with
  | true => (ivZero, ivZero, ivZero)
  | false =>
    let atSq := Nat.mul atVal atVal
    let t2Lo := Nat.div atSq S; let t2Hi := Nat.div (Nat.add atSq Sm1) S
    let t3Lo := Nat.div (Nat.mul t2Lo atVal) S; let t3Hi := Nat.div (Nat.add (Nat.mul t2Hi atVal) Sm1) S
    let t4Lo := Nat.div (Nat.mul t2Lo t2Lo) S; let t4Hi := Nat.div (Nat.add (Nat.mul t2Hi t2Hi) Sm1) S
    let hk := ivMulSignedNat1 t2Lo t2Hi false (ivSub (ivScalePos lg 1 2) c34Iv)
    let ld := ivMulSignedNat1 t3Lo t3Hi negT (ivSub (ivScalePos lg 1 6) c1136Iv)
    let lk := ivMulSignedNat1 t4Lo t4Hi false (ivSub (ivScalePos lg 1 24) c25288Iv)
    (hk, ld, lk)

def evalSegPairFast (getKnot : Nat → Int) (getHeight getSlope : Nat → Iv) (k1 k2 : Nat) : Iv :=
  let a1 := getKnot k1; let b1 := getKnot (Nat.add k1 1)
  let a2 := getKnot k2; let b2 := getKnot (Nat.add k2 1)
  let u1 := getHeight k1; let v1 := getHeight (Nat.add k1 1); let m1 := getSlope k1
  let u2 := getHeight k2; let v2 := getHeight (Nat.add k2 1); let m2 := getSlope k2
  let tbA := Int.sub b1 a2; let taA := Int.sub a1 a2
  let tbB := Int.sub b1 b2; let taB := Int.sub a1 b2
  let abA := tbA.natAbs; let aaA := taA.natAbs; let abB := tbB.natAbs; let aaB := taB.natAbs
  let lgbA := match Nat.beq abA 0 with | true => ivZero | false => logDiv abA S
  let lgaA := match Nat.beq aaA 0 with | true => ivZero | false => logDiv aaA S
  let lgbB := match Nat.beq abB 0 with
    | true => ivZero
    | false => match Nat.beq abB abA with
      | true => lgbA
      | false => match Nat.beq abB aaA with | true => lgaA | false => logDiv abB S
  let lgaB := match Nat.beq aaB 0 with
    | true => ivZero
    | false => match Nat.beq aaB abA with
      | true => lgbA
      | false => match Nat.beq aaB aaA with
        | true => lgaA
        | false => match Nat.beq aaB abB with | true => lgbB | false => logDiv aaB S
  let (hkbA, ldbA, lkbA) := evalSegTripletFast tbA lgbA
  let (hkaA, ldaA, lkaA) := evalSegTripletFast taA lgaA
  let (hkbB, ldbB, lkbB) := evalSegTripletFast tbB lgbB
  let (hkaB, ldaB, lkaB) := evalSegTripletFast taB lgaB
  let iHda := ivSub (ivSub (ivMul v1 hkbA) (ivMul m1 ldbA)) (ivSub (ivMul u1 hkaA) (ivMul m1 ldaA))
  let iHka := ivSub (ivSub (ivMul v1 ldbA) (ivMul m1 lkbA)) (ivSub (ivMul u1 ldaA) (ivMul m1 lkaA))
  let iHdb := ivSub (ivSub (ivMul v1 hkbB) (ivMul m1 ldbB)) (ivSub (ivMul u1 hkaB) (ivMul m1 ldaB))
  let iHkb := ivSub (ivSub (ivMul v1 ldbB) (ivMul m1 lkbB)) (ivSub (ivMul u1 ldaB) (ivMul m1 lkaB))
  ivAdd (ivSub (ivMul u2 iHda) (ivMul v2 iHdb)) (ivMul m2 (ivSub iHka iHkb))

def ivHalfNat (x : Iv) : Iv :=
  let lo := match x.1 with
    | Int.ofNat a => Int.ofNat (Nat.div a 2)
    | Int.negSucc a => Int.negSucc (Nat.div a 2)
  let hi := match x.2 with
    | Int.ofNat a => Int.ofNat (Nat.div (Nat.add a 1) 2)
    | Int.negSucc a => Int.negOfNat (Nat.div (Nat.add a 1) 2)
  (lo, hi)

def hdDeg3FastCore (eS mP : Int) (hPN hSq h3 h4 : Nat) : Poly3 :=
  let (negT, at0) := match Int.sub eS mP with | Int.ofNat v => (false, v) | Int.negSucc v => (true, Nat.add v 1)
  let lg := logDiv at0 S
  let c0 := ivMulSignedNat1 at0 at0 negT (ivSub lg ivOne)
  let c1 := ivMulSignedNat1 hPN hPN true lg
  let d2 := Nat.mul 2 at0
  let c2Lo := Nat.div hSq d2; let c2Hi := Nat.div (Nat.add hSq (Nat.sub d2 1)) d2
  let c2 : Iv := match negT with | true => (Int.negOfNat c2Hi, Int.negOfNat c2Lo) | false => (Int.ofNat c2Lo, Int.ofNat c2Hi)
  let d6 := Nat.mul 6 (Nat.mul at0 at0)
  let c3 : Iv := (Int.ofNat (Nat.div h3 d6), Int.ofNat (Nat.div (Nat.add h3 (Nat.sub d6 1)) d6))
  let denom := Nat.sub at0 hPN
  let d12 := Nat.mul 12 (Nat.mul (Nat.mul denom denom) denom)
  let tail := Nat.div (Nat.add h4 (Nat.sub d12 1)) d12
  ((Int.sub c0.1 (Int.ofNat tail), Int.add c0.2 (Int.ofNat tail)), c1, c2, c3)

def hdDeg3Fast (eS mP hP : Int) : Poly3 :=
  match hP with
  | Int.ofNat hPN =>
    let hSq := Nat.mul hPN hPN
    hdDeg3FastCore eS mP hPN hSq (Nat.mul hSq hPN) (Nat.mul hSq hSq)
  | Int.negSucc _ => hdDeg3OnPanel eS mP hP

def hkDeg3FastCore (eS mP : Int) (hPN h3 h4 h2Lo h2Hi : Nat) : Poly3 :=
  let (negT, at0) := match Int.sub eS mP with | Int.ofNat v => (false, v) | Int.negSucc v => (true, Nat.add v 1)
  match Nat.ble (Nat.add (Nat.mul 23 hPN) 1) (Nat.mul 20 at0) with
  | true =>
    let lg := logDiv at0 S
    let hlg := ivHalfNat lg
    let atSq := Nat.mul at0 at0
    let t2Lo := Nat.div atSq S; let t2Hi := Nat.div (Nat.add atSq Sm1) S
    let c0 := ivMulSignedNat1 t2Lo t2Hi false (ivSub hlg c34Iv)
    let hpat := Nat.mul hPN at0
    let ht := Nat.div hpat S; let htH := Nat.div (Nat.add hpat Sm1) S
    let c1 := ivMulSignedNat1 ht htH (!negT) (ivSub lg ivOne)
    let c2 := ivMulSignedNat1 h2Lo h2Hi false hlg
    let d6 := Nat.mul 6 (Nat.mul S at0)
    let c3Lo := Nat.div h3 d6; let c3Hi := Nat.div (Nat.add h3 (Nat.sub d6 1)) d6
    let c3 : Iv := match negT with | true => (Int.ofNat c3Lo, Int.ofNat c3Hi) | false => (Int.negOfNat c3Hi, Int.negOfNat c3Lo)
    let denom := Nat.sub at0 hPN
    let d24 := Nat.mul 24 (Nat.mul S (Nat.mul denom denom))
    let tail := Nat.div (Nat.add h4 (Nat.sub d24 1)) d24
    ((Int.sub c0.1 (Int.ofNat tail), Int.add c0.2 (Int.ofNat tail)), c1, c2, c3)
  | false =>
    let rMax := Nat.add at0 hPN
    let rMin := Nat.sub at0 hPN
    let loIv := match Nat.beq rMax 0 with
      | true => ivZero
      | false =>
        let rSq := Nat.mul rMax rMax
        ivMulSignedNat1 (Nat.div rSq S) (Nat.div (Nat.add rSq Sm1) S) false (ivSub (ivHalfNat (logDiv rMax S)) c34Iv)
    let hiIv := match Nat.beq rMin 0 with
      | true => ivZero
      | false =>
        let rSq := Nat.mul rMin rMin
        ivMulSignedNat1 (Nat.div rSq S) (Nat.div (Nat.add rSq Sm1) S) false (ivSub (ivHalfNat (logDiv rMin S)) c34Iv)
    ((loIv.1, hiIv.2), ivZero, ivZero, ivZero)

def hkDeg3Fast (eS mP hP : Int) : Poly3 :=
  match hP with
  | Int.ofNat hPN =>
    let hSq := Nat.mul hPN hPN
    hkDeg3FastCore eS mP hPN (Nat.mul hSq hPN) (Nat.mul hSq hSq) (Nat.div hSq S) (Nat.div (Nat.add hSq Sm1) S)
  | Int.negSucc _ => hkDeg3OnPanel eS mP hP

def poly3AddMulIv (acc : Poly3) (w : Iv) (p : Poly3) : Poly3 :=
  match w.1, w.2 with
  | Int.ofNat w1, Int.ofNat w2 =>
    (ivAdd acc.1 (ivMulSignedNat1 w1 w2 false p.1),
     ivAdd acc.2.1 (ivMulSignedNat1 w1 w2 false p.2.1),
     ivAdd acc.2.2.1 (ivMulSignedNat1 w1 w2 false p.2.2.1),
     ivAdd acc.2.2.2 (ivMulSignedNat1 w1 w2 false p.2.2.2))
  | Int.negSucc w1, Int.negSucc w2 =>
    let aLo := Nat.add w2 1; let aHi := Nat.add w1 1
    (ivAdd acc.1 (ivMulSignedNat1 aLo aHi true p.1),
     ivAdd acc.2.1 (ivMulSignedNat1 aLo aHi true p.2.1),
     ivAdd acc.2.2.1 (ivMulSignedNat1 aLo aHi true p.2.2.1),
     ivAdd acc.2.2.2 (ivMulSignedNat1 aLo aHi true p.2.2.2))
  | _, _ =>
    (ivAdd acc.1 (ivMul w p.1),
     ivAdd acc.2.1 (ivMul w p.2.1),
     ivAdd acc.2.2.1 (ivMul w p.2.2.1),
     ivAdd acc.2.2.2 (ivMul w p.2.2.2))

end Trace86.Fmm

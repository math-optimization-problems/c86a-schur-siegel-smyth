module

public import Trace86.FmmNatFast

@[expose] public section

namespace Trace86.Fmm

open AuxCore

def ivToPolyMR (x : Iv) : Nat × Nat × Nat × Nat :=
  match x.1, x.2 with
  | Int.ofNat a, Int.ofNat b =>
    let r := mrPos M_POLY a b
    (Nat.add (Nat.sub a b) r.1, r.2.1, r.2.2.1, r.2.2.2)
  | Int.negSucc a, Int.negSucc b =>
    let r := mrNeg M_POLY (Nat.add b 1) (Nat.add a 1)
    (Nat.add (Nat.sub b a) r.1, r.2.1, r.2.2.1, r.2.2.2)
  | Int.negSucc a, Int.ofNat b =>
    mrStraddle M_POLY (Nat.add a 1) b
  | Int.ofNat _, Int.negSucc _ => (1, 0, 0, 0)

def pack15PolyNat (xs : List Iv) :
    Nat × Nat × Nat × Nat × Nat × List Nat × List Nat :=
  match xs with
  | [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14] =>
    let q0 := ivToPolyMR x0; let q1 := ivToPolyMR x1; let q2 := ivToPolyMR x2
    let q3 := ivToPolyMR x3; let q4 := ivToPolyMR x4; let q5 := ivToPolyMR x5
    let q6 := ivToPolyMR x6; let q7 := ivToPolyMR x7; let q8 := ivToPolyMR x8
    let q9 := ivToPolyMR x9; let q10 := ivToPolyMR x10; let q11 := ivToPolyMR x11
    let q12 := ivToPolyMR x12; let q13 := ivToPolyMR x13; let q14 := ivToPolyMR x14
    let bad := Nat.add q0.1 (Nat.add q1.1 (Nat.add q2.1 (Nat.add q3.1 (Nat.add q4.1 (Nat.add q5.1 (Nat.add q6.1 (Nat.add q7.1 (Nat.add q8.1 (Nat.add q9.1 (Nat.add q10.1 (Nat.add q11.1 (Nat.add q12.1 (Nat.add q13.1 q14.1)))))))))))))
    let pa := Nat.add q0.2.1 (Nat.mul B_POLY (Nat.add q1.2.1 (Nat.mul B_POLY (Nat.add q2.2.1 (Nat.mul B_POLY (Nat.add q3.2.1 (Nat.mul B_POLY (Nat.add q4.2.1 (Nat.mul B_POLY (Nat.add q5.2.1 (Nat.mul B_POLY (Nat.add q6.2.1 (Nat.mul B_POLY (Nat.add q7.2.1 (Nat.mul B_POLY (Nat.add q8.2.1 (Nat.mul B_POLY (Nat.add q9.2.1 (Nat.mul B_POLY (Nat.add q10.2.1 (Nat.mul B_POLY (Nat.add q11.2.1 (Nat.mul B_POLY (Nat.add q12.2.1 (Nat.mul B_POLY (Nat.add q13.2.1 (Nat.mul B_POLY q14.2.1)))))))))))))))))))))))))))
    let pra := Nat.add q0.2.2.1 (Nat.mul B_POLY (Nat.add q1.2.2.1 (Nat.mul B_POLY (Nat.add q2.2.2.1 (Nat.mul B_POLY (Nat.add q3.2.2.1 (Nat.mul B_POLY (Nat.add q4.2.2.1 (Nat.mul B_POLY (Nat.add q5.2.2.1 (Nat.mul B_POLY (Nat.add q6.2.2.1 (Nat.mul B_POLY (Nat.add q7.2.2.1 (Nat.mul B_POLY (Nat.add q8.2.2.1 (Nat.mul B_POLY (Nat.add q9.2.2.1 (Nat.mul B_POLY (Nat.add q10.2.2.1 (Nat.mul B_POLY (Nat.add q11.2.2.1 (Nat.mul B_POLY (Nat.add q12.2.2.1 (Nat.mul B_POLY (Nat.add q13.2.2.1 (Nat.mul B_POLY q14.2.2.1)))))))))))))))))))))))))))
    let pma := Nat.add q0.2.2.2 (Nat.mul B_POLY (Nat.add q1.2.2.2 (Nat.mul B_POLY (Nat.add q2.2.2.2 (Nat.mul B_POLY (Nat.add q3.2.2.2 (Nat.mul B_POLY (Nat.add q4.2.2.2 (Nat.mul B_POLY (Nat.add q5.2.2.2 (Nat.mul B_POLY (Nat.add q6.2.2.2 (Nat.mul B_POLY (Nat.add q7.2.2.2 (Nat.mul B_POLY (Nat.add q8.2.2.2 (Nat.mul B_POLY (Nat.add q9.2.2.2 (Nat.mul B_POLY (Nat.add q10.2.2.2 (Nat.mul B_POLY (Nat.add q11.2.2.2 (Nat.mul B_POLY (Nat.add q12.2.2.2 (Nat.mul B_POLY (Nat.add q13.2.2.2 (Nat.mul B_POLY q14.2.2.2)))))))))))))))))))))))))))
    let phb := Nat.add (Nat.add q0.2.2.2 q0.2.2.1) (Nat.mul B_POLY (Nat.add (Nat.add q1.2.2.2 q1.2.2.1) (Nat.mul B_POLY (Nat.add (Nat.add q2.2.2.2 q2.2.2.1) (Nat.mul B_POLY (Nat.add (Nat.add q3.2.2.2 q3.2.2.1) (Nat.mul B_POLY (Nat.add (Nat.add q4.2.2.2 q4.2.2.1) (Nat.mul B_POLY (Nat.add (Nat.add q5.2.2.2 q5.2.2.1) (Nat.mul B_POLY (Nat.add (Nat.add q6.2.2.2 q6.2.2.1) (Nat.mul B_POLY (Nat.add (Nat.add q7.2.2.2 q7.2.2.1) (Nat.mul B_POLY (Nat.add (Nat.add q8.2.2.2 q8.2.2.1) (Nat.mul B_POLY (Nat.add (Nat.add q9.2.2.2 q9.2.2.1) (Nat.mul B_POLY (Nat.add (Nat.add q10.2.2.2 q10.2.2.1) (Nat.mul B_POLY (Nat.add (Nat.add q11.2.2.2 q11.2.2.1) (Nat.mul B_POLY (Nat.add (Nat.add q12.2.2.2 q12.2.2.1) (Nat.mul B_POLY (Nat.add (Nat.add q13.2.2.2 q13.2.2.1) (Nat.mul B_POLY (Nat.add q14.2.2.2 q14.2.2.1))))))))))))))))))))))))))))
    let s0 := q0.2.1; let s1 := Nat.add s0 q1.2.1; let s2 := Nat.add s1 q2.2.1
    let s3 := Nat.add s2 q3.2.1; let s4 := Nat.add s3 q4.2.1; let s5 := Nat.add s4 q5.2.1
    let s6 := Nat.add s5 q6.2.1; let s7 := Nat.add s6 q7.2.1; let s8 := Nat.add s7 q8.2.1
    let s9 := Nat.add s8 q9.2.1; let s10 := Nat.add s9 q10.2.1; let s11 := Nat.add s10 q11.2.1
    let s12 := Nat.add s11 q12.2.1; let s13 := Nat.add s12 q13.2.1; let s14 := Nat.add s13 q14.2.1
    let t14 := q14.2.1; let t13 := Nat.add t14 q13.2.1; let t12 := Nat.add t13 q12.2.1
    let t11 := Nat.add t12 q11.2.1; let t10 := Nat.add t11 q10.2.1; let t9 := Nat.add t10 q9.2.1
    let t8 := Nat.add t9 q8.2.1; let t7 := Nat.add t8 q7.2.1; let t6 := Nat.add t7 q6.2.1
    let t5 := Nat.add t6 q5.2.1; let t4 := Nat.add t5 q4.2.1; let t3 := Nat.add t4 q3.2.1
    let t2 := Nat.add t3 q2.2.1; let t1 := Nat.add t2 q1.2.1
    (bad, pa, pra, pma, phb,
     [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14],
     [t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14])
  | _ => (1, 0, 0, 0, 0, [], [])

def polyHiTermNat (cnt l tA tB rad : Nat) : Nat :=
  let pos := Nat.add l (Nat.mul cnt MM_POLY)
  let neg := Nat.mul M_POLY (Nat.add tA tB)
  let diff := match Nat.ble neg pos with | true => Nat.sub pos neg | false => Nat.sub neg pos
  Nat.div (Nat.add (Nat.add diff rad) Sm1) S

def unpack15PolyLoNat (pL pR1 pR2 : Nat) (sAs sBs : List Nat) :
    Option (List Iv × Nat × Nat × Nat) :=
  match sAs, sBs with
  | [sA0, sA1, sA2, sA3, sA4, sA5, sA6, sA7, sA8, sA9, sA10, sA11, sA12, sA13, sA14],
    [sB0, sB1, sB2, sB3, sB4, sB5, sB6, sB7, sB8, sB9, sB10, sB11, sB12, sB13, sB14] =>
    let o0 := natUnbiasIv M_POLY M_POLY MM_POLY 1 S (Nat.mod pL B_POLY) sA0 sB0 (Nat.add (Nat.mod pR1 B_POLY) (Nat.mod pR2 B_POLY))
    let pL := Nat.div pL B_POLY; let pR1 := Nat.div pR1 B_POLY; let pR2 := Nat.div pR2 B_POLY
    let o1 := natUnbiasIv M_POLY M_POLY MM_POLY 2 S (Nat.mod pL B_POLY) sA1 sB1 (Nat.add (Nat.mod pR1 B_POLY) (Nat.mod pR2 B_POLY))
    let pL := Nat.div pL B_POLY; let pR1 := Nat.div pR1 B_POLY; let pR2 := Nat.div pR2 B_POLY
    let o2 := natUnbiasIv M_POLY M_POLY MM_POLY 3 S (Nat.mod pL B_POLY) sA2 sB2 (Nat.add (Nat.mod pR1 B_POLY) (Nat.mod pR2 B_POLY))
    let pL := Nat.div pL B_POLY; let pR1 := Nat.div pR1 B_POLY; let pR2 := Nat.div pR2 B_POLY
    let o3 := natUnbiasIv M_POLY M_POLY MM_POLY 4 S (Nat.mod pL B_POLY) sA3 sB3 (Nat.add (Nat.mod pR1 B_POLY) (Nat.mod pR2 B_POLY))
    let pL := Nat.div pL B_POLY; let pR1 := Nat.div pR1 B_POLY; let pR2 := Nat.div pR2 B_POLY
    let o4 := natUnbiasIv M_POLY M_POLY MM_POLY 5 S (Nat.mod pL B_POLY) sA4 sB4 (Nat.add (Nat.mod pR1 B_POLY) (Nat.mod pR2 B_POLY))
    let pL := Nat.div pL B_POLY; let pR1 := Nat.div pR1 B_POLY; let pR2 := Nat.div pR2 B_POLY
    let o5 := natUnbiasIv M_POLY M_POLY MM_POLY 6 S (Nat.mod pL B_POLY) sA5 sB5 (Nat.add (Nat.mod pR1 B_POLY) (Nat.mod pR2 B_POLY))
    let pL := Nat.div pL B_POLY; let pR1 := Nat.div pR1 B_POLY; let pR2 := Nat.div pR2 B_POLY
    let o6 := natUnbiasIv M_POLY M_POLY MM_POLY 7 S (Nat.mod pL B_POLY) sA6 sB6 (Nat.add (Nat.mod pR1 B_POLY) (Nat.mod pR2 B_POLY))
    let pL := Nat.div pL B_POLY; let pR1 := Nat.div pR1 B_POLY; let pR2 := Nat.div pR2 B_POLY
    let o7 := natUnbiasIv M_POLY M_POLY MM_POLY 8 S (Nat.mod pL B_POLY) sA7 sB7 (Nat.add (Nat.mod pR1 B_POLY) (Nat.mod pR2 B_POLY))
    let pL := Nat.div pL B_POLY; let pR1 := Nat.div pR1 B_POLY; let pR2 := Nat.div pR2 B_POLY
    let o8 := natUnbiasIv M_POLY M_POLY MM_POLY 9 S (Nat.mod pL B_POLY) sA8 sB8 (Nat.add (Nat.mod pR1 B_POLY) (Nat.mod pR2 B_POLY))
    let pL := Nat.div pL B_POLY; let pR1 := Nat.div pR1 B_POLY; let pR2 := Nat.div pR2 B_POLY
    let o9 := natUnbiasIv M_POLY M_POLY MM_POLY 10 S (Nat.mod pL B_POLY) sA9 sB9 (Nat.add (Nat.mod pR1 B_POLY) (Nat.mod pR2 B_POLY))
    let pL := Nat.div pL B_POLY; let pR1 := Nat.div pR1 B_POLY; let pR2 := Nat.div pR2 B_POLY
    let o10 := natUnbiasIv M_POLY M_POLY MM_POLY 11 S (Nat.mod pL B_POLY) sA10 sB10 (Nat.add (Nat.mod pR1 B_POLY) (Nat.mod pR2 B_POLY))
    let pL := Nat.div pL B_POLY; let pR1 := Nat.div pR1 B_POLY; let pR2 := Nat.div pR2 B_POLY
    let o11 := natUnbiasIv M_POLY M_POLY MM_POLY 12 S (Nat.mod pL B_POLY) sA11 sB11 (Nat.add (Nat.mod pR1 B_POLY) (Nat.mod pR2 B_POLY))
    let pL := Nat.div pL B_POLY; let pR1 := Nat.div pR1 B_POLY; let pR2 := Nat.div pR2 B_POLY
    let o12 := natUnbiasIv M_POLY M_POLY MM_POLY 13 S (Nat.mod pL B_POLY) sA12 sB12 (Nat.add (Nat.mod pR1 B_POLY) (Nat.mod pR2 B_POLY))
    let pL := Nat.div pL B_POLY; let pR1 := Nat.div pR1 B_POLY; let pR2 := Nat.div pR2 B_POLY
    let o13 := natUnbiasIv M_POLY M_POLY MM_POLY 14 S (Nat.mod pL B_POLY) sA13 sB13 (Nat.add (Nat.mod pR1 B_POLY) (Nat.mod pR2 B_POLY))
    let pL := Nat.div pL B_POLY; let pR1 := Nat.div pR1 B_POLY; let pR2 := Nat.div pR2 B_POLY
    let o14 := natUnbiasIv M_POLY M_POLY MM_POLY 15 S (Nat.mod pL B_POLY) sA14 sB14 (Nat.add (Nat.mod pR1 B_POLY) (Nat.mod pR2 B_POLY))
    let pL := Nat.div pL B_POLY; let pR1 := Nat.div pR1 B_POLY; let pR2 := Nat.div pR2 B_POLY
    some ([o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14], pL, pR1, pR2)
  | _, _ => none

def unpack14PolyHiNat (pL pR1 pR2 : Nat) (tAs tBs : List Nat) : Option Nat :=
  match tAs, tBs with
  | [tA1, tA2, tA3, tA4, tA5, tA6, tA7, tA8, tA9, tA10, tA11, tA12, tA13, tA14],
    [tB1, tB2, tB3, tB4, tB5, tB6, tB7, tB8, tB9, tB10, tB11, tB12, tB13, tB14] =>
    let e0 := polyHiTermNat 14 (Nat.mod pL B_POLY) tA1 tB1 (Nat.add (Nat.mod pR1 B_POLY) (Nat.mod pR2 B_POLY))
    let pL := Nat.div pL B_POLY; let pR1 := Nat.div pR1 B_POLY; let pR2 := Nat.div pR2 B_POLY
    let e1 := polyHiTermNat 13 (Nat.mod pL B_POLY) tA2 tB2 (Nat.add (Nat.mod pR1 B_POLY) (Nat.mod pR2 B_POLY))
    let pL := Nat.div pL B_POLY; let pR1 := Nat.div pR1 B_POLY; let pR2 := Nat.div pR2 B_POLY
    let e2 := polyHiTermNat 12 (Nat.mod pL B_POLY) tA3 tB3 (Nat.add (Nat.mod pR1 B_POLY) (Nat.mod pR2 B_POLY))
    let pL := Nat.div pL B_POLY; let pR1 := Nat.div pR1 B_POLY; let pR2 := Nat.div pR2 B_POLY
    let e3 := polyHiTermNat 11 (Nat.mod pL B_POLY) tA4 tB4 (Nat.add (Nat.mod pR1 B_POLY) (Nat.mod pR2 B_POLY))
    let pL := Nat.div pL B_POLY; let pR1 := Nat.div pR1 B_POLY; let pR2 := Nat.div pR2 B_POLY
    let e4 := polyHiTermNat 10 (Nat.mod pL B_POLY) tA5 tB5 (Nat.add (Nat.mod pR1 B_POLY) (Nat.mod pR2 B_POLY))
    let pL := Nat.div pL B_POLY; let pR1 := Nat.div pR1 B_POLY; let pR2 := Nat.div pR2 B_POLY
    let e5 := polyHiTermNat 9 (Nat.mod pL B_POLY) tA6 tB6 (Nat.add (Nat.mod pR1 B_POLY) (Nat.mod pR2 B_POLY))
    let pL := Nat.div pL B_POLY; let pR1 := Nat.div pR1 B_POLY; let pR2 := Nat.div pR2 B_POLY
    let e6 := polyHiTermNat 8 (Nat.mod pL B_POLY) tA7 tB7 (Nat.add (Nat.mod pR1 B_POLY) (Nat.mod pR2 B_POLY))
    let pL := Nat.div pL B_POLY; let pR1 := Nat.div pR1 B_POLY; let pR2 := Nat.div pR2 B_POLY
    let e7 := polyHiTermNat 7 (Nat.mod pL B_POLY) tA8 tB8 (Nat.add (Nat.mod pR1 B_POLY) (Nat.mod pR2 B_POLY))
    let pL := Nat.div pL B_POLY; let pR1 := Nat.div pR1 B_POLY; let pR2 := Nat.div pR2 B_POLY
    let e8 := polyHiTermNat 6 (Nat.mod pL B_POLY) tA9 tB9 (Nat.add (Nat.mod pR1 B_POLY) (Nat.mod pR2 B_POLY))
    let pL := Nat.div pL B_POLY; let pR1 := Nat.div pR1 B_POLY; let pR2 := Nat.div pR2 B_POLY
    let e9 := polyHiTermNat 5 (Nat.mod pL B_POLY) tA10 tB10 (Nat.add (Nat.mod pR1 B_POLY) (Nat.mod pR2 B_POLY))
    let pL := Nat.div pL B_POLY; let pR1 := Nat.div pR1 B_POLY; let pR2 := Nat.div pR2 B_POLY
    let e10 := polyHiTermNat 4 (Nat.mod pL B_POLY) tA11 tB11 (Nat.add (Nat.mod pR1 B_POLY) (Nat.mod pR2 B_POLY))
    let pL := Nat.div pL B_POLY; let pR1 := Nat.div pR1 B_POLY; let pR2 := Nat.div pR2 B_POLY
    let e11 := polyHiTermNat 3 (Nat.mod pL B_POLY) tA12 tB12 (Nat.add (Nat.mod pR1 B_POLY) (Nat.mod pR2 B_POLY))
    let pL := Nat.div pL B_POLY; let pR1 := Nat.div pR1 B_POLY; let pR2 := Nat.div pR2 B_POLY
    let e12 := polyHiTermNat 2 (Nat.mod pL B_POLY) tA13 tB13 (Nat.add (Nat.mod pR1 B_POLY) (Nat.mod pR2 B_POLY))
    let pL := Nat.div pL B_POLY; let pR1 := Nat.div pR1 B_POLY; let pR2 := Nat.div pR2 B_POLY
    let e13 := polyHiTermNat 1 (Nat.mod pL B_POLY) tA14 tB14 (Nat.add (Nat.mod pR1 B_POLY) (Nat.mod pR2 B_POLY))
    some (Nat.add e0 (Nat.add e1 (Nat.add e2 (Nat.add e3 (Nat.add e4 (Nat.add e5 (Nat.add e6 (Nat.add e7 (Nat.add e8 (Nat.add e9 (Nat.add e10 (Nat.add e11 (Nat.add e12 e13)))))))))))))
  | _, _ => none

def kronPolyMul15NatOpt (a b : List Iv) : Option (List Iv × Int) :=
  match pack15PolyNat a, pack15PolyNat b with
  | (bA, pa, pra, pma, _, sAs, tAs), (bB, pb, prb, _, phb, sBs, tBs) =>
    match Nat.beq (Nat.add bA bB) 0 with
    | false => none
    | true =>
      match unpack15PolyLoNat (Nat.mul pa pb) (Nat.mul pra phb) (Nat.mul pma prb) sAs sBs with
      | none => none
      | some (lo, pL15, pR115, pR215) =>
        match unpack14PolyHiNat pL15 pR115 pR215 tAs tBs with
        | none => none
        | some hiErr => some (lo, Int.ofNat hiErr)

def kronPolyMul15PreNatOpt (a : List Iv)
    (bPack : Nat × Nat × Nat × Nat × Nat × List Nat × List Nat) : Option (List Iv × Int) :=
  match pack15PolyNat a, bPack with
  | (bA, pa, pra, pma, _, sAs, tAs), (bB, pb, prb, _, phb, sBs, tBs) =>
    match Nat.beq (Nat.add bA bB) 0 with
    | false => none
    | true =>
      match unpack15PolyLoNat (Nat.mul pa pb) (Nat.mul pra phb) (Nat.mul pma prb) sAs sBs with
      | none => none
      | some (lo, pL15, pR115, pR215) =>
        match unpack14PolyHiNat pL15 pR115 pR215 tAs tBs with
        | none => none
        | some hiErr => some (lo, Int.ofNat hiErr)

def kronPolySq15PreNatOpt
    (aPack : Nat × Nat × Nat × Nat × Nat × List Nat × List Nat) : Option (List Iv × Int) :=
  match aPack with
  | (bA, pa, pra, pma, pha, sAs, tAs) =>
    match Nat.beq (Nat.add bA bA) 0 with
    | false => none
    | true =>
      match unpack15PolyLoNat (Nat.mul pa pa) (Nat.mul pra pha) (Nat.mul pma pra) sAs sAs with
      | none => none
      | some (lo, pL15, pR115, pR215) =>
        match unpack14PolyHiNat pL15 pR115 pR215 tAs tAs with
        | none => none
        | some hiErr => some (lo, Int.ofNat hiErr)

theorem kronPolyMul15PreNatOpt_eq (a b : List Iv) :
    kronPolyMul15PreNatOpt a (pack15PolyNat b) = kronPolyMul15NatOpt a b := rfl

theorem kronPolySq15PreNatOpt_eq (a : List Iv) :
    kronPolySq15PreNatOpt (pack15PolyNat a) = kronPolyMul15NatOpt a a := rfl

end Trace86.Fmm

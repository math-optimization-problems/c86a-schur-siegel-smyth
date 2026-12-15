module

public import Trace86.FmmNatFast
public import Trace86.FmmPureNat

@[expose] public section

namespace Trace86.Fmm

open AuxCore

def S_HALF : Nat := 633825300114114700748351602688
def B_M2L_6 : Nat := 250561853410701596557444684673866657010220293093133512909600348450487082172792661286038994690695052461325699100153893054646104098222228073063766494782302722810120081291184627929537671974977349220810968318532927168872930418994518829420741149312204893572709752708607032818175191464000110584271035222302421964646589371059546289212121573004972225112047616

def intDiv256 (x : Int) : Int :=
  match x with
  | Int.ofNat n => Int.ofNat (Nat.div n 256)
  | Int.negSucc n => Int.negSucc (Nat.div n 256)

def intDivPos (x : Int) (d : Nat) : Int :=
  match x with
  | Int.ofNat n => Int.ofNat (Nat.div n d)
  | Int.negSucc n => Int.negOfNat (Nat.div (Nat.add n 1) d)

def intPosPart (x : Int) : Nat :=
  match x with
  | Int.ofNat n => n
  | Int.negSucc _ => 0

def intNegPart (x : Int) : Nat :=
  match x with
  | Int.ofNat _ => 0
  | Int.negSucc n => Nat.add n 1

def div256Diff (pos neg : Nat) : Int :=
  match Nat.ble neg pos with
  | true => Int.ofNat (Nat.div (Nat.sub pos neg) 256)
  | false => Int.negSucc (Nat.div (Nat.sub (Nat.sub neg pos) 1) 256)

def natAbsDiff (pos neg : Nat) : Nat :=
  match Nat.ble neg pos with
  | true => Nat.sub pos neg
  | false => Nat.sub neg pos

def ivAbsHiNatS2 (x : Iv) : Nat :=
  let a := x.1.natAbs
  let b := x.2.natAbs
  match Nat.ble a b with | true => b | false => a

def ivWidthNatS2 (x : Iv) : Nat :=
  match x.1, x.2 with
  | Int.ofNat a, Int.ofNat b => Nat.sub b a
  | Int.negSucc a, Int.negSucc b => Nat.sub a b
  | Int.negSucc a, Int.ofNat b => Nat.add (Nat.add a 1) b
  | Int.ofNat a, Int.negSucc b => Nat.add (Nat.add b 1) a

def shrinkLocalTo9Thr (thr : Nat) (L : LocalPoly) : LocalPoly :=
  match L with
  | [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14] =>
    let tN := Nat.add (ivAbsHiNatS2 x9) (Nat.add (ivAbsHiNatS2 x10) (Nat.add (ivAbsHiNatS2 x11)
      (Nat.add (ivAbsHiNatS2 x12) (Nat.add (ivAbsHiNatS2 x13) (ivAbsHiNatS2 x14)))))
    match Nat.ble tN thr with
    | true =>
      let t := Int.ofNat tN
      [(Int.sub x0.1 t, Int.add x0.2 t), x1, x2, x3, x4, x5, x6, x7, x8]
    | false => L
  | _ => L

def shrinkLocalTo9 (L : LocalPoly) : LocalPoly :=
  shrinkLocalTo9Thr 5000000000000000000 L

def l2lDeg8Both9 (L : LocalPoly) : LocalPoly × LocalPoly :=
  match L with
  | [(a0, b0), (a1, b1), (a2, b2), (a3, b3), (a4, b4), (a5, b5), (a6, b6), (a7, b7), (a8, b8)] =>
    let wTailN := Nat.add (ivWidthNatS2 (a1, b1)) (Nat.add (ivWidthNatS2 (a2, b2))
      (Nat.add (ivWidthNatS2 (a3, b3)) (Nat.add (ivWidthNatS2 (a4, b4))
      (Nat.add (ivWidthNatS2 (a5, b5)) (Nat.add (ivWidthNatS2 (a6, b6))
      (Nat.add (ivWidthNatS2 (a7, b7)) (ivWidthNatS2 (a8, b8))))))))
    let err0 := Int.ofNat (Nat.add wTailN 9)
    let s1P := Nat.mul 128 (intPosPart a1); let s1N := Nat.mul 128 (intNegPart a1)
    let s2P := Nat.mul 64 (intPosPart a2);  let s2N := Nat.mul 64 (intNegPart a2)
    let s3P := Nat.mul 32 (intPosPart a3);  let s3N := Nat.mul 32 (intNegPart a3)
    let s4P := Nat.mul 16 (intPosPart a4);  let s4N := Nat.mul 16 (intNegPart a4)
    let s5P := Nat.mul 8 (intPosPart a5);   let s5N := Nat.mul 8 (intNegPart a5)
    let s6P := Nat.mul 4 (intPosPart a6);   let s6N := Nat.mul 4 (intNegPart a6)
    let s7P := Nat.mul 2 (intPosPart a7);   let s7N := Nat.mul 2 (intNegPart a7)
    let s8P := intPosPart a8;               let s8N := intNegPart a8
    let e0P := Nat.add s2P (Nat.add s4P (Nat.add s6P s8P))
    let e0N := Nat.add s2N (Nat.add s4N (Nat.add s6N s8N))
    let o0P := Nat.add s1P (Nat.add s3P (Nat.add s5P s7P))
    let o0N := Nat.add s1N (Nat.add s3N (Nat.add s5N s7N))
    let e1P := Nat.add s1P (Nat.add (Nat.mul 3 s3P) (Nat.add (Nat.mul 5 s5P) (Nat.mul 7 s7P)))
    let e1N := Nat.add s1N (Nat.add (Nat.mul 3 s3N) (Nat.add (Nat.mul 5 s5N) (Nat.mul 7 s7N)))
    let o1P := Nat.add (Nat.mul 2 s2P) (Nat.add (Nat.mul 4 s4P) (Nat.add (Nat.mul 6 s6P) (Nat.mul 8 s8P)))
    let o1N := Nat.add (Nat.mul 2 s2N) (Nat.add (Nat.mul 4 s4N) (Nat.add (Nat.mul 6 s6N) (Nat.mul 8 s8N)))
    let e2P := Nat.add s2P (Nat.add (Nat.mul 6 s4P) (Nat.add (Nat.mul 15 s6P) (Nat.mul 28 s8P)))
    let e2N := Nat.add s2N (Nat.add (Nat.mul 6 s4N) (Nat.add (Nat.mul 15 s6N) (Nat.mul 28 s8N)))
    let o2P := Nat.add (Nat.mul 3 s3P) (Nat.add (Nat.mul 10 s5P) (Nat.mul 21 s7P))
    let o2N := Nat.add (Nat.mul 3 s3N) (Nat.add (Nat.mul 10 s5N) (Nat.mul 21 s7N))
    let e3P := Nat.add s3P (Nat.add (Nat.mul 10 s5P) (Nat.mul 35 s7P))
    let e3N := Nat.add s3N (Nat.add (Nat.mul 10 s5N) (Nat.mul 35 s7N))
    let o3P := Nat.add (Nat.mul 4 s4P) (Nat.add (Nat.mul 20 s6P) (Nat.mul 56 s8P))
    let o3N := Nat.add (Nat.mul 4 s4N) (Nat.add (Nat.mul 20 s6N) (Nat.mul 56 s8N))
    let e4P := Nat.add s4P (Nat.add (Nat.mul 15 s6P) (Nat.mul 70 s8P))
    let e4N := Nat.add s4N (Nat.add (Nat.mul 15 s6N) (Nat.mul 70 s8N))
    let o4P := Nat.add (Nat.mul 5 s5P) (Nat.mul 35 s7P)
    let o4N := Nat.add (Nat.mul 5 s5N) (Nat.mul 35 s7N)
    let e5P := Nat.add s5P (Nat.mul 21 s7P); let e5N := Nat.add s5N (Nat.mul 21 s7N)
    let o5P := Nat.add (Nat.mul 6 s6P) (Nat.mul 56 s8P); let o5N := Nat.add (Nat.mul 6 s6N) (Nat.mul 56 s8N)
    let e6P := Nat.add s6P (Nat.mul 28 s8P); let e6N := Nat.add s6N (Nat.mul 28 s8N)
    let o6P := Nat.mul 7 s7P; let o6N := Nat.mul 7 s7N
    let o7P := Nat.mul 8 s8P; let o7N := Nat.mul 8 s8N
    let q0L := div256Diff (Nat.add e0P o0N) (Nat.add e0N o0P); let q0R := div256Diff (Nat.add e0P o0P) (Nat.add e0N o0N)
    let q1L := div256Diff (Nat.add e1P o1N) (Nat.add e1N o1P); let q1R := div256Diff (Nat.add e1P o1P) (Nat.add e1N o1N)
    let q2L := div256Diff (Nat.add e2P o2N) (Nat.add e2N o2P); let q2R := div256Diff (Nat.add e2P o2P) (Nat.add e2N o2N)
    let q3L := div256Diff (Nat.add e3P o3N) (Nat.add e3N o3P); let q3R := div256Diff (Nat.add e3P o3P) (Nat.add e3N o3N)
    let q4L := div256Diff (Nat.add e4P o4N) (Nat.add e4N o4P); let q4R := div256Diff (Nat.add e4P o4P) (Nat.add e4N o4N)
    let q5L := div256Diff (Nat.add e5P o5N) (Nat.add e5N o5P); let q5R := div256Diff (Nat.add e5P o5P) (Nat.add e5N o5N)
    let q6L := div256Diff (Nat.add e6P o6N) (Nat.add e6N o6P); let q6R := div256Diff (Nat.add e6P o6P) (Nat.add e6N o6N)
    let q7L := div256Diff (Nat.add s7P o7N) (Nat.add s7N o7P); let q7R := div256Diff (Nat.add s7P o7P) (Nat.add s7N o7N)
    let q8 := intDiv256 a8
    let d0L := (Int.sub (Int.add a0 q0L) err0, Int.add (Int.add b0 q0L) err0)
    let d0R := (Int.sub (Int.add a0 q0R) err0, Int.add (Int.add b0 q0R) err0)
    ([d0L, (q1L, q1L), (q2L, q2L), (q3L, q3L), (q4L, q4L), (q5L, q5L), (q6L, q6L), (q7L, q7L), (q8, q8)],
     [d0R, (q1R, q1R), (q2R, q2R), (q3R, q3R), (q4R, q4R), (q5R, q5R), (q6R, q6R), (q7R, q7R), (q8, q8)])
  | _ =>
    match l2lShiftHalfBothNatOpt L with
    | some r => r
    | none => (l2lShiftHalf L (-1), l2lShiftHalf L 1)

def l2lDeg3Both9 (L : LocalPoly) : LocalPoly × LocalPoly :=
  match L with
  | [(a0, b0), (a1, b1), (a2, b2), (a3, b3), (a4, b4), (a5, b5), (a6, b6), (a7, b7), (a8, b8)] =>
    let wTailN := Nat.add (ivWidthNatS2 (a1, b1)) (Nat.add (ivWidthNatS2 (a2, b2))
      (Nat.add (ivWidthNatS2 (a3, b3)) (Nat.add (ivWidthNatS2 (a4, b4))
      (Nat.add (ivWidthNatS2 (a5, b5)) (Nat.add (ivWidthNatS2 (a6, b6))
      (Nat.add (ivWidthNatS2 (a7, b7)) (ivWidthNatS2 (a8, b8))))))))
    let s1P := Nat.mul 128 (intPosPart a1); let s1N := Nat.mul 128 (intNegPart a1)
    let s2P := Nat.mul 64 (intPosPart a2);  let s2N := Nat.mul 64 (intNegPart a2)
    let s3P := Nat.mul 32 (intPosPart a3);  let s3N := Nat.mul 32 (intNegPart a3)
    let s4P := Nat.mul 16 (intPosPart a4);  let s4N := Nat.mul 16 (intNegPart a4)
    let s5P := Nat.mul 8 (intPosPart a5);   let s5N := Nat.mul 8 (intNegPart a5)
    let s6P := Nat.mul 4 (intPosPart a6);   let s6N := Nat.mul 4 (intNegPart a6)
    let s7P := Nat.mul 2 (intPosPart a7);   let s7N := Nat.mul 2 (intNegPart a7)
    let s8P := intPosPart a8;               let s8N := intNegPart a8
    let e0P := Nat.add s2P (Nat.add s4P (Nat.add s6P s8P))
    let e0N := Nat.add s2N (Nat.add s4N (Nat.add s6N s8N))
    let o0P := Nat.add s1P (Nat.add s3P (Nat.add s5P s7P))
    let o0N := Nat.add s1N (Nat.add s3N (Nat.add s5N s7N))
    let e1P := Nat.add s1P (Nat.add (Nat.mul 3 s3P) (Nat.add (Nat.mul 5 s5P) (Nat.mul 7 s7P)))
    let e1N := Nat.add s1N (Nat.add (Nat.mul 3 s3N) (Nat.add (Nat.mul 5 s5N) (Nat.mul 7 s7N)))
    let o1P := Nat.add (Nat.mul 2 s2P) (Nat.add (Nat.mul 4 s4P) (Nat.add (Nat.mul 6 s6P) (Nat.mul 8 s8P)))
    let o1N := Nat.add (Nat.mul 2 s2N) (Nat.add (Nat.mul 4 s4N) (Nat.add (Nat.mul 6 s6N) (Nat.mul 8 s8N)))
    let e2P := Nat.add s2P (Nat.add (Nat.mul 6 s4P) (Nat.add (Nat.mul 15 s6P) (Nat.mul 28 s8P)))
    let e2N := Nat.add s2N (Nat.add (Nat.mul 6 s4N) (Nat.add (Nat.mul 15 s6N) (Nat.mul 28 s8N)))
    let o2P := Nat.add (Nat.mul 3 s3P) (Nat.add (Nat.mul 10 s5P) (Nat.mul 21 s7P))
    let o2N := Nat.add (Nat.mul 3 s3N) (Nat.add (Nat.mul 10 s5N) (Nat.mul 21 s7N))
    let e3P := Nat.add s3P (Nat.add (Nat.mul 10 s5P) (Nat.mul 35 s7P))
    let e3N := Nat.add s3N (Nat.add (Nat.mul 10 s5N) (Nat.mul 35 s7N))
    let o3P := Nat.add (Nat.mul 4 s4P) (Nat.add (Nat.mul 20 s6P) (Nat.mul 56 s8P))
    let o3N := Nat.add (Nat.mul 4 s4N) (Nat.add (Nat.mul 20 s6N) (Nat.mul 56 s8N))
    let e4P := Nat.add s4P (Nat.add (Nat.mul 15 s6P) (Nat.mul 70 s8P))
    let e4N := Nat.add s4N (Nat.add (Nat.mul 15 s6N) (Nat.mul 70 s8N))
    let o4P := Nat.add (Nat.mul 5 s5P) (Nat.mul 35 s7P)
    let o4N := Nat.add (Nat.mul 5 s5N) (Nat.mul 35 s7N)
    let e5P := Nat.add s5P (Nat.mul 21 s7P); let e5N := Nat.add s5N (Nat.mul 21 s7N)
    let o5P := Nat.add (Nat.mul 6 s6P) (Nat.mul 56 s8P); let o5N := Nat.add (Nat.mul 6 s6N) (Nat.mul 56 s8N)
    let e6P := Nat.add s6P (Nat.mul 28 s8P); let e6N := Nat.add s6N (Nat.mul 28 s8N)
    let o6P := Nat.mul 7 s7P; let o6N := Nat.mul 7 s7N
    let o7P := Nat.mul 8 s8P; let o7N := Nat.mul 8 s8N
    let s8a := a8.natAbs
    let tL := Nat.div (Nat.add (Nat.add (natAbsDiff (Nat.add e4P o4N) (Nat.add e4N o4P))
      (Nat.add (natAbsDiff (Nat.add e5P o5N) (Nat.add e5N o5P))
      (Nat.add (natAbsDiff (Nat.add e6P o6N) (Nat.add e6N o6P))
      (Nat.add (natAbsDiff (Nat.add s7P o7N) (Nat.add s7N o7P)) s8a)))) 255) 256
    let tR := Nat.div (Nat.add (Nat.add (natAbsDiff (Nat.add e4P o4P) (Nat.add e4N o4N))
      (Nat.add (natAbsDiff (Nat.add e5P o5P) (Nat.add e5N o5N))
      (Nat.add (natAbsDiff (Nat.add e6P o6P) (Nat.add e6N o6N))
      (Nat.add (natAbsDiff (Nat.add s7P o7P) (Nat.add s7N o7N)) s8a)))) 255) 256
    let errL := Int.ofNat (Nat.add (Nat.add wTailN 4) tL)
    let errR := Int.ofNat (Nat.add (Nat.add wTailN 4) tR)
    let q0L := div256Diff (Nat.add e0P o0N) (Nat.add e0N o0P); let q0R := div256Diff (Nat.add e0P o0P) (Nat.add e0N o0N)
    let q1L := div256Diff (Nat.add e1P o1N) (Nat.add e1N o1P); let q1R := div256Diff (Nat.add e1P o1P) (Nat.add e1N o1N)
    let q2L := div256Diff (Nat.add e2P o2N) (Nat.add e2N o2P); let q2R := div256Diff (Nat.add e2P o2P) (Nat.add e2N o2N)
    let q3L := div256Diff (Nat.add e3P o3N) (Nat.add e3N o3P); let q3R := div256Diff (Nat.add e3P o3P) (Nat.add e3N o3N)
    let d0L := (Int.sub (Int.add a0 q0L) errL, Int.add (Int.add b0 q0L) errL)
    let d0R := (Int.sub (Int.add a0 q0R) errR, Int.add (Int.add b0 q0R) errR)
    ([d0L, (q1L, q1L), (q2L, q2L), (q3L, q3L)],
     [d0R, (q1R, q1R), (q2R, q2R), (q3R, q3R)])
  | _ =>
    match l2lShiftHalfBothNatOpt L with
    | some r => r
    | none => (l2lShiftHalf L (-1), l2lShiftHalf L 1)

def l2lDeg4Both9 (L : LocalPoly) : LocalPoly × LocalPoly :=
  match L with
  | [(a0, b0), (a1, b1), (a2, b2), (a3, b3), (a4, b4), (a5, b5), (a6, b6), (a7, b7), (a8, b8)] =>
    let wTailN := Nat.add (ivWidthNatS2 (a1, b1)) (Nat.add (ivWidthNatS2 (a2, b2))
      (Nat.add (ivWidthNatS2 (a3, b3)) (Nat.add (ivWidthNatS2 (a4, b4))
      (Nat.add (ivWidthNatS2 (a5, b5)) (Nat.add (ivWidthNatS2 (a6, b6))
      (Nat.add (ivWidthNatS2 (a7, b7)) (ivWidthNatS2 (a8, b8))))))))
    let s1P := Nat.mul 128 (intPosPart a1); let s1N := Nat.mul 128 (intNegPart a1)
    let s2P := Nat.mul 64 (intPosPart a2);  let s2N := Nat.mul 64 (intNegPart a2)
    let s3P := Nat.mul 32 (intPosPart a3);  let s3N := Nat.mul 32 (intNegPart a3)
    let s4P := Nat.mul 16 (intPosPart a4);  let s4N := Nat.mul 16 (intNegPart a4)
    let s5P := Nat.mul 8 (intPosPart a5);   let s5N := Nat.mul 8 (intNegPart a5)
    let s6P := Nat.mul 4 (intPosPart a6);   let s6N := Nat.mul 4 (intNegPart a6)
    let s7P := Nat.mul 2 (intPosPart a7);   let s7N := Nat.mul 2 (intNegPart a7)
    let s8P := intPosPart a8;               let s8N := intNegPart a8
    let e0P := Nat.add s2P (Nat.add s4P (Nat.add s6P s8P))
    let e0N := Nat.add s2N (Nat.add s4N (Nat.add s6N s8N))
    let o0P := Nat.add s1P (Nat.add s3P (Nat.add s5P s7P))
    let o0N := Nat.add s1N (Nat.add s3N (Nat.add s5N s7N))
    let e1P := Nat.add s1P (Nat.add (Nat.mul 3 s3P) (Nat.add (Nat.mul 5 s5P) (Nat.mul 7 s7P)))
    let e1N := Nat.add s1N (Nat.add (Nat.mul 3 s3N) (Nat.add (Nat.mul 5 s5N) (Nat.mul 7 s7N)))
    let o1P := Nat.add (Nat.mul 2 s2P) (Nat.add (Nat.mul 4 s4P) (Nat.add (Nat.mul 6 s6P) (Nat.mul 8 s8P)))
    let o1N := Nat.add (Nat.mul 2 s2N) (Nat.add (Nat.mul 4 s4N) (Nat.add (Nat.mul 6 s6N) (Nat.mul 8 s8N)))
    let e2P := Nat.add s2P (Nat.add (Nat.mul 6 s4P) (Nat.add (Nat.mul 15 s6P) (Nat.mul 28 s8P)))
    let e2N := Nat.add s2N (Nat.add (Nat.mul 6 s4N) (Nat.add (Nat.mul 15 s6N) (Nat.mul 28 s8N)))
    let o2P := Nat.add (Nat.mul 3 s3P) (Nat.add (Nat.mul 10 s5P) (Nat.mul 21 s7P))
    let o2N := Nat.add (Nat.mul 3 s3N) (Nat.add (Nat.mul 10 s5N) (Nat.mul 21 s7N))
    let e3P := Nat.add s3P (Nat.add (Nat.mul 10 s5P) (Nat.mul 35 s7P))
    let e3N := Nat.add s3N (Nat.add (Nat.mul 10 s5N) (Nat.mul 35 s7N))
    let o3P := Nat.add (Nat.mul 4 s4P) (Nat.add (Nat.mul 20 s6P) (Nat.mul 56 s8P))
    let o3N := Nat.add (Nat.mul 4 s4N) (Nat.add (Nat.mul 20 s6N) (Nat.mul 56 s8N))
    let e4P := Nat.add s4P (Nat.add (Nat.mul 15 s6P) (Nat.mul 70 s8P))
    let e4N := Nat.add s4N (Nat.add (Nat.mul 15 s6N) (Nat.mul 70 s8N))
    let o4P := Nat.add (Nat.mul 5 s5P) (Nat.mul 35 s7P)
    let o4N := Nat.add (Nat.mul 5 s5N) (Nat.mul 35 s7N)
    let e5P := Nat.add s5P (Nat.mul 21 s7P); let e5N := Nat.add s5N (Nat.mul 21 s7N)
    let o5P := Nat.add (Nat.mul 6 s6P) (Nat.mul 56 s8P); let o5N := Nat.add (Nat.mul 6 s6N) (Nat.mul 56 s8N)
    let e6P := Nat.add s6P (Nat.mul 28 s8P); let e6N := Nat.add s6N (Nat.mul 28 s8N)
    let o6P := Nat.mul 7 s7P; let o6N := Nat.mul 7 s7N
    let o7P := Nat.mul 8 s8P; let o7N := Nat.mul 8 s8N
    let s8a := a8.natAbs
    let tL := Nat.div (Nat.add (Nat.add (natAbsDiff (Nat.add e5P o5N) (Nat.add e5N o5P))
      (Nat.add (natAbsDiff (Nat.add e6P o6N) (Nat.add e6N o6P))
      (Nat.add (natAbsDiff (Nat.add s7P o7N) (Nat.add s7N o7P)) s8a))) 255) 256
    let tR := Nat.div (Nat.add (Nat.add (natAbsDiff (Nat.add e5P o5P) (Nat.add e5N o5N))
      (Nat.add (natAbsDiff (Nat.add e6P o6P) (Nat.add e6N o6N))
      (Nat.add (natAbsDiff (Nat.add s7P o7P) (Nat.add s7N o7N)) s8a))) 255) 256
    let errL := Int.ofNat (Nat.add (Nat.add wTailN 5) tL)
    let errR := Int.ofNat (Nat.add (Nat.add wTailN 5) tR)
    let q0L := div256Diff (Nat.add e0P o0N) (Nat.add e0N o0P); let q0R := div256Diff (Nat.add e0P o0P) (Nat.add e0N o0N)
    let q1L := div256Diff (Nat.add e1P o1N) (Nat.add e1N o1P); let q1R := div256Diff (Nat.add e1P o1P) (Nat.add e1N o1N)
    let q2L := div256Diff (Nat.add e2P o2N) (Nat.add e2N o2P); let q2R := div256Diff (Nat.add e2P o2P) (Nat.add e2N o2N)
    let q3L := div256Diff (Nat.add e3P o3N) (Nat.add e3N o3P); let q3R := div256Diff (Nat.add e3P o3P) (Nat.add e3N o3N)
    let q4L := div256Diff (Nat.add e4P o4N) (Nat.add e4N o4P); let q4R := div256Diff (Nat.add e4P o4P) (Nat.add e4N o4N)
    let d0L := (Int.sub (Int.add a0 q0L) errL, Int.add (Int.add b0 q0L) errL)
    let d0R := (Int.sub (Int.add a0 q0R) errR, Int.add (Int.add b0 q0R) errR)
    ([d0L, (q1L, q1L), (q2L, q2L), (q3L, q3L), (q4L, q4L)],
     [d0R, (q1R, q1R), (q2R, q2R), (q3R, q3R), (q4R, q4R)])
  | _ =>
    match l2lShiftHalfBothNatOpt L with
    | some r => r
    | none => (l2lShiftHalf L (-1), l2lShiftHalf L 1)

def biasScaled1Int (factDiv bPow : Nat) (neg : Bool) (lo : Int) : Nat × Nat :=
  match lo with
  | Int.ofNat n =>
    let mag := Nat.div (Nat.mul (Nat.mul factDiv bPow) n) S
    match neg with
    | false => (Nat.sub mag MA_M2L, Nat.add MA_M2L mag)
    | true => (Nat.sub mag MA_M2L, Nat.sub MA_M2L mag)
  | Int.negSucc n =>
    let mag := Nat.div (Nat.mul (Nat.mul factDiv bPow) (Nat.add n 1)) S
    match neg with
    | false => (Nat.sub mag MA_M2L, Nat.sub MA_M2L mag)
    | true => (Nat.sub mag MA_M2L, Nat.add MA_M2L mag)

def biasScaled0Int (factDiv : Nat) (lo : Int) : Nat × Nat :=
  match lo with
  | Int.ofNat n =>
    let mag := Nat.mul factDiv n
    (Nat.sub mag MA_M2L, Nat.add MA_M2L mag)
  | Int.negSucc n =>
    let mag := Nat.mul factDiv (Nat.add n 1)
    (Nat.sub mag MA_M2L, Nat.sub MA_M2L mag)

def m2lStep1Int (limb sA cBias aPow den : Nat) (negTerm : Bool) : Int :=
  let pos := Nat.add limb cBias
  let neg := Nat.mul MB_M2L sA
  match Nat.ble neg pos with
  | true =>
    let q := Nat.div (Nat.mul aPow (Nat.sub pos neg)) den
    match negTerm with | true => Int.negOfNat q | false => Int.ofNat q
  | false =>
    let q := Nat.div (Nat.mul aPow (Nat.sub neg pos)) den
    match negTerm with | true => Int.ofNat q | false => Int.negOfNat q

def ivShiftPoint (x : Iv) (d : Int) : Iv :=
  (Int.add x.1 d, Int.add x.2 d)

def pack14Panel1Int (b1 : Nat) (negB : Bool) (MB : List Iv) :
    Nat × Nat × Int × Int × Int × List Nat :=
  match MB with
  | [(l0, h0), (l1, h1), (l2, h2), (l3, h3), (l4, h4), (l5, h5), (l6, h6), (l7, h7),
     (l8, h8), (l9, h9), (l10, h10), (l11, h11), (l12, h12), (l13, h13), (l14, h14)] =>
    let w0 := Int.sub h0 l0
    let sumW := Int.add w0 (Int.add (Int.sub h1 l1) (Int.add (Int.sub h2 l2)
      (Int.add (Int.sub h3 l3) (Int.add (Int.sub h4 l4) (Int.add (Int.sub h5 l5)
      (Int.add (Int.sub h6 l6) (Int.add (Int.sub h7 l7) (Int.add (Int.sub h8 l8)
      (Int.add (Int.sub h9 l9) (Int.add (Int.sub h10 l10) (Int.add (Int.sub h11 l11)
      (Int.add (Int.sub h12 l12) (Int.add (Int.sub h13 l13) (Int.sub h14 l14))))))))))))))
    let b2 := Nat.div (Nat.mul b1 b1) S
    let b3 := Nat.div (Nat.mul b2 b1) S
    let b4 := Nat.div (Nat.mul b3 b1) S
    let b5 := Nat.div (Nat.mul b4 b1) S
    let b6 := Nat.div (Nat.mul b5 b1) S
    let b7 := Nat.div (Nat.mul b6 b1) S
    let b8 := Nat.div (Nat.mul b7 b1) S
    let b9 := Nat.div (Nat.mul b8 b1) S
    let b10 := Nat.div (Nat.mul b9 b1) S
    let b11 := Nat.div (Nat.mul b10 b1) S
    let b12 := Nat.div (Nat.mul b11 b1) S
    let b13 := Nat.div (Nat.mul b12 b1) S
    let b14 := Nat.div (Nat.mul b13 b1) S
    let (bd0, q0) := biasScaled0Int 87178291200 l0
    let (bd1, q1) := biasScaled1Int 87178291200 b1 negB l1
    let (bd2, q2) := biasScaled1Int 43589145600 b2 false l2
    let (bd3, q3) := biasScaled1Int 14529715200 b3 negB l3
    let (bd4, q4) := biasScaled1Int 3632428800 b4 false l4
    let (bd5, q5) := biasScaled1Int 726485760 b5 negB l5
    let (bd6, q6) := biasScaled1Int 121080960 b6 false l6
    let (bd7, q7) := biasScaled1Int 17297280 b7 negB l7
    let (bd8, q8) := biasScaled1Int 2162160 b8 false l8
    let (bd9, q9) := biasScaled1Int 240240 b9 negB l9
    let (bd10, q10) := biasScaled1Int 24024 b10 false l10
    let (bd11, q11) := biasScaled1Int 2184 b11 negB l11
    let (bd12, q12) := biasScaled1Int 182 b12 false l12
    let (bd13, q13) := biasScaled1Int 14 b13 negB l13
    let (bd14, q14) := biasScaled1Int 1 b14 false l14
    let bad := Nat.add bd0 (Nat.add bd1 (Nat.add bd2 (Nat.add bd3 (Nat.add bd4 (Nat.add bd5
      (Nat.add bd6 (Nat.add bd7 (Nat.add bd8 (Nat.add bd9 (Nat.add bd10 (Nat.add bd11
      (Nat.add bd12 (Nat.add bd13 bd14)))))))))))))
    let c0Pos := Nat.add q1 (Nat.add (Nat.mul 2 q3) (Nat.add (Nat.mul 24 q5)
      (Nat.add (Nat.mul 720 q7) (Nat.add (Nat.mul 40320 q9)
      (Nat.add (Nat.mul 3628800 q11) (Nat.mul 479001600 q13))))))
    let c0Neg := Nat.add q2 (Nat.add (Nat.mul 6 q4) (Nat.add (Nat.mul 120 q6)
      (Nat.add (Nat.mul 5040 q8) (Nat.add (Nat.mul 362880 q10)
      (Nat.add (Nat.mul 39916800 q12) (Nat.mul 6227020800 q14))))))
    let neg2C0Ser := divSInt c0Neg (Nat.add c0Pos 33024423146212128870713982364367941398653590733880033280) 43589145600
    let pv := Nat.add q0 (Nat.mul B_M2L (Nat.add q1 (Nat.mul B_M2L (Nat.add q2 (Nat.mul B_M2L
      (Nat.add q3 (Nat.mul B_M2L (Nat.add q4 (Nat.mul B_M2L (Nat.add q5 (Nat.mul B_M2L
      (Nat.add q6 (Nat.mul B_M2L (Nat.add q7 (Nat.mul B_M2L (Nat.add q8 (Nat.mul B_M2L
      (Nat.add q9 (Nat.mul B_M2L (Nat.add q10 (Nat.mul B_M2L (Nat.add q11 (Nat.mul B_M2L
      (Nat.add q12 (Nat.mul B_M2L q13)))))))))))))))))))))))))
    let s0 := q0
    let s1 := Nat.add s0 q1; let s2 := Nat.add s1 q2; let s3 := Nat.add s2 q3
    let s4 := Nat.add s3 q4; let s5 := Nat.add s4 q5; let s6 := Nat.add s5 q6
    let s7 := Nat.add s6 q7; let s8 := Nat.add s7 q8; let s9 := Nat.add s8 q9
    let s10 := Nat.add s9 q10; let s11 := Nat.add s10 q11; let s12 := Nat.add s11 q12
    let s13 := Nat.add s12 q13
    (bad, pv, neg2C0Ser, w0, sumW, [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13])
  | _ => (1, 0, 0, 0, 0, [])

def unpack8Panel1Int (a1 : Nat) (negB : Bool) (pL : Nat) (sAs : List Nat) (r0 : Iv) (lTail : List Iv) : Option LocalPoly :=
  match sAs, lTail with
  | [_, _, _, _, _, _, sA6, sA7, sA8, sA9, sA10, sA11, sA12, sA13],
    [l1, l2, l3, l4, l5, l6, l7, l8] =>
    let a2 := Nat.div (Nat.mul a1 a1) S
    let a3 := Nat.div (Nat.mul a2 a1) S
    let a4 := Nat.div (Nat.mul a3 a1) S
    let a5 := Nat.div (Nat.mul a4 a1) S
    let a6 := Nat.div (Nat.mul a5 a1) S
    let a7 := Nat.div (Nat.mul a6 a1) S
    let a8 := Nat.div (Nat.mul a7 a1) S
    let pL := Nat.div pL B_M2L_6
    let r8 := ivShiftPoint l8 (m2lStep1Int (Nat.mod pL B_M2L) sA6 33024426685786406781494487388917145633401528963091660800 a8 2227914121437675603557479166825365443182592000 true)
    let pL := Nat.div pL B_M2L
    let r7 := ivShiftPoint l7 (m2lStep1Int (Nat.mod pL B_M2L) sA7 33024422575313051788330029941053553618855536180781383680 a7 278489265179709450444684895853170680397824000 negB)
    let pL := Nat.div pL B_M2L
    let r6 := ivShiftPoint l6 (m2lStep1Int (Nat.mod pL B_M2L) sA8 33024423260391944287190772849030818954613201644499763200 a6 39784180739958492920669270836167240056832000 true)
    let pL := Nat.div pL B_M2L
    let r5 := ivShiftPoint l5 (m2lStep1Int (Nat.mod pL B_M2L) sA9 33024423123376165787418624267435365887461668551756087296 a5 6630696789993082153444878472694540009472000 negB)
    let pL := Nat.div pL B_M2L
    let r4 := ivShiftPoint l4 (m2lStep1Int (Nat.mod pL B_M2L) sA10 33024423157630110412361661412834229154249551824942006272 a4 1326139357998616430688975694538908001894400 true)
    let pL := Nat.div pL B_M2L
    let r3 := ivShiftPoint l3 (m2lStep1Int (Nat.mod pL B_M2L) sA11 33024423146212128870713982364367941398653590733880033280 a3 331534839499654107672243923634727000473600 negB)
    let pL := Nat.div pL B_M2L
    let r2 := ivShiftPoint l2 (m2lStep1Int (Nat.mod pL B_M2L) sA12 33024423151921119641537821888601085276451571279411019776 a2 110511613166551369224081307878242333491200 true)
    let pL := Nat.div pL B_M2L
    let r1 := ivShiftPoint l1 (m2lStep1Int (Nat.mod pL B_M2L) sA13 33024423146212128870713982364367941398653590733880033280 a1 55255806583275684612040653939121166745600 negB)
    some [r0, r1, r2, r3, r4, r5, r6, r7, r8]
  | _, _ => none

def unpack14Panel1Int (a1 : Nat) (negB : Bool) (pL : Nat) (sAs : List Nat) (r0 : Iv) (lTail : List Iv) : Option LocalPoly :=
  match sAs, lTail with
  | [sA0, sA1, sA2, sA3, sA4, sA5, sA6, sA7, sA8, sA9, sA10, sA11, sA12, sA13],
    [l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14] =>
    let a2 := Nat.div (Nat.mul a1 a1) S
    let a3 := Nat.div (Nat.mul a2 a1) S
    let a4 := Nat.div (Nat.mul a3 a1) S
    let a5 := Nat.div (Nat.mul a4 a1) S
    let a6 := Nat.div (Nat.mul a5 a1) S
    let a7 := Nat.div (Nat.mul a6 a1) S
    let a8 := Nat.div (Nat.mul a7 a1) S
    let a9 := Nat.div (Nat.mul a8 a1) S
    let a10 := Nat.div (Nat.mul a9 a1) S
    let a11 := Nat.div (Nat.mul a10 a1) S
    let a12 := Nat.div (Nat.mul a11 a1) S
    let a13 := Nat.div (Nat.mul a12 a1) S
    let a14 := Nat.div (Nat.mul a13 a1) S
    let r14 := ivShiftPoint l14 (m2lStep1Int (Nat.mod pL B_M2L) sA0 35550004276928081853261890976440683055016799955111116800 a14 4817106796807684682987839155343132146631673118720000 true)
    let pL := Nat.div pL B_M2L
    let r13 := ivShiftPoint l13 (m2lStep1Int (Nat.mod pL B_M2L) sA1 32815388563318229403010976285945245896938584573948723200 a13 344079056914834620213417082524509439045119508480000 negB)
    let pL := Nat.div pL B_M2L
    let r12 := ivShiftPoint l12 (m2lStep1Int (Nat.mod pL B_M2L) sA2 33043273206119050440531885843486532326778435855712256000 a12 26467619762679586170262852501885341465009192960000 true)
    let pL := Nat.div pL B_M2L
    let r11 := ivShiftPoint l11 (m2lStep1Int (Nat.mod pL B_M2L) sA3 33022556420409884891666348610982779014974813011915571200 a11 2205634980223298847521904375157111788750766080000 negB)
    let pL := Nat.div pL B_M2L
    let r10 := ivShiftPoint l10 (m2lStep1Int (Nat.mod pL B_M2L) sA4 33024628098980801446552902334233154346155175296295239680 a10 200512270929390804320173125014282889886433280000 true)
    let pL := Nat.div pL B_M2L
    let r9 := ivShiftPoint l9 (m2lStep1Int (Nat.mod pL B_M2L) sA5 33024397912472921829343285253872001531579579486919720960 a9 20051227092939080432017312501428288988643328000 negB)
    let pL := Nat.div pL B_M2L
    let r8 := ivShiftPoint l8 (m2lStep1Int (Nat.mod pL B_M2L) sA6 33024426685786406781494487388917145633401528963091660800 a8 2227914121437675603557479166825365443182592000 true)
    let pL := Nat.div pL B_M2L
    let r7 := ivShiftPoint l7 (m2lStep1Int (Nat.mod pL B_M2L) sA7 33024422575313051788330029941053553618855536180781383680 a7 278489265179709450444684895853170680397824000 negB)
    let pL := Nat.div pL B_M2L
    let r6 := ivShiftPoint l6 (m2lStep1Int (Nat.mod pL B_M2L) sA8 33024423260391944287190772849030818954613201644499763200 a6 39784180739958492920669270836167240056832000 true)
    let pL := Nat.div pL B_M2L
    let r5 := ivShiftPoint l5 (m2lStep1Int (Nat.mod pL B_M2L) sA9 33024423123376165787418624267435365887461668551756087296 a5 6630696789993082153444878472694540009472000 negB)
    let pL := Nat.div pL B_M2L
    let r4 := ivShiftPoint l4 (m2lStep1Int (Nat.mod pL B_M2L) sA10 33024423157630110412361661412834229154249551824942006272 a4 1326139357998616430688975694538908001894400 true)
    let pL := Nat.div pL B_M2L
    let r3 := ivShiftPoint l3 (m2lStep1Int (Nat.mod pL B_M2L) sA11 33024423146212128870713982364367941398653590733880033280 a3 331534839499654107672243923634727000473600 negB)
    let pL := Nat.div pL B_M2L
    let r2 := ivShiftPoint l2 (m2lStep1Int (Nat.mod pL B_M2L) sA12 33024423151921119641537821888601085276451571279411019776 a2 110511613166551369224081307878242333491200 true)
    let pL := Nat.div pL B_M2L
    let r1 := ivShiftPoint l1 (m2lStep1Int (Nat.mod pL B_M2L) sA13 33024423146212128870713982364367941398653590733880033280 a1 55255806583275684612040653939121166745600 negB)
    some [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14]
  | _, _ => none

def panelTail9Nat (wBN rhoHi : Nat) : Nat :=
  match Nat.ble rhoHi S with
  | false => 0
  | true =>
    let rp2 := Nat.div (Nat.add (Nat.mul rhoHi rhoHi) Sm1) S
    let rp3 := Nat.div (Nat.add (Nat.mul rp2 rhoHi) Sm1) S
    let rp6 := Nat.div (Nat.add (Nat.mul rp3 rp3) Sm1) S
    let rp9 := Nat.div (Nat.add (Nat.mul rp6 rp3) Sm1) S
    let wr := Nat.div (Nat.add (Nat.mul wBN rp9) Sm1) S
    let tDen := Nat.mul 9 (Nat.sub S rhoHi)
    Nat.div (Nat.add (Nat.mul wr S) (Nat.sub tDen 1)) tDen

def MA_M2L8 : Nat := 1329227995784915872903807060280344576
def MB_M2L8 : Nat := 8192
def B_M2L8 : Nat := 1393796574908163946345982392040522594123776
def m2lPacked8 : Nat := 83721828638811952214531387586103390063568076317751313658627741834245309781056135506293027051289454959184358903372870204062234494054397976649480844353288268518527295594678288465640053734010467077059143349444067763747582509265150944549875567183273375155468836824700412787257766321743137804341911489616

def biasScaled1Int8 (factDiv bPow : Nat) (neg : Bool) (lo : Int) : Nat × Nat :=
  match lo with
  | Int.ofNat n =>
    let mag := Nat.div (Nat.mul (Nat.mul factDiv bPow) n) S
    match neg with
    | false => (Nat.sub mag MA_M2L8, Nat.add MA_M2L8 mag)
    | true => (Nat.sub mag MA_M2L8, Nat.sub MA_M2L8 mag)
  | Int.negSucc n =>
    let mag := Nat.div (Nat.mul (Nat.mul factDiv bPow) (Nat.add n 1)) S
    match neg with
    | false => (Nat.sub mag MA_M2L8, Nat.sub MA_M2L8 mag)
    | true => (Nat.sub mag MA_M2L8, Nat.add MA_M2L8 mag)

def biasScaled0Int8 (factDiv : Nat) (lo : Int) : Nat × Nat :=
  match lo with
  | Int.ofNat n =>
    let mag := Nat.mul factDiv n
    (Nat.sub mag MA_M2L8, Nat.add MA_M2L8 mag)
  | Int.negSucc n =>
    let mag := Nat.mul factDiv (Nat.add n 1)
    (Nat.sub mag MA_M2L8, Nat.sub MA_M2L8 mag)

def m2lStep1Int8 (limb sA cBias aPow den : Nat) (negTerm : Bool) : Int :=
  let pos := Nat.add limb cBias
  let neg := Nat.mul MB_M2L8 sA
  match Nat.ble neg pos with
  | true =>
    let q := Nat.div (Nat.mul aPow (Nat.sub pos neg)) den
    match negTerm with | true => Int.negOfNat q | false => Int.ofNat q
  | false =>
    let q := Nat.div (Nat.mul aPow (Nat.sub neg pos)) den
    match negTerm with | true => Int.ofNat q | false => Int.negOfNat q

def pack8Panel1Int (b1 : Nat) (negB : Bool) (MB : List Iv) :
    Nat × Nat × Int × Int × Int × List Nat :=
  match MB with
  | (m0l, m0h) :: (m1l, m1h) :: (m2l, m2h) :: (m3l, m3h) :: (m4l, m4h) ::
    (m5l, m5h) :: (m6l, m6h) :: (m7l, m7h) :: (m8l, m8h) :: _ =>
    let w0 := Int.sub m0h m0l
    let sumW := Int.add w0 (Int.add (Int.sub m1h m1l) (Int.add (Int.sub m2h m2l)
      (Int.add (Int.sub m3h m3l) (Int.add (Int.sub m4h m4l) (Int.add (Int.sub m5h m5l)
      (Int.add (Int.sub m6h m6l) (Int.add (Int.sub m7h m7l) (Int.sub m8h m8l))))))))
    let b2 := Nat.div (Nat.mul b1 b1) S
    let b3 := Nat.div (Nat.mul b2 b1) S
    let b4 := Nat.div (Nat.mul b3 b1) S
    let b5 := Nat.div (Nat.mul b4 b1) S
    let b6 := Nat.div (Nat.mul b5 b1) S
    let b7 := Nat.div (Nat.mul b6 b1) S
    let b8 := Nat.div (Nat.mul b7 b1) S
    let (bd0, q0) := biasScaled0Int8 40320 m0l
    let (bd1, q1) := biasScaled1Int8 40320 b1 negB m1l
    let (bd2, q2) := biasScaled1Int8 20160 b2 false m2l
    let (bd3, q3) := biasScaled1Int8 6720 b3 negB m3l
    let (bd4, q4) := biasScaled1Int8 1680 b4 false m4l
    let (bd5, q5) := biasScaled1Int8 336 b5 negB m5l
    let (bd6, q6) := biasScaled1Int8 56 b6 false m6l
    let (bd7, q7) := biasScaled1Int8 8 b7 negB m7l
    let (bd8, q8) := biasScaled1Int8 1 b8 false m8l
    let bad := Nat.add bd0 (Nat.add bd1 (Nat.add bd2 (Nat.add bd3 (Nat.add bd4
      (Nat.add bd5 (Nat.add bd6 (Nat.add bd7 bd8)))))))
    let c0Pos := Nat.add q1 (Nat.add (Nat.mul 2 q3) (Nat.add (Nat.mul 24 q5) (Nat.mul 720 q7)))
    let c0Neg := Nat.add q2 (Nat.add (Nat.mul 6 q4) (Nat.add (Nat.mul 120 q6) (Nat.mul 5040 q8)))
    let neg2C0Ser := divSInt c0Neg (Nat.add c0Pos 5875187741369328158234827206439123025920) 20160
    let pv := Nat.add q0 (Nat.mul B_M2L8 (Nat.add q1 (Nat.mul B_M2L8 (Nat.add q2 (Nat.mul B_M2L8
      (Nat.add q3 (Nat.mul B_M2L8 (Nat.add q4 (Nat.mul B_M2L8 (Nat.add q5 (Nat.mul B_M2L8
      (Nat.add q6 (Nat.mul B_M2L8 q7)))))))))))))
    let s0 := q0
    let s1 := Nat.add s0 q1; let s2 := Nat.add s1 q2; let s3 := Nat.add s2 q3
    let s4 := Nat.add s3 q4; let s5 := Nat.add s4 q5; let s6 := Nat.add s5 q6
    let s7 := Nat.add s6 q7
    (bad, pv, neg2C0Ser, w0, sumW, [s0, s1, s2, s3, s4, s5, s6, s7])
  | _ => (1, 0, 0, 0, 0, [])

def unpack8Panel1Int8 (a1 : Nat) (negB : Bool) (pL : Nat) (sAs : List Nat) (r0 : Iv) (lTail : List Iv) : Option LocalPoly :=
  match sAs, lTail with
  | [sA0, sA1, sA2, sA3, sA4, sA5, sA6, sA7],
    [l1, l2, l3, l4, l5, l6, l7, l8] =>
    let a2 := Nat.div (Nat.mul a1 a1) S
    let a3 := Nat.div (Nat.mul a2 a1) S
    let a4 := Nat.div (Nat.mul a3 a1) S
    let a5 := Nat.div (Nat.mul a4 a1) S
    let a6 := Nat.div (Nat.mul a5 a1) S
    let a7 := Nat.div (Nat.mul a6 a1) S
    let a8 := Nat.div (Nat.mul a7 a1) S
    let r8 := ivShiftPoint l8 (m2lStep1Int8 (Nat.mod pL B_M2L8) sA0 6699309098755975999435187583812936663040 a8 1030411311576236542881876996533728051200 true)
    let pL := Nat.div pL B_M2L8
    let r7 := ivShiftPoint l7 (m2lStep1Int8 (Nat.mod pL B_M2L8) sA1 5742264941790836570944446500411088568320 a7 128801413947029567860234624566716006400 negB)
    let pL := Nat.div pL B_M2L8
    let r6 := ivShiftPoint l6 (m2lStep1Int8 (Nat.mod pL B_M2L8) sA2 5901772301285026475692903347644729917440 a6 18400201992432795408604946366673715200 true)
    let pL := Nat.div pL B_M2L8
    let r5 := ivShiftPoint l5 (m2lStep1Int8 (Nat.mod pL B_M2L8) sA3 5869870829386188494743211978198001647616 a5 3066700332072132568100824394445619200 negB)
    let pL := Nat.div pL B_M2L8
    let r4 := ivShiftPoint l4 (m2lStep1Int8 (Nat.mod pL B_M2L8) sA4 5877846197360897989980634820559683715072 a4 613340066414426513620164878889123840 true)
    let pL := Nat.div pL B_M2L8
    let r3 := ivShiftPoint l3 (m2lStep1Int8 (Nat.mod pL B_M2L8) sA5 5875187741369328158234827206439123025920 a3 153335016603606628405041219722280960 negB)
    let pL := Nat.div pL B_M2L8
    let r2 := ivShiftPoint l2 (m2lStep1Int8 (Nat.mod pL B_M2L8) sA6 5876516969365113074107731013499403370496 a2 51111672201202209468347073240760320 true)
    let pL := Nat.div pL B_M2L8
    let r1 := ivShiftPoint l1 (m2lStep1Int8 (Nat.mod pL B_M2L8) sA7 5875187741369328158234827206439123025920 a1 25555836100601104734173536620380160 negB)
    some [r0, r1, r2, r3, r4, r5, r6, r7, r8]
  | _, _ => none

def addM2L8Panel1IntCore (ad wBN tail9 a1 b1 : Nat) (negB : Bool)
    (l0 : Iv) (lTail MB : List Iv) : Option LocalPoly :=
  match pack8Panel1Int b1 negB MB with
  | (bad, pv, neg2C0Ser, w0, sumW, sAs) =>
    match Nat.beq bad 0 with
    | false => none
    | true =>
      let lg := logDivBiased ad S
      let dLg := Nat.sub lg.2 lg.1
      let m0Lo := (MB.headD ivZero).1
      let neg2Log := intDivPos (Int.mul (Int.sub (Int.ofNat LOG_BIAS) (Int.ofNat lg.1)) m0Lo) S_HALF
      let wBNc := Nat.div (Nat.add wBN Sm1) S
      let eM := Int.add sumW (Int.ofNat (Nat.add (Nat.mul 16 wBNc) 1))
      let errBase := Int.add (Int.mul 160 eM) (Int.add (Int.mul 258 w0)
        (Int.ofNat (Nat.add (Nat.add (Nat.mul 1800 wBNc) (Nat.mul 2 (Nat.mul wBNc dLg))) 22)))
      let c0Delta := Int.add neg2Log neg2C0Ser
      let errTot := Int.add errBase (Int.ofNat (Nat.mul 2 tail9))
      let r0 := (Int.sub (Int.add l0.1 c0Delta) errTot, Int.add (Int.add l0.2 c0Delta) errTot)
      let pL := Nat.mul pv m2lPacked8
      unpack8Panel1Int8 a1 negB pL sAs r0 lTail

def addM2L14Panel1IntCoreThr (thr ad wBN rhoHi tail a1 b1 : Nat) (negB : Bool)
    (l0 : Iv) (lTail MB : List Iv) : Option LocalPoly :=
  match pack14Panel1Int b1 negB MB with
  | (bad, pv, neg2C0Ser, w0, sumW, sAs) =>
    match Nat.beq bad 0 with
    | false => none
    | true =>
      let lg := logDivBiased ad S
      let dLg := Nat.sub lg.2 lg.1
      let m0Lo := (MB.headD ivZero).1
      let neg2Log := intDivPos (Int.mul (Int.sub (Int.ofNat LOG_BIAS) (Int.ofNat lg.1)) m0Lo) S_HALF
      let wBNc := Nat.div (Nat.add wBN Sm1) S
      let eM := Int.add sumW (Int.ofNat (Nat.add (Nat.mul 28 wBNc) 1))
      let errBase := Int.add (Int.mul 5134 eM) (Int.add (Int.mul 258 w0)
        (Int.ofNat (Nat.add (Nat.add (Nat.mul 60408 wBNc) (Nat.mul 2 (Nat.mul wBNc dLg))) 34)))
      let c0Delta := Int.add neg2Log neg2C0Ser
      let pL := Nat.mul pv m2lPacked
      match lTail with
      | [_, _, _, _, _, _, _, _] =>
        let tail9 := panelTail9Nat wBN rhoHi
        match Nat.ble tail9 thr with
        | true =>
          let errTot := Int.add errBase (Int.ofNat (Nat.mul 2 tail9))
          let r0 := (Int.sub (Int.add l0.1 c0Delta) errTot, Int.add (Int.add l0.2 c0Delta) errTot)
          unpack8Panel1Int a1 negB pL sAs r0 lTail
        | false =>
          let errTot := Int.add errBase (Int.ofNat (Nat.mul 2 tail))
          let r0 := (Int.sub (Int.add l0.1 c0Delta) errTot, Int.add (Int.add l0.2 c0Delta) errTot)
          unpack14Panel1Int a1 negB pL sAs r0 (lTail ++ [ivZero, ivZero, ivZero, ivZero, ivZero, ivZero])
      | _ =>
        let errTot := Int.add errBase (Int.ofNat (Nat.mul 2 tail))
        let r0 := (Int.sub (Int.add l0.1 c0Delta) errTot, Int.add (Int.add l0.2 c0Delta) errTot)
        unpack14Panel1Int a1 negB pL sAs r0 lTail

def addM2L14Panel1IntCore (ad wBN rhoHi tail a1 b1 : Nat) (negB : Bool)
    (l0 : Iv) (lTail MB : List Iv) : Option LocalPoly :=
  addM2L14Panel1IntCoreThr 5000000000000000000 ad wBN rhoHi tail a1 b1 negB l0 lTail MB

def addM2LToLocal1IntCoreThr (thr ad wBN rhoHi tail a1 b1 : Nat) (negB : Bool)
    (l0 : Iv) (lTail MB : List Iv) : Option LocalPoly :=
  match Nat.ble rhoHi Sm1 && Nat.ble ad S16 with
  | false => none
  | true =>
    match lTail with
    | [_, _, _, _, _, _, _, _] =>
      let tail9 := panelTail9Nat wBN rhoHi
      match Nat.ble tail9 thr with
      | true =>
        match addM2L8Panel1IntCore ad wBN tail9 a1 b1 negB l0 lTail MB with
        | some r => some r
        | none => addM2L14Panel1IntCoreThr thr ad wBN rhoHi tail a1 b1 negB l0 lTail MB
      | false => addM2L14Panel1IntCoreThr thr ad wBN rhoHi tail a1 b1 negB l0 lTail MB
    | _ => addM2L14Panel1IntCoreThr thr ad wBN rhoHi tail a1 b1 negB l0 lTail MB

def addM2LToLocal1IntCore (ad wBN rhoHi tail a1 b1 : Nat) (negB : Bool)
    (l0 : Iv) (lTail MB : List Iv) : Option LocalPoly :=
  addM2LToLocal1IntCoreThr 5000000000000000000 ad wBN rhoHi tail a1 b1 negB l0 lTail MB

def tryAddM2LToLocal1IntThr (thr : Nat) (L : LocalPoly) (mP hP : Int) (B : NodeData) : Option LocalPoly :=
  match L with
  | [] => none
  | l0 :: lTail =>
    match hP with
    | Int.negSucc _ => none
    | Int.ofNat hPN =>
      match B.2.2.2.1 with
      | Int.negSucc _ => none
      | Int.ofNat hBN =>
        match intSignAbs (Int.sub mP B.2.2.1) with
        | (negA, ad) =>
          let hs := Nat.add hPN hBN
          match Nat.beq ad 0 with
          | true => none
          | false =>
            match Nat.ble (Nat.mul 2 ad) (Nat.mul 3 hs) with
            | true => none
            | false =>
              match B.2.2.2.2.1 with
              | Int.negSucc _ => none
              | Int.ofNat wBN =>
                let adm1 := Nat.sub ad 1
                let rhoHi := Nat.div (Nat.add (Nat.mul S hs) adm1) ad
                match Nat.ble ad (Nat.mul 4 hs) with
                | true =>
                  match Nat.ble rhoHi Sm1 with
                  | false => none
                  | true =>
                    let tail := panelTail15Nat wBN rhoHi
                    match Nat.ble tail 2535301200456458803 with
                    | false => none
                    | true =>
                      let a1 := Nat.div (Nat.mul S hPN) ad
                      let b1 := Nat.div (Nat.mul S hBN) ad
                      match addM2LToLocal1IntCoreThr thr ad wBN rhoHi tail a1 b1 (!negA) l0 lTail B.2.2.2.2.2 with
                      | some r => some r
                      | none =>
                        let l14 := match lTail with | [_, _, _, _, _, _, _, _] => lTail ++ [ivZero, ivZero, ivZero, ivZero, ivZero, ivZero] | _ => lTail
                        let aLo := Nat.div (Nat.mul S hPN) ad; let aHi := Nat.div (Nat.add (Nat.mul S hPN) adm1) ad
                        let bLo := Nat.div (Nat.mul S hBN) ad; let bHi := Nat.div (Nat.add (Nat.mul S hBN) adm1) ad
                        addM2LToLocalCoreNatTail ad rhoHi tail aLo aHi bLo bHi (!negA) l0 l14 B.2.2.2.2.2
                | false =>
                  let tail := panelTail15Nat wBN rhoHi
                  let a1 := Nat.div (Nat.mul S hPN) ad
                  let b1 := Nat.div (Nat.mul S hBN) ad
                  match addM2LToLocal1IntCoreThr thr ad wBN rhoHi tail a1 b1 (!negA) l0 lTail B.2.2.2.2.2 with
                  | some r => some r
                  | none =>
                    let l14 := match lTail with | [_, _, _, _, _, _, _, _] => lTail ++ [ivZero, ivZero, ivZero, ivZero, ivZero, ivZero] | _ => lTail
                    some (addM2LToLocal (l0 :: l14) mP (Int.ofNat hPN) B)

def tryAddM2LToLocal1Int (L : LocalPoly) (mP hP : Int) (B : NodeData) : Option LocalPoly :=
  tryAddM2LToLocal1IntThr 5000000000000000000 L mP hP B

def absorbFarLoop1IntThr (thr : Nat) (getTree : Nat → TreeNode) (mP hP : Int) (minSegs : Nat) :
    Nat → List Nat → LocalPoly → List Nat → LocalPoly × List Nat
  | 0, stack, L, nearRev => (L, nearRev.reverse ++ stack)
  | _ + 1, [], L, nearRev => (L, nearRev.reverse)
  | fuel + 1, idB :: rest, L, nearRev =>
    let tB := getTree idB; let ndB := tB.1
    match Nat.ble minSegs (Nat.sub ndB.2.1 ndB.1) with
    | false => absorbFarLoop1IntThr thr getTree mP hP minSegs fuel rest L (idB :: nearRev)
    | true =>
      match tryAddM2LToLocal1IntThr thr L mP hP ndB with
      | some L' => absorbFarLoop1IntThr thr getTree mP hP minSegs fuel rest L' nearRev
      | none =>
        match Nat.beq ndB.2.1 (Nat.add ndB.1 1) with
        | true => absorbFarLoop1IntThr thr getTree mP hP minSegs fuel rest L (idB :: nearRev)
        | false =>
          match intLeFast hP ndB.2.2.2.1 with
          | true => absorbFarLoop1IntThr thr getTree mP hP minSegs fuel (tB.2.1 :: tB.2.2 :: rest) L nearRev
          | false => absorbFarLoop1IntThr thr getTree mP hP minSegs fuel rest L (idB :: nearRev)

def absorbFarLoop1Int (getTree : Nat → TreeNode) (mP hP : Int) (minSegs : Nat)
    (fuel : Nat) (stack : List Nat) (L : LocalPoly) (nearRev : List Nat) : LocalPoly × List Nat :=
  absorbFarLoop1IntThr 5000000000000000000 getTree mP hP minSegs fuel stack L nearRev

end Trace86.Fmm

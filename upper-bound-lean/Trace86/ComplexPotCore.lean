module

public import Trace86.FmmTreeWalkFast


@[expose] public section

open AuxCore Trace86.Fmm

namespace Trace86.ComplexPotCert

def ivHd (tS : Int) : Iv :=
  if tS == 0 then ivZero else
  ivMul (tS, tS) (ivSub (ivLogRat tS.natAbs S) ivOne)

def evalRealSegPotOpt (getKnot : Nat → Int) (getHeight getSlope : Nat → Iv)
    (uS : Int) (k : Nat) : Option Iv :=
  let t0 := Int.sub (getKnot k) uS
  let t1 := Int.sub (getKnot (Nat.add k 1)) uS
  let a0 := t0.natAbs
  let a1 := t1.natAbs
  let hiLim := Nat.mul S (Nat.pow 2 128)
  let ok0 := Nat.blt a0 hiLim && (Nat.beq a0 0 || Nat.ble S (Nat.mul a0 (Nat.pow 2 128)))
  let ok1 := Nat.blt a1 hiLim && (Nat.beq a1 0 || Nat.ble S (Nat.mul a1 (Nat.pow 2 128)))
  match ok0 && ok1 with
  | false => none
  | true =>
    let term1 := ivSub (ivMul (ivHd t1) (getHeight (Nat.add k 1))) (ivMul (ivHd t0) (getHeight k))
    let term2 := ivMul (getSlope k) (ivSub (ivHk t1) (ivHk t0))
    some (ivSub term1 term2)

def complexPowSumLoop (aIv bIv : Iv) (M : List Iv) : Nat → Nat → Iv → Iv → Iv → Iv
  | 0, _, _, _, acc => acc
  | n + 1, r, pRe, pIm, acc =>
    match ivSub (ivMul pRe aIv) (ivMul pIm bIv), ivAdd (ivMul pRe bIv) (ivMul pIm aIv) with
    | (nRe1, nRe2), (nIm1, nIm2) =>
      match ivSub acc (ivMul (ivDivNat (nRe1, nRe2) r) (M.getD r ivZero)) with
      | (ac1, ac2) =>
        complexPowSumLoop aIv bIv M n (Nat.add r 1) (nRe1, nRe2) (nIm1, nIm2) (ac1, ac2)

def evalFarNodeComplexPotOpt (uS vS : Int) (nd : NodeData) : Option Iv :=
  match nd.2.2.2.1, nd.2.2.2.2.1 with
  | Int.ofNat hBN, Int.ofNat wHiN =>
    let dx := Int.sub uS nd.2.2.1
    let r2N := Nat.add (Nat.mul dx.natAbs dx.natAbs) (Nat.mul vS.natAbs vS.natAbs)
    let s2 := Nat.mul S S
    let ok := Nat.ble 1 hBN &&
      Nat.beq nd.2.2.2.2.2.length 15 &&
      Nat.ble (Nat.mul 16 (Nat.mul hBN hBN)) r2N &&
      Nat.blt r2N (Nat.mul s2 (Nat.pow 2 128)) &&
      Nat.ble s2 (Nat.mul r2N (Nat.pow 2 128))
    match ok with
    | false => none
    | true =>
      let r2Iv := ivAdd (ivMul (dx, dx) (dx, dx)) (ivMul (vS, vS) (vS, vS))
      match intLeFast 1 r2Iv.1 with
      | false => none
      | true =>
        let halfLog := ivScalePos (ivLogRat r2N s2) 1 2
        let hI : Int := Int.ofNat hBN
        let aIv := ivDivPos (ivMul (hI, hI) (dx, dx)) r2Iv
        let bIv := ivDivPos (ivNeg (ivMul (hI, hI) (vS, vS))) r2Iv
        let m0 := nd.2.2.2.2.2.getD 0 ivZero
        let acc := complexPowSumLoop aIv bIv nd.2.2.2.2.2 14 1 ivOne ivZero (ivMul halfLog m0)
        let tailHi : Int := Int.ofNat (Nat.add 1 (Nat.div wHiN (Nat.pow 2 33)))
        some (ivAdd acc (Int.neg tailHi, tailHi))
  | _, _ => none

def evalComplexPotTree (getTree : Nat → TreeNode) (getKnot : Nat → Int)
    (getHeight getSlope : Nat → Iv) (uS vS : Int) : Nat → Nat → Bool × Iv
  | 0, _ => (false, ivZero)
  | fuel + 1, idB =>
    match getTree idB with
    | (nd, (lId, rId)) =>
      match evalFarNodeComplexPotOpt uS vS nd with
      | some v => (true, v)
      | none =>
        match Nat.beq nd.2.1 (Nat.add nd.1 1) with
        | true =>
          match vS == 0 with
          | false => (false, ivZero)
          | true =>
            match evalRealSegPotOpt getKnot getHeight getSlope uS nd.1 with
            | some v => (true, v)
            | none => (false, ivZero)
        | false =>
          match evalComplexPotTree getTree getKnot getHeight getSlope uS vS fuel lId with
          | (false, _) => (false, ivZero)
          | (true, vL) =>
            match evalComplexPotTree getTree getKnot getHeight getSlope uS vS fuel rId with
            | (false, _) => (false, ivZero)
            | (true, vR) => (true, ivAdd vL vR)

def derivCoeffsGo (k : Nat) : List Int → List Int
  | [] => []
  | c :: cs => Int.mul (Int.ofNat k) c :: derivCoeffsGo (Nat.add k 1) cs

def derivCoeffs : List Int → List Int
  | [] => []
  | _ :: cs => derivCoeffsGo 1 cs

def deriv2AbsCoeffsGo (k : Nat) : List Int → List Nat
  | [] => []
  | c :: cs => Nat.mul (Nat.mul k (Nat.sub k 1)) c.natAbs :: deriv2AbsCoeffsGo (Nat.add k 1) cs

def deriv2AbsCoeffs : List Int → List Nat
  | [] => []
  | [_] => []
  | _ :: _ :: cs => deriv2AbsCoeffsGo 2 cs

def evalPolyC (cs : List Int) (zRe zIm : Iv) : Iv × Iv :=
  cs.foldr (fun c acc =>
    match acc with
    | ((a1, a2), (b1, b2)) =>
      match ivAdd (Int.mul c SI, Int.mul c SI) (ivSub (ivMul zRe (a1, a2)) (ivMul zIm (b1, b2))),
            ivAdd (ivMul zRe (b1, b2)) (ivMul zIm (a1, a2)) with
      | (r1, r2), (i1, i2) => ((r1, r2), (i1, i2))) (ivZero, ivZero)

def evalAbsPolyNat : List Nat → Nat → Nat
  | [], _ => 0
  | c :: cs, mS => Nat.add (Nat.mul c S) (Nat.div (Nat.add (Nat.mul (evalAbsPolyNat cs mS) mS) Sm1) S)

def ivAbsLoNat (x : Iv) : Nat :=
  match x.1, x.2 with
  | Int.ofNat a, Int.ofNat _ => a
  | Int.negSucc _, Int.negSucc b => Nat.add b 1
  | _, _ => 0

def ivAbsHiNat (x : Iv) : Nat :=
  max x.1.natAbs x.2.natAbs

def checkRootDisk (cs : List Int) (uS vS : Int) (radS : Nat) : Bool :=
  let (pRe, pIm) := evalPolyC cs (uS, uS) (vS, vS)
  let (dRe, dIm) := evalPolyC (derivCoeffs cs) (uS, uS) (vS, vS)
  let dpLo := max (ivAbsLoNat dRe) (ivAbsLoNat dIm)
  let pHi := Nat.add (ivAbsHiNat pRe) (ivAbsHiNat pIm)
  let mHi := Nat.add (Nat.add uS.natAbs vS.natAbs) radS
  let b2Hi := evalAbsPolyNat (deriv2AbsCoeffs cs) mHi
  Nat.ble 1 radS &&
  Nat.ble 1 dpLo &&
  Nat.ble (Nat.mul 2 (Nat.mul radS b2Hi)) (Nat.mul S dpLo) &&
  Nat.ble (Nat.mul 2 (Nat.mul S pHi)) (Nat.mul radS dpLo)

def checkDisjointFrom (u0 v0 : Int) (radS : Nat) : List (Int × Int) → Bool
  | [] => true
  | (u1, v1) :: rest =>
    let d := max (Int.sub u0 u1).natAbs (Int.sub v0 v1).natAbs
    Nat.blt (Nat.mul 2 radS) d && checkDisjointFrom u0 v0 radS rest

def checkDisjointDisks (radS : Nat) : List (Int × Int) → Bool
  | [] => true
  | (u0, v0) :: rest => checkDisjointFrom u0 v0 radS rest && checkDisjointDisks radS rest

def checkAllRootDisks (cs : List Int) (radS : Nat) : List (Int × Int) → Bool
  | [] => true
  | (u0, v0) :: rest => checkRootDisk cs u0 v0 radS && checkAllRootDisks cs radS rest

def PERT_PAD_28 : Int := Int.ofNat (Nat.pow 2 72)

def evalRootsPotSum (getTree : Nat → TreeNode) (getKnot : Nat → Int)
    (getHeight getSlope : Nat → Iv) (fuel rootId : Nat) : List (Int × Int) → Bool × Iv
  | [] => (true, ivZero)
  | (uS, vS) :: rest =>
    match Nat.ble (Nat.add uS.natAbs vS.natAbs) (Nat.mul 16 S) with
    | false => (false, ivZero)
    | true =>
      match evalComplexPotTree getTree getKnot getHeight getSlope uS vS fuel rootId with
      | (false, _) => (false, ivZero)
      | (true, v) =>
        match evalRootsPotSum getTree getKnot getHeight getSlope fuel rootId rest with
        | (false, _) => (false, ivZero)
        | (true, vRest) =>
          (true, ivAdd (ivAdd v (Int.neg PERT_PAD_28, PERT_PAD_28)) vRest)

def checkPolyU2 (getTree : Nat → TreeNode) (getKnot : Nat → Int)
    (getHeight getSlope : Nat → Iv) (fuel rootId : Nat)
    (cs : List Int) (rs : List (Int × Int)) (radS : Nat) : Bool :=
  match cs.getLast? with
  | none => false
  | some lc =>
    match lc with
    | Int.negSucc _ => false
    | Int.ofNat lcN =>
      let okBasic := Nat.ble 1 lcN &&
        Nat.blt lcN (Nat.pow 2 128) &&
        Nat.beq rs.length (Nat.sub cs.length 1) &&
        Nat.ble 1 rs.length &&
        Nat.ble radS (Nat.pow 2 50)
      match okBasic && checkAllRootDisks cs radS rs && checkDisjointDisks radS rs with
      | false => false
      | true =>
        match evalRootsPotSum getTree getKnot getHeight getSlope fuel rootId rs with
        | (false, _) => false
        | (true, sumIv) =>
          let tot := ivAdd (ivLogRat lcN 1) sumIv
          intLeFast 0 tot.1

end Trace86.ComplexPotCert

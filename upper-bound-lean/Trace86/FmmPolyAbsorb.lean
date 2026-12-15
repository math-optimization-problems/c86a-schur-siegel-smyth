module

public import Trace86.FmmCheck
public import Trace86.FmmKron
public import Trace86.FmmPolyNatFast

@[expose] public section

namespace Trace86.Fmm

def polyAbsorbEps : Int := Int.ofNat (Nat.div S 100000000000)
def polyAbsorbFastEps : Int := Int.ofNat (Nat.div S 100000000000000)

def padIv : Nat → List Iv → List Iv
  | 0, _ => []
  | n + 1, [] => ivZero :: padIv n []
  | n + 1, x :: xs => x :: padIv n xs

def divB0List (posSign : Bool) (b0Pos : Iv) : List Iv → List Iv
  | [] => []
  | x :: xs =>
    let xx := if posSign then x else ivNeg x
    ivDivPos xx b0Pos :: divB0List posSign b0Pos xs

def kronPolyMul15Fast (a b : List Iv) : Option (List Iv × Int) :=
  match kronPolyMul15NatOpt a b with
  | some r => some r
  | none => kronPolyMul15Opt a b

def kronPolyMul15PreFast (a b : List Iv)
    (bPack : Nat × Nat × Nat × Nat × Nat × List Nat × List Nat) : Option (List Iv × Int) :=
  match kronPolyMul15PreNatOpt a bPack with
  | some r => some r
  | none => kronPolyMul15Opt a b

def kronPolySq15PreFast (a : List Iv)
    (aPack : Nat × Nat × Nat × Nat × Nat × List Nat × List Nat) : Option (List Iv × Int) :=
  match kronPolySq15PreNatOpt aPack with
  | some r => some r
  | none => kronPolyMul15Opt a a

theorem kronPolyMul15PreFast_eq (a b : List Iv) :
    kronPolyMul15PreFast a b (pack15PolyNat b) = kronPolyMul15Fast a b := rfl

theorem kronPolySq15PreFast_eq (a : List Iv) :
    kronPolySq15PreFast a (pack15PolyNat a) = kronPolyMul15Fast a a := rfl

def ivDivPosNat (x : Iv) (m : Nat) : Iv :=
  let mm1 := Nat.sub m 1
  let lo := match x.1 with
    | Int.ofNat a => Int.ofNat (Nat.div a m)
    | Int.negSucc a => Int.negSucc (Nat.div a m)
  let hi := match x.2 with
    | Int.ofNat a => Int.ofNat (Nat.div (Nat.add a mm1) m)
    | Int.negSucc a => Int.negOfNat (Nat.div (Nat.add a 1) m)
  (lo, hi)

def polyPowLogLoop (A : List Iv) (rhoHi : Int) :
    Nat → Nat → Int → List Iv → Int → List Iv → Int → Option (List Iv × Int)
  | 0, _, _, _, _, acc, totErr => some (acc, totErr)
  | n + 1, m, sgn, pCur, em, acc, totErr =>
    let term := pCur.map fun c =>
      let sc := ivDivPosNat c m
      if sgn < 0 then ivNeg sc else sc
    let acc' := listIvAdd acc term
    let totErr' := Int.add totErr (cdiv em m)
    match n with
    | 0 => some (acc', totErr')
    | _ =>
      match kronPolyMul15Fast pCur A with
      | none => none
      | some (pNext, trErr) =>
        let em' := Int.add trErr (cshrS (Int.mul em rhoHi))
        polyPowLogLoop A rhoHi n (Nat.add m 1) (Int.neg sgn) pNext em' acc' totErr'

def polyPowLogLoopPre (A : List Iv)
    (aPack : Nat × Nat × Nat × Nat × Nat × List Nat × List Nat) (rhoHi : Int) :
    Nat → Nat → Int → List Iv → Int → List Iv → Int → Option (List Iv × Int)
  | 0, _, _, _, _, acc, totErr => some (acc, totErr)
  | n + 1, m, sgn, pCur, em, acc, totErr =>
    let term := pCur.map fun c =>
      let sc := ivDivPosNat c m
      if sgn < 0 then ivNeg sc else sc
    let acc' := listIvAdd acc term
    let totErr' := Int.add totErr (cdiv em m)
    match n with
    | 0 => some (acc', totErr')
    | _ =>
      match kronPolyMul15PreFast pCur A aPack with
      | none => none
      | some (pNext, trErr) =>
        let em' := Int.add trErr (cshrS (Int.mul em rhoHi))
        polyPowLogLoopPre A aPack rhoHi n (Nat.add m 1) (Int.neg sgn) pNext em' acc' totErr'

def polyPowLogStartPre (A : List Iv) (rhoHi : Int) : Nat → Option (List Iv × Int)
  | 0 => some (localPolyZero, 0)
  | 1 =>
    let term := A.map fun c =>
      let sc := ivDivPosNat c 1
      if (1 : Int) < 0 then ivNeg sc else sc
    some (listIvAdd localPolyZero term, Int.add 0 (cdiv 0 1))
  | n + 2 =>
    let aPack := pack15PolyNat A
    let term := A.map fun c =>
      let sc := ivDivPosNat c 1
      if (1 : Int) < 0 then ivNeg sc else sc
    let acc' := listIvAdd localPolyZero term
    let totErr' := Int.add 0 (cdiv 0 1)
    match kronPolySq15PreFast A aPack with
    | none => none
    | some (pNext, trErr) =>
      let em' := Int.add trErr (cshrS (Int.mul 0 rhoHi))
      polyPowLogLoopPre A aPack rhoHi (n + 1) (Nat.add 1 1) (Int.neg 1) pNext em' acc' totErr'

theorem polyPowLogLoopPre_eq (A : List Iv) (rhoHi : Int) :
    ∀ (rem m : Nat) (sgn : Int) (pCur : List Iv) (em : Int) (acc : List Iv) (totErr : Int),
      polyPowLogLoopPre A (pack15PolyNat A) rhoHi rem m sgn pCur em acc totErr =
        polyPowLogLoop A rhoHi rem m sgn pCur em acc totErr
  | 0, _, _, _, _, _, _ => rfl
  | 1, _, _, _, _, _, _ => rfl
  | n + 2, m, sgn, pCur, em, acc, totErr => by
    unfold polyPowLogLoopPre polyPowLogLoop
    dsimp only
    rw [kronPolyMul15PreFast_eq]
    cases kronPolyMul15Fast pCur A with
    | none => rfl
    | some p => exact polyPowLogLoopPre_eq A rhoHi (n + 1) (Nat.add m 1) (Int.neg sgn) p.1 _ _ _

theorem polyPowLogStartPre_eq (A : List Iv) (rhoHi : Int) :
    ∀ (nLog : Nat),
      polyPowLogStartPre A rhoHi nLog = polyPowLogLoop A rhoHi nLog 1 1 A 0 localPolyZero 0
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    unfold polyPowLogStartPre polyPowLogLoop
    dsimp only
    rw [kronPolySq15PreFast_eq]
    cases kronPolyMul15Fast A A with
    | none => rfl
    | some p => exact polyPowLogLoopPre_eq A rhoHi (n + 1) (Nat.add 1 1) (Int.neg 1) p.1 _ _ _

def addConstErr0 (lg0Lo lg0Hi err : Int) : List Iv → List Iv
  | [] => []
  | c0 :: rest => (Int.sub (Int.add c0.1 lg0Lo) err, Int.add (Int.add c0.2 lg0Hi) err) :: rest

def tryAbsorbPoly (coeff : List Int) (wIv : Iv) (mP hP : Int) : Option LocalPoly :=
  let b := polyShift coeff mP hP
  if Nat.ble 16 b.length then none else
  let b0 := b.headD ivZero
  let tailP := sumAbsHi b.tail
  let b0LoAbs : Int := if 0 < b0.1 then b0.1 else if b0.2 < 0 then Int.neg b0.2 else 0
  if !(0 < b0LoAbs) || !(tailP < b0LoAbs) then none else
  let rhoQuick := cdiv (Int.mul tailP SI) b0LoAbs.natAbs
  if !(rhoQuick < SI) then none else
  let tQuick := cdiv (Int.mul (powCeilS rhoQuick 13 SI) SI) (Nat.mul 13 (Int.sub SI rhoQuick).natAbs)
  if !(cshrS (Int.mul wIv.2 tQuick) ≤ polyAbsorbEps) then none else
  let posSign := decide (0 < b0.1)
  let b0Pos := if posSign then b0 else ivNeg b0
  let A := ivZero :: padIv 14 (divB0List posSign b0Pos b.tail)
  let rhoHi := sumAbsHi A
  if !(rhoHi < SI) then none else
  let d1m := (Int.sub SI rhoHi).natAbs
  let tLog4 := cdiv (Int.mul (powCeilS rhoHi 5 SI) SI) (Nat.mul 5 d1m)
  let (nLog, tLog) :=
    if cshrS (Int.mul wIv.2 tLog4) ≤ polyAbsorbFastEps then (4, tLog4) else
    let tLog6 := cdiv (Int.mul (powCeilS rhoHi 7 SI) SI) (Nat.mul 7 d1m)
    if cshrS (Int.mul wIv.2 tLog6) ≤ polyAbsorbFastEps then (6, tLog6) else
    let tLog8 := cdiv (Int.mul (powCeilS rhoHi 9 SI) SI) (Nat.mul 9 d1m)
    if cshrS (Int.mul wIv.2 tLog8) ≤ polyAbsorbFastEps then (8, tLog8) else
    (12, cdiv (Int.mul (powCeilS rhoHi 13 SI) SI) (Nat.mul 13 d1m))
  if !(cshrS (Int.mul wIv.2 tLog) ≤ polyAbsorbEps) then none else
  match polyPowLogLoop A rhoHi nLog 1 1 A 0 localPolyZero 0 with
  | none => none
  | some (sPoly, totErr) =>
    let finalErr := Int.add totErr tLog
    if !(cshrS (Int.mul wIv.2 finalErr) ≤ polyAbsorbEps) then none else
    let lg0Lo := (ivLogRat b0Pos.1.natAbs S).1
    let lg0Hi := (ivLogRat b0Pos.2.natAbs S).2
    let negW := ivNeg wIv
    let fullPoly := addConstErr0 lg0Lo lg0Hi finalErr sPoly
    some (fullPoly.map fun c => ivMul negW c)

def absorbPolysLoop (mP hP : Int) :
    List (List Int × Iv) → LocalPoly → List (List Int × Iv) → LocalPoly × List (List Int × Iv)
  | [], L, remRev => (L, remRev.reverse)
  | p :: rest, L, remRev =>
    match tryAbsorbPoly p.1 p.2 mP hP with
    | some deltaL => absorbPolysLoop mP hP rest (listIvAdd L deltaL) remRev
    | none => absorbPolysLoop mP hP rest L (p :: remRev)

def absorbPolysMasked (mP hP : Int) :
    List (List Int × Iv) → Nat → LocalPoly → List (List Int × Iv) → LocalPoly × List (List Int × Iv)
  | [], _, L, remRev => (L, remRev.reverse)
  | p :: rest, mask, L, remRev =>
    match Nat.beq mask 0 with
    | true => (L, remRev.reverse ++ p :: rest)
    | false =>
      let mNext := Nat.div mask 2
      match Nat.beq (Nat.mod mask 2) 1 with
      | true =>
        match tryAbsorbPoly p.1 p.2 mP hP with
        | some deltaL => absorbPolysMasked mP hP rest mNext (listIvAdd L deltaL) remRev
        | none => absorbPolysMasked mP hP rest mNext L (p :: remRev)
      | false =>
        absorbPolysMasked mP hP rest mNext L (p :: remRev)

end Trace86.Fmm

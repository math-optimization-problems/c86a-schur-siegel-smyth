module

public import Trace86.FmmCheck
public import Trace86.FmmPolyAbsorb


@[expose] public section

namespace Trace86.Fmm

open AuxCore

abbrev TreeNode := NodeData × Nat × Nat

def TD_M14 : Nat := 16384
def TD_M15 : Nat := 32768
def TD_M36 : Nat := 68719476736
def TD_M99 : Nat := 633825300114114700748351602688
def TD_M100 : Nat := 1267650600228229401496703205376
def TD_M104 : Nat := 20282409603651670423947251286016
def TD_M680 : Nat := 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def TD_M2720 : Nat := 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def TD_B98 : Int := 316912650057057350374175801344

@[inline] def unpackTreeEvenIv (q : Nat) : Iv :=
  let a := (Nat.mod q TD_M100); 
  (Int.ofNat a, Int.ofNat (Nat.add a (Nat.mod (Nat.shiftRight q 100) TD_M36)))

@[inline] def unpackTreeOddIv (q : Nat) : Iv :=
  let lo := (Int.sub (Int.ofNat (Nat.mod q TD_M99)) TD_B98); 
  (lo, Int.add lo (Int.ofNat (Nat.mod (Nat.shiftRight q 99) TD_M36)))

def unpackTreeNode (w : Nat) : TreeNode :=
  let q0 := (Nat.mod w TD_M680); 
  let q1 := (Nat.mod (Nat.shiftRight w 680) TD_M680); 
  let q2 := (Nat.mod (Nat.shiftRight w 1360) TD_M680); 
  let q3 := (Nat.shiftRight w 2040); 
  ((Nat.mod q0 TD_M14,
    Nat.mod (Nat.shiftRight q0 14) TD_M14,
    Int.ofNat (Nat.mod (Nat.shiftRight q0 58) TD_M104),
    Int.ofNat (Nat.mod (Nat.shiftRight q0 162) TD_M104),
    Int.ofNat (Nat.mod (Nat.shiftRight q0 266) TD_M100),
    [unpackTreeEvenIv (Nat.shiftRight q0 366),
     unpackTreeOddIv (Nat.shiftRight q0 502),
     unpackTreeEvenIv q1,
     unpackTreeOddIv (Nat.shiftRight q1 136),
     unpackTreeEvenIv (Nat.shiftRight q1 271),
     unpackTreeOddIv (Nat.shiftRight q1 407),
     unpackTreeEvenIv q2,
     unpackTreeOddIv (Nat.shiftRight q2 136),
     unpackTreeEvenIv (Nat.shiftRight q2 271),
     unpackTreeOddIv (Nat.shiftRight q2 407),
     unpackTreeEvenIv q3,
     unpackTreeOddIv (Nat.shiftRight q3 136),
     unpackTreeEvenIv (Nat.shiftRight q3 271),
     unpackTreeOddIv (Nat.shiftRight q3 407),
     unpackTreeEvenIv (Nat.shiftRight q3 542)]),
   Nat.mod (Nat.shiftRight q0 28) TD_M15,
   Nat.mod (Nat.shiftRight q0 43) TD_M15)

def isWellSep (mA hA mB hB : Int) : Bool :=
  decide (0 < (mA - mB).natAbs) && decide ((mA - mB).natAbs > 4 * (hA + hB).natAbs)


def evalEnergyOffdiag (getTree : Nat → TreeNode) (getKnot : Nat → Int)
    (getHeight getSlope : Nat → Iv) : Nat → Nat → Nat → Bool × Iv
  | 0, _, _ => (false, ivZero)
  | fuel + 1, idA, idB =>
    let tA := getTree idA; let ndA := tA.1
    let tB := getTree idB; let ndB := tB.1
    if isWellSep ndA.2.2.1 ndA.2.2.2.1 ndB.2.2.1 ndB.2.2.2.1 then
      (true, ivScaleInt (evalM2LEnergy ndA ndB) 2)
    else
      let isLeafA := decide (ndA.2.1 = ndA.1 + 1)
      let isLeafB := decide (ndB.2.1 = ndB.1 + 1)
      if isLeafA && isLeafB then
        (true, ivScaleInt (evalSegPair getKnot getHeight getSlope ndA.1 ndB.1) 2)
      else if !isLeafA && (decide (ndA.2.2.2.1 ≥ ndB.2.2.2.1) || isLeafB) then
        let r1 := evalEnergyOffdiag getTree getKnot getHeight getSlope fuel tA.2.1 idB
        if !r1.1 then (false, ivZero) else
        let r2 := evalEnergyOffdiag getTree getKnot getHeight getSlope fuel tA.2.2 idB
        (r2.1, ivAdd r1.2 r2.2)
      else
        let r1 := evalEnergyOffdiag getTree getKnot getHeight getSlope fuel idA tB.2.1
        if !r1.1 then (false, ivZero) else
        let r2 := evalEnergyOffdiag getTree getKnot getHeight getSlope fuel idA tB.2.2
        (r2.1, ivAdd r1.2 r2.2)

def evalEnergyDiag (getTree : Nat → TreeNode) (getKnot : Nat → Int)
    (getHeight getSlope : Nat → Iv) : Nat → Nat → Bool × Iv
  | 0, _ => (false, ivZero)
  | fuel + 1, idA =>
    let tA := getTree idA; let ndA := tA.1
    if ndA.2.1 == ndA.1 + 1 then
      (true, evalSegPair getKnot getHeight getSlope ndA.1 ndA.1)
    else
      let rL := evalEnergyDiag getTree getKnot getHeight getSlope fuel tA.2.1
      if !rL.1 then (false, ivZero) else
      let rR := evalEnergyDiag getTree getKnot getHeight getSlope fuel tA.2.2
      if !rR.1 then (false, ivZero) else
      let rLR := evalEnergyOffdiag getTree getKnot getHeight getSlope fuel tA.2.1 tA.2.2
      (rLR.1, ivAdd (ivAdd rL.2 rR.2) rLR.2)


def absorbFarLoop (getTree : Nat → TreeNode) (mP hP : Int) :
    Nat → List Nat → LocalPoly → List Nat → LocalPoly × List Nat
  | 0, stack, L, nearRev => (L, nearRev.reverse ++ stack)
  | _ + 1, [], L, nearRev => (L, nearRev.reverse)
  | fuel + 1, idB :: rest, L, nearRev =>
    let tB := getTree idB; let ndB := tB.1
    if isWellSep mP hP ndB.2.2.1 ndB.2.2.2.1 then
      absorbFarLoop getTree mP hP fuel rest (addM2LToLocal L mP hP ndB) nearRev
    else if ndB.2.1 == ndB.1 + 1 then
      absorbFarLoop getTree mP hP fuel rest L (idB :: nearRev)
    else if decide (ndB.2.2.2.1 ≥ hP) then
      absorbFarLoop getTree mP hP fuel (tB.2.1 :: tB.2.2 :: rest) L nearRev
    else
      absorbFarLoop getTree mP hP fuel rest L (idB :: nearRev)

def mergeNodeRunsGo (getTree : Nat → TreeNode) (r0 r1 : Nat) : List Nat → Bool × List (Nat × Nat)
  | [] => (true, [(r0, r1)])
  | idB :: rest =>
    let ndB := (getTree idB).1
    let lo := ndB.1; let hi := ndB.2.1
    if !(lo < hi) then (false, [])
    else if lo == r1 then mergeNodeRunsGo getTree r0 hi rest
    else if r1 < lo then
      match mergeNodeRunsGo getTree lo hi rest with
      | (false, _) => (false, [])
      | (true, tail) => (true, (r0, r1) :: tail)
    else (false, [])

def mergeNodeRuns (getTree : Nat → TreeNode) : List Nat → Bool × List (Nat × Nat)
  | [] => (true, [])
  | idB :: rest =>
    let ndB := (getTree idB).1
    let lo := ndB.1; let hi := ndB.2.1
    if !(lo < hi) then (false, [])
    else mergeNodeRunsGo getTree lo hi rest

def evalRunHkLoop (getKnot : Nat → Int) (getSlope : Nat → Iv) (mP hP : Int)
    (r0 r1 : Nat) : Nat → Nat → Poly3 → Poly3
  | 0, _, acc => acc
  | n + 1, i, acc =>
    let sR := if i < r1 then getSlope i else ivZero
    let sL := if r0 < i then getSlope (i - 1) else ivZero
    let jump := ivSub sR sL
    let wHk := ivScaleInt jump (-2)
    let hkI := hkDeg3OnPanel (getKnot i) mP hP
    evalRunHkLoop getKnot getSlope mP hP r0 r1 n (i + 1) (poly3Add acc (poly3MulIv wHk hkI))

def evalRunsLoop (getKnot : Nat → Int) (getHeight getSlope : Nat → Iv) (mP hP : Int)
    (nSegs : Nat) : List (Nat × Nat) → Poly3 → Bool × Poly3
  | [], acc => (true, acc)
  | (r0, r1) :: rest, acc =>
    let okA := decide (r0 = 0) || decide ((getKnot r0 - mP).natAbs > hP.natAbs)
    let okB := decide (r1 ≥ nSegs) || decide ((getKnot r1 - mP).natAbs > hP.natAbs)
    if !(okA && okB && decide (r0 < r1) && decide (r1 ≤ nSegs)) then (false, acc) else
    let acc1 :=
      if r1 < nSegs then
        let hdB := hdDeg3OnPanel (getKnot r1) mP hP
        poly3Add acc (poly3MulIv (ivScaleInt (getHeight r1) (-2)) hdB)
      else acc
    let acc2 :=
      if 0 < r0 then
        let hdA := hdDeg3OnPanel (getKnot r0) mP hP
        poly3Add acc1 (poly3MulIv (ivScaleInt (getHeight r0) 2) hdA)
      else acc1
    let acc3 := evalRunHkLoop getKnot getSlope mP hP r0 r1 (r1 + 1 - r0) r0 acc2
    evalRunsLoop getKnot getHeight getSlope mP hP nSegs rest acc3

def evalPolysLoop (mP hP : Int) : List (List Int × Iv) → Poly3 → Poly3
  | [], acc => acc
  | (coeff, wIv) :: rest, acc =>
    evalPolysLoop mP hP rest (poly3Add acc (polyDeg3Lower coeff wIv mP hP))

def checkLeafPanel (getTree : Nat → TreeNode) (getKnot : Nat → Int)
    (getHeight getSlope : Nat → Iv) (polys : List (List Int × Iv))
    (cBase : Iv) (nSegs : Nat) (mP hP : Int) (Lcur : LocalPoly) (stillNear : List Nat) : Bool :=
  if !(0 < hP) || !(2 * hP ≤ SI) then false else
  let mr := mergeNodeRuns getTree stillNear
  if !mr.1 then false else
  let l0 := Lcur.getD 0 ivZero
  let l1 := Lcur.getD 1 ivZero
  let l2 := Lcur.getD 2 ivZero
  let l3 := Lcur.getD 3 ivZero
  let lTail := sumAbsHi (Lcur.drop 4)
  let c0a := ivAdd (ivAdd cBase (mP, mP)) l0
  let p0 : Poly3 := ((c0a.1 - lTail, c0a.2 + lTail), ivAdd (hP, hP) l1, l2, l3)
  let runRes := evalRunsLoop getKnot getHeight getSlope mP hP nSegs mr.2 p0
  if !runRes.1 then false else
  let pAll := evalPolysLoop mP hP polys runRes.2
  decide (0 < cubicMinLo pAll)

def verifyPanelTree (getTree : Nat → TreeNode) (getKnot : Nat → Int)
    (getHeight getSlope : Nat → Iv) (polys : List (List Int × Iv))
    (cBase : Iv) (nSegs : Nat) :
    Nat → Int → Int → LocalPoly → List Nat → List Bool → Bool × List Bool
  | 0, _, _, _, _, _ => (false, [])
  | fuel + 1, mP, hP, L, active, bits =>
    match bits with
    | [] => (false, [])
    | isSplit :: rest =>
      let step := absorbFarLoop getTree mP hP 128 active L []
      let pstep := absorbPolysLoop mP hP polys step.1 []
      let Lcur := pstep.1
      let remPolys := pstep.2
      let stillNear := step.2
      if isSplit then
        if hP % 2 != 0 then (false, []) else
        let hHalf := hP / 2
        let rL := verifyPanelTree getTree getKnot getHeight getSlope remPolys cBase nSegs
          fuel (mP - hHalf) hHalf (l2lShiftHalf Lcur (-1)) stillNear rest
        if rL.1 then
          verifyPanelTree getTree getKnot getHeight getSlope remPolys cBase nSegs
            fuel (mP + hHalf) hHalf (l2lShiftHalf Lcur 1) stillNear rL.2
        else (false, [])
      else
        (checkLeafPanel getTree getKnot getHeight getSlope remPolys cBase nSegs mP hP Lcur stillNear, rest)

end Trace86.Fmm

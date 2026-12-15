module

public import Trace86.FmmTreeWalk
public import Trace86.FmmNatFast
public import Trace86.FmmPureNat
public import Trace86.FmmPanelStep2
public import Trace86.FmmEnergyStep3
public import Trace86.FmmPoly1Int

@[expose] public section

namespace Trace86.Fmm

open AuxCore

def m2mChildContribFast (mP hP mC hC : Int) (cM : List Iv) : List Iv :=
  match m2mChildContribNatOpt mP hP mC hC cM with
  | some r => r
  | none => m2mChildContrib mP hP mC hC cM

def checkInternalNodeFast (getKnot : Nat → Int) (nd ndL ndR : NodeData) : Bool :=
  let lo := nd.1
  let hi := nd.2.1
  let mS := nd.2.2.1
  let hS := nd.2.2.2.1
  let wHi := nd.2.2.2.2.1
  let M := nd.2.2.2.2.2
  let loL := ndL.1; let hiL := ndL.2.1
  let loR := ndR.1; let hiR := ndR.2.1
  match Nat.beq lo loL && Nat.beq hiL loR && Nat.beq hiR hi &&
        Nat.ble (Nat.add loL 1) hiL && Nat.ble (Nat.add loR 1) hiR with
  | false => false
  | true =>
    let aMin := getKnot lo
    let bMax := getKnot hi
    match intLeFast 1 hS && intLeFast (Int.sub mS hS) aMin && intLeFast bMax (Int.add mS hS) with
    | false => false
    | true =>
      let cL := m2mChildContribFast mS hS ndL.2.2.1 ndL.2.2.2.1 ndL.2.2.2.2.2
      let cR := m2mChildContribFast mS hS ndR.2.2.1 ndR.2.2.2.1 ndR.2.2.2.2.2
      let sumM := listIvAdd cL cR
      listIvContainsFast M sumM && intLeFast (Int.add ndL.2.2.2.2.1 ndR.2.2.2.2.1) wHi

def intGeFast (a b : Int) : Bool :=
  match a, b with
  | Int.ofNat x, Int.ofNat y => Nat.ble y x
  | Int.ofNat _, Int.negSucc _ => true
  | Int.negSucc _, Int.ofNat _ => false
  | Int.negSucc x, Int.negSucc y => Nat.ble x y

def evalM2LEnergyFast (A B : NodeData) : Option Iv :=
  match A.2.2.2.1 with
  | Int.negSucc _ => none
  | Int.ofNat hAN =>
    match B.2.2.2.1 with
    | Int.negSucc _ => none
    | Int.ofNat hBN =>
      let sa := intSignAbs (Int.sub A.2.2.1 B.2.2.1)
      let ad := sa.2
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
            | Int.ofNat wBN => evalM2LEnergyStep3Body A B hAN hBN wAN wBN ad sa.1

private theorem opt_core_some {α : Type} {b1 b2 : Bool} {e : Option α} {res : α}
    (h : (match b1 with | true => none | false => match b2 with | true => none | false => e) = some res) :
    b1 = false ∧ e = some res := by
  cases b1 with
  | true => cases h
  | false => cases b2 with | true => cases h | false => exact ⟨rfl, h⟩

def evalEnergyOffdiagFast (getTree : Nat → TreeNode) (getKnot : Nat → Int)
    (getHeight getSlope : Nat → Iv) : Nat → Nat → Nat → Bool × Iv
  | 0, _, _ => (false, ivZero)
  | fuel + 1, idA, idB =>
    let tA := getTree idA; let ndA := tA.1
    let tB := getTree idB; let ndB := tB.1
    match evalM2LEnergyFast ndA ndB with
    | some v => (true, ivScaleInt v 2)
    | none =>
      let isLeafA := Nat.beq ndA.2.1 (Nat.add ndA.1 1)
      let isLeafB := Nat.beq ndB.2.1 (Nat.add ndB.1 1)
      match isLeafA, isLeafB with
      | true, true => (true, ivScaleInt (evalSegPairFast3 getKnot getHeight getSlope ndA.1 ndB.1) 2)
      | false, true =>
        match evalEnergyOffdiagFast getTree getKnot getHeight getSlope fuel tA.2.1 idB with
        | (false, _) => (false, ivZero)
        | (true, v1) =>
          match evalEnergyOffdiagFast getTree getKnot getHeight getSlope fuel tA.2.2 idB with
          | (false, _) => (false, ivZero)
          | (true, v2) => (true, ivAdd v1 v2)
      | true, false =>
        match evalEnergyOffdiagFast getTree getKnot getHeight getSlope fuel idA tB.2.1 with
        | (false, _) => (false, ivZero)
        | (true, v1) =>
          match evalEnergyOffdiagFast getTree getKnot getHeight getSlope fuel idA tB.2.2 with
          | (false, _) => (false, ivZero)
          | (true, v2) => (true, ivAdd v1 v2)
      | false, false =>
        match intGeFast ndA.2.2.2.1 ndB.2.2.2.1 with
        | true =>
          match evalEnergyOffdiagFast getTree getKnot getHeight getSlope fuel tA.2.1 idB with
          | (false, _) => (false, ivZero)
          | (true, v1) =>
            match evalEnergyOffdiagFast getTree getKnot getHeight getSlope fuel tA.2.2 idB with
            | (false, _) => (false, ivZero)
            | (true, v2) => (true, ivAdd v1 v2)
        | false =>
          match evalEnergyOffdiagFast getTree getKnot getHeight getSlope fuel idA tB.2.1 with
          | (false, _) => (false, ivZero)
          | (true, v1) =>
            match evalEnergyOffdiagFast getTree getKnot getHeight getSlope fuel idA tB.2.2 with
            | (false, _) => (false, ivZero)
            | (true, v2) => (true, ivAdd v1 v2)

def evalEnergyDiagFast (getTree : Nat → TreeNode) (getKnot : Nat → Int)
    (getHeight getSlope : Nat → Iv) : Nat → Nat → Bool × Iv
  | 0, _ => (false, ivZero)
  | fuel + 1, idA =>
    let tA := getTree idA; let ndA := tA.1
    match Nat.beq ndA.2.1 (Nat.add ndA.1 1) with
    | true => (true, evalSegPairNat getKnot getHeight getSlope ndA.1 ndA.1)
    | false =>
      match evalEnergyDiagFast getTree getKnot getHeight getSlope fuel tA.2.1 with
      | (false, _) => (false, ivZero)
      | (true, vL) =>
        match evalEnergyDiagFast getTree getKnot getHeight getSlope fuel tA.2.2 with
        | (false, _) => (false, ivZero)
        | (true, vR) =>
          match evalEnergyOffdiagFast getTree getKnot getHeight getSlope fuel tA.2.1 tA.2.2 with
          | (false, _) => (false, ivZero)
          | (true, vLR) => (true, ivAdd (ivAdd vL vR) vLR)

def l2lShiftHalfFast (L : LocalPoly) (sign : Int) : LocalPoly :=
  match l2lShiftHalfNatOpt L sign with
  | some r => r
  | none => l2lShiftHalf L sign

def l2lShiftHalfBothFast (L : LocalPoly) : LocalPoly × LocalPoly :=
  match l2lShiftHalfBothNatOpt L with
  | some r => r
  | none => (l2lShiftHalf L (-1), l2lShiftHalf L 1)

theorem l2lShiftHalfBothFast_eq (L : LocalPoly) :
    l2lShiftHalfBothFast L = (l2lShiftHalfFast L (-1), l2lShiftHalfFast L 1) := by
  unfold l2lShiftHalfBothFast l2lShiftHalfBothNatOpt l2lShiftHalfFast l2lShiftHalfNatOpt
  generalize pack15L2L L = pk
  rcases pk with ⟨bad, pv, prv, sAs⟩
  dsimp only
  cases hb : Nat.beq bad 0 with
  | false => dsimp only
  | true =>
    match sAs with
    | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _] => rfl
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _]
    | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _]
    | [_, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _]
    | [_, _, _, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _, _, _]
    | [_, _, _, _, _, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _, _, _, _, _]
    | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => rfl

def tryAddM2LToLocalFastAdapt (l0 : Iv) (lTail : List Iv) (ad wBN rhoHi hPN hBN adm1 : Nat) (negB : Bool) (MB : List Iv) : Option LocalPoly :=
  match Nat.ble rhoHi Sm1 with
  | false => none
  | true =>
    let tail := panelTail15Nat wBN rhoHi
    match Nat.ble tail 2535301200456458803 with
    | false => none
    | true =>
      let aLo := Nat.div (Nat.mul S hPN) ad; let aHi := Nat.div (Nat.add (Nat.mul S hPN) adm1) ad
      let bLo := Nat.div (Nat.mul S hBN) ad; let bHi := Nat.div (Nat.add (Nat.mul S hBN) adm1) ad
      addM2LToLocalCoreNatTail ad rhoHi tail aLo aHi bLo bHi negB l0 lTail MB

def tryAddM2LToLocalFastBody (l0 : Iv) (lTail : List Iv) (mP : Int) (hPN hBN wBN ad : Nat) (negA : Bool) (B : NodeData) : Option LocalPoly :=
  let hs := Nat.add hPN hBN
  let adm1 := Nat.sub ad 1
  let rhoHi := Nat.div (Nat.add (Nat.mul S hs) adm1) ad
  match Nat.ble ad (Nat.mul 4 hs) with
  | true => tryAddM2LToLocalFastAdapt l0 lTail ad wBN rhoHi hPN hBN adm1 (!negA) B.2.2.2.2.2
  | false =>
    let aLo := Nat.div (Nat.mul S hPN) ad; let aHi := Nat.div (Nat.add (Nat.mul S hPN) adm1) ad
    let bLo := Nat.div (Nat.mul S hBN) ad; let bHi := Nat.div (Nat.add (Nat.mul S hBN) adm1) ad
    match addM2LToLocalCoreNat ad wBN rhoHi aLo aHi bLo bHi (!negA) l0 lTail B.2.2.2.2.2 with
    | some r => some r
    | none => some (addM2LToLocal (l0 :: lTail) mP (Int.ofNat hPN) B)

def tryAddM2LToLocalFastCore (l0 : Iv) (lTail : List Iv) (mP : Int) (hPN hBN wBN : Nat) (B : NodeData) : Option LocalPoly :=
  let sa := intSignAbs (Int.sub mP B.2.2.1)
  let ad := sa.2
  let hs := Nat.add hPN hBN
  match Nat.beq ad 0 with
  | true => none
  | false =>
    match Nat.ble (Nat.mul 2 ad) (Nat.mul 3 hs) with
    | true => none
    | false => tryAddM2LToLocalFastBody l0 lTail mP hPN hBN wBN ad sa.1 B

def tryAddM2LToLocalFast (L : LocalPoly) (mP hP : Int) (B : NodeData) : Option LocalPoly :=
  match L with
  | [] => none
  | l0 :: lTail =>
    match hP with
    | Int.negSucc _ => none
    | Int.ofNat hPN =>
      match B.2.2.2.1 with
      | Int.negSucc _ => none
      | Int.ofNat hBN =>
        let sa := intSignAbs (Int.sub mP B.2.2.1)
        let ad := sa.2
        let hs := Nat.add hPN hBN
        match Nat.beq ad 0 with
        | true => none
        | false =>
          match Nat.ble (Nat.mul 2 ad) (Nat.mul 3 hs) with
          | true => none
          | false =>
            match B.2.2.2.2.1 with
            | Int.negSucc _ => none
            | Int.ofNat wBN => tryAddM2LToLocalFastBody l0 lTail mP hPN hBN wBN ad sa.1 B

theorem tryAddM2LToLocalFastBody_some {l0 : Iv} {lTail : List Iv} {mP : Int} {hPN hBN wBN ad : Nat} {negA : Bool} {B : NodeData} {res : LocalPoly}
    (h : tryAddM2LToLocalFastBody l0 lTail mP hPN hBN wBN ad negA B = some res) :
    let hs := Nat.add hPN hBN
    let adm1 := Nat.sub ad 1
    let rhoHi := Nat.div (Nat.add (Nat.mul S hs) adm1) ad
    let aLo := Nat.div (Nat.mul S hPN) ad; let aHi := Nat.div (Nat.add (Nat.mul S hPN) adm1) ad
    let bLo := Nat.div (Nat.mul S hBN) ad; let bHi := Nat.div (Nat.add (Nat.mul S hBN) adm1) ad
    tryAddM2LToLocalFastAdapt l0 lTail ad wBN rhoHi hPN hBN adm1 (!negA) B.2.2.2.2.2 = some res ∨
    addM2LToLocalCoreNat ad wBN rhoHi aLo aHi bLo bHi (!negA) l0 lTail B.2.2.2.2.2 = some res ∨
    (Nat.ble ad (Nat.mul 4 hs) = false ∧ res = addM2LToLocal (l0 :: lTail) mP (Int.ofNat hPN) B) := by
  dsimp only
  unfold tryAddM2LToLocalFastBody at h; dsimp only at h
  cases hb : Nat.ble ad (Nat.mul 4 (Nat.add hPN hBN)) with
  | true => rw [hb] at h; exact Or.inl h
  | false =>
    rw [hb] at h; dsimp only at h
    cases hc : addM2LToLocalCoreNat ad wBN (Nat.div (Nat.add (Nat.mul S (Nat.add hPN hBN)) (Nat.sub ad 1)) ad)
        (Nat.div (Nat.mul S hPN) ad) (Nat.div (Nat.add (Nat.mul S hPN) (Nat.sub ad 1)) ad)
        (Nat.div (Nat.mul S hBN) ad) (Nat.div (Nat.add (Nat.mul S hBN) (Nat.sub ad 1)) ad)
        (!negA) l0 lTail B.2.2.2.2.2 with
    | some r => rw [hc] at h; cases h; exact Or.inr (Or.inl rfl)
    | none => rw [hc] at h; exact Or.inr (Or.inr ⟨rfl, (Option.some.inj h).symm⟩)

theorem tryAddM2LToLocalFastCore_some {l0 : Iv} {lTail : List Iv} {mP : Int} {hPN hBN wBN : Nat} {B : NodeData} {res : LocalPoly}
    (h : tryAddM2LToLocalFastCore l0 lTail mP hPN hBN wBN B = some res) :
    let sa := intSignAbs (Int.sub mP B.2.2.1)
    let ad := sa.2; let hs := Nat.add hPN hBN
    let adm1 := Nat.sub ad 1
    let rhoHi := Nat.div (Nat.add (Nat.mul S hs) adm1) ad
    let aLo := Nat.div (Nat.mul S hPN) ad; let aHi := Nat.div (Nat.add (Nat.mul S hPN) adm1) ad
    let bLo := Nat.div (Nat.mul S hBN) ad; let bHi := Nat.div (Nat.add (Nat.mul S hBN) adm1) ad
    Nat.beq ad 0 = false ∧
    (tryAddM2LToLocalFastAdapt l0 lTail ad wBN rhoHi hPN hBN adm1 (!sa.1) B.2.2.2.2.2 = some res ∨
     addM2LToLocalCoreNat ad wBN rhoHi aLo aHi bLo bHi (!sa.1) l0 lTail B.2.2.2.2.2 = some res ∨
     (Nat.ble ad (Nat.mul 4 hs) = false ∧ res = addM2LToLocal (l0 :: lTail) mP (Int.ofNat hPN) B)) :=
  let hc := opt_core_some h
  ⟨hc.1, tryAddM2LToLocalFastBody_some hc.2⟩

def absorbFarLoopFast (getTree : Nat → TreeNode) (mP hP : Int) :
    Nat → List Nat → LocalPoly → List Nat → LocalPoly × List Nat
  | 0, stack, L, nearRev => (L, nearRev.reverse ++ stack)
  | _ + 1, [], L, nearRev => (L, nearRev.reverse)
  | fuel + 1, idB :: rest, L, nearRev =>
    let tB := getTree idB; let ndB := tB.1
    match tryAddM2LToLocalFast L mP hP ndB with
    | some L' => absorbFarLoopFast getTree mP hP fuel rest L' nearRev
    | none =>
      match Nat.beq ndB.2.1 (Nat.add ndB.1 1) with
      | true => absorbFarLoopFast getTree mP hP fuel rest L (idB :: nearRev)
      | false =>
        match intGeFast ndB.2.2.2.1 hP with
        | true => absorbFarLoopFast getTree mP hP fuel (tB.2.1 :: tB.2.2 :: rest) L nearRev
        | false => absorbFarLoopFast getTree mP hP fuel rest L (idB :: nearRev)

def absorbFarLoopMinSegs (getTree : Nat → TreeNode) (mP hP : Int) (minSegs : Nat) :
    Nat → List Nat → LocalPoly → List Nat → LocalPoly × List Nat
  | 0, stack, L, nearRev => (L, nearRev.reverse ++ stack)
  | _ + 1, [], L, nearRev => (L, nearRev.reverse)
  | fuel + 1, idB :: rest, L, nearRev =>
    let tB := getTree idB; let ndB := tB.1
    match Nat.ble minSegs (Nat.sub ndB.2.1 ndB.1) with
    | false => absorbFarLoopMinSegs getTree mP hP minSegs fuel rest L (idB :: nearRev)
    | true =>
      match tryAddM2LToLocalFast L mP hP ndB with
      | some L' => absorbFarLoopMinSegs getTree mP hP minSegs fuel rest L' nearRev
      | none =>
        match Nat.beq ndB.2.1 (Nat.add ndB.1 1) with
        | true => absorbFarLoopMinSegs getTree mP hP minSegs fuel rest L (idB :: nearRev)
        | false =>
          match intGeFast ndB.2.2.2.1 hP with
          | true => absorbFarLoopMinSegs getTree mP hP minSegs fuel (tB.2.1 :: tB.2.2 :: rest) L nearRev
          | false => absorbFarLoopMinSegs getTree mP hP minSegs fuel rest L (idB :: nearRev)

def evalRunHkLoopFast (getKS : Nat → Int × Iv) (mP : Int) (hPN h3 h4 h2Lo h2Hi : Nat)
    (r1 : Nat) : Nat → Nat → Iv → Poly3 → Poly3
  | 0, _, _, acc => acc
  | n + 1, i, sL, acc =>
    let ks := getKS i
    let sR := match Nat.ble (Nat.add i 1) r1 with | true => ks.2 | false => ivZero
    let jump := ivSub sR sL
    let wHk := ivScaleInt jump (-2)
    let hkI := hkDeg3FastCore ks.1 mP hPN h3 h4 h2Lo h2Hi
    evalRunHkLoopFast getKS mP hPN h3 h4 h2Lo h2Hi r1 n (Nat.add i 1) sR (poly3AddMulIv acc wHk hkI)

def evalRunsLoopFast (getKS : Nat → Int × Iv) (getHeight : Nat → Iv) (mP : Int)
    (hPN hSq h3 h4 h2Lo h2Hi nSegs : Nat) : List (Nat × Nat) → Poly3 → Bool × Poly3
  | [], acc => (true, acc)
  | (r0, r1) :: rest, acc =>
    let k0 := (getKS r0).1; let k1 := (getKS r1).1
    let okA := decide (r0 = 0) || decide ((k0 - mP).natAbs > hPN)
    let okB := decide (r1 ≥ nSegs) || decide ((k1 - mP).natAbs > hPN)
    if !(okA && okB && decide (r0 < r1) && decide (r1 ≤ nSegs)) then (false, acc) else
    let acc1 :=
      match Nat.ble (Nat.add r1 1) nSegs with
      | true =>
        let hdB := hdDeg3FastCore k1 mP hPN hSq h3 h4
        poly3AddMulIv acc (ivScaleInt (getHeight r1) (-2)) hdB
      | false => acc
    let acc2 :=
      match Nat.ble 1 r0 with
      | true =>
        let hdA := hdDeg3FastCore k0 mP hPN hSq h3 h4
        poly3AddMulIv acc1 (ivScaleInt (getHeight r0) 2) hdA
      | false => acc1
    let acc3 := evalRunHkLoopFast getKS mP hPN h3 h4 h2Lo h2Hi r1 (Nat.sub (Nat.add r1 1) r0) r0 ivZero acc2
    evalRunsLoopFast getKS getHeight mP hPN hSq h3 h4 h2Lo h2Hi nSegs rest acc3

def checkLeafPanelFast (getTree : Nat → TreeNode) (getKS : Nat → Int × Iv)
    (getHeight : Nat → Iv) (polys : List (List Int × Iv))
    (cBase : Iv) (nSegs : Nat) (mP hP : Int) (Lcur : LocalPoly) (stillNear : List Nat) : Bool :=
  match hP with
  | Int.negSucc _ => false
  | Int.ofNat hPN =>
    if !(0 < hPN) || !(Nat.ble (Nat.mul 2 hPN) S) then false else
    match mergeNodeRuns getTree stillNear with
    | (false, _) => false
    | (true, runs) =>
      let l0 := Lcur.getD 0 ivZero
      let l1 := Lcur.getD 1 ivZero
      let l2 := Lcur.getD 2 ivZero
      let l3 := Lcur.getD 3 ivZero
      let lTail := sumAbsHi (Lcur.drop 4)
      let c0a := ivAdd (ivAdd cBase (mP, mP)) l0
      let p0 : Poly3 := ((Int.sub c0a.1 lTail, Int.add c0a.2 lTail), ivAdd (hP, hP) l1, l2, l3)
      let hSq := Nat.mul hPN hPN
      let h3 := Nat.mul hSq hPN
      let h4 := Nat.mul hSq hSq
      let h2Lo := Nat.div hSq S
      let h2Hi := Nat.div (Nat.add hSq Sm1) S
      match evalRunsLoopFast getKS getHeight mP hPN hSq h3 h4 h2Lo h2Hi nSegs runs p0 with
      | (false, _) => false
      | (true, pRuns) =>
        let pAll := evalPolysLoop mP hP polys pRuns
        decide (0 < cubicMinLo pAll)

def checkLeafPanelAccRuns1Int (getKS : Nat → Int × Iv)
    (getHeight : Nat → Iv) (polys : List (List Int × Iv))
    (cBase : Iv) (nSegs : Nat) (mP hP : Int) (Lcur : LocalPoly) (runs : List (Nat × Nat)) : Bool :=
  match hP with
  | Int.negSucc _ => false
  | Int.ofNat hPN =>
    match Nat.ble 1 hPN && Nat.ble (Nat.mul 2 hPN) S with
    | false => false
    | true =>
      let l0 := Lcur.getD 0 ivZero
      let l1 := Lcur.getD 1 ivZero
      let l2 := Lcur.getD 2 ivZero
      let l3 := Lcur.getD 3 ivZero
      let lTail := sumAbsHi (Lcur.drop 4)
      let c0a := ivAdd (ivAdd cBase (mP, mP)) l0
      let p0 : Poly3 := ((Int.sub c0a.1 lTail, Int.add c0a.2 lTail), ivAdd (hP, hP) l1, l2, l3)
      let hSq := Nat.mul hPN hPN
      let h3 := Nat.mul hSq hPN
      let h4 := Nat.mul hSq hSq
      match evalRunsLoopFact getKS getHeight mP hPN hSq h3 h4 nSegs runs hkAccZero hdAccZero with
      | (false, _, _) => false
      | (true, hkA, hdA) =>
        let pRuns := poly3Add p0 (poly3Add (hdAccToPoly3 hPN hSq h3 h4 hdA) (hkAccToPoly3 hPN hSq h3 h4 hkA))
        let pAll := evalPolysLoop1Int mP hP polys pRuns
        intLeFast 1 (cubicMinLo pAll)

def checkLeafPanelAcc1Int (getTree : Nat → TreeNode) (getKS : Nat → Int × Iv)
    (getHeight : Nat → Iv) (polys : List (List Int × Iv))
    (cBase : Iv) (nSegs : Nat) (mP hP : Int) (Lcur : LocalPoly) (stillNear : List Nat) : Bool :=
  match mergeNodeRunsNat getTree stillNear with
  | (false, _) => false
  | (true, runs) => checkLeafPanelAccRuns1Int getKS getHeight polys cBase nSegs mP hP Lcur runs

def farModeToMinSegs : Nat → Nat
  | 1 => 1
  | 2 => 2
  | 3 => 4
  | 4 => 8
  | 5 => 16
  | 6 => 32
  | _ => 1

def verifyPanelTreeFast (getTree : Nat → TreeNode) (getKS : Nat → Int × Iv)
    (getHeight : Nat → Iv) (polys : List (List Int × Iv))
    (cBase : Iv) (nSegs : Nat) :
    Nat → Int → Int → LocalPoly → List Nat → List Nat → Bool × List Nat
  | 0, _, _, _, _, _ => (false, [])
  | fuel + 1, mP, hP, L, active, cmds =>
    match cmds with
    | [] => (false, [])
    | cmd :: rest =>
      match Nat.beq cmd 0 with
      | true =>
        (checkLeafPanelAcc1Int getTree getKS getHeight polys cBase nSegs mP hP L active, rest)
      | false =>
        let isSplit := Nat.mod cmd 2
        let q1 := Nat.div cmd 2
        let farMode := Nat.mod q1 8
        let mask := Nat.div q1 8
        match Nat.beq farMode 1 && Nat.beq L.length 15 with
        | true =>
          match absorbFarLoopMinSegs getTree mP hP 1 128 active L [] with
          | (L1, stillNear) =>
            match (match Nat.beq mask 0 with | true => (L1, polys) | false => absorbPolysMaskedFast mP hP polys mask L1 []) with
            | (Lcur, remPolys) =>
              match Nat.beq isSplit 1 with
              | true =>
                if hP % 2 != 0 then (false, []) else
                let hHalf := hP / 2
                let lr := l2lShiftHalfBothFast Lcur
                match verifyPanelTreeFast getTree getKS getHeight remPolys cBase nSegs
                    fuel (Int.sub mP hHalf) hHalf lr.1 stillNear rest with
                | (false, _) => (false, [])
                | (true, rest2) =>
                  verifyPanelTreeFast getTree getKS getHeight remPolys cBase nSegs
                    fuel (Int.add mP hHalf) hHalf lr.2 stillNear rest2
              | false =>
                (checkLeafPanelAcc1Int getTree getKS getHeight remPolys cBase nSegs mP hP Lcur stillNear, rest)
        | false =>
          match (match Nat.beq farMode 0 with
                 | true => (L, active)
                 | false => absorbFarLoop1Int getTree mP hP (farModeToMinSegs farMode) 128 active L []) with
          | (L1, stillNear) =>
            match (match Nat.beq mask 0 with | true => (L1, polys) | false => absorbPolysMasked1Int mP hP polys mask L1 []) with
            | (Lcur, remPolys) =>
              match Nat.beq isSplit 1 with
              | true =>
                if hP % 2 != 0 then (false, []) else
                let hHalf := hP / 2
                let Ls := shrinkLocalTo9 Lcur
                match rest with
                | 0 :: 0 :: restTail =>
                  match mergeNodeRunsNat getTree stillNear with
                  | (false, _) => (false, [])
                  | (true, runs) =>
                    let lr := l2lDeg3Both9 Ls
                    match checkLeafPanelAccRuns1Int getKS getHeight remPolys cBase nSegs (Int.sub mP hHalf) hHalf lr.1 runs with
                    | false => (false, [])
                    | true =>
                      (checkLeafPanelAccRuns1Int getKS getHeight remPolys cBase nSegs (Int.add mP hHalf) hHalf lr.2 runs, restTail)
                | _ =>
                  let lr := l2lDeg8Both9 Ls
                  match verifyPanelTreeFast getTree getKS getHeight remPolys cBase nSegs
                      fuel (Int.sub mP hHalf) hHalf lr.1 stillNear rest with
                  | (false, _) => (false, [])
                  | (true, rest2) =>
                    verifyPanelTreeFast getTree getKS getHeight remPolys cBase nSegs
                      fuel (Int.add mP hHalf) hHalf lr.2 stillNear rest2
              | false =>
                (checkLeafPanelAcc1Int getTree getKS getHeight remPolys cBase nSegs mP hP Lcur stillNear, rest)

private theorem verifyPanelTreeFast_nil (getTree : Nat → TreeNode) (getKS : Nat → Int × Iv)
    (getHeight : Nat → Iv) (polys : List (List Int × Iv)) (cBase : Iv) (nSegs fuel : Nat)
    (mP hP : Int) (L : LocalPoly) (active : List Nat) :
    verifyPanelTreeFast getTree getKS getHeight polys cBase nSegs fuel mP hP L active [] = (false, []) := by
  cases fuel <;> rfl

theorem verifyPanelTreeFast_suffix (getTree : Nat → TreeNode) (getKS : Nat → Int × Iv)
    (getHeight : Nat → Iv) (cBase : Iv) (nSegs : Nat) :
    ∀ (fuel : Nat) (polys : List (List Int × Iv)) (mP hP : Int) (L : LocalPoly)
      (active cmds1 rem cmds2 : List Nat),
      verifyPanelTreeFast getTree getKS getHeight polys cBase nSegs fuel mP hP L active cmds1 = (true, rem) →
      verifyPanelTreeFast getTree getKS getHeight polys cBase nSegs fuel mP hP L active (cmds1 ++ cmds2) = (true, rem ++ cmds2)
  | 0, _, _, _, _, _, _, _, _, h => by simp [verifyPanelTreeFast] at h
  | _ + 1, _, _, _, _, _, [], _, _, h => by simp [verifyPanelTreeFast] at h
  | fuel + 1, polys, mP, hP, L, active, cmd :: rest, rem, cmds2, h => by
    simp only [List.cons_append]
    unfold verifyPanelTreeFast at h ⊢; dsimp only at h ⊢
    cases hcmd0 : Nat.beq cmd 0 with
    | true =>
      rw [hcmd0] at h; dsimp only at h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      dsimp only at h1 h2
      rw [h1, h2]
    | false =>
      rw [hcmd0] at h; dsimp only at h
      cases hleg : (Nat.beq (Nat.mod (Nat.div cmd 2) 8) 1 && Nat.beq L.length 15) with
      | true =>
        rw [hleg] at h; dsimp only at h ⊢
        cases hab : absorbFarLoopMinSegs getTree mP hP 1 128 active L [] with
        | mk L1 sn =>
          rw [hab] at h; dsimp only at h ⊢
          cases hpb : (match Nat.beq (Nat.div (Nat.div cmd 2) 8) 0 with
            | true => (L1, polys)
            | false => absorbPolysMaskedFast mP hP polys (Nat.div (Nat.div cmd 2) 8) L1 []) with
          | mk Lcur rp =>
            rw [hpb] at h; dsimp only at h ⊢
            cases hsp : Nat.beq (Nat.mod cmd 2) 1 with
            | false =>
              rw [hsp] at h; dsimp only at h
              have h1 := congrArg Prod.fst h
              have h2 := congrArg Prod.snd h
              dsimp only at h1 h2
              rw [h1, h2]
            | true =>
              rw [hsp] at h; dsimp only at h
              cases hpar : (hP % 2 != 0) with
              | true => rw [hpar] at h; simp at h
              | false =>
                rw [hpar] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
                cases hL : verifyPanelTreeFast getTree getKS getHeight rp cBase nSegs fuel
                    (Int.sub mP (hP / 2)) (hP / 2) (l2lShiftHalfBothFast Lcur).1 sn rest with
                | mk okL rest2 =>
                  cases okL with
                  | false => rw [hL] at h; simp at h
                  | true =>
                    rw [hL] at h; dsimp only at h
                    have hL' := verifyPanelTreeFast_suffix getTree getKS getHeight cBase nSegs fuel rp
                      (Int.sub mP (hP / 2)) (hP / 2) (l2lShiftHalfBothFast Lcur).1 sn rest rest2 cmds2 hL
                    rw [hL']; dsimp only
                    exact verifyPanelTreeFast_suffix getTree getKS getHeight cBase nSegs fuel rp
                      (Int.add mP (hP / 2)) (hP / 2) (l2lShiftHalfBothFast Lcur).2 sn rest2 rem cmds2 h
      | false =>
        rw [hleg] at h; dsimp only at h ⊢
        cases hab : (match Nat.beq (Nat.mod (Nat.div cmd 2) 8) 0 with
          | true => (L, active)
          | false => absorbFarLoop1Int getTree mP hP (farModeToMinSegs (Nat.mod (Nat.div cmd 2) 8)) 128 active L []) with
        | mk L1 sn =>
          rw [hab] at h; dsimp only at h ⊢
          cases hpb : (match Nat.beq (Nat.div (Nat.div cmd 2) 8) 0 with
            | true => (L1, polys)
            | false => absorbPolysMasked1Int mP hP polys (Nat.div (Nat.div cmd 2) 8) L1 []) with
          | mk Lcur rp =>
            rw [hpb] at h; dsimp only at h ⊢
            cases hsp : Nat.beq (Nat.mod cmd 2) 1 with
            | false =>
              rw [hsp] at h; dsimp only at h
              have h1 := congrArg Prod.fst h
              have h2 := congrArg Prod.snd h
              dsimp only at h1 h2
              rw [h1, h2]
            | true =>
              rw [hsp] at h; dsimp only at h
              cases hpar : (hP % 2 != 0) with
              | true => rw [hpar] at h; simp at h
              | false =>
                rw [hpar] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
                have hrecBranch : ∀ (r : List Nat),
                    (match verifyPanelTreeFast getTree getKS getHeight rp cBase nSegs fuel
                        (Int.sub mP (hP / 2)) (hP / 2) (l2lDeg8Both9 (shrinkLocalTo9 Lcur)).1 sn r with
                     | (false, _) => (false, [])
                     | (true, rest2) =>
                       verifyPanelTreeFast getTree getKS getHeight rp cBase nSegs fuel
                         (Int.add mP (hP / 2)) (hP / 2) (l2lDeg8Both9 (shrinkLocalTo9 Lcur)).2 sn rest2) = (true, rem) →
                    (match verifyPanelTreeFast getTree getKS getHeight rp cBase nSegs fuel
                        (Int.sub mP (hP / 2)) (hP / 2) (l2lDeg8Both9 (shrinkLocalTo9 Lcur)).1 sn (r ++ cmds2) with
                     | (false, _) => (false, [])
                     | (true, rest2) =>
                       verifyPanelTreeFast getTree getKS getHeight rp cBase nSegs fuel
                         (Int.add mP (hP / 2)) (hP / 2) (l2lDeg8Both9 (shrinkLocalTo9 Lcur)).2 sn rest2) = (true, rem ++ cmds2) := by
                  intro r hr
                  cases hL : verifyPanelTreeFast getTree getKS getHeight rp cBase nSegs fuel
                      (Int.sub mP (hP / 2)) (hP / 2) (l2lDeg8Both9 (shrinkLocalTo9 Lcur)).1 sn r with
                  | mk okL rest2 =>
                    cases okL with
                    | false => rw [hL] at hr; simp at hr
                    | true =>
                      rw [hL] at hr; dsimp only at hr
                      have hL' := verifyPanelTreeFast_suffix getTree getKS getHeight cBase nSegs fuel rp
                        (Int.sub mP (hP / 2)) (hP / 2) (l2lDeg8Both9 (shrinkLocalTo9 Lcur)).1 sn r rest2 cmds2 hL
                      rw [hL']; dsimp only
                      exact verifyPanelTreeFast_suffix getTree getKS getHeight cBase nSegs fuel rp
                        (Int.add mP (hP / 2)) (hP / 2) (l2lDeg8Both9 (shrinkLocalTo9 Lcur)).2 sn rest2 rem cmds2 hr
                cases rest with
                | nil =>
                  dsimp only at h
                  rw [verifyPanelTreeFast_nil] at h; simp at h
                | cons c1 rt1 =>
                  cases c1 with
                  | succ c1' =>
                    simp only [List.cons_append]
                    exact hrecBranch ((c1' + 1) :: rt1) h
                  | zero =>
                    cases rt1 with
                    | nil =>
                      cases fuel with
                      | zero => simp [verifyPanelTreeFast] at h
                      | succ fuel' =>
                        unfold verifyPanelTreeFast at h; dsimp only at h
                        cases hchk : checkLeafPanelAcc1Int getTree getKS getHeight rp cBase nSegs
                            (Int.sub mP (hP / 2)) (hP / 2) (l2lDeg8Both9 (shrinkLocalTo9 Lcur)).1 sn with
                        | false => rw [hchk] at h; simp at h
                        | true =>
                          rw [hchk] at h; simp at h
                    | cons c2 rt2 =>
                      cases c2 with
                      | succ c2' =>
                        simp only [List.cons_append]
                        exact hrecBranch (0 :: (c2' + 1) :: rt2) h
                      | zero =>
                        simp only [List.cons_append] at h ⊢
                        cases hmr : mergeNodeRunsNat getTree sn with
                        | mk okM runs =>
                          cases okM with
                          | false => rw [hmr] at h; simp at h
                          | true =>
                            rw [hmr] at h; dsimp only at h ⊢
                            cases hL : checkLeafPanelAccRuns1Int getKS getHeight rp cBase nSegs
                                (Int.sub mP (hP / 2)) (hP / 2) (l2lDeg3Both9 (shrinkLocalTo9 Lcur)).1 runs with
                            | false => rw [hL] at h; simp at h
                            | true =>
                              rw [hL] at h; dsimp only at h ⊢
                              have h1 := congrArg Prod.fst h
                              have h2 := congrArg Prod.snd h
                              dsimp only at h1 h2
                              rw [h1, h2]

def checkSplitStepBool (getTree : Nat → TreeNode) (polys remPolys : List (List Int × Iv))
    (mP hP mL mR hHalf : Int) (L LL LR : LocalPoly) (active stillNear : List Nat) (cmd : Nat) : Bool :=
  match Nat.beq cmd 0, Nat.beq (Nat.mod cmd 2) 1, (hP % 2 != 0) with
  | false, true, false =>
    let q1 := Nat.div cmd 2
    let farMode := Nat.mod q1 8
    let mask := Nat.div q1 8
    match Nat.beq farMode 1 && Nat.beq L.length 15 with
    | false => false
    | true =>
      match absorbFarLoopMinSegs getTree mP hP 1 128 active L [] with
      | (L1, sn) =>
        match (match Nat.beq mask 0 with | true => (L1, polys) | false => absorbPolysMaskedFast mP hP polys mask L1 []) with
        | (Lcur, rp) =>
          let hh := hP / 2
          let lr := l2lShiftHalfBothFast Lcur
          decide (hHalf = hh) && decide (mL = Int.sub mP hh) && decide (mR = Int.add mP hh) &&
          decide (stillNear = sn) && decide (remPolys = rp) &&
          decide (LL = lr.1) && decide (LR = lr.2)
  | _, _, _ => false

theorem verifyPanelTreeFast_split (getTree : Nat → TreeNode) (getKS : Nat → Int × Iv)
    (getHeight : Nat → Iv) (polys remPolys : List (List Int × Iv)) (cBase : Iv) (nSegs fuel : Nat)
    (mP hP mL mR hHalf : Int) (L LL LR : LocalPoly) (active stillNear cmdsL cmdsR : List Nat) (cmd : Nat)
    (hstep : checkSplitStepBool getTree polys remPolys mP hP mL mR hHalf L LL LR active stillNear cmd = true)
    (hL : verifyPanelTreeFast getTree getKS getHeight remPolys cBase nSegs fuel mL hHalf LL stillNear cmdsL = (true, []))
    (hR : verifyPanelTreeFast getTree getKS getHeight remPolys cBase nSegs fuel mR hHalf LR stillNear cmdsR = (true, [])) :
    verifyPanelTreeFast getTree getKS getHeight polys cBase nSegs (fuel + 1) mP hP L active (cmd :: (cmdsL ++ cmdsR)) = (true, []) := by
  unfold checkSplitStepBool at hstep; dsimp only at hstep
  cases hcmd0 : Nat.beq cmd 0 with
  | true => rw [hcmd0] at hstep; simp at hstep
  | false =>
    cases hsp1 : Nat.beq (Nat.mod cmd 2) 1 with
    | false => rw [hcmd0, hsp1] at hstep; simp at hstep
    | true =>
      cases hpar : (hP % 2 != 0) with
      | true => rw [hcmd0, hsp1, hpar] at hstep; simp at hstep
      | false =>
        rw [hcmd0, hsp1, hpar] at hstep; dsimp only at hstep
        cases hleg : (Nat.beq (Nat.mod (Nat.div cmd 2) 8) 1 && Nat.beq L.length 15) with
        | false => rw [hleg] at hstep; simp at hstep
        | true =>
          rw [hleg] at hstep; dsimp only at hstep
          unfold verifyPanelTreeFast; dsimp only
          rw [hcmd0]; dsimp only
          rw [hleg]; dsimp only
          cases hab : absorbFarLoopMinSegs getTree mP hP 1 128 active L [] with
          | mk L1 sn =>
            rw [hab] at hstep; dsimp only at hstep ⊢
            cases hpb : (match Nat.beq (Nat.div (Nat.div cmd 2) 8) 0 with
              | true => (L1, polys)
              | false => absorbPolysMaskedFast mP hP polys (Nat.div (Nat.div cmd 2) 8) L1 []) with
            | mk Lcur rp =>
              rw [hpb] at hstep; dsimp only at hstep ⊢
              rw [hsp1]; dsimp only
              rw [hpar]; simp only [Bool.false_eq_true, ↓reduceIte]
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hstep
              obtain ⟨⟨⟨⟨⟨⟨hhEq, hmL⟩, hmR⟩, hsn⟩, hrp⟩, hLL⟩, hLR⟩ := hstep
              rw [← hmL, ← hmR, ← hhEq, ← hsn, ← hrp, ← hLL, ← hLR]
              have hL' := verifyPanelTreeFast_suffix getTree getKS getHeight cBase nSegs fuel remPolys mL hHalf LL stillNear cmdsL [] cmdsR hL
              rw [hL']; dsimp only
              exact hR

def checkSplitStepBool9 (getTree : Nat → TreeNode) (polys remPolys : List (List Int × Iv))
    (mP hP mL mR hHalf : Int) (L LL LR : LocalPoly) (active stillNear : List Nat) (cmd : Nat) : Bool :=
  match Nat.beq cmd 0, Nat.beq (Nat.mod cmd 2) 1, (hP % 2 != 0) with
  | false, true, false =>
    let q1 := Nat.div cmd 2
    let farMode := Nat.mod q1 8
    let mask := Nat.div q1 8
    match Nat.beq farMode 1 && Nat.beq L.length 15 with
    | true => false
    | false =>
      match (match Nat.beq farMode 0 with
             | true => (L, active)
             | false => absorbFarLoop1Int getTree mP hP (farModeToMinSegs farMode) 128 active L []) with
      | (L1, sn) =>
        match (match Nat.beq mask 0 with | true => (L1, polys) | false => absorbPolysMasked1Int mP hP polys mask L1 []) with
        | (Lcur, rp) =>
          let hh := hP / 2
          let lr := l2lDeg8Both9 (shrinkLocalTo9 Lcur)
          decide (hHalf = hh) && decide (mL = Int.sub mP hh) && decide (mR = Int.add mP hh) &&
          decide (stillNear = sn) && decide (remPolys = rp) &&
          decide (LL = lr.1) && decide (LR = lr.2)
  | _, _, _ => false

theorem verifyPanelTreeFast_split9 (getTree : Nat → TreeNode) (getKS : Nat → Int × Iv)
    (getHeight : Nat → Iv) (polys remPolys : List (List Int × Iv)) (cBase : Iv) (nSegs fuel : Nat)
    (mP hP mL mR hHalf : Int) (L LL LR : LocalPoly) (active stillNear cmdsL cmdsR : List Nat) (cmd : Nat)
    (hstep : checkSplitStepBool9 getTree polys remPolys mP hP mL mR hHalf L LL LR active stillNear cmd = true)
    (hnot00 : (match cmdsL ++ cmdsR with | 0 :: 0 :: _ => false | _ => true) = true)
    (hL : verifyPanelTreeFast getTree getKS getHeight remPolys cBase nSegs fuel mL hHalf LL stillNear cmdsL = (true, []))
    (hR : verifyPanelTreeFast getTree getKS getHeight remPolys cBase nSegs fuel mR hHalf LR stillNear cmdsR = (true, [])) :
    verifyPanelTreeFast getTree getKS getHeight polys cBase nSegs (fuel + 1) mP hP L active (cmd :: (cmdsL ++ cmdsR)) = (true, []) := by
  unfold checkSplitStepBool9 at hstep; dsimp only at hstep
  cases hcmd0 : Nat.beq cmd 0 with
  | true => rw [hcmd0] at hstep; simp at hstep
  | false =>
    cases hsp1 : Nat.beq (Nat.mod cmd 2) 1 with
    | false => rw [hcmd0, hsp1] at hstep; simp at hstep
    | true =>
      cases hpar : (hP % 2 != 0) with
      | true => rw [hcmd0, hsp1, hpar] at hstep; simp at hstep
      | false =>
        rw [hcmd0, hsp1, hpar] at hstep; dsimp only at hstep
        cases hleg : (Nat.beq (Nat.mod (Nat.div cmd 2) 8) 1 && Nat.beq L.length 15) with
        | true => rw [hleg] at hstep; simp at hstep
        | false =>
          rw [hleg] at hstep; dsimp only at hstep
          unfold verifyPanelTreeFast; dsimp only
          rw [hcmd0]; dsimp only
          rw [hleg]; dsimp only
          cases hab : (match Nat.beq (Nat.mod (Nat.div cmd 2) 8) 0 with
            | true => (L, active)
            | false => absorbFarLoop1Int getTree mP hP (farModeToMinSegs (Nat.mod (Nat.div cmd 2) 8)) 128 active L []) with
          | mk L1 sn =>
            rw [hab] at hstep; dsimp only at hstep ⊢
            cases hpb : (match Nat.beq (Nat.div (Nat.div cmd 2) 8) 0 with
              | true => (L1, polys)
              | false => absorbPolysMasked1Int mP hP polys (Nat.div (Nat.div cmd 2) 8) L1 []) with
            | mk Lcur rp =>
              rw [hpb] at hstep; dsimp only at hstep ⊢
              rw [hsp1]; dsimp only
              rw [hpar]; simp only [Bool.false_eq_true, ↓reduceIte]
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hstep
              obtain ⟨⟨⟨⟨⟨⟨hhEq, hmL⟩, hmR⟩, hsn⟩, hrp⟩, hLL⟩, hLR⟩ := hstep
              rw [← hmL, ← hmR, ← hhEq, ← hsn, ← hrp, ← hLL, ← hLR]
              have hmain : (match verifyPanelTreeFast getTree getKS getHeight remPolys cBase nSegs fuel mL hHalf LL stillNear (cmdsL ++ cmdsR) with
                  | (false, _) => (false, [])
                  | (true, rest2) => verifyPanelTreeFast getTree getKS getHeight remPolys cBase nSegs fuel mR hHalf LR stillNear rest2) = (true, []) := by
                have hL' := verifyPanelTreeFast_suffix getTree getKS getHeight cBase nSegs fuel remPolys mL hHalf LL stillNear cmdsL [] cmdsR hL
                rw [hL']; dsimp only; exact hR
              cases hcc : cmdsL ++ cmdsR with
              | nil => rw [hcc] at hmain; exact hmain
              | cons c1 rt1 =>
                cases c1 with
                | succ _ => rw [hcc] at hmain; exact hmain
                | zero =>
                  cases rt1 with
                  | nil => rw [hcc] at hmain; exact hmain
                  | cons c2 rt2 =>
                    cases c2 with
                    | succ _ => rw [hcc] at hmain; exact hmain
                    | zero => rw [hcc] at hnot00; cases hnot00

theorem evalEnergyDiagFast_split (getTree : Nat → TreeNode) (getKnot : Nat → Int)
    (getHeight getSlope : Nat → Iv) (fuel idA idL idR : Nat) (loL loR loLR : Int)
    (hstep : (let tA := getTree idA; let ndA := tA.1
              (!Nat.beq ndA.2.1 (Nat.add ndA.1 1)) && Nat.beq tA.2.1 idL && Nat.beq tA.2.2 idR) = true)
    (hL : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope fuel idL; r.1 = true ∧ loL ≤ r.2.1)
    (hR : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope fuel idR; r.1 = true ∧ loR ≤ r.2.1)
    (hLR : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope fuel idL idR; r.1 = true ∧ loLR ≤ r.2.1) :
    let r := evalEnergyDiagFast getTree getKnot getHeight getSlope (fuel + 1) idA
    r.1 = true ∧ Int.add (Int.add loL loR) loLR ≤ r.2.1 := by
  dsimp only at hstep hL hR hLR ⊢
  have h12 := (Bool.and_eq_true _ _).mp hstep
  have hR_eq : (getTree idA).2.2 = idR := Nat.eq_of_beq_eq_true h12.2
  have h01 := (Bool.and_eq_true _ _).mp h12.1
  have hL_eq : (getTree idA).2.1 = idL := Nat.eq_of_beq_eq_true h01.2
  have hnotL : Nat.beq (getTree idA).1.2.1 (Nat.add (getTree idA).1.1 1) = false := by
    cases hb : Nat.beq (getTree idA).1.2.1 (Nat.add (getTree idA).1.1 1) with
    | false => rfl
    | true => have h0 := h01.1; rw [hb] at h0; cases h0
  unfold evalEnergyDiagFast; dsimp only
  rw [hnotL]; dsimp only
  rw [hL_eq, hR_eq]
  cases hrL : evalEnergyDiagFast getTree getKnot getHeight getSlope fuel idL with
  | mk okL vL =>
    rw [hrL] at hL; dsimp only at hL; rw [hL.1]; dsimp only
    cases hrR : evalEnergyDiagFast getTree getKnot getHeight getSlope fuel idR with
    | mk okR vR =>
      rw [hrR] at hR; dsimp only at hR; rw [hR.1]; dsimp only
      cases hrLR : evalEnergyOffdiagFast getTree getKnot getHeight getSlope fuel idL idR with
      | mk okLR vLR =>
        rw [hrLR] at hLR; dsimp only at hLR; rw [hLR.1]; dsimp only
        refine ⟨rfl, ?_⟩
        change loL + loR + loLR ≤ (vL.1 + vR.1) + vLR.1
        have h1 := hL.2; have h2 := hR.2; have h3 := hLR.2
        omega

theorem evalEnergyOffdiagFast_splitA (getTree : Nat → TreeNode) (getKnot : Nat → Int)
    (getHeight getSlope : Nat → Iv) (fuel idA idB idAL idAR : Nat) (lo1 lo2 : Int)
    (hstep : (let tA := getTree idA; let ndA := tA.1; let tB := getTree idB; let ndB := tB.1
              (match evalM2LEnergyFast ndA ndB with | none => true | some _ => false) &&
              (!Nat.beq ndA.2.1 (Nat.add ndA.1 1)) &&
              (Nat.beq ndB.2.1 (Nat.add ndB.1 1) || intGeFast ndA.2.2.2.1 ndB.2.2.2.1) &&
              Nat.beq tA.2.1 idAL && Nat.beq tA.2.2 idAR) = true)
    (h1 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope fuel idAL idB; r.1 = true ∧ lo1 ≤ r.2.1)
    (h2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope fuel idAR idB; r.1 = true ∧ lo2 ≤ r.2.1) :
    let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope (fuel + 1) idA idB
    r.1 = true ∧ Int.add lo1 lo2 ≤ r.2.1 := by
  dsimp only at hstep h1 h2 ⊢
  have h1234 := (Bool.and_eq_true _ _).mp hstep
  have hAR : (getTree idA).2.2 = idAR := Nat.eq_of_beq_eq_true h1234.2
  have h123 := (Bool.and_eq_true _ _).mp h1234.1
  have hAL : (getTree idA).2.1 = idAL := Nat.eq_of_beq_eq_true h123.2
  have h12 := (Bool.and_eq_true _ _).mp h123.1
  have hdir := h12.2
  have h01 := (Bool.and_eq_true _ _).mp h12.1
  have hnotA : Nat.beq (getTree idA).1.2.1 (Nat.add (getTree idA).1.1 1) = false := by
    cases hb : Nat.beq (getTree idA).1.2.1 (Nat.add (getTree idA).1.1 1) with
    | false => rfl | true => have hx := h01.2; rw [hb] at hx; cases hx
  have hm2l : evalM2LEnergyFast (getTree idA).1 (getTree idB).1 = none := by
    cases hm : evalM2LEnergyFast (getTree idA).1 (getTree idB).1 with
    | none => rfl | some _ => have hx := h01.1; rw [hm] at hx; cases hx
  unfold evalEnergyOffdiagFast; dsimp only
  rw [hm2l]; dsimp only; rw [hnotA]
  cases hB : Nat.beq (getTree idB).1.2.1 (Nat.add (getTree idB).1.1 1) with
  | true =>
    dsimp only; rw [hAL, hAR]
    cases hr1 : evalEnergyOffdiagFast getTree getKnot getHeight getSlope fuel idAL idB with
    | mk ok1 v1 =>
      rw [hr1] at h1; dsimp only at h1; rw [h1.1]; dsimp only
      cases hr2 : evalEnergyOffdiagFast getTree getKnot getHeight getSlope fuel idAR idB with
      | mk ok2 v2 =>
        rw [hr2] at h2; dsimp only at h2; rw [h2.1]; dsimp only
        refine ⟨rfl, ?_⟩; change lo1 + lo2 ≤ v1.1 + v2.1; have ha := h1.2; have hb := h2.2; omega
  | false =>
    rw [hB] at hdir; simp only [Bool.false_or] at hdir
    dsimp only; rw [hdir]; dsimp only; rw [hAL, hAR]
    cases hr1 : evalEnergyOffdiagFast getTree getKnot getHeight getSlope fuel idAL idB with
    | mk ok1 v1 =>
      rw [hr1] at h1; dsimp only at h1; rw [h1.1]; dsimp only
      cases hr2 : evalEnergyOffdiagFast getTree getKnot getHeight getSlope fuel idAR idB with
      | mk ok2 v2 =>
        rw [hr2] at h2; dsimp only at h2; rw [h2.1]; dsimp only
        refine ⟨rfl, ?_⟩; change lo1 + lo2 ≤ v1.1 + v2.1; have ha := h1.2; have hb := h2.2; omega

theorem evalEnergyOffdiagFast_splitB (getTree : Nat → TreeNode) (getKnot : Nat → Int)
    (getHeight getSlope : Nat → Iv) (fuel idA idB idBL idBR : Nat) (lo1 lo2 : Int)
    (hstep : (let tA := getTree idA; let ndA := tA.1; let tB := getTree idB; let ndB := tB.1
              (match evalM2LEnergyFast ndA ndB with | none => true | some _ => false) &&
              (!Nat.beq ndB.2.1 (Nat.add ndB.1 1)) &&
              (Nat.beq ndA.2.1 (Nat.add ndA.1 1) || !intGeFast ndA.2.2.2.1 ndB.2.2.2.1) &&
              Nat.beq tB.2.1 idBL && Nat.beq tB.2.2 idBR) = true)
    (h1 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope fuel idA idBL; r.1 = true ∧ lo1 ≤ r.2.1)
    (h2 : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope fuel idA idBR; r.1 = true ∧ lo2 ≤ r.2.1) :
    let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope (fuel + 1) idA idB
    r.1 = true ∧ Int.add lo1 lo2 ≤ r.2.1 := by
  dsimp only at hstep h1 h2 ⊢
  have h1234 := (Bool.and_eq_true _ _).mp hstep
  have hBR : (getTree idB).2.2 = idBR := Nat.eq_of_beq_eq_true h1234.2
  have h123 := (Bool.and_eq_true _ _).mp h1234.1
  have hBL : (getTree idB).2.1 = idBL := Nat.eq_of_beq_eq_true h123.2
  have h12 := (Bool.and_eq_true _ _).mp h123.1
  have hdir := h12.2
  have h01 := (Bool.and_eq_true _ _).mp h12.1
  have hnotB : Nat.beq (getTree idB).1.2.1 (Nat.add (getTree idB).1.1 1) = false := by
    cases hb : Nat.beq (getTree idB).1.2.1 (Nat.add (getTree idB).1.1 1) with
    | false => rfl | true => have hx := h01.2; rw [hb] at hx; cases hx
  have hm2l : evalM2LEnergyFast (getTree idA).1 (getTree idB).1 = none := by
    cases hm : evalM2LEnergyFast (getTree idA).1 (getTree idB).1 with
    | none => rfl | some _ => have hx := h01.1; rw [hm] at hx; cases hx
  unfold evalEnergyOffdiagFast; dsimp only
  rw [hm2l]; dsimp only; rw [hnotB]
  cases hA : Nat.beq (getTree idA).1.2.1 (Nat.add (getTree idA).1.1 1) with
  | true =>
    dsimp only; rw [hBL, hBR]
    cases hr1 : evalEnergyOffdiagFast getTree getKnot getHeight getSlope fuel idA idBL with
    | mk ok1 v1 =>
      rw [hr1] at h1; dsimp only at h1; rw [h1.1]; dsimp only
      cases hr2 : evalEnergyOffdiagFast getTree getKnot getHeight getSlope fuel idA idBR with
      | mk ok2 v2 =>
        rw [hr2] at h2; dsimp only at h2; rw [h2.1]; dsimp only
        refine ⟨rfl, ?_⟩; change lo1 + lo2 ≤ v1.1 + v2.1; have ha := h1.2; have hb := h2.2; omega
  | false =>
    rw [hA] at hdir; simp only [Bool.false_or] at hdir
    have hgeF : intGeFast (getTree idA).1.2.2.2.1 (getTree idB).1.2.2.2.1 = false := by
      cases hg : intGeFast (getTree idA).1.2.2.2.1 (getTree idB).1.2.2.2.1 with
      | false => rfl | true => rw [hg] at hdir; cases hdir
    dsimp only; rw [hgeF]; dsimp only; rw [hBL, hBR]
    cases hr1 : evalEnergyOffdiagFast getTree getKnot getHeight getSlope fuel idA idBL with
    | mk ok1 v1 =>
      rw [hr1] at h1; dsimp only at h1; rw [h1.1]; dsimp only
      cases hr2 : evalEnergyOffdiagFast getTree getKnot getHeight getSlope fuel idA idBR with
      | mk ok2 v2 =>
        rw [hr2] at h2; dsimp only at h2; rw [h2.1]; dsimp only
        refine ⟨rfl, ?_⟩; change lo1 + lo2 ≤ v1.1 + v2.1; have ha := h1.2; have hb := h2.2; omega

end Trace86.Fmm

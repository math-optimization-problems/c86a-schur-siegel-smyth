module

public import Trace86.FmmTreeWalkFast


@[expose] public section

open AuxCore

namespace Trace86.Fmm

def localZero9 : LocalPoly :=
  [ivZero, ivZero, ivZero, ivZero, ivZero, ivZero, ivZero, ivZero, ivZero]

def localZero15 : LocalPoly :=
  [ivZero, ivZero, ivZero, ivZero, ivZero, ivZero, ivZero, ivZero, ivZero,
   ivZero, ivZero, ivZero, ivZero, ivZero, ivZero]

def localPolyNeg (L : LocalPoly) : LocalPoly :=
  L.map ivNeg

def poly3Neg (p : Poly3) : Poly3 :=
  (ivNeg p.1, ivNeg p.2.1, ivNeg p.2.2.1, ivNeg p.2.2.2)

def absorbFarUpper1Int (getTree : Nat → TreeNode) (mP hP : Int)
    (minSegs fuel : Nat) (active : List Nat) (L : LocalPoly) : LocalPoly × List Nat :=
  let z := match Nat.beq L.length 9 with | true => localZero9 | false => localZero15
  let ab := absorbFarLoop1Int getTree mP hP minSegs fuel active z []
  (listIvAdd L (localPolyNeg ab.1), ab.2)

def checkLeafUpperAccRuns1Int (getKS : Nat → Int × Iv)
    (getHeight : Nat → Iv) (polys : List (List Int × Iv))
    (nSegs : Nat) (mP hP : Int) (Lcur : LocalPoly) (runs : List (Nat × Nat)) : Bool :=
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
      let p0 : Poly3 := ((Int.sub l0.1 lTail, Int.add l0.2 lTail), l1, l2, l3)
      let hSq := Nat.mul hPN hPN
      let h3 := Nat.mul hSq hPN
      let h4 := Nat.mul hSq hSq
      match evalRunsLoopFact getKS getHeight mP hPN hSq h3 h4 nSegs runs hkAccZero hdAccZero with
      | (false, _, _) => false
      | (true, hkA, hdA) =>
        let pNear := poly3Add (hdAccToPoly3 hPN hSq h3 h4 hdA) (hkAccToPoly3 hPN hSq h3 h4 hkA)
        let pRuns := poly3Add p0 (poly3Neg pNear)
        let pAll := evalPolysLoop1Int mP hP polys pRuns
        intLeFast 1 (cubicMinLo pAll)

def checkLeafUpperAcc1Int (getTree : Nat → TreeNode) (getKS : Nat → Int × Iv)
    (getHeight : Nat → Iv) (polys : List (List Int × Iv))
    (nSegs : Nat) (mP hP : Int) (Lcur : LocalPoly) (stillNear : List Nat) : Bool :=
  match mergeNodeRunsNat getTree stillNear with
  | (false, _) => false
  | (true, runs) => checkLeafUpperAccRuns1Int getKS getHeight polys nSegs mP hP Lcur runs

def verifyUpperPanelTreeFast (getTree : Nat → TreeNode) (getKS : Nat → Int × Iv)
    (getHeight : Nat → Iv) (polys : List (List Int × Iv))
    (nSegs : Nat) :
    Nat → Int → Int → LocalPoly → List Nat → List Nat → Bool × List Nat
  | 0, _, _, _, _, _ => (false, [])
  | fuel + 1, mP, hP, L, active, cmds =>
    match cmds with
    | [] => (false, [])
    | cmd :: rest =>
      match Nat.beq cmd 0 with
      | true =>
        (checkLeafUpperAcc1Int getTree getKS getHeight polys nSegs mP hP L active, rest)
      | false =>
        let isSplit := Nat.mod cmd 2
        let q1 := Nat.div cmd 2
        let farMode := Nat.mod q1 8
        let mask := Nat.div q1 8
        match (match Nat.beq farMode 0 with
               | true => (L, active)
               | false => absorbFarUpper1Int getTree mP hP (farModeToMinSegs farMode) 128 active L) with
        | (L1, stillNear) =>
          match (match Nat.beq mask 0 with
                 | true => (L1, polys)
                 | false => absorbPolysMasked1Int mP hP polys mask L1 []) with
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
                  match checkLeafUpperAccRuns1Int getKS getHeight remPolys nSegs (Int.sub mP hHalf) hHalf lr.1 runs with
                  | false => (false, [])
                  | true =>
                    (checkLeafUpperAccRuns1Int getKS getHeight remPolys nSegs (Int.add mP hHalf) hHalf lr.2 runs, restTail)
              | _ =>
                let lr := l2lDeg8Both9 Ls
                match verifyUpperPanelTreeFast getTree getKS getHeight remPolys nSegs
                    fuel (Int.sub mP hHalf) hHalf lr.1 stillNear rest with
                | (false, _) => (false, [])
                | (true, rest2) =>
                  verifyUpperPanelTreeFast getTree getKS getHeight remPolys nSegs
                    fuel (Int.add mP hHalf) hHalf lr.2 stillNear rest2
            | false =>
              (checkLeafUpperAcc1Int getTree getKS getHeight remPolys nSegs mP hP Lcur stillNear, rest)

abbrev UpperPanelState := Int × Int × LocalPoly × List Nat × List (List Int × Iv)

def stepUpperPanelDir (getTree : Nat → TreeNode) (st : UpperPanelState) (goRight : Bool) : UpperPanelState :=
  let mP := st.1
  let hP := st.2.1
  let L := st.2.2.1
  let active := st.2.2.2.1
  let polys := st.2.2.2.2
  let ab := absorbFarUpper1Int getTree mP hP 1 128 active L
  let pb := match polys with
    | [] => (ab.1, [])
    | _ => absorbPolysMasked1Int mP hP polys (Nat.sub (Nat.pow 2 polys.length) 1) ab.1 []
  let hh := hP / 2
  let Ls := shrinkLocalTo9 pb.1
  let lr := l2lDeg8Both9 Ls
  match goRight with
  | true => (Int.add mP hh, hh, lr.2, ab.2, pb.2)
  | false => (Int.sub mP hh, hh, lr.1, ab.2, pb.2)

def followUpperPanelPath (getTree : Nat → TreeNode) : UpperPanelState → List Bool → UpperPanelState
  | st, [] => st
  | st, dir :: rest => followUpperPanelPath getTree (stepUpperPanelDir getTree st dir) rest

theorem verifyUpperPanelTreeFast_nil (getTree : Nat → TreeNode) (getKS : Nat → Int × Iv)
    (getHeight : Nat → Iv) (polys : List (List Int × Iv)) (nSegs fuel : Nat)
    (mP hP : Int) (L : LocalPoly) (active : List Nat) :
    verifyUpperPanelTreeFast getTree getKS getHeight polys nSegs fuel mP hP L active [] = (false, []) := by
  cases fuel <;> rfl

theorem verifyUpperPanelTreeFast_suffix (getTree : Nat → TreeNode) (getKS : Nat → Int × Iv)
    (getHeight : Nat → Iv) (nSegs : Nat) :
    ∀ (fuel : Nat) (polys : List (List Int × Iv)) (mP hP : Int) (L : LocalPoly)
      (active cmds rem cmds2 : List Nat),
      verifyUpperPanelTreeFast getTree getKS getHeight polys nSegs fuel mP hP L active cmds = (true, rem) →
      verifyUpperPanelTreeFast getTree getKS getHeight polys nSegs fuel mP hP L active (cmds ++ cmds2) = (true, rem ++ cmds2)
  | 0, _, _, _, _, _, _, _, _, h => by simp [verifyUpperPanelTreeFast] at h
  | fuel + 1, polys, mP, hP, L, active, cmds, rem, cmds2, h => by
    cases cmds with
    | nil => simp [verifyUpperPanelTreeFast] at h
    | cons cmd rest =>
      simp only [List.cons_append]
      unfold verifyUpperPanelTreeFast at h ⊢
      dsimp only at h ⊢
      cases hcmd0 : Nat.beq cmd 0 with
      | true =>
        rw [hcmd0] at h; dsimp only at h
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        dsimp only at h1 h2
        rw [h1, h2]
      | false =>
        rw [hcmd0] at h; dsimp only at h ⊢
        cases hab : (match Nat.beq (Nat.mod (Nat.div cmd 2) 8) 0 with
          | true => (L, active)
          | false => absorbFarUpper1Int getTree mP hP (farModeToMinSegs (Nat.mod (Nat.div cmd 2) 8)) 128 active L) with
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
                    (match verifyUpperPanelTreeFast getTree getKS getHeight rp nSegs fuel
                        (Int.sub mP (hP / 2)) (hP / 2) (l2lDeg8Both9 (shrinkLocalTo9 Lcur)).1 sn r with
                     | (false, _) => (false, [])
                     | (true, rest2) =>
                       verifyUpperPanelTreeFast getTree getKS getHeight rp nSegs fuel
                         (Int.add mP (hP / 2)) (hP / 2) (l2lDeg8Both9 (shrinkLocalTo9 Lcur)).2 sn rest2) = (true, rem) →
                    (match verifyUpperPanelTreeFast getTree getKS getHeight rp nSegs fuel
                        (Int.sub mP (hP / 2)) (hP / 2) (l2lDeg8Both9 (shrinkLocalTo9 Lcur)).1 sn (r ++ cmds2) with
                     | (false, _) => (false, [])
                     | (true, rest2) =>
                       verifyUpperPanelTreeFast getTree getKS getHeight rp nSegs fuel
                         (Int.add mP (hP / 2)) (hP / 2) (l2lDeg8Both9 (shrinkLocalTo9 Lcur)).2 sn rest2) = (true, rem ++ cmds2) := by
                  intro r hr
                  cases hL : verifyUpperPanelTreeFast getTree getKS getHeight rp nSegs fuel
                      (Int.sub mP (hP / 2)) (hP / 2) (l2lDeg8Both9 (shrinkLocalTo9 Lcur)).1 sn r with
                  | mk okL rest2 =>
                    cases okL with
                    | false => rw [hL] at hr; simp at hr
                    | true =>
                      rw [hL] at hr; dsimp only at hr
                      have hL' := verifyUpperPanelTreeFast_suffix getTree getKS getHeight nSegs fuel rp
                        (Int.sub mP (hP / 2)) (hP / 2) (l2lDeg8Both9 (shrinkLocalTo9 Lcur)).1 sn r rest2 cmds2 hL
                      rw [hL']; dsimp only
                      exact verifyUpperPanelTreeFast_suffix getTree getKS getHeight nSegs fuel rp
                        (Int.add mP (hP / 2)) (hP / 2) (l2lDeg8Both9 (shrinkLocalTo9 Lcur)).2 sn rest2 rem cmds2 hr
                cases rest with
                | nil =>
                  dsimp only at h
                  rw [verifyUpperPanelTreeFast_nil] at h; simp at h
                | cons c1 rt1 =>
                  cases c1 with
                  | succ c1' =>
                    simp only [List.cons_append]
                    exact hrecBranch ((c1' + 1) :: rt1) h
                  | zero =>
                    cases rt1 with
                    | nil =>
                      cases fuel with
                      | zero => simp [verifyUpperPanelTreeFast] at h
                      | succ fuel' =>
                        simp only [verifyUpperPanelTreeFast] at h
                        cases hchk : checkLeafUpperAcc1Int getTree getKS getHeight rp nSegs
                            (Int.sub mP (hP / 2)) (hP / 2) (l2lDeg8Both9 (shrinkLocalTo9 Lcur)).1 sn with
                        | false => rw [hchk] at h; simp at h
                        | true => rw [hchk] at h; simp at h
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
                            cases hL : checkLeafUpperAccRuns1Int getKS getHeight rp nSegs
                                (Int.sub mP (hP / 2)) (hP / 2) (l2lDeg3Both9 (shrinkLocalTo9 Lcur)).1 runs with
                            | false => rw [hL] at h; simp at h
                            | true =>
                              rw [hL] at h; dsimp only at h ⊢
                              have h1 := congrArg Prod.fst h
                              have h2 := congrArg Prod.snd h
                              dsimp only at h1 h2
                              rw [h1, h2]

def checkUpperSplitStepBool9 (getTree : Nat → TreeNode) (polys remPolys : List (List Int × Iv))
    (mP hP mL mR hHalf : Int) (L LL LR : LocalPoly) (active stillNear : List Nat) (cmd : Nat) : Bool :=
  match Nat.beq cmd 0, Nat.beq (Nat.mod cmd 2) 1, (hP % 2 != 0) with
  | false, true, false =>
    let q1 := Nat.div cmd 2
    let farMode := Nat.mod q1 8
    let mask := Nat.div q1 8
    match (match Nat.beq farMode 0 with
           | true => (L, active)
           | false => absorbFarUpper1Int getTree mP hP (farModeToMinSegs farMode) 128 active L) with
    | (L1, sn) =>
      match (match Nat.beq mask 0 with
             | true => (L1, polys)
             | false => absorbPolysMasked1Int mP hP polys mask L1 []) with
      | (Lcur, rp) =>
        let hh := hP / 2
        match l2lDeg8Both9 (shrinkLocalTo9 Lcur) with
        | (lr1, lr2) =>
          decide (hHalf = hh) && decide (mL = Int.sub mP hh) && decide (mR = Int.add mP hh) &&
          decide (stillNear = sn) && decide (remPolys = rp) &&
          decide (LL = lr1) && decide (LR = lr2)
  | _, _, _ => false

theorem verifyUpperPanelTreeFast_split9 (getTree : Nat → TreeNode) (getKS : Nat → Int × Iv)
    (getHeight : Nat → Iv) (polys remPolys : List (List Int × Iv)) (nSegs fuel : Nat)
    (mP hP mL mR hHalf : Int) (L LL LR : LocalPoly) (active stillNear cmdsL cmdsR : List Nat) (cmd : Nat)
    (hstep : checkUpperSplitStepBool9 getTree polys remPolys mP hP mL mR hHalf L LL LR active stillNear cmd = true)
    (hnot00 : (match cmdsL ++ cmdsR with | 0 :: 0 :: _ => false | _ => true) = true)
    (hL : verifyUpperPanelTreeFast getTree getKS getHeight remPolys nSegs fuel mL hHalf LL stillNear cmdsL = (true, []))
    (hR : verifyUpperPanelTreeFast getTree getKS getHeight remPolys nSegs fuel mR hHalf LR stillNear cmdsR = (true, [])) :
    verifyUpperPanelTreeFast getTree getKS getHeight polys nSegs (fuel + 1) mP hP L active (cmd :: (cmdsL ++ cmdsR)) = (true, []) := by
  unfold checkUpperSplitStepBool9 at hstep; dsimp only at hstep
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
        unfold verifyUpperPanelTreeFast; dsimp only
        rw [hcmd0]; dsimp only
        cases hab : (match Nat.beq (Nat.mod (Nat.div cmd 2) 8) 0 with
          | true => (L, active)
          | false => absorbFarUpper1Int getTree mP hP (farModeToMinSegs (Nat.mod (Nat.div cmd 2) 8)) 128 active L) with
        | mk L1 sn =>
          rw [hab] at hstep; dsimp only at hstep ⊢
          cases hpb : (match Nat.beq (Nat.div (Nat.div cmd 2) 8) 0 with
            | true => (L1, polys)
            | false => absorbPolysMasked1Int mP hP polys (Nat.div (Nat.div cmd 2) 8) L1 []) with
          | mk Lcur rp =>
            rw [hpb] at hstep; dsimp only at hstep ⊢
            rw [hsp1]; dsimp only
            rw [hpar]; simp only [Bool.false_eq_true, ↓reduceIte]
            cases hlr : l2lDeg8Both9 (shrinkLocalTo9 Lcur) with
            | mk lr1 lr2 =>
              rw [hlr] at hstep; dsimp only at hstep ⊢
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hstep
              obtain ⟨⟨⟨⟨⟨⟨hhEq, hmL⟩, hmR⟩, hsn⟩, hrp⟩, hLL⟩, hLR⟩ := hstep
              rw [← hmL, ← hmR, ← hhEq, ← hsn, ← hrp, ← hLL, ← hLR]
              have hmain : (match verifyUpperPanelTreeFast getTree getKS getHeight remPolys nSegs fuel mL hHalf LL stillNear (cmdsL ++ cmdsR) with
                  | (false, _) => (false, [])
                  | (true, rest2) => verifyUpperPanelTreeFast getTree getKS getHeight remPolys nSegs fuel mR hHalf LR stillNear rest2) = (true, []) := by
                have hL' := verifyUpperPanelTreeFast_suffix getTree getKS getHeight nSegs fuel remPolys mL hHalf LL stillNear cmdsL [] cmdsR hL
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

def stepUpperPanelBoth (getTree : Nat → TreeNode) (st : UpperPanelState) : UpperPanelState × UpperPanelState :=
  let mP := st.1
  let hP := st.2.1
  let L := st.2.2.1
  let active := st.2.2.2.1
  let polys := st.2.2.2.2
  match absorbFarUpper1Int getTree mP hP 1 128 active L with
  | (ab1, ab2) =>
    match (match polys with
           | [] => (ab1, [])
           | _ => absorbPolysMasked1Int mP hP polys (Nat.sub (Nat.pow 2 polys.length) 1) ab1 []) with
    | (pb1, pb2) =>
      let hh := hP / 2
      match l2lDeg8Both9 (shrinkLocalTo9 pb1) with
      | (lL, lR) =>
        ((Int.sub mP hh, hh, lL, ab2, pb2),
         (Int.add mP hh, hh, lR, ab2, pb2))

theorem stepUpperPanelBoth_eq (getTree : Nat → TreeNode) (st : UpperPanelState) :
    stepUpperPanelBoth getTree st = (stepUpperPanelDir getTree st false, stepUpperPanelDir getTree st true) := rfl

def eqUpperPanelState (a b : UpperPanelState) : Bool :=
  decide (a.1 = b.1) && decide (a.2.1 = b.2.1) && decide (a.2.2.1 = b.2.2.1) &&
  decide (a.2.2.2.1 = b.2.2.2.1) && decide (a.2.2.2.2 = b.2.2.2.2)

theorem eqUpperPanelState_eq {a b : UpperPanelState} (h : eqUpperPanelState a b = true) : a = b := by
  match a, b with
  | (a1, a2, a3, a4, a5), (b1, b2, b3, b4, b5) =>
    unfold eqUpperPanelState at h
    have h1234 := (Bool.and_eq_true _ _).mp h
    have h5 : a5 = b5 := of_decide_eq_true h1234.2
    have h123 := (Bool.and_eq_true _ _).mp h1234.1
    have h4 : a4 = b4 := of_decide_eq_true h123.2
    have h12 := (Bool.and_eq_true _ _).mp h123.1
    have h3 : a3 = b3 := of_decide_eq_true h12.2
    have h1_2 := (Bool.and_eq_true _ _).mp h12.1
    have h2 : a2 = b2 := of_decide_eq_true h1_2.2
    have h1 : a1 = b1 := of_decide_eq_true h1_2.1
    subst h1; subst h2; subst h3; subst h4; subst h5; rfl

def checkUpperTopSplit (getTree : Nat → TreeNode) (st stL stR : UpperPanelState) : Bool :=
  match stepUpperPanelBoth getTree st with
  | (rL, rR) => eqUpperPanelState rL stL && eqUpperPanelState rR stR

theorem checkUpperTopSplit_left {getTree : Nat → TreeNode} {st stL stR : UpperPanelState}
    (h : checkUpperTopSplit getTree st stL stR = true) :
    stepUpperPanelDir getTree st false = stL := by
  unfold checkUpperTopSplit at h
  rw [stepUpperPanelBoth_eq] at h
  exact eqUpperPanelState_eq ((Bool.and_eq_true _ _).mp h).1

theorem checkUpperTopSplit_right {getTree : Nat → TreeNode} {st stL stR : UpperPanelState}
    (h : checkUpperTopSplit getTree st stL stR = true) :
    stepUpperPanelDir getTree st true = stR := by
  unfold checkUpperTopSplit at h
  rw [stepUpperPanelBoth_eq] at h
  exact eqUpperPanelState_eq ((Bool.and_eq_true _ _).mp h).2

def checkUpperTopStep (getTree : Nat → TreeNode) (st : UpperPanelState) (goRight : Bool) (stC : UpperPanelState) : Bool :=
  eqUpperPanelState (stepUpperPanelDir getTree st goRight) stC

theorem checkUpperTopStep_eq {getTree : Nat → TreeNode} {st stC : UpperPanelState} {goRight : Bool}
    (h : checkUpperTopStep getTree st goRight stC = true) :
    stepUpperPanelDir getTree st goRight = stC :=
  eqUpperPanelState_eq h

theorem followUpperPanelPath_snoc (getTree : Nat → TreeNode) (st : UpperPanelState) (p : List Bool) (d : Bool) :
    followUpperPanelPath getTree st (p ++ [d]) = stepUpperPanelDir getTree (followUpperPanelPath getTree st p) d := by
  induction p generalizing st with
  | nil => rfl
  | cons b bs ih => exact ih (stepUpperPanelDir getTree st b)

end Trace86.Fmm

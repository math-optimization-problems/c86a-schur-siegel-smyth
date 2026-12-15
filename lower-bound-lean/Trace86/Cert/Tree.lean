module

public import Trace86.FmmTreeWalkFast
public import Trace86.FmmStrictEnergyRec
public import Trace86.FmmStrictPanel
public import Trace86.Cert.Data
public import Trace86.Cert.KSChunks
public import Trace86.Cert.TreeData00
public import Trace86.Cert.TreeData01
public import Trace86.Cert.TreeData02
public import Trace86.Cert.TreeData03
public import Trace86.Cert.TreeData04
public import Trace86.Cert.TreeData05
public import Trace86.Cert.TreeData06
public import Trace86.Cert.TreeData07

@[expose] public section

namespace Trace86.Cert

open Trace86.Fmm

def getIntTreeNode (i : Nat) : TreeNode :=
  match Nat.ble 4340 i with
  | true =>
    match Nat.ble 6510 i with
    | true =>
      match Nat.ble 7595 i with
      | true =>
        treeChunk07 i
      | false =>
        treeChunk06 i
    | false =>
      match Nat.ble 5425 i with
      | true =>
        treeChunk05 i
      | false =>
        treeChunk04 i
  | false =>
    match Nat.ble 2170 i with
    | true =>
      match Nat.ble 3255 i with
      | true =>
        treeChunk03 i
      | false =>
        treeChunk02 i
    | false =>
      match Nat.ble 1085 i with
      | true =>
        treeChunk01 i
      | false =>
        treeChunk00 i

def getTree (id : Nat) : TreeNode :=
  match Nat.ble N_INT id with
  | false => getIntTreeNode id
  | true =>
    let d := Nat.sub id N_INT
    let k := match Nat.ble N_SEGS d with | true => 0 | false => d
    let r0 := getDataRec k
    let r1 := getDataRec (Nat.add k 1)
    let a := Int.ofNat (Nat.mul r0.1 72057594037927936)
    let b := Int.ofNat (Nat.mul r1.1 72057594037927936)
    let h := (b - a) / 2
    let c := computeLeafMomentsFast a b (r0.2.2.1, Int.add r0.2.2.1 (Int.ofNat r0.2.2.2.1)) (r1.2.2.1, Int.add r1.2.2.1 (Int.ofNat r1.2.2.2.1))
    ((k, Nat.add k 1, Int.add a h, h, (c.2.2.headD ivZero).2, c.2.2), 0, 0)

def checkTreeRange : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, i =>
    let t := getTree i
    let nd := t.1
    match Nat.ble nd.2.2.1.natAbs (Nat.mul 8 S) &&
          checkInternalNodeFast getKnot nd (getTree t.2.1).1 (getTree t.2.2).1 with
    | true => checkTreeRange n (Nat.add i 1)
    | false => false

theorem checkTreeRange_append : ∀ (n1 n2 i0 : Nat),
    checkTreeRange n1 i0 = true → checkTreeRange n2 (i0 + n1) = true → checkTreeRange (n1 + n2) i0 = true := by
  intro n1; induction n1 with
  | zero => intro n2 i0 _ h2; rw [Nat.add_zero] at h2; rw [Nat.zero_add]; exact h2
  | succ n1 ih =>
    intro n2 i0 h1 h2; rw [Nat.succ_add]; unfold checkTreeRange at h1 ⊢; dsimp only at h1 ⊢
    cases hc : (Nat.ble (getTree i0).1.2.2.1.natAbs (Nat.mul 8 S) &&
        checkInternalNodeFast getKnot (getTree i0).1 (getTree (getTree i0).2.1).1 (getTree (getTree i0).2.2).1) with
    | false => rw [hc] at h1; cases h1
    | true =>
      rw [hc] at h1; dsimp only at h1 ⊢
      have h2' : checkTreeRange n2 (Nat.add i0 1 + n1) = true := by
        rw [show Nat.add i0 1 + n1 = i0 + (n1 + 1) by change (i0 + 1) + n1 = i0 + (n1 + 1); omega]; exact h2
      exact ih n2 (Nat.add i0 1) h1 h2'


def checkTreeRangeStrict : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, i =>
    let tr := getTree i
    let nd := tr.1
    match Nat.ble nd.2.2.1.natAbs (Nat.mul 8 S) &&
          checkInternalNodeStrict getKnot nd (getTree tr.2.1).1 (getTree tr.2.2).1 with
    | true => checkTreeRangeStrict n (Nat.add i 1)
    | false => false

theorem checkTreeRangeStrict_eq : ∀ n i, checkTreeRangeStrict n i = checkTreeRange n i
  | 0, _ => rfl
  | n + 1, i => by
    unfold checkTreeRangeStrict checkTreeRange
    cases getTree i with | mk nd ch =>
    cases ch with | mk lc rc =>
    dsimp only
    rw [checkInternalNodeStrict_eq]
    cases Nat.ble nd.2.2.1.natAbs (Nat.mul 8 S) &&
          checkInternalNodeFast getKnot nd (getTree lc).1 (getTree rc).1 with
    | true => exact checkTreeRangeStrict_eq n (Nat.add i 1)
    | false => rfl

theorem checkTreeRangeStrict_ok {n i : Nat} (h : checkTreeRangeStrict n i = true) :
    checkTreeRange n i = true := by
  rwa [← checkTreeRangeStrict_eq]

def getHeightStrict (k : Nat) : Iv :=
  match getDataRec k with
  | (_, _, h0l, h0w, _, _) => (h0l, Int.add h0l (Int.ofNat h0w))

theorem getHeightStrict_eq : getHeightStrict = getHeight := by
  funext k; unfold getHeightStrict getHeight; cases getDataRec k; rfl

def getKSStrict (k : Nat) : Int × Iv :=
  match getDataRec k with
  | (kn, _, _, _, sl, sw) => (Int.mul (Int.ofNat kn) SHIFT_D_MUL, (sl, Int.add sl (Int.ofNat sw)))

theorem getKSStrict_eq : getKSStrict = getKS := by
  funext k; unfold getKSStrict getKS; cases getDataRec k; rfl

theorem panelTreeCert_ok {polys : List (List Int × Iv)} {cBase : Iv} {fuel : Nat}
    {mP hP : Int} {L : LocalPoly} {active cmds : List Nat}
    (h : verifyPanelTreeChunked getTree getKSStrict getKSChunk getHeightStrict polys cBase N_SEGS fuel mP hP L active cmds = (true, [])) :
    verifyPanelTreeFast getTree getKS getHeight polys cBase N_SEGS fuel mP hP L active cmds = (true, []) := by
  rw [getKSStrict_eq, getHeightStrict_eq] at h
  exact panelTreeChunked_ok getKSChunk_ok (Nat.le_refl 8679) h

theorem energyDiagCert_ok {fuel idA : Nat} {C : Int}
    (h : checkEnergyRes (evalEnergyDiagRecStrict getTree getDataRec SHIFT_D_MUL fuel idA) C = true) :
    let r := evalEnergyDiagFast getTree getKnot getHeight getSlope fuel idA
    r.1 = true ∧ C ≤ r.2.1 := by
  have heq : evalEnergyDiagRecStrict getTree getDataRec SHIFT_D_MUL fuel idA =
      evalEnergyDiagFast getTree getKnot getHeight getSlope fuel idA :=
    evalEnergyDiagRecStrict_eq getTree getDataRec SHIFT_D_MUL fuel idA
  rw [heq] at h
  exact energy_of_check h

theorem energyOffdiagCert_ok {fuel idA idB : Nat} {C : Int}
    (h : checkEnergyRes (evalEnergyOffdiagRecStrict getTree getDataRec SHIFT_D_MUL fuel idA idB) C = true) :
    let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope fuel idA idB
    r.1 = true ∧ C ≤ r.2.1 := by
  have heq : evalEnergyOffdiagRecStrict getTree getDataRec SHIFT_D_MUL fuel idA idB =
      evalEnergyOffdiagFast getTree getKnot getHeight getSlope fuel idA idB :=
    evalEnergyOffdiagRecStrict_eq getTree getDataRec SHIFT_D_MUL fuel idA idB
  rw [heq] at h
  exact energy_of_check h

end Trace86.Cert

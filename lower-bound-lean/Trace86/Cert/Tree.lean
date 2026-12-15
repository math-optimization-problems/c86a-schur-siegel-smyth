module

public import Trace86.FmmTreeWalkFast
public import Trace86.Cert.Data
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
    match getDataRec k, getDataRec (Nat.add k 1) with
    | (k0, _, h0l, h0w, _, _), (k1, _, h1l, h1w, _, _) =>
      let a := Int.ofNat (Nat.mul k0 72057594037927936)
      let b := Int.ofNat (Nat.mul k1 72057594037927936)
      (makeLeafNodeFast k a b (h0l, Int.add h0l (Int.ofNat h0w)) (h1l, Int.add h1l (Int.ofNat h1w)), 0, 0)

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

end Trace86.Cert

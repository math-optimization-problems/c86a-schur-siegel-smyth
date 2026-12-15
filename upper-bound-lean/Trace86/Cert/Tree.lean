module

public import Trace86.FmmTreeWalkFast
public import Trace86.Cert.Data
public import Trace86.Cert.TreeData00
public import Trace86.Cert.TreeData01
public import Trace86.Cert.TreeData02
public import Trace86.Cert.TreeData03

@[expose] public section

namespace Trace86.Cert

open Trace86.Fmm

def getIntTreeNode (i : Nat) : TreeNode :=
  match Nat.ble 1778 i with
  | true =>
      match Nat.ble 2667 i with
      | true =>
          treeChunk03 i
      | false =>
          treeChunk02 i
  | false =>
      match Nat.ble 889 i with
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
    let a := Int.mul (Int.ofNat r0.1) SHIFT_D_MUL
    let b := Int.mul (Int.ofNat r1.1) SHIFT_D_MUL
    let u := (r0.2.2.1, Int.add r0.2.2.1 (Int.ofNat r0.2.2.2.1))
    let v := (r1.2.2.1, Int.add r1.2.2.1 (Int.ofNat r1.2.2.2.1))
    (makeLeafNodeFast k a b u v, 0, 0)

def checkTreeRange : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, i =>
    let t := getTree i
    match Nat.ble t.1.2.2.1.natAbs (Nat.mul 8 S) &&
          checkInternalNodeFast getKnot t.1 (getTree t.2.1).1 (getTree t.2.2).1 with
    | true => checkTreeRange n (Nat.add i 1)
    | false => false

end Trace86.Cert

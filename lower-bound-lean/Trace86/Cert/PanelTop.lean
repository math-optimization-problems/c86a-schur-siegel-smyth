module

public import Trace86.Cert.Panel00
public import Trace86.Cert.Panel01
public import Trace86.Cert.Panel02
public import Trace86.Cert.Panel03
public import Trace86.Cert.Panel04
public import Trace86.Cert.Panel05
public import Trace86.Cert.Panel06
public import Trace86.Cert.Panel07
public import Trace86.Cert.Panel08
public import Trace86.Cert.Panel09
public import Trace86.Cert.Panel10
public import Trace86.Cert.Panel11
public import Trace86.Cert.Panel12
public import Trace86.Cert.Panel13
public import Trace86.Cert.Panel14
public import Trace86.Cert.Panel15
public import Trace86.Cert.Panel16
public import Trace86.Cert.Panel17
public import Trace86.Cert.Panel18
public import Trace86.Cert.Panel19
public import Trace86.Cert.Panel20
public import Trace86.Cert.Panel21
public import Trace86.Cert.Panel22
public import Trace86.Cert.Panel23
public import Trace86.Cert.Panel24
public import Trace86.Cert.Panel25
public import Trace86.Cert.Panel26
public import Trace86.Cert.Panel27
public import Trace86.Cert.Panel28
public import Trace86.Cert.Panel29
public import Trace86.Cert.Panel30
public import Trace86.Cert.Panel31
public import Trace86.Cert.Panel32
public import Trace86.Cert.Panel33
public import Trace86.Cert.Panel34
public import Trace86.Cert.Panel35
public import Trace86.Cert.Panel36
public import Trace86.Cert.Panel37
public import Trace86.Cert.Panel38
public import Trace86.Cert.Panel39
public import Trace86.Cert.Panel40
public import Trace86.Cert.Panel41
public import Trace86.Cert.Panel42
public import Trace86.Cert.Panel43
public import Trace86.Cert.Panel44
public import Trace86.Cert.Panel45
public import Trace86.Cert.Panel46
public import Trace86.Cert.Panel47
public import Trace86.Cert.Panel48
public import Trace86.Cert.Panel49
public import Trace86.Cert.Panel50
public import Trace86.Cert.Panel51
public import Trace86.Cert.Panel52
public import Trace86.Cert.Panel53
public import Trace86.Cert.Panel54
public import Trace86.Cert.Panel55
public import Trace86.Cert.Panel56
public import Trace86.Cert.Panel57
public import Trace86.Cert.Panel58
public import Trace86.Cert.Panel59
public import Trace86.Cert.Panel60
public import Trace86.Cert.Panel61
public import Trace86.Cert.Panel62
public import Trace86.Cert.Panel63

@[expose] public section

namespace Trace86.Cert

open Trace86.Fmm

abbrev PanelState := Int × Int × LocalPoly × List Nat × List (List Int × Iv)

def stepPanelDir (getTree : Nat → TreeNode) (st : PanelState) (goRight : Bool) : PanelState :=
  let mP := st.1
  let hP := st.2.1
  let L := st.2.2.1
  let active := st.2.2.2.1
  let polys := st.2.2.2.2
  let ab := absorbFarLoopFast getTree mP hP 128 active L []
  let pb := match polys with | [] => (ab.1, []) | _ => absorbPolysLoop mP hP polys ab.1 []
  let hh := hP / 2
  match goRight with
  | true => (Int.add mP hh, hh, l2lShiftHalfFast pb.1 1, ab.2, pb.2)
  | false => (Int.sub mP hh, hh, l2lShiftHalfFast pb.1 (-1), ab.2, pb.2)

def stepPanelBoth (getTree : Nat → TreeNode) (st : PanelState) : PanelState × PanelState :=
  let mP := st.1
  let hP := st.2.1
  let L := st.2.2.1
  let active := st.2.2.2.1
  let polys := st.2.2.2.2
  let ab := absorbFarLoopFast getTree mP hP 128 active L []
  let pb := match polys with | [] => (ab.1, []) | _ => absorbPolysLoop mP hP polys ab.1 []
  let hh := hP / 2
  let lr := l2lShiftHalfBothFast pb.1
  ((Int.sub mP hh, hh, lr.1, ab.2, pb.2),
   (Int.add mP hh, hh, lr.2, ab.2, pb.2))

def followPanelPath (getTree : Nat → TreeNode) (st : PanelState) : List Bool → PanelState
  | [] => st
  | d :: ds => followPanelPath getTree (stepPanelDir getTree st d) ds

def rootPanelState : PanelState :=
  (4 * SI, 4 * SI, localPolyZero, [0], certPolys)

def panelShardState (i : Nat) : PanelState :=
  match Nat.ble 32 i with
  | true =>
    match Nat.ble 48 i with
    | true =>
      match Nat.ble 56 i with
      | true =>
        match Nat.ble 60 i with
        | true =>
          match Nat.ble 62 i with
          | true =>
            match Nat.ble 63 i with
            | true =>
              (panel63_mP, panel63_hP, panel63_L, panel63_active, panel63_polys)
            | false =>
              (panel62_mP, panel62_hP, panel62_L, panel62_active, panel62_polys)
          | false =>
            match Nat.ble 61 i with
            | true =>
              (panel61_mP, panel61_hP, panel61_L, panel61_active, panel61_polys)
            | false =>
              (panel60_mP, panel60_hP, panel60_L, panel60_active, panel60_polys)
        | false =>
          match Nat.ble 58 i with
          | true =>
            match Nat.ble 59 i with
            | true =>
              (panel59_mP, panel59_hP, panel59_L, panel59_active, panel59_polys)
            | false =>
              (panel58_mP, panel58_hP, panel58_L, panel58_active, panel58_polys)
          | false =>
            match Nat.ble 57 i with
            | true =>
              (panel57_mP, panel57_hP, panel57_L, panel57_active, panel57_polys)
            | false =>
              (panel56_mP, panel56_hP, panel56_L, panel56_active, panel56_polys)
      | false =>
        match Nat.ble 52 i with
        | true =>
          match Nat.ble 54 i with
          | true =>
            match Nat.ble 55 i with
            | true =>
              (panel55_mP, panel55_hP, panel55_L, panel55_active, panel55_polys)
            | false =>
              (panel54_mP, panel54_hP, panel54_L, panel54_active, panel54_polys)
          | false =>
            match Nat.ble 53 i with
            | true =>
              (panel53_mP, panel53_hP, panel53_L, panel53_active, panel53_polys)
            | false =>
              (panel52_mP, panel52_hP, panel52_L, panel52_active, panel52_polys)
        | false =>
          match Nat.ble 50 i with
          | true =>
            match Nat.ble 51 i with
            | true =>
              (panel51_mP, panel51_hP, panel51_L, panel51_active, panel51_polys)
            | false =>
              (panel50_mP, panel50_hP, panel50_L, panel50_active, panel50_polys)
          | false =>
            match Nat.ble 49 i with
            | true =>
              (panel49_mP, panel49_hP, panel49_L, panel49_active, panel49_polys)
            | false =>
              (panel48_mP, panel48_hP, panel48_L, panel48_active, panel48_polys)
    | false =>
      match Nat.ble 40 i with
      | true =>
        match Nat.ble 44 i with
        | true =>
          match Nat.ble 46 i with
          | true =>
            match Nat.ble 47 i with
            | true =>
              (panel47_mP, panel47_hP, panel47_L, panel47_active, panel47_polys)
            | false =>
              (panel46_mP, panel46_hP, panel46_L, panel46_active, panel46_polys)
          | false =>
            match Nat.ble 45 i with
            | true =>
              (panel45_mP, panel45_hP, panel45_L, panel45_active, panel45_polys)
            | false =>
              (panel44_mP, panel44_hP, panel44_L, panel44_active, panel44_polys)
        | false =>
          match Nat.ble 42 i with
          | true =>
            match Nat.ble 43 i with
            | true =>
              (panel43_mP, panel43_hP, panel43_L, panel43_active, panel43_polys)
            | false =>
              (panel42_mP, panel42_hP, panel42_L, panel42_active, panel42_polys)
          | false =>
            match Nat.ble 41 i with
            | true =>
              (panel41_mP, panel41_hP, panel41_L, panel41_active, panel41_polys)
            | false =>
              (panel40_mP, panel40_hP, panel40_L, panel40_active, panel40_polys)
      | false =>
        match Nat.ble 36 i with
        | true =>
          match Nat.ble 38 i with
          | true =>
            match Nat.ble 39 i with
            | true =>
              (panel39_mP, panel39_hP, panel39_L, panel39_active, panel39_polys)
            | false =>
              (panel38_mP, panel38_hP, panel38_L, panel38_active, panel38_polys)
          | false =>
            match Nat.ble 37 i with
            | true =>
              (panel37_mP, panel37_hP, panel37_L, panel37_active, panel37_polys)
            | false =>
              (panel36_mP, panel36_hP, panel36_L, panel36_active, panel36_polys)
        | false =>
          match Nat.ble 34 i with
          | true =>
            match Nat.ble 35 i with
            | true =>
              (panel35_mP, panel35_hP, panel35_L, panel35_active, panel35_polys)
            | false =>
              (panel34_mP, panel34_hP, panel34_L, panel34_active, panel34_polys)
          | false =>
            match Nat.ble 33 i with
            | true =>
              (panel33_mP, panel33_hP, panel33_L, panel33_active, panel33_polys)
            | false =>
              (panel32_mP, panel32_hP, panel32_L, panel32_active, panel32_polys)
  | false =>
    match Nat.ble 16 i with
    | true =>
      match Nat.ble 24 i with
      | true =>
        match Nat.ble 28 i with
        | true =>
          match Nat.ble 30 i with
          | true =>
            match Nat.ble 31 i with
            | true =>
              (panel31_mP, panel31_hP, panel31_L, panel31_active, panel31_polys)
            | false =>
              (panel30_mP, panel30_hP, panel30_L, panel30_active, panel30_polys)
          | false =>
            match Nat.ble 29 i with
            | true =>
              (panel29_mP, panel29_hP, panel29_L, panel29_active, panel29_polys)
            | false =>
              (panel28_mP, panel28_hP, panel28_L, panel28_active, panel28_polys)
        | false =>
          match Nat.ble 26 i with
          | true =>
            match Nat.ble 27 i with
            | true =>
              (panel27_mP, panel27_hP, panel27_L, panel27_active, panel27_polys)
            | false =>
              (panel26_mP, panel26_hP, panel26_L, panel26_active, panel26_polys)
          | false =>
            match Nat.ble 25 i with
            | true =>
              (panel25_mP, panel25_hP, panel25_L, panel25_active, panel25_polys)
            | false =>
              (panel24_mP, panel24_hP, panel24_L, panel24_active, panel24_polys)
      | false =>
        match Nat.ble 20 i with
        | true =>
          match Nat.ble 22 i with
          | true =>
            match Nat.ble 23 i with
            | true =>
              (panel23_mP, panel23_hP, panel23_L, panel23_active, panel23_polys)
            | false =>
              (panel22_mP, panel22_hP, panel22_L, panel22_active, panel22_polys)
          | false =>
            match Nat.ble 21 i with
            | true =>
              (panel21_mP, panel21_hP, panel21_L, panel21_active, panel21_polys)
            | false =>
              (panel20_mP, panel20_hP, panel20_L, panel20_active, panel20_polys)
        | false =>
          match Nat.ble 18 i with
          | true =>
            match Nat.ble 19 i with
            | true =>
              (panel19_mP, panel19_hP, panel19_L, panel19_active, panel19_polys)
            | false =>
              (panel18_mP, panel18_hP, panel18_L, panel18_active, panel18_polys)
          | false =>
            match Nat.ble 17 i with
            | true =>
              (panel17_mP, panel17_hP, panel17_L, panel17_active, panel17_polys)
            | false =>
              (panel16_mP, panel16_hP, panel16_L, panel16_active, panel16_polys)
    | false =>
      match Nat.ble 8 i with
      | true =>
        match Nat.ble 12 i with
        | true =>
          match Nat.ble 14 i with
          | true =>
            match Nat.ble 15 i with
            | true =>
              (panel15_mP, panel15_hP, panel15_L, panel15_active, panel15_polys)
            | false =>
              (panel14_mP, panel14_hP, panel14_L, panel14_active, panel14_polys)
          | false =>
            match Nat.ble 13 i with
            | true =>
              (panel13_mP, panel13_hP, panel13_L, panel13_active, panel13_polys)
            | false =>
              (panel12_mP, panel12_hP, panel12_L, panel12_active, panel12_polys)
        | false =>
          match Nat.ble 10 i with
          | true =>
            match Nat.ble 11 i with
            | true =>
              (panel11_mP, panel11_hP, panel11_L, panel11_active, panel11_polys)
            | false =>
              (panel10_mP, panel10_hP, panel10_L, panel10_active, panel10_polys)
          | false =>
            match Nat.ble 9 i with
            | true =>
              (panel09_mP, panel09_hP, panel09_L, panel09_active, panel09_polys)
            | false =>
              (panel08_mP, panel08_hP, panel08_L, panel08_active, panel08_polys)
      | false =>
        match Nat.ble 4 i with
        | true =>
          match Nat.ble 6 i with
          | true =>
            match Nat.ble 7 i with
            | true =>
              (panel07_mP, panel07_hP, panel07_L, panel07_active, panel07_polys)
            | false =>
              (panel06_mP, panel06_hP, panel06_L, panel06_active, panel06_polys)
          | false =>
            match Nat.ble 5 i with
            | true =>
              (panel05_mP, panel05_hP, panel05_L, panel05_active, panel05_polys)
            | false =>
              (panel04_mP, panel04_hP, panel04_L, panel04_active, panel04_polys)
        | false =>
          match Nat.ble 2 i with
          | true =>
            match Nat.ble 3 i with
            | true =>
              (panel03_mP, panel03_hP, panel03_L, panel03_active, panel03_polys)
            | false =>
              (panel02_mP, panel02_hP, panel02_L, panel02_active, panel02_polys)
          | false =>
            match Nat.ble 1 i with
            | true =>
              (panel01_mP, panel01_hP, panel01_L, panel01_active, panel01_polys)
            | false =>
              (panel00_mP, panel00_hP, panel00_L, panel00_active, panel00_polys)

def panelShardCmds (i : Nat) : List Nat :=
  match Nat.ble 32 i with
  | true =>
    match Nat.ble 48 i with
    | true =>
      match Nat.ble 56 i with
      | true =>
        match Nat.ble 60 i with
        | true =>
          match Nat.ble 62 i with
          | true =>
            match Nat.ble 63 i with
            | true =>
              panel63_cmds
            | false =>
              panel62_cmds
          | false =>
            match Nat.ble 61 i with
            | true =>
              panel61_cmds
            | false =>
              panel60_cmds
        | false =>
          match Nat.ble 58 i with
          | true =>
            match Nat.ble 59 i with
            | true =>
              panel59_cmds
            | false =>
              panel58_cmds
          | false =>
            match Nat.ble 57 i with
            | true =>
              panel57_cmds
            | false =>
              panel56_cmds
      | false =>
        match Nat.ble 52 i with
        | true =>
          match Nat.ble 54 i with
          | true =>
            match Nat.ble 55 i with
            | true =>
              panel55_cmds
            | false =>
              panel54_cmds
          | false =>
            match Nat.ble 53 i with
            | true =>
              panel53_cmds
            | false =>
              panel52_cmds
        | false =>
          match Nat.ble 50 i with
          | true =>
            match Nat.ble 51 i with
            | true =>
              panel51_cmds
            | false =>
              panel50_cmds
          | false =>
            match Nat.ble 49 i with
            | true =>
              panel49_cmds
            | false =>
              panel48_cmds
    | false =>
      match Nat.ble 40 i with
      | true =>
        match Nat.ble 44 i with
        | true =>
          match Nat.ble 46 i with
          | true =>
            match Nat.ble 47 i with
            | true =>
              panel47_cmds
            | false =>
              panel46_cmds
          | false =>
            match Nat.ble 45 i with
            | true =>
              panel45_cmds
            | false =>
              panel44_cmds
        | false =>
          match Nat.ble 42 i with
          | true =>
            match Nat.ble 43 i with
            | true =>
              panel43_cmds
            | false =>
              panel42_cmds
          | false =>
            match Nat.ble 41 i with
            | true =>
              panel41_cmds
            | false =>
              panel40_cmds
      | false =>
        match Nat.ble 36 i with
        | true =>
          match Nat.ble 38 i with
          | true =>
            match Nat.ble 39 i with
            | true =>
              panel39_cmds
            | false =>
              panel38_cmds
          | false =>
            match Nat.ble 37 i with
            | true =>
              panel37_cmds
            | false =>
              panel36_cmds
        | false =>
          match Nat.ble 34 i with
          | true =>
            match Nat.ble 35 i with
            | true =>
              panel35_cmds
            | false =>
              panel34_cmds
          | false =>
            match Nat.ble 33 i with
            | true =>
              panel33_cmds
            | false =>
              panel32_cmds
  | false =>
    match Nat.ble 16 i with
    | true =>
      match Nat.ble 24 i with
      | true =>
        match Nat.ble 28 i with
        | true =>
          match Nat.ble 30 i with
          | true =>
            match Nat.ble 31 i with
            | true =>
              panel31_cmds
            | false =>
              panel30_cmds
          | false =>
            match Nat.ble 29 i with
            | true =>
              panel29_cmds
            | false =>
              panel28_cmds
        | false =>
          match Nat.ble 26 i with
          | true =>
            match Nat.ble 27 i with
            | true =>
              panel27_cmds
            | false =>
              panel26_cmds
          | false =>
            match Nat.ble 25 i with
            | true =>
              panel25_cmds
            | false =>
              panel24_cmds
      | false =>
        match Nat.ble 20 i with
        | true =>
          match Nat.ble 22 i with
          | true =>
            match Nat.ble 23 i with
            | true =>
              panel23_cmds
            | false =>
              panel22_cmds
          | false =>
            match Nat.ble 21 i with
            | true =>
              panel21_cmds
            | false =>
              panel20_cmds
        | false =>
          match Nat.ble 18 i with
          | true =>
            match Nat.ble 19 i with
            | true =>
              panel19_cmds
            | false =>
              panel18_cmds
          | false =>
            match Nat.ble 17 i with
            | true =>
              panel17_cmds
            | false =>
              panel16_cmds
    | false =>
      match Nat.ble 8 i with
      | true =>
        match Nat.ble 12 i with
        | true =>
          match Nat.ble 14 i with
          | true =>
            match Nat.ble 15 i with
            | true =>
              panel15_cmds
            | false =>
              panel14_cmds
          | false =>
            match Nat.ble 13 i with
            | true =>
              panel13_cmds
            | false =>
              panel12_cmds
        | false =>
          match Nat.ble 10 i with
          | true =>
            match Nat.ble 11 i with
            | true =>
              panel11_cmds
            | false =>
              panel10_cmds
          | false =>
            match Nat.ble 9 i with
            | true =>
              panel09_cmds
            | false =>
              panel08_cmds
      | false =>
        match Nat.ble 4 i with
        | true =>
          match Nat.ble 6 i with
          | true =>
            match Nat.ble 7 i with
            | true =>
              panel07_cmds
            | false =>
              panel06_cmds
          | false =>
            match Nat.ble 5 i with
            | true =>
              panel05_cmds
            | false =>
              panel04_cmds
        | false =>
          match Nat.ble 2 i with
          | true =>
            match Nat.ble 3 i with
            | true =>
              panel03_cmds
            | false =>
              panel02_cmds
          | false =>
            match Nat.ble 1 i with
            | true =>
              panel01_cmds
            | false =>
              panel00_cmds

def panelShardPath (i : Nat) : List Bool :=
  match Nat.ble 32 i with
  | true =>
    match Nat.ble 48 i with
    | true =>
      match Nat.ble 56 i with
      | true =>
        match Nat.ble 60 i with
        | true =>
          match Nat.ble 62 i with
          | true =>
            match Nat.ble 63 i with
            | true =>
              [true, true]
            | false =>
              [true, false, true, true]
          | false =>
            match Nat.ble 61 i with
            | true =>
              [true, false, true, false]
            | false =>
              [true, false, false, true, true]
        | false =>
          match Nat.ble 58 i with
          | true =>
            match Nat.ble 59 i with
            | true =>
              [true, false, false, true, false, true]
            | false =>
              [true, false, false, true, false, false]
          | false =>
            match Nat.ble 57 i with
            | true =>
              [true, false, false, false, true, true]
            | false =>
              [true, false, false, false, true, false]
      | false =>
        match Nat.ble 52 i with
        | true =>
          match Nat.ble 54 i with
          | true =>
            match Nat.ble 55 i with
            | true =>
              [true, false, false, false, false, true]
            | false =>
              [true, false, false, false, false, false]
          | false =>
            match Nat.ble 53 i with
            | true =>
              [false, true, true, true, true, true]
            | false =>
              [false, true, true, true, true, false]
        | false =>
          match Nat.ble 50 i with
          | true =>
            match Nat.ble 51 i with
            | true =>
              [false, true, true, true, false, true]
            | false =>
              [false, true, true, true, false, false]
          | false =>
            match Nat.ble 49 i with
            | true =>
              [false, true, true, false, true]
            | false =>
              [false, true, true, false, false, true]
    | false =>
      match Nat.ble 40 i with
      | true =>
        match Nat.ble 44 i with
        | true =>
          match Nat.ble 46 i with
          | true =>
            match Nat.ble 47 i with
            | true =>
              [false, true, true, false, false, false]
            | false =>
              [false, true, false, true, true, true, true]
          | false =>
            match Nat.ble 45 i with
            | true =>
              [false, true, false, true, true, true, false]
            | false =>
              [false, true, false, true, true, false]
        | false =>
          match Nat.ble 42 i with
          | true =>
            match Nat.ble 43 i with
            | true =>
              [false, true, false, true, false]
            | false =>
              [false, true, false, false, true, true]
          | false =>
            match Nat.ble 41 i with
            | true =>
              [false, true, false, false, true, false, true]
            | false =>
              [false, true, false, false, true, false, false]
      | false =>
        match Nat.ble 36 i with
        | true =>
          match Nat.ble 38 i with
          | true =>
            match Nat.ble 39 i with
            | true =>
              [false, true, false, false, false, true, true]
            | false =>
              [false, true, false, false, false, true, false]
          | false =>
            match Nat.ble 37 i with
            | true =>
              [false, true, false, false, false, false]
            | false =>
              [false, false, true, true, true, true]
        | false =>
          match Nat.ble 34 i with
          | true =>
            match Nat.ble 35 i with
            | true =>
              [false, false, true, true, true, false, true]
            | false =>
              [false, false, true, true, true, false, false]
          | false =>
            match Nat.ble 33 i with
            | true =>
              [false, false, true, true, false, true, true]
            | false =>
              [false, false, true, true, false, true, false]
  | false =>
    match Nat.ble 16 i with
    | true =>
      match Nat.ble 24 i with
      | true =>
        match Nat.ble 28 i with
        | true =>
          match Nat.ble 30 i with
          | true =>
            match Nat.ble 31 i with
            | true =>
              [false, false, true, true, false, false]
            | false =>
              [false, false, true, false, true, true, true]
          | false =>
            match Nat.ble 29 i with
            | true =>
              [false, false, true, false, true, true, false, true]
            | false =>
              [false, false, true, false, true, true, false, false]
        | false =>
          match Nat.ble 26 i with
          | true =>
            match Nat.ble 27 i with
            | true =>
              [false, false, true, false, true, false, true]
            | false =>
              [false, false, true, false, true, false, false]
          | false =>
            match Nat.ble 25 i with
            | true =>
              [false, false, true, false, false]
            | false =>
              [false, false, false, true, true]
      | false =>
        match Nat.ble 20 i with
        | true =>
          match Nat.ble 22 i with
          | true =>
            match Nat.ble 23 i with
            | true =>
              [false, false, false, true, false, true, true]
            | false =>
              [false, false, false, true, false, true, false]
          | false =>
            match Nat.ble 21 i with
            | true =>
              [false, false, false, true, false, false, true, true]
            | false =>
              [false, false, false, true, false, false, true, false]
        | false =>
          match Nat.ble 18 i with
          | true =>
            match Nat.ble 19 i with
            | true =>
              [false, false, false, true, false, false, false, true]
            | false =>
              [false, false, false, true, false, false, false, false]
          | false =>
            match Nat.ble 17 i with
            | true =>
              [false, false, false, false, true, true, true, true, true]
            | false =>
              [false, false, false, false, true, true, true, true, false]
    | false =>
      match Nat.ble 8 i with
      | true =>
        match Nat.ble 12 i with
        | true =>
          match Nat.ble 14 i with
          | true =>
            match Nat.ble 15 i with
            | true =>
              [false, false, false, false, true, true, true, false]
            | false =>
              [false, false, false, false, true, true, false]
          | false =>
            match Nat.ble 13 i with
            | true =>
              [false, false, false, false, true, false, true]
            | false =>
              [false, false, false, false, true, false, false, true]
        | false =>
          match Nat.ble 10 i with
          | true =>
            match Nat.ble 11 i with
            | true =>
              [false, false, false, false, true, false, false, false]
            | false =>
              [false, false, false, false, false, true, true]
          | false =>
            match Nat.ble 9 i with
            | true =>
              [false, false, false, false, false, true, false, true, true]
            | false =>
              [false, false, false, false, false, true, false, true, false]
      | false =>
        match Nat.ble 4 i with
        | true =>
          match Nat.ble 6 i with
          | true =>
            match Nat.ble 7 i with
            | true =>
              [false, false, false, false, false, true, false, false, true]
            | false =>
              [false, false, false, false, false, true, false, false, false]
          | false =>
            match Nat.ble 5 i with
            | true =>
              [false, false, false, false, false, false, true, true, true]
            | false =>
              [false, false, false, false, false, false, true, true, false]
        | false =>
          match Nat.ble 2 i with
          | true =>
            match Nat.ble 3 i with
            | true =>
              [false, false, false, false, false, false, true, false, true, true]
            | false =>
              [false, false, false, false, false, false, true, false, true, false]
          | false =>
            match Nat.ble 1 i with
            | true =>
              [false, false, false, false, false, false, true, false, false]
            | false =>
              [false, false, false, false, false, false, false]

def eqPanelState (a b : PanelState) : Bool :=
  decide (a.1 = b.1) && decide (a.2.1 = b.2.1) &&
  decide (a.2.2.1 = b.2.2.1) && decide (a.2.2.2.1 = b.2.2.2.1) &&
  decide (a.2.2.2.2 = b.2.2.2.2)

theorem eqPanelState_eq {a b : PanelState} (h : eqPanelState a b = true) : a = b := by
  match a, b with
  | (a1, a2, a3, a4, a5), (b1, b2, b3, b4, b5) =>
    unfold eqPanelState at h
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

def checkTopSplit (st stL stR : PanelState) : Bool :=
  let r := stepPanelBoth getTree st
  eqPanelState r.1 stL && eqPanelState r.2 stR

theorem checkTopSplit_left {st stL stR : PanelState} (h : checkTopSplit st stL stR = true) :
    stepPanelDir getTree st false = stL := by
  unfold checkTopSplit stepPanelBoth at h
  dsimp only at h
  rw [l2lShiftHalfBothFast_eq] at h
  exact eqPanelState_eq ((Bool.and_eq_true _ _).mp h).1

theorem checkTopSplit_right {st stL stR : PanelState} (h : checkTopSplit st stL stR = true) :
    stepPanelDir getTree st true = stR := by
  unfold checkTopSplit stepPanelBoth at h
  dsimp only at h
  rw [l2lShiftHalfBothFast_eq] at h
  exact eqPanelState_eq ((Bool.and_eq_true _ _).mp h).2

theorem followPanelPath_snoc (getTree : Nat → TreeNode) (st : PanelState) (p : List Bool) (d : Bool) :
    followPanelPath getTree st (p ++ [d]) = stepPanelDir getTree (followPanelPath getTree st p) d := by
  induction p generalizing st with
  | nil => rfl
  | cons b bs ih => exact ih (stepPanelDir getTree st b)

private def topNode_1 : PanelState := (2535301200456458802993406410752, 2535301200456458802993406410752, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [0], certPolys)
private def topNode_2 : PanelState := (7605903601369376408980219232256, 2535301200456458802993406410752, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], [0], certPolys)
private theorem topSplit_0 : checkTopSplit rootPanelState topNode_1 topNode_2 = true := by decide +kernel
private theorem topDesc_1 : followPanelPath getTree rootPanelState [false] = topNode_1 := checkTopSplit_left topSplit_0
private theorem topDesc_2 : followPanelPath getTree rootPanelState [true] = topNode_2 := checkTopSplit_right topSplit_0
private def topAct_1 : List Nat := [1, 4339]
private def topNode_3 : PanelState := (1267650600228229401496703205376, 1267650600228229401496703205376, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], topAct_1, certPolys)
private def topNode_4 : PanelState := (3802951800684688204490109616128, 1267650600228229401496703205376, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], topAct_1, certPolys)
private theorem topSplit_1 : checkTopSplit topNode_1 topNode_3 topNode_4 = true := by decide +kernel
private theorem topDesc_3 : followPanelPath getTree rootPanelState [false, false] = topNode_3 := by
  rw [show ([false, false] : List Bool) = [false] ++ [false] from rfl, followPanelPath_snoc, topDesc_1]
  exact checkTopSplit_left topSplit_1
private theorem topDesc_4 : followPanelPath getTree rootPanelState [false, true] = topNode_4 := by
  rw [show ([false, true] : List Bool) = [false] ++ [true] from rfl, followPanelPath_snoc, topDesc_1]
  exact checkTopSplit_right topSplit_1
private def topAct_2 : List Nat := [1, 4340, 6510, 7594]
private def topNode_5 : PanelState := (633825300114114700748351602688, 633825300114114700748351602688, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], topAct_2, certPolys)
private def topNode_6 : PanelState := (1901475900342344102245054808064, 633825300114114700748351602688, [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], topAct_2, certPolys)
private theorem topSplit_2 : checkTopSplit topNode_3 topNode_5 topNode_6 = true := by decide +kernel
private theorem topDesc_5 : followPanelPath getTree rootPanelState [false, false, false] = topNode_5 := by
  rw [show ([false, false, false] : List Bool) = [false, false] ++ [false] from rfl, followPanelPath_snoc, topDesc_3]
  exact checkTopSplit_left topSplit_2
private theorem topDesc_6 : followPanelPath getTree rootPanelState [false, false, true] = topNode_6 := by
  rw [show ([false, false, true] : List Bool) = [false, false] ++ [true] from rfl, followPanelPath_snoc, topDesc_3]
  exact checkTopSplit_right topSplit_2
private def topAct_3 : List Nat := [2, 2171, 3255, 4341, 5425, 6511]
private def topNode_7 : PanelState := (316912650057057350374175801344, 316912650057057350374175801344, [((-310239872796103908587231285159), (-310239872794771069712174191945)), (13513446224170422466808516243, 13513446224170422466808516608), (419951236847659603637892758, 419951236847659603637893226), (17603849340730999305624279, 17603849340730999305625645), (839424155322415775860282, 839424155322415775863285), (43144400627298573383187, 43144400627298573388192), (2332562805359668745063, 2332562805359668751498), (130878803425092716478, 130878803425092722913), (7562129659826238812, 7562129659826243817), (445567386761642208, 445567386761645211), (27379423932914343, 27379423932915708), (1525823514697956, 1525823514698411), (128270386049163, 128270386049268), (2351001441278, 2351001441293), (861078157597, 861078157598)], topAct_3, certPolys)
private def topNode_8 : PanelState := (950737950171172051122527404032, 316912650057057350374175801344, [((-281377364966079089194702642428), (-281377364964746250319645549214)), (15435325905386769392677228179, 15435325905386769392677228544), (549835802553716907268146294, 549835802553716907268146762), (26507968271346004002575175, 26507968271346004002576541), (1458184535745060358655291, 1458184535745060358658294), (86695635696494041006207, 86695635696494041011212), (5434562258018264651544, 5434562258018264657979), (354262526045833112782, 354262526045833119217), (23802943402994799905, 23802943402994804910), (1636652485676794728, 1636652485676797731), (113981042243010056, 113981042243011421), (7845284824484124, 7845284824484579), (502828872888076, 502828872888181), (26461189854008, 26461189854023), (861078157597, 861078157598)], topAct_3, certPolys)
private theorem topSplit_3 : checkTopSplit topNode_5 topNode_7 topNode_8 = true := by decide +kernel
private theorem topDesc_7 : followPanelPath getTree rootPanelState [false, false, false, false] = topNode_7 := by
  rw [show ([false, false, false, false] : List Bool) = [false, false, false] ++ [false] from rfl, followPanelPath_snoc, topDesc_5]
  exact checkTopSplit_left topSplit_3
private theorem topDesc_8 : followPanelPath getTree rootPanelState [false, false, false, true] = topNode_8 := by
  rw [show ([false, false, false, true] : List Bool) = [false, false, false] ++ [true] from rfl, followPanelPath_snoc, topDesc_5]
  exact checkTopSplit_right topSplit_3
private def topAct_4 : List Nat := [2, 2171, 3256, 3797]
private def topPol_4 : List (List Int × Iv) := [([1, 0], (638172328005558954177968280086, 638172328005558954177968280087)), ([1, (-1)], (555222430078767166593462305990, 555222430078767166593462305991)), ([1, (-3), 1], (198199249360738603299822257730, 198199249360738603299822257731)), ([1, (-5), 6, (-1)], (73719312872157432581111881388, 73719312872157432581111881389)), ([1, (-7), 13, (-7), 1], (21926669494086219405746481569, 21926669494086219405746481570)), ([1, (-7), 14, (-8), 1], (22316800329448476937991410888, 22316800329448476937991410889)), ([1, (-9), 28, (-35), 15, (-1)], (2940611692929046979113398650, 2940611692929046979113398651)), ([1, (-9), 26, (-29), 11, (-1)], (837607675599386960859795713, 837607675599386960859795714)), ([1, (-9), 27, (-32), 13, (-1)], (492773656114941080269022323, 492773656114941080269022324)), ([1, (-9), 27, (-31), 12, (-1)], (3277055886590845774096796393, 3277055886590845774096796394)), ([1, (-18), 134, (-538), 1273, (-1822), 1560, (-766), 200, (-24), 1], (524116738569220911463865148, 524116738569220911463865149)), ([1, (-18), 135, (-549), 1320, (-1920), 1662, (-813), 206, (-24), 1], (501598855877185004205685546, 501598855877185004205685547)), ([1, (-18), 134, (-537), 1265, (-1798), 1526, (-743), 194, (-24), 1], (497727625911942383294946225, 497727625911942383294946226)), ([357, (-19)], (126765060022822940149, 126765060022822940150)), ([5, (-21), 27, (-11), 1], (126765060022822, 126765060022823)), ([1, (-6), 8, (-1)], (126765060022822, 126765060022823))]
private def topNode_9 : PanelState := (158456325028528675187087900672, 158456325028528675187087900672, [((-711910319488471820475052298838), (-711910319469907249189709041630)), (33813453025587556176230628524, 33813453025587556176230632680), (920389540443397397804596650, 920389540443397397804603852), (36703228447601752225411686, 36703228447601752225421085), (1759849672450829074870568, 1759849672450829074880205), (94133217549759852768976, 94133217549759852777942), (5406656956582407208172, 5406656956582407216339), (326266032992207230936, 326266032992207237918), (20446149492196891486, 20446149492196896610), (1305571332000452749, 1305571332000455768), (89966757013317289, 89966757013318655), (4908437291551287, 4908437291551742), (568797354879052, 568797354879157), (4262002676453, 4262002676468), (4036903572238, 4036903572239)], topAct_4, topPol_4)
private def topNode_10 : PanelState := (475368975085586025561263702016, 158456325028528675187087900672, [((-640276665794847974995484463970), (-640276665776283403710141206762)), (38000504496453772251606014282, 38000504496453772251606018438), (1191936679953911014209294343, 1191936679953911014209301545), (55640444420797156341881074, 55640444420797156341890473), (3146593767386327852378544, 3146593767386327852388181), (199145183714544535721366, 199145183714544535730332), (13554224720214144428310, 13554224720214144436477), (970348398243265905104, 970348398243265912086), (72075848895675820903, 72075848895675826027), (5493223522065964683, 5493223522065967702), (422521388852247636, 422521388852249002), (31644781846063983, 31644781846064438), (2149042324761839, 2149042324761944), (117295302699131, 117295302699146), (4036903572238, 4036903572239)], topAct_4, topPol_4)
private theorem topSplit_4 : checkTopSplit topNode_7 topNode_9 topNode_10 = true := by decide +kernel
private theorem topDesc_9 : followPanelPath getTree rootPanelState [false, false, false, false, false] = topNode_9 := by
  rw [show ([false, false, false, false, false] : List Bool) = [false, false, false, false] ++ [false] from rfl, followPanelPath_snoc, topDesc_7]
  exact checkTopSplit_left topSplit_4
private theorem topDesc_10 : followPanelPath getTree rootPanelState [false, false, false, false, true] = topNode_10 := by
  rw [show ([false, false, false, false, true] : List Bool) = [false, false, false, false] ++ [true] from rfl, followPanelPath_snoc, topDesc_7]
  exact checkTopSplit_right topSplit_4
private def topAct_5 : List Nat := [3, 1087, 1628, 2172, 2714, 2984]
private def topPol_5 : List (List Int × Iv) := [([1, 0], (638172328005558954177968280086, 638172328005558954177968280087)), ([1, (-3), 1], (198199249360738603299822257730, 198199249360738603299822257731)), ([1, (-5), 6, (-1)], (73719312872157432581111881388, 73719312872157432581111881389)), ([1, (-7), 13, (-7), 1], (21926669494086219405746481569, 21926669494086219405746481570)), ([1, (-7), 14, (-8), 1], (22316800329448476937991410888, 22316800329448476937991410889)), ([1, (-9), 28, (-35), 15, (-1)], (2940611692929046979113398650, 2940611692929046979113398651)), ([1, (-9), 26, (-29), 11, (-1)], (837607675599386960859795713, 837607675599386960859795714)), ([1, (-9), 27, (-32), 13, (-1)], (492773656114941080269022323, 492773656114941080269022324)), ([1, (-9), 27, (-31), 12, (-1)], (3277055886590845774096796393, 3277055886590845774096796394)), ([1, (-18), 134, (-538), 1273, (-1822), 1560, (-766), 200, (-24), 1], (524116738569220911463865148, 524116738569220911463865149)), ([1, (-18), 135, (-549), 1320, (-1920), 1662, (-813), 206, (-24), 1], (501598855877185004205685546, 501598855877185004205685547)), ([1, (-18), 134, (-537), 1265, (-1798), 1526, (-743), 194, (-24), 1], (497727625911942383294946225, 497727625911942383294946226)), ([357, (-19)], (126765060022822940149, 126765060022822940150)), ([5, (-21), 27, (-11), 1], (126765060022822, 126765060022823)), ([1, (-6), 8, (-1)], (126765060022822, 126765060022823))]
private def topNode_11 : PanelState := (79228162514264337593543950336, 79228162514264337593543950336, [((-736329785325742395043925317976), (-736329785306061267631001484679)), (59967785007490433059622282573, 59967785007490433059622297234), (1601444906571085687469335594, 1601444906571085687469351763), (63706344281988433127110148, 63706344281988433127124305), (3003941787185271903597889, 3003941787185271903609441), (154990049317345390986546, 154990049317345390996345), (8441804503655984099723, 8441804503655984108407), (476364288907654090498, 476364288907654097814), (27631342444156402980, 27631342444156408269), (1592657740434941347, 1592657740434944421), (109595554427212215, 109595554427213592), (2705785894270320, 2705785894270776), (818217796344519, 818217796344624), (24258867460, 24258867475), (7560870532, 7560870533)], topAct_5, topPol_5)
private def topNode_12 : PanelState := (237684487542793012780631851008, 79228162514264337593543950336, [((-609425152919747476392675173547), (-609425152900066348979751340250)), (67248432919656073116121872093, 67248432919656073116121886754), (2070581177357244424896110057, 2070581177357244424896126226), (95614900625115896747083336, 95614900625115896747097493), (5232792208856705342806372, 5232792208856705342817924), (312942689667395461373262, 312942689667395461383061), (19732521573788943213915, 19732521573788943222599), (1288049661905260252522, 1288049661905260259838), (86080756112396990922, 86080756112396996211), (5820666948338788097, 5820666948338791171), (385308941527345307, 385308941527346684), (22372599028180536, 22372599028180992), (821600683772504, 821600683772609), (235963242370, 235963242385), (7560870532, 7560870533)], topAct_5, topPol_5)
private theorem topSplit_5 : checkTopSplit topNode_9 topNode_11 topNode_12 = true := by decide +kernel
private theorem topDesc_11 : followPanelPath getTree rootPanelState [false, false, false, false, false, false] = topNode_11 := by
  rw [show ([false, false, false, false, false, false] : List Bool) = [false, false, false, false, false] ++ [false] from rfl, followPanelPath_snoc, topDesc_9]
  exact checkTopSplit_left topSplit_5
private theorem topDesc_12 : followPanelPath getTree rootPanelState [false, false, false, false, false, true] = topNode_12 := by
  rw [show ([false, false, false, false, false, true] : List Bool) = [false, false, false, false, false] ++ [true] from rfl, followPanelPath_snoc, topDesc_9]
  exact checkTopSplit_right topSplit_5
private def topAct_6 : List Nat := [3, 1088, 1358, 1629, 2172]
private def topPol_6 : List (List Int × Iv) := [([1, 0], (638172328005558954177968280086, 638172328005558954177968280087)), ([1, (-3), 1], (198199249360738603299822257730, 198199249360738603299822257731)), ([1, (-5), 6, (-1)], (73719312872157432581111881388, 73719312872157432581111881389)), ([1, (-7), 13, (-7), 1], (21926669494086219405746481569, 21926669494086219405746481570)), ([1, (-7), 14, (-8), 1], (22316800329448476937991410888, 22316800329448476937991410889)), ([1, (-9), 28, (-35), 15, (-1)], (2940611692929046979113398650, 2940611692929046979113398651)), ([1, (-9), 26, (-29), 11, (-1)], (837607675599386960859795713, 837607675599386960859795714)), ([1, (-9), 27, (-32), 13, (-1)], (492773656114941080269022323, 492773656114941080269022324)), ([1, (-9), 27, (-31), 12, (-1)], (3277055886590845774096796393, 3277055886590845774096796394)), ([1, (-18), 134, (-538), 1273, (-1822), 1560, (-766), 200, (-24), 1], (524116738569220911463865148, 524116738569220911463865149)), ([1, (-18), 135, (-549), 1320, (-1920), 1662, (-813), 206, (-24), 1], (501598855877185004205685546, 501598855877185004205685547)), ([1, (-18), 134, (-537), 1265, (-1798), 1526, (-743), 194, (-24), 1], (497727625911942383294946225, 497727625911942383294946226)), ([357, (-19)], (126765060022822940149, 126765060022822940150)), ([5, (-21), 27, (-11), 1], (126765060022822, 126765060022823))]
private def topNode_13 : PanelState := (118842243771396506390315925504, 39614081257132168796771975168, [((-611637728613270200826852161217), (-611637728585495649290859441082)), (39687075338439691420495154036, 39687075338439691420495180888), (720291713155131117422557859, 720291713155131117422579269), (22621845224459074316596816, 22621845224459074316612714), (986049157471738353461464, 986049157471738353473736), (53583553762487188917832, 53583553762487188928055), (3353403727441599663130, 3353403727441599672074), (228806072651865601221, 228806072651865608667), (16460381780416154035, 16460381780416159370), (1223487541103020957, 1223487541103024041), (92417245503544440, 92417245503545818), (6911456239014276, 6911456239014732), (484631104886378, 484631104886483), (28443105884380, 28443105884395), (1072967047294, 1072967047295)], topAct_6, topPol_6)
private theorem topSplit_6 : checkTopSplit topNode_11 (panelShardState 0) topNode_13 = true := by decide +kernel
private theorem topLeaf_0 : followPanelPath getTree rootPanelState (panelShardPath 0) = (panelShardState 0) := by
  rw [show ((panelShardPath 0) : List Bool) = [false, false, false, false, false, false] ++ [false] from rfl, followPanelPath_snoc, topDesc_11]
  exact checkTopSplit_left topSplit_6
private theorem topDesc_13 : followPanelPath getTree rootPanelState [false, false, false, false, false, false, true] = topNode_13 := by
  rw [show ([false, false, false, false, false, false, true] : List Bool) = [false, false, false, false, false, false] ++ [true] from rfl, followPanelPath_snoc, topDesc_11]
  exact checkTopSplit_right topSplit_6
private def topAct_7 : List Nat := [4, 546, 816, 1088, 1359, 1493]
private def topPol_7 : List (List Int × Iv) := [([1, 0], (638172328005558954177968280086, 638172328005558954177968280087)), ([1, (-5), 6, (-1)], (73719312872157432581111881388, 73719312872157432581111881389)), ([1, (-7), 13, (-7), 1], (21926669494086219405746481569, 21926669494086219405746481570)), ([1, (-7), 14, (-8), 1], (22316800329448476937991410888, 22316800329448476937991410889)), ([1, (-9), 28, (-35), 15, (-1)], (2940611692929046979113398650, 2940611692929046979113398651)), ([1, (-9), 26, (-29), 11, (-1)], (837607675599386960859795713, 837607675599386960859795714)), ([1, (-9), 27, (-32), 13, (-1)], (492773656114941080269022323, 492773656114941080269022324)), ([1, (-9), 27, (-31), 12, (-1)], (3277055886590845774096796393, 3277055886590845774096796394)), ([1, (-18), 134, (-538), 1273, (-1822), 1560, (-766), 200, (-24), 1], (524116738569220911463865148, 524116738569220911463865149)), ([1, (-18), 135, (-549), 1320, (-1920), 1662, (-813), 206, (-24), 1], (501598855877185004205685546, 501598855877185004205685547)), ([1, (-18), 134, (-537), 1265, (-1798), 1526, (-743), 194, (-24), 1], (497727625911942383294946225, 497727625911942383294946226)), ([5, (-21), 27, (-11), 1], (126765060022822, 126765060022823))]
private def topNode_14 : PanelState := (99035203142830421991929937920, 19807040628566084398385987584, [((-482403586108784864732491747435), (-482403586077364347676764425779)), (35255657999975198805168053953, 35255657999975198805168090414), (529776589262841164718275211, 529776589262841164718298984), (14487404155055455632424167, 14487404155055455632440457), (513855829208213276321956, 513855829208213276333928), (20787374538141134659990, 20787374538141134669578), (910383051239678915351, 910383051239678923641), (41452194416247785428, 41452194416247792426), (2200812336208976068, 2200812336208981193), (43865873656483437, 43865873656486456), (17782765823792357, 17782765823793723), ((-1609490927854042), (-1609490927853587)), (162056761440132, 162056761440237), ((-2335564520958), (-2335564520943)), (138031406827, 138031406828)], topAct_7, topPol_7)
private def topNode_15 : PanelState := (138649284399962590788701913088, 19807040628566084398385987584, [((-409648313457466429048513531766), (-409648313426045911992786210110)), (37566915379005313309147116487, 37566915379005313309147152948), (630947208018818627471471819, 630947208018818627471495592), (19603022797317168956550631, 19603022797317168956566921), (790791786910425598314844, 790791786910425598326816), (36379964456382143021938, 36379964456382143031526), (1811814501807458250513, 1811814501807458258803), (95466522862783315348, 95466522862783322346), (5280598079057843893, 5280598079057849018), (312777072066553007, 312777072066556026), (22023889819031642, 22023889819033008), (1953122672855510, 1953122672855965), (151575515980629, 151575515980734), (1529314870212, 1529314870227), (138031406827, 138031406828)], topAct_7, topPol_7)
private theorem topSplit_7 : checkTopSplit topNode_13 topNode_14 topNode_15 = true := by decide +kernel
private theorem topDesc_14 : followPanelPath getTree rootPanelState [false, false, false, false, false, false, true, false] = topNode_14 := by
  rw [show ([false, false, false, false, false, false, true, false] : List Bool) = [false, false, false, false, false, false, true] ++ [false] from rfl, followPanelPath_snoc, topDesc_13]
  exact checkTopSplit_left topSplit_7
private theorem topDesc_15 : followPanelPath getTree rootPanelState [false, false, false, false, false, false, true, true] = topNode_15 := by
  rw [show ([false, false, false, false, false, false, true, true] : List Bool) = [false, false, false, false, false, false, true] ++ [true] from rfl, followPanelPath_snoc, topDesc_13]
  exact checkTopSplit_right topSplit_7
private def topAct_8 : List Nat := [7, 73, 140, 275, 547, 681, 817, 951]
private def topPol_8 : List (List Int × Iv) := [([1, 0], (638172328005558954177968280086, 638172328005558954177968280087)), ([1, (-9), 28, (-35), 15, (-1)], (2940611692929046979113398650, 2940611692929046979113398651)), ([1, (-9), 26, (-29), 11, (-1)], (837607675599386960859795713, 837607675599386960859795714)), ([1, (-9), 27, (-32), 13, (-1)], (492773656114941080269022323, 492773656114941080269022324)), ([1, (-9), 27, (-31), 12, (-1)], (3277055886590845774096796393, 3277055886590845774096796394)), ([1, (-18), 134, (-538), 1273, (-1822), 1560, (-766), 200, (-24), 1], (524116738569220911463865148, 524116738569220911463865149)), ([1, (-18), 135, (-549), 1320, (-1920), 1662, (-813), 206, (-24), 1], (501598855877185004205685546, 501598855877185004205685547)), ([1, (-18), 134, (-537), 1265, (-1798), 1526, (-743), 194, (-24), 1], (497727625911942383294946225, 497727625911942383294946226))]
private def topNode_16 : PanelState := (108938723457113464191122931712, 9903520314283042199192993792, [((-179415580069750686109320078469), (-179415580019107105776318361496)), (33142295182774817206946623212, 33142295182774817206946665522), (584425867079341074008150662, 584425867079341074008174582), (22120725168698351109421581, 22120725168698351109437228), (1135042318719976403519170, 1135042318719976403530648), (67913271364254423725560, 67913271364254423734922), (4460363967119991467716, 4460363967119991475939), (311976877599764341498, 311976877599764348484), (22694320919770385435, 22694320919770390559), (1629563085317638905, 1629563085317641924), (96185798288651200, 96185798288652566), (2198939984160130, 2198939984160585), (158218196662062, 158218196662167), (176350351465398, 176350351465413), (26912787422852, 26912787422853)], topAct_8, topPol_8)
private theorem topSplit_8 : checkTopSplit topNode_14 (panelShardState 1) topNode_16 = true := by decide +kernel
private theorem topLeaf_1 : followPanelPath getTree rootPanelState (panelShardPath 1) = (panelShardState 1) := by
  rw [show ((panelShardPath 1) : List Bool) = [false, false, false, false, false, false, true, false] ++ [false] from rfl, followPanelPath_snoc, topDesc_14]
  exact checkTopSplit_left topSplit_8
private theorem topDesc_16 : followPanelPath getTree rootPanelState [false, false, false, false, false, false, true, false, true] = topNode_16 := by
  rw [show ([false, false, false, false, false, false, true, false, true] : List Bool) = [false, false, false, false, false, false, true, false] ++ [true] from rfl, followPanelPath_snoc, topDesc_14]
  exact checkTopSplit_right topSplit_8
private def topAct_9 : List Nat := [40, 74, 107, 140, 276, 410, 547, 682, 749, 818]
private def topPol_9 : List (List Int × Iv) := [([1, (-9), 28, (-35), 15, (-1)], (2940611692929046979113398650, 2940611692929046979113398651)), ([1, (-9), 27, (-32), 13, (-1)], (492773656114941080269022323, 492773656114941080269022324)), ([1, (-9), 27, (-31), 12, (-1)], (3277055886590845774096796393, 3277055886590845774096796394)), ([1, (-18), 134, (-538), 1273, (-1822), 1560, (-766), 200, (-24), 1], (524116738569220911463865148, 524116738569220911463865149)), ([1, (-18), 135, (-549), 1320, (-1920), 1662, (-813), 206, (-24), 1], (501598855877185004205685546, 501598855877185004205685547)), ([1, (-18), 134, (-537), 1265, (-1798), 1526, (-743), 194, (-24), 1], (497727625911942383294946225, 497727625911942383294946226))]
private theorem topSplit_9 : checkTopSplit topNode_16 (panelShardState 2) (panelShardState 3) = true := by decide +kernel
private theorem topLeaf_2 : followPanelPath getTree rootPanelState (panelShardPath 2) = (panelShardState 2) := by
  rw [show ((panelShardPath 2) : List Bool) = [false, false, false, false, false, false, true, false, true] ++ [false] from rfl, followPanelPath_snoc, topDesc_16]
  exact checkTopSplit_left topSplit_9
private theorem topLeaf_3 : followPanelPath getTree rootPanelState (panelShardPath 3) = (panelShardState 3) := by
  rw [show ((panelShardPath 3) : List Bool) = [false, false, false, false, false, false, true, false, true] ++ [true] from rfl, followPanelPath_snoc, topDesc_16]
  exact checkTopSplit_right topSplit_9
private def topAct_10 : List Nat := [7, 73, 140, 275, 547, 681, 817, 951, 1089]
private def topPol_10 : List (List Int × Iv) := [([1, (-7), 14, (-8), 1], (22316800329448476937991410888, 22316800329448476937991410889)), ([1, (-9), 28, (-35), 15, (-1)], (2940611692929046979113398650, 2940611692929046979113398651)), ([1, (-9), 26, (-29), 11, (-1)], (837607675599386960859795713, 837607675599386960859795714)), ([1, (-9), 27, (-32), 13, (-1)], (492773656114941080269022323, 492773656114941080269022324)), ([1, (-9), 27, (-31), 12, (-1)], (3277055886590845774096796393, 3277055886590845774096796394)), ([1, (-18), 134, (-538), 1273, (-1822), 1560, (-766), 200, (-24), 1], (524116738569220911463865148, 524116738569220911463865149)), ([1, (-18), 135, (-549), 1320, (-1920), 1662, (-813), 206, (-24), 1], (501598855877185004205685546, 501598855877185004205685547)), ([1, (-18), 134, (-537), 1265, (-1798), 1526, (-743), 194, (-24), 1], (497727625911942383294946225, 497727625911942383294946226)), ([5, (-21), 27, (-11), 1], (126765060022822, 126765060022823))]
private theorem topSplit_10 : checkTopSplit topNode_15 (panelShardState 4) (panelShardState 5) = true := by decide +kernel
private theorem topLeaf_4 : followPanelPath getTree rootPanelState (panelShardPath 4) = (panelShardState 4) := by
  rw [show ((panelShardPath 4) : List Bool) = [false, false, false, false, false, false, true, true] ++ [false] from rfl, followPanelPath_snoc, topDesc_15]
  exact checkTopSplit_left topSplit_10
private theorem topLeaf_5 : followPanelPath getTree rootPanelState (panelShardPath 5) = (panelShardState 5) := by
  rw [show ((panelShardPath 5) : List Bool) = [false, false, false, false, false, false, true, true] ++ [true] from rfl, followPanelPath_snoc, topDesc_15]
  exact checkTopSplit_right topSplit_10
private def topAct_11 : List Nat := [3, 1088, 1358, 1629, 1899, 2172]
private def topPol_11 : List (List Int × Iv) := [([1, 0], (638172328005558954177968280086, 638172328005558954177968280087)), ([1, (-3), 1], (198199249360738603299822257730, 198199249360738603299822257731)), ([1, (-5), 6, (-1)], (73719312872157432581111881388, 73719312872157432581111881389)), ([1, (-7), 13, (-7), 1], (21926669494086219405746481569, 21926669494086219405746481570)), ([1, (-7), 14, (-8), 1], (22316800329448476937991410888, 22316800329448476937991410889)), ([1, (-9), 28, (-35), 15, (-1)], (2940611692929046979113398650, 2940611692929046979113398651)), ([1, (-9), 26, (-29), 11, (-1)], (837607675599386960859795713, 837607675599386960859795714)), ([1, (-9), 27, (-32), 13, (-1)], (492773656114941080269022323, 492773656114941080269022324)), ([1, (-9), 27, (-31), 12, (-1)], (3277055886590845774096796393, 3277055886590845774096796394)), ([1, (-18), 134, (-538), 1273, (-1822), 1560, (-766), 200, (-24), 1], (524116738569220911463865148, 524116738569220911463865149)), ([1, (-18), 135, (-549), 1320, (-1920), 1662, (-813), 206, (-24), 1], (501598855877185004205685546, 501598855877185004205685547)), ([1, (-18), 134, (-537), 1265, (-1798), 1526, (-743), 194, (-24), 1], (497727625911942383294946225, 497727625911942383294946226)), ([5, (-21), 27, (-11), 1], (126765060022822, 126765060022823)), ([1, (-6), 8, (-1)], (126765060022822, 126765060022823))]
private def topNode_17 : PanelState := (198070406285660843983859875840, 39614081257132168796771975168, [((-582575909131598418641828626839), (-582575909110678715212582812351)), (38269118900196756521067889594, 38269118900196756521067916375), (649892327770416004725737370, 649892327770416004725758631), (17322530255656132509733925, 17322530255656132509749458), (578759136094412599699140, 578759136094412599710786), (22467991064036750205930, 22467991064036750215377), (975994648563286257640, 975994648563286265883), (46209122103430493424, 46209122103430500412), (2338603338701941453, 2338603338701946577), (123333114376327457, 123333114376330476), (6994912331470376, 6994912331471742), (350388936079746, 350388936080201), (27458088078986, 27458088079091), (684394173292, 684394173307), (125125783151, 125125783152)], topAct_11, topPol_11)
private theorem topSplit_11 : checkTopSplit topNode_12 topNode_17 (panelShardState 10) = true := by decide +kernel
private theorem topDesc_17 : followPanelPath getTree rootPanelState [false, false, false, false, false, true, false] = topNode_17 := by
  rw [show ([false, false, false, false, false, true, false] : List Bool) = [false, false, false, false, false, true] ++ [false] from rfl, followPanelPath_snoc, topDesc_12]
  exact checkTopSplit_left topSplit_11
private theorem topLeaf_10 : followPanelPath getTree rootPanelState (panelShardPath 10) = (panelShardState 10) := by
  rw [show ((panelShardPath 10) : List Bool) = [false, false, false, false, false, true] ++ [true] from rfl, followPanelPath_snoc, topDesc_12]
  exact checkTopSplit_right topSplit_11
private def topAct_12 : List Nat := [4, 546, 816, 1088, 1359, 1493]
private def topPol_12 : List (List Int × Iv) := [([1, 0], (638172328005558954177968280086, 638172328005558954177968280087)), ([1, (-5), 6, (-1)], (73719312872157432581111881388, 73719312872157432581111881389)), ([1, (-7), 13, (-7), 1], (21926669494086219405746481569, 21926669494086219405746481570)), ([1, (-7), 14, (-8), 1], (22316800329448476937991410888, 22316800329448476937991410889)), ([1, (-9), 28, (-35), 15, (-1)], (2940611692929046979113398650, 2940611692929046979113398651)), ([1, (-9), 26, (-29), 11, (-1)], (837607675599386960859795713, 837607675599386960859795714)), ([1, (-9), 27, (-32), 13, (-1)], (492773656114941080269022323, 492773656114941080269022324)), ([1, (-9), 27, (-31), 12, (-1)], (3277055886590845774096796393, 3277055886590845774096796394)), ([1, (-18), 134, (-538), 1273, (-1822), 1560, (-766), 200, (-24), 1], (524116738569220911463865148, 524116738569220911463865149)), ([1, (-18), 135, (-549), 1320, (-1920), 1662, (-813), 206, (-24), 1], (501598855877185004205685546, 501598855877185004205685547)), ([1, (-18), 134, (-537), 1265, (-1798), 1526, (-743), 194, (-24), 1], (497727625911942383294946225, 497727625911942383294946226)), ([5, (-21), 27, (-11), 1], (126765060022822, 126765060022823)), ([1, (-6), 8, (-1)], (126765060022822, 126765060022823))]
private def topNode_18 : PanelState := (178263365657094759585473888256, 19807040628566084398385987584, [((-331819923166674664754534267016), (-331819923137098021662888656774)), (40354553012736434101581475841, 40354553012736434101581511754), (770964743582112606576822653, 770964743582112606576845549), (27739241894803576309759789, 27739241894803576309775339), (1297411350099079034782376, 1297411350099079034794023), (69281519227995428570994, 69281519227995428580604), (4019331455134405299640, 4019331455134405308073), (247826875379346429481, 247826875379346436587), (16137223996708121839, 16137223996708127008), (1055957268504188553, 1055957268504191582), (90332791784241753, 90332791784243120), (1572736463203178, 1572736463203633), (1190858670519620, 1190858670519725), ((-58128981348455), (-58128981348440)), (8309196574124, 8309196574125)], topAct_12, topPol_12)
private def topNode_19 : PanelState := (217877446914226928382245863424, 19807040628566084398385987584, [((-247781774910405949166989341713), (-247781774880829306075343731471)), (43819244777409865904185938149, 43819244777409865904185974062), (975246711073927386307916897, 975246711073927386307939793), (41707841532205597952577201, 41707841532205597952592751), (2324527913365167972552524, 2324527913365167972564171), (148574276472744170827824, 148574276472744170837434), (10396692147054958856556, 10396692147054958864989), (780551196346131788009, 780551196346131795115), (62114947293011157148, 62114947293011162317), (5171851208906882661, 5171851208906885690), (439400665997840326, 439400665997841693), (36213482798810242, 36213482798810697), (2704052708441303, 2704052708441408), (174528522727031, 174528522727046), (8309196574124, 8309196574125)], topAct_12, topPol_12)
private theorem topSplit_12 : checkTopSplit topNode_17 topNode_18 topNode_19 = true := by decide +kernel
private theorem topDesc_18 : followPanelPath getTree rootPanelState [false, false, false, false, false, true, false, false] = topNode_18 := by
  rw [show ([false, false, false, false, false, true, false, false] : List Bool) = [false, false, false, false, false, true, false] ++ [false] from rfl, followPanelPath_snoc, topDesc_17]
  exact checkTopSplit_left topSplit_12
private theorem topDesc_19 : followPanelPath getTree rootPanelState [false, false, false, false, false, true, false, true] = topNode_19 := by
  rw [show ([false, false, false, false, false, true, false, true] : List Bool) = [false, false, false, false, false, true, false] ++ [true] from rfl, followPanelPath_snoc, topDesc_17]
  exact checkTopSplit_right topSplit_12
private def topAct_13 : List Nat := [7, 73, 275, 547, 681, 817, 951, 1089, 1224, 1359]
private def topPol_13 : List (List Int × Iv) := [([1, (-5), 6, (-1)], (73719312872157432581111881388, 73719312872157432581111881389)), ([1, (-7), 13, (-7), 1], (21926669494086219405746481569, 21926669494086219405746481570)), ([1, (-7), 14, (-8), 1], (22316800329448476937991410888, 22316800329448476937991410889)), ([1, (-9), 26, (-29), 11, (-1)], (837607675599386960859795713, 837607675599386960859795714)), ([1, (-9), 27, (-32), 13, (-1)], (492773656114941080269022323, 492773656114941080269022324)), ([1, (-9), 27, (-31), 12, (-1)], (3277055886590845774096796393, 3277055886590845774096796394)), ([1, (-18), 134, (-538), 1273, (-1822), 1560, (-766), 200, (-24), 1], (524116738569220911463865148, 524116738569220911463865149)), ([1, (-18), 135, (-549), 1320, (-1920), 1662, (-813), 206, (-24), 1], (501598855877185004205685546, 501598855877185004205685547)), ([5, (-21), 27, (-11), 1], (126765060022822, 126765060022823)), ([1, (-6), 8, (-1)], (126765060022822, 126765060022823))]
private theorem topSplit_13 : checkTopSplit topNode_18 (panelShardState 6) (panelShardState 7) = true := by decide +kernel
private theorem topLeaf_6 : followPanelPath getTree rootPanelState (panelShardPath 6) = (panelShardState 6) := by
  rw [show ((panelShardPath 6) : List Bool) = [false, false, false, false, false, true, false, false] ++ [false] from rfl, followPanelPath_snoc, topDesc_18]
  exact checkTopSplit_left topSplit_13
private theorem topLeaf_7 : followPanelPath getTree rootPanelState (panelShardPath 7) = (panelShardState 7) := by
  rw [show ((panelShardPath 7) : List Bool) = [false, false, false, false, false, true, false, false] ++ [true] from rfl, followPanelPath_snoc, topDesc_18]
  exact checkTopSplit_right topSplit_13
private def topAct_14 : List Nat := [275, 547, 681, 817, 951, 1089, 1224, 1291, 1359]
private def topPol_14 : List (List Int × Iv) := [([1, (-5), 6, (-1)], (73719312872157432581111881388, 73719312872157432581111881389)), ([1, (-7), 13, (-7), 1], (21926669494086219405746481569, 21926669494086219405746481570)), ([1, (-7), 14, (-8), 1], (22316800329448476937991410888, 22316800329448476937991410889)), ([1, (-9), 26, (-29), 11, (-1)], (837607675599386960859795713, 837607675599386960859795714)), ([1, (-18), 134, (-538), 1273, (-1822), 1560, (-766), 200, (-24), 1], (524116738569220911463865148, 524116738569220911463865149)), ([1, (-18), 135, (-549), 1320, (-1920), 1662, (-813), 206, (-24), 1], (501598855877185004205685546, 501598855877185004205685547))]
private theorem topSplit_14 : checkTopSplit topNode_19 (panelShardState 8) (panelShardState 9) = true := by decide +kernel
private theorem topLeaf_8 : followPanelPath getTree rootPanelState (panelShardPath 8) = (panelShardState 8) := by
  rw [show ((panelShardPath 8) : List Bool) = [false, false, false, false, false, true, false, true] ++ [false] from rfl, followPanelPath_snoc, topDesc_19]
  exact checkTopSplit_left topSplit_14
private theorem topLeaf_9 : followPanelPath getTree rootPanelState (panelShardPath 9) = (panelShardState 9) := by
  rw [show ((panelShardPath 9) : List Bool) = [false, false, false, false, false, true, false, true] ++ [true] from rfl, followPanelPath_snoc, topDesc_19]
  exact checkTopSplit_right topSplit_14
private def topAct_15 : List Nat := [3, 1087, 1628, 2172, 2714, 2984]
private def topPol_15 : List (List Int × Iv) := [([1, 0], (638172328005558954177968280086, 638172328005558954177968280087)), ([1, (-1)], (555222430078767166593462305990, 555222430078767166593462305991)), ([1, (-3), 1], (198199249360738603299822257730, 198199249360738603299822257731)), ([1, (-5), 6, (-1)], (73719312872157432581111881388, 73719312872157432581111881389)), ([1, (-7), 13, (-7), 1], (21926669494086219405746481569, 21926669494086219405746481570)), ([1, (-7), 14, (-8), 1], (22316800329448476937991410888, 22316800329448476937991410889)), ([1, (-9), 28, (-35), 15, (-1)], (2940611692929046979113398650, 2940611692929046979113398651)), ([1, (-9), 26, (-29), 11, (-1)], (837607675599386960859795713, 837607675599386960859795714)), ([1, (-9), 27, (-32), 13, (-1)], (492773656114941080269022323, 492773656114941080269022324)), ([1, (-9), 27, (-31), 12, (-1)], (3277055886590845774096796393, 3277055886590845774096796394)), ([1, (-18), 134, (-538), 1273, (-1822), 1560, (-766), 200, (-24), 1], (524116738569220911463865148, 524116738569220911463865149)), ([1, (-18), 135, (-549), 1320, (-1920), 1662, (-813), 206, (-24), 1], (501598855877185004205685546, 501598855877185004205685547)), ([1, (-18), 134, (-537), 1265, (-1798), 1526, (-743), 194, (-24), 1], (497727625911942383294946225, 497727625911942383294946226))]
private def topNode_20 : PanelState := (396140812571321687967719751680, 79228162514264337593543950336, [((-673824059113061859032631219603), (-673824059092113630845883869497)), (26400324767553325153906380816, 26400324767553325153906395508), (506373996390176573546530222, 506373996390176573546546322), (15018233881056498468820007, 15018233881056498468833965), (553368971387602728569471, 553368971387602728580658), (23235527139966256733633, 23235527139966256742949), (1063738707327487624515, 1063738707327487632730), (51747156956260643090, 51747156956260650075), (2635148870752425220, 2635148870752430344), (137809135579774184, 137809135579777203), (7729412440369923, 7729412440371289), (354132970856747, 354132970857202), (34519100873981, 34519100874086), ((-253550758431), (-253550758416)), (208895716143, 208895716144)], topAct_15, topPol_15)
private def topNode_21 : PanelState := (554597137599850363154807652352, 79228162514264337593543950336, [((-618868094824082703828936270967), (-618868094803134475642188920861)), (28625836689827468988874776136, 28625836689827468988874790828), (611918627137036101698033934, 611918627137036101698050034), (20579384039566453306563371, 20579384039566453306577329), (867668119788179147097567, 867668119788179147108754), (41881953702866636610913, 41881953702866636620229), (2209295866964021447790, 2209295866964021456005), (123982885627245172122, 123982885627245179107), (7277560201950786571, 7277560201950791695), (441542329996671998, 441542329996675017), (27398930084449534, 27398930084450900), (1711787880615291, 1711787880615746), (103964821831204, 103964821831309), (5595529293587, 5595529293602), (208895716143, 208895716144)], topAct_15, topPol_15)
private theorem topSplit_15 : checkTopSplit topNode_10 topNode_20 topNode_21 = true := by decide +kernel
private theorem topDesc_20 : followPanelPath getTree rootPanelState [false, false, false, false, true, false] = topNode_20 := by
  rw [show ([false, false, false, false, true, false] : List Bool) = [false, false, false, false, true] ++ [false] from rfl, followPanelPath_snoc, topDesc_10]
  exact checkTopSplit_left topSplit_15
private theorem topDesc_21 : followPanelPath getTree rootPanelState [false, false, false, false, true, true] = topNode_21 := by
  rw [show ([false, false, false, false, true, true] : List Bool) = [false, false, false, false, true] ++ [true] from rfl, followPanelPath_snoc, topDesc_10]
  exact checkTopSplit_right topSplit_15
private def topAct_16 : List Nat := [3, 1088, 1358, 1629, 1899, 2172, 2714]
private def topPol_16 : List (List Int × Iv) := [([1, 0], (638172328005558954177968280086, 638172328005558954177968280087)), ([1, (-3), 1], (198199249360738603299822257730, 198199249360738603299822257731)), ([1, (-5), 6, (-1)], (73719312872157432581111881388, 73719312872157432581111881389)), ([1, (-7), 13, (-7), 1], (21926669494086219405746481569, 21926669494086219405746481570)), ([1, (-7), 14, (-8), 1], (22316800329448476937991410888, 22316800329448476937991410889)), ([1, (-9), 26, (-29), 11, (-1)], (837607675599386960859795713, 837607675599386960859795714)), ([1, (-9), 27, (-31), 12, (-1)], (3277055886590845774096796393, 3277055886590845774096796394)), ([1, (-18), 134, (-538), 1273, (-1822), 1560, (-766), 200, (-24), 1], (524116738569220911463865148, 524116738569220911463865149)), ([1, (-18), 135, (-549), 1320, (-1920), 1662, (-813), 206, (-24), 1], (501598855877185004205685546, 501598855877185004205685547)), ([1, (-18), 134, (-537), 1265, (-1798), 1526, (-743), 194, (-24), 1], (497727625911942383294946225, 497727625911942383294946226))]
private def topNode_22 : PanelState := (356526731314189519170947776512, 39614081257132168796771975168, [((-461091731348774169945252379062), (-461091731317029098624775661217)), (40666279894066858648140371738, 40666279894066858648140398179), (828779664268286468461940346, 828779664268286468461961124), (18898339205607625456368352, 18898339205607625456383528), (1413707033700594075120958, 1413707033700594075132541), ((-31727834049922581345356), (-31727834049922581335756)), (10983408441682415809878, 10983408441682415818310), ((-1160369908088331329013), (-1160369908088331321907)), (180984778804396237401, 180984778804396242570), ((-24493788280569906620), (-24493788280569903591)), (3510515349819224846, 3510515349819226213), ((-464505656760300643), (-464505656760300188)), (54206465507947974, 54206465507948079), ((-4659117303933720), (-4659117303933705)), (215486028069294, 215486028069295)], topAct_16, topPol_16)
private theorem topSplit_16 : checkTopSplit topNode_20 topNode_22 (panelShardState 13) = true := by decide +kernel
private theorem topDesc_22 : followPanelPath getTree rootPanelState [false, false, false, false, true, false, false] = topNode_22 := by
  rw [show ([false, false, false, false, true, false, false] : List Bool) = [false, false, false, false, true, false] ++ [false] from rfl, followPanelPath_snoc, topDesc_20]
  exact checkTopSplit_left topSplit_16
private theorem topLeaf_13 : followPanelPath getTree rootPanelState (panelShardPath 13) = (panelShardState 13) := by
  rw [show ((panelShardPath 13) : List Bool) = [false, false, false, false, true, false] ++ [true] from rfl, followPanelPath_snoc, topDesc_20]
  exact checkTopSplit_right topSplit_16
private def topAct_17 : List Nat := [4, 546, 816, 1088, 1359, 1493, 1630, 1765, 1834, 1899]
private def topPol_17 : List (List Int × Iv) := [([1, (-3), 1], (198199249360738603299822257730, 198199249360738603299822257731)), ([1, (-5), 6, (-1)], (73719312872157432581111881388, 73719312872157432581111881389)), ([1, (-7), 13, (-7), 1], (21926669494086219405746481569, 21926669494086219405746481570)), ([1, (-7), 14, (-8), 1], (22316800329448476937991410888, 22316800329448476937991410889)), ([1, (-18), 135, (-549), 1320, (-1920), 1662, (-813), 206, (-24), 1], (501598855877185004205685546, 501598855877185004205685547)), ([1, (-18), 134, (-537), 1265, (-1798), 1526, (-743), 194, (-24), 1], (497727625911942383294946225, 497727625911942383294946226))]
private theorem topSplit_17 : checkTopSplit topNode_22 (panelShardState 11) (panelShardState 12) = true := by decide +kernel
private theorem topLeaf_11 : followPanelPath getTree rootPanelState (panelShardPath 11) = (panelShardState 11) := by
  rw [show ((panelShardPath 11) : List Bool) = [false, false, false, false, true, false, false] ++ [false] from rfl, followPanelPath_snoc, topDesc_22]
  exact checkTopSplit_left topSplit_17
private theorem topLeaf_12 : followPanelPath getTree rootPanelState (panelShardPath 12) = (panelShardState 12) := by
  rw [show ((panelShardPath 12) : List Bool) = [false, false, false, false, true, false, false] ++ [true] from rfl, followPanelPath_snoc, topDesc_22]
  exact checkTopSplit_right topSplit_17
private def topAct_18 : List Nat := [3, 1088, 1358, 1629, 1899, 2172, 2714, 2985]
private def topPol_18 : List (List Int × Iv) := [([1, (-3), 1], (198199249360738603299822257730, 198199249360738603299822257731)), ([1, (-5), 6, (-1)], (73719312872157432581111881388, 73719312872157432581111881389)), ([1, (-7), 13, (-7), 1], (21926669494086219405746481569, 21926669494086219405746481570)), ([1, (-7), 14, (-8), 1], (22316800329448476937991410888, 22316800329448476937991410889)), ([1, (-9), 26, (-29), 11, (-1)], (837607675599386960859795713, 837607675599386960859795714)), ([1, (-9), 27, (-32), 13, (-1)], (492773656114941080269022323, 492773656114941080269022324)), ([1, (-9), 27, (-31), 12, (-1)], (3277055886590845774096796393, 3277055886590845774096796394)), ([1, (-18), 134, (-538), 1273, (-1822), 1560, (-766), 200, (-24), 1], (524116738569220911463865148, 524116738569220911463865149)), ([1, (-18), 135, (-549), 1320, (-1920), 1662, (-813), 206, (-24), 1], (501598855877185004205685546, 501598855877185004205685547)), ([1, (-18), 134, (-537), 1265, (-1798), 1526, (-743), 194, (-24), 1], (497727625911942383294946225, 497727625911942383294946226))]
private def topNode_23 : PanelState := (594211218856982531951579627520, 39614081257132168796771975168, [(240461035325355974177147054286, 240461035349897612076405459081), (5880989039202848330532695969, 5880989039202848330532722404), (2621145559576071685873357882, 2621145559576071685873378719), ((-17533192198181513416043186), (-17533192198181513416027835)), (5406007144298476526717769, 5406007144298476526729692), ((-40644799076175010885401), (-40644799076175010875334)), (18623346469467393477972, 18623346469467393486867), (240803233894829045121, 240803233894829052557), (110196150128231705389, 110196150128231710723), (6818090250398739006, 6818090250398742090), (1135687023081178497, 1135687023081179875), (112057342311959720, 112057342311960176), (12797184135541953, 12797184135542058), (924978626449841, 924978626449856), (39702753099008, 39702753099009)], topAct_18, topPol_18)
private theorem topSplit_18 : checkTopSplit topNode_21 (panelShardState 14) topNode_23 = true := by decide +kernel
private theorem topLeaf_14 : followPanelPath getTree rootPanelState (panelShardPath 14) = (panelShardState 14) := by
  rw [show ((panelShardPath 14) : List Bool) = [false, false, false, false, true, true] ++ [false] from rfl, followPanelPath_snoc, topDesc_21]
  exact checkTopSplit_left topSplit_18
private theorem topDesc_23 : followPanelPath getTree rootPanelState [false, false, false, false, true, true, true] = topNode_23 := by
  rw [show ([false, false, false, false, true, true, true] : List Bool) = [false, false, false, false, true, true] ++ [true] from rfl, followPanelPath_snoc, topDesc_21]
  exact checkTopSplit_right topSplit_18
private def topAct_19 : List Nat := [1493, 1850, 1866, 1899, 2174, 2308, 2443, 2715]
private def topPol_19 : List (List Int × Iv) := [([1, (-3), 1], (198199249360738603299822257730, 198199249360738603299822257731)), ([1, (-7), 13, (-7), 1], (21926669494086219405746481569, 21926669494086219405746481570)), ([1, (-9), 26, (-29), 11, (-1)], (837607675599386960859795713, 837607675599386960859795714)), ([1, (-9), 27, (-31), 12, (-1)], (3277055886590845774096796393, 3277055886590845774096796394)), ([1, (-18), 134, (-538), 1273, (-1822), 1560, (-766), 200, (-24), 1], (524116738569220911463865148, 524116738569220911463865149))]
private def topNode_24 : PanelState := (614018259485548616349965615104, 19807040628566084398385987584, [(653561587102875127714504199066, 653561587172697825192465561127), ((-5822698050646973827287383696), (-5822698050646973827287347823)), (1375836251297371057908816916, 1375836251297371057908840162), ((-7724715248049284677412793), (-7724715248049284677396729)), (1994894672855138904999828, 1994894672855138905011760), ((-4943235163544464544981), (-4943235163544464535355)), (7385168168292862157390, 7385168168292862165728), (12015373004269078897, 12015373004269085922), (42997197029995524701, 42997197029995529834), (272422657756323327, 272422657756326347), (334461802120647454, 334461802120648820), (10185152733695495, 10185152733695950), (4181613103814066, 4181613103814171), (299882546123382, 299882546123397), (43132222287649, 43132222287650)], topAct_19, topPol_19)
private theorem topSplit_19 : checkTopSplit topNode_23 (panelShardState 15) topNode_24 = true := by decide +kernel
private theorem topLeaf_15 : followPanelPath getTree rootPanelState (panelShardPath 15) = (panelShardState 15) := by
  rw [show ((panelShardPath 15) : List Bool) = [false, false, false, false, true, true, true] ++ [false] from rfl, followPanelPath_snoc, topDesc_23]
  exact checkTopSplit_left topSplit_19
private theorem topDesc_24 : followPanelPath getTree rootPanelState [false, false, false, false, true, true, true, true] = topNode_24 := by
  rw [show ([false, false, false, false, true, true, true, true] : List Bool) = [false, false, false, false, true, true, true] ++ [true] from rfl, followPanelPath_snoc, topDesc_23]
  exact checkTopSplit_right topSplit_19
private def topAct_20 : List Nat := [1902, 1935, 1968, 2035, 2177, 2192, 2208, 2308, 2445, 2513]
private def topPol_20 : List (List Int × Iv) := [([1, (-9), 26, (-29), 11, (-1)], (837607675599386960859795713, 837607675599386960859795714)), ([1, (-9), 27, (-31), 12, (-1)], (3277055886590845774096796393, 3277055886590845774096796394)), ([1, (-18), 134, (-538), 1273, (-1822), 1560, (-766), 200, (-24), 1], (524116738569220911463865148, 524116738569220911463865149))]
private theorem topSplit_20 : checkTopSplit topNode_24 (panelShardState 16) (panelShardState 17) = true := by decide +kernel
private theorem topLeaf_16 : followPanelPath getTree rootPanelState (panelShardPath 16) = (panelShardState 16) := by
  rw [show ((panelShardPath 16) : List Bool) = [false, false, false, false, true, true, true, true] ++ [false] from rfl, followPanelPath_snoc, topDesc_24]
  exact checkTopSplit_left topSplit_20
private theorem topLeaf_17 : followPanelPath getTree rootPanelState (panelShardPath 17) = (panelShardState 17) := by
  rw [show ((panelShardPath 17) : List Bool) = [false, false, false, false, true, true, true, true] ++ [true] from rfl, followPanelPath_snoc, topDesc_24]
  exact checkTopSplit_right topSplit_20
private def topAct_21 : List Nat := [2, 2171, 3256, 3797, 4342, 4883]
private def topPol_21 : List (List Int × Iv) := [([1, 0], (638172328005558954177968280086, 638172328005558954177968280087)), ([1, (-1)], (555222430078767166593462305990, 555222430078767166593462305991)), ([1, (-3), 1], (198199249360738603299822257730, 198199249360738603299822257731)), ([1, (-5), 6, (-1)], (73719312872157432581111881388, 73719312872157432581111881389)), ([1, (-7), 13, (-7), 1], (21926669494086219405746481569, 21926669494086219405746481570)), ([1, (-7), 14, (-8), 1], (22316800329448476937991410888, 22316800329448476937991410889)), ([1, (-9), 28, (-35), 15, (-1)], (2940611692929046979113398650, 2940611692929046979113398651)), ([1, (-9), 26, (-29), 11, (-1)], (837607675599386960859795713, 837607675599386960859795714)), ([1, (-9), 27, (-32), 13, (-1)], (492773656114941080269022323, 492773656114941080269022324)), ([1, (-9), 27, (-31), 12, (-1)], (3277055886590845774096796393, 3277055886590845774096796394)), ([1, (-18), 134, (-538), 1273, (-1822), 1560, (-766), 200, (-24), 1], (524116738569220911463865148, 524116738569220911463865149)), ([1, (-18), 135, (-549), 1320, (-1920), 1662, (-813), 206, (-24), 1], (501598855877185004205685546, 501598855877185004205685547)), ([1, (-18), 134, (-537), 1265, (-1798), 1526, (-743), 194, (-24), 1], (497727625911942383294946225, 497727625911942383294946226)), ([5, (-21), 27, (-11), 1], (126765060022822, 126765060022823))]
private def topNode_25 : PanelState := (792281625142643375935439503360, 158456325028528675187087900672, [((-513666934174663525277379994732), (-513666934158020890739040183244)), (25881141522752784001454036140, 25881141522752784001454040142), (739720090707377152509510903, 739720090707377152509518074), (32062988872987490184145540, 32062988872987490184154894), (1731815261376066142716197, 1731815261376066142725789), (107265584058315779166607, 107265584058315779175547), (7262976528808132381953, 7262976528808132390112), (521363148813306588526, 521363148813306595507), (39551246154905526513, 39551246154905531637), (2785058289097301655, 2785058289097304674), (327692658359543327, 327692658359544693), ((-3041879906134514), (-3041879906134059)), (4666329250688130, 4666329250688235), (544144943453, 544144943468), (1572389635160, 1572389635161)], topAct_21, topPol_21)
private theorem topSplit_21 : checkTopSplit topNode_8 topNode_25 (panelShardState 24) = true := by decide +kernel
private theorem topDesc_25 : followPanelPath getTree rootPanelState [false, false, false, true, false] = topNode_25 := by
  rw [show ([false, false, false, true, false] : List Bool) = [false, false, false, true] ++ [false] from rfl, followPanelPath_snoc, topDesc_8]
  exact checkTopSplit_left topSplit_21
private theorem topLeaf_24 : followPanelPath getTree rootPanelState (panelShardPath 24) = (panelShardState 24) := by
  rw [show ((panelShardPath 24) : List Bool) = [false, false, false, true] ++ [true] from rfl, followPanelPath_snoc, topDesc_8]
  exact checkTopSplit_right topSplit_21
private def topAct_22 : List Nat := [3, 1087, 1628, 2172, 2714, 2984, 3259, 3392]
private def topNode_26 : PanelState := (713053462628379038341895553024, 79228162514264337593543950336, [((-568704360755418932087125514988), (-568704360733299347901418252927)), (28777717472650326678235396637, 28777717472650326678235411339), (648396548092574905941314638, 648396548092574905941330685), (23153332284156387800325147, 23153332284156387800339033), (1040916764073670042425112, 1040916764073670042436201), (53730985822903453956331, 53730985822903453965541), (3037792917071071227505, 3037792917071071235643), (182903733731944387395, 182903733731944394345), (11562654493080006894, 11562654493080012009), (746101379027844581, 746101379027847599), (52693170605971920, 52693170605973286), (2857152796763389, 2857152796763844), (371345810137027, 371345810137132), ((-4031151822170), (-4031151822155)), (3381796190514, 3381796190515)], topAct_22, topPol_21)
private def topNode_27 : PanelState := (871509787656907713528983453696, 79228162514264337593543950336, [((-508351517665882477625433105366), (-508351517643762893439725843305)), (31687430535306658328655157499, 31687430535306658328655172201), (817473876118632911656774422, 817473876118632911656790469), (34244083327230218996068671, 34244083327230218996082557), (1828543626550742637739440, 1828543626550742637750529), (112781805899374580186315, 112781805899374580195525), (7637806107520009018797, 7637806107520009026935), (551470295283585195819, 551470295283585202769), (41673685749473370858, 41673685749473375973), (3252642046580134119, 3252642046580137137), (258525398429132903, 258525398429134269), (20359523378316821, 20359523378317276), (1497509676108080, 1497509676108185), (90659141512236, 90659141512251), (3381796190514, 3381796190515)], topAct_22, topPol_21)
private theorem topSplit_22 : checkTopSplit topNode_25 topNode_26 topNode_27 = true := by decide +kernel
private theorem topDesc_26 : followPanelPath getTree rootPanelState [false, false, false, true, false, false] = topNode_26 := by
  rw [show ([false, false, false, true, false, false] : List Bool) = [false, false, false, true, false] ++ [false] from rfl, followPanelPath_snoc, topDesc_25]
  exact checkTopSplit_left topSplit_22
private theorem topDesc_27 : followPanelPath getTree rootPanelState [false, false, false, true, false, true] = topNode_27 := by
  rw [show ([false, false, false, true, false, true] : List Bool) = [false, false, false, true, false] ++ [true] from rfl, followPanelPath_snoc, topDesc_25]
  exact checkTopSplit_right topSplit_22
private def topAct_23 : List Nat := [3, 1358, 1629, 1899, 2172, 2714, 2985, 3121]
private def topPol_23 : List (List Int × Iv) := [([1, (-3), 1], (198199249360738603299822257730, 198199249360738603299822257731)), ([1, (-7), 13, (-7), 1], (21926669494086219405746481569, 21926669494086219405746481570)), ([1, (-7), 14, (-8), 1], (22316800329448476937991410888, 22316800329448476937991410889)), ([1, (-9), 28, (-35), 15, (-1)], (2940611692929046979113398650, 2940611692929046979113398651)), ([1, (-9), 26, (-29), 11, (-1)], (837607675599386960859795713, 837607675599386960859795714)), ([1, (-9), 27, (-32), 13, (-1)], (492773656114941080269022323, 492773656114941080269022324)), ([1, (-9), 27, (-31), 12, (-1)], (3277055886590845774096796393, 3277055886590845774096796394)), ([1, (-18), 134, (-538), 1273, (-1822), 1560, (-766), 200, (-24), 1], (524116738569220911463865148, 524116738569220911463865149)), ([1, (-18), 135, (-549), 1320, (-1920), 1662, (-813), 206, (-24), 1], (501598855877185004205685546, 501598855877185004205685547)), ([1, (-18), 134, (-537), 1265, (-1798), 1526, (-743), 194, (-24), 1], (497727625911942383294946225, 497727625911942383294946226)), ([5, (-21), 27, (-11), 1], (126765060022822, 126765060022823))]
private def topNode_28 : PanelState := (673439381371246869545123577856, 39614081257132168796771975168, [(271833907033181854035735495412, 271833907061641064597964914303), (9571829335799282138571738562, 9571829335799282138571764987), (2946215141304361983357919818, 2946215141304361983357940493), ((-8732628113396405464639137), (-8732628113396405464624029)), (6464769141215064464944924, 6464769141215064464956482), ((-70162545015525601127778), (-70162545015525601118182)), (22722437979135184733963, 22722437979135184742395), ((-571815479407343039352), (-571815479407343032246)), (105902116779067965150, 105902116779067970319), ((-4644972969068732034), (-4644972969068729005)), (612997905780199688, 612997905780201055), ((-37993476104662953), (-37993476104662498)), (3887904141058167, 3887904141058272), ((-190529872071652), (-190529872071637)), (7149358081199, 7149358081200)], topAct_23, topPol_23)
private def topNode_29 : PanelState := (752667543885511207138667528192, 39614081257132168796771975168, [(302795162690655061194063164567, 302795162719114271756292583458), (21457365045895199592147446300, 21457365045895199592147472725), (3048604552911080579969995304, 3048604552911080579970015979), (43667400109713364810900295, 43667400109713364810915403), (7073327577078964163250768, 7073327577078964163262326), (196712611461819110508806, 196712611461819110518402), (25148175715822141098817, 25148175715822141107249), (922365691516442260584, 922365691516442267690), (106800305892236470665, 106800305892236475834), (4377486431386293794, 4377486431386296823), (482119896445558251, 482119896445559618), (16689833926834175, 16689833926834630), (1536493808752028, 1536493808752133), (9652154201934, 9652154201949), (7149358081199, 7149358081200)], topAct_23, topPol_23)
private theorem topSplit_23 : checkTopSplit topNode_26 topNode_28 topNode_29 = true := by decide +kernel
private theorem topDesc_28 : followPanelPath getTree rootPanelState [false, false, false, true, false, false, false] = topNode_28 := by
  rw [show ([false, false, false, true, false, false, false] : List Bool) = [false, false, false, true, false, false] ++ [false] from rfl, followPanelPath_snoc, topDesc_26]
  exact checkTopSplit_left topSplit_23
private theorem topDesc_29 : followPanelPath getTree rootPanelState [false, false, false, true, false, false, true] = topNode_29 := by
  rw [show ([false, false, false, true, false, false, true] : List Bool) = [false, false, false, true, false, false] ++ [true] from rfl, followPanelPath_snoc, topDesc_26]
  exact checkTopSplit_right topSplit_23
private def topAct_24 : List Nat := [1899, 2174, 2308, 2443, 2715, 2849, 2986]
private def topPol_24 : List (List Int × Iv) := [([1, (-3), 1], (198199249360738603299822257730, 198199249360738603299822257731)), ([1, (-7), 13, (-7), 1], (21926669494086219405746481569, 21926669494086219405746481570)), ([1, (-9), 26, (-29), 11, (-1)], (837607675599386960859795713, 837607675599386960859795714)), ([1, (-9), 27, (-32), 13, (-1)], (492773656114941080269022323, 492773656114941080269022324)), ([1, (-9), 27, (-31), 12, (-1)], (3277055886590845774096796393, 3277055886590845774096796394)), ([1, (-18), 134, (-538), 1273, (-1822), 1560, (-766), 200, (-24), 1], (524116738569220911463865148, 524116738569220911463865149)), ([1, (-18), 134, (-537), 1265, (-1798), 1526, (-743), 194, (-24), 1], (497727625911942383294946225, 497727625911942383294946226)), ([5, (-21), 27, (-11), 1], (126765060022822, 126765060022823))]
private theorem topSplit_24 : checkTopSplit topNode_28 (panelShardState 18) (panelShardState 19) = true := by decide +kernel
private theorem topLeaf_18 : followPanelPath getTree rootPanelState (panelShardPath 18) = (panelShardState 18) := by
  rw [show ((panelShardPath 18) : List Bool) = [false, false, false, true, false, false, false] ++ [false] from rfl, followPanelPath_snoc, topDesc_28]
  exact checkTopSplit_left topSplit_24
private theorem topLeaf_19 : followPanelPath getTree rootPanelState (panelShardPath 19) = (panelShardState 19) := by
  rw [show ((panelShardPath 19) : List Bool) = [false, false, false, true, false, false, false] ++ [true] from rfl, followPanelPath_snoc, topDesc_28]
  exact checkTopSplit_right topSplit_24
private def topAct_25 : List Nat := [1899, 2174, 2308, 2443, 2715, 2849, 2986]
private def topPol_25 : List (List Int × Iv) := [([1, (-7), 13, (-7), 1], (21926669494086219405746481569, 21926669494086219405746481570)), ([1, (-7), 14, (-8), 1], (22316800329448476937991410888, 22316800329448476937991410889)), ([1, (-9), 28, (-35), 15, (-1)], (2940611692929046979113398650, 2940611692929046979113398651)), ([1, (-9), 26, (-29), 11, (-1)], (837607675599386960859795713, 837607675599386960859795714)), ([1, (-9), 27, (-32), 13, (-1)], (492773656114941080269022323, 492773656114941080269022324)), ([1, (-9), 27, (-31), 12, (-1)], (3277055886590845774096796393, 3277055886590845774096796394)), ([1, (-18), 134, (-538), 1273, (-1822), 1560, (-766), 200, (-24), 1], (524116738569220911463865148, 524116738569220911463865149)), ([1, (-18), 134, (-537), 1265, (-1798), 1526, (-743), 194, (-24), 1], (497727625911942383294946225, 497727625911942383294946226))]
private theorem topSplit_25 : checkTopSplit topNode_29 (panelShardState 20) (panelShardState 21) = true := by decide +kernel
private theorem topLeaf_20 : followPanelPath getTree rootPanelState (panelShardPath 20) = (panelShardState 20) := by
  rw [show ((panelShardPath 20) : List Bool) = [false, false, false, true, false, false, true] ++ [false] from rfl, followPanelPath_snoc, topDesc_29]
  exact checkTopSplit_left topSplit_25
private theorem topLeaf_21 : followPanelPath getTree rootPanelState (panelShardPath 21) = (panelShardState 21) := by
  rw [show ((panelShardPath 21) : List Bool) = [false, false, false, true, false, false, true] ++ [true] from rfl, followPanelPath_snoc, topDesc_29]
  exact checkTopSplit_right topSplit_25
private def topAct_26 : List Nat := [1358, 1629, 1899, 2172, 2714, 2985, 3121, 3189]
private def topPol_26 : List (List Int × Iv) := [([1, (-1)], (555222430078767166593462305990, 555222430078767166593462305991)), ([1, (-7), 13, (-7), 1], (21926669494086219405746481569, 21926669494086219405746481570)), ([1, (-7), 14, (-8), 1], (22316800329448476937991410888, 22316800329448476937991410889)), ([1, (-9), 28, (-35), 15, (-1)], (2940611692929046979113398650, 2940611692929046979113398651)), ([1, (-9), 26, (-29), 11, (-1)], (837607675599386960859795713, 837607675599386960859795714)), ([1, (-9), 27, (-32), 13, (-1)], (492773656114941080269022323, 492773656114941080269022324)), ([1, (-9), 27, (-31), 12, (-1)], (3277055886590845774096796393, 3277055886590845774096796394)), ([1, (-18), 134, (-538), 1273, (-1822), 1560, (-766), 200, (-24), 1], (524116738569220911463865148, 524116738569220911463865149)), ([1, (-18), 135, (-549), 1320, (-1920), 1662, (-813), 206, (-24), 1], (501598855877185004205685546, 501598855877185004205685547)), ([1, (-18), 134, (-537), 1265, (-1798), 1526, (-743), 194, (-24), 1], (497727625911942383294946225, 497727625911942383294946226))]
private theorem topSplit_26 : checkTopSplit topNode_27 (panelShardState 22) (panelShardState 23) = true := by decide +kernel
private theorem topLeaf_22 : followPanelPath getTree rootPanelState (panelShardPath 22) = (panelShardState 22) := by
  rw [show ((panelShardPath 22) : List Bool) = [false, false, false, true, false, true] ++ [false] from rfl, followPanelPath_snoc, topDesc_27]
  exact checkTopSplit_left topSplit_26
private theorem topLeaf_23 : followPanelPath getTree rootPanelState (panelShardPath 23) = (panelShardState 23) := by
  rw [show ((panelShardPath 23) : List Bool) = [false, false, false, true, false, true] ++ [true] from rfl, followPanelPath_snoc, topDesc_27]
  exact checkTopSplit_right topSplit_26
private def topAct_27 : List Nat := [2, 2171, 3255, 4341, 5425, 6511, 7052, 7595]
private def topPol_27 : List (List Int × Iv) := [([1, 0], (638172328005558954177968280086, 638172328005558954177968280087)), ([1, (-1)], (555222430078767166593462305990, 555222430078767166593462305991)), ([1, (-2)], (53732372853615316716153306257, 53732372853615316716153306258)), ([1, (-3), 1], (198199249360738603299822257730, 198199249360738603299822257731)), ([1, (-5), 6, (-1)], (73719312872157432581111881388, 73719312872157432581111881389)), ([1, (-7), 13, (-7), 1], (21926669494086219405746481569, 21926669494086219405746481570)), ([1, (-7), 14, (-8), 1], (22316800329448476937991410888, 22316800329448476937991410889)), ([1, (-9), 28, (-35), 15, (-1)], (2940611692929046979113398650, 2940611692929046979113398651)), ([1, (-9), 26, (-29), 11, (-1)], (837607675599386960859795713, 837607675599386960859795714)), ([1, (-9), 27, (-32), 13, (-1)], (492773656114941080269022323, 492773656114941080269022324)), ([1, (-9), 27, (-31), 12, (-1)], (3277055886590845774096796393, 3277055886590845774096796394)), ([1, (-18), 134, (-538), 1273, (-1822), 1560, (-766), 200, (-24), 1], (524116738569220911463865148, 524116738569220911463865149)), ([1, (-18), 135, (-549), 1320, (-1920), 1662, (-813), 206, (-24), 1], (501598855877185004205685546, 501598855877185004205685547)), ([1, (-18), 134, (-537), 1265, (-1798), 1526, (-743), 194, (-24), 1], (497727625911942383294946225, 497727625911942383294946226)), ([5, (-21), 27, (-11), 1], (126765060022822, 126765060022823)), ([1, (-6), 8, (-1)], (126765060022822, 126765060022823))]
private def topNode_30 : PanelState := (1584563250285286751870879006720, 316912650057057350374175801344, [((-93467584047676175483934706399), (-93467584036553868412405175355)), (4922337127389255287175415536, 4922337127389255287175415749), (168672915190602089141007082, 168672915190602089141007551), (7725985665931766239719329, 7725985665931766239720699), (399105478985511989499693, 399105478985511989502697), (22044319387362302610794, 22044319387362302615799), (1271333364917267542594, 1271333364917267549029), (75578767848476540219, 75578767848476546654), (4600847675126596815, 4600847675126601820), (283502775971641806, 283502775971644809), (18251997054844422, 18251997054845787), (1051838436687739, 1051838436688194), (88364889176547, 88364889176652), (2626741670227, 2626741670242), (465893923366, 465893923367)], topAct_27, topPol_27)
private def topNode_31 : PanelState := (2218388550399401452619230609408, 316912650057057350374175801344, [((-82879226757300269035206458888), (-82879226746177961963676927844)), (5704558964436935378457326706, 5704558964436935378457326919), (226736612720324561032858374, 226736612720324561032858843), (12056444401990106676418965, 12056444401990106676420335), (723589135585386778462144, 723589135585386778465148), (46470243552893000202910, 46470243552893000207915), (3118282678395746697721, 3118282678395746704156), (215825018874225310459, 215825018874225316894), (15275254585061670996, 15275254585061676001), (1095366331104745782, 1095366331104748785), (78192515422736353, 78192515422737718), (5348822282882539, 5348822282882994), (326245560708050, 326245560708155), (15671771524489, 15671771524504), (465893923366, 465893923367)], topAct_27, topPol_27)
private theorem topSplit_27 : checkTopSplit topNode_6 topNode_30 topNode_31 = true := by decide +kernel
private theorem topDesc_30 : followPanelPath getTree rootPanelState [false, false, true, false] = topNode_30 := by
  rw [show ([false, false, true, false] : List Bool) = [false, false, true] ++ [false] from rfl, followPanelPath_snoc, topDesc_6]
  exact checkTopSplit_left topSplit_27
private theorem topDesc_31 : followPanelPath getTree rootPanelState [false, false, true, true] = topNode_31 := by
  rw [show ([false, false, true, true] : List Bool) = [false, false, true] ++ [true] from rfl, followPanelPath_snoc, topDesc_6]
  exact checkTopSplit_right topSplit_27
private def topAct_28 : List Nat := [2, 2171, 3256, 3797, 4342, 4883, 5427, 5697]
private def topPol_28 : List (List Int × Iv) := [([1, 0], (638172328005558954177968280086, 638172328005558954177968280087)), ([1, (-1)], (555222430078767166593462305990, 555222430078767166593462305991)), ([1, (-2)], (53732372853615316716153306257, 53732372853615316716153306258)), ([1, (-3), 1], (198199249360738603299822257730, 198199249360738603299822257731)), ([1, (-5), 6, (-1)], (73719312872157432581111881388, 73719312872157432581111881389)), ([1, (-7), 13, (-7), 1], (21926669494086219405746481569, 21926669494086219405746481570)), ([1, (-7), 14, (-8), 1], (22316800329448476937991410888, 22316800329448476937991410889)), ([1, (-9), 28, (-35), 15, (-1)], (2940611692929046979113398650, 2940611692929046979113398651)), ([1, (-9), 26, (-29), 11, (-1)], (837607675599386960859795713, 837607675599386960859795714)), ([1, (-9), 27, (-32), 13, (-1)], (492773656114941080269022323, 492773656114941080269022324)), ([1, (-9), 27, (-31), 12, (-1)], (3277055886590845774096796393, 3277055886590845774096796394)), ([1, (-18), 134, (-538), 1273, (-1822), 1560, (-766), 200, (-24), 1], (524116738569220911463865148, 524116738569220911463865149)), ([1, (-18), 135, (-549), 1320, (-1920), 1662, (-813), 206, (-24), 1], (501598855877185004205685546, 501598855877185004205685547)), ([1, (-18), 134, (-537), 1265, (-1798), 1526, (-743), 194, (-24), 1], (497727625911942383294946225, 497727625911942383294946226)), ([5, (-21), 27, (-11), 1], (126765060022822, 126765060022823))]
private def topNode_32 : PanelState := (1743019575313815427057966907392, 158456325028528675187087900672, [((-348614840852048982420721306856), (-348614840836729101413311699419)), (21682150294912584063120278276, 21682150294912584063120282274), (636016585733906758217339026, 636016585733906758217346251), (26694361515851766932283358, 26694361515851766932292836), (1338354153757923387103740, 1338354153757923387113543), (75112700302635384741592, 75112700302635384750784), (4558966408185009609270, 4558966408185009617639), (292861077981747836508, 292861077981747843609), (19620848096694081109, 19620848096694086278), (1355372732614853384, 1355372732614856413), (95289875887478247, 95289875887479614), (6658975614803712, 6658975614804167), (439871431312689, 439871431312794), (24723791710656, 24723791710671), (925259773331, 925259773332)], topAct_28, topPol_28)
private theorem topSplit_28 : checkTopSplit topNode_30 (panelShardState 25) topNode_32 = true := by decide +kernel
private theorem topLeaf_25 : followPanelPath getTree rootPanelState (panelShardPath 25) = (panelShardState 25) := by
  rw [show ((panelShardPath 25) : List Bool) = [false, false, true, false] ++ [false] from rfl, followPanelPath_snoc, topDesc_30]
  exact checkTopSplit_left topSplit_28
private theorem topDesc_32 : followPanelPath getTree rootPanelState [false, false, true, false, true] = topNode_32 := by
  rw [show ([false, false, true, false, true] : List Bool) = [false, false, true, false] ++ [true] from rfl, followPanelPath_snoc, topDesc_30]
  exact checkTopSplit_right topSplit_28
private def topAct_29 : List Nat := [2984, 3259, 3325, 3392, 3527, 3798, 4068, 4342, 4884]
private def topPol_29 : List (List Int × Iv) := [([1, (-1)], (555222430078767166593462305990, 555222430078767166593462305991)), ([1, (-5), 6, (-1)], (73719312872157432581111881388, 73719312872157432581111881389)), ([1, (-9), 28, (-35), 15, (-1)], (2940611692929046979113398650, 2940611692929046979113398651)), ([1, (-9), 26, (-29), 11, (-1)], (837607675599386960859795713, 837607675599386960859795714)), ([1, (-9), 27, (-32), 13, (-1)], (492773656114941080269022323, 492773656114941080269022324)), ([1, (-9), 27, (-31), 12, (-1)], (3277055886590845774096796393, 3277055886590845774096796394)), ([1, (-18), 134, (-538), 1273, (-1822), 1560, (-766), 200, (-24), 1], (524116738569220911463865148, 524116738569220911463865149)), ([1, (-18), 135, (-549), 1320, (-1920), 1662, (-813), 206, (-24), 1], (501598855877185004205685546, 501598855877185004205685547)), ([1, (-18), 134, (-537), 1265, (-1798), 1526, (-743), 194, (-24), 1], (497727625911942383294946225, 497727625911942383294946226)), ([5, (-21), 27, (-11), 1], (126765060022822, 126765060022823))]
private def topNode_33 : PanelState := (1663791412799551089464422957056, 79228162514264337593543950336, [((-558117493050023690355684344377), (-558117493000075366501335053534)), ((-46739663235207120086098645496), (-46739663235207120086098630302)), (3605909503117463998923879532, 3605909503117463998923896013), ((-62056074244290687407607243), (-62056074244290687407592744)), (8738254792915128817082735, 8738254792915128817094623), ((-117833895105116438781059), (-117833895105116438770962)), (39532290032839240117511, 39532290032839240126415), (96101155125514881566, 96101155125514889003), (259629079657921266057, 259629079657921271391), (5624085302272929296, 5624085302272932380), (2516365506706844231, 2516365506706845609), ((-46167897084928587), (-46167897084928131)), (62224083112123236, 62224083112123341), ((-6548982701211184), (-6548982701211169)), (1059373450723257, 1059373450723258)], topAct_29, topPol_29)
private def topNode_34 : PanelState := (1822247737828079764651510857728, 79228162514264337593543950336, [((-637530974297009318334094976521), (-637530974247060994479745685678)), ((-32782574935077510438854566272), (-32782574935077510438854551078)), (3443939204254237590714511891, 3443939204254237590714528372), (10053663675189415912597889, 10053663675189415912612388), (10310665736299034936391686, 10310665736299034936403574), (516441150473700803766971, 516441150473700803777068), (84563615196970965718086, 84563615196970965726990), (8555129308634467112030, 8555129308634467119467), (1179571319076700330245, 1179571319076700335579), (148256183000341485796, 148256183000341488880), (19910682478851488785, 19910682478851490163), (2488822983334269109, 2488822983334269565), (277562468943898377, 277562468943898482), (23113473919040026, 23113473919040041), (1059373450723257, 1059373450723258)], topAct_29, topPol_29)
private theorem topSplit_29 : checkTopSplit topNode_32 topNode_33 topNode_34 = true := by decide +kernel
private theorem topDesc_33 : followPanelPath getTree rootPanelState [false, false, true, false, true, false] = topNode_33 := by
  rw [show ([false, false, true, false, true, false] : List Bool) = [false, false, true, false, true] ++ [false] from rfl, followPanelPath_snoc, topDesc_32]
  exact checkTopSplit_left topSplit_29
private theorem topDesc_34 : followPanelPath getTree rootPanelState [false, false, true, false, true, true] = topNode_34 := by
  rw [show ([false, false, true, false, true, true] : List Bool) = [false, false, true, false, true] ++ [true] from rfl, followPanelPath_snoc, topDesc_32]
  exact checkTopSplit_right topSplit_29
private def topAct_30 : List Nat := [3359, 3392, 3527, 3798, 4069, 4204, 4343]
private def topPol_30 : List (List Int × Iv) := [([1, (-1)], (555222430078767166593462305990, 555222430078767166593462305991)), ([1, (-5), 6, (-1)], (73719312872157432581111881388, 73719312872157432581111881389)), ([1, (-9), 26, (-29), 11, (-1)], (837607675599386960859795713, 837607675599386960859795714)), ([1, (-9), 27, (-31), 12, (-1)], (3277055886590845774096796393, 3277055886590845774096796394)), ([1, (-18), 134, (-538), 1273, (-1822), 1560, (-766), 200, (-24), 1], (524116738569220911463865148, 524116738569220911463865149)), ([1, (-18), 135, (-549), 1320, (-1920), 1662, (-813), 206, (-24), 1], (501598855877185004205685546, 501598855877185004205685547)), ([1, (-18), 134, (-537), 1265, (-1798), 1526, (-743), 194, (-24), 1], (497727625911942383294946225, 497727625911942383294946226))]
private theorem topSplit_30 : checkTopSplit topNode_33 (panelShardState 26) (panelShardState 27) = true := by decide +kernel
private theorem topLeaf_26 : followPanelPath getTree rootPanelState (panelShardPath 26) = (panelShardState 26) := by
  rw [show ((panelShardPath 26) : List Bool) = [false, false, true, false, true, false] ++ [false] from rfl, followPanelPath_snoc, topDesc_33]
  exact checkTopSplit_left topSplit_30
private theorem topLeaf_27 : followPanelPath getTree rootPanelState (panelShardPath 27) = (panelShardState 27) := by
  rw [show ((panelShardPath 27) : List Bool) = [false, false, true, false, true, false] ++ [true] from rfl, followPanelPath_snoc, topDesc_33]
  exact checkTopSplit_right topSplit_30
private def topAct_31 : List Nat := [3392, 3527, 3798, 4069, 4204, 4343, 4613]
private def topPol_31 : List (List Int × Iv) := [([1, (-5), 6, (-1)], (73719312872157432581111881388, 73719312872157432581111881389)), ([1, (-9), 26, (-29), 11, (-1)], (837607675599386960859795713, 837607675599386960859795714)), ([1, (-9), 27, (-32), 13, (-1)], (492773656114941080269022323, 492773656114941080269022324)), ([1, (-9), 27, (-31), 12, (-1)], (3277055886590845774096796393, 3277055886590845774096796394)), ([1, (-18), 134, (-538), 1273, (-1822), 1560, (-766), 200, (-24), 1], (524116738569220911463865148, 524116738569220911463865149)), ([1, (-18), 135, (-549), 1320, (-1920), 1662, (-813), 206, (-24), 1], (501598855877185004205685546, 501598855877185004205685547)), ([1, (-18), 134, (-537), 1265, (-1798), 1526, (-743), 194, (-24), 1], (497727625911942383294946225, 497727625911942383294946226)), ([5, (-21), 27, (-11), 1], (126765060022822, 126765060022823))]
private def topNode_35 : PanelState := (1782633656570947595854738882560, 39614081257132168796771975168, [((-62071258342526280679183038365), (-62071258284350533320240128458)), ((-59545796799872917577670599998), (-59545796799872917577670572414)), (2683215949926741745821358410, 2683215949926741745821380355), ((-82446412907818312804301638), (-82446412907818312804285342)), (5756957413225140646776299, 5756957413225140646788843), ((-277928000300468534050777), (-277928000300468534040380)), (21165456696570498102026, 21165456696570498111064), ((-1163392784710820182355), (-1163392784710820174872)), (93067152527236925692, 93067152527236931036), ((-5213575192200090538), (-5213575192200087453)), (431497895063181427, 431497895063182805), ((-19230931870805144), (-19230931870804688)), (1383499062272743, 1383499062272848), ((-24239783983458), (-24239783983443)), (9287320204346, 9287320204347)], topAct_31, topPol_31)
private theorem topSplit_31 : checkTopSplit topNode_34 topNode_35 (panelShardState 30) = true := by decide +kernel
private theorem topDesc_35 : followPanelPath getTree rootPanelState [false, false, true, false, true, true, false] = topNode_35 := by
  rw [show ([false, false, true, false, true, true, false] : List Bool) = [false, false, true, false, true, true] ++ [false] from rfl, followPanelPath_snoc, topDesc_34]
  exact checkTopSplit_left topSplit_31
private theorem topLeaf_30 : followPanelPath getTree rootPanelState (panelShardPath 30) = (panelShardState 30) := by
  rw [show ((panelShardPath 30) : List Bool) = [false, false, true, false, true, true] ++ [true] from rfl, followPanelPath_snoc, topDesc_34]
  exact checkTopSplit_right topSplit_31
private def topAct_32 : List Nat := [3393, 3460, 3528, 3663, 3730, 3800, 3867, 3900, 3933, 4204]
private def topPol_32 : List (List Int × Iv) := [([1, (-9), 26, (-29), 11, (-1)], (837607675599386960859795713, 837607675599386960859795714)), ([1, (-9), 27, (-31), 12, (-1)], (3277055886590845774096796393, 3277055886590845774096796394)), ([1, (-18), 134, (-538), 1273, (-1822), 1560, (-766), 200, (-24), 1], (524116738569220911463865148, 524116738569220911463865149)), ([1, (-18), 135, (-549), 1320, (-1920), 1662, (-813), 206, (-24), 1], (501598855877185004205685546, 501598855877185004205685547)), ([1, (-18), 134, (-537), 1265, (-1798), 1526, (-743), 194, (-24), 1], (497727625911942383294946225, 497727625911942383294946226)), ([5, (-21), 27, (-11), 1], (126765060022822, 126765060022823))]
private theorem topSplit_32 : checkTopSplit topNode_35 (panelShardState 28) (panelShardState 29) = true := by decide +kernel
private theorem topLeaf_28 : followPanelPath getTree rootPanelState (panelShardPath 28) = (panelShardState 28) := by
  rw [show ((panelShardPath 28) : List Bool) = [false, false, true, false, true, true, false] ++ [false] from rfl, followPanelPath_snoc, topDesc_35]
  exact checkTopSplit_left topSplit_32
private theorem topLeaf_29 : followPanelPath getTree rootPanelState (panelShardPath 29) = (panelShardState 29) := by
  rw [show ((panelShardPath 29) : List Bool) = [false, false, true, false, true, true, false] ++ [true] from rfl, followPanelPath_snoc, topDesc_35]
  exact checkTopSplit_right topSplit_32
private def topAct_33 : List Nat := [2, 2171, 3256, 3797, 4342, 4883, 5427, 5697, 5967, 6512]
private def topPol_33 : List (List Int × Iv) := [([1, (-1)], (555222430078767166593462305990, 555222430078767166593462305991)), ([1, (-2)], (53732372853615316716153306257, 53732372853615316716153306258)), ([1, (-3), 1], (198199249360738603299822257730, 198199249360738603299822257731)), ([1, (-5), 6, (-1)], (73719312872157432581111881388, 73719312872157432581111881389)), ([1, (-7), 13, (-7), 1], (21926669494086219405746481569, 21926669494086219405746481570)), ([1, (-7), 14, (-8), 1], (22316800329448476937991410888, 22316800329448476937991410889)), ([1, (-9), 28, (-35), 15, (-1)], (2940611692929046979113398650, 2940611692929046979113398651)), ([1, (-9), 26, (-29), 11, (-1)], (837607675599386960859795713, 837607675599386960859795714)), ([1, (-9), 27, (-32), 13, (-1)], (492773656114941080269022323, 492773656114941080269022324)), ([1, (-9), 27, (-31), 12, (-1)], (3277055886590845774096796393, 3277055886590845774096796394)), ([1, (-18), 134, (-538), 1273, (-1822), 1560, (-766), 200, (-24), 1], (524116738569220911463865148, 524116738569220911463865149)), ([1, (-18), 135, (-549), 1320, (-1920), 1662, (-813), 206, (-24), 1], (501598855877185004205685546, 501598855877185004205685547)), ([1, (-18), 134, (-537), 1265, (-1798), 1526, (-743), 194, (-24), 1], (497727625911942383294946225, 497727625911942383294946226)), ([5, (-21), 27, (-11), 1], (126765060022822, 126765060022823)), ([1, (-6), 8, (-1)], (126765060022822, 126765060022823))]
private def topNode_36 : PanelState := (2059932225370872777432142708736, 158456325028528675187087900672, [((-578000910438219728744688528261), (-578000910422378464724266943671)), ((-33798570845964142029484764380), (-33798570845964142029484760501)), (2300035824081524922743865928, 2300035824081524922743873152), ((-81454515385600093346844649), (-81454515385600093346835121)), (6252743694645697732796514, 6252743694645697732806446), ((-312050261838888072863401), (-312050261838888072853994)), (23642159961565509495298, 23642159961565509503920), ((-1367503969146594717618), (-1367503969146594710307)), (102392515391745186233, 102392515391745191522), ((-6368710643770728529), (-6368710643770725455)), (455929277581728867, 455929277581730244), ((-24785277290156656), (-24785277290156200)), (1011146914400769, 1011146914400874), (817206767443, 817206767458), (406781605583, 406781605584)], topAct_33, topPol_33)
private def topNode_37 : PanelState := (2376844875427930127806318510080, 158456325028528675187087900672, [((-636958125236471297626921928478), (-636958125220630033606500343888)), ((-25396739047506159389157649536), (-25396739047506159389157645657)), (1941324478556143124904950306, 1941324478556143124904957530), ((-40742313149946452881349117), (-40742313149946452881339589)), (4262080146551689114295859, 4262080146551689114305791), ((-107135194618001269214223), (-107135194618001269204816)), (12911076800435079954183, 12911076800435079962805), ((-313597259348412635962), (-313597259348412628651)), (45226547321482427111, 45226547321482432400), ((-887858624425370675), (-887858624425367601)), (185980745879056407, 185980745879057784), (921765202366768, 921765202367224), (1180462794786876, 1180462794786981), (12207091723781, 12207091723796), (406781605583, 406781605584)], topAct_33, topPol_33)
private theorem topSplit_33 : checkTopSplit topNode_31 topNode_36 topNode_37 = true := by decide +kernel
private theorem topDesc_36 : followPanelPath getTree rootPanelState [false, false, true, true, false] = topNode_36 := by
  rw [show ([false, false, true, true, false] : List Bool) = [false, false, true, true] ++ [false] from rfl, followPanelPath_snoc, topDesc_31]
  exact checkTopSplit_left topSplit_33
private theorem topDesc_37 : followPanelPath getTree rootPanelState [false, false, true, true, true] = topNode_37 := by
  rw [show ([false, false, true, true, true] : List Bool) = [false, false, true, true] ++ [true] from rfl, followPanelPath_snoc, topDesc_31]
  exact checkTopSplit_right topSplit_33
private def topAct_34 : List Nat := [2984, 3392, 3527, 3798, 4068, 4342, 4884, 5154, 5427]
private def topPol_34 : List (List Int × Iv) := [([1, (-1)], (555222430078767166593462305990, 555222430078767166593462305991)), ([1, (-2)], (53732372853615316716153306257, 53732372853615316716153306258)), ([1, (-5), 6, (-1)], (73719312872157432581111881388, 73719312872157432581111881389)), ([1, (-7), 13, (-7), 1], (21926669494086219405746481569, 21926669494086219405746481570)), ([1, (-9), 28, (-35), 15, (-1)], (2940611692929046979113398650, 2940611692929046979113398651)), ([1, (-9), 26, (-29), 11, (-1)], (837607675599386960859795713, 837607675599386960859795714)), ([1, (-9), 27, (-32), 13, (-1)], (492773656114941080269022323, 492773656114941080269022324)), ([1, (-9), 27, (-31), 12, (-1)], (3277055886590845774096796393, 3277055886590845774096796394)), ([1, (-18), 134, (-538), 1273, (-1822), 1560, (-766), 200, (-24), 1], (524116738569220911463865148, 524116738569220911463865149)), ([1, (-18), 135, (-549), 1320, (-1920), 1662, (-813), 206, (-24), 1], (501598855877185004205685546, 501598855877185004205685547)), ([1, (-18), 134, (-537), 1265, (-1798), 1526, (-743), 194, (-24), 1], (497727625911942383294946225, 497727625911942383294946226)), ([1, (-6), 8, (-1)], (126765060022822, 126765060022823))]
private def topNode_38 : PanelState := (2139160387885137115025686659072, 79228162514264337593543950336, [((-834853433636463095792264883014), (-834853433613772128577154543633)), ((-29411352936590086614779717710), (-29411352936590086614779702500)), (2155782721011032317843179306, 2155782721011032317843195933), (1440492538060830571077874, 1440492538060830571092368), (3764611605450159439470849, 3764611605450159439482405), (125078195770793819209037, 125078195770793819218528), (16761298411993648530912, 16761298411993648539183), (1250422117565447684863, 1250422117565447691859), (135319586353010069254, 135319586353010074379), (13179581080325316801, 13179581080325319820), (1404047120497858127, 1404047120497859493), (142906378058038357, 142906378058038812), (13542029750300552, 13542029750300657), (999560901459477, 999560901459492), (41696721750528, 41696721750529)], topAct_34, topPol_34)
private theorem topSplit_34 : checkTopSplit topNode_36 (panelShardState 31) topNode_38 = true := by decide +kernel
private theorem topLeaf_31 : followPanelPath getTree rootPanelState (panelShardPath 31) = (panelShardState 31) := by
  rw [show ((panelShardPath 31) : List Bool) = [false, false, true, true, false] ++ [false] from rfl, followPanelPath_snoc, topDesc_36]
  exact checkTopSplit_left topSplit_34
private theorem topDesc_38 : followPanelPath getTree rootPanelState [false, false, true, true, false, true] = topNode_38 := by
  rw [show ([false, false, true, true, false, true] : List Bool) = [false, false, true, true, false] ++ [true] from rfl, followPanelPath_snoc, topDesc_36]
  exact checkTopSplit_right topSplit_34
private def topAct_35 : List Nat := [3392, 3527, 3798, 4069, 4204, 4343, 4613, 4886, 5019]
private def topPol_35 : List (List Int × Iv) := [([1, (-5), 6, (-1)], (73719312872157432581111881388, 73719312872157432581111881389)), ([1, (-7), 13, (-7), 1], (21926669494086219405746481569, 21926669494086219405746481570)), ([1, (-9), 28, (-35), 15, (-1)], (2940611692929046979113398650, 2940611692929046979113398651)), ([1, (-9), 26, (-29), 11, (-1)], (837607675599386960859795713, 837607675599386960859795714)), ([1, (-9), 27, (-32), 13, (-1)], (492773656114941080269022323, 492773656114941080269022324)), ([1, (-18), 134, (-538), 1273, (-1822), 1560, (-766), 200, (-24), 1], (524116738569220911463865148, 524116738569220911463865149)), ([1, (-18), 135, (-549), 1320, (-1920), 1662, (-813), 206, (-24), 1], (501598855877185004205685546, 501598855877185004205685547)), ([1, (-18), 134, (-537), 1265, (-1798), 1526, (-743), 194, (-24), 1], (497727625911942383294946225, 497727625911942383294946226)), ([1, (-6), 8, (-1)], (126765060022822, 126765060022823))]
private theorem topSplit_35 : checkTopSplit topNode_38 (panelShardState 32) (panelShardState 33) = true := by decide +kernel
private theorem topLeaf_32 : followPanelPath getTree rootPanelState (panelShardPath 32) = (panelShardState 32) := by
  rw [show ((panelShardPath 32) : List Bool) = [false, false, true, true, false, true] ++ [false] from rfl, followPanelPath_snoc, topDesc_38]
  exact checkTopSplit_left topSplit_35
private theorem topLeaf_33 : followPanelPath getTree rootPanelState (panelShardPath 33) = (panelShardState 33) := by
  rw [show ((panelShardPath 33) : List Bool) = [false, false, true, true, false, true] ++ [true] from rfl, followPanelPath_snoc, topDesc_38]
  exact checkTopSplit_right topSplit_35
private def topAct_36 : List Nat := [3392, 3527, 3798, 4068, 4342, 4884, 5154, 5427]
private def topPol_36 : List (List Int × Iv) := [([1, (-2)], (53732372853615316716153306257, 53732372853615316716153306258)), ([1, (-5), 6, (-1)], (73719312872157432581111881388, 73719312872157432581111881389)), ([1, (-7), 13, (-7), 1], (21926669494086219405746481569, 21926669494086219405746481570)), ([1, (-7), 14, (-8), 1], (22316800329448476937991410888, 22316800329448476937991410889)), ([1, (-9), 28, (-35), 15, (-1)], (2940611692929046979113398650, 2940611692929046979113398651)), ([1, (-9), 26, (-29), 11, (-1)], (837607675599386960859795713, 837607675599386960859795714)), ([1, (-9), 27, (-32), 13, (-1)], (492773656114941080269022323, 492773656114941080269022324)), ([1, (-9), 27, (-31), 12, (-1)], (3277055886590845774096796393, 3277055886590845774096796394)), ([1, (-18), 134, (-538), 1273, (-1822), 1560, (-766), 200, (-24), 1], (524116738569220911463865148, 524116738569220911463865149)), ([1, (-18), 135, (-549), 1320, (-1920), 1662, (-813), 206, (-24), 1], (501598855877185004205685546, 501598855877185004205685547)), ([1, (-18), 134, (-537), 1265, (-1798), 1526, (-743), 194, (-24), 1], (497727625911942383294946225, 497727625911942383294946226)), ([1, (-6), 8, (-1)], (126765060022822, 126765060022823))]
private def topNode_39 : PanelState := (2297616712913665790212774559744, 79228162514264337593543950336, [((-763052864112701597786854838108), (-763052864071490513668923472043)), ((-68570626005532415022774996008), (-68570626005532415022774980747)), (3667581040416190232873909574, 3667581040416190232873926340), ((-75176251997653058385793573), (-75176251997653058385778660)), (8111482719936470557040942, 8111482719936470557053358), ((-200895769094135485646966), (-200895769094135485636200)), (29332342037410544941052, 29332342037410544950716), ((-730894456708531291351), (-730894456708531283232)), (129025487934823823413, 129025487934823829198), ((-2895236166504425565), (-2895236166504422271)), (614105421427084015, 614105421427085458), ((-7298583183703578), (-7298583183703110)), (2692968720671255, 2692968720671361), ((-22361265810269), (-22361265810254)), (25471243519367, 25471243519368)], topAct_36, topPol_36)
private theorem topSplit_36 : checkTopSplit topNode_37 topNode_39 (panelShardState 36) = true := by decide +kernel
private theorem topDesc_39 : followPanelPath getTree rootPanelState [false, false, true, true, true, false] = topNode_39 := by
  rw [show ([false, false, true, true, true, false] : List Bool) = [false, false, true, true, true] ++ [false] from rfl, followPanelPath_snoc, topDesc_37]
  exact checkTopSplit_left topSplit_36
private theorem topLeaf_36 : followPanelPath getTree rootPanelState (panelShardPath 36) = (panelShardState 36) := by
  rw [show ((panelShardPath 36) : List Bool) = [false, false, true, true, true] ++ [true] from rfl, followPanelPath_snoc, topDesc_37]
  exact checkTopSplit_right topSplit_36
private def topAct_37 : List Nat := [3798, 4069, 4204, 4343, 4613, 4886, 4952, 5019, 5155]
private def topPol_37 : List (List Int × Iv) := [([1, (-2)], (53732372853615316716153306257, 53732372853615316716153306258)), ([1, (-5), 6, (-1)], (73719312872157432581111881388, 73719312872157432581111881389)), ([1, (-7), 13, (-7), 1], (21926669494086219405746481569, 21926669494086219405746481570)), ([1, (-9), 28, (-35), 15, (-1)], (2940611692929046979113398650, 2940611692929046979113398651)), ([1, (-18), 134, (-538), 1273, (-1822), 1560, (-766), 200, (-24), 1], (524116738569220911463865148, 524116738569220911463865149)), ([1, (-18), 135, (-549), 1320, (-1920), 1662, (-813), 206, (-24), 1], (501598855877185004205685546, 501598855877185004205685547)), ([1, (-18), 134, (-537), 1265, (-1798), 1526, (-743), 194, (-24), 1], (497727625911942383294946225, 497727625911942383294946226))]
private theorem topSplit_37 : checkTopSplit topNode_39 (panelShardState 34) (panelShardState 35) = true := by decide +kernel
private theorem topLeaf_34 : followPanelPath getTree rootPanelState (panelShardPath 34) = (panelShardState 34) := by
  rw [show ((panelShardPath 34) : List Bool) = [false, false, true, true, true, false] ++ [false] from rfl, followPanelPath_snoc, topDesc_39]
  exact checkTopSplit_left topSplit_37
private theorem topLeaf_35 : followPanelPath getTree rootPanelState (panelShardPath 35) = (panelShardState 35) := by
  rw [show ((panelShardPath 35) : List Bool) = [false, false, true, true, true, false] ++ [true] from rfl, followPanelPath_snoc, topDesc_39]
  exact checkTopSplit_right topSplit_37
private def topAct_38 : List Nat := [1, 4340, 6510, 7594]
private def topPol_38 : List (List Int × Iv) := [([1, 0], (638172328005558954177968280086, 638172328005558954177968280087)), ([1, (-1)], (555222430078767166593462305990, 555222430078767166593462305991)), ([1, (-2)], (53732372853615316716153306257, 53732372853615316716153306258)), ([1, (-3), 1], (198199249360738603299822257730, 198199249360738603299822257731)), ([1, (-5), 6, (-1)], (73719312872157432581111881388, 73719312872157432581111881389)), ([1, (-7), 13, (-7), 1], (21926669494086219405746481569, 21926669494086219405746481570)), ([1, (-7), 14, (-8), 1], (22316800329448476937991410888, 22316800329448476937991410889)), ([1, (-9), 28, (-35), 15, (-1)], (2940611692929046979113398650, 2940611692929046979113398651)), ([1, (-9), 26, (-29), 11, (-1)], (837607675599386960859795713, 837607675599386960859795714)), ([1, (-9), 27, (-32), 13, (-1)], (492773656114941080269022323, 492773656114941080269022324)), ([1, (-9), 27, (-31), 12, (-1)], (3277055886590845774096796393, 3277055886590845774096796394)), ([1, (-18), 134, (-538), 1273, (-1822), 1560, (-766), 200, (-24), 1], (524116738569220911463865148, 524116738569220911463865149)), ([1, (-18), 135, (-549), 1320, (-1920), 1662, (-813), 206, (-24), 1], (501598855877185004205685546, 501598855877185004205685547)), ([1, (-18), 134, (-537), 1265, (-1798), 1526, (-743), 194, (-24), 1], (497727625911942383294946225, 497727625911942383294946226)), ([5, (-21), 27, (-11), 1], (126765060022822, 126765060022823)), ([1, (-6), 8, (-1)], (126765060022822, 126765060022823))]
private def topNode_40 : PanelState := (3169126500570573503741758013440, 633825300114114700748351602688, [((-858518673996307836478), (-858516128981728926745)), ((-25904462127201851869), (-25904462127201851832)), (2646721306239789743, 2646721306239789827), ((-360406113093471788), (-360406113093471662)), (54987664461714163, 54987664461714289), ((-8740234690385429), (-8740234690385345)), (1322283062172145, 1322283062172181), ((-160418381457858), (-160418381457849)), (10886528765565, 10886528765566), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], topAct_38, topPol_38)
private def topNode_41 : PanelState := (4436777100798802905238461218816, 633825300114114700748351602688, [((-901956967294688661655), (-901954422280109751922)), ((-18388905053320453157), (-18388905053320453120)), (1333825241658804801, 1333825241658804885), ((-128874529136131964), (-128874529136131838)), (14198066697424453, 14198066697424579), ((-1470817099805823), (-1470817099805739)), (295716943505532, 295716943505568), (13766078791190, 13766078791199), (10886528765565, 10886528765566), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], topAct_38, topPol_38)
private theorem topSplit_38 : checkTopSplit topNode_4 topNode_40 topNode_41 = true := by decide +kernel
private theorem topDesc_40 : followPanelPath getTree rootPanelState [false, true, false] = topNode_40 := by
  rw [show ([false, true, false] : List Bool) = [false, true] ++ [false] from rfl, followPanelPath_snoc, topDesc_4]
  exact checkTopSplit_left topSplit_38
private theorem topDesc_41 : followPanelPath getTree rootPanelState [false, true, true] = topNode_41 := by
  rw [show ([false, true, true] : List Bool) = [false, true] ++ [true] from rfl, followPanelPath_snoc, topDesc_4]
  exact checkTopSplit_right topSplit_38
private def topAct_39 : List Nat := [2, 2171, 3255, 4341, 5425, 6511, 7052, 7595, 8136]
private def topPol_39 : List (List Int × Iv) := [([1, 0], (638172328005558954177968280086, 638172328005558954177968280087)), ([1, (-1)], (555222430078767166593462305990, 555222430078767166593462305991)), ([1, (-2)], (53732372853615316716153306257, 53732372853615316716153306258)), ([1, (-3), 1], (198199249360738603299822257730, 198199249360738603299822257731)), ([1, (-5), 6, (-1)], (73719312872157432581111881388, 73719312872157432581111881389)), ([1, (-7), 13, (-7), 1], (21926669494086219405746481569, 21926669494086219405746481570)), ([1, (-7), 14, (-8), 1], (22316800329448476937991410888, 22316800329448476937991410889)), ([1, (-9), 28, (-35), 15, (-1)], (2940611692929046979113398650, 2940611692929046979113398651)), ([1, (-9), 26, (-29), 11, (-1)], (837607675599386960859795713, 837607675599386960859795714)), ([1, (-9), 27, (-32), 13, (-1)], (492773656114941080269022323, 492773656114941080269022324)), ([1, (-9), 27, (-31), 12, (-1)], (3277055886590845774096796393, 3277055886590845774096796394)), ([1, (-18), 134, (-538), 1273, (-1822), 1560, (-766), 200, (-24), 1], (524116738569220911463865148, 524116738569220911463865149)), ([1, (-18), 135, (-549), 1320, (-1920), 1662, (-813), 206, (-24), 1], (501598855877185004205685546, 501598855877185004205685547)), ([1, (-18), 134, (-537), 1265, (-1798), 1526, (-743), 194, (-24), 1], (497727625911942383294946225, 497727625911942383294946226)), ([5, (-21), 27, (-11), 1], (126765060022822, 126765060022823))]
private def topNode_42 : PanelState := (2852213850513516153367582212096, 316912650057057350374175801344, [((-844856088433948565436), (-844853500540673579677)), ((-14426049990462802375), (-14426049990462802140)), (820537990487900359, 820537990487900797), ((-61991751374578246), (-61991751374577443)), (5159559535156421, 5159559535157741), ((-425725787146166), (-425725787144442)), (30594275074457, 30594275076174), ((-1591992672372), (-1591992671085)), (43080652849, 43080653564), ((-44642990), (-44642704)), ((-5253195), (-5253117)), (331770, 331783), (27648, 27649), (0, 0), (0, 0)], topAct_39, topPol_39)
private def topNode_43 : PanelState := (3486039150627630854115933814784, 316912650057057350374175801344, [((-870851275476798909899), (-870848687583523924140)), ((-11751546325502980437), (-11751546325502980202)), (544708600566625500, 544708600566625938), ((-33663841492560422), (-33663841492559619)), (2340217467211147, 2340217467212467), ((-173141486598710), (-173141486596986)), (13090300237514, 13090300239231), ((-911721317292), (-911721316005)), (41988434623, 41988435338), ((-28053920), (-28053634)), (9345092, 9345170), (995334, 995347), (27648, 27649), (0, 0), (0, 0)], topAct_39, topPol_39)
private theorem topSplit_39 : checkTopSplit topNode_40 topNode_42 topNode_43 = true := by decide +kernel
private theorem topDesc_42 : followPanelPath getTree rootPanelState [false, true, false, false] = topNode_42 := by
  rw [show ([false, true, false, false] : List Bool) = [false, true, false] ++ [false] from rfl, followPanelPath_snoc, topDesc_40]
  exact checkTopSplit_left topSplit_39
private theorem topDesc_43 : followPanelPath getTree rootPanelState [false, true, false, true] = topNode_43 := by
  rw [show ([false, true, false, true] : List Bool) = [false, true, false] ++ [true] from rfl, followPanelPath_snoc, topDesc_40]
  exact checkTopSplit_right topSplit_39
private def topAct_40 : List Nat := [2171, 3256, 3797, 4342, 4883, 5427, 5697, 5967, 6512, 6782, 7052]
private def topPol_40 : List (List Int × Iv) := [([1, (-1)], (555222430078767166593462305990, 555222430078767166593462305991)), ([1, (-2)], (53732372853615316716153306257, 53732372853615316716153306258)), ([1, (-3), 1], (198199249360738603299822257730, 198199249360738603299822257731)), ([1, (-5), 6, (-1)], (73719312872157432581111881388, 73719312872157432581111881389)), ([1, (-7), 13, (-7), 1], (21926669494086219405746481569, 21926669494086219405746481570)), ([1, (-7), 14, (-8), 1], (22316800329448476937991410888, 22316800329448476937991410889)), ([1, (-9), 28, (-35), 15, (-1)], (2940611692929046979113398650, 2940611692929046979113398651)), ([1, (-9), 26, (-29), 11, (-1)], (837607675599386960859795713, 837607675599386960859795714)), ([1, (-9), 27, (-32), 13, (-1)], (492773656114941080269022323, 492773656114941080269022324)), ([1, (-9), 27, (-31), 12, (-1)], (3277055886590845774096796393, 3277055886590845774096796394)), ([1, (-18), 134, (-538), 1273, (-1822), 1560, (-766), 200, (-24), 1], (524116738569220911463865148, 524116738569220911463865149)), ([1, (-18), 135, (-549), 1320, (-1920), 1662, (-813), 206, (-24), 1], (501598855877185004205685546, 501598855877185004205685547)), ([1, (-18), 134, (-537), 1265, (-1798), 1526, (-743), 194, (-24), 1], (497727625911942383294946225, 497727625911942383294946226)), ([5, (-21), 27, (-11), 1], (126765060022822, 126765060022823))]
private def topNode_44 : PanelState := (2693757525484987478180494311424, 158456325028528675187087900672, [((-863222279379037482697963143165), (-863222279334137608399864126542)), ((-54562593765894425205964518493), (-54562593765894425205964516398)), (2124187373401765136762420116, 2124187373401765136762422745), ((-72019095555914804617274674), (-72019095555914804617271276)), (3998745970242434147259275, 3998745970242434147263596), ((-172726037145610586997233), (-172726037145610586991634)), (10383614780902500523185, 10383614780902500529801), ((-503631909840909972815), (-503631909840909966346)), (31406728992666482183, 31406728992666487191), ((-1638730017176230119), (-1638730017176227116)), (102983913380726010, 102983913380727375), ((-5296855936881831), (-5296855936881376)), (283319524856342, 283319524856447), ((-10037040035965), (-10037040035950)), (464358224784, 464358224785)], topAct_40, topPol_40)
private def topNode_45 : PanelState := (3010670175542044828554670112768, 158456325028528675187087900672, [((-964367810096083572410136991646), (-964367810051183698112037975023)), ((-46814134744987863912278543071), (-46814134744987863912278540976)), (1776428031807696935588781366, 1776428031807696935588783995), ((-45509966325079350118940362), (-45509966325079350118936964)), (2783246796397516954797788, 2783246796397516954802109), ((-78961469631347128714431), (-78961469631347128708832)), (6031719100950206546386, 6031719100950206553002), ((-159922078069093982983), (-159922078069093976514)), (15374614371301008482, 15374614371301013490), ((-330792784627154311), (-330792784627151308)), (45721851057296673, 45721851057298038), ((-276532680974639), (-276532680974184)), (191382877743005, 191382877743110), (2964990258001, 2964990258016), (464358224784, 464358224785)], topAct_40, topPol_40)
private theorem topSplit_40 : checkTopSplit topNode_42 topNode_44 topNode_45 = true := by decide +kernel
private theorem topDesc_44 : followPanelPath getTree rootPanelState [false, true, false, false, false] = topNode_44 := by
  rw [show ([false, true, false, false, false] : List Bool) = [false, true, false, false] ++ [false] from rfl, followPanelPath_snoc, topDesc_42]
  exact checkTopSplit_left topSplit_40
private theorem topDesc_45 : followPanelPath getTree rootPanelState [false, true, false, false, true] = topNode_45 := by
  rw [show ([false, true, false, false, true] : List Bool) = [false, true, false, false] ++ [true] from rfl, followPanelPath_snoc, topDesc_42]
  exact checkTopSplit_right topSplit_40
private def topAct_41 : List Nat := [3798, 4068, 4342, 4884, 5154, 5427, 5698, 5967]
private def topPol_41 : List (List Int × Iv) := [([1, (-2)], (53732372853615316716153306257, 53732372853615316716153306258)), ([1, (-3), 1], (198199249360738603299822257730, 198199249360738603299822257731)), ([1, (-7), 13, (-7), 1], (21926669494086219405746481569, 21926669494086219405746481570)), ([1, (-7), 14, (-8), 1], (22316800329448476937991410888, 22316800329448476937991410889)), ([1, (-9), 28, (-35), 15, (-1)], (2940611692929046979113398650, 2940611692929046979113398651)), ([1, (-9), 26, (-29), 11, (-1)], (837607675599386960859795713, 837607675599386960859795714)), ([1, (-9), 27, (-32), 13, (-1)], (492773656114941080269022323, 492773656114941080269022324)), ([1, (-18), 134, (-538), 1273, (-1822), 1560, (-766), 200, (-24), 1], (524116738569220911463865148, 524116738569220911463865149)), ([1, (-18), 135, (-549), 1320, (-1920), 1662, (-813), 206, (-24), 1], (501598855877185004205685546, 501598855877185004205685547)), ([1, (-18), 134, (-537), 1265, (-1798), 1526, (-743), 194, (-24), 1], (497727625911942383294946225, 497727625911942383294946226)), ([5, (-21), 27, (-11), 1], (126765060022822, 126765060022823))]
private def topNode_46 : PanelState := (2772985687999251815774038261760, 79228162514264337593543950336, [((-1137469499486832022355723540177), (-1137469499396365870207035850232)), ((-63741607602067741901910858348), (-63741607602067741901910850985)), (2434113506056545938302032254, 2434113506056545938302041525), ((-58139300648778960138786148), (-58139300648778960138775896)), (4456751271078042972732481, 4456751271078042972742347), ((-190200535225871169823049), (-190200535225871169814045)), (17719687087546769829972, 17719687087546769838142), ((-1082465369764278129242), (-1082465369764278122260)), (104265432773034923021, 104265432773034928145), ((-7598188607312195764), (-7598188607312192745)), (754028473013825657, 754028473013827023), ((-54045656222223015), (-54045656222222560)), (7575816779045153, 7575816779045258), (32325747304039, 32325747304054), (132220192491757, 132220192491758)], topAct_41, topPol_41)
private theorem topSplit_41 : checkTopSplit topNode_44 (panelShardState 37) topNode_46 = true := by decide +kernel
private theorem topLeaf_37 : followPanelPath getTree rootPanelState (panelShardPath 37) = (panelShardState 37) := by
  rw [show ((panelShardPath 37) : List Bool) = [false, true, false, false, false] ++ [false] from rfl, followPanelPath_snoc, topDesc_44]
  exact checkTopSplit_left topSplit_41
private theorem topDesc_46 : followPanelPath getTree rootPanelState [false, true, false, false, false, true] = topNode_46 := by
  rw [show ([false, true, false, false, false, true] : List Bool) = [false, true, false, false, false] ++ [true] from rfl, followPanelPath_snoc, topDesc_44]
  exact checkTopSplit_right topSplit_41
private def topAct_42 : List Nat := [4613, 4886, 4952, 5019, 5155, 5290, 5428, 5563, 5630, 5698]
private def topPol_42 : List (List Int × Iv) := [([1, (-2)], (53732372853615316716153306257, 53732372853615316716153306258)), ([1, (-7), 14, (-8), 1], (22316800329448476937991410888, 22316800329448476937991410889)), ([1, (-9), 26, (-29), 11, (-1)], (837607675599386960859795713, 837607675599386960859795714)), ([1, (-18), 134, (-538), 1273, (-1822), 1560, (-766), 200, (-24), 1], (524116738569220911463865148, 524116738569220911463865149)), ([1, (-18), 135, (-549), 1320, (-1920), 1662, (-813), 206, (-24), 1], (501598855877185004205685546, 501598855877185004205685547)), ([1, (-18), 134, (-537), 1265, (-1798), 1526, (-743), 194, (-24), 1], (497727625911942383294946225, 497727625911942383294946226)), ([5, (-21), 27, (-11), 1], (126765060022822, 126765060022823))]
private theorem topSplit_42 : checkTopSplit topNode_46 (panelShardState 38) (panelShardState 39) = true := by decide +kernel
private theorem topLeaf_38 : followPanelPath getTree rootPanelState (panelShardPath 38) = (panelShardState 38) := by
  rw [show ((panelShardPath 38) : List Bool) = [false, true, false, false, false, true] ++ [false] from rfl, followPanelPath_snoc, topDesc_46]
  exact checkTopSplit_left topSplit_42
private theorem topLeaf_39 : followPanelPath getTree rootPanelState (panelShardPath 39) = (panelShardState 39) := by
  rw [show ((panelShardPath 39) : List Bool) = [false, true, false, false, false, true] ++ [true] from rfl, followPanelPath_snoc, topDesc_46]
  exact checkTopSplit_right topSplit_42
private def topAct_43 : List Nat := [4342, 4884, 5154, 5427, 5698, 5833, 5900, 5967, 6513]
private def topPol_43 : List (List Int × Iv) := [([1, (-2)], (53732372853615316716153306257, 53732372853615316716153306258)), ([1, (-3), 1], (198199249360738603299822257730, 198199249360738603299822257731)), ([1, (-7), 13, (-7), 1], (21926669494086219405746481569, 21926669494086219405746481570)), ([1, (-7), 14, (-8), 1], (22316800329448476937991410888, 22316800329448476937991410889)), ([1, (-9), 26, (-29), 11, (-1)], (837607675599386960859795713, 837607675599386960859795714)), ([1, (-9), 27, (-32), 13, (-1)], (492773656114941080269022323, 492773656114941080269022324)), ([1, (-18), 134, (-538), 1273, (-1822), 1560, (-766), 200, (-24), 1], (524116738569220911463865148, 524116738569220911463865149)), ([1, (-18), 135, (-549), 1320, (-1920), 1662, (-813), 206, (-24), 1], (501598855877185004205685546, 501598855877185004205685547)), ([1, (-18), 134, (-537), 1265, (-1798), 1526, (-743), 194, (-24), 1], (497727625911942383294946225, 497727625911942383294946226))]
private def topNode_47 : PanelState := (2931442013027780490961126162432, 79228162514264337593543950336, [((-1251588213488103810221310921358), (-1251588213413643480678672058436)), ((-63965703283338360219390085899), (-63965703283338360219390078532)), (2303751099815476362021606194, 2303751099815476362021615551), ((-48564732200765253893020700), (-48564732200765253893010168)), (3941438200281068504915188, 3941438200281068504925593), ((-118062856836482221458856), (-118062856836482221449138)), (14469625057056419433555, 14469625057056419442397), ((-439083862830250691883), (-439083862830250684451)), (80383753384587669165, 80383753384587674499), ((-1624356443202632664), (-1624356443202629580)), (623466405679153809, 623466405679155187), ((-21003636748908234), (-21003636748907778)), (11705980757789158, 11705980757789263), ((-1255026584278725), (-1255026584278710)), (196789919066288, 196789919066289)], topAct_43, topPol_43)
private theorem topSplit_43 : checkTopSplit topNode_45 topNode_47 (panelShardState 42) = true := by decide +kernel
private theorem topDesc_47 : followPanelPath getTree rootPanelState [false, true, false, false, true, false] = topNode_47 := by
  rw [show ([false, true, false, false, true, false] : List Bool) = [false, true, false, false, true] ++ [false] from rfl, followPanelPath_snoc, topDesc_45]
  exact checkTopSplit_left topSplit_43
private theorem topLeaf_42 : followPanelPath getTree rootPanelState (panelShardPath 42) = (panelShardState 42) := by
  rw [show ((panelShardPath 42) : List Bool) = [false, true, false, false, true] ++ [true] from rfl, followPanelPath_snoc, topDesc_45]
  exact checkTopSplit_right topSplit_43
private def topAct_44 : List Nat := [4886, 5019, 5155, 5290, 5428, 5563, 5630, 5698]
private def topPol_44 : List (List Int × Iv) := [([1, (-7), 14, (-8), 1], (22316800329448476937991410888, 22316800329448476937991410889)), ([1, (-9), 26, (-29), 11, (-1)], (837607675599386960859795713, 837607675599386960859795714)), ([1, (-9), 27, (-32), 13, (-1)], (492773656114941080269022323, 492773656114941080269022324)), ([1, (-18), 134, (-538), 1273, (-1822), 1560, (-766), 200, (-24), 1], (524116738569220911463865148, 524116738569220911463865149)), ([1, (-18), 135, (-549), 1320, (-1920), 1662, (-813), 206, (-24), 1], (501598855877185004205685546, 501598855877185004205685547)), ([1, (-18), 134, (-537), 1265, (-1798), 1526, (-743), 194, (-24), 1], (497727625911942383294946225, 497727625911942383294946226))]
private theorem topSplit_44 : checkTopSplit topNode_47 (panelShardState 40) (panelShardState 41) = true := by decide +kernel
private theorem topLeaf_40 : followPanelPath getTree rootPanelState (panelShardPath 40) = (panelShardState 40) := by
  rw [show ((panelShardPath 40) : List Bool) = [false, true, false, false, true, false] ++ [false] from rfl, followPanelPath_snoc, topDesc_47]
  exact checkTopSplit_left topSplit_44
private theorem topLeaf_41 : followPanelPath getTree rootPanelState (panelShardPath 41) = (panelShardState 41) := by
  rw [show ((panelShardPath 41) : List Bool) = [false, true, false, false, true, false] ++ [true] from rfl, followPanelPath_snoc, topDesc_47]
  exact checkTopSplit_right topSplit_44
private def topAct_45 : List Nat := [3256, 3797, 4342, 4883, 5427, 5697, 5967, 6512, 6782, 7052, 7596]
private def topPol_45 : List (List Int × Iv) := [([1, (-2)], (53732372853615316716153306257, 53732372853615316716153306258)), ([1, (-3), 1], (198199249360738603299822257730, 198199249360738603299822257731)), ([1, (-5), 6, (-1)], (73719312872157432581111881388, 73719312872157432581111881389)), ([1, (-7), 13, (-7), 1], (21926669494086219405746481569, 21926669494086219405746481570)), ([1, (-7), 14, (-8), 1], (22316800329448476937991410888, 22316800329448476937991410889)), ([1, (-9), 28, (-35), 15, (-1)], (2940611692929046979113398650, 2940611692929046979113398651)), ([1, (-9), 26, (-29), 11, (-1)], (837607675599386960859795713, 837607675599386960859795714)), ([1, (-9), 27, (-32), 13, (-1)], (492773656114941080269022323, 492773656114941080269022324)), ([1, (-9), 27, (-31), 12, (-1)], (3277055886590845774096796393, 3277055886590845774096796394)), ([1, (-18), 134, (-538), 1273, (-1822), 1560, (-766), 200, (-24), 1], (524116738569220911463865148, 524116738569220911463865149)), ([1, (-18), 135, (-549), 1320, (-1920), 1662, (-813), 206, (-24), 1], (501598855877185004205685546, 501598855877185004205685547)), ([1, (-18), 134, (-537), 1265, (-1798), 1526, (-743), 194, (-24), 1], (497727625911942383294946225, 497727625911942383294946226)), ([5, (-21), 27, (-11), 1], (126765060022822, 126765060022823))]
private def topNode_48 : PanelState := (3644495475656159529303021715456, 158456325028528675187087900672, [((-1614333668666410438710790491283), (-1614333668653517541617259174218)), ((-86538062405481427486844257872), (-86538062405481427486844255717)), (2772332777807225705673511125, 2772332777807225705673513727), ((-86550985160505762848972570), (-86550985160505762848969228)), (4751703522744295627287408, 4751703522744295627291659), ((-176135354194348235019266), (-176135354194348235013723)), (12166149617021544935670, 12166149617021544942258), ((-465634852047305699495), (-465634852047305693034)), (37943316013057766497, 37943316013057771504), ((-1371719340585143552), (-1371719340585140549)), (145269516322107372, 145269516322108737), ((-1274560399278686), (-1274560399278231)), (964770077023940, 964770077024045), (6469543906610, 6469543906625), (357359129934, 357359129935)], topAct_45, topPol_45)
private theorem topSplit_45 : checkTopSplit topNode_43 (panelShardState 43) topNode_48 = true := by decide +kernel
private theorem topLeaf_43 : followPanelPath getTree rootPanelState (panelShardPath 43) = (panelShardState 43) := by
  rw [show ((panelShardPath 43) : List Bool) = [false, true, false, true] ++ [false] from rfl, followPanelPath_snoc, topDesc_43]
  exact checkTopSplit_left topSplit_45
private theorem topDesc_48 : followPanelPath getTree rootPanelState [false, true, false, true, true] = topNode_48 := by
  rw [show ([false, true, false, true, true] : List Bool) = [false, true, false, true] ++ [true] from rfl, followPanelPath_snoc, topDesc_43]
  exact checkTopSplit_right topSplit_45
private def topAct_46 : List Nat := [4884, 5154, 5427, 5698, 5833, 5900, 5967, 6513, 6647, 6783, 7053]
private def topPol_46 : List (List Int × Iv) := [([1, (-3), 1], (198199249360738603299822257730, 198199249360738603299822257731)), ([1, (-5), 6, (-1)], (73719312872157432581111881388, 73719312872157432581111881389)), ([1, (-9), 28, (-35), 15, (-1)], (2940611692929046979113398650, 2940611692929046979113398651)), ([1, (-9), 26, (-29), 11, (-1)], (837607675599386960859795713, 837607675599386960859795714)), ([1, (-9), 27, (-32), 13, (-1)], (492773656114941080269022323, 492773656114941080269022324)), ([1, (-9), 27, (-31), 12, (-1)], (3277055886590845774096796393, 3277055886590845774096796394)), ([1, (-18), 134, (-538), 1273, (-1822), 1560, (-766), 200, (-24), 1], (524116738569220911463865148, 524116738569220911463865149)), ([1, (-18), 135, (-549), 1320, (-1920), 1662, (-813), 206, (-24), 1], (501598855877185004205685546, 501598855877185004205685547)), ([1, (-18), 134, (-537), 1265, (-1798), 1526, (-743), 194, (-24), 1], (497727625911942383294946225, 497727625911942383294946226))]
private def topNode_49 : PanelState := (3723723638170423866896565665792, 79228162514264337593543950336, [((-1809589469317664348007394203781), (-1809589469290481737096286860447)), ((-52104800262233921978995370089), (-52104800262233921978995362910)), (1452380700554720148111249058, 1452380700554720148111258222), ((-14553218790584225337410050), (-14553218790584225337399794)), (2022300715491134789372908, 2022300715491134789382969), (4734932092866023727437, 4734932092866023736818), (7203904030409335811887, 7203904030409335820483), (145248176064553124866, 145248176064553132169), (38481253315612419743, 38481253315612425031), (1346926018892423238, 1346926018892426312), (237939774209802496, 237939774209803873), (7838116138543039, 7838116138543495), (617317293206603, 617317293206708), ((-110020266482300), (-110020266482285)), ((-6854730904276), (-6854730904275))], topAct_46, topPol_46)
private theorem topSplit_46 : checkTopSplit topNode_48 (panelShardState 44) topNode_49 = true := by decide +kernel
private theorem topLeaf_44 : followPanelPath getTree rootPanelState (panelShardPath 44) = (panelShardState 44) := by
  rw [show ((panelShardPath 44) : List Bool) = [false, true, false, true, true] ++ [false] from rfl, followPanelPath_snoc, topDesc_48]
  exact checkTopSplit_left topSplit_46
private theorem topDesc_49 : followPanelPath getTree rootPanelState [false, true, false, true, true, true] = topNode_49 := by
  rw [show ([false, true, false, true, true, true] : List Bool) = [false, true, false, true, true] ++ [true] from rfl, followPanelPath_snoc, topDesc_48]
  exact checkTopSplit_right topSplit_46
private def topAct_47 : List Nat := [5969, 6103, 6238, 6514, 6580]
private def topPol_47 : List (List Int × Iv) := [([1, (-3), 1], (198199249360738603299822257730, 198199249360738603299822257731)), ([1, (-9), 28, (-35), 15, (-1)], (2940611692929046979113398650, 2940611692929046979113398651)), ([1, (-9), 27, (-31), 12, (-1)], (3277055886590845774096796393, 3277055886590845774096796394)), ([1, (-18), 134, (-538), 1273, (-1822), 1560, (-766), 200, (-24), 1], (524116738569220911463865148, 524116738569220911463865149)), ([1, (-18), 135, (-549), 1320, (-1920), 1662, (-813), 206, (-24), 1], (501598855877185004205685546, 501598855877185004205685547)), ([1, (-18), 134, (-537), 1265, (-1798), 1526, (-743), 194, (-24), 1], (497727625911942383294946225, 497727625911942383294946226))]
private theorem topSplit_47 : checkTopSplit topNode_49 (panelShardState 45) (panelShardState 46) = true := by decide +kernel
private theorem topLeaf_45 : followPanelPath getTree rootPanelState (panelShardPath 45) = (panelShardState 45) := by
  rw [show ((panelShardPath 45) : List Bool) = [false, true, false, true, true, true] ++ [false] from rfl, followPanelPath_snoc, topDesc_49]
  exact checkTopSplit_left topSplit_47
private theorem topLeaf_46 : followPanelPath getTree rootPanelState (panelShardPath 46) = (panelShardState 46) := by
  rw [show ((panelShardPath 46) : List Bool) = [false, true, false, true, true, true] ++ [true] from rfl, followPanelPath_snoc, topDesc_49]
  exact checkTopSplit_right topSplit_47
private def topAct_48 : List Nat := [2171, 3255, 4341, 5425, 6511, 7052, 7595, 8136]
private def topPol_48 : List (List Int × Iv) := [([1, (-1)], (555222430078767166593462305990, 555222430078767166593462305991)), ([1, (-2)], (53732372853615316716153306257, 53732372853615316716153306258)), ([1, (-3), 1], (198199249360738603299822257730, 198199249360738603299822257731)), ([1, (-5), 6, (-1)], (73719312872157432581111881388, 73719312872157432581111881389)), ([1, (-7), 13, (-7), 1], (21926669494086219405746481569, 21926669494086219405746481570)), ([1, (-7), 14, (-8), 1], (22316800329448476937991410888, 22316800329448476937991410889)), ([1, (-9), 28, (-35), 15, (-1)], (2940611692929046979113398650, 2940611692929046979113398651)), ([1, (-9), 26, (-29), 11, (-1)], (837607675599386960859795713, 837607675599386960859795714)), ([1, (-9), 27, (-32), 13, (-1)], (492773656114941080269022323, 492773656114941080269022324)), ([1, (-9), 27, (-31), 12, (-1)], (3277055886590845774096796393, 3277055886590845774096796394)), ([1, (-18), 134, (-538), 1273, (-1822), 1560, (-766), 200, (-24), 1], (524116738569220911463865148, 524116738569220911463865149)), ([1, (-18), 135, (-549), 1320, (-1920), 1662, (-813), 206, (-24), 1], (501598855877185004205685546, 501598855877185004205685547)), ([1, (-18), 134, (-537), 1265, (-1798), 1526, (-743), 194, (-24), 1], (497727625911942383294946225, 497727625911942383294946226)), ([5, (-21), 27, (-11), 1], (126765060022822, 126765060022823))]
private def topNode_50 : PanelState := (4119864450741745554864285417472, 316912650057057350374175801344, [((-1173521164409701882866310808504), (-1173521164397222598568491447087)), ((-80280069543854222728239324934), (-80280069543854222728239324264)), (3173977223462556475933979704, 3173977223462556475933980351), ((-167642430282839298442629894), (-167642430282839298442628405)), (9982089928865859963049659, 9982089928865859963052730), ((-635410133256688459076431), (-635410133256688459071397)), (42232186732841543848906, 42232186732841543855349), ((-2894266162034335648103), (-2894266162034335641667)), (202919519288647951459, 202919519288647956464), ((-14440454364681606425), (-14440454364681603422)), (1024111090680656628, 1024111090680657993), ((-68771942381169768), (-68771942381169313)), (3959804503298989, 3959804503299094), ((-182061900043384), (-182061900043369)), (7414225517919, 7414225517920)], topAct_48, topPol_48)
private def topNode_51 : PanelState := (4753689750855860255612637020160, 316912650057057350374175801344, [((-1322584775860764510745536638940), (-1322584775848285226447717277523)), ((-69320284721668215001347007466), (-69320284721668215001347006796)), (2365357959959161289453164107, 2365357959959161289453164754), ((-107766531800156652330538498), (-107766531800156652330537009)), (5531873087682698388305425, 5531873087682698388308496), ((-303372233786342927387433), (-303372233786342927382399)), (17359627446356499726988, 17359627446356499733431), ((-1023328931814896557751), (-1023328931814896551315)), (61840942309235560714, 61840942309235565719), ((-3726607142035678397), (-3726607142035675394)), (258705355761626973, 258705355761628338), ((-8949722407344656), (-8949722407344201)), (1924973190693898, 1924973190694003), (25536414458362, 25536414458377), (7414225517919, 7414225517920)], topAct_48, topPol_48)
private theorem topSplit_48 : checkTopSplit topNode_41 topNode_50 topNode_51 = true := by decide +kernel
private theorem topDesc_50 : followPanelPath getTree rootPanelState [false, true, true, false] = topNode_50 := by
  rw [show ([false, true, true, false] : List Bool) = [false, true, true] ++ [false] from rfl, followPanelPath_snoc, topDesc_41]
  exact checkTopSplit_left topSplit_48
private theorem topDesc_51 : followPanelPath getTree rootPanelState [false, true, true, true] = topNode_51 := by
  rw [show ([false, true, true, true] : List Bool) = [false, true, true] ++ [true] from rfl, followPanelPath_snoc, topDesc_41]
  exact checkTopSplit_right topSplit_48
private def topAct_49 : List Nat := [4883, 5427, 5697, 5967, 6512, 6782, 7052, 7596, 7866, 8137]
private def topPol_49 : List (List Int × Iv) := [([1, (-3), 1], (198199249360738603299822257730, 198199249360738603299822257731)), ([1, (-5), 6, (-1)], (73719312872157432581111881388, 73719312872157432581111881389)), ([1, (-7), 14, (-8), 1], (22316800329448476937991410888, 22316800329448476937991410889)), ([1, (-9), 28, (-35), 15, (-1)], (2940611692929046979113398650, 2940611692929046979113398651)), ([1, (-9), 26, (-29), 11, (-1)], (837607675599386960859795713, 837607675599386960859795714)), ([1, (-9), 27, (-32), 13, (-1)], (492773656114941080269022323, 492773656114941080269022324)), ([1, (-9), 27, (-31), 12, (-1)], (3277055886590845774096796393, 3277055886590845774096796394)), ([1, (-18), 134, (-538), 1273, (-1822), 1560, (-766), 200, (-24), 1], (524116738569220911463865148, 524116738569220911463865149)), ([1, (-18), 135, (-549), 1320, (-1920), 1662, (-813), 206, (-24), 1], (501598855877185004205685546, 501598855877185004205685547)), ([1, (-18), 134, (-537), 1265, (-1798), 1526, (-743), 194, (-24), 1], (497727625911942383294946225, 497727625911942383294946226))]
private def topNode_52 : PanelState := (3961408125713216879677197516800, 158456325028528675187087900672, [((-1906063465971847423583967157689), (-1906063465917381977024637358443)), ((-107536597405183205375174633545), (-107536597405183205375174628989)), (3424529651754681835888976032, 3424529651754681835888983381), ((-131663654068687194662320089), (-131663654068687194662310634)), (8397983682897345060180471, 8397983682897345060190123), ((-456090467543460963137964), (-456090467543460963128996)), (40888810794202621124822, 40888810794202621132989), ((-2691175846338566471674), (-2691175846338566464692)), (283406298911394800820, 283406298911394805944), ((-20619666327376525147), (-20619666327376522128)), (2197501479395976970, 2197501479395978336), ((-138848880987310473), (-138848880987310018)), (11365383539387677, 11365383539387782), ((-436316525691871), (-436316525691856)), (63822461932791, 63822461932792)], topAct_49, topPol_49)
private theorem topSplit_49 : checkTopSplit topNode_50 topNode_52 (panelShardState 49) = true := by decide +kernel
private theorem topDesc_52 : followPanelPath getTree rootPanelState [false, true, true, false, false] = topNode_52 := by
  rw [show ([false, true, true, false, false] : List Bool) = [false, true, true, false] ++ [false] from rfl, followPanelPath_snoc, topDesc_50]
  exact checkTopSplit_left topSplit_49
private theorem topLeaf_49 : followPanelPath getTree rootPanelState (panelShardPath 49) = (panelShardState 49) := by
  rw [show ((panelShardPath 49) : List Bool) = [false, true, true, false] ++ [true] from rfl, followPanelPath_snoc, topDesc_50]
  exact checkTopSplit_right topSplit_49
private def topAct_50 : List Nat := [5427, 5967, 6513, 6647, 6783, 6917, 7053]
private def topPol_50 : List (List Int × Iv) := [([1, (-3), 1], (198199249360738603299822257730, 198199249360738603299822257731)), ([1, (-5), 6, (-1)], (73719312872157432581111881388, 73719312872157432581111881389)), ([1, (-9), 28, (-35), 15, (-1)], (2940611692929046979113398650, 2940611692929046979113398651)), ([1, (-9), 27, (-31), 12, (-1)], (3277055886590845774096796393, 3277055886590845774096796394)), ([1, (-18), 134, (-538), 1273, (-1822), 1560, (-766), 200, (-24), 1], (524116738569220911463865148, 524116738569220911463865149)), ([1, (-18), 135, (-549), 1320, (-1920), 1662, (-813), 206, (-24), 1], (501598855877185004205685546, 501598855877185004205685547)), ([1, (-18), 134, (-537), 1265, (-1798), 1526, (-743), 194, (-24), 1], (497727625911942383294946225, 497727625911942383294946226))]
private theorem topSplit_50 : checkTopSplit topNode_52 (panelShardState 47) (panelShardState 48) = true := by decide +kernel
private theorem topLeaf_47 : followPanelPath getTree rootPanelState (panelShardPath 47) = (panelShardState 47) := by
  rw [show ((panelShardPath 47) : List Bool) = [false, true, true, false, false] ++ [false] from rfl, followPanelPath_snoc, topDesc_52]
  exact checkTopSplit_left topSplit_50
private theorem topLeaf_48 : followPanelPath getTree rootPanelState (panelShardPath 48) = (panelShardState 48) := by
  rw [show ((panelShardPath 48) : List Bool) = [false, true, true, false, false] ++ [true] from rfl, followPanelPath_snoc, topDesc_52]
  exact checkTopSplit_right topSplit_50
private def topAct_51 : List Nat := [4883, 5697, 5967, 6512, 6782, 7052, 7596, 7866, 8137, 8407]
private def topPol_51 : List (List Int × Iv) := [([1, (-3), 1], (198199249360738603299822257730, 198199249360738603299822257731)), ([1, (-5), 6, (-1)], (73719312872157432581111881388, 73719312872157432581111881389)), ([1, (-7), 13, (-7), 1], (21926669494086219405746481569, 21926669494086219405746481570)), ([1, (-7), 14, (-8), 1], (22316800329448476937991410888, 22316800329448476937991410889)), ([1, (-9), 28, (-35), 15, (-1)], (2940611692929046979113398650, 2940611692929046979113398651)), ([1, (-9), 27, (-32), 13, (-1)], (492773656114941080269022323, 492773656114941080269022324)), ([1, (-9), 27, (-31), 12, (-1)], (3277055886590845774096796393, 3277055886590845774096796394)), ([1, (-18), 134, (-538), 1273, (-1822), 1560, (-766), 200, (-24), 1], (524116738569220911463865148, 524116738569220911463865149)), ([1, (-18), 135, (-549), 1320, (-1920), 1662, (-813), 206, (-24), 1], (501598855877185004205685546, 501598855877185004205685547)), ([1, (-18), 134, (-537), 1265, (-1798), 1526, (-743), 194, (-24), 1], (497727625911942383294946225, 497727625911942383294946226))]
private def topNode_53 : PanelState := (4595233425827331580425549119488, 158456325028528675187087900672, [((-2236014663798835431510269620214), (-2236014663768419816332510959259)), ((-93595501663660085722494496915), (-93595501663660085722494492461)), (2289899649854250572271259567, 2289899649854250572271266860), ((-82501448257286442385516813), (-82501448257286442385507456)), (3913847996352974376329887, 3913847996352974376339407), ((-211979850547849324112026), (-211979850547849324103185)), (14624009239679038159297, 14624009239679038167380), ((-958206646678436347733), (-958206646678436340787)), (84833229860061877730, 84833229860061882845), ((-5726981324583900839), (-5726981324583897821)), (632961603708230559, 632961603708231925), ((-45626808468959446), (-45626808468958991)), (7679959012380569, 7679959012380674), ((-768592115666113), (-768592115666098)), (95452237930220, 95452237930221)], topAct_51, topPol_51)
private def topNode_54 : PanelState := (4912146075884388930799724920832, 158456325028528675187087900672, [((-2414649409247406131763909123412), (-2414649409216990516586150462457)), ((-85315180602445395841209179939), (-85315180602445395841209175485)), (1874862841457700523135380560, 1874862841457700523135387853), ((-57736873507423894712409313), (-57736873507423894712399956)), (2482483619530996073780654, 2482483619530996073790174), ((-86143121688211406075724), (-86143121688211406066883)), (8672833693625494914417, 8672833693625494922500), (93336118198923797619, 93336118198923804565), (82970001704753716634, 82970001704753721749), (7733439115740988963, 7733439115740991981), (1426905278705973972, 1426905278705975338), (176848384593152650, 176848384593153105), (22441178611662088, 22441178611662193), (1904070546380061, 1904070546380076), (95452237930220, 95452237930221)], topAct_51, topPol_51)
private theorem topSplit_51 : checkTopSplit topNode_51 topNode_53 topNode_54 = true := by decide +kernel
private theorem topDesc_53 : followPanelPath getTree rootPanelState [false, true, true, true, false] = topNode_53 := by
  rw [show ([false, true, true, true, false] : List Bool) = [false, true, true, true] ++ [false] from rfl, followPanelPath_snoc, topDesc_51]
  exact checkTopSplit_left topSplit_51
private theorem topDesc_54 : followPanelPath getTree rootPanelState [false, true, true, true, true] = topNode_54 := by
  rw [show ([false, true, true, true, true] : List Bool) = [false, true, true, true] ++ [true] from rfl, followPanelPath_snoc, topDesc_51]
  exact checkTopSplit_right topSplit_51
private def topAct_52 : List Nat := [5967, 6513, 6647, 6783, 6917, 7053, 7323, 7597, 7731]
private def topPol_52 : List (List Int × Iv) := [([1, (-5), 6, (-1)], (73719312872157432581111881388, 73719312872157432581111881389)), ([1, (-7), 14, (-8), 1], (22316800329448476937991410888, 22316800329448476937991410889)), ([1, (-9), 28, (-35), 15, (-1)], (2940611692929046979113398650, 2940611692929046979113398651)), ([1, (-18), 134, (-538), 1273, (-1822), 1560, (-766), 200, (-24), 1], (524116738569220911463865148, 524116738569220911463865149)), ([1, (-18), 135, (-549), 1320, (-1920), 1662, (-813), 206, (-24), 1], (501598855877185004205685546, 501598855877185004205685547)), ([1, (-18), 134, (-537), 1265, (-1798), 1526, (-743), 194, (-24), 1], (497727625911942383294946225, 497727625911942383294946226))]
private theorem topSplit_52 : checkTopSplit topNode_53 (panelShardState 50) (panelShardState 51) = true := by decide +kernel
private theorem topLeaf_50 : followPanelPath getTree rootPanelState (panelShardPath 50) = (panelShardState 50) := by
  rw [show ((panelShardPath 50) : List Bool) = [false, true, true, true, false] ++ [false] from rfl, followPanelPath_snoc, topDesc_53]
  exact checkTopSplit_left topSplit_52
private theorem topLeaf_51 : followPanelPath getTree rootPanelState (panelShardPath 51) = (panelShardState 51) := by
  rw [show ((panelShardPath 51) : List Bool) = [false, true, true, true, false] ++ [true] from rfl, followPanelPath_snoc, topDesc_53]
  exact checkTopSplit_right topSplit_52
private def topAct_53 : List Nat := [6513, 6647, 6783, 6917, 7053, 7323, 7597, 7731, 7866]
private def topPol_53 : List (List Int × Iv) := [([1, (-5), 6, (-1)], (73719312872157432581111881388, 73719312872157432581111881389)), ([1, (-7), 14, (-8), 1], (22316800329448476937991410888, 22316800329448476937991410889)), ([1, (-9), 28, (-35), 15, (-1)], (2940611692929046979113398650, 2940611692929046979113398651)), ([1, (-9), 27, (-31), 12, (-1)], (3277055886590845774096796393, 3277055886590845774096796394)), ([1, (-18), 134, (-538), 1273, (-1822), 1560, (-766), 200, (-24), 1], (524116738569220911463865148, 524116738569220911463865149)), ([1, (-18), 135, (-549), 1320, (-1920), 1662, (-813), 206, (-24), 1], (501598855877185004205685546, 501598855877185004205685547)), ([1, (-18), 134, (-537), 1265, (-1798), 1526, (-743), 194, (-24), 1], (497727625911942383294946225, 497727625911942383294946226))]
private theorem topSplit_53 : checkTopSplit topNode_54 (panelShardState 52) (panelShardState 53) = true := by decide +kernel
private theorem topLeaf_52 : followPanelPath getTree rootPanelState (panelShardPath 52) = (panelShardState 52) := by
  rw [show ((panelShardPath 52) : List Bool) = [false, true, true, true, true] ++ [false] from rfl, followPanelPath_snoc, topDesc_54]
  exact checkTopSplit_left topSplit_53
private theorem topLeaf_53 : followPanelPath getTree rootPanelState (panelShardPath 53) = (panelShardState 53) := by
  rw [show ((panelShardPath 53) : List Bool) = [false, true, true, true, true] ++ [true] from rfl, followPanelPath_snoc, topDesc_54]
  exact checkTopSplit_right topSplit_53
private def topAct_54 : List Nat := [1, 4339]
private def topPol_54 : List (List Int × Iv) := [([1, 0], (638172328005558954177968280086, 638172328005558954177968280087)), ([1, (-1)], (555222430078767166593462305990, 555222430078767166593462305991)), ([1, (-2)], (53732372853615316716153306257, 53732372853615316716153306258)), ([1, (-3), 1], (198199249360738603299822257730, 198199249360738603299822257731)), ([1, (-5), 6, (-1)], (73719312872157432581111881388, 73719312872157432581111881389)), ([1, (-7), 13, (-7), 1], (21926669494086219405746481569, 21926669494086219405746481570)), ([1, (-7), 14, (-8), 1], (22316800329448476937991410888, 22316800329448476937991410889)), ([1, (-9), 28, (-35), 15, (-1)], (2940611692929046979113398650, 2940611692929046979113398651)), ([1, (-9), 26, (-29), 11, (-1)], (837607675599386960859795713, 837607675599386960859795714)), ([1, (-9), 27, (-32), 13, (-1)], (492773656114941080269022323, 492773656114941080269022324)), ([1, (-9), 27, (-31), 12, (-1)], (3277055886590845774096796393, 3277055886590845774096796394)), ([1, (-18), 134, (-538), 1273, (-1822), 1560, (-766), 200, (-24), 1], (524116738569220911463865148, 524116738569220911463865149)), ([1, (-18), 135, (-549), 1320, (-1920), 1662, (-813), 206, (-24), 1], (501598855877185004205685546, 501598855877185004205685547)), ([1, (-18), 134, (-537), 1265, (-1798), 1526, (-743), 194, (-24), 1], (497727625911942383294946225, 497727625911942383294946226)), ([5, (-21), 27, (-11), 1], (126765060022822, 126765060022823)), ([1, (-6), 8, (-1)], (126765060022822, 126765060022823))]
private def topNode_55 : PanelState := (6338253001141147007483516026880, 1267650600228229401496703205376, [((-947756640176634713317), (-947754303707694208144)), ((-25625763020277055133), (-25625763020277055096)), (2590080952302045906, 2590080952302045990), ((-348906689027061686), (-348906689027061560)), (52669697195838888, 52669697195839014), ((-8288439852767561), (-8288439852767477)), (1243350526671682, 1243350526671718), ((-149902552163281), (-149902552163272)), (10131070906967, 10131070906968), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], topAct_54, topPol_54)
private theorem topSplit_54 : checkTopSplit topNode_2 topNode_55 (panelShardState 63) = true := by decide +kernel
private theorem topDesc_55 : followPanelPath getTree rootPanelState [true, false] = topNode_55 := by
  rw [show ([true, false] : List Bool) = [true] ++ [false] from rfl, followPanelPath_snoc, topDesc_2]
  exact checkTopSplit_left topSplit_54
private theorem topLeaf_63 : followPanelPath getTree rootPanelState (panelShardPath 63) = (panelShardState 63) := by
  rw [show ((panelShardPath 63) : List Bool) = [true] ++ [true] from rfl, followPanelPath_snoc, topDesc_2]
  exact checkTopSplit_right topSplit_54
private def topAct_55 : List Nat := [1, 4340, 6510, 7594]
private def topNode_56 : PanelState := (5704427701027032306735164424192, 633825300114114700748351602688, [((-934249053584431988936), (-934246717115491483688)), ((-14253349566204316144), (-14253349566204315955)), (801018632116122361, 801018632116122589), ((-59802650071785353), (-59802650071785150)), (4922094275231745, 4922094275231894), ((-402387416499695), (-402387416499608)), (28733233681110, 28733233681146), ((-1487709654624), (-1487709654615)), (39574495730, 39574495731), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], topAct_55, topPol_54)
private def topNode_57 : PanelState := (6972078301255261708231867629568, 633825300114114700748351602688, [((-959962563646683984979), (-959960227177743479731)), ((-11636700003888668086), (-11636700003888667897)), (534109153662917872, 534109153662918100), ((-32686275051174241), (-32686275051174038)), (2249978863027610, 2249978863027759), ((-164826849226933), (-164826849226846)), (12337642038253, 12337642038289), ((-854517722936), (-854517722927)), (39574495730, 39574495731), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], topAct_55, topPol_54)
private theorem topSplit_55 : checkTopSplit topNode_55 topNode_56 topNode_57 = true := by decide +kernel
private theorem topDesc_56 : followPanelPath getTree rootPanelState [true, false, false] = topNode_56 := by
  rw [show ([true, false, false] : List Bool) = [true, false] ++ [false] from rfl, followPanelPath_snoc, topDesc_55]
  exact checkTopSplit_left topSplit_55
private theorem topDesc_57 : followPanelPath getTree rootPanelState [true, false, true] = topNode_57 := by
  rw [show ([true, false, true] : List Bool) = [true, false] ++ [true] from rfl, followPanelPath_snoc, topDesc_55]
  exact checkTopSplit_right topSplit_55
private def topAct_56 : List Nat := [3255, 4341, 5425, 6511, 7052, 7595, 8136]
private def topPol_56 : List (List Int × Iv) := [([1, (-3), 1], (198199249360738603299822257730, 198199249360738603299822257731)), ([1, (-5), 6, (-1)], (73719312872157432581111881388, 73719312872157432581111881389)), ([1, (-7), 13, (-7), 1], (21926669494086219405746481569, 21926669494086219405746481570)), ([1, (-7), 14, (-8), 1], (22316800329448476937991410888, 22316800329448476937991410889)), ([1, (-9), 28, (-35), 15, (-1)], (2940611692929046979113398650, 2940611692929046979113398651)), ([1, (-9), 26, (-29), 11, (-1)], (837607675599386960859795713, 837607675599386960859795714)), ([1, (-9), 27, (-32), 13, (-1)], (492773656114941080269022323, 492773656114941080269022324)), ([1, (-9), 27, (-31), 12, (-1)], (3277055886590845774096796393, 3277055886590845774096796394)), ([1, (-18), 134, (-538), 1273, (-1822), 1560, (-766), 200, (-24), 1], (524116738569220911463865148, 524116738569220911463865149)), ([1, (-18), 135, (-549), 1320, (-1920), 1662, (-813), 206, (-24), 1], (501598855877185004205685546, 501598855877185004205685547)), ([1, (-18), 134, (-537), 1265, (-1798), 1526, (-743), 194, (-24), 1], (497727625911942383294946225, 497727625911942383294946226)), ([1, (-6), 8, (-1)], (126765060022822, 126765060022823))]
private def topNode_58 : PanelState := (5387515050969974956360988622848, 316912650057057350374175801344, [((-2395860918643688681222070758679), (-2395860918633444930790756641067)), ((-122829175637959971776354924784), (-122829175637959971776354923870)), (4259350669064676618188418195, 4259350669064676618188418894), ((-203078801084568641976842744), (-203078801084568641976841282)), (11301846438719843900638941, 11301846438719843900641969), ((-700582482965038023400048), (-700582482965038023395040)), (47499445428532667064800, 47499445428532667071235), ((-3488354810646327449500), (-3488354810646327443065)), (274761714879488366212, 274761714879488371217), ((-22732949860325277333), (-22732949860325274330)), (1864572040430447408, 1864572040430448773), ((-131134589738191222), (-131134589738190767)), (5625153872981029, 5625153872981134), ((-15258832569080), (-15258832569065)), (577460300818, 577460300819)], topAct_56, topPol_56)
private def topNode_59 : PanelState := (6021340351084089657109340225536, 316912650057057350374175801344, [((-2625945432929958266495062783099), (-2625945432919714516063748665487)), ((-107915311790461254694703271146), (-107915311790461254694703270232)), (3265537055547530526038037221, 3265537055547530526038037920), ((-134647005383672726925787272), (-134647005383672726925785810)), (6405551403237516164090747, 6405551403237516164093775), ((-334622979033079670041792), (-334622979033079670036784)), (18815257581382101911205, 18815257581382101917640), ((-1126971837736696478812), (-1126971837736696472377)), (72127708380322337587, 72127708380322342592), ((-4528414605550183889), (-4528414605550180886)), (438988083917122261, 438988083917123626), (789911847787586, 789911847788041), (5438619775683078, 5438619775683183), (910055853838, 910055853853), (577460300818, 577460300819)], topAct_56, topPol_56)
private theorem topSplit_56 : checkTopSplit topNode_56 topNode_58 topNode_59 = true := by decide +kernel
private theorem topDesc_58 : followPanelPath getTree rootPanelState [true, false, false, false] = topNode_58 := by
  rw [show ([true, false, false, false] : List Bool) = [true, false, false] ++ [false] from rfl, followPanelPath_snoc, topDesc_56]
  exact checkTopSplit_left topSplit_56
private theorem topDesc_59 : followPanelPath getTree rootPanelState [true, false, false, true] = topNode_59 := by
  rw [show ([true, false, false, true] : List Bool) = [true, false, false] ++ [true] from rfl, followPanelPath_snoc, topDesc_56]
  exact checkTopSplit_right topSplit_56
private def topAct_57 : List Nat := [5967, 6512, 6782, 7052, 7596, 7866, 8137, 8407]
private def topNode_60 : PanelState := (5229058725941446281173900722176, 158456325028528675187087900672, [((-2653382477131655024690366464991), (-2653382477106336412200868068347)), ((-85180661258216846034801874195), (-85180661258216846034801869652)), (1759607427031359029859014095, 1759607427031359029859021376), ((-52383766346570991683049793), (-52383766346570991683040399)), (1904254649354043721598801, 1904254649354043721608424), ((-79819085560843624712463), (-79819085560843624703503)), (3727122992426011920779, 3727122992426011928945), ((-188811451838141131778), (-188811451838141124796)), (10153046038903600158, 10153046038903605282), ((-568412469127977309), (-568412469127974290)), (32512268018900865, 32512268018902231), ((-1862584571911447), (-1862584571910992)), (104118432130153, 104118432130258), ((-5216806351085), (-5216806351070)), (229979431427, 229979431428)], topAct_57, topPol_56)
private def topNode_61 : PanelState := (5545971375998503631548076523520, 158456325028528675187087900672, [((-2817096309501060358870483228288), (-2817096309475741746380984831644)), ((-78715645869344797029701361205), (-78715645869344797029701356662)), (1485404945308007874089676571, 1485404945308007874089683852), ((-39836317750952801316853445), (-39836317750952801316844051)), (1286273348428080474338107, 1286273348428080474347730), ((-47334948436796121390115), (-47334948436796121381155)), (1925823501376203642377, 1925823501376203650543), ((-84669903964142188394), (-84669903964142181412)), (3969187439672870547, 3969187439672875671), ((-189634136382608199), (-189634136382605180)), (10769971161705808, 10769971161707174), ((-321685678005815), (-321685678005360)), (52193980041748, 52193980041853), (1222617728885, 1222617728900), (229979431427, 229979431428)], topAct_57, topPol_56)
private theorem topSplit_57 : checkTopSplit topNode_58 topNode_60 topNode_61 = true := by decide +kernel
private theorem topDesc_60 : followPanelPath getTree rootPanelState [true, false, false, false, false] = topNode_60 := by
  rw [show ([true, false, false, false, false] : List Bool) = [true, false, false, false] ++ [false] from rfl, followPanelPath_snoc, topDesc_58]
  exact checkTopSplit_left topSplit_57
private theorem topDesc_61 : followPanelPath getTree rootPanelState [true, false, false, false, true] = topNode_61 := by
  rw [show ([true, false, false, false, true] : List Bool) = [true, false, false, false] ++ [true] from rfl, followPanelPath_snoc, topDesc_58]
  exact checkTopSplit_right topSplit_57
private def topAct_58 : List Nat := [6783, 6917, 7053, 7323, 7597, 7731, 7866, 8138, 8272]
private def topPol_58 : List (List Int × Iv) := [([1, (-5), 6, (-1)], (73719312872157432581111881388, 73719312872157432581111881389)), ([1, (-7), 13, (-7), 1], (21926669494086219405746481569, 21926669494086219405746481570)), ([1, (-7), 14, (-8), 1], (22316800329448476937991410888, 22316800329448476937991410889)), ([1, (-9), 28, (-35), 15, (-1)], (2940611692929046979113398650, 2940611692929046979113398651)), ([1, (-9), 27, (-32), 13, (-1)], (492773656114941080269022323, 492773656114941080269022324)), ([1, (-9), 27, (-31), 12, (-1)], (3277055886590845774096796393, 3277055886590845774096796394)), ([1, (-18), 134, (-538), 1273, (-1822), 1560, (-766), 200, (-24), 1], (524116738569220911463865148, 524116738569220911463865149)), ([1, (-18), 135, (-549), 1320, (-1920), 1662, (-813), 206, (-24), 1], (501598855877185004205685546, 501598855877185004205685547)), ([1, (-18), 134, (-537), 1265, (-1798), 1526, (-743), 194, (-24), 1], (497727625911942383294946225, 497727625911942383294946226)), ([1, (-6), 8, (-1)], (126765060022822, 126765060022823))]
private theorem topSplit_58 : checkTopSplit topNode_60 (panelShardState 54) (panelShardState 55) = true := by decide +kernel
private theorem topLeaf_54 : followPanelPath getTree rootPanelState (panelShardPath 54) = (panelShardState 54) := by
  rw [show ((panelShardPath 54) : List Bool) = [true, false, false, false, false] ++ [false] from rfl, followPanelPath_snoc, topDesc_60]
  exact checkTopSplit_left topSplit_58
private theorem topLeaf_55 : followPanelPath getTree rootPanelState (panelShardPath 55) = (panelShardState 55) := by
  rw [show ((panelShardPath 55) : List Bool) = [true, false, false, false, false] ++ [true] from rfl, followPanelPath_snoc, topDesc_60]
  exact checkTopSplit_right topSplit_58
private def topAct_59 : List Nat := [7053, 7323, 7597, 7731, 7866, 8138, 8272, 8408]
private def topPol_59 : List (List Int × Iv) := [([1, (-7), 13, (-7), 1], (21926669494086219405746481569, 21926669494086219405746481570)), ([1, (-7), 14, (-8), 1], (22316800329448476937991410888, 22316800329448476937991410889)), ([1, (-9), 28, (-35), 15, (-1)], (2940611692929046979113398650, 2940611692929046979113398651)), ([1, (-9), 26, (-29), 11, (-1)], (837607675599386960859795713, 837607675599386960859795714)), ([1, (-9), 27, (-32), 13, (-1)], (492773656114941080269022323, 492773656114941080269022324)), ([1, (-9), 27, (-31), 12, (-1)], (3277055886590845774096796393, 3277055886590845774096796394)), ([1, (-18), 134, (-538), 1273, (-1822), 1560, (-766), 200, (-24), 1], (524116738569220911463865148, 524116738569220911463865149)), ([1, (-18), 135, (-549), 1320, (-1920), 1662, (-813), 206, (-24), 1], (501598855877185004205685546, 501598855877185004205685547)), ([1, (-18), 134, (-537), 1265, (-1798), 1526, (-743), 194, (-24), 1], (497727625911942383294946225, 497727625911942383294946226))]
private theorem topSplit_59 : checkTopSplit topNode_61 (panelShardState 56) (panelShardState 57) = true := by decide +kernel
private theorem topLeaf_56 : followPanelPath getTree rootPanelState (panelShardPath 56) = (panelShardState 56) := by
  rw [show ((panelShardPath 56) : List Bool) = [true, false, false, false, true] ++ [false] from rfl, followPanelPath_snoc, topDesc_61]
  exact checkTopSplit_left topSplit_59
private theorem topLeaf_57 : followPanelPath getTree rootPanelState (panelShardPath 57) = (panelShardState 57) := by
  rw [show ((panelShardPath 57) : List Bool) = [true, false, false, false, true] ++ [true] from rfl, followPanelPath_snoc, topDesc_61]
  exact checkTopSplit_right topSplit_59
private def topAct_60 : List Nat := [6512, 6782, 7052, 7596, 7866, 8137, 8407]
private def topPol_60 : List (List Int × Iv) := [([1, (-5), 6, (-1)], (73719312872157432581111881388, 73719312872157432581111881389)), ([1, (-7), 13, (-7), 1], (21926669494086219405746481569, 21926669494086219405746481570)), ([1, (-7), 14, (-8), 1], (22316800329448476937991410888, 22316800329448476937991410889)), ([1, (-9), 28, (-35), 15, (-1)], (2940611692929046979113398650, 2940611692929046979113398651)), ([1, (-9), 26, (-29), 11, (-1)], (837607675599386960859795713, 837607675599386960859795714)), ([1, (-9), 27, (-32), 13, (-1)], (492773656114941080269022323, 492773656114941080269022324)), ([1, (-9), 27, (-31), 12, (-1)], (3277055886590845774096796393, 3277055886590845774096796394)), ([1, (-18), 134, (-538), 1273, (-1822), 1560, (-766), 200, (-24), 1], (524116738569220911463865148, 524116738569220911463865149)), ([1, (-18), 135, (-549), 1320, (-1920), 1662, (-813), 206, (-24), 1], (501598855877185004205685546, 501598855877185004205685547)), ([1, (-18), 134, (-537), 1265, (-1798), 1526, (-743), 194, (-24), 1], (497727625911942383294946225, 497727625911942383294946226))]
private def topNode_62 : PanelState := (5862884026055560981922252324864, 158456325028528675187087900672, [((-3418885590567002014647002417302), (-3418885590544589209723982919614)), ((-94795051673566360868157004309), (-94795051673566360868156999738)), (1867727902755636435011159148, 1867727902755636435011166439), ((-54807991010586709909768924), (-54807991010586709909759531)), (2018236745619857749668156, 2018236745619857749677765), ((-86977259610577505754777), (-86977259610577505745831)), (4187842514876535428267, 4187842514876535436427), ((-217711191898520768351), (-217711191898520761370)), (11792337913304497290, 11792337913304502414), ((-589442660698158455), (-589442660698155436)), (10230957953292680, 10230957953294046), (1867904602668463, 1867904602668918), (753475466741139, 753475466741244), ((-360184553207830), (-360184553207815)), (43949228791148, 43949228791149)], topAct_60, topPol_60)
private theorem topSplit_60 : checkTopSplit topNode_59 topNode_62 (panelShardState 60) = true := by decide +kernel
private theorem topDesc_62 : followPanelPath getTree rootPanelState [true, false, false, true, false] = topNode_62 := by
  rw [show ([true, false, false, true, false] : List Bool) = [true, false, false, true] ++ [false] from rfl, followPanelPath_snoc, topDesc_59]
  exact checkTopSplit_left topSplit_60
private theorem topLeaf_60 : followPanelPath getTree rootPanelState (panelShardPath 60) = (panelShardState 60) := by
  rw [show ((panelShardPath 60) : List Bool) = [true, false, false, true] ++ [true] from rfl, followPanelPath_snoc, topDesc_59]
  exact checkTopSplit_right topSplit_60
private def topAct_61 : List Nat := [7053, 7323, 7597, 7731, 7866, 8138, 8272, 8408, 8543]
private def topPol_61 : List (List Int × Iv) := [([1, (-7), 13, (-7), 1], (21926669494086219405746481569, 21926669494086219405746481570)), ([1, (-7), 14, (-8), 1], (22316800329448476937991410888, 22316800329448476937991410889)), ([1, (-9), 28, (-35), 15, (-1)], (2940611692929046979113398650, 2940611692929046979113398651)), ([1, (-9), 26, (-29), 11, (-1)], (837607675599386960859795713, 837607675599386960859795714)), ([1, (-9), 27, (-32), 13, (-1)], (492773656114941080269022323, 492773656114941080269022324)), ([1, (-9), 27, (-31), 12, (-1)], (3277055886590845774096796393, 3277055886590845774096796394)), ([1, (-18), 134, (-538), 1273, (-1822), 1560, (-766), 200, (-24), 1], (524116738569220911463865148, 524116738569220911463865149)), ([1, (-18), 135, (-549), 1320, (-1920), 1662, (-813), 206, (-24), 1], (501598855877185004205685546, 501598855877185004205685547)), ([1, (-18), 134, (-537), 1265, (-1798), 1526, (-743), 194, (-24), 1], (497727625911942383294946225, 497727625911942383294946226))]
private theorem topSplit_61 : checkTopSplit topNode_62 (panelShardState 58) (panelShardState 59) = true := by decide +kernel
private theorem topLeaf_58 : followPanelPath getTree rootPanelState (panelShardPath 58) = (panelShardState 58) := by
  rw [show ((panelShardPath 58) : List Bool) = [true, false, false, true, false] ++ [false] from rfl, followPanelPath_snoc, topDesc_62]
  exact checkTopSplit_left topSplit_61
private theorem topLeaf_59 : followPanelPath getTree rootPanelState (panelShardPath 59) = (panelShardState 59) := by
  rw [show ((panelShardPath 59) : List Bool) = [true, false, false, true, false] ++ [true] from rfl, followPanelPath_snoc, topDesc_62]
  exact checkTopSplit_right topSplit_61
private def topAct_62 : List Nat := [5425, 6511, 7052, 7595, 8136]
private def topPol_62 : List (List Int × Iv) := [([1, (-3), 1], (198199249360738603299822257730, 198199249360738603299822257731)), ([1, (-5), 6, (-1)], (73719312872157432581111881388, 73719312872157432581111881389)), ([1, (-7), 13, (-7), 1], (21926669494086219405746481569, 21926669494086219405746481570)), ([1, (-7), 14, (-8), 1], (22316800329448476937991410888, 22316800329448476937991410889)), ([1, (-9), 28, (-35), 15, (-1)], (2940611692929046979113398650, 2940611692929046979113398651)), ([1, (-9), 26, (-29), 11, (-1)], (837607675599386960859795713, 837607675599386960859795714)), ([1, (-9), 27, (-32), 13, (-1)], (492773656114941080269022323, 492773656114941080269022324)), ([1, (-9), 27, (-31), 12, (-1)], (3277055886590845774096796393, 3277055886590845774096796394)), ([1, (-18), 134, (-538), 1273, (-1822), 1560, (-766), 200, (-24), 1], (524116738569220911463865148, 524116738569220911463865149)), ([1, (-18), 135, (-549), 1320, (-1920), 1662, (-813), 206, (-24), 1], (501598855877185004205685546, 501598855877185004205685547)), ([1, (-18), 134, (-537), 1265, (-1798), 1526, (-743), 194, (-24), 1], (497727625911942383294946225, 497727625911942383294946226))]
private theorem topSplit_62 : checkTopSplit topNode_57 (panelShardState 61) (panelShardState 62) = true := by decide +kernel
private theorem topLeaf_61 : followPanelPath getTree rootPanelState (panelShardPath 61) = (panelShardState 61) := by
  rw [show ((panelShardPath 61) : List Bool) = [true, false, true] ++ [false] from rfl, followPanelPath_snoc, topDesc_57]
  exact checkTopSplit_left topSplit_62
private theorem topLeaf_62 : followPanelPath getTree rootPanelState (panelShardPath 62) = (panelShardState 62) := by
  rw [show ((panelShardPath 62) : List Bool) = [true, false, true] ++ [true] from rfl, followPanelPath_snoc, topDesc_57]
  exact checkTopSplit_right topSplit_62

theorem panelShard_desc (i : Nat) (hi : i < 64) :
    followPanelPath getTree rootPanelState (panelShardPath i) = panelShardState i := by
  by_cases h0_32 : i < 32
  ·
    by_cases h0_16 : i < 16
    ·
      by_cases h0_8 : i < 8
      ·
        by_cases h0_4 : i < 4
        ·
          by_cases h0_2 : i < 2
          ·
            by_cases h0_1 : i < 1
            ·
              have hEq : i = 0 := by omega
              subst hEq; exact topLeaf_0
            ·
              have hEq : i = 1 := by omega
              subst hEq; exact topLeaf_1
          ·
            by_cases h2_3 : i < 3
            ·
              have hEq : i = 2 := by omega
              subst hEq; exact topLeaf_2
            ·
              have hEq : i = 3 := by omega
              subst hEq; exact topLeaf_3
        ·
          by_cases h4_6 : i < 6
          ·
            by_cases h4_5 : i < 5
            ·
              have hEq : i = 4 := by omega
              subst hEq; exact topLeaf_4
            ·
              have hEq : i = 5 := by omega
              subst hEq; exact topLeaf_5
          ·
            by_cases h6_7 : i < 7
            ·
              have hEq : i = 6 := by omega
              subst hEq; exact topLeaf_6
            ·
              have hEq : i = 7 := by omega
              subst hEq; exact topLeaf_7
      ·
        by_cases h8_12 : i < 12
        ·
          by_cases h8_10 : i < 10
          ·
            by_cases h8_9 : i < 9
            ·
              have hEq : i = 8 := by omega
              subst hEq; exact topLeaf_8
            ·
              have hEq : i = 9 := by omega
              subst hEq; exact topLeaf_9
          ·
            by_cases h10_11 : i < 11
            ·
              have hEq : i = 10 := by omega
              subst hEq; exact topLeaf_10
            ·
              have hEq : i = 11 := by omega
              subst hEq; exact topLeaf_11
        ·
          by_cases h12_14 : i < 14
          ·
            by_cases h12_13 : i < 13
            ·
              have hEq : i = 12 := by omega
              subst hEq; exact topLeaf_12
            ·
              have hEq : i = 13 := by omega
              subst hEq; exact topLeaf_13
          ·
            by_cases h14_15 : i < 15
            ·
              have hEq : i = 14 := by omega
              subst hEq; exact topLeaf_14
            ·
              have hEq : i = 15 := by omega
              subst hEq; exact topLeaf_15
    ·
      by_cases h16_24 : i < 24
      ·
        by_cases h16_20 : i < 20
        ·
          by_cases h16_18 : i < 18
          ·
            by_cases h16_17 : i < 17
            ·
              have hEq : i = 16 := by omega
              subst hEq; exact topLeaf_16
            ·
              have hEq : i = 17 := by omega
              subst hEq; exact topLeaf_17
          ·
            by_cases h18_19 : i < 19
            ·
              have hEq : i = 18 := by omega
              subst hEq; exact topLeaf_18
            ·
              have hEq : i = 19 := by omega
              subst hEq; exact topLeaf_19
        ·
          by_cases h20_22 : i < 22
          ·
            by_cases h20_21 : i < 21
            ·
              have hEq : i = 20 := by omega
              subst hEq; exact topLeaf_20
            ·
              have hEq : i = 21 := by omega
              subst hEq; exact topLeaf_21
          ·
            by_cases h22_23 : i < 23
            ·
              have hEq : i = 22 := by omega
              subst hEq; exact topLeaf_22
            ·
              have hEq : i = 23 := by omega
              subst hEq; exact topLeaf_23
      ·
        by_cases h24_28 : i < 28
        ·
          by_cases h24_26 : i < 26
          ·
            by_cases h24_25 : i < 25
            ·
              have hEq : i = 24 := by omega
              subst hEq; exact topLeaf_24
            ·
              have hEq : i = 25 := by omega
              subst hEq; exact topLeaf_25
          ·
            by_cases h26_27 : i < 27
            ·
              have hEq : i = 26 := by omega
              subst hEq; exact topLeaf_26
            ·
              have hEq : i = 27 := by omega
              subst hEq; exact topLeaf_27
        ·
          by_cases h28_30 : i < 30
          ·
            by_cases h28_29 : i < 29
            ·
              have hEq : i = 28 := by omega
              subst hEq; exact topLeaf_28
            ·
              have hEq : i = 29 := by omega
              subst hEq; exact topLeaf_29
          ·
            by_cases h30_31 : i < 31
            ·
              have hEq : i = 30 := by omega
              subst hEq; exact topLeaf_30
            ·
              have hEq : i = 31 := by omega
              subst hEq; exact topLeaf_31
  ·
    by_cases h32_48 : i < 48
    ·
      by_cases h32_40 : i < 40
      ·
        by_cases h32_36 : i < 36
        ·
          by_cases h32_34 : i < 34
          ·
            by_cases h32_33 : i < 33
            ·
              have hEq : i = 32 := by omega
              subst hEq; exact topLeaf_32
            ·
              have hEq : i = 33 := by omega
              subst hEq; exact topLeaf_33
          ·
            by_cases h34_35 : i < 35
            ·
              have hEq : i = 34 := by omega
              subst hEq; exact topLeaf_34
            ·
              have hEq : i = 35 := by omega
              subst hEq; exact topLeaf_35
        ·
          by_cases h36_38 : i < 38
          ·
            by_cases h36_37 : i < 37
            ·
              have hEq : i = 36 := by omega
              subst hEq; exact topLeaf_36
            ·
              have hEq : i = 37 := by omega
              subst hEq; exact topLeaf_37
          ·
            by_cases h38_39 : i < 39
            ·
              have hEq : i = 38 := by omega
              subst hEq; exact topLeaf_38
            ·
              have hEq : i = 39 := by omega
              subst hEq; exact topLeaf_39
      ·
        by_cases h40_44 : i < 44
        ·
          by_cases h40_42 : i < 42
          ·
            by_cases h40_41 : i < 41
            ·
              have hEq : i = 40 := by omega
              subst hEq; exact topLeaf_40
            ·
              have hEq : i = 41 := by omega
              subst hEq; exact topLeaf_41
          ·
            by_cases h42_43 : i < 43
            ·
              have hEq : i = 42 := by omega
              subst hEq; exact topLeaf_42
            ·
              have hEq : i = 43 := by omega
              subst hEq; exact topLeaf_43
        ·
          by_cases h44_46 : i < 46
          ·
            by_cases h44_45 : i < 45
            ·
              have hEq : i = 44 := by omega
              subst hEq; exact topLeaf_44
            ·
              have hEq : i = 45 := by omega
              subst hEq; exact topLeaf_45
          ·
            by_cases h46_47 : i < 47
            ·
              have hEq : i = 46 := by omega
              subst hEq; exact topLeaf_46
            ·
              have hEq : i = 47 := by omega
              subst hEq; exact topLeaf_47
    ·
      by_cases h48_56 : i < 56
      ·
        by_cases h48_52 : i < 52
        ·
          by_cases h48_50 : i < 50
          ·
            by_cases h48_49 : i < 49
            ·
              have hEq : i = 48 := by omega
              subst hEq; exact topLeaf_48
            ·
              have hEq : i = 49 := by omega
              subst hEq; exact topLeaf_49
          ·
            by_cases h50_51 : i < 51
            ·
              have hEq : i = 50 := by omega
              subst hEq; exact topLeaf_50
            ·
              have hEq : i = 51 := by omega
              subst hEq; exact topLeaf_51
        ·
          by_cases h52_54 : i < 54
          ·
            by_cases h52_53 : i < 53
            ·
              have hEq : i = 52 := by omega
              subst hEq; exact topLeaf_52
            ·
              have hEq : i = 53 := by omega
              subst hEq; exact topLeaf_53
          ·
            by_cases h54_55 : i < 55
            ·
              have hEq : i = 54 := by omega
              subst hEq; exact topLeaf_54
            ·
              have hEq : i = 55 := by omega
              subst hEq; exact topLeaf_55
      ·
        by_cases h56_60 : i < 60
        ·
          by_cases h56_58 : i < 58
          ·
            by_cases h56_57 : i < 57
            ·
              have hEq : i = 56 := by omega
              subst hEq; exact topLeaf_56
            ·
              have hEq : i = 57 := by omega
              subst hEq; exact topLeaf_57
          ·
            by_cases h58_59 : i < 59
            ·
              have hEq : i = 58 := by omega
              subst hEq; exact topLeaf_58
            ·
              have hEq : i = 59 := by omega
              subst hEq; exact topLeaf_59
        ·
          by_cases h60_62 : i < 62
          ·
            by_cases h60_61 : i < 61
            ·
              have hEq : i = 60 := by omega
              subst hEq; exact topLeaf_60
            ·
              have hEq : i = 61 := by omega
              subst hEq; exact topLeaf_61
          ·
            by_cases h62_63 : i < 63
            ·
              have hEq : i = 62 := by omega
              subst hEq; exact topLeaf_62
            ·
              have hEq : i = 63 := by omega
              subst hEq; exact topLeaf_63

def checkPanelTopTile : Nat → Bool
  | 0 => true
  | n + 1 =>
    let st := panelShardState n
    let path := panelShardPath n
    let okLen := decide (path.length ≤ 12)
    let okTile :=
      if n == 63 then
        decide (st.1 + st.2.1 = 8 * SI)
      else
        let stNext := panelShardState (n + 1)
        decide (st.1 + st.2.1 = stNext.1 - stNext.2.1)
    okLen && okTile && checkPanelTopTile n

theorem panelTop_root_tree : (getTree 0).1.1 = 0 ∧ (getTree 0).1.2.1 = N_SEGS := by decide +kernel
theorem panelTop_start_zero : panel00_mP - panel00_hP = 0 := by decide +kernel
theorem panelTop_tile_ok : checkPanelTopTile 64 = true := by decide +kernel

theorem panelShard_ok (i : Nat) (hi : i < 64) :
    let st := panelShardState i
    (verifyPanelTreeFast getTree getKS getHeight st.2.2.2.2 cBaseIv N_SEGS 28
      st.1 st.2.1 st.2.2.1 st.2.2.2.1 (panelShardCmds i)).1 = true := by
  by_cases h0_32 : i < 32
  ·
    by_cases h0_16 : i < 16
    ·
      by_cases h0_8 : i < 8
      ·
        by_cases h0_4 : i < 4
        ·
          by_cases h0_2 : i < 2
          ·
            by_cases h0_1 : i < 1
            ·
              have hEq : i = 0 := by omega
              subst hEq; exact panel00_ok
            ·
              have hEq : i = 1 := by omega
              subst hEq; exact panel01_ok
          ·
            by_cases h2_3 : i < 3
            ·
              have hEq : i = 2 := by omega
              subst hEq; exact panel02_ok
            ·
              have hEq : i = 3 := by omega
              subst hEq; exact panel03_ok
        ·
          by_cases h4_6 : i < 6
          ·
            by_cases h4_5 : i < 5
            ·
              have hEq : i = 4 := by omega
              subst hEq; exact panel04_ok
            ·
              have hEq : i = 5 := by omega
              subst hEq; exact panel05_ok
          ·
            by_cases h6_7 : i < 7
            ·
              have hEq : i = 6 := by omega
              subst hEq; exact panel06_ok
            ·
              have hEq : i = 7 := by omega
              subst hEq; exact panel07_ok
      ·
        by_cases h8_12 : i < 12
        ·
          by_cases h8_10 : i < 10
          ·
            by_cases h8_9 : i < 9
            ·
              have hEq : i = 8 := by omega
              subst hEq; exact panel08_ok
            ·
              have hEq : i = 9 := by omega
              subst hEq; exact panel09_ok
          ·
            by_cases h10_11 : i < 11
            ·
              have hEq : i = 10 := by omega
              subst hEq; exact panel10_ok
            ·
              have hEq : i = 11 := by omega
              subst hEq; exact panel11_ok
        ·
          by_cases h12_14 : i < 14
          ·
            by_cases h12_13 : i < 13
            ·
              have hEq : i = 12 := by omega
              subst hEq; exact panel12_ok
            ·
              have hEq : i = 13 := by omega
              subst hEq; exact panel13_ok
          ·
            by_cases h14_15 : i < 15
            ·
              have hEq : i = 14 := by omega
              subst hEq; exact panel14_ok
            ·
              have hEq : i = 15 := by omega
              subst hEq; exact panel15_ok
    ·
      by_cases h16_24 : i < 24
      ·
        by_cases h16_20 : i < 20
        ·
          by_cases h16_18 : i < 18
          ·
            by_cases h16_17 : i < 17
            ·
              have hEq : i = 16 := by omega
              subst hEq; exact panel16_ok
            ·
              have hEq : i = 17 := by omega
              subst hEq; exact panel17_ok
          ·
            by_cases h18_19 : i < 19
            ·
              have hEq : i = 18 := by omega
              subst hEq; exact panel18_ok
            ·
              have hEq : i = 19 := by omega
              subst hEq; exact panel19_ok
        ·
          by_cases h20_22 : i < 22
          ·
            by_cases h20_21 : i < 21
            ·
              have hEq : i = 20 := by omega
              subst hEq; exact panel20_ok
            ·
              have hEq : i = 21 := by omega
              subst hEq; exact panel21_ok
          ·
            by_cases h22_23 : i < 23
            ·
              have hEq : i = 22 := by omega
              subst hEq; exact panel22_ok
            ·
              have hEq : i = 23 := by omega
              subst hEq; exact panel23_ok
      ·
        by_cases h24_28 : i < 28
        ·
          by_cases h24_26 : i < 26
          ·
            by_cases h24_25 : i < 25
            ·
              have hEq : i = 24 := by omega
              subst hEq; exact panel24_ok
            ·
              have hEq : i = 25 := by omega
              subst hEq; exact panel25_ok
          ·
            by_cases h26_27 : i < 27
            ·
              have hEq : i = 26 := by omega
              subst hEq; exact panel26_ok
            ·
              have hEq : i = 27 := by omega
              subst hEq; exact panel27_ok
        ·
          by_cases h28_30 : i < 30
          ·
            by_cases h28_29 : i < 29
            ·
              have hEq : i = 28 := by omega
              subst hEq; exact panel28_ok
            ·
              have hEq : i = 29 := by omega
              subst hEq; exact panel29_ok
          ·
            by_cases h30_31 : i < 31
            ·
              have hEq : i = 30 := by omega
              subst hEq; exact panel30_ok
            ·
              have hEq : i = 31 := by omega
              subst hEq; exact panel31_ok
  ·
    by_cases h32_48 : i < 48
    ·
      by_cases h32_40 : i < 40
      ·
        by_cases h32_36 : i < 36
        ·
          by_cases h32_34 : i < 34
          ·
            by_cases h32_33 : i < 33
            ·
              have hEq : i = 32 := by omega
              subst hEq; exact panel32_ok
            ·
              have hEq : i = 33 := by omega
              subst hEq; exact panel33_ok
          ·
            by_cases h34_35 : i < 35
            ·
              have hEq : i = 34 := by omega
              subst hEq; exact panel34_ok
            ·
              have hEq : i = 35 := by omega
              subst hEq; exact panel35_ok
        ·
          by_cases h36_38 : i < 38
          ·
            by_cases h36_37 : i < 37
            ·
              have hEq : i = 36 := by omega
              subst hEq; exact panel36_ok
            ·
              have hEq : i = 37 := by omega
              subst hEq; exact panel37_ok
          ·
            by_cases h38_39 : i < 39
            ·
              have hEq : i = 38 := by omega
              subst hEq; exact panel38_ok
            ·
              have hEq : i = 39 := by omega
              subst hEq; exact panel39_ok
      ·
        by_cases h40_44 : i < 44
        ·
          by_cases h40_42 : i < 42
          ·
            by_cases h40_41 : i < 41
            ·
              have hEq : i = 40 := by omega
              subst hEq; exact panel40_ok
            ·
              have hEq : i = 41 := by omega
              subst hEq; exact panel41_ok
          ·
            by_cases h42_43 : i < 43
            ·
              have hEq : i = 42 := by omega
              subst hEq; exact panel42_ok
            ·
              have hEq : i = 43 := by omega
              subst hEq; exact panel43_ok
        ·
          by_cases h44_46 : i < 46
          ·
            by_cases h44_45 : i < 45
            ·
              have hEq : i = 44 := by omega
              subst hEq; exact panel44_ok
            ·
              have hEq : i = 45 := by omega
              subst hEq; exact panel45_ok
          ·
            by_cases h46_47 : i < 47
            ·
              have hEq : i = 46 := by omega
              subst hEq; exact panel46_ok
            ·
              have hEq : i = 47 := by omega
              subst hEq; exact panel47_ok
    ·
      by_cases h48_56 : i < 56
      ·
        by_cases h48_52 : i < 52
        ·
          by_cases h48_50 : i < 50
          ·
            by_cases h48_49 : i < 49
            ·
              have hEq : i = 48 := by omega
              subst hEq; exact panel48_ok
            ·
              have hEq : i = 49 := by omega
              subst hEq; exact panel49_ok
          ·
            by_cases h50_51 : i < 51
            ·
              have hEq : i = 50 := by omega
              subst hEq; exact panel50_ok
            ·
              have hEq : i = 51 := by omega
              subst hEq; exact panel51_ok
        ·
          by_cases h52_54 : i < 54
          ·
            by_cases h52_53 : i < 53
            ·
              have hEq : i = 52 := by omega
              subst hEq; exact panel52_ok
            ·
              have hEq : i = 53 := by omega
              subst hEq; exact panel53_ok
          ·
            by_cases h54_55 : i < 55
            ·
              have hEq : i = 54 := by omega
              subst hEq; exact panel54_ok
            ·
              have hEq : i = 55 := by omega
              subst hEq; exact panel55_ok
      ·
        by_cases h56_60 : i < 60
        ·
          by_cases h56_58 : i < 58
          ·
            by_cases h56_57 : i < 57
            ·
              have hEq : i = 56 := by omega
              subst hEq; exact panel56_ok
            ·
              have hEq : i = 57 := by omega
              subst hEq; exact panel57_ok
          ·
            by_cases h58_59 : i < 59
            ·
              have hEq : i = 58 := by omega
              subst hEq; exact panel58_ok
            ·
              have hEq : i = 59 := by omega
              subst hEq; exact panel59_ok
        ·
          by_cases h60_62 : i < 62
          ·
            by_cases h60_61 : i < 61
            ·
              have hEq : i = 60 := by omega
              subst hEq; exact panel60_ok
            ·
              have hEq : i = 61 := by omega
              subst hEq; exact panel61_ok
          ·
            by_cases h62_63 : i < 63
            ·
              have hEq : i = 62 := by omega
              subst hEq; exact panel62_ok
            ·
              have hEq : i = 63 := by omega
              subst hEq; exact panel63_ok

end Trace86.Cert

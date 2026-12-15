module

public import Trace86.Cert.Tree
public import Trace86.Cert.Panel04

@[expose] public section

namespace Trace86.Cert

open AuxCore Trace86.Fmm

private def p4_rp : List (List Int × Iv) :=
  [([1, (-18), 135, (-549), 1320, (-1920), 1662, (-813), 206, (-24), 1], (501598855877185004205685546, 501598855877185004205685547))]

private def p4_L : LocalPoly :=
  [(2042960899657773043470852674539, 2042960899790998855446184234804),
   ((-640928345528810976945548803), (-640928345528810976945502399)),
   (101249647075864869147416003, 101249647075864869147439122),
   ((-49972337580627641453991), (-49972337580627641438716)),
   (175453815248935396614478, 175453815248935396625846),
   ((-291582220750128296907), (-291582220750128287574)),
   (736438714301351521325, 736438714301351529541),
   ((-2222270939628552470), (-2222270939628545485)),
   (4147237435739408763, 4147237435739413887),
   ((-26975901160590608), (-26975901160587589)),
   (30663316787821825, 30663316787823191),
   ((-1180299821261530), (-1180299821261075)),
   (359714896827024, 359714896827129),
   ((-14114075892142), (-14114075892127)),
   (1595789270102, 1595789270103)]

private def p4_sn : List Nat := [396, 399, 404, 405, 406, 411, 479, 512]
private def p4_mP : Int := 119461213791039196527765487616
private def p4_hP : Int := 618970019642690137449562112

private def ivDivPow2 (x : Iv) (pw : Nat) : Iv :=
  let pm1 := Nat.sub pw 1
  let lo := match x.1 with | Int.ofNat a => Int.ofNat (Nat.div a pw) | Int.negSucc a => Int.negSucc (Nat.div a pw)
  let hi := match x.2 with | Int.ofNat a => Int.ofNat (Nat.div (Nat.add a pm1) pw) | Int.negSucc a => Int.negOfNat (Nat.div (Nat.add a 1) pw)
  (lo, hi)

private def ivMulDivPow2 (x : Iv) (c pw : Nat) : Iv :=
  let pm1 := Nat.sub pw 1
  let lo := match x.1 with | Int.ofNat a => Int.ofNat (Nat.div (Nat.mul a c) pw) | Int.negSucc a => Int.negSucc (Nat.div (Nat.sub (Nat.mul (Nat.add a 1) c) 1) pw)
  let hi := match x.2 with | Int.ofNat a => Int.ofNat (Nat.div (Nat.add (Nat.mul a c) pm1) pw) | Int.negSucc a => Int.negOfNat (Nat.div (Nat.mul (Nat.add a 1) c) pw)
  (lo, hi)

private def splitPoly3 (p : Poly3) : Poly3 × Poly3 :=
  let c0 := p.1; let c1 := p.2.1; let c2 := p.2.2.1; let c3 := p.2.2.2
  let c1_2 := ivDivPow2 c1 2; let c2_2 := ivDivPow2 c2 2; let c2_4 := ivDivPow2 c2 4
  let c3_8 := ivDivPow2 c3 8; let c3_38 := ivMulDivPow2 c3 3 8
  let e0 := ivAdd c0 c2_4; let o0 := ivAdd c1_2 c3_8
  let e1 := ivAdd c1_2 c3_38; let o1 := c2_2
  ((ivSub e0 o0, ivSub e1 o1, ivSub c2_4 c3_38, c3_8),
   (ivAdd e0 o0, ivAdd e1 o1, ivAdd c2_4 c3_38, c3_8))

private def l2lDeg3Both (L : LocalPoly) : (Iv × Iv × Iv × Iv × Int) × (Iv × Iv × Iv × Iv × Int) :=
  match L with
  | [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14] =>
    let tail := Int.add (cdiv (ivAbsHi c4) 16) (Int.add (cdiv (Int.mul 6 (ivAbsHi c5)) 32)
      (Int.add (cdiv (Int.mul 22 (ivAbsHi c6)) 64) (Int.add (cdiv (Int.mul 64 (ivAbsHi c7)) 128)
      (Int.add (ivAbsHi c8) (Int.add (ivAbsHi c9) (Int.add (ivAbsHi c10)
      (Int.add (ivAbsHi c11) (Int.add (ivAbsHi c12) (Int.add (ivAbsHi c13) (ivAbsHi c14))))))))))
    let e0 := ivAdd c0 (ivAdd (ivDivPow2 c2 4) (ivAdd (ivDivPow2 c4 16) (ivAdd (ivDivPow2 c6 64)
              (ivAdd (ivDivPow2 c8 256) (ivAdd (ivDivPow2 c10 1024) (ivAdd (ivDivPow2 c12 4096) (ivDivPow2 c14 16384)))))))
    let o0 := ivAdd (ivDivPow2 c1 2) (ivAdd (ivDivPow2 c3 8) (ivAdd (ivDivPow2 c5 32) (ivAdd (ivDivPow2 c7 128)
              (ivAdd (ivDivPow2 c9 512) (ivAdd (ivDivPow2 c11 2048) (ivDivPow2 c13 8192))))))
    let e1 := ivAdd (ivDivPow2 c1 2) (ivAdd (ivMulDivPow2 c3 3 8) (ivAdd (ivMulDivPow2 c5 5 32) (ivAdd (ivMulDivPow2 c7 7 128)
              (ivAdd (ivMulDivPow2 c9 9 512) (ivAdd (ivMulDivPow2 c11 11 2048) (ivMulDivPow2 c13 13 8192))))))
    let o1 := ivAdd (ivMulDivPow2 c2 2 4) (ivAdd (ivMulDivPow2 c4 4 16) (ivAdd (ivMulDivPow2 c6 6 64)
              (ivAdd (ivMulDivPow2 c8 8 256) (ivAdd (ivMulDivPow2 c10 10 1024) (ivAdd (ivMulDivPow2 c12 12 4096) (ivMulDivPow2 c14 14 16384))))))
    let e2 := ivAdd (ivDivPow2 c2 4) (ivAdd (ivMulDivPow2 c4 6 16) (ivAdd (ivMulDivPow2 c6 15 64)
              (ivAdd (ivMulDivPow2 c8 28 256) (ivAdd (ivMulDivPow2 c10 45 1024) (ivAdd (ivMulDivPow2 c12 66 4096) (ivMulDivPow2 c14 91 16384))))))
    let o2 := ivAdd (ivMulDivPow2 c3 3 8) (ivAdd (ivMulDivPow2 c5 10 32) (ivAdd (ivMulDivPow2 c7 21 128)
              (ivAdd (ivMulDivPow2 c9 36 512) (ivAdd (ivMulDivPow2 c11 55 2048) (ivMulDivPow2 c13 78 8192)))))
    let e3 := ivAdd (ivDivPow2 c3 8) (ivAdd (ivMulDivPow2 c5 10 32) (ivAdd (ivMulDivPow2 c7 35 128)
              (ivAdd (ivMulDivPow2 c9 84 512) (ivAdd (ivMulDivPow2 c11 165 2048) (ivMulDivPow2 c13 286 8192)))))
    let o3 := ivAdd (ivMulDivPow2 c4 4 16) (ivAdd (ivMulDivPow2 c6 20 64) (ivAdd (ivMulDivPow2 c8 56 256)
              (ivAdd (ivMulDivPow2 c10 120 1024) (ivAdd (ivMulDivPow2 c12 220 4096) (ivMulDivPow2 c14 364 16384)))))
    ((ivSub e0 o0, ivSub e1 o1, ivSub e2 o2, ivSub e3 o3, tail), (ivAdd e0 o0, ivAdd e1 o1, ivAdd e2 o2, ivAdd e3 o3, tail))
  | _ => ((ivZero, ivZero, ivZero, ivZero, 0), (ivZero, ivZero, ivZero, ivZero, 0))

private def cubicMinPosDepth : Nat → Poly3 → Bool
  | 0, p => intLeFast 1 (cubicMinLo p)
  | d + 1, p =>
    match intLeFast 1 (cubicMinLo p) with
    | true => true
    | false =>
      match splitPoly3 p with
      | (pL, pR) => cubicMinPosDepth d pL && cubicMinPosDepth d pR

private def addLToPoly3 (mP hP : Int) (l : Iv × Iv × Iv × Iv × Int) (p : Poly3) : Poly3 :=
  let c0a := ivAdd (ivAdd cBaseIv (mP, mP)) l.1
  poly3Add ((Int.sub c0a.1 l.2.2.2.2, Int.add c0a.2 l.2.2.2.2), ivAdd (hP, hP) l.2.1, l.2.2.1, l.2.2.2.1) p

-- Try parent-evalRuns + child L-split for 5 :: 0 :: 0!
-- ONLY runs evalRuns ONCE at parent (mP, hP) -> splits pRuns into pRunsL, pRunsR -> adds to lL, lR!
private def checkPairViaParent (polys : List (List Int × Iv)) (mP hP : Int) (L1 : LocalPoly) (sn : List Nat) : Bool × Bool :=
  -- returns (passed_via_parent, final_ok)
  match hP with
  | Int.negSucc _ => (false, false)
  | Int.ofNat hPN =>
    match mergeNodeRunsNat getTree sn with
    | (false, _) => (false, false)
    | (true, runs) =>
      let hh := hP / 2
      let lrL := l2lDeg3Both L1
      let hSq := Nat.mul hPN hPN; let h3 := Nat.mul hSq hPN; let h4 := Nat.mul hSq hSq
      let h2Lo := Nat.div hSq S; let h2Hi := Nat.div (Nat.add hSq Sm1) S
      let parentOk :=
        match evalRunsLoopAcc getKS getHeight mP hPN hSq h3 h4 h2Lo h2Hi N_SEGS runs (acc4FromPoly3 (ivZero, ivZero, ivZero, ivZero)) with
        | (false, _) => false
        | (true, aRuns) =>
          let pRuns := evalPolysLoopFast mP hP polys (acc4ToPoly3 aRuns)
          let sp := splitPoly3 pRuns
          cubicMinPosDepth 1 (addLToPoly3 (Int.sub mP hh) hh lrL.1 sp.1) &&
          cubicMinPosDepth 1 (addLToPoly3 (Int.add mP hh) hh lrL.2 sp.2)
      match parentOk with
      | true => (true, true)
      | false =>
        -- Fallback to standard 2 child leaves using ALREADY computed runs + lrL!
        let hCN := Nat.div hPN 2
        let hCSq := Nat.mul hCN hCN; let hC3 := Nat.mul hCSq hCN; let hC4 := Nat.mul hCSq hCSq
        let hC2Lo := Nat.div hCSq S; let hC2Hi := Nat.div (Nat.add hCSq Sm1) S
        let mL := Int.sub mP hh; let mR := Int.add mP hh
        let p0L := addLToPoly3 mL hh lrL.1 (ivZero, ivZero, ivZero, ivZero)
        let okL := match evalRunsLoopAcc getKS getHeight mL hCN hCSq hC3 hC4 hC2Lo hC2Hi N_SEGS runs (acc4FromPoly3 p0L) with
          | (false, _) => false | (true, aL) => intLeFast 1 (cubicMinLo (evalPolysLoopFast mL hh polys (acc4ToPoly3 aL)))
        match okL with
        | false => (false, false)
        | true =>
          let p0R := addLToPoly3 mR hh lrL.2 (ivZero, ivZero, ivZero, ivZero)
          let okR := match evalRunsLoopAcc getKS getHeight mR hCN hCSq hC3 hC4 hC2Lo hC2Hi N_SEGS runs (acc4FromPoly3 p0R) with
            | (false, _) => false | (true, aR) => intLeFast 1 (cubicMinLo (evalPolysLoopFast mR hh polys (acc4ToPoly3 aR)))
          (false, okR)

private def walkParent (polys : List (List Int × Iv)) :
    Nat → Int → Int → LocalPoly → List Nat → List Nat → Bool × List Nat × Nat × Nat
  | 0, _, _, _, _, _ => (false, [], 0, 0)
  | fuel + 1, mP, hP, L, active, cmds =>
    match cmds with
    | [] => (false, [], 0, 0)
    | 0 :: rest =>
      (checkLeafPanelAcc getTree getKS getHeight polys cBaseIv N_SEGS mP hP L active, rest, 0, 0)
    | 5 :: 0 :: 0 :: rest =>
      match absorbFarLoopMinSegs getTree mP hP 2 128 active L [] with
      | (L1, sn) =>
        let r := checkPairViaParent polys mP hP L1 sn
        (r.2, rest, if r.1 then 1 else 0, 1)
    | cmd :: rest =>
      let isSplit := Nat.mod cmd 2; let q1 := Nat.div cmd 2
      let farMode := Nat.mod q1 8; let mask := Nat.div q1 8
      match (match Nat.beq farMode 0 with | true => (L, active) | false => absorbFarLoopMinSegs getTree mP hP (farModeToMinSegs farMode) 128 active L []) with
      | (L1, sn) =>
        match (match Nat.beq mask 0 with | true => (L1, polys) | false => absorbPolysMaskedFast mP hP polys mask L1 []) with
        | (Lcur, rp) =>
          match Nat.beq isSplit 1 with
          | true =>
            let hh := hP / 2; let lr := l2lShiftHalfBothFast Lcur
            match walkParent rp fuel (Int.sub mP hh) hh lr.1 sn rest with
            | (false, _, _, _) => (false, [], 0, 0)
            | (true, rest2, h1, t1) =>
              match walkParent rp fuel (Int.add mP hh) hh lr.2 sn rest2 with
              | (ok2, rest3, h2, t2) => (ok2, rest3, Nat.add h1 h2, Nat.add t1 t2)
          | false =>
            (checkLeafPanelAcc getTree getKS getHeight rp cBaseIv N_SEGS mP hP Lcur sn, rest, 0, 0)

-- Test on p04_4_c: check orig vs walkParent AND exact hit rate (out of 7 pairs!)
private theorem d1_orig : verifyPanelTreeFast getTree getKS getHeight p4_rp cBaseIv N_SEGS 24 p4_mP p4_hP p4_L p4_sn p04_4_c = (true, []) := by decide +kernel
private theorem d2_parent : (walkParent p4_rp 24 p4_mP p4_hP p4_L p4_sn p04_4_c).1 = true := by decide +kernel
private theorem d3_hit_ge1 : Nat.ble 1 (walkParent p4_rp 24 p4_mP p4_hP p4_L p4_sn p04_4_c).2.2.1 = true := by decide +kernel
private theorem d4_hit_ge4 : Nat.ble 4 (walkParent p4_rp 24 p4_mP p4_hP p4_L p4_sn p04_4_c).2.2.1 = true := by decide +kernel
private theorem d5_hit_eq7 : (walkParent p4_rp 24 p4_mP p4_hP p4_L p4_sn p04_4_c).2.2.1 = 7 := by decide +kernel

end Trace86.Cert

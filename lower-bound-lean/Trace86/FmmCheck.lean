module

public import Trace86.FmmArith
public import Trace86.FmmKron


@[expose] public section

namespace Trace86.Fmm

open AuxCore

abbrev Poly3 := Iv × Iv × Iv × Iv
abbrev LocalPoly := List Iv
abbrev NodeData := Nat × Nat × Int × Int × Int × List Iv

def P_ORD : Nat := 14

def binomRow : Nat → List Nat
  | 0 => [1]
  | 1 => [1, 1]
  | 2 => [1, 2, 1]
  | 3 => [1, 3, 3, 1]
  | 4 => [1, 4, 6, 4, 1]
  | 5 => [1, 5, 10, 10, 5, 1]
  | 6 => [1, 6, 15, 20, 15, 6, 1]
  | 7 => [1, 7, 21, 35, 35, 21, 7, 1]
  | 8 => [1, 8, 28, 56, 70, 56, 28, 8, 1]
  | 9 => [1, 9, 36, 84, 126, 126, 84, 36, 9, 1]
  | 10 => [1, 10, 45, 120, 210, 252, 210, 120, 45, 10, 1]
  | 11 => [1, 11, 55, 165, 330, 462, 462, 330, 165, 55, 11, 1]
  | 12 => [1, 12, 66, 220, 495, 792, 924, 792, 495, 220, 66, 12, 1]
  | 13 => [1, 13, 78, 286, 715, 1287, 1716, 1716, 1287, 715, 286, 78, 13, 1]
  | _ => [1, 14, 91, 364, 1001, 2002, 3003, 3432, 3003, 2002, 1001, 364, 91, 14, 1]

def pow2Small : Nat → Nat
  | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | 4 => 16 | 5 => 32 | 6 => 64 | 7 => 128
  | 8 => 256 | 9 => 512 | 10 => 1024 | 11 => 2048 | 12 => 4096 | 13 => 8192 | _ => 16384

def ivContains (outer inner : Iv) : Bool :=
  decide (outer.1 ≤ inner.1) && decide (inner.2 ≤ outer.2)

def listIvContains : List Iv → List Iv → Bool
  | [], [] => true
  | o :: os, i :: is => ivContains o i && listIvContains os is
  | _, _ => false

def ivContainsFast (outer inner : Iv) : Bool :=
  intLeFast outer.1 inner.1 && intLeFast inner.2 outer.2

def listIvContainsFast : List Iv → List Iv → Bool
  | [], [] => true
  | o :: os, i :: is => ivContainsFast o i && listIvContainsFast os is
  | _, _ => false

def listIvAdd : List Iv → List Iv → List Iv
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => ivAdd x y :: listIvAdd xs ys

def ivPowListGo (x cur : Iv) : Nat → List Iv
  | 0 => [cur]
  | n + 1 => cur :: ivPowListGo x (ivMul cur x) n

def ivPowList (x : Iv) (n : Nat) : List Iv :=
  ivPowListGo x ivOne n

def ivZipMul : List Iv → List Iv → List Iv
  | x :: xs, y :: ys => ivMul x y :: ivZipMul xs ys
  | _, _ => []

def dotBinomIv : List Nat → List Iv → List Iv → Iv
  | c :: cs, a :: as, b :: bs =>
    ivAdd (ivScaleInt (ivMul a b) (c : Int)) (dotBinomIv cs as bs)
  | _, _, _ => ivZero

def convTerm (k : Nat) (aM bM : List Iv) : Iv :=
  let aSub := aM.take (k + 1)
  let bSub := (bM.take (k + 1)).reverse
  dotBinomIv (binomRow k) aSub bSub


def leafMomentsGo (gsum gdif : Iv) : Nat → Nat → List Iv
  | 0, _ => []
  | n + 1, r =>
    let mr := if r % 2 == 0 then ivScalePos gsum 1 (r + 1) else ivScalePos gdif 1 (r + 2)
    mr :: leafMomentsGo gsum gdif n (r + 1)

def computeLeafMoments (a b : Int) (u v : Iv) : Int × Int × List Iv :=
  let h := (b - a) / 2
  let gsum := ivMul (h, h) (ivAdd u v)
  let gdif := ivMul (h, h) (ivSub v u)
  (a + h, h, leafMomentsGo gsum gdif (P_ORD + 1) 0)

def leafMoments15Fast (gsum gdif : Iv) : List Iv :=
  match gsum, gdif with
  | (gs1, gs2), (gd1, gd2) =>
    let gs := (gs1, gs2); let gd := (gd1, gd2)
    [ gs,
      ivDivNat gd 3, ivDivNat gs 3, ivDivNat gd 5, ivDivNat gs 5,
      ivDivNat gd 7, ivDivNat gs 7, ivDivNat gd 9, ivDivNat gs 9,
      ivDivNat gd 11, ivDivNat gs 11, ivDivNat gd 13, ivDivNat gs 13,
      ivDivNat gd 15, ivDivNat gs 15 ]

def computeLeafMomentsFast (a b : Int) (u v : Iv) : Int × Int × List Iv :=
  let h := (b - a) / 2
  match h with
  | Int.ofNat hN =>
    match ivMulNatPos hN (ivAdd u v), ivMulNatPos hN (ivSub v u) with
    | (gs1, gs2), (gd1, gd2) =>
      (Int.add a (Int.ofNat hN), Int.ofNat hN, leafMoments15Fast (gs1, gs2) (gd1, gd2))
  | Int.negSucc n =>
    let h' := Int.negSucc n
    match ivMul (h', h') (ivAdd u v), ivMul (h', h') (ivSub v u) with
    | (gs1, gs2), (gd1, gd2) =>
      (Int.add a h', h', leafMoments15Fast (gs1, gs2) (gd1, gd2))

def makeLeafNodeFast (k : Nat) (a b : Int) (u v : Iv) : NodeData :=
  match computeLeafMomentsFast a b u v with
  | (m, h, ms) => (k, Nat.add k 1, m, h, (ms.headD ivZero).2, ms)

def m2mShiftRows (dpw scM : List Iv) : Nat → Nat → List Iv
  | 0, _ => []
  | n + 1, r =>
    let dRev := (dpw.take (r + 1)).reverse
    let sSub := scM.take (r + 1)
    dotBinomIv (binomRow r) dRev sSub :: m2mShiftRows dpw scM n (r + 1)

def m2mShiftOpt (dpw scM : List Iv) : List Iv :=
  match kronConvBinomOpt dpw scM with
  | some res => res
  | none => m2mShiftRows dpw scM (P_ORD + 1) 0

def m2mChildContrib (mP hP mC hC : Int) (cM : List Iv) : List Iv :=
  let dm := mC - mP
  let hPNat := hP.natAbs
  let delta : Iv := (fdiv (dm * SI) hPNat, cdiv (dm * SI) hPNat)
  let sigma : Iv := (fdiv (hC * SI) hPNat, cdiv (hC * SI) hPNat)
  let dpw := ivPowList delta P_ORD
  let spw := ivPowList sigma P_ORD
  let scM := ivZipMul spw cM
  m2mShiftOpt dpw scM

def checkLeafNode (getKnot : Nat → Int) (getHeight : Nat → Iv) (nd : NodeData) : Bool :=
  let lo := nd.1
  let hi := nd.2.1
  let mS := nd.2.2.1
  let hS := nd.2.2.2.1
  let wHi := nd.2.2.2.2.1
  let M := nd.2.2.2.2.2
  if hi != lo + 1 then false else
  let a := getKnot lo
  let b := getKnot (lo + 1)
  if !(a < b) || (b - a) % 2 != 0 then false else
  let comp := computeLeafMoments a b (getHeight lo) (getHeight (lo + 1))
  let m0Hi := (M.headD ivZero).2
  decide (mS = comp.1) && decide (hS = comp.2.1) &&
    listIvContains M comp.2.2 && decide (m0Hi ≤ wHi)

def checkInternalNode (getKnot : Nat → Int) (nd ndL ndR : NodeData) : Bool :=
  let lo := nd.1
  let hi := nd.2.1
  let mS := nd.2.2.1
  let hS := nd.2.2.2.1
  let wHi := nd.2.2.2.2.1
  let M := nd.2.2.2.2.2
  let loL := ndL.1; let hiL := ndL.2.1
  let loR := ndR.1; let hiR := ndR.2.1
  if lo != loL || hiL != loR || hiR != hi || !(loL < hiL) || !(loR < hiR) then false else
  let aMin := getKnot lo
  let bMax := getKnot hi
  if !(0 < hS) || !(mS - hS ≤ aMin) || !(bMax ≤ mS + hS) then false else
  let cL := m2mChildContrib mS hS ndL.2.2.1 ndL.2.2.2.1 ndL.2.2.2.2.2
  let cR := m2mChildContrib mS hS ndR.2.2.1 ndR.2.2.2.1 ndR.2.2.2.2.2
  let sumM := listIvAdd cL cR
  listIvContains M sumM && decide (ndL.2.2.2.2.1 + ndR.2.2.2.2.1 ≤ wHi)


def powCeilS (rhoHi : Int) : Nat → Int → Int
  | 0, acc => acc
  | n + 1, acc => powCeilS rhoHi n (cshrS (acc * rhoHi))

def evalM2LSeries (aM bM : List Iv) : Nat → Nat → Int → Iv → Iv
  | 0, _, _, acc => acc
  | n + 1, k, sgn, acc =>
    let mk := convTerm k aM bM
    let term0 := ivScalePos mk 1 k
    let term := if sgn < 0 then ivNeg term0 else term0
    evalM2LSeries aM bM n (k + 1) (-sgn) (ivAdd acc term)

def sumM2LConvList : List Iv → Nat → Int → Iv → Iv
  | [], _, _, acc => acc
  | mk :: rest, k, sgn, acc =>
    let term0 := ivScalePos mk 1 k
    let term := if sgn < 0 then ivNeg term0 else term0
    sumM2LConvList rest (k + 1) (-sgn) (ivAdd acc term)

def evalM2LAcc (aM bM : List Iv) (acc0 : Iv) : Iv :=
  match kronConvBinomOpt aM bM with
  | some cs => sumM2LConvList cs.tail 1 1 acc0
  | none => evalM2LSeries aM bM P_ORD 1 1 acc0

def evalM2LEnergy (A B : NodeData) : Iv :=
  let mA := A.2.2.1; let hA := A.2.2.2.1; let wA := A.2.2.2.2.1; let MA := A.2.2.2.2.2
  let mB := B.2.2.1; let hB := B.2.2.2.1; let wB := B.2.2.2.2.1; let MB := B.2.2.2.2.2
  let d := mA - mB
  let ad := d.natAbs
  let ld := ivLogRat ad S
  let m0A := MA.headD ivZero
  let m0B := MB.headD ivZero
  let acc0 := ivMul ld (ivMul m0A m0B)
  let alpha : Iv := if 0 < d then (fdiv (hA * SI) ad, cdiv (hA * SI) ad)
                    else (fdiv ((-hA) * SI) ad, cdiv ((-hA) * SI) ad)
  let beta : Iv := if 0 < d then (fdiv ((-hB) * SI) ad, cdiv ((-hB) * SI) ad)
                   else (fdiv (hB * SI) ad, cdiv (hB * SI) ad)
  let aM := ivZipMul (ivPowList alpha P_ORD) MA
  let bM := ivZipMul (ivPowList beta P_ORD) MB
  let acc := evalM2LAcc aM bM acc0
  let rhoHi := cdiv ((hA + hB) * SI) ad
  let rpw := powCeilS rhoHi (P_ORD + 1) SI
  let oneMRhoLo := (SI - rhoHi).natAbs
  let tail := cdiv (cshrS (cshrS (wA * wB) * rpw) * SI) ((P_ORD + 1) * oneMRhoLo)
  (acc.1 - tail, acc.2 + tail)

def evalSegPair (getKnot : Nat → Int) (getHeight getSlope : Nat → Iv) (k1 k2 : Nat) : Iv :=
  let a1 := getKnot k1; let b1 := getKnot (k1 + 1)
  let a2 := getKnot k2; let b2 := getKnot (k2 + 1)
  let u1 := getHeight k1; let v1 := getHeight (k1 + 1); let m1 := getSlope k1
  let u2 := getHeight k2; let v2 := getHeight (k2 + 1); let m2 := getSlope k2
  let tbA := b1 - a2; let taA := a1 - a2
  let tbB := b1 - b2; let taB := a1 - b2
  let lgbA := if tbA == 0 then ivZero else ivLogRat tbA.natAbs S
  let lgaA := if taA == 0 then ivZero else ivLogRat taA.natAbs S
  let lgbB := if tbB == 0 then ivZero else
              if tbB.natAbs == tbA.natAbs then lgbA else
              if tbB.natAbs == taA.natAbs then lgaA else ivLogRat tbB.natAbs S
  let lgaB := if taB == 0 then ivZero else
              if taB.natAbs == tbA.natAbs then lgbA else
              if taB.natAbs == taA.natAbs then lgaA else
              if taB.natAbs == tbB.natAbs then lgbB else ivLogRat taB.natAbs S
  let iHda := ivSub (ivSub (ivMul v1 (ivHkWithLog tbA lgbA)) (ivMul m1 (ivLdWithLog tbA lgbA)))
                    (ivSub (ivMul u1 (ivHkWithLog taA lgaA)) (ivMul m1 (ivLdWithLog taA lgaA)))
  let iHka := ivSub (ivSub (ivMul v1 (ivLdWithLog tbA lgbA)) (ivMul m1 (ivLkWithLog tbA lgbA)))
                    (ivSub (ivMul u1 (ivLdWithLog taA lgaA)) (ivMul m1 (ivLkWithLog taA lgaA)))
  let iHdb := ivSub (ivSub (ivMul v1 (ivHkWithLog tbB lgbB)) (ivMul m1 (ivLdWithLog tbB lgbB)))
                    (ivSub (ivMul u1 (ivHkWithLog taB lgaB)) (ivMul m1 (ivLdWithLog taB lgaB)))
  let iHkb := ivSub (ivSub (ivMul v1 (ivLdWithLog tbB lgbB)) (ivMul m1 (ivLkWithLog tbB lgbB)))
                    (ivSub (ivMul u1 (ivLdWithLog taB lgaB)) (ivMul m1 (ivLkWithLog taB lgaB)))
  ivAdd (ivSub (ivMul u2 iHda) (ivMul v2 iHdb)) (ivMul m2 (ivSub iHka iHkb))


def localPolyZero : LocalPoly := List.replicate (P_ORD + 1) ivZero

def addM2LToLocalC0 (bM : List Iv) : Nat → Nat → Int → Iv → Iv
  | 0, _, _, acc => acc
  | n + 1, k, sgn, acc =>
    let bk := bM.getD k ivZero
    let term0 := ivScalePos bk 1 k
    let term := if sgn < 0 then ivNeg term0 else term0
    addM2LToLocalC0 bM n (k + 1) (-sgn) (ivAdd acc term)

def addM2LToLocalCjLoop (bM : List Iv) (j : Nat) : Nat → Nat → Int → Iv → Iv
  | 0, _, _, acc => acc
  | n + 1, k, sgn, acc =>
    let ckj := (binomRow k).getD j 0
    let bk := bM.getD (k - j) ivZero
    let term0 := ivScalePos (ivScaleInt bk (ckj : Int)) 1 k
    let term := if sgn < 0 then ivNeg term0 else term0
    addM2LToLocalCjLoop bM j n (k + 1) (-sgn) (ivAdd acc term)

def addM2LToLocalJs (apw bM : List Iv) : Nat → Nat → List Iv
  | 0, _ => []
  | n + 1, j =>
    let sgn0 : Int := if j % 2 == 1 then 1 else -1
    let sj := addM2LToLocalCjLoop bM j (P_ORD + 1 - j) j sgn0 ivZero
    let cj := ivMul (apw.getD j ivZero) sj
    ivScaleInt cj (-2) :: addM2LToLocalJs apw bM n (j + 1)

def mulApwNeg2 : List Iv → List Iv → List Iv
  | a :: as, s :: ss => ivScaleInt (ivMul a s) (-2) :: mulApwNeg2 as ss
  | _, _ => []

def addM2LJsOpt (apw bM : List Iv) : List Iv :=
  match kronAddM2LJsOpt bM with
  | some ss => mulApwNeg2 apw.tail ss
  | none => addM2LToLocalJs apw bM P_ORD 1

def addM2LToLocal (L : LocalPoly) (mP hP : Int) (B : NodeData) : LocalPoly :=
  let mB := B.2.2.1; let hB := B.2.2.2.1; let wB := B.2.2.2.2.1; let MB := B.2.2.2.2.2
  let d := mP - mB
  let ad := d.natAbs
  let ld := ivLogRat ad S
  let alpha : Iv := if 0 < d then (fdiv (hP * SI) ad, cdiv (hP * SI) ad)
                    else (fdiv ((-hP) * SI) ad, cdiv ((-hP) * SI) ad)
  let beta : Iv := if 0 < d then (fdiv ((-hB) * SI) ad, cdiv ((-hB) * SI) ad)
                   else (fdiv (hB * SI) ad, cdiv (hB * SI) ad)
  let apw := ivPowList alpha P_ORD
  let bM := ivZipMul (ivPowList beta P_ORD) MB
  let c0raw := addM2LToLocalC0 bM P_ORD 1 1 (ivMul ld (MB.headD ivZero))
  let rhoHi := cdiv ((hP + hB) * SI) ad
  let rpw := powCeilS rhoHi (P_ORD + 1) SI
  let oneMRhoLo := (SI - rhoHi).natAbs
  let tail := cdiv (cshrS (wB * rpw) * SI) ((P_ORD + 1) * oneMRhoLo)
  let c0 : Iv := (c0raw.1 - tail, c0raw.2 + tail)
  let deltaL := ivScaleInt c0 (-2) :: addM2LJsOpt apw bM
  listIvAdd L deltaL

def scalePow2List : List Iv → Nat → List Iv
  | [], _ => []
  | x :: xs, k => ivScalePos x 1 (pow2Small k) :: scalePow2List xs (k + 1)

def l2lShiftRow (Ls : List Iv) (sign : Int) (j : Nat) : Nat → Nat → Iv → Iv
  | 0, _, acc => acc
  | n + 1, k, acc =>
    let ckj := ((binomRow k).getD j 0 : Int)
    let c := if sign < 0 && (k - j) % 2 == 1 then -ckj else ckj
    l2lShiftRow Ls sign j n (k + 1) (ivAdd acc (ivScaleInt (Ls.getD k ivZero) c))

def l2lShiftRows (Ls : List Iv) (sign : Int) : Nat → Nat → List Iv
  | 0, _ => []
  | n + 1, j => l2lShiftRow Ls sign j (P_ORD + 1 - j) j ivZero :: l2lShiftRows Ls sign n (j + 1)

def l2lShiftHalf (L : LocalPoly) (sign : Int) : LocalPoly :=
  let Ls := scalePow2List L 0
  match kronL2LShiftOpt Ls sign with
  | some res => res
  | none => l2lShiftRows Ls sign (P_ORD + 1) 0


def poly3Add (p q : Poly3) : Poly3 :=
  (ivAdd p.1 q.1, ivAdd p.2.1 q.2.1, ivAdd p.2.2.1 q.2.2.1, ivAdd p.2.2.2 q.2.2.2)

def poly3MulIv (w : Iv) (p : Poly3) : Poly3 :=
  (ivMul w p.1, ivMul w p.2.1, ivMul w p.2.2.1, ivMul w p.2.2.2)

def hdDeg3OnPanel (eS mP hP : Int) : Poly3 :=
  let t0 := eS - mP
  let at0 := t0.natAbs
  let lg := ivLogRat at0 S
  let c0 := ivMul (t0, t0) (ivSub lg ivOne)
  let c1 := ivNeg (ivMul (hP, hP) lg)
  let r : Iv := if 0 < t0 then (fdiv (hP * SI) at0, cdiv (hP * SI) at0)
                else (fdiv ((-hP) * SI) at0, cdiv ((-hP) * SI) at0)
  let c2 := ivScalePos (ivMul (hP, hP) r) 1 2
  let c3 := ivScalePos (ivMul (hP, hP) (ivMul r r)) 1 6
  let denom := ((at0 : Int) - hP).natAbs
  let qHi := cdiv (hP * SI) denom
  let q3 := cshrS (cshrS (qHi * qHi) * qHi)
  let tail := cdiv (cshrS (hP * q3)) 12
  ((c0.1 - tail, c0.2 + tail), c1, c2, c3)

def hkDeg3OnPanel (eS mP hP : Int) : Poly3 :=
  let t0 := eS - mP
  let at0 := t0.natAbs
  let at0I : Int := (at0 : Int)
  if 2 * at0I > 3 * hP then
    let lg := ivLogRat at0 S
    let t2 := ivMul (at0I, at0I) (at0I, at0I)
    let c0 := ivMul t2 (ivSub (ivScalePos lg 1 2) c34Iv)
    let hd := ivMul (t0, t0) (ivSub lg ivOne)
    let c1 := ivNeg (ivMul (hP, hP) hd)
    let h2 := ivMul (hP, hP) (hP, hP)
    let c2 := ivScalePos (ivMul h2 lg) 1 2
    let r : Iv := if 0 < t0 then (fdiv (hP * SI) at0, cdiv (hP * SI) at0)
                  else (fdiv ((-hP) * SI) at0, cdiv ((-hP) * SI) at0)
    let c3 := ivNeg (ivScalePos (ivMul h2 r) 1 6)
    let denom := (at0I - hP).natAbs
    let qHi := cdiv (hP * SI) denom
    let q2 := cshrS (qHi * qHi)
    let tail := cdiv (cshrS (h2.2 * q2)) 24
    ((c0.1 - tail, c0.2 + tail), c1, c2, c3)
  else
    let rMax := at0I + hP
    let rMin := if hP < at0I then at0I - hP else 0
    let loIv := ivHk rMax
    let hiIv := ivHk rMin
    ((loIv.1, hiIv.2), ivZero, ivZero, ivZero)

def polyShiftStep (mP hP : Int) (ci : Int) (b : List Iv) : List Iv :=
  let mulM := b.map fun br => ivMul br (mP, mP)
  let mulH := ivZero :: b.map fun br => ivMul br (hP, hP)
  let sum := listIvAdd mulM mulH
  match sum with
  | [] => [(ci * SI, ci * SI)]
  | s0 :: rest => ivAdd s0 (ci * SI, ci * SI) :: rest

def polyShift (coeff : List Int) (mP hP : Int) : List Iv :=
  match coeff with
  | [] => [ivZero]
  | c0 :: rest => rest.foldl (fun acc ci => polyShiftStep mP hP ci acc) [(c0 * SI, c0 * SI)]

def sumAbsHi : List Iv → Int
  | [] => 0
  | x :: xs => ivAbsHi x + sumAbsHi xs

def sumRem4 (b0LoPos : Nat) : List Iv → Int
  | [] => 0
  | x :: xs => cdiv (ivAbsHi x * SI) b0LoPos + sumRem4 b0LoPos xs

def polyDeg3Lower (coeff : List Int) (wIv : Iv) (mP hP : Int) : Poly3 :=
  let b := polyShift coeff mP hP
  let b0 := b.headD ivZero
  let tailP := sumAbsHi b.tail
  let b0LoAbs : Int := if 0 < b0.1 then b0.1 else if b0.2 < 0 then -b0.2 else 0
  let negW := ivNeg wIv
  if 0 < b0LoAbs && 2 * b0LoAbs > 5 * tailP then
    let posSign := decide (0 < b0.1)
    let b0Pos := if posSign then b0 else ivNeg b0
    let divB0 := fun (x : Iv) =>
      let xx := if posSign then x else ivNeg x
      ivDivPos xx b0Pos
    let a1 := divB0 (b.getD 1 ivZero)
    let a2 := divB0 (b.getD 2 ivZero)
    let a3 := divB0 (b.getD 3 ivZero)
    let rem4Hi := sumRem4 b0Pos.1.natAbs (b.drop 4)
    let a1h := ivAbsHi a1; let a2h := ivAbsHi a2; let a3h := ivAbsHi a3
    let rho3Hi := a1h + a2h + a3h
    let rhoHi := rho3Hi + rem4Hi
    if rhoHi < SI then
      let a1_2 := ivMul a1 a1
      let a1_3 := ivMul a1_2 a1
      let p1 := a1
      let p2 := ivSub a2 (ivScalePos a1_2 1 2)
      let p3 := ivAdd (ivSub a3 (ivMul a1 a2)) (ivScalePos a1_3 1 3)
      let u2Rem := cdiv (2 * cshrS (a1h * a3h) + cshrS (a2h * a2h) + 2 * cshrS (a2h * a3h) + cshrS (a3h * a3h)) 2
      let r3_2 := cshrS (rho3Hi * rho3Hi)
      let r3_3 := cshrS (r3_2 * rho3Hi)
      let d23 := a2h + a3h
      let u3Rem := cdiv (cshrS (d23 * (r3_2 + cshrS (rho3Hi * a1h) + cshrS (a1h * a1h)))) 3
      let r3_4 := cshrS (r3_3 * rho3Hi)
      let tLog3 := cdiv (r3_4 * SI) (4 * (SI - rho3Hi).natAbs)
      let tRem4 := if 0 < rem4Hi then cdiv (rem4Hi * SI) (SI - rhoHi).natAbs else 0
      let lb0Hi := (ivLogRat b0Pos.2.natAbs S).2
      let p0Hi := lb0Hi + u2Rem + u3Rem + tLog3 + tRem4
      (ivMul negW (p0Hi, p0Hi), ivMul negW p1, ivMul negW p2, ivMul negW p3)
    else
      let ub := ivAbsHi b0 + tailP
      let ubNat := if 0 < ub then ub.natAbs else 1
      let lubHi := (ivLogRat ubNat S).2
      (ivMul negW (lubHi, lubHi), ivZero, ivZero, ivZero)
  else
    let ub := ivAbsHi b0 + tailP
    let ubNat := if 0 < ub then ub.natAbs else 1
    let lubHi := (ivLogRat ubNat S).2
    (ivMul negW (lubHi, lubHi), ivZero, ivZero, ivZero)

def cubicMinLo (p : Poly3) : Int :=
  let c0 := p.1; let c1 := p.2.1; let c2 := p.2.2.1; let c3 := p.2.2.2
  let c1Mid := Int.ediv (c1.1 + c1.2) 2
  let c1Rad := max (c1.2 - c1Mid) (c1Mid - c1.1)
  let a0 := c0.1 - ivAbsHi c3 - c1Rad
  let c2Lo := c2.1
  if 0 < c2Lo && (c1Mid.natAbs : Int) ≤ 2 * c2Lo then
    a0 - cdiv (c1Mid * c1Mid) (4 * c2Lo.natAbs)
  else
    a0 + min (-c1Mid + c2Lo) (c1Mid + c2Lo)

end Trace86.Fmm

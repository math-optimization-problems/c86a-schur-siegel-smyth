module

public import Trace86.FmmTreeWalk
public import Trace86.FmmNatFast
import Trace86.Cert.TreeData06

@[expose] public section

namespace Trace86.Fmm

open AuxCore

def BIAS_HALF : Nat := 81129638414606681695789005144064
def BIAS_1 : Nat := 163526927429441592793074713493504
def BIAS_32 : Nat := 164160752729555707493823065096192
def BIAS_34 : Nat := 82080376364777853746911532548096
def BIAS_LD6 : Nat := 987499817577790703765931796987904
def BIAS_LK12 : Nat := 1978802586956266095736353703591936
def S4 : Nat := 5070602400912917605986812821504
def S4m1 : Nat := 5070602400912917605986812821503
def S16 : Nat := 20282409603651670423947251286016
def S16m1 : Nat := 20282409603651670423947251286015
def SP2 : Nat := 1606938044258990275541962092341162602522202993782792835301376
def SP2m1 : Nat := 1606938044258990275541962092341162602522202993782792835301375
def SP2_2 : Nat := 3213876088517980551083924184682325205044405987565585670602752
def SP3 : Nat := 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376
def SP3m1 : Nat := 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375
def SP3_6 : Nat := 12222215858006916517610674130456268966308810361995617503816842696126287798580020237100384256
def SP4 : Nat := 2582249878086908589655919172003011874329705792829223512830659356540647622016841194629645353280137831435903171972747493376
def SP4_12 : Nat := 30986998537042903075871030064036142491956469513950682153967912278487771464202094335555744239361653977230838063672969920512
def SP4_12m1 : Nat := 30986998537042903075871030064036142491956469513950682153967912278487771464202094335555744239361653977230838063672969920511
def SP4_24 : Nat := 61973997074085806151742060128072284983912939027901364307935824556975542928404188671111488478723307954461676127345939841024
def SP4_24m1 : Nat := 61973997074085806151742060128072284983912939027901364307935824556975542928404188671111488478723307954461676127345939841023

abbrev HkC := Nat × Nat × Nat × Nat
abbrev HkE := Nat × Nat × Nat × Nat
abbrev HkAcc := HkC × HkC × HkC × (Nat × Nat) × HkE × Poly3
abbrev HdAcc := HkC × HkC × (Nat × Nat) × (Nat × Nat) × HkE × Poly3

def hkCZero : HkC := (0, 0, 0, 0)
def hkEZero : HkE := (0, 0, 0, 0)
def hkAccZero : HkAcc := (hkCZero, hkCZero, hkCZero, (0, 0), hkEZero, (ivZero, ivZero, ivZero, ivZero))
def hdAccZero : HdAcc := (hkCZero, hkCZero, (0, 0), (0, 0), hkEZero, (ivZero, ivZero, ivZero, ivZero))

def hkCAdd (c : HkC) (neg : Bool) (vLg vB : Nat) : HkC :=
  match neg with
  | false => (Nat.add c.1 vLg, c.2.1, c.2.2.1, Nat.add c.2.2.2 vB)
  | true => (c.1, Nat.add c.2.1 vLg, Nat.add c.2.2.1 vB, c.2.2.2)

def pairAdd (p : Nat × Nat) (neg : Bool) (v : Nat) : Nat × Nat :=
  match neg with
  | false => (Nat.add p.1 v, p.2)
  | true => (p.1, Nat.add p.2 v)

def divSInt (pos neg den : Nat) : Int :=
  match Nat.ble neg pos with
  | true => Int.ofNat (Nat.div (Nat.sub pos neg) den)
  | false => Int.negOfNat (Nat.div (Nat.sub neg pos) den)

def poly3AddPointErr (p : Poly3) (k0 k1 k2 k3 : Int) (err : Nat) : Poly3 :=
  let eI := Int.ofNat err
  ((Int.sub (Int.add p.1.1 k0) eI, Int.add (Int.add p.1.2 k0) eI),
   (Int.add p.2.1.1 k1, Int.add p.2.1.2 k1),
   (Int.add p.2.2.1.1 k2, Int.add p.2.2.1.2 k2),
   (Int.add p.2.2.2.1 k3, Int.add p.2.2.2.2 k3))

def hkAccToPoly3 (hPN hSq h3 h4 : Nat) (a : HkAcc) : Poly3 :=
  let c0 := a.1; let c1 := a.2.1; let c2 := a.2.2.1
  let c3 := a.2.2.2.1; let er := a.2.2.2.2.1
  let k0 := divSInt (Nat.add c0.1 (Nat.mul BIAS_34 c0.2.2.1))
                    (Nat.add c0.2.1 (Nat.mul BIAS_34 c0.2.2.2)) SP3
  let k1 := divSInt (Nat.mul hPN (Nat.add c1.1 (Nat.mul BIAS_1 c1.2.2.1)))
                    (Nat.mul hPN (Nat.add c1.2.1 (Nat.mul BIAS_1 c1.2.2.2))) SP3
  let k2 := divSInt (Nat.mul hSq (Nat.add c2.1 (Nat.mul BIAS_HALF c2.2.2.1)))
                    (Nat.mul hSq (Nat.add c2.2.1 (Nat.mul BIAS_HALF c2.2.2.2))) SP3
  let k3 := divSInt (Nat.mul h3 c3.1) (Nat.mul h3 c3.2) SP3_6
  let e1 := Nat.div (Nat.add (Nat.mul 2 er.1) SP3m1) SP3
  let e2 := Nat.div (Nat.add (Nat.mul h4 (Nat.add er.2.1 er.2.2.2)) SP4_24m1) SP4_24
  let e3 := Nat.mul 17689 er.2.2.1
  let e4 := Nat.add er.2.2.2 4
  let hkErr := Nat.add (Nat.add e1 e2) (Nat.add e3 e4)
  poly3AddPointErr a.2.2.2.2.2 k0 k1 k2 k3 hkErr

def hdAccToPoly3 (hPN hSq h3 h4 : Nat) (a : HdAcc) : Poly3 :=
  let c0 := a.1; let c1 := a.2.1; let c2 := a.2.2.1
  let c3 := a.2.2.2.1; let er := a.2.2.2.2.1
  let d0 := divSInt (Nat.add c0.1 (Nat.mul BIAS_1 c0.2.2.1))
                    (Nat.add c0.2.1 (Nat.mul BIAS_1 c0.2.2.2)) SP2
  let d1 := divSInt (Nat.mul hPN (Nat.add c1.1 (Nat.mul LOG_BIAS c1.2.2.1)))
                    (Nat.mul hPN (Nat.add c1.2.1 (Nat.mul LOG_BIAS c1.2.2.2))) SP2
  let d2 := divSInt (Nat.mul hSq c2.1) (Nat.mul hSq c2.2) SP2_2
  let d3 := divSInt (Nat.mul h3 c3.1) (Nat.mul h3 c3.2) SP3_6
  let e1 := Nat.div (Nat.add (Nat.mul 2 er.1) SP2m1) SP2
  let e2 := Nat.div (Nat.add (Nat.mul h4 (Nat.add er.2.1 er.2.2.2)) SP4_12m1) SP4_12
  let e3 := Nat.mul 2130 er.2.2.1
  let e4 := Nat.add er.2.2.2 4
  let hdErr := Nat.add (Nat.add e1 e2) (Nat.add e3 e4)
  poly3AddPointErr a.2.2.2.2.2 d0 d1 d2 d3 hdErr

abbrev SNat := Bool × Nat × Nat
abbrev Acc1 := Nat × Nat × Nat × Nat
abbrev Acc4 := Acc1 × Acc1 × Acc1 × Acc1

def acc1Zero : Acc1 := (0, 0, 0, 0)

def acc1FromIv (v : Iv) : Acc1 :=
  match v.1, v.2 with
  | Int.ofNat a, Int.ofNat b => (a, 0, b, 0)
  | Int.ofNat a, Int.negSucc b => (a, 0, 0, Nat.add b 1)
  | Int.negSucc a, Int.ofNat b => (0, Nat.add a 1, b, 0)
  | Int.negSucc a, Int.negSucc b => (0, Nat.add a 1, 0, Nat.add b 1)

def acc1ToIv (a : Acc1) : Iv :=
  (Int.sub (Int.ofNat a.1) (Int.ofNat a.2.1),
   Int.sub (Int.ofNat a.2.2.1) (Int.ofNat a.2.2.2))

def acc4FromPoly3 (p : Poly3) : Acc4 :=
  (acc1FromIv p.1, acc1FromIv p.2.1, acc1FromIv p.2.2.1, acc1FromIv p.2.2.2)

def acc4ToPoly3 (a : Acc4) : Poly3 :=
  (acc1ToIv a.1, acc1ToIv a.2.1, acc1ToIv a.2.2.1, acc1ToIv a.2.2.2)

def acc1AddIv (a : Acc1) (v : Iv) : Acc1 :=
  match v.1, v.2 with
  | Int.ofNat x, Int.ofNat y => (Nat.add a.1 x, a.2.1, Nat.add a.2.2.1 y, a.2.2.2)
  | Int.ofNat x, Int.negSucc y => (Nat.add a.1 x, a.2.1, a.2.2.1, Nat.add a.2.2.2 (Nat.add y 1))
  | Int.negSucc x, Int.ofNat y => (a.1, Nat.add a.2.1 (Nat.add x 1), Nat.add a.2.2.1 y, a.2.2.2)
  | Int.negSucc x, Int.negSucc y => (a.1, Nat.add a.2.1 (Nat.add x 1), a.2.2.1, Nat.add a.2.2.2 (Nat.add y 1))

def acc4AddPoly3 (a : Acc4) (p : Poly3) : Acc4 :=
  (acc1AddIv a.1 p.1, acc1AddIv a.2.1 p.2.1, acc1AddIv a.2.2.1 p.2.2.1, acc1AddIv a.2.2.2 p.2.2.2)

def acc1AddSNat (a : Acc1) (s : SNat) : Acc1 :=
  match s.1 with
  | false => (Nat.add a.1 s.2.1, a.2.1, Nat.add a.2.2.1 s.2.2, a.2.2.2)
  | true => (a.1, Nat.add a.2.1 s.2.2, a.2.2.1, Nat.add a.2.2.2 s.2.1)

def acc1AddPosNeg (a : Acc1) (loNeg hiPos : Nat) : Acc1 :=
  (a.1, Nat.add a.2.1 loNeg, Nat.add a.2.2.1 hiPos, a.2.2.2)

def acc1AddMulSNat (a : Acc1) (wNeg : Bool) (wLo wHi : Nat) (x : SNat) : Acc1 :=
  let pLo := Nat.div (Nat.mul wLo x.2.1) S
  let pHi := Nat.div (Nat.add (Nat.mul wHi x.2.2) Sm1) S
  match Bool.xor wNeg x.1 with
  | false => (Nat.add a.1 pLo, a.2.1, Nat.add a.2.2.1 pHi, a.2.2.2)
  | true => (a.1, Nat.add a.2.1 pHi, a.2.2.1, Nat.add a.2.2.2 pLo)

def acc1AddMulBiased (a : Acc1) (wNeg : Bool) (wLo wHi bLo bHi bias : Nat) : Acc1 :=
  match Nat.ble bias bLo with
  | true => acc1AddMulSNat a wNeg wLo wHi (false, Nat.sub bLo bias, Nat.sub bHi bias)
  | false =>
    match Nat.ble bHi bias with
    | true => acc1AddMulSNat a wNeg wLo wHi (true, Nat.sub bias bHi, Nat.sub bias bLo)
    | false =>
      let nLo := Nat.sub bias bLo
      let nHi := Nat.sub bHi bias
      let p1 := Nat.div (Nat.add (Nat.mul wHi nLo) Sm1) S
      let p2 := Nat.div (Nat.add (Nat.mul wHi nHi) Sm1) S
      match wNeg with
      | false => (a.1, Nat.add a.2.1 p1, Nat.add a.2.2.1 p2, a.2.2.2)
      | true => (a.1, Nat.add a.2.1 p2, Nat.add a.2.2.1 p1, a.2.2.2)

def ivOfBiasedDiv (bLo bHi bias den : Nat) : Iv :=
  let dm1 := Nat.sub den 1
  match Nat.ble bias bLo with
  | true =>
    (Int.ofNat (Nat.div (Nat.sub bLo bias) den),
     Int.ofNat (Nat.div (Nat.add (Nat.sub bHi bias) dm1) den))
  | false =>
    match Nat.ble bHi bias with
    | true =>
      (Int.negOfNat (Nat.div (Nat.add (Nat.sub bias bLo) dm1) den),
       Int.negOfNat (Nat.div (Nat.sub bias bHi) den))
    | false =>
      (Int.negOfNat (Nat.div (Nat.add (Nat.sub bias bLo) dm1) den),
       Int.ofNat (Nat.div (Nat.add (Nat.sub bHi bias) dm1) den))

def polyShiftTailNat (mPN hPN : Nat) : List Iv → Iv → List Iv
  | [], prevH => [prevH]
  | br :: bs, prevH =>
    ivAdd (ivMulNatPos mPN br) prevH :: polyShiftTailNat mPN hPN bs (ivMulNatPos hPN br)

def polyShiftStepNat (mPN hPN : Nat) (ci : Int) (b : List Iv) : List Iv :=
  let ciS := Int.mul ci SI
  match b with
  | [] => [(ciS, ciS)]
  | b0 :: bs =>
    let m0 := ivMulNatPos mPN b0
    (Int.add m0.1 ciS, Int.add m0.2 ciS) :: polyShiftTailNat mPN hPN bs (ivMulNatPos hPN b0)

def polyShiftFoldNat (mPN hPN : Nat) : List Int → List Iv → List Iv
  | [], acc => acc
  | ci :: rest, acc => polyShiftFoldNat mPN hPN rest (polyShiftStepNat mPN hPN ci acc)

def polyShiftFast (coeff : List Int) (mP hP : Int) : List Iv :=
  match mP, hP with
  | Int.ofNat mPN, Int.ofNat hPN =>
    match coeff with
    | [] => [ivZero]
    | c0 :: rest =>
      let c0S := Int.mul c0 SI
      polyShiftFoldNat mPN hPN rest [(c0S, c0S)]
  | _, _ => polyShift coeff mP hP

def mergeNodeRunsGoNat (getTree : Nat → TreeNode) (r0 r1 : Nat) : List Nat → Bool × List (Nat × Nat)
  | [] => (true, [(r0, r1)])
  | idB :: rest =>
    let ndB := (getTree idB).1
    let lo := ndB.1; let hi := ndB.2.1
    match Nat.ble (Nat.add lo 1) hi with
    | false => (false, [])
    | true =>
      match Nat.beq lo r1 with
      | true => mergeNodeRunsGoNat getTree r0 hi rest
      | false =>
        match Nat.ble (Nat.add r1 1) lo with
        | false => (false, [])
        | true =>
          match mergeNodeRunsGoNat getTree lo hi rest with
          | (false, _) => (false, [])
          | (true, tail) => (true, (r0, r1) :: tail)

def mergeNodeRunsNat (getTree : Nat → TreeNode) : List Nat → Bool × List (Nat × Nat)
  | [] => (true, [])
  | idB :: rest =>
    let ndB := (getTree idB).1
    let lo := ndB.1; let hi := ndB.2.1
    match Nat.ble (Nat.add lo 1) hi with
    | false => (false, [])
    | true => mergeNodeRunsGoNat getTree lo hi rest

def evalSegSelfNat (a b : Int) (u v : Iv) : Option Iv :=
  match a, b, u.1, u.2, v.1, v.2 with
  | Int.ofNat aN, Int.ofNat bN, Int.ofNat uLo, Int.ofNat uHi, Int.ofNat vLo, Int.ofNat vHi =>
    match Nat.ble (Nat.add aN 1) bN with
    | false => none
    | true =>
      let dN := Nat.sub bN aN
      let dSq := Nat.mul dN dN
      let d2Lo := Nat.div dSq S
      let d2Hi := Nat.div (Nat.add dSq Sm1) S
      let uvLo := Nat.add uLo vLo
      let uvHi := Nat.add uHi vHi
      let uv2Lo := Nat.div (Nat.mul uvLo uvLo) S
      let uv2Hi := Nat.div (Nat.add (Nat.mul uvHi uvHi) Sm1) S
      let c1Lo := Nat.div (Nat.mul d2Lo uv2Lo) S4
      let c1Hi := Nat.div (Nat.add (Nat.mul d2Hi uv2Hi) S4m1) S4
      let lg := logDivBiased dN S
      let acc1 := acc1AddMulBiased acc1Zero false c1Lo c1Hi lg.1 lg.2 BIAS_32
      let vdLo :=
        match Nat.ble uHi vLo with
        | true => Nat.sub vLo uHi
        | false =>
          match Nat.ble vHi uLo with
          | true => Nat.sub uLo vHi
          | false => 0
      let dVu := Nat.sub vHi uLo
      let dUv := Nat.sub uHi vLo
      let vdHi := match Nat.ble dVu dUv with | true => dUv | false => dVu
      let vd2Lo := Nat.div (Nat.mul vdLo vdLo) S
      let vd2Hi := Nat.div (Nat.add (Nat.mul vdHi vdHi) Sm1) S
      let c2Lo := Nat.div (Nat.mul d2Lo vd2Lo) S16
      let c2Hi := Nat.div (Nat.add (Nat.mul d2Hi vd2Hi) S16m1) S16
      some (acc1ToIv (acc1AddSNat acc1 (true, c2Lo, c2Hi)))
  | _, _, _, _, _, _ => none

def evalSegTripletBiased (tS : Int) (lg : Nat × Nat) : Iv × Iv × Iv :=
  let (negT, atVal) := match tS with | Int.ofNat v => (false, v) | Int.negSucc v => (true, Nat.add v 1)
  match Nat.beq atVal 0 with
  | true => (ivZero, ivZero, ivZero)
  | false =>
    let atSq := Nat.mul atVal atVal
    let t2Lo := Nat.div atSq S; let t2Hi := Nat.div (Nat.add atSq Sm1) S
    let t3Lo := Nat.div (Nat.mul t2Lo atVal) S; let t3Hi := Nat.div (Nat.add (Nat.mul t2Hi atVal) Sm1) S
    let t4Lo := Nat.div (Nat.mul t2Lo t2Lo) S; let t4Hi := Nat.div (Nat.add (Nat.mul t2Hi t2Hi) Sm1) S
    let hkF := ivOfBiasedDiv (Nat.div lg.1 2) (Nat.div (Nat.add lg.2 1) 2) BIAS_34 1
    let ldF := ivOfBiasedDiv (Nat.mul 6 lg.1) (Nat.mul 6 lg.2) BIAS_LD6 36
    let lkF := ivOfBiasedDiv (Nat.mul 12 lg.1) (Nat.mul 12 lg.2) BIAS_LK12 288
    let hk := ivMulSignedNat1 t2Lo t2Hi false hkF
    let ld := ivMulSignedNat1 t3Lo t3Hi negT ldF
    let lk := ivMulSignedNat1 t4Lo t4Hi false lkF
    (hk, ld, lk)

def evalSegPairNat (getKnot : Nat → Int) (getHeight getSlope : Nat → Iv) (k1 k2 : Nat) : Iv :=
  match Nat.beq k1 k2 with
  | true =>
    let a1 := getKnot k1; let b1 := getKnot (Nat.add k1 1)
    let u1 := getHeight k1; let v1 := getHeight (Nat.add k1 1)
    match evalSegSelfNat a1 b1 u1 v1 with
    | some r => r
    | none => evalSegPairFast getKnot getHeight getSlope k1 k2
  | false =>
    let a1 := getKnot k1; let b1 := getKnot (Nat.add k1 1)
    let a2 := getKnot k2; let b2 := getKnot (Nat.add k2 1)
    let u1 := getHeight k1; let v1 := getHeight (Nat.add k1 1); let m1 := getSlope k1
    let u2 := getHeight k2; let v2 := getHeight (Nat.add k2 1); let m2 := getSlope k2
    let tbA := Int.sub b1 a2; let taA := Int.sub a1 a2
    let tbB := Int.sub b1 b2; let taB := Int.sub a1 b2
    let abA := tbA.natAbs; let aaA := taA.natAbs; let abB := tbB.natAbs; let aaB := taB.natAbs
    let lgbA := match Nat.beq abA 0 with | true => (0, 0) | false => logDivBiased abA S
    let lgaA := match Nat.beq aaA 0 with | true => (0, 0) | false => logDivBiased aaA S
    let lgbB := match Nat.beq abB 0 with
      | true => (0, 0)
      | false => match Nat.beq abB abA with
        | true => lgbA
        | false => match Nat.beq abB aaA with | true => lgaA | false => logDivBiased abB S
    let lgaB := match Nat.beq aaB 0 with
      | true => (0, 0)
      | false => match Nat.beq aaB abA with
        | true => lgbA
        | false => match Nat.beq aaB aaA with
          | true => lgaA
          | false => match Nat.beq aaB abB with | true => lgbB | false => logDivBiased aaB S
    let (hkbA, ldbA, lkbA) := evalSegTripletBiased tbA lgbA
    let (hkaA, ldaA, lkaA) := evalSegTripletBiased taA lgaA
    let (hkbB, ldbB, lkbB) := evalSegTripletBiased tbB lgbB
    let (hkaB, ldaB, lkaB) := evalSegTripletBiased taB lgaB
    let iHda := ivSub (ivSub (ivMul v1 hkbA) (ivMul m1 ldbA)) (ivSub (ivMul u1 hkaA) (ivMul m1 ldaA))
    let iHka := ivSub (ivSub (ivMul v1 ldbA) (ivMul m1 lkbA)) (ivSub (ivMul u1 ldaA) (ivMul m1 lkaA))
    let iHdb := ivSub (ivSub (ivMul v1 hkbB) (ivMul m1 ldbB)) (ivSub (ivMul u1 hkaB) (ivMul m1 ldaB))
    let iHkb := ivSub (ivSub (ivMul v1 ldbB) (ivMul m1 lkbB)) (ivSub (ivMul u1 ldaB) (ivMul m1 lkaB))
    ivAdd (ivSub (ivMul u2 iHda) (ivMul v2 iHdb)) (ivMul m2 (ivSub iHka iHkb))

def hdDeg3Acc (acc : Acc4) (wNeg : Bool) (wLo wHi : Nat) (eS mP : Int) (hPN hSq h3 h4 : Nat) : Acc4 :=
  let (negT, at0) := match Int.sub eS mP with | Int.ofNat v => (false, v) | Int.negSucc v => (true, Nat.add v 1)
  let lg := logDivBiased at0 S
  let wt0Lo := Nat.div (Nat.mul wLo at0) S
  let wt0Hi := Nat.div (Nat.add (Nat.mul wHi at0) Sm1) S
  let denom := Nat.sub at0 hPN
  let d12 := Nat.mul 12 (Nat.mul (Nat.mul denom denom) denom)
  let tail := Nat.div (Nat.add h4 (Nat.sub d12 1)) d12
  let wTail := Nat.div (Nat.add (Nat.mul wHi tail) Sm1) S
  let a0 := acc1AddPosNeg (acc1AddMulBiased acc.1 (Bool.xor wNeg negT) wt0Lo wt0Hi lg.1 lg.2 BIAS_1) wTail wTail
  let wt1Lo := Nat.div (Nat.mul wLo hPN) S
  let wt1Hi := Nat.div (Nat.add (Nat.mul wHi hPN) Sm1) S
  let a1 := acc1AddMulBiased acc.2.1 (Bool.xor wNeg true) wt1Lo wt1Hi lg.1 lg.2 LOG_BIAS
  let d2 := Nat.mul 2 at0
  let c2Lo := Nat.div hSq d2
  let c2Hi := Nat.div (Nat.add hSq (Nat.sub d2 1)) d2
  let a2 := acc1AddMulSNat acc.2.2.1 wNeg wLo wHi (negT, c2Lo, c2Hi)
  let d6 := Nat.mul 6 (Nat.mul at0 at0)
  let c3Lo := Nat.div h3 d6
  let c3Hi := Nat.div (Nat.add h3 (Nat.sub d6 1)) d6
  let a3 := acc1AddMulSNat acc.2.2.2 wNeg wLo wHi (false, c3Lo, c3Hi)
  (a0, a1, a2, a3)

def hdDeg3AccIv (acc : Acc4) (w : Iv) (eS mP : Int) (hPN hSq h3 h4 : Nat) : Acc4 :=
  match w.1, w.2 with
  | Int.ofNat wLo, Int.ofNat wHi => hdDeg3Acc acc false wLo wHi eS mP hPN hSq h3 h4
  | Int.negSucc wHiM, Int.negSucc wLoM => hdDeg3Acc acc true (Nat.add wLoM 1) (Nat.add wHiM 1) eS mP hPN hSq h3 h4
  | _, _ => acc4AddPoly3 acc (poly3MulIv w (hdDeg3FastCore eS mP hPN hSq h3 h4))

def hkNearIvBiased (r : Nat) : Iv :=
  match Nat.beq r 0 with
  | true => ivZero
  | false =>
    let rSq := Nat.mul r r
    let lg := logDivBiased r S
    let f := ivOfBiasedDiv (Nat.div lg.1 2) (Nat.div (Nat.add lg.2 1) 2) BIAS_34 1
    ivMulSignedNat1 (Nat.div rSq S) (Nat.div (Nat.add rSq Sm1) S) false f

def hkDeg3Acc (acc : Acc4) (wNeg : Bool) (wLo wHi : Nat) (eS mP : Int) (hPN h3 h4 h2Lo h2Hi : Nat) : Acc4 :=
  let (negT, at0) := match Int.sub eS mP with | Int.ofNat v => (false, v) | Int.negSucc v => (true, Nat.add v 1)
  match Nat.ble (Nat.add (Nat.mul 23 hPN) 1) (Nat.mul 20 at0) with
  | true =>
    let lg := logDivBiased at0 S
    let hlgLo := Nat.div lg.1 2
    let hlgHi := Nat.div (Nat.add lg.2 1) 2
    let atSq := Nat.mul at0 at0
    let t2Lo := Nat.div atSq S
    let t2Hi := Nat.div (Nat.add atSq Sm1) S
    let wt0Lo := Nat.div (Nat.mul wLo t2Lo) S
    let wt0Hi := Nat.div (Nat.add (Nat.mul wHi t2Hi) Sm1) S
    let denom := Nat.sub at0 hPN
    let d24 := Nat.mul 24 (Nat.mul S (Nat.mul denom denom))
    let tail := Nat.div (Nat.add h4 (Nat.sub d24 1)) d24
    let wTail := Nat.div (Nat.add (Nat.mul wHi tail) Sm1) S
    let a0 := acc1AddPosNeg (acc1AddMulBiased acc.1 wNeg wt0Lo wt0Hi hlgLo hlgHi BIAS_34) wTail wTail
    let hpat := Nat.mul hPN at0
    let htLo := Nat.div hpat S
    let htHi := Nat.div (Nat.add hpat Sm1) S
    let wt1Lo := Nat.div (Nat.mul wLo htLo) S
    let wt1Hi := Nat.div (Nat.add (Nat.mul wHi htHi) Sm1) S
    let a1 := acc1AddMulBiased acc.2.1 (Bool.xor wNeg (!negT)) wt1Lo wt1Hi lg.1 lg.2 BIAS_1
    let wt2Lo := Nat.div (Nat.mul wLo h2Lo) S
    let wt2Hi := Nat.div (Nat.add (Nat.mul wHi h2Hi) Sm1) S
    let a2 := acc1AddMulBiased acc.2.2.1 wNeg wt2Lo wt2Hi hlgLo hlgHi BIAS_HALF
    let d6 := Nat.mul 6 (Nat.mul S at0)
    let c3Lo := Nat.div h3 d6
    let c3Hi := Nat.div (Nat.add h3 (Nat.sub d6 1)) d6
    let a3 := acc1AddMulSNat acc.2.2.2 wNeg wLo wHi (!negT, c3Lo, c3Hi)
    (a0, a1, a2, a3)
  | false =>
    let loIv := hkNearIvBiased (Nat.add at0 hPN)
    let hiIv := hkNearIvBiased (Nat.sub at0 hPN)
    let c0Iv : Iv := (loIv.1, hiIv.2)
    let wIv : Iv := match wNeg with
      | false => (Int.ofNat wLo, Int.ofNat wHi)
      | true => (Int.negOfNat wHi, Int.negOfNat wLo)
    (acc1AddIv acc.1 (ivMul wIv c0Iv), acc.2.1, acc.2.2.1, acc.2.2.2)

def hkDeg3AccJump (acc : Acc4) (sL sR : Iv) (eS mP : Int) (hPN h3 h4 h2Lo h2Hi : Nat) : Acc4 :=
  let jLo := Int.sub sR.1 sL.2
  let jHi := Int.sub sR.2 sL.1
  match jLo, jHi with
  | Int.ofNat a, Int.ofNat b => hkDeg3Acc acc true (Nat.mul 2 a) (Nat.mul 2 b) eS mP hPN h3 h4 h2Lo h2Hi
  | Int.negSucc a, Int.negSucc b => hkDeg3Acc acc false (Nat.mul 2 (Nat.add b 1)) (Nat.mul 2 (Nat.add a 1)) eS mP hPN h3 h4 h2Lo h2Hi
  | _, _ =>
    let wHk := ivScaleInt (jLo, jHi) (-2)
    acc4AddPoly3 acc (poly3MulIv wHk (hkDeg3FastCore eS mP hPN h3 h4 h2Lo h2Hi))

def evalRunHkLoopAcc (getKS : Nat → Int × Iv) (mP : Int) (hPN h3 h4 h2Lo h2Hi : Nat)
    (r1 : Nat) : Nat → Nat → Iv → Acc4 → Acc4
  | 0, _, _, acc => acc
  | n + 1, i, sL, acc =>
    let ks := getKS i
    let sR := match Nat.ble (Nat.add i 1) r1 with | true => ks.2 | false => ivZero
    evalRunHkLoopAcc getKS mP hPN h3 h4 h2Lo h2Hi r1 n (Nat.add i 1) sR
      (hkDeg3AccJump acc sL sR ks.1 mP hPN h3 h4 h2Lo h2Hi)

def evalRunsLoopAcc (getKS : Nat → Int × Iv) (getHeight : Nat → Iv) (mP : Int)
    (hPN hSq h3 h4 h2Lo h2Hi nSegs : Nat) : List (Nat × Nat) → Acc4 → Bool × Acc4
  | [], acc => (true, acc)
  | (r0, r1) :: rest, acc =>
    let k0 := (getKS r0).1; let k1 := (getKS r1).1
    let d0 := (Int.sub k0 mP).natAbs
    let d1 := (Int.sub k1 mP).natAbs
    let okA := Nat.beq r0 0 || Nat.ble (Nat.add hPN 1) d0
    let okB := Nat.ble nSegs r1 || Nat.ble (Nat.add hPN 1) d1
    match okA && okB && Nat.ble (Nat.add r0 1) r1 && Nat.ble r1 nSegs with
    | false => (false, acc)
    | true =>
      let acc1 :=
        match Nat.ble (Nat.add r1 1) nSegs with
        | true =>
          let h1 := getHeight r1
          match h1.1, h1.2 with
          | Int.ofNat a, Int.ofNat b => hdDeg3Acc acc true (Nat.mul 2 a) (Nat.mul 2 b) k1 mP hPN hSq h3 h4
          | _, _ => hdDeg3AccIv acc (ivScaleInt h1 (-2)) k1 mP hPN hSq h3 h4
        | false => acc
      let acc2 :=
        match Nat.ble 1 r0 with
        | true =>
          let h0 := getHeight r0
          match h0.1, h0.2 with
          | Int.ofNat a, Int.ofNat b => hdDeg3Acc acc1 false (Nat.mul 2 a) (Nat.mul 2 b) k0 mP hPN hSq h3 h4
          | _, _ => hdDeg3AccIv acc1 (ivScaleInt h0 2) k0 mP hPN hSq h3 h4
        | false => acc1
      let acc3 := evalRunHkLoopAcc getKS mP hPN h3 h4 h2Lo h2Hi r1 (Nat.sub (Nat.add r1 1) r0) r0 ivZero acc2
      evalRunsLoopAcc getKS getHeight mP hPN hSq h3 h4 h2Lo h2Hi nSegs rest acc3

def hdFactStep (acc : HdAcc) (wNeg : Bool) (wLo wHi : Nat) (eS mP : Int) (hPN : Nat) : HdAcc :=
  let (negT, at0) := match Int.sub eS mP with | Int.ofNat v => (false, v) | Int.negSucc v => (true, Nat.add v 1)
  let lg := logDivBiased at0 S
  let dLg := Nat.sub lg.2 lg.1
  let dW := Nat.sub wHi wLo
  let wt0 := Nat.mul wLo at0
  let sgn0 := Bool.xor wNeg negT
  let c0 := hkCAdd acc.1 sgn0 (Nat.mul wt0 lg.1) wt0
  let c1 := hkCAdd acc.2.1 (Bool.xor wNeg true) (Nat.mul wLo lg.1) wLo
  let q2 := Nat.div (Nat.mul S wLo) at0
  let c2 := pairAdd acc.2.2.1 sgn0 q2
  let q3 := Nat.div (Nat.mul SP2 wLo) (Nat.mul at0 at0)
  let c3 := pairAdd acc.2.2.2.1 wNeg q3
  let denom := Nat.sub at0 hPN
  let d3 := Nat.mul denom (Nat.mul denom denom)
  let qT := Nat.div (Nat.mul SP3 wHi) d3
  let er := acc.2.2.2.2.1
  let er' := (Nat.add er.1 (Nat.mul wt0 dLg), Nat.add er.2.1 qT,
              Nat.add er.2.2.1 dW, Nat.add er.2.2.2 1)
  (c0, c1, c2, c3, er', acc.2.2.2.2.2)

def hdFactStepIv (acc : HdAcc) (w : Iv) (eS mP : Int) (hPN hSq h3 h4 : Nat) : HdAcc :=
  match w.1, w.2 with
  | Int.ofNat wLo, Int.ofNat wHi => hdFactStep acc false wLo wHi eS mP hPN
  | Int.negSucc wHiM, Int.negSucc wLoM => hdFactStep acc true (Nat.add wLoM 1) (Nat.add wHiM 1) eS mP hPN
  | _, _ =>
    (acc.1, acc.2.1, acc.2.2.1, acc.2.2.2.1, acc.2.2.2.2.1,
     poly3Add acc.2.2.2.2.2 (poly3MulIv w (hdDeg3FastCore eS mP hPN hSq h3 h4)))

def hkFactStep (acc : HkAcc) (wNeg : Bool) (wLo wHi : Nat) (eS mP : Int) (hPN : Nat) : HkAcc :=
  let (negT, at0) := match Int.sub eS mP with | Int.ofNat v => (false, v) | Int.negSucc v => (true, Nat.add v 1)
  match Nat.ble (Nat.add (Nat.mul 23 hPN) 1) (Nat.mul 20 at0) with
  | true =>
    let lg := logDivBiased at0 S
    let hlg := Nat.div lg.1 2
    let dLg := Nat.sub lg.2 lg.1
    let dW := Nat.sub wHi wLo
    let wt1 := Nat.mul wLo at0
    let wt0 := Nat.mul wt1 at0
    let c0 := hkCAdd acc.1 wNeg (Nat.mul wt0 hlg) wt0
    let sgn1 := Bool.xor wNeg (!negT)
    let c1 := hkCAdd acc.2.1 sgn1 (Nat.mul wt1 lg.1) wt1
    let c2 := hkCAdd acc.2.2.1 wNeg (Nat.mul wLo hlg) wLo
    let q3 := Nat.div (Nat.mul S wLo) at0
    let c3 := pairAdd acc.2.2.2.1 sgn1 q3
    let denom := Nat.sub at0 hPN
    let tden := Nat.mul denom denom
    let qT := Nat.div (Nat.mul SP2 wHi) tden
    let er := acc.2.2.2.2.1
    let er' := (Nat.add er.1 (Nat.mul wt0 (Nat.add dLg 1)), Nat.add er.2.1 qT,
                Nat.add er.2.2.1 dW, Nat.add er.2.2.2 1)
    (c0, c1, c2, c3, er', acc.2.2.2.2.2)
  | false =>
    let loIv := hkNearIvBiased (Nat.add at0 hPN)
    let hiIv := hkNearIvBiased (Nat.sub at0 hPN)
    let c0Iv : Iv := (loIv.1, hiIv.2)
    let wIv : Iv := match wNeg with
      | false => (Int.ofNat wLo, Int.ofNat wHi)
      | true => (Int.negOfNat wHi, Int.negOfNat wLo)
    let ep := acc.2.2.2.2.2
    (acc.1, acc.2.1, acc.2.2.1, acc.2.2.2.1, acc.2.2.2.2.1,
     (ivAdd ep.1 (ivMul wIv c0Iv), ep.2.1, ep.2.2.1, ep.2.2.2))

def hkFactStepJump (acc : HkAcc) (sL sR : Iv) (eS mP : Int) (hPN : Nat) : HkAcc :=
  let jLo := Int.sub sR.1 sL.2
  let jHi := Int.sub sR.2 sL.1
  match jLo, jHi with
  | Int.ofNat a, Int.ofNat b => hkFactStep acc true (Nat.mul 2 a) (Nat.mul 2 b) eS mP hPN
  | Int.negSucc a, Int.negSucc b => hkFactStep acc false (Nat.mul 2 (Nat.add b 1)) (Nat.mul 2 (Nat.add a 1)) eS mP hPN
  | _, _ =>
    let hSq := Nat.mul hPN hPN
    let h3 := Nat.mul hSq hPN
    let h4 := Nat.mul hSq hSq
    let h2Lo := Nat.div hSq S
    let h2Hi := Nat.div (Nat.add hSq Sm1) S
    let wHk := ivScaleInt (jLo, jHi) (-2)
    (acc.1, acc.2.1, acc.2.2.1, acc.2.2.2.1, acc.2.2.2.2.1,
     poly3Add acc.2.2.2.2.2 (poly3MulIv wHk (hkDeg3FastCore eS mP hPN h3 h4 h2Lo h2Hi)))

def evalRunHkLoopFact (getKS : Nat → Int × Iv) (mP : Int) (hPN r1 : Nat) :
    Nat → Nat → Iv → HkAcc → HkAcc
  | 0, _, _, acc => acc
  | n + 1, i, sL, acc =>
    let ks := getKS i
    let sR := match Nat.ble (Nat.add i 1) r1 with | true => ks.2 | false => ivZero
    evalRunHkLoopFact getKS mP hPN r1 n (Nat.add i 1) sR
      (hkFactStepJump acc sL sR ks.1 mP hPN)

def evalRunsLoopFact (getKS : Nat → Int × Iv) (getHeight : Nat → Iv) (mP : Int)
    (hPN hSq h3 h4 nSegs : Nat) : List (Nat × Nat) → HkAcc → HdAcc → Bool × HkAcc × HdAcc
  | [], hkA, hdA => (true, hkA, hdA)
  | (r0, r1) :: rest, hkA, hdA =>
    let k0 := (getKS r0).1; let k1 := (getKS r1).1
    let d0 := (Int.sub k0 mP).natAbs
    let d1 := (Int.sub k1 mP).natAbs
    let okA := Nat.beq r0 0 || Nat.ble (Nat.add hPN 1) d0
    let okB := Nat.ble nSegs r1 || Nat.ble (Nat.add hPN 1) d1
    match okA && okB && Nat.ble (Nat.add r0 1) r1 && Nat.ble r1 nSegs with
    | false => (false, hkA, hdA)
    | true =>
      let hd1 :=
        match Nat.ble (Nat.add r1 1) nSegs with
        | true =>
          let h1 := getHeight r1
          match h1.1, h1.2 with
          | Int.ofNat a, Int.ofNat b => hdFactStep hdA true (Nat.mul 2 a) (Nat.mul 2 b) k1 mP hPN
          | _, _ => hdFactStepIv hdA (ivScaleInt h1 (-2)) k1 mP hPN hSq h3 h4
        | false => hdA
      let hd2 :=
        match Nat.ble 1 r0 with
        | true =>
          let h0 := getHeight r0
          match h0.1, h0.2 with
          | Int.ofNat a, Int.ofNat b => hdFactStep hd1 false (Nat.mul 2 a) (Nat.mul 2 b) k0 mP hPN
          | _, _ => hdFactStepIv hd1 (ivScaleInt h0 2) k0 mP hPN hSq h3 h4
        | false => hd1
      let hk1 := evalRunHkLoopFact getKS mP hPN r1 (Nat.sub (Nat.add r1 1) r0) r0 ivZero hkA
      evalRunsLoopFact getKS getHeight mP hPN hSq h3 h4 nSegs rest hk1 hd2

def polyDeg3LowerFast (coeff : List Int) (wIv : Iv) (mP hP : Int) : Poly3 :=
  let b := polyShiftFast coeff mP hP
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

def evalPolysLoopFast (mP hP : Int) : List (List Int × Iv) → Poly3 → Poly3
  | [], acc => acc
  | (coeff, wIv) :: rest, acc =>
    evalPolysLoopFast mP hP rest (poly3Add acc (polyDeg3LowerFast coeff wIv mP hP))

def tryAbsorbPolyFast (coeff : List Int) (wIv : Iv) (mP hP : Int) : Option LocalPoly :=
  let b := polyShiftFast coeff mP hP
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
  match polyPowLogStartPre A rhoHi nLog with
  | none => none
  | some (sPoly, totErr) =>
    let finalErr := Int.add totErr tLog
    if !(cshrS (Int.mul wIv.2 finalErr) ≤ polyAbsorbEps) then none else
    let lg0Lo := (ivLogRat b0Pos.1.natAbs S).1
    let lg0Hi := (ivLogRat b0Pos.2.natAbs S).2
    let negW := ivNeg wIv
    let fullPoly := addConstErr0 lg0Lo lg0Hi finalErr sPoly
    some (fullPoly.map fun c => ivMul negW c)

def absorbPolysMaskedFast (mP hP : Int) :
    List (List Int × Iv) → Nat → LocalPoly → List (List Int × Iv) → LocalPoly × List (List Int × Iv)
  | [], _, L, remRev => (L, remRev.reverse)
  | p :: rest, mask, L, remRev =>
    match Nat.beq mask 0 with
    | true => (L, remRev.reverse ++ p :: rest)
    | false =>
      let mNext := Nat.div mask 2
      match Nat.beq (Nat.mod mask 2) 1 with
      | true =>
        match tryAbsorbPolyFast p.1 p.2 mP hP with
        | some deltaL => absorbPolysMaskedFast mP hP rest mNext (listIvAdd L deltaL) remRev
        | none => absorbPolysMaskedFast mP hP rest mNext L (p :: remRev)
      | false =>
        absorbPolysMaskedFast mP hP rest mNext L (p :: remRev)

def checkLeafPanelAccRuns (getKS : Nat → Int × Iv)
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
        let pAll := evalPolysLoopFast mP hP polys pRuns
        intLeFast 1 (cubicMinLo pAll)

def checkLeafPanelAcc (getTree : Nat → TreeNode) (getKS : Nat → Int × Iv)
    (getHeight : Nat → Iv) (polys : List (List Int × Iv))
    (cBase : Iv) (nSegs : Nat) (mP hP : Int) (Lcur : LocalPoly) (stillNear : List Nat) : Bool :=
  match mergeNodeRunsNat getTree stillNear with
  | (false, _) => false
  | (true, runs) => checkLeafPanelAccRuns getKS getHeight polys cBase nSegs mP hP Lcur runs

end Trace86.Fmm

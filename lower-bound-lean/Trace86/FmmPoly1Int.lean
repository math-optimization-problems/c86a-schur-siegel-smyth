module

public import Trace86.FmmPanelStep2

@[expose] public section

namespace Trace86.Fmm

open AuxCore

def S_LOG_MAX : Nat := 431359146674410236714672241392314090778194310760649159697657763987455
def S_3 : Nat := 3802951800684688204490109616128
def LOG_BIAS_I : Int := 162259276829213363391578010288128
def POLY_EPS_NAT : Nat := 12676506002282294014

-- 1-Int ODE+FTC Kronecker parameters (handles |k * L_k| <= 80*S, deg <= 14):
-- 15 * (2 * M_ODE)^2 = 60 * 6400 * S^2 < 640000 * S^2 < B_ODE = 64 * M_ODE^2!
def M_ODE : Nat := 101412048018258352119736256430080
def MM_ODE : Nat := 10284403483257537763468557390983440656142099160209874145928806400
def B_ODE : Nat := 658201822928482416861987673022940201993094346253431945339443609600

-- Smaller 9-limb parameters for fast deg-8 path (handles |k * L_k| <= 16*S, deg <= 8):
-- 9 * (2 * M_ODE8)^2 = 36 * M_ODE8^2 < 64 * M_ODE8^2 = B_ODE8!
def M_ODE8 : Nat := 20282409603651670423947251286016
def MM_ODE8 : Nat := 411376139330301510538742295639337626245683966408394965837152256
def B_ODE8 : Nat := 26328072917139296674479506920917608079723773850137277813577744384

def mulCeilSP (x y : Nat) : Nat :=
  Nat.div (Nat.add Sm1 (Nat.mul x y)) S

def divCeilNat (num den : Nat) : Nat :=
  Nat.div (Nat.add (Nat.sub den 1) num) den

def powCeilNat (r : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => powCeilNat r n (mulCeilSP acc r)

def max1Nat (n : Nat) : Nat :=
  match Nat.beq n 0 with | true => 1 | false => n

-- Pure Ruffini-Horner synthetic division at m = mP / S (zero error-tracking overhead!).
-- Pascal bound: after p passes (1-indexed), entry j (0-indexed from leading coeff)
-- has error <= (Nat.choose (j + p) p - 1) * M^j where M = max 1 (ceil(|mP|/S)).
def hornerPureGo (mP : Int) : List Int → Int → List Int → Int × List Int
  | [], acc, qRev => (acc, qRev.reverse)
  | c :: rest, acc, qRev =>
    hornerPureGo mP rest (Int.add (intDivPos (Int.mul acc mP) S) c) (acc :: qRev)

def hornerPure (mP : Int) : List Int → Int × List Int
  | [] => (0, [])
  | c0 :: rest => hornerPureGo mP rest c0 []

def natPowFast (b : Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => Nat.mul b (natPowFast b n)

def chooseUp (n : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => Nat.div (Nat.mul (chooseUp n k) (Nat.sub n k)) (Nat.add k 1)

-- Full Ruffini-Horner shift + h^k scaling (returns low-to-high (v_k, e_k)):
def polyShiftHornerGo (mP hP : Int) (M d : Nat) :
    Nat → List Int → Int → Nat → List (Int × Nat)
  | 0, _, _, _ => []
  | _, [], _, _ => []
  | fuel + 1, p, hp, k =>
    let (rem, q) := hornerPure mP p
    let eRem := Nat.mul (Nat.sub (chooseUp (Nat.add d 1) (Nat.add k 1)) 1) (natPowFast M (Nat.sub d k))
    let vk := match Nat.beq k 0 with | true => rem | false => intDivPos (Int.mul rem hp) S
    let ek := match Nat.beq k 0 with
      | true => eRem
      | false => Nat.add 1 (Nat.add eRem (mulCeilSP (Nat.add rem.natAbs eRem) k))
    let hpNext := intDivPos (Int.mul hp hP) S
    (vk, ek) :: polyShiftHornerGo mP hP M d fuel q hpNext (Nat.add k 1)

def polyShiftHorner1Int (coeff : List Int) (mP hP : Int) : List (Int × Nat) :=
  match coeff with
  | [] => [(0, 0)]
  | _ =>
    let M := max1Nat (Nat.div (Nat.add Sm1 mP.natAbs) S)
    let cS := coeff.map (fun c => Int.mul c SI)
    let d := Nat.sub coeff.length 1
    polyShiftHornerGo mP hP M d coeff.length cS SI 0

def hornerAbsBound (xHi eIn : Nat) : List Int → Nat → Nat
  | [], acc => acc
  | c :: rest, acc =>
    hornerAbsBound xHi eIn rest (Nat.add (mulCeilSP acc xHi) (Nat.add c.natAbs eIn))

def sumAbsErrList : List (Int × Nat) → Nat
  | [] => 0
  | (v, e) :: rest => Nat.add (Nat.add v.natAbs e) (sumAbsErrList rest)

def sumRemDivList (b0Lo : Nat) : List (Int × Nat) → Nat
  | [] => 0
  | (v, e) :: rest =>
    Nat.add (divCeilNat (Nat.mul S (Nat.add v.natAbs e)) b0Lo) (sumRemDivList b0Lo rest)

def normPolyItem (negB0 : Bool) (b0Abs b0Lo e0 : Nat) (ve : Int × Nat) : Int × Nat :=
  let sv := match negB0 with | true => Int.neg ve.1 | false => ve.1
  let a := intDivPos (Int.mul sv SI) b0Abs
  let ea := Nat.add 1 (divCeilNat (Nat.add (Nat.mul S ve.2) (Nat.mul (Nat.add a.natAbs 1) e0)) b0Lo)
  (a, ea)

def normPolyN (negB0 : Bool) (b0Abs b0Lo e0 : Nat) :
    Nat → List (Int × Nat) → List Int × Nat × Nat
  | 0, rem => ([], 0, sumRemDivList b0Lo rem)
  | n + 1, [] =>
    let (as, rA, eQ) := normPolyN negB0 b0Abs b0Lo e0 n []
    (0 :: as, rA, eQ)
  | n + 1, ve :: rest =>
    let (a, ea) := normPolyItem negB0 b0Abs b0Lo e0 ve
    let (as, rA, eQ) := normPolyN negB0 b0Abs b0Lo e0 n rest
    (a :: as, Nat.add a.natAbs rA, Nat.add ea eQ)

def sumAbsNatList : List Int → Nat
  | [] => 0
  | x :: xs => Nat.add x.natAbs (sumAbsNatList xs)

def dotLists : List Int → List Int → Int → Int
  | [], _, acc => acc
  | _, [], acc => acc
  | x :: xs, y :: ys, acc => dotLists xs ys (Int.add acc (Int.mul x y))

-- Untrusted witness finder for L(u) ≈ log(1 + A(u)) via L'(u)*(1+A(u)) = A'(u):
def odeBuildDL (aTail : List Int) : Nat → Nat → List Int → List Int → List Int
  | 0, _, _, dLRev => dLRev.reverse
  | rem + 1, k, aRem, dLRev =>
    let ak := aRem.headD 0
    let sumProd := dotLists dLRev aTail 0
    let dLk := Int.sub (Int.mul (Int.ofNat k) ak) (intDivPos sumProd S)
    odeBuildDL aTail rem (Nat.add k 1) aRem.tail (dLk :: dLRev)

def divByIdx : Nat → List Int → List Int
  | _, [] => []
  | k, x :: xs => intDivPos x k :: divByIdx (Nat.add k 1) xs

def mulByIdx : Nat → List Int → List Int
  | _, [] => []
  | k, x :: xs => Int.mul (Int.ofNat k) x :: mulByIdx (Nat.add k 1) xs

def biasODEWith (M : Nat) (x : Int) : Nat × Nat :=
  match x with
  | Int.ofNat n => (Nat.sub n M, Nat.add M n)
  | Int.negSucc n => let a := Nat.add n 1; (Nat.sub a M, Nat.sub M a)

def pack9ODE (xs : List Int) : Nat × Nat × List Nat × List Nat :=
  match xs with
  | [x0, x1, x2, x3, x4, x5, x6, x7, x8] =>
    let (b0, q0) := biasODEWith M_ODE8 x0; let (b1, q1) := biasODEWith M_ODE8 x1
    let (b2, q2) := biasODEWith M_ODE8 x2; let (b3, q3) := biasODEWith M_ODE8 x3
    let (b4, q4) := biasODEWith M_ODE8 x4; let (b5, q5) := biasODEWith M_ODE8 x5
    let (b6, q6) := biasODEWith M_ODE8 x6; let (b7, q7) := biasODEWith M_ODE8 x7
    let (b8, q8) := biasODEWith M_ODE8 x8
    let bad := Nat.add b0 (Nat.add b1 (Nat.add b2 (Nat.add b3 (Nat.add b4
      (Nat.add b5 (Nat.add b6 (Nat.add b7 b8)))))))
    let p := Nat.add q0 (Nat.mul B_ODE8 (Nat.add q1 (Nat.mul B_ODE8 (Nat.add q2 (Nat.mul B_ODE8
      (Nat.add q3 (Nat.mul B_ODE8 (Nat.add q4 (Nat.mul B_ODE8 (Nat.add q5 (Nat.mul B_ODE8
      (Nat.add q6 (Nat.mul B_ODE8 (Nat.add q7 (Nat.mul B_ODE8 q8)))))))))))))))
    let s0 := q0; let s1 := Nat.add s0 q1; let s2 := Nat.add s1 q2; let s3 := Nat.add s2 q3
    let s4 := Nat.add s3 q4; let s5 := Nat.add s4 q5; let s6 := Nat.add s5 q6
    let s7 := Nat.add s6 q7; let s8 := Nat.add s7 q8
    let t8 := q8; let t7 := Nat.add t8 q7; let t6 := Nat.add t7 q6; let t5 := Nat.add t6 q5
    let t4 := Nat.add t5 q4; let t3 := Nat.add t4 q3; let t2 := Nat.add t3 q2; let t1 := Nat.add t2 q1
    (bad, p, [s0, s1, s2, s3, s4, s5, s6, s7, s8], [t1, t2, t3, t4, t5, t6, t7, t8])
  | _ => (1, 0, [], [])

def pack15ODE (xs : List Int) : Nat × Nat × List Nat × List Nat :=
  match xs with
  | [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14] =>
    let (b0, q0) := biasODEWith M_ODE x0; let (b1, q1) := biasODEWith M_ODE x1
    let (b2, q2) := biasODEWith M_ODE x2; let (b3, q3) := biasODEWith M_ODE x3
    let (b4, q4) := biasODEWith M_ODE x4; let (b5, q5) := biasODEWith M_ODE x5
    let (b6, q6) := biasODEWith M_ODE x6; let (b7, q7) := biasODEWith M_ODE x7
    let (b8, q8) := biasODEWith M_ODE x8; let (b9, q9) := biasODEWith M_ODE x9
    let (b10, q10) := biasODEWith M_ODE x10; let (b11, q11) := biasODEWith M_ODE x11
    let (b12, q12) := biasODEWith M_ODE x12; let (b13, q13) := biasODEWith M_ODE x13
    let (b14, q14) := biasODEWith M_ODE x14
    let bad := Nat.add b0 (Nat.add b1 (Nat.add b2 (Nat.add b3 (Nat.add b4 (Nat.add b5
      (Nat.add b6 (Nat.add b7 (Nat.add b8 (Nat.add b9 (Nat.add b10 (Nat.add b11
      (Nat.add b12 (Nat.add b13 b14)))))))))))))
    let p := Nat.add q0 (Nat.mul B_ODE (Nat.add q1 (Nat.mul B_ODE (Nat.add q2 (Nat.mul B_ODE
      (Nat.add q3 (Nat.mul B_ODE (Nat.add q4 (Nat.mul B_ODE (Nat.add q5 (Nat.mul B_ODE
      (Nat.add q6 (Nat.mul B_ODE (Nat.add q7 (Nat.mul B_ODE (Nat.add q8 (Nat.mul B_ODE
      (Nat.add q9 (Nat.mul B_ODE (Nat.add q10 (Nat.mul B_ODE (Nat.add q11 (Nat.mul B_ODE
      (Nat.add q12 (Nat.mul B_ODE (Nat.add q13 (Nat.mul B_ODE q14)))))))))))))))))))))))))))
    let s0 := q0; let s1 := Nat.add s0 q1; let s2 := Nat.add s1 q2; let s3 := Nat.add s2 q3
    let s4 := Nat.add s3 q4; let s5 := Nat.add s4 q5; let s6 := Nat.add s5 q6; let s7 := Nat.add s6 q7
    let s8 := Nat.add s7 q8; let s9 := Nat.add s8 q9; let s10 := Nat.add s9 q10; let s11 := Nat.add s10 q11
    let s12 := Nat.add s11 q12; let s13 := Nat.add s12 q13; let s14 := Nat.add s13 q14
    let t14 := q14; let t13 := Nat.add t14 q13; let t12 := Nat.add t13 q12; let t11 := Nat.add t12 q11
    let t10 := Nat.add t11 q10; let t9 := Nat.add t10 q9; let t8 := Nat.add t9 q8; let t7 := Nat.add t8 q7
    let t6 := Nat.add t7 q6; let t5 := Nat.add t6 q5; let t4 := Nat.add t5 q4; let t3 := Nat.add t4 q3
    let t2 := Nat.add t3 q2; let t1 := Nat.add t2 q1
    (bad, p, [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14],
     [t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14])
  | _ => (1, 0, [], [])

def odeErrTerm (M MM cnt r1 l sA sB : Nat) (ap : Int) : Nat :=
  let pos := Nat.add l (Nat.mul cnt MM)
  let neg := Nat.mul M (Nat.add sA sB)
  let prod := Int.sub (Int.ofNat pos) (Int.ofNat neg)
  let diff := (Int.sub prod (Int.mul ap SI)).natAbs
  let den := Nat.mul S r1
  Nat.div (Nat.add (Nat.sub den 1) diff) den

def odeErrHiTerm (M MM cnt r1 l tA tB : Nat) : Nat :=
  let pos := Nat.add l (Nat.mul cnt MM)
  let neg := Nat.mul M (Nat.add tA tB)
  let diff := match Nat.ble neg pos with | true => Nat.sub pos neg | false => Nat.sub neg pos
  let den := Nat.mul S r1
  Nat.div (Nat.add (Nat.sub den 1) diff) den

def sumODEErr9 (pL : Nat) (sAs sBs tAs tBs : List Nat) (aPrime : List Int) : Option Nat :=
  match sAs, sBs, tAs, tBs, aPrime with
  | [sA0, sA1, sA2, sA3, sA4, sA5, sA6, sA7, sA8],
    [sB0, sB1, sB2, sB3, sB4, sB5, sB6, sB7, sB8],
    [tA1, tA2, tA3, tA4, tA5, tA6, tA7, tA8],
    [tB1, tB2, tB3, tB4, tB5, tB6, tB7, tB8],
    [ap0, ap1, ap2, ap3, ap4, ap5, ap6, ap7] =>
    let e0 := odeErrTerm M_ODE8 MM_ODE8 1 1 (Nat.mod pL B_ODE8) sA0 sB0 ap0; let pL := Nat.div pL B_ODE8
    let e1 := odeErrTerm M_ODE8 MM_ODE8 2 2 (Nat.mod pL B_ODE8) sA1 sB1 ap1; let pL := Nat.div pL B_ODE8
    let e2 := odeErrTerm M_ODE8 MM_ODE8 3 3 (Nat.mod pL B_ODE8) sA2 sB2 ap2; let pL := Nat.div pL B_ODE8
    let e3 := odeErrTerm M_ODE8 MM_ODE8 4 4 (Nat.mod pL B_ODE8) sA3 sB3 ap3; let pL := Nat.div pL B_ODE8
    let e4 := odeErrTerm M_ODE8 MM_ODE8 5 5 (Nat.mod pL B_ODE8) sA4 sB4 ap4; let pL := Nat.div pL B_ODE8
    let e5 := odeErrTerm M_ODE8 MM_ODE8 6 6 (Nat.mod pL B_ODE8) sA5 sB5 ap5; let pL := Nat.div pL B_ODE8
    let e6 := odeErrTerm M_ODE8 MM_ODE8 7 7 (Nat.mod pL B_ODE8) sA6 sB6 ap6; let pL := Nat.div pL B_ODE8
    let e7 := odeErrTerm M_ODE8 MM_ODE8 8 8 (Nat.mod pL B_ODE8) sA7 sB7 ap7; let pL := Nat.div pL B_ODE8
    let e8 := odeErrHiTerm M_ODE8 MM_ODE8 9 9 (Nat.mod pL B_ODE8) sA8 sB8; let pL := Nat.div pL B_ODE8
    let e9 := odeErrHiTerm M_ODE8 MM_ODE8 8 10 (Nat.mod pL B_ODE8) tA1 tB1; let pL := Nat.div pL B_ODE8
    let e10 := odeErrHiTerm M_ODE8 MM_ODE8 7 11 (Nat.mod pL B_ODE8) tA2 tB2; let pL := Nat.div pL B_ODE8
    let e11 := odeErrHiTerm M_ODE8 MM_ODE8 6 12 (Nat.mod pL B_ODE8) tA3 tB3; let pL := Nat.div pL B_ODE8
    let e12 := odeErrHiTerm M_ODE8 MM_ODE8 5 13 (Nat.mod pL B_ODE8) tA4 tB4; let pL := Nat.div pL B_ODE8
    let e13 := odeErrHiTerm M_ODE8 MM_ODE8 4 14 (Nat.mod pL B_ODE8) tA5 tB5; let pL := Nat.div pL B_ODE8
    let e14 := odeErrHiTerm M_ODE8 MM_ODE8 3 15 (Nat.mod pL B_ODE8) tA6 tB6; let pL := Nat.div pL B_ODE8
    let e15 := odeErrHiTerm M_ODE8 MM_ODE8 2 16 (Nat.mod pL B_ODE8) tA7 tB7; let pL := Nat.div pL B_ODE8
    let e16 := odeErrHiTerm M_ODE8 MM_ODE8 1 17 (Nat.mod pL B_ODE8) tA8 tB8
    some (Nat.add e0 (Nat.add e1 (Nat.add e2 (Nat.add e3 (Nat.add e4 (Nat.add e5 (Nat.add e6
      (Nat.add e7 (Nat.add e8 (Nat.add e9 (Nat.add e10 (Nat.add e11 (Nat.add e12 (Nat.add e13
      (Nat.add e14 (Nat.add e15 e16))))))))))))))))
  | _, _, _, _, _ => none

def sumODEErr15 (pL : Nat) (sAs sBs tAs tBs : List Nat) (aPrime : List Int) : Option Nat :=
  match sAs, sBs, tAs, tBs, aPrime with
  | [sA0, sA1, sA2, sA3, sA4, sA5, sA6, sA7, sA8, sA9, sA10, sA11, sA12, sA13, sA14],
    [sB0, sB1, sB2, sB3, sB4, sB5, sB6, sB7, sB8, sB9, sB10, sB11, sB12, sB13, sB14],
    [tA1, tA2, tA3, tA4, tA5, tA6, tA7, tA8, tA9, tA10, tA11, tA12, tA13, tA14],
    [tB1, tB2, tB3, tB4, tB5, tB6, tB7, tB8, tB9, tB10, tB11, tB12, tB13, tB14],
    [ap0, ap1, ap2, ap3, ap4, ap5, ap6, ap7, ap8, ap9, ap10, ap11, ap12, ap13] =>
    let e0 := odeErrTerm M_ODE MM_ODE 1 1 (Nat.mod pL B_ODE) sA0 sB0 ap0; let pL := Nat.div pL B_ODE
    let e1 := odeErrTerm M_ODE MM_ODE 2 2 (Nat.mod pL B_ODE) sA1 sB1 ap1; let pL := Nat.div pL B_ODE
    let e2 := odeErrTerm M_ODE MM_ODE 3 3 (Nat.mod pL B_ODE) sA2 sB2 ap2; let pL := Nat.div pL B_ODE
    let e3 := odeErrTerm M_ODE MM_ODE 4 4 (Nat.mod pL B_ODE) sA3 sB3 ap3; let pL := Nat.div pL B_ODE
    let e4 := odeErrTerm M_ODE MM_ODE 5 5 (Nat.mod pL B_ODE) sA4 sB4 ap4; let pL := Nat.div pL B_ODE
    let e5 := odeErrTerm M_ODE MM_ODE 6 6 (Nat.mod pL B_ODE) sA5 sB5 ap5; let pL := Nat.div pL B_ODE
    let e6 := odeErrTerm M_ODE MM_ODE 7 7 (Nat.mod pL B_ODE) sA6 sB6 ap6; let pL := Nat.div pL B_ODE
    let e7 := odeErrTerm M_ODE MM_ODE 8 8 (Nat.mod pL B_ODE) sA7 sB7 ap7; let pL := Nat.div pL B_ODE
    let e8 := odeErrTerm M_ODE MM_ODE 9 9 (Nat.mod pL B_ODE) sA8 sB8 ap8; let pL := Nat.div pL B_ODE
    let e9 := odeErrTerm M_ODE MM_ODE 10 10 (Nat.mod pL B_ODE) sA9 sB9 ap9; let pL := Nat.div pL B_ODE
    let e10 := odeErrTerm M_ODE MM_ODE 11 11 (Nat.mod pL B_ODE) sA10 sB10 ap10; let pL := Nat.div pL B_ODE
    let e11 := odeErrTerm M_ODE MM_ODE 12 12 (Nat.mod pL B_ODE) sA11 sB11 ap11; let pL := Nat.div pL B_ODE
    let e12 := odeErrTerm M_ODE MM_ODE 13 13 (Nat.mod pL B_ODE) sA12 sB12 ap12; let pL := Nat.div pL B_ODE
    let e13 := odeErrTerm M_ODE MM_ODE 14 14 (Nat.mod pL B_ODE) sA13 sB13 ap13; let pL := Nat.div pL B_ODE
    let e14 := odeErrHiTerm M_ODE MM_ODE 15 15 (Nat.mod pL B_ODE) sA14 sB14; let pL := Nat.div pL B_ODE
    let e15 := odeErrHiTerm M_ODE MM_ODE 14 16 (Nat.mod pL B_ODE) tA1 tB1; let pL := Nat.div pL B_ODE
    let e16 := odeErrHiTerm M_ODE MM_ODE 13 17 (Nat.mod pL B_ODE) tA2 tB2; let pL := Nat.div pL B_ODE
    let e17 := odeErrHiTerm M_ODE MM_ODE 12 18 (Nat.mod pL B_ODE) tA3 tB3; let pL := Nat.div pL B_ODE
    let e18 := odeErrHiTerm M_ODE MM_ODE 11 19 (Nat.mod pL B_ODE) tA4 tB4; let pL := Nat.div pL B_ODE
    let e19 := odeErrHiTerm M_ODE MM_ODE 10 20 (Nat.mod pL B_ODE) tA5 tB5; let pL := Nat.div pL B_ODE
    let e20 := odeErrHiTerm M_ODE MM_ODE 9 21 (Nat.mod pL B_ODE) tA6 tB6; let pL := Nat.div pL B_ODE
    let e21 := odeErrHiTerm M_ODE MM_ODE 8 22 (Nat.mod pL B_ODE) tA7 tB7; let pL := Nat.div pL B_ODE
    let e22 := odeErrHiTerm M_ODE MM_ODE 7 23 (Nat.mod pL B_ODE) tA8 tB8; let pL := Nat.div pL B_ODE
    let e23 := odeErrHiTerm M_ODE MM_ODE 6 24 (Nat.mod pL B_ODE) tA9 tB9; let pL := Nat.div pL B_ODE
    let e24 := odeErrHiTerm M_ODE MM_ODE 5 25 (Nat.mod pL B_ODE) tA10 tB10; let pL := Nat.div pL B_ODE
    let e25 := odeErrHiTerm M_ODE MM_ODE 4 26 (Nat.mod pL B_ODE) tA11 tB11; let pL := Nat.div pL B_ODE
    let e26 := odeErrHiTerm M_ODE MM_ODE 3 27 (Nat.mod pL B_ODE) tA12 tB12; let pL := Nat.div pL B_ODE
    let e27 := odeErrHiTerm M_ODE MM_ODE 2 28 (Nat.mod pL B_ODE) tA13 tB13; let pL := Nat.div pL B_ODE
    let e28 := odeErrHiTerm M_ODE MM_ODE 1 29 (Nat.mod pL B_ODE) tA14 tB14
    some (Nat.add e0 (Nat.add e1 (Nat.add e2 (Nat.add e3 (Nat.add e4 (Nat.add e5 (Nat.add e6
      (Nat.add e7 (Nat.add e8 (Nat.add e9 (Nat.add e10 (Nat.add e11 (Nat.add e12 (Nat.add e13
      (Nat.add e14 (Nat.add e15 (Nat.add e16 (Nat.add e17 (Nat.add e18 (Nat.add e19 (Nat.add e20
      (Nat.add e21 (Nat.add e22 (Nat.add e23 (Nat.add e24 (Nat.add e25 (Nat.add e26
      (Nat.add e27 e28))))))))))))))))))))))))))))
  | _, _, _, _, _ => none

def scaleNegPoly (negWLo : Int) : List Int → List Iv
  | [] => []
  | x :: xs =>
    let v := intDivPos (Int.mul negWLo x) S
    (v, v) :: scaleNegPoly negWLo xs

def finishPolyODEBuild (wLo wHi b0Lo e0 finalErr len : Nat) (Ltail : List Int) (lg : Nat × Nat) : LocalPoly :=
  let eLog0 := Nat.add (divCeilNat (Nat.mul e0 S) b0Lo) (Nat.sub lg.2 lg.1)
  let errLog := Nat.add finalErr eLog0
  let lg0 := Int.sub (Int.ofNat lg.1) LOG_BIAS_I
  let dW := Nat.sub wHi wLo
  let sumS := Nat.add lg0.natAbs (sumAbsNatList Ltail)
  let errW := Nat.add len (Nat.add (mulCeilSP dW sumS) (mulCeilSP wHi errLog))
  let negWLo := Int.neg (Int.ofNat wLo)
  let c0 := intDivPos (Int.mul negWLo lg0) S
  let eWI := Int.ofNat errW
  (Int.sub c0 eWI, Int.add c0 eWI) :: scaleNegPoly negWLo Ltail

def finishPolyODELogThr (thr wLo wHi b0Abs b0Lo e0 finalErr len : Nat) (Ltail : List Int) : Option LocalPoly :=
  match Nat.ble (mulCeilSP wHi finalErr) thr with
  | false => none
  | true => some (finishPolyODEBuild wLo wHi b0Lo e0 finalErr len Ltail (logDivBiased b0Abs S))

def finishPolyODELog (wLo wHi b0Abs b0Lo e0 finalErr len : Nat) (Ltail : List Int) : Option LocalPoly :=
  finishPolyODELogThr POLY_EPS_NAT wLo wHi b0Abs b0Lo e0 finalErr len Ltail

def finishPolyODEThr (thr wLo wHi b0Abs b0Lo e0 rhoA eQ eInt len : Nat) (Ltail : List Int) : Option LocalPoly :=
  let rhoTot := Nat.add rhoA eQ
  match Nat.ble (Nat.add rhoTot 1) S with
  | false => none
  | true =>
    let d1mA := Nat.sub S rhoA
    let eODE := divCeilNat (Nat.mul eInt S) d1mA
    let d1m := Nat.sub S rhoTot
    let eMVT := divCeilNat (Nat.mul eQ S) d1m
    finishPolyODELogThr thr wLo wHi b0Abs b0Lo e0 (Nat.add eODE eMVT) len Ltail

def finishPolyODE (wLo wHi b0Abs b0Lo e0 rhoA eQ eInt len : Nat) (Ltail : List Int) : Option LocalPoly :=
  finishPolyODEThr POLY_EPS_NAT wLo wHi b0Abs b0Lo e0 rhoA eQ eInt len Ltail

def tryAbsorbPoly1IntDeg8Thr (thr wLo wHi b0Abs b0Lo e0 : Nat) (negB0 : Bool) (bTail : List (Int × Nat)) : Option LocalPoly :=
  let (aTail, rhoA, eQ) := normPolyN negB0 b0Abs b0Lo e0 8 bTail
  let dL := odeBuildDL aTail 8 1 aTail []
  let Ltail := divByIdx 1 dL
  let pkL := pack9ODE (mulByIdx 1 Ltail ++ [0])
  let pkA := pack9ODE (SI :: aTail)
  match Nat.beq (Nat.add pkL.1 pkA.1) 0 with
  | false => none
  | true =>
    match sumODEErr9 (Nat.mul pkL.2.1 pkA.2.1) pkL.2.2.1 pkA.2.2.1 pkL.2.2.2 pkA.2.2.2 (mulByIdx 1 aTail) with
    | none => none
    | some eInt => finishPolyODEThr thr wLo wHi b0Abs b0Lo e0 rhoA eQ eInt 9 Ltail

def tryAbsorbPoly1IntDeg8 (wLo wHi b0Abs b0Lo e0 : Nat) (negB0 : Bool) (bTail : List (Int × Nat)) : Option LocalPoly :=
  tryAbsorbPoly1IntDeg8Thr POLY_EPS_NAT wLo wHi b0Abs b0Lo e0 negB0 bTail

def tryAbsorbPoly1IntDeg14Thr (thr wLo wHi b0Abs b0Lo e0 : Nat) (negB0 : Bool) (bTail : List (Int × Nat)) : Option LocalPoly :=
  let (aTail, rhoA, eQ) := normPolyN negB0 b0Abs b0Lo e0 14 bTail
  let dL := odeBuildDL aTail 14 1 aTail []
  let Ltail := divByIdx 1 dL
  let pkL := pack15ODE (mulByIdx 1 Ltail ++ [0])
  let pkA := pack15ODE (SI :: aTail)
  match Nat.beq (Nat.add pkL.1 pkA.1) 0 with
  | false => none
  | true =>
    match sumODEErr15 (Nat.mul pkL.2.1 pkA.2.1) pkL.2.2.1 pkA.2.2.1 pkL.2.2.2 pkA.2.2.2 (mulByIdx 1 aTail) with
    | none => none
    | some eInt => finishPolyODEThr thr wLo wHi b0Abs b0Lo e0 rhoA eQ eInt 15 Ltail

def tryAbsorbPoly1IntDeg14 (wLo wHi b0Abs b0Lo e0 : Nat) (negB0 : Bool) (bTail : List (Int × Nat)) : Option LocalPoly :=
  tryAbsorbPoly1IntDeg14Thr POLY_EPS_NAT wLo wHi b0Abs b0Lo e0 negB0 bTail

def tryAbsorbPoly1IntDispatchThr (thr : Nat) (useDeg8 : Bool) (wLo wHi b0Abs b0Lo e0 : Nat) (negB0 : Bool) (bTail : List (Int × Nat)) : Option LocalPoly :=
  match useDeg8 with
  | true => tryAbsorbPoly1IntDeg8Thr thr wLo wHi b0Abs b0Lo e0 negB0 bTail
  | false => tryAbsorbPoly1IntDeg14Thr thr wLo wHi b0Abs b0Lo e0 negB0 bTail

def tryAbsorbPoly1IntDispatch (useDeg8 : Bool) (wLo wHi b0Abs b0Lo e0 : Nat) (negB0 : Bool) (bTail : List (Int × Nat)) : Option LocalPoly :=
  tryAbsorbPoly1IntDispatchThr POLY_EPS_NAT useDeg8 wLo wHi b0Abs b0Lo e0 negB0 bTail

def tryAbsorbPoly1IntStep3Thr (thr wLo wHi b0Abs b0Lo e0 rhoQ : Nat) (negB0 : Bool) (bTail : List (Int × Nat)) : Option LocalPoly :=
  match Nat.ble (Nat.add rhoQ 1) S with
  | false => none
  | true =>
    let d1mQ := Nat.sub S rhoQ
    let tQ8 := divCeilNat (Nat.mul S (powCeilNat rhoQ 9 S)) (Nat.mul 9 d1mQ)
    tryAbsorbPoly1IntDispatchThr thr (Nat.ble (mulCeilSP wHi tQ8) thr) wLo wHi b0Abs b0Lo e0 negB0 bTail

def tryAbsorbPoly1IntStep3 (wLo wHi b0Abs b0Lo e0 rhoQ : Nat) (negB0 : Bool) (bTail : List (Int × Nat)) : Option LocalPoly :=
  tryAbsorbPoly1IntStep3Thr POLY_EPS_NAT wLo wHi b0Abs b0Lo e0 rhoQ negB0 bTail

def tryAbsorbPoly1IntStep2Thr (thr wLo wHi b0Abs b0Lo e0 : Nat) (negB0 : Bool) (bTail : List (Int × Nat)) : Option LocalPoly :=
  let tailP := sumAbsErrList bTail
  match Nat.ble (Nat.add tailP 1) b0Lo with
  | false => none
  | true =>
    let rhoQ := divCeilNat (Nat.mul tailP S) b0Lo
    tryAbsorbPoly1IntStep3Thr thr wLo wHi b0Abs b0Lo e0 rhoQ negB0 bTail

def tryAbsorbPoly1IntStep2 (wLo wHi b0Abs b0Lo e0 : Nat) (negB0 : Bool) (bTail : List (Int × Nat)) : Option LocalPoly :=
  tryAbsorbPoly1IntStep2Thr POLY_EPS_NAT wLo wHi b0Abs b0Lo e0 negB0 bTail

def tryAbsorbPoly1IntCoreThr (thr : Nat) (coeff : List Int) (wIv : Iv) (mP hP : Int) : Option LocalPoly :=
  match wIv.1, wIv.2 with
  | Int.ofNat wLo, Int.ofNat wHi =>
    match Nat.ble wLo wHi && Nat.ble hP.natAbs S && Nat.ble coeff.length 15 with
    | false => none
    | true =>
      match polyShiftHorner1Int coeff mP hP with
      | [] => none
      | (b0, e0) :: bTail =>
        let b0Abs := b0.natAbs
        match Nat.ble (Nat.add e0 1) b0Abs with
        | false => none
        | true =>
          let b0Lo := Nat.sub b0Abs e0
          let b0Hi := Nat.add b0Abs e0
          match Nat.ble b0Hi S_LOG_MAX with
          | false => none
          | true =>
            let negB0 := match b0 with | Int.negSucc _ => true | Int.ofNat _ => false
            tryAbsorbPoly1IntStep2Thr thr wLo wHi b0Abs b0Lo e0 negB0 bTail
  | _, _ => none

def tryAbsorbPoly1IntCore (coeff : List Int) (wIv : Iv) (mP hP : Int) : Option LocalPoly :=
  tryAbsorbPoly1IntCoreThr POLY_EPS_NAT coeff wIv mP hP

def tryAbsorbPoly1IntThr (thr : Nat) (coeff : List Int) (wIv : Iv) (mP hP : Int) : Option LocalPoly :=
  match tryAbsorbPoly1IntCoreThr thr coeff wIv mP hP with
  | some r => some r
  | none => tryAbsorbPolyFast coeff wIv mP hP

def tryAbsorbPoly1Int (coeff : List Int) (wIv : Iv) (mP hP : Int) : Option LocalPoly :=
  tryAbsorbPoly1IntThr POLY_EPS_NAT coeff wIv mP hP

def absorbPolysMasked1IntThr (thr : Nat) (mP hP : Int) :
    List (List Int × Iv) → Nat → LocalPoly → List (List Int × Iv) → LocalPoly × List (List Int × Iv)
  | [], _, L, remRev => (L, remRev.reverse)
  | p :: rest, mask, L, remRev =>
    match Nat.beq mask 0 with
    | true => (L, remRev.reverse ++ p :: rest)
    | false =>
      let mNext := Nat.div mask 2
      match Nat.beq (Nat.mod mask 2) 1 with
      | true =>
        match tryAbsorbPoly1IntThr thr p.1 p.2 mP hP with
        | some deltaL => absorbPolysMasked1IntThr thr mP hP rest mNext (listIvAdd L deltaL) remRev
        | none => absorbPolysMasked1IntThr thr mP hP rest mNext L (p :: remRev)
      | false =>
        absorbPolysMasked1IntThr thr mP hP rest mNext L (p :: remRev)

def absorbPolysMasked1Int (mP hP : Int) (polys : List (List Int × Iv)) (mask : Nat)
    (L : LocalPoly) (remRev : List (List Int × Iv)) : LocalPoly × List (List Int × Iv) :=
  absorbPolysMasked1IntThr POLY_EPS_NAT mP hP polys mask L remRev

def polyDeg3Lower1IntBuild (wLo wHi b0Hi rem4Hi a1h a2h a3h rho3Hi rhoHi : Nat)
    (a1 a2 a3 : Int) (ea1 ea2 ea3 : Nat) : Poly3 :=
  let a1_2 := intDivPos (Int.mul a1 a1) S
  let p1 := a1
  let p2 := Int.sub a2 (intDivPos a1_2 2)
  let p3 := Int.add (Int.sub a3 (intDivPos (Int.mul a1 a2) S)) (intDivPos (Int.mul a1 a1_2) S_3)
  let ep1 := ea1
  let ep2 := Nat.add ea2 (Nat.add 2 (mulCeilSP a1h ea1))
  let e12 := Nat.add 1 (Nat.add (mulCeilSP a1h ea2) (mulCeilSP a2h ea1))
  let e13 := Nat.add 2 (mulCeilSP (mulCeilSP a1h a1h) ea1)
  let ep3 := Nat.add ea3 (Nat.add e12 e13)
  let u2Rem := divCeilNat (Nat.add (Nat.mul 2 (mulCeilSP a1h a3h))
    (Nat.add (mulCeilSP a2h a2h) (Nat.add (Nat.mul 2 (mulCeilSP a2h a3h)) (mulCeilSP a3h a3h)))) 2
  let r3_2 := mulCeilSP rho3Hi rho3Hi
  let r3_3 := mulCeilSP r3_2 rho3Hi
  let d23 := Nat.add a2h a3h
  let u3Rem := divCeilNat (mulCeilSP d23 (Nat.add r3_2 (Nat.add (mulCeilSP rho3Hi a1h) (mulCeilSP a1h a1h)))) 3
  let r3_4 := mulCeilSP r3_3 rho3Hi
  let tLog3 := divCeilNat (Nat.mul r3_4 S) (Nat.mul 4 (Nat.sub S rho3Hi))
  let tRem4 := match Nat.beq rem4Hi 0 with
    | true => 0
    | false => divCeilNat (Nat.mul rem4Hi S) (Nat.sub S rhoHi)
  let lb0Hi := Int.sub (Int.ofNat (logDivBiased b0Hi S).2) LOG_BIAS_I
  let p0Hi := Int.add lb0Hi (Int.ofNat (Nat.add (Nat.add u2Rem u3Rem)
    (Nat.add (Nat.add tLog3 tRem4) (Nat.add ep1 (Nat.add ep2 ep3)))))
  let negWLo := Int.neg (Int.ofNat wLo)
  let dW := Nat.sub wHi wLo
  let c0 := intDivPos (Int.mul negWLo p0Hi) S
  let c1 := intDivPos (Int.mul negWLo p1) S
  let c2 := intDivPos (Int.mul negWLo p2) S
  let c3 := intDivPos (Int.mul negWLo p3) S
  let sumP := Nat.add p0Hi.natAbs (Nat.add p1.natAbs (Nat.add p2.natAbs p3.natAbs))
  let errW := Nat.add 4 (mulCeilSP dW sumP)
  let c0Lo := Int.sub c0 (Int.ofNat errW)
  ((c0Lo, c0Lo), (c1, c1), (c2, c2), (c3, c3))

def polyDeg3Lower1IntFinish (wLo wHi b0Hi rem4Hi : Nat)
    (a1 a2 a3 : Int) (ea1 ea2 ea3 : Nat) : Option Poly3 :=
  let a1h := Nat.add a1.natAbs ea1
  let a2h := Nat.add a2.natAbs ea2
  let a3h := Nat.add a3.natAbs ea3
  let rho3Hi := Nat.add a1h (Nat.add a2h a3h)
  let rhoHi := Nat.add rho3Hi rem4Hi
  match Nat.ble (Nat.mul 8 rhoHi) S with
  | false => none
  | true => some (polyDeg3Lower1IntBuild wLo wHi b0Hi rem4Hi a1h a2h a3h rho3Hi rhoHi a1 a2 a3 ea1 ea2 ea3)

def polyDeg3Lower1IntStep2 (wLo wHi hPN d M b0Abs b0Lo b0Hi e0 : Nat)
    (mP : Int) (negB0 : Bool) (q1 : List Int) : Option Poly3 :=
  let (r1, q2) := hornerPure mP q1
  let (r2, q3) := hornerPure mP q2
  let (r3, q4) := hornerPure mP q3
  let e1 := Nat.mul (Nat.sub (chooseUp (Nat.add d 1) 2) 1) (natPowFast M (Nat.sub d 1))
  let e2 := Nat.mul (Nat.sub (chooseUp (Nat.add d 1) 3) 1) (natPowFast M (Nat.sub d 2))
  let e3 := Nat.mul (Nat.sub (chooseUp (Nat.add d 1) 4) 1) (natPowFast M (Nat.sub d 3))
  let eQ4 := Nat.mul (Nat.sub (chooseUp d 4) 1) (natPowFast M (Nat.sub d 4))
  let h2 := Nat.div (Nat.mul hPN hPN) S
  let h3 := Nat.div (Nat.mul h2 hPN) S
  let h4Hi := mulCeilSP (Nat.add h2 1) (Nat.add h2 1)
  let b1 := intDivPos (Int.mul r1 (Int.ofNat hPN)) S
  let eb1 := Nat.add 1 e1
  let b2 := intDivPos (Int.mul r2 (Int.ofNat h2)) S
  let eb2 := Nat.add 1 (Nat.add e2 (mulCeilSP (Nat.add r2.natAbs e2) 1))
  let b3 := intDivPos (Int.mul r3 (Int.ofNat h3)) S
  let eb3 := Nat.add 1 (Nat.add e3 (mulCeilSP (Nat.add r3.natAbs e3) 2))
  let xHi := Nat.add mP.natAbs hPN
  let q4Bnd := hornerAbsBound xHi eQ4 q4 0
  let rem4B := mulCeilSP h4Hi q4Bnd
  let (a1, ea1) := normPolyItem negB0 b0Abs b0Lo e0 (b1, eb1)
  let (a2, ea2) := normPolyItem negB0 b0Abs b0Lo e0 (b2, eb2)
  let (a3, ea3) := normPolyItem negB0 b0Abs b0Lo e0 (b3, eb3)
  let rem4Hi := divCeilNat (Nat.mul S rem4B) b0Lo
  polyDeg3Lower1IntFinish wLo wHi b0Hi rem4Hi a1 a2 a3 ea1 ea2 ea3

-- Ultra-fast 4-pass Pascal-Horner polyDeg3Lower1Int (3.6× faster than polyDeg3LowerFast!)
def polyDeg3Lower1IntCore (coeff : List Int) (wIv : Iv) (mP hP : Int) : Option Poly3 :=
  match wIv.1, wIv.2, hP with
  | Int.ofNat wLo, Int.ofNat wHi, Int.ofNat hPN =>
    match Nat.ble wLo wHi && Nat.ble hPN S && Nat.ble 1 coeff.length with
    | false => none
    | true =>
      let M := max1Nat (Nat.div (Nat.add Sm1 mP.natAbs) S)
      let d := Nat.sub coeff.length 1
      let cS := coeff.map (fun c => Int.mul c SI)
      let (r0, q1) := hornerPure mP cS
      let e0 := Nat.mul d (natPowFast M d)
      let b0Abs := r0.natAbs
      match Nat.ble (Nat.add e0 1) b0Abs with
      | false => none
      | true =>
        let b0Lo := Nat.sub b0Abs e0
        let b0Hi := Nat.add b0Abs e0
        match Nat.ble b0Hi S_LOG_MAX with
        | false => none
        | true =>
          let negB0 := match r0 with | Int.negSucc _ => true | Int.ofNat _ => false
          polyDeg3Lower1IntStep2 wLo wHi hPN d M b0Abs b0Lo b0Hi e0 mP negB0 q1
  | _, _, _ => none

def polyDeg3Lower1Int (coeff : List Int) (wIv : Iv) (mP hP : Int) : Poly3 :=
  match polyDeg3Lower1IntCore coeff wIv mP hP with
  | some r => r
  | none => polyDeg3LowerFast coeff wIv mP hP

def evalPolysLoop1Int (mP hP : Int) : List (List Int × Iv) → Poly3 → Poly3
  | [], acc => acc
  | (coeff, wIv) :: rest, acc =>
    evalPolysLoop1Int mP hP rest (poly3Add acc (polyDeg3Lower1Int coeff wIv mP hP))

end Trace86.Fmm

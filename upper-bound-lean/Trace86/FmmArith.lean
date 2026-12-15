module

public import AuxCore.LogDiv


@[expose] public section

namespace Trace86.Fmm

open AuxCore

def S : Nat := logS
def Sm1 : Nat := 1267650600228229401496703205375
def SI : Int := (logS : Int)

abbrev Iv := Int × Int

def fdiv (a : Int) (b : Nat) : Int :=
  match a with
  | Int.ofNat m => Int.ofNat (Nat.div m b)
  | Int.negSucc m => Int.negSucc (Nat.div m b)

def cdiv (a : Int) (b : Nat) : Int :=
  match a with
  | Int.ofNat m => Int.ofNat (Nat.div (Nat.add m (Nat.sub b 1)) b)
  | Int.negSucc m => Int.negOfNat (Nat.div (Nat.add m 1) b)

def fshrS (a : Int) : Int :=
  match a with
  | Int.ofNat m => Int.ofNat (Nat.div m S)
  | Int.negSucc m => Int.negSucc (Nat.div m S)

def cshrS (a : Int) : Int :=
  match a with
  | Int.ofNat m => Int.ofNat (Nat.div (Nat.add m Sm1) S)
  | Int.negSucc m => Int.negOfNat (Nat.div (Nat.add m 1) S)

def ivZero : Iv := (0, 0)
def ivOne : Iv := (SI, SI)
def ivPt (x : Int) : Iv := (x, x)

def ivAdd (x y : Iv) : Iv := (Int.add x.1 y.1, Int.add x.2 y.2)
def ivSub (x y : Iv) : Iv := (Int.sub x.1 y.2, Int.sub x.2 y.1)
def ivNeg (x : Iv) : Iv := (Int.neg x.2, Int.neg x.1)
def ivAbsHi (x : Iv) : Int := max (Int.neg x.1) x.2

def min4 (a b c d : Int) : Int :=
  min (min a b) (min c d)

def max4 (a b c d : Int) : Int :=
  max (max a b) (max c d)

def ivMul (x y : Iv) : Iv :=
  match x.1, x.2, y.1, y.2 with
  | Int.ofNat a1, Int.ofNat a2, Int.ofNat b1, Int.ofNat b2 =>
    (Int.ofNat (Nat.div (Nat.mul a1 b1) S), Int.ofNat (Nat.div (Nat.add (Nat.mul a2 b2) Sm1) S))
  | Int.ofNat a1, Int.ofNat a2, Int.negSucc b1, Int.negSucc b2 =>
    (Int.negOfNat (Nat.div (Nat.add (Nat.mul a2 (Nat.add b1 1)) Sm1) S),
     Int.negOfNat (Nat.div (Nat.mul a1 (Nat.add b2 1)) S))
  | Int.ofNat _, Int.ofNat a2, Int.negSucc b1, Int.ofNat b2 =>
    (Int.negOfNat (Nat.div (Nat.add (Nat.mul a2 (Nat.add b1 1)) Sm1) S),
     Int.ofNat (Nat.div (Nat.add (Nat.mul a2 b2) Sm1) S))
  | Int.negSucc a1, Int.negSucc a2, Int.ofNat b1, Int.ofNat b2 =>
    (Int.negOfNat (Nat.div (Nat.add (Nat.mul (Nat.add a1 1) b2) Sm1) S),
     Int.negOfNat (Nat.div (Nat.mul (Nat.add a2 1) b1) S))
  | Int.negSucc a1, Int.negSucc a2, Int.negSucc b1, Int.negSucc b2 =>
    (Int.ofNat (Nat.div (Nat.mul (Nat.add a2 1) (Nat.add b2 1)) S),
     Int.ofNat (Nat.div (Nat.add (Nat.mul (Nat.add a1 1) (Nat.add b1 1)) Sm1) S))
  | Int.negSucc a1, Int.negSucc _, Int.negSucc b1, Int.ofNat b2 =>
    (Int.negOfNat (Nat.div (Nat.add (Nat.mul (Nat.add a1 1) b2) Sm1) S),
     Int.ofNat (Nat.div (Nat.add (Nat.mul (Nat.add a1 1) (Nat.add b1 1)) Sm1) S))
  | Int.negSucc a1, Int.ofNat a2, Int.ofNat _, Int.ofNat b2 =>
    (Int.negOfNat (Nat.div (Nat.add (Nat.mul (Nat.add a1 1) b2) Sm1) S),
     Int.ofNat (Nat.div (Nat.add (Nat.mul a2 b2) Sm1) S))
  | Int.negSucc a1, Int.ofNat a2, Int.negSucc b1, Int.negSucc _ =>
    (Int.negOfNat (Nat.div (Nat.add (Nat.mul a2 (Nat.add b1 1)) Sm1) S),
     Int.ofNat (Nat.div (Nat.add (Nat.mul (Nat.add a1 1) (Nat.add b1 1)) Sm1) S))
  | _, _, _, _ =>
    let p1 := Int.mul x.1 y.1
    let p2 := Int.mul x.1 y.2
    let p3 := Int.mul x.2 y.1
    let p4 := Int.mul x.2 y.2
    (fshrS (min4 p1 p2 p3 p4), cshrS (max4 p1 p2 p3 p4))

def ivScalePos (x : Iv) (num den : Nat) : Iv :=
  (fdiv (Int.mul x.1 (Int.ofNat num)) den, cdiv (Int.mul x.2 (Int.ofNat num)) den)

def ivScaleInt (x : Iv) (c : Int) : Iv :=
  match c with
  | Int.ofNat _ => (Int.mul x.1 c, Int.mul x.2 c)
  | Int.negSucc _ => (Int.mul x.2 c, Int.mul x.1 c)

def ivDivPos (x y : Iv) : Iv :=
  let lo := match x.1 with
    | Int.ofNat m => Int.ofNat (Nat.div (Nat.mul m S) y.2.toNat)
    | Int.negSucc m => Int.negSucc (Nat.div (Nat.sub (Nat.mul (Nat.add m 1) S) 1) y.1.toNat)
  let hi := match x.2 with
    | Int.ofNat m =>
      let d := y.1.toNat
      Int.ofNat (Nat.div (Nat.add (Nat.mul m S) (Nat.sub d 1)) d)
    | Int.negSucc m => Int.negOfNat (Nat.div (Nat.mul (Nat.add m 1) S) y.2.toNat)
  (lo, hi)

def ivLogRat (a b : Nat) : Iv :=
  logDiv a b

def c34Iv : Iv := (fdiv (3 * SI) 4, cdiv (3 * SI) 4)
def c1136Iv : Iv := (fdiv (11 * SI) 36, cdiv (11 * SI) 36)
def c25288Iv : Iv := (fdiv (25 * SI) 288, cdiv (25 * SI) 288)

def ivHkWithLog (tS : Int) (lg : Iv) : Iv :=
  if tS == 0 then ivZero else
  let atI : Int := (tS.natAbs : Int)
  let t2 := ivMul (atI, atI) (atI, atI)
  ivMul t2 (ivSub (ivScalePos lg 1 2) c34Iv)

def ivLdWithLog (tS : Int) (lg : Iv) : Iv :=
  if tS == 0 then ivZero else
  let t2 := ivMul (tS, tS) (tS, tS)
  let t3 := ivMul t2 (tS, tS)
  ivMul t3 (ivSub (ivScalePos lg 1 6) c1136Iv)

def ivLkWithLog (tS : Int) (lg : Iv) : Iv :=
  if tS == 0 then ivZero else
  let atI : Int := (tS.natAbs : Int)
  let t2 := ivMul (atI, atI) (atI, atI)
  let t4 := ivMul t2 t2
  ivMul t4 (ivSub (ivScalePos lg 1 24) c25288Iv)

def ivHk (tS : Int) : Iv :=
  if tS == 0 then ivZero else
  ivHkWithLog tS (ivLogRat tS.natAbs S)

def intLeFast (a b : Int) : Bool :=
  match a, b with
  | Int.ofNat x, Int.ofNat y => Nat.ble x y
  | Int.negSucc _, Int.ofNat _ => true
  | Int.ofNat _, Int.negSucc _ => false
  | Int.negSucc x, Int.negSucc y => Nat.ble y x

def ivDivNat (x : Iv) (den : Nat) : Iv :=
  (fdiv x.1 den, cdiv x.2 den)

def ivMulNatPos (hN : Nat) (x : Iv) : Iv :=
  match x.1, x.2 with
  | Int.ofNat a, Int.ofNat b =>
    (Int.ofNat (Nat.div (Nat.mul hN a) S), Int.ofNat (Nat.div (Nat.add (Nat.mul hN b) Sm1) S))
  | Int.negSucc a, Int.negSucc b =>
    (Int.negOfNat (Nat.div (Nat.add (Nat.mul hN (Nat.add a 1)) Sm1) S),
     Int.negOfNat (Nat.div (Nat.mul hN (Nat.add b 1)) S))
  | Int.negSucc a, Int.ofNat b =>
    (Int.negOfNat (Nat.div (Nat.add (Nat.mul hN (Nat.add a 1)) Sm1) S),
     Int.ofNat (Nat.div (Nat.add (Nat.mul hN b) Sm1) S))
  | Int.ofNat a, Int.negSucc b =>
    ivMul (Int.ofNat hN, Int.ofNat hN) (Int.ofNat a, Int.negSucc b)

end Trace86.Fmm

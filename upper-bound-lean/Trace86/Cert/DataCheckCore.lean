module

public import Trace86.Cert.Data

@[expose] public section

namespace Trace86.Cert

open Trace86.Fmm

def C_8D : Nat := 134217728
def C_2D : Nat := 33554432
def C_1000M : Nat := 1000000000000000
def C_2DS : Nat := 42535295865117307932921825928971026432
def C_2DDS : Nat := 713623846352979940529142984724747568191373312

def intLeDC (a b : Int) : Bool :=
  match a, b with
  | Int.ofNat x, Int.ofNat y => Nat.ble x y
  | Int.negSucc _, Int.ofNat _ => true
  | Int.ofNat _, Int.negSucc _ => false
  | Int.negSucc x, Int.negSucc y => Nat.ble y x

def checkKnotsFastStep (k : Nat) : Bool :=
  let r := getDataRec k
  let kn := r.1
  let okOrd := match Nat.ble N_SEGS k with
    | true => true
    | false => Nat.ble (Nat.add kn 1) (knotInt (Nat.add k 1))
  let okBnd := Nat.ble 1 kn && Nat.ble kn C_8D
  let hLo := r.2.2.1
  let hHi := Int.add hLo (Int.ofNat r.2.2.2.1)
  let okH :=
    match Nat.beq k 0 || Nat.ble N_SEGS k with
    | true => Nat.beq r.2.1 0 && intLeDC hLo 0 && intLeDC 0 hHi
    | false =>
      let d2 := Nat.sub (knotInt (Nat.add k 1)) (knotInt (Nat.sub k 1))
      let den := Int.ofNat (Nat.mul MASS_DEN d2)
      let num := Int.ofNat (Nat.mul C_2DS r.2.1)
      Nat.ble 1 d2 && intLeDC (Int.mul hLo den) num && intLeDC num (Int.mul hHi den) &&
        Nat.ble (Nat.mul C_2D r.2.1) (Nat.mul C_1000M d2)
  okOrd && okBnd && okH

def checkKnotsFastRange : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, k => match checkKnotsFastStep k with | true => checkKnotsFastRange n (Nat.add k 1) | false => false

def checkSlopesFastStep (k : Nat) : Bool :=
  let r := getDataRec k
  let r1 := getDataRec (Nat.add k 1)
  let slLo := r.2.2.2.2.1
  let slHi := Int.add slLo (Int.ofNat r.2.2.2.2.2)
  let dk := Nat.sub r1.1 r.1
  match Nat.beq k 0 with
  | true =>
    let dR := Nat.sub (knotInt 2) r.1
    let den := Int.ofNat (Nat.mul (Nat.mul MASS_DEN dk) dR)
    let num := Int.ofNat (Nat.mul C_2DDS r1.2.1)
    Nat.ble 1 dk && Nat.ble 1 dR && intLeDC (Int.mul slLo den) num && intLeDC num (Int.mul slHi den)
  | false =>
    match Nat.beq (Nat.add k 1) N_SEGS with
    | true =>
      let dL := Nat.sub r1.1 (knotInt (Nat.sub k 1))
      let den := Int.ofNat (Nat.mul (Nat.mul MASS_DEN dk) dL)
      let num := Int.negOfNat (Nat.mul C_2DDS r.2.1)
      Nat.ble 1 dk && Nat.ble 1 dL && intLeDC (Int.mul slLo den) num && intLeDC num (Int.mul slHi den)
    | false =>
      let dL := Nat.sub r1.1 (knotInt (Nat.sub k 1))
      let dR := Nat.sub (knotInt (Nat.add k 2)) r.1
      let den := Int.ofNat (Nat.mul (Nat.mul (Nat.mul MASS_DEN dk) dL) dR)
      let diff := Int.sub (Int.ofNat (Nat.mul r1.2.1 dL)) (Int.ofNat (Nat.mul r.2.1 dR))
      let num := Int.mul (Int.ofNat C_2DDS) diff
      Nat.ble 1 dk && Nat.ble 1 dL && Nat.ble 1 dR &&
        intLeDC (Int.mul slLo den) num && intLeDC num (Int.mul slHi den)

def checkSlopesFastRange : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, k => match checkSlopesFastStep k with | true => checkSlopesFastRange n (Nat.add k 1) | false => false

def sumMassFast : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | n + 1, k, acc => sumMassFast n (Nat.add k 1) (Nat.add acc (massNum k))

def sumTraceFast : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | n + 1, k, acc =>
    let tri := Nat.add (knotInt (Nat.sub k 1)) (Nat.add (knotInt k) (knotInt (Nat.add k 1)))
    sumTraceFast n (Nat.add k 1) (Nat.add acc (Nat.mul (massNum k) tri))

theorem checkKnotsFast_ok : checkKnotsFastRange N_KNOTS 0 = true := by decide +kernel
theorem checkSlopesFast_ok : checkSlopesFastRange N_SEGS 0 = true := by decide +kernel
theorem sumMassFast_ok : sumMassFast N_INT 1 0 = MASS_DEN := by decide +kernel
theorem sumTraceFast_ok : sumTraceFast N_INT 1 0 = TOTAL_TRACE_INT := by decide +kernel
theorem trace_lt_upper_bound_nat : Nat.blt (Nat.mul TOTAL_TRACE_INT UPPER_BOUND_DEN) (Nat.mul UPPER_BOUND_NUM (Nat.mul 3 (Nat.mul D_GRID MASS_DEN))) = true := by decide +kernel
theorem span_gt_four_nat : Nat.blt (Nat.mul 4 D_GRID) (Nat.sub (knotInt N_SEGS) (knotInt 0)) = true := by decide +kernel
theorem endpoints_exact_nat : Nat.beq (knotInt 0) 245760 && Nat.beq (knotInt N_SEGS) 96468992 = true := by decide +kernel

end Trace86.Cert

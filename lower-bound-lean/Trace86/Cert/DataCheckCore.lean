module

public import Trace86.Cert.Data

@[expose] public section

namespace Trace86.Cert

open Trace86.Fmm

def D_GRID : Nat := 17592186044416
def C_8D : Nat := 140737488355328
def C_2D : Nat := 35184372088832
def C_1000M : Nat := 1000000000000000000
def C_2DS : Nat := 44601490397061246283071436545296723011960832
def C_2DDS : Nat := 784637716923335095479473677900958302012794430558004314112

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
  let okBnd := Nat.ble kn C_8D
  let hLo := r.2.2.1
  let hHi := Int.add hLo (Int.ofNat r.2.2.2.1)
  let okH :=
    match Nat.beq k 0 || Nat.ble N_SEGS k with
    | true => intLeDC hLo 0 && intLeDC 0 hHi
    | false =>
      let d2 := Nat.sub (knotInt (Nat.add k 1)) (knotInt (Nat.sub k 1))
      let den := Int.ofNat (Nat.mul MASS_DEN d2)
      let num := Int.ofNat (Nat.mul C_2DS r.2.1)
      Nat.ble 1 d2 && intLeDC (Int.mul hLo den) num && intLeDC num (Int.mul hHi den) &&
        Nat.ble (Nat.mul C_2D r.2.1) (Nat.mul C_1000M d2)
  okOrd && okBnd && okH

def checkKnotsFastRange : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, k =>
    match checkKnotsFastStep k with
    | true => checkKnotsFastRange n (Nat.add k 1)
    | false => false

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
  | n + 1, k =>
    match checkSlopesFastStep k with
    | true => checkSlopesFastRange n (Nat.add k 1)
    | false => false

def sumMassFast : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | n + 1, k, acc => sumMassFast n (Nat.add k 1) (Nat.add acc (massNum k))

private theorem checkKnotsFastRange_append : ∀ (n1 n2 k0 : Nat),
    checkKnotsFastRange n1 k0 = true → checkKnotsFastRange n2 (k0 + n1) = true →
    checkKnotsFastRange (n1 + n2) k0 = true := by
  intro n1; induction n1 with
  | zero => intro n2 k0 _ h2; rw [Nat.add_zero] at h2; rw [Nat.zero_add]; exact h2
  | succ n1 ih =>
    intro n2 k0 h1 h2; rw [Nat.succ_add]; unfold checkKnotsFastRange at h1 ⊢
    cases hc : checkKnotsFastStep k0 with
    | false => rw [hc] at h1; cases h1
    | true =>
      rw [hc] at h1; dsimp only at h1 ⊢
      have h2' : checkKnotsFastRange n2 (Nat.add k0 1 + n1) = true := by
        have heq : Nat.add k0 1 + n1 = k0 + (n1 + 1) := by
          rw [Nat.add_eq]; omega
        rw [heq]; exact h2
      exact ih n2 (Nat.add k0 1) h1 h2'

private theorem checkSlopesFastRange_append : ∀ (n1 n2 k0 : Nat),
    checkSlopesFastRange n1 k0 = true → checkSlopesFastRange n2 (k0 + n1) = true →
    checkSlopesFastRange (n1 + n2) k0 = true := by
  intro n1; induction n1 with
  | zero => intro n2 k0 _ h2; rw [Nat.add_zero] at h2; rw [Nat.zero_add]; exact h2
  | succ n1 ih =>
    intro n2 k0 h1 h2; rw [Nat.succ_add]; unfold checkSlopesFastRange at h1 ⊢
    cases hc : checkSlopesFastStep k0 with
    | false => rw [hc] at h1; cases h1
    | true =>
      rw [hc] at h1; dsimp only at h1 ⊢
      have h2' : checkSlopesFastRange n2 (Nat.add k0 1 + n1) = true := by
        have heq : Nat.add k0 1 + n1 = k0 + (n1 + 1) := by
          rw [Nat.add_eq]; omega
        rw [heq]; exact h2
      exact ih n2 (Nat.add k0 1) h1 h2'

private theorem kh_f00_c00 : checkKnotsFastRange 16 0 = true := by decide +kernel
private theorem kh_f00_c01 : checkKnotsFastRange 16 16 = true := by decide +kernel
private theorem kh_f00_c02 : checkKnotsFastRange 16 32 = true := by decide +kernel
private theorem kh_f00_c03 : checkKnotsFastRange 16 48 = true := by decide +kernel
private theorem kh_f00_c04 : checkKnotsFastRange 16 64 = true := by decide +kernel
private theorem kh_f00_c05 : checkKnotsFastRange 16 80 = true := by decide +kernel
private theorem kh_f00_c06 : checkKnotsFastRange 16 96 = true := by decide +kernel
private theorem kh_f00_c07 : checkKnotsFastRange 16 112 = true := by decide +kernel
private theorem kh_f00_c08 : checkKnotsFastRange 16 128 = true := by decide +kernel
private theorem kh_f00_c09 : checkKnotsFastRange 16 144 = true := by decide +kernel
private theorem kh_f00_c10 : checkKnotsFastRange 16 160 = true := by decide +kernel
private theorem kh_f00_c11 : checkKnotsFastRange 16 176 = true := by decide +kernel
private theorem kh_f00_c12 : checkKnotsFastRange 16 192 = true := by decide +kernel
private theorem kh_f00_c13 : checkKnotsFastRange 16 208 = true := by decide +kernel
private theorem kh_f00_c14 : checkKnotsFastRange 16 224 = true := by decide +kernel
private theorem kh_f00_c15 : checkKnotsFastRange 16 240 = true := by decide +kernel
private theorem kh_f00_c16 : checkKnotsFastRange 16 256 = true := by decide +kernel
private theorem kh_f00_c17 : checkKnotsFastRange 16 272 = true := by decide +kernel
private theorem kh_f00_c18 : checkKnotsFastRange 16 288 = true := by decide +kernel
private theorem kh_f00_c19 : checkKnotsFastRange 16 304 = true := by decide +kernel
private theorem kh_f00_c20 : checkKnotsFastRange 16 320 = true := by decide +kernel
private theorem kh_f00_c21 : checkKnotsFastRange 16 336 = true := by decide +kernel
private theorem kh_f00_c22 : checkKnotsFastRange 16 352 = true := by decide +kernel
private theorem kh_f00_c23 : checkKnotsFastRange 16 368 = true := by decide +kernel
private theorem kh_f00_c24 : checkKnotsFastRange 16 384 = true := by decide +kernel
private theorem kh_f00_c25 : checkKnotsFastRange 16 400 = true := by decide +kernel
private theorem kh_f00_c26 : checkKnotsFastRange 16 416 = true := by decide +kernel
private theorem kh_f00_c27 : checkKnotsFastRange 16 432 = true := by decide +kernel
private theorem kh_f00_c28 : checkKnotsFastRange 16 448 = true := by decide +kernel
private theorem kh_f00_c29 : checkKnotsFastRange 16 464 = true := by decide +kernel
private theorem kh_f00_c30 : checkKnotsFastRange 16 480 = true := by decide +kernel
private theorem kh_f00_c31 : checkKnotsFastRange 16 496 = true := by decide +kernel
private theorem kh_f00_c32 : checkKnotsFastRange 16 512 = true := by decide +kernel
private theorem kh_f00_c33 : checkKnotsFastRange 15 528 = true := by decide +kernel
private theorem kh_f00 : checkKnotsFastRange 543 0 = true :=
  (checkKnotsFastRange_append 272 271 0 (checkKnotsFastRange_append 128 144 0 (checkKnotsFastRange_append 64 64 0 (checkKnotsFastRange_append 32 32 0 (checkKnotsFastRange_append 16 16 0 kh_f00_c00 kh_f00_c01) (checkKnotsFastRange_append 16 16 32 kh_f00_c02 kh_f00_c03)) (checkKnotsFastRange_append 32 32 64 (checkKnotsFastRange_append 16 16 64 kh_f00_c04 kh_f00_c05) (checkKnotsFastRange_append 16 16 96 kh_f00_c06 kh_f00_c07))) (checkKnotsFastRange_append 64 80 128 (checkKnotsFastRange_append 32 32 128 (checkKnotsFastRange_append 16 16 128 kh_f00_c08 kh_f00_c09) (checkKnotsFastRange_append 16 16 160 kh_f00_c10 kh_f00_c11)) (checkKnotsFastRange_append 32 48 192 (checkKnotsFastRange_append 16 16 192 kh_f00_c12 kh_f00_c13) (checkKnotsFastRange_append 16 32 224 kh_f00_c14 (checkKnotsFastRange_append 16 16 240 kh_f00_c15 kh_f00_c16))))) (checkKnotsFastRange_append 128 143 272 (checkKnotsFastRange_append 64 64 272 (checkKnotsFastRange_append 32 32 272 (checkKnotsFastRange_append 16 16 272 kh_f00_c17 kh_f00_c18) (checkKnotsFastRange_append 16 16 304 kh_f00_c19 kh_f00_c20)) (checkKnotsFastRange_append 32 32 336 (checkKnotsFastRange_append 16 16 336 kh_f00_c21 kh_f00_c22) (checkKnotsFastRange_append 16 16 368 kh_f00_c23 kh_f00_c24))) (checkKnotsFastRange_append 64 79 400 (checkKnotsFastRange_append 32 32 400 (checkKnotsFastRange_append 16 16 400 kh_f00_c25 kh_f00_c26) (checkKnotsFastRange_append 16 16 432 kh_f00_c27 kh_f00_c28)) (checkKnotsFastRange_append 32 47 464 (checkKnotsFastRange_append 16 16 464 kh_f00_c29 kh_f00_c30) (checkKnotsFastRange_append 16 31 496 kh_f00_c31 (checkKnotsFastRange_append 16 15 512 kh_f00_c32 kh_f00_c33))))))
private theorem kh_f01_c00 : checkKnotsFastRange 16 543 = true := by decide +kernel
private theorem kh_f01_c01 : checkKnotsFastRange 16 559 = true := by decide +kernel
private theorem kh_f01_c02 : checkKnotsFastRange 16 575 = true := by decide +kernel
private theorem kh_f01_c03 : checkKnotsFastRange 16 591 = true := by decide +kernel
private theorem kh_f01_c04 : checkKnotsFastRange 16 607 = true := by decide +kernel
private theorem kh_f01_c05 : checkKnotsFastRange 16 623 = true := by decide +kernel
private theorem kh_f01_c06 : checkKnotsFastRange 16 639 = true := by decide +kernel
private theorem kh_f01_c07 : checkKnotsFastRange 16 655 = true := by decide +kernel
private theorem kh_f01_c08 : checkKnotsFastRange 16 671 = true := by decide +kernel
private theorem kh_f01_c09 : checkKnotsFastRange 16 687 = true := by decide +kernel
private theorem kh_f01_c10 : checkKnotsFastRange 16 703 = true := by decide +kernel
private theorem kh_f01_c11 : checkKnotsFastRange 16 719 = true := by decide +kernel
private theorem kh_f01_c12 : checkKnotsFastRange 16 735 = true := by decide +kernel
private theorem kh_f01_c13 : checkKnotsFastRange 16 751 = true := by decide +kernel
private theorem kh_f01_c14 : checkKnotsFastRange 16 767 = true := by decide +kernel
private theorem kh_f01_c15 : checkKnotsFastRange 16 783 = true := by decide +kernel
private theorem kh_f01_c16 : checkKnotsFastRange 16 799 = true := by decide +kernel
private theorem kh_f01_c17 : checkKnotsFastRange 16 815 = true := by decide +kernel
private theorem kh_f01_c18 : checkKnotsFastRange 16 831 = true := by decide +kernel
private theorem kh_f01_c19 : checkKnotsFastRange 16 847 = true := by decide +kernel
private theorem kh_f01_c20 : checkKnotsFastRange 16 863 = true := by decide +kernel
private theorem kh_f01_c21 : checkKnotsFastRange 16 879 = true := by decide +kernel
private theorem kh_f01_c22 : checkKnotsFastRange 16 895 = true := by decide +kernel
private theorem kh_f01_c23 : checkKnotsFastRange 16 911 = true := by decide +kernel
private theorem kh_f01_c24 : checkKnotsFastRange 16 927 = true := by decide +kernel
private theorem kh_f01_c25 : checkKnotsFastRange 16 943 = true := by decide +kernel
private theorem kh_f01_c26 : checkKnotsFastRange 16 959 = true := by decide +kernel
private theorem kh_f01_c27 : checkKnotsFastRange 16 975 = true := by decide +kernel
private theorem kh_f01_c28 : checkKnotsFastRange 16 991 = true := by decide +kernel
private theorem kh_f01_c29 : checkKnotsFastRange 16 1007 = true := by decide +kernel
private theorem kh_f01_c30 : checkKnotsFastRange 16 1023 = true := by decide +kernel
private theorem kh_f01_c31 : checkKnotsFastRange 16 1039 = true := by decide +kernel
private theorem kh_f01_c32 : checkKnotsFastRange 16 1055 = true := by decide +kernel
private theorem kh_f01_c33 : checkKnotsFastRange 15 1071 = true := by decide +kernel
private theorem kh_f01 : checkKnotsFastRange 543 543 = true :=
  (checkKnotsFastRange_append 272 271 543 (checkKnotsFastRange_append 128 144 543 (checkKnotsFastRange_append 64 64 543 (checkKnotsFastRange_append 32 32 543 (checkKnotsFastRange_append 16 16 543 kh_f01_c00 kh_f01_c01) (checkKnotsFastRange_append 16 16 575 kh_f01_c02 kh_f01_c03)) (checkKnotsFastRange_append 32 32 607 (checkKnotsFastRange_append 16 16 607 kh_f01_c04 kh_f01_c05) (checkKnotsFastRange_append 16 16 639 kh_f01_c06 kh_f01_c07))) (checkKnotsFastRange_append 64 80 671 (checkKnotsFastRange_append 32 32 671 (checkKnotsFastRange_append 16 16 671 kh_f01_c08 kh_f01_c09) (checkKnotsFastRange_append 16 16 703 kh_f01_c10 kh_f01_c11)) (checkKnotsFastRange_append 32 48 735 (checkKnotsFastRange_append 16 16 735 kh_f01_c12 kh_f01_c13) (checkKnotsFastRange_append 16 32 767 kh_f01_c14 (checkKnotsFastRange_append 16 16 783 kh_f01_c15 kh_f01_c16))))) (checkKnotsFastRange_append 128 143 815 (checkKnotsFastRange_append 64 64 815 (checkKnotsFastRange_append 32 32 815 (checkKnotsFastRange_append 16 16 815 kh_f01_c17 kh_f01_c18) (checkKnotsFastRange_append 16 16 847 kh_f01_c19 kh_f01_c20)) (checkKnotsFastRange_append 32 32 879 (checkKnotsFastRange_append 16 16 879 kh_f01_c21 kh_f01_c22) (checkKnotsFastRange_append 16 16 911 kh_f01_c23 kh_f01_c24))) (checkKnotsFastRange_append 64 79 943 (checkKnotsFastRange_append 32 32 943 (checkKnotsFastRange_append 16 16 943 kh_f01_c25 kh_f01_c26) (checkKnotsFastRange_append 16 16 975 kh_f01_c27 kh_f01_c28)) (checkKnotsFastRange_append 32 47 1007 (checkKnotsFastRange_append 16 16 1007 kh_f01_c29 kh_f01_c30) (checkKnotsFastRange_append 16 31 1039 kh_f01_c31 (checkKnotsFastRange_append 16 15 1055 kh_f01_c32 kh_f01_c33))))))
private theorem kh_f02_c00 : checkKnotsFastRange 16 1086 = true := by decide +kernel
private theorem kh_f02_c01 : checkKnotsFastRange 16 1102 = true := by decide +kernel
private theorem kh_f02_c02 : checkKnotsFastRange 16 1118 = true := by decide +kernel
private theorem kh_f02_c03 : checkKnotsFastRange 16 1134 = true := by decide +kernel
private theorem kh_f02_c04 : checkKnotsFastRange 16 1150 = true := by decide +kernel
private theorem kh_f02_c05 : checkKnotsFastRange 16 1166 = true := by decide +kernel
private theorem kh_f02_c06 : checkKnotsFastRange 16 1182 = true := by decide +kernel
private theorem kh_f02_c07 : checkKnotsFastRange 16 1198 = true := by decide +kernel
private theorem kh_f02_c08 : checkKnotsFastRange 16 1214 = true := by decide +kernel
private theorem kh_f02_c09 : checkKnotsFastRange 16 1230 = true := by decide +kernel
private theorem kh_f02_c10 : checkKnotsFastRange 16 1246 = true := by decide +kernel
private theorem kh_f02_c11 : checkKnotsFastRange 16 1262 = true := by decide +kernel
private theorem kh_f02_c12 : checkKnotsFastRange 16 1278 = true := by decide +kernel
private theorem kh_f02_c13 : checkKnotsFastRange 16 1294 = true := by decide +kernel
private theorem kh_f02_c14 : checkKnotsFastRange 16 1310 = true := by decide +kernel
private theorem kh_f02_c15 : checkKnotsFastRange 16 1326 = true := by decide +kernel
private theorem kh_f02_c16 : checkKnotsFastRange 16 1342 = true := by decide +kernel
private theorem kh_f02_c17 : checkKnotsFastRange 16 1358 = true := by decide +kernel
private theorem kh_f02_c18 : checkKnotsFastRange 16 1374 = true := by decide +kernel
private theorem kh_f02_c19 : checkKnotsFastRange 16 1390 = true := by decide +kernel
private theorem kh_f02_c20 : checkKnotsFastRange 16 1406 = true := by decide +kernel
private theorem kh_f02_c21 : checkKnotsFastRange 16 1422 = true := by decide +kernel
private theorem kh_f02_c22 : checkKnotsFastRange 16 1438 = true := by decide +kernel
private theorem kh_f02_c23 : checkKnotsFastRange 16 1454 = true := by decide +kernel
private theorem kh_f02_c24 : checkKnotsFastRange 16 1470 = true := by decide +kernel
private theorem kh_f02_c25 : checkKnotsFastRange 16 1486 = true := by decide +kernel
private theorem kh_f02_c26 : checkKnotsFastRange 16 1502 = true := by decide +kernel
private theorem kh_f02_c27 : checkKnotsFastRange 16 1518 = true := by decide +kernel
private theorem kh_f02_c28 : checkKnotsFastRange 16 1534 = true := by decide +kernel
private theorem kh_f02_c29 : checkKnotsFastRange 16 1550 = true := by decide +kernel
private theorem kh_f02_c30 : checkKnotsFastRange 16 1566 = true := by decide +kernel
private theorem kh_f02_c31 : checkKnotsFastRange 16 1582 = true := by decide +kernel
private theorem kh_f02_c32 : checkKnotsFastRange 16 1598 = true := by decide +kernel
private theorem kh_f02_c33 : checkKnotsFastRange 15 1614 = true := by decide +kernel
private theorem kh_f02 : checkKnotsFastRange 543 1086 = true :=
  (checkKnotsFastRange_append 272 271 1086 (checkKnotsFastRange_append 128 144 1086 (checkKnotsFastRange_append 64 64 1086 (checkKnotsFastRange_append 32 32 1086 (checkKnotsFastRange_append 16 16 1086 kh_f02_c00 kh_f02_c01) (checkKnotsFastRange_append 16 16 1118 kh_f02_c02 kh_f02_c03)) (checkKnotsFastRange_append 32 32 1150 (checkKnotsFastRange_append 16 16 1150 kh_f02_c04 kh_f02_c05) (checkKnotsFastRange_append 16 16 1182 kh_f02_c06 kh_f02_c07))) (checkKnotsFastRange_append 64 80 1214 (checkKnotsFastRange_append 32 32 1214 (checkKnotsFastRange_append 16 16 1214 kh_f02_c08 kh_f02_c09) (checkKnotsFastRange_append 16 16 1246 kh_f02_c10 kh_f02_c11)) (checkKnotsFastRange_append 32 48 1278 (checkKnotsFastRange_append 16 16 1278 kh_f02_c12 kh_f02_c13) (checkKnotsFastRange_append 16 32 1310 kh_f02_c14 (checkKnotsFastRange_append 16 16 1326 kh_f02_c15 kh_f02_c16))))) (checkKnotsFastRange_append 128 143 1358 (checkKnotsFastRange_append 64 64 1358 (checkKnotsFastRange_append 32 32 1358 (checkKnotsFastRange_append 16 16 1358 kh_f02_c17 kh_f02_c18) (checkKnotsFastRange_append 16 16 1390 kh_f02_c19 kh_f02_c20)) (checkKnotsFastRange_append 32 32 1422 (checkKnotsFastRange_append 16 16 1422 kh_f02_c21 kh_f02_c22) (checkKnotsFastRange_append 16 16 1454 kh_f02_c23 kh_f02_c24))) (checkKnotsFastRange_append 64 79 1486 (checkKnotsFastRange_append 32 32 1486 (checkKnotsFastRange_append 16 16 1486 kh_f02_c25 kh_f02_c26) (checkKnotsFastRange_append 16 16 1518 kh_f02_c27 kh_f02_c28)) (checkKnotsFastRange_append 32 47 1550 (checkKnotsFastRange_append 16 16 1550 kh_f02_c29 kh_f02_c30) (checkKnotsFastRange_append 16 31 1582 kh_f02_c31 (checkKnotsFastRange_append 16 15 1598 kh_f02_c32 kh_f02_c33))))))
private theorem kh_f03_c00 : checkKnotsFastRange 16 1629 = true := by decide +kernel
private theorem kh_f03_c01 : checkKnotsFastRange 16 1645 = true := by decide +kernel
private theorem kh_f03_c02 : checkKnotsFastRange 16 1661 = true := by decide +kernel
private theorem kh_f03_c03 : checkKnotsFastRange 16 1677 = true := by decide +kernel
private theorem kh_f03_c04 : checkKnotsFastRange 16 1693 = true := by decide +kernel
private theorem kh_f03_c05 : checkKnotsFastRange 16 1709 = true := by decide +kernel
private theorem kh_f03_c06 : checkKnotsFastRange 16 1725 = true := by decide +kernel
private theorem kh_f03_c07 : checkKnotsFastRange 16 1741 = true := by decide +kernel
private theorem kh_f03_c08 : checkKnotsFastRange 16 1757 = true := by decide +kernel
private theorem kh_f03_c09 : checkKnotsFastRange 16 1773 = true := by decide +kernel
private theorem kh_f03_c10 : checkKnotsFastRange 16 1789 = true := by decide +kernel
private theorem kh_f03_c11 : checkKnotsFastRange 16 1805 = true := by decide +kernel
private theorem kh_f03_c12 : checkKnotsFastRange 16 1821 = true := by decide +kernel
private theorem kh_f03_c13 : checkKnotsFastRange 16 1837 = true := by decide +kernel
private theorem kh_f03_c14 : checkKnotsFastRange 16 1853 = true := by decide +kernel
private theorem kh_f03_c15 : checkKnotsFastRange 16 1869 = true := by decide +kernel
private theorem kh_f03_c16 : checkKnotsFastRange 16 1885 = true := by decide +kernel
private theorem kh_f03_c17 : checkKnotsFastRange 16 1901 = true := by decide +kernel
private theorem kh_f03_c18 : checkKnotsFastRange 16 1917 = true := by decide +kernel
private theorem kh_f03_c19 : checkKnotsFastRange 16 1933 = true := by decide +kernel
private theorem kh_f03_c20 : checkKnotsFastRange 16 1949 = true := by decide +kernel
private theorem kh_f03_c21 : checkKnotsFastRange 16 1965 = true := by decide +kernel
private theorem kh_f03_c22 : checkKnotsFastRange 16 1981 = true := by decide +kernel
private theorem kh_f03_c23 : checkKnotsFastRange 16 1997 = true := by decide +kernel
private theorem kh_f03_c24 : checkKnotsFastRange 16 2013 = true := by decide +kernel
private theorem kh_f03_c25 : checkKnotsFastRange 16 2029 = true := by decide +kernel
private theorem kh_f03_c26 : checkKnotsFastRange 16 2045 = true := by decide +kernel
private theorem kh_f03_c27 : checkKnotsFastRange 16 2061 = true := by decide +kernel
private theorem kh_f03_c28 : checkKnotsFastRange 16 2077 = true := by decide +kernel
private theorem kh_f03_c29 : checkKnotsFastRange 16 2093 = true := by decide +kernel
private theorem kh_f03_c30 : checkKnotsFastRange 16 2109 = true := by decide +kernel
private theorem kh_f03_c31 : checkKnotsFastRange 16 2125 = true := by decide +kernel
private theorem kh_f03_c32 : checkKnotsFastRange 16 2141 = true := by decide +kernel
private theorem kh_f03_c33 : checkKnotsFastRange 15 2157 = true := by decide +kernel
private theorem kh_f03 : checkKnotsFastRange 543 1629 = true :=
  (checkKnotsFastRange_append 272 271 1629 (checkKnotsFastRange_append 128 144 1629 (checkKnotsFastRange_append 64 64 1629 (checkKnotsFastRange_append 32 32 1629 (checkKnotsFastRange_append 16 16 1629 kh_f03_c00 kh_f03_c01) (checkKnotsFastRange_append 16 16 1661 kh_f03_c02 kh_f03_c03)) (checkKnotsFastRange_append 32 32 1693 (checkKnotsFastRange_append 16 16 1693 kh_f03_c04 kh_f03_c05) (checkKnotsFastRange_append 16 16 1725 kh_f03_c06 kh_f03_c07))) (checkKnotsFastRange_append 64 80 1757 (checkKnotsFastRange_append 32 32 1757 (checkKnotsFastRange_append 16 16 1757 kh_f03_c08 kh_f03_c09) (checkKnotsFastRange_append 16 16 1789 kh_f03_c10 kh_f03_c11)) (checkKnotsFastRange_append 32 48 1821 (checkKnotsFastRange_append 16 16 1821 kh_f03_c12 kh_f03_c13) (checkKnotsFastRange_append 16 32 1853 kh_f03_c14 (checkKnotsFastRange_append 16 16 1869 kh_f03_c15 kh_f03_c16))))) (checkKnotsFastRange_append 128 143 1901 (checkKnotsFastRange_append 64 64 1901 (checkKnotsFastRange_append 32 32 1901 (checkKnotsFastRange_append 16 16 1901 kh_f03_c17 kh_f03_c18) (checkKnotsFastRange_append 16 16 1933 kh_f03_c19 kh_f03_c20)) (checkKnotsFastRange_append 32 32 1965 (checkKnotsFastRange_append 16 16 1965 kh_f03_c21 kh_f03_c22) (checkKnotsFastRange_append 16 16 1997 kh_f03_c23 kh_f03_c24))) (checkKnotsFastRange_append 64 79 2029 (checkKnotsFastRange_append 32 32 2029 (checkKnotsFastRange_append 16 16 2029 kh_f03_c25 kh_f03_c26) (checkKnotsFastRange_append 16 16 2061 kh_f03_c27 kh_f03_c28)) (checkKnotsFastRange_append 32 47 2093 (checkKnotsFastRange_append 16 16 2093 kh_f03_c29 kh_f03_c30) (checkKnotsFastRange_append 16 31 2125 kh_f03_c31 (checkKnotsFastRange_append 16 15 2141 kh_f03_c32 kh_f03_c33))))))
private theorem kh_f04_c00 : checkKnotsFastRange 16 2172 = true := by decide +kernel
private theorem kh_f04_c01 : checkKnotsFastRange 16 2188 = true := by decide +kernel
private theorem kh_f04_c02 : checkKnotsFastRange 16 2204 = true := by decide +kernel
private theorem kh_f04_c03 : checkKnotsFastRange 16 2220 = true := by decide +kernel
private theorem kh_f04_c04 : checkKnotsFastRange 16 2236 = true := by decide +kernel
private theorem kh_f04_c05 : checkKnotsFastRange 16 2252 = true := by decide +kernel
private theorem kh_f04_c06 : checkKnotsFastRange 16 2268 = true := by decide +kernel
private theorem kh_f04_c07 : checkKnotsFastRange 16 2284 = true := by decide +kernel
private theorem kh_f04_c08 : checkKnotsFastRange 16 2300 = true := by decide +kernel
private theorem kh_f04_c09 : checkKnotsFastRange 16 2316 = true := by decide +kernel
private theorem kh_f04_c10 : checkKnotsFastRange 16 2332 = true := by decide +kernel
private theorem kh_f04_c11 : checkKnotsFastRange 16 2348 = true := by decide +kernel
private theorem kh_f04_c12 : checkKnotsFastRange 16 2364 = true := by decide +kernel
private theorem kh_f04_c13 : checkKnotsFastRange 16 2380 = true := by decide +kernel
private theorem kh_f04_c14 : checkKnotsFastRange 16 2396 = true := by decide +kernel
private theorem kh_f04_c15 : checkKnotsFastRange 16 2412 = true := by decide +kernel
private theorem kh_f04_c16 : checkKnotsFastRange 16 2428 = true := by decide +kernel
private theorem kh_f04_c17 : checkKnotsFastRange 16 2444 = true := by decide +kernel
private theorem kh_f04_c18 : checkKnotsFastRange 16 2460 = true := by decide +kernel
private theorem kh_f04_c19 : checkKnotsFastRange 16 2476 = true := by decide +kernel
private theorem kh_f04_c20 : checkKnotsFastRange 16 2492 = true := by decide +kernel
private theorem kh_f04_c21 : checkKnotsFastRange 16 2508 = true := by decide +kernel
private theorem kh_f04_c22 : checkKnotsFastRange 16 2524 = true := by decide +kernel
private theorem kh_f04_c23 : checkKnotsFastRange 16 2540 = true := by decide +kernel
private theorem kh_f04_c24 : checkKnotsFastRange 16 2556 = true := by decide +kernel
private theorem kh_f04_c25 : checkKnotsFastRange 16 2572 = true := by decide +kernel
private theorem kh_f04_c26 : checkKnotsFastRange 16 2588 = true := by decide +kernel
private theorem kh_f04_c27 : checkKnotsFastRange 16 2604 = true := by decide +kernel
private theorem kh_f04_c28 : checkKnotsFastRange 16 2620 = true := by decide +kernel
private theorem kh_f04_c29 : checkKnotsFastRange 16 2636 = true := by decide +kernel
private theorem kh_f04_c30 : checkKnotsFastRange 16 2652 = true := by decide +kernel
private theorem kh_f04_c31 : checkKnotsFastRange 16 2668 = true := by decide +kernel
private theorem kh_f04_c32 : checkKnotsFastRange 16 2684 = true := by decide +kernel
private theorem kh_f04_c33 : checkKnotsFastRange 15 2700 = true := by decide +kernel
private theorem kh_f04 : checkKnotsFastRange 543 2172 = true :=
  (checkKnotsFastRange_append 272 271 2172 (checkKnotsFastRange_append 128 144 2172 (checkKnotsFastRange_append 64 64 2172 (checkKnotsFastRange_append 32 32 2172 (checkKnotsFastRange_append 16 16 2172 kh_f04_c00 kh_f04_c01) (checkKnotsFastRange_append 16 16 2204 kh_f04_c02 kh_f04_c03)) (checkKnotsFastRange_append 32 32 2236 (checkKnotsFastRange_append 16 16 2236 kh_f04_c04 kh_f04_c05) (checkKnotsFastRange_append 16 16 2268 kh_f04_c06 kh_f04_c07))) (checkKnotsFastRange_append 64 80 2300 (checkKnotsFastRange_append 32 32 2300 (checkKnotsFastRange_append 16 16 2300 kh_f04_c08 kh_f04_c09) (checkKnotsFastRange_append 16 16 2332 kh_f04_c10 kh_f04_c11)) (checkKnotsFastRange_append 32 48 2364 (checkKnotsFastRange_append 16 16 2364 kh_f04_c12 kh_f04_c13) (checkKnotsFastRange_append 16 32 2396 kh_f04_c14 (checkKnotsFastRange_append 16 16 2412 kh_f04_c15 kh_f04_c16))))) (checkKnotsFastRange_append 128 143 2444 (checkKnotsFastRange_append 64 64 2444 (checkKnotsFastRange_append 32 32 2444 (checkKnotsFastRange_append 16 16 2444 kh_f04_c17 kh_f04_c18) (checkKnotsFastRange_append 16 16 2476 kh_f04_c19 kh_f04_c20)) (checkKnotsFastRange_append 32 32 2508 (checkKnotsFastRange_append 16 16 2508 kh_f04_c21 kh_f04_c22) (checkKnotsFastRange_append 16 16 2540 kh_f04_c23 kh_f04_c24))) (checkKnotsFastRange_append 64 79 2572 (checkKnotsFastRange_append 32 32 2572 (checkKnotsFastRange_append 16 16 2572 kh_f04_c25 kh_f04_c26) (checkKnotsFastRange_append 16 16 2604 kh_f04_c27 kh_f04_c28)) (checkKnotsFastRange_append 32 47 2636 (checkKnotsFastRange_append 16 16 2636 kh_f04_c29 kh_f04_c30) (checkKnotsFastRange_append 16 31 2668 kh_f04_c31 (checkKnotsFastRange_append 16 15 2684 kh_f04_c32 kh_f04_c33))))))
private theorem kh_f05_c00 : checkKnotsFastRange 16 2715 = true := by decide +kernel
private theorem kh_f05_c01 : checkKnotsFastRange 16 2731 = true := by decide +kernel
private theorem kh_f05_c02 : checkKnotsFastRange 16 2747 = true := by decide +kernel
private theorem kh_f05_c03 : checkKnotsFastRange 16 2763 = true := by decide +kernel
private theorem kh_f05_c04 : checkKnotsFastRange 16 2779 = true := by decide +kernel
private theorem kh_f05_c05 : checkKnotsFastRange 16 2795 = true := by decide +kernel
private theorem kh_f05_c06 : checkKnotsFastRange 16 2811 = true := by decide +kernel
private theorem kh_f05_c07 : checkKnotsFastRange 16 2827 = true := by decide +kernel
private theorem kh_f05_c08 : checkKnotsFastRange 16 2843 = true := by decide +kernel
private theorem kh_f05_c09 : checkKnotsFastRange 16 2859 = true := by decide +kernel
private theorem kh_f05_c10 : checkKnotsFastRange 16 2875 = true := by decide +kernel
private theorem kh_f05_c11 : checkKnotsFastRange 16 2891 = true := by decide +kernel
private theorem kh_f05_c12 : checkKnotsFastRange 16 2907 = true := by decide +kernel
private theorem kh_f05_c13 : checkKnotsFastRange 16 2923 = true := by decide +kernel
private theorem kh_f05_c14 : checkKnotsFastRange 16 2939 = true := by decide +kernel
private theorem kh_f05_c15 : checkKnotsFastRange 16 2955 = true := by decide +kernel
private theorem kh_f05_c16 : checkKnotsFastRange 16 2971 = true := by decide +kernel
private theorem kh_f05_c17 : checkKnotsFastRange 16 2987 = true := by decide +kernel
private theorem kh_f05_c18 : checkKnotsFastRange 16 3003 = true := by decide +kernel
private theorem kh_f05_c19 : checkKnotsFastRange 16 3019 = true := by decide +kernel
private theorem kh_f05_c20 : checkKnotsFastRange 16 3035 = true := by decide +kernel
private theorem kh_f05_c21 : checkKnotsFastRange 16 3051 = true := by decide +kernel
private theorem kh_f05_c22 : checkKnotsFastRange 16 3067 = true := by decide +kernel
private theorem kh_f05_c23 : checkKnotsFastRange 16 3083 = true := by decide +kernel
private theorem kh_f05_c24 : checkKnotsFastRange 16 3099 = true := by decide +kernel
private theorem kh_f05_c25 : checkKnotsFastRange 16 3115 = true := by decide +kernel
private theorem kh_f05_c26 : checkKnotsFastRange 16 3131 = true := by decide +kernel
private theorem kh_f05_c27 : checkKnotsFastRange 16 3147 = true := by decide +kernel
private theorem kh_f05_c28 : checkKnotsFastRange 16 3163 = true := by decide +kernel
private theorem kh_f05_c29 : checkKnotsFastRange 16 3179 = true := by decide +kernel
private theorem kh_f05_c30 : checkKnotsFastRange 16 3195 = true := by decide +kernel
private theorem kh_f05_c31 : checkKnotsFastRange 16 3211 = true := by decide +kernel
private theorem kh_f05_c32 : checkKnotsFastRange 16 3227 = true := by decide +kernel
private theorem kh_f05_c33 : checkKnotsFastRange 15 3243 = true := by decide +kernel
private theorem kh_f05 : checkKnotsFastRange 543 2715 = true :=
  (checkKnotsFastRange_append 272 271 2715 (checkKnotsFastRange_append 128 144 2715 (checkKnotsFastRange_append 64 64 2715 (checkKnotsFastRange_append 32 32 2715 (checkKnotsFastRange_append 16 16 2715 kh_f05_c00 kh_f05_c01) (checkKnotsFastRange_append 16 16 2747 kh_f05_c02 kh_f05_c03)) (checkKnotsFastRange_append 32 32 2779 (checkKnotsFastRange_append 16 16 2779 kh_f05_c04 kh_f05_c05) (checkKnotsFastRange_append 16 16 2811 kh_f05_c06 kh_f05_c07))) (checkKnotsFastRange_append 64 80 2843 (checkKnotsFastRange_append 32 32 2843 (checkKnotsFastRange_append 16 16 2843 kh_f05_c08 kh_f05_c09) (checkKnotsFastRange_append 16 16 2875 kh_f05_c10 kh_f05_c11)) (checkKnotsFastRange_append 32 48 2907 (checkKnotsFastRange_append 16 16 2907 kh_f05_c12 kh_f05_c13) (checkKnotsFastRange_append 16 32 2939 kh_f05_c14 (checkKnotsFastRange_append 16 16 2955 kh_f05_c15 kh_f05_c16))))) (checkKnotsFastRange_append 128 143 2987 (checkKnotsFastRange_append 64 64 2987 (checkKnotsFastRange_append 32 32 2987 (checkKnotsFastRange_append 16 16 2987 kh_f05_c17 kh_f05_c18) (checkKnotsFastRange_append 16 16 3019 kh_f05_c19 kh_f05_c20)) (checkKnotsFastRange_append 32 32 3051 (checkKnotsFastRange_append 16 16 3051 kh_f05_c21 kh_f05_c22) (checkKnotsFastRange_append 16 16 3083 kh_f05_c23 kh_f05_c24))) (checkKnotsFastRange_append 64 79 3115 (checkKnotsFastRange_append 32 32 3115 (checkKnotsFastRange_append 16 16 3115 kh_f05_c25 kh_f05_c26) (checkKnotsFastRange_append 16 16 3147 kh_f05_c27 kh_f05_c28)) (checkKnotsFastRange_append 32 47 3179 (checkKnotsFastRange_append 16 16 3179 kh_f05_c29 kh_f05_c30) (checkKnotsFastRange_append 16 31 3211 kh_f05_c31 (checkKnotsFastRange_append 16 15 3227 kh_f05_c32 kh_f05_c33))))))
private theorem kh_f06_c00 : checkKnotsFastRange 16 3258 = true := by decide +kernel
private theorem kh_f06_c01 : checkKnotsFastRange 16 3274 = true := by decide +kernel
private theorem kh_f06_c02 : checkKnotsFastRange 16 3290 = true := by decide +kernel
private theorem kh_f06_c03 : checkKnotsFastRange 16 3306 = true := by decide +kernel
private theorem kh_f06_c04 : checkKnotsFastRange 16 3322 = true := by decide +kernel
private theorem kh_f06_c05 : checkKnotsFastRange 16 3338 = true := by decide +kernel
private theorem kh_f06_c06 : checkKnotsFastRange 16 3354 = true := by decide +kernel
private theorem kh_f06_c07 : checkKnotsFastRange 16 3370 = true := by decide +kernel
private theorem kh_f06_c08 : checkKnotsFastRange 16 3386 = true := by decide +kernel
private theorem kh_f06_c09 : checkKnotsFastRange 16 3402 = true := by decide +kernel
private theorem kh_f06_c10 : checkKnotsFastRange 16 3418 = true := by decide +kernel
private theorem kh_f06_c11 : checkKnotsFastRange 16 3434 = true := by decide +kernel
private theorem kh_f06_c12 : checkKnotsFastRange 16 3450 = true := by decide +kernel
private theorem kh_f06_c13 : checkKnotsFastRange 16 3466 = true := by decide +kernel
private theorem kh_f06_c14 : checkKnotsFastRange 16 3482 = true := by decide +kernel
private theorem kh_f06_c15 : checkKnotsFastRange 16 3498 = true := by decide +kernel
private theorem kh_f06_c16 : checkKnotsFastRange 16 3514 = true := by decide +kernel
private theorem kh_f06_c17 : checkKnotsFastRange 16 3530 = true := by decide +kernel
private theorem kh_f06_c18 : checkKnotsFastRange 16 3546 = true := by decide +kernel
private theorem kh_f06_c19 : checkKnotsFastRange 16 3562 = true := by decide +kernel
private theorem kh_f06_c20 : checkKnotsFastRange 16 3578 = true := by decide +kernel
private theorem kh_f06_c21 : checkKnotsFastRange 16 3594 = true := by decide +kernel
private theorem kh_f06_c22 : checkKnotsFastRange 16 3610 = true := by decide +kernel
private theorem kh_f06_c23 : checkKnotsFastRange 16 3626 = true := by decide +kernel
private theorem kh_f06_c24 : checkKnotsFastRange 16 3642 = true := by decide +kernel
private theorem kh_f06_c25 : checkKnotsFastRange 16 3658 = true := by decide +kernel
private theorem kh_f06_c26 : checkKnotsFastRange 16 3674 = true := by decide +kernel
private theorem kh_f06_c27 : checkKnotsFastRange 16 3690 = true := by decide +kernel
private theorem kh_f06_c28 : checkKnotsFastRange 16 3706 = true := by decide +kernel
private theorem kh_f06_c29 : checkKnotsFastRange 16 3722 = true := by decide +kernel
private theorem kh_f06_c30 : checkKnotsFastRange 16 3738 = true := by decide +kernel
private theorem kh_f06_c31 : checkKnotsFastRange 16 3754 = true := by decide +kernel
private theorem kh_f06_c32 : checkKnotsFastRange 16 3770 = true := by decide +kernel
private theorem kh_f06_c33 : checkKnotsFastRange 15 3786 = true := by decide +kernel
private theorem kh_f06 : checkKnotsFastRange 543 3258 = true :=
  (checkKnotsFastRange_append 272 271 3258 (checkKnotsFastRange_append 128 144 3258 (checkKnotsFastRange_append 64 64 3258 (checkKnotsFastRange_append 32 32 3258 (checkKnotsFastRange_append 16 16 3258 kh_f06_c00 kh_f06_c01) (checkKnotsFastRange_append 16 16 3290 kh_f06_c02 kh_f06_c03)) (checkKnotsFastRange_append 32 32 3322 (checkKnotsFastRange_append 16 16 3322 kh_f06_c04 kh_f06_c05) (checkKnotsFastRange_append 16 16 3354 kh_f06_c06 kh_f06_c07))) (checkKnotsFastRange_append 64 80 3386 (checkKnotsFastRange_append 32 32 3386 (checkKnotsFastRange_append 16 16 3386 kh_f06_c08 kh_f06_c09) (checkKnotsFastRange_append 16 16 3418 kh_f06_c10 kh_f06_c11)) (checkKnotsFastRange_append 32 48 3450 (checkKnotsFastRange_append 16 16 3450 kh_f06_c12 kh_f06_c13) (checkKnotsFastRange_append 16 32 3482 kh_f06_c14 (checkKnotsFastRange_append 16 16 3498 kh_f06_c15 kh_f06_c16))))) (checkKnotsFastRange_append 128 143 3530 (checkKnotsFastRange_append 64 64 3530 (checkKnotsFastRange_append 32 32 3530 (checkKnotsFastRange_append 16 16 3530 kh_f06_c17 kh_f06_c18) (checkKnotsFastRange_append 16 16 3562 kh_f06_c19 kh_f06_c20)) (checkKnotsFastRange_append 32 32 3594 (checkKnotsFastRange_append 16 16 3594 kh_f06_c21 kh_f06_c22) (checkKnotsFastRange_append 16 16 3626 kh_f06_c23 kh_f06_c24))) (checkKnotsFastRange_append 64 79 3658 (checkKnotsFastRange_append 32 32 3658 (checkKnotsFastRange_append 16 16 3658 kh_f06_c25 kh_f06_c26) (checkKnotsFastRange_append 16 16 3690 kh_f06_c27 kh_f06_c28)) (checkKnotsFastRange_append 32 47 3722 (checkKnotsFastRange_append 16 16 3722 kh_f06_c29 kh_f06_c30) (checkKnotsFastRange_append 16 31 3754 kh_f06_c31 (checkKnotsFastRange_append 16 15 3770 kh_f06_c32 kh_f06_c33))))))
private theorem kh_f07_c00 : checkKnotsFastRange 16 3801 = true := by decide +kernel
private theorem kh_f07_c01 : checkKnotsFastRange 16 3817 = true := by decide +kernel
private theorem kh_f07_c02 : checkKnotsFastRange 16 3833 = true := by decide +kernel
private theorem kh_f07_c03 : checkKnotsFastRange 16 3849 = true := by decide +kernel
private theorem kh_f07_c04 : checkKnotsFastRange 16 3865 = true := by decide +kernel
private theorem kh_f07_c05 : checkKnotsFastRange 16 3881 = true := by decide +kernel
private theorem kh_f07_c06 : checkKnotsFastRange 16 3897 = true := by decide +kernel
private theorem kh_f07_c07 : checkKnotsFastRange 16 3913 = true := by decide +kernel
private theorem kh_f07_c08 : checkKnotsFastRange 16 3929 = true := by decide +kernel
private theorem kh_f07_c09 : checkKnotsFastRange 16 3945 = true := by decide +kernel
private theorem kh_f07_c10 : checkKnotsFastRange 16 3961 = true := by decide +kernel
private theorem kh_f07_c11 : checkKnotsFastRange 16 3977 = true := by decide +kernel
private theorem kh_f07_c12 : checkKnotsFastRange 16 3993 = true := by decide +kernel
private theorem kh_f07_c13 : checkKnotsFastRange 16 4009 = true := by decide +kernel
private theorem kh_f07_c14 : checkKnotsFastRange 16 4025 = true := by decide +kernel
private theorem kh_f07_c15 : checkKnotsFastRange 16 4041 = true := by decide +kernel
private theorem kh_f07_c16 : checkKnotsFastRange 16 4057 = true := by decide +kernel
private theorem kh_f07_c17 : checkKnotsFastRange 16 4073 = true := by decide +kernel
private theorem kh_f07_c18 : checkKnotsFastRange 16 4089 = true := by decide +kernel
private theorem kh_f07_c19 : checkKnotsFastRange 16 4105 = true := by decide +kernel
private theorem kh_f07_c20 : checkKnotsFastRange 16 4121 = true := by decide +kernel
private theorem kh_f07_c21 : checkKnotsFastRange 16 4137 = true := by decide +kernel
private theorem kh_f07_c22 : checkKnotsFastRange 16 4153 = true := by decide +kernel
private theorem kh_f07_c23 : checkKnotsFastRange 16 4169 = true := by decide +kernel
private theorem kh_f07_c24 : checkKnotsFastRange 16 4185 = true := by decide +kernel
private theorem kh_f07_c25 : checkKnotsFastRange 16 4201 = true := by decide +kernel
private theorem kh_f07_c26 : checkKnotsFastRange 16 4217 = true := by decide +kernel
private theorem kh_f07_c27 : checkKnotsFastRange 16 4233 = true := by decide +kernel
private theorem kh_f07_c28 : checkKnotsFastRange 16 4249 = true := by decide +kernel
private theorem kh_f07_c29 : checkKnotsFastRange 16 4265 = true := by decide +kernel
private theorem kh_f07_c30 : checkKnotsFastRange 16 4281 = true := by decide +kernel
private theorem kh_f07_c31 : checkKnotsFastRange 16 4297 = true := by decide +kernel
private theorem kh_f07_c32 : checkKnotsFastRange 16 4313 = true := by decide +kernel
private theorem kh_f07_c33 : checkKnotsFastRange 15 4329 = true := by decide +kernel
private theorem kh_f07 : checkKnotsFastRange 543 3801 = true :=
  (checkKnotsFastRange_append 272 271 3801 (checkKnotsFastRange_append 128 144 3801 (checkKnotsFastRange_append 64 64 3801 (checkKnotsFastRange_append 32 32 3801 (checkKnotsFastRange_append 16 16 3801 kh_f07_c00 kh_f07_c01) (checkKnotsFastRange_append 16 16 3833 kh_f07_c02 kh_f07_c03)) (checkKnotsFastRange_append 32 32 3865 (checkKnotsFastRange_append 16 16 3865 kh_f07_c04 kh_f07_c05) (checkKnotsFastRange_append 16 16 3897 kh_f07_c06 kh_f07_c07))) (checkKnotsFastRange_append 64 80 3929 (checkKnotsFastRange_append 32 32 3929 (checkKnotsFastRange_append 16 16 3929 kh_f07_c08 kh_f07_c09) (checkKnotsFastRange_append 16 16 3961 kh_f07_c10 kh_f07_c11)) (checkKnotsFastRange_append 32 48 3993 (checkKnotsFastRange_append 16 16 3993 kh_f07_c12 kh_f07_c13) (checkKnotsFastRange_append 16 32 4025 kh_f07_c14 (checkKnotsFastRange_append 16 16 4041 kh_f07_c15 kh_f07_c16))))) (checkKnotsFastRange_append 128 143 4073 (checkKnotsFastRange_append 64 64 4073 (checkKnotsFastRange_append 32 32 4073 (checkKnotsFastRange_append 16 16 4073 kh_f07_c17 kh_f07_c18) (checkKnotsFastRange_append 16 16 4105 kh_f07_c19 kh_f07_c20)) (checkKnotsFastRange_append 32 32 4137 (checkKnotsFastRange_append 16 16 4137 kh_f07_c21 kh_f07_c22) (checkKnotsFastRange_append 16 16 4169 kh_f07_c23 kh_f07_c24))) (checkKnotsFastRange_append 64 79 4201 (checkKnotsFastRange_append 32 32 4201 (checkKnotsFastRange_append 16 16 4201 kh_f07_c25 kh_f07_c26) (checkKnotsFastRange_append 16 16 4233 kh_f07_c27 kh_f07_c28)) (checkKnotsFastRange_append 32 47 4265 (checkKnotsFastRange_append 16 16 4265 kh_f07_c29 kh_f07_c30) (checkKnotsFastRange_append 16 31 4297 kh_f07_c31 (checkKnotsFastRange_append 16 15 4313 kh_f07_c32 kh_f07_c33))))))
private theorem kh_f08_c00 : checkKnotsFastRange 16 4344 = true := by decide +kernel
private theorem kh_f08_c01 : checkKnotsFastRange 16 4360 = true := by decide +kernel
private theorem kh_f08_c02 : checkKnotsFastRange 16 4376 = true := by decide +kernel
private theorem kh_f08_c03 : checkKnotsFastRange 16 4392 = true := by decide +kernel
private theorem kh_f08_c04 : checkKnotsFastRange 16 4408 = true := by decide +kernel
private theorem kh_f08_c05 : checkKnotsFastRange 16 4424 = true := by decide +kernel
private theorem kh_f08_c06 : checkKnotsFastRange 16 4440 = true := by decide +kernel
private theorem kh_f08_c07 : checkKnotsFastRange 16 4456 = true := by decide +kernel
private theorem kh_f08_c08 : checkKnotsFastRange 16 4472 = true := by decide +kernel
private theorem kh_f08_c09 : checkKnotsFastRange 16 4488 = true := by decide +kernel
private theorem kh_f08_c10 : checkKnotsFastRange 16 4504 = true := by decide +kernel
private theorem kh_f08_c11 : checkKnotsFastRange 16 4520 = true := by decide +kernel
private theorem kh_f08_c12 : checkKnotsFastRange 16 4536 = true := by decide +kernel
private theorem kh_f08_c13 : checkKnotsFastRange 16 4552 = true := by decide +kernel
private theorem kh_f08_c14 : checkKnotsFastRange 16 4568 = true := by decide +kernel
private theorem kh_f08_c15 : checkKnotsFastRange 16 4584 = true := by decide +kernel
private theorem kh_f08_c16 : checkKnotsFastRange 16 4600 = true := by decide +kernel
private theorem kh_f08_c17 : checkKnotsFastRange 16 4616 = true := by decide +kernel
private theorem kh_f08_c18 : checkKnotsFastRange 16 4632 = true := by decide +kernel
private theorem kh_f08_c19 : checkKnotsFastRange 16 4648 = true := by decide +kernel
private theorem kh_f08_c20 : checkKnotsFastRange 16 4664 = true := by decide +kernel
private theorem kh_f08_c21 : checkKnotsFastRange 16 4680 = true := by decide +kernel
private theorem kh_f08_c22 : checkKnotsFastRange 16 4696 = true := by decide +kernel
private theorem kh_f08_c23 : checkKnotsFastRange 16 4712 = true := by decide +kernel
private theorem kh_f08_c24 : checkKnotsFastRange 16 4728 = true := by decide +kernel
private theorem kh_f08_c25 : checkKnotsFastRange 16 4744 = true := by decide +kernel
private theorem kh_f08_c26 : checkKnotsFastRange 16 4760 = true := by decide +kernel
private theorem kh_f08_c27 : checkKnotsFastRange 16 4776 = true := by decide +kernel
private theorem kh_f08_c28 : checkKnotsFastRange 16 4792 = true := by decide +kernel
private theorem kh_f08_c29 : checkKnotsFastRange 16 4808 = true := by decide +kernel
private theorem kh_f08_c30 : checkKnotsFastRange 16 4824 = true := by decide +kernel
private theorem kh_f08_c31 : checkKnotsFastRange 16 4840 = true := by decide +kernel
private theorem kh_f08_c32 : checkKnotsFastRange 16 4856 = true := by decide +kernel
private theorem kh_f08_c33 : checkKnotsFastRange 15 4872 = true := by decide +kernel
private theorem kh_f08 : checkKnotsFastRange 543 4344 = true :=
  (checkKnotsFastRange_append 272 271 4344 (checkKnotsFastRange_append 128 144 4344 (checkKnotsFastRange_append 64 64 4344 (checkKnotsFastRange_append 32 32 4344 (checkKnotsFastRange_append 16 16 4344 kh_f08_c00 kh_f08_c01) (checkKnotsFastRange_append 16 16 4376 kh_f08_c02 kh_f08_c03)) (checkKnotsFastRange_append 32 32 4408 (checkKnotsFastRange_append 16 16 4408 kh_f08_c04 kh_f08_c05) (checkKnotsFastRange_append 16 16 4440 kh_f08_c06 kh_f08_c07))) (checkKnotsFastRange_append 64 80 4472 (checkKnotsFastRange_append 32 32 4472 (checkKnotsFastRange_append 16 16 4472 kh_f08_c08 kh_f08_c09) (checkKnotsFastRange_append 16 16 4504 kh_f08_c10 kh_f08_c11)) (checkKnotsFastRange_append 32 48 4536 (checkKnotsFastRange_append 16 16 4536 kh_f08_c12 kh_f08_c13) (checkKnotsFastRange_append 16 32 4568 kh_f08_c14 (checkKnotsFastRange_append 16 16 4584 kh_f08_c15 kh_f08_c16))))) (checkKnotsFastRange_append 128 143 4616 (checkKnotsFastRange_append 64 64 4616 (checkKnotsFastRange_append 32 32 4616 (checkKnotsFastRange_append 16 16 4616 kh_f08_c17 kh_f08_c18) (checkKnotsFastRange_append 16 16 4648 kh_f08_c19 kh_f08_c20)) (checkKnotsFastRange_append 32 32 4680 (checkKnotsFastRange_append 16 16 4680 kh_f08_c21 kh_f08_c22) (checkKnotsFastRange_append 16 16 4712 kh_f08_c23 kh_f08_c24))) (checkKnotsFastRange_append 64 79 4744 (checkKnotsFastRange_append 32 32 4744 (checkKnotsFastRange_append 16 16 4744 kh_f08_c25 kh_f08_c26) (checkKnotsFastRange_append 16 16 4776 kh_f08_c27 kh_f08_c28)) (checkKnotsFastRange_append 32 47 4808 (checkKnotsFastRange_append 16 16 4808 kh_f08_c29 kh_f08_c30) (checkKnotsFastRange_append 16 31 4840 kh_f08_c31 (checkKnotsFastRange_append 16 15 4856 kh_f08_c32 kh_f08_c33))))))
private theorem kh_f09_c00 : checkKnotsFastRange 16 4887 = true := by decide +kernel
private theorem kh_f09_c01 : checkKnotsFastRange 16 4903 = true := by decide +kernel
private theorem kh_f09_c02 : checkKnotsFastRange 16 4919 = true := by decide +kernel
private theorem kh_f09_c03 : checkKnotsFastRange 16 4935 = true := by decide +kernel
private theorem kh_f09_c04 : checkKnotsFastRange 16 4951 = true := by decide +kernel
private theorem kh_f09_c05 : checkKnotsFastRange 16 4967 = true := by decide +kernel
private theorem kh_f09_c06 : checkKnotsFastRange 16 4983 = true := by decide +kernel
private theorem kh_f09_c07 : checkKnotsFastRange 16 4999 = true := by decide +kernel
private theorem kh_f09_c08 : checkKnotsFastRange 16 5015 = true := by decide +kernel
private theorem kh_f09_c09 : checkKnotsFastRange 16 5031 = true := by decide +kernel
private theorem kh_f09_c10 : checkKnotsFastRange 16 5047 = true := by decide +kernel
private theorem kh_f09_c11 : checkKnotsFastRange 16 5063 = true := by decide +kernel
private theorem kh_f09_c12 : checkKnotsFastRange 16 5079 = true := by decide +kernel
private theorem kh_f09_c13 : checkKnotsFastRange 16 5095 = true := by decide +kernel
private theorem kh_f09_c14 : checkKnotsFastRange 16 5111 = true := by decide +kernel
private theorem kh_f09_c15 : checkKnotsFastRange 16 5127 = true := by decide +kernel
private theorem kh_f09_c16 : checkKnotsFastRange 16 5143 = true := by decide +kernel
private theorem kh_f09_c17 : checkKnotsFastRange 16 5159 = true := by decide +kernel
private theorem kh_f09_c18 : checkKnotsFastRange 16 5175 = true := by decide +kernel
private theorem kh_f09_c19 : checkKnotsFastRange 16 5191 = true := by decide +kernel
private theorem kh_f09_c20 : checkKnotsFastRange 16 5207 = true := by decide +kernel
private theorem kh_f09_c21 : checkKnotsFastRange 16 5223 = true := by decide +kernel
private theorem kh_f09_c22 : checkKnotsFastRange 16 5239 = true := by decide +kernel
private theorem kh_f09_c23 : checkKnotsFastRange 16 5255 = true := by decide +kernel
private theorem kh_f09_c24 : checkKnotsFastRange 16 5271 = true := by decide +kernel
private theorem kh_f09_c25 : checkKnotsFastRange 16 5287 = true := by decide +kernel
private theorem kh_f09_c26 : checkKnotsFastRange 16 5303 = true := by decide +kernel
private theorem kh_f09_c27 : checkKnotsFastRange 16 5319 = true := by decide +kernel
private theorem kh_f09_c28 : checkKnotsFastRange 16 5335 = true := by decide +kernel
private theorem kh_f09_c29 : checkKnotsFastRange 16 5351 = true := by decide +kernel
private theorem kh_f09_c30 : checkKnotsFastRange 16 5367 = true := by decide +kernel
private theorem kh_f09_c31 : checkKnotsFastRange 16 5383 = true := by decide +kernel
private theorem kh_f09_c32 : checkKnotsFastRange 16 5399 = true := by decide +kernel
private theorem kh_f09_c33 : checkKnotsFastRange 15 5415 = true := by decide +kernel
private theorem kh_f09 : checkKnotsFastRange 543 4887 = true :=
  (checkKnotsFastRange_append 272 271 4887 (checkKnotsFastRange_append 128 144 4887 (checkKnotsFastRange_append 64 64 4887 (checkKnotsFastRange_append 32 32 4887 (checkKnotsFastRange_append 16 16 4887 kh_f09_c00 kh_f09_c01) (checkKnotsFastRange_append 16 16 4919 kh_f09_c02 kh_f09_c03)) (checkKnotsFastRange_append 32 32 4951 (checkKnotsFastRange_append 16 16 4951 kh_f09_c04 kh_f09_c05) (checkKnotsFastRange_append 16 16 4983 kh_f09_c06 kh_f09_c07))) (checkKnotsFastRange_append 64 80 5015 (checkKnotsFastRange_append 32 32 5015 (checkKnotsFastRange_append 16 16 5015 kh_f09_c08 kh_f09_c09) (checkKnotsFastRange_append 16 16 5047 kh_f09_c10 kh_f09_c11)) (checkKnotsFastRange_append 32 48 5079 (checkKnotsFastRange_append 16 16 5079 kh_f09_c12 kh_f09_c13) (checkKnotsFastRange_append 16 32 5111 kh_f09_c14 (checkKnotsFastRange_append 16 16 5127 kh_f09_c15 kh_f09_c16))))) (checkKnotsFastRange_append 128 143 5159 (checkKnotsFastRange_append 64 64 5159 (checkKnotsFastRange_append 32 32 5159 (checkKnotsFastRange_append 16 16 5159 kh_f09_c17 kh_f09_c18) (checkKnotsFastRange_append 16 16 5191 kh_f09_c19 kh_f09_c20)) (checkKnotsFastRange_append 32 32 5223 (checkKnotsFastRange_append 16 16 5223 kh_f09_c21 kh_f09_c22) (checkKnotsFastRange_append 16 16 5255 kh_f09_c23 kh_f09_c24))) (checkKnotsFastRange_append 64 79 5287 (checkKnotsFastRange_append 32 32 5287 (checkKnotsFastRange_append 16 16 5287 kh_f09_c25 kh_f09_c26) (checkKnotsFastRange_append 16 16 5319 kh_f09_c27 kh_f09_c28)) (checkKnotsFastRange_append 32 47 5351 (checkKnotsFastRange_append 16 16 5351 kh_f09_c29 kh_f09_c30) (checkKnotsFastRange_append 16 31 5383 kh_f09_c31 (checkKnotsFastRange_append 16 15 5399 kh_f09_c32 kh_f09_c33))))))
private theorem kh_f10_c00 : checkKnotsFastRange 16 5430 = true := by decide +kernel
private theorem kh_f10_c01 : checkKnotsFastRange 16 5446 = true := by decide +kernel
private theorem kh_f10_c02 : checkKnotsFastRange 16 5462 = true := by decide +kernel
private theorem kh_f10_c03 : checkKnotsFastRange 16 5478 = true := by decide +kernel
private theorem kh_f10_c04 : checkKnotsFastRange 16 5494 = true := by decide +kernel
private theorem kh_f10_c05 : checkKnotsFastRange 16 5510 = true := by decide +kernel
private theorem kh_f10_c06 : checkKnotsFastRange 16 5526 = true := by decide +kernel
private theorem kh_f10_c07 : checkKnotsFastRange 16 5542 = true := by decide +kernel
private theorem kh_f10_c08 : checkKnotsFastRange 16 5558 = true := by decide +kernel
private theorem kh_f10_c09 : checkKnotsFastRange 16 5574 = true := by decide +kernel
private theorem kh_f10_c10 : checkKnotsFastRange 16 5590 = true := by decide +kernel
private theorem kh_f10_c11 : checkKnotsFastRange 16 5606 = true := by decide +kernel
private theorem kh_f10_c12 : checkKnotsFastRange 16 5622 = true := by decide +kernel
private theorem kh_f10_c13 : checkKnotsFastRange 16 5638 = true := by decide +kernel
private theorem kh_f10_c14 : checkKnotsFastRange 16 5654 = true := by decide +kernel
private theorem kh_f10_c15 : checkKnotsFastRange 16 5670 = true := by decide +kernel
private theorem kh_f10_c16 : checkKnotsFastRange 16 5686 = true := by decide +kernel
private theorem kh_f10_c17 : checkKnotsFastRange 16 5702 = true := by decide +kernel
private theorem kh_f10_c18 : checkKnotsFastRange 16 5718 = true := by decide +kernel
private theorem kh_f10_c19 : checkKnotsFastRange 16 5734 = true := by decide +kernel
private theorem kh_f10_c20 : checkKnotsFastRange 16 5750 = true := by decide +kernel
private theorem kh_f10_c21 : checkKnotsFastRange 16 5766 = true := by decide +kernel
private theorem kh_f10_c22 : checkKnotsFastRange 16 5782 = true := by decide +kernel
private theorem kh_f10_c23 : checkKnotsFastRange 16 5798 = true := by decide +kernel
private theorem kh_f10_c24 : checkKnotsFastRange 16 5814 = true := by decide +kernel
private theorem kh_f10_c25 : checkKnotsFastRange 16 5830 = true := by decide +kernel
private theorem kh_f10_c26 : checkKnotsFastRange 16 5846 = true := by decide +kernel
private theorem kh_f10_c27 : checkKnotsFastRange 16 5862 = true := by decide +kernel
private theorem kh_f10_c28 : checkKnotsFastRange 16 5878 = true := by decide +kernel
private theorem kh_f10_c29 : checkKnotsFastRange 16 5894 = true := by decide +kernel
private theorem kh_f10_c30 : checkKnotsFastRange 16 5910 = true := by decide +kernel
private theorem kh_f10_c31 : checkKnotsFastRange 16 5926 = true := by decide +kernel
private theorem kh_f10_c32 : checkKnotsFastRange 16 5942 = true := by decide +kernel
private theorem kh_f10_c33 : checkKnotsFastRange 15 5958 = true := by decide +kernel
private theorem kh_f10 : checkKnotsFastRange 543 5430 = true :=
  (checkKnotsFastRange_append 272 271 5430 (checkKnotsFastRange_append 128 144 5430 (checkKnotsFastRange_append 64 64 5430 (checkKnotsFastRange_append 32 32 5430 (checkKnotsFastRange_append 16 16 5430 kh_f10_c00 kh_f10_c01) (checkKnotsFastRange_append 16 16 5462 kh_f10_c02 kh_f10_c03)) (checkKnotsFastRange_append 32 32 5494 (checkKnotsFastRange_append 16 16 5494 kh_f10_c04 kh_f10_c05) (checkKnotsFastRange_append 16 16 5526 kh_f10_c06 kh_f10_c07))) (checkKnotsFastRange_append 64 80 5558 (checkKnotsFastRange_append 32 32 5558 (checkKnotsFastRange_append 16 16 5558 kh_f10_c08 kh_f10_c09) (checkKnotsFastRange_append 16 16 5590 kh_f10_c10 kh_f10_c11)) (checkKnotsFastRange_append 32 48 5622 (checkKnotsFastRange_append 16 16 5622 kh_f10_c12 kh_f10_c13) (checkKnotsFastRange_append 16 32 5654 kh_f10_c14 (checkKnotsFastRange_append 16 16 5670 kh_f10_c15 kh_f10_c16))))) (checkKnotsFastRange_append 128 143 5702 (checkKnotsFastRange_append 64 64 5702 (checkKnotsFastRange_append 32 32 5702 (checkKnotsFastRange_append 16 16 5702 kh_f10_c17 kh_f10_c18) (checkKnotsFastRange_append 16 16 5734 kh_f10_c19 kh_f10_c20)) (checkKnotsFastRange_append 32 32 5766 (checkKnotsFastRange_append 16 16 5766 kh_f10_c21 kh_f10_c22) (checkKnotsFastRange_append 16 16 5798 kh_f10_c23 kh_f10_c24))) (checkKnotsFastRange_append 64 79 5830 (checkKnotsFastRange_append 32 32 5830 (checkKnotsFastRange_append 16 16 5830 kh_f10_c25 kh_f10_c26) (checkKnotsFastRange_append 16 16 5862 kh_f10_c27 kh_f10_c28)) (checkKnotsFastRange_append 32 47 5894 (checkKnotsFastRange_append 16 16 5894 kh_f10_c29 kh_f10_c30) (checkKnotsFastRange_append 16 31 5926 kh_f10_c31 (checkKnotsFastRange_append 16 15 5942 kh_f10_c32 kh_f10_c33))))))
private theorem kh_f11_c00 : checkKnotsFastRange 16 5973 = true := by decide +kernel
private theorem kh_f11_c01 : checkKnotsFastRange 16 5989 = true := by decide +kernel
private theorem kh_f11_c02 : checkKnotsFastRange 16 6005 = true := by decide +kernel
private theorem kh_f11_c03 : checkKnotsFastRange 16 6021 = true := by decide +kernel
private theorem kh_f11_c04 : checkKnotsFastRange 16 6037 = true := by decide +kernel
private theorem kh_f11_c05 : checkKnotsFastRange 16 6053 = true := by decide +kernel
private theorem kh_f11_c06 : checkKnotsFastRange 16 6069 = true := by decide +kernel
private theorem kh_f11_c07 : checkKnotsFastRange 16 6085 = true := by decide +kernel
private theorem kh_f11_c08 : checkKnotsFastRange 16 6101 = true := by decide +kernel
private theorem kh_f11_c09 : checkKnotsFastRange 16 6117 = true := by decide +kernel
private theorem kh_f11_c10 : checkKnotsFastRange 16 6133 = true := by decide +kernel
private theorem kh_f11_c11 : checkKnotsFastRange 16 6149 = true := by decide +kernel
private theorem kh_f11_c12 : checkKnotsFastRange 16 6165 = true := by decide +kernel
private theorem kh_f11_c13 : checkKnotsFastRange 16 6181 = true := by decide +kernel
private theorem kh_f11_c14 : checkKnotsFastRange 16 6197 = true := by decide +kernel
private theorem kh_f11_c15 : checkKnotsFastRange 16 6213 = true := by decide +kernel
private theorem kh_f11_c16 : checkKnotsFastRange 16 6229 = true := by decide +kernel
private theorem kh_f11_c17 : checkKnotsFastRange 16 6245 = true := by decide +kernel
private theorem kh_f11_c18 : checkKnotsFastRange 16 6261 = true := by decide +kernel
private theorem kh_f11_c19 : checkKnotsFastRange 16 6277 = true := by decide +kernel
private theorem kh_f11_c20 : checkKnotsFastRange 16 6293 = true := by decide +kernel
private theorem kh_f11_c21 : checkKnotsFastRange 16 6309 = true := by decide +kernel
private theorem kh_f11_c22 : checkKnotsFastRange 16 6325 = true := by decide +kernel
private theorem kh_f11_c23 : checkKnotsFastRange 16 6341 = true := by decide +kernel
private theorem kh_f11_c24 : checkKnotsFastRange 16 6357 = true := by decide +kernel
private theorem kh_f11_c25 : checkKnotsFastRange 16 6373 = true := by decide +kernel
private theorem kh_f11_c26 : checkKnotsFastRange 16 6389 = true := by decide +kernel
private theorem kh_f11_c27 : checkKnotsFastRange 16 6405 = true := by decide +kernel
private theorem kh_f11_c28 : checkKnotsFastRange 16 6421 = true := by decide +kernel
private theorem kh_f11_c29 : checkKnotsFastRange 16 6437 = true := by decide +kernel
private theorem kh_f11_c30 : checkKnotsFastRange 16 6453 = true := by decide +kernel
private theorem kh_f11_c31 : checkKnotsFastRange 16 6469 = true := by decide +kernel
private theorem kh_f11_c32 : checkKnotsFastRange 16 6485 = true := by decide +kernel
private theorem kh_f11_c33 : checkKnotsFastRange 15 6501 = true := by decide +kernel
private theorem kh_f11 : checkKnotsFastRange 543 5973 = true :=
  (checkKnotsFastRange_append 272 271 5973 (checkKnotsFastRange_append 128 144 5973 (checkKnotsFastRange_append 64 64 5973 (checkKnotsFastRange_append 32 32 5973 (checkKnotsFastRange_append 16 16 5973 kh_f11_c00 kh_f11_c01) (checkKnotsFastRange_append 16 16 6005 kh_f11_c02 kh_f11_c03)) (checkKnotsFastRange_append 32 32 6037 (checkKnotsFastRange_append 16 16 6037 kh_f11_c04 kh_f11_c05) (checkKnotsFastRange_append 16 16 6069 kh_f11_c06 kh_f11_c07))) (checkKnotsFastRange_append 64 80 6101 (checkKnotsFastRange_append 32 32 6101 (checkKnotsFastRange_append 16 16 6101 kh_f11_c08 kh_f11_c09) (checkKnotsFastRange_append 16 16 6133 kh_f11_c10 kh_f11_c11)) (checkKnotsFastRange_append 32 48 6165 (checkKnotsFastRange_append 16 16 6165 kh_f11_c12 kh_f11_c13) (checkKnotsFastRange_append 16 32 6197 kh_f11_c14 (checkKnotsFastRange_append 16 16 6213 kh_f11_c15 kh_f11_c16))))) (checkKnotsFastRange_append 128 143 6245 (checkKnotsFastRange_append 64 64 6245 (checkKnotsFastRange_append 32 32 6245 (checkKnotsFastRange_append 16 16 6245 kh_f11_c17 kh_f11_c18) (checkKnotsFastRange_append 16 16 6277 kh_f11_c19 kh_f11_c20)) (checkKnotsFastRange_append 32 32 6309 (checkKnotsFastRange_append 16 16 6309 kh_f11_c21 kh_f11_c22) (checkKnotsFastRange_append 16 16 6341 kh_f11_c23 kh_f11_c24))) (checkKnotsFastRange_append 64 79 6373 (checkKnotsFastRange_append 32 32 6373 (checkKnotsFastRange_append 16 16 6373 kh_f11_c25 kh_f11_c26) (checkKnotsFastRange_append 16 16 6405 kh_f11_c27 kh_f11_c28)) (checkKnotsFastRange_append 32 47 6437 (checkKnotsFastRange_append 16 16 6437 kh_f11_c29 kh_f11_c30) (checkKnotsFastRange_append 16 31 6469 kh_f11_c31 (checkKnotsFastRange_append 16 15 6485 kh_f11_c32 kh_f11_c33))))))
private theorem kh_f12_c00 : checkKnotsFastRange 16 6516 = true := by decide +kernel
private theorem kh_f12_c01 : checkKnotsFastRange 16 6532 = true := by decide +kernel
private theorem kh_f12_c02 : checkKnotsFastRange 16 6548 = true := by decide +kernel
private theorem kh_f12_c03 : checkKnotsFastRange 16 6564 = true := by decide +kernel
private theorem kh_f12_c04 : checkKnotsFastRange 16 6580 = true := by decide +kernel
private theorem kh_f12_c05 : checkKnotsFastRange 16 6596 = true := by decide +kernel
private theorem kh_f12_c06 : checkKnotsFastRange 16 6612 = true := by decide +kernel
private theorem kh_f12_c07 : checkKnotsFastRange 16 6628 = true := by decide +kernel
private theorem kh_f12_c08 : checkKnotsFastRange 16 6644 = true := by decide +kernel
private theorem kh_f12_c09 : checkKnotsFastRange 16 6660 = true := by decide +kernel
private theorem kh_f12_c10 : checkKnotsFastRange 16 6676 = true := by decide +kernel
private theorem kh_f12_c11 : checkKnotsFastRange 16 6692 = true := by decide +kernel
private theorem kh_f12_c12 : checkKnotsFastRange 16 6708 = true := by decide +kernel
private theorem kh_f12_c13 : checkKnotsFastRange 16 6724 = true := by decide +kernel
private theorem kh_f12_c14 : checkKnotsFastRange 16 6740 = true := by decide +kernel
private theorem kh_f12_c15 : checkKnotsFastRange 16 6756 = true := by decide +kernel
private theorem kh_f12_c16 : checkKnotsFastRange 16 6772 = true := by decide +kernel
private theorem kh_f12_c17 : checkKnotsFastRange 16 6788 = true := by decide +kernel
private theorem kh_f12_c18 : checkKnotsFastRange 16 6804 = true := by decide +kernel
private theorem kh_f12_c19 : checkKnotsFastRange 16 6820 = true := by decide +kernel
private theorem kh_f12_c20 : checkKnotsFastRange 16 6836 = true := by decide +kernel
private theorem kh_f12_c21 : checkKnotsFastRange 16 6852 = true := by decide +kernel
private theorem kh_f12_c22 : checkKnotsFastRange 16 6868 = true := by decide +kernel
private theorem kh_f12_c23 : checkKnotsFastRange 16 6884 = true := by decide +kernel
private theorem kh_f12_c24 : checkKnotsFastRange 16 6900 = true := by decide +kernel
private theorem kh_f12_c25 : checkKnotsFastRange 16 6916 = true := by decide +kernel
private theorem kh_f12_c26 : checkKnotsFastRange 16 6932 = true := by decide +kernel
private theorem kh_f12_c27 : checkKnotsFastRange 16 6948 = true := by decide +kernel
private theorem kh_f12_c28 : checkKnotsFastRange 16 6964 = true := by decide +kernel
private theorem kh_f12_c29 : checkKnotsFastRange 16 6980 = true := by decide +kernel
private theorem kh_f12_c30 : checkKnotsFastRange 16 6996 = true := by decide +kernel
private theorem kh_f12_c31 : checkKnotsFastRange 16 7012 = true := by decide +kernel
private theorem kh_f12_c32 : checkKnotsFastRange 16 7028 = true := by decide +kernel
private theorem kh_f12_c33 : checkKnotsFastRange 15 7044 = true := by decide +kernel
private theorem kh_f12 : checkKnotsFastRange 543 6516 = true :=
  (checkKnotsFastRange_append 272 271 6516 (checkKnotsFastRange_append 128 144 6516 (checkKnotsFastRange_append 64 64 6516 (checkKnotsFastRange_append 32 32 6516 (checkKnotsFastRange_append 16 16 6516 kh_f12_c00 kh_f12_c01) (checkKnotsFastRange_append 16 16 6548 kh_f12_c02 kh_f12_c03)) (checkKnotsFastRange_append 32 32 6580 (checkKnotsFastRange_append 16 16 6580 kh_f12_c04 kh_f12_c05) (checkKnotsFastRange_append 16 16 6612 kh_f12_c06 kh_f12_c07))) (checkKnotsFastRange_append 64 80 6644 (checkKnotsFastRange_append 32 32 6644 (checkKnotsFastRange_append 16 16 6644 kh_f12_c08 kh_f12_c09) (checkKnotsFastRange_append 16 16 6676 kh_f12_c10 kh_f12_c11)) (checkKnotsFastRange_append 32 48 6708 (checkKnotsFastRange_append 16 16 6708 kh_f12_c12 kh_f12_c13) (checkKnotsFastRange_append 16 32 6740 kh_f12_c14 (checkKnotsFastRange_append 16 16 6756 kh_f12_c15 kh_f12_c16))))) (checkKnotsFastRange_append 128 143 6788 (checkKnotsFastRange_append 64 64 6788 (checkKnotsFastRange_append 32 32 6788 (checkKnotsFastRange_append 16 16 6788 kh_f12_c17 kh_f12_c18) (checkKnotsFastRange_append 16 16 6820 kh_f12_c19 kh_f12_c20)) (checkKnotsFastRange_append 32 32 6852 (checkKnotsFastRange_append 16 16 6852 kh_f12_c21 kh_f12_c22) (checkKnotsFastRange_append 16 16 6884 kh_f12_c23 kh_f12_c24))) (checkKnotsFastRange_append 64 79 6916 (checkKnotsFastRange_append 32 32 6916 (checkKnotsFastRange_append 16 16 6916 kh_f12_c25 kh_f12_c26) (checkKnotsFastRange_append 16 16 6948 kh_f12_c27 kh_f12_c28)) (checkKnotsFastRange_append 32 47 6980 (checkKnotsFastRange_append 16 16 6980 kh_f12_c29 kh_f12_c30) (checkKnotsFastRange_append 16 31 7012 kh_f12_c31 (checkKnotsFastRange_append 16 15 7028 kh_f12_c32 kh_f12_c33))))))
private theorem kh_f13_c00 : checkKnotsFastRange 16 7059 = true := by decide +kernel
private theorem kh_f13_c01 : checkKnotsFastRange 16 7075 = true := by decide +kernel
private theorem kh_f13_c02 : checkKnotsFastRange 16 7091 = true := by decide +kernel
private theorem kh_f13_c03 : checkKnotsFastRange 16 7107 = true := by decide +kernel
private theorem kh_f13_c04 : checkKnotsFastRange 16 7123 = true := by decide +kernel
private theorem kh_f13_c05 : checkKnotsFastRange 16 7139 = true := by decide +kernel
private theorem kh_f13_c06 : checkKnotsFastRange 16 7155 = true := by decide +kernel
private theorem kh_f13_c07 : checkKnotsFastRange 16 7171 = true := by decide +kernel
private theorem kh_f13_c08 : checkKnotsFastRange 16 7187 = true := by decide +kernel
private theorem kh_f13_c09 : checkKnotsFastRange 16 7203 = true := by decide +kernel
private theorem kh_f13_c10 : checkKnotsFastRange 16 7219 = true := by decide +kernel
private theorem kh_f13_c11 : checkKnotsFastRange 16 7235 = true := by decide +kernel
private theorem kh_f13_c12 : checkKnotsFastRange 16 7251 = true := by decide +kernel
private theorem kh_f13_c13 : checkKnotsFastRange 16 7267 = true := by decide +kernel
private theorem kh_f13_c14 : checkKnotsFastRange 16 7283 = true := by decide +kernel
private theorem kh_f13_c15 : checkKnotsFastRange 16 7299 = true := by decide +kernel
private theorem kh_f13_c16 : checkKnotsFastRange 16 7315 = true := by decide +kernel
private theorem kh_f13_c17 : checkKnotsFastRange 16 7331 = true := by decide +kernel
private theorem kh_f13_c18 : checkKnotsFastRange 16 7347 = true := by decide +kernel
private theorem kh_f13_c19 : checkKnotsFastRange 16 7363 = true := by decide +kernel
private theorem kh_f13_c20 : checkKnotsFastRange 16 7379 = true := by decide +kernel
private theorem kh_f13_c21 : checkKnotsFastRange 16 7395 = true := by decide +kernel
private theorem kh_f13_c22 : checkKnotsFastRange 16 7411 = true := by decide +kernel
private theorem kh_f13_c23 : checkKnotsFastRange 16 7427 = true := by decide +kernel
private theorem kh_f13_c24 : checkKnotsFastRange 16 7443 = true := by decide +kernel
private theorem kh_f13_c25 : checkKnotsFastRange 16 7459 = true := by decide +kernel
private theorem kh_f13_c26 : checkKnotsFastRange 16 7475 = true := by decide +kernel
private theorem kh_f13_c27 : checkKnotsFastRange 16 7491 = true := by decide +kernel
private theorem kh_f13_c28 : checkKnotsFastRange 16 7507 = true := by decide +kernel
private theorem kh_f13_c29 : checkKnotsFastRange 16 7523 = true := by decide +kernel
private theorem kh_f13_c30 : checkKnotsFastRange 16 7539 = true := by decide +kernel
private theorem kh_f13_c31 : checkKnotsFastRange 16 7555 = true := by decide +kernel
private theorem kh_f13_c32 : checkKnotsFastRange 16 7571 = true := by decide +kernel
private theorem kh_f13_c33 : checkKnotsFastRange 15 7587 = true := by decide +kernel
private theorem kh_f13 : checkKnotsFastRange 543 7059 = true :=
  (checkKnotsFastRange_append 272 271 7059 (checkKnotsFastRange_append 128 144 7059 (checkKnotsFastRange_append 64 64 7059 (checkKnotsFastRange_append 32 32 7059 (checkKnotsFastRange_append 16 16 7059 kh_f13_c00 kh_f13_c01) (checkKnotsFastRange_append 16 16 7091 kh_f13_c02 kh_f13_c03)) (checkKnotsFastRange_append 32 32 7123 (checkKnotsFastRange_append 16 16 7123 kh_f13_c04 kh_f13_c05) (checkKnotsFastRange_append 16 16 7155 kh_f13_c06 kh_f13_c07))) (checkKnotsFastRange_append 64 80 7187 (checkKnotsFastRange_append 32 32 7187 (checkKnotsFastRange_append 16 16 7187 kh_f13_c08 kh_f13_c09) (checkKnotsFastRange_append 16 16 7219 kh_f13_c10 kh_f13_c11)) (checkKnotsFastRange_append 32 48 7251 (checkKnotsFastRange_append 16 16 7251 kh_f13_c12 kh_f13_c13) (checkKnotsFastRange_append 16 32 7283 kh_f13_c14 (checkKnotsFastRange_append 16 16 7299 kh_f13_c15 kh_f13_c16))))) (checkKnotsFastRange_append 128 143 7331 (checkKnotsFastRange_append 64 64 7331 (checkKnotsFastRange_append 32 32 7331 (checkKnotsFastRange_append 16 16 7331 kh_f13_c17 kh_f13_c18) (checkKnotsFastRange_append 16 16 7363 kh_f13_c19 kh_f13_c20)) (checkKnotsFastRange_append 32 32 7395 (checkKnotsFastRange_append 16 16 7395 kh_f13_c21 kh_f13_c22) (checkKnotsFastRange_append 16 16 7427 kh_f13_c23 kh_f13_c24))) (checkKnotsFastRange_append 64 79 7459 (checkKnotsFastRange_append 32 32 7459 (checkKnotsFastRange_append 16 16 7459 kh_f13_c25 kh_f13_c26) (checkKnotsFastRange_append 16 16 7491 kh_f13_c27 kh_f13_c28)) (checkKnotsFastRange_append 32 47 7523 (checkKnotsFastRange_append 16 16 7523 kh_f13_c29 kh_f13_c30) (checkKnotsFastRange_append 16 31 7555 kh_f13_c31 (checkKnotsFastRange_append 16 15 7571 kh_f13_c32 kh_f13_c33))))))
private theorem kh_f14_c00 : checkKnotsFastRange 16 7602 = true := by decide +kernel
private theorem kh_f14_c01 : checkKnotsFastRange 16 7618 = true := by decide +kernel
private theorem kh_f14_c02 : checkKnotsFastRange 16 7634 = true := by decide +kernel
private theorem kh_f14_c03 : checkKnotsFastRange 16 7650 = true := by decide +kernel
private theorem kh_f14_c04 : checkKnotsFastRange 16 7666 = true := by decide +kernel
private theorem kh_f14_c05 : checkKnotsFastRange 16 7682 = true := by decide +kernel
private theorem kh_f14_c06 : checkKnotsFastRange 16 7698 = true := by decide +kernel
private theorem kh_f14_c07 : checkKnotsFastRange 16 7714 = true := by decide +kernel
private theorem kh_f14_c08 : checkKnotsFastRange 16 7730 = true := by decide +kernel
private theorem kh_f14_c09 : checkKnotsFastRange 16 7746 = true := by decide +kernel
private theorem kh_f14_c10 : checkKnotsFastRange 16 7762 = true := by decide +kernel
private theorem kh_f14_c11 : checkKnotsFastRange 16 7778 = true := by decide +kernel
private theorem kh_f14_c12 : checkKnotsFastRange 16 7794 = true := by decide +kernel
private theorem kh_f14_c13 : checkKnotsFastRange 16 7810 = true := by decide +kernel
private theorem kh_f14_c14 : checkKnotsFastRange 16 7826 = true := by decide +kernel
private theorem kh_f14_c15 : checkKnotsFastRange 16 7842 = true := by decide +kernel
private theorem kh_f14_c16 : checkKnotsFastRange 16 7858 = true := by decide +kernel
private theorem kh_f14_c17 : checkKnotsFastRange 16 7874 = true := by decide +kernel
private theorem kh_f14_c18 : checkKnotsFastRange 16 7890 = true := by decide +kernel
private theorem kh_f14_c19 : checkKnotsFastRange 16 7906 = true := by decide +kernel
private theorem kh_f14_c20 : checkKnotsFastRange 16 7922 = true := by decide +kernel
private theorem kh_f14_c21 : checkKnotsFastRange 16 7938 = true := by decide +kernel
private theorem kh_f14_c22 : checkKnotsFastRange 16 7954 = true := by decide +kernel
private theorem kh_f14_c23 : checkKnotsFastRange 16 7970 = true := by decide +kernel
private theorem kh_f14_c24 : checkKnotsFastRange 16 7986 = true := by decide +kernel
private theorem kh_f14_c25 : checkKnotsFastRange 16 8002 = true := by decide +kernel
private theorem kh_f14_c26 : checkKnotsFastRange 16 8018 = true := by decide +kernel
private theorem kh_f14_c27 : checkKnotsFastRange 16 8034 = true := by decide +kernel
private theorem kh_f14_c28 : checkKnotsFastRange 16 8050 = true := by decide +kernel
private theorem kh_f14_c29 : checkKnotsFastRange 16 8066 = true := by decide +kernel
private theorem kh_f14_c30 : checkKnotsFastRange 16 8082 = true := by decide +kernel
private theorem kh_f14_c31 : checkKnotsFastRange 16 8098 = true := by decide +kernel
private theorem kh_f14_c32 : checkKnotsFastRange 16 8114 = true := by decide +kernel
private theorem kh_f14_c33 : checkKnotsFastRange 15 8130 = true := by decide +kernel
private theorem kh_f14 : checkKnotsFastRange 543 7602 = true :=
  (checkKnotsFastRange_append 272 271 7602 (checkKnotsFastRange_append 128 144 7602 (checkKnotsFastRange_append 64 64 7602 (checkKnotsFastRange_append 32 32 7602 (checkKnotsFastRange_append 16 16 7602 kh_f14_c00 kh_f14_c01) (checkKnotsFastRange_append 16 16 7634 kh_f14_c02 kh_f14_c03)) (checkKnotsFastRange_append 32 32 7666 (checkKnotsFastRange_append 16 16 7666 kh_f14_c04 kh_f14_c05) (checkKnotsFastRange_append 16 16 7698 kh_f14_c06 kh_f14_c07))) (checkKnotsFastRange_append 64 80 7730 (checkKnotsFastRange_append 32 32 7730 (checkKnotsFastRange_append 16 16 7730 kh_f14_c08 kh_f14_c09) (checkKnotsFastRange_append 16 16 7762 kh_f14_c10 kh_f14_c11)) (checkKnotsFastRange_append 32 48 7794 (checkKnotsFastRange_append 16 16 7794 kh_f14_c12 kh_f14_c13) (checkKnotsFastRange_append 16 32 7826 kh_f14_c14 (checkKnotsFastRange_append 16 16 7842 kh_f14_c15 kh_f14_c16))))) (checkKnotsFastRange_append 128 143 7874 (checkKnotsFastRange_append 64 64 7874 (checkKnotsFastRange_append 32 32 7874 (checkKnotsFastRange_append 16 16 7874 kh_f14_c17 kh_f14_c18) (checkKnotsFastRange_append 16 16 7906 kh_f14_c19 kh_f14_c20)) (checkKnotsFastRange_append 32 32 7938 (checkKnotsFastRange_append 16 16 7938 kh_f14_c21 kh_f14_c22) (checkKnotsFastRange_append 16 16 7970 kh_f14_c23 kh_f14_c24))) (checkKnotsFastRange_append 64 79 8002 (checkKnotsFastRange_append 32 32 8002 (checkKnotsFastRange_append 16 16 8002 kh_f14_c25 kh_f14_c26) (checkKnotsFastRange_append 16 16 8034 kh_f14_c27 kh_f14_c28)) (checkKnotsFastRange_append 32 47 8066 (checkKnotsFastRange_append 16 16 8066 kh_f14_c29 kh_f14_c30) (checkKnotsFastRange_append 16 31 8098 kh_f14_c31 (checkKnotsFastRange_append 16 15 8114 kh_f14_c32 kh_f14_c33))))))
private theorem kh_f15_c00 : checkKnotsFastRange 16 8145 = true := by decide +kernel
private theorem kh_f15_c01 : checkKnotsFastRange 16 8161 = true := by decide +kernel
private theorem kh_f15_c02 : checkKnotsFastRange 16 8177 = true := by decide +kernel
private theorem kh_f15_c03 : checkKnotsFastRange 16 8193 = true := by decide +kernel
private theorem kh_f15_c04 : checkKnotsFastRange 16 8209 = true := by decide +kernel
private theorem kh_f15_c05 : checkKnotsFastRange 16 8225 = true := by decide +kernel
private theorem kh_f15_c06 : checkKnotsFastRange 16 8241 = true := by decide +kernel
private theorem kh_f15_c07 : checkKnotsFastRange 16 8257 = true := by decide +kernel
private theorem kh_f15_c08 : checkKnotsFastRange 16 8273 = true := by decide +kernel
private theorem kh_f15_c09 : checkKnotsFastRange 16 8289 = true := by decide +kernel
private theorem kh_f15_c10 : checkKnotsFastRange 16 8305 = true := by decide +kernel
private theorem kh_f15_c11 : checkKnotsFastRange 16 8321 = true := by decide +kernel
private theorem kh_f15_c12 : checkKnotsFastRange 16 8337 = true := by decide +kernel
private theorem kh_f15_c13 : checkKnotsFastRange 16 8353 = true := by decide +kernel
private theorem kh_f15_c14 : checkKnotsFastRange 16 8369 = true := by decide +kernel
private theorem kh_f15_c15 : checkKnotsFastRange 16 8385 = true := by decide +kernel
private theorem kh_f15_c16 : checkKnotsFastRange 16 8401 = true := by decide +kernel
private theorem kh_f15_c17 : checkKnotsFastRange 16 8417 = true := by decide +kernel
private theorem kh_f15_c18 : checkKnotsFastRange 16 8433 = true := by decide +kernel
private theorem kh_f15_c19 : checkKnotsFastRange 16 8449 = true := by decide +kernel
private theorem kh_f15_c20 : checkKnotsFastRange 16 8465 = true := by decide +kernel
private theorem kh_f15_c21 : checkKnotsFastRange 16 8481 = true := by decide +kernel
private theorem kh_f15_c22 : checkKnotsFastRange 16 8497 = true := by decide +kernel
private theorem kh_f15_c23 : checkKnotsFastRange 16 8513 = true := by decide +kernel
private theorem kh_f15_c24 : checkKnotsFastRange 16 8529 = true := by decide +kernel
private theorem kh_f15_c25 : checkKnotsFastRange 16 8545 = true := by decide +kernel
private theorem kh_f15_c26 : checkKnotsFastRange 16 8561 = true := by decide +kernel
private theorem kh_f15_c27 : checkKnotsFastRange 16 8577 = true := by decide +kernel
private theorem kh_f15_c28 : checkKnotsFastRange 16 8593 = true := by decide +kernel
private theorem kh_f15_c29 : checkKnotsFastRange 16 8609 = true := by decide +kernel
private theorem kh_f15_c30 : checkKnotsFastRange 16 8625 = true := by decide +kernel
private theorem kh_f15_c31 : checkKnotsFastRange 16 8641 = true := by decide +kernel
private theorem kh_f15_c32 : checkKnotsFastRange 16 8657 = true := by decide +kernel
private theorem kh_f15_c33 : checkKnotsFastRange 7 8673 = true := by decide +kernel
private theorem kh_f15 : checkKnotsFastRange 535 8145 = true :=
  (checkKnotsFastRange_append 272 263 8145 (checkKnotsFastRange_append 128 144 8145 (checkKnotsFastRange_append 64 64 8145 (checkKnotsFastRange_append 32 32 8145 (checkKnotsFastRange_append 16 16 8145 kh_f15_c00 kh_f15_c01) (checkKnotsFastRange_append 16 16 8177 kh_f15_c02 kh_f15_c03)) (checkKnotsFastRange_append 32 32 8209 (checkKnotsFastRange_append 16 16 8209 kh_f15_c04 kh_f15_c05) (checkKnotsFastRange_append 16 16 8241 kh_f15_c06 kh_f15_c07))) (checkKnotsFastRange_append 64 80 8273 (checkKnotsFastRange_append 32 32 8273 (checkKnotsFastRange_append 16 16 8273 kh_f15_c08 kh_f15_c09) (checkKnotsFastRange_append 16 16 8305 kh_f15_c10 kh_f15_c11)) (checkKnotsFastRange_append 32 48 8337 (checkKnotsFastRange_append 16 16 8337 kh_f15_c12 kh_f15_c13) (checkKnotsFastRange_append 16 32 8369 kh_f15_c14 (checkKnotsFastRange_append 16 16 8385 kh_f15_c15 kh_f15_c16))))) (checkKnotsFastRange_append 128 135 8417 (checkKnotsFastRange_append 64 64 8417 (checkKnotsFastRange_append 32 32 8417 (checkKnotsFastRange_append 16 16 8417 kh_f15_c17 kh_f15_c18) (checkKnotsFastRange_append 16 16 8449 kh_f15_c19 kh_f15_c20)) (checkKnotsFastRange_append 32 32 8481 (checkKnotsFastRange_append 16 16 8481 kh_f15_c21 kh_f15_c22) (checkKnotsFastRange_append 16 16 8513 kh_f15_c23 kh_f15_c24))) (checkKnotsFastRange_append 64 71 8545 (checkKnotsFastRange_append 32 32 8545 (checkKnotsFastRange_append 16 16 8545 kh_f15_c25 kh_f15_c26) (checkKnotsFastRange_append 16 16 8577 kh_f15_c27 kh_f15_c28)) (checkKnotsFastRange_append 32 39 8609 (checkKnotsFastRange_append 16 16 8609 kh_f15_c29 kh_f15_c30) (checkKnotsFastRange_append 16 23 8641 kh_f15_c31 (checkKnotsFastRange_append 16 7 8657 kh_f15_c32 kh_f15_c33))))))

theorem knotsFast_ok : checkKnotsFastRange (N_SEGS + 1) 0 = true := by
  have h := checkKnotsFastRange_append 543 535 7602 kh_f14 kh_f15
  have h := checkKnotsFastRange_append 543 1078 7059 kh_f13 h
  have h := checkKnotsFastRange_append 543 1621 6516 kh_f12 h
  have h := checkKnotsFastRange_append 543 2164 5973 kh_f11 h
  have h := checkKnotsFastRange_append 543 2707 5430 kh_f10 h
  have h := checkKnotsFastRange_append 543 3250 4887 kh_f09 h
  have h := checkKnotsFastRange_append 543 3793 4344 kh_f08 h
  have h := checkKnotsFastRange_append 543 4336 3801 kh_f07 h
  have h := checkKnotsFastRange_append 543 4879 3258 kh_f06 h
  have h := checkKnotsFastRange_append 543 5422 2715 kh_f05 h
  have h := checkKnotsFastRange_append 543 5965 2172 kh_f04 h
  have h := checkKnotsFastRange_append 543 6508 1629 kh_f03 h
  have h := checkKnotsFastRange_append 543 7051 1086 kh_f02 h
  have h := checkKnotsFastRange_append 543 7594 543 kh_f01 h
  exact checkKnotsFastRange_append 543 8137 0 kh_f00 h

private theorem sl_f00_c00 : checkSlopesFastRange 16 0 = true := by decide +kernel
private theorem sl_f00_c01 : checkSlopesFastRange 16 16 = true := by decide +kernel
private theorem sl_f00_c02 : checkSlopesFastRange 16 32 = true := by decide +kernel
private theorem sl_f00_c03 : checkSlopesFastRange 16 48 = true := by decide +kernel
private theorem sl_f00_c04 : checkSlopesFastRange 16 64 = true := by decide +kernel
private theorem sl_f00_c05 : checkSlopesFastRange 16 80 = true := by decide +kernel
private theorem sl_f00_c06 : checkSlopesFastRange 16 96 = true := by decide +kernel
private theorem sl_f00_c07 : checkSlopesFastRange 16 112 = true := by decide +kernel
private theorem sl_f00_c08 : checkSlopesFastRange 16 128 = true := by decide +kernel
private theorem sl_f00_c09 : checkSlopesFastRange 16 144 = true := by decide +kernel
private theorem sl_f00_c10 : checkSlopesFastRange 16 160 = true := by decide +kernel
private theorem sl_f00_c11 : checkSlopesFastRange 16 176 = true := by decide +kernel
private theorem sl_f00_c12 : checkSlopesFastRange 16 192 = true := by decide +kernel
private theorem sl_f00_c13 : checkSlopesFastRange 16 208 = true := by decide +kernel
private theorem sl_f00_c14 : checkSlopesFastRange 16 224 = true := by decide +kernel
private theorem sl_f00_c15 : checkSlopesFastRange 16 240 = true := by decide +kernel
private theorem sl_f00_c16 : checkSlopesFastRange 16 256 = true := by decide +kernel
private theorem sl_f00_c17 : checkSlopesFastRange 16 272 = true := by decide +kernel
private theorem sl_f00_c18 : checkSlopesFastRange 16 288 = true := by decide +kernel
private theorem sl_f00_c19 : checkSlopesFastRange 16 304 = true := by decide +kernel
private theorem sl_f00_c20 : checkSlopesFastRange 16 320 = true := by decide +kernel
private theorem sl_f00_c21 : checkSlopesFastRange 16 336 = true := by decide +kernel
private theorem sl_f00_c22 : checkSlopesFastRange 16 352 = true := by decide +kernel
private theorem sl_f00_c23 : checkSlopesFastRange 16 368 = true := by decide +kernel
private theorem sl_f00_c24 : checkSlopesFastRange 16 384 = true := by decide +kernel
private theorem sl_f00_c25 : checkSlopesFastRange 16 400 = true := by decide +kernel
private theorem sl_f00_c26 : checkSlopesFastRange 16 416 = true := by decide +kernel
private theorem sl_f00_c27 : checkSlopesFastRange 16 432 = true := by decide +kernel
private theorem sl_f00_c28 : checkSlopesFastRange 16 448 = true := by decide +kernel
private theorem sl_f00_c29 : checkSlopesFastRange 16 464 = true := by decide +kernel
private theorem sl_f00_c30 : checkSlopesFastRange 16 480 = true := by decide +kernel
private theorem sl_f00_c31 : checkSlopesFastRange 16 496 = true := by decide +kernel
private theorem sl_f00_c32 : checkSlopesFastRange 16 512 = true := by decide +kernel
private theorem sl_f00_c33 : checkSlopesFastRange 15 528 = true := by decide +kernel
private theorem sl_f00 : checkSlopesFastRange 543 0 = true :=
  (checkSlopesFastRange_append 272 271 0 (checkSlopesFastRange_append 128 144 0 (checkSlopesFastRange_append 64 64 0 (checkSlopesFastRange_append 32 32 0 (checkSlopesFastRange_append 16 16 0 sl_f00_c00 sl_f00_c01) (checkSlopesFastRange_append 16 16 32 sl_f00_c02 sl_f00_c03)) (checkSlopesFastRange_append 32 32 64 (checkSlopesFastRange_append 16 16 64 sl_f00_c04 sl_f00_c05) (checkSlopesFastRange_append 16 16 96 sl_f00_c06 sl_f00_c07))) (checkSlopesFastRange_append 64 80 128 (checkSlopesFastRange_append 32 32 128 (checkSlopesFastRange_append 16 16 128 sl_f00_c08 sl_f00_c09) (checkSlopesFastRange_append 16 16 160 sl_f00_c10 sl_f00_c11)) (checkSlopesFastRange_append 32 48 192 (checkSlopesFastRange_append 16 16 192 sl_f00_c12 sl_f00_c13) (checkSlopesFastRange_append 16 32 224 sl_f00_c14 (checkSlopesFastRange_append 16 16 240 sl_f00_c15 sl_f00_c16))))) (checkSlopesFastRange_append 128 143 272 (checkSlopesFastRange_append 64 64 272 (checkSlopesFastRange_append 32 32 272 (checkSlopesFastRange_append 16 16 272 sl_f00_c17 sl_f00_c18) (checkSlopesFastRange_append 16 16 304 sl_f00_c19 sl_f00_c20)) (checkSlopesFastRange_append 32 32 336 (checkSlopesFastRange_append 16 16 336 sl_f00_c21 sl_f00_c22) (checkSlopesFastRange_append 16 16 368 sl_f00_c23 sl_f00_c24))) (checkSlopesFastRange_append 64 79 400 (checkSlopesFastRange_append 32 32 400 (checkSlopesFastRange_append 16 16 400 sl_f00_c25 sl_f00_c26) (checkSlopesFastRange_append 16 16 432 sl_f00_c27 sl_f00_c28)) (checkSlopesFastRange_append 32 47 464 (checkSlopesFastRange_append 16 16 464 sl_f00_c29 sl_f00_c30) (checkSlopesFastRange_append 16 31 496 sl_f00_c31 (checkSlopesFastRange_append 16 15 512 sl_f00_c32 sl_f00_c33))))))
private theorem sl_f01_c00 : checkSlopesFastRange 16 543 = true := by decide +kernel
private theorem sl_f01_c01 : checkSlopesFastRange 16 559 = true := by decide +kernel
private theorem sl_f01_c02 : checkSlopesFastRange 16 575 = true := by decide +kernel
private theorem sl_f01_c03 : checkSlopesFastRange 16 591 = true := by decide +kernel
private theorem sl_f01_c04 : checkSlopesFastRange 16 607 = true := by decide +kernel
private theorem sl_f01_c05 : checkSlopesFastRange 16 623 = true := by decide +kernel
private theorem sl_f01_c06 : checkSlopesFastRange 16 639 = true := by decide +kernel
private theorem sl_f01_c07 : checkSlopesFastRange 16 655 = true := by decide +kernel
private theorem sl_f01_c08 : checkSlopesFastRange 16 671 = true := by decide +kernel
private theorem sl_f01_c09 : checkSlopesFastRange 16 687 = true := by decide +kernel
private theorem sl_f01_c10 : checkSlopesFastRange 16 703 = true := by decide +kernel
private theorem sl_f01_c11 : checkSlopesFastRange 16 719 = true := by decide +kernel
private theorem sl_f01_c12 : checkSlopesFastRange 16 735 = true := by decide +kernel
private theorem sl_f01_c13 : checkSlopesFastRange 16 751 = true := by decide +kernel
private theorem sl_f01_c14 : checkSlopesFastRange 16 767 = true := by decide +kernel
private theorem sl_f01_c15 : checkSlopesFastRange 16 783 = true := by decide +kernel
private theorem sl_f01_c16 : checkSlopesFastRange 16 799 = true := by decide +kernel
private theorem sl_f01_c17 : checkSlopesFastRange 16 815 = true := by decide +kernel
private theorem sl_f01_c18 : checkSlopesFastRange 16 831 = true := by decide +kernel
private theorem sl_f01_c19 : checkSlopesFastRange 16 847 = true := by decide +kernel
private theorem sl_f01_c20 : checkSlopesFastRange 16 863 = true := by decide +kernel
private theorem sl_f01_c21 : checkSlopesFastRange 16 879 = true := by decide +kernel
private theorem sl_f01_c22 : checkSlopesFastRange 16 895 = true := by decide +kernel
private theorem sl_f01_c23 : checkSlopesFastRange 16 911 = true := by decide +kernel
private theorem sl_f01_c24 : checkSlopesFastRange 16 927 = true := by decide +kernel
private theorem sl_f01_c25 : checkSlopesFastRange 16 943 = true := by decide +kernel
private theorem sl_f01_c26 : checkSlopesFastRange 16 959 = true := by decide +kernel
private theorem sl_f01_c27 : checkSlopesFastRange 16 975 = true := by decide +kernel
private theorem sl_f01_c28 : checkSlopesFastRange 16 991 = true := by decide +kernel
private theorem sl_f01_c29 : checkSlopesFastRange 16 1007 = true := by decide +kernel
private theorem sl_f01_c30 : checkSlopesFastRange 16 1023 = true := by decide +kernel
private theorem sl_f01_c31 : checkSlopesFastRange 16 1039 = true := by decide +kernel
private theorem sl_f01_c32 : checkSlopesFastRange 16 1055 = true := by decide +kernel
private theorem sl_f01_c33 : checkSlopesFastRange 15 1071 = true := by decide +kernel
private theorem sl_f01 : checkSlopesFastRange 543 543 = true :=
  (checkSlopesFastRange_append 272 271 543 (checkSlopesFastRange_append 128 144 543 (checkSlopesFastRange_append 64 64 543 (checkSlopesFastRange_append 32 32 543 (checkSlopesFastRange_append 16 16 543 sl_f01_c00 sl_f01_c01) (checkSlopesFastRange_append 16 16 575 sl_f01_c02 sl_f01_c03)) (checkSlopesFastRange_append 32 32 607 (checkSlopesFastRange_append 16 16 607 sl_f01_c04 sl_f01_c05) (checkSlopesFastRange_append 16 16 639 sl_f01_c06 sl_f01_c07))) (checkSlopesFastRange_append 64 80 671 (checkSlopesFastRange_append 32 32 671 (checkSlopesFastRange_append 16 16 671 sl_f01_c08 sl_f01_c09) (checkSlopesFastRange_append 16 16 703 sl_f01_c10 sl_f01_c11)) (checkSlopesFastRange_append 32 48 735 (checkSlopesFastRange_append 16 16 735 sl_f01_c12 sl_f01_c13) (checkSlopesFastRange_append 16 32 767 sl_f01_c14 (checkSlopesFastRange_append 16 16 783 sl_f01_c15 sl_f01_c16))))) (checkSlopesFastRange_append 128 143 815 (checkSlopesFastRange_append 64 64 815 (checkSlopesFastRange_append 32 32 815 (checkSlopesFastRange_append 16 16 815 sl_f01_c17 sl_f01_c18) (checkSlopesFastRange_append 16 16 847 sl_f01_c19 sl_f01_c20)) (checkSlopesFastRange_append 32 32 879 (checkSlopesFastRange_append 16 16 879 sl_f01_c21 sl_f01_c22) (checkSlopesFastRange_append 16 16 911 sl_f01_c23 sl_f01_c24))) (checkSlopesFastRange_append 64 79 943 (checkSlopesFastRange_append 32 32 943 (checkSlopesFastRange_append 16 16 943 sl_f01_c25 sl_f01_c26) (checkSlopesFastRange_append 16 16 975 sl_f01_c27 sl_f01_c28)) (checkSlopesFastRange_append 32 47 1007 (checkSlopesFastRange_append 16 16 1007 sl_f01_c29 sl_f01_c30) (checkSlopesFastRange_append 16 31 1039 sl_f01_c31 (checkSlopesFastRange_append 16 15 1055 sl_f01_c32 sl_f01_c33))))))
private theorem sl_f02_c00 : checkSlopesFastRange 16 1086 = true := by decide +kernel
private theorem sl_f02_c01 : checkSlopesFastRange 16 1102 = true := by decide +kernel
private theorem sl_f02_c02 : checkSlopesFastRange 16 1118 = true := by decide +kernel
private theorem sl_f02_c03 : checkSlopesFastRange 16 1134 = true := by decide +kernel
private theorem sl_f02_c04 : checkSlopesFastRange 16 1150 = true := by decide +kernel
private theorem sl_f02_c05 : checkSlopesFastRange 16 1166 = true := by decide +kernel
private theorem sl_f02_c06 : checkSlopesFastRange 16 1182 = true := by decide +kernel
private theorem sl_f02_c07 : checkSlopesFastRange 16 1198 = true := by decide +kernel
private theorem sl_f02_c08 : checkSlopesFastRange 16 1214 = true := by decide +kernel
private theorem sl_f02_c09 : checkSlopesFastRange 16 1230 = true := by decide +kernel
private theorem sl_f02_c10 : checkSlopesFastRange 16 1246 = true := by decide +kernel
private theorem sl_f02_c11 : checkSlopesFastRange 16 1262 = true := by decide +kernel
private theorem sl_f02_c12 : checkSlopesFastRange 16 1278 = true := by decide +kernel
private theorem sl_f02_c13 : checkSlopesFastRange 16 1294 = true := by decide +kernel
private theorem sl_f02_c14 : checkSlopesFastRange 16 1310 = true := by decide +kernel
private theorem sl_f02_c15 : checkSlopesFastRange 16 1326 = true := by decide +kernel
private theorem sl_f02_c16 : checkSlopesFastRange 16 1342 = true := by decide +kernel
private theorem sl_f02_c17 : checkSlopesFastRange 16 1358 = true := by decide +kernel
private theorem sl_f02_c18 : checkSlopesFastRange 16 1374 = true := by decide +kernel
private theorem sl_f02_c19 : checkSlopesFastRange 16 1390 = true := by decide +kernel
private theorem sl_f02_c20 : checkSlopesFastRange 16 1406 = true := by decide +kernel
private theorem sl_f02_c21 : checkSlopesFastRange 16 1422 = true := by decide +kernel
private theorem sl_f02_c22 : checkSlopesFastRange 16 1438 = true := by decide +kernel
private theorem sl_f02_c23 : checkSlopesFastRange 16 1454 = true := by decide +kernel
private theorem sl_f02_c24 : checkSlopesFastRange 16 1470 = true := by decide +kernel
private theorem sl_f02_c25 : checkSlopesFastRange 16 1486 = true := by decide +kernel
private theorem sl_f02_c26 : checkSlopesFastRange 16 1502 = true := by decide +kernel
private theorem sl_f02_c27 : checkSlopesFastRange 16 1518 = true := by decide +kernel
private theorem sl_f02_c28 : checkSlopesFastRange 16 1534 = true := by decide +kernel
private theorem sl_f02_c29 : checkSlopesFastRange 16 1550 = true := by decide +kernel
private theorem sl_f02_c30 : checkSlopesFastRange 16 1566 = true := by decide +kernel
private theorem sl_f02_c31 : checkSlopesFastRange 16 1582 = true := by decide +kernel
private theorem sl_f02_c32 : checkSlopesFastRange 16 1598 = true := by decide +kernel
private theorem sl_f02_c33 : checkSlopesFastRange 15 1614 = true := by decide +kernel
private theorem sl_f02 : checkSlopesFastRange 543 1086 = true :=
  (checkSlopesFastRange_append 272 271 1086 (checkSlopesFastRange_append 128 144 1086 (checkSlopesFastRange_append 64 64 1086 (checkSlopesFastRange_append 32 32 1086 (checkSlopesFastRange_append 16 16 1086 sl_f02_c00 sl_f02_c01) (checkSlopesFastRange_append 16 16 1118 sl_f02_c02 sl_f02_c03)) (checkSlopesFastRange_append 32 32 1150 (checkSlopesFastRange_append 16 16 1150 sl_f02_c04 sl_f02_c05) (checkSlopesFastRange_append 16 16 1182 sl_f02_c06 sl_f02_c07))) (checkSlopesFastRange_append 64 80 1214 (checkSlopesFastRange_append 32 32 1214 (checkSlopesFastRange_append 16 16 1214 sl_f02_c08 sl_f02_c09) (checkSlopesFastRange_append 16 16 1246 sl_f02_c10 sl_f02_c11)) (checkSlopesFastRange_append 32 48 1278 (checkSlopesFastRange_append 16 16 1278 sl_f02_c12 sl_f02_c13) (checkSlopesFastRange_append 16 32 1310 sl_f02_c14 (checkSlopesFastRange_append 16 16 1326 sl_f02_c15 sl_f02_c16))))) (checkSlopesFastRange_append 128 143 1358 (checkSlopesFastRange_append 64 64 1358 (checkSlopesFastRange_append 32 32 1358 (checkSlopesFastRange_append 16 16 1358 sl_f02_c17 sl_f02_c18) (checkSlopesFastRange_append 16 16 1390 sl_f02_c19 sl_f02_c20)) (checkSlopesFastRange_append 32 32 1422 (checkSlopesFastRange_append 16 16 1422 sl_f02_c21 sl_f02_c22) (checkSlopesFastRange_append 16 16 1454 sl_f02_c23 sl_f02_c24))) (checkSlopesFastRange_append 64 79 1486 (checkSlopesFastRange_append 32 32 1486 (checkSlopesFastRange_append 16 16 1486 sl_f02_c25 sl_f02_c26) (checkSlopesFastRange_append 16 16 1518 sl_f02_c27 sl_f02_c28)) (checkSlopesFastRange_append 32 47 1550 (checkSlopesFastRange_append 16 16 1550 sl_f02_c29 sl_f02_c30) (checkSlopesFastRange_append 16 31 1582 sl_f02_c31 (checkSlopesFastRange_append 16 15 1598 sl_f02_c32 sl_f02_c33))))))
private theorem sl_f03_c00 : checkSlopesFastRange 16 1629 = true := by decide +kernel
private theorem sl_f03_c01 : checkSlopesFastRange 16 1645 = true := by decide +kernel
private theorem sl_f03_c02 : checkSlopesFastRange 16 1661 = true := by decide +kernel
private theorem sl_f03_c03 : checkSlopesFastRange 16 1677 = true := by decide +kernel
private theorem sl_f03_c04 : checkSlopesFastRange 16 1693 = true := by decide +kernel
private theorem sl_f03_c05 : checkSlopesFastRange 16 1709 = true := by decide +kernel
private theorem sl_f03_c06 : checkSlopesFastRange 16 1725 = true := by decide +kernel
private theorem sl_f03_c07 : checkSlopesFastRange 16 1741 = true := by decide +kernel
private theorem sl_f03_c08 : checkSlopesFastRange 16 1757 = true := by decide +kernel
private theorem sl_f03_c09 : checkSlopesFastRange 16 1773 = true := by decide +kernel
private theorem sl_f03_c10 : checkSlopesFastRange 16 1789 = true := by decide +kernel
private theorem sl_f03_c11 : checkSlopesFastRange 16 1805 = true := by decide +kernel
private theorem sl_f03_c12 : checkSlopesFastRange 16 1821 = true := by decide +kernel
private theorem sl_f03_c13 : checkSlopesFastRange 16 1837 = true := by decide +kernel
private theorem sl_f03_c14 : checkSlopesFastRange 16 1853 = true := by decide +kernel
private theorem sl_f03_c15 : checkSlopesFastRange 16 1869 = true := by decide +kernel
private theorem sl_f03_c16 : checkSlopesFastRange 16 1885 = true := by decide +kernel
private theorem sl_f03_c17 : checkSlopesFastRange 16 1901 = true := by decide +kernel
private theorem sl_f03_c18 : checkSlopesFastRange 16 1917 = true := by decide +kernel
private theorem sl_f03_c19 : checkSlopesFastRange 16 1933 = true := by decide +kernel
private theorem sl_f03_c20 : checkSlopesFastRange 16 1949 = true := by decide +kernel
private theorem sl_f03_c21 : checkSlopesFastRange 16 1965 = true := by decide +kernel
private theorem sl_f03_c22 : checkSlopesFastRange 16 1981 = true := by decide +kernel
private theorem sl_f03_c23 : checkSlopesFastRange 16 1997 = true := by decide +kernel
private theorem sl_f03_c24 : checkSlopesFastRange 16 2013 = true := by decide +kernel
private theorem sl_f03_c25 : checkSlopesFastRange 16 2029 = true := by decide +kernel
private theorem sl_f03_c26 : checkSlopesFastRange 16 2045 = true := by decide +kernel
private theorem sl_f03_c27 : checkSlopesFastRange 16 2061 = true := by decide +kernel
private theorem sl_f03_c28 : checkSlopesFastRange 16 2077 = true := by decide +kernel
private theorem sl_f03_c29 : checkSlopesFastRange 16 2093 = true := by decide +kernel
private theorem sl_f03_c30 : checkSlopesFastRange 16 2109 = true := by decide +kernel
private theorem sl_f03_c31 : checkSlopesFastRange 16 2125 = true := by decide +kernel
private theorem sl_f03_c32 : checkSlopesFastRange 16 2141 = true := by decide +kernel
private theorem sl_f03_c33 : checkSlopesFastRange 15 2157 = true := by decide +kernel
private theorem sl_f03 : checkSlopesFastRange 543 1629 = true :=
  (checkSlopesFastRange_append 272 271 1629 (checkSlopesFastRange_append 128 144 1629 (checkSlopesFastRange_append 64 64 1629 (checkSlopesFastRange_append 32 32 1629 (checkSlopesFastRange_append 16 16 1629 sl_f03_c00 sl_f03_c01) (checkSlopesFastRange_append 16 16 1661 sl_f03_c02 sl_f03_c03)) (checkSlopesFastRange_append 32 32 1693 (checkSlopesFastRange_append 16 16 1693 sl_f03_c04 sl_f03_c05) (checkSlopesFastRange_append 16 16 1725 sl_f03_c06 sl_f03_c07))) (checkSlopesFastRange_append 64 80 1757 (checkSlopesFastRange_append 32 32 1757 (checkSlopesFastRange_append 16 16 1757 sl_f03_c08 sl_f03_c09) (checkSlopesFastRange_append 16 16 1789 sl_f03_c10 sl_f03_c11)) (checkSlopesFastRange_append 32 48 1821 (checkSlopesFastRange_append 16 16 1821 sl_f03_c12 sl_f03_c13) (checkSlopesFastRange_append 16 32 1853 sl_f03_c14 (checkSlopesFastRange_append 16 16 1869 sl_f03_c15 sl_f03_c16))))) (checkSlopesFastRange_append 128 143 1901 (checkSlopesFastRange_append 64 64 1901 (checkSlopesFastRange_append 32 32 1901 (checkSlopesFastRange_append 16 16 1901 sl_f03_c17 sl_f03_c18) (checkSlopesFastRange_append 16 16 1933 sl_f03_c19 sl_f03_c20)) (checkSlopesFastRange_append 32 32 1965 (checkSlopesFastRange_append 16 16 1965 sl_f03_c21 sl_f03_c22) (checkSlopesFastRange_append 16 16 1997 sl_f03_c23 sl_f03_c24))) (checkSlopesFastRange_append 64 79 2029 (checkSlopesFastRange_append 32 32 2029 (checkSlopesFastRange_append 16 16 2029 sl_f03_c25 sl_f03_c26) (checkSlopesFastRange_append 16 16 2061 sl_f03_c27 sl_f03_c28)) (checkSlopesFastRange_append 32 47 2093 (checkSlopesFastRange_append 16 16 2093 sl_f03_c29 sl_f03_c30) (checkSlopesFastRange_append 16 31 2125 sl_f03_c31 (checkSlopesFastRange_append 16 15 2141 sl_f03_c32 sl_f03_c33))))))
private theorem sl_f04_c00 : checkSlopesFastRange 16 2172 = true := by decide +kernel
private theorem sl_f04_c01 : checkSlopesFastRange 16 2188 = true := by decide +kernel
private theorem sl_f04_c02 : checkSlopesFastRange 16 2204 = true := by decide +kernel
private theorem sl_f04_c03 : checkSlopesFastRange 16 2220 = true := by decide +kernel
private theorem sl_f04_c04 : checkSlopesFastRange 16 2236 = true := by decide +kernel
private theorem sl_f04_c05 : checkSlopesFastRange 16 2252 = true := by decide +kernel
private theorem sl_f04_c06 : checkSlopesFastRange 16 2268 = true := by decide +kernel
private theorem sl_f04_c07 : checkSlopesFastRange 16 2284 = true := by decide +kernel
private theorem sl_f04_c08 : checkSlopesFastRange 16 2300 = true := by decide +kernel
private theorem sl_f04_c09 : checkSlopesFastRange 16 2316 = true := by decide +kernel
private theorem sl_f04_c10 : checkSlopesFastRange 16 2332 = true := by decide +kernel
private theorem sl_f04_c11 : checkSlopesFastRange 16 2348 = true := by decide +kernel
private theorem sl_f04_c12 : checkSlopesFastRange 16 2364 = true := by decide +kernel
private theorem sl_f04_c13 : checkSlopesFastRange 16 2380 = true := by decide +kernel
private theorem sl_f04_c14 : checkSlopesFastRange 16 2396 = true := by decide +kernel
private theorem sl_f04_c15 : checkSlopesFastRange 16 2412 = true := by decide +kernel
private theorem sl_f04_c16 : checkSlopesFastRange 16 2428 = true := by decide +kernel
private theorem sl_f04_c17 : checkSlopesFastRange 16 2444 = true := by decide +kernel
private theorem sl_f04_c18 : checkSlopesFastRange 16 2460 = true := by decide +kernel
private theorem sl_f04_c19 : checkSlopesFastRange 16 2476 = true := by decide +kernel
private theorem sl_f04_c20 : checkSlopesFastRange 16 2492 = true := by decide +kernel
private theorem sl_f04_c21 : checkSlopesFastRange 16 2508 = true := by decide +kernel
private theorem sl_f04_c22 : checkSlopesFastRange 16 2524 = true := by decide +kernel
private theorem sl_f04_c23 : checkSlopesFastRange 16 2540 = true := by decide +kernel
private theorem sl_f04_c24 : checkSlopesFastRange 16 2556 = true := by decide +kernel
private theorem sl_f04_c25 : checkSlopesFastRange 16 2572 = true := by decide +kernel
private theorem sl_f04_c26 : checkSlopesFastRange 16 2588 = true := by decide +kernel
private theorem sl_f04_c27 : checkSlopesFastRange 16 2604 = true := by decide +kernel
private theorem sl_f04_c28 : checkSlopesFastRange 16 2620 = true := by decide +kernel
private theorem sl_f04_c29 : checkSlopesFastRange 16 2636 = true := by decide +kernel
private theorem sl_f04_c30 : checkSlopesFastRange 16 2652 = true := by decide +kernel
private theorem sl_f04_c31 : checkSlopesFastRange 16 2668 = true := by decide +kernel
private theorem sl_f04_c32 : checkSlopesFastRange 16 2684 = true := by decide +kernel
private theorem sl_f04_c33 : checkSlopesFastRange 15 2700 = true := by decide +kernel
private theorem sl_f04 : checkSlopesFastRange 543 2172 = true :=
  (checkSlopesFastRange_append 272 271 2172 (checkSlopesFastRange_append 128 144 2172 (checkSlopesFastRange_append 64 64 2172 (checkSlopesFastRange_append 32 32 2172 (checkSlopesFastRange_append 16 16 2172 sl_f04_c00 sl_f04_c01) (checkSlopesFastRange_append 16 16 2204 sl_f04_c02 sl_f04_c03)) (checkSlopesFastRange_append 32 32 2236 (checkSlopesFastRange_append 16 16 2236 sl_f04_c04 sl_f04_c05) (checkSlopesFastRange_append 16 16 2268 sl_f04_c06 sl_f04_c07))) (checkSlopesFastRange_append 64 80 2300 (checkSlopesFastRange_append 32 32 2300 (checkSlopesFastRange_append 16 16 2300 sl_f04_c08 sl_f04_c09) (checkSlopesFastRange_append 16 16 2332 sl_f04_c10 sl_f04_c11)) (checkSlopesFastRange_append 32 48 2364 (checkSlopesFastRange_append 16 16 2364 sl_f04_c12 sl_f04_c13) (checkSlopesFastRange_append 16 32 2396 sl_f04_c14 (checkSlopesFastRange_append 16 16 2412 sl_f04_c15 sl_f04_c16))))) (checkSlopesFastRange_append 128 143 2444 (checkSlopesFastRange_append 64 64 2444 (checkSlopesFastRange_append 32 32 2444 (checkSlopesFastRange_append 16 16 2444 sl_f04_c17 sl_f04_c18) (checkSlopesFastRange_append 16 16 2476 sl_f04_c19 sl_f04_c20)) (checkSlopesFastRange_append 32 32 2508 (checkSlopesFastRange_append 16 16 2508 sl_f04_c21 sl_f04_c22) (checkSlopesFastRange_append 16 16 2540 sl_f04_c23 sl_f04_c24))) (checkSlopesFastRange_append 64 79 2572 (checkSlopesFastRange_append 32 32 2572 (checkSlopesFastRange_append 16 16 2572 sl_f04_c25 sl_f04_c26) (checkSlopesFastRange_append 16 16 2604 sl_f04_c27 sl_f04_c28)) (checkSlopesFastRange_append 32 47 2636 (checkSlopesFastRange_append 16 16 2636 sl_f04_c29 sl_f04_c30) (checkSlopesFastRange_append 16 31 2668 sl_f04_c31 (checkSlopesFastRange_append 16 15 2684 sl_f04_c32 sl_f04_c33))))))
private theorem sl_f05_c00 : checkSlopesFastRange 16 2715 = true := by decide +kernel
private theorem sl_f05_c01 : checkSlopesFastRange 16 2731 = true := by decide +kernel
private theorem sl_f05_c02 : checkSlopesFastRange 16 2747 = true := by decide +kernel
private theorem sl_f05_c03 : checkSlopesFastRange 16 2763 = true := by decide +kernel
private theorem sl_f05_c04 : checkSlopesFastRange 16 2779 = true := by decide +kernel
private theorem sl_f05_c05 : checkSlopesFastRange 16 2795 = true := by decide +kernel
private theorem sl_f05_c06 : checkSlopesFastRange 16 2811 = true := by decide +kernel
private theorem sl_f05_c07 : checkSlopesFastRange 16 2827 = true := by decide +kernel
private theorem sl_f05_c08 : checkSlopesFastRange 16 2843 = true := by decide +kernel
private theorem sl_f05_c09 : checkSlopesFastRange 16 2859 = true := by decide +kernel
private theorem sl_f05_c10 : checkSlopesFastRange 16 2875 = true := by decide +kernel
private theorem sl_f05_c11 : checkSlopesFastRange 16 2891 = true := by decide +kernel
private theorem sl_f05_c12 : checkSlopesFastRange 16 2907 = true := by decide +kernel
private theorem sl_f05_c13 : checkSlopesFastRange 16 2923 = true := by decide +kernel
private theorem sl_f05_c14 : checkSlopesFastRange 16 2939 = true := by decide +kernel
private theorem sl_f05_c15 : checkSlopesFastRange 16 2955 = true := by decide +kernel
private theorem sl_f05_c16 : checkSlopesFastRange 16 2971 = true := by decide +kernel
private theorem sl_f05_c17 : checkSlopesFastRange 16 2987 = true := by decide +kernel
private theorem sl_f05_c18 : checkSlopesFastRange 16 3003 = true := by decide +kernel
private theorem sl_f05_c19 : checkSlopesFastRange 16 3019 = true := by decide +kernel
private theorem sl_f05_c20 : checkSlopesFastRange 16 3035 = true := by decide +kernel
private theorem sl_f05_c21 : checkSlopesFastRange 16 3051 = true := by decide +kernel
private theorem sl_f05_c22 : checkSlopesFastRange 16 3067 = true := by decide +kernel
private theorem sl_f05_c23 : checkSlopesFastRange 16 3083 = true := by decide +kernel
private theorem sl_f05_c24 : checkSlopesFastRange 16 3099 = true := by decide +kernel
private theorem sl_f05_c25 : checkSlopesFastRange 16 3115 = true := by decide +kernel
private theorem sl_f05_c26 : checkSlopesFastRange 16 3131 = true := by decide +kernel
private theorem sl_f05_c27 : checkSlopesFastRange 16 3147 = true := by decide +kernel
private theorem sl_f05_c28 : checkSlopesFastRange 16 3163 = true := by decide +kernel
private theorem sl_f05_c29 : checkSlopesFastRange 16 3179 = true := by decide +kernel
private theorem sl_f05_c30 : checkSlopesFastRange 16 3195 = true := by decide +kernel
private theorem sl_f05_c31 : checkSlopesFastRange 16 3211 = true := by decide +kernel
private theorem sl_f05_c32 : checkSlopesFastRange 16 3227 = true := by decide +kernel
private theorem sl_f05_c33 : checkSlopesFastRange 15 3243 = true := by decide +kernel
private theorem sl_f05 : checkSlopesFastRange 543 2715 = true :=
  (checkSlopesFastRange_append 272 271 2715 (checkSlopesFastRange_append 128 144 2715 (checkSlopesFastRange_append 64 64 2715 (checkSlopesFastRange_append 32 32 2715 (checkSlopesFastRange_append 16 16 2715 sl_f05_c00 sl_f05_c01) (checkSlopesFastRange_append 16 16 2747 sl_f05_c02 sl_f05_c03)) (checkSlopesFastRange_append 32 32 2779 (checkSlopesFastRange_append 16 16 2779 sl_f05_c04 sl_f05_c05) (checkSlopesFastRange_append 16 16 2811 sl_f05_c06 sl_f05_c07))) (checkSlopesFastRange_append 64 80 2843 (checkSlopesFastRange_append 32 32 2843 (checkSlopesFastRange_append 16 16 2843 sl_f05_c08 sl_f05_c09) (checkSlopesFastRange_append 16 16 2875 sl_f05_c10 sl_f05_c11)) (checkSlopesFastRange_append 32 48 2907 (checkSlopesFastRange_append 16 16 2907 sl_f05_c12 sl_f05_c13) (checkSlopesFastRange_append 16 32 2939 sl_f05_c14 (checkSlopesFastRange_append 16 16 2955 sl_f05_c15 sl_f05_c16))))) (checkSlopesFastRange_append 128 143 2987 (checkSlopesFastRange_append 64 64 2987 (checkSlopesFastRange_append 32 32 2987 (checkSlopesFastRange_append 16 16 2987 sl_f05_c17 sl_f05_c18) (checkSlopesFastRange_append 16 16 3019 sl_f05_c19 sl_f05_c20)) (checkSlopesFastRange_append 32 32 3051 (checkSlopesFastRange_append 16 16 3051 sl_f05_c21 sl_f05_c22) (checkSlopesFastRange_append 16 16 3083 sl_f05_c23 sl_f05_c24))) (checkSlopesFastRange_append 64 79 3115 (checkSlopesFastRange_append 32 32 3115 (checkSlopesFastRange_append 16 16 3115 sl_f05_c25 sl_f05_c26) (checkSlopesFastRange_append 16 16 3147 sl_f05_c27 sl_f05_c28)) (checkSlopesFastRange_append 32 47 3179 (checkSlopesFastRange_append 16 16 3179 sl_f05_c29 sl_f05_c30) (checkSlopesFastRange_append 16 31 3211 sl_f05_c31 (checkSlopesFastRange_append 16 15 3227 sl_f05_c32 sl_f05_c33))))))
private theorem sl_f06_c00 : checkSlopesFastRange 16 3258 = true := by decide +kernel
private theorem sl_f06_c01 : checkSlopesFastRange 16 3274 = true := by decide +kernel
private theorem sl_f06_c02 : checkSlopesFastRange 16 3290 = true := by decide +kernel
private theorem sl_f06_c03 : checkSlopesFastRange 16 3306 = true := by decide +kernel
private theorem sl_f06_c04 : checkSlopesFastRange 16 3322 = true := by decide +kernel
private theorem sl_f06_c05 : checkSlopesFastRange 16 3338 = true := by decide +kernel
private theorem sl_f06_c06 : checkSlopesFastRange 16 3354 = true := by decide +kernel
private theorem sl_f06_c07 : checkSlopesFastRange 16 3370 = true := by decide +kernel
private theorem sl_f06_c08 : checkSlopesFastRange 16 3386 = true := by decide +kernel
private theorem sl_f06_c09 : checkSlopesFastRange 16 3402 = true := by decide +kernel
private theorem sl_f06_c10 : checkSlopesFastRange 16 3418 = true := by decide +kernel
private theorem sl_f06_c11 : checkSlopesFastRange 16 3434 = true := by decide +kernel
private theorem sl_f06_c12 : checkSlopesFastRange 16 3450 = true := by decide +kernel
private theorem sl_f06_c13 : checkSlopesFastRange 16 3466 = true := by decide +kernel
private theorem sl_f06_c14 : checkSlopesFastRange 16 3482 = true := by decide +kernel
private theorem sl_f06_c15 : checkSlopesFastRange 16 3498 = true := by decide +kernel
private theorem sl_f06_c16 : checkSlopesFastRange 16 3514 = true := by decide +kernel
private theorem sl_f06_c17 : checkSlopesFastRange 16 3530 = true := by decide +kernel
private theorem sl_f06_c18 : checkSlopesFastRange 16 3546 = true := by decide +kernel
private theorem sl_f06_c19 : checkSlopesFastRange 16 3562 = true := by decide +kernel
private theorem sl_f06_c20 : checkSlopesFastRange 16 3578 = true := by decide +kernel
private theorem sl_f06_c21 : checkSlopesFastRange 16 3594 = true := by decide +kernel
private theorem sl_f06_c22 : checkSlopesFastRange 16 3610 = true := by decide +kernel
private theorem sl_f06_c23 : checkSlopesFastRange 16 3626 = true := by decide +kernel
private theorem sl_f06_c24 : checkSlopesFastRange 16 3642 = true := by decide +kernel
private theorem sl_f06_c25 : checkSlopesFastRange 16 3658 = true := by decide +kernel
private theorem sl_f06_c26 : checkSlopesFastRange 16 3674 = true := by decide +kernel
private theorem sl_f06_c27 : checkSlopesFastRange 16 3690 = true := by decide +kernel
private theorem sl_f06_c28 : checkSlopesFastRange 16 3706 = true := by decide +kernel
private theorem sl_f06_c29 : checkSlopesFastRange 16 3722 = true := by decide +kernel
private theorem sl_f06_c30 : checkSlopesFastRange 16 3738 = true := by decide +kernel
private theorem sl_f06_c31 : checkSlopesFastRange 16 3754 = true := by decide +kernel
private theorem sl_f06_c32 : checkSlopesFastRange 16 3770 = true := by decide +kernel
private theorem sl_f06_c33 : checkSlopesFastRange 15 3786 = true := by decide +kernel
private theorem sl_f06 : checkSlopesFastRange 543 3258 = true :=
  (checkSlopesFastRange_append 272 271 3258 (checkSlopesFastRange_append 128 144 3258 (checkSlopesFastRange_append 64 64 3258 (checkSlopesFastRange_append 32 32 3258 (checkSlopesFastRange_append 16 16 3258 sl_f06_c00 sl_f06_c01) (checkSlopesFastRange_append 16 16 3290 sl_f06_c02 sl_f06_c03)) (checkSlopesFastRange_append 32 32 3322 (checkSlopesFastRange_append 16 16 3322 sl_f06_c04 sl_f06_c05) (checkSlopesFastRange_append 16 16 3354 sl_f06_c06 sl_f06_c07))) (checkSlopesFastRange_append 64 80 3386 (checkSlopesFastRange_append 32 32 3386 (checkSlopesFastRange_append 16 16 3386 sl_f06_c08 sl_f06_c09) (checkSlopesFastRange_append 16 16 3418 sl_f06_c10 sl_f06_c11)) (checkSlopesFastRange_append 32 48 3450 (checkSlopesFastRange_append 16 16 3450 sl_f06_c12 sl_f06_c13) (checkSlopesFastRange_append 16 32 3482 sl_f06_c14 (checkSlopesFastRange_append 16 16 3498 sl_f06_c15 sl_f06_c16))))) (checkSlopesFastRange_append 128 143 3530 (checkSlopesFastRange_append 64 64 3530 (checkSlopesFastRange_append 32 32 3530 (checkSlopesFastRange_append 16 16 3530 sl_f06_c17 sl_f06_c18) (checkSlopesFastRange_append 16 16 3562 sl_f06_c19 sl_f06_c20)) (checkSlopesFastRange_append 32 32 3594 (checkSlopesFastRange_append 16 16 3594 sl_f06_c21 sl_f06_c22) (checkSlopesFastRange_append 16 16 3626 sl_f06_c23 sl_f06_c24))) (checkSlopesFastRange_append 64 79 3658 (checkSlopesFastRange_append 32 32 3658 (checkSlopesFastRange_append 16 16 3658 sl_f06_c25 sl_f06_c26) (checkSlopesFastRange_append 16 16 3690 sl_f06_c27 sl_f06_c28)) (checkSlopesFastRange_append 32 47 3722 (checkSlopesFastRange_append 16 16 3722 sl_f06_c29 sl_f06_c30) (checkSlopesFastRange_append 16 31 3754 sl_f06_c31 (checkSlopesFastRange_append 16 15 3770 sl_f06_c32 sl_f06_c33))))))
private theorem sl_f07_c00 : checkSlopesFastRange 16 3801 = true := by decide +kernel
private theorem sl_f07_c01 : checkSlopesFastRange 16 3817 = true := by decide +kernel
private theorem sl_f07_c02 : checkSlopesFastRange 16 3833 = true := by decide +kernel
private theorem sl_f07_c03 : checkSlopesFastRange 16 3849 = true := by decide +kernel
private theorem sl_f07_c04 : checkSlopesFastRange 16 3865 = true := by decide +kernel
private theorem sl_f07_c05 : checkSlopesFastRange 16 3881 = true := by decide +kernel
private theorem sl_f07_c06 : checkSlopesFastRange 16 3897 = true := by decide +kernel
private theorem sl_f07_c07 : checkSlopesFastRange 16 3913 = true := by decide +kernel
private theorem sl_f07_c08 : checkSlopesFastRange 16 3929 = true := by decide +kernel
private theorem sl_f07_c09 : checkSlopesFastRange 16 3945 = true := by decide +kernel
private theorem sl_f07_c10 : checkSlopesFastRange 16 3961 = true := by decide +kernel
private theorem sl_f07_c11 : checkSlopesFastRange 16 3977 = true := by decide +kernel
private theorem sl_f07_c12 : checkSlopesFastRange 16 3993 = true := by decide +kernel
private theorem sl_f07_c13 : checkSlopesFastRange 16 4009 = true := by decide +kernel
private theorem sl_f07_c14 : checkSlopesFastRange 16 4025 = true := by decide +kernel
private theorem sl_f07_c15 : checkSlopesFastRange 16 4041 = true := by decide +kernel
private theorem sl_f07_c16 : checkSlopesFastRange 16 4057 = true := by decide +kernel
private theorem sl_f07_c17 : checkSlopesFastRange 16 4073 = true := by decide +kernel
private theorem sl_f07_c18 : checkSlopesFastRange 16 4089 = true := by decide +kernel
private theorem sl_f07_c19 : checkSlopesFastRange 16 4105 = true := by decide +kernel
private theorem sl_f07_c20 : checkSlopesFastRange 16 4121 = true := by decide +kernel
private theorem sl_f07_c21 : checkSlopesFastRange 16 4137 = true := by decide +kernel
private theorem sl_f07_c22 : checkSlopesFastRange 16 4153 = true := by decide +kernel
private theorem sl_f07_c23 : checkSlopesFastRange 16 4169 = true := by decide +kernel
private theorem sl_f07_c24 : checkSlopesFastRange 16 4185 = true := by decide +kernel
private theorem sl_f07_c25 : checkSlopesFastRange 16 4201 = true := by decide +kernel
private theorem sl_f07_c26 : checkSlopesFastRange 16 4217 = true := by decide +kernel
private theorem sl_f07_c27 : checkSlopesFastRange 16 4233 = true := by decide +kernel
private theorem sl_f07_c28 : checkSlopesFastRange 16 4249 = true := by decide +kernel
private theorem sl_f07_c29 : checkSlopesFastRange 16 4265 = true := by decide +kernel
private theorem sl_f07_c30 : checkSlopesFastRange 16 4281 = true := by decide +kernel
private theorem sl_f07_c31 : checkSlopesFastRange 16 4297 = true := by decide +kernel
private theorem sl_f07_c32 : checkSlopesFastRange 16 4313 = true := by decide +kernel
private theorem sl_f07_c33 : checkSlopesFastRange 15 4329 = true := by decide +kernel
private theorem sl_f07 : checkSlopesFastRange 543 3801 = true :=
  (checkSlopesFastRange_append 272 271 3801 (checkSlopesFastRange_append 128 144 3801 (checkSlopesFastRange_append 64 64 3801 (checkSlopesFastRange_append 32 32 3801 (checkSlopesFastRange_append 16 16 3801 sl_f07_c00 sl_f07_c01) (checkSlopesFastRange_append 16 16 3833 sl_f07_c02 sl_f07_c03)) (checkSlopesFastRange_append 32 32 3865 (checkSlopesFastRange_append 16 16 3865 sl_f07_c04 sl_f07_c05) (checkSlopesFastRange_append 16 16 3897 sl_f07_c06 sl_f07_c07))) (checkSlopesFastRange_append 64 80 3929 (checkSlopesFastRange_append 32 32 3929 (checkSlopesFastRange_append 16 16 3929 sl_f07_c08 sl_f07_c09) (checkSlopesFastRange_append 16 16 3961 sl_f07_c10 sl_f07_c11)) (checkSlopesFastRange_append 32 48 3993 (checkSlopesFastRange_append 16 16 3993 sl_f07_c12 sl_f07_c13) (checkSlopesFastRange_append 16 32 4025 sl_f07_c14 (checkSlopesFastRange_append 16 16 4041 sl_f07_c15 sl_f07_c16))))) (checkSlopesFastRange_append 128 143 4073 (checkSlopesFastRange_append 64 64 4073 (checkSlopesFastRange_append 32 32 4073 (checkSlopesFastRange_append 16 16 4073 sl_f07_c17 sl_f07_c18) (checkSlopesFastRange_append 16 16 4105 sl_f07_c19 sl_f07_c20)) (checkSlopesFastRange_append 32 32 4137 (checkSlopesFastRange_append 16 16 4137 sl_f07_c21 sl_f07_c22) (checkSlopesFastRange_append 16 16 4169 sl_f07_c23 sl_f07_c24))) (checkSlopesFastRange_append 64 79 4201 (checkSlopesFastRange_append 32 32 4201 (checkSlopesFastRange_append 16 16 4201 sl_f07_c25 sl_f07_c26) (checkSlopesFastRange_append 16 16 4233 sl_f07_c27 sl_f07_c28)) (checkSlopesFastRange_append 32 47 4265 (checkSlopesFastRange_append 16 16 4265 sl_f07_c29 sl_f07_c30) (checkSlopesFastRange_append 16 31 4297 sl_f07_c31 (checkSlopesFastRange_append 16 15 4313 sl_f07_c32 sl_f07_c33))))))
private theorem sl_f08_c00 : checkSlopesFastRange 16 4344 = true := by decide +kernel
private theorem sl_f08_c01 : checkSlopesFastRange 16 4360 = true := by decide +kernel
private theorem sl_f08_c02 : checkSlopesFastRange 16 4376 = true := by decide +kernel
private theorem sl_f08_c03 : checkSlopesFastRange 16 4392 = true := by decide +kernel
private theorem sl_f08_c04 : checkSlopesFastRange 16 4408 = true := by decide +kernel
private theorem sl_f08_c05 : checkSlopesFastRange 16 4424 = true := by decide +kernel
private theorem sl_f08_c06 : checkSlopesFastRange 16 4440 = true := by decide +kernel
private theorem sl_f08_c07 : checkSlopesFastRange 16 4456 = true := by decide +kernel
private theorem sl_f08_c08 : checkSlopesFastRange 16 4472 = true := by decide +kernel
private theorem sl_f08_c09 : checkSlopesFastRange 16 4488 = true := by decide +kernel
private theorem sl_f08_c10 : checkSlopesFastRange 16 4504 = true := by decide +kernel
private theorem sl_f08_c11 : checkSlopesFastRange 16 4520 = true := by decide +kernel
private theorem sl_f08_c12 : checkSlopesFastRange 16 4536 = true := by decide +kernel
private theorem sl_f08_c13 : checkSlopesFastRange 16 4552 = true := by decide +kernel
private theorem sl_f08_c14 : checkSlopesFastRange 16 4568 = true := by decide +kernel
private theorem sl_f08_c15 : checkSlopesFastRange 16 4584 = true := by decide +kernel
private theorem sl_f08_c16 : checkSlopesFastRange 16 4600 = true := by decide +kernel
private theorem sl_f08_c17 : checkSlopesFastRange 16 4616 = true := by decide +kernel
private theorem sl_f08_c18 : checkSlopesFastRange 16 4632 = true := by decide +kernel
private theorem sl_f08_c19 : checkSlopesFastRange 16 4648 = true := by decide +kernel
private theorem sl_f08_c20 : checkSlopesFastRange 16 4664 = true := by decide +kernel
private theorem sl_f08_c21 : checkSlopesFastRange 16 4680 = true := by decide +kernel
private theorem sl_f08_c22 : checkSlopesFastRange 16 4696 = true := by decide +kernel
private theorem sl_f08_c23 : checkSlopesFastRange 16 4712 = true := by decide +kernel
private theorem sl_f08_c24 : checkSlopesFastRange 16 4728 = true := by decide +kernel
private theorem sl_f08_c25 : checkSlopesFastRange 16 4744 = true := by decide +kernel
private theorem sl_f08_c26 : checkSlopesFastRange 16 4760 = true := by decide +kernel
private theorem sl_f08_c27 : checkSlopesFastRange 16 4776 = true := by decide +kernel
private theorem sl_f08_c28 : checkSlopesFastRange 16 4792 = true := by decide +kernel
private theorem sl_f08_c29 : checkSlopesFastRange 16 4808 = true := by decide +kernel
private theorem sl_f08_c30 : checkSlopesFastRange 16 4824 = true := by decide +kernel
private theorem sl_f08_c31 : checkSlopesFastRange 16 4840 = true := by decide +kernel
private theorem sl_f08_c32 : checkSlopesFastRange 16 4856 = true := by decide +kernel
private theorem sl_f08_c33 : checkSlopesFastRange 15 4872 = true := by decide +kernel
private theorem sl_f08 : checkSlopesFastRange 543 4344 = true :=
  (checkSlopesFastRange_append 272 271 4344 (checkSlopesFastRange_append 128 144 4344 (checkSlopesFastRange_append 64 64 4344 (checkSlopesFastRange_append 32 32 4344 (checkSlopesFastRange_append 16 16 4344 sl_f08_c00 sl_f08_c01) (checkSlopesFastRange_append 16 16 4376 sl_f08_c02 sl_f08_c03)) (checkSlopesFastRange_append 32 32 4408 (checkSlopesFastRange_append 16 16 4408 sl_f08_c04 sl_f08_c05) (checkSlopesFastRange_append 16 16 4440 sl_f08_c06 sl_f08_c07))) (checkSlopesFastRange_append 64 80 4472 (checkSlopesFastRange_append 32 32 4472 (checkSlopesFastRange_append 16 16 4472 sl_f08_c08 sl_f08_c09) (checkSlopesFastRange_append 16 16 4504 sl_f08_c10 sl_f08_c11)) (checkSlopesFastRange_append 32 48 4536 (checkSlopesFastRange_append 16 16 4536 sl_f08_c12 sl_f08_c13) (checkSlopesFastRange_append 16 32 4568 sl_f08_c14 (checkSlopesFastRange_append 16 16 4584 sl_f08_c15 sl_f08_c16))))) (checkSlopesFastRange_append 128 143 4616 (checkSlopesFastRange_append 64 64 4616 (checkSlopesFastRange_append 32 32 4616 (checkSlopesFastRange_append 16 16 4616 sl_f08_c17 sl_f08_c18) (checkSlopesFastRange_append 16 16 4648 sl_f08_c19 sl_f08_c20)) (checkSlopesFastRange_append 32 32 4680 (checkSlopesFastRange_append 16 16 4680 sl_f08_c21 sl_f08_c22) (checkSlopesFastRange_append 16 16 4712 sl_f08_c23 sl_f08_c24))) (checkSlopesFastRange_append 64 79 4744 (checkSlopesFastRange_append 32 32 4744 (checkSlopesFastRange_append 16 16 4744 sl_f08_c25 sl_f08_c26) (checkSlopesFastRange_append 16 16 4776 sl_f08_c27 sl_f08_c28)) (checkSlopesFastRange_append 32 47 4808 (checkSlopesFastRange_append 16 16 4808 sl_f08_c29 sl_f08_c30) (checkSlopesFastRange_append 16 31 4840 sl_f08_c31 (checkSlopesFastRange_append 16 15 4856 sl_f08_c32 sl_f08_c33))))))
private theorem sl_f09_c00 : checkSlopesFastRange 16 4887 = true := by decide +kernel
private theorem sl_f09_c01 : checkSlopesFastRange 16 4903 = true := by decide +kernel
private theorem sl_f09_c02 : checkSlopesFastRange 16 4919 = true := by decide +kernel
private theorem sl_f09_c03 : checkSlopesFastRange 16 4935 = true := by decide +kernel
private theorem sl_f09_c04 : checkSlopesFastRange 16 4951 = true := by decide +kernel
private theorem sl_f09_c05 : checkSlopesFastRange 16 4967 = true := by decide +kernel
private theorem sl_f09_c06 : checkSlopesFastRange 16 4983 = true := by decide +kernel
private theorem sl_f09_c07 : checkSlopesFastRange 16 4999 = true := by decide +kernel
private theorem sl_f09_c08 : checkSlopesFastRange 16 5015 = true := by decide +kernel
private theorem sl_f09_c09 : checkSlopesFastRange 16 5031 = true := by decide +kernel
private theorem sl_f09_c10 : checkSlopesFastRange 16 5047 = true := by decide +kernel
private theorem sl_f09_c11 : checkSlopesFastRange 16 5063 = true := by decide +kernel
private theorem sl_f09_c12 : checkSlopesFastRange 16 5079 = true := by decide +kernel
private theorem sl_f09_c13 : checkSlopesFastRange 16 5095 = true := by decide +kernel
private theorem sl_f09_c14 : checkSlopesFastRange 16 5111 = true := by decide +kernel
private theorem sl_f09_c15 : checkSlopesFastRange 16 5127 = true := by decide +kernel
private theorem sl_f09_c16 : checkSlopesFastRange 16 5143 = true := by decide +kernel
private theorem sl_f09_c17 : checkSlopesFastRange 16 5159 = true := by decide +kernel
private theorem sl_f09_c18 : checkSlopesFastRange 16 5175 = true := by decide +kernel
private theorem sl_f09_c19 : checkSlopesFastRange 16 5191 = true := by decide +kernel
private theorem sl_f09_c20 : checkSlopesFastRange 16 5207 = true := by decide +kernel
private theorem sl_f09_c21 : checkSlopesFastRange 16 5223 = true := by decide +kernel
private theorem sl_f09_c22 : checkSlopesFastRange 16 5239 = true := by decide +kernel
private theorem sl_f09_c23 : checkSlopesFastRange 16 5255 = true := by decide +kernel
private theorem sl_f09_c24 : checkSlopesFastRange 16 5271 = true := by decide +kernel
private theorem sl_f09_c25 : checkSlopesFastRange 16 5287 = true := by decide +kernel
private theorem sl_f09_c26 : checkSlopesFastRange 16 5303 = true := by decide +kernel
private theorem sl_f09_c27 : checkSlopesFastRange 16 5319 = true := by decide +kernel
private theorem sl_f09_c28 : checkSlopesFastRange 16 5335 = true := by decide +kernel
private theorem sl_f09_c29 : checkSlopesFastRange 16 5351 = true := by decide +kernel
private theorem sl_f09_c30 : checkSlopesFastRange 16 5367 = true := by decide +kernel
private theorem sl_f09_c31 : checkSlopesFastRange 16 5383 = true := by decide +kernel
private theorem sl_f09_c32 : checkSlopesFastRange 16 5399 = true := by decide +kernel
private theorem sl_f09_c33 : checkSlopesFastRange 15 5415 = true := by decide +kernel
private theorem sl_f09 : checkSlopesFastRange 543 4887 = true :=
  (checkSlopesFastRange_append 272 271 4887 (checkSlopesFastRange_append 128 144 4887 (checkSlopesFastRange_append 64 64 4887 (checkSlopesFastRange_append 32 32 4887 (checkSlopesFastRange_append 16 16 4887 sl_f09_c00 sl_f09_c01) (checkSlopesFastRange_append 16 16 4919 sl_f09_c02 sl_f09_c03)) (checkSlopesFastRange_append 32 32 4951 (checkSlopesFastRange_append 16 16 4951 sl_f09_c04 sl_f09_c05) (checkSlopesFastRange_append 16 16 4983 sl_f09_c06 sl_f09_c07))) (checkSlopesFastRange_append 64 80 5015 (checkSlopesFastRange_append 32 32 5015 (checkSlopesFastRange_append 16 16 5015 sl_f09_c08 sl_f09_c09) (checkSlopesFastRange_append 16 16 5047 sl_f09_c10 sl_f09_c11)) (checkSlopesFastRange_append 32 48 5079 (checkSlopesFastRange_append 16 16 5079 sl_f09_c12 sl_f09_c13) (checkSlopesFastRange_append 16 32 5111 sl_f09_c14 (checkSlopesFastRange_append 16 16 5127 sl_f09_c15 sl_f09_c16))))) (checkSlopesFastRange_append 128 143 5159 (checkSlopesFastRange_append 64 64 5159 (checkSlopesFastRange_append 32 32 5159 (checkSlopesFastRange_append 16 16 5159 sl_f09_c17 sl_f09_c18) (checkSlopesFastRange_append 16 16 5191 sl_f09_c19 sl_f09_c20)) (checkSlopesFastRange_append 32 32 5223 (checkSlopesFastRange_append 16 16 5223 sl_f09_c21 sl_f09_c22) (checkSlopesFastRange_append 16 16 5255 sl_f09_c23 sl_f09_c24))) (checkSlopesFastRange_append 64 79 5287 (checkSlopesFastRange_append 32 32 5287 (checkSlopesFastRange_append 16 16 5287 sl_f09_c25 sl_f09_c26) (checkSlopesFastRange_append 16 16 5319 sl_f09_c27 sl_f09_c28)) (checkSlopesFastRange_append 32 47 5351 (checkSlopesFastRange_append 16 16 5351 sl_f09_c29 sl_f09_c30) (checkSlopesFastRange_append 16 31 5383 sl_f09_c31 (checkSlopesFastRange_append 16 15 5399 sl_f09_c32 sl_f09_c33))))))
private theorem sl_f10_c00 : checkSlopesFastRange 16 5430 = true := by decide +kernel
private theorem sl_f10_c01 : checkSlopesFastRange 16 5446 = true := by decide +kernel
private theorem sl_f10_c02 : checkSlopesFastRange 16 5462 = true := by decide +kernel
private theorem sl_f10_c03 : checkSlopesFastRange 16 5478 = true := by decide +kernel
private theorem sl_f10_c04 : checkSlopesFastRange 16 5494 = true := by decide +kernel
private theorem sl_f10_c05 : checkSlopesFastRange 16 5510 = true := by decide +kernel
private theorem sl_f10_c06 : checkSlopesFastRange 16 5526 = true := by decide +kernel
private theorem sl_f10_c07 : checkSlopesFastRange 16 5542 = true := by decide +kernel
private theorem sl_f10_c08 : checkSlopesFastRange 16 5558 = true := by decide +kernel
private theorem sl_f10_c09 : checkSlopesFastRange 16 5574 = true := by decide +kernel
private theorem sl_f10_c10 : checkSlopesFastRange 16 5590 = true := by decide +kernel
private theorem sl_f10_c11 : checkSlopesFastRange 16 5606 = true := by decide +kernel
private theorem sl_f10_c12 : checkSlopesFastRange 16 5622 = true := by decide +kernel
private theorem sl_f10_c13 : checkSlopesFastRange 16 5638 = true := by decide +kernel
private theorem sl_f10_c14 : checkSlopesFastRange 16 5654 = true := by decide +kernel
private theorem sl_f10_c15 : checkSlopesFastRange 16 5670 = true := by decide +kernel
private theorem sl_f10_c16 : checkSlopesFastRange 16 5686 = true := by decide +kernel
private theorem sl_f10_c17 : checkSlopesFastRange 16 5702 = true := by decide +kernel
private theorem sl_f10_c18 : checkSlopesFastRange 16 5718 = true := by decide +kernel
private theorem sl_f10_c19 : checkSlopesFastRange 16 5734 = true := by decide +kernel
private theorem sl_f10_c20 : checkSlopesFastRange 16 5750 = true := by decide +kernel
private theorem sl_f10_c21 : checkSlopesFastRange 16 5766 = true := by decide +kernel
private theorem sl_f10_c22 : checkSlopesFastRange 16 5782 = true := by decide +kernel
private theorem sl_f10_c23 : checkSlopesFastRange 16 5798 = true := by decide +kernel
private theorem sl_f10_c24 : checkSlopesFastRange 16 5814 = true := by decide +kernel
private theorem sl_f10_c25 : checkSlopesFastRange 16 5830 = true := by decide +kernel
private theorem sl_f10_c26 : checkSlopesFastRange 16 5846 = true := by decide +kernel
private theorem sl_f10_c27 : checkSlopesFastRange 16 5862 = true := by decide +kernel
private theorem sl_f10_c28 : checkSlopesFastRange 16 5878 = true := by decide +kernel
private theorem sl_f10_c29 : checkSlopesFastRange 16 5894 = true := by decide +kernel
private theorem sl_f10_c30 : checkSlopesFastRange 16 5910 = true := by decide +kernel
private theorem sl_f10_c31 : checkSlopesFastRange 16 5926 = true := by decide +kernel
private theorem sl_f10_c32 : checkSlopesFastRange 16 5942 = true := by decide +kernel
private theorem sl_f10_c33 : checkSlopesFastRange 15 5958 = true := by decide +kernel
private theorem sl_f10 : checkSlopesFastRange 543 5430 = true :=
  (checkSlopesFastRange_append 272 271 5430 (checkSlopesFastRange_append 128 144 5430 (checkSlopesFastRange_append 64 64 5430 (checkSlopesFastRange_append 32 32 5430 (checkSlopesFastRange_append 16 16 5430 sl_f10_c00 sl_f10_c01) (checkSlopesFastRange_append 16 16 5462 sl_f10_c02 sl_f10_c03)) (checkSlopesFastRange_append 32 32 5494 (checkSlopesFastRange_append 16 16 5494 sl_f10_c04 sl_f10_c05) (checkSlopesFastRange_append 16 16 5526 sl_f10_c06 sl_f10_c07))) (checkSlopesFastRange_append 64 80 5558 (checkSlopesFastRange_append 32 32 5558 (checkSlopesFastRange_append 16 16 5558 sl_f10_c08 sl_f10_c09) (checkSlopesFastRange_append 16 16 5590 sl_f10_c10 sl_f10_c11)) (checkSlopesFastRange_append 32 48 5622 (checkSlopesFastRange_append 16 16 5622 sl_f10_c12 sl_f10_c13) (checkSlopesFastRange_append 16 32 5654 sl_f10_c14 (checkSlopesFastRange_append 16 16 5670 sl_f10_c15 sl_f10_c16))))) (checkSlopesFastRange_append 128 143 5702 (checkSlopesFastRange_append 64 64 5702 (checkSlopesFastRange_append 32 32 5702 (checkSlopesFastRange_append 16 16 5702 sl_f10_c17 sl_f10_c18) (checkSlopesFastRange_append 16 16 5734 sl_f10_c19 sl_f10_c20)) (checkSlopesFastRange_append 32 32 5766 (checkSlopesFastRange_append 16 16 5766 sl_f10_c21 sl_f10_c22) (checkSlopesFastRange_append 16 16 5798 sl_f10_c23 sl_f10_c24))) (checkSlopesFastRange_append 64 79 5830 (checkSlopesFastRange_append 32 32 5830 (checkSlopesFastRange_append 16 16 5830 sl_f10_c25 sl_f10_c26) (checkSlopesFastRange_append 16 16 5862 sl_f10_c27 sl_f10_c28)) (checkSlopesFastRange_append 32 47 5894 (checkSlopesFastRange_append 16 16 5894 sl_f10_c29 sl_f10_c30) (checkSlopesFastRange_append 16 31 5926 sl_f10_c31 (checkSlopesFastRange_append 16 15 5942 sl_f10_c32 sl_f10_c33))))))
private theorem sl_f11_c00 : checkSlopesFastRange 16 5973 = true := by decide +kernel
private theorem sl_f11_c01 : checkSlopesFastRange 16 5989 = true := by decide +kernel
private theorem sl_f11_c02 : checkSlopesFastRange 16 6005 = true := by decide +kernel
private theorem sl_f11_c03 : checkSlopesFastRange 16 6021 = true := by decide +kernel
private theorem sl_f11_c04 : checkSlopesFastRange 16 6037 = true := by decide +kernel
private theorem sl_f11_c05 : checkSlopesFastRange 16 6053 = true := by decide +kernel
private theorem sl_f11_c06 : checkSlopesFastRange 16 6069 = true := by decide +kernel
private theorem sl_f11_c07 : checkSlopesFastRange 16 6085 = true := by decide +kernel
private theorem sl_f11_c08 : checkSlopesFastRange 16 6101 = true := by decide +kernel
private theorem sl_f11_c09 : checkSlopesFastRange 16 6117 = true := by decide +kernel
private theorem sl_f11_c10 : checkSlopesFastRange 16 6133 = true := by decide +kernel
private theorem sl_f11_c11 : checkSlopesFastRange 16 6149 = true := by decide +kernel
private theorem sl_f11_c12 : checkSlopesFastRange 16 6165 = true := by decide +kernel
private theorem sl_f11_c13 : checkSlopesFastRange 16 6181 = true := by decide +kernel
private theorem sl_f11_c14 : checkSlopesFastRange 16 6197 = true := by decide +kernel
private theorem sl_f11_c15 : checkSlopesFastRange 16 6213 = true := by decide +kernel
private theorem sl_f11_c16 : checkSlopesFastRange 16 6229 = true := by decide +kernel
private theorem sl_f11_c17 : checkSlopesFastRange 16 6245 = true := by decide +kernel
private theorem sl_f11_c18 : checkSlopesFastRange 16 6261 = true := by decide +kernel
private theorem sl_f11_c19 : checkSlopesFastRange 16 6277 = true := by decide +kernel
private theorem sl_f11_c20 : checkSlopesFastRange 16 6293 = true := by decide +kernel
private theorem sl_f11_c21 : checkSlopesFastRange 16 6309 = true := by decide +kernel
private theorem sl_f11_c22 : checkSlopesFastRange 16 6325 = true := by decide +kernel
private theorem sl_f11_c23 : checkSlopesFastRange 16 6341 = true := by decide +kernel
private theorem sl_f11_c24 : checkSlopesFastRange 16 6357 = true := by decide +kernel
private theorem sl_f11_c25 : checkSlopesFastRange 16 6373 = true := by decide +kernel
private theorem sl_f11_c26 : checkSlopesFastRange 16 6389 = true := by decide +kernel
private theorem sl_f11_c27 : checkSlopesFastRange 16 6405 = true := by decide +kernel
private theorem sl_f11_c28 : checkSlopesFastRange 16 6421 = true := by decide +kernel
private theorem sl_f11_c29 : checkSlopesFastRange 16 6437 = true := by decide +kernel
private theorem sl_f11_c30 : checkSlopesFastRange 16 6453 = true := by decide +kernel
private theorem sl_f11_c31 : checkSlopesFastRange 16 6469 = true := by decide +kernel
private theorem sl_f11_c32 : checkSlopesFastRange 16 6485 = true := by decide +kernel
private theorem sl_f11_c33 : checkSlopesFastRange 15 6501 = true := by decide +kernel
private theorem sl_f11 : checkSlopesFastRange 543 5973 = true :=
  (checkSlopesFastRange_append 272 271 5973 (checkSlopesFastRange_append 128 144 5973 (checkSlopesFastRange_append 64 64 5973 (checkSlopesFastRange_append 32 32 5973 (checkSlopesFastRange_append 16 16 5973 sl_f11_c00 sl_f11_c01) (checkSlopesFastRange_append 16 16 6005 sl_f11_c02 sl_f11_c03)) (checkSlopesFastRange_append 32 32 6037 (checkSlopesFastRange_append 16 16 6037 sl_f11_c04 sl_f11_c05) (checkSlopesFastRange_append 16 16 6069 sl_f11_c06 sl_f11_c07))) (checkSlopesFastRange_append 64 80 6101 (checkSlopesFastRange_append 32 32 6101 (checkSlopesFastRange_append 16 16 6101 sl_f11_c08 sl_f11_c09) (checkSlopesFastRange_append 16 16 6133 sl_f11_c10 sl_f11_c11)) (checkSlopesFastRange_append 32 48 6165 (checkSlopesFastRange_append 16 16 6165 sl_f11_c12 sl_f11_c13) (checkSlopesFastRange_append 16 32 6197 sl_f11_c14 (checkSlopesFastRange_append 16 16 6213 sl_f11_c15 sl_f11_c16))))) (checkSlopesFastRange_append 128 143 6245 (checkSlopesFastRange_append 64 64 6245 (checkSlopesFastRange_append 32 32 6245 (checkSlopesFastRange_append 16 16 6245 sl_f11_c17 sl_f11_c18) (checkSlopesFastRange_append 16 16 6277 sl_f11_c19 sl_f11_c20)) (checkSlopesFastRange_append 32 32 6309 (checkSlopesFastRange_append 16 16 6309 sl_f11_c21 sl_f11_c22) (checkSlopesFastRange_append 16 16 6341 sl_f11_c23 sl_f11_c24))) (checkSlopesFastRange_append 64 79 6373 (checkSlopesFastRange_append 32 32 6373 (checkSlopesFastRange_append 16 16 6373 sl_f11_c25 sl_f11_c26) (checkSlopesFastRange_append 16 16 6405 sl_f11_c27 sl_f11_c28)) (checkSlopesFastRange_append 32 47 6437 (checkSlopesFastRange_append 16 16 6437 sl_f11_c29 sl_f11_c30) (checkSlopesFastRange_append 16 31 6469 sl_f11_c31 (checkSlopesFastRange_append 16 15 6485 sl_f11_c32 sl_f11_c33))))))
private theorem sl_f12_c00 : checkSlopesFastRange 16 6516 = true := by decide +kernel
private theorem sl_f12_c01 : checkSlopesFastRange 16 6532 = true := by decide +kernel
private theorem sl_f12_c02 : checkSlopesFastRange 16 6548 = true := by decide +kernel
private theorem sl_f12_c03 : checkSlopesFastRange 16 6564 = true := by decide +kernel
private theorem sl_f12_c04 : checkSlopesFastRange 16 6580 = true := by decide +kernel
private theorem sl_f12_c05 : checkSlopesFastRange 16 6596 = true := by decide +kernel
private theorem sl_f12_c06 : checkSlopesFastRange 16 6612 = true := by decide +kernel
private theorem sl_f12_c07 : checkSlopesFastRange 16 6628 = true := by decide +kernel
private theorem sl_f12_c08 : checkSlopesFastRange 16 6644 = true := by decide +kernel
private theorem sl_f12_c09 : checkSlopesFastRange 16 6660 = true := by decide +kernel
private theorem sl_f12_c10 : checkSlopesFastRange 16 6676 = true := by decide +kernel
private theorem sl_f12_c11 : checkSlopesFastRange 16 6692 = true := by decide +kernel
private theorem sl_f12_c12 : checkSlopesFastRange 16 6708 = true := by decide +kernel
private theorem sl_f12_c13 : checkSlopesFastRange 16 6724 = true := by decide +kernel
private theorem sl_f12_c14 : checkSlopesFastRange 16 6740 = true := by decide +kernel
private theorem sl_f12_c15 : checkSlopesFastRange 16 6756 = true := by decide +kernel
private theorem sl_f12_c16 : checkSlopesFastRange 16 6772 = true := by decide +kernel
private theorem sl_f12_c17 : checkSlopesFastRange 16 6788 = true := by decide +kernel
private theorem sl_f12_c18 : checkSlopesFastRange 16 6804 = true := by decide +kernel
private theorem sl_f12_c19 : checkSlopesFastRange 16 6820 = true := by decide +kernel
private theorem sl_f12_c20 : checkSlopesFastRange 16 6836 = true := by decide +kernel
private theorem sl_f12_c21 : checkSlopesFastRange 16 6852 = true := by decide +kernel
private theorem sl_f12_c22 : checkSlopesFastRange 16 6868 = true := by decide +kernel
private theorem sl_f12_c23 : checkSlopesFastRange 16 6884 = true := by decide +kernel
private theorem sl_f12_c24 : checkSlopesFastRange 16 6900 = true := by decide +kernel
private theorem sl_f12_c25 : checkSlopesFastRange 16 6916 = true := by decide +kernel
private theorem sl_f12_c26 : checkSlopesFastRange 16 6932 = true := by decide +kernel
private theorem sl_f12_c27 : checkSlopesFastRange 16 6948 = true := by decide +kernel
private theorem sl_f12_c28 : checkSlopesFastRange 16 6964 = true := by decide +kernel
private theorem sl_f12_c29 : checkSlopesFastRange 16 6980 = true := by decide +kernel
private theorem sl_f12_c30 : checkSlopesFastRange 16 6996 = true := by decide +kernel
private theorem sl_f12_c31 : checkSlopesFastRange 16 7012 = true := by decide +kernel
private theorem sl_f12_c32 : checkSlopesFastRange 16 7028 = true := by decide +kernel
private theorem sl_f12_c33 : checkSlopesFastRange 15 7044 = true := by decide +kernel
private theorem sl_f12 : checkSlopesFastRange 543 6516 = true :=
  (checkSlopesFastRange_append 272 271 6516 (checkSlopesFastRange_append 128 144 6516 (checkSlopesFastRange_append 64 64 6516 (checkSlopesFastRange_append 32 32 6516 (checkSlopesFastRange_append 16 16 6516 sl_f12_c00 sl_f12_c01) (checkSlopesFastRange_append 16 16 6548 sl_f12_c02 sl_f12_c03)) (checkSlopesFastRange_append 32 32 6580 (checkSlopesFastRange_append 16 16 6580 sl_f12_c04 sl_f12_c05) (checkSlopesFastRange_append 16 16 6612 sl_f12_c06 sl_f12_c07))) (checkSlopesFastRange_append 64 80 6644 (checkSlopesFastRange_append 32 32 6644 (checkSlopesFastRange_append 16 16 6644 sl_f12_c08 sl_f12_c09) (checkSlopesFastRange_append 16 16 6676 sl_f12_c10 sl_f12_c11)) (checkSlopesFastRange_append 32 48 6708 (checkSlopesFastRange_append 16 16 6708 sl_f12_c12 sl_f12_c13) (checkSlopesFastRange_append 16 32 6740 sl_f12_c14 (checkSlopesFastRange_append 16 16 6756 sl_f12_c15 sl_f12_c16))))) (checkSlopesFastRange_append 128 143 6788 (checkSlopesFastRange_append 64 64 6788 (checkSlopesFastRange_append 32 32 6788 (checkSlopesFastRange_append 16 16 6788 sl_f12_c17 sl_f12_c18) (checkSlopesFastRange_append 16 16 6820 sl_f12_c19 sl_f12_c20)) (checkSlopesFastRange_append 32 32 6852 (checkSlopesFastRange_append 16 16 6852 sl_f12_c21 sl_f12_c22) (checkSlopesFastRange_append 16 16 6884 sl_f12_c23 sl_f12_c24))) (checkSlopesFastRange_append 64 79 6916 (checkSlopesFastRange_append 32 32 6916 (checkSlopesFastRange_append 16 16 6916 sl_f12_c25 sl_f12_c26) (checkSlopesFastRange_append 16 16 6948 sl_f12_c27 sl_f12_c28)) (checkSlopesFastRange_append 32 47 6980 (checkSlopesFastRange_append 16 16 6980 sl_f12_c29 sl_f12_c30) (checkSlopesFastRange_append 16 31 7012 sl_f12_c31 (checkSlopesFastRange_append 16 15 7028 sl_f12_c32 sl_f12_c33))))))
private theorem sl_f13_c00 : checkSlopesFastRange 16 7059 = true := by decide +kernel
private theorem sl_f13_c01 : checkSlopesFastRange 16 7075 = true := by decide +kernel
private theorem sl_f13_c02 : checkSlopesFastRange 16 7091 = true := by decide +kernel
private theorem sl_f13_c03 : checkSlopesFastRange 16 7107 = true := by decide +kernel
private theorem sl_f13_c04 : checkSlopesFastRange 16 7123 = true := by decide +kernel
private theorem sl_f13_c05 : checkSlopesFastRange 16 7139 = true := by decide +kernel
private theorem sl_f13_c06 : checkSlopesFastRange 16 7155 = true := by decide +kernel
private theorem sl_f13_c07 : checkSlopesFastRange 16 7171 = true := by decide +kernel
private theorem sl_f13_c08 : checkSlopesFastRange 16 7187 = true := by decide +kernel
private theorem sl_f13_c09 : checkSlopesFastRange 16 7203 = true := by decide +kernel
private theorem sl_f13_c10 : checkSlopesFastRange 16 7219 = true := by decide +kernel
private theorem sl_f13_c11 : checkSlopesFastRange 16 7235 = true := by decide +kernel
private theorem sl_f13_c12 : checkSlopesFastRange 16 7251 = true := by decide +kernel
private theorem sl_f13_c13 : checkSlopesFastRange 16 7267 = true := by decide +kernel
private theorem sl_f13_c14 : checkSlopesFastRange 16 7283 = true := by decide +kernel
private theorem sl_f13_c15 : checkSlopesFastRange 16 7299 = true := by decide +kernel
private theorem sl_f13_c16 : checkSlopesFastRange 16 7315 = true := by decide +kernel
private theorem sl_f13_c17 : checkSlopesFastRange 16 7331 = true := by decide +kernel
private theorem sl_f13_c18 : checkSlopesFastRange 16 7347 = true := by decide +kernel
private theorem sl_f13_c19 : checkSlopesFastRange 16 7363 = true := by decide +kernel
private theorem sl_f13_c20 : checkSlopesFastRange 16 7379 = true := by decide +kernel
private theorem sl_f13_c21 : checkSlopesFastRange 16 7395 = true := by decide +kernel
private theorem sl_f13_c22 : checkSlopesFastRange 16 7411 = true := by decide +kernel
private theorem sl_f13_c23 : checkSlopesFastRange 16 7427 = true := by decide +kernel
private theorem sl_f13_c24 : checkSlopesFastRange 16 7443 = true := by decide +kernel
private theorem sl_f13_c25 : checkSlopesFastRange 16 7459 = true := by decide +kernel
private theorem sl_f13_c26 : checkSlopesFastRange 16 7475 = true := by decide +kernel
private theorem sl_f13_c27 : checkSlopesFastRange 16 7491 = true := by decide +kernel
private theorem sl_f13_c28 : checkSlopesFastRange 16 7507 = true := by decide +kernel
private theorem sl_f13_c29 : checkSlopesFastRange 16 7523 = true := by decide +kernel
private theorem sl_f13_c30 : checkSlopesFastRange 16 7539 = true := by decide +kernel
private theorem sl_f13_c31 : checkSlopesFastRange 16 7555 = true := by decide +kernel
private theorem sl_f13_c32 : checkSlopesFastRange 16 7571 = true := by decide +kernel
private theorem sl_f13_c33 : checkSlopesFastRange 15 7587 = true := by decide +kernel
private theorem sl_f13 : checkSlopesFastRange 543 7059 = true :=
  (checkSlopesFastRange_append 272 271 7059 (checkSlopesFastRange_append 128 144 7059 (checkSlopesFastRange_append 64 64 7059 (checkSlopesFastRange_append 32 32 7059 (checkSlopesFastRange_append 16 16 7059 sl_f13_c00 sl_f13_c01) (checkSlopesFastRange_append 16 16 7091 sl_f13_c02 sl_f13_c03)) (checkSlopesFastRange_append 32 32 7123 (checkSlopesFastRange_append 16 16 7123 sl_f13_c04 sl_f13_c05) (checkSlopesFastRange_append 16 16 7155 sl_f13_c06 sl_f13_c07))) (checkSlopesFastRange_append 64 80 7187 (checkSlopesFastRange_append 32 32 7187 (checkSlopesFastRange_append 16 16 7187 sl_f13_c08 sl_f13_c09) (checkSlopesFastRange_append 16 16 7219 sl_f13_c10 sl_f13_c11)) (checkSlopesFastRange_append 32 48 7251 (checkSlopesFastRange_append 16 16 7251 sl_f13_c12 sl_f13_c13) (checkSlopesFastRange_append 16 32 7283 sl_f13_c14 (checkSlopesFastRange_append 16 16 7299 sl_f13_c15 sl_f13_c16))))) (checkSlopesFastRange_append 128 143 7331 (checkSlopesFastRange_append 64 64 7331 (checkSlopesFastRange_append 32 32 7331 (checkSlopesFastRange_append 16 16 7331 sl_f13_c17 sl_f13_c18) (checkSlopesFastRange_append 16 16 7363 sl_f13_c19 sl_f13_c20)) (checkSlopesFastRange_append 32 32 7395 (checkSlopesFastRange_append 16 16 7395 sl_f13_c21 sl_f13_c22) (checkSlopesFastRange_append 16 16 7427 sl_f13_c23 sl_f13_c24))) (checkSlopesFastRange_append 64 79 7459 (checkSlopesFastRange_append 32 32 7459 (checkSlopesFastRange_append 16 16 7459 sl_f13_c25 sl_f13_c26) (checkSlopesFastRange_append 16 16 7491 sl_f13_c27 sl_f13_c28)) (checkSlopesFastRange_append 32 47 7523 (checkSlopesFastRange_append 16 16 7523 sl_f13_c29 sl_f13_c30) (checkSlopesFastRange_append 16 31 7555 sl_f13_c31 (checkSlopesFastRange_append 16 15 7571 sl_f13_c32 sl_f13_c33))))))
private theorem sl_f14_c00 : checkSlopesFastRange 16 7602 = true := by decide +kernel
private theorem sl_f14_c01 : checkSlopesFastRange 16 7618 = true := by decide +kernel
private theorem sl_f14_c02 : checkSlopesFastRange 16 7634 = true := by decide +kernel
private theorem sl_f14_c03 : checkSlopesFastRange 16 7650 = true := by decide +kernel
private theorem sl_f14_c04 : checkSlopesFastRange 16 7666 = true := by decide +kernel
private theorem sl_f14_c05 : checkSlopesFastRange 16 7682 = true := by decide +kernel
private theorem sl_f14_c06 : checkSlopesFastRange 16 7698 = true := by decide +kernel
private theorem sl_f14_c07 : checkSlopesFastRange 16 7714 = true := by decide +kernel
private theorem sl_f14_c08 : checkSlopesFastRange 16 7730 = true := by decide +kernel
private theorem sl_f14_c09 : checkSlopesFastRange 16 7746 = true := by decide +kernel
private theorem sl_f14_c10 : checkSlopesFastRange 16 7762 = true := by decide +kernel
private theorem sl_f14_c11 : checkSlopesFastRange 16 7778 = true := by decide +kernel
private theorem sl_f14_c12 : checkSlopesFastRange 16 7794 = true := by decide +kernel
private theorem sl_f14_c13 : checkSlopesFastRange 16 7810 = true := by decide +kernel
private theorem sl_f14_c14 : checkSlopesFastRange 16 7826 = true := by decide +kernel
private theorem sl_f14_c15 : checkSlopesFastRange 16 7842 = true := by decide +kernel
private theorem sl_f14_c16 : checkSlopesFastRange 16 7858 = true := by decide +kernel
private theorem sl_f14_c17 : checkSlopesFastRange 16 7874 = true := by decide +kernel
private theorem sl_f14_c18 : checkSlopesFastRange 16 7890 = true := by decide +kernel
private theorem sl_f14_c19 : checkSlopesFastRange 16 7906 = true := by decide +kernel
private theorem sl_f14_c20 : checkSlopesFastRange 16 7922 = true := by decide +kernel
private theorem sl_f14_c21 : checkSlopesFastRange 16 7938 = true := by decide +kernel
private theorem sl_f14_c22 : checkSlopesFastRange 16 7954 = true := by decide +kernel
private theorem sl_f14_c23 : checkSlopesFastRange 16 7970 = true := by decide +kernel
private theorem sl_f14_c24 : checkSlopesFastRange 16 7986 = true := by decide +kernel
private theorem sl_f14_c25 : checkSlopesFastRange 16 8002 = true := by decide +kernel
private theorem sl_f14_c26 : checkSlopesFastRange 16 8018 = true := by decide +kernel
private theorem sl_f14_c27 : checkSlopesFastRange 16 8034 = true := by decide +kernel
private theorem sl_f14_c28 : checkSlopesFastRange 16 8050 = true := by decide +kernel
private theorem sl_f14_c29 : checkSlopesFastRange 16 8066 = true := by decide +kernel
private theorem sl_f14_c30 : checkSlopesFastRange 16 8082 = true := by decide +kernel
private theorem sl_f14_c31 : checkSlopesFastRange 16 8098 = true := by decide +kernel
private theorem sl_f14_c32 : checkSlopesFastRange 16 8114 = true := by decide +kernel
private theorem sl_f14_c33 : checkSlopesFastRange 15 8130 = true := by decide +kernel
private theorem sl_f14 : checkSlopesFastRange 543 7602 = true :=
  (checkSlopesFastRange_append 272 271 7602 (checkSlopesFastRange_append 128 144 7602 (checkSlopesFastRange_append 64 64 7602 (checkSlopesFastRange_append 32 32 7602 (checkSlopesFastRange_append 16 16 7602 sl_f14_c00 sl_f14_c01) (checkSlopesFastRange_append 16 16 7634 sl_f14_c02 sl_f14_c03)) (checkSlopesFastRange_append 32 32 7666 (checkSlopesFastRange_append 16 16 7666 sl_f14_c04 sl_f14_c05) (checkSlopesFastRange_append 16 16 7698 sl_f14_c06 sl_f14_c07))) (checkSlopesFastRange_append 64 80 7730 (checkSlopesFastRange_append 32 32 7730 (checkSlopesFastRange_append 16 16 7730 sl_f14_c08 sl_f14_c09) (checkSlopesFastRange_append 16 16 7762 sl_f14_c10 sl_f14_c11)) (checkSlopesFastRange_append 32 48 7794 (checkSlopesFastRange_append 16 16 7794 sl_f14_c12 sl_f14_c13) (checkSlopesFastRange_append 16 32 7826 sl_f14_c14 (checkSlopesFastRange_append 16 16 7842 sl_f14_c15 sl_f14_c16))))) (checkSlopesFastRange_append 128 143 7874 (checkSlopesFastRange_append 64 64 7874 (checkSlopesFastRange_append 32 32 7874 (checkSlopesFastRange_append 16 16 7874 sl_f14_c17 sl_f14_c18) (checkSlopesFastRange_append 16 16 7906 sl_f14_c19 sl_f14_c20)) (checkSlopesFastRange_append 32 32 7938 (checkSlopesFastRange_append 16 16 7938 sl_f14_c21 sl_f14_c22) (checkSlopesFastRange_append 16 16 7970 sl_f14_c23 sl_f14_c24))) (checkSlopesFastRange_append 64 79 8002 (checkSlopesFastRange_append 32 32 8002 (checkSlopesFastRange_append 16 16 8002 sl_f14_c25 sl_f14_c26) (checkSlopesFastRange_append 16 16 8034 sl_f14_c27 sl_f14_c28)) (checkSlopesFastRange_append 32 47 8066 (checkSlopesFastRange_append 16 16 8066 sl_f14_c29 sl_f14_c30) (checkSlopesFastRange_append 16 31 8098 sl_f14_c31 (checkSlopesFastRange_append 16 15 8114 sl_f14_c32 sl_f14_c33))))))
private theorem sl_f15_c00 : checkSlopesFastRange 16 8145 = true := by decide +kernel
private theorem sl_f15_c01 : checkSlopesFastRange 16 8161 = true := by decide +kernel
private theorem sl_f15_c02 : checkSlopesFastRange 16 8177 = true := by decide +kernel
private theorem sl_f15_c03 : checkSlopesFastRange 16 8193 = true := by decide +kernel
private theorem sl_f15_c04 : checkSlopesFastRange 16 8209 = true := by decide +kernel
private theorem sl_f15_c05 : checkSlopesFastRange 16 8225 = true := by decide +kernel
private theorem sl_f15_c06 : checkSlopesFastRange 16 8241 = true := by decide +kernel
private theorem sl_f15_c07 : checkSlopesFastRange 16 8257 = true := by decide +kernel
private theorem sl_f15_c08 : checkSlopesFastRange 16 8273 = true := by decide +kernel
private theorem sl_f15_c09 : checkSlopesFastRange 16 8289 = true := by decide +kernel
private theorem sl_f15_c10 : checkSlopesFastRange 16 8305 = true := by decide +kernel
private theorem sl_f15_c11 : checkSlopesFastRange 16 8321 = true := by decide +kernel
private theorem sl_f15_c12 : checkSlopesFastRange 16 8337 = true := by decide +kernel
private theorem sl_f15_c13 : checkSlopesFastRange 16 8353 = true := by decide +kernel
private theorem sl_f15_c14 : checkSlopesFastRange 16 8369 = true := by decide +kernel
private theorem sl_f15_c15 : checkSlopesFastRange 16 8385 = true := by decide +kernel
private theorem sl_f15_c16 : checkSlopesFastRange 16 8401 = true := by decide +kernel
private theorem sl_f15_c17 : checkSlopesFastRange 16 8417 = true := by decide +kernel
private theorem sl_f15_c18 : checkSlopesFastRange 16 8433 = true := by decide +kernel
private theorem sl_f15_c19 : checkSlopesFastRange 16 8449 = true := by decide +kernel
private theorem sl_f15_c20 : checkSlopesFastRange 16 8465 = true := by decide +kernel
private theorem sl_f15_c21 : checkSlopesFastRange 16 8481 = true := by decide +kernel
private theorem sl_f15_c22 : checkSlopesFastRange 16 8497 = true := by decide +kernel
private theorem sl_f15_c23 : checkSlopesFastRange 16 8513 = true := by decide +kernel
private theorem sl_f15_c24 : checkSlopesFastRange 16 8529 = true := by decide +kernel
private theorem sl_f15_c25 : checkSlopesFastRange 16 8545 = true := by decide +kernel
private theorem sl_f15_c26 : checkSlopesFastRange 16 8561 = true := by decide +kernel
private theorem sl_f15_c27 : checkSlopesFastRange 16 8577 = true := by decide +kernel
private theorem sl_f15_c28 : checkSlopesFastRange 16 8593 = true := by decide +kernel
private theorem sl_f15_c29 : checkSlopesFastRange 16 8609 = true := by decide +kernel
private theorem sl_f15_c30 : checkSlopesFastRange 16 8625 = true := by decide +kernel
private theorem sl_f15_c31 : checkSlopesFastRange 16 8641 = true := by decide +kernel
private theorem sl_f15_c32 : checkSlopesFastRange 16 8657 = true := by decide +kernel
private theorem sl_f15_c33 : checkSlopesFastRange 6 8673 = true := by decide +kernel
private theorem sl_f15 : checkSlopesFastRange 534 8145 = true :=
  (checkSlopesFastRange_append 272 262 8145 (checkSlopesFastRange_append 128 144 8145 (checkSlopesFastRange_append 64 64 8145 (checkSlopesFastRange_append 32 32 8145 (checkSlopesFastRange_append 16 16 8145 sl_f15_c00 sl_f15_c01) (checkSlopesFastRange_append 16 16 8177 sl_f15_c02 sl_f15_c03)) (checkSlopesFastRange_append 32 32 8209 (checkSlopesFastRange_append 16 16 8209 sl_f15_c04 sl_f15_c05) (checkSlopesFastRange_append 16 16 8241 sl_f15_c06 sl_f15_c07))) (checkSlopesFastRange_append 64 80 8273 (checkSlopesFastRange_append 32 32 8273 (checkSlopesFastRange_append 16 16 8273 sl_f15_c08 sl_f15_c09) (checkSlopesFastRange_append 16 16 8305 sl_f15_c10 sl_f15_c11)) (checkSlopesFastRange_append 32 48 8337 (checkSlopesFastRange_append 16 16 8337 sl_f15_c12 sl_f15_c13) (checkSlopesFastRange_append 16 32 8369 sl_f15_c14 (checkSlopesFastRange_append 16 16 8385 sl_f15_c15 sl_f15_c16))))) (checkSlopesFastRange_append 128 134 8417 (checkSlopesFastRange_append 64 64 8417 (checkSlopesFastRange_append 32 32 8417 (checkSlopesFastRange_append 16 16 8417 sl_f15_c17 sl_f15_c18) (checkSlopesFastRange_append 16 16 8449 sl_f15_c19 sl_f15_c20)) (checkSlopesFastRange_append 32 32 8481 (checkSlopesFastRange_append 16 16 8481 sl_f15_c21 sl_f15_c22) (checkSlopesFastRange_append 16 16 8513 sl_f15_c23 sl_f15_c24))) (checkSlopesFastRange_append 64 70 8545 (checkSlopesFastRange_append 32 32 8545 (checkSlopesFastRange_append 16 16 8545 sl_f15_c25 sl_f15_c26) (checkSlopesFastRange_append 16 16 8577 sl_f15_c27 sl_f15_c28)) (checkSlopesFastRange_append 32 38 8609 (checkSlopesFastRange_append 16 16 8609 sl_f15_c29 sl_f15_c30) (checkSlopesFastRange_append 16 22 8641 sl_f15_c31 (checkSlopesFastRange_append 16 6 8657 sl_f15_c32 sl_f15_c33))))))

theorem slopesFast_ok : checkSlopesFastRange N_SEGS 0 = true := by
  have h := checkSlopesFastRange_append 543 534 7602 sl_f14 sl_f15
  have h := checkSlopesFastRange_append 543 1077 7059 sl_f13 h
  have h := checkSlopesFastRange_append 543 1620 6516 sl_f12 h
  have h := checkSlopesFastRange_append 543 2163 5973 sl_f11 h
  have h := checkSlopesFastRange_append 543 2706 5430 sl_f10 h
  have h := checkSlopesFastRange_append 543 3249 4887 sl_f09 h
  have h := checkSlopesFastRange_append 543 3792 4344 sl_f08 h
  have h := checkSlopesFastRange_append 543 4335 3801 sl_f07 h
  have h := checkSlopesFastRange_append 543 4878 3258 sl_f06 h
  have h := checkSlopesFastRange_append 543 5421 2715 sl_f05 h
  have h := checkSlopesFastRange_append 543 5964 2172 sl_f04 h
  have h := checkSlopesFastRange_append 543 6507 1629 sl_f03 h
  have h := checkSlopesFastRange_append 543 7050 1086 sl_f02 h
  have h := checkSlopesFastRange_append 543 7593 543 sl_f01 h
  exact checkSlopesFastRange_append 543 8136 0 sl_f00 h

theorem massSumFast_ok : sumMassFast (N_SEGS - 1) 1 0 = S_NUM := by decide +kernel
theorem e0_pos_ok : 0 < knotInt 0 := by decide +kernel

end Trace86.Cert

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

private theorem kh_f00 : checkKnotsFastRange 543 0 = true := by decide +kernel
private theorem kh_f01 : checkKnotsFastRange 543 543 = true := by decide +kernel
private theorem kh_f02 : checkKnotsFastRange 543 1086 = true := by decide +kernel
private theorem kh_f03 : checkKnotsFastRange 543 1629 = true := by decide +kernel
private theorem kh_f04 : checkKnotsFastRange 543 2172 = true := by decide +kernel
private theorem kh_f05 : checkKnotsFastRange 543 2715 = true := by decide +kernel
private theorem kh_f06 : checkKnotsFastRange 543 3258 = true := by decide +kernel
private theorem kh_f07 : checkKnotsFastRange 543 3801 = true := by decide +kernel
private theorem kh_f08 : checkKnotsFastRange 543 4344 = true := by decide +kernel
private theorem kh_f09 : checkKnotsFastRange 543 4887 = true := by decide +kernel
private theorem kh_f10 : checkKnotsFastRange 543 5430 = true := by decide +kernel
private theorem kh_f11 : checkKnotsFastRange 543 5973 = true := by decide +kernel
private theorem kh_f12 : checkKnotsFastRange 543 6516 = true := by decide +kernel
private theorem kh_f13 : checkKnotsFastRange 543 7059 = true := by decide +kernel
private theorem kh_f14 : checkKnotsFastRange 543 7602 = true := by decide +kernel
private theorem kh_f15 : checkKnotsFastRange 535 8145 = true := by decide +kernel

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

private theorem sl_f00 : checkSlopesFastRange 543 0 = true := by decide +kernel
private theorem sl_f01 : checkSlopesFastRange 543 543 = true := by decide +kernel
private theorem sl_f02 : checkSlopesFastRange 543 1086 = true := by decide +kernel
private theorem sl_f03 : checkSlopesFastRange 543 1629 = true := by decide +kernel
private theorem sl_f04 : checkSlopesFastRange 543 2172 = true := by decide +kernel
private theorem sl_f05 : checkSlopesFastRange 543 2715 = true := by decide +kernel
private theorem sl_f06 : checkSlopesFastRange 543 3258 = true := by decide +kernel
private theorem sl_f07 : checkSlopesFastRange 543 3801 = true := by decide +kernel
private theorem sl_f08 : checkSlopesFastRange 543 4344 = true := by decide +kernel
private theorem sl_f09 : checkSlopesFastRange 543 4887 = true := by decide +kernel
private theorem sl_f10 : checkSlopesFastRange 543 5430 = true := by decide +kernel
private theorem sl_f11 : checkSlopesFastRange 543 5973 = true := by decide +kernel
private theorem sl_f12 : checkSlopesFastRange 543 6516 = true := by decide +kernel
private theorem sl_f13 : checkSlopesFastRange 543 7059 = true := by decide +kernel
private theorem sl_f14 : checkSlopesFastRange 543 7602 = true := by decide +kernel
private theorem sl_f15 : checkSlopesFastRange 534 8145 = true := by decide +kernel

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

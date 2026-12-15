module

public import Trace86.FmmStrictEnergy

@[expose] public section

namespace Trace86.Fmm

open AuxCore

@[inline] def intDivShift99 (x : Int) : Int :=
  match x with
  | Int.ofNat n => Int.ofNat (Nat.shiftRight n 99)
  | Int.negSucc n => Int.negOfNat (Nat.shiftRight (Nat.add n 1) 99)

theorem intDivShift99_eq (x : Int) : intDivShift99 x = intDivPos x S_HALF := by
  have hsh : ∀ n, Nat.shiftRight n 99 = Nat.div n S_HALF := shiftRight99_eq
  unfold intDivShift99 intDivPos
  cases x <;> simp only [hsh]

@[inline] def divSIntShift200 (pos neg : Nat) : Int :=
  match Nat.ble neg pos with
  | true => Int.ofNat (Nat.shiftRight (Nat.sub pos neg) 200)
  | false => Int.negOfNat (Nat.shiftRight (Nat.sub neg pos) 200)

theorem divSIntShift200_eq (pos neg : Nat) : divSIntShift200 pos neg = divSInt pos neg SP2 := by
  have hsh : ∀ n, Nat.shiftRight n 200 = Nat.div n SP2 := shiftRight200_eq
  unfold divSIntShift200 divSInt
  cases Nat.ble neg pos <;> simp only [hsh]

@[inline] def divSIntShift201 (pos neg : Nat) : Int :=
  match Nat.ble neg pos with
  | true => Int.ofNat (Nat.shiftRight (Nat.sub pos neg) 201)
  | false => Int.negOfNat (Nat.shiftRight (Nat.sub neg pos) 201)

theorem divSIntShift201_eq (pos neg : Nat) : divSIntShift201 pos neg = divSInt pos neg SP2_2 := by
  have hsh : ∀ n, Nat.shiftRight n 201 = Nat.div n SP2_2 := shiftRight201_eq
  unfold divSIntShift201 divSInt
  cases Nat.ble neg pos <;> simp only [hsh]

@[inline] def divSIntShift300 (pos neg : Nat) : Int :=
  match Nat.ble neg pos with
  | true => Int.ofNat (Nat.shiftRight (Nat.shiftRight (Nat.sub pos neg) 150) 150)
  | false => Int.negOfNat (Nat.shiftRight (Nat.shiftRight (Nat.sub neg pos) 150) 150)

theorem divSIntShift300_eq (pos neg : Nat) : divSIntShift300 pos neg = divSInt pos neg SP3 := by
  have hsh : ∀ n, Nat.shiftRight (Nat.shiftRight n 150) 150 = Nat.div n SP3 := shiftRight300_eq
  unfold divSIntShift300 divSInt
  cases Nat.ble neg pos <;> simp only [hsh]

def ivShiftPointStrict (x : Iv) (d : Int) : Iv :=
  match x with
  | (a, b) =>
    let d' := d; 
    let a' := (Int.add a d'); 
    let b' := (Int.add b d'); (a', b')

theorem ivShiftPointStrict_eq (x : Iv) (d : Int) : ivShiftPointStrict x d = ivShiftPoint x d := by
  rcases x with ⟨a, b⟩
  simp only [ivShiftPointStrict, ivShiftPoint]

@[inline] def m2lStep1IntStrict (limb sA cBias aPow den : Nat) (negTerm : Bool) : Int :=
  let pos := (Nat.add limb cBias); 
  let neg := (Nat.mul MB_M2L sA); 
  match Nat.ble neg pos with
  | true =>
    let q := Nat.div (Nat.mul aPow (Nat.sub pos neg)) den
    match negTerm with | true => Int.negOfNat q | false => Int.ofNat q
  | false =>
    let q := Nat.div (Nat.mul aPow (Nat.sub neg pos)) den
    match negTerm with | true => Int.ofNat q | false => Int.negOfNat q

theorem m2lStep1IntStrict_eq (limb sA cBias aPow den : Nat) (negTerm : Bool) :
    m2lStep1IntStrict limb sA cBias aPow den negTerm = m2lStep1Int limb sA cBias aPow den negTerm := by
  unfold m2lStep1IntStrict m2lStep1Int
  dsimp only
  cases Nat.ble _ _ <;> cases negTerm <;> rfl

@[inline] def m2lStep1IntShift (limb sA cBias aPow odd tz : Nat) (negTerm : Bool) : Int :=
  let pos := Nat.add limb cBias
  let neg := Nat.mul MB_M2L sA
  match Nat.ble neg pos with
  | true =>
    let q := Nat.div (Nat.shiftRight (Nat.mul aPow (Nat.sub pos neg)) tz) odd
    match negTerm with | true => Int.negOfNat q | false => Int.ofNat q
  | false =>
    let q := Nat.div (Nat.shiftRight (Nat.mul aPow (Nat.sub neg pos)) tz) odd
    match negTerm with | true => Int.ofNat q | false => Int.negOfNat q

theorem m2lStep1IntShift_eq (limb sA cBias aPow odd tz : Nat) (negTerm : Bool) :
    m2lStep1IntShift limb sA cBias aPow odd tz negTerm = m2lStep1Int limb sA cBias aPow (Nat.mul odd (2 ^ tz)) negTerm := by
  unfold m2lStep1IntShift m2lStep1Int
  dsimp only
  cases Nat.ble (Nat.mul MB_M2L sA) (Nat.add limb cBias) <;> cases negTerm <;>
    simp only [div_shiftRight_eq_div_mul]

theorem pow2_194_eq : (2 ^ 194 : Nat) = B_M2L := by decide

theorem div_BM2L_eq (p : Nat) : Nat.shiftRight p 194 = Nat.div p B_M2L := by
  rw [shiftRight_eq_div_pow2, pow2_194_eq]

theorem sub_shiftLeft_div_BM2L (p : Nat) :
    Nat.sub p (Nat.shiftLeft (Nat.div p B_M2L) 194) = Nat.mod p B_M2L := by
  rw [← div_BM2L_eq, sub_shiftLeft_shiftRight_eq_mod, pow2_194_eq]

theorem pow2_194_6_eq : (2 ^ 194 : Nat) ^ 6 = B_M2L_6 := by
  rw [pow2_194_eq]; decide

theorem div_BM2L6_eq (p : Nat) : Nat.shiftRight p 1164 = Nat.div p B_M2L_6 := by
  rw [← pow2_194_6_eq]; exact shiftRight_mul_eq_div_pow p 194 6

def panelTail9NatStrict (wBN rhoHi : Nat) : Nat :=
  match Nat.ble rhoHi S with
  | false => 0
  | true =>
    let rp2 := (Nat.shiftRight (Nat.add (Nat.mul rhoHi rhoHi) Sm1) 100); 
    let rp3 := (Nat.shiftRight (Nat.add (Nat.mul rp2 rhoHi) Sm1) 100); 
    let rp6 := (Nat.shiftRight (Nat.add (Nat.mul rp3 rp3) Sm1) 100); 
    let rp9 := (Nat.shiftRight (Nat.add (Nat.mul rp6 rp3) Sm1) 100); 
    let wr := (Nat.shiftRight (Nat.add (Nat.mul wBN rp9) Sm1) 100); 
    let tDen := (Nat.mul 9 (Nat.sub S rhoHi)); 
    Nat.div (Nat.add (Nat.mul wr S) (Nat.sub tDen 1)) tDen

theorem panelTail9NatStrict_eq (wBN rhoHi : Nat) :
    panelTail9NatStrict wBN rhoHi = panelTail9Nat wBN rhoHi := by
  have hsh : ∀ n, Nat.shiftRight n 100 = Nat.div n S := shiftRight100_eq
  unfold panelTail9NatStrict panelTail9Nat
  cases Nat.ble rhoHi S <;> simp only [hsh]

def panelTail15NatStrict (wBN rhoHi : Nat) : Nat :=
  match Nat.ble rhoHi S with
  | false => 0
  | true =>
    let rp2 := (Nat.shiftRight (Nat.add (Nat.mul rhoHi rhoHi) Sm1) 100); 
    let rp3 := (Nat.shiftRight (Nat.add (Nat.mul rp2 rhoHi) Sm1) 100); 
    let rp6 := (Nat.shiftRight (Nat.add (Nat.mul rp3 rp3) Sm1) 100); 
    let rp12 := (Nat.shiftRight (Nat.add (Nat.mul rp6 rp6) Sm1) 100); 
    let rp := (Nat.shiftRight (Nat.add (Nat.mul rp12 rp3) Sm1) 100); 
    let wr := (Nat.shiftRight (Nat.add (Nat.mul wBN rp) Sm1) 100); 
    let tDen := (Nat.mul 15 (Nat.sub S rhoHi)); 
    Nat.div (Nat.add (Nat.mul wr S) (Nat.sub tDen 1)) tDen

theorem panelTail15NatStrict_eq (wBN rhoHi : Nat) :
    panelTail15NatStrict wBN rhoHi = panelTail15Nat wBN rhoHi := by
  have hsh : ∀ n, Nat.shiftRight n 100 = Nat.div n S := shiftRight100_eq
  unfold panelTail15NatStrict panelTail15Nat
  cases Nat.ble rhoHi S <;> simp only [hsh]

@[inline] def biasScaled1IntStrict (factDiv bPow : Nat) (neg : Bool) (lo : Int) : Nat × Nat :=
  match lo with
  | Int.ofNat n =>
    let mag := (Nat.shiftRight (Nat.mul (Nat.mul factDiv bPow) n) 100); 
    match neg with
    | false => (Nat.sub mag MA_M2L, Nat.add MA_M2L mag)
    | true => (Nat.sub mag MA_M2L, Nat.sub MA_M2L mag)
  | Int.negSucc n =>
    let mag := (Nat.shiftRight (Nat.mul (Nat.mul factDiv bPow) (Nat.add n 1)) 100); 
    match neg with
    | false => (Nat.sub mag MA_M2L, Nat.sub MA_M2L mag)
    | true => (Nat.sub mag MA_M2L, Nat.add MA_M2L mag)

theorem biasScaled1IntStrict_eq (factDiv bPow : Nat) (neg : Bool) (lo : Int) :
    biasScaled1IntStrict factDiv bPow neg lo = biasScaled1Int factDiv bPow neg lo := by
  have hsh : ∀ n, Nat.shiftRight n 100 = Nat.div n S := shiftRight100_eq
  unfold biasScaled1IntStrict biasScaled1Int
  cases lo <;> simp only [hsh] <;> cases neg <;> rfl

def pack14Panel1IntStrict (b1 : Nat) (negB : Bool) (MB : List Iv) :
    Nat × Nat × Int × Int × Int × List Nat :=
  match MB with
  | [(l0, h0), (l1, h1), (l2, h2), (l3, h3), (l4, h4), (l5, h5), (l6, h6), (l7, h7),
     (l8, h8), (l9, h9), (l10, h10), (l11, h11), (l12, h12), (l13, h13), (l14, h14)] =>
    let w0 := (Int.sub h0 l0); 
    let sumW := Int.add w0 (Int.add (Int.sub h1 l1) (Int.add (Int.sub h2 l2)
      (Int.add (Int.sub h3 l3) (Int.add (Int.sub h4 l4) (Int.add (Int.sub h5 l5)
      (Int.add (Int.sub h6 l6) (Int.add (Int.sub h7 l7) (Int.add (Int.sub h8 l8)
      (Int.add (Int.sub h9 l9) (Int.add (Int.sub h10 l10) (Int.add (Int.sub h11 l11)
      (Int.add (Int.sub h12 l12) (Int.add (Int.sub h13 l13) (Int.sub h14 l14))))))))))))))
    let b2 := (Nat.shiftRight (Nat.mul b1 b1) 100); 
    let b3 := (Nat.shiftRight (Nat.mul b2 b1) 100); 
    let b4 := (Nat.shiftRight (Nat.mul b3 b1) 100); 
    let b5 := (Nat.shiftRight (Nat.mul b4 b1) 100); 
    let b6 := (Nat.shiftRight (Nat.mul b5 b1) 100); 
    let b7 := (Nat.shiftRight (Nat.mul b6 b1) 100); 
    let b8 := (Nat.shiftRight (Nat.mul b7 b1) 100); 
    let b9 := (Nat.shiftRight (Nat.mul b8 b1) 100); 
    let b10 := (Nat.shiftRight (Nat.mul b9 b1) 100); 
    let b11 := (Nat.shiftRight (Nat.mul b10 b1) 100); 
    let b12 := (Nat.shiftRight (Nat.mul b11 b1) 100); 
    let b13 := (Nat.shiftRight (Nat.mul b12 b1) 100); 
    let b14 := (Nat.shiftRight (Nat.mul b13 b1) 100); 
    let _fp1 := (biasScaled0Int 87178291200 l0); let bd0 := _fp1.1; let q0 := _fp1.2; 
    let _fp2 := (biasScaled1IntStrict 87178291200 b1 negB l1); let bd1 := _fp2.1; let q1 := _fp2.2; 
    let _fp3 := (biasScaled1IntStrict 43589145600 b2 false l2); let bd2 := _fp3.1; let q2 := _fp3.2; 
    let _fp4 := (biasScaled1IntStrict 14529715200 b3 negB l3); let bd3 := _fp4.1; let q3 := _fp4.2; 
    let _fp5 := (biasScaled1IntStrict 3632428800 b4 false l4); let bd4 := _fp5.1; let q4 := _fp5.2; 
    let _fp6 := (biasScaled1IntStrict 726485760 b5 negB l5); let bd5 := _fp6.1; let q5 := _fp6.2; 
    let _fp7 := (biasScaled1IntStrict 121080960 b6 false l6); let bd6 := _fp7.1; let q6 := _fp7.2; 
    let _fp8 := (biasScaled1IntStrict 17297280 b7 negB l7); let bd7 := _fp8.1; let q7 := _fp8.2; 
    let _fp9 := (biasScaled1IntStrict 2162160 b8 false l8); let bd8 := _fp9.1; let q8 := _fp9.2; 
    let _fp10 := (biasScaled1IntStrict 240240 b9 negB l9); let bd9 := _fp10.1; let q9 := _fp10.2; 
    let _fp11 := (biasScaled1IntStrict 24024 b10 false l10); let bd10 := _fp11.1; let q10 := _fp11.2; 
    let _fp12 := (biasScaled1IntStrict 2184 b11 negB l11); let bd11 := _fp12.1; let q11 := _fp12.2; 
    let _fp13 := (biasScaled1IntStrict 182 b12 false l12); let bd12 := _fp13.1; let q12 := _fp13.2; 
    let _fp14 := (biasScaled1IntStrict 14 b13 negB l13); let bd13 := _fp14.1; let q13 := _fp14.2; 
    let _fp15 := (biasScaled1IntStrict 1 b14 false l14); let bd14 := _fp15.1; let q14 := _fp15.2; 
    let bad := Nat.add bd0 (Nat.add bd1 (Nat.add bd2 (Nat.add bd3 (Nat.add bd4 (Nat.add bd5
      (Nat.add bd6 (Nat.add bd7 (Nat.add bd8 (Nat.add bd9 (Nat.add bd10 (Nat.add bd11
      (Nat.add bd12 (Nat.add bd13 bd14)))))))))))))
    let c0Pos := Nat.add q1 (Nat.add (Nat.mul 2 q3) (Nat.add (Nat.mul 24 q5)
      (Nat.add (Nat.mul 720 q7) (Nat.add (Nat.mul 40320 q9)
      (Nat.add (Nat.mul 3628800 q11) (Nat.mul 479001600 q13))))))
    let c0Neg := Nat.add q2 (Nat.add (Nat.mul 6 q4) (Nat.add (Nat.mul 120 q6)
      (Nat.add (Nat.mul 5040 q8) (Nat.add (Nat.mul 362880 q10)
      (Nat.add (Nat.mul 39916800 q12) (Nat.mul 6227020800 q14))))))
    let neg2C0Ser := divSInt c0Neg (Nat.add c0Pos 33024423146212128870713982364367941398653590733880033280) 43589145600
    let pv := Nat.add q0 (Nat.mul B_M2L (Nat.add q1 (Nat.mul B_M2L (Nat.add q2 (Nat.mul B_M2L
      (Nat.add q3 (Nat.mul B_M2L (Nat.add q4 (Nat.mul B_M2L (Nat.add q5 (Nat.mul B_M2L
      (Nat.add q6 (Nat.mul B_M2L (Nat.add q7 (Nat.mul B_M2L (Nat.add q8 (Nat.mul B_M2L
      (Nat.add q9 (Nat.mul B_M2L (Nat.add q10 (Nat.mul B_M2L (Nat.add q11 (Nat.mul B_M2L
      (Nat.add q12 (Nat.mul B_M2L q13)))))))))))))))))))))))))
    let s1 := (Nat.add q0 q1); 
    let s2 := (Nat.add s1 q2); 
    let s3 := (Nat.add s2 q3); 
    let s4 := (Nat.add s3 q4); 
    let s5 := (Nat.add s4 q5); 
    let s6 := (Nat.add s5 q6); 
    let s7 := (Nat.add s6 q7); 
    let s8 := (Nat.add s7 q8); 
    let s9 := (Nat.add s8 q9); 
    let s10 := (Nat.add s9 q10); 
    let s11 := (Nat.add s10 q11); 
    let s12 := (Nat.add s11 q12); 
    let s13 := (Nat.add s12 q13); 
    (bad, pv, neg2C0Ser, w0, sumW, [q0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13])
  | _ => (1, 0, 0, 0, 0, [])

theorem pack14Panel1IntStrict_eq (b1 : Nat) (negB : Bool) (MB : List Iv) :
    pack14Panel1IntStrict b1 negB MB = pack14Panel1Int b1 negB MB := by
  have hsh : ∀ n, Nat.shiftRight n 100 = Nat.div n S := shiftRight100_eq
  have hbias : biasScaled1IntStrict = biasScaled1Int :=
    funext fun a => funext fun b => funext fun c => funext fun d => biasScaled1IntStrict_eq a b c d
  unfold pack14Panel1IntStrict pack14Panel1Int
  rcases MB with _ | ⟨⟨_, _⟩, MB⟩; · rfl
  rcases MB with _ | ⟨⟨_, _⟩, MB⟩; · rfl
  rcases MB with _ | ⟨⟨_, _⟩, MB⟩; · rfl
  rcases MB with _ | ⟨⟨_, _⟩, MB⟩; · rfl
  rcases MB with _ | ⟨⟨_, _⟩, MB⟩; · rfl
  rcases MB with _ | ⟨⟨_, _⟩, MB⟩; · rfl
  rcases MB with _ | ⟨⟨_, _⟩, MB⟩; · rfl
  rcases MB with _ | ⟨⟨_, _⟩, MB⟩; · rfl
  rcases MB with _ | ⟨⟨_, _⟩, MB⟩; · rfl
  rcases MB with _ | ⟨⟨_, _⟩, MB⟩; · rfl
  rcases MB with _ | ⟨⟨_, _⟩, MB⟩; · rfl
  rcases MB with _ | ⟨⟨_, _⟩, MB⟩; · rfl
  rcases MB with _ | ⟨⟨_, _⟩, MB⟩; · rfl
  rcases MB with _ | ⟨⟨_, _⟩, MB⟩; · rfl
  rcases MB with _ | ⟨⟨_, _⟩, MB⟩; · rfl
  rcases MB with _ | ⟨_, _⟩
  · rw [hbias]; simp only [hsh]
  · rfl

def unpack8Panel1IntStrict (a1 : Nat) (negB : Bool) (pL0 : Nat) (sAs : List Nat) (r0 : Iv) (lTail : List Iv) : Option LocalPoly :=
  match sAs with
  | [_, _, _, _, _, _, sA6, sA7, sA8, sA9, sA10, sA11, sA12, sA13] =>
    match lTail with
    | [l1, l2, l3, l4, l5, l6, l7, l8] =>
      let a2 := Nat.shiftRight (Nat.mul a1 a1) 100
      let a3 := Nat.shiftRight (Nat.mul a2 a1) 100
      let a4 := Nat.shiftRight (Nat.mul a3 a1) 100
      let a5 := Nat.shiftRight (Nat.mul a4 a1) 100
      let a6 := Nat.shiftRight (Nat.mul a5 a1) 100
      let a7 := Nat.shiftRight (Nat.mul a6 a1) 100
      let a8 := Nat.shiftRight (Nat.mul a7 a1) 100
      let p0 := Nat.shiftRight pL0 1164
      let p1 := Nat.shiftRight p0 194
      let r8 := ivShiftPointStrict l8 (m2lStep1IntShift (Nat.sub p0 (Nat.shiftLeft p1 194)) sA6 33024426685786406781494487388917145633401528963091660800 a8 13408770375 117 true)
      let p2 := Nat.shiftRight p1 194
      let r7 := ivShiftPointStrict l7 (m2lStep1IntShift (Nat.sub p1 (Nat.shiftLeft p2 194)) sA7 33024422575313051788330029941053553618855536180781383680 a7 13408770375 114 negB)
      let p3 := Nat.shiftRight p2 194
      let r6 := ivShiftPointStrict l6 (m2lStep1IntShift (Nat.sub p2 (Nat.shiftLeft p3 194)) sA8 33024423260391944287190772849030818954613201644499763200 a6 1915538625 114 true)
      let p4 := Nat.shiftRight p3 194
      let r5 := ivShiftPointStrict l5 (m2lStep1IntShift (Nat.sub p3 (Nat.shiftLeft p4 194)) sA9 33024423123376165787418624267435365887461668551756087296 a5 638512875 113 negB)
      let p5 := Nat.shiftRight p4 194
      let r4 := ivShiftPointStrict l4 (m2lStep1IntShift (Nat.sub p4 (Nat.shiftLeft p5 194)) sA10 33024423157630110412361661412834229154249551824942006272 a4 127702575 113 true)
      let p6 := Nat.shiftRight p5 194
      let r3 := ivShiftPointStrict l3 (m2lStep1IntShift (Nat.sub p5 (Nat.shiftLeft p6 194)) sA11 33024423146212128870713982364367941398653590733880033280 a3 127702575 111 negB)
      let p7 := Nat.shiftRight p6 194
      let r2 := ivShiftPointStrict l2 (m2lStep1IntShift (Nat.sub p6 (Nat.shiftLeft p7 194)) sA12 33024423151921119641537821888601085276451571279411019776 a2 42567525 111 true)
      let p8 := Nat.shiftRight p7 194
      let r1 := ivShiftPointStrict l1 (m2lStep1IntShift (Nat.sub p7 (Nat.shiftLeft p8 194)) sA13 33024423146212128870713982364367941398653590733880033280 a1 42567525 110 negB)
      some [r0, r1, r2, r3, r4, r5, r6, r7, r8]
    | _ => none
  | _ => none

theorem unpack8Panel1IntStrict_eq (a1 : Nat) (negB : Bool) (pL : Nat) (sAs : List Nat) (r0 : Iv) (lTail : List Iv) :
    unpack8Panel1IntStrict a1 negB pL sAs r0 lTail = unpack8Panel1Int a1 negB pL sAs r0 lTail := by
  have hsh : ∀ n, Nat.shiftRight n 100 = Nat.div n S := shiftRight100_eq
  have hiv : ivShiftPointStrict = ivShiftPoint := funext fun x => funext fun d => ivShiftPointStrict_eq x d
  unfold unpack8Panel1IntStrict unpack8Panel1Int
  rcases sAs with _ | ⟨_, sAs⟩; · rfl
  rcases sAs with _ | ⟨_, sAs⟩; · rfl
  rcases sAs with _ | ⟨_, sAs⟩; · rfl
  rcases sAs with _ | ⟨_, sAs⟩; · rfl
  rcases sAs with _ | ⟨_, sAs⟩; · rfl
  rcases sAs with _ | ⟨_, sAs⟩; · rfl
  rcases sAs with _ | ⟨_, sAs⟩; · rfl
  rcases sAs with _ | ⟨_, sAs⟩; · rfl
  rcases sAs with _ | ⟨_, sAs⟩; · rfl
  rcases sAs with _ | ⟨_, sAs⟩; · rfl
  rcases sAs with _ | ⟨_, sAs⟩; · rfl
  rcases sAs with _ | ⟨_, sAs⟩; · rfl
  rcases sAs with _ | ⟨_, sAs⟩; · rfl
  rcases sAs with _ | ⟨_, sAs⟩; · rfl
  rcases sAs with _ | ⟨_, _⟩
  · rcases lTail with _ | ⟨_, lTail⟩; · rfl
    rcases lTail with _ | ⟨_, lTail⟩; · rfl
    rcases lTail with _ | ⟨_, lTail⟩; · rfl
    rcases lTail with _ | ⟨_, lTail⟩; · rfl
    rcases lTail with _ | ⟨_, lTail⟩; · rfl
    rcases lTail with _ | ⟨_, lTail⟩; · rfl
    rcases lTail with _ | ⟨_, lTail⟩; · rfl
    rcases lTail with _ | ⟨_, lTail⟩; · rfl
    rcases lTail with _ | ⟨_, _⟩
    · rw [hiv]; simp only [m2lStep1IntShift_eq, div_BM2L6_eq, div_BM2L_eq, sub_shiftLeft_div_BM2L, hsh]; try rfl
    · rfl
  · rfl

def unpack14Panel1IntStrict (a1 : Nat) (negB : Bool) (pL0 : Nat) (sAs : List Nat) (r0 : Iv) (lTail : List Iv) : Option LocalPoly :=
  match sAs with
  | [sA0, sA1, sA2, sA3, sA4, sA5, sA6, sA7, sA8, sA9, sA10, sA11, sA12, sA13] =>
    match lTail with
    | [l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14] =>
      let a2 := Nat.shiftRight (Nat.mul a1 a1) 100
      let a3 := Nat.shiftRight (Nat.mul a2 a1) 100
      let a4 := Nat.shiftRight (Nat.mul a3 a1) 100
      let a5 := Nat.shiftRight (Nat.mul a4 a1) 100
      let a6 := Nat.shiftRight (Nat.mul a5 a1) 100
      let a7 := Nat.shiftRight (Nat.mul a6 a1) 100
      let a8 := Nat.shiftRight (Nat.mul a7 a1) 100
      let a9 := Nat.shiftRight (Nat.mul a8 a1) 100
      let a10 := Nat.shiftRight (Nat.mul a9 a1) 100
      let a11 := Nat.shiftRight (Nat.mul a10 a1) 100
      let a12 := Nat.shiftRight (Nat.mul a11 a1) 100
      let a13 := Nat.shiftRight (Nat.mul a12 a1) 100
      let a14 := Nat.shiftRight (Nat.mul a13 a1) 100
      let p0 := pL0
      let p1 := Nat.shiftRight p0 194
      let r14 := ivShiftPointStrict l14 (m2lStep1IntShift (Nat.sub p0 (Nat.shiftLeft p1 194)) sA0 35550004276928081853261890976440683055016799955111116800 a14 1811994184625625 121 true)
      let p2 := Nat.shiftRight p1 194
      let r13 := ivShiftPointStrict l13 (m2lStep1IntShift (Nat.sub p1 (Nat.shiftLeft p2 194)) sA1 32815388563318229403010976285945245896938584573948723200 a13 258856312089375 120 negB)
      let p3 := Nat.shiftRight p2 194
      let r12 := ivShiftPointStrict l12 (m2lStep1IntShift (Nat.sub p2 (Nat.shiftLeft p3 194)) sA2 33043273206119050440531885843486532326778435855712256000 a12 19912024006875 120 true)
      let p4 := Nat.shiftRight p3 194
      let r11 := ivShiftPointStrict l11 (m2lStep1IntShift (Nat.sub p3 (Nat.shiftLeft p4 194)) sA3 33022556420409884891666348610982779014974813011915571200 a11 6637341335625 118 negB)
      let p5 := Nat.shiftRight p4 194
      let r10 := ivShiftPointStrict l10 (m2lStep1IntShift (Nat.sub p4 (Nat.shiftLeft p5 194)) sA4 33024628098980801446552902334233154346155175296295239680 a10 603394666875 118 true)
      let p6 := Nat.shiftRight p5 194
      let r9 := ivShiftPointStrict l9 (m2lStep1IntShift (Nat.sub p5 (Nat.shiftLeft p6 194)) sA5 33024397912472921829343285253872001531579579486919720960 a9 120678933375 117 negB)
      let p7 := Nat.shiftRight p6 194
      let r8 := ivShiftPointStrict l8 (m2lStep1IntShift (Nat.sub p6 (Nat.shiftLeft p7 194)) sA6 33024426685786406781494487388917145633401528963091660800 a8 13408770375 117 true)
      let p8 := Nat.shiftRight p7 194
      let r7 := ivShiftPointStrict l7 (m2lStep1IntShift (Nat.sub p7 (Nat.shiftLeft p8 194)) sA7 33024422575313051788330029941053553618855536180781383680 a7 13408770375 114 negB)
      let p9 := Nat.shiftRight p8 194
      let r6 := ivShiftPointStrict l6 (m2lStep1IntShift (Nat.sub p8 (Nat.shiftLeft p9 194)) sA8 33024423260391944287190772849030818954613201644499763200 a6 1915538625 114 true)
      let p10 := Nat.shiftRight p9 194
      let r5 := ivShiftPointStrict l5 (m2lStep1IntShift (Nat.sub p9 (Nat.shiftLeft p10 194)) sA9 33024423123376165787418624267435365887461668551756087296 a5 638512875 113 negB)
      let p11 := Nat.shiftRight p10 194
      let r4 := ivShiftPointStrict l4 (m2lStep1IntShift (Nat.sub p10 (Nat.shiftLeft p11 194)) sA10 33024423157630110412361661412834229154249551824942006272 a4 127702575 113 true)
      let p12 := Nat.shiftRight p11 194
      let r3 := ivShiftPointStrict l3 (m2lStep1IntShift (Nat.sub p11 (Nat.shiftLeft p12 194)) sA11 33024423146212128870713982364367941398653590733880033280 a3 127702575 111 negB)
      let p13 := Nat.shiftRight p12 194
      let r2 := ivShiftPointStrict l2 (m2lStep1IntShift (Nat.sub p12 (Nat.shiftLeft p13 194)) sA12 33024423151921119641537821888601085276451571279411019776 a2 42567525 111 true)
      let p14 := Nat.shiftRight p13 194
      let r1 := ivShiftPointStrict l1 (m2lStep1IntShift (Nat.sub p13 (Nat.shiftLeft p14 194)) sA13 33024423146212128870713982364367941398653590733880033280 a1 42567525 110 negB)
      some [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14]
    | _ => none
  | _ => none

theorem unpack14Panel1IntStrict_eq (a1 : Nat) (negB : Bool) (pL : Nat) (sAs : List Nat) (r0 : Iv) (lTail : List Iv) :
    unpack14Panel1IntStrict a1 negB pL sAs r0 lTail = unpack14Panel1Int a1 negB pL sAs r0 lTail := by
  have hsh : ∀ n, Nat.shiftRight n 100 = Nat.div n S := shiftRight100_eq
  have hiv : ivShiftPointStrict = ivShiftPoint := funext fun x => funext fun d => ivShiftPointStrict_eq x d
  unfold unpack14Panel1IntStrict unpack14Panel1Int
  rcases sAs with _ | ⟨_, sAs⟩; · rfl
  rcases sAs with _ | ⟨_, sAs⟩; · rfl
  rcases sAs with _ | ⟨_, sAs⟩; · rfl
  rcases sAs with _ | ⟨_, sAs⟩; · rfl
  rcases sAs with _ | ⟨_, sAs⟩; · rfl
  rcases sAs with _ | ⟨_, sAs⟩; · rfl
  rcases sAs with _ | ⟨_, sAs⟩; · rfl
  rcases sAs with _ | ⟨_, sAs⟩; · rfl
  rcases sAs with _ | ⟨_, sAs⟩; · rfl
  rcases sAs with _ | ⟨_, sAs⟩; · rfl
  rcases sAs with _ | ⟨_, sAs⟩; · rfl
  rcases sAs with _ | ⟨_, sAs⟩; · rfl
  rcases sAs with _ | ⟨_, sAs⟩; · rfl
  rcases sAs with _ | ⟨_, sAs⟩; · rfl
  rcases sAs with _ | ⟨_, _⟩
  · rcases lTail with _ | ⟨_, lTail⟩; · rfl
    rcases lTail with _ | ⟨_, lTail⟩; · rfl
    rcases lTail with _ | ⟨_, lTail⟩; · rfl
    rcases lTail with _ | ⟨_, lTail⟩; · rfl
    rcases lTail with _ | ⟨_, lTail⟩; · rfl
    rcases lTail with _ | ⟨_, lTail⟩; · rfl
    rcases lTail with _ | ⟨_, lTail⟩; · rfl
    rcases lTail with _ | ⟨_, lTail⟩; · rfl
    rcases lTail with _ | ⟨_, lTail⟩; · rfl
    rcases lTail with _ | ⟨_, lTail⟩; · rfl
    rcases lTail with _ | ⟨_, lTail⟩; · rfl
    rcases lTail with _ | ⟨_, lTail⟩; · rfl
    rcases lTail with _ | ⟨_, lTail⟩; · rfl
    rcases lTail with _ | ⟨_, lTail⟩; · rfl
    rcases lTail with _ | ⟨_, _⟩
    · rw [hiv]; simp only [m2lStep1IntShift_eq, div_BM2L_eq, sub_shiftLeft_div_BM2L, hsh]; try rfl
    · rfl
  · rfl

def addM2L14Panel1IntCoreThrStrict (thr ad wBN rhoHi tail a1 b1 : Nat) (negB : Bool)
    (l0 : Iv) (lTail MB : List Iv) : Option LocalPoly :=
  match pack14Panel1IntStrict b1 negB MB with
  | (bad, pv, neg2C0Ser, w0, sumW, sAs) =>
    match Nat.beq bad 0 with
    | false => none
    | true =>
      match logDivBiasedS ad with
      | (lg1, lg2) =>
        
        let dLg := Nat.sub lg2 lg1
        let m0Lo := (MB.headD ivZero).1
        let neg2Log := intDivShift99 (Int.mul (Int.sub (Int.ofNat LOG_BIAS) (Int.ofNat lg1)) m0Lo)
        let wBNc := (Nat.shiftRight (Nat.add wBN Sm1) 100); 
        let eM := Int.add sumW (Int.ofNat (Nat.add (Nat.mul 28 wBNc) 1))
        let errBase := Int.add (Int.mul 5134 eM) (Int.add (Int.mul 258 w0)
          (Int.ofNat (Nat.add (Nat.add (Nat.mul 60408 wBNc) (Nat.mul 2 (Nat.mul wBNc dLg))) 34)))
        let c0Delta := (Int.add neg2Log neg2C0Ser); 
        match l0 with
        | (l0a, l0b) =>
          match lTail with
          | [_, _, _, _, _, _, _, _] =>
            let tail9 := (panelTail9NatStrict wBN rhoHi); 
            match Nat.ble tail9 thr with
            | true =>
              let errTot := (Int.add errBase (Int.ofNat (Nat.mul 2 tail9))); 
              let r0 := (Int.sub (Int.add l0a c0Delta) errTot, Int.add (Int.add l0b c0Delta) errTot); 
              unpack8Panel1IntStrict a1 negB (Nat.mul pv m2lPacked) sAs r0 lTail
            | false =>
              let errTot := (Int.add errBase (Int.ofNat (Nat.mul 2 tail))); 
              let r0 := (Int.sub (Int.add l0a c0Delta) errTot, Int.add (Int.add l0b c0Delta) errTot); 
              unpack14Panel1IntStrict a1 negB (Nat.mul pv m2lPacked) sAs r0 (lTail ++ [ivZero, ivZero, ivZero, ivZero, ivZero, ivZero])
          | _ =>
            let errTot := (Int.add errBase (Int.ofNat (Nat.mul 2 tail))); 
            let r0 := (Int.sub (Int.add l0a c0Delta) errTot, Int.add (Int.add l0b c0Delta) errTot); 
            unpack14Panel1IntStrict a1 negB (Nat.mul pv m2lPacked) sAs r0 lTail

theorem addM2L14Panel1IntCoreThrStrict_eq (thr ad wBN rhoHi tail a1 b1 : Nat) (negB : Bool)
    (l0 : Iv) (lTail MB : List Iv) :
    addM2L14Panel1IntCoreThrStrict thr ad wBN rhoHi tail a1 b1 negB l0 lTail MB =
    addM2L14Panel1IntCoreThr thr ad wBN rhoHi tail a1 b1 negB l0 lTail MB := by
  have hsh : ∀ n, Nat.shiftRight n 100 = Nat.div n S := shiftRight100_eq
  rcases l0 with ⟨l0a, l0b⟩
  unfold addM2L14Panel1IntCoreThrStrict addM2L14Panel1IntCoreThr
  rw [pack14Panel1IntStrict_eq]
  cases pack14Panel1Int b1 negB MB with
  | mk bad rest =>
    rcases rest with ⟨pv, neg2C0Ser, w0, sumW, sAs⟩
    dsimp only
    cases Nat.beq bad 0 with
    | false => rfl
    | true =>
      dsimp only
      rw [logDivBiasedS_eq_S]
      cases logDivBiased ad S with
      | mk lg1 lg2 =>
        dsimp only
        simp only [intDivShift99_eq, panelTail9NatStrict_eq, unpack8Panel1IntStrict_eq, unpack14Panel1IntStrict_eq, hsh]
        split
        · cases Nat.ble (panelTail9Nat wBN rhoHi) thr <;> rfl
        · split
          · exfalso; grind
          · rfl

def hkAcc4ToPoly4Strict (hPN hSq h3 h4 h5 : Nat) (a : HkAcc4) : Poly4 :=
  match a with
  | ((c01, c021, c0221, c0222),
     (c11, c121, c1221, c1222),
     (c21, c221, c2221, c2222),
     (c31, c32), (c41, c42),
     (er1, er21, er221, er222), ep) =>
    let k0 := divSIntShift300 (Nat.add c01 (Nat.mul BIAS_34 c0221))
                              (Nat.add c021 (Nat.mul BIAS_34 c0222))
    let k1 := divSIntShift300 (Nat.mul hPN (Nat.add c11 (Nat.mul BIAS_1 c1221)))
                              (Nat.mul hPN (Nat.add c121 (Nat.mul BIAS_1 c1222)))
    let k2 := divSIntShift300 (Nat.mul hSq (Nat.add c21 (Nat.mul BIAS_HALF c2221)))
                              (Nat.mul hSq (Nat.add c221 (Nat.mul BIAS_HALF c2222)))
    let k3 := divSInt (Nat.mul h3 c31) (Nat.mul h3 c32) SP3_6
    let k4 := divSInt (Nat.mul h4 c41) (Nat.mul h4 c42) SP4_24
    let e1 := Nat.shiftRight (Nat.shiftRight (Nat.add (Nat.mul 2 er1) SP3m1) 150) 150
    let e2 := Nat.div (Nat.add (Nat.mul h5 (Nat.add er21 er222)) SP5_60m1) SP5_60
    let e3 := Nat.mul 17690 er221
    let e4 := Nat.add er222 5
    let hkErr := Nat.add (Nat.add e1 e2) (Nat.add e3 e4)
    poly4AddPointErr ep k0 k1 k2 k3 k4 hkErr

theorem hkAcc4ToPoly4Strict_eq (hPN hSq h3 h4 h5 : Nat) (a : HkAcc4) :
    hkAcc4ToPoly4Strict hPN hSq h3 h4 h5 a = hkAcc4ToPoly4 hPN hSq h3 h4 h5 a := by
  have hsh : ∀ n, Nat.shiftRight (Nat.shiftRight n 150) 150 = Nat.div n SP3 := shiftRight300_eq
  rcases a with ⟨⟨c01, c021, c0221, c0222⟩, ⟨c11, c121, c1221, c1222⟩,
    ⟨c21, c221, c2221, c2222⟩, ⟨c31, c32⟩, ⟨c41, c42⟩, ⟨er1, er21, er221, er222⟩, ep⟩
  simp only [hkAcc4ToPoly4Strict, hkAcc4ToPoly4, divSIntShift300_eq, hsh]

def hdAcc4ToPoly4Strict (hPN hSq h3 h4 h5 : Nat) (a : HdAcc4) : Poly4 :=
  match a with
  | ((c01, c021, c0221, c0222),
     (c11, c121, c1221, c1222),
     (c21, c22), (c31, c32), (c41, c42),
     (er1, er21, er221, er222), ep) =>
    let d0 := divSIntShift200 (Nat.add c01 (Nat.mul BIAS_1 c0221))
                              (Nat.add c021 (Nat.mul BIAS_1 c0222))
    let d1 := divSIntShift200 (Nat.mul hPN (Nat.add c11 (Nat.mul LOG_BIAS c1221)))
                              (Nat.mul hPN (Nat.add c121 (Nat.mul LOG_BIAS c1222)))
    let d2 := divSIntShift201 (Nat.mul hSq c21) (Nat.mul hSq c22)
    let d3 := divSInt (Nat.mul h3 c31) (Nat.mul h3 c32) SP3_6
    let d4 := divSInt (Nat.mul h4 c41) (Nat.mul h4 c42) SP4_12
    let e1 := Nat.shiftRight (Nat.add (Nat.mul 2 er1) SP2m1) 200
    let e2 := Nat.div (Nat.add (Nat.mul h5 (Nat.add er21 er222)) SP5_20m1) SP5_20
    let e3 := Nat.mul 2131 er221
    let e4 := Nat.add er222 5
    let hdErr := Nat.add (Nat.add e1 e2) (Nat.add e3 e4)
    poly4AddPointErr ep d0 d1 d2 d3 d4 hdErr

theorem hdAcc4ToPoly4Strict_eq (hPN hSq h3 h4 h5 : Nat) (a : HdAcc4) :
    hdAcc4ToPoly4Strict hPN hSq h3 h4 h5 a = hdAcc4ToPoly4 hPN hSq h3 h4 h5 a := by
  have hsh : ∀ n, Nat.shiftRight n 200 = Nat.div n SP2 := shiftRight200_eq
  rcases a with ⟨⟨c01, c021, c0221, c0222⟩, ⟨c11, c121, c1221, c1222⟩,
    ⟨c21, c22⟩, ⟨c31, c32⟩, ⟨c41, c42⟩, ⟨er1, er21, er221, er222⟩, ep⟩
  simp only [hdAcc4ToPoly4Strict, hdAcc4ToPoly4, divSIntShift200_eq, divSIntShift201_eq, hsh]

end Trace86.Fmm

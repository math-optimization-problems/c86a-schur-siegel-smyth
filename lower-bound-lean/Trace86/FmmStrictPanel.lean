module

public import Trace86.FmmStrictPanelM2L

@[expose] public section

namespace Trace86.Fmm

open AuxCore

@[inline] def m2lStep1Int8Strict (limb sA cBias aPow den : Nat) (negTerm : Bool) : Int :=
  let pos := (Nat.add limb cBias); 
  let neg := (Nat.mul MB_M2L8 sA); 
  match Nat.ble neg pos with
  | true =>
    let q := Nat.div (Nat.mul aPow (Nat.sub pos neg)) den
    match negTerm with | true => Int.negOfNat q | false => Int.ofNat q
  | false =>
    let q := Nat.div (Nat.mul aPow (Nat.sub neg pos)) den
    match negTerm with | true => Int.ofNat q | false => Int.negOfNat q

theorem m2lStep1Int8Strict_eq (limb sA cBias aPow den : Nat) (negTerm : Bool) :
    m2lStep1Int8Strict limb sA cBias aPow den negTerm = m2lStep1Int8 limb sA cBias aPow den negTerm := by
  unfold m2lStep1Int8Strict m2lStep1Int8
  dsimp only
  cases Nat.ble _ _ <;> cases negTerm <;> rfl

@[inline] def m2lStep1Int8Shift (limb sA cBias aPow odd tz : Nat) (negTerm : Bool) : Int :=
  let pos := Nat.add limb cBias
  let neg := Nat.mul MB_M2L8 sA
  match Nat.ble neg pos with
  | true =>
    let q := Nat.div (Nat.shiftRight (Nat.mul aPow (Nat.sub pos neg)) tz) odd
    match negTerm with | true => Int.negOfNat q | false => Int.ofNat q
  | false =>
    let q := Nat.div (Nat.shiftRight (Nat.mul aPow (Nat.sub neg pos)) tz) odd
    match negTerm with | true => Int.ofNat q | false => Int.negOfNat q

theorem m2lStep1Int8Shift_eq (limb sA cBias aPow odd tz : Nat) (negTerm : Bool) :
    m2lStep1Int8Shift limb sA cBias aPow odd tz negTerm = m2lStep1Int8 limb sA cBias aPow (Nat.mul odd (2 ^ tz)) negTerm := by
  unfold m2lStep1Int8Shift m2lStep1Int8
  dsimp only
  cases Nat.ble (Nat.mul MB_M2L8 sA) (Nat.add limb cBias) <;> cases negTerm <;>
    simp only [div_shiftRight_eq_div_mul]

theorem pow2_140_eq : (2 ^ 140 : Nat) = B_M2L8 := by decide

theorem div_BM2L8_eq (p : Nat) : Nat.shiftRight p 140 = Nat.div p B_M2L8 := by
  rw [shiftRight_eq_div_pow2, pow2_140_eq]

theorem sub_shiftLeft_div_BM2L8 (p : Nat) :
    Nat.sub p (Nat.shiftLeft (Nat.div p B_M2L8) 140) = Nat.mod p B_M2L8 := by
  rw [← div_BM2L8_eq, sub_shiftLeft_shiftRight_eq_mod, pow2_140_eq]

def mergeNodeRunsGoNatStrict (getTree : Nat → TreeNode) (r0 r1 : Nat) : List Nat → Bool × List (Nat × Nat)
  | [] => (true, [(r0, r1)])
  | idB :: rest =>
    let nd := (getTree idB).1
    let lo := nd.1; let hi := nd.2.1
    match Nat.ble (Nat.add lo 1) hi with
    | false => (false, [])
    | true =>
      match Nat.beq lo r1 with
      | true => mergeNodeRunsGoNatStrict getTree r0 hi rest
      | false =>
        match Nat.ble (Nat.add r1 1) lo with
        | false => (false, [])
        | true =>
          match mergeNodeRunsGoNatStrict getTree lo hi rest with
          | (false, _) => (false, [])
          | (true, tail) => (true, (r0, r1) :: tail)

theorem mergeNodeRunsGoNatStrict_eq (getTree : Nat → TreeNode) :
    ∀ (r0 r1 : Nat) (xs : List Nat),
      mergeNodeRunsGoNatStrict getTree r0 r1 xs = mergeNodeRunsGoNat getTree r0 r1 xs
  | _, _, [] => rfl
  | r0, r1, idB :: rest => by
    unfold mergeNodeRunsGoNatStrict mergeNodeRunsGoNat
    dsimp only
    cases getTree idB with | mk nd ch =>
    rcases nd with ⟨lo, hi, m, h, w, M⟩
    dsimp only
    cases Nat.ble (Nat.add lo 1) hi with
    | false => rfl
    | true =>
      cases Nat.beq lo r1 with
      | true => exact mergeNodeRunsGoNatStrict_eq getTree r0 hi rest
      | false =>
        cases Nat.ble (Nat.add r1 1) lo with
        | false => rfl
        | true =>
          dsimp only
          rw [mergeNodeRunsGoNatStrict_eq]
          cases mergeNodeRunsGoNat getTree lo hi rest with
          | mk ok tail => cases ok <;> rfl

def mergeNodeRunsNatStrict (getTree : Nat → TreeNode) : List Nat → Bool × List (Nat × Nat)
  | [] => (true, [])
  | idB :: rest =>
    let nd := (getTree idB).1
    let lo := nd.1; let hi := nd.2.1
    match Nat.ble (Nat.add lo 1) hi with
    | false => (false, [])
    | true => mergeNodeRunsGoNatStrict getTree lo hi rest

theorem mergeNodeRunsNatStrict_eq (getTree : Nat → TreeNode) (xs : List Nat) :
    mergeNodeRunsNatStrict getTree xs = mergeNodeRunsNat getTree xs := by
  cases xs with
  | nil => rfl
  | cons idB rest =>
    unfold mergeNodeRunsNatStrict mergeNodeRunsNat
    cases hgt : getTree idB with | mk nd ch =>
    rcases nd with ⟨lo, hi, m, h, w, M⟩
    simp only [hgt]
    cases Nat.ble (Nat.add lo 1) hi with
    | false => rfl
    | true => exact mergeNodeRunsGoNatStrict_eq getTree lo hi rest

@[inline] def intDiv256Strict (x : Int) : Int :=
  match x with
  | Int.ofNat n => Int.ofNat (Nat.shiftRight n 8)
  | Int.negSucc n => Int.negSucc (Nat.shiftRight n 8)

theorem intDiv256Strict_eq (x : Int) : intDiv256Strict x = intDiv256 x := by
  have hsh : ∀ n, Nat.shiftRight n 8 = Nat.div n 256 := shiftRight8_eq
  unfold intDiv256Strict intDiv256
  cases x <;> simp only [hsh]

@[inline] def div256DiffStrict (pos neg : Nat) : Int :=
  match Nat.ble neg pos with
  | true => Int.ofNat (Nat.shiftRight (Nat.sub pos neg) 8)
  | false => Int.negSucc (Nat.shiftRight (Nat.sub (Nat.sub neg pos) 1) 8)

theorem div256DiffStrict_eq (pos neg : Nat) : div256DiffStrict pos neg = div256Diff pos neg := by
  have hsh : ∀ n, Nat.shiftRight n 8 = Nat.div n 256 := shiftRight8_eq
  unfold div256DiffStrict div256Diff
  cases Nat.ble neg pos <;> simp only [hsh]

@[inline] def biasScaled1Int8Strict (factDiv bPow : Nat) (neg : Bool) (lo : Int) : Nat × Nat :=
  match lo with
  | Int.ofNat n =>
    let mag := (Nat.shiftRight (Nat.mul (Nat.mul factDiv bPow) n) 100); 
    match neg with
    | false => (Nat.sub mag MA_M2L8, Nat.add MA_M2L8 mag)
    | true => (Nat.sub mag MA_M2L8, Nat.sub MA_M2L8 mag)
  | Int.negSucc n =>
    let mag := (Nat.shiftRight (Nat.mul (Nat.mul factDiv bPow) (Nat.add n 1)) 100); 
    match neg with
    | false => (Nat.sub mag MA_M2L8, Nat.sub MA_M2L8 mag)
    | true => (Nat.sub mag MA_M2L8, Nat.add MA_M2L8 mag)

theorem biasScaled1Int8Strict_eq (factDiv bPow : Nat) (neg : Bool) (lo : Int) :
    biasScaled1Int8Strict factDiv bPow neg lo = biasScaled1Int8 factDiv bPow neg lo := by
  have hsh : ∀ n, Nat.shiftRight n 100 = Nat.div n S := shiftRight100_eq
  unfold biasScaled1Int8Strict biasScaled1Int8
  cases lo <;> simp only [hsh] <;> cases neg <;> rfl

def l2lDeg8Both9Strict (L : LocalPoly) : LocalPoly × LocalPoly :=
  match L with
  | [(a0, b0), (a1, b1), (a2, b2), (a3, b3), (a4, b4), (a5, b5), (a6, b6), (a7, b7), (a8, b8)] =>
    let wTailN := Nat.add (ivWidthNatS2 (a1, b1)) (Nat.add (ivWidthNatS2 (a2, b2))
      (Nat.add (ivWidthNatS2 (a3, b3)) (Nat.add (ivWidthNatS2 (a4, b4))
      (Nat.add (ivWidthNatS2 (a5, b5)) (Nat.add (ivWidthNatS2 (a6, b6))
      (Nat.add (ivWidthNatS2 (a7, b7)) (ivWidthNatS2 (a8, b8))))))))
    let err0 := (Int.ofNat (Nat.add wTailN 9)); 
    let s1P := (Nat.mul 128 (intPosPart a1)); let s1N := (Nat.mul 128 (intNegPart a1)); 
    let s2P := (Nat.mul 64 (intPosPart a2)); let s2N := (Nat.mul 64 (intNegPart a2)); 
    let s3P := (Nat.mul 32 (intPosPart a3)); let s3N := (Nat.mul 32 (intNegPart a3)); 
    let s4P := (Nat.mul 16 (intPosPart a4)); let s4N := (Nat.mul 16 (intNegPart a4)); 
    let s5P := (Nat.mul 8 (intPosPart a5)); let s5N := (Nat.mul 8 (intNegPart a5)); 
    let s6P := (Nat.mul 4 (intPosPart a6)); let s6N := (Nat.mul 4 (intNegPart a6)); 
    let s7P := (Nat.mul 2 (intPosPart a7)); let s7N := (Nat.mul 2 (intNegPart a7)); 
    let s8P := (intPosPart a8); let s8N := (intNegPart a8); 
    let e0P := (Nat.add s2P (Nat.add s4P (Nat.add s6P s8P))); 
    let e0N := (Nat.add s2N (Nat.add s4N (Nat.add s6N s8N))); 
    let o0P := (Nat.add s1P (Nat.add s3P (Nat.add s5P s7P))); 
    let o0N := (Nat.add s1N (Nat.add s3N (Nat.add s5N s7N))); 
    let e1P := (Nat.add s1P (Nat.add (Nat.mul 3 s3P) (Nat.add (Nat.mul 5 s5P) (Nat.mul 7 s7P)))); 
    let e1N := (Nat.add s1N (Nat.add (Nat.mul 3 s3N) (Nat.add (Nat.mul 5 s5N) (Nat.mul 7 s7N)))); 
    let o1P := (Nat.add (Nat.mul 2 s2P) (Nat.add (Nat.mul 4 s4P) (Nat.add (Nat.mul 6 s6P) (Nat.mul 8 s8P)))); 
    let o1N := (Nat.add (Nat.mul 2 s2N) (Nat.add (Nat.mul 4 s4N) (Nat.add (Nat.mul 6 s6N) (Nat.mul 8 s8N)))); 
    let e2P := (Nat.add s2P (Nat.add (Nat.mul 6 s4P) (Nat.add (Nat.mul 15 s6P) (Nat.mul 28 s8P)))); 
    let e2N := (Nat.add s2N (Nat.add (Nat.mul 6 s4N) (Nat.add (Nat.mul 15 s6N) (Nat.mul 28 s8N)))); 
    let o2P := (Nat.add (Nat.mul 3 s3P) (Nat.add (Nat.mul 10 s5P) (Nat.mul 21 s7P))); 
    let o2N := (Nat.add (Nat.mul 3 s3N) (Nat.add (Nat.mul 10 s5N) (Nat.mul 21 s7N))); 
    let e3P := (Nat.add s3P (Nat.add (Nat.mul 10 s5P) (Nat.mul 35 s7P))); 
    let e3N := (Nat.add s3N (Nat.add (Nat.mul 10 s5N) (Nat.mul 35 s7N))); 
    let o3P := (Nat.add (Nat.mul 4 s4P) (Nat.add (Nat.mul 20 s6P) (Nat.mul 56 s8P))); 
    let o3N := (Nat.add (Nat.mul 4 s4N) (Nat.add (Nat.mul 20 s6N) (Nat.mul 56 s8N))); 
    let e4P := (Nat.add s4P (Nat.add (Nat.mul 15 s6P) (Nat.mul 70 s8P))); 
    let e4N := (Nat.add s4N (Nat.add (Nat.mul 15 s6N) (Nat.mul 70 s8N))); 
    let o4P := (Nat.add (Nat.mul 5 s5P) (Nat.mul 35 s7P)); 
    let o4N := (Nat.add (Nat.mul 5 s5N) (Nat.mul 35 s7N)); 
    let e5P := (Nat.add s5P (Nat.mul 21 s7P)); let e5N := (Nat.add s5N (Nat.mul 21 s7N)); 
    let o5P := (Nat.add (Nat.mul 6 s6P) (Nat.mul 56 s8P)); let o5N := (Nat.add (Nat.mul 6 s6N) (Nat.mul 56 s8N)); 
    let e6P := (Nat.add s6P (Nat.mul 28 s8P)); let e6N := (Nat.add s6N (Nat.mul 28 s8N)); 
    let o6P := (Nat.mul 7 s7P); let o6N := (Nat.mul 7 s7N); 
    let o7P := (Nat.mul 8 s8P); let o7N := (Nat.mul 8 s8N); 
    let q0L := (div256DiffStrict (Nat.add e0P o0N) (Nat.add e0N o0P)); 
    let q0R := (div256DiffStrict (Nat.add e0P o0P) (Nat.add e0N o0N)); 
    let q1L := (div256DiffStrict (Nat.add e1P o1N) (Nat.add e1N o1P)); 
    let q1R := (div256DiffStrict (Nat.add e1P o1P) (Nat.add e1N o1N)); 
    let q2L := (div256DiffStrict (Nat.add e2P o2N) (Nat.add e2N o2P)); 
    let q2R := (div256DiffStrict (Nat.add e2P o2P) (Nat.add e2N o2N)); 
    let q3L := (div256DiffStrict (Nat.add e3P o3N) (Nat.add e3N o3P)); 
    let q3R := (div256DiffStrict (Nat.add e3P o3P) (Nat.add e3N o3N)); 
    let q4L := (div256DiffStrict (Nat.add e4P o4N) (Nat.add e4N o4P)); 
    let q4R := (div256DiffStrict (Nat.add e4P o4P) (Nat.add e4N o4N)); 
    let q5L := (div256DiffStrict (Nat.add e5P o5N) (Nat.add e5N o5P)); 
    let q5R := (div256DiffStrict (Nat.add e5P o5P) (Nat.add e5N o5N)); 
    let q6L := (div256DiffStrict (Nat.add e6P o6N) (Nat.add e6N o6P)); 
    let q6R := (div256DiffStrict (Nat.add e6P o6P) (Nat.add e6N o6N)); 
    let q7L := (div256DiffStrict (Nat.add s7P o7N) (Nat.add s7N o7P)); 
    let q7R := (div256DiffStrict (Nat.add s7P o7P) (Nat.add s7N o7N)); 
    let q8 := (intDiv256Strict a8); 
    let d0L := (Int.sub (Int.add a0 q0L) err0, Int.add (Int.add b0 q0L) err0); 
    let d0R := (Int.sub (Int.add a0 q0R) err0, Int.add (Int.add b0 q0R) err0); 
    ([d0L, (q1L, q1L), (q2L, q2L), (q3L, q3L), (q4L, q4L), (q5L, q5L), (q6L, q6L), (q7L, q7L), (q8, q8)],
     [d0R, (q1R, q1R), (q2R, q2R), (q3R, q3R), (q4R, q4R), (q5R, q5R), (q6R, q6R), (q7R, q7R), (q8, q8)])
  | _ =>
    match l2lShiftHalfBothNatOpt L with
    | some r => r
    | none => (l2lShiftHalf L (-1), l2lShiftHalf L 1)

theorem l2lDeg8Both9Strict_eq (L : LocalPoly) : l2lDeg8Both9Strict L = l2lDeg8Both9 L := by
  have hd : div256DiffStrict = div256Diff := funext fun a => funext fun b => div256DiffStrict_eq a b
  have hi : intDiv256Strict = intDiv256 := funext intDiv256Strict_eq
  unfold l2lDeg8Both9Strict l2lDeg8Both9
  rcases L with _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals
    first
    | (dsimp only; rw [hd, hi])
    | (cases l2lShiftHalfBothNatOpt _ <;> rfl)

def l2lDeg4Both9Strict (L : LocalPoly) : LocalPoly × LocalPoly :=
  match L with
  | [(a0, b0), (a1, b1), (a2, b2), (a3, b3), (a4, b4), (a5, b5), (a6, b6), (a7, b7), (a8, b8)] =>
    let wTailN := (Nat.add (ivWidthNatS2 (a1, b1)) (Nat.add (ivWidthNatS2 (a2, b2))
      (Nat.add (ivWidthNatS2 (a3, b3)) (Nat.add (ivWidthNatS2 (a4, b4))
      (Nat.add (ivWidthNatS2 (a5, b5)) (Nat.add (ivWidthNatS2 (a6, b6))
      (Nat.add (ivWidthNatS2 (a7, b7)) (ivWidthNatS2 (a8, b8))))))))); 
    let s1P := (Nat.mul 128 (intPosPart a1)); let s1N := (Nat.mul 128 (intNegPart a1)); 
    let s2P := (Nat.mul 64 (intPosPart a2)); let s2N := (Nat.mul 64 (intNegPart a2)); 
    let s3P := (Nat.mul 32 (intPosPart a3)); let s3N := (Nat.mul 32 (intNegPart a3)); 
    let s4P := (Nat.mul 16 (intPosPart a4)); let s4N := (Nat.mul 16 (intNegPart a4)); 
    let s5P := (Nat.mul 8 (intPosPart a5)); let s5N := (Nat.mul 8 (intNegPart a5)); 
    let s6P := (Nat.mul 4 (intPosPart a6)); let s6N := (Nat.mul 4 (intNegPart a6)); 
    let s7P := (Nat.mul 2 (intPosPart a7)); let s7N := (Nat.mul 2 (intNegPart a7)); 
    let s8P := (intPosPart a8); let s8N := (intNegPart a8); 
    let e0P := (Nat.add s2P (Nat.add s4P (Nat.add s6P s8P))); 
    let e0N := (Nat.add s2N (Nat.add s4N (Nat.add s6N s8N))); 
    let o0P := (Nat.add s1P (Nat.add s3P (Nat.add s5P s7P))); 
    let o0N := (Nat.add s1N (Nat.add s3N (Nat.add s5N s7N))); 
    let e1P := (Nat.add s1P (Nat.add (Nat.mul 3 s3P) (Nat.add (Nat.mul 5 s5P) (Nat.mul 7 s7P)))); 
    let e1N := (Nat.add s1N (Nat.add (Nat.mul 3 s3N) (Nat.add (Nat.mul 5 s5N) (Nat.mul 7 s7N)))); 
    let o1P := (Nat.add (Nat.mul 2 s2P) (Nat.add (Nat.mul 4 s4P) (Nat.add (Nat.mul 6 s6P) (Nat.mul 8 s8P)))); 
    let o1N := (Nat.add (Nat.mul 2 s2N) (Nat.add (Nat.mul 4 s4N) (Nat.add (Nat.mul 6 s6N) (Nat.mul 8 s8N)))); 
    let e2P := (Nat.add s2P (Nat.add (Nat.mul 6 s4P) (Nat.add (Nat.mul 15 s6P) (Nat.mul 28 s8P)))); 
    let e2N := (Nat.add s2N (Nat.add (Nat.mul 6 s4N) (Nat.add (Nat.mul 15 s6N) (Nat.mul 28 s8N)))); 
    let o2P := (Nat.add (Nat.mul 3 s3P) (Nat.add (Nat.mul 10 s5P) (Nat.mul 21 s7P))); 
    let o2N := (Nat.add (Nat.mul 3 s3N) (Nat.add (Nat.mul 10 s5N) (Nat.mul 21 s7N))); 
    let e3P := (Nat.add s3P (Nat.add (Nat.mul 10 s5P) (Nat.mul 35 s7P))); 
    let e3N := (Nat.add s3N (Nat.add (Nat.mul 10 s5N) (Nat.mul 35 s7N))); 
    let o3P := (Nat.add (Nat.mul 4 s4P) (Nat.add (Nat.mul 20 s6P) (Nat.mul 56 s8P))); 
    let o3N := (Nat.add (Nat.mul 4 s4N) (Nat.add (Nat.mul 20 s6N) (Nat.mul 56 s8N))); 
    let e4P := (Nat.add s4P (Nat.add (Nat.mul 15 s6P) (Nat.mul 70 s8P))); 
    let e4N := (Nat.add s4N (Nat.add (Nat.mul 15 s6N) (Nat.mul 70 s8N))); 
    let o4P := (Nat.add (Nat.mul 5 s5P) (Nat.mul 35 s7P)); 
    let o4N := (Nat.add (Nat.mul 5 s5N) (Nat.mul 35 s7N)); 
    let e5P := (Nat.add s5P (Nat.mul 21 s7P)); let e5N := (Nat.add s5N (Nat.mul 21 s7N)); 
    let o5P := (Nat.add (Nat.mul 6 s6P) (Nat.mul 56 s8P)); let o5N := (Nat.add (Nat.mul 6 s6N) (Nat.mul 56 s8N)); 
    let e6P := (Nat.add s6P (Nat.mul 28 s8P)); let e6N := (Nat.add s6N (Nat.mul 28 s8N)); 
    let o6P := (Nat.mul 7 s7P); let o6N := (Nat.mul 7 s7N); 
    let o7P := (Nat.mul 8 s8P); let o7N := (Nat.mul 8 s8N); 
    let s8a := a8.natAbs; 
    let tL := Nat.shiftRight (Nat.add (Nat.add (natAbsDiff (Nat.add e5P o5N) (Nat.add e5N o5P))
      (Nat.add (natAbsDiff (Nat.add e6P o6N) (Nat.add e6N o6P))
      (Nat.add (natAbsDiff (Nat.add s7P o7N) (Nat.add s7N o7P)) s8a))) 255) 8
    let tR := Nat.shiftRight (Nat.add (Nat.add (natAbsDiff (Nat.add e5P o5P) (Nat.add e5N o5N))
      (Nat.add (natAbsDiff (Nat.add e6P o6P) (Nat.add e6N o6N))
      (Nat.add (natAbsDiff (Nat.add s7P o7P) (Nat.add s7N o7N)) s8a))) 255) 8
    let errL := (Int.ofNat (Nat.add (Nat.add wTailN 5) tL)); 
    let errR := (Int.ofNat (Nat.add (Nat.add wTailN 5) tR)); 
    let q0L := (div256DiffStrict (Nat.add e0P o0N) (Nat.add e0N o0P)); 
    let q0R := (div256DiffStrict (Nat.add e0P o0P) (Nat.add e0N o0N)); 
    let q1L := (div256DiffStrict (Nat.add e1P o1N) (Nat.add e1N o1P)); 
    let q1R := (div256DiffStrict (Nat.add e1P o1P) (Nat.add e1N o1N)); 
    let q2L := (div256DiffStrict (Nat.add e2P o2N) (Nat.add e2N o2P)); 
    let q2R := (div256DiffStrict (Nat.add e2P o2P) (Nat.add e2N o2N)); 
    let q3L := (div256DiffStrict (Nat.add e3P o3N) (Nat.add e3N o3P)); 
    let q3R := (div256DiffStrict (Nat.add e3P o3P) (Nat.add e3N o3N)); 
    let q4L := (div256DiffStrict (Nat.add e4P o4N) (Nat.add e4N o4P)); 
    let q4R := (div256DiffStrict (Nat.add e4P o4P) (Nat.add e4N o4N)); 
    let d0L := (Int.sub (Int.add a0 q0L) errL, Int.add (Int.add b0 q0L) errL); 
    let d0R := (Int.sub (Int.add a0 q0R) errR, Int.add (Int.add b0 q0R) errR); 
    ([d0L, (q1L, q1L), (q2L, q2L), (q3L, q3L), (q4L, q4L)],
     [d0R, (q1R, q1R), (q2R, q2R), (q3R, q3R), (q4R, q4R)])
  | _ =>
    match l2lShiftHalfBothNatOpt L with
    | some r => r
    | none => (l2lShiftHalf L (-1), l2lShiftHalf L 1)

theorem l2lDeg4Both9Strict_eq (L : LocalPoly) : l2lDeg4Both9Strict L = l2lDeg4Both9 L := by
  have hd : div256DiffStrict = div256Diff := funext fun a => funext fun b => div256DiffStrict_eq a b
  have hsh8 : ∀ n, Nat.shiftRight n 8 = Nat.div n 256 := shiftRight8_eq
  unfold l2lDeg4Both9Strict l2lDeg4Both9
  rcases L with _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals
    first
    | (dsimp only; rw [hd]; simp only [hsh8]; try rfl)
    | (cases l2lShiftHalfBothNatOpt _ <;> rfl)

def pack8Panel1IntStrict (b1 : Nat) (negB : Bool) (MB : List Iv) :
    Nat × Nat × Int × Int × Int × List Nat :=
  match MB with
  | (m0l, m0h) :: (m1l, m1h) :: (m2l, m2h) :: (m3l, m3h) :: (m4l, m4h) ::
    (m5l, m5h) :: (m6l, m6h) :: (m7l, m7h) :: (m8l, m8h) :: _ =>
    let w0 := (Int.sub m0h m0l); 
    let sumW := Int.add w0 (Int.add (Int.sub m1h m1l) (Int.add (Int.sub m2h m2l)
      (Int.add (Int.sub m3h m3l) (Int.add (Int.sub m4h m4l) (Int.add (Int.sub m5h m5l)
      (Int.add (Int.sub m6h m6l) (Int.add (Int.sub m7h m7l) (Int.sub m8h m8l))))))))
    let b2 := (Nat.shiftRight (Nat.mul b1 b1) 100); 
    let b3 := (Nat.shiftRight (Nat.mul b2 b1) 100); 
    let b4 := (Nat.shiftRight (Nat.mul b3 b1) 100); 
    let b5 := (Nat.shiftRight (Nat.mul b4 b1) 100); 
    let b6 := (Nat.shiftRight (Nat.mul b5 b1) 100); 
    let b7 := (Nat.shiftRight (Nat.mul b6 b1) 100); 
    let b8 := (Nat.shiftRight (Nat.mul b7 b1) 100); 
    let _fp1 := (biasScaled0Int8 40320 m0l); let bd0 := _fp1.1; let q0 := _fp1.2; 
    let _fp2 := (biasScaled1Int8Strict 40320 b1 negB m1l); let bd1 := _fp2.1; let q1 := _fp2.2; 
    let _fp3 := (biasScaled1Int8Strict 20160 b2 false m2l); let bd2 := _fp3.1; let q2 := _fp3.2; 
    let _fp4 := (biasScaled1Int8Strict 6720 b3 negB m3l); let bd3 := _fp4.1; let q3 := _fp4.2; 
    let _fp5 := (biasScaled1Int8Strict 1680 b4 false m4l); let bd4 := _fp5.1; let q4 := _fp5.2; 
    let _fp6 := (biasScaled1Int8Strict 336 b5 negB m5l); let bd5 := _fp6.1; let q5 := _fp6.2; 
    let _fp7 := (biasScaled1Int8Strict 56 b6 false m6l); let bd6 := _fp7.1; let q6 := _fp7.2; 
    let _fp8 := (biasScaled1Int8Strict 8 b7 negB m7l); let bd7 := _fp8.1; let q7 := _fp8.2; 
    let _fp9 := (biasScaled1Int8Strict 1 b8 false m8l); let bd8 := _fp9.1; let q8 := _fp9.2; 
    let bad := Nat.add bd0 (Nat.add bd1 (Nat.add bd2 (Nat.add bd3 (Nat.add bd4
      (Nat.add bd5 (Nat.add bd6 (Nat.add bd7 bd8)))))))
    let c0Pos := Nat.add q1 (Nat.add (Nat.mul 2 q3) (Nat.add (Nat.mul 24 q5) (Nat.mul 720 q7)))
    let c0Neg := Nat.add q2 (Nat.add (Nat.mul 6 q4) (Nat.add (Nat.mul 120 q6) (Nat.mul 5040 q8)))
    let neg2C0Ser := divSInt c0Neg (Nat.add c0Pos 5875187741369328158234827206439123025920) 20160
    let pv := Nat.add q0 (Nat.mul B_M2L8 (Nat.add q1 (Nat.mul B_M2L8 (Nat.add q2 (Nat.mul B_M2L8
      (Nat.add q3 (Nat.mul B_M2L8 (Nat.add q4 (Nat.mul B_M2L8 (Nat.add q5 (Nat.mul B_M2L8
      (Nat.add q6 (Nat.mul B_M2L8 q7)))))))))))))
    let s1 := (Nat.add q0 q1); 
    let s2 := (Nat.add s1 q2); 
    let s3 := (Nat.add s2 q3); 
    let s4 := (Nat.add s3 q4); 
    let s5 := (Nat.add s4 q5); 
    let s6 := (Nat.add s5 q6); 
    let s7 := (Nat.add s6 q7); 
    (bad, pv, neg2C0Ser, w0, sumW, [q0, s1, s2, s3, s4, s5, s6, s7])
  | _ => (1, 0, 0, 0, 0, [])

theorem pack8Panel1IntStrict_eq (b1 : Nat) (negB : Bool) (MB : List Iv) :
    pack8Panel1IntStrict b1 negB MB = pack8Panel1Int b1 negB MB := by
  have hsh : ∀ n, Nat.shiftRight n 100 = Nat.div n S := shiftRight100_eq
  unfold pack8Panel1IntStrict pack8Panel1Int
  split
  · simp only [biasScaled1Int8Strict_eq, hsh]
  · split
    · exfalso; grind
    · rfl

def unpack8Panel1Int8Strict (a1 : Nat) (negB : Bool) (pL0 : Nat) (sAs : List Nat) (r0 : Iv) (lTail : List Iv) : Option LocalPoly :=
  match sAs with
  | [sA0, sA1, sA2, sA3, sA4, sA5, sA6, sA7] =>
    match lTail with
    | [l1, l2, l3, l4, l5, l6, l7, l8] =>
      let a2 := Nat.shiftRight (Nat.mul a1 a1) 100
      let a3 := Nat.shiftRight (Nat.mul a2 a1) 100
      let a4 := Nat.shiftRight (Nat.mul a3 a1) 100
      let a5 := Nat.shiftRight (Nat.mul a4 a1) 100
      let a6 := Nat.shiftRight (Nat.mul a5 a1) 100
      let a7 := Nat.shiftRight (Nat.mul a6 a1) 100
      let a8 := Nat.shiftRight (Nat.mul a7 a1) 100
      let p0 := pL0
      let p1 := Nat.shiftRight p0 140
      let r8 := ivShiftPointStrict l8 (m2lStep1Int8Shift (Nat.sub p0 (Nat.shiftLeft p1 140)) sA0 6699309098755975999435187583812936663040 a8 99225 113 true)
      let p2 := Nat.shiftRight p1 140
      let r7 := ivShiftPointStrict l7 (m2lStep1Int8Shift (Nat.sub p1 (Nat.shiftLeft p2 140)) sA1 5742264941790836570944446500411088568320 a7 99225 110 negB)
      let p3 := Nat.shiftRight p2 140
      let r6 := ivShiftPointStrict l6 (m2lStep1Int8Shift (Nat.sub p2 (Nat.shiftLeft p3 140)) sA2 5901772301285026475692903347644729917440 a6 14175 110 true)
      let p4 := Nat.shiftRight p3 140
      let r5 := ivShiftPointStrict l5 (m2lStep1Int8Shift (Nat.sub p3 (Nat.shiftLeft p4 140)) sA3 5869870829386188494743211978198001647616 a5 4725 109 negB)
      let p5 := Nat.shiftRight p4 140
      let r4 := ivShiftPointStrict l4 (m2lStep1Int8Shift (Nat.sub p4 (Nat.shiftLeft p5 140)) sA4 5877846197360897989980634820559683715072 a4 945 109 true)
      let p6 := Nat.shiftRight p5 140
      let r3 := ivShiftPointStrict l3 (m2lStep1Int8Shift (Nat.sub p5 (Nat.shiftLeft p6 140)) sA5 5875187741369328158234827206439123025920 a3 945 107 negB)
      let p7 := Nat.shiftRight p6 140
      let r2 := ivShiftPointStrict l2 (m2lStep1Int8Shift (Nat.sub p6 (Nat.shiftLeft p7 140)) sA6 5876516969365113074107731013499403370496 a2 315 107 true)
      let p8 := Nat.shiftRight p7 140
      let r1 := ivShiftPointStrict l1 (m2lStep1Int8Shift (Nat.sub p7 (Nat.shiftLeft p8 140)) sA7 5875187741369328158234827206439123025920 a1 315 106 negB)
      some [r0, r1, r2, r3, r4, r5, r6, r7, r8]
    | _ => none
  | _ => none

theorem unpack8Panel1Int8Strict_eq (a1 : Nat) (negB : Bool) (pL : Nat) (sAs : List Nat) (r0 : Iv) (lTail : List Iv) :
    unpack8Panel1Int8Strict a1 negB pL sAs r0 lTail = unpack8Panel1Int8 a1 negB pL sAs r0 lTail := by
  have hsh : ∀ n, Nat.shiftRight n 100 = Nat.div n S := shiftRight100_eq
  have hiv : ivShiftPointStrict = ivShiftPoint := funext fun x => funext fun d => ivShiftPointStrict_eq x d
  unfold unpack8Panel1Int8Strict unpack8Panel1Int8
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
    · rw [hiv]; simp only [m2lStep1Int8Shift_eq, div_BM2L8_eq, sub_shiftLeft_div_BM2L8, hsh]; try rfl
    · rfl
  · rfl

def addM2L8Panel1IntCoreStrict (ad wBN tail9 a1 b1 : Nat) (negB : Bool)
    (l0 : Iv) (lTail MB : List Iv) : Option LocalPoly :=
  match pack8Panel1IntStrict b1 negB MB with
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
        let eM := Int.add sumW (Int.ofNat (Nat.add (Nat.mul 16 wBNc) 1))
        let errBase := Int.add (Int.mul 160 eM) (Int.add (Int.mul 258 w0)
          (Int.ofNat (Nat.add (Nat.add (Nat.mul 1800 wBNc) (Nat.mul 2 (Nat.mul wBNc dLg))) 22)))
        let c0Delta := (Int.add neg2Log neg2C0Ser); 
        let errTot := (Int.add errBase (Int.ofNat (Nat.mul 2 tail9))); 
        match l0 with
        | (l0a, l0b) =>
          let r0 := (Int.sub (Int.add l0a c0Delta) errTot, Int.add (Int.add l0b c0Delta) errTot); 
          unpack8Panel1Int8Strict a1 negB (Nat.mul pv m2lPacked8) sAs r0 lTail

theorem addM2L8Panel1IntCoreStrict_eq (ad wBN tail9 a1 b1 : Nat) (negB : Bool)
    (l0 : Iv) (lTail MB : List Iv) :
    addM2L8Panel1IntCoreStrict ad wBN tail9 a1 b1 negB l0 lTail MB =
    addM2L8Panel1IntCore ad wBN tail9 a1 b1 negB l0 lTail MB := by
  have hsh : ∀ n, Nat.shiftRight n 100 = Nat.div n S := shiftRight100_eq
  rcases l0 with ⟨l0a, l0b⟩
  unfold addM2L8Panel1IntCoreStrict addM2L8Panel1IntCore
  rw [pack8Panel1IntStrict_eq]
  cases pack8Panel1Int b1 negB MB with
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
        simp only [intDivShift99_eq, unpack8Panel1Int8Strict_eq, hsh]

def addM2LToLocal1IntCoreThrStrict (thr ad wBN rhoHi tail a1 b1 : Nat) (negB : Bool)
    (l0 : Iv) (lTail MB : List Iv) : Option LocalPoly :=
  match Nat.ble rhoHi Sm1 && Nat.ble ad S16 with
  | false => none
  | true =>
    match lTail with
    | [_, _, _, _, _, _, _, _] =>
      let tail9 := (panelTail9NatStrict wBN rhoHi); 
      match Nat.ble tail9 thr with
      | true =>
        match addM2L8Panel1IntCoreStrict ad wBN tail9 a1 b1 negB l0 lTail MB with
        | some r => some r
        | none => addM2L14Panel1IntCoreThrStrict thr ad wBN rhoHi tail a1 b1 negB l0 lTail MB
      | false => addM2L14Panel1IntCoreThrStrict thr ad wBN rhoHi tail a1 b1 negB l0 lTail MB
    | _ => addM2L14Panel1IntCoreThrStrict thr ad wBN rhoHi tail a1 b1 negB l0 lTail MB

theorem addM2LToLocal1IntCoreThrStrict_eq (thr ad wBN rhoHi tail a1 b1 : Nat) (negB : Bool)
    (l0 : Iv) (lTail MB : List Iv) :
    addM2LToLocal1IntCoreThrStrict thr ad wBN rhoHi tail a1 b1 negB l0 lTail MB =
    addM2LToLocal1IntCoreThr thr ad wBN rhoHi tail a1 b1 negB l0 lTail MB := by
  unfold addM2LToLocal1IntCoreThrStrict addM2LToLocal1IntCoreThr
  cases Nat.ble rhoHi Sm1 && Nat.ble ad S16 with
  | false => rfl
  | true =>
    dsimp only
    split
    · simp only [panelTail9NatStrict_eq, addM2L8Panel1IntCoreStrict_eq, addM2L14Panel1IntCoreThrStrict_eq]
      cases Nat.ble (panelTail9Nat wBN rhoHi) thr with
      | false => rfl
      | true => cases addM2L8Panel1IntCore ad wBN (panelTail9Nat wBN rhoHi) a1 b1 negB l0 _ MB <;> rfl
    · split
      · exfalso; grind
      · exact addM2L14Panel1IntCoreThrStrict_eq _ _ _ _ _ _ _ _ _ _ _

def tryAddM2LToLocal1IntThrStrict (thr : Nat) (L : LocalPoly) (mP hP : Int) (B : NodeData) : Option LocalPoly :=
  match L with
  | [] => none
  | l0 :: lTail =>
    match hP with
    | Int.negSucc _ => none
    | Int.ofNat hPN =>
      match B.2.2.2.1 with
      | Int.negSucc _ => none
      | Int.ofNat hBN =>
        let diff := Int.sub mP B.2.2.1
        let negA := match diff with | Int.ofNat _ => false | Int.negSucc _ => true
        let ad := match diff with | Int.ofNat v => v | Int.negSucc v => Nat.add v 1
        let hs := Nat.add hPN hBN
        match Nat.beq ad 0 with
        | true => none
        | false =>
          match Nat.ble (Nat.mul 2 ad) (Nat.mul 3 hs) with
          | true => none
          | false =>
            match B.2.2.2.2.1 with
            | Int.negSucc _ => none
            | Int.ofNat wBN =>
              let adm1 := Nat.sub ad 1
              let rhoHi := Nat.div (Nat.add (Nat.mul S hs) adm1) ad
              let MB := B.2.2.2.2.2
              match Nat.ble ad (Nat.mul 4 hs) with
              | true =>
                match Nat.ble rhoHi Sm1 with
                | false => none
                | true =>
                  let tail := panelTail15NatStrict wBN rhoHi
                  match Nat.ble tail 2535301200456458803 with
                  | false => none
                  | true =>
                    let a1 := Nat.div (Nat.mul S hPN) ad
                    let b1 := Nat.div (Nat.mul S hBN) ad
                    match addM2LToLocal1IntCoreThrStrict thr ad wBN rhoHi tail a1 b1 (!negA) l0 lTail MB with
                    | some r => some r
                    | none =>
                      let l14 := match lTail with | [_, _, _, _, _, _, _, _] => lTail ++ [ivZero, ivZero, ivZero, ivZero, ivZero, ivZero] | _ => lTail
                      let aHi := Nat.div (Nat.add (Nat.mul S hPN) adm1) ad
                      let bHi := Nat.div (Nat.add (Nat.mul S hBN) adm1) ad
                      addM2LToLocalCoreNatTail ad rhoHi tail a1 aHi b1 bHi (!negA) l0 l14 MB
              | false =>
                let tail := panelTail15NatStrict wBN rhoHi
                let a1 := Nat.div (Nat.mul S hPN) ad
                let b1 := Nat.div (Nat.mul S hBN) ad
                match addM2LToLocal1IntCoreThrStrict thr ad wBN rhoHi tail a1 b1 (!negA) l0 lTail MB with
                | some r => some r
                | none =>
                  let l14 := match lTail with | [_, _, _, _, _, _, _, _] => lTail ++ [ivZero, ivZero, ivZero, ivZero, ivZero, ivZero] | _ => lTail
                  some (addM2LToLocal (l0 :: l14) mP (Int.ofNat hPN) B)

theorem tryAddM2LToLocal1IntThrStrict_eq (thr : Nat) (L : LocalPoly) (mP hP : Int) (B : NodeData) :
    tryAddM2LToLocal1IntThrStrict thr L mP hP B = tryAddM2LToLocal1IntThr thr L mP hP B := by
  rcases B with ⟨loB, hiB, mB, hB, wB, MB⟩
  unfold tryAddM2LToLocal1IntThrStrict tryAddM2LToLocal1IntThr
  cases L with
  | nil => rfl
  | cons l0 lTail =>
    cases hP with
    | negSucc _ => rfl
    | ofNat hPN =>
      cases hB with
      | negSucc _ => rfl
      | ofNat hBN =>
        dsimp only
        unfold intSignAbs
        cases Int.sub mP mB with
        | ofNat ad =>
          dsimp only
          cases Nat.beq ad 0 with
          | true => rfl
          | false =>
            cases Nat.ble (Nat.mul 2 ad) (Nat.mul 3 (Nat.add hPN hBN)) with
            | true => rfl
            | false =>
              cases wB with
              | negSucc _ => rfl
              | ofNat wBN =>
                simp only [addM2LToLocal1IntCoreThrStrict_eq, panelTail15NatStrict_eq]
                cases Nat.ble ad (Nat.mul 4 (Nat.add hPN hBN)) with
                | true =>
                  cases Nat.ble (Nat.div (Nat.add (Nat.mul S (Nat.add hPN hBN)) (Nat.sub ad 1)) ad) Sm1 with
                  | false => rfl
                  | true =>
                    cases Nat.ble (panelTail15Nat wBN (Nat.div (Nat.add (Nat.mul S (Nat.add hPN hBN)) (Nat.sub ad 1)) ad)) 2535301200456458803 with
                    | false => rfl
                    | true =>
                      cases addM2LToLocal1IntCoreThr thr ad wBN (Nat.div (Nat.add (Nat.mul S (Nat.add hPN hBN)) (Nat.sub ad 1)) ad)
                          (panelTail15Nat wBN (Nat.div (Nat.add (Nat.mul S (Nat.add hPN hBN)) (Nat.sub ad 1)) ad))
                          (Nat.div (Nat.mul S hPN) ad) (Nat.div (Nat.mul S hBN) ad) (!false) l0 lTail MB with
                      | some _ => rfl
                      | none =>
                        rcases lTail with _ | ⟨_, lTail⟩; · rfl
                        rcases lTail with _ | ⟨_, lTail⟩; · rfl
                        rcases lTail with _ | ⟨_, lTail⟩; · rfl
                        rcases lTail with _ | ⟨_, lTail⟩; · rfl
                        rcases lTail with _ | ⟨_, lTail⟩; · rfl
                        rcases lTail with _ | ⟨_, lTail⟩; · rfl
                        rcases lTail with _ | ⟨_, lTail⟩; · rfl
                        rcases lTail with _ | ⟨_, lTail⟩; · rfl
                        rcases lTail with _ | ⟨_, _⟩ <;> rfl
                | false =>
                  cases addM2LToLocal1IntCoreThr thr ad wBN (Nat.div (Nat.add (Nat.mul S (Nat.add hPN hBN)) (Nat.sub ad 1)) ad)
                      (panelTail15Nat wBN (Nat.div (Nat.add (Nat.mul S (Nat.add hPN hBN)) (Nat.sub ad 1)) ad))
                      (Nat.div (Nat.mul S hPN) ad) (Nat.div (Nat.mul S hBN) ad) (!false) l0 lTail MB with
                  | some _ => rfl
                  | none =>
                    rcases lTail with _ | ⟨_, lTail⟩; · rfl
                    rcases lTail with _ | ⟨_, lTail⟩; · rfl
                    rcases lTail with _ | ⟨_, lTail⟩; · rfl
                    rcases lTail with _ | ⟨_, lTail⟩; · rfl
                    rcases lTail with _ | ⟨_, lTail⟩; · rfl
                    rcases lTail with _ | ⟨_, lTail⟩; · rfl
                    rcases lTail with _ | ⟨_, lTail⟩; · rfl
                    rcases lTail with _ | ⟨_, lTail⟩; · rfl
                    rcases lTail with _ | ⟨_, _⟩ <;> rfl
        | negSucc v =>
          dsimp only
          cases Nat.beq (Nat.add v 1) 0 with
          | true => rfl
          | false =>
            cases Nat.ble (Nat.mul 2 (Nat.add v 1)) (Nat.mul 3 (Nat.add hPN hBN)) with
            | true => rfl
            | false =>
              cases wB with
              | negSucc _ => rfl
              | ofNat wBN =>
                simp only [addM2LToLocal1IntCoreThrStrict_eq, panelTail15NatStrict_eq]
                cases Nat.ble (Nat.add v 1) (Nat.mul 4 (Nat.add hPN hBN)) with
                | true =>
                  cases Nat.ble (Nat.div (Nat.add (Nat.mul S (Nat.add hPN hBN)) (Nat.sub (Nat.add v 1) 1)) (Nat.add v 1)) Sm1 with
                  | false => rfl
                  | true =>
                    cases Nat.ble (panelTail15Nat wBN (Nat.div (Nat.add (Nat.mul S (Nat.add hPN hBN)) (Nat.sub (Nat.add v 1) 1)) (Nat.add v 1))) 2535301200456458803 with
                    | false => rfl
                    | true =>
                      cases addM2LToLocal1IntCoreThr thr (Nat.add v 1) wBN (Nat.div (Nat.add (Nat.mul S (Nat.add hPN hBN)) (Nat.sub (Nat.add v 1) 1)) (Nat.add v 1))
                          (panelTail15Nat wBN (Nat.div (Nat.add (Nat.mul S (Nat.add hPN hBN)) (Nat.sub (Nat.add v 1) 1)) (Nat.add v 1)))
                          (Nat.div (Nat.mul S hPN) (Nat.add v 1)) (Nat.div (Nat.mul S hBN) (Nat.add v 1)) (!true) l0 lTail MB with
                      | some _ => rfl
                      | none =>
                        rcases lTail with _ | ⟨_, lTail⟩; · rfl
                        rcases lTail with _ | ⟨_, lTail⟩; · rfl
                        rcases lTail with _ | ⟨_, lTail⟩; · rfl
                        rcases lTail with _ | ⟨_, lTail⟩; · rfl
                        rcases lTail with _ | ⟨_, lTail⟩; · rfl
                        rcases lTail with _ | ⟨_, lTail⟩; · rfl
                        rcases lTail with _ | ⟨_, lTail⟩; · rfl
                        rcases lTail with _ | ⟨_, lTail⟩; · rfl
                        rcases lTail with _ | ⟨_, _⟩ <;> rfl
                | false =>
                  cases addM2LToLocal1IntCoreThr thr (Nat.add v 1) wBN (Nat.div (Nat.add (Nat.mul S (Nat.add hPN hBN)) (Nat.sub (Nat.add v 1) 1)) (Nat.add v 1))
                      (panelTail15Nat wBN (Nat.div (Nat.add (Nat.mul S (Nat.add hPN hBN)) (Nat.sub (Nat.add v 1) 1)) (Nat.add v 1)))
                      (Nat.div (Nat.mul S hPN) (Nat.add v 1)) (Nat.div (Nat.mul S hBN) (Nat.add v 1)) (!true) l0 lTail MB with
                  | some _ => rfl
                  | none =>
                    rcases lTail with _ | ⟨_, lTail⟩; · rfl
                    rcases lTail with _ | ⟨_, lTail⟩; · rfl
                    rcases lTail with _ | ⟨_, lTail⟩; · rfl
                    rcases lTail with _ | ⟨_, lTail⟩; · rfl
                    rcases lTail with _ | ⟨_, lTail⟩; · rfl
                    rcases lTail with _ | ⟨_, lTail⟩; · rfl
                    rcases lTail with _ | ⟨_, lTail⟩; · rfl
                    rcases lTail with _ | ⟨_, lTail⟩; · rfl
                    rcases lTail with _ | ⟨_, _⟩ <;> rfl

def absorbFarLoop1IntThrStrict (thr : Nat) (getTree : Nat → TreeNode) (mP hP : Int) (minSegs : Nat) :
    Nat → List Nat → LocalPoly → List Nat → LocalPoly × List Nat
  | 0, stack, L, nearRev => (L, nearRev.reverse ++ stack)
  | _ + 1, [], L, nearRev => (L, nearRev.reverse)
  | fuel + 1, idB :: rest, L, nearRev =>
    let trB := getTree idB
    let ndB := trB.1
    let loB := ndB.1; let hiB := ndB.2.1
    match Nat.ble minSegs (Nat.sub hiB loB) with
    | false => absorbFarLoop1IntThrStrict thr getTree mP hP minSegs fuel rest L (idB :: nearRev)
    | true =>
      match tryAddM2LToLocal1IntThrStrict thr L mP hP ndB with
      | some L' => absorbFarLoop1IntThrStrict thr getTree mP hP minSegs fuel rest L' nearRev
      | none =>
        match Nat.beq hiB (Nat.add loB 1) with
        | true => absorbFarLoop1IntThrStrict thr getTree mP hP minSegs fuel rest L (idB :: nearRev)
        | false =>
          match intLeFast hP ndB.2.2.2.1 with
          | true => absorbFarLoop1IntThrStrict thr getTree mP hP minSegs fuel (trB.2.1 :: trB.2.2 :: rest) L nearRev
          | false => absorbFarLoop1IntThrStrict thr getTree mP hP minSegs fuel rest L (idB :: nearRev)

theorem absorbFarLoop1IntThrStrict_eq (thr : Nat) (getTree : Nat → TreeNode) (mP hP : Int) (minSegs : Nat) :
    ∀ fuel stack L nearRev,
      absorbFarLoop1IntThrStrict thr getTree mP hP minSegs fuel stack L nearRev =
      absorbFarLoop1IntThr thr getTree mP hP minSegs fuel stack L nearRev
  | 0, _, _, _ => rfl
  | _ + 1, [], _, _ => rfl
  | fuel + 1, idB :: rest, L, nearRev => by
    unfold absorbFarLoop1IntThrStrict absorbFarLoop1IntThr
    dsimp only
    cases getTree idB with | mk ndB chB =>
    cases chB with | mk lcB rcB =>
    rcases ndB with ⟨loB, hiB, mB, hB, wB, MB⟩
    dsimp only
    cases Nat.ble minSegs (Nat.sub hiB loB) with
    | false => exact absorbFarLoop1IntThrStrict_eq thr getTree mP hP minSegs fuel rest L (idB :: nearRev)
    | true =>
      rw [tryAddM2LToLocal1IntThrStrict_eq]
      cases tryAddM2LToLocal1IntThr thr L mP hP (loB, hiB, mB, hB, wB, MB) with
      | some L' => exact absorbFarLoop1IntThrStrict_eq thr getTree mP hP minSegs fuel rest L' nearRev
      | none =>
        cases Nat.beq hiB (Nat.add loB 1) with
        | true => exact absorbFarLoop1IntThrStrict_eq thr getTree mP hP minSegs fuel rest L (idB :: nearRev)
        | false =>
          cases intLeFast hP hB with
          | true => exact absorbFarLoop1IntThrStrict_eq thr getTree mP hP minSegs fuel (lcB :: rcB :: rest) L nearRev
          | false => exact absorbFarLoop1IntThrStrict_eq thr getTree mP hP minSegs fuel rest L (idB :: nearRev)

def absorbFarLoopFastStrict (getTree : Nat → TreeNode) (mP hP : Int) :
    Nat → List Nat → LocalPoly → List Nat → LocalPoly × List Nat
  | 0, stack, L, nearRev => (L, nearRev.reverse ++ stack)
  | _ + 1, [], L, nearRev => (L, nearRev.reverse)
  | fuel + 1, idB :: rest, L, nearRev =>
    match getTree idB with
    | (ndB, lcB, rcB) =>
      match ndB with
      | (loB, hiB, mB, hB, wB, MB) =>
        match tryAddM2LToLocalFast L mP hP (loB, hiB, mB, hB, wB, MB) with
        | some L' => absorbFarLoopFastStrict getTree mP hP fuel rest L' nearRev
        | none =>
          match Nat.beq hiB (Nat.add loB 1) with
          | true => absorbFarLoopFastStrict getTree mP hP fuel rest L (idB :: nearRev)
          | false =>
            match intGeFast hB hP with
            | true => absorbFarLoopFastStrict getTree mP hP fuel (lcB :: rcB :: rest) L nearRev
            | false => absorbFarLoopFastStrict getTree mP hP fuel rest L (idB :: nearRev)

theorem absorbFarLoopFastStrict_eq (getTree : Nat → TreeNode) (mP hP : Int) :
    ∀ fuel stack L nearRev,
      absorbFarLoopFastStrict getTree mP hP fuel stack L nearRev =
      absorbFarLoopFast getTree mP hP fuel stack L nearRev
  | 0, _, _, _ => rfl
  | _ + 1, [], _, _ => rfl
  | fuel + 1, idB :: rest, L, nearRev => by
    unfold absorbFarLoopFastStrict absorbFarLoopFast
    dsimp only
    cases getTree idB with | mk ndB chB =>
    cases chB with | mk lcB rcB =>
    rcases ndB with ⟨loB, hiB, mB, hB, wB, MB⟩
    dsimp only
    cases tryAddM2LToLocalFast L mP hP (loB, hiB, mB, hB, wB, MB) with
    | some L' => exact absorbFarLoopFastStrict_eq getTree mP hP fuel rest L' nearRev
    | none =>
      cases Nat.beq hiB (Nat.add loB 1) with
      | true => exact absorbFarLoopFastStrict_eq getTree mP hP fuel rest L (idB :: nearRev)
      | false =>
        cases intGeFast hB hP with
        | true => exact absorbFarLoopFastStrict_eq getTree mP hP fuel (lcB :: rcB :: rest) L nearRev
        | false => exact absorbFarLoopFastStrict_eq getTree mP hP fuel rest L (idB :: nearRev)

def hdFactStep4Strict (acc : HdAcc4) (wNeg : Bool) (wLo wHi : Nat) (eS mP : Int) (hPN : Nat) : HdAcc4 :=
  let diff := Int.sub eS mP
  let negT := match diff with | Int.ofNat _ => false | Int.negSucc _ => true
  let at0 := match diff with | Int.ofNat v => v | Int.negSucc v => Nat.add v 1
  let lg := logDivBiasedS at0
  let dLg := Nat.sub lg.2 lg.1
  let dW := Nat.sub wHi wLo
  let wt0 := Nat.mul wLo at0
  let sgn0 := Bool.xor wNeg negT
  let c0 := hkCAdd acc.1 sgn0 (Nat.mul wt0 lg.1) wt0
  let c1 := hkCAdd acc.2.1 (Bool.xor wNeg true) (Nat.mul wLo lg.1) wLo
  let q2 := Nat.div (Nat.mul S wLo) at0
  let c2 := pairAdd acc.2.2.1 sgn0 q2
  let at2 := Nat.mul at0 at0
  let q3 := Nat.div (Nat.mul SP2 wLo) at2
  let c3 := pairAdd acc.2.2.2.1 wNeg q3
  let q4 := Nat.div (Nat.mul SP3 wLo) (Nat.mul at2 at0)
  let c4 := pairAdd acc.2.2.2.2.1 sgn0 q4
  let denom := Nat.sub at0 hPN
  let d2 := Nat.mul denom denom
  let qT := Nat.div (Nat.mul SP4 wHi) (Nat.mul d2 d2)
  let er := acc.2.2.2.2.2.1
  let er' := (Nat.add er.1 (Nat.mul wt0 dLg), Nat.add er.2.1 qT,
              Nat.add er.2.2.1 dW, Nat.add er.2.2.2 1)
  (c0, c1, c2, c3, c4, er', acc.2.2.2.2.2.2)

theorem hdFactStep4Strict_eq (acc : HdAcc4) (wNeg : Bool) (wLo wHi : Nat) (eS mP : Int) (hPN : Nat) :
    hdFactStep4Strict acc wNeg wLo wHi eS mP hPN = hdFactStep4 acc wNeg wLo wHi eS mP hPN := by
  rcases acc with ⟨a1, a2, a3, a4, a5, ⟨er1, er2, er3, er4⟩, ep⟩
  unfold hdFactStep4Strict hdFactStep4
  dsimp only
  cases Int.sub eS mP <;> simp only [logDivBiasedS_eq_S]

def hkFactStep4Strict (acc : HkAcc4) (wNeg : Bool) (wLo wHi : Nat) (eS mP : Int) (hPN : Nat) : HkAcc4 :=
  let diff := Int.sub eS mP
  let negT := match diff with | Int.ofNat _ => false | Int.negSucc _ => true
  let at0 := match diff with | Int.ofNat v => v | Int.negSucc v => Nat.add v 1
  match Nat.ble (Nat.add (Nat.mul 23 hPN) 1) (Nat.mul 20 at0) with
  | true =>
    let lg := logDivBiasedS at0
    let hlg := Nat.shiftRight lg.1 1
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
    let q4 := Nat.div (Nat.mul SP2 wLo) (Nat.mul at0 at0)
    let c4 := pairAdd acc.2.2.2.2.1 (!wNeg) q4
    let denom := Nat.sub at0 hPN
    let d3 := Nat.mul denom (Nat.mul denom denom)
    let qT := Nat.div (Nat.mul SP3 wHi) d3
    let er := acc.2.2.2.2.2.1
    let er' := (Nat.add er.1 (Nat.mul wt0 (Nat.add dLg 1)), Nat.add er.2.1 qT,
                Nat.add er.2.2.1 dW, Nat.add er.2.2.2 1)
    (c0, c1, c2, c3, c4, er', acc.2.2.2.2.2.2)
  | false =>
    let rMax := Nat.add at0 hPN
    let lg := logDivBiasedS rMax
    let coeffIv := ivOfBiasedDiv (Nat.shiftRight lg.1 1) (Nat.shiftRight (Nat.add lg.2 1) 1) BIAS_34 1
    let aIv := ivMulSignedNat1 wLo wHi wNeg coeffIv
    let t0Sq := Nat.mul at0 at0
    let c0q := ivMulSignedNat1 (Nat.shiftRight t0Sq 100) (Nat.shiftRight (Nat.add t0Sq Sm1) 100) false aIv
    let c0q' := match wNeg with
      | true => c0q
      | false =>
        let e4e := Nat.div (Nat.add (Nat.mul (Nat.mul wHi (Nat.mul rMax rMax)) INV_4E_NUM) DEN_4E_S2m1) DEN_4E_S2
        (Int.sub c0q.1 (Int.ofNat e4e), c0q.2)
    let th2 := Nat.mul 2 (Nat.mul at0 hPN)
    let c1q := ivMulSignedNat1 (Nat.shiftRight th2 100) (Nat.shiftRight (Nat.add th2 Sm1) 100) (!negT) aIv
    let hSq := Nat.mul hPN hPN
    let c2q := ivMulSignedNat1 (Nat.shiftRight hSq 100) (Nat.shiftRight (Nat.add hSq Sm1) 100) false aIv
    let ep := acc.2.2.2.2.2.2
    (acc.1, acc.2.1, acc.2.2.1, acc.2.2.2.1, acc.2.2.2.2.1, acc.2.2.2.2.2.1,
     (ivAdd ep.1 c0q', ivAdd ep.2.1 c1q, ivAdd ep.2.2.1 c2q, ep.2.2.2.1, ep.2.2.2.2))

theorem hkFactStep4Strict_eq (acc : HkAcc4) (wNeg : Bool) (wLo wHi : Nat) (eS mP : Int) (hPN : Nat) :
    hkFactStep4Strict acc wNeg wLo wHi eS mP hPN = hkFactStep4 acc wNeg wLo wHi eS mP hPN := by
  have hsh : ∀ n, Nat.shiftRight n 100 = Nat.div n S := shiftRight100_eq
  have hsh1 : ∀ n, Nat.shiftRight n 1 = Nat.div n 2 := shiftRight1_eq
  rcases acc with ⟨a1, a2, a3, a4, a5, ⟨er1, er2, er3, er4⟩, ⟨ep0, ep1, ep2, ep3, ep4⟩⟩
  unfold hkFactStep4Strict hkFactStep4
  dsimp only
  cases Int.sub eS mP with
  | ofNat v =>
    dsimp only
    cases Nat.ble (Nat.add (Nat.mul 23 hPN) 1) (Nat.mul 20 v) with
    | true => simp only [logDivBiasedS_eq_S, hsh1]
    | false => simp only [logDivBiasedS_eq_S, hsh, hsh1]; cases wNeg <;> rfl
  | negSucc v =>
    dsimp only
    cases Nat.ble (Nat.add (Nat.mul 23 hPN) 1) (Nat.mul 20 (Nat.add v 1)) with
    | true => simp only [logDivBiasedS_eq_S, hsh1]
    | false => simp only [logDivBiasedS_eq_S, hsh, hsh1]; cases wNeg <;> rfl

def hkFactStep4JumpStrict (acc : HkAcc4) (sL sR : Iv) (eS mP : Int) (hPN : Nat) : HkAcc4 :=
  let jLo := Int.sub sR.1 sL.2
  let jHi := Int.sub sR.2 sL.1
  match jLo, jHi with
  | Int.ofNat a, Int.ofNat b => hkFactStep4Strict acc true (Nat.mul 2 a) (Nat.mul 2 b) eS mP hPN
  | Int.negSucc a, Int.negSucc b => hkFactStep4Strict acc false (Nat.mul 2 (Nat.add b 1)) (Nat.mul 2 (Nat.add a 1)) eS mP hPN
  | _, _ =>
    let hSq := Nat.mul hPN hPN
    let h3 := Nat.mul hSq hPN
    let h4 := Nat.mul hSq hSq
    let h2Lo := Nat.shiftRight hSq 100
    let h2Hi := Nat.shiftRight (Nat.add hSq Sm1) 100
    let wHk := ivScaleInt (jLo, jHi) (-2)
    (acc.1, acc.2.1, acc.2.2.1, acc.2.2.2.1, acc.2.2.2.2.1, acc.2.2.2.2.2.1,
     poly4AddPoly3 acc.2.2.2.2.2.2 (poly3MulIv wHk (hkDeg3FastCore eS mP hPN h3 h4 h2Lo h2Hi)))

theorem hkFactStep4JumpStrict_eq (acc : HkAcc4) (sL sR : Iv) (eS mP : Int) (hPN : Nat) :
    hkFactStep4JumpStrict acc sL sR eS mP hPN = hkFactStep4Jump acc sL sR eS mP hPN := by
  have hsh : ∀ n, Nat.shiftRight n 100 = Nat.div n S := shiftRight100_eq
  rcases acc with ⟨acc0, acc1, acc2, acc3, acc4, acc5, acc6⟩
  rcases sL with ⟨sL1, sL2⟩
  rcases sR with ⟨sR1, sR2⟩
  unfold hkFactStep4JumpStrict hkFactStep4Jump
  dsimp only
  cases Int.sub sR1 sL2 <;> cases Int.sub sR2 sL1 <;> simp only [hkFactStep4Strict_eq, hsh]

def evalRunHkLoopFact4Strict (getKS : Nat → Int × Iv) (mP : Int) (hPN r1 : Nat) :
    Nat → Nat → Iv → HkAcc4 → HkAcc4
  | 0, _, _, acc => acc
  | n + 1, i, sL, acc =>
    match getKS i with
    | (ki, si) =>
      let sR := match Nat.ble (Nat.add i 1) r1 with | true => si | false => ivZero
      evalRunHkLoopFact4Strict getKS mP hPN r1 n (Nat.add i 1) sR
        (hkFactStep4JumpStrict acc sL sR ki mP hPN)

theorem evalRunHkLoopFact4Strict_eq (getKS : Nat → Int × Iv) (mP : Int) (hPN r1 : Nat) :
    ∀ n i sL acc,
      evalRunHkLoopFact4Strict getKS mP hPN r1 n i sL acc =
      evalRunHkLoopFact4 getKS mP hPN r1 n i sL acc
  | 0, _, _, _ => rfl
  | n + 1, i, sL, acc => by
    unfold evalRunHkLoopFact4Strict evalRunHkLoopFact4
    dsimp only
    cases getKS i with | mk ki si =>
    dsimp only
    cases Nat.ble (Nat.add i 1) r1 <;> (rw [hkFactStep4JumpStrict_eq]; exact evalRunHkLoopFact4Strict_eq getKS mP hPN r1 n (Nat.add i 1) _ _)

def evalRunsLoopFact4Strict (getKS : Nat → Int × Iv) (getHeight : Nat → Iv) (mP : Int)
    (hPN hSq h3 h4 nSegs : Nat) : List (Nat × Nat) → HkAcc4 → HdAcc4 → Bool × HkAcc4 × HdAcc4
  | [], hkA, hdA => (true, hkA, hdA)
  | (r0, r1) :: rest, hkA, hdA =>
    let k0 := (getKS r0).1; 
    let k1 := (getKS r1).1; 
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
          match getHeight r1 with
          | (Int.ofNat a, Int.ofNat b) => hdFactStep4Strict hdA true (Nat.mul 2 a) (Nat.mul 2 b) k1 mP hPN
          | h1 => hdFactStep4Iv hdA (ivScaleInt h1 (-2)) k1 mP hPN hSq h3 h4
        | false => hdA
      let hd2 :=
        match Nat.ble 1 r0 with
        | true =>
          match getHeight r0 with
          | (Int.ofNat a, Int.ofNat b) => hdFactStep4Strict hd1 false (Nat.mul 2 a) (Nat.mul 2 b) k0 mP hPN
          | h0 => hdFactStep4Iv hd1 (ivScaleInt h0 2) k0 mP hPN hSq h3 h4
        | false => hd1
      let hk1 := evalRunHkLoopFact4Strict getKS mP hPN r1 (Nat.sub (Nat.add r1 1) r0) r0 ivZero hkA
      evalRunsLoopFact4Strict getKS getHeight mP hPN hSq h3 h4 nSegs rest hk1 hd2

private theorem evalRunsLoopFact4Strict_step (getKS : Nat → Int × Iv) (getHeight : Nat → Iv)
    (mP : Int) (hPN hSq h3 h4 nSegs : Nat) (rest : List (Nat × Nat))
    (hk1 hk2 : HkAcc4) (hd1 hd2 : HdAcc4) (hhk : hk1 = hk2) (hhd : hd1 = hd2)
    (hrec : ∀ a b, evalRunsLoopFact4Strict getKS getHeight mP hPN hSq h3 h4 nSegs rest a b =
      evalRunsLoopFact4 getKS getHeight mP hPN hSq h3 h4 nSegs rest a b) :
    evalRunsLoopFact4Strict getKS getHeight mP hPN hSq h3 h4 nSegs rest hk1 hd1 =
    evalRunsLoopFact4 getKS getHeight mP hPN hSq h3 h4 nSegs rest hk2 hd2 := by
  subst hhk; subst hhd; exact hrec hk1 hd1

theorem evalRunsLoopFact4Strict_eq (getKS : Nat → Int × Iv) (getHeight : Nat → Iv) (mP : Int)
    (hPN hSq h3 h4 nSegs : Nat) :
    ∀ runs hkA hdA,
      evalRunsLoopFact4Strict getKS getHeight mP hPN hSq h3 h4 nSegs runs hkA hdA =
      evalRunsLoopFact4 getKS getHeight mP hPN hSq h3 h4 nSegs runs hkA hdA
  | [], _, _ => rfl
  | (r0, r1) :: rest, hkA, hdA => by
    unfold evalRunsLoopFact4Strict evalRunsLoopFact4
    try dsimp only
    cases ((Nat.beq r0 0 || Nat.ble (Nat.add hPN 1) (Int.sub (getKS r0).1 mP).natAbs) &&
           (Nat.ble nSegs r1 || Nat.ble (Nat.add hPN 1) (Int.sub (getKS r1).1 mP).natAbs) &&
           Nat.ble (Nat.add r0 1) r1 && Nat.ble r1 nSegs) with
    | false => rfl
    | true =>
      dsimp only
      refine evalRunsLoopFact4Strict_step getKS getHeight mP hPN hSq h3 h4 nSegs rest _ _ _ _
        (evalRunHkLoopFact4Strict_eq getKS mP hPN r1 (Nat.sub (Nat.add r1 1) r0) r0 ivZero hkA) ?_
        (evalRunsLoopFact4Strict_eq getKS getHeight mP hPN hSq h3 h4 nSegs rest)
      cases Nat.ble (Nat.add r1 1) nSegs with
      | false =>
        dsimp only
        cases Nat.ble 1 r0 with
        | false => rfl
        | true =>
          dsimp only
          cases getHeight r0 with | mk x0 y0 =>
          cases x0 <;> cases y0 <;> first | rfl | exact hdFactStep4Strict_eq _ _ _ _ _ _ _
      | true =>
        dsimp only
        cases Nat.ble 1 r0 with
        | false =>
          dsimp only
          cases getHeight r1 with | mk x1 y1 =>
          cases x1 <;> cases y1 <;> first | rfl | exact hdFactStep4Strict_eq _ _ _ _ _ _ _
        | true =>
          dsimp only
          cases getHeight r1 with | mk x1 y1 =>
          cases getHeight r0 with | mk x0 y0 =>
          cases x1 <;> cases y1 <;> cases x0 <;> cases y0 <;> dsimp only <;>
            first | rfl | rw [hdFactStep4Strict_eq, hdFactStep4Strict_eq] | rw [hdFactStep4Strict_eq]

def checkLeafPanelDeg4RunsStrict (getKS : Nat → Int × Iv)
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
      let l4 := Lcur.getD 4 ivZero
      let lTail := (sumAbsHi (Lcur.drop 5)); 
      let _fp13 := (ivAdd (ivAdd cBase (mP, mP)) l0); let c0a1 := _fp13.1; let c0a2 := _fp13.2; 
      let p0 : Poly4 := ((Int.sub c0a1 lTail, Int.add c0a2 lTail), ivAdd (Int.ofNat hPN, Int.ofNat hPN) l1, l2, l3, l4)
      let hSq := (Nat.mul hPN hPN); 
      let h3 := (Nat.mul hSq hPN); 
      let h4 := (Nat.mul hSq hSq); 
      let h5 := (Nat.mul h4 hPN); 
      match evalRunsLoopFact4Strict getKS getHeight mP hPN hSq h3 h4 nSegs runs hkAcc4Zero hdAcc4Zero with
      | (false, _, _) => false
      | (true, hkA, hdA) =>
        let _fp14 := (poly4Add p0 (poly4Add (hdAcc4ToPoly4Strict hPN hSq h3 h4 h5 hdA) (hkAcc4ToPoly4Strict hPN hSq h3 h4 h5 hkA))); let pr0 := _fp14.1; let prTail := _fp14.2; 
        let _fp15 := prTail; let pr1 := _fp15.1; let prTail2 := _fp15.2; 
        let _fp16 := prTail2; let pr2 := _fp16.1; let prTail3 := _fp16.2; 
        let _fp17 := prTail3; let pr3 := _fp17.1; let pr4 := _fp17.2; 
        let _fp18 := (evalPolysLoop1Int mP (Int.ofNat hPN) polys (pr0, pr1, pr2, pr3)); let pp0 := _fp18.1; let ppTail := _fp18.2; 
        let _fp19 := ppTail; let pp1 := _fp19.1; let ppTail2 := _fp19.2; 
        let _fp20 := ppTail2; let pp2 := _fp20.1; let pp3 := _fp20.2; 
        intLeFast 1 (quarticMinLo (pp0, pp1, pp2, pp3, pr4))

theorem checkLeafPanelDeg4RunsStrict_eq (getKS : Nat → Int × Iv)
    (getHeight : Nat → Iv) (polys : List (List Int × Iv))
    (cBase : Iv) (nSegs : Nat) (mP hP : Int) (Lcur : LocalPoly) (runs : List (Nat × Nat)) :
    checkLeafPanelDeg4RunsStrict getKS getHeight polys cBase nSegs mP hP Lcur runs =
    checkLeafPanelDeg4Runs getKS getHeight polys cBase nSegs mP hP Lcur runs := by
  unfold checkLeafPanelDeg4RunsStrict checkLeafPanelDeg4Runs
  cases hP with
  | negSucc _ => rfl
  | ofNat hPN =>
    dsimp only
    cases Nat.ble 1 hPN && Nat.ble (Nat.mul 2 hPN) S with
    | false => rfl
    | true =>
      simp only [evalRunsLoopFact4Strict_eq]
      cases evalRunsLoopFact4 getKS getHeight mP hPN (Nat.mul hPN hPN) (Nat.mul (Nat.mul hPN hPN) hPN)
          (Nat.mul (Nat.mul hPN hPN) (Nat.mul hPN hPN)) nSegs runs hkAcc4Zero hdAcc4Zero with
      | mk ok rest =>
        cases ok with
        | false => rfl
        | true => rcases rest with ⟨hkA, hdA⟩; simp only [hdAcc4ToPoly4Strict_eq, hkAcc4ToPoly4Strict_eq]

def checkLeafPanelDeg4Strict (getTree : Nat → TreeNode) (getKS : Nat → Int × Iv)
    (getHeight : Nat → Iv) (polys : List (List Int × Iv))
    (cBase : Iv) (nSegs : Nat) (mP hP : Int) (Lcur : LocalPoly) (stillNear : List Nat) : Bool :=
  match mergeNodeRunsNatStrict getTree stillNear with
  | (false, _) => false
  | (true, runs) => checkLeafPanelDeg4RunsStrict getKS getHeight polys cBase nSegs mP hP Lcur runs

theorem checkLeafPanelDeg4Strict_eq (getTree : Nat → TreeNode) (getKS : Nat → Int × Iv)
    (getHeight : Nat → Iv) (polys : List (List Int × Iv))
    (cBase : Iv) (nSegs : Nat) (mP hP : Int) (Lcur : LocalPoly) (stillNear : List Nat) :
    checkLeafPanelDeg4Strict getTree getKS getHeight polys cBase nSegs mP hP Lcur stillNear =
    checkLeafPanelDeg4 getTree getKS getHeight polys cBase nSegs mP hP Lcur stillNear := by
  unfold checkLeafPanelDeg4Strict checkLeafPanelDeg4
  rw [mergeNodeRunsNatStrict_eq]
  cases mergeNodeRunsNat getTree stillNear with
  | mk ok runs =>
    cases ok with
    | false => rfl
    | true => exact checkLeafPanelDeg4RunsStrict_eq getKS getHeight polys cBase nSegs mP hP Lcur runs

def checkPairLeafRunsDeg4Strict (getKS : Nat → Int × Iv) (getHeight : Nat → Iv)
    (remPolys : List (List Int × Iv)) (cBase : Iv) (nSegs : Nat)
    (mP _hP hHalf : Int) (Ls : LocalPoly) (runs : List (Nat × Nat)) : Bool :=
  match l2lDeg4Both9Strict Ls with
  | (lL, lR) =>
    match checkLeafPanelDeg4RunsStrict getKS getHeight remPolys cBase nSegs (Int.sub mP hHalf) hHalf lL runs with
    | false => false
    | true => checkLeafPanelDeg4RunsStrict getKS getHeight remPolys cBase nSegs (Int.add mP hHalf) hHalf lR runs

theorem checkPairLeafRunsDeg4Strict_eq (getKS : Nat → Int × Iv) (getHeight : Nat → Iv)
    (remPolys : List (List Int × Iv)) (cBase : Iv) (nSegs : Nat)
    (mP hP hHalf : Int) (Ls : LocalPoly) (runs : List (Nat × Nat)) :
    checkPairLeafRunsDeg4Strict getKS getHeight remPolys cBase nSegs mP hP hHalf Ls runs =
    checkPairLeafRunsDeg4 getKS getHeight remPolys cBase nSegs mP hP hHalf Ls runs := by
  unfold checkPairLeafRunsDeg4Strict checkPairLeafRunsDeg4
  rw [l2lDeg4Both9Strict_eq]
  cases l2lDeg4Both9 Ls with
  | mk lL lR =>
    dsimp only
    rw [checkLeafPanelDeg4RunsStrict_eq, checkLeafPanelDeg4RunsStrict_eq]
    cases checkLeafPanelDeg4Runs getKS getHeight remPolys cBase nSegs (Int.sub mP hHalf) hHalf lL runs <;> rfl

def verifyPanelTreeStrict (getTree : Nat → TreeNode) (getKS : Nat → Int × Iv)
    (getHeight : Nat → Iv) (polys : List (List Int × Iv))
    (cBase : Iv) (nSegs : Nat) :
    Nat → Int → Int → LocalPoly → List Nat → List Nat → Bool × List Nat
  | 0, _, _, _, _, _ => (false, [])
  | fuel + 1, mP, hP, L, active, cmds =>
    match cmds with
    | [] => (false, [])
    | cmd :: rest =>
      match Nat.beq cmd 0 with
      | true =>
        (checkLeafPanelDeg4Strict getTree getKS getHeight polys cBase nSegs mP hP L active, rest)
      | false =>
        let isSplit := Nat.mod cmd 2
        let q1 := Nat.div cmd 2
        let doFar := Nat.mod q1 2
        let q2 := Nat.div q1 2
        let thr := (thrOfMode (Nat.mod q2 8)); 
        let mask := Nat.div q2 8
        let L0 := shrinkLocalTo9Thr thr L
        match (match Nat.beq doFar 0 with
               | true => (L0, active)
               | false => absorbFarLoop1IntThrStrict thr getTree mP hP 1 128 active L0 []) with
        | (L1, stillNear) =>
          match (match Nat.beq mask 0 with | true => (L1, polys) | false => absorbPolysMasked1IntThr thr mP hP polys mask L1 []) with
          | (Lcur, remPolys) =>
            match Nat.beq isSplit 1 with
            | true =>
              if hP % 2 != 0 then (false, []) else
              let hHalf := (hP / 2); 
              let Ls := shrinkLocalTo9Thr thr Lcur
              match rest with
              | 0 :: 0 :: restTail =>
                match mergeNodeRunsNatStrict getTree stillNear with
                | (false, _) => (false, [])
                | (true, runs) =>
                  (checkPairLeafRunsDeg4Strict getKS getHeight remPolys cBase nSegs mP hP hHalf Ls runs, restTail)
              | _ =>
                match l2lDeg8Both9Strict Ls with
                | (lL, lR) =>
                  match verifyPanelTreeStrict getTree getKS getHeight remPolys cBase nSegs
                      fuel (Int.sub mP hHalf) hHalf lL stillNear rest with
                  | (false, _) => (false, [])
                  | (true, rest2) =>
                    verifyPanelTreeStrict getTree getKS getHeight remPolys cBase nSegs
                      fuel (Int.add mP hHalf) hHalf lR stillNear rest2
            | false =>
              (checkLeafPanelDeg4Strict getTree getKS getHeight remPolys cBase nSegs mP hP Lcur stillNear, rest)

private theorem verifyPanelTreeBody_eq (getTree : Nat → TreeNode) (getKS : Nat → Int × Iv)
    (getHeight : Nat → Iv) (cBase : Iv) (nSegs isSplit thr : Nat)
    (mP hP : Int) (rest : List Nat) (Lcur : LocalPoly) (rp : List (List Int × Iv)) (sn : List Nat)
    (f1 f2 : List (List Int × Iv) → Int → Int → LocalPoly → List Nat → List Nat → Bool × List Nat)
    (hf : ∀ rp m h l s r, f1 rp m h l s r = f2 rp m h l s r) :
    (match Nat.beq isSplit 1 with
     | true =>
       if hP % 2 != 0 then (false, []) else
       let hHalf := (hP / 2); 
       let Ls := shrinkLocalTo9Thr thr Lcur
       match rest with
       | 0 :: 0 :: restTail =>
         match mergeNodeRunsNatStrict getTree sn with
         | (false, _) => (false, [])
         | (true, runs) =>
           (checkPairLeafRunsDeg4Strict getKS getHeight rp cBase nSegs mP hP hHalf Ls runs, restTail)
       | _ =>
         match l2lDeg8Both9Strict Ls with
         | (lL, lR) =>
           match f1 rp (Int.sub mP hHalf) hHalf lL sn rest with
           | (false, _) => (false, [])
           | (true, rest2) => f1 rp (Int.add mP hHalf) hHalf lR sn rest2
     | false =>
       (checkLeafPanelDeg4Strict getTree getKS getHeight rp cBase nSegs mP hP Lcur sn, rest)) =
    (match Nat.beq isSplit 1 with
     | true =>
       if hP % 2 != 0 then (false, []) else
       let hHalf := hP / 2
       let Ls := shrinkLocalTo9Thr thr Lcur
       match rest with
       | 0 :: 0 :: restTail =>
         match mergeNodeRunsNat getTree sn with
         | (false, _) => (false, [])
         | (true, runs) =>
           (checkPairLeafRunsDeg4 getKS getHeight rp cBase nSegs mP hP hHalf Ls runs, restTail)
       | _ =>
         let lr := l2lDeg8Both9 Ls
         match f2 rp (Int.sub mP hHalf) hHalf lr.1 sn rest with
         | (false, _) => (false, [])
         | (true, rest2) => f2 rp (Int.add mP hHalf) hHalf lr.2 sn rest2
     | false =>
       (checkLeafPanelDeg4 getTree getKS getHeight rp cBase nSegs mP hP Lcur sn, rest)) := by
  cases Nat.beq isSplit 1 with
  | false => simp only [checkLeafPanelDeg4Strict_eq]
  | true =>
    dsimp only
    cases (hP % 2 != 0) with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hrec : ∀ (r : List Nat),
          (match l2lDeg8Both9Strict (shrinkLocalTo9Thr thr Lcur) with
           | (lL, lR) =>
             match f1 rp (Int.sub mP (hP / 2)) (hP / 2) lL sn r with
             | (false, _) => (false, [])
             | (true, rest2) => f1 rp (Int.add mP (hP / 2)) (hP / 2) lR sn rest2) =
          (let lr := l2lDeg8Both9 (shrinkLocalTo9Thr thr Lcur)
           match f2 rp (Int.sub mP (hP / 2)) (hP / 2) lr.1 sn r with
           | (false, _) => (false, [])
           | (true, rest2) => f2 rp (Int.add mP (hP / 2)) (hP / 2) lr.2 sn rest2) := by
        intro r
        rw [l2lDeg8Both9Strict_eq]
        cases l2lDeg8Both9 (shrinkLocalTo9Thr thr Lcur) with
        | mk lL lR =>
          dsimp only
          rw [hf]
          cases f2 rp (Int.sub mP (hP / 2)) (hP / 2) lL sn r with
          | mk ok r2 => cases ok <;> simp only [hf]
      cases rest with
      | nil => exact hrec []
      | cons c1 rt1 =>
        cases c1 with
        | succ _ => exact hrec (_ :: rt1)
        | zero =>
          cases rt1 with
          | nil => exact hrec [0]
          | cons c2 rt2 =>
            cases c2 with
            | succ _ => exact hrec (0 :: _ :: rt2)
            | zero =>
              rw [mergeNodeRunsNatStrict_eq]
              cases mergeNodeRunsNat getTree sn with
              | mk ok runs => cases ok <;> simp only [checkPairLeafRunsDeg4Strict_eq]

theorem verifyPanelTreeStrict_eq (getTree : Nat → TreeNode) (getKS : Nat → Int × Iv)
    (getHeight : Nat → Iv) (cBase : Iv) (nSegs : Nat) :
    ∀ (fuel : Nat) (polys : List (List Int × Iv)) (mP hP : Int) (L : LocalPoly) (active cmds : List Nat),
      verifyPanelTreeStrict getTree getKS getHeight polys cBase nSegs fuel mP hP L active cmds =
      verifyPanelTreeFast getTree getKS getHeight polys cBase nSegs fuel mP hP L active cmds
  | 0, _, _, _, _, _, _ => rfl
  | _ + 1, _, _, _, _, _, [] => rfl
  | fuel + 1, polys, mP, hP, L, active, cmd :: rest => by
    unfold verifyPanelTreeStrict verifyPanelTreeFast
    dsimp only
    cases Nat.beq cmd 0 with
    | true => simp only [checkLeafPanelDeg4Strict_eq]
    | false =>
      simp only [absorbFarLoop1IntThrStrict_eq]
      have hbody := fun Lcur rp sn => verifyPanelTreeBody_eq getTree getKS getHeight cBase nSegs
        (Nat.mod cmd 2) (thrOfMode (Nat.mod (Nat.div (Nat.div cmd 2) 2) 8)) mP hP rest Lcur rp sn
        (fun rp m h l s r => verifyPanelTreeStrict getTree getKS getHeight rp cBase nSegs fuel m h l s r)
        (fun rp m h l s r => verifyPanelTreeFast getTree getKS getHeight rp cBase nSegs fuel m h l s r)
        (fun rp m h l s r => verifyPanelTreeStrict_eq getTree getKS getHeight cBase nSegs fuel rp m h l s r)
      cases Nat.beq (Nat.mod (Nat.div cmd 2) 2) 0 with
      | true =>
        try dsimp only
        cases Nat.beq (Nat.div (Nat.div (Nat.div cmd 2) 2) 8) 0 with
        | true => exact hbody _ _ _
        | false =>
          try dsimp only
          cases absorbPolysMasked1IntThr (thrOfMode (Nat.mod (Nat.div (Nat.div cmd 2) 2) 8)) mP hP polys (Nat.div (Nat.div (Nat.div cmd 2) 2) 8) (shrinkLocalTo9Thr (thrOfMode (Nat.mod (Nat.div (Nat.div cmd 2) 2) 8)) L) [] with
          | mk Lcur rp => exact hbody Lcur rp active
      | false =>
        try dsimp only
        cases absorbFarLoop1IntThr (thrOfMode (Nat.mod (Nat.div (Nat.div cmd 2) 2) 8)) getTree mP hP 1 128 active (shrinkLocalTo9Thr (thrOfMode (Nat.mod (Nat.div (Nat.div cmd 2) 2) 8)) L) [] with
        | mk L1 sn =>
          try dsimp only
          cases Nat.beq (Nat.div (Nat.div (Nat.div cmd 2) 2) 8) 0 with
          | true => exact hbody L1 polys sn
          | false =>
            try dsimp only
            cases absorbPolysMasked1IntThr (thrOfMode (Nat.mod (Nat.div (Nat.div cmd 2) 2) 8)) mP hP polys (Nat.div (Nat.div (Nat.div cmd 2) 2) 8) L1 [] with
            | mk Lcur rp => exact hbody Lcur rp sn

def checkSplitStepBool9Strict (getTree : Nat → TreeNode) (polys remPolys : List (List Int × Iv))
    (mP hP mL mR hHalf : Int) (L LL LR : LocalPoly) (active stillNear : List Nat) (cmd : Nat) : Bool :=
  match Nat.beq cmd 0, Nat.beq (Nat.mod cmd 2) 1, (hP % 2 != 0) with
  | false, true, false =>
    let q1 := Nat.div cmd 2
    let doFar := Nat.mod q1 2
    let q2 := Nat.div q1 2
    let thr := (thrOfMode (Nat.mod q2 8)); 
    let mask := Nat.div q2 8
    let L0 := shrinkLocalTo9Thr thr L
    match (match Nat.beq doFar 0 with
           | true => (L0, active)
           | false => absorbFarLoop1IntThrStrict thr getTree mP hP 1 128 active L0 []) with
    | (L1, sn) =>
      match (match Nat.beq mask 0 with | true => (L1, polys) | false => absorbPolysMasked1IntThr thr mP hP polys mask L1 []) with
      | (Lcur, rp) =>
        let hh := (hP / 2); 
        let _fp21 := (l2lDeg8Both9Strict (shrinkLocalTo9Thr thr Lcur)); let lL := _fp21.1; let lR := _fp21.2; 
        decide (hHalf = hh) && decide (mL = Int.sub mP hh) && decide (mR = Int.add mP hh) &&
        decide (stillNear = sn) && decide (remPolys = rp) &&
        decide (LL = lL) && decide (LR = lR)
  | _, _, _ => false

theorem checkSplitStepBool9Strict_eq (getTree : Nat → TreeNode) (polys remPolys : List (List Int × Iv))
    (mP hP mL mR hHalf : Int) (L LL LR : LocalPoly) (active stillNear : List Nat) (cmd : Nat) :
    checkSplitStepBool9Strict getTree polys remPolys mP hP mL mR hHalf L LL LR active stillNear cmd =
    checkSplitStepBool9 getTree polys remPolys mP hP mL mR hHalf L LL LR active stillNear cmd := by
  unfold checkSplitStepBool9Strict checkSplitStepBool9
  try dsimp only
  cases Nat.beq cmd 0 with
  | true => rfl
  | false =>
    try dsimp only
    cases Nat.beq (Nat.mod cmd 2) 1 with
    | false => rfl
    | true =>
      try dsimp only
      cases (hP % 2 != 0) with
      | true => rfl
      | false =>
        try dsimp only
        simp only [absorbFarLoop1IntThrStrict_eq, l2lDeg8Both9Strict_eq]
        cases Nat.beq (Nat.mod (Nat.div cmd 2) 2) 0 <;>
          cases Nat.beq (Nat.div (Nat.div (Nat.div cmd 2) 2) 8) 0 <;> rfl

theorem panelTreeStrict_ok {getTree : Nat → TreeNode} {getKS : Nat → Int × Iv}
    {getHeight : Nat → Iv} {polys : List (List Int × Iv)} {cBase : Iv} {nSegs fuel : Nat}
    {mP hP : Int} {L : LocalPoly} {active cmds : List Nat}
    (h : verifyPanelTreeStrict getTree getKS getHeight polys cBase nSegs fuel mP hP L active cmds = (true, [])) :
    verifyPanelTreeFast getTree getKS getHeight polys cBase nSegs fuel mP hP L active cmds = (true, []) := by
  rwa [← verifyPanelTreeStrict_eq]

theorem splitStepStrict_ok {getTree : Nat → TreeNode} {polys remPolys : List (List Int × Iv)}
    {mP hP mL mR hHalf : Int} {L LL LR : LocalPoly} {active stillNear : List Nat} {cmd : Nat}
    (h : checkSplitStepBool9Strict getTree polys remPolys mP hP mL mR hHalf L LL LR active stillNear cmd = true) :
    checkSplitStepBool9 getTree polys remPolys mP hP mL mR hHalf L LL LR active stillNear cmd = true := by
  rwa [← checkSplitStepBool9Strict_eq]


-- Chunked sequential knot-slope run evaluator for leaf panel verification.

def runEndSL (getKS : Nat → Int × Iv) (r1 : Nat) : Nat → Nat → Iv → Iv
  | 0, _, sL => sL
  | n + 1, i, _ =>
    let sR := match Nat.ble (Nat.add i 1) r1 with | true => (getKS i).2 | false => ivZero
    runEndSL getKS r1 n (Nat.add i 1) sR

theorem evalRunHkLoopFact4_add (getKS : Nat → Int × Iv) (mP : Int) (hPN r1 : Nat) :
    ∀ n1 n2 i sL acc,
      evalRunHkLoopFact4 getKS mP hPN r1 (n1 + n2) i sL acc =
      evalRunHkLoopFact4 getKS mP hPN r1 n2 (i + n1) (runEndSL getKS r1 n1 i sL)
        (evalRunHkLoopFact4 getKS mP hPN r1 n1 i sL acc)
  | 0, n2, i, sL, acc => by simp [evalRunHkLoopFact4, runEndSL]
  | n1 + 1, n2, i, sL, acc => by
    rw [show n1 + 1 + n2 = (n1 + n2) + 1 by omega]
    simp only [evalRunHkLoopFact4, runEndSL]
    have ih := evalRunHkLoopFact4_add getKS mP hPN r1 n1 n2 (Nat.add i 1)
      (match Nat.ble (Nat.add i 1) r1 with | true => (getKS i).2 | false => ivZero)
      (hkFactStep4Jump acc sL (match Nat.ble (Nat.add i 1) r1 with | true => (getKS i).2 | false => ivZero) (getKS i).1 mP hPN)
    have hidx : Nat.add i 1 + n1 = i + (n1 + 1) := by change (i + 1) + n1 = i + (n1 + 1); omega
    rw [hidx] at ih
    exact ih

def walkKSList (mP : Int) (hPN r1 : Nat) :
    Nat → Nat → List (Int × Iv) → Iv → HkAcc4 → Iv × HkAcc4
  | 0, _, _, sL, acc => (sL, acc)
  | _, _, [], sL, acc => (sL, acc)
  | n + 1, i, (ki, si) :: rest, sL, acc =>
    let sR := match Nat.ble (Nat.add i 1) r1 with | true => si | false => ivZero
    walkKSList mP hPN r1 n (Nat.add i 1) rest sR (hkFactStep4JumpStrict acc sL sR ki mP hPN)

theorem walkKSList_eq (getKS : Nat → Int × Iv) (mP : Int) (hPN r1 : Nat) :
    ∀ n i xs sL acc,
      n ≤ xs.length →
      (∀ k, k < n → xs.getD k (0, ivZero) = getKS (i + k)) →
      walkKSList mP hPN r1 n i xs sL acc =
        (runEndSL getKS r1 n i sL, evalRunHkLoopFact4 getKS mP hPN r1 n i sL acc)
  | 0, _, _, _, _, _, _ => rfl
  | n + 1, i, [], _, _, hlen, _ => by simp at hlen
  | n + 1, i, (ki, si) :: rest, sL, acc, hlen, hget => by
    unfold walkKSList runEndSL evalRunHkLoopFact4
    dsimp only
    have h0 : getKS i = (ki, si) := by
      have := hget 0 (Nat.zero_lt_succ n)
      simpa [List.getD] using this.symm
    rw [h0]
    dsimp only
    rw [hkFactStep4JumpStrict_eq]
    exact walkKSList_eq getKS mP hPN r1 n (Nat.add i 1) rest
      (match Nat.ble (Nat.add i 1) r1 with | true => si | false => ivZero)
      (hkFactStep4Jump acc sL (match Nat.ble (Nat.add i 1) r1 with | true => si | false => ivZero) ki mP hPN)
      (by simpa using hlen)
      (fun k hk => by
        have := hget (k + 1) (Nat.succ_lt_succ hk)
        have hidx : i + (k + 1) = Nat.add i 1 + k := by change i + (k + 1) = (i + 1) + k; omega
        rw [hidx] at this
        simpa [List.getD] using this)

def evalRunHkChunkedGo (getChunk : Nat → List (Int × Iv)) (mP : Int) (hPN r1 : Nat) :
    Nat → Nat → Nat → Iv → HkAcc4 → HkAcc4
  | 0, _, _, _, acc => acc
  | fuel + 1, rem, i, sL, acc =>
    match Nat.beq rem 0 with
    | true => acc
    | false =>
      let c := Nat.shiftRight i 6
      let off := Nat.sub i (Nat.shiftLeft c 6)
      let avail := Nat.sub 64 off
      let take := match Nat.ble rem avail with | true => rem | false => avail
      let xs := match Nat.beq off 0 with | true => getChunk c | false => (getChunk c).drop off
      let res := walkKSList mP hPN r1 take i xs sL acc
      evalRunHkChunkedGo getChunk mP hPN r1 fuel (Nat.sub rem take) (Nat.add i take) res.1 res.2

private theorem shiftRight6_eq (n : Nat) : Nat.shiftRight n 6 = n / 64 := by
  change n >>> 6 = n / 2 ^ 6; exact Nat.shiftRight_eq_div_pow n 6

private theorem shiftLeft6_eq (n : Nat) : Nat.shiftLeft n 6 = n * 64 := by
  change n <<< 6 = n * 2 ^ 6; exact Nat.shiftLeft_eq n 6

theorem evalRunHkChunkedGo_eq (getKS : Nat → Int × Iv) (getChunk : Nat → List (Int × Iv))
    (hch : ∀ c, c < 136 →
      (getChunk c).length = (if Nat.ble 135 c then 40 else 64) ∧
      ∀ j, j < (getChunk c).length → (getChunk c).getD j (0, ivZero) = getKS (c * 64 + j))
    (mP : Int) (hPN r1 : Nat) :
    ∀ fuel rem i sL acc,
      i + rem ≤ 8680 →
      (rem = 0 ∨ (0 < fuel ∧ rem ≤ (fuel - 1) * 64 + (64 - i % 64))) →
      evalRunHkChunkedGo getChunk mP hPN r1 fuel rem i sL acc =
      evalRunHkLoopFact4 getKS mP hPN r1 rem i sL acc
  | 0, rem, i, sL, acc, _, hinv => by
    rcases hinv with rfl | ⟨hf, _⟩
    · rfl
    · omega
  | fuel + 1, rem, i, sL, acc, hbound, hinv => by
    unfold evalRunHkChunkedGo
    cases hrem0 : Nat.beq rem 0 with
    | true =>
      have : rem = 0 := Nat.eq_of_beq_eq_true hrem0
      subst this; rfl
    | false =>
      have hrem_pos : 0 < rem := by
        cases rem with
        | zero => simp at hrem0
        | succ _ => exact Nat.zero_lt_succ _
      have hinv' : rem ≤ fuel * 64 + (64 - i % 64) := by
        rcases hinv with h0 | ⟨_, hle⟩
        · omega
        · simpa using hle
      dsimp only
      have hc_eq : Nat.shiftRight i 6 = i / 64 := shiftRight6_eq i
      have hc_lt : i / 64 < 136 := by omega
      have hchk := hch (i / 64) hc_lt
      let off := Nat.sub i (Nat.shiftLeft (Nat.shiftRight i 6) 6)
      let avail := Nat.sub 64 off
      let take := match Nat.ble rem avail with | true => rem | false => avail
      let xs := match Nat.beq off 0 with | true => getChunk (Nat.shiftRight i 6) | false => (getChunk (Nat.shiftRight i 6)).drop off
      have hoff_eq : off = i % 64 := by
        dsimp only [off]
        rw [hc_eq, shiftLeft6_eq]
        change i - (i / 64) * 64 = i % 64
        omega
      have hav : avail = 64 - i % 64 := by dsimp only [avail]; rw [hoff_eq]; rfl
      have htake_le_rem : take ≤ rem := by
        dsimp only [take]
        cases hb : Nat.ble rem avail with
        | true => dsimp only; exact Nat.le_refl _
        | false =>
          dsimp only
          have : ¬(rem ≤ avail) := by intro h; rw [Nat.ble_eq_true_of_le h] at hb; cases hb
          exact Nat.le_of_lt (Nat.lt_of_not_le this)
      have htake_le_avail : take ≤ avail := by
        dsimp only [take]
        cases hb : Nat.ble rem avail with
        | true => dsimp only; exact Nat.le_of_ble_eq_true hb
        | false => dsimp only; exact Nat.le_refl _
      have hxs_eq : xs = (getChunk (i / 64)).drop (i % 64) := by
        dsimp only [xs]
        rw [hc_eq]
        cases hb : Nat.beq off 0 with
        | true =>
          dsimp only
          have h0 : i % 64 = 0 := by rw [← hoff_eq]; exact Nat.eq_of_beq_eq_true hb
          rw [h0, List.drop_zero]
        | false => dsimp only; rw [hoff_eq]
      have htake_len : take ≤ xs.length := by
        rw [hxs_eq, List.length_drop, hchk.1]
        cases h135 : Nat.ble 135 (i / 64) with
        | true =>
          have : 135 ≤ i / 64 := Nat.le_of_ble_eq_true h135
          simp only [↓reduceIte]; omega
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]; omega
      have hxs_get : ∀ k, k < take → xs.getD k (0, ivZero) = getKS (i + k) := by
        intro k hk
        rw [hxs_eq]
        have hlt_orig : i % 64 + k < (getChunk (i / 64)).length := by
          have := Nat.lt_of_lt_of_le hk htake_len
          rw [hxs_eq, List.length_drop] at this
          omega
        have hdrop : ((getChunk (i / 64)).drop (i % 64)).getD k (0, ivZero) =
            (getChunk (i / 64)).getD (i % 64 + k) (0, ivZero) := by
          simp only [List.getD, List.getElem?_drop]
        rw [hdrop, hchk.2 (i % 64 + k) hlt_orig]
        exact congrArg getKS (by omega)
      change evalRunHkChunkedGo getChunk mP hPN r1 fuel (Nat.sub rem take) (Nat.add i take)
        (walkKSList mP hPN r1 take i xs sL acc).1 (walkKSList mP hPN r1 take i xs sL acc).2 = _
      have hwalk := walkKSList_eq getKS mP hPN r1 take i xs sL acc htake_len hxs_get
      rw [hwalk]; dsimp only
      have hrem_split : take + Nat.sub rem take = rem := by change take + (rem - take) = rem; omega
      have hnext_inv : Nat.sub rem take = 0 ∨ (0 < fuel ∧ Nat.sub rem take ≤ (fuel - 1) * 64 + (64 - (Nat.add i take) % 64)) := by
        dsimp only [take]
        cases hb : Nat.ble rem avail with
        | true => dsimp only; left; change rem - rem = 0; omega
        | false =>
          dsimp only
          have hgt : avail < rem := by
            have : ¬(rem ≤ avail) := by intro h; rw [Nat.ble_eq_true_of_le h] at hb; cases hb
            omega
          have hmod0 : (i + avail) % 64 = 0 := by omega
          right
          change 0 < fuel ∧ rem - avail ≤ (fuel - 1) * 64 + (64 - (i + avail) % 64)
          omega
      have ih := evalRunHkChunkedGo_eq getKS getChunk hch mP hPN r1 fuel
        (Nat.sub rem take) (Nat.add i take) (runEndSL getKS r1 take i sL)
        (evalRunHkLoopFact4 getKS mP hPN r1 take i sL acc)
        (by change (i + take) + (rem - take) ≤ 8680; omega)
        hnext_inv
      rw [ih]
      have hadd := evalRunHkLoopFact4_add getKS mP hPN r1 take (Nat.sub rem take) i sL acc
      rw [hrem_split] at hadd
      exact hadd.symm

def evalRunsLoopFact4Chunked (getKS : Nat → Int × Iv) (getChunk : Nat → List (Int × Iv))
    (getHeight : Nat → Iv) (mP : Int)
    (hPN hSq h3 h4 nSegs : Nat) : List (Nat × Nat) → HkAcc4 → HdAcc4 → Bool × HkAcc4 × HdAcc4
  | [], hkA, hdA => (true, hkA, hdA)
  | (r0, r1) :: rest, hkA, hdA =>
    let k0 := (getKS r0).1
    let k1 := (getKS r1).1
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
          match getHeight r1 with
          | (Int.ofNat a, Int.ofNat b) => hdFactStep4Strict hdA true (Nat.mul 2 a) (Nat.mul 2 b) k1 mP hPN
          | h1 => hdFactStep4Iv hdA (ivScaleInt h1 (-2)) k1 mP hPN hSq h3 h4
        | false => hdA
      let hd2 :=
        match Nat.ble 1 r0 with
        | true =>
          match getHeight r0 with
          | (Int.ofNat a, Int.ofNat b) => hdFactStep4Strict hd1 false (Nat.mul 2 a) (Nat.mul 2 b) k0 mP hPN
          | h0 => hdFactStep4Iv hd1 (ivScaleInt h0 2) k0 mP hPN hSq h3 h4
        | false => hd1
      let rem := Nat.sub (Nat.add r1 1) r0
      let hk1 := evalRunHkChunkedGo getChunk mP hPN r1 (Nat.add (Nat.shiftRight rem 6) 2) rem r0 ivZero hkA
      evalRunsLoopFact4Chunked getKS getChunk getHeight mP hPN hSq h3 h4 nSegs rest hk1 hd2

private theorem evalRunsLoopFact4Chunked_step (getKS : Nat → Int × Iv) (getChunk : Nat → List (Int × Iv))
    (getHeight : Nat → Iv) (mP : Int) (hPN hSq h3 h4 nSegs : Nat) (rest : List (Nat × Nat))
    (hk1 hk2 : HkAcc4) (hd1 hd2 : HdAcc4) (hhk : hk1 = hk2) (hhd : hd1 = hd2)
    (hrec : ∀ a b, evalRunsLoopFact4Chunked getKS getChunk getHeight mP hPN hSq h3 h4 nSegs rest a b =
      evalRunsLoopFact4 getKS getHeight mP hPN hSq h3 h4 nSegs rest a b) :
    evalRunsLoopFact4Chunked getKS getChunk getHeight mP hPN hSq h3 h4 nSegs rest hk1 hd1 =
    evalRunsLoopFact4 getKS getHeight mP hPN hSq h3 h4 nSegs rest hk2 hd2 := by
  subst hhk; subst hhd; exact hrec hk1 hd1

theorem evalRunsLoopFact4Chunked_eq (getKS : Nat → Int × Iv) (getChunk : Nat → List (Int × Iv))
    (hch : ∀ c, c < 136 →
      (getChunk c).length = (if Nat.ble 135 c then 40 else 64) ∧
      ∀ j, j < (getChunk c).length → (getChunk c).getD j (0, ivZero) = getKS (c * 64 + j))
    (getHeight : Nat → Iv) (mP : Int) (hPN hSq h3 h4 nSegs : Nat) (hn : nSegs ≤ 8679) :
    ∀ runs hkA hdA,
      evalRunsLoopFact4Chunked getKS getChunk getHeight mP hPN hSq h3 h4 nSegs runs hkA hdA =
      evalRunsLoopFact4 getKS getHeight mP hPN hSq h3 h4 nSegs runs hkA hdA
  | [], _, _ => rfl
  | (r0, r1) :: rest, hkA, hdA => by
    unfold evalRunsLoopFact4Chunked evalRunsLoopFact4
    dsimp only
    cases hok : ((Nat.beq r0 0 || Nat.ble (Nat.add hPN 1) (Int.sub (getKS r0).1 mP).natAbs) &&
           (Nat.ble nSegs r1 || Nat.ble (Nat.add hPN 1) (Int.sub (getKS r1).1 mP).natAbs) &&
           Nat.ble (Nat.add r0 1) r1 && Nat.ble r1 nSegs) with
    | false => rfl
    | true =>
      dsimp only
      have h12 := (Bool.and_eq_true _ _).mp hok
      have hr1_le : r1 ≤ nSegs := Nat.le_of_ble_eq_true h12.2
      have h11 := (Bool.and_eq_true _ _).mp h12.1
      have hr0_lt : r0 + 1 ≤ r1 := Nat.le_of_ble_eq_true h11.2
      have hhk : evalRunHkChunkedGo getChunk mP hPN r1
          (Nat.add (Nat.shiftRight (Nat.sub (Nat.add r1 1) r0) 6) 2)
          (Nat.sub (Nat.add r1 1) r0) r0 ivZero hkA =
          evalRunHkLoopFact4 getKS mP hPN r1 (Nat.sub (Nat.add r1 1) r0) r0 ivZero hkA := by
        apply evalRunHkChunkedGo_eq getKS getChunk hch mP hPN r1
        · change r0 + ((r1 + 1) - r0) ≤ 8680; omega
        · right
          rw [shiftRight6_eq]
          change 0 < (r1 + 1 - r0) / 64 + 2 ∧ (r1 + 1 - r0) ≤ ((r1 + 1 - r0) / 64 + 2 - 1) * 64 + (64 - r0 % 64)
          omega
      refine evalRunsLoopFact4Chunked_step getKS getChunk getHeight mP hPN hSq h3 h4 nSegs rest _ _ _ _ hhk ?_
        (evalRunsLoopFact4Chunked_eq getKS getChunk hch getHeight mP hPN hSq h3 h4 nSegs hn rest)
      cases Nat.ble (Nat.add r1 1) nSegs with
      | false =>
        dsimp only
        cases Nat.ble 1 r0 with
        | false => rfl
        | true =>
          dsimp only
          cases getHeight r0 with | mk x0 y0 =>
          cases x0 <;> cases y0 <;> first | rfl | exact hdFactStep4Strict_eq _ _ _ _ _ _ _
      | true =>
        dsimp only
        cases Nat.ble 1 r0 with
        | false =>
          dsimp only
          cases getHeight r1 with | mk x1 y1 =>
          cases x1 <;> cases y1 <;> first | rfl | exact hdFactStep4Strict_eq _ _ _ _ _ _ _
        | true =>
          dsimp only
          cases getHeight r1 with | mk x1 y1 =>
          cases getHeight r0 with | mk x0 y0 =>
          cases x1 <;> cases y1 <;> cases x0 <;> cases y0 <;> dsimp only <;>
            first | rfl | rw [hdFactStep4Strict_eq, hdFactStep4Strict_eq] | rw [hdFactStep4Strict_eq]

def checkLeafPanelDeg4RunsChunked (getKS : Nat → Int × Iv) (getChunk : Nat → List (Int × Iv))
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
      let l4 := Lcur.getD 4 ivZero
      let lTail := sumAbsHi (Lcur.drop 5)
      let c0a := ivAdd (ivAdd cBase (mP, mP)) l0
      let p0 : Poly4 := ((Int.sub c0a.1 lTail, Int.add c0a.2 lTail), ivAdd (Int.ofNat hPN, Int.ofNat hPN) l1, l2, l3, l4)
      let hSq := Nat.mul hPN hPN
      let h3 := Nat.mul hSq hPN
      let h4 := Nat.mul hSq hSq
      let h5 := Nat.mul h4 hPN
      match evalRunsLoopFact4Chunked getKS getChunk getHeight mP hPN hSq h3 h4 nSegs runs hkAcc4Zero hdAcc4Zero with
      | (false, _, _) => false
      | (true, hkA, hdA) =>
        let pr := poly4Add p0 (poly4Add (hdAcc4ToPoly4Strict hPN hSq h3 h4 h5 hdA) (hkAcc4ToPoly4Strict hPN hSq h3 h4 h5 hkA))
        let pp := evalPolysLoop1Int mP (Int.ofNat hPN) polys (pr.1, pr.2.1, pr.2.2.1, pr.2.2.2.1)
        intLeFast 1 (quarticMinLo (pp.1, pp.2.1, pp.2.2.1, pp.2.2.2, pr.2.2.2.2))

theorem checkLeafPanelDeg4RunsChunked_eq (getKS : Nat → Int × Iv) (getChunk : Nat → List (Int × Iv))
    (hch : ∀ c, c < 136 →
      (getChunk c).length = (if Nat.ble 135 c then 40 else 64) ∧
      ∀ j, j < (getChunk c).length → (getChunk c).getD j (0, ivZero) = getKS (c * 64 + j))
    (getHeight : Nat → Iv) (polys : List (List Int × Iv))
    (cBase : Iv) (nSegs : Nat) (hn : nSegs ≤ 8679) (mP hP : Int) (Lcur : LocalPoly) (runs : List (Nat × Nat)) :
    checkLeafPanelDeg4RunsChunked getKS getChunk getHeight polys cBase nSegs mP hP Lcur runs =
    checkLeafPanelDeg4Runs getKS getHeight polys cBase nSegs mP hP Lcur runs := by
  unfold checkLeafPanelDeg4RunsChunked checkLeafPanelDeg4Runs
  cases hP with
  | negSucc _ => rfl
  | ofNat hPN =>
    dsimp only
    cases Nat.ble 1 hPN && Nat.ble (Nat.mul 2 hPN) S with
    | false => rfl
    | true =>
      dsimp only
      rw [evalRunsLoopFact4Chunked_eq getKS getChunk hch getHeight mP hPN _ _ _ nSegs hn]
      cases evalRunsLoopFact4 getKS getHeight mP hPN (Nat.mul hPN hPN) (Nat.mul (Nat.mul hPN hPN) hPN)
          (Nat.mul (Nat.mul hPN hPN) (Nat.mul hPN hPN)) nSegs runs hkAcc4Zero hdAcc4Zero with
      | mk ok rest =>
        cases ok with
        | false => rfl
        | true => rcases rest with ⟨hkA, hdA⟩; simp only [hdAcc4ToPoly4Strict_eq, hkAcc4ToPoly4Strict_eq]

def checkLeafPanelDeg4Chunked (getTree : Nat → TreeNode) (getKS : Nat → Int × Iv)
    (getChunk : Nat → List (Int × Iv)) (getHeight : Nat → Iv) (polys : List (List Int × Iv))
    (cBase : Iv) (nSegs : Nat) (mP hP : Int) (Lcur : LocalPoly) (stillNear : List Nat) : Bool :=
  match mergeNodeRunsNatStrict getTree stillNear with
  | (false, _) => false
  | (true, runs) => checkLeafPanelDeg4RunsChunked getKS getChunk getHeight polys cBase nSegs mP hP Lcur runs

theorem checkLeafPanelDeg4Chunked_eq (getTree : Nat → TreeNode) (getKS : Nat → Int × Iv)
    (getChunk : Nat → List (Int × Iv))
    (hch : ∀ c, c < 136 →
      (getChunk c).length = (if Nat.ble 135 c then 40 else 64) ∧
      ∀ j, j < (getChunk c).length → (getChunk c).getD j (0, ivZero) = getKS (c * 64 + j))
    (getHeight : Nat → Iv) (polys : List (List Int × Iv))
    (cBase : Iv) (nSegs : Nat) (hn : nSegs ≤ 8679) (mP hP : Int) (Lcur : LocalPoly) (stillNear : List Nat) :
    checkLeafPanelDeg4Chunked getTree getKS getChunk getHeight polys cBase nSegs mP hP Lcur stillNear =
    checkLeafPanelDeg4 getTree getKS getHeight polys cBase nSegs mP hP Lcur stillNear := by
  unfold checkLeafPanelDeg4Chunked checkLeafPanelDeg4
  rw [mergeNodeRunsNatStrict_eq]
  cases mergeNodeRunsNat getTree stillNear with
  | mk ok runs =>
    cases ok with
    | false => rfl
    | true => exact checkLeafPanelDeg4RunsChunked_eq getKS getChunk hch getHeight polys cBase nSegs hn mP hP Lcur runs

def checkPairLeafRunsDeg4Chunked (getKS : Nat → Int × Iv) (getChunk : Nat → List (Int × Iv))
    (getHeight : Nat → Iv) (remPolys : List (List Int × Iv)) (cBase : Iv) (nSegs : Nat)
    (mP _hP hHalf : Int) (Ls : LocalPoly) (runs : List (Nat × Nat)) : Bool :=
  let lr := l2lDeg4Both9Strict Ls
  match checkLeafPanelDeg4RunsChunked getKS getChunk getHeight remPolys cBase nSegs (Int.sub mP hHalf) hHalf lr.1 runs with
  | false => false
  | true => checkLeafPanelDeg4RunsChunked getKS getChunk getHeight remPolys cBase nSegs (Int.add mP hHalf) hHalf lr.2 runs

theorem checkPairLeafRunsDeg4Chunked_eq (getKS : Nat → Int × Iv) (getChunk : Nat → List (Int × Iv))
    (hch : ∀ c, c < 136 →
      (getChunk c).length = (if Nat.ble 135 c then 40 else 64) ∧
      ∀ j, j < (getChunk c).length → (getChunk c).getD j (0, ivZero) = getKS (c * 64 + j))
    (getHeight : Nat → Iv) (remPolys : List (List Int × Iv)) (cBase : Iv) (nSegs : Nat) (hn : nSegs ≤ 8679)
    (mP hP hHalf : Int) (Ls : LocalPoly) (runs : List (Nat × Nat)) :
    checkPairLeafRunsDeg4Chunked getKS getChunk getHeight remPolys cBase nSegs mP hP hHalf Ls runs =
    checkPairLeafRunsDeg4 getKS getHeight remPolys cBase nSegs mP hP hHalf Ls runs := by
  unfold checkPairLeafRunsDeg4Chunked checkPairLeafRunsDeg4
  rw [l2lDeg4Both9Strict_eq]
  dsimp only
  rw [checkLeafPanelDeg4RunsChunked_eq getKS getChunk hch getHeight remPolys cBase nSegs hn,
      checkLeafPanelDeg4RunsChunked_eq getKS getChunk hch getHeight remPolys cBase nSegs hn]
  cases checkLeafPanelDeg4Runs getKS getHeight remPolys cBase nSegs (Int.sub mP hHalf) hHalf (l2lDeg4Both9 Ls).1 runs <;> rfl

def verifyPanelTreeChunked (getTree : Nat → TreeNode) (getKS : Nat → Int × Iv)
    (getChunk : Nat → List (Int × Iv)) (getHeight : Nat → Iv) (polys : List (List Int × Iv))
    (cBase : Iv) (nSegs : Nat) :
    Nat → Int → Int → LocalPoly → List Nat → List Nat → Bool × List Nat
  | 0, _, _, _, _, _ => (false, [])
  | fuel + 1, mP, hP, L, active, cmds =>
    match cmds with
    | [] => (false, [])
    | cmd :: rest =>
      match Nat.beq cmd 0 with
      | true =>
        (checkLeafPanelDeg4Chunked getTree getKS getChunk getHeight polys cBase nSegs mP hP L active, rest)
      | false =>
        let isSplit := Nat.mod cmd 2
        let q1 := Nat.div cmd 2
        let doFar := Nat.mod q1 2
        let q2 := Nat.div q1 2
        let thr := thrOfMode (Nat.mod q2 8)
        let mask := Nat.div q2 8
        let L0 := shrinkLocalTo9Thr thr L
        let step1 := match Nat.beq doFar 0 with
                     | true => (L0, active)
                     | false => absorbFarLoop1IntThrStrict thr getTree mP hP 1 128 active L0 []
        let step2 := match Nat.beq mask 0 with
                     | true => (step1.1, polys)
                     | false => absorbPolysMasked1IntThr thr mP hP polys mask step1.1 []
        let Lcur := step2.1; let remPolys := step2.2; let stillNear := step1.2
        match Nat.beq isSplit 1 with
        | true =>
          if hP % 2 != 0 then (false, []) else
          let hHalf := hP / 2
          let Ls := shrinkLocalTo9Thr thr Lcur
          match rest with
          | 0 :: 0 :: restTail =>
            match mergeNodeRunsNatStrict getTree stillNear with
            | (false, _) => (false, [])
            | (true, runs) =>
              (checkPairLeafRunsDeg4Chunked getKS getChunk getHeight remPolys cBase nSegs mP hP hHalf Ls runs, restTail)
          | _ =>
            let lr := l2lDeg8Both9Strict Ls
            match verifyPanelTreeChunked getTree getKS getChunk getHeight remPolys cBase nSegs
                fuel (Int.sub mP hHalf) hHalf lr.1 stillNear rest with
            | (false, _) => (false, [])
            | (true, rest2) =>
              verifyPanelTreeChunked getTree getKS getChunk getHeight remPolys cBase nSegs
                fuel (Int.add mP hHalf) hHalf lr.2 stillNear rest2
        | false =>
          (checkLeafPanelDeg4Chunked getTree getKS getChunk getHeight remPolys cBase nSegs mP hP Lcur stillNear, rest)

private theorem verifyPanelTreeChunkedBody_eq (getTree : Nat → TreeNode) (getKS : Nat → Int × Iv)
    (getChunk : Nat → List (Int × Iv))
    (hch : ∀ c, c < 136 →
      (getChunk c).length = (if Nat.ble 135 c then 40 else 64) ∧
      ∀ j, j < (getChunk c).length → (getChunk c).getD j (0, ivZero) = getKS (c * 64 + j))
    (getHeight : Nat → Iv) (cBase : Iv) (nSegs : Nat) (hn : nSegs ≤ 8679) (isSplit thr : Nat)
    (mP hP : Int) (rest : List Nat) (Lcur : LocalPoly) (rp : List (List Int × Iv)) (sn : List Nat)
    (f1 f2 : List (List Int × Iv) → Int → Int → LocalPoly → List Nat → List Nat → Bool × List Nat)
    (hf : ∀ rp m h l s r, f1 rp m h l s r = f2 rp m h l s r) :
    (match Nat.beq isSplit 1 with
     | true =>
       if hP % 2 != 0 then (false, []) else
       let hHalf := hP / 2
       let Ls := shrinkLocalTo9Thr thr Lcur
       match rest with
       | 0 :: 0 :: restTail =>
         match mergeNodeRunsNatStrict getTree sn with
         | (false, _) => (false, [])
         | (true, runs) =>
           (checkPairLeafRunsDeg4Chunked getKS getChunk getHeight rp cBase nSegs mP hP hHalf Ls runs, restTail)
       | _ =>
         let lr := l2lDeg8Both9Strict Ls
         match f1 rp (Int.sub mP hHalf) hHalf lr.1 sn rest with
         | (false, _) => (false, [])
         | (true, rest2) => f1 rp (Int.add mP hHalf) hHalf lr.2 sn rest2
     | false =>
       (checkLeafPanelDeg4Chunked getTree getKS getChunk getHeight rp cBase nSegs mP hP Lcur sn, rest)) =
    (match Nat.beq isSplit 1 with
     | true =>
       if hP % 2 != 0 then (false, []) else
       let hHalf := hP / 2
       let Ls := shrinkLocalTo9Thr thr Lcur
       match rest with
       | 0 :: 0 :: restTail =>
         match mergeNodeRunsNat getTree sn with
         | (false, _) => (false, [])
         | (true, runs) =>
           (checkPairLeafRunsDeg4 getKS getHeight rp cBase nSegs mP hP hHalf Ls runs, restTail)
       | _ =>
         let lr := l2lDeg8Both9 Ls
         match f2 rp (Int.sub mP hHalf) hHalf lr.1 sn rest with
         | (false, _) => (false, [])
         | (true, rest2) => f2 rp (Int.add mP hHalf) hHalf lr.2 sn rest2
     | false =>
       (checkLeafPanelDeg4 getTree getKS getHeight rp cBase nSegs mP hP Lcur sn, rest)) := by
  cases Nat.beq isSplit 1 with
  | false =>
    rw [checkLeafPanelDeg4Chunked_eq getTree getKS getChunk hch getHeight rp cBase nSegs hn]
  | true =>
    dsimp only
    cases (hP % 2 != 0) with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hrec : ∀ (r : List Nat),
          (let lr := l2lDeg8Both9Strict (shrinkLocalTo9Thr thr Lcur)
           match f1 rp (Int.sub mP (hP / 2)) (hP / 2) lr.1 sn r with
           | (false, _) => (false, [])
           | (true, rest2) => f1 rp (Int.add mP (hP / 2)) (hP / 2) lr.2 sn rest2) =
          (let lr := l2lDeg8Both9 (shrinkLocalTo9Thr thr Lcur)
           match f2 rp (Int.sub mP (hP / 2)) (hP / 2) lr.1 sn r with
           | (false, _) => (false, [])
           | (true, rest2) => f2 rp (Int.add mP (hP / 2)) (hP / 2) lr.2 sn rest2) := by
        intro r
        dsimp only
        rw [l2lDeg8Both9Strict_eq, hf]
        cases f2 rp (Int.sub mP (hP / 2)) (hP / 2) (l2lDeg8Both9 (shrinkLocalTo9Thr thr Lcur)).1 sn r with
        | mk ok r2 => cases ok <;> simp only [hf]
      cases rest with
      | nil => exact hrec []
      | cons c1 rt1 =>
        cases c1 with
        | succ c1' => exact hrec ((c1' + 1) :: rt1)
        | zero =>
          cases rt1 with
          | nil => exact hrec [0]
          | cons c2 rt2 =>
            cases c2 with
            | succ c2' => exact hrec (0 :: (c2' + 1) :: rt2)
            | zero =>
              rw [mergeNodeRunsNatStrict_eq]
              cases mergeNodeRunsNat getTree sn with
              | mk ok runs => cases ok <;> simp only [checkPairLeafRunsDeg4Chunked_eq getKS getChunk hch getHeight rp cBase nSegs hn]

theorem verifyPanelTreeChunked_eq (getTree : Nat → TreeNode) (getKS : Nat → Int × Iv)
    (getChunk : Nat → List (Int × Iv))
    (hch : ∀ c, c < 136 →
      (getChunk c).length = (if Nat.ble 135 c then 40 else 64) ∧
      ∀ j, j < (getChunk c).length → (getChunk c).getD j (0, ivZero) = getKS (c * 64 + j))
    (getHeight : Nat → Iv) (cBase : Iv) (nSegs : Nat) (hn : nSegs ≤ 8679) :
    ∀ (fuel : Nat) (polys : List (List Int × Iv)) (mP hP : Int) (L : LocalPoly) (active cmds : List Nat),
      verifyPanelTreeChunked getTree getKS getChunk getHeight polys cBase nSegs fuel mP hP L active cmds =
      verifyPanelTreeFast getTree getKS getHeight polys cBase nSegs fuel mP hP L active cmds
  | 0, _, _, _, _, _, _ => rfl
  | _ + 1, _, _, _, _, _, [] => rfl
  | fuel + 1, polys, mP, hP, L, active, cmd :: rest => by
    unfold verifyPanelTreeChunked verifyPanelTreeFast
    dsimp only
    cases Nat.beq cmd 0 with
    | true =>
      rw [checkLeafPanelDeg4Chunked_eq getTree getKS getChunk hch getHeight polys cBase nSegs hn]
    | false =>
      simp only [absorbFarLoop1IntThrStrict_eq]
      have hbody := fun Lcur rp sn => verifyPanelTreeChunkedBody_eq getTree getKS getChunk hch getHeight cBase nSegs hn
        (Nat.mod cmd 2) (thrOfMode (Nat.mod (Nat.div (Nat.div cmd 2) 2) 8)) mP hP rest Lcur rp sn
        (fun rp m h l s r => verifyPanelTreeChunked getTree getKS getChunk getHeight rp cBase nSegs fuel m h l s r)
        (fun rp m h l s r => verifyPanelTreeFast getTree getKS getHeight rp cBase nSegs fuel m h l s r)
        (fun rp m h l s r => verifyPanelTreeChunked_eq getTree getKS getChunk hch getHeight cBase nSegs hn fuel rp m h l s r)
      cases Nat.beq (Nat.mod (Nat.div cmd 2) 2) 0 with
      | true =>
        dsimp only
        cases Nat.beq (Nat.div (Nat.div (Nat.div cmd 2) 2) 8) 0 with
        | true => exact hbody _ _ _
        | false =>
          dsimp only
          exact hbody _ _ _
      | false =>
        dsimp only
        cases Nat.beq (Nat.div (Nat.div (Nat.div cmd 2) 2) 8) 0 with
        | true => exact hbody _ _ _
        | false =>
          dsimp only
          exact hbody _ _ _

theorem panelTreeChunked_ok {getTree : Nat → TreeNode} {getKS : Nat → Int × Iv}
    {getChunk : Nat → List (Int × Iv)}
    (hch : ∀ c, c < 136 →
      (getChunk c).length = (if Nat.ble 135 c then 40 else 64) ∧
      ∀ j, j < (getChunk c).length → (getChunk c).getD j (0, ivZero) = getKS (c * 64 + j))
    {getHeight : Nat → Iv} {polys : List (List Int × Iv)} {cBase : Iv} {nSegs fuel : Nat} (hn : nSegs ≤ 8679)
    {mP hP : Int} {L : LocalPoly} {active cmds : List Nat}
    (h : verifyPanelTreeChunked getTree getKS getChunk getHeight polys cBase nSegs fuel mP hP L active cmds = (true, [])) :
    verifyPanelTreeFast getTree getKS getHeight polys cBase nSegs fuel mP hP L active cmds = (true, []) := by
  rwa [← verifyPanelTreeChunked_eq getTree getKS getChunk hch getHeight cBase nSegs hn]

end Trace86.Fmm

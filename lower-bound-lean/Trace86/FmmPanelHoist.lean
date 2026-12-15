module

public import Trace86.FmmPoly1Int

@[expose] public section

namespace Trace86.Fmm

open AuxCore

def HOIST_THR_HK : Nat :=
  100000000000000000000000000000000000000000000000000000000000000000000000000000000000

def HOIST_THR_HD : Nat :=
  10000000000000000000000000000000000000000000000000000

def ivDivPow2H (x : Iv) (pw : Nat) : Iv :=
  let pm1 := Nat.sub pw 1
  let lo := match x.1 with
    | Int.ofNat a => Int.ofNat (Nat.div a pw)
    | Int.negSucc a => Int.negSucc (Nat.div a pw)
  let hi := match x.2 with
    | Int.ofNat a => Int.ofNat (Nat.div (Nat.add a pm1) pw)
    | Int.negSucc a => Int.negOfNat (Nat.div (Nat.add a 1) pw)
  (lo, hi)

def ivMulDivPow2H (x : Iv) (c pw : Nat) : Iv :=
  let pm1 := Nat.sub pw 1
  let lo := match x.1 with
    | Int.ofNat a => Int.ofNat (Nat.div (Nat.mul a c) pw)
    | Int.negSucc a => Int.negSucc (Nat.div (Nat.sub (Nat.mul (Nat.add a 1) c) 1) pw)
  let hi := match x.2 with
    | Int.ofNat a => Int.ofNat (Nat.div (Nat.add (Nat.mul a c) pm1) pw)
    | Int.negSucc a => Int.negOfNat (Nat.div (Nat.mul (Nat.add a 1) c) pw)
  (lo, hi)

def splitPoly3H (p : Poly3) : Poly3 × Poly3 :=
  let c0 := p.1; let c1 := p.2.1; let c2 := p.2.2.1; let c3 := p.2.2.2
  let c1_2 := ivDivPow2H c1 2; let c2_2 := ivDivPow2H c2 2; let c2_4 := ivDivPow2H c2 4
  let c3_8 := ivDivPow2H c3 8; let c3_38 := ivMulDivPow2H c3 3 8
  let e0 := ivAdd c0 c2_4; let o0 := ivAdd c1_2 c3_8
  let e1 := ivAdd c1_2 c3_38; let o1 := c2_2
  ((ivSub e0 o0, ivSub e1 o1, ivSub c2_4 c3_38, c3_8),
   (ivAdd e0 o0, ivAdd e1 o1, ivAdd c2_4 c3_38, c3_8))

abbrev KnotItem := Int × Bool × Nat × Nat
abbrev KnotList := List KnotItem

def extractRunHk (getKS : Nat → Int × Iv) (r1 : Nat) :
    Nat → Nat → Iv → KnotList → Option KnotList
  | 0, _, _, acc => some acc
  | n + 1, i, sL, acc =>
    let ks := getKS i
    let sR := match Nat.ble (Nat.add i 1) r1 with | true => ks.2 | false => ivZero
    let jLo := Int.sub sR.1 sL.2
    let jHi := Int.sub sR.2 sL.1
    match jLo, jHi with
    | Int.ofNat a, Int.ofNat b =>
      extractRunHk getKS r1 n (Nat.add i 1) sR ((ks.1, true, Nat.mul 2 a, Nat.mul 2 b) :: acc)
    | Int.negSucc a, Int.negSucc b =>
      extractRunHk getKS r1 n (Nat.add i 1) sR ((ks.1, false, Nat.mul 2 (Nat.add b 1), Nat.mul 2 (Nat.add a 1)) :: acc)
    | _, _ => none

def extractRunsItems (getKS : Nat → Int × Iv) (getHeight : Nat → Iv) (nSegs : Nat) :
    List (Nat × Nat) → KnotList → KnotList → Option (KnotList × KnotList)
  | [], hks, hds => some (hks, hds)
  | (r0, r1) :: rest, hks, hds =>
    match Nat.ble (Nat.add r0 1) r1 && Nat.ble r1 nSegs with
    | false => none
    | true =>
      let hds1 :=
        match Nat.ble (Nat.add r1 1) nSegs with
        | false => some hds
        | true =>
          let h1 := getHeight r1
          match h1.1, h1.2 with
          | Int.ofNat a, Int.ofNat b => some (((getKS r1).1, true, Nat.mul 2 a, Nat.mul 2 b) :: hds)
          | _, _ => none
      match hds1 with
      | none => none
      | some hds1' =>
        let hds2 :=
          match Nat.ble 1 r0 with
          | false => some hds1'
          | true =>
            let h0 := getHeight r0
            match h0.1, h0.2 with
            | Int.ofNat a, Int.ofNat b => some (((getKS r0).1, false, Nat.mul 2 a, Nat.mul 2 b) :: hds1')
            | _, _ => none
        match hds2 with
        | none => none
        | some hds2' =>
          match extractRunHk getKS r1 (Nat.sub (Nat.add r1 1) r0) r0 ivZero hks with
          | none => none
          | some hks' => extractRunsItems getKS getHeight nSegs rest hks' hds2'

def hoistHkList (thrHk : Nat) (mP : Int) (hPN h4 : Nat) :
    KnotList → HkAcc → KnotList → Bool × HkAcc × KnotList
  | [], acc, rem => (false, acc, rem)
  | it :: rest, acc, rem =>
    let d := (Int.sub it.1 mP).natAbs
    let ok :=
      match Nat.ble (Nat.mul 2 hPN) d with
      | false => false
      | true =>
        let dn := Nat.sub d hPN
        Nat.ble (Nat.mul it.2.2.2 h4) (Nat.mul thrHk (Nat.mul dn dn))
    match ok with
    | true =>
      let r := hoistHkList thrHk mP hPN h4 rest (hkFactStep acc it.2.1 it.2.2.1 it.2.2.2 it.1 mP hPN) rem
      (true, r.2.1, r.2.2)
    | false => hoistHkList thrHk mP hPN h4 rest acc (it :: rem)

def hoistHdList (thrHd : Nat) (mP : Int) (hPN h4 : Nat) :
    KnotList → HdAcc → KnotList → Bool × HdAcc × KnotList
  | [], acc, rem => (false, acc, rem)
  | it :: rest, acc, rem =>
    let d := (Int.sub it.1 mP).natAbs
    let ok :=
      match Nat.ble (Nat.mul 2 hPN) d with
      | false => false
      | true =>
        let dn := Nat.sub d hPN
        Nat.ble (Nat.mul it.2.2.2 h4) (Nat.mul thrHd (Nat.mul dn (Nat.mul dn dn)))
    match ok with
    | true =>
      let r := hoistHdList thrHd mP hPN h4 rest (hdFactStep acc it.2.1 it.2.2.1 it.2.2.2 it.1 mP hPN) rem
      (true, r.2.1, r.2.2)
    | false => hoistHdList thrHd mP hPN h4 rest acc (it :: rem)

def evalAllHkList (mP : Int) (hPN : Nat) : KnotList → HkAcc → HkAcc
  | [], acc => acc
  | it :: rest, acc => evalAllHkList mP hPN rest (hkFactStep acc it.2.1 it.2.2.1 it.2.2.2 it.1 mP hPN)

def evalAllHdList (mP : Int) (hPN : Nat) : KnotList → HdAcc → Bool × HdAcc
  | [], acc => (true, acc)
  | it :: rest, acc =>
    match Nat.ble (Nat.add hPN 1) (Int.sub it.1 mP).natAbs with
    | false => (false, acc)
    | true => evalAllHdList mP hPN rest (hdFactStep acc it.2.1 it.2.2.1 it.2.2.2 it.1 mP hPN)

def poly3ZeroH : Poly3 := (ivZero, ivZero, ivZero, ivZero)

def verifyHoistSub (thrHk thrHd : Nat) (polys : List (List Int × Iv)) (cBase : Iv) :
    Nat → Int → Int → LocalPoly → Poly3 → KnotList → KnotList → List Nat → Bool × List Nat
  | 0, _, _, _, _, _, _, _ => (false, [])
  | _, _, _, _, _, _, _, [] => (false, [])
  | fuel + 1, mP, hP, L, pCarry, hks, hds, cmd :: rest =>
    match hP with
    | Int.negSucc _ => (false, [])
    | Int.ofNat hPN =>
      match Nat.ble 1 hPN && Nat.ble (Nat.mul 2 hPN) S with
      | false => (false, [])
      | true =>
        match Nat.beq cmd 0 with
        | true =>
          let l0 := L.getD 0 ivZero; let l1 := L.getD 1 ivZero; let l2 := L.getD 2 ivZero; let l3 := L.getD 3 ivZero
          let lTail := sumAbsHi (L.drop 4)
          let c0a := ivAdd (ivAdd cBase (mP, mP)) l0
          let p0 : Poly3 := ((Int.sub c0a.1 lTail, Int.add c0a.2 lTail), ivAdd (hP, hP) l1, l2, l3)
          let hSq := Nat.mul hPN hPN; let h3 := Nat.mul hSq hPN; let h4 := Nat.mul hSq hSq
          match evalAllHdList mP hPN hds hdAccZero with
          | (false, _) => (false, [])
          | (true, hdA) =>
            let hkA := evalAllHkList mP hPN hks hkAccZero
            let pRuns := poly3Add (poly3Add p0 pCarry) (poly3Add (hdAccToPoly3 hPN hSq h3 h4 hdA) (hkAccToPoly3 hPN hSq h3 h4 hkA))
            let pAll := evalPolysLoop1Int mP hP polys pRuns
            (intLeFast 1 (cubicMinLo pAll), rest)
        | false =>
          match Nat.beq (Nat.mod hPN 2) 0 with
          | false => (false, [])
          | true =>
            let hSq := Nat.mul hPN hPN; let h4 := Nat.mul hSq hSq
            let (anyHk, hkH, hksRem) := hoistHkList thrHk mP hPN h4 hks hkAccZero []
            let (anyHd, hdH, hdsRem) := hoistHdList thrHd mP hPN h4 hds hdAccZero []
            let pNew :=
              match anyHk || anyHd with
              | false => pCarry
              | true =>
                let h3 := Nat.mul hSq hPN
                let p1 := match anyHk with | true => poly3Add pCarry (hkAccToPoly3 hPN hSq h3 h4 hkH) | false => pCarry
                match anyHd with | true => poly3Add p1 (hdAccToPoly3 hPN hSq h3 h4 hdH) | false => p1
            let (pL, pR) := splitPoly3H pNew
            let hh := Int.ofNat (Nat.div hPN 2)
            let Ls := shrinkLocalTo9 L
            let (LL, LR) := match rest with | 0 :: 0 :: _ => l2lDeg3Both9 Ls | _ => l2lDeg8Both9 Ls
            match verifyHoistSub thrHk thrHd polys cBase fuel (Int.sub mP hh) hh LL pL hksRem hdsRem rest with
            | (false, _) => (false, [])
            | (true, rest2) => verifyHoistSub thrHk thrHd polys cBase fuel (Int.add mP hh) hh LR pR hksRem hdsRem rest2

def isPureNoM2L : List Nat → Nat → Bool
  | _, 0 => true
  | [], _ => false
  | cmd :: rest, need =>
    match Nat.beq cmd 0 with
    | true => isPureNoM2L rest (Nat.sub need 1)
    | false =>
      match Nat.beq cmd 5 || Nat.beq cmd 1 with
      | true => isPureNoM2L rest (Nat.add need 1)
      | false => false

theorem isPureNoM2L_append_true :
    ∀ (xs ys : List Nat) (n : Nat),
      isPureNoM2L xs n = true → isPureNoM2L (xs ++ ys) n = true
  | xs, ys, 0, _ => by cases (xs ++ ys) <;> rfl
  | [], _, _ + 1, h => by simp [isPureNoM2L] at h
  | c :: rest, ys, n + 1, h => by
    simp only [List.cons_append, isPureNoM2L] at h ⊢
    cases hc0 : Nat.beq c 0 with
    | true => rw [hc0] at h; dsimp only at h ⊢; exact isPureNoM2L_append_true rest ys _ h
    | false =>
      rw [hc0] at h; dsimp only at h ⊢
      cases hc51 : (Nat.beq c 5 || Nat.beq c 1) with
      | false => rw [hc51] at h; cases h
      | true => rw [hc51] at h; dsimp only at h ⊢; exact isPureNoM2L_append_true rest ys _ h

private theorem verifyHoistSub_nil (thrHk thrHd : Nat) (polys : List (List Int × Iv)) (cBase : Iv)
    (fuel : Nat) (mP hP : Int) (L : LocalPoly) (pCarry : Poly3) (hks hds : KnotList) :
    verifyHoistSub thrHk thrHd polys cBase fuel mP hP L pCarry hks hds [] = (false, []) := by
  cases fuel <;> rfl

theorem verifyHoistSub_suffix (thrHk thrHd : Nat) (polys : List (List Int × Iv)) (cBase : Iv) :
    ∀ (fuel : Nat) (mP hP : Int) (L : LocalPoly) (pCarry : Poly3) (hks hds : KnotList) (cmds1 rem cmds2 : List Nat),
      verifyHoistSub thrHk thrHd polys cBase fuel mP hP L pCarry hks hds cmds1 = (true, rem) →
      verifyHoistSub thrHk thrHd polys cBase fuel mP hP L pCarry hks hds (cmds1 ++ cmds2) = (true, rem ++ cmds2)
  | 0, _, _, _, _, _, _, _, _, _, h => by simp [verifyHoistSub] at h
  | _ + 1, _, _, _, _, _, _, [], _, _, h => by simp [verifyHoistSub] at h
  | fuel + 1, mP, hP, L, pCarry, hks, hds, cmd :: rest, rem, cmds2, h => by
    simp only [List.cons_append]
    cases hP with
    | negSucc _ => simp [verifyHoistSub] at h
    | ofNat hPN =>
      unfold verifyHoistSub at h ⊢; dsimp only at h ⊢
      cases hhok : (Nat.ble 1 hPN && Nat.ble (Nat.mul 2 hPN) S) with
      | false => rw [hhok] at h; simp at h
      | true =>
        rw [hhok] at h; dsimp only at h ⊢
        cases hcmd0 : Nat.beq cmd 0 with
        | true =>
          rw [hcmd0] at h; dsimp only at h ⊢
          cases hhd : evalAllHdList mP hPN hds hdAccZero with
          | mk okHd hdA =>
            cases okHd with
            | false => rw [hhd] at h; simp at h
            | true =>
              rw [hhd] at h; dsimp only at h ⊢
              have h1 := congrArg Prod.fst h
              have h2 := congrArg Prod.snd h
              dsimp only at h1 h2; rw [h1, h2]
        | false =>
          rw [hcmd0] at h; dsimp only at h ⊢
          cases hmod : Nat.beq (Nat.mod hPN 2) 0 with
          | false => rw [hmod] at h; simp at h
          | true =>
            rw [hmod] at h; dsimp only at h ⊢
            let hSq := Nat.mul hPN hPN
            let h3 := Nat.mul hSq hPN
            let h4 := Nat.mul hSq hSq
            let rHk := hoistHkList thrHk mP hPN h4 hks hkAccZero []
            let rHd := hoistHdList thrHd mP hPN h4 hds hdAccZero []
            let pNew := match rHk.1 || rHd.1 with
              | false => pCarry
              | true =>
                let p1 := match rHk.1 with | true => poly3Add pCarry (hkAccToPoly3 hPN hSq h3 h4 rHk.2.1) | false => pCarry
                match rHd.1 with | true => poly3Add p1 (hdAccToPoly3 hPN hSq h3 h4 rHd.2.1) | false => p1
            let hh := Int.ofNat (Nat.div hPN 2)
            have hstep : ∀ (lr : LocalPoly × LocalPoly) (r : List Nat),
                (match verifyHoistSub thrHk thrHd polys cBase fuel (Int.sub mP hh) hh lr.1 (splitPoly3H pNew).1 rHk.2.2 rHd.2.2 r with
                 | (false, _) => (false, [])
                 | (true, rest2) => verifyHoistSub thrHk thrHd polys cBase fuel (Int.add mP hh) hh lr.2 (splitPoly3H pNew).2 rHk.2.2 rHd.2.2 rest2) = (true, rem) →
                (match verifyHoistSub thrHk thrHd polys cBase fuel (Int.sub mP hh) hh lr.1 (splitPoly3H pNew).1 rHk.2.2 rHd.2.2 (r ++ cmds2) with
                 | (false, _) => (false, [])
                 | (true, rest2) => verifyHoistSub thrHk thrHd polys cBase fuel (Int.add mP hh) hh lr.2 (splitPoly3H pNew).2 rHk.2.2 rHd.2.2 rest2) = (true, rem ++ cmds2) := by
              intro lr r hr
              cases hL : verifyHoistSub thrHk thrHd polys cBase fuel (Int.sub mP hh) hh lr.1 (splitPoly3H pNew).1 rHk.2.2 rHd.2.2 r with
              | mk okL rest2 =>
                cases okL with
                | false => rw [hL] at hr; simp at hr
                | true =>
                  rw [hL] at hr; dsimp only at hr
                  have hL' := verifyHoistSub_suffix thrHk thrHd polys cBase fuel (Int.sub mP hh) hh lr.1 (splitPoly3H pNew).1 rHk.2.2 rHd.2.2 r rest2 cmds2 hL
                  rw [hL']; dsimp only
                  exact verifyHoistSub_suffix thrHk thrHd polys cBase fuel (Int.add mP hh) hh lr.2 (splitPoly3H pNew).2 rHk.2.2 rHd.2.2 rest2 rem cmds2 hr
            cases rest with
            | nil =>
              dsimp only at h
              rw [verifyHoistSub_nil] at h; simp at h
            | cons c1 rt1 =>
              cases c1 with
              | succ c1' =>
                simp only [List.cons_append]
                exact hstep (l2lDeg8Both9 (shrinkLocalTo9 L)) ((c1' + 1) :: rt1) h
              | zero =>
                cases rt1 with
                | nil =>
                  cases fuel with
                  | zero => simp [verifyHoistSub] at h
                  | succ f' =>
                    unfold verifyHoistSub at h; dsimp only at h
                    cases h1 : (Nat.ble 1 (Nat.div hPN 2) && Nat.ble (Nat.mul 2 (Nat.div hPN 2)) S) with
                    | false => rw [h1] at h; simp at h
                    | true =>
                      rw [h1] at h; dsimp only at h
                      cases h2 : evalAllHdList (Int.sub mP hh) (Nat.div hPN 2) rHd.2.2 hdAccZero with
                      | mk ok2 hd2 =>
                        cases ok2 with
                        | false => rw [h2] at h; simp at h
                        | true =>
                          rw [h2] at h; dsimp only at h
                          cases h3 : intLeFast 1 (cubicMinLo _) with
                          | false => rw [h3] at h; simp at h
                          | true => rw [h3] at h; simp at h
                | cons c2 rt2 =>
                  cases c2 with
                  | succ c2' =>
                    simp only [List.cons_append]
                    exact hstep (l2lDeg8Both9 (shrinkLocalTo9 L)) (0 :: (c2' + 1) :: rt2) h
                  | zero =>
                    simp only [List.cons_append]
                    exact hstep (l2lDeg3Both9 (shrinkLocalTo9 L)) (0 :: 0 :: rt2) h

theorem verifyHoistSub_pure_bal (thrHk thrHd : Nat) (polys : List (List Int × Iv)) (cBase : Iv) :
    ∀ (fuel : Nat) (mP hP : Int) (L : LocalPoly) (pCarry : Poly3) (hks hds : KnotList) (cmds1 rem : List Nat) (k : Nat),
      verifyHoistSub thrHk thrHd polys cBase fuel mP hP L pCarry hks hds cmds1 = (true, rem) →
      isPureNoM2L cmds1 (k + 1) = true →
      isPureNoM2L rem k = true ∧
      ∀ (n : Nat) (l2 : List Nat), isPureNoM2L (cmds1 ++ l2) (n + 1) = isPureNoM2L (rem ++ l2) n
  | 0, _, _, _, _, _, _, _, _, _, h, _ => by simp [verifyHoistSub] at h
  | _ + 1, _, _, _, _, _, _, [], _, _, h, _ => by simp [verifyHoistSub] at h
  | fuel + 1, mP, hP, L, pCarry, hks, hds, cmd :: rest, rem, k, h, hpure => by
    cases hP with
    | negSucc _ => simp [verifyHoistSub] at h
    | ofNat hPN =>
      unfold verifyHoistSub at h; dsimp only at h
      cases hhok : (Nat.ble 1 hPN && Nat.ble (Nat.mul 2 hPN) S) with
      | false => rw [hhok] at h; simp at h
      | true =>
        rw [hhok] at h; dsimp only at h
        cases hcmd0 : Nat.beq cmd 0 with
        | true =>
          rw [hcmd0] at h; dsimp only at h
          simp only [isPureNoM2L, hcmd0] at hpure
          cases hhd : evalAllHdList mP hPN hds hdAccZero with
          | mk okHd hdA =>
            cases okHd with
            | false => rw [hhd] at h; simp at h
            | true =>
              rw [hhd] at h; dsimp only at h
              have hrem : rest = rem := congrArg Prod.snd h
              subst hrem
              refine ⟨hpure, fun n l2 => ?_⟩
              simp only [List.cons_append, isPureNoM2L, hcmd0]; rfl
        | false =>
          rw [hcmd0] at h; dsimp only at h
          simp only [isPureNoM2L, hcmd0] at hpure
          cases hc51 : (Nat.beq cmd 5 || Nat.beq cmd 1) with
          | false => rw [hc51] at hpure; cases hpure
          | true =>
            rw [hc51] at hpure; dsimp only at hpure
            cases hmod : Nat.beq (Nat.mod hPN 2) 0 with
            | false => rw [hmod] at h; simp at h
            | true =>
              rw [hmod] at h; dsimp only at h
              let hSq := Nat.mul hPN hPN
              let h3 := Nat.mul hSq hPN
              let h4 := Nat.mul hSq hSq
              let rHk := hoistHkList thrHk mP hPN h4 hks hkAccZero []
              let rHd := hoistHdList thrHd mP hPN h4 hds hdAccZero []
              let pNew := match rHk.1 || rHd.1 with
                | false => pCarry
                | true =>
                  let p1 := match rHk.1 with | true => poly3Add pCarry (hkAccToPoly3 hPN hSq h3 h4 rHk.2.1) | false => pCarry
                  match rHd.1 with | true => poly3Add p1 (hdAccToPoly3 hPN hSq h3 h4 rHd.2.1) | false => p1
              let hh := Int.ofNat (Nat.div hPN 2)
              let lr := match rest with | 0 :: 0 :: _ => l2lDeg3Both9 (shrinkLocalTo9 L) | _ => l2lDeg8Both9 (shrinkLocalTo9 L)
              change (match verifyHoistSub thrHk thrHd polys cBase fuel (Int.sub mP hh) hh lr.1 (splitPoly3H pNew).1 rHk.2.2 rHd.2.2 rest with
                | (false, _) => (false, [])
                | (true, rest2) => verifyHoistSub thrHk thrHd polys cBase fuel (Int.add mP hh) hh lr.2 (splitPoly3H pNew).2 rHk.2.2 rHd.2.2 rest2) = (true, rem) at h
              cases hL : verifyHoistSub thrHk thrHd polys cBase fuel (Int.sub mP hh) hh lr.1 (splitPoly3H pNew).1 rHk.2.2 rHd.2.2 rest with
              | mk okL rest2 =>
                cases okL with
                | false => rw [hL] at h; simp at h
                | true =>
                  rw [hL] at h; dsimp only at h
                  obtain ⟨hp2, hbal1⟩ := verifyHoistSub_pure_bal thrHk thrHd polys cBase fuel (Int.sub mP hh) hh lr.1 (splitPoly3H pNew).1 rHk.2.2 rHd.2.2 rest rest2 (k + 1) hL hpure
                  obtain ⟨hpRem, hbal2⟩ := verifyHoistSub_pure_bal thrHk thrHd polys cBase fuel (Int.add mP hh) hh lr.2 (splitPoly3H pNew).2 rHk.2.2 rHd.2.2 rest2 rem k h hp2
                  refine ⟨hpRem, fun n l2 => ?_⟩
                  simp only [List.cons_append, isPureNoM2L, hcmd0, hc51]
                  rw [show Nat.add (n + 1) 1 = (n + 1) + 1 from rfl, hbal1 (n + 1) l2, hbal2 n l2]

end Trace86.Fmm

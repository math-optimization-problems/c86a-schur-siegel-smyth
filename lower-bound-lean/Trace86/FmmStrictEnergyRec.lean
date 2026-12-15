module

public import Trace86.FmmStrictEnergy

@[expose] public section

namespace Trace86.Fmm

open AuxCore

def acc1AddMulSNatStrict (a : Acc1) (wNeg : Bool) (wLo wHi : Nat) (x : SNat) : Acc1 :=
  let pLo := Nat.shiftRight (Nat.mul wLo x.2.1) 100
  let pHi := Nat.shiftRight (Nat.add (Nat.mul wHi x.2.2) Sm1) 100
  match Bool.xor wNeg x.1 with
  | false => (Nat.add a.1 pLo, a.2.1, Nat.add a.2.2.1 pHi, a.2.2.2)
  | true => (a.1, Nat.add a.2.1 pHi, a.2.2.1, Nat.add a.2.2.2 pLo)

theorem acc1AddMulSNatStrict_eq (a : Acc1) (wNeg : Bool) (wLo wHi : Nat) (x : SNat) :
    acc1AddMulSNatStrict a wNeg wLo wHi x = acc1AddMulSNat a wNeg wLo wHi x := by
  have hsh : ∀ n, Nat.shiftRight n 100 = Nat.div n S := shiftRight100_eq
  rcases a with ⟨a1, a21, a221, a222⟩
  rcases x with ⟨x1, x21, x22⟩
  unfold acc1AddMulSNatStrict acc1AddMulSNat
  dsimp only
  cases Bool.xor wNeg x1 <;> simp only [hsh]

def acc1AddMulBiasedStrict (a : Acc1) (wNeg : Bool) (wLo wHi bLo bHi bias : Nat) : Acc1 :=
  match Nat.ble bias bLo with
  | true => acc1AddMulSNatStrict a wNeg wLo wHi (false, Nat.sub bLo bias, Nat.sub bHi bias)
  | false =>
    match Nat.ble bHi bias with
    | true => acc1AddMulSNatStrict a wNeg wLo wHi (true, Nat.sub bias bHi, Nat.sub bias bLo)
    | false =>
      let p1 := Nat.shiftRight (Nat.add (Nat.mul wHi (Nat.sub bias bLo)) Sm1) 100
      let p2 := Nat.shiftRight (Nat.add (Nat.mul wHi (Nat.sub bHi bias)) Sm1) 100
      match wNeg with
      | false => (a.1, Nat.add a.2.1 p1, Nat.add a.2.2.1 p2, a.2.2.2)
      | true => (a.1, Nat.add a.2.1 p2, Nat.add a.2.2.1 p1, a.2.2.2)

theorem acc1AddMulBiasedStrict_eq (a : Acc1) (wNeg : Bool) (wLo wHi bLo bHi bias : Nat) :
    acc1AddMulBiasedStrict a wNeg wLo wHi bLo bHi bias = acc1AddMulBiased a wNeg wLo wHi bLo bHi bias := by
  have hsh : ∀ n, Nat.shiftRight n 100 = Nat.div n S := shiftRight100_eq
  rcases a with ⟨a1, a21, a221, a222⟩
  unfold acc1AddMulBiasedStrict acc1AddMulBiased
  cases Nat.ble bias bLo with
  | true => exact acc1AddMulSNatStrict_eq _ _ _ _ _
  | false =>
    cases Nat.ble bHi bias with
    | true => exact acc1AddMulSNatStrict_eq _ _ _ _ _
    | false => cases wNeg <;> simp only [hsh]

def evalSegSelfNatStrict (a b : Int) (u v : Iv) : Option Iv :=
  match a, b, u, v with
  | Int.ofNat aN, Int.ofNat bN, (Int.ofNat uLo, Int.ofNat uHi), (Int.ofNat vLo, Int.ofNat vHi) =>
    match Nat.ble (Nat.add aN 1) bN with
    | false => none
    | true =>
      let dN := Nat.sub bN aN
      let dSq := Nat.mul dN dN
      let d2Lo := Nat.shiftRight dSq 100
      let d2Hi := Nat.shiftRight (Nat.add dSq Sm1) 100
      let uvLo := Nat.add uLo vLo
      let uvHi := Nat.add uHi vHi
      let uv2Lo := Nat.shiftRight (Nat.mul uvLo uvLo) 100
      let uv2Hi := Nat.shiftRight (Nat.add (Nat.mul uvHi uvHi) Sm1) 100
      let c1Lo := Nat.shiftRight (Nat.mul d2Lo uv2Lo) 102
      let c1Hi := Nat.shiftRight (Nat.add (Nat.mul d2Hi uv2Hi) S4m1) 102
      match logDivBiasedS dN with
      | (lg1, lg2) =>
        let acc1 := acc1AddMulBiasedStrict acc1Zero false c1Lo c1Hi lg1 lg2 BIAS_32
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
        let vd2Lo := Nat.shiftRight (Nat.mul vdLo vdLo) 100
        let vd2Hi := Nat.shiftRight (Nat.add (Nat.mul vdHi vdHi) Sm1) 100
        let c2Lo := Nat.shiftRight (Nat.mul d2Lo vd2Lo) 104
        let c2Hi := Nat.shiftRight (Nat.add (Nat.mul d2Hi vd2Hi) S16m1) 104
        some (acc1ToIv (acc1AddSNat acc1 (true, c2Lo, c2Hi)))
  | _, _, _, _ => none

theorem evalSegSelfNatStrict_eq (a b : Int) (u v : Iv) :
    evalSegSelfNatStrict a b u v = evalSegSelfNat a b u v := by
  have h100 : ∀ n, Nat.shiftRight n 100 = Nat.div n S := shiftRight100_eq
  have h102 : ∀ n, Nat.shiftRight n 102 = Nat.div n S4 := shiftRight102_eq
  have h104 : ∀ n, Nat.shiftRight n 104 = Nat.div n S16 := shiftRight104_eq
  rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩
  unfold evalSegSelfNatStrict evalSegSelfNat
  cases a with
  | negSucc _ => rfl
  | ofNat aN =>
    cases b with
    | negSucc _ => rfl
    | ofNat bN =>
      cases u1 with
      | negSucc _ => rfl
      | ofNat uLo =>
        cases u2 with
        | negSucc _ => rfl
        | ofNat uHi =>
          cases v1 with
          | negSucc _ => rfl
          | ofNat vLo =>
            cases v2 with
            | negSucc _ => rfl
            | ofNat vHi =>
              dsimp only
              cases Nat.ble (Nat.add aN 1) bN with
              | false => rfl
              | true =>
                dsimp only
                rw [logDivBiasedS_eq_S]
                cases logDivBiased (Nat.sub bN aN) S with
                | mk lg1 lg2 =>
                  simp only [acc1AddMulBiasedStrict_eq, h100, h102, h104]; rfl

def evalSegAdjRecStrict (getRec : Nat → Nat × Nat × Int × Nat × Int × Nat) (shiftMul : Int) (k1 : Nat) : Iv :=
  let k2 := Nat.add k1 1
  match getRec k1, getRec k2, getRec (Nat.add k2 1) with
  | (kn1, _, h1l, h1w, s1l, s1w), (kn2, _, h2l, h2w, s2l, s2w), (kn3, _, h3l, h3w, _, _) =>
    let a1 := Int.mul (Int.ofNat kn1) shiftMul
    let b1 := Int.mul (Int.ofNat kn2) shiftMul
    let b2 := Int.mul (Int.ofNat kn3) shiftMul
    let u1 := (ivToBall (h1l, Int.add h1l (Int.ofNat h1w))); 
    let v1 := (ivToBall (h2l, Int.add h2l (Int.ofNat h2w))); 
    let v2 := (ivToBall (h3l, Int.add h3l (Int.ofNat h3w))); 
    let m1 := (ivToBall (s1l, Int.add s1l (Int.ofNat s1w))); 
    let m2 := (ivToBall (s2l, Int.add s2l (Int.ofNat s2w))); 
    let taA := Int.sub a1 b1
    let tbB := Int.sub b1 b2
    let taB := Int.sub a1 b2
    let aaA := taA.natAbs
    let abB := tbB.natAbs
    let aaB := taB.natAbs
    let lgaA := (match Nat.beq aaA 0 with | true => (0, 0) | false => logDivBiasedS aaA); 
    let lgbB := (match Nat.beq abB 0 with
      | true => (0, 0)
      | false => match Nat.beq abB aaA with | true => lgaA | false => logDivBiasedS abB); 
    let lgaB := (match Nat.beq aaB 0 with
      | true => (0, 0)
      | false => match Nat.beq aaB aaA with
        | true => lgaA
        | false => match Nat.beq aaB abB with | true => lgbB | false => logDivBiasedS aaB); 
    let _fb1 := (evalSegTripletBallStrict taA lgaA); let hkaA := _fb1.1; let ldaA := _fb1.2.1; let lkaA := _fb1.2.2; 
    let _fb2 := (evalSegTripletBallStrict tbB lgbB); let hkbB := _fb2.1; let ldbB := _fb2.2.1; let lkbB := _fb2.2.2; 
    let _fb3 := (evalSegTripletBallStrict taB lgaB); let hkaB := _fb3.1; let ldaB := _fb3.2.1; let lkaB := _fb3.2.2; 
    let iHda := (ballSubStrict (ballMulStrict m1 ldaA) (ballMulStrict u1 hkaA)); 
    let iHka := (ballSubStrict (ballMulStrict m1 lkaA) (ballMulStrict u1 ldaA)); 
    let iHdb := (ballSubStrict (ballSubStrict (ballMulStrict v1 hkbB) (ballMulStrict m1 ldbB))
                             (ballSubStrict (ballMulStrict u1 hkaB) (ballMulStrict m1 ldaB))); 
    let iHkb := (ballSubStrict (ballSubStrict (ballMulStrict v1 ldbB) (ballMulStrict m1 lkbB))
                             (ballSubStrict (ballMulStrict u1 ldaB) (ballMulStrict m1 lkaB))); 
    ballToIv (ballAddStrict (ballSubStrict (ballMulStrict v1 iHda) (ballMulStrict v2 iHdb))
                            (ballMulStrict m2 (ballSubStrict iHka iHkb)))

theorem evalSegAdjRecStrict_eq (getRec : Nat → Nat × Nat × Int × Nat × Int × Nat) (shiftMul : Int) (k1 : Nat) :
    evalSegAdjRecStrict getRec shiftMul k1 =
    evalSegAdjBall
      (fun k => Int.mul (Int.ofNat (getRec k).1) shiftMul)
      (fun k => let r := getRec k; (r.2.2.1, Int.add r.2.2.1 (Int.ofNat r.2.2.2.1)))
      (fun k => let r := getRec k; (r.2.2.2.2.1, Int.add r.2.2.2.2.1 (Int.ofNat r.2.2.2.2.2))) k1 := by
  unfold evalSegAdjRecStrict evalSegAdjBall
  dsimp only
  rcases getRec k1 with ⟨kn1, _, h1l, h1w, s1l, s1w⟩
  rcases getRec (Nat.add k1 1) with ⟨kn2, _, h2l, h2w, s2l, s2w⟩
  rcases getRec (Nat.add (Nat.add k1 1) 1) with ⟨kn3, _, h3l, h3w, s3l, s3w⟩
  simp only [logDivBiasedS_eq_S, evalSegTripletBallStrict_eq, ballAddStrict_eq, ballSubStrict_eq, ballMulStrict_eq]
  generalize (Int.sub (Int.mul (Int.ofNat kn1) shiftMul) (Int.mul (Int.ofNat kn2) shiftMul)).natAbs = aaA
  generalize (Int.sub (Int.mul (Int.ofNat kn2) shiftMul) (Int.mul (Int.ofNat kn3) shiftMul)).natAbs = abB
  generalize (Int.sub (Int.mul (Int.ofNat kn1) shiftMul) (Int.mul (Int.ofNat kn3) shiftMul)).natAbs = aaB
  cases Nat.beq aaA 0 <;> cases Nat.beq abB 0 <;> cases Nat.beq abB aaA <;>
    cases Nat.beq aaB 0 <;> cases Nat.beq aaB aaA <;> cases Nat.beq aaB abB <;> rfl

def evalSegPairRecStrict (getRec : Nat → Nat × Nat × Int × Nat × Int × Nat) (shiftMul : Int) (k1 k2 : Nat) : Iv :=
  let getKnot := fun k => Int.mul (Int.ofNat (getRec k).1) shiftMul
  let getHeight := fun k => let r := getRec k; (r.2.2.1, Int.add r.2.2.1 (Int.ofNat r.2.2.2.1))
  let getSlope := fun k => let r := getRec k; (r.2.2.2.2.1, Int.add r.2.2.2.2.1 (Int.ofNat r.2.2.2.2.2))
  match Nat.beq k1 k2 with
  | true =>
    match getRec k1, getRec (Nat.add k1 1) with
    | (kn1, _, h1l, h1w, _, _), (kn2, _, h2l, h2w, _, _) =>
      match evalSegSelfNatStrict (Int.mul (Int.ofNat kn1) shiftMul) (Int.mul (Int.ofNat kn2) shiftMul)
              (h1l, Int.add h1l (Int.ofNat h1w)) (h2l, Int.add h2l (Int.ofNat h2w)) with
      | some r => r
      | none => evalSegPairFast getKnot getHeight getSlope k1 k2
  | false =>
    match getRec k1, getRec (Nat.add k1 1), getRec k2, getRec (Nat.add k2 1) with
    | (kn1, _, h1l, h1w, s1l, s1w), (kn1b, _, h1bl, h1bw, _, _),
      (kn2, _, h2l, h2w, s2l, s2w), (kn2b, _, h2bl, h2bw, _, _) =>
      let a1 := (Int.mul (Int.ofNat kn1) shiftMul); 
      let b1 := (Int.mul (Int.ofNat kn1b) shiftMul); 
      let a2 := (Int.mul (Int.ofNat kn2) shiftMul); 
      let b2 := (Int.mul (Int.ofNat kn2b) shiftMul); 
      let u1 := (ivToBall (h1l, Int.add h1l (Int.ofNat h1w))); 
      let v1 := (ivToBall (h1bl, Int.add h1bl (Int.ofNat h1bw))); 
      let m1 := (ivToBall (s1l, Int.add s1l (Int.ofNat s1w))); 
      let u2 := (ivToBall (h2l, Int.add h2l (Int.ofNat h2w))); 
      let v2 := (ivToBall (h2bl, Int.add h2bl (Int.ofNat h2bw))); 
      let m2 := (ivToBall (s2l, Int.add s2l (Int.ofNat s2w))); 
      let tbA := (Int.sub b1 a2); 
      let taA := (Int.sub a1 a2); 
      let tbB := (Int.sub b1 b2); 
      let taB := (Int.sub a1 b2); 
      let abA := tbA.natAbs; 
      let aaA := taA.natAbs; 
      let abB := tbB.natAbs; 
      let aaB := taB.natAbs; 
      let lgbA := (match Nat.beq abA 0 with | true => (0, 0) | false => logDivBiasedS abA); 
      let lgaA := (match Nat.beq aaA 0 with | true => (0, 0) | false => logDivBiasedS aaA); 
      let lgbB := (match Nat.beq abB 0 with
        | true => (0, 0)
        | false => match Nat.beq abB abA with
          | true => lgbA
          | false => match Nat.beq abB aaA with | true => lgaA | false => logDivBiasedS abB); 
      let lgaB := (match Nat.beq aaB 0 with
        | true => (0, 0)
        | false => match Nat.beq aaB abA with
          | true => lgbA
          | false => match Nat.beq aaB aaA with
            | true => lgaA
            | false => match Nat.beq aaB abB with | true => lgbB | false => logDivBiasedS aaB); 
      let _fb4 := (evalSegTripletBallStrict tbA lgbA); let hkbA := _fb4.1; let ldbA := _fb4.2.1; let lkbA := _fb4.2.2; 
      let _fb5 := (evalSegTripletBallStrict taA lgaA); let hkaA := _fb5.1; let ldaA := _fb5.2.1; let lkaA := _fb5.2.2; 
      let _fb6 := (evalSegTripletBallStrict tbB lgbB); let hkbB := _fb6.1; let ldbB := _fb6.2.1; let lkbB := _fb6.2.2; 
      let _fb7 := (evalSegTripletBallStrict taB lgaB); let hkaB := _fb7.1; let ldaB := _fb7.2.1; let lkaB := _fb7.2.2; 
      let iHda := (ballSubStrict (ballSubStrict (ballMulStrict v1 hkbA) (ballMulStrict m1 ldbA))
                               (ballSubStrict (ballMulStrict u1 hkaA) (ballMulStrict m1 ldaA))); 
      let iHka := (ballSubStrict (ballSubStrict (ballMulStrict v1 ldbA) (ballMulStrict m1 lkbA))
                               (ballSubStrict (ballMulStrict u1 ldaA) (ballMulStrict m1 lkaA))); 
      let iHdb := (ballSubStrict (ballSubStrict (ballMulStrict v1 hkbB) (ballMulStrict m1 ldbB))
                               (ballSubStrict (ballMulStrict u1 hkaB) (ballMulStrict m1 ldaB))); 
      let iHkb := (ballSubStrict (ballSubStrict (ballMulStrict v1 ldbB) (ballMulStrict m1 lkbB))
                               (ballSubStrict (ballMulStrict u1 ldaB) (ballMulStrict m1 lkaB))); 
      ballToIv (ballAddStrict (ballSubStrict (ballMulStrict u2 iHda) (ballMulStrict v2 iHdb))
                              (ballMulStrict m2 (ballSubStrict iHka iHkb)))

theorem evalSegPairRecStrict_eq (getRec : Nat → Nat × Nat × Int × Nat × Int × Nat) (shiftMul : Int) (k1 k2 : Nat) :
    evalSegPairRecStrict getRec shiftMul k1 k2 =
    evalSegPairBall
      (fun k => Int.mul (Int.ofNat (getRec k).1) shiftMul)
      (fun k => let r := getRec k; (r.2.2.1, Int.add r.2.2.1 (Int.ofNat r.2.2.2.1)))
      (fun k => let r := getRec k; (r.2.2.2.2.1, Int.add r.2.2.2.2.1 (Int.ofNat r.2.2.2.2.2))) k1 k2 := by
  unfold evalSegPairRecStrict evalSegPairBall
  dsimp only
  cases Nat.beq k1 k2 with
  | true =>
    rcases getRec k1 with ⟨kn1, _, h1l, h1w, s1l, s1w⟩
    rcases getRec (Nat.add k1 1) with ⟨kn2, _, h2l, h2w, s2l, s2w⟩
    dsimp only
    rw [evalSegSelfNatStrict_eq]
    cases evalSegSelfNat (Int.mul (Int.ofNat kn1) shiftMul) (Int.mul (Int.ofNat kn2) shiftMul)
        (h1l, Int.add h1l (Int.ofNat h1w)) (h2l, Int.add h2l (Int.ofNat h2w)) <;> rfl
  | false =>
    rcases getRec k1 with ⟨kn1, _, h1l, h1w, s1l, s1w⟩
    rcases getRec (Nat.add k1 1) with ⟨kn1b, _, h1bl, h1bw, s1bl, s1bw⟩
    rcases getRec k2 with ⟨kn2, _, h2l, h2w, s2l, s2w⟩
    rcases getRec (Nat.add k2 1) with ⟨kn2b, _, h2bl, h2bw, s2bl, s2bw⟩
    simp only [logDivBiasedS_eq_S, evalSegTripletBallStrict_eq, ballAddStrict_eq, ballSubStrict_eq, ballMulStrict_eq]
    generalize (Int.sub (Int.mul (Int.ofNat kn1b) shiftMul) (Int.mul (Int.ofNat kn2) shiftMul)).natAbs = abA
    generalize (Int.sub (Int.mul (Int.ofNat kn1) shiftMul) (Int.mul (Int.ofNat kn2) shiftMul)).natAbs = aaA
    generalize (Int.sub (Int.mul (Int.ofNat kn1b) shiftMul) (Int.mul (Int.ofNat kn2b) shiftMul)).natAbs = abB
    generalize (Int.sub (Int.mul (Int.ofNat kn1) shiftMul) (Int.mul (Int.ofNat kn2b) shiftMul)).natAbs = aaB
    have hbody : ∀ (a1 a2 b1 b2 c1 c2 d1 d2 : Nat × Nat),
        a1 = a2 → b1 = b2 → c1 = c2 → d1 = d2 →
        let u1 := ivToBall (h1l, Int.add h1l (Int.ofNat h1w))
        let v1 := ivToBall (h1bl, Int.add h1bl (Int.ofNat h1bw))
        let m1 := ivToBall (s1l, Int.add s1l (Int.ofNat s1w))
        let u2 := ivToBall (h2l, Int.add h2l (Int.ofNat h2w))
        let v2 := ivToBall (h2bl, Int.add h2bl (Int.ofNat h2bw))
        let m2 := ivToBall (s2l, Int.add s2l (Int.ofNat s2w))
        let t1 := evalSegTripletBall (Int.sub (Int.mul (Int.ofNat kn1b) shiftMul) (Int.mul (Int.ofNat kn2) shiftMul)) a1
        let t2 := evalSegTripletBall (Int.sub (Int.mul (Int.ofNat kn1) shiftMul) (Int.mul (Int.ofNat kn2) shiftMul)) b1
        let t3 := evalSegTripletBall (Int.sub (Int.mul (Int.ofNat kn1b) shiftMul) (Int.mul (Int.ofNat kn2b) shiftMul)) c1
        let t4 := evalSegTripletBall (Int.sub (Int.mul (Int.ofNat kn1) shiftMul) (Int.mul (Int.ofNat kn2b) shiftMul)) d1
        let iHda := ballSub (ballSub (ballMul v1 t1.1) (ballMul m1 t1.2.1)) (ballSub (ballMul u1 t2.1) (ballMul m1 t2.2.1))
        let iHka := ballSub (ballSub (ballMul v1 t1.2.1) (ballMul m1 t1.2.2)) (ballSub (ballMul u1 t2.2.1) (ballMul m1 t2.2.2))
        let iHdb := ballSub (ballSub (ballMul v1 t3.1) (ballMul m1 t3.2.1)) (ballSub (ballMul u1 t4.1) (ballMul m1 t4.2.1))
        let iHkb := ballSub (ballSub (ballMul v1 t3.2.1) (ballMul m1 t3.2.2)) (ballSub (ballMul u1 t4.2.1) (ballMul m1 t4.2.2))
        let s1 := evalSegTripletBall (Int.sub (Int.mul (Int.ofNat kn1b) shiftMul) (Int.mul (Int.ofNat kn2) shiftMul)) a2
        let s2 := evalSegTripletBall (Int.sub (Int.mul (Int.ofNat kn1) shiftMul) (Int.mul (Int.ofNat kn2) shiftMul)) b2
        let s3 := evalSegTripletBall (Int.sub (Int.mul (Int.ofNat kn1b) shiftMul) (Int.mul (Int.ofNat kn2b) shiftMul)) c2
        let s4 := evalSegTripletBall (Int.sub (Int.mul (Int.ofNat kn1) shiftMul) (Int.mul (Int.ofNat kn2b) shiftMul)) d2
        let jHda := ballSub (ballSub (ballMul v1 s1.1) (ballMul m1 s1.2.1)) (ballSub (ballMul u1 s2.1) (ballMul m1 s2.2.1))
        let jHka := ballSub (ballSub (ballMul v1 s1.2.1) (ballMul m1 s1.2.2)) (ballSub (ballMul u1 s2.2.1) (ballMul m1 s2.2.2))
        let jHdb := ballSub (ballSub (ballMul v1 s3.1) (ballMul m1 s3.2.1)) (ballSub (ballMul u1 s4.1) (ballMul m1 s4.2.1))
        let jHkb := ballSub (ballSub (ballMul v1 s3.2.1) (ballMul m1 s3.2.2)) (ballSub (ballMul u1 s4.2.1) (ballMul m1 s4.2.2))
        ballToIv (ballAdd (ballSub (ballMul u2 iHda) (ballMul v2 iHdb)) (ballMul m2 (ballSub iHka iHkb))) =
        ballToIv (ballAdd (ballSub (ballMul u2 jHda) (ballMul v2 jHdb)) (ballMul m2 (ballSub jHka jHkb))) := by
      intro a1 a2 b1 b2 c1 c2 d1 d2 ha hb hc hd
      subst ha; subst hb; subst hc; subst hd; rfl
    exact hbody _ _ _ _ _ _ _ _ rfl rfl rfl rfl

def evalSegPairFast3RecStrict (getRec : Nat → Nat × Nat × Int × Nat × Int × Nat) (shiftMul : Int) (k1 k2 : Nat) : Iv :=
  match Nat.beq k2 (Nat.add k1 1) with
  | true => evalSegAdjRecStrict getRec shiftMul k1
  | false => evalSegPairRecStrict getRec shiftMul k1 k2

theorem evalSegPairFast3RecStrict_eq (getRec : Nat → Nat × Nat × Int × Nat × Int × Nat) (shiftMul : Int) (k1 k2 : Nat) :
    evalSegPairFast3RecStrict getRec shiftMul k1 k2 =
    evalSegPairFast3
      (fun k => Int.mul (Int.ofNat (getRec k).1) shiftMul)
      (fun k => let r := getRec k; (r.2.2.1, Int.add r.2.2.1 (Int.ofNat r.2.2.2.1)))
      (fun k => let r := getRec k; (r.2.2.2.2.1, Int.add r.2.2.2.2.1 (Int.ofNat r.2.2.2.2.2))) k1 k2 := by
  unfold evalSegPairFast3RecStrict evalSegPairFast3
  cases Nat.beq k2 (Nat.add k1 1) with
  | true => exact evalSegAdjRecStrict_eq getRec shiftMul k1
  | false => exact evalSegPairRecStrict_eq getRec shiftMul k1 k2

def evalEnergyOffdiagRecStrict (getTree : Nat → TreeNode)
    (getRec : Nat → Nat × Nat × Int × Nat × Int × Nat) (shiftMul : Int) :
    Nat → Nat → Nat → Bool × Iv
  | 0, _, _ => (false, ivZero)
  | fuel + 1, idA, idB =>
    let trA := getTree idA; let ndA := trA.1
    let trB := getTree idB; let ndB := trB.1
    match evalM2LEnergyStrict ndA ndB with
    | some v => (true, ivScaleInt v 2)
    | none =>
      let loA := ndA.1; let hiA := ndA.2.1
      let loB := ndB.1; let hiB := ndB.2.1
      match Nat.beq hiA (Nat.add loA 1), Nat.beq hiB (Nat.add loB 1) with
      | true, true => (true, ivScaleInt (evalSegPairFast3RecStrict getRec shiftMul loA loB) 2)
      | false, true =>
        match evalEnergyOffdiagRecStrict getTree getRec shiftMul fuel trA.2.1 idB with
        | (false, _) => (false, ivZero)
        | (true, v1) =>
          match evalEnergyOffdiagRecStrict getTree getRec shiftMul fuel trA.2.2 idB with
          | (false, _) => (false, ivZero)
          | (true, v2) => (true, ivAdd v1 v2)
      | true, false =>
        match evalEnergyOffdiagRecStrict getTree getRec shiftMul fuel idA trB.2.1 with
        | (false, _) => (false, ivZero)
        | (true, v1) =>
          match evalEnergyOffdiagRecStrict getTree getRec shiftMul fuel idA trB.2.2 with
          | (false, _) => (false, ivZero)
          | (true, v2) => (true, ivAdd v1 v2)
      | false, false =>
        match intGeFast ndA.2.2.2.1 ndB.2.2.2.1 with
        | true =>
          match evalEnergyOffdiagRecStrict getTree getRec shiftMul fuel trA.2.1 idB with
          | (false, _) => (false, ivZero)
          | (true, v1) =>
            match evalEnergyOffdiagRecStrict getTree getRec shiftMul fuel trA.2.2 idB with
            | (false, _) => (false, ivZero)
            | (true, v2) => (true, ivAdd v1 v2)
        | false =>
          match evalEnergyOffdiagRecStrict getTree getRec shiftMul fuel idA trB.2.1 with
          | (false, _) => (false, ivZero)
          | (true, v1) =>
            match evalEnergyOffdiagRecStrict getTree getRec shiftMul fuel idA trB.2.2 with
            | (false, _) => (false, ivZero)
            | (true, v2) => (true, ivAdd v1 v2)

theorem evalEnergyOffdiagRecStrict_eq (getTree : Nat → TreeNode)
    (getRec : Nat → Nat × Nat × Int × Nat × Int × Nat) (shiftMul : Int) :
    ∀ fuel idA idB,
      evalEnergyOffdiagRecStrict getTree getRec shiftMul fuel idA idB =
      evalEnergyOffdiagFast getTree
        (fun k => Int.mul (Int.ofNat (getRec k).1) shiftMul)
        (fun k => let r := getRec k; (r.2.2.1, Int.add r.2.2.1 (Int.ofNat r.2.2.2.1)))
        (fun k => let r := getRec k; (r.2.2.2.2.1, Int.add r.2.2.2.2.1 (Int.ofNat r.2.2.2.2.2))) fuel idA idB
  | 0, _, _ => rfl
  | fuel + 1, idA, idB => by
    unfold evalEnergyOffdiagRecStrict evalEnergyOffdiagFast
    cases getTree idA with | mk ndA chA =>
    cases chA with | mk lcA rcA =>
    cases getTree idB with | mk ndB chB =>
    cases chB with | mk lcB rcB =>
    rcases ndA with ⟨loA, hiA, mA, hA, wA, MA⟩
    rcases ndB with ⟨loB, hiB, mB, hB, wB, MB⟩
    dsimp only
    rw [evalM2LEnergyStrict_eq]
    cases evalM2LEnergyFast (loA, hiA, mA, hA, wA, MA) (loB, hiB, mB, hB, wB, MB) with
    | some v => rfl
    | none =>
      cases Nat.beq hiA (Nat.add loA 1) <;> cases Nat.beq hiB (Nat.add loB 1) <;> dsimp only
      · cases intGeFast hA hB <;> simp only [evalEnergyOffdiagRecStrict_eq]
        · cases evalEnergyOffdiagFast getTree _ _ _ fuel idA lcB with | mk b1 v1 =>
          cases b1 with | false => rfl | true =>
          cases evalEnergyOffdiagFast getTree _ _ _ fuel idA rcB with | mk b2 v2 =>
          cases b2 <;> rfl
        · cases evalEnergyOffdiagFast getTree _ _ _ fuel lcA idB with | mk b1 v1 =>
          cases b1 with | false => rfl | true =>
          cases evalEnergyOffdiagFast getTree _ _ _ fuel rcA idB with | mk b2 v2 =>
          cases b2 <;> rfl
      · simp only [evalEnergyOffdiagRecStrict_eq]
        cases evalEnergyOffdiagFast getTree _ _ _ fuel lcA idB with | mk b1 v1 =>
        cases b1 with | false => rfl | true =>
        cases evalEnergyOffdiagFast getTree _ _ _ fuel rcA idB with | mk b2 v2 =>
        cases b2 <;> rfl
      · simp only [evalEnergyOffdiagRecStrict_eq]
        cases evalEnergyOffdiagFast getTree _ _ _ fuel idA lcB with | mk b1 v1 =>
        cases b1 with | false => rfl | true =>
        cases evalEnergyOffdiagFast getTree _ _ _ fuel idA rcB with | mk b2 v2 =>
        cases b2 <;> rfl
      · rw [evalSegPairFast3RecStrict_eq]

def evalEnergyDiagRecStrict (getTree : Nat → TreeNode)
    (getRec : Nat → Nat × Nat × Int × Nat × Int × Nat) (shiftMul : Int) :
    Nat → Nat → Bool × Iv
  | 0, _ => (false, ivZero)
  | fuel + 1, idA =>
    let trA := getTree idA
    let ndA := trA.1
    let loA := ndA.1; let hiA := ndA.2.1
    match Nat.beq hiA (Nat.add loA 1) with
    | true => (true, evalSegPairRecStrict getRec shiftMul loA loA)
    | false =>
      let lcA := trA.2.1; let rcA := trA.2.2
      match evalEnergyDiagRecStrict getTree getRec shiftMul fuel lcA with
      | (false, _) => (false, ivZero)
      | (true, vL) =>
        match evalEnergyDiagRecStrict getTree getRec shiftMul fuel rcA with
        | (false, _) => (false, ivZero)
        | (true, vR) =>
          match evalEnergyOffdiagRecStrict getTree getRec shiftMul fuel lcA rcA with
          | (false, _) => (false, ivZero)
          | (true, vLR) => (true, ivAdd (ivAdd vL vR) vLR)

theorem evalEnergyDiagRecStrict_eq (getTree : Nat → TreeNode)
    (getRec : Nat → Nat × Nat × Int × Nat × Int × Nat) (shiftMul : Int) :
    ∀ fuel idA,
      evalEnergyDiagRecStrict getTree getRec shiftMul fuel idA =
      evalEnergyDiagFast getTree
        (fun k => Int.mul (Int.ofNat (getRec k).1) shiftMul)
        (fun k => let r := getRec k; (r.2.2.1, Int.add r.2.2.1 (Int.ofNat r.2.2.2.1)))
        (fun k => let r := getRec k; (r.2.2.2.2.1, Int.add r.2.2.2.2.1 (Int.ofNat r.2.2.2.2.2))) fuel idA
  | 0, _ => rfl
  | fuel + 1, idA => by
    unfold evalEnergyDiagRecStrict evalEnergyDiagFast
    cases getTree idA with | mk ndA chA =>
    cases chA with | mk lcA rcA =>
    rcases ndA with ⟨loA, hiA, mA, hA, wA, MA⟩
    dsimp only
    cases Nat.beq hiA (Nat.add loA 1) with
    | true =>
      have hself : evalSegPairRecStrict getRec shiftMul loA loA =
          evalSegPairNat
            (fun k => Int.mul (Int.ofNat (getRec k).1) shiftMul)
            (fun k => let r := getRec k; (r.2.2.1, Int.add r.2.2.1 (Int.ofNat r.2.2.2.1)))
            (fun k => let r := getRec k; (r.2.2.2.2.1, Int.add r.2.2.2.2.1 (Int.ofNat r.2.2.2.2.2))) loA loA := by
        rw [evalSegPairRecStrict_eq]
        unfold evalSegPairBall evalSegPairNat
        simp only [Nat.beq_refl]
        cases evalSegSelfNat _ _ _ _ <;> rfl
      rw [hself]
    | false =>
      simp only [evalEnergyDiagRecStrict_eq, evalEnergyOffdiagRecStrict_eq]
      cases evalEnergyDiagFast getTree _ _ _ fuel lcA with | mk bL vL =>
      cases bL with | false => rfl | true =>
      cases evalEnergyDiagFast getTree _ _ _ fuel rcA with | mk bR vR =>
      cases bR with | false => rfl | true =>
      cases evalEnergyOffdiagFast getTree _ _ _ fuel lcA rcA with | mk bLR vLR =>
      cases bLR <;> rfl

end Trace86.Fmm

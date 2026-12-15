module

public import Trace86.FmmPureNat
public import Trace86.FmmPoly1Int
public import Trace86.FmmPanelStep2

@[expose] public section

namespace Trace86.Fmm

open AuxCore

def SP5 : Nat := 3273390607896141870013189696827599152216642046043064789483291368096133796404674554883270092325904157150886684127560071009217256545885393053328527589376
def SP5_20 : Nat := 65467812157922837400263793936551983044332840920861295789665827361922675928093491097665401846518083143017733682551201420184345130917707861066570551787520
def SP5_20m1 : Nat := 65467812157922837400263793936551983044332840920861295789665827361922675928093491097665401846518083143017733682551201420184345130917707861066570551787519
def SP5_60 : Nat := 196403436473768512200791381809655949132998522762583887368997482085768027784280473292996205539554249429053201047653604260553035392753123583199711655362560
def SP5_60m1 : Nat := 196403436473768512200791381809655949132998522762583887368997482085768027784280473292996205539554249429053201047653604260553035392753123583199711655362559
def INV_4E_NUM : Nat := 919698603
def DEN_4E_S2 : Nat := 16069380442589902755419620923411626025222029937827928353013760000000000
def DEN_4E_S2m1 : Nat := 16069380442589902755419620923411626025222029937827928353013759999999999

abbrev Poly4 := Iv × Iv × Iv × Iv × Iv
abbrev HkAcc4 := HkC × HkC × HkC × (Nat × Nat) × (Nat × Nat) × HkE × Poly4
abbrev HdAcc4 := HkC × HkC × (Nat × Nat) × (Nat × Nat) × (Nat × Nat) × HkE × Poly4

def poly4Zero : Poly4 := (ivZero, ivZero, ivZero, ivZero, ivZero)
def hkAcc4Zero : HkAcc4 := (hkCZero, hkCZero, hkCZero, (0, 0), (0, 0), hkEZero, poly4Zero)
def hdAcc4Zero : HdAcc4 := (hkCZero, hkCZero, (0, 0), (0, 0), (0, 0), hkEZero, poly4Zero)

def poly4Add (a b : Poly4) : Poly4 :=
  (ivAdd a.1 b.1, ivAdd a.2.1 b.2.1, ivAdd a.2.2.1 b.2.2.1,
   ivAdd a.2.2.2.1 b.2.2.2.1, ivAdd a.2.2.2.2 b.2.2.2.2)

def poly4AddPoly3 (a : Poly4) (b : Poly3) : Poly4 :=
  (ivAdd a.1 b.1, ivAdd a.2.1 b.2.1, ivAdd a.2.2.1 b.2.2.1,
   ivAdd a.2.2.2.1 b.2.2.2, a.2.2.2.2)

def poly4AddPointErr (p : Poly4) (k0 k1 k2 k3 k4 : Int) (err : Nat) : Poly4 :=
  let eI := Int.ofNat err
  ((Int.sub (Int.add p.1.1 k0) eI, Int.add (Int.add p.1.2 k0) eI),
   (Int.add p.2.1.1 k1, Int.add p.2.1.2 k1),
   (Int.add p.2.2.1.1 k2, Int.add p.2.2.1.2 k2),
   (Int.add p.2.2.2.1.1 k3, Int.add p.2.2.2.1.2 k3),
   (Int.add p.2.2.2.2.1 k4, Int.add p.2.2.2.2.2 k4))

def quarticMinLo (p : Poly4) : Int :=
  let c0 := p.1; let c1 := p.2.1; let c2 := p.2.2.1; let c3 := p.2.2.2.1; let c4 := p.2.2.2.2
  let c1Mid := Int.ediv (Int.add c1.1 c1.2) 2
  let c1Rad := max (Int.sub c1.2 c1Mid) (Int.sub c1Mid c1.1)
  let a0 := Int.sub (Int.sub c0.1 (ivAbsHi c3)) c1Rad
  let c4Neg := match c4.1 with | Int.ofNat _ => 0 | Int.negSucc _ => c4.1
  let c2Eff := Int.add c2.1 c4Neg
  if 0 < c2Eff && (c1Mid.natAbs : Int) ≤ 2 * c2Eff then
    a0 - cdiv (c1Mid * c1Mid) (4 * c2Eff.natAbs)
  else
    a0 + min (-c1Mid + c2Eff) (c1Mid + c2Eff)

def hkAcc4ToPoly4 (hPN hSq h3 h4 h5 : Nat) (a : HkAcc4) : Poly4 :=
  let c0 := a.1; let c1 := a.2.1; let c2 := a.2.2.1
  let c3 := a.2.2.2.1; let c4 := a.2.2.2.2.1; let er := a.2.2.2.2.2.1
  let k0 := divSInt (Nat.add c0.1 (Nat.mul BIAS_34 c0.2.2.1))
                    (Nat.add c0.2.1 (Nat.mul BIAS_34 c0.2.2.2)) SP3
  let k1 := divSInt (Nat.mul hPN (Nat.add c1.1 (Nat.mul BIAS_1 c1.2.2.1)))
                    (Nat.mul hPN (Nat.add c1.2.1 (Nat.mul BIAS_1 c1.2.2.2))) SP3
  let k2 := divSInt (Nat.mul hSq (Nat.add c2.1 (Nat.mul BIAS_HALF c2.2.2.1)))
                    (Nat.mul hSq (Nat.add c2.2.1 (Nat.mul BIAS_HALF c2.2.2.2))) SP3
  let k3 := divSInt (Nat.mul h3 c3.1) (Nat.mul h3 c3.2) SP3_6
  let k4 := divSInt (Nat.mul h4 c4.1) (Nat.mul h4 c4.2) SP4_24
  let e1 := Nat.div (Nat.add (Nat.mul 2 er.1) SP3m1) SP3
  let e2 := Nat.div (Nat.add (Nat.mul h5 (Nat.add er.2.1 er.2.2.2)) SP5_60m1) SP5_60
  let e3 := Nat.mul 17690 er.2.2.1
  let e4 := Nat.add er.2.2.2 5
  let hkErr := Nat.add (Nat.add e1 e2) (Nat.add e3 e4)
  poly4AddPointErr a.2.2.2.2.2.2 k0 k1 k2 k3 k4 hkErr

def hdAcc4ToPoly4 (hPN hSq h3 h4 h5 : Nat) (a : HdAcc4) : Poly4 :=
  let c0 := a.1; let c1 := a.2.1; let c2 := a.2.2.1
  let c3 := a.2.2.2.1; let c4 := a.2.2.2.2.1; let er := a.2.2.2.2.2.1
  let d0 := divSInt (Nat.add c0.1 (Nat.mul BIAS_1 c0.2.2.1))
                    (Nat.add c0.2.1 (Nat.mul BIAS_1 c0.2.2.2)) SP2
  let d1 := divSInt (Nat.mul hPN (Nat.add c1.1 (Nat.mul LOG_BIAS c1.2.2.1)))
                    (Nat.mul hPN (Nat.add c1.2.1 (Nat.mul LOG_BIAS c1.2.2.2))) SP2
  let d2 := divSInt (Nat.mul hSq c2.1) (Nat.mul hSq c2.2) SP2_2
  let d3 := divSInt (Nat.mul h3 c3.1) (Nat.mul h3 c3.2) SP3_6
  let d4 := divSInt (Nat.mul h4 c4.1) (Nat.mul h4 c4.2) SP4_12
  let e1 := Nat.div (Nat.add (Nat.mul 2 er.1) SP2m1) SP2
  let e2 := Nat.div (Nat.add (Nat.mul h5 (Nat.add er.2.1 er.2.2.2)) SP5_20m1) SP5_20
  let e3 := Nat.mul 2131 er.2.2.1
  let e4 := Nat.add er.2.2.2 5
  let hdErr := Nat.add (Nat.add e1 e2) (Nat.add e3 e4)
  poly4AddPointErr a.2.2.2.2.2.2 d0 d1 d2 d3 d4 hdErr

def hdFactStep4 (acc : HdAcc4) (wNeg : Bool) (wLo wHi : Nat) (eS mP : Int) (hPN : Nat) : HdAcc4 :=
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

def hdFactStep4Iv (acc : HdAcc4) (w : Iv) (eS mP : Int) (hPN hSq h3 h4 : Nat) : HdAcc4 :=
  match w.1, w.2 with
  | Int.ofNat wLo, Int.ofNat wHi => hdFactStep4 acc false wLo wHi eS mP hPN
  | Int.negSucc wHiM, Int.negSucc wLoM => hdFactStep4 acc true (Nat.add wLoM 1) (Nat.add wHiM 1) eS mP hPN
  | _, _ =>
    (acc.1, acc.2.1, acc.2.2.1, acc.2.2.2.1, acc.2.2.2.2.1, acc.2.2.2.2.2.1,
     poly4AddPoly3 acc.2.2.2.2.2.2 (poly3MulIv w (hdDeg3FastCore eS mP hPN hSq h3 h4)))

def hkFactStep4 (acc : HkAcc4) (wNeg : Bool) (wLo wHi : Nat) (eS mP : Int) (hPN : Nat) : HkAcc4 :=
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
    let lg := logDivBiased rMax S
    let coeffIv := ivOfBiasedDiv (Nat.div lg.1 2) (Nat.div (Nat.add lg.2 1) 2) BIAS_34 1
    let aIv := ivMulSignedNat1 wLo wHi wNeg coeffIv
    let t0Sq := Nat.mul at0 at0
    let c0q := ivMulSignedNat1 (Nat.div t0Sq S) (Nat.div (Nat.add t0Sq Sm1) S) false aIv
    let c0q' := match wNeg with
      | true => c0q
      | false =>
        let e4e := Nat.div (Nat.add (Nat.mul (Nat.mul wHi (Nat.mul rMax rMax)) INV_4E_NUM) DEN_4E_S2m1) DEN_4E_S2
        (Int.sub c0q.1 (Int.ofNat e4e), c0q.2)
    let th2 := Nat.mul 2 (Nat.mul at0 hPN)
    let c1q := ivMulSignedNat1 (Nat.div th2 S) (Nat.div (Nat.add th2 Sm1) S) (!negT) aIv
    let hSq := Nat.mul hPN hPN
    let c2q := ivMulSignedNat1 (Nat.div hSq S) (Nat.div (Nat.add hSq Sm1) S) false aIv
    let ep := acc.2.2.2.2.2.2
    (acc.1, acc.2.1, acc.2.2.1, acc.2.2.2.1, acc.2.2.2.2.1, acc.2.2.2.2.2.1,
     (ivAdd ep.1 c0q', ivAdd ep.2.1 c1q, ivAdd ep.2.2.1 c2q, ep.2.2.2.1, ep.2.2.2.2))

def hkFactStep4Jump (acc : HkAcc4) (sL sR : Iv) (eS mP : Int) (hPN : Nat) : HkAcc4 :=
  let jLo := Int.sub sR.1 sL.2
  let jHi := Int.sub sR.2 sL.1
  match jLo, jHi with
  | Int.ofNat a, Int.ofNat b => hkFactStep4 acc true (Nat.mul 2 a) (Nat.mul 2 b) eS mP hPN
  | Int.negSucc a, Int.negSucc b => hkFactStep4 acc false (Nat.mul 2 (Nat.add b 1)) (Nat.mul 2 (Nat.add a 1)) eS mP hPN
  | _, _ =>
    let hSq := Nat.mul hPN hPN
    let h3 := Nat.mul hSq hPN
    let h4 := Nat.mul hSq hSq
    let h2Lo := Nat.div hSq S
    let h2Hi := Nat.div (Nat.add hSq Sm1) S
    let wHk := ivScaleInt (jLo, jHi) (-2)
    (acc.1, acc.2.1, acc.2.2.1, acc.2.2.2.1, acc.2.2.2.2.1, acc.2.2.2.2.2.1,
     poly4AddPoly3 acc.2.2.2.2.2.2 (poly3MulIv wHk (hkDeg3FastCore eS mP hPN h3 h4 h2Lo h2Hi)))

def evalRunHkLoopFact4 (getKS : Nat → Int × Iv) (mP : Int) (hPN r1 : Nat) :
    Nat → Nat → Iv → HkAcc4 → HkAcc4
  | 0, _, _, acc => acc
  | n + 1, i, sL, acc =>
    let ks := getKS i
    let sR := match Nat.ble (Nat.add i 1) r1 with | true => ks.2 | false => ivZero
    evalRunHkLoopFact4 getKS mP hPN r1 n (Nat.add i 1) sR
      (hkFactStep4Jump acc sL sR ks.1 mP hPN)

def evalRunsLoopFact4 (getKS : Nat → Int × Iv) (getHeight : Nat → Iv) (mP : Int)
    (hPN hSq h3 h4 nSegs : Nat) : List (Nat × Nat) → HkAcc4 → HdAcc4 → Bool × HkAcc4 × HdAcc4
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
          | Int.ofNat a, Int.ofNat b => hdFactStep4 hdA true (Nat.mul 2 a) (Nat.mul 2 b) k1 mP hPN
          | _, _ => hdFactStep4Iv hdA (ivScaleInt h1 (-2)) k1 mP hPN hSq h3 h4
        | false => hdA
      let hd2 :=
        match Nat.ble 1 r0 with
        | true =>
          let h0 := getHeight r0
          match h0.1, h0.2 with
          | Int.ofNat a, Int.ofNat b => hdFactStep4 hd1 false (Nat.mul 2 a) (Nat.mul 2 b) k0 mP hPN
          | _, _ => hdFactStep4Iv hd1 (ivScaleInt h0 2) k0 mP hPN hSq h3 h4
        | false => hd1
      let hk1 := evalRunHkLoopFact4 getKS mP hPN r1 (Nat.sub (Nat.add r1 1) r0) r0 ivZero hkA
      evalRunsLoopFact4 getKS getHeight mP hPN hSq h3 h4 nSegs rest hk1 hd2

def checkLeafPanelDeg4Runs (getKS : Nat → Int × Iv)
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
      let p0 : Poly4 := ((Int.sub c0a.1 lTail, Int.add c0a.2 lTail), ivAdd (hP, hP) l1, l2, l3, l4)
      let hSq := Nat.mul hPN hPN
      let h3 := Nat.mul hSq hPN
      let h4 := Nat.mul hSq hSq
      let h5 := Nat.mul h4 hPN
      match evalRunsLoopFact4 getKS getHeight mP hPN hSq h3 h4 nSegs runs hkAcc4Zero hdAcc4Zero with
      | (false, _, _) => false
      | (true, hkA, hdA) =>
        let pRuns := poly4Add p0 (poly4Add (hdAcc4ToPoly4 hPN hSq h3 h4 h5 hdA) (hkAcc4ToPoly4 hPN hSq h3 h4 h5 hkA))
        let pP3 := evalPolysLoop1Int mP hP polys (pRuns.1, pRuns.2.1, pRuns.2.2.1, pRuns.2.2.2.1)
        intLeFast 1 (quarticMinLo (pP3.1, pP3.2.1, pP3.2.2.1, pP3.2.2.2, pRuns.2.2.2.2))

def checkLeafPanelDeg4 (getTree : Nat → TreeNode) (getKS : Nat → Int × Iv)
    (getHeight : Nat → Iv) (polys : List (List Int × Iv))
    (cBase : Iv) (nSegs : Nat) (mP hP : Int) (Lcur : LocalPoly) (stillNear : List Nat) : Bool :=
  match mergeNodeRunsNat getTree stillNear with
  | (false, _) => false
  | (true, runs) => checkLeafPanelDeg4Runs getKS getHeight polys cBase nSegs mP hP Lcur runs

end Trace86.Fmm

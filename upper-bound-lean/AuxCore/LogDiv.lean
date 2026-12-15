module

public import AuxCore.LogTab512

@[expose] public section

namespace AuxCore

def logP : Nat := 100
def logS : Nat := 1267650600228229401496703205376

def atanhDivGo (S z2 : Nat) : Nat → Nat → Nat → Nat → Nat × Nat
  | 0, _, pw, acc => (acc, pw)
  | n + 1, j, pw, acc =>
    atanhDivGo S z2 n (j + 1) ((pw * z2) / S) (acc + pw / (2 * j + 1))

def logRatDiv (S J A B : Nat) : Nat × Nat :=
  let zl := ((A - B) * S) / (A + B)
  let r := atanhDivGo S ((zl * zl) / S) J 0 zl 0
  let d := 8 * (2 * J + 1)
  let tail := (9 * (r.2 + 6) + (d - 1)) / d
  (2 * r.1, 2 * (r.1 + 7 * J + tail))

def logRatDiv4 (A B : Nat) : Nat × Nat :=
  let zl := Nat.div (Nat.mul (Nat.sub A B) logS) (Nat.add A B)
  let z2 := Nat.div (Nat.mul zl zl) logS
  let pw1 := Nat.div (Nat.mul zl z2) logS
  let pw2 := Nat.div (Nat.mul pw1 z2) logS
  let pw3 := Nat.div (Nat.mul pw2 z2) logS
  let pw4 := Nat.div (Nat.mul pw3 z2) logS
  let acc := Nat.add (Nat.add (Nat.add zl (Nat.div pw1 3)) (Nat.div pw2 5)) (Nat.div pw3 7)
  let tail := Nat.div (Nat.add (Nat.mul 9 (Nat.add pw4 6)) 71) 72
  (Nat.mul 2 acc, Nat.mul 2 (Nat.add (Nat.add acc 28) tail))

def log2Pair : Nat × Nat := (878668439483319573618263538022, 878668439483319573618263538794)

def logTab64C00 (i : Nat) : Nat × Nat :=
  match Nat.ble 2 i with
  | true =>
    match Nat.ble 3 i with
    | true =>
      (58070485846246798412026810216, 58070485846246798412026810848)
    | false =>
      (39007711578928510356320964376, 39007711578928510356320965008)
  | false =>
    match Nat.ble 1 i with
    | true =>
      (19653891368366787217279216032, 19653891368366787217279216664)
    | false =>
      (0, 632)
def logTab64C01 (i : Nat) : Nat × Nat :=
  match Nat.ble 6 i with
  | true =>
    match Nat.ble 7 i with
    | true =>
      (131578067812301154037134436792, 131578067812301154037134437424)
    | false =>
      (113596906750729236822535937736, 113596906750729236822535938368)
  | false =>
    match Nat.ble 5 i with
    | true =>
      (95357015083048765911941472506, 95357015083048765911941473138)
    | false =>
      (76850838234213039211339811694, 76850838234213039211339812326)
def logTab64C02 (i : Nat) : Nat × Nat :=
  match Nat.ble 10 i with
  | true =>
    match Nat.ble 11 i with
    | true =>
      (201055761702632338220693200640, 201055761702632338220693201272)
    | false =>
      (184040061921718469403081580592, 184040061921718469403081581224)
  | false =>
    match Nat.ble 9 i with
    | true =>
      (166792848926714252517885036556, 166792848926714252517885037188)
    | false =>
      (149307735846517431710496325140, 149307735846517431710496325772)
def logTab64C03 (i : Nat) : Nat × Nat :=
  match Nat.ble 14 i with
  | true =>
    match Nat.ble 15 i with
    | true =>
      (266922555945850303831253133032, 266922555945850303831253133664)
    | false =>
      (250773922272768585294370744072, 250773922272768585294370744704)
  | false =>
    match Nat.ble 13 i with
    | true =>
      (234416913387542113545452105010, 234416913387542113545452105642)
    | false =>
      (217846081342455000480385941722, 217846081342455000480385942354)
def logTab64C04 (i : Nat) : Nat × Nat :=
  match Nat.ble 18 i with
  | true =>
    match Nat.ble 19 i with
    | true =>
      (329535311886313941169600988688, 329535311886313941169600989320)
    | false =>
      (314169661931904272263866582754, 314169661931904272263866583386)
  | false =>
    match Nat.ble 17 i with
    | true =>
      (298615471693034863420992650286, 298615471693034863420992650918)
    | false =>
      (282868056760516704587288403534, 282868056760516704587288404166)
def logTab64C05 (i : Nat) : Nat × Nat :=
  match Nat.ble 22 i with
  | true =>
    match Nat.ble 23 i with
    | true =>
      (389200470276688338956510780654, 389200470276688338956510781286)
    | false =>
      (374545386820832405475557810482, 374545386820832405475557811114)
  | false =>
    match Nat.ble 21 i with
    | true =>
      (359718894994729743798628215238, 359718894994729743798628215870)
    | false =>
      (344716937655131034899627465774, 344716937655131034899627466406)
def logTab64C06 (i : Nat) : Nat × Nat :=
  match Nat.ble 26 i with
  | true =>
    match Nat.ble 27 i with
    | true =>
      (446183124081382188483501884712, 446183124081382188483501885344)
    | false =>
      (432175792607034136297784728684, 432175792607034136297784729316)
  | false =>
    match Nat.ble 25 i with
    | true =>
      (418011951397290255818201510868, 418011951397290255818201511500)
    | false =>
      (403688063397329581310204570816, 403688063397329581310204571448)
def logTab64C07 (i : Nat) : Nat × Nat :=
  match Nat.ble 30 i with
  | true =>
    match Nat.ble 31 i with
    | true =>
      (500714138102971705067674345258, 500714138102971705067674345890)
    | false =>
      (487299720858435808339666420730, 487299720858435808339666421362)
  | false =>
    match Nat.ble 29 i with
    | true =>
      (473741831189975808739896847634, 473741831189975808739896848266)
    | false =>
      (460037366901449836865825078944, 460037366901449836865825079576)
def logTab64C08 (i : Nat) : Nat × Nat :=
  match Nat.ble 34 i with
  | true =>
    match Nat.ble 35 i with
    | true =>
      (552995799243847013020700895960, 552995799243847013020700896592)
    | false =>
      (540126139463744638088758606410, 540126139463744638088758607042)
  | false =>
    match Nat.ble 33 i with
    | true =>
      (527124480870566443420598750132, 527124480870566443420598750764)
    | false =>
      (513988087664918502664379931578, 513988087664918502664379932210)
def logTab64C09 (i : Nat) : Nat × Nat :=
  match Nat.ble 38 i with
  | true =>
    match Nat.ble 39 i with
    | true =>
      (603206346924554703969770524440, 603206346924554703969770525072)
    | false =>
      (590838925899131541875719743278, 590838925899131541875719743910)
  | false =>
    match Nat.ble 37 i with
    | true =>
      (578349656399521399353279445736, 578349656399521399353279446368)
    | false =>
      (565736113521033409174576807080, 565736113521033409174576807712)
def logTab64C10 (i : Nat) : Nat × Nat :=
  match Nat.ble 42 i with
  | true =>
    match Nat.ble 43 i with
    | true =>
      (651503639869495524209221978228, 651503639869495524209221978860)
    | false =>
      (639600729879034853432220368732, 639600729879034853432220369364)
  | false =>
    match Nat.ble 41 i with
    | true =>
      (627584994415647739486915869316, 627584994415647739486915869948)
    | false =>
      (615454274091169656248254350510, 615454274091169656248254351142)
def logTab64C11 (i : Nat) : Nat × Nat :=
  match Nat.ble 46 i with
  | true =>
    match Nat.ble 47 i with
    | true =>
      (698028149586636972067461512182, 698028149586636972067461512814)
    | false =>
      (686556120157846285897492974362, 686556120157846285897492974994)
  | false =>
    match Nat.ble 45 i with
    | true =>
      (674979321887289426933927740836, 674979321887289426933927741468)
    | false =>
      (663295823511435934374876256726, 663295823511435934374876257358)
def logTab64C12 (i : Nat) : Nat × Nat :=
  match Nat.ble 50 i with
  | true =>
    match Nat.ble 51 i with
    | true =>
      (742905423661966541453113482484, 742905423661966541453113483116)
    | false =>
      (731834169007373503144765873300, 731834169007373503144765873932)
  | false =>
    match Nat.ble 49 i with
    | true =>
      (720665369002401199965421670738, 720665369002401199965421671370)
    | false =>
      (709397289473532105853511072216, 709397289473532105853511072848)
def logTab64C13 (i : Nat) : Nat × Nat :=
  match Nat.ble 54 i with
  | true =>
    match Nat.ble 55 i with
    | true =>
      (786248127707745145064850883918, 786248127707745145064850884550)
    | false =>
      (775550590803567667316788304724, 775550590803567667316788305356)
  | false =>
    match Nat.ble 53 i with
    | true =>
      (764762009937687087958750675660, 764762009937687087958750676292)
    | false =>
      (753880822095089409910394387094, 753880822095089409910394387726)
def logTab64C14 (i : Nat) : Nat × Nat :=
  match Nat.ble 58 i with
  | true =>
    match Nat.ble 59 i with
    | true =>
      (828157749596822774928246514340, 828157749596822774928246514972)
    | false =>
      (817809523965240922023844369244, 817809523965240922023844369876)
  | false =>
    match Nat.ble 57 i with
    | true =>
      (807376126794659162620409141630, 807376126794659162620409142262)
    | false =>
      (796856144425435207251668335118, 796856144425435207251668335750)
def logTab64C15 (i : Nat) : Nat × Nat :=
  match Nat.ble 62 i with
  | true =>
    match Nat.ble 63 i with
    | true =>
      (868726030867153580204273690880, 868726030867153580204273691512)
    | false =>
      (858705025320049537564007397366, 858705025320049537564007397998)
  | false =>
    match Nat.ble 61 i with
    | true =>
      (848604170281550113761865210622, 848604170281550113761865211254)
    | false =>
      (838422183008376879693780454078, 838422183008376879693780454710)
def logTab64 (i : Nat) : Nat × Nat :=
  let q := Nat.div i 4
  match Nat.ble 8 q with
  | true =>
    match Nat.ble 12 q with
    | true =>
      match Nat.ble 14 q with
      | true =>
        match Nat.ble 15 q with
        | true =>
          logTab64C15 i
        | false =>
          logTab64C14 i
      | false =>
        match Nat.ble 13 q with
        | true =>
          logTab64C13 i
        | false =>
          logTab64C12 i
    | false =>
      match Nat.ble 10 q with
      | true =>
        match Nat.ble 11 q with
        | true =>
          logTab64C11 i
        | false =>
          logTab64C10 i
      | false =>
        match Nat.ble 9 q with
        | true =>
          logTab64C09 i
        | false =>
          logTab64C08 i
  | false =>
    match Nat.ble 4 q with
    | true =>
      match Nat.ble 6 q with
      | true =>
        match Nat.ble 7 q with
        | true =>
          logTab64C07 i
        | false =>
          logTab64C06 i
      | false =>
        match Nat.ble 5 q with
        | true =>
          logTab64C05 i
        | false =>
          logTab64C04 i
    | false =>
      match Nat.ble 2 q with
      | true =>
        match Nat.ble 3 q with
        | true =>
          logTab64C03 i
        | false =>
          logTab64C02 i
      | false =>
        match Nat.ble 1 q with
        | true =>
          logTab64C01 i
        | false =>
          logTab64C00 i

def log2Check : Bool :=
  log2Pair == logRatDiv logS 55 2 1

def logTab64Check : Bool :=
  (List.range 64).all fun i => logTab64 i == logRatDiv logS 45 (64 + i) 64

def expPosStep (a s pw : Nat) (p : Nat × Nat) : Nat × Nat :=
  let v := Nat.mul p.2 pw
  match Nat.ble v a with | true => (Nat.add p.1 s, v) | false => p

def expNegStep (b s pw : Nat) (p : Nat × Nat) : Nat × Nat :=
  let v := Nat.mul p.2 pw
  match Nat.ble (Nat.add v 1) b with | true => (Nat.add p.1 s, v) | false => p

def findExpPosHi (a b : Nat) : Nat × Nat :=
  match Nat.ble (Nat.mul b 16) a with
  | true =>
    expPosStep a 4 16 (expPosStep a 8 256 (expPosStep a 16 65536
      (expPosStep a 32 4294967296 (expPosStep a 64 18446744073709551616 (0, b)))))
  | false => (0, b)

def findExpPos (a b : Nat) : Nat × Nat × Nat :=
  let s := expPosStep a 1 2 (expPosStep a 2 4 (findExpPosHi a b))
  (s.1, a, s.2)

def findExpNegHi (a b : Nat) : Nat × Nat :=
  match Nat.ble b (Nat.mul a 65536) with
  | true => (0, a)
  | false =>
    expNegStep b 16 65536 (expNegStep b 32 4294967296 (expNegStep b 64 18446744073709551616 (0, a)))

def findExpNegCore (a b : Nat) : Nat × Nat :=
  expNegStep b 1 2 (expNegStep b 2 4 (expNegStep b 4 16 (expNegStep b 8 256 (findExpNegHi a b))))

def findExpNeg (a b : Nat) : Nat × Nat × Nat :=
  let s := findExpNegCore a b
  (Nat.add s.1 1, Nat.mul s.2 2, b)

def findExpAB (a b : Nat) : Int × Nat × Nat :=
  match Nat.ble b a with
  | true =>
    let r := findExpPos a b
    (Int.ofNat r.1, r.2.1, r.2.2)
  | false =>
    let s := findExpNegCore a b
    (Int.negSucc s.1, Nat.mul s.2 2, b)

def logDiv (a b : Nat) : Int × Int :=
  let red := findExpAB a b
  let e := red.1
  let A := red.2.1
  let B := red.2.2
  let iRaw := Nat.div (Nat.mul 64 (Nat.sub A B)) B
  let i := match Nat.ble 64 iRaw with | true => 63 | false => iRaw
  let r := logRatDiv4 (Nat.mul 64 A) (Nat.mul (Nat.add 64 i) B)
  let t := logTab64 i
  let blo : Int := Int.ofNat (Nat.add r.1 t.1)
  let bhi : Int := Int.ofNat (Nat.add r.2 t.2)
  match e with
  | Int.ofNat en =>
    (Int.add blo (Int.ofNat (Nat.mul en log2Pair.1)),
     Int.add bhi (Int.ofNat (Nat.mul en log2Pair.2)))
  | Int.negSucc en =>
    (Int.sub blo (Int.ofNat (Nat.mul (Nat.add en 1) log2Pair.2)),
     Int.sub bhi (Int.ofNat (Nat.mul (Nat.add en 1) log2Pair.1)))

def logRatDiv2 (A B : Nat) : Nat × Nat :=
  let zl := Nat.div (Nat.mul (Nat.sub A B) logS) (Nat.add A B)
  let z2 := Nat.shiftRight (Nat.mul zl zl) 100
  let pw1 := Nat.shiftRight (Nat.mul zl z2) 100
  let pw2 := Nat.shiftRight (Nat.mul pw1 z2) 100
  let acc := Nat.add zl (Nat.div pw1 3)
  let tail := Nat.div (Nat.add (Nat.mul 9 (Nat.add pw2 6)) 39) 40
  (Nat.mul 2 acc, Nat.mul 2 (Nat.add (Nat.add acc 14) tail))

def logTab512CheckRange (c : Nat) : Bool :=
  (List.range 64).all fun j =>
    let i := Nat.add (Nat.mul 64 c) j
    logTab512 i == logRatDiv logS 36 (Nat.add 512 i) 512

def LOG_BIAS : Nat := 162259276829213363391578010288128

def logDivBiased (a b : Nat) : Nat × Nat :=
  match Nat.ble b a with
  | true =>
    match expPosStep a 1 2 (expPosStep a 2 4 (findExpPosHi a b)) with
    | (en, B) =>
      let iRaw := Nat.div (Nat.mul 512 (Nat.sub a B)) B
      let i := match Nat.ble 512 iRaw with | true => 511 | false => iRaw
      match logRatDiv2 (Nat.mul 512 a) (Nat.mul (Nat.add 512 i) B), logTab512 i with
      | (r1, r2), (t1, t2) =>
        (Nat.add (Nat.add LOG_BIAS (Nat.add r1 t1)) (Nat.mul en log2Pair.1),
         Nat.add (Nat.add LOG_BIAS (Nat.add r2 t2)) (Nat.mul en log2Pair.2))
  | false =>
    match findExpNegCore a b with
    | (s1, s2) =>
      let en1 := Nat.add s1 1
      let A := Nat.mul s2 2
      let iRaw := Nat.div (Nat.mul 512 (Nat.sub A b)) b
      let i := match Nat.ble 512 iRaw with | true => 511 | false => iRaw
      match logRatDiv2 (Nat.mul 512 A) (Nat.mul (Nat.add 512 i) b), logTab512 i with
      | (r1, r2), (t1, t2) =>
        (Nat.sub (Nat.add LOG_BIAS (Nat.add r1 t1)) (Nat.mul en1 log2Pair.2),
         Nat.sub (Nat.add LOG_BIAS (Nat.add r2 t2)) (Nat.mul en1 log2Pair.1))

end AuxCore

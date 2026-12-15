module

public import AuxCore.LogTab512

@[expose] public section

namespace AuxCore

@[inline] def forceNat {α : Type} (n : Nat) (k : Nat → α) : α := k n

theorem forceNat_eq {α : Type} (n : Nat) (k : Nat → α) : forceNat n k = k n := rfl

@[inline] def forceInt {α : Type} (x : Int) (k : Int → α) : α := k x

theorem forceInt_eq {α : Type} (x : Int) (k : Int → α) : forceInt x k = k x := rfl

@[inline] def forcePair {α β γ : Type} (p : α × β) (k : α → β → γ) : γ := k p.1 p.2

theorem forcePair_eq {α β γ : Type} (p : α × β) (k : α → β → γ) : forcePair p k = k p.1 p.2 := rfl

theorem shiftRight1_eq (n : Nat) : Nat.shiftRight n 1 = Nat.div n 2 := by
  change n >>> 1 = n / 2 ^ 1; exact Nat.shiftRight_eq_div_pow n 1

theorem shiftRight8_eq (n : Nat) : Nat.shiftRight n 8 = Nat.div n 256 := by
  change n >>> 8 = n / 2 ^ 8; exact Nat.shiftRight_eq_div_pow n 8

theorem shiftRight99_eq (n : Nat) : Nat.shiftRight n 99 = Nat.div n 633825300114114700748351602688 := by
  change n >>> 99 = n / 2 ^ 99; exact Nat.shiftRight_eq_div_pow n 99

theorem shiftRight100_eq (n : Nat) : Nat.shiftRight n 100 = Nat.div n 1267650600228229401496703205376 := by
  change n >>> 100 = n / 2 ^ 100; exact Nat.shiftRight_eq_div_pow n 100

theorem shiftRight102_eq (n : Nat) : Nat.shiftRight n 102 = Nat.div n 5070602400912917605986812821504 := by
  change n >>> 102 = n / 2 ^ 102; exact Nat.shiftRight_eq_div_pow n 102

theorem shiftRight104_eq (n : Nat) : Nat.shiftRight n 104 = Nat.div n 20282409603651670423947251286016 := by
  change n >>> 104 = n / 2 ^ 104; exact Nat.shiftRight_eq_div_pow n 104

theorem shiftRight200_eq (n : Nat) : Nat.shiftRight n 200 = Nat.div n 1606938044258990275541962092341162602522202993782792835301376 := by
  change n >>> 200 = n / 2 ^ 200; exact Nat.shiftRight_eq_div_pow n 200

theorem shiftRight201_eq (n : Nat) : Nat.shiftRight n 201 = Nat.div n 3213876088517980551083924184682325205044405987565585670602752 := by
  change n >>> 201 = n / 2 ^ 201; exact Nat.shiftRight_eq_div_pow n 201

theorem shiftRight300_eq (n : Nat) : Nat.shiftRight (Nat.shiftRight n 150) 150 = Nat.div n 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397376 := by
  change (n >>> 150) >>> 150 = _
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]; rfl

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
  let _fp1 := p; let e := _fp1.1; let cur := _fp1.2; 
  let v := (Nat.mul cur pw); 
  match Nat.ble v a with | true => (Nat.add e s, v) | false => (e, cur)

def expNegStep (b s pw : Nat) (p : Nat × Nat) : Nat × Nat :=
  let _fp2 := p; let e := _fp2.1; let cur := _fp2.2; 
  let v := (Nat.mul cur pw); 
  match Nat.ble (Nat.add v 1) b with | true => (Nat.add e s, v) | false => (e, cur)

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
  let zl := (Nat.div (Nat.mul (Nat.sub A B) logS) (Nat.add A B)); 
  let z2 := (Nat.shiftRight (Nat.mul zl zl) 100); 
  let pw1 := (Nat.shiftRight (Nat.mul zl z2) 100); 
  let pw2 := (Nat.shiftRight (Nat.mul pw1 z2) 100); 
  let acc := (Nat.add zl (Nat.div pw1 3)); 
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
    let _fp3 := (expPosStep a 1 2 (expPosStep a 2 4 (findExpPosHi a b))); let en := _fp3.1; let B := _fp3.2; 
    
    
    let iRaw := (Nat.div (Nat.mul 512 (Nat.sub a B)) B); 
    let i := (match Nat.ble 512 iRaw with | true => 511 | false => iRaw); 
    let _fp4 := (logRatDiv2 (Nat.mul 512 a) (Nat.mul (Nat.add 512 i) B)); let r1 := _fp4.1; let r2 := _fp4.2; 
    let _fp5 := (logTab512 i); let t1 := _fp5.1; let t2 := _fp5.2; 
    (Nat.add (Nat.add LOG_BIAS (Nat.add r1 t1)) (Nat.mul en log2Pair.1),
     Nat.add (Nat.add LOG_BIAS (Nat.add r2 t2)) (Nat.mul en log2Pair.2))
  | false =>
    let _fp6 := (findExpNegCore a b); let e0 := _fp6.1; let a0 := _fp6.2; 
    let en1 := (Nat.add e0 1); 
    let A := (Nat.mul a0 2); 
    let iRaw := (Nat.div (Nat.mul 512 (Nat.sub A b)) b); 
    let i := (match Nat.ble 512 iRaw with | true => 511 | false => iRaw); 
    let _fp7 := (logRatDiv2 (Nat.mul 512 A) (Nat.mul (Nat.add 512 i) b)); let r1 := _fp7.1; let r2 := _fp7.2; 
    let _fp8 := (logTab512 i); let t1 := _fp8.1; let t2 := _fp8.2; 
    (Nat.sub (Nat.add LOG_BIAS (Nat.add r1 t1)) (Nat.mul en1 log2Pair.2),
     Nat.sub (Nat.add LOG_BIAS (Nat.add r2 t2)) (Nat.mul en1 log2Pair.1))

theorem logDivBiased_eq_proj (a b : Nat) :
    logDivBiased a b =
      match Nat.ble b a with
      | true =>
        let s := expPosStep a 1 2 (expPosStep a 2 4 (findExpPosHi a b))
        let en := s.1
        let B := s.2
        let iRaw := Nat.div (Nat.mul 512 (Nat.sub a B)) B
        let i := match Nat.ble 512 iRaw with | true => 511 | false => iRaw
        let r := logRatDiv2 (Nat.mul 512 a) (Nat.mul (Nat.add 512 i) B)
        let t := logTab512 i
        (Nat.add (Nat.add LOG_BIAS (Nat.add r.1 t.1)) (Nat.mul en log2Pair.1),
         Nat.add (Nat.add LOG_BIAS (Nat.add r.2 t.2)) (Nat.mul en log2Pair.2))
      | false =>
        let s := findExpNegCore a b
        let en1 := Nat.add s.1 1
        let A := Nat.mul s.2 2
        let iRaw := Nat.div (Nat.mul 512 (Nat.sub A b)) b
        let i := match Nat.ble 512 iRaw with | true => 511 | false => iRaw
        let r := logRatDiv2 (Nat.mul 512 A) (Nat.mul (Nat.add 512 i) b)
        let t := logTab512 i
        (Nat.sub (Nat.add LOG_BIAS (Nat.add r.1 t.1)) (Nat.mul en1 log2Pair.2),
         Nat.sub (Nat.add LOG_BIAS (Nat.add r.2 t.2)) (Nat.mul en1 log2Pair.1)) := by
  rfl


-- Shift-based remainder primitives and fixed-scale biased logarithm (`logDivBiasedS`).

theorem shiftRight_eq_div_pow2 (n k : Nat) : Nat.shiftRight n k = Nat.div n (2 ^ k) :=
  Nat.shiftRight_eq_div_pow n k

theorem sub_shiftLeft_shiftRight_eq_mod (n k : Nat) :
    Nat.sub n (Nat.shiftLeft (Nat.shiftRight n k) k) = Nat.mod n (2 ^ k) := by
  change n - (n >>> k) <<< k = n % 2 ^ k
  rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.mul_comm]
  have h := Nat.div_add_mod n (2 ^ k)
  omega

theorem div_shiftRight_eq_div_mul (n k d : Nat) :
    Nat.div (Nat.shiftRight n k) d = Nat.div n (Nat.mul d (2 ^ k)) := by
  change (n >>> k) / d = n / (d * 2 ^ k)
  rw [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, Nat.mul_comm (2 ^ k) d]

theorem shiftRight_add_eq_div_mul (n a b : Nat) :
    Nat.shiftRight n (a + b) = Nat.div n (2 ^ a * 2 ^ b) := by
  rw [shiftRight_eq_div_pow2, Nat.pow_add]

theorem sub_shiftLeft_add_eq_mod_mul (n a b : Nat) :
    Nat.sub n (Nat.shiftLeft (Nat.shiftRight n (a + b)) (a + b)) = Nat.mod n (2 ^ a * 2 ^ b) := by
  rw [sub_shiftLeft_shiftRight_eq_mod, Nat.pow_add]

theorem shiftRight_mul_eq_div_pow (n a b : Nat) :
    Nat.shiftRight n (a * b) = Nat.div n ((2 ^ a) ^ b) := by
  rw [shiftRight_eq_div_pow2, Nat.pow_mul]

@[inline] def expPosStepFast (a s pw : Nat) (p : Nat × Nat) : Nat × Nat :=
  let v := Nat.mul p.2 pw
  match Nat.ble v a with | true => (Nat.add p.1 s, v) | false => p

theorem expPosStepFast_eq (a s pw : Nat) (p : Nat × Nat) :
    expPosStepFast a s pw p = expPosStep a s pw p := by
  rcases p with ⟨e, cur⟩; rfl

private theorem expPosStepFast_inv (a s pw : Nat) (p : Nat × Nat) (k : Nat)
    (hpw : pw = 2 ^ s) (hp : p.2 = 2 ^ (k + p.1)) :
    (expPosStepFast a s pw p).2 = 2 ^ (k + (expPosStepFast a s pw p).1) := by
  unfold expPosStepFast; dsimp only
  cases Nat.ble (Nat.mul p.2 pw) a with
  | false => exact hp
  | true =>
    dsimp only
    change p.2 * pw = 2 ^ (k + (p.1 + s))
    rw [hp, hpw, ← Nat.pow_add, Nat.add_assoc]

@[inline] def expNegStepFast (b s pw : Nat) (p : Nat × Nat) : Nat × Nat :=
  let v := Nat.mul p.2 pw
  match Nat.ble (Nat.add v 1) b with | true => (Nat.add p.1 s, v) | false => p

theorem expNegStepFast_eq (b s pw : Nat) (p : Nat × Nat) :
    expNegStepFast b s pw p = expNegStep b s pw p := by
  rcases p with ⟨e, cur⟩; rfl

def findExpPosHiFast (a b : Nat) : Nat × Nat :=
  match Nat.ble (Nat.mul b 16) a with
  | true =>
    expPosStepFast a 4 16 (expPosStepFast a 8 256 (expPosStepFast a 16 65536
      (expPosStepFast a 32 4294967296 (expPosStepFast a 64 18446744073709551616 (0, b)))))
  | false => (0, b)

theorem findExpPosHiFast_eq (a b : Nat) : findExpPosHiFast a b = findExpPosHi a b := by
  unfold findExpPosHiFast findExpPosHi
  cases Nat.ble (Nat.mul b 16) a with
  | false => rfl
  | true => simp only [expPosStepFast_eq]

private theorem findExpPosHiFast_logS_inv (a : Nat) :
    (findExpPosHiFast a logS).2 = 2 ^ (100 + (findExpPosHiFast a logS).1) := by
  unfold findExpPosHiFast
  cases Nat.ble (Nat.mul logS 16) a with
  | false => rfl
  | true =>
    apply expPosStepFast_inv _ 4 16 _ 100 rfl
    apply expPosStepFast_inv _ 8 256 _ 100 rfl
    apply expPosStepFast_inv _ 16 65536 _ 100 rfl
    apply expPosStepFast_inv _ 32 4294967296 _ 100 rfl
    apply expPosStepFast_inv _ 64 18446744073709551616 _ 100 rfl
    rfl

def findExpNegHiFast (a b : Nat) : Nat × Nat :=
  match Nat.ble b (Nat.mul a 65536) with
  | true => (0, a)
  | false =>
    expNegStepFast b 16 65536 (expNegStepFast b 32 4294967296 (expNegStepFast b 64 18446744073709551616 (0, a)))

theorem findExpNegHiFast_eq (a b : Nat) : findExpNegHiFast a b = findExpNegHi a b := by
  unfold findExpNegHiFast findExpNegHi
  cases Nat.ble b (Nat.mul a 65536) with
  | true => rfl
  | false => simp only [expNegStepFast_eq]

def findExpNegCoreFast (a b : Nat) : Nat × Nat :=
  expNegStepFast b 1 2 (expNegStepFast b 2 4 (expNegStepFast b 4 16 (expNegStepFast b 8 256 (findExpNegHiFast a b))))

theorem findExpNegCoreFast_eq (a b : Nat) : findExpNegCoreFast a b = findExpNegCore a b := by
  unfold findExpNegCoreFast findExpNegCore
  simp only [expNegStepFast_eq, findExpNegHiFast_eq]

def logRatDiv2Fast (A B : Nat) : Nat × Nat :=
  let zl := Nat.div (Nat.shiftLeft (Nat.sub A B) 100) (Nat.add A B)
  let z2 := Nat.shiftRight (Nat.mul zl zl) 100
  let pw1 := Nat.shiftRight (Nat.mul zl z2) 100
  let pw2 := Nat.shiftRight (Nat.mul pw1 z2) 100
  let acc := Nat.add zl (Nat.div pw1 3)
  let tail := Nat.div (Nat.add (Nat.mul 9 (Nat.add pw2 6)) 39) 40
  (Nat.mul 2 acc, Nat.mul 2 (Nat.add (Nat.add acc 14) tail))

theorem logRatDiv2Fast_mul512 (A B : Nat) :
    logRatDiv2Fast A B = logRatDiv2 (Nat.mul 512 A) (Nat.mul 512 B) := by
  unfold logRatDiv2Fast logRatDiv2
  dsimp only
  have hsh : Nat.shiftLeft (Nat.sub A B) 100 = Nat.mul (Nat.sub A B) logS := by
    change (A - B) <<< 100 = (A - B) * 2 ^ 100
    exact Nat.shiftLeft_eq (A - B) 100
  have hzl : Nat.div (Nat.mul (Nat.sub (Nat.mul 512 A) (Nat.mul 512 B)) logS) (Nat.add (Nat.mul 512 A) (Nat.mul 512 B)) =
      Nat.div (Nat.mul (Nat.sub A B) logS) (Nat.add A B) := by
    change ((512 * A - 512 * B) * logS) / (512 * A + 512 * B) = ((A - B) * logS) / (A + B)
    rw [← Nat.mul_sub, ← Nat.mul_add, Nat.mul_assoc, Nat.mul_div_mul_left _ _ (by decide : 0 < 512)]
  rw [hsh, hzl]

-- Shift-based 512-entry logarithm table lookup and ceiling-division equivalence lemmas.

theorem pow2_100_eq_mask : (2 ^ 100 : Nat) = LOGTAB512_MASK := by decide

@[inline] def modPow100Fast (w : Nat) : Nat :=
  Nat.sub w (Nat.shiftLeft (Nat.shiftRight w 100) 100)

theorem modPow100Fast_eq (w : Nat) : modPow100Fast w = Nat.mod w LOGTAB512_MASK := by
  unfold modPow100Fast
  rw [sub_shiftLeft_shiftRight_eq_mod, pow2_100_eq_mask]

def logTab512WordFast (i : Nat) : Nat :=
  match Nat.ble 512 i with
  | true => 0
  | false =>
    match Nat.ble 256 i with
    | true =>
      match Nat.ble 384 i with
      | true =>
        match Nat.ble 448 i with
        | true =>
          match Nat.ble 480 i with
          | true => modPow100Fast (Nat.shiftRight LOGTAB512_SUB_15 (Nat.mul (Nat.sub i 480) 100))
          | false => modPow100Fast (Nat.shiftRight LOGTAB512_SUB_14 (Nat.mul (Nat.sub i 448) 100))
        | false =>
          match Nat.ble 416 i with
          | true => modPow100Fast (Nat.shiftRight LOGTAB512_SUB_13 (Nat.mul (Nat.sub i 416) 100))
          | false => modPow100Fast (Nat.shiftRight LOGTAB512_SUB_12 (Nat.mul (Nat.sub i 384) 100))
      | false =>
        match Nat.ble 320 i with
        | true =>
          match Nat.ble 352 i with
          | true => modPow100Fast (Nat.shiftRight LOGTAB512_SUB_11 (Nat.mul (Nat.sub i 352) 100))
          | false => modPow100Fast (Nat.shiftRight LOGTAB512_SUB_10 (Nat.mul (Nat.sub i 320) 100))
        | false =>
          match Nat.ble 288 i with
          | true => modPow100Fast (Nat.shiftRight LOGTAB512_SUB_09 (Nat.mul (Nat.sub i 288) 100))
          | false => modPow100Fast (Nat.shiftRight LOGTAB512_SUB_08 (Nat.mul (Nat.sub i 256) 100))
    | false =>
      match Nat.ble 128 i with
      | true =>
        match Nat.ble 192 i with
        | true =>
          match Nat.ble 224 i with
          | true => modPow100Fast (Nat.shiftRight LOGTAB512_SUB_07 (Nat.mul (Nat.sub i 224) 100))
          | false => modPow100Fast (Nat.shiftRight LOGTAB512_SUB_06 (Nat.mul (Nat.sub i 192) 100))
        | false =>
          match Nat.ble 160 i with
          | true => modPow100Fast (Nat.shiftRight LOGTAB512_SUB_05 (Nat.mul (Nat.sub i 160) 100))
          | false => modPow100Fast (Nat.shiftRight LOGTAB512_SUB_04 (Nat.mul (Nat.sub i 128) 100))
      | false =>
        match Nat.ble 64 i with
        | true =>
          match Nat.ble 96 i with
          | true => modPow100Fast (Nat.shiftRight LOGTAB512_SUB_03 (Nat.mul (Nat.sub i 96) 100))
          | false => modPow100Fast (Nat.shiftRight LOGTAB512_SUB_02 (Nat.mul (Nat.sub i 64) 100))
        | false =>
          match Nat.ble 32 i with
          | true => modPow100Fast (Nat.shiftRight LOGTAB512_SUB_01 (Nat.mul (Nat.sub i 32) 100))
          | false => modPow100Fast (Nat.shiftRight LOGTAB512_SUB_00 (Nat.mul i 100))

theorem logTab512WordFast_eq (i : Nat) : logTab512WordFast i = logTab512Word i := by
  unfold logTab512WordFast logTab512Word
  cases Nat.ble 512 i with
  | true => rfl
  | false =>
    cases Nat.ble 256 i with
    | false =>
      cases Nat.ble 128 i with
      | false =>
        cases Nat.ble 64 i with
        | false => cases Nat.ble 32 i <;> exact modPow100Fast_eq _
        | true => cases Nat.ble 96 i <;> exact modPow100Fast_eq _
      | true =>
        cases Nat.ble 192 i with
        | false => cases Nat.ble 160 i <;> exact modPow100Fast_eq _
        | true => cases Nat.ble 224 i <;> exact modPow100Fast_eq _
    | true =>
      cases Nat.ble 384 i with
      | false =>
        cases Nat.ble 320 i with
        | false => cases Nat.ble 288 i <;> exact modPow100Fast_eq _
        | true => cases Nat.ble 352 i <;> exact modPow100Fast_eq _
      | true =>
        cases Nat.ble 448 i with
        | false => cases Nat.ble 416 i <;> exact modPow100Fast_eq _
        | true => cases Nat.ble 480 i <;> exact modPow100Fast_eq _

@[inline] def logTab512Fast (i : Nat) : Nat × Nat :=
  let v := logTab512WordFast i
  (v, Nat.add v 506)

theorem logTab512Fast_eq (i : Nat) : logTab512Fast i = logTab512 i := by
  unfold logTab512Fast logTab512
  rw [logTab512WordFast_eq]

theorem ceilDiv_of_floorDiv (x d : Nat) (hd : Nat.beq d 0 = false) :
    cond (Nat.beq (Nat.mul (Nat.div x d) d) x) (Nat.div x d) (Nat.add (Nat.div x d) 1) =
    Nat.div (Nat.add x (Nat.sub d 1)) d := by
  have hd_pos : 0 < d := by
    cases d with
    | zero => simp at hd
    | succ _ => exact Nat.zero_lt_succ _
  have hdm : d * (x / d) + x % d = x := Nat.div_add_mod x d
  have hmod_lt : x % d < d := Nat.mod_lt x hd_pos
  cases hb : Nat.beq (Nat.mul (Nat.div x d) d) x with
  | true =>
    have heq : (x / d) * d = x := Nat.eq_of_beq_eq_true hb
    have hmod0 : x % d = 0 := by
      have : d * (x / d) = x := by rw [Nat.mul_comm]; exact heq
      omega
    change x / d = (x + (d - 1)) / d
    have hsplit : x + (d - 1) = (d - 1) + (x / d) * d := by omega
    have hzero : (d - 1) / d = 0 := Nat.div_eq_of_lt (by omega)
    rw [hsplit, Nat.add_mul_div_right _ _ hd_pos, hzero, Nat.zero_add]
  | false =>
    have hne : (x / d) * d ≠ x := by
      intro h; rw [show Nat.mul (Nat.div x d) d = x from h, Nat.beq_refl] at hb; cases hb
    have hmod_pos : 0 < x % d := by
      have : d * (x / d) ≠ x := by rw [Nat.mul_comm]; exact hne
      omega
    change x / d + 1 = (x + (d - 1)) / d
    have hsplit : x + (d - 1) = (x % d - 1) + (x / d + 1) * d := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (x / d) d]; omega
    have hzero : (x % d - 1) / d = 0 := Nat.div_eq_of_lt (by omega)
    rw [hsplit, Nat.add_mul_div_right _ _ hd_pos, hzero, Nat.zero_add]

theorem ble_ceilDiv_eq (a d T : Nat) :
    Nat.ble (Nat.div (Nat.add a (Nat.sub d 1)) d) T =
    (match Nat.beq d 0 with | true => true | false => Nat.ble a (Nat.mul T d)) := by
  cases d with
  | zero =>
    change Nat.ble ((a + (0 - 1)) / 0) T = true
    rw [Nat.div_zero]; rfl
  | succ d' =>
    have hd_pos : 0 < d' + 1 := Nat.zero_lt_succ d'
    change Nat.ble ((a + (d' + 1 - 1)) / (d' + 1)) T = Nat.ble a (T * (d' + 1))
    cases h1 : Nat.ble ((a + (d' + 1 - 1)) / (d' + 1)) T with
    | true =>
      have hle : (a + d') / (d' + 1) ≤ T := by simpa using Nat.le_of_ble_eq_true h1
      have ha : a ≤ T * (d' + 1) := by
        have hdm := Nat.div_add_mod (a + d') (d' + 1)
        have hlt := Nat.mod_lt (a + d') hd_pos
        have hmul : (d' + 1) * ((a + d') / (d' + 1)) ≤ (d' + 1) * T := Nat.mul_le_mul_left _ hle
        rw [Nat.mul_comm (d' + 1) T] at hmul
        omega
      exact (Nat.ble_eq_true_of_le ha).symm
    | false =>
      have hgt : T < (a + d') / (d' + 1) := by
        have : ¬((a + d') / (d' + 1) ≤ T) := by
          intro h; have := Nat.ble_eq_true_of_le h; simp only [Nat.add_sub_cancel] at h1; rw [this] at h1; cases h1
        omega
      have ha : T * (d' + 1) < a := by
        have hdm := Nat.div_add_mod (a + d') (d' + 1)
        have hmul : (d' + 1) * (T + 1) ≤ (d' + 1) * ((a + d') / (d' + 1)) := Nat.mul_le_mul_left _ hgt
        rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (d' + 1) T] at hmul
        omega
      cases h2 : Nat.ble a (T * (d' + 1)) with
      | false => rfl
      | true => have := Nat.le_of_ble_eq_true h2; omega


def logDivBiasedS (a : Nat) : Nat × Nat :=
  match Nat.ble logS a with
  | true =>
    let s := expPosStepFast a 1 2 (expPosStepFast a 2 4 (findExpPosHiFast a logS))
    let en := s.1
    let B := s.2
    let sh := Nat.add 91 en
    let iRaw := Nat.shiftRight (Nat.sub a B) sh
    let i := match Nat.ble 512 iRaw with | true => 511 | false => iRaw
    let r := logRatDiv2Fast a (Nat.shiftLeft (Nat.add 512 i) sh)
    let t := logTab512Fast i
    (Nat.add (Nat.add LOG_BIAS (Nat.add r.1 t.1)) (Nat.mul en log2Pair.1),
     Nat.add (Nat.add LOG_BIAS (Nat.add r.2 t.2)) (Nat.mul en log2Pair.2))
  | false =>
    let s := findExpNegCoreFast a logS
    let en1 := Nat.add s.1 1
    let A := Nat.mul s.2 2
    let iRaw := Nat.shiftRight (Nat.sub A logS) 91
    let i := match Nat.ble 512 iRaw with | true => 511 | false => iRaw
    let r := logRatDiv2Fast A (Nat.shiftLeft (Nat.add 512 i) 91)
    let t := logTab512Fast i
    (Nat.sub (Nat.add LOG_BIAS (Nat.add r.1 t.1)) (Nat.mul en1 log2Pair.2),
     Nat.sub (Nat.add LOG_BIAS (Nat.add r.2 t.2)) (Nat.mul en1 log2Pair.1))

private theorem shiftRight91_eq_div_logS (x : Nat) :
    Nat.shiftRight x 91 = Nat.div (Nat.mul 512 x) logS := by
  have hlogS : logS = 512 * 2 ^ 91 := by decide
  change x >>> 91 = (512 * x) / logS
  rw [Nat.shiftRight_eq_div_pow, hlogS, Nat.mul_div_mul_left _ _ (by decide : 0 < 512)]

private theorem mul512_shiftLeft91 (x : Nat) :
    Nat.mul 512 (Nat.shiftLeft x 91) = Nat.mul x logS := by
  have hlogS : logS = 512 * 2 ^ 91 := by decide
  change 512 * (x <<< 91) = x * logS
  rw [Nat.shiftLeft_eq, hlogS, ← Nat.mul_assoc, Nat.mul_comm 512 x, Nat.mul_assoc]

private theorem logDivBiasedS_false_aux (en1 : Nat) (i1 i2 : Nat) (hi : i1 = i2)
    (r1 r2 : Nat × Nat) (hr : r1 = r2) :
    (Nat.sub (Nat.add LOG_BIAS (Nat.add r1.1 (logTab512Fast i1).1)) (Nat.mul en1 log2Pair.2),
     Nat.sub (Nat.add LOG_BIAS (Nat.add r1.2 (logTab512Fast i1).2)) (Nat.mul en1 log2Pair.1)) =
    (Nat.sub (Nat.add LOG_BIAS (Nat.add r2.1 (logTab512 i2).1)) (Nat.mul en1 log2Pair.2),
     Nat.sub (Nat.add LOG_BIAS (Nat.add r2.2 (logTab512 i2).2)) (Nat.mul en1 log2Pair.1)) := by
  subst hi; subst hr; rw [logTab512Fast_eq]

theorem logDivBiasedS_eq (a : Nat) : logDivBiasedS a = logDivBiased a logS := by
  rw [logDivBiased_eq_proj]
  unfold logDivBiasedS
  cases Nat.ble logS a with
  | true =>
    dsimp only
    have hs_eq : expPosStepFast a 1 2 (expPosStepFast a 2 4 (findExpPosHiFast a logS)) =
        expPosStep a 1 2 (expPosStep a 2 4 (findExpPosHi a logS)) := by
      simp only [expPosStepFast_eq, findExpPosHiFast_eq]
    have hs_inv : (expPosStepFast a 1 2 (expPosStepFast a 2 4 (findExpPosHiFast a logS))).2 =
        2 ^ (100 + (expPosStepFast a 1 2 (expPosStepFast a 2 4 (findExpPosHiFast a logS))).1) := by
      apply expPosStepFast_inv _ 1 2 _ 100 rfl
      apply expPosStepFast_inv _ 2 4 _ 100 rfl
      exact findExpPosHiFast_logS_inv a
    rw [← hs_eq]
    generalize expPosStepFast a 1 2 (expPosStepFast a 2 4 (findExpPosHiFast a logS)) = s at hs_inv ⊢
    have hpow : s.2 = 512 * 2 ^ (91 + s.1) := by
      rw [hs_inv, show (512 : Nat) = 2 ^ 9 from rfl, ← Nat.pow_add, ← Nat.add_assoc]
    have hiRaw : Nat.shiftRight (Nat.sub a s.2) (Nat.add 91 s.1) = Nat.div (Nat.mul 512 (Nat.sub a s.2)) s.2 := by
      change (a - s.2) >>> (91 + s.1) = (512 * (a - s.2)) / s.2
      rw [Nat.shiftRight_eq_div_pow, hpow, Nat.mul_div_mul_left _ _ (by decide : 0 < 512)]
    rw [hiRaw]
    generalize (match Nat.ble 512 (Nat.div (Nat.mul 512 (Nat.sub a s.2)) s.2) with | true => 511 | false => Nat.div (Nat.mul 512 (Nat.sub a s.2)) s.2) = i
    have hB : Nat.mul 512 (Nat.shiftLeft (Nat.add 512 i) (Nat.add 91 s.1)) = Nat.mul (Nat.add 512 i) s.2 := by
      change 512 * ((512 + i) <<< (91 + s.1)) = (512 + i) * s.2
      rw [Nat.shiftLeft_eq, hpow, ← Nat.mul_assoc, Nat.mul_comm 512 (512 + i), Nat.mul_assoc]
    rw [logRatDiv2Fast_mul512, hB, logTab512Fast_eq]
  | false =>
    dsimp only
    rw [findExpNegCoreFast_eq]
    apply logDivBiasedS_false_aux
    · rw [shiftRight91_eq_div_logS]
    · rw [shiftRight91_eq_div_logS, logRatDiv2Fast_mul512, mul512_shiftLeft91]

end AuxCore

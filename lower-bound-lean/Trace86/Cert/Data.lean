module

public import Trace86.FmmArith
public import Trace86.Cert.Data00
public import Trace86.Cert.Data01
public import Trace86.Cert.Data02
public import Trace86.Cert.Data03
public import Trace86.Cert.Data04
public import Trace86.Cert.Data05
public import Trace86.Cert.Data06
public import Trace86.Cert.Data07

@[expose] public section

namespace Trace86.Cert

open Trace86.Fmm

abbrev DataRec := Nat × Nat × Int × Nat × Int × Nat

def N_SEGS : Nat := 8679
def N_KNOTS : Nat := 8680
def N_INT : Nat := 8678
def SHIFT_D_MUL : Int := 72057594037927936
def MASS_DEN : Nat := 1000000000000000
def S_NUM : Nat := 535258124466134
def TARGET_NUM : Nat := 901112341
def TARGET_DEN : Nat := 500000000
def E_LO_NUM : Nat := 23959089295
def E_LO_DEN : Nat := 10000000000000000

def cBaseIv : Iv := ((-2284588162708037287685885237966), (-2284588162708037287685885237965))

def certPolys : List (List Int × Iv) :=
[
  ([1, 0], (638172328005558954177968280086, 638172328005558954177968280087)),
  ([1, (-1)], (555222430078767166593462305990, 555222430078767166593462305991)),
  ([1, (-2)], (53732372853615316716153306257, 53732372853615316716153306258)),
  ([1, (-3), 1], (198199249360738603299822257730, 198199249360738603299822257731)),
  ([1, (-5), 6, (-1)], (73719312872157432581111881388, 73719312872157432581111881389)),
  ([1, (-7), 13, (-7), 1], (21926669494086219405746481569, 21926669494086219405746481570)),
  ([1, (-7), 14, (-8), 1], (22316800329448476937991410888, 22316800329448476937991410889)),
  ([1, (-9), 28, (-35), 15, (-1)], (2940611692929046979113398650, 2940611692929046979113398651)),
  ([1, (-9), 26, (-29), 11, (-1)], (837607675599386960859795713, 837607675599386960859795714)),
  ([1, (-9), 27, (-32), 13, (-1)], (492773656114941080269022323, 492773656114941080269022324)),
  ([1, (-9), 27, (-31), 12, (-1)], (3277055886590845774096796393, 3277055886590845774096796394)),
  ([1, (-18), 134, (-538), 1273, (-1822), 1560, (-766), 200, (-24), 1], (524116738569220911463865148, 524116738569220911463865149)),
  ([1, (-18), 135, (-549), 1320, (-1920), 1662, (-813), 206, (-24), 1], (501598855877185004205685546, 501598855877185004205685547)),
  ([1, (-18), 134, (-537), 1265, (-1798), 1526, (-743), 194, (-24), 1], (497727625911942383294946225, 497727625911942383294946226)),
  ([357, (-19)], (126765060022822940149, 126765060022822940150)),
  ([5, (-21), 27, (-11), 1], (126765060022822, 126765060022823)),
  ([1, (-6), 8, (-1)], (126765060022822, 126765060022823))
]

def getDataRec (k : Nat) : DataRec :=
  match Nat.ble 4340 k with
  | true =>
    match Nat.ble 6510 k with
    | true =>
      match Nat.ble 7595 k with
      | true =>
        dataChunk07 k
      | false =>
        dataChunk06 k
    | false =>
      match Nat.ble 5425 k with
      | true =>
        dataChunk05 k
      | false =>
        dataChunk04 k
  | false =>
    match Nat.ble 2170 k with
    | true =>
      match Nat.ble 3255 k with
      | true =>
        dataChunk03 k
      | false =>
        dataChunk02 k
    | false =>
      match Nat.ble 1085 k with
      | true =>
        dataChunk01 k
      | false =>
        dataChunk00 k

def knotInt (k : Nat) : Nat := (getDataRec k).1
def massNum (k : Nat) : Nat := (getDataRec k).2.1
def getKnot (k : Nat) : Int := Int.mul (Int.ofNat (getDataRec k).1) SHIFT_D_MUL
def getHeight (k : Nat) : Iv :=
  let r := getDataRec k
  (r.2.2.1, Int.add r.2.2.1 (Int.ofNat r.2.2.2.1))
def getSlope (k : Nat) : Iv :=
  let r := getDataRec k
  (r.2.2.2.2.1, Int.add r.2.2.2.2.1 (Int.ofNat r.2.2.2.2.2))
def getKS (k : Nat) : Int × Iv :=
  let r := getDataRec k
  (Int.mul (Int.ofNat r.1) SHIFT_D_MUL, (r.2.2.2.2.1, Int.add r.2.2.2.2.1 (Int.ofNat r.2.2.2.2.2)))

end Trace86.Cert

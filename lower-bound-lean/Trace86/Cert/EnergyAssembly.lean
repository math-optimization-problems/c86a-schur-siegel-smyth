module

public import Trace86.Cert.TreeValid
public import Trace86.Cert.Energy00
public import Trace86.Cert.Energy01
public import Trace86.Cert.Energy02
public import Trace86.Cert.Energy03
public import Trace86.Cert.Energy04
public import Trace86.Cert.Energy05
public import Trace86.Cert.Energy06
public import Trace86.Cert.Energy07
public import Trace86.Cert.Energy08
public import Trace86.Cert.Energy09
public import Trace86.Cert.Energy10
public import Trace86.Cert.Energy11
public import Trace86.Cert.Energy12
public import Trace86.Cert.Energy13
public import Trace86.Cert.Energy14
public import Trace86.Cert.Energy15

@[expose] public section

open MeasureTheory Set Real AuxCore Trace86 Trace86.Fmm

namespace Trace86.Cert

noncomputable def nuCert : Measure ℂ :=
  Trace86.nuPw N_SEGS eCert GCert sCert

def d3Nodes : List Nat := [3, 1086, 2171, 3255, 4341, 5425, 6510, 7594]

theorem d3Nodes_bounds_ok :
    (getTree 3).1.1 = 0 ∧
    (getTree 3).1.2.1 = (getTree 1086).1.1 ∧
    (getTree 1086).1.2.1 = (getTree 2171).1.1 ∧
    (getTree 2171).1.2.1 = (getTree 3255).1.1 ∧
    (getTree 3255).1.2.1 = (getTree 4341).1.1 ∧
    (getTree 4341).1.2.1 = (getTree 5425).1.1 ∧
    (getTree 5425).1.2.1 = (getTree 6510).1.1 ∧
    (getTree 6510).1.2.1 = (getTree 7594).1.1 ∧
    (getTree 7594).1.2.1 = N_SEGS ∧
    (getTree 3).1.1 ≤ (getTree 3).1.2.1 ∧
    (getTree 1086).1.1 ≤ (getTree 1086).1.2.1 ∧
    (getTree 2171).1.1 ≤ (getTree 2171).1.2.1 ∧
    (getTree 3255).1.1 ≤ (getTree 3255).1.2.1 ∧
    (getTree 4341).1.1 ≤ (getTree 4341).1.2.1 ∧
    (getTree 5425).1.1 ≤ (getTree 5425).1.2.1 ∧
    (getTree 6510).1.1 ≤ (getTree 6510).1.2.1 ∧
    (getTree 7594).1.1 ≤ (getTree 7594).1.2.1 := by
  decide +kernel

theorem d3SubBounds0_ok :
    (getTree 3).1.1 = (getTree 5).1.1 ∧ (getTree 5).1.2.1 = (getTree 275).1.1 ∧
    (getTree 275).1.2.1 = (getTree 4).1.2.1 ∧ (getTree 4).1.1 = (getTree 5).1.1 ∧
    (getTree 4).1.2.1 = (getTree 545).1.1 ∧ (getTree 545).1.1 = (getTree 546).1.1 ∧
    (getTree 546).1.2.1 = (getTree 816).1.1 ∧ (getTree 816).1.2.1 = (getTree 545).1.2.1 ∧
    (getTree 545).1.2.1 = (getTree 3).1.2.1 ∧ (getTree 5).1.1 ≤ (getTree 5).1.2.1 ∧
    (getTree 275).1.1 ≤ (getTree 275).1.2.1 ∧ (getTree 546).1.1 ≤ (getTree 546).1.2.1 ∧
    (getTree 816).1.1 ≤ (getTree 816).1.2.1 ∧ (getTree 3).1.2.1 ≤ N_SEGS := by decide +kernel

theorem d3SubBounds1_ok :
    (getTree 1086).1.1 = (getTree 1088).1.1 ∧ (getTree 1088).1.2.1 = (getTree 1358).1.1 ∧
    (getTree 1358).1.2.1 = (getTree 1087).1.2.1 ∧ (getTree 1087).1.1 = (getTree 1088).1.1 ∧
    (getTree 1087).1.2.1 = (getTree 1628).1.1 ∧ (getTree 1628).1.1 = (getTree 1629).1.1 ∧
    (getTree 1629).1.2.1 = (getTree 1899).1.1 ∧ (getTree 1899).1.2.1 = (getTree 1628).1.2.1 ∧
    (getTree 1628).1.2.1 = (getTree 1086).1.2.1 ∧ (getTree 1088).1.1 ≤ (getTree 1088).1.2.1 ∧
    (getTree 1358).1.1 ≤ (getTree 1358).1.2.1 ∧ (getTree 1629).1.1 ≤ (getTree 1629).1.2.1 ∧
    (getTree 1899).1.1 ≤ (getTree 1899).1.2.1 ∧ (getTree 1086).1.2.1 ≤ N_SEGS := by decide +kernel

theorem d3SubBounds2_ok :
    (getTree 2171).1.1 = (getTree 2173).1.1 ∧ (getTree 2173).1.2.1 = (getTree 2443).1.1 ∧
    (getTree 2443).1.2.1 = (getTree 2172).1.2.1 ∧ (getTree 2172).1.1 = (getTree 2173).1.1 ∧
    (getTree 2172).1.2.1 = (getTree 2713).1.1 ∧ (getTree 2713).1.1 = (getTree 2714).1.1 ∧
    (getTree 2714).1.2.1 = (getTree 2984).1.1 ∧ (getTree 2984).1.2.1 = (getTree 2713).1.2.1 ∧
    (getTree 2713).1.2.1 = (getTree 2171).1.2.1 ∧ (getTree 2173).1.1 ≤ (getTree 2173).1.2.1 ∧
    (getTree 2443).1.1 ≤ (getTree 2443).1.2.1 ∧ (getTree 2714).1.1 ≤ (getTree 2714).1.2.1 ∧
    (getTree 2984).1.1 ≤ (getTree 2984).1.2.1 ∧ (getTree 2171).1.2.1 ≤ N_SEGS := by decide +kernel

theorem d3SubBounds3_ok :
    (getTree 3255).1.1 = (getTree 3257).1.1 ∧ (getTree 3257).1.2.1 = (getTree 3527).1.1 ∧
    (getTree 3527).1.2.1 = (getTree 3256).1.2.1 ∧ (getTree 3256).1.1 = (getTree 3257).1.1 ∧
    (getTree 3256).1.2.1 = (getTree 3797).1.1 ∧ (getTree 3797).1.1 = (getTree 3798).1.1 ∧
    (getTree 3798).1.2.1 = (getTree 4068).1.1 ∧ (getTree 4068).1.2.1 = (getTree 3797).1.2.1 ∧
    (getTree 3797).1.2.1 = (getTree 3255).1.2.1 ∧ (getTree 3257).1.1 ≤ (getTree 3257).1.2.1 ∧
    (getTree 3527).1.1 ≤ (getTree 3527).1.2.1 ∧ (getTree 3798).1.1 ≤ (getTree 3798).1.2.1 ∧
    (getTree 4068).1.1 ≤ (getTree 4068).1.2.1 ∧ (getTree 3255).1.2.1 ≤ N_SEGS := by decide +kernel

theorem d3SubBounds4_ok :
    (getTree 4341).1.1 = (getTree 4343).1.1 ∧ (getTree 4343).1.2.1 = (getTree 4613).1.1 ∧
    (getTree 4613).1.2.1 = (getTree 4342).1.2.1 ∧ (getTree 4342).1.1 = (getTree 4343).1.1 ∧
    (getTree 4342).1.2.1 = (getTree 4883).1.1 ∧ (getTree 4883).1.1 = (getTree 4884).1.1 ∧
    (getTree 4884).1.2.1 = (getTree 5154).1.1 ∧ (getTree 5154).1.2.1 = (getTree 4883).1.2.1 ∧
    (getTree 4883).1.2.1 = (getTree 4341).1.2.1 ∧ (getTree 4343).1.1 ≤ (getTree 4343).1.2.1 ∧
    (getTree 4613).1.1 ≤ (getTree 4613).1.2.1 ∧ (getTree 4884).1.1 ≤ (getTree 4884).1.2.1 ∧
    (getTree 5154).1.1 ≤ (getTree 5154).1.2.1 ∧ (getTree 4341).1.2.1 ≤ N_SEGS := by decide +kernel

theorem d3SubBounds5_ok :
    (getTree 5425).1.1 = (getTree 5427).1.1 ∧ (getTree 5427).1.2.1 = (getTree 5697).1.1 ∧
    (getTree 5697).1.2.1 = (getTree 5426).1.2.1 ∧ (getTree 5426).1.1 = (getTree 5427).1.1 ∧
    (getTree 5426).1.2.1 = (getTree 5967).1.1 ∧ (getTree 5967).1.1 = (getTree 5968).1.1 ∧
    (getTree 5968).1.2.1 = (getTree 6238).1.1 ∧ (getTree 6238).1.2.1 = (getTree 5967).1.2.1 ∧
    (getTree 5967).1.2.1 = (getTree 5425).1.2.1 ∧ (getTree 5427).1.1 ≤ (getTree 5427).1.2.1 ∧
    (getTree 5697).1.1 ≤ (getTree 5697).1.2.1 ∧ (getTree 5968).1.1 ≤ (getTree 5968).1.2.1 ∧
    (getTree 6238).1.1 ≤ (getTree 6238).1.2.1 ∧ (getTree 5425).1.2.1 ≤ N_SEGS := by decide +kernel

theorem d3SubBounds6_ok :
    (getTree 6510).1.1 = (getTree 6512).1.1 ∧ (getTree 6512).1.2.1 = (getTree 6782).1.1 ∧
    (getTree 6782).1.2.1 = (getTree 6511).1.2.1 ∧ (getTree 6511).1.1 = (getTree 6512).1.1 ∧
    (getTree 6511).1.2.1 = (getTree 7052).1.1 ∧ (getTree 7052).1.1 = (getTree 7053).1.1 ∧
    (getTree 7053).1.2.1 = (getTree 7323).1.1 ∧ (getTree 7323).1.2.1 = (getTree 7052).1.2.1 ∧
    (getTree 7052).1.2.1 = (getTree 6510).1.2.1 ∧ (getTree 6512).1.1 ≤ (getTree 6512).1.2.1 ∧
    (getTree 6782).1.1 ≤ (getTree 6782).1.2.1 ∧ (getTree 7053).1.1 ≤ (getTree 7053).1.2.1 ∧
    (getTree 7323).1.1 ≤ (getTree 7323).1.2.1 ∧ (getTree 6510).1.2.1 ≤ N_SEGS := by decide +kernel

theorem d3SubBounds7_ok :
    (getTree 7594).1.1 = (getTree 7596).1.1 ∧ (getTree 7596).1.2.1 = (getTree 7866).1.1 ∧
    (getTree 7866).1.2.1 = (getTree 7595).1.2.1 ∧ (getTree 7595).1.1 = (getTree 7596).1.1 ∧
    (getTree 7595).1.2.1 = (getTree 8136).1.1 ∧ (getTree 8136).1.1 = (getTree 8137).1.1 ∧
    (getTree 8137).1.2.1 = (getTree 8407).1.1 ∧ (getTree 8407).1.2.1 = (getTree 8136).1.2.1 ∧
    (getTree 8136).1.2.1 = (getTree 7594).1.2.1 ∧ (getTree 7596).1.1 ≤ (getTree 7596).1.2.1 ∧
    (getTree 7866).1.1 ≤ (getTree 7866).1.2.1 ∧ (getTree 8137).1.1 ≤ (getTree 8137).1.2.1 ∧
    (getTree 8407).1.1 ≤ (getTree 8407).1.2.1 ∧ (getTree 7594).1.2.1 ≤ N_SEGS := by decide +kernel

def totELo : Int :=
  energyBlock00Lo + energyBlock01Lo + energyBlock02Lo + energyBlock03Lo + energyBlock04Lo + energyBlock05Lo +
  energyBlock06Lo + energyBlock07Lo + energyBlock08Lo + energyBlock09Lo + energyBlock10Lo + energyBlock11Lo +
  energyBlock12Lo + energyBlock13Lo + energyBlock14Lo + energyBlock15Lo + energyBlock16Lo + energyBlock17Lo +
  energyBlock18Lo + energyBlock19Lo + energyBlock20Lo + energyBlock21Lo + energyBlock22Lo + energyBlock23Lo +
  energyBlock24Lo + energyBlock25Lo + energyBlock26Lo + energyBlock27Lo + energyBlock28Lo + energyBlock29Lo +
  energyBlock30Lo + energyBlock31Lo + energyBlock32Lo + energyBlock33Lo + energyBlock34Lo + energyBlock35Lo +
  energyBlock36Lo + energyBlock37Lo + energyBlock38Lo + energyBlock39Lo + energyBlock40Lo + energyBlock41Lo +
  energyBlock42Lo + energyBlock43Lo + energyBlock44Lo + energyBlock45Lo + energyBlock46Lo + energyBlock47Lo +
  energyBlock48Lo + energyBlock49Lo + energyBlock50Lo + energyBlock51Lo + energyBlock52Lo + energyBlock53Lo +
  energyBlock54Lo + energyBlock55Lo + energyBlock56Lo + energyBlock57Lo + energyBlock58Lo + energyBlock59Lo +
  energyBlock60Lo + energyBlock61Lo + energyBlock62Lo + energyBlock63Lo + energyBlock64Lo + energyBlock65Lo +
  energyBlock66Lo + energyBlock67Lo + energyBlock68Lo + energyBlock69Lo + energyBlock70Lo + energyBlock71Lo +
  energyBlock72Lo + energyBlock73Lo + energyBlock74Lo + energyBlock75Lo + energyBlock76Lo + energyBlock77Lo +
  energyBlock78Lo + energyBlock79Lo + energyBlock80Lo + energyBlock81Lo + energyBlock82Lo + energyBlock83Lo

theorem totELo_ge_req :
    ((E_LO_NUM * S_NUM * S : Nat) : Int) ≤ totELo * ((E_LO_DEN * MASS_DEN : Nat) : Int) := by
  decide +kernel

private theorem diag_le {idA : Nat} {loI : Int}
    (hok : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 64 idA; r.1 = true ∧ loI ≤ r.2.1) :
    (loI : ℝ) ≤ (S : ℝ) * blockEnergy eCert GCert (getTree idA).1.1 (getTree idA).1.2.1 (getTree idA).1.1 (getTree idA).1.2.1 := by
  have h1 := evalEnergyDiagFast_sound certDataValid certTreeValid 64 idA hok.1
  exact le_trans (by exact_mod_cast hok.2) h1.1

private theorem off_le {idA idB : Nat} {loI : Int}
    (hok : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 idA idB; r.1 = true ∧ loI ≤ r.2.1) :
    (loI : ℝ) ≤ (S : ℝ) * (2 * blockEnergy eCert GCert (getTree idA).1.1 (getTree idA).1.2.1 (getTree idB).1.1 (getTree idB).1.2.1) := by
  have h1 := evalEnergyOffdiagFast_sound certDataValid certTreeValid 64 idA idB hok.1
  exact le_trans (by exact_mod_cast hok.2) h1.1

private theorem diag_split4 {idP idL idR idLL idLR idRL idRR : Nat}
    {loLL loLR loOffL loRL loRR loOffR loOffLR : Int}
    (hB : (getTree idP).1.1 = (getTree idLL).1.1 ∧ (getTree idLL).1.2.1 = (getTree idLR).1.1 ∧
          (getTree idLR).1.2.1 = (getTree idL).1.2.1 ∧ (getTree idL).1.1 = (getTree idLL).1.1 ∧
          (getTree idL).1.2.1 = (getTree idR).1.1 ∧ (getTree idR).1.1 = (getTree idRL).1.1 ∧
          (getTree idRL).1.2.1 = (getTree idRR).1.1 ∧ (getTree idRR).1.2.1 = (getTree idR).1.2.1 ∧
          (getTree idR).1.2.1 = (getTree idP).1.2.1 ∧ (getTree idLL).1.1 ≤ (getTree idLL).1.2.1 ∧
          (getTree idLR).1.1 ≤ (getTree idLR).1.2.1 ∧ (getTree idRL).1.1 ≤ (getTree idRL).1.2.1 ∧
          (getTree idRR).1.1 ≤ (getTree idRR).1.2.1 ∧ (getTree idP).1.2.1 ≤ N_SEGS)
    (hLL : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 64 idLL; r.1 = true ∧ loLL ≤ r.2.1)
    (hLR : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 64 idLR; r.1 = true ∧ loLR ≤ r.2.1)
    (hOffL : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 idLL idLR; r.1 = true ∧ loOffL ≤ r.2.1)
    (hRL : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 64 idRL; r.1 = true ∧ loRL ≤ r.2.1)
    (hRR : let r := evalEnergyDiagFast getTree getKnot getHeight getSlope 64 idRR; r.1 = true ∧ loRR ≤ r.2.1)
    (hOffR : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 idRL idRR; r.1 = true ∧ loOffR ≤ r.2.1)
    (hOffLR : let r := evalEnergyOffdiagFast getTree getKnot getHeight getSlope 64 idL idR; r.1 = true ∧ loOffLR ≤ r.2.1) :
    ((loLL + loLR + loOffL + loRL + loRR + loOffR + loOffLR : Int) : ℝ) ≤
      (S : ℝ) * blockEnergy eCert GCert (getTree idP).1.1 (getTree idP).1.2.1 (getTree idP).1.1 (getTree idP).1.2.1 := by
  obtain ⟨hP1, hLL2, hLR2, hL1, hL2, hR1, hRL2, hRR2, hP2, hle1, hle2, hle3, hle4, hN⟩ := hB
  have he := certDataValid.1
  have s1 := blockEnergy_diag_split (G := GCert) he (lo := (getTree idP).1.1) (mid := (getTree idL).1.2.1) (hi := (getTree idP).1.2.1) (by omega) (by omega) hN
  have sL := blockEnergy_diag_split (G := GCert) he (lo := (getTree idL).1.1) (mid := (getTree idLL).1.2.1) (hi := (getTree idL).1.2.1) (by omega) (by omega) (by omega)
  have sR := blockEnergy_diag_split (G := GCert) he (lo := (getTree idR).1.1) (mid := (getTree idRL).1.2.1) (hi := (getTree idR).1.2.1) (by omega) (by omega) (by omega)
  have bLL := diag_le hLL; have bLR := diag_le hLR; have bOffL := off_le hOffL
  have bRL := diag_le hRL; have bRR := diag_le hRR; have bOffR := off_le hOffR
  have bOffLR := off_le hOffLR
  rw [← hL1] at bLL bOffL; rw [← hLL2, hLR2] at bLR bOffL
  rw [hL1, ← hP1] at sL bLL bOffL bOffLR
  rw [← hR1] at bRL bOffR; rw [← hRL2, hRR2] at bRR bOffR
  rw [← hL2] at sR bRL bOffR bOffLR
  rw [hP2] at sR bRR bOffR bOffLR
  rw [s1, sL, sR]; simp only [mul_add]; push_cast; linarith

private theorem blockEnergy_partition_8 {b0 b1 b2 b3 b4 b5 b6 b7 b8 : ℕ}
    (h01 : b0 ≤ b1) (h12 : b1 ≤ b2) (h23 : b2 ≤ b3) (h34 : b3 ≤ b4)
    (h45 : b4 ≤ b5) (h56 : b5 ≤ b6) (h67 : b6 ≤ b7) (h78 : b7 ≤ b8) (h8N : b8 ≤ N_SEGS) :
    blockEnergy eCert GCert b0 b8 b0 b8 =
      blockEnergy eCert GCert b0 b1 b0 b1 +
      2 * blockEnergy eCert GCert b0 b1 b1 b2 + 2 * blockEnergy eCert GCert b0 b1 b2 b3 +
      2 * blockEnergy eCert GCert b0 b1 b3 b4 + 2 * blockEnergy eCert GCert b0 b1 b4 b5 +
      2 * blockEnergy eCert GCert b0 b1 b5 b6 + 2 * blockEnergy eCert GCert b0 b1 b6 b7 +
      2 * blockEnergy eCert GCert b0 b1 b7 b8 +
      blockEnergy eCert GCert b1 b2 b1 b2 +
      2 * blockEnergy eCert GCert b1 b2 b2 b3 + 2 * blockEnergy eCert GCert b1 b2 b3 b4 +
      2 * blockEnergy eCert GCert b1 b2 b4 b5 + 2 * blockEnergy eCert GCert b1 b2 b5 b6 +
      2 * blockEnergy eCert GCert b1 b2 b6 b7 + 2 * blockEnergy eCert GCert b1 b2 b7 b8 +
      blockEnergy eCert GCert b2 b3 b2 b3 +
      2 * blockEnergy eCert GCert b2 b3 b3 b4 + 2 * blockEnergy eCert GCert b2 b3 b4 b5 +
      2 * blockEnergy eCert GCert b2 b3 b5 b6 + 2 * blockEnergy eCert GCert b2 b3 b6 b7 +
      2 * blockEnergy eCert GCert b2 b3 b7 b8 +
      blockEnergy eCert GCert b3 b4 b3 b4 +
      2 * blockEnergy eCert GCert b3 b4 b4 b5 + 2 * blockEnergy eCert GCert b3 b4 b5 b6 +
      2 * blockEnergy eCert GCert b3 b4 b6 b7 + 2 * blockEnergy eCert GCert b3 b4 b7 b8 +
      blockEnergy eCert GCert b4 b5 b4 b5 +
      2 * blockEnergy eCert GCert b4 b5 b5 b6 + 2 * blockEnergy eCert GCert b4 b5 b6 b7 +
      2 * blockEnergy eCert GCert b4 b5 b7 b8 +
      blockEnergy eCert GCert b5 b6 b5 b6 +
      2 * blockEnergy eCert GCert b5 b6 b6 b7 + 2 * blockEnergy eCert GCert b5 b6 b7 b8 +
      blockEnergy eCert GCert b6 b7 b6 b7 +
      2 * blockEnergy eCert GCert b6 b7 b7 b8 +
      blockEnergy eCert GCert b7 b8 b7 b8 := by
  have he := certDataValid.1
  have splitR : ∀ {loA hiA a b c : ℕ}, a ≤ b → b ≤ c →
      blockEnergy eCert GCert loA hiA a c =
        blockEnergy eCert GCert loA hiA a b + blockEnergy eCert GCert loA hiA b c :=
    fun h1 h2 => blockEnergy_split_right h1 h2
  rw [blockEnergy_diag_split he h01 (by omega) h8N,
      blockEnergy_diag_split he h12 (by omega) h8N,
      blockEnergy_diag_split he h23 (by omega) h8N,
      blockEnergy_diag_split he h34 (by omega) h8N,
      blockEnergy_diag_split he h45 (by omega) h8N,
      blockEnergy_diag_split he h56 (by omega) h8N,
      blockEnergy_diag_split he h67 h78 h8N]
  rw [splitR (loA := b0) (hiA := b1) (a := b1) (b := b2) (c := b8) h12 (by omega),
      splitR (loA := b0) (hiA := b1) (a := b2) (b := b3) (c := b8) h23 (by omega),
      splitR (loA := b0) (hiA := b1) (a := b3) (b := b4) (c := b8) h34 (by omega),
      splitR (loA := b0) (hiA := b1) (a := b4) (b := b5) (c := b8) h45 (by omega),
      splitR (loA := b0) (hiA := b1) (a := b5) (b := b6) (c := b8) h56 (by omega),
      splitR (loA := b0) (hiA := b1) (a := b6) (b := b7) (c := b8) h67 h78,
      splitR (loA := b1) (hiA := b2) (a := b2) (b := b3) (c := b8) h23 (by omega),
      splitR (loA := b1) (hiA := b2) (a := b3) (b := b4) (c := b8) h34 (by omega),
      splitR (loA := b1) (hiA := b2) (a := b4) (b := b5) (c := b8) h45 (by omega),
      splitR (loA := b1) (hiA := b2) (a := b5) (b := b6) (c := b8) h56 (by omega),
      splitR (loA := b1) (hiA := b2) (a := b6) (b := b7) (c := b8) h67 h78,
      splitR (loA := b2) (hiA := b3) (a := b3) (b := b4) (c := b8) h34 (by omega),
      splitR (loA := b2) (hiA := b3) (a := b4) (b := b5) (c := b8) h45 (by omega),
      splitR (loA := b2) (hiA := b3) (a := b5) (b := b6) (c := b8) h56 (by omega),
      splitR (loA := b2) (hiA := b3) (a := b6) (b := b7) (c := b8) h67 h78,
      splitR (loA := b3) (hiA := b4) (a := b4) (b := b5) (c := b8) h45 (by omega),
      splitR (loA := b3) (hiA := b4) (a := b5) (b := b6) (c := b8) h56 (by omega),
      splitR (loA := b3) (hiA := b4) (a := b6) (b := b7) (c := b8) h67 h78,
      splitR (loA := b4) (hiA := b5) (a := b5) (b := b6) (c := b8) h56 (by omega),
      splitR (loA := b4) (hiA := b5) (a := b6) (b := b7) (c := b8) h67 h78,
      splitR (loA := b5) (hiA := b6) (a := b6) (b := b7) (c := b8) h67 h78]
  ring

theorem cert_energy_lower_bound : eLoCert ≤ sCert * AuxCommon.logEnergy nuCert := by
  obtain ⟨hb0, h01e, h12e, h23e, h34e, h45e, h56e, h67e, hb8,
          h01, h12, h23, h34, h45, h56, h67, h78⟩ := d3Nodes_bounds_ok
  have hpart := blockEnergy_partition_8
    (b0 := (getTree 3).1.1) (b1 := (getTree 1086).1.1) (b2 := (getTree 2171).1.1)
    (b3 := (getTree 3255).1.1) (b4 := (getTree 4341).1.1) (b5 := (getTree 5425).1.1)
    (b6 := (getTree 6510).1.1) (b7 := (getTree 7594).1.1) (b8 := (getTree 7594).1.2.1)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h78 (by omega)
  rw [hb0, hb8] at hpart
  have hD0 := diag_split4 (idP := 3) (idL := 4) (idR := 545) (idLL := 5) (idLR := 275) (idRL := 546) (idRR := 816)
    d3SubBounds0_ok energyBlock00_ok energyBlock01_ok energyBlock02_ok
    energyBlock03_ok energyBlock04_ok energyBlock05_ok energyBlock06_ok
  have hD1 := diag_split4 (idP := 1086) (idL := 1087) (idR := 1628) (idLL := 1088) (idLR := 1358) (idRL := 1629) (idRR := 1899)
    d3SubBounds1_ok energyBlock14_ok energyBlock15_ok energyBlock16_ok
    energyBlock17_ok energyBlock18_ok energyBlock19_ok energyBlock20_ok
  have hD2 := diag_split4 (idP := 2171) (idL := 2172) (idR := 2713) (idLL := 2173) (idLR := 2443) (idRL := 2714) (idRR := 2984)
    d3SubBounds2_ok energyBlock27_ok energyBlock28_ok energyBlock29_ok
    energyBlock30_ok energyBlock31_ok energyBlock32_ok energyBlock33_ok
  have hD3 := diag_split4 (idP := 3255) (idL := 3256) (idR := 3797) (idLL := 3257) (idLR := 3527) (idRL := 3798) (idRR := 4068)
    d3SubBounds3_ok energyBlock39_ok energyBlock40_ok energyBlock41_ok
    energyBlock42_ok energyBlock43_ok energyBlock44_ok energyBlock45_ok
  have hD4 := diag_split4 (idP := 4341) (idL := 4342) (idR := 4883) (idLL := 4343) (idLR := 4613) (idRL := 4884) (idRR := 5154)
    d3SubBounds4_ok energyBlock50_ok energyBlock51_ok energyBlock52_ok
    energyBlock53_ok energyBlock54_ok energyBlock55_ok energyBlock56_ok
  have hD5 := diag_split4 (idP := 5425) (idL := 5426) (idR := 5967) (idLL := 5427) (idLR := 5697) (idRL := 5968) (idRR := 6238)
    d3SubBounds5_ok energyBlock60_ok energyBlock61_ok energyBlock62_ok
    energyBlock63_ok energyBlock64_ok energyBlock65_ok energyBlock66_ok
  have hD6 := diag_split4 (idP := 6510) (idL := 6511) (idR := 7052) (idLL := 6512) (idLR := 6782) (idRL := 7053) (idRR := 7323)
    d3SubBounds6_ok energyBlock69_ok energyBlock70_ok energyBlock71_ok
    energyBlock72_ok energyBlock73_ok energyBlock74_ok energyBlock75_ok
  have hD7 := diag_split4 (idP := 7594) (idL := 7595) (idR := 8136) (idLL := 7596) (idLR := 7866) (idRL := 8137) (idRR := 8407)
    d3SubBounds7_ok energyBlock77_ok energyBlock78_ok energyBlock79_ok
    energyBlock80_ok energyBlock81_ok energyBlock82_ok energyBlock83_ok
  have hO01 := off_le energyBlock07_ok
  have hO02 := off_le energyBlock08_ok
  have hO03 := off_le energyBlock09_ok
  have hO04 := off_le energyBlock10_ok
  have hO05 := off_le energyBlock11_ok
  have hO06 := off_le energyBlock12_ok
  have hO07 := off_le energyBlock13_ok
  have hO12 := off_le energyBlock21_ok
  have hO13 := off_le energyBlock22_ok
  have hO14 := off_le energyBlock23_ok
  have hO15 := off_le energyBlock24_ok
  have hO16 := off_le energyBlock25_ok
  have hO17 := off_le energyBlock26_ok
  have hO23 := off_le energyBlock34_ok
  have hO24 := off_le energyBlock35_ok
  have hO25 := off_le energyBlock36_ok
  have hO26 := off_le energyBlock37_ok
  have hO27 := off_le energyBlock38_ok
  have hO34 := off_le energyBlock46_ok
  have hO35 := off_le energyBlock47_ok
  have hO36 := off_le energyBlock48_ok
  have hO37 := off_le energyBlock49_ok
  have hO45 := off_le energyBlock57_ok
  have hO46 := off_le energyBlock58_ok
  have hO47 := off_le energyBlock59_ok
  have hO56 := off_le energyBlock67_ok
  have hO57 := off_le energyBlock68_ok
  have hO67 := off_le energyBlock76_ok
  rw [hb0] at hD0 hO01 hO02 hO03 hO04 hO05 hO06 hO07
  rw [hb8] at hD7 hO07 hO17 hO27 hO37 hO47 hO57 hO67
  rw [h01e] at hD0 hO01 hO02 hO03 hO04 hO05 hO06 hO07
  rw [h12e] at hD1 hO12 hO13 hO14 hO15 hO16 hO17 hO01
  rw [h23e] at hD2 hO23 hO24 hO25 hO26 hO27 hO02 hO12
  rw [h34e] at hD3 hO34 hO35 hO36 hO37 hO03 hO13 hO23
  rw [h45e] at hD4 hO45 hO46 hO47 hO04 hO14 hO24 hO34
  rw [h56e] at hD5 hO56 hO57 hO05 hO15 hO25 hO35 hO45
  rw [h67e] at hD6 hO67 hO06 hO16 hO26 hO36 hO46 hO56
  have htot : (totELo : ℝ) ≤ (S : ℝ) * blockEnergy eCert GCert 0 N_SEGS 0 N_SEGS := by
    rw [hpart]; unfold totELo; simp only [mul_add]; push_cast at hD0 hD1 hD2 hD3 hD4 hD5 hD6 hD7 ⊢; linarith
  have hlogE : AuxCommon.logEnergy nuCert =
      (1 / sCert ^ 2) * blockEnergy eCert GCert 0 N_SEGS 0 N_SEGS := by
    unfold nuCert
    rw [Trace86.logEnergy_nuPw certDataValid.2.1 sCert_pos, ← totalEnergy_eq_blockEnergy certDataValid.1]
    congr 1; refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only; rw [← integral_mul_const]
  have hreqR : ((E_LO_NUM * S_NUM * S : Nat) : ℝ) ≤ (totELo : ℝ) * ((E_LO_DEN * MASS_DEN : Nat) : ℝ) := by
    exact_mod_cast totELo_ge_req
  rw [hlogE]
  unfold eLoCert sCert
  have hED : (0 : ℝ) < (E_LO_DEN : ℝ) := by unfold E_LO_DEN; positivity
  have hMD := MASS_DEN_pos
  have hSN : (0 : ℝ) < (S_NUM : ℝ) := by unfold S_NUM; positivity
  have hmul : (E_LO_NUM : ℝ) / (E_LO_DEN : ℝ) * ((S_NUM : ℝ) / (MASS_DEN : ℝ)) * (S : ℝ) ≤ (totELo : ℝ) := by
    have hdenPos : (0 : ℝ) < (E_LO_DEN : ℝ) * (MASS_DEN : ℝ) := mul_pos hED hMD
    rw [show (E_LO_NUM : ℝ) / E_LO_DEN * ((S_NUM : ℝ) / MASS_DEN) * (S : ℝ) =
        ((E_LO_NUM : ℝ) * (S_NUM : ℝ) * (S : ℝ)) / ((E_LO_DEN : ℝ) * (MASS_DEN : ℝ)) by ring,
        div_le_iff₀ hdenPos]
    push_cast at hreqR; linarith
  have hsPos : (0 : ℝ) < (S_NUM : ℝ) / (MASS_DEN : ℝ) := div_pos hSN hMD
  have hblk : (E_LO_NUM : ℝ) / (E_LO_DEN : ℝ) * ((S_NUM : ℝ) / (MASS_DEN : ℝ)) ≤
      blockEnergy eCert GCert 0 N_SEGS 0 N_SEGS := by
    exact le_of_mul_le_mul_right (by linarith [hmul, htot]) Sr_pos
  have hrhs : ((S_NUM : ℝ) / (MASS_DEN : ℝ)) * (1 / ((S_NUM : ℝ) / (MASS_DEN : ℝ)) ^ 2 * blockEnergy eCert GCert 0 N_SEGS 0 N_SEGS) =
      blockEnergy eCert GCert 0 N_SEGS 0 N_SEGS / ((S_NUM : ℝ) / (MASS_DEN : ℝ)) := by
    field_simp [hsPos.ne']
  rw [hrhs, le_div_iff₀ hsPos]
  exact hblk

end Trace86.Cert

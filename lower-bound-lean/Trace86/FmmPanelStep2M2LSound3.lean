module

public import Trace86.FmmPanelStep2M2LSound
import Trace86.FmmPanelDeg4Sound2

@[expose] public section

open MeasureTheory Set Real AuxCore

namespace Trace86.Fmm

def m2lK8 : List Int := [-5040, 720, -120, 24, -6, 2, -1, 1]
def m2lK8Nat : List Nat := [3152, 8912, 8072, 8216, 8186, 8194, 8191, 8193]
def m2lPB8Nat : List Nat := [3152, 12064, 20136, 28352, 36538, 44732, 52923, 61116]
def f8List : List Nat := [40320, 40320, 20160, 6720, 1680, 336, 56, 8, 1]
def m2lDens8 : List Nat := [1625702400, 203212800, 29030400, 4838400, 967680, 241920, 80640, 40320]

def cBiasList8 : List Nat :=
  [6699309098755975999435187583812936663040,
   5742264941790836570944446500411088568320,
   5901772301285026475692903347644729917440,
   5869870829386188494743211978198001647616,
   5877846197360897989980634820559683715072,
   5875187741369328158234827206439123025920,
   5876516969365113074107731013499403370496,
   5875187741369328158234827206439123025920]

def dHalfList8 : List Nat :=
  [1030411311576236542881876996533728051200,
   128801413947029567860234624566716006400,
   18400201992432795408604946366673715200,
   3066700332072132568100824394445619200,
   613340066414426513620164878889123840,
   153335016603606628405041219722280960,
   51111672201202209468347073240760320,
   25555836100601104734173536620380160]

def MAMB_M2L8 : Nat := MA_M2L8 * MB_M2L8

theorem step2_k8_consts_ok :
    S = 2 * S_HALF ∧ 0 < S_HALF ∧
    5875187741369328158234827206439123025920 = 4420 * MA_M2L8 ∧
    packBase B_M2L8 m2lK8Nat = m2lPacked8 ∧
    0 < B_M2L8 ∧ 8 * ((2 * MA_M2L8) * (2 * MB_M2L8)) < B_M2L8 ∧
    MAMB_M2L8 = MA_M2L8 * MB_M2L8 ∧ m2lK8Nat.length = 8 ∧
    (List.range 8).all (fun u =>
      decide (m2lK8Nat.getD u 0 ≤ 2 * MB_M2L8) &&
      ((m2lK8Nat.getD u 0 : ℤ) - (MB_M2L8 : ℤ) == m2lK8.getD u 0)) = true ∧
    (List.range 8).all (fun m =>
      (m2lPB8Nat.getD m 0 == (List.range (m + 1)).foldl (fun a u => a + m2lK8Nat.getD u 0) 0) &&
      (cBiasList8.getD m 0 + MA_M2L8 * m2lPB8Nat.getD m 0 == (m + 1) * MAMB_M2L8) &&
      (dHalfList8.getD m 0 == S_HALF * m2lDens8.getD m 0) &&
      decide (0 < m2lDens8.getD m 0) &&
      (List.range (m + 1)).all (fun t =>
        let j := 8 - m; let k := j + t
        (f8List.getD t 0 : ℤ) * m2lK8.getD (m - t) 0 ==
          (-1 : ℤ) ^ (k - 1) * ((Nat.choose k j * (m2lDens8.getD m 0 / k) : ℕ) : ℤ) &&
        (k * (m2lDens8.getD m 0 / k) == m2lDens8.getD m 0))) = true := by
  decide +kernel

theorem step2_k8_err_sums_ok :
    (∑ j ∈ Finset.Ico 1 9, ∑ k ∈ Finset.Ico j 9, ((Nat.choose k j : ℕ) : ℝ) / (k : ℝ)) ≤ 76 ∧
    (∑ j ∈ Finset.Ico 1 9, ((2 * j - 1 : ℕ) : ℝ) * ∑ k ∈ Finset.Ico j 9, ((Nat.choose k j : ℕ) : ℝ) / (k : ℝ)) ≤ 435 := by
  have h1 : (∑ j ∈ Finset.Ico 1 9, ∑ k ∈ Finset.Ico j 9, Nat.choose k j * (840 / k)) ≤ 76 * 840 := by decide
  have h2 : (∑ j ∈ Finset.Ico 1 9, (2 * j - 1) * ∑ k ∈ Finset.Ico j 9, Nat.choose k j * (840 / k)) ≤ 435 * 840 := by decide
  have hd : ∀ k ∈ Finset.Ico 1 9, ((840 / k : ℕ) : ℝ) = (840 : ℝ) / (k : ℝ) := fun k hk => by
    have hk' := Finset.mem_Ico.mp hk
    have hk1 : 1 ≤ k := hk'.1; have hk2 : k < 9 := hk'.2
    have hdiv : k * (840 / k) = 840 := by interval_cases k <;> decide
    have hkPos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    rw [eq_div_iff hkPos.ne', mul_comm]; exact_mod_cast hdiv
  refine ⟨?_, ?_⟩
  · have h1R : (∑ j ∈ Finset.Ico 1 9, ∑ k ∈ Finset.Ico j 9, ((Nat.choose k j : ℕ) : ℝ) * ((840 / k : ℕ) : ℝ)) ≤ 76 * 840 := by
      exact_mod_cast h1
    have hrew : ∑ j ∈ Finset.Ico 1 9, ∑ k ∈ Finset.Ico j 9, ((Nat.choose k j : ℕ) : ℝ) * ((840 / k : ℕ) : ℝ) =
        840 * ∑ j ∈ Finset.Ico 1 9, ∑ k ∈ Finset.Ico j 9, ((Nat.choose k j : ℕ) : ℝ) / (k : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk => ?_
      have hj' := Finset.mem_Ico.mp hj; have hk' := Finset.mem_Ico.mp hk
      rw [hd k (Finset.mem_Ico.mpr ⟨by omega, hk'.2⟩)]; ring
    rw [hrew] at h1R; linarith
  · have h2R : (∑ j ∈ Finset.Ico 1 9, ((2 * j - 1 : ℕ) : ℝ) * ∑ k ∈ Finset.Ico j 9, ((Nat.choose k j : ℕ) : ℝ) * ((840 / k : ℕ) : ℝ)) ≤ 435 * 840 := by
      exact_mod_cast h2
    have hrew : ∑ j ∈ Finset.Ico 1 9, ((2 * j - 1 : ℕ) : ℝ) * ∑ k ∈ Finset.Ico j 9, ((Nat.choose k j : ℕ) : ℝ) * ((840 / k : ℕ) : ℝ) =
        840 * ∑ j ∈ Finset.Ico 1 9, ((2 * j - 1 : ℕ) : ℝ) * ∑ k ∈ Finset.Ico j 9, ((Nat.choose k j : ℕ) : ℝ) / (k : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj => ?_
      rw [← mul_assoc, mul_comm (840 : ℝ), mul_assoc]; congr 1
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk => ?_
      have hj' := Finset.mem_Ico.mp hj; have hk' := Finset.mem_Ico.mp hk
      rw [hd k (Finset.mem_Ico.mpr ⟨by omega, hk'.2⟩)]; ring
    rw [hrew] at h2R; linarith

private lemma packBase_horner8 (B q0 q1 q2 q3 q4 q5 q6 q7 : ℕ) :
    Nat.add q0 (Nat.mul B (Nat.add q1 (Nat.mul B (Nat.add q2 (Nat.mul B
      (Nat.add q3 (Nat.mul B (Nat.add q4 (Nat.mul B (Nat.add q5 (Nat.mul B
      (Nat.add q6 (Nat.mul B q7))))))))))))) =
    packBase B [q0, q1, q2, q3, q4, q5, q6, q7] := by
  simp only [packBase, nat_add_eq, nat_mul_eq, mul_zero, add_zero]

private lemma biasScaled0Int8_spec {f : ℕ} {lo : Int}
    (hbad : (biasScaled0Int8 f lo).1 = 0) :
    (biasScaled0Int8 f lo).2 ≤ 2 * MA_M2L8 ∧
    (((biasScaled0Int8 f lo).2 : ℤ) - (MA_M2L8 : ℤ) : ℝ) = (f : ℝ) * (lo : ℝ) := by
  unfold biasScaled0Int8 at hbad ⊢
  cases lo with
  | ofNat n =>
    dsimp only at hbad ⊢
    have hle : f * n ≤ MA_M2L8 := by change f * n - MA_M2L8 = 0 at hbad; omega
    refine ⟨by change MA_M2L8 + f * n ≤ 2 * MA_M2L8; omega, ?_⟩
    change (((MA_M2L8 + f * n : ℕ) : ℤ) - (MA_M2L8 : ℤ) : ℝ) = (f : ℝ) * (n : ℝ)
    push_cast; ring
  | negSucc n =>
    dsimp only at hbad ⊢
    have hle : f * (n + 1) ≤ MA_M2L8 := by change f * (n + 1) - MA_M2L8 = 0 at hbad; omega
    refine ⟨by change MA_M2L8 - f * (n + 1) ≤ 2 * MA_M2L8; omega, ?_⟩
    rw [Int.cast_negSucc, Nat.cast_add, Nat.cast_one]
    change (((MA_M2L8 - f * (n + 1) : ℕ) : ℤ) - (MA_M2L8 : ℤ) : ℝ) = (f : ℝ) * -((n : ℝ) + 1)
    rw [Int.natCast_sub hle]; push_cast; ring

private lemma biasScaled1Int8_spec {f bPow : ℕ} {neg : Bool} {lo : Int}
    (hbad : (biasScaled1Int8 f bPow neg lo).1 = 0) :
    (biasScaled1Int8 f bPow neg lo).2 ≤ 2 * MA_M2L8 ∧
    |(if neg then (-1 : ℝ) else 1) * ((f : ℝ) * ((bPow : ℝ) / S) * (lo : ℝ)) -
      (((biasScaled1Int8 f bPow neg lo).2 : ℤ) - (MA_M2L8 : ℤ) : ℝ)| ≤ 1 := by
  unfold biasScaled1Int8 at hbad ⊢
  have hdiv : ∀ m : ℕ, |((m : ℝ) / S) - ((Nat.div m S : ℕ) : ℝ)| ≤ 1 := fun m => by
    have hdm := Nat.div_add_mod m S; have hlt := Nat.mod_lt m S_pos
    have hR : (m : ℝ) = (S : ℝ) * ((m / S : ℕ) : ℝ) + ((m % S : ℕ) : ℝ) := by exact_mod_cast hdm.symm
    have hltR : ((m % S : ℕ) : ℝ) ≤ (S : ℝ) := by exact_mod_cast hlt.le
    have hdiff : (m : ℝ) / S - ((m / S : ℕ) : ℝ) = ((m % S : ℕ) : ℝ) / S := by rw [hR]; field_simp [Sr_pos.ne']; ring
    change |(m : ℝ) / S - ((m / S : ℕ) : ℝ)| ≤ 1
    rw [hdiff, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) Sr_pos.le), div_le_one Sr_pos]; exact hltR
  cases lo with
  | ofNat n =>
    dsimp only at hbad ⊢
    set mag := Nat.div (Nat.mul (Nat.mul f bPow) n) S
    have hmag_err := hdiv (Nat.mul (Nat.mul f bPow) n)
    have hmag_eq : ((Nat.mul (Nat.mul f bPow) n : ℕ) : ℝ) / S = (f : ℝ) * ((bPow : ℝ) / S) * (n : ℝ) := by
      change ((f * bPow * n : ℕ) : ℝ) / S = _; push_cast; ring
    rw [hmag_eq] at hmag_err
    cases neg with
    | false =>
      dsimp only at hbad ⊢
      have hle : mag ≤ MA_M2L8 := by change mag - MA_M2L8 = 0 at hbad; omega
      refine ⟨by change MA_M2L8 + mag ≤ 2 * MA_M2L8; omega, ?_⟩
      change |(1 : ℝ) * ((f : ℝ) * ((bPow : ℝ) / S) * (n : ℝ)) - (((MA_M2L8 + mag : ℕ) : ℤ) - (MA_M2L8 : ℤ) : ℝ)| ≤ 1
      push_cast; simpa only [one_mul, add_sub_cancel_left] using hmag_err
    | true =>
      dsimp only at hbad ⊢
      have hle : mag ≤ MA_M2L8 := by change mag - MA_M2L8 = 0 at hbad; omega
      refine ⟨by change MA_M2L8 - mag ≤ 2 * MA_M2L8; omega, ?_⟩
      change |(-1 : ℝ) * ((f : ℝ) * ((bPow : ℝ) / S) * (n : ℝ)) - (((MA_M2L8 - mag : ℕ) : ℤ) - (MA_M2L8 : ℤ) : ℝ)| ≤ 1
      rw [Int.natCast_sub hle]; push_cast
      rw [show (-1 : ℝ) * ((f : ℝ) * ((bPow : ℝ) / S) * (n : ℝ)) - ((MA_M2L8 : ℝ) - (mag : ℝ) - (MA_M2L8 : ℝ)) =
        -(((f : ℝ) * ((bPow : ℝ) / S) * (n : ℝ)) - (mag : ℝ)) by ring, abs_neg]
      exact hmag_err
  | negSucc n =>
    dsimp only at hbad ⊢
    set mag := Nat.div (Nat.mul (Nat.mul f bPow) (Nat.add n 1)) S
    have hmag_err := hdiv (Nat.mul (Nat.mul f bPow) (Nat.add n 1))
    have hmag_eq : ((Nat.mul (Nat.mul f bPow) (Nat.add n 1) : ℕ) : ℝ) / S = (f : ℝ) * ((bPow : ℝ) / S) * ((n : ℝ) + 1) := by
      change ((f * bPow * (n + 1) : ℕ) : ℝ) / S = _; push_cast; ring
    rw [hmag_eq] at hmag_err
    cases neg with
    | false =>
      dsimp only at hbad ⊢
      have hle : mag ≤ MA_M2L8 := by change mag - MA_M2L8 = 0 at hbad; omega
      refine ⟨by change MA_M2L8 - mag ≤ 2 * MA_M2L8; omega, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_negSucc, Nat.cast_add, Nat.cast_one]
      change |(1 : ℝ) * ((f : ℝ) * ((bPow : ℝ) / S) * (-((n : ℝ) + 1))) - (((MA_M2L8 - mag : ℕ) : ℤ) - (MA_M2L8 : ℤ) : ℝ)| ≤ 1
      rw [Int.natCast_sub hle]; push_cast
      rw [show (1 : ℝ) * ((f : ℝ) * ((bPow : ℝ) / S) * (-((n : ℝ) + 1))) - ((MA_M2L8 : ℝ) - (mag : ℝ) - (MA_M2L8 : ℝ)) =
        -(((f : ℝ) * ((bPow : ℝ) / S) * ((n : ℝ) + 1)) - (mag : ℝ)) by ring, abs_neg]
      exact hmag_err
    | true =>
      dsimp only at hbad ⊢
      have hle : mag ≤ MA_M2L8 := by change mag - MA_M2L8 = 0 at hbad; omega
      refine ⟨by change MA_M2L8 + mag ≤ 2 * MA_M2L8; omega, ?_⟩
      simp only [↓reduceIte, Int.cast_negSucc, Nat.cast_add, Nat.cast_one]
      change |(-1 : ℝ) * ((f : ℝ) * ((bPow : ℝ) / S) * (-((n : ℝ) + 1))) - (((MA_M2L8 + mag : ℕ) : ℤ) - (MA_M2L8 : ℤ) : ℝ)| ≤ 1
      push_cast
      rw [show (-1 : ℝ) * ((f : ℝ) * ((bPow : ℝ) / S) * (-((n : ℝ) + 1))) - ((MA_M2L8 : ℝ) + (mag : ℝ) - (MA_M2L8 : ℝ)) =
        ((f : ℝ) * ((bPow : ℝ) / S) * ((n : ℝ) + 1)) - (mag : ℝ) by ring]
      exact hmag_err

theorem m2lStep1Int8_spec {limb sA cBias aPow den : ℕ} {negTerm : Bool} (hden : 0 < den) :
    |(if negTerm then (-1 : ℝ) else 1) * ((aPow : ℝ) * (((limb : ℝ) + (cBias : ℝ)) - (MB_M2L8 : ℝ) * (sA : ℝ)) / (den : ℝ)) -
      (m2lStep1Int8 limb sA cBias aPow den negTerm : ℝ)| ≤ 1 := by
  have hdenR : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
  have hnegC : ∀ m : ℕ, ((Int.negOfNat m : ℤ) : ℝ) = -(m : ℝ) := fun m => by cases m <;> simp [Int.negOfNat]
  have hdiv : ∀ m : ℕ, |(m : ℝ) / (den : ℝ) - ((Nat.div m den : ℕ) : ℝ)| ≤ 1 := fun m => by
    have hdm := Nat.div_add_mod m den; have hlt := Nat.mod_lt m hden
    have hR : (m : ℝ) = (den : ℝ) * ((m / den : ℕ) : ℝ) + ((m % den : ℕ) : ℝ) := by exact_mod_cast hdm.symm
    have hdiff : (m : ℝ) / (den : ℝ) - ((m / den : ℕ) : ℝ) = ((m % den : ℕ) : ℝ) / (den : ℝ) := by
      rw [hR]; field_simp [hdenR.ne']; ring
    change |(m : ℝ) / (den : ℝ) - ((m / den : ℕ) : ℝ)| ≤ 1
    rw [hdiff, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hdenR.le), div_le_one hdenR]; exact_mod_cast hlt.le
  unfold m2lStep1Int8; dsimp only
  set pos := Nat.add limb cBias; set neg := Nat.mul MB_M2L8 sA
  have hposR : (pos : ℝ) = (limb : ℝ) + (cBias : ℝ) := by change ((limb + cBias : ℕ) : ℝ) = _; push_cast; rfl
  have hnegR : (neg : ℝ) = (MB_M2L8 : ℝ) * (sA : ℝ) := by change ((MB_M2L8 * sA : ℕ) : ℝ) = _; push_cast; rfl
  rw [← hposR, ← hnegR]
  cases hle : Nat.ble neg pos with
  | true =>
    have hleN : neg ≤ pos := Nat.le_of_ble_eq_true hle
    have hsubR : ((Nat.sub pos neg : ℕ) : ℝ) = (pos : ℝ) - (neg : ℝ) := by
      change ((pos - neg : ℕ) : ℝ) = _; exact Nat.cast_sub hleN
    have hd := hdiv (Nat.mul aPow (Nat.sub pos neg))
    have hnum : ((Nat.mul aPow (Nat.sub pos neg) : ℕ) : ℝ) = (aPow : ℝ) * ((pos : ℝ) - (neg : ℝ)) := by
      change ((aPow * Nat.sub pos neg : ℕ) : ℝ) = _; rw [Nat.cast_mul, hsubR]
    rw [hnum] at hd
    cases negTerm with
    | false => simpa only [Bool.false_eq_true, ↓reduceIte, one_mul, Int.ofNat_eq_natCast, Int.cast_natCast] using hd
    | true =>
      simp only [↓reduceIte]; rw [hnegC]
      rw [show (-1 : ℝ) * ((aPow : ℝ) * ((pos : ℝ) - (neg : ℝ)) / (den : ℝ)) - -((Nat.div (Nat.mul aPow (Nat.sub pos neg)) den : ℕ) : ℝ) =
        -((aPow : ℝ) * ((pos : ℝ) - (neg : ℝ)) / (den : ℝ) - ((Nat.div (Nat.mul aPow (Nat.sub pos neg)) den : ℕ) : ℝ)) by ring, abs_neg]
      exact hd
  | false =>
    have hltN : pos < neg := by
      by_contra hc; have ht := Nat.ble_eq.mpr (show neg ≤ pos by omega); rw [ht] at hle; cases hle
    have hsubR : ((Nat.sub neg pos : ℕ) : ℝ) = (neg : ℝ) - (pos : ℝ) := by
      change ((neg - pos : ℕ) : ℝ) = _; exact Nat.cast_sub hltN.le
    have hd := hdiv (Nat.mul aPow (Nat.sub neg pos))
    have hnum : ((Nat.mul aPow (Nat.sub neg pos) : ℕ) : ℝ) = (aPow : ℝ) * ((neg : ℝ) - (pos : ℝ)) := by
      change ((aPow * Nat.sub neg pos : ℕ) : ℝ) = _; rw [Nat.cast_mul, hsubR]
    rw [hnum] at hd
    cases negTerm with
    | true =>
      simp only [↓reduceIte, Int.ofNat_eq_natCast, Int.cast_natCast]
      rw [show (-1 : ℝ) * ((aPow : ℝ) * ((pos : ℝ) - (neg : ℝ)) / (den : ℝ)) = (aPow : ℝ) * ((neg : ℝ) - (pos : ℝ)) / (den : ℝ) by ring]
      exact hd
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]; rw [hnegC]
      rw [show (1 : ℝ) * ((aPow : ℝ) * ((pos : ℝ) - (neg : ℝ)) / (den : ℝ)) - -((Nat.div (Nat.mul aPow (Nat.sub neg pos)) den : ℕ) : ℝ) =
        -((aPow : ℝ) * ((neg : ℝ) - (pos : ℝ)) / (den : ℝ) - ((Nat.div (Nat.mul aPow (Nat.sub neg pos)) den : ℕ) : ℝ)) by ring, abs_neg]
      exact hd

private lemma moment_approx_err8 {k fk bPow wBN : ℕ} {β M : ℝ} {negB : Bool} {lo hi : Int}
    (hk : k ≤ 8) (hfk : 1 ≤ fk) (hM : InIv M (lo, hi)) (hMabs : |M| ≤ (wBN : ℝ) / S)
    (hβ0 : 0 ≤ |β|) (hβ1 : |β| ≤ 1)
    (hbSign : β = (if negB then -1 else 1) * |β|)
    (hbLo : (bPow : ℝ) / S ≤ |β| ^ k)
    (hbHi : |β| ^ k - (bPow : ℝ) / S ≤ ((2 * k : ℕ) : ℝ) / (S : ℝ))
    {q : ℕ} (hq : |(if (k % 2 == 1 && negB) then (-1 : ℝ) else 1) * ((fk : ℝ) * ((bPow : ℝ) / S) * (lo : ℝ)) - ((q : ℤ) - (MA_M2L8 : ℤ) : ℝ)| ≤ 1)
    {sumW : Int} (hsw : (hi : ℝ) - (lo : ℝ) ≤ (sumW : ℝ)) :
    let wBNc := Nat.div (Nat.add wBN Sm1) S
    let eM : ℝ := (sumW : ℝ) + 16 * (wBNc : ℝ) + 1
    |(S : ℝ) * ((fk : ℝ) * (β ^ k * M)) - ((q : ℤ) - (MA_M2L8 : ℤ) : ℝ)| ≤ (fk : ℝ) * eM := by
  intro wBNc eM
  have hS_pos := Sr_pos
  have hwBN_le : (wBN : ℝ) / S ≤ (wBNc : ℝ) := by
    have hdm := Nat.div_add_mod (wBN + Sm1) S; have hlt := Nat.mod_lt (wBN + Sm1) S_pos
    have hSm1 : Sm1 + 1 = S := by decide
    have hle : wBN ≤ wBNc * S := by change wBN ≤ ((wBN + Sm1) / S) * S; rw [Nat.mul_comm] at hdm; omega
    rw [div_le_iff₀ hS_pos]; exact_mod_cast hle
  have hsgnPow : β ^ k = (if (k % 2 == 1 && negB) then (-1 : ℝ) else 1) * |β| ^ k := by
    rw [hbSign, mul_pow]
    cases negB with
    | false => simp
    | true =>
      by_cases hodd : k % 2 = 1
      · obtain ⟨t, ht⟩ : ∃ t, k = 2 * t + 1 := ⟨k / 2, by omega⟩
        simp only [ht, show (2 * t + 1) % 2 = 1 by omega, beq_self_eq_true, Bool.and_self, ↓reduceIte, pow_succ, pow_mul]; norm_num
      · obtain ⟨t, ht⟩ : ∃ t, k = 2 * t := ⟨k / 2, by omega⟩
        simp only [ht, show ((2 * t) % 2 == 1) = false by simp, Bool.false_and, Bool.false_eq_true, ↓reduceIte, pow_mul]; norm_num
  have hsign1 : |(if (k % 2 == 1 && negB) then (-1 : ℝ) else 1)| = 1 := by cases (k % 2 == 1 && negB) <;> simp
  have hSM_err : 0 ≤ (S : ℝ) * M - (lo : ℝ) ∧ (S : ℝ) * M - (lo : ℝ) ≤ (hi : ℝ) - (lo : ℝ) := by
    rcases hM with ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  have hbPow1 : (bPow : ℝ) / S ≤ 1 := hbLo.trans (pow_le_one₀ hβ0 hβ1)
  have hcore : |(S : ℝ) * (β ^ k * M) - (if (k % 2 == 1 && negB) then (-1 : ℝ) else 1) * ((bPow : ℝ) / S * (lo : ℝ))| ≤
      (sumW : ℝ) + 16 * (wBNc : ℝ) := by
    have hrew : (S : ℝ) * (β ^ k * M) - (if (k % 2 == 1 && negB) then (-1 : ℝ) else 1) * ((bPow : ℝ) / S * (lo : ℝ)) =
        (if (k % 2 == 1 && negB) then (-1 : ℝ) else 1) *
          ((|β| ^ k - (bPow : ℝ) / S) * ((S : ℝ) * M) + ((bPow : ℝ) / S) * ((S : ℝ) * M - (lo : ℝ))) := by
      rw [hsgnPow]; ring
    rw [hrew, abs_mul, hsign1, one_mul]
    have t1 : |(|β| ^ k - (bPow : ℝ) / S) * ((S : ℝ) * M)| ≤ 16 * (wBNc : ℝ) := by
      rw [abs_mul, abs_of_nonneg (by linarith), abs_mul, abs_of_pos hS_pos]
      have h1 : (|β| ^ k - (bPow : ℝ) / S) * ((S : ℝ) * |M|) ≤ (((2 * k : ℕ) : ℝ) / S) * ((S : ℝ) * ((wBN : ℝ) / S)) :=
        mul_le_mul hbHi (mul_le_mul_of_nonneg_left hMabs hS_pos.le) (by positivity) (by positivity)
      have h2 : (((2 * k : ℕ) : ℝ) / S) * ((S : ℝ) * ((wBN : ℝ) / S)) = ((2 * k : ℕ) : ℝ) * ((wBN : ℝ) / S) := by
        field_simp [hS_pos.ne']
      have h3 : ((2 * k : ℕ) : ℝ) ≤ 16 := by exact_mod_cast (show 2 * k ≤ 16 by omega)
      rw [h2] at h1
      exact h1.trans (mul_le_mul h3 hwBN_le (by positivity) (by norm_num))
    have t2 : |((bPow : ℝ) / S) * ((S : ℝ) * M - (lo : ℝ))| ≤ (sumW : ℝ) := by
      rw [abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg hSM_err.1]
      exact (mul_le_of_le_one_left hSM_err.1 hbPow1).trans (hSM_err.2.trans hsw)
    exact (abs_add_le _ _).trans (by linarith)
  have htri := abs_sub_le ((S : ℝ) * ((fk : ℝ) * (β ^ k * M)))
    ((if (k % 2 == 1 && negB) then (-1 : ℝ) else 1) * ((fk : ℝ) * ((bPow : ℝ) / S) * (lo : ℝ)))
    (((q : ℤ) - (MA_M2L8 : ℤ) : ℝ))
  have hfk_eq : (S : ℝ) * ((fk : ℝ) * (β ^ k * M)) -
      (if (k % 2 == 1 && negB) then (-1 : ℝ) else 1) * ((fk : ℝ) * ((bPow : ℝ) / S) * (lo : ℝ)) =
      (fk : ℝ) * ((S : ℝ) * (β ^ k * M) - (if (k % 2 == 1 && negB) then (-1 : ℝ) else 1) * ((bPow : ℝ) / S * (lo : ℝ))) := by ring
  have hfkAbs : |(fk : ℝ)| = (fk : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
  rw [hfk_eq, abs_mul, hfkAbs] at htri
  have h1le : (1 : ℝ) ≤ (fk : ℝ) := by exact_mod_cast hfk
  have hmul := mul_le_mul_of_nonneg_left hcore (Nat.cast_nonneg (α := ℝ) fk)
  dsimp only [eM]; linarith

private lemma divSInt_err8 {pos neg den : ℕ} (hden : 0 < den) :
    |((pos : ℝ) - (neg : ℝ)) / (den : ℝ) - (divSInt pos neg den : ℝ)| ≤ 1 := by
  have hdenR : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
  have hnegC : ∀ m : ℕ, ((Int.negOfNat m : ℤ) : ℝ) = -(m : ℝ) := fun m => by cases m <;> simp [Int.negOfNat]
  have hdiv : ∀ m : ℕ, |(m : ℝ) / (den : ℝ) - ((Nat.div m den : ℕ) : ℝ)| ≤ 1 := fun m => by
    have hdm := Nat.div_add_mod m den; have hlt := Nat.mod_lt m hden
    have hR : (m : ℝ) = (den : ℝ) * ((m / den : ℕ) : ℝ) + ((m % den : ℕ) : ℝ) := by exact_mod_cast hdm.symm
    have hdiff : (m : ℝ) / (den : ℝ) - ((m / den : ℕ) : ℝ) = ((m % den : ℕ) : ℝ) / (den : ℝ) := by
      rw [hR]; field_simp [hdenR.ne']; ring
    change |(m : ℝ) / (den : ℝ) - ((m / den : ℕ) : ℝ)| ≤ 1
    rw [hdiff, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hdenR.le), div_le_one hdenR]; exact_mod_cast hlt.le
  unfold divSInt
  cases hle : Nat.ble neg pos with
  | true =>
    have hleN : neg ≤ pos := Nat.le_of_ble_eq_true hle
    have hs : ((Nat.sub pos neg : ℕ) : ℝ) = (pos : ℝ) - (neg : ℝ) := by change ((pos - neg : ℕ) : ℝ) = _; exact Nat.cast_sub hleN
    have hd := hdiv (Nat.sub pos neg); rw [hs] at hd
    simpa only [Int.ofNat_eq_natCast, Int.cast_natCast] using hd
  | false =>
    have hltN : pos < neg := by by_contra hc; have ht := Nat.ble_eq.mpr (show neg ≤ pos by omega); rw [ht] at hle; cases hle
    have hs : ((Nat.sub neg pos : ℕ) : ℝ) = (neg : ℝ) - (pos : ℝ) := by change ((neg - pos : ℕ) : ℝ) = _; exact Nat.cast_sub hltN.le
    have hd := hdiv (Nat.sub neg pos); rw [hs] at hd
    rw [hnegC]
    rw [show ((pos : ℝ) - (neg : ℝ)) / (den : ℝ) - -((Nat.div (Nat.sub neg pos) den : ℕ) : ℝ) =
      -(((neg : ℝ) - (pos : ℝ)) / (den : ℝ) - ((Nat.div (Nat.sub neg pos) den : ℕ) : ℝ)) by ring, abs_neg]
    exact hd

private lemma pack8_c0Ser_err {β eM : ℝ} {fM : ℕ → ℝ} {q1 q2 q3 q4 q5 q6 q7 q8 : ℕ}
    (heM0 : 0 ≤ eM)
    (he1 : |(S : ℝ) * ((40320 : ℝ) * (β ^ 1 * fM 1)) - ((q1 : ℤ) - (MA_M2L8 : ℤ) : ℝ)| ≤ (40320 : ℝ) * eM)
    (he2 : |(S : ℝ) * ((20160 : ℝ) * (β ^ 2 * fM 2)) - ((q2 : ℤ) - (MA_M2L8 : ℤ) : ℝ)| ≤ (20160 : ℝ) * eM)
    (he3 : |(S : ℝ) * ((6720 : ℝ) * (β ^ 3 * fM 3)) - ((q3 : ℤ) - (MA_M2L8 : ℤ) : ℝ)| ≤ (6720 : ℝ) * eM)
    (he4 : |(S : ℝ) * ((1680 : ℝ) * (β ^ 4 * fM 4)) - ((q4 : ℤ) - (MA_M2L8 : ℤ) : ℝ)| ≤ (1680 : ℝ) * eM)
    (he5 : |(S : ℝ) * ((336 : ℝ) * (β ^ 5 * fM 5)) - ((q5 : ℤ) - (MA_M2L8 : ℤ) : ℝ)| ≤ (336 : ℝ) * eM)
    (he6 : |(S : ℝ) * ((56 : ℝ) * (β ^ 6 * fM 6)) - ((q6 : ℤ) - (MA_M2L8 : ℤ) : ℝ)| ≤ (56 : ℝ) * eM)
    (he7 : |(S : ℝ) * ((8 : ℝ) * (β ^ 7 * fM 7)) - ((q7 : ℤ) - (MA_M2L8 : ℤ) : ℝ)| ≤ (8 : ℝ) * eM)
    (he8 : |(S : ℝ) * ((1 : ℝ) * (β ^ 8 * fM 8)) - ((q8 : ℤ) - (MA_M2L8 : ℤ) : ℝ)| ≤ (1 : ℝ) * eM) :
    let c0Pos := Nat.add q1 (Nat.add (Nat.mul 2 q3) (Nat.add (Nat.mul 24 q5) (Nat.mul 720 q7)))
    let c0Neg := Nat.add q2 (Nat.add (Nat.mul 6 q4) (Nat.add (Nat.mul 120 q6) (Nat.mul 5040 q8)))
    let neg2C0Ser := divSInt c0Neg (Nat.add c0Pos 5875187741369328158234827206439123025920) 20160
    |(S : ℝ) * ((-2 : ℝ) * ∑ k ∈ Finset.range 8, (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) * (β ^ (k + 1) * fM (k + 1))) - (neg2C0Ser : ℝ)| ≤
      6 * eM + 1 := by
  intro c0Pos c0Neg neg2C0Ser
  have hdiv := divSInt_err8 (pos := c0Neg) (neg := Nat.add c0Pos 5875187741369328158234827206439123025920) (den := 20160) (by decide)
  have hC8 : (5875187741369328158234827206439123025920 : ℝ) = 4420 * (MA_M2L8 : ℝ) := by
    exact_mod_cast step2_k8_consts_ok.2.2.1
  have hserDiff : (S : ℝ) * ((-2 : ℝ) * ∑ k ∈ Finset.range 8, (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) * (β ^ (k + 1) * fM (k + 1))) -
      ((c0Neg : ℝ) - ((Nat.add c0Pos 5875187741369328158234827206439123025920 : ℕ) : ℝ)) / (20160 : ℝ) =
      (-2 / (1 * 40320 : ℝ)) * ((S : ℝ) * ((40320 : ℝ) * (β ^ 1 * fM 1)) - ((q1 : ℝ) - (MA_M2L8 : ℝ))) +
      (2 / (2 * 20160 : ℝ)) * ((S : ℝ) * ((20160 : ℝ) * (β ^ 2 * fM 2)) - ((q2 : ℝ) - (MA_M2L8 : ℝ))) +
      (-2 / (3 * 6720 : ℝ)) * ((S : ℝ) * ((6720 : ℝ) * (β ^ 3 * fM 3)) - ((q3 : ℝ) - (MA_M2L8 : ℝ))) +
      (2 / (4 * 1680 : ℝ)) * ((S : ℝ) * ((1680 : ℝ) * (β ^ 4 * fM 4)) - ((q4 : ℝ) - (MA_M2L8 : ℝ))) +
      (-2 / (5 * 336 : ℝ)) * ((S : ℝ) * ((336 : ℝ) * (β ^ 5 * fM 5)) - ((q5 : ℝ) - (MA_M2L8 : ℝ))) +
      (2 / (6 * 56 : ℝ)) * ((S : ℝ) * ((56 : ℝ) * (β ^ 6 * fM 6)) - ((q6 : ℝ) - (MA_M2L8 : ℝ))) +
      (-2 / (7 * 8 : ℝ)) * ((S : ℝ) * ((8 : ℝ) * (β ^ 7 * fM 7)) - ((q7 : ℝ) - (MA_M2L8 : ℝ))) +
      (2 / (8 * 1 : ℝ)) * ((S : ℝ) * ((1 : ℝ) * (β ^ 8 * fM 8)) - ((q8 : ℝ) - (MA_M2L8 : ℝ))) := by
    dsimp only [c0Pos, c0Neg]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, nat_add_eq, nat_mul_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    rw [hC8]; ring
  have htermBnd : ∀ (c k fk x : ℝ), |c| = 2 / (k * fk) → 0 < k → 0 < fk →
      |x| ≤ fk * eM → |c * x| ≤ 2 / k * eM := fun c k fk x hc hk hfk hx => by
    rw [abs_mul, hc]
    have h1 := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 2 / (k * fk))
    have h2 : 2 / (k * fk) * (fk * eM) = 2 / k * eM := by field_simp [hk.ne', hfk.ne']
    linarith
  have b1 := htermBnd (-2 / (1 * 40320 : ℝ)) 1 40320 _ (by norm_num) (by norm_num) (by norm_num) (by simpa only [Int.cast_sub, Int.cast_natCast] using he1)
  have b2 := htermBnd (2 / (2 * 20160 : ℝ)) 2 20160 _ (by norm_num) (by norm_num) (by norm_num) (by simpa only [Int.cast_sub, Int.cast_natCast] using he2)
  have b3 := htermBnd (-2 / (3 * 6720 : ℝ)) 3 6720 _ (by norm_num) (by norm_num) (by norm_num) (by simpa only [Int.cast_sub, Int.cast_natCast] using he3)
  have b4 := htermBnd (2 / (4 * 1680 : ℝ)) 4 1680 _ (by norm_num) (by norm_num) (by norm_num) (by simpa only [Int.cast_sub, Int.cast_natCast] using he4)
  have b5 := htermBnd (-2 / (5 * 336 : ℝ)) 5 336 _ (by norm_num) (by norm_num) (by norm_num) (by simpa only [Int.cast_sub, Int.cast_natCast] using he5)
  have b6 := htermBnd (2 / (6 * 56 : ℝ)) 6 56 _ (by norm_num) (by norm_num) (by norm_num) (by simpa only [Int.cast_sub, Int.cast_natCast] using he6)
  have b7 := htermBnd (-2 / (7 * 8 : ℝ)) 7 8 _ (by norm_num) (by norm_num) (by norm_num) (by simpa only [Int.cast_sub, Int.cast_natCast] using he7)
  have b8 := htermBnd (2 / (8 * 1 : ℝ)) 8 1 _ (by norm_num) (by norm_num) (by norm_num) (by simpa only [Int.cast_sub, Int.cast_natCast] using he8)
  have hH8 : (2 / 1 + 2 / 2 + 2 / 3 + 2 / 4 + 2 / 5 + 2 / 6 + 2 / 7 + 2 / 8 : ℝ) ≤ 6 := by norm_num
  have hsum8 : |(-2 / (1 * 40320 : ℝ)) * ((S : ℝ) * ((40320 : ℝ) * (β ^ 1 * fM 1)) - ((q1 : ℝ) - (MA_M2L8 : ℝ))) +
      (2 / (2 * 20160 : ℝ)) * ((S : ℝ) * ((20160 : ℝ) * (β ^ 2 * fM 2)) - ((q2 : ℝ) - (MA_M2L8 : ℝ))) +
      (-2 / (3 * 6720 : ℝ)) * ((S : ℝ) * ((6720 : ℝ) * (β ^ 3 * fM 3)) - ((q3 : ℝ) - (MA_M2L8 : ℝ))) +
      (2 / (4 * 1680 : ℝ)) * ((S : ℝ) * ((1680 : ℝ) * (β ^ 4 * fM 4)) - ((q4 : ℝ) - (MA_M2L8 : ℝ))) +
      (-2 / (5 * 336 : ℝ)) * ((S : ℝ) * ((336 : ℝ) * (β ^ 5 * fM 5)) - ((q5 : ℝ) - (MA_M2L8 : ℝ))) +
      (2 / (6 * 56 : ℝ)) * ((S : ℝ) * ((56 : ℝ) * (β ^ 6 * fM 6)) - ((q6 : ℝ) - (MA_M2L8 : ℝ))) +
      (-2 / (7 * 8 : ℝ)) * ((S : ℝ) * ((8 : ℝ) * (β ^ 7 * fM 7)) - ((q7 : ℝ) - (MA_M2L8 : ℝ))) +
      (2 / (8 * 1 : ℝ)) * ((S : ℝ) * ((1 : ℝ) * (β ^ 8 * fM 8)) - ((q8 : ℝ) - (MA_M2L8 : ℝ)))| ≤ 6 * eM := by
    set t1 := (-2 / (1 * 40320 : ℝ)) * ((S : ℝ) * ((40320 : ℝ) * (β ^ 1 * fM 1)) - ((q1 : ℝ) - (MA_M2L8 : ℝ)))
    set t2 := (2 / (2 * 20160 : ℝ)) * ((S : ℝ) * ((20160 : ℝ) * (β ^ 2 * fM 2)) - ((q2 : ℝ) - (MA_M2L8 : ℝ)))
    set t3 := (-2 / (3 * 6720 : ℝ)) * ((S : ℝ) * ((6720 : ℝ) * (β ^ 3 * fM 3)) - ((q3 : ℝ) - (MA_M2L8 : ℝ)))
    set t4 := (2 / (4 * 1680 : ℝ)) * ((S : ℝ) * ((1680 : ℝ) * (β ^ 4 * fM 4)) - ((q4 : ℝ) - (MA_M2L8 : ℝ)))
    set t5 := (-2 / (5 * 336 : ℝ)) * ((S : ℝ) * ((336 : ℝ) * (β ^ 5 * fM 5)) - ((q5 : ℝ) - (MA_M2L8 : ℝ)))
    set t6 := (2 / (6 * 56 : ℝ)) * ((S : ℝ) * ((56 : ℝ) * (β ^ 6 * fM 6)) - ((q6 : ℝ) - (MA_M2L8 : ℝ)))
    set t7 := (-2 / (7 * 8 : ℝ)) * ((S : ℝ) * ((8 : ℝ) * (β ^ 7 * fM 7)) - ((q7 : ℝ) - (MA_M2L8 : ℝ)))
    set t8 := (2 / (8 * 1 : ℝ)) * ((S : ℝ) * ((1 : ℝ) * (β ^ 8 * fM 8)) - ((q8 : ℝ) - (MA_M2L8 : ℝ)))
    have hm := mul_le_mul_of_nonneg_right hH8 heM0
    have h1 := abs_add_le (t1 + t2 + t3 + t4 + t5 + t6 + t7) t8
    have h2 := abs_add_le (t1 + t2 + t3 + t4 + t5 + t6) t7
    have h3 := abs_add_le (t1 + t2 + t3 + t4 + t5) t6
    have h4 := abs_add_le (t1 + t2 + t3 + t4) t5
    have h5 := abs_add_le (t1 + t2 + t3) t4
    have h6 := abs_add_le (t1 + t2) t3
    have h7 := abs_add_le t1 t2
    linarith only [h1, h2, h3, h4, h5, h6, h7, b1, b2, b3, b4, b5, b6, b7, b8, hm]
  have htri := abs_sub_le ((S : ℝ) * ((-2 : ℝ) * ∑ k ∈ Finset.range 8, (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) * (β ^ (k + 1) * fM (k + 1))))
    (((c0Neg : ℝ) - ((Nat.add c0Pos 5875187741369328158234827206439123025920 : ℕ) : ℝ)) / (20160 : ℝ))
    (neg2C0Ser : ℝ)
  rw [hserDiff] at htri; linarith only [htri, hdiv, hsum8]

theorem pack8Panel1Int_spec {b1 wBN : ℕ} {negB : Bool} {MB : List Iv}
    {pv : ℕ} {neg2C0Ser w0 sumW : Int} {sAs : List ℕ} {β : ℝ} {fM : ℕ → ℝ}
    (hMBlen : 9 ≤ MB.length)
    (hMiv : ∀ k ≤ 8, InIv (fM k) (MB.getD k ivZero))
    (hMabs : ∀ k ≤ 8, |fM k| ≤ (wBN : ℝ) / S)
    (hβ1 : |β| ≤ 1) (hbSign : β = (if negB then -1 else 1) * |β|)
    (hb1Lo : (b1 : ℝ) / S ≤ |β|) (hb1Hi : |β| - (b1 : ℝ) / S ≤ 1 / (S : ℝ))
    (hpk : pack8Panel1Int b1 negB MB = (0, pv, neg2C0Ser, w0, sumW, sAs)) :
    let wBNc := Nat.div (Nat.add wBN Sm1) S
    let eM : ℝ := (sumW : ℝ) + 16 * (wBNc : ℝ) + 1
    ∃ mA : List ℕ,
      mA.length = 8 ∧ pv = packBase B_M2L8 mA ∧ sAs.length = 8 ∧
      (∀ m < 8, sAs.getD m 0 = ∑ u ∈ Finset.range (m + 1), mA.getD u 0) ∧
      (∀ k < 8, mA.getD k 0 ≤ 2 * MA_M2L8 ∧
        |(S : ℝ) * ((f8List.getD k 0 : ℝ) * (β ^ k * fM k)) - (((mA.getD k 0 : ℤ) - (MA_M2L8 : ℤ) : ℤ) : ℝ)| ≤ (f8List.getD k 0 : ℝ) * eM) ∧
      0 ≤ (w0 : ℝ) ∧ (w0 : ℝ) = ((MB.headD ivZero).2 : ℝ) - ((MB.headD ivZero).1 : ℝ) ∧
      0 ≤ eM ∧
      |(S : ℝ) * ((-2 : ℝ) * ∑ k ∈ Finset.range 8, (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) * (β ^ (k + 1) * fM (k + 1))) - (neg2C0Ser : ℝ)| ≤
        6 * eM + 1 := by
  intro wBNc eM
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, rest, rfl⟩ :
      ∃ x0 x1 x2 x3 x4 x5 x6 x7 x8 rest, MB = x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: rest := by
    cases MB with | nil => simp at hMBlen | cons x0 l =>
    cases l with | nil => simp at hMBlen | cons x1 l =>
    cases l with | nil => simp at hMBlen | cons x2 l =>
    cases l with | nil => simp at hMBlen | cons x3 l =>
    cases l with | nil => simp at hMBlen | cons x4 l =>
    cases l with | nil => simp at hMBlen | cons x5 l =>
    cases l with | nil => simp at hMBlen | cons x6 l =>
    cases l with | nil => simp at hMBlen | cons x7 l =>
    cases l with | nil => simp at hMBlen | cons x8 rest =>
    exact ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, rest, rfl⟩
  rcases x0 with ⟨l0, h0⟩; rcases x1 with ⟨l1, h1⟩; rcases x2 with ⟨l2, h2⟩
  rcases x3 with ⟨l3, h3⟩; rcases x4 with ⟨l4, h4⟩; rcases x5 with ⟨l5, h5⟩
  rcases x6 with ⟨l6, h6⟩; rcases x7 with ⟨l7, h7⟩; rcases x8 with ⟨l8, h8⟩
  unfold pack8Panel1Int at hpk; dsimp only at hpk
  let w0_ := Int.sub h0 l0
  let sumWI := Int.add w0_ (Int.add (Int.sub h1 l1) (Int.add (Int.sub h2 l2)
    (Int.add (Int.sub h3 l3) (Int.add (Int.sub h4 l4) (Int.add (Int.sub h5 l5)
    (Int.add (Int.sub h6 l6) (Int.add (Int.sub h7 l7) (Int.sub h8 l8))))))))
  let b2 := Nat.div (Nat.mul b1 b1) S; let b3 := Nat.div (Nat.mul b2 b1) S
  let b4 := Nat.div (Nat.mul b3 b1) S; let b5 := Nat.div (Nat.mul b4 b1) S
  let b6 := Nat.div (Nat.mul b5 b1) S; let b7 := Nat.div (Nat.mul b6 b1) S
  let b8 := Nat.div (Nat.mul b7 b1) S
  have hβ0 : 0 ≤ |β| := abs_nonneg β
  have hp1 : (b1 : ℝ) / S ≤ |β| ^ 1 ∧ |β| ^ 1 - (b1 : ℝ) / S ≤ ((2 * 1 - 1 : ℕ) : ℝ) / (S : ℝ) :=
    ⟨by simpa only [pow_one] using hb1Lo, by simpa only [pow_one, show (2 * 1 - 1 : ℕ) = 1 from rfl, Nat.cast_one] using hb1Hi⟩
  have hp2 := nat_pow_lo_step hβ0 hβ1 hb1Lo hb1Hi hp1.1 hp1.2 (by omega)
  have hp3 := nat_pow_lo_step hβ0 hβ1 hb1Lo hb1Hi hp2.1 hp2.2 (by omega)
  have hp4 := nat_pow_lo_step hβ0 hβ1 hb1Lo hb1Hi hp3.1 hp3.2 (by omega)
  have hp5 := nat_pow_lo_step hβ0 hβ1 hb1Lo hb1Hi hp4.1 hp4.2 (by omega)
  have hp6 := nat_pow_lo_step hβ0 hβ1 hb1Lo hb1Hi hp5.1 hp5.2 (by omega)
  have hp7 := nat_pow_lo_step hβ0 hβ1 hb1Lo hb1Hi hp6.1 hp6.2 (by omega)
  have hp8 := nat_pow_lo_step hβ0 hβ1 hb1Lo hb1Hi hp7.1 hp7.2 (by omega)
  let q0 := (biasScaled0Int8 40320 l0).2; let q1 := (biasScaled1Int8 40320 b1 negB l1).2
  let q2 := (biasScaled1Int8 20160 b2 false l2).2; let q3 := (biasScaled1Int8 6720 b3 negB l3).2
  let q4 := (biasScaled1Int8 1680 b4 false l4).2; let q5 := (biasScaled1Int8 336 b5 negB l5).2
  let q6 := (biasScaled1Int8 56 b6 false l6).2; let q7 := (biasScaled1Int8 8 b7 negB l7).2
  let q8 := (biasScaled1Int8 1 b8 false l8).2
  let s0 := q0; let s1 := Nat.add s0 q1; let s2 := Nat.add s1 q2; let s3 := Nat.add s2 q3
  let s4 := Nat.add s3 q4; let s5 := Nat.add s4 q5; let s6 := Nat.add s5 q6; let s7 := Nat.add s6 q7
  have hbadE : Nat.add (biasScaled0Int8 40320 l0).1 (Nat.add (biasScaled1Int8 40320 b1 negB l1).1
    (Nat.add (biasScaled1Int8 20160 b2 false l2).1 (Nat.add (biasScaled1Int8 6720 b3 negB l3).1
    (Nat.add (biasScaled1Int8 1680 b4 false l4).1 (Nat.add (biasScaled1Int8 336 b5 negB l5).1
    (Nat.add (biasScaled1Int8 56 b6 false l6).1 (Nat.add (biasScaled1Int8 8 b7 negB l7).1
      (biasScaled1Int8 1 b8 false l8).1))))))) = 0 := congrArg Prod.fst hpk
  have hpvE := congrArg (fun x => x.2.1) hpk
  have hc0E := congrArg (fun x => x.2.2.1) hpk
  have hw0E := congrArg (fun x => x.2.2.2.1) hpk
  have hswE := congrArg (fun x => x.2.2.2.2.1) hpk
  have hsAsE := congrArg (fun x => x.2.2.2.2.2) hpk
  dsimp only at hpvE hc0E hw0E hswE hsAsE
  subst hpvE hc0E hw0E hswE hsAsE
  have hbd : ∀ {a b : ℕ}, Nat.add a b = 0 → a = 0 ∧ b = 0 := fun {a b} h => by change a + b = 0 at h; omega
  obtain ⟨hb0, hbadE⟩ := hbd hbadE; obtain ⟨hb1, hbadE⟩ := hbd hbadE
  obtain ⟨hb2, hbadE⟩ := hbd hbadE; obtain ⟨hb3, hbadE⟩ := hbd hbadE
  obtain ⟨hb4, hbadE⟩ := hbd hbadE; obtain ⟨hb5, hbadE⟩ := hbd hbadE
  obtain ⟨hb6, hbadE⟩ := hbd hbadE; obtain ⟨hb7, hb8⟩ := hbd hbadE
  have hw0nn : 0 ≤ (h0 : ℝ) - (l0 : ℝ) := by rcases hMiv 0 (by omega) with ⟨a, b⟩; simp at a b; linarith
  have hw1nn : 0 ≤ (h1 : ℝ) - (l1 : ℝ) := by rcases hMiv 1 (by omega) with ⟨a, b⟩; simp at a b; linarith
  have hw2nn : 0 ≤ (h2 : ℝ) - (l2 : ℝ) := by rcases hMiv 2 (by omega) with ⟨a, b⟩; simp at a b; linarith
  have hw3nn : 0 ≤ (h3 : ℝ) - (l3 : ℝ) := by rcases hMiv 3 (by omega) with ⟨a, b⟩; simp at a b; linarith
  have hw4nn : 0 ≤ (h4 : ℝ) - (l4 : ℝ) := by rcases hMiv 4 (by omega) with ⟨a, b⟩; simp at a b; linarith
  have hw5nn : 0 ≤ (h5 : ℝ) - (l5 : ℝ) := by rcases hMiv 5 (by omega) with ⟨a, b⟩; simp at a b; linarith
  have hw6nn : 0 ≤ (h6 : ℝ) - (l6 : ℝ) := by rcases hMiv 6 (by omega) with ⟨a, b⟩; simp at a b; linarith
  have hw7nn : 0 ≤ (h7 : ℝ) - (l7 : ℝ) := by rcases hMiv 7 (by omega) with ⟨a, b⟩; simp at a b; linarith
  have hw8nn : 0 ≤ (h8 : ℝ) - (l8 : ℝ) := by rcases hMiv 8 (by omega) with ⟨a, b⟩; simp at a b; linarith
  have hswR : (sumWI : ℝ) = ((h0 : ℝ) - (l0 : ℝ)) + ((h1 : ℝ) - (l1 : ℝ)) + ((h2 : ℝ) - (l2 : ℝ)) +
      ((h3 : ℝ) - (l3 : ℝ)) + ((h4 : ℝ) - (l4 : ℝ)) + ((h5 : ℝ) - (l5 : ℝ)) + ((h6 : ℝ) - (l6 : ℝ)) +
      ((h7 : ℝ) - (l7 : ℝ)) + ((h8 : ℝ) - (l8 : ℝ)) := by
    dsimp [sumWI, w0_]
    have his : ∀ a b : Int, Int.sub a b = a - b := fun _ _ => rfl
    simp only [his, Int.cast_add, Int.cast_sub]; ring
  have hswEq : (sumWI : ℝ) = ((Int.add (Int.sub h0 l0) (Int.add (Int.sub h1 l1) (Int.add (Int.sub h2 l2)
      (Int.add (Int.sub h3 l3) (Int.add (Int.sub h4 l4) (Int.add (Int.sub h5 l5)
      (Int.add (Int.sub h6 l6) (Int.add (Int.sub h7 l7) (Int.sub h8 l8)))))))) : Int) : ℝ) := rfl
  have hq0 := biasScaled0Int8_spec hb0; have hq1 := biasScaled1Int8_spec hb1
  have hq2 := biasScaled1Int8_spec hb2; have hq3 := biasScaled1Int8_spec hb3
  have hq4 := biasScaled1Int8_spec hb4; have hq5 := biasScaled1Int8_spec hb5
  have hq6 := biasScaled1Int8_spec hb6; have hq7 := biasScaled1Int8_spec hb7
  have hq8 := biasScaled1Int8_spec hb8
  have h2m : ∀ k : ℕ, ((2 * k - 1 : ℕ) : ℝ) / S ≤ ((2 * k : ℕ) : ℝ) / S := fun k =>
    div_le_div_of_nonneg_right (by exact_mod_cast (show 2 * k - 1 ≤ 2 * k by omega)) Sr_pos.le
  have he0 : |(S : ℝ) * ((40320 : ℝ) * (β ^ 0 * fM 0)) - ((q0 : ℤ) - (MA_M2L8 : ℤ) : ℝ)| ≤ (40320 : ℝ) * eM := by
    rw [hq0.2, pow_zero, one_mul]
    rcases hMiv 0 (by omega) with ⟨h1', h2'⟩; simp only [List.getD_cons_zero] at h1' h2'
    have hd : |(S : ℝ) * fM 0 - (l0 : ℝ)| ≤ (sumWI : ℝ) := by
      rw [abs_of_nonneg (by linarith)]; linarith only [h2', hswR, hw0nn, hw1nn, hw2nn, hw3nn, hw4nn, hw5nn, hw6nn, hw7nn, hw8nn]
    have heq : (S : ℝ) * ((40320 : ℝ) * fM 0) - ((40320 : ℕ) : ℝ) * (l0 : ℝ) = 40320 * ((S : ℝ) * fM 0 - (l0 : ℝ)) := by push_cast; ring
    rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 40320)]
    have hle : (sumWI : ℝ) ≤ eM := by dsimp only [eM]; rw [← hswEq]; linarith [Nat.cast_nonneg (α := ℝ) wBNc]
    exact mul_le_mul_of_nonneg_left (hd.trans hle) (by norm_num)
  have he1 : |(S : ℝ) * ((40320 : ℝ) * (β ^ 1 * fM 1)) - ((q1 : ℤ) - (MA_M2L8 : ℤ) : ℝ)| ≤ (40320 : ℝ) * eM := by
    simpa only [Nat.cast_ofNat] using moment_approx_err8 (k := 1) (fk := 40320) (sumW := sumWI) (by omega) (by omega) (by simpa using hMiv 1 (by omega)) (hMabs 1 (by omega)) hβ0 hβ1 hbSign hp1.1 (hp1.2.trans (h2m 1)) hq1.2 (by linarith only [hswR, hw0nn, hw1nn, hw2nn, hw3nn, hw4nn, hw5nn, hw6nn, hw7nn, hw8nn])
  have he2 : |(S : ℝ) * ((20160 : ℝ) * (β ^ 2 * fM 2)) - ((q2 : ℤ) - (MA_M2L8 : ℤ) : ℝ)| ≤ (20160 : ℝ) * eM := by
    simpa only [Nat.cast_ofNat] using moment_approx_err8 (k := 2) (fk := 20160) (sumW := sumWI) (by omega) (by omega) (by simpa using hMiv 2 (by omega)) (hMabs 2 (by omega)) hβ0 hβ1 hbSign hp2.1 (hp2.2.trans (h2m 2)) hq2.2 (by linarith only [hswR, hw0nn, hw1nn, hw2nn, hw3nn, hw4nn, hw5nn, hw6nn, hw7nn, hw8nn])
  have he3 : |(S : ℝ) * ((6720 : ℝ) * (β ^ 3 * fM 3)) - ((q3 : ℤ) - (MA_M2L8 : ℤ) : ℝ)| ≤ (6720 : ℝ) * eM := by
    simpa only [Nat.cast_ofNat] using moment_approx_err8 (k := 3) (fk := 6720) (sumW := sumWI) (by omega) (by omega) (by simpa using hMiv 3 (by omega)) (hMabs 3 (by omega)) hβ0 hβ1 hbSign hp3.1 (hp3.2.trans (h2m 3)) hq3.2 (by linarith only [hswR, hw0nn, hw1nn, hw2nn, hw3nn, hw4nn, hw5nn, hw6nn, hw7nn, hw8nn])
  have he4 : |(S : ℝ) * ((1680 : ℝ) * (β ^ 4 * fM 4)) - ((q4 : ℤ) - (MA_M2L8 : ℤ) : ℝ)| ≤ (1680 : ℝ) * eM := by
    simpa only [Nat.cast_ofNat] using moment_approx_err8 (k := 4) (fk := 1680) (sumW := sumWI) (by omega) (by omega) (by simpa using hMiv 4 (by omega)) (hMabs 4 (by omega)) hβ0 hβ1 hbSign hp4.1 (hp4.2.trans (h2m 4)) hq4.2 (by linarith only [hswR, hw0nn, hw1nn, hw2nn, hw3nn, hw4nn, hw5nn, hw6nn, hw7nn, hw8nn])
  have he5 : |(S : ℝ) * ((336 : ℝ) * (β ^ 5 * fM 5)) - ((q5 : ℤ) - (MA_M2L8 : ℤ) : ℝ)| ≤ (336 : ℝ) * eM := by
    simpa only [Nat.cast_ofNat] using moment_approx_err8 (k := 5) (fk := 336) (sumW := sumWI) (by omega) (by omega) (by simpa using hMiv 5 (by omega)) (hMabs 5 (by omega)) hβ0 hβ1 hbSign hp5.1 (hp5.2.trans (h2m 5)) hq5.2 (by linarith only [hswR, hw0nn, hw1nn, hw2nn, hw3nn, hw4nn, hw5nn, hw6nn, hw7nn, hw8nn])
  have he6 : |(S : ℝ) * ((56 : ℝ) * (β ^ 6 * fM 6)) - ((q6 : ℤ) - (MA_M2L8 : ℤ) : ℝ)| ≤ (56 : ℝ) * eM := by
    simpa only [Nat.cast_ofNat] using moment_approx_err8 (k := 6) (fk := 56) (sumW := sumWI) (by omega) (by omega) (by simpa using hMiv 6 (by omega)) (hMabs 6 (by omega)) hβ0 hβ1 hbSign hp6.1 (hp6.2.trans (h2m 6)) hq6.2 (by linarith only [hswR, hw0nn, hw1nn, hw2nn, hw3nn, hw4nn, hw5nn, hw6nn, hw7nn, hw8nn])
  have he7 : |(S : ℝ) * ((8 : ℝ) * (β ^ 7 * fM 7)) - ((q7 : ℤ) - (MA_M2L8 : ℤ) : ℝ)| ≤ (8 : ℝ) * eM := by
    simpa only [Nat.cast_ofNat] using moment_approx_err8 (k := 7) (fk := 8) (sumW := sumWI) (by omega) (by omega) (by simpa using hMiv 7 (by omega)) (hMabs 7 (by omega)) hβ0 hβ1 hbSign hp7.1 (hp7.2.trans (h2m 7)) hq7.2 (by linarith only [hswR, hw0nn, hw1nn, hw2nn, hw3nn, hw4nn, hw5nn, hw6nn, hw7nn, hw8nn])
  have he8 : |(S : ℝ) * ((1 : ℝ) * (β ^ 8 * fM 8)) - ((q8 : ℤ) - (MA_M2L8 : ℤ) : ℝ)| ≤ (1 : ℝ) * eM := by
    simpa only [Nat.cast_one] using moment_approx_err8 (k := 8) (fk := 1) (sumW := sumWI) (by omega) (by omega) (by simpa using hMiv 8 (by omega)) (hMabs 8 (by omega)) hβ0 hβ1 hbSign hp8.1 (hp8.2.trans (h2m 8)) hq8.2 (by linarith only [hswR, hw0nn, hw1nn, hw2nn, hw3nn, hw4nn, hw5nn, hw6nn, hw7nn, hw8nn])
  have heM0 : 0 ≤ eM := by dsimp only [eM]; rw [← hswEq]; linarith only [hswR, hw0nn, hw1nn, hw2nn, hw3nn, hw4nn, hw5nn, hw6nn, hw7nn, hw8nn, Nat.cast_nonneg (α := ℝ) wBNc]
  refine ⟨[q0, q1, q2, q3, q4, q5, q6, q7], rfl, packBase_horner8 B_M2L8 q0 q1 q2 q3 q4 q5 q6 q7, rfl, ?_, ?_, ?_, ?_, heM0, ?_⟩
  · intro m hm
    match m with
    | 0 => simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, List.getD_cons_zero]; rfl
    | 1 => simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, List.getD_cons_zero, List.getD_cons_succ, nat_add_eq]; rfl
    | 2 => simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, List.getD_cons_zero, List.getD_cons_succ, nat_add_eq]; rfl
    | 3 => simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, List.getD_cons_zero, List.getD_cons_succ, nat_add_eq]; rfl
    | 4 => simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, List.getD_cons_zero, List.getD_cons_succ, nat_add_eq]; rfl
    | 5 => simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, List.getD_cons_zero, List.getD_cons_succ, nat_add_eq]; rfl
    | 6 => simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, List.getD_cons_zero, List.getD_cons_succ, nat_add_eq]; rfl
    | 7 => simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, List.getD_cons_zero, List.getD_cons_succ, nat_add_eq]; rfl
    | _ + 8 => omega
  · intro k hk
    match k with
    | 0 => exact ⟨hq0.1, by simpa [f8List] using he0⟩
    | 1 => exact ⟨hq1.1, by simpa [f8List] using he1⟩
    | 2 => exact ⟨hq2.1, by simpa [f8List] using he2⟩
    | 3 => exact ⟨hq3.1, by simpa [f8List] using he3⟩
    | 4 => exact ⟨hq4.1, by simpa [f8List] using he4⟩
    | 5 => exact ⟨hq5.1, by simpa [f8List] using he5⟩
    | 6 => exact ⟨hq6.1, by simpa [f8List] using he6⟩
    | 7 => exact ⟨hq7.1, by simpa [f8List] using he7⟩
    | _ + 8 => omega
  · have his : ∀ a b : Int, Int.sub a b = a - b := fun _ _ => rfl; simp only [his, Int.cast_sub]; exact hw0nn
  · have his : ∀ a b : Int, Int.sub a b = a - b := fun _ _ => rfl; simp [his]
  · exact pack8_c0Ser_err heM0 he1 he2 he3 he4 he5 he6 he7 he8

private lemma m2l_conv_step8_bound {m aPow wBN : ℕ} {negB negTerm : Bool}
    {mA : List ℕ} {α β eM : ℝ} {fM : ℕ → ℝ}
    (hm : m < 8) (hmA : mA.length = 8) (_heM0 : 0 ≤ eM)
    (hA : ∀ t < 8, mA.getD t 0 ≤ 2 * MA_M2L8 ∧
      |(S : ℝ) * ((f8List.getD t 0 : ℝ) * (β ^ t * fM t)) - (((mA.getD t 0 : ℤ) - (MA_M2L8 : ℤ) : ℤ) : ℝ)| ≤
        (f8List.getD t 0 : ℝ) * eM)
    (hβ1 : |β| ≤ 1) (hMabs : ∀ k ≤ 8, |fM k| ≤ (wBN : ℝ) / S)
    (hα1 : |α| ≤ 1) (hαSign : α = (if negB then 1 else -1) * |α|)
    (haLo : (aPow : ℝ) / S ≤ |α| ^ (8 - m))
    (haHi : |α| ^ (8 - m) - (aPow : ℝ) / S ≤ ((2 * (8 - m) - 1 : ℕ) : ℝ) / (S : ℝ))
    (hnt : negTerm = if (8 - m) % 2 == 0 then true else negB) :
    let j := 8 - m
    let limb := ((Nat.mul (packBase B_M2L8 mA) m2lPacked8) / B_M2L8 ^ m) % B_M2L8
    let sAm := ∑ u ∈ Finset.range (m + 1), mA.getD u 0
    let dj := m2lStep1Int8 limb sAm (cBiasList8.getD m 0) aPow (dHalfList8.getD m 0) negTerm
    let sum_j := ∑ k ∈ Finset.Ico j 9, (-1 : ℝ) ^ (k - 1) / (k : ℝ) *
      ((Nat.choose k j : ℕ) : ℝ) * (β ^ (k - j) * fM (k - j))
    let wBNc := Nat.div (Nat.add wBN Sm1) S
    |(S : ℝ) * ((-2 : ℝ) * (α ^ j * sum_j)) - (dj : ℝ)| ≤
      1 + 2 * (eM + ((2 * j - 1 : ℕ) : ℝ) * (wBNc : ℝ)) *
        ∑ k ∈ Finset.Ico j 9, ((Nat.choose k j : ℕ) : ℝ) / (k : ℝ) := by
  intro j limb sAm dj sum_j wBNc
  obtain ⟨hS2, hSHpos, _, hPk, hBpos, hBnd, hMM, hkLen, hKAll, hMAll⟩ := step2_k8_consts_ok
  have hmChk := List.all_eq_true.mp hMAll m (List.mem_range.mpr hm)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hmChk
  obtain ⟨⟨⟨⟨hPB, hCBias⟩, hDHalf⟩, hdenPos⟩, hidAll⟩ := hmChk
  have hkBnd : ∀ u < 8, m2lK8Nat.getD u 0 ≤ 2 * MB_M2L8 ∧ (m2lK8Nat.getD u 0 : ℤ) - (MB_M2L8 : ℤ) = m2lK8.getD u 0 := by
    intro u hu; have hku := List.all_eq_true.mp hKAll u (List.mem_range.mpr hu)
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hku; exact hku
  have hdHalfPos : 0 < dHalfList8.getD m 0 := by rw [hDHalf]; exact Nat.mul_pos hSHpos hdenPos
  have hstep := m2lStep1Int8_spec (limb := limb) (sA := sAm) (cBias := cBiasList8.getD m 0)
    (aPow := aPow) (den := dHalfList8.getD m 0) (negTerm := negTerm) hdHalfPos
  have hlimb : limb = natConvCoeff mA m2lK8Nat m := by
    dsimp only [limb]; rw [← hPk]
    exact packBase_mul_extract2 hBpos hBnd hmA hkLen (fun t ht => (hA t ht).1) (fun u hu => (hkBnd u hu).1) hm
  have hPB_eq : m2lPB8Nat.getD m 0 = ∑ u ∈ Finset.range (m + 1), m2lK8Nat.getD u 0 := by
    rw [hPB, foldl_range_add_eq_sum2]; simp
  have hunbias : ((limb : ℤ) + (cBiasList8.getD m 0 : ℤ) - (MB_M2L8 : ℤ) * (sAm : ℤ)) =
      ∑ t ∈ Finset.range (m + 1), ((mA.getD t 0 : ℤ) - (MA_M2L8 : ℤ)) * m2lK8.getD (m - t) 0 := by
    have hCB_Z : (cBiasList8.getD m 0 : ℤ) = ((m + 1 : ℕ) : ℤ) * (MAMB_M2L8 : ℤ) - (MA_M2L8 : ℤ) * (m2lPB8Nat.getD m 0 : ℤ) := by
      have hZ : ((cBiasList8.getD m 0 + MA_M2L8 * m2lPB8Nat.getD m 0 : ℕ) : ℤ) = (((m + 1) * MAMB_M2L8 : ℕ) : ℤ) := by
        exact_mod_cast hCBias
      push_cast at hZ ⊢; linarith
    rw [hlimb, hCB_Z, hPB_eq, hMM]
    have hu := nat_biased_conv_unbias (mA := mA) (mB := m2lK8Nat) (MA := MA_M2L8) (MB := MB_M2L8) hm hmA hkLen
    have hrew : (natConvCoeff mA m2lK8Nat m : ℤ) + (((m + 1 : ℕ) : ℤ) * ((MA_M2L8 * MB_M2L8 : ℕ) : ℤ) -
        (MA_M2L8 : ℤ) * ((∑ u ∈ Finset.range (m + 1), m2lK8Nat.getD u 0 : ℕ) : ℤ)) -
        (MB_M2L8 : ℤ) * ((∑ u ∈ Finset.range (m + 1), mA.getD u 0 : ℕ) : ℤ) =
        (natConvCoeff mA m2lK8Nat m : ℤ) + (((m + 1) * (MA_M2L8 * MB_M2L8) : ℕ) : ℤ) -
        (MB_M2L8 : ℤ) * ((∑ u ∈ Finset.range (m + 1), mA.getD u 0 : ℕ) : ℤ) -
        (MA_M2L8 : ℤ) * ((∑ u ∈ Finset.range (m + 1), m2lK8Nat.getD u 0 : ℕ) : ℤ) := by push_cast; ring
    dsimp only [sAm]; rw [hrew, hu]
    refine Finset.sum_congr rfl fun t ht => ?_
    have htm : m - t < 8 := by have := Finset.mem_range.mp ht; omega
    rw [(hkBnd (m - t) htm).2]
  have hdenR : (0 : ℝ) < (m2lDens8.getD m 0 : ℝ) := by exact_mod_cast hdenPos
  let U : ℝ := (∑ t ∈ Finset.range (m + 1), (((mA.getD t 0 : ℤ) - (MA_M2L8 : ℤ) : ℤ) : ℝ) * (m2lK8.getD (m - t) 0 : ℝ)) / (m2lDens8.getD m 0 : ℝ)
  have hU_eq : (aPow : ℝ) * (((limb : ℝ) + (cBiasList8.getD m 0 : ℝ)) - (MB_M2L8 : ℝ) * (sAm : ℝ)) / (dHalfList8.getD m 0 : ℝ) =
      2 * ((aPow : ℝ) / S) * U := by
    have hunbR : ((limb : ℝ) + (cBiasList8.getD m 0 : ℝ)) - (MB_M2L8 : ℝ) * (sAm : ℝ) =
        ∑ t ∈ Finset.range (m + 1), (((mA.getD t 0 : ℤ) - (MA_M2L8 : ℤ) : ℤ) : ℝ) * (m2lK8.getD (m - t) 0 : ℝ) := by
      have := congrArg (Int.cast (R := ℝ)) hunbias; push_cast at this ⊢; exact this
    have hS2R : (S : ℝ) = 2 * (S_HALF : ℝ) := by exact_mod_cast hS2
    have hDH_R : (dHalfList8.getD m 0 : ℝ) = (S_HALF : ℝ) * (m2lDens8.getD m 0 : ℝ) := by exact_mod_cast hDHalf
    have hSHR : (0 : ℝ) < (S_HALF : ℝ) := by exact_mod_cast hSHpos
    rw [hunbR, hDH_R]; dsimp only [U]; rw [hS2R]; field_simp [hSHR.ne', hdenR.ne']
  have hsum_exact : (S : ℝ) * sum_j =
      (∑ t ∈ Finset.range (m + 1), ((S : ℝ) * ((f8List.getD t 0 : ℝ) * (β ^ t * fM t))) * (m2lK8.getD (m - t) 0 : ℝ)) / (m2lDens8.getD m 0 : ℝ) := by
    rw [eq_div_iff hdenR.ne']
    have hIco : sum_j = ∑ t ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ (j + t - 1) / ((j + t : ℕ) : ℝ) * ((Nat.choose (j + t) j : ℕ) : ℝ) * (β ^ t * fM t) := by
      dsimp only [sum_j]
      refine Finset.sum_bij (fun k _ => k - j) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega
      · intro k1 hk1 k2 hk2 h; rw [Finset.mem_Ico] at hk1 hk2; omega
      · intro t ht; rw [Finset.mem_range] at ht; exact ⟨j + t, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk; rw [Finset.mem_Ico] at hk; simp only [show j + (k - j) = k by omega]
    rw [hIco, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t ht => ?_
    have htm : t ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    have hid := List.all_eq_true.mp hidAll t (List.mem_range.mpr (by omega))
    simp only [Bool.and_eq_true, beq_iff_eq] at hid
    have hkPos : (0 : ℝ) < ((j + t : ℕ) : ℝ) := by exact_mod_cast (show 0 < j + t by omega)
    have hR1 : (f8List.getD t 0 : ℝ) * (m2lK8.getD (m - t) 0 : ℝ) =
        (-1 : ℝ) ^ (j + t - 1) * (((Nat.choose (j + t) j : ℕ) : ℝ) * ((m2lDens8.getD m 0 / (j + t) : ℕ) : ℝ)) := by
      have := congrArg (Int.cast (R := ℝ)) hid.1; push_cast at this; exact this
    have hR2 : ((j + t : ℕ) : ℝ) * ((m2lDens8.getD m 0 / (j + t) : ℕ) : ℝ) = (m2lDens8.getD m 0 : ℝ) := by exact_mod_cast hid.2
    have hdiv_eq : ((m2lDens8.getD m 0 / (j + t) : ℕ) : ℝ) = (m2lDens8.getD m 0 : ℝ) / ((j + t : ℕ) : ℝ) := by
      rw [eq_div_iff hkPos.ne', mul_comm]; exact hR2
    rw [hdiv_eq] at hR1
    linear_combination (S : ℝ) * (β ^ t * fM t) * hR1.symm
  let Csum : ℝ := ∑ k ∈ Finset.Ico j 9, ((Nat.choose k j : ℕ) : ℝ) / (k : ℝ)
  have hU_err : |(S : ℝ) * sum_j - U| ≤ eM * Csum := by
    rw [hsum_exact]; dsimp only [U]
    rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hdenR, div_le_iff₀ hdenR]
    have htri : |∑ t ∈ Finset.range (m + 1),
        (((S : ℝ) * ((f8List.getD t 0 : ℝ) * (β ^ t * fM t))) * (m2lK8.getD (m - t) 0 : ℝ) -
         (((mA.getD t 0 : ℤ) - (MA_M2L8 : ℤ) : ℤ) : ℝ) * (m2lK8.getD (m - t) 0 : ℝ))| ≤
        ∑ t ∈ Finset.range (m + 1), eM * (((Nat.choose (j + t) j : ℕ) : ℝ) / ((j + t : ℕ) : ℝ) * (m2lDens8.getD m 0 : ℝ)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t ht => ?_)
      have htm : t ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      rw [← sub_mul, abs_mul]
      have h1 := mul_le_mul_of_nonneg_right (hA t (by omega)).2 (abs_nonneg (m2lK8.getD (m - t) 0 : ℝ))
      have hid := List.all_eq_true.mp hidAll t (List.mem_range.mpr (by omega))
      simp only [Bool.and_eq_true, beq_iff_eq] at hid
      have hkPos : (0 : ℝ) < ((j + t : ℕ) : ℝ) := by exact_mod_cast (show 0 < j + t by omega)
      have hR1 : (f8List.getD t 0 : ℝ) * (m2lK8.getD (m - t) 0 : ℝ) =
          (-1 : ℝ) ^ (j + t - 1) * (((Nat.choose (j + t) j : ℕ) : ℝ) * ((m2lDens8.getD m 0 / (j + t) : ℕ) : ℝ)) := by
        have := congrArg (Int.cast (R := ℝ)) hid.1; push_cast at this; exact this
      have hR2 : ((j + t : ℕ) : ℝ) * ((m2lDens8.getD m 0 / (j + t) : ℕ) : ℝ) = (m2lDens8.getD m 0 : ℝ) := by exact_mod_cast hid.2
      have habsK : (f8List.getD t 0 : ℝ) * |(m2lK8.getD (m - t) 0 : ℝ)| =
          ((Nat.choose (j + t) j : ℕ) : ℝ) / ((j + t : ℕ) : ℝ) * (m2lDens8.getD m 0 : ℝ) := by
        have hposF : (0 : ℝ) ≤ (f8List.getD t 0 : ℝ) := Nat.cast_nonneg _
        rw [← abs_of_nonneg hposF, ← abs_mul, hR1, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (by positivity)]
        have : ((m2lDens8.getD m 0 / (j + t) : ℕ) : ℝ) = (m2lDens8.getD m 0 : ℝ) / ((j + t : ℕ) : ℝ) := by
          rw [eq_div_iff hkPos.ne', mul_comm]; exact hR2
        rw [this]; ring
      calc |(S : ℝ) * ((f8List.getD t 0 : ℝ) * (β ^ t * fM t)) - (((mA.getD t 0 : ℤ) - (MA_M2L8 : ℤ) : ℤ) : ℝ)| * |(m2lK8.getD (m - t) 0 : ℝ)|
          ≤ (f8List.getD t 0 : ℝ) * eM * |(m2lK8.getD (m - t) 0 : ℝ)| := h1
        _ = eM * ((f8List.getD t 0 : ℝ) * |(m2lK8.getD (m - t) 0 : ℝ)|) := by ring
        _ = eM * (((Nat.choose (j + t) j : ℕ) : ℝ) / ((j + t : ℕ) : ℝ) * (m2lDens8.getD m 0 : ℝ)) := by rw [habsK]
    refine htri.trans (le_of_eq ?_)
    have hbij : ∑ t ∈ Finset.range (m + 1), ((Nat.choose (j + t) j : ℕ) : ℝ) / ((j + t : ℕ) : ℝ) = Csum := by
      dsimp only [Csum]
      refine Finset.sum_bij (fun t _ => j + t) ?_ ?_ ?_ ?_
      · intro t ht; rw [Finset.mem_range] at ht; rw [Finset.mem_Ico]; omega
      · intro t1 _ t2 _ h; omega
      · intro k hk; rw [Finset.mem_Ico] at hk; exact ⟨k - j, Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _; rfl
    rw [← hbij, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun _ _ => by ring
  have hwBN_le : (wBN : ℝ) / S ≤ (wBNc : ℝ) := by
    have hdm := Nat.div_add_mod (wBN + Sm1) S; have hlt := Nat.mod_lt (wBN + Sm1) S_pos
    have hSm1 : Sm1 + 1 = S := by decide
    have hle : wBN ≤ wBNc * S := by change wBN ≤ ((wBN + Sm1) / S) * S; rw [Nat.mul_comm] at hdm; omega
    rw [div_le_iff₀ Sr_pos]; exact_mod_cast hle
  have hsum_bnd : |(S : ℝ) * sum_j| ≤ (S : ℝ) * (wBNc : ℝ) * Csum := by
    rw [abs_mul, abs_of_pos Sr_pos]
    have h1 : |sum_j| ≤ ((wBN : ℝ) / S) * Csum := by
      dsimp only [sum_j, Csum]; rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
      have hk' := Finset.mem_Ico.mp hk
      rw [abs_mul, abs_mul, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
          abs_of_nonneg (Nat.cast_nonneg k), abs_of_nonneg (Nat.cast_nonneg _), abs_pow]
      have hbf : |β| ^ (k - j) * |fM (k - j)| ≤ (wBN : ℝ) / S :=
        (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg β) hβ1)).trans (hMabs (k - j) (by omega))
      have hck : 0 ≤ 1 / (k : ℝ) * ((Nat.choose k j : ℕ) : ℝ) := by positivity
      calc 1 / (k : ℝ) * ((Nat.choose k j : ℕ) : ℝ) * (|β| ^ (k - j) * |fM (k - j)|)
          ≤ 1 / (k : ℝ) * ((Nat.choose k j : ℕ) : ℝ) * ((wBN : ℝ) / S) := mul_le_mul_of_nonneg_left hbf hck
        _ = (wBN : ℝ) / S * (((Nat.choose k j : ℕ) : ℝ) / (k : ℝ)) := by ring
    have hC0 : 0 ≤ Csum := Finset.sum_nonneg fun _ _ => by positivity
    calc (S : ℝ) * |sum_j| ≤ (S : ℝ) * (((wBN : ℝ) / S) * Csum) := mul_le_mul_of_nonneg_left h1 Sr_pos.le
      _ ≤ (S : ℝ) * ((wBNc : ℝ) * Csum) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hwBN_le hC0) Sr_pos.le
      _ = (S : ℝ) * (wBNc : ℝ) * Csum := by ring
  have hsgn : (-2 : ℝ) * α ^ j = (if negTerm then (-1 : ℝ) else 1) * (2 * |α| ^ j) := by
    have hnt' : negTerm = if j % 2 == 0 then true else negB := hnt
    rw [hαSign, mul_pow, hnt']
    cases negB <;> by_cases hev : j % 2 = 0
    · obtain ⟨t, ht⟩ : ∃ t, j = 2 * t := ⟨j / 2, by omega⟩
      have h1 : (-1 : ℝ) ^ (2 * t) = 1 := by rw [pow_mul]; norm_num
      simp [ht, h1]
    · obtain ⟨t, ht⟩ : ∃ t, j = 2 * t + 1 := ⟨j / 2, by omega⟩
      have h1 : (-1 : ℝ) ^ (2 * t + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
      simp [ht, h1]
    · obtain ⟨t, ht⟩ : ∃ t, j = 2 * t := ⟨j / 2, by omega⟩; simp [ht]
    · obtain ⟨t, ht⟩ : ∃ t, j = 2 * t + 1 := ⟨j / 2, by omega⟩; simp [ht]
  have hsign1 : |(if negTerm then (-1 : ℝ) else 1)| = 1 := by cases negTerm <;> simp
  have haPow1 : (aPow : ℝ) / S ≤ 1 := haLo.trans (pow_le_one₀ (abs_nonneg α) hα1)
  have hcore : |(S : ℝ) * ((-2 : ℝ) * (α ^ j * sum_j)) -
      (if negTerm then (-1 : ℝ) else 1) * (2 * ((aPow : ℝ) / S) * U)| ≤
      2 * (eM + ((2 * j - 1 : ℕ) : ℝ) * (wBNc : ℝ)) * Csum := by
    have hrew : (S : ℝ) * ((-2 : ℝ) * (α ^ j * sum_j)) -
        (if negTerm then (-1 : ℝ) else 1) * (2 * ((aPow : ℝ) / S) * U) =
        (if negTerm then (-1 : ℝ) else 1) * (2 * ((|α| ^ j - (aPow : ℝ) / S) * ((S : ℝ) * sum_j) +
          ((aPow : ℝ) / S) * ((S : ℝ) * sum_j - U))) := by
      rw [show (S : ℝ) * ((-2 : ℝ) * (α ^ j * sum_j)) = ((-2 : ℝ) * α ^ j) * ((S : ℝ) * sum_j) by ring, hsgn]; ring
    rw [hrew, abs_mul, hsign1, one_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have t1 : |(|α| ^ j - (aPow : ℝ) / S) * ((S : ℝ) * sum_j)| ≤ ((2 * j - 1 : ℕ) : ℝ) * (wBNc : ℝ) * Csum := by
      rw [abs_mul, abs_of_nonneg (by linarith)]
      have hm1 := mul_le_mul haHi hsum_bnd (abs_nonneg _) (by positivity)
      have hsimp : (((2 * j - 1 : ℕ) : ℝ) / S) * ((S : ℝ) * (wBNc : ℝ) * Csum) =
          ((2 * j - 1 : ℕ) : ℝ) * (wBNc : ℝ) * Csum := by field_simp [Sr_pos.ne']
      linarith
    have t2 : |((aPow : ℝ) / S) * ((S : ℝ) * sum_j - U)| ≤ eM * Csum := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact (mul_le_of_le_one_left (abs_nonneg _) haPow1).trans hU_err
    have htri := abs_add_le ((|α| ^ j - (aPow : ℝ) / S) * ((S : ℝ) * sum_j)) (((aPow : ℝ) / S) * ((S : ℝ) * sum_j - U))
    linarith
  rw [hU_eq] at hstep
  have htri := abs_sub_le ((S : ℝ) * ((-2 : ℝ) * (α ^ j * sum_j)))
    ((if negTerm then (-1 : ℝ) else 1) * (2 * ((aPow : ℝ) / S) * U)) (dj : ℝ)
  linarith

theorem unpack8Panel1Int8_spec {a1 wBN : ℕ} {negB : Bool} {mA sAs : List ℕ}
    {r0 : Iv} {lTail res : List Iv} {α β eM : ℝ} {fM : ℕ → ℝ}
    (hmA : mA.length = 8) (hsALen : sAs.length = 8) (hlLen : lTail.length = 8)
    (heM0 : 0 ≤ eM)
    (hsA : ∀ m < 8, sAs.getD m 0 = ∑ u ∈ Finset.range (m + 1), mA.getD u 0)
    (hA : ∀ t < 8, mA.getD t 0 ≤ 2 * MA_M2L8 ∧
      |(S : ℝ) * ((f8List.getD t 0 : ℝ) * (β ^ t * fM t)) - (((mA.getD t 0 : ℤ) - (MA_M2L8 : ℤ) : ℤ) : ℝ)| ≤
        (f8List.getD t 0 : ℝ) * eM)
    (hβ1 : |β| ≤ 1) (hMabs : ∀ k ≤ 8, |fM k| ≤ (wBN : ℝ) / S)
    (hα1 : |α| ≤ 1) (hαSign : α = (if negB then 1 else -1) * |α|)
    (ha1Lo : (a1 : ℝ) / S ≤ |α|) (ha1Hi : |α| - (a1 : ℝ) / S ≤ 1 / (S : ℝ))
    (hunp : unpack8Panel1Int8 a1 negB (Nat.mul (packBase B_M2L8 mA) m2lPacked8) sAs r0 lTail = some res) :
    let wBNc := Nat.div (Nat.add wBN Sm1) S
    ∃ ds : ℕ → ℤ,
      res.length = 9 ∧
      res.getD 0 ivZero = r0 ∧
      (∀ j, 1 ≤ j → j ≤ 8 → res.getD j ivZero = ivShiftPoint (lTail.getD (j - 1) ivZero) (ds j)) ∧
      ∑ j ∈ Finset.Ico (1 : ℕ) 9,
        |(S : ℝ) * ((-2 : ℝ) * (α ^ j * ∑ k ∈ Finset.Ico j 9, (-1 : ℝ) ^ (k - 1) / (k : ℝ) *
          ((Nat.choose k j : ℕ) : ℝ) * (β ^ (k - j) * fM (k - j)))) - (ds j : ℝ)| ≤
        8 + 152 * eM + 870 * (wBNc : ℝ) := by
  intro wBNc
  obtain ⟨sA0, sA1, sA2, sA3, sA4, sA5, sA6, sA7, rfl⟩ :
      ∃ x0 x1 x2 x3 x4 x5 x6 x7, sAs = [x0, x1, x2, x3, x4, x5, x6, x7] := by
    cases sAs with | nil => simp at hsALen | cons x0 l =>
    cases l with | nil => simp at hsALen | cons x1 l =>
    cases l with | nil => simp at hsALen | cons x2 l =>
    cases l with | nil => simp at hsALen | cons x3 l =>
    cases l with | nil => simp at hsALen | cons x4 l =>
    cases l with | nil => simp at hsALen | cons x5 l =>
    cases l with | nil => simp at hsALen | cons x6 l =>
    cases l with | nil => simp at hsALen | cons x7 l =>
    cases l with | cons _ _ => simp at hsALen | nil => exact ⟨x0, x1, x2, x3, x4, x5, x6, x7, rfl⟩
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, rfl⟩ :
      ∃ x0 x1 x2 x3 x4 x5 x6 x7, lTail = [x0, x1, x2, x3, x4, x5, x6, x7] := by
    cases lTail with | nil => simp at hlLen | cons x0 l =>
    cases l with | nil => simp at hlLen | cons x1 l =>
    cases l with | nil => simp at hlLen | cons x2 l =>
    cases l with | nil => simp at hlLen | cons x3 l =>
    cases l with | nil => simp at hlLen | cons x4 l =>
    cases l with | nil => simp at hlLen | cons x5 l =>
    cases l with | nil => simp at hlLen | cons x6 l =>
    cases l with | nil => simp at hlLen | cons x7 l =>
    cases l with | cons _ _ => simp at hlLen | nil => exact ⟨x0, x1, x2, x3, x4, x5, x6, x7, rfl⟩
  unfold unpack8Panel1Int8 at hunp; dsimp only at hunp
  have hresEq := Option.some.inj hunp
  let pL0 := Nat.mul (packBase B_M2L8 mA) m2lPacked8
  let a2 := Nat.div (Nat.mul a1 a1) S; let a3 := Nat.div (Nat.mul a2 a1) S
  let a4 := Nat.div (Nat.mul a3 a1) S; let a5 := Nat.div (Nat.mul a4 a1) S
  let a6 := Nat.div (Nat.mul a5 a1) S; let a7 := Nat.div (Nat.mul a6 a1) S
  let a8 := Nat.div (Nat.mul a7 a1) S
  have hα0 : 0 ≤ |α| := abs_nonneg α
  have hp1 : (a1 : ℝ) / S ≤ |α| ^ 1 ∧ |α| ^ 1 - (a1 : ℝ) / S ≤ ((2 * 1 - 1 : ℕ) : ℝ) / (S : ℝ) :=
    ⟨by simpa only [pow_one] using ha1Lo, by simpa only [pow_one, show (2 * 1 - 1 : ℕ) = 1 from rfl, Nat.cast_one] using ha1Hi⟩
  have hp2 := nat_pow_lo_step hα0 hα1 ha1Lo ha1Hi hp1.1 hp1.2 (by omega)
  have hp3 := nat_pow_lo_step hα0 hα1 ha1Lo ha1Hi hp2.1 hp2.2 (by omega)
  have hp4 := nat_pow_lo_step hα0 hα1 ha1Lo ha1Hi hp3.1 hp3.2 (by omega)
  have hp5 := nat_pow_lo_step hα0 hα1 ha1Lo ha1Hi hp4.1 hp4.2 (by omega)
  have hp6 := nat_pow_lo_step hα0 hα1 ha1Lo ha1Hi hp5.1 hp5.2 (by omega)
  have hp7 := nat_pow_lo_step hα0 hα1 ha1Lo ha1Hi hp6.1 hp6.2 (by omega)
  have hp8 := nat_pow_lo_step hα0 hα1 ha1Lo ha1Hi hp7.1 hp7.2 (by omega)
  have hdiv_step : ∀ (x d k : ℕ), Nat.div (x / d ^ k) d = x / d ^ (k + 1) := fun x d k => by
    change (x / d ^ k) / d = x / d ^ (k + 1); rw [Nat.div_div_eq_div_mul, ← pow_succ]
  have hdiv0 : pL0 = pL0 / B_M2L8 ^ 0 := by simp
  have hdiv1 : Nat.div pL0 B_M2L8 = pL0 / B_M2L8 ^ 1 := by rw [pow_one]; rfl
  have hdiv2 : Nat.div (Nat.div pL0 B_M2L8) B_M2L8 = pL0 / B_M2L8 ^ 2 := by rw [hdiv1, hdiv_step]
  have hdiv3 : Nat.div (Nat.div (Nat.div pL0 B_M2L8) B_M2L8) B_M2L8 = pL0 / B_M2L8 ^ 3 := by rw [hdiv2, hdiv_step]
  have hdiv4 : Nat.div (Nat.div (Nat.div (Nat.div pL0 B_M2L8) B_M2L8) B_M2L8) B_M2L8 = pL0 / B_M2L8 ^ 4 := by rw [hdiv3, hdiv_step]
  have hdiv5 : Nat.div (Nat.div (Nat.div (Nat.div (Nat.div pL0 B_M2L8) B_M2L8) B_M2L8) B_M2L8) B_M2L8 = pL0 / B_M2L8 ^ 5 := by rw [hdiv4, hdiv_step]
  have hdiv6 : Nat.div (Nat.div (Nat.div (Nat.div (Nat.div (Nat.div pL0 B_M2L8) B_M2L8) B_M2L8) B_M2L8) B_M2L8) B_M2L8 = pL0 / B_M2L8 ^ 6 := by rw [hdiv5, hdiv_step]
  have hdiv7 : Nat.div (Nat.div (Nat.div (Nat.div (Nat.div (Nat.div (Nat.div pL0 B_M2L8) B_M2L8) B_M2L8) B_M2L8) B_M2L8) B_M2L8) B_M2L8 = pL0 / B_M2L8 ^ 7 := by rw [hdiv6, hdiv_step]
  let d8 := m2lStep1Int8 ((pL0 / B_M2L8 ^ 0) % B_M2L8) sA0 (cBiasList8.getD 0 0) a8 (dHalfList8.getD 0 0) true
  let d7 := m2lStep1Int8 ((pL0 / B_M2L8 ^ 1) % B_M2L8) sA1 (cBiasList8.getD 1 0) a7 (dHalfList8.getD 1 0) negB
  let d6 := m2lStep1Int8 ((pL0 / B_M2L8 ^ 2) % B_M2L8) sA2 (cBiasList8.getD 2 0) a6 (dHalfList8.getD 2 0) true
  let d5 := m2lStep1Int8 ((pL0 / B_M2L8 ^ 3) % B_M2L8) sA3 (cBiasList8.getD 3 0) a5 (dHalfList8.getD 3 0) negB
  let d4 := m2lStep1Int8 ((pL0 / B_M2L8 ^ 4) % B_M2L8) sA4 (cBiasList8.getD 4 0) a4 (dHalfList8.getD 4 0) true
  let d3 := m2lStep1Int8 ((pL0 / B_M2L8 ^ 5) % B_M2L8) sA5 (cBiasList8.getD 5 0) a3 (dHalfList8.getD 5 0) negB
  let d2 := m2lStep1Int8 ((pL0 / B_M2L8 ^ 6) % B_M2L8) sA6 (cBiasList8.getD 6 0) a2 (dHalfList8.getD 6 0) true
  let d1 := m2lStep1Int8 ((pL0 / B_M2L8 ^ 7) % B_M2L8) sA7 (cBiasList8.getD 7 0) a1 (dHalfList8.getD 7 0) negB
  let ds : ℕ → ℤ := fun j => match j with
    | 1 => d1 | 2 => d2 | 3 => d3 | 4 => d4 | 5 => d5 | 6 => d6 | 7 => d7 | 8 => d8 | _ => 0
  have hresList : res = [r0, ivShiftPoint l1 d1, ivShiftPoint l2 d2, ivShiftPoint l3 d3, ivShiftPoint l4 d4,
      ivShiftPoint l5 d5, ivShiftPoint l6 d6, ivShiftPoint l7 d7, ivShiftPoint l8 d8] := by
    rw [← hresEq]; dsimp only [d1, d2, d3, d4, d5, d6, d7, d8, cBiasList8, dHalfList8, List.getD_cons_zero, List.getD_cons_succ]
    rw [← hdiv7, ← hdiv6, ← hdiv5, ← hdiv4, ← hdiv3, ← hdiv2, ← hdiv1, ← hdiv0]; rfl
  refine ⟨ds, by rw [hresList]; rfl, by rw [hresList]; rfl, ?_, ?_⟩
  · intro j hj1 hj8; rw [hresList]; interval_cases j <;> rfl
  · have hb8 := m2l_conv_step8_bound (m := 0) (aPow := a8) (negB := negB) (negTerm := true) (by omega) hmA heM0 hA hβ1 hMabs hα1 hαSign hp8.1 hp8.2 rfl
    have hb7 := m2l_conv_step8_bound (m := 1) (aPow := a7) (negB := negB) (negTerm := negB) (by omega) hmA heM0 hA hβ1 hMabs hα1 hαSign hp7.1 hp7.2 rfl
    have hb6 := m2l_conv_step8_bound (m := 2) (aPow := a6) (negB := negB) (negTerm := true) (by omega) hmA heM0 hA hβ1 hMabs hα1 hαSign hp6.1 hp6.2 rfl
    have hb5 := m2l_conv_step8_bound (m := 3) (aPow := a5) (negB := negB) (negTerm := negB) (by omega) hmA heM0 hA hβ1 hMabs hα1 hαSign hp5.1 hp5.2 rfl
    have hb4 := m2l_conv_step8_bound (m := 4) (aPow := a4) (negB := negB) (negTerm := true) (by omega) hmA heM0 hA hβ1 hMabs hα1 hαSign hp4.1 hp4.2 rfl
    have hb3 := m2l_conv_step8_bound (m := 5) (aPow := a3) (negB := negB) (negTerm := negB) (by omega) hmA heM0 hA hβ1 hMabs hα1 hαSign hp3.1 hp3.2 rfl
    have hb2 := m2l_conv_step8_bound (m := 6) (aPow := a2) (negB := negB) (negTerm := true) (by omega) hmA heM0 hA hβ1 hMabs hα1 hαSign hp2.1 hp2.2 rfl
    have hb1 := m2l_conv_step8_bound (m := 7) (aPow := a1) (negB := negB) (negTerm := negB) (by omega) hmA heM0 hA hβ1 hMabs hα1 hαSign hp1.1 hp1.2 rfl
    have hs0 : ∑ u ∈ Finset.range 1, mA.getD u 0 = sA0 := (hsA 0 (by omega)).symm
    have hs1 : ∑ u ∈ Finset.range 2, mA.getD u 0 = sA1 := (hsA 1 (by omega)).symm
    have hs2 : ∑ u ∈ Finset.range 3, mA.getD u 0 = sA2 := (hsA 2 (by omega)).symm
    have hs3 : ∑ u ∈ Finset.range 4, mA.getD u 0 = sA3 := (hsA 3 (by omega)).symm
    have hs4 : ∑ u ∈ Finset.range 5, mA.getD u 0 = sA4 := (hsA 4 (by omega)).symm
    have hs5 : ∑ u ∈ Finset.range 6, mA.getD u 0 = sA5 := (hsA 5 (by omega)).symm
    have hs6 : ∑ u ∈ Finset.range 7, mA.getD u 0 = sA6 := (hsA 6 (by omega)).symm
    have hs7 : ∑ u ∈ Finset.range 8, mA.getD u 0 = sA7 := (hsA 7 (by omega)).symm
    dsimp only at hb1 hb2 hb3 hb4 hb5 hb6 hb7 hb8
    rw [hs0] at hb8; rw [hs1] at hb7; rw [hs2] at hb6; rw [hs3] at hb5
    rw [hs4] at hb4; rw [hs5] at hb3; rw [hs6] at hb2; rw [hs7] at hb1
    have hsum1 : ∑ j ∈ Finset.Ico (1 : ℕ) 9,
        |(S : ℝ) * ((-2 : ℝ) * (α ^ j * ∑ k ∈ Finset.Ico j 9, (-1 : ℝ) ^ (k - 1) / (k : ℝ) *
          ((Nat.choose k j : ℕ) : ℝ) * (β ^ (k - j) * fM (k - j)))) - (ds j : ℝ)| ≤
        ∑ j ∈ Finset.Ico (1 : ℕ) 9, (1 + 2 * (eM + ((2 * j - 1 : ℕ) : ℝ) * (wBNc : ℝ)) *
          ∑ k ∈ Finset.Ico j 9, ((Nat.choose k j : ℕ) : ℝ) / (k : ℝ)) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj' := Finset.mem_Ico.mp hj; have hj1 := hj'.1; have hj8 := hj'.2
      interval_cases j
      · exact hb1
      · exact hb2
      · exact hb3
      · exact hb4
      · exact hb5
      · exact hb6
      · exact hb7
      · exact hb8
    have hsplit : ∑ j ∈ Finset.Ico (1 : ℕ) 9, (1 + 2 * (eM + ((2 * j - 1 : ℕ) : ℝ) * (wBNc : ℝ)) *
          ∑ k ∈ Finset.Ico j 9, ((Nat.choose k j : ℕ) : ℝ) / (k : ℝ)) =
        8 + 2 * eM * (∑ j ∈ Finset.Ico 1 9, ∑ k ∈ Finset.Ico j 9, ((Nat.choose k j : ℕ) : ℝ) / (k : ℝ)) +
        2 * (wBNc : ℝ) * (∑ j ∈ Finset.Ico 1 9, ((2 * j - 1 : ℕ) : ℝ) * ∑ k ∈ Finset.Ico j 9, ((Nat.choose k j : ℕ) : ℝ) / (k : ℝ)) := by
      have hterm : ∀ j : ℕ, 1 + 2 * (eM + ((2 * j - 1 : ℕ) : ℝ) * (wBNc : ℝ)) *
            (∑ k ∈ Finset.Ico j 9, ((Nat.choose k j : ℕ) : ℝ) / (k : ℝ)) =
          1 + (2 * eM) * (∑ k ∈ Finset.Ico j 9, ((Nat.choose k j : ℕ) : ℝ) / (k : ℝ)) +
          (2 * (wBNc : ℝ)) * (((2 * j - 1 : ℕ) : ℝ) * ∑ k ∈ Finset.Ico j 9, ((Nat.choose k j : ℕ) : ℝ) / (k : ℝ)) :=
        fun j => by ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
      norm_num
    obtain ⟨hS1, hS2⟩ := step2_k8_err_sums_ok
    have hwBNc0 : (0 : ℝ) ≤ (wBNc : ℝ) := Nat.cast_nonneg _
    have hm1 := mul_le_mul_of_nonneg_left hS1 (by linarith : 0 ≤ 2 * eM)
    have hm2 := mul_le_mul_of_nonneg_left hS2 (by linarith : 0 ≤ 2 * (wBNc : ℝ))
    rw [hsplit] at hsum1; linarith

theorem tail9_full_analytic_bound {wBN : ℕ} {α β ρ u : ℝ} {fM : ℕ → ℝ}
    (hu : |u| ≤ 1) (hρEq : |α| + |β| = ρ) (hρ1 : ρ < 1)
    (hMabs : ∀ k ≤ 14, |fM k| ≤ (wBN : ℝ) / S) :
    let c0_14 : ℝ := ∑ k ∈ Finset.range 14, (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) * (β ^ (k + 1) * fM (k + 1))
    let c0_8 : ℝ := ∑ k ∈ Finset.range 8, (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) * (β ^ (k + 1) * fM (k + 1))
    let cj14 : ℕ → ℝ := fun j => α ^ j * ∑ k ∈ Finset.Ico j 15, (-1 : ℝ) ^ (k - 1) / (k : ℝ) * ((Nat.choose k j : ℕ) : ℝ) * (β ^ (k - j) * fM (k - j))
    let cj8 : ℕ → ℝ := fun j => α ^ j * ∑ k ∈ Finset.Ico j 9, (-1 : ℝ) ^ (k - 1) / (k : ℝ) * ((Nat.choose k j : ℕ) : ℝ) * (β ^ (k - j) * fM (k - j))
    |(c0_14 - c0_8) + (∑ j ∈ Finset.Ico (1 : ℕ) 15, cj14 j * u ^ j - ∑ j ∈ Finset.Ico (1 : ℕ) 9, cj8 j * u ^ j)| +
      ((wBN : ℝ) / S) * (ρ ^ 15 / (((15 : ℕ) : ℝ) * (1 - ρ))) ≤
    ((wBN : ℝ) / S) * (ρ ^ 9 / (((9 : ℕ) : ℝ) * (1 - ρ))) := by
  intro c0_14 c0_8 cj14 cj8
  have hw0 : 0 ≤ (wBN : ℝ) / S := div_nonneg (Nat.cast_nonneg _) Sr_pos.le
  have hρ0 : 0 ≤ ρ := by rw [← hρEq]; positivity
  have h1m : 0 < 1 - ρ := by linarith
  have hdiffEq : (c0_14 - c0_8) + (∑ j ∈ Finset.Ico (1 : ℕ) 15, cj14 j * u ^ j - ∑ j ∈ Finset.Ico (1 : ℕ) 9, cj8 j * u ^ j) =
      ∑ k ∈ Finset.Ico (9 : ℕ) 15, (-1 : ℝ) ^ (k - 1) / (k : ℝ) *
        ∑ j ∈ Finset.range (k + 1), ((Nat.choose k j : ℕ) : ℝ) * ((α * u) ^ j * β ^ (k - j) * fM (k - j)) := by
    have hc0 : c0_14 - c0_8 = ∑ k ∈ Finset.Ico (9 : ℕ) 15, (-1 : ℝ) ^ (k - 1) / (k : ℝ) * (β ^ k * fM k) := by
      dsimp only [c0_14, c0_8]
      have hsp : ∑ k ∈ Finset.range 14, (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) * (β ^ (k + 1) * fM (k + 1)) =
          (∑ k ∈ Finset.range 8, (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) * (β ^ (k + 1) * fM (k + 1))) +
          ∑ k ∈ Finset.Ico 8 14, (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) * (β ^ (k + 1) * fM (k + 1)) := by
        have hr : ∀ n : ℕ, Finset.range n = Finset.Ico 0 n := fun n => (Nat.Ico_zero_eq_range n).symm
        rw [hr 14, hr 8]
        exact (Finset.sum_Ico_consecutive _ (by omega) (by omega)).symm
      rw [hsp, add_sub_cancel_left]
      refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Ico] at hk ⊢; omega
      · intro k1 _ k2 _ h; omega
      · intro m hm; rw [Finset.mem_Ico] at hm; exact ⟨m - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k _; simp only [Nat.add_sub_cancel]
    have hsplitJ : ∑ j ∈ Finset.Ico (1 : ℕ) 15, cj14 j * u ^ j - ∑ j ∈ Finset.Ico (1 : ℕ) 9, cj8 j * u ^ j =
        ∑ j ∈ Finset.Ico (1 : ℕ) 15, ∑ k ∈ Finset.Ico (max j 9) 15,
          (-1 : ℝ) ^ (k - 1) / (k : ℝ) * ((Nat.choose k j : ℕ) : ℝ) * ((α * u) ^ j * β ^ (k - j) * fM (k - j)) := by
      have h14sp : ∑ j ∈ Finset.Ico (1 : ℕ) 15, cj14 j * u ^ j =
          (∑ j ∈ Finset.Ico (1 : ℕ) 9, cj14 j * u ^ j) + ∑ j ∈ Finset.Ico (9 : ℕ) 15, cj14 j * u ^ j :=
        (Finset.sum_Ico_consecutive _ (by omega) (by omega)).symm
      have hsub1 : ∑ j ∈ Finset.Ico (1 : ℕ) 9, cj14 j * u ^ j - ∑ j ∈ Finset.Ico (1 : ℕ) 9, cj8 j * u ^ j =
          ∑ j ∈ Finset.Ico (1 : ℕ) 9, ∑ k ∈ Finset.Ico (9 : ℕ) 15,
            (-1 : ℝ) ^ (k - 1) / (k : ℝ) * ((Nat.choose k j : ℕ) : ℝ) * ((α * u) ^ j * β ^ (k - j) * fM (k - j)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj' := Finset.mem_Ico.mp hj
        dsimp only [cj14, cj8]
        have hsp : ∑ k ∈ Finset.Ico j 15, (-1 : ℝ) ^ (k - 1) / (k : ℝ) * ((Nat.choose k j : ℕ) : ℝ) * (β ^ (k - j) * fM (k - j)) =
            (∑ k ∈ Finset.Ico j 9, (-1 : ℝ) ^ (k - 1) / (k : ℝ) * ((Nat.choose k j : ℕ) : ℝ) * (β ^ (k - j) * fM (k - j))) +
            ∑ k ∈ Finset.Ico (9 : ℕ) 15, (-1 : ℝ) ^ (k - 1) / (k : ℝ) * ((Nat.choose k j : ℕ) : ℝ) * (β ^ (k - j) * fM (k - j)) :=
          (Finset.sum_Ico_consecutive _ (by omega) (by omega)).symm
        rw [hsp, mul_add, add_mul, add_sub_cancel_left, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by rw [mul_pow]; ring
      have hhi : ∑ j ∈ Finset.Ico (9 : ℕ) 15, cj14 j * u ^ j =
          ∑ j ∈ Finset.Ico (9 : ℕ) 15, ∑ k ∈ Finset.Ico j 15,
            (-1 : ℝ) ^ (k - 1) / (k : ℝ) * ((Nat.choose k j : ℕ) : ℝ) * ((α * u) ^ j * β ^ (k - j) * fM (k - j)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [cj14]; rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by rw [mul_pow]; ring
      have hrhsSp : ∑ j ∈ Finset.Ico (1 : ℕ) 15, ∑ k ∈ Finset.Ico (max j 9) 15,
            (-1 : ℝ) ^ (k - 1) / (k : ℝ) * ((Nat.choose k j : ℕ) : ℝ) * ((α * u) ^ j * β ^ (k - j) * fM (k - j)) =
          (∑ j ∈ Finset.Ico (1 : ℕ) 9, ∑ k ∈ Finset.Ico (9 : ℕ) 15,
            (-1 : ℝ) ^ (k - 1) / (k : ℝ) * ((Nat.choose k j : ℕ) : ℝ) * ((α * u) ^ j * β ^ (k - j) * fM (k - j))) +
          ∑ j ∈ Finset.Ico (9 : ℕ) 15, ∑ k ∈ Finset.Ico j 15,
            (-1 : ℝ) ^ (k - 1) / (k : ℝ) * ((Nat.choose k j : ℕ) : ℝ) * ((α * u) ^ j * β ^ (k - j) * fM (k - j)) := by
        rw [← Finset.sum_Ico_consecutive _ (show 1 ≤ 9 by omega) (show 9 ≤ 15 by omega)]
        have hL : ∑ j ∈ Finset.Ico (1 : ℕ) 9, ∑ k ∈ Finset.Ico (max j 9) 15,
              (-1 : ℝ) ^ (k - 1) / (k : ℝ) * ((Nat.choose k j : ℕ) : ℝ) * ((α * u) ^ j * β ^ (k - j) * fM (k - j)) =
            ∑ j ∈ Finset.Ico (1 : ℕ) 9, ∑ k ∈ Finset.Ico (9 : ℕ) 15,
              (-1 : ℝ) ^ (k - 1) / (k : ℝ) * ((Nat.choose k j : ℕ) : ℝ) * ((α * u) ^ j * β ^ (k - j) * fM (k - j)) :=
          Finset.sum_congr rfl fun j hj => by rw [max_eq_right (by have := (Finset.mem_Ico.mp hj).2; omega)]
        have hR : ∑ j ∈ Finset.Ico (9 : ℕ) 15, ∑ k ∈ Finset.Ico (max j 9) 15,
              (-1 : ℝ) ^ (k - 1) / (k : ℝ) * ((Nat.choose k j : ℕ) : ℝ) * ((α * u) ^ j * β ^ (k - j) * fM (k - j)) =
            ∑ j ∈ Finset.Ico (9 : ℕ) 15, ∑ k ∈ Finset.Ico j 15,
              (-1 : ℝ) ^ (k - 1) / (k : ℝ) * ((Nat.choose k j : ℕ) : ℝ) * ((α * u) ^ j * β ^ (k - j) * fM (k - j)) :=
          Finset.sum_congr rfl fun j hj => by rw [max_eq_left (by have := (Finset.mem_Ico.mp hj).1; omega)]
        rw [hL, hR]
      rw [h14sp, add_sub_right_comm, hsub1, hhi, hrhsSp]
    rw [hc0, hsplitJ]
    have hswap : ∑ j ∈ Finset.Ico (1 : ℕ) 15, ∑ k ∈ Finset.Ico (max j 9) 15,
          (-1 : ℝ) ^ (k - 1) / (k : ℝ) * ((Nat.choose k j : ℕ) : ℝ) * ((α * u) ^ j * β ^ (k - j) * fM (k - j)) =
        ∑ k ∈ Finset.Ico (9 : ℕ) 15, ∑ j ∈ Finset.Ico (1 : ℕ) (k + 1),
          (-1 : ℝ) ^ (k - 1) / (k : ℝ) * ((Nat.choose k j : ℕ) : ℝ) * ((α * u) ^ j * β ^ (k - j) * fM (k - j)) := by
      have h1 : ∀ j ∈ Finset.Ico (1 : ℕ) 15,
          ∑ k ∈ Finset.Ico (max j 9) 15, (-1 : ℝ) ^ (k - 1) / (k : ℝ) * ((Nat.choose k j : ℕ) : ℝ) * ((α * u) ^ j * β ^ (k - j) * fM (k - j)) =
          ∑ k ∈ Finset.Ico (9 : ℕ) 15, if j ≤ k then (-1 : ℝ) ^ (k - 1) / (k : ℝ) * ((Nat.choose k j : ℕ) : ℝ) * ((α * u) ^ j * β ^ (k - j) * fM (k - j)) else 0 := by
        intro j hj; rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ => rfl
        ext k; simp only [Finset.mem_Ico, Finset.mem_filter]; omega
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ => rfl
      ext j; simp only [Finset.mem_Ico, Finset.mem_filter]; have := Finset.mem_Ico.mp hk; omega
    rw [hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.sum_range_succ', Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, one_mul, Nat.sub_zero, mul_add, add_comm]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Ico] at hj; rw [Finset.mem_range]; omega
    · intro j1 hj1 j2 hj2 h; rw [Finset.mem_Ico] at hj1 hj2; omega
    · intro x hx; rw [Finset.mem_range] at hx; exact ⟨x + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj; rw [Finset.mem_Ico] at hj; rw [show j - 1 + 1 = j by omega]; ring
  rw [hdiffEq]
  have hdrop : |∑ k ∈ Finset.Ico (9 : ℕ) 15, (-1 : ℝ) ^ (k - 1) / (k : ℝ) *
        ∑ j ∈ Finset.range (k + 1), ((Nat.choose k j : ℕ) : ℝ) * ((α * u) ^ j * β ^ (k - j) * fM (k - j))| ≤
      ((wBN : ℝ) / S) * (1 / 9 * ∑ k ∈ Finset.Ico (9 : ℕ) 15, ρ ^ k) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    have hk' := Finset.mem_Ico.mp hk
    rw [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_nonneg (Nat.cast_nonneg k)]
    have hk9 : (1 : ℝ) / (k : ℝ) ≤ 1 / 9 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hk'.1)
    have hinner : |∑ j ∈ Finset.range (k + 1), ((Nat.choose k j : ℕ) : ℝ) * ((α * u) ^ j * β ^ (k - j) * fM (k - j))| ≤
        ((wBN : ℝ) / S) * ρ ^ k := by
      have h1 : |∑ j ∈ Finset.range (k + 1), ((Nat.choose k j : ℕ) : ℝ) * ((α * u) ^ j * β ^ (k - j) * fM (k - j))| ≤
          ((wBN : ℝ) / S) * ∑ j ∈ Finset.range (k + 1), ((Nat.choose k j : ℕ) : ℝ) * (|α| ^ j * |β| ^ (k - j)) := by
        rw [Finset.mul_sum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
        have hj' := Finset.mem_range.mp hj
        rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg _)]
        have hau : (|α| * |u|) ^ j ≤ |α| ^ j := pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right (abs_nonneg _) hu) j
        have hm := mul_le_mul (mul_le_mul_of_nonneg_right hau (pow_nonneg (abs_nonneg β) (k - j))) (hMabs (k - j) (by omega)) (abs_nonneg (fM (k - j))) (by positivity)
        have h2 := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) (Nat.choose k j))
        linarith
      have hbin : ∑ j ∈ Finset.range (k + 1), ((Nat.choose k j : ℕ) : ℝ) * (|α| ^ j * |β| ^ (k - j)) = ρ ^ k := by
        rw [← hρEq, add_pow]
        refine Finset.sum_congr rfl fun j _ => by ring
      rwa [hbin] at h1
    have hm := mul_le_mul hk9 hinner (abs_nonneg _) (by norm_num)
    linarith
  have hgeom : (1 / 9 : ℝ) * ∑ k ∈ Finset.Ico (9 : ℕ) 15, ρ ^ k + ρ ^ 15 / (((15 : ℕ) : ℝ) * (1 - ρ)) ≤
      ρ ^ 9 / (((9 : ℕ) : ℝ) * (1 - ρ)) := by
    have h15 : ρ ^ 15 / (((15 : ℕ) : ℝ) * (1 - ρ)) ≤ ρ ^ 15 / (9 * (1 - ρ)) := by
      apply div_le_div_of_nonneg_left (pow_nonneg hρ0 15) (by positivity)
      have : (9 : ℝ) ≤ ((15 : ℕ) : ℝ) := by norm_num
      nlinarith
    have htele : (1 - ρ) * ∑ k ∈ Finset.Ico (9 : ℕ) 15, ρ ^ k = ρ ^ 9 - ρ ^ 15 := by
      have h1 : Finset.Ico (9 : ℕ) 15 = {9, 10, 11, 12, 13, 14} := by decide
      rw [h1]; simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        Nat.reduceEqDiff, or_self, not_false_eq_true]; ring
    have hsumEq : (1 / 9 : ℝ) * ∑ k ∈ Finset.Ico (9 : ℕ) 15, ρ ^ k = (ρ ^ 9 - ρ ^ 15) / (9 * (1 - ρ)) := by
      rw [eq_div_iff (by positivity : (9 : ℝ) * (1 - ρ) ≠ 0)]
      linear_combination (1 : ℝ) * htele
    have h9eq : ρ ^ 9 / (((9 : ℕ) : ℝ) * (1 - ρ)) = (ρ ^ 9 - ρ ^ 15) / (9 * (1 - ρ)) + ρ ^ 15 / (9 * (1 - ρ)) := by
      norm_num; field_simp [h1m.ne']; ring
    linarith
  have hmul := mul_le_mul_of_nonneg_left hgeom hw0
  linarith

end Trace86.Fmm

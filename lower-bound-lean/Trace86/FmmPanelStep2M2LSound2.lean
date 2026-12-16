module

public import Trace86.FmmPanelStep2M2LSound3
import Trace86.FmmM2M1NatSound

@[expose] public section

open MeasureTheory Set Real AuxCore

namespace Trace86.Fmm

private lemma log_bias_128 : LOG_BIAS = 128 * S := by decide

private lemma nat_mul_comm2 (a b : ℕ) : Nat.mul a b = Nat.mul b a := Nat.mul_comm a b

private lemma list_eq_8 {α : Type*} {l : List α} (h : l.length = 8) :
    ∃ x0 x1 x2 x3 x4 x5 x6 x7, l = [x0, x1, x2, x3, x4, x5, x6, x7] := by
  cases l with | nil => simp at h | cons x0 l =>
  cases l with | nil => simp at h | cons x1 l =>
  cases l with | nil => simp at h | cons x2 l =>
  cases l with | nil => simp at h | cons x3 l =>
  cases l with | nil => simp at h | cons x4 l =>
  cases l with | nil => simp at h | cons x5 l =>
  cases l with | nil => simp at h | cons x6 l =>
  cases l with | nil => simp at h | cons x7 l =>
  cases l with | cons _ _ => simp at h | nil =>
  exact ⟨x0, x1, x2, x3, x4, x5, x6, x7, rfl⟩

private lemma list_eq_14_s2 {α : Type*} {l : List α} (h : l.length = 14) :
    ∃ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13,
      l = [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13] := by
  cases l with | nil => simp at h | cons x0 l =>
  cases l with | nil => simp at h | cons x1 l =>
  cases l with | nil => simp at h | cons x2 l =>
  cases l with | nil => simp at h | cons x3 l =>
  cases l with | nil => simp at h | cons x4 l =>
  cases l with | nil => simp at h | cons x5 l =>
  cases l with | nil => simp at h | cons x6 l =>
  cases l with | nil => simp at h | cons x7 l =>
  cases l with | nil => simp at h | cons x8 l =>
  cases l with | nil => simp at h | cons x9 l =>
  cases l with | nil => simp at h | cons x10 l =>
  cases l with | nil => simp at h | cons x11 l =>
  cases l with | nil => simp at h | cons x12 l =>
  cases l with | nil => simp at h | cons x13 l =>
  cases l with | cons _ _ => simp at h | nil =>
  exact ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, rfl⟩

private lemma ivShiftPoint_inIv {v : ℝ} {x : Iv} {d : ℤ} (hx : InIv v x) :
    InIv (v + (d : ℝ) / S) (ivShiftPoint x d) := by
  rcases hx with ⟨h1, h2⟩
  dsimp only [InIv, ivShiftPoint]
  rw [mul_add, mul_div_cancel₀ _ Sr_pos.ne']
  change ((x.1 + d : ℤ) : ℝ) ≤ _ ∧ _ ≤ ((x.2 + d : ℤ) : ℝ)
  push_cast; exact ⟨by linarith, by linarith⟩

private lemma panelTail15Nat_bound2 {wBN rhoHi : ℕ} {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρHi : ρ ≤ (rhoHi : ℝ) / (S : ℝ)) (hrhoLt : rhoHi < S) :
    (S : ℝ) * (((wBN : ℝ) / S) * (ρ ^ 15 / (((15 : ℕ) : ℝ) * (1 - ρ)))) ≤
      (panelTail15Nat wBN rhoHi : ℝ) := by
  delta panelTail15Nat
  rw [Nat.ble_eq.mpr hrhoLt.le]; dsimp only
  let rp2 := Nat.div (Nat.add (Nat.mul rhoHi rhoHi) Sm1) S
  let rp3 := Nat.div (Nat.add (Nat.mul rp2 rhoHi) Sm1) S
  let rp6 := Nat.div (Nat.add (Nat.mul rp3 rp3) Sm1) S
  let rp12 := Nat.div (Nat.add (Nat.mul rp6 rp6) Sm1) S
  let rp15 := Nat.div (Nat.add (Nat.mul rp12 rp3) Sm1) S
  have hrp2 : ρ ^ 2 ≤ (rp2 : ℝ) / S := by rw [pow_two]; exact nat_pow_mul_hi hρ0 hρ0 hρHi hρHi
  have hrp3 : ρ ^ 3 ≤ (rp3 : ℝ) / S := by rw [pow_succ]; exact nat_pow_mul_hi (pow_nonneg hρ0 2) hρ0 hrp2 hρHi
  have hrp6 : ρ ^ 6 ≤ (rp6 : ℝ) / S := by rw [show (6 : ℕ) = 3 + 3 from rfl, pow_add]; exact nat_pow_mul_hi (pow_nonneg hρ0 3) (pow_nonneg hρ0 3) hrp3 hrp3
  have hrp12 : ρ ^ 12 ≤ (rp12 : ℝ) / S := by rw [show (12 : ℕ) = 6 + 6 from rfl, pow_add]; exact nat_pow_mul_hi (pow_nonneg hρ0 6) (pow_nonneg hρ0 6) hrp6 hrp6
  have hrp15 : ρ ^ 15 ≤ (rp15 : ℝ) / S := by rw [show (15 : ℕ) = 12 + 3 from rfl, pow_add]; exact nat_pow_mul_hi (pow_nonneg hρ0 12) (pow_nonneg hρ0 3) hrp12 hrp3
  let wr := Nat.div (Nat.add (Nat.mul wBN rp15) Sm1) S
  let tDen := Nat.mul 15 (Nat.sub S rhoHi)
  let tail := Nat.div (Nat.add (Nat.mul wr S) (Nat.sub tDen 1)) tDen
  have hwr : ((wBN : ℝ) / S) * ρ ^ 15 ≤ (wr : ℝ) / S :=
    nat_pow_mul_hi (div_nonneg (Nat.cast_nonneg _) Sr_pos.le) (pow_nonneg hρ0 15) le_rfl hrp15
  have h1mPos : 0 < Nat.sub S rhoHi := by change 0 < S - rhoHi; omega
  have htDenPos : 0 < tDen := Nat.mul_pos (by omega) h1mPos
  have htDenR : (0 : ℝ) < (tDen : ℝ) := by exact_mod_cast htDenPos
  have h1mCast : ((Nat.sub S rhoHi : ℕ) : ℝ) = (S : ℝ) - (rhoHi : ℝ) := by
    change ((S - rhoHi : ℕ) : ℝ) = _; rw [Nat.cast_sub hrhoLt.le]
  have h1mLe : (S : ℝ) - (rhoHi : ℝ) ≤ (S : ℝ) * (1 - ρ) := by
    have := (le_div_iff₀ Sr_pos).mp hρHi; linarith
  have h1mRPos : (0 : ℝ) < (S : ℝ) - (rhoHi : ℝ) := by rw [← h1mCast]; exact_mod_cast h1mPos
  have htDenLe : (tDen : ℝ) ≤ (15 : ℝ) * ((S : ℝ) * (1 - ρ)) := by
    change ((15 * Nat.sub S rhoHi : ℕ) : ℝ) ≤ _; rw [Nat.cast_mul, h1mCast]
    exact mul_le_mul_of_nonneg_left h1mLe (by positivity)
  have hceil : ((wr * S : ℕ) : ℝ) ≤ (tail : ℝ) * (tDen : ℝ) := by
    exact_mod_cast (show wr * S ≤ tail * tDen by
      change wr * S ≤ ((wr * S + (tDen - 1)) / tDen) * tDen
      have hdm := Nat.div_add_mod (wr * S + (tDen - 1)) tDen
      have hlt := Nat.mod_lt (wr * S + (tDen - 1)) htDenPos
      rw [Nat.mul_comm] at hdm; omega)
  have h1mρPos : 0 < 1 - ρ := by
    have : (0 : ℝ) < (S : ℝ) * (1 - ρ) := lt_of_lt_of_le h1mRPos h1mLe; nlinarith [Sr_pos]
  have hStep1 : (S : ℝ) * (((wBN : ℝ) / S) * (ρ ^ 15 / (((15 : ℕ) : ℝ) * (1 - ρ)))) ≤
      ((wr : ℝ) * (S : ℝ)) / (tDen : ℝ) := by
    have hlhs : (S : ℝ) * (((wBN : ℝ) / S) * (ρ ^ 15 / (((15 : ℕ) : ℝ) * (1 - ρ)))) =
        (((wBN : ℝ) / S) * ρ ^ 15 * (S : ℝ)) * (S : ℝ) / ((15 : ℝ) * ((S : ℝ) * (1 - ρ))) := by
      push_cast; field_simp [Sr_pos.ne', h1mρPos.ne']
    rw [hlhs]
    have hnum : ((wBN : ℝ) / S) * ρ ^ 15 * (S : ℝ) ≤ (wr : ℝ) := (le_div_iff₀ Sr_pos).mp hwr
    exact div_le_div₀ (mul_nonneg (Nat.cast_nonneg wr) Sr_pos.le)
      (mul_le_mul_of_nonneg_right hnum Sr_pos.le) htDenR htDenLe
  exact hStep1.trans ((div_le_iff₀ htDenR).mpr (by push_cast at hceil; linarith))

private lemma m2l_conv_step_bound {m aPow wBN : ℕ} {negB negTerm : Bool}
    {mA : List ℕ} {α β eM : ℝ} {fM : ℕ → ℝ}
    (hm : m < 14) (hmA : mA.length = 14) (_heM0 : 0 ≤ eM)
    (hA : ∀ t < 14, mA.getD t 0 ≤ 2 * MA_M2L ∧
      |(S : ℝ) * ((f14List.getD t 0 : ℝ) * (β ^ t * fM t)) - (((mA.getD t 0 : ℤ) - (MA_M2L : ℤ) : ℤ) : ℝ)| ≤
        (f14List.getD t 0 : ℝ) * eM)
    (hβ1 : |β| ≤ 1) (hMabs : ∀ k ≤ 14, |fM k| ≤ (wBN : ℝ) / S)
    (hα1 : |α| ≤ 1) (hαSign : α = (if negB then 1 else -1) * |α|)
    (haLo : (aPow : ℝ) / S ≤ |α| ^ (14 - m))
    (haHi : |α| ^ (14 - m) - (aPow : ℝ) / S ≤ ((2 * (14 - m) - 1 : ℕ) : ℝ) / (S : ℝ))
    (hnt : negTerm = if (14 - m) % 2 == 0 then true else negB) :
    let j := 14 - m
    let limb := ((Nat.mul (packBase B_M2L mA) m2lPacked) / B_M2L ^ m) % B_M2L
    let sAm := ∑ u ∈ Finset.range (m + 1), mA.getD u 0
    let dj := m2lStep1Int limb sAm (cBiasList2.getD m 0) aPow (dHalfList2.getD m 0) negTerm
    let sum_j := ∑ k ∈ Finset.Ico j 15, (-1 : ℝ) ^ (k - 1) / (k : ℝ) *
      ((Nat.choose k j : ℕ) : ℝ) * (β ^ (k - j) * fM (k - j))
    let wBNc := Nat.div (Nat.add wBN Sm1) S
    |(S : ℝ) * ((-2 : ℝ) * (α ^ j * sum_j)) - (dj : ℝ)| ≤
      1 + 2 * (eM + ((2 * j - 1 : ℕ) : ℝ) * (wBNc : ℝ)) *
        ∑ k ∈ Finset.Ico j 15, ((Nat.choose k j : ℕ) : ℝ) / (k : ℝ) := by
  intro j limb sAm dj sum_j wBNc
  obtain ⟨hS2, hSHpos, _, _, _, hPk, hBpos, hBnd, hMM, hkLen, hKAll, hMAll⟩ := step2_consts_ok
  have hmChk := List.all_eq_true.mp hMAll m (List.mem_range.mpr hm)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hmChk
  obtain ⟨⟨⟨⟨hPB, hCBias⟩, hDHalf⟩, hdenPos⟩, hidAll⟩ := hmChk
  have hkBnd : ∀ u < 14, m2lKNat2.getD u 0 ≤ 2 * MB_M2L ∧ (m2lKNat2.getD u 0 : ℤ) - (MB_M2L : ℤ) = m2lK.getD u 0 := by
    intro u hu; have hku := List.all_eq_true.mp hKAll u (List.mem_range.mpr hu)
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hku; exact hku
  have hdHalfPos : 0 < dHalfList2.getD m 0 := by rw [hDHalf]; exact Nat.mul_pos hSHpos hdenPos
  have hstep := m2lStep1Int_spec (limb := limb) (sA := sAm) (cBias := cBiasList2.getD m 0)
    (aPow := aPow) (den := dHalfList2.getD m 0) (negTerm := negTerm) hdHalfPos
  have hlimb : limb = natConvCoeff mA m2lKNat2 m := by
    dsimp only [limb]; rw [← hPk]
    exact packBase_mul_extract2 hBpos hBnd hmA hkLen (fun t ht => (hA t ht).1) (fun u hu => (hkBnd u hu).1) hm
  have hPB_eq : m2lPBNat2.getD m 0 = ∑ u ∈ Finset.range (m + 1), m2lKNat2.getD u 0 := by
    rw [hPB, foldl_range_add_eq_sum2]; simp
  have hunbias : ((limb : ℤ) + (cBiasList2.getD m 0 : ℤ) - (MB_M2L : ℤ) * (sAm : ℤ)) =
      ∑ t ∈ Finset.range (m + 1), ((mA.getD t 0 : ℤ) - (MA_M2L : ℤ)) * m2lK.getD (m - t) 0 := by
    have hCB_Z : (cBiasList2.getD m 0 : ℤ) = ((m + 1 : ℕ) : ℤ) * (MAMB_M2L : ℤ) - (MA_M2L : ℤ) * (m2lPBNat2.getD m 0 : ℤ) := by
      have hZ : ((cBiasList2.getD m 0 + MA_M2L * m2lPBNat2.getD m 0 : ℕ) : ℤ) = (((m + 1) * MAMB_M2L : ℕ) : ℤ) := by
        exact_mod_cast hCBias
      push_cast at hZ ⊢; linarith
    rw [hlimb, hCB_Z, hPB_eq, hMM]
    have hu := nat_biased_conv_unbias (mA := mA) (mB := m2lKNat2) (MA := MA_M2L) (MB := MB_M2L) hm hmA hkLen
    have hrew : (natConvCoeff mA m2lKNat2 m : ℤ) + (((m + 1 : ℕ) : ℤ) * ((MA_M2L * MB_M2L : ℕ) : ℤ) -
        (MA_M2L : ℤ) * ((∑ u ∈ Finset.range (m + 1), m2lKNat2.getD u 0 : ℕ) : ℤ)) -
        (MB_M2L : ℤ) * ((∑ u ∈ Finset.range (m + 1), mA.getD u 0 : ℕ) : ℤ) =
        (natConvCoeff mA m2lKNat2 m : ℤ) + (((m + 1) * (MA_M2L * MB_M2L) : ℕ) : ℤ) -
        (MB_M2L : ℤ) * ((∑ u ∈ Finset.range (m + 1), mA.getD u 0 : ℕ) : ℤ) -
        (MA_M2L : ℤ) * ((∑ u ∈ Finset.range (m + 1), m2lKNat2.getD u 0 : ℕ) : ℤ) := by push_cast; ring
    dsimp only [sAm]
    rw [hrew, hu]
    refine Finset.sum_congr rfl fun t ht => ?_
    have htm : m - t < 14 := by have := Finset.mem_range.mp ht; omega
    rw [(hkBnd (m - t) htm).2]
  have hdenR : (0 : ℝ) < (m2lDens.getD m 0 : ℝ) := by exact_mod_cast hdenPos
  let U : ℝ := (∑ t ∈ Finset.range (m + 1), (((mA.getD t 0 : ℤ) - (MA_M2L : ℤ) : ℤ) : ℝ) * (m2lK.getD (m - t) 0 : ℝ)) / (m2lDens.getD m 0 : ℝ)
  have hU_eq : (aPow : ℝ) * (((limb : ℝ) + (cBiasList2.getD m 0 : ℝ)) - (MB_M2L : ℝ) * (sAm : ℝ)) / (dHalfList2.getD m 0 : ℝ) =
      2 * ((aPow : ℝ) / S) * U := by
    have hunbR : ((limb : ℝ) + (cBiasList2.getD m 0 : ℝ)) - (MB_M2L : ℝ) * (sAm : ℝ) =
        ∑ t ∈ Finset.range (m + 1), (((mA.getD t 0 : ℤ) - (MA_M2L : ℤ) : ℤ) : ℝ) * (m2lK.getD (m - t) 0 : ℝ) := by
      have := congrArg (Int.cast (R := ℝ)) hunbias; push_cast at this ⊢; exact this
    have hS2R : (S : ℝ) = 2 * (S_HALF : ℝ) := by exact_mod_cast hS2
    have hDH_R : (dHalfList2.getD m 0 : ℝ) = (S_HALF : ℝ) * (m2lDens.getD m 0 : ℝ) := by exact_mod_cast hDHalf
    have hSHR : (0 : ℝ) < (S_HALF : ℝ) := by exact_mod_cast hSHpos
    rw [hunbR, hDH_R]; dsimp only [U]; rw [hS2R]; field_simp [hSHR.ne', hdenR.ne']
  have hsum_exact : (S : ℝ) * sum_j =
      (∑ t ∈ Finset.range (m + 1), ((S : ℝ) * ((f14List.getD t 0 : ℝ) * (β ^ t * fM t))) * (m2lK.getD (m - t) 0 : ℝ)) / (m2lDens.getD m 0 : ℝ) := by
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
    have hR1 : (f14List.getD t 0 : ℝ) * (m2lK.getD (m - t) 0 : ℝ) =
        (-1 : ℝ) ^ (j + t - 1) * (((Nat.choose (j + t) j : ℕ) : ℝ) * ((m2lDens.getD m 0 / (j + t) : ℕ) : ℝ)) := by
      have := congrArg (Int.cast (R := ℝ)) hid.1; push_cast at this; exact this
    have hR2 : ((j + t : ℕ) : ℝ) * ((m2lDens.getD m 0 / (j + t) : ℕ) : ℝ) = (m2lDens.getD m 0 : ℝ) := by
      exact_mod_cast hid.2
    have hdiv_eq : ((m2lDens.getD m 0 / (j + t) : ℕ) : ℝ) = (m2lDens.getD m 0 : ℝ) / ((j + t : ℕ) : ℝ) := by
      rw [eq_div_iff hkPos.ne', mul_comm]; exact hR2
    rw [hdiv_eq] at hR1
    linear_combination (S : ℝ) * (β ^ t * fM t) * hR1.symm
  let Csum : ℝ := ∑ k ∈ Finset.Ico j 15, ((Nat.choose k j : ℕ) : ℝ) / (k : ℝ)
  have hU_err : |(S : ℝ) * sum_j - U| ≤ eM * Csum := by
    rw [hsum_exact]; dsimp only [U]
    rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hdenR, div_le_iff₀ hdenR]
    have htri : |∑ t ∈ Finset.range (m + 1),
        (((S : ℝ) * ((f14List.getD t 0 : ℝ) * (β ^ t * fM t))) * (m2lK.getD (m - t) 0 : ℝ) -
         (((mA.getD t 0 : ℤ) - (MA_M2L : ℤ) : ℤ) : ℝ) * (m2lK.getD (m - t) 0 : ℝ))| ≤
        ∑ t ∈ Finset.range (m + 1), eM * (((Nat.choose (j + t) j : ℕ) : ℝ) / ((j + t : ℕ) : ℝ) * (m2lDens.getD m 0 : ℝ)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t ht => ?_)
      have htm : t ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      rw [← sub_mul, abs_mul]
      have h1 := mul_le_mul_of_nonneg_right (hA t (by omega)).2 (abs_nonneg (m2lK.getD (m - t) 0 : ℝ))
      have hid := List.all_eq_true.mp hidAll t (List.mem_range.mpr (by omega))
      simp only [Bool.and_eq_true, beq_iff_eq] at hid
      have hkPos : (0 : ℝ) < ((j + t : ℕ) : ℝ) := by exact_mod_cast (show 0 < j + t by omega)
      have hR1 : (f14List.getD t 0 : ℝ) * (m2lK.getD (m - t) 0 : ℝ) =
          (-1 : ℝ) ^ (j + t - 1) * (((Nat.choose (j + t) j : ℕ) : ℝ) * ((m2lDens.getD m 0 / (j + t) : ℕ) : ℝ)) := by
        have := congrArg (Int.cast (R := ℝ)) hid.1; push_cast at this; exact this
      have hR2 : ((j + t : ℕ) : ℝ) * ((m2lDens.getD m 0 / (j + t) : ℕ) : ℝ) = (m2lDens.getD m 0 : ℝ) := by
        exact_mod_cast hid.2
      have habsK : (f14List.getD t 0 : ℝ) * |(m2lK.getD (m - t) 0 : ℝ)| =
          ((Nat.choose (j + t) j : ℕ) : ℝ) / ((j + t : ℕ) : ℝ) * (m2lDens.getD m 0 : ℝ) := by
        have hposF : (0 : ℝ) ≤ (f14List.getD t 0 : ℝ) := Nat.cast_nonneg _
        rw [← abs_of_nonneg hposF, ← abs_mul, hR1, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            abs_of_nonneg (by positivity)]
        have : ((m2lDens.getD m 0 / (j + t) : ℕ) : ℝ) = (m2lDens.getD m 0 : ℝ) / ((j + t : ℕ) : ℝ) := by
          rw [eq_div_iff hkPos.ne', mul_comm]; exact hR2
        rw [this]; ring
      calc |(S : ℝ) * ((f14List.getD t 0 : ℝ) * (β ^ t * fM t)) - (((mA.getD t 0 : ℤ) - (MA_M2L : ℤ) : ℤ) : ℝ)| * |(m2lK.getD (m - t) 0 : ℝ)|
          ≤ (f14List.getD t 0 : ℝ) * eM * |(m2lK.getD (m - t) 0 : ℝ)| := h1
        _ = eM * ((f14List.getD t 0 : ℝ) * |(m2lK.getD (m - t) 0 : ℝ)|) := by ring
        _ = eM * (((Nat.choose (j + t) j : ℕ) : ℝ) / ((j + t : ℕ) : ℝ) * (m2lDens.getD m 0 : ℝ)) := by rw [habsK]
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
    have hdm := Nat.div_add_mod (wBN + Sm1) S
    have hlt := Nat.mod_lt (wBN + Sm1) S_pos
    have hSm1 : Sm1 + 1 = S := by decide
    have hle : wBN ≤ wBNc * S := by
      change wBN ≤ ((wBN + Sm1) / S) * S; rw [Nat.mul_comm] at hdm; omega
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
    · obtain ⟨t, ht⟩ : ∃ t, j = 2 * t := ⟨j / 2, by omega⟩
      simp [ht]
    · obtain ⟨t, ht⟩ : ∃ t, j = 2 * t + 1 := ⟨j / 2, by omega⟩
      simp [ht]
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

private lemma tail9_analytic_bound {wBN : ℕ} {α β ρ u : ℝ} {fM : ℕ → ℝ}
    (hu : |u| ≤ 1) (hρEq : |α| + |β| = ρ) (hρ1 : ρ < 1)
    (hMabs : ∀ k ≤ 14, |fM k| ≤ (wBN : ℝ) / S) :
    |(∑ j ∈ Finset.Ico (9 : ℕ) 15, (α ^ j * ∑ k ∈ Finset.Ico j 15, (-1 : ℝ) ^ (k - 1) / (k : ℝ) *
        ((Nat.choose k j : ℕ) : ℝ) * (β ^ (k - j) * fM (k - j))) * u ^ j)| +
      ((wBN : ℝ) / S) * (ρ ^ 15 / (((15 : ℕ) : ℝ) * (1 - ρ))) ≤
    ((wBN : ℝ) / S) * (ρ ^ 9 / (((9 : ℕ) : ℝ) * (1 - ρ))) := by
  have hw0 : 0 ≤ (wBN : ℝ) / S := div_nonneg (Nat.cast_nonneg _) Sr_pos.le
  have hρ0 : 0 ≤ ρ := by rw [← hρEq]; positivity
  have h1m : 0 < 1 - ρ := by linarith
  have hdrop : |(∑ j ∈ Finset.Ico (9 : ℕ) 15, (α ^ j * ∑ k ∈ Finset.Ico j 15, (-1 : ℝ) ^ (k - 1) / (k : ℝ) *
        ((Nat.choose k j : ℕ) : ℝ) * (β ^ (k - j) * fM (k - j))) * u ^ j)| ≤
      ((wBN : ℝ) / S) * (1 / 9 * ∑ k ∈ Finset.Ico (9 : ℕ) 15, ρ ^ k) := by
    have h1 : |(∑ j ∈ Finset.Ico (9 : ℕ) 15, (α ^ j * ∑ k ∈ Finset.Ico j 15, (-1 : ℝ) ^ (k - 1) / (k : ℝ) *
          ((Nat.choose k j : ℕ) : ℝ) * (β ^ (k - j) * fM (k - j))) * u ^ j)| ≤
        ∑ j ∈ Finset.Ico (9 : ℕ) 15, ∑ k ∈ Finset.Ico (9 : ℕ) 15,
          if j ≤ k then ((wBN : ℝ) / S) * ((1 / 9 : ℝ) * (((Nat.choose k j : ℕ) : ℝ) * |α| ^ j * |β| ^ (k - j))) else 0 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
      have hj' := Finset.mem_Ico.mp hj
      rw [abs_mul, abs_mul, abs_pow, abs_pow]
      have hu1 : |u| ^ j ≤ 1 := pow_le_one₀ (abs_nonneg u) hu
      refine (mul_le_of_le_one_right (by positivity) hu1).trans ?_
      have hinner : |∑ k ∈ Finset.Ico j 15, (-1 : ℝ) ^ (k - 1) / (k : ℝ) * ((Nat.choose k j : ℕ) : ℝ) * (β ^ (k - j) * fM (k - j))| ≤
          ∑ k ∈ Finset.Ico j 15, (1 / 9 : ℝ) * ((Nat.choose k j : ℕ) : ℝ) * (|β| ^ (k - j) * ((wBN : ℝ) / S)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
        have hk' := Finset.mem_Ico.mp hk
        rw [abs_mul, abs_mul, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
            abs_of_nonneg (Nat.cast_nonneg k), abs_of_nonneg (Nat.cast_nonneg _), abs_pow]
        have hk9 : (1 : ℝ) / (k : ℝ) ≤ 1 / 9 := by
          have hkR : (9 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 9 ≤ k by omega)
          exact one_div_le_one_div_of_le (by norm_num) hkR
        have h1' := mul_le_mul_of_nonneg_right hk9 (Nat.cast_nonneg (α := ℝ) (Nat.choose k j))
        have h2' := mul_le_mul_of_nonneg_left (hMabs (k - j) (by omega)) (pow_nonneg (abs_nonneg β) (k - j))
        exact mul_le_mul h1' h2' (by positivity) (by positivity)
      refine (mul_le_mul_of_nonneg_left hinner (pow_nonneg (abs_nonneg α) j)).trans ?_
      rw [Finset.mul_sum, ← Finset.sum_filter]
      have hfilt : (Finset.Ico (9 : ℕ) 15).filter (fun k => j ≤ k) = Finset.Ico j 15 := by
        ext k; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
      rw [hfilt]
      refine le_of_eq (Finset.sum_congr rfl fun _ _ => by ring)
    refine h1.trans ?_
    rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk' := Finset.mem_Ico.mp hk
    rw [← Finset.sum_filter]
    have hfilt : (Finset.Ico (9 : ℕ) 15).filter (fun j => j ≤ k) = Finset.Ico 9 (k + 1) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
    rw [hfilt, ← Finset.mul_sum, ← Finset.mul_sum]
    have hsub : ∑ j ∈ Finset.Ico 9 (k + 1), ((Nat.choose k j : ℕ) : ℝ) * |α| ^ j * |β| ^ (k - j) ≤
        ∑ j ∈ Finset.range (k + 1), ((Nat.choose k j : ℕ) : ℝ) * |α| ^ j * |β| ^ (k - j) :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)
        (fun _ _ _ => by positivity)
    have hbin : ∑ j ∈ Finset.range (k + 1), ((Nat.choose k j : ℕ) : ℝ) * |α| ^ j * |β| ^ (k - j) = ρ ^ k := by
      rw [← hρEq, add_pow]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hbin] at hsub
    have hcoeff : 0 ≤ (wBN : ℝ) / S * (1 / 9 : ℝ) := by positivity
    calc (wBN : ℝ) / S * ((1 / 9 : ℝ) * ∑ j ∈ Finset.Ico 9 (k + 1), ((Nat.choose k j : ℕ) : ℝ) * |α| ^ j * |β| ^ (k - j))
        = (wBN : ℝ) / S * (1 / 9 : ℝ) * ∑ j ∈ Finset.Ico 9 (k + 1), ((Nat.choose k j : ℕ) : ℝ) * |α| ^ j * |β| ^ (k - j) := by ring
      _ ≤ (wBN : ℝ) / S * (1 / 9 : ℝ) * ρ ^ k := mul_le_mul_of_nonneg_left hsub hcoeff
      _ = (wBN : ℝ) / S * (1 / 9 * ρ ^ k) := by ring
  have h15le9 : ρ ^ 15 / (((15 : ℕ) : ℝ) * (1 - ρ)) ≤ ρ ^ 15 / (((9 : ℕ) : ℝ) * (1 - ρ)) := by
    apply div_le_div_of_nonneg_left (pow_nonneg hρ0 15) (by positivity)
    push_cast; linarith
  have hgeo : 1 / 9 * (∑ k ∈ Finset.Ico (9 : ℕ) 15, ρ ^ k) + ρ ^ 15 / (((9 : ℕ) : ℝ) * (1 - ρ)) =
      ρ ^ 9 / (((9 : ℕ) : ℝ) * (1 - ρ)) := by
    have hI : Finset.Ico (9 : ℕ) 15 = {9, 10, 11, 12, 13, 14} := by decide
    rw [hI]; simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Nat.reduceEqDiff, or_self, not_false_eq_true, Nat.cast_ofNat]
    field_simp [h1m.ne']; ring
  calc |(∑ j ∈ Finset.Ico (9 : ℕ) 15, (α ^ j * ∑ k ∈ Finset.Ico j 15, (-1 : ℝ) ^ (k - 1) / (k : ℝ) *
          ((Nat.choose k j : ℕ) : ℝ) * (β ^ (k - j) * fM (k - j))) * u ^ j)| +
        ((wBN : ℝ) / S) * (ρ ^ 15 / (((15 : ℕ) : ℝ) * (1 - ρ)))
      ≤ ((wBN : ℝ) / S) * (1 / 9 * ∑ k ∈ Finset.Ico (9 : ℕ) 15, ρ ^ k) +
        ((wBN : ℝ) / S) * (ρ ^ 15 / (((9 : ℕ) : ℝ) * (1 - ρ))) := by
        linarith [hdrop, mul_le_mul_of_nonneg_left h15le9 hw0]
    _ = ((wBN : ℝ) / S) * (1 / 9 * (∑ k ∈ Finset.Ico (9 : ℕ) 15, ρ ^ k) + ρ ^ 15 / (((9 : ℕ) : ℝ) * (1 - ρ))) := by ring
    _ = ((wBN : ℝ) / S) * (ρ ^ 9 / (((9 : ℕ) : ℝ) * (1 - ρ))) := by rw [hgeo]

private lemma unpack14Panel1Int_spec {a1 wBN : ℕ} {negB : Bool} {mA sAs : List ℕ} {r0 : Iv}
    {lTail res : List Iv} {α β eM : ℝ} {fM : ℕ → ℝ}
    (hmA : mA.length = 14) (hsALen : sAs.length = 14) (hLtLen : lTail.length = 14) (heM0 : 0 ≤ eM)
    (hsA : ∀ m < 14, sAs.getD m 0 = ∑ u ∈ Finset.range (m + 1), mA.getD u 0)
    (hA : ∀ t < 14, mA.getD t 0 ≤ 2 * MA_M2L ∧
      |(S : ℝ) * ((f14List.getD t 0 : ℝ) * (β ^ t * fM t)) - (((mA.getD t 0 : ℤ) - (MA_M2L : ℤ) : ℤ) : ℝ)| ≤
        (f14List.getD t 0 : ℝ) * eM)
    (hβ1 : |β| ≤ 1) (hMabs : ∀ k ≤ 14, |fM k| ≤ (wBN : ℝ) / S)
    (hα1 : |α| ≤ 1) (hαSign : α = (if negB then 1 else -1) * |α|)
    (ha1Lo : (a1 : ℝ) / S ≤ |α|) (ha1Hi : |α| - (a1 : ℝ) / S ≤ 1 / (S : ℝ))
    (hres : unpack14Panel1Int a1 negB (Nat.mul (packBase B_M2L mA) m2lPacked) sAs r0 lTail = some res) :
    ∃ ds : ℕ → ℤ,
      res.length = 15 ∧ res.getD 0 ivZero = r0 ∧
      (∀ j, 1 ≤ j → j ≤ 14 → res.getD j ivZero = ivShiftPoint (lTail.getD (j - 1) ivZero) (ds j)) ∧
      (∑ j ∈ Finset.Ico (1 : ℕ) 15, |(S : ℝ) * ((-2 : ℝ) * (α ^ j * ∑ k ∈ Finset.Ico j 15,
          (-1 : ℝ) ^ (k - 1) / (k : ℝ) * ((Nat.choose k j : ℕ) : ℝ) * (β ^ (k - j) * fM (k - j)))) - (ds j : ℝ)|) ≤
        14 + 5126 * eM + 60408 * ((Nat.div (Nat.add wBN Sm1) S : ℕ) : ℝ) := by
  obtain ⟨sA0, sA1, sA2, sA3, sA4, sA5, sA6, sA7, sA8, sA9, sA10, sA11, sA12, sA13, rfl⟩ := list_eq_14_s2 hsALen
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, rfl⟩ := list_eq_14_s2 hLtLen
  set pL0 := Nat.mul (packBase B_M2L mA) m2lPacked
  delta unpack14Panel1Int at hres
  dsimp (config := { zeta := false }) only at hres
  extract_lets a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14
    r14 pL1 r13 pL2 r12 pL3 r11 pL4 r10 pL5 r9 pL6 r8 pL7 r7 pL8 r6 pL9 r5 pL10 r4 pL11 r3 pL12 r2 pL13 r1 at hres
  have hresEq := Option.some.inj hres; rw [← hresEq]
  have hα0 : 0 ≤ |α| := abs_nonneg α
  have hp1 : (a1 : ℝ) / S ≤ |α| ^ 1 ∧ |α| ^ 1 - (a1 : ℝ) / S ≤ ((2 * 1 - 1 : ℕ) : ℝ) / S :=
    ⟨by rw [pow_one]; exact ha1Lo, by rw [pow_one, show ((2 * 1 - 1 : ℕ) : ℝ) = 1 by norm_num]; exact ha1Hi⟩
  have hp2 : (a2 : ℝ) / S ≤ |α| ^ 2 ∧ |α| ^ 2 - (a2 : ℝ) / S ≤ ((2 * 2 - 1 : ℕ) : ℝ) / S := nat_pow_lo_step hα0 hα1 ha1Lo ha1Hi hp1.1 hp1.2 (by omega)
  have hp3 : (a3 : ℝ) / S ≤ |α| ^ 3 ∧ |α| ^ 3 - (a3 : ℝ) / S ≤ ((2 * 3 - 1 : ℕ) : ℝ) / S := nat_pow_lo_step hα0 hα1 ha1Lo ha1Hi hp2.1 hp2.2 (by omega)
  have hp4 : (a4 : ℝ) / S ≤ |α| ^ 4 ∧ |α| ^ 4 - (a4 : ℝ) / S ≤ ((2 * 4 - 1 : ℕ) : ℝ) / S := nat_pow_lo_step hα0 hα1 ha1Lo ha1Hi hp3.1 hp3.2 (by omega)
  have hp5 : (a5 : ℝ) / S ≤ |α| ^ 5 ∧ |α| ^ 5 - (a5 : ℝ) / S ≤ ((2 * 5 - 1 : ℕ) : ℝ) / S := nat_pow_lo_step hα0 hα1 ha1Lo ha1Hi hp4.1 hp4.2 (by omega)
  have hp6 : (a6 : ℝ) / S ≤ |α| ^ 6 ∧ |α| ^ 6 - (a6 : ℝ) / S ≤ ((2 * 6 - 1 : ℕ) : ℝ) / S := nat_pow_lo_step hα0 hα1 ha1Lo ha1Hi hp5.1 hp5.2 (by omega)
  have hp7 : (a7 : ℝ) / S ≤ |α| ^ 7 ∧ |α| ^ 7 - (a7 : ℝ) / S ≤ ((2 * 7 - 1 : ℕ) : ℝ) / S := nat_pow_lo_step hα0 hα1 ha1Lo ha1Hi hp6.1 hp6.2 (by omega)
  have hp8 : (a8 : ℝ) / S ≤ |α| ^ 8 ∧ |α| ^ 8 - (a8 : ℝ) / S ≤ ((2 * 8 - 1 : ℕ) : ℝ) / S := nat_pow_lo_step hα0 hα1 ha1Lo ha1Hi hp7.1 hp7.2 (by omega)
  have hp9 : (a9 : ℝ) / S ≤ |α| ^ 9 ∧ |α| ^ 9 - (a9 : ℝ) / S ≤ ((2 * 9 - 1 : ℕ) : ℝ) / S := nat_pow_lo_step hα0 hα1 ha1Lo ha1Hi hp8.1 hp8.2 (by omega)
  have hp10 : (a10 : ℝ) / S ≤ |α| ^ 10 ∧ |α| ^ 10 - (a10 : ℝ) / S ≤ ((2 * 10 - 1 : ℕ) : ℝ) / S := nat_pow_lo_step hα0 hα1 ha1Lo ha1Hi hp9.1 hp9.2 (by omega)
  have hp11 : (a11 : ℝ) / S ≤ |α| ^ 11 ∧ |α| ^ 11 - (a11 : ℝ) / S ≤ ((2 * 11 - 1 : ℕ) : ℝ) / S := nat_pow_lo_step hα0 hα1 ha1Lo ha1Hi hp10.1 hp10.2 (by omega)
  have hp12 : (a12 : ℝ) / S ≤ |α| ^ 12 ∧ |α| ^ 12 - (a12 : ℝ) / S ≤ ((2 * 12 - 1 : ℕ) : ℝ) / S := nat_pow_lo_step hα0 hα1 ha1Lo ha1Hi hp11.1 hp11.2 (by omega)
  have hp13 : (a13 : ℝ) / S ≤ |α| ^ 13 ∧ |α| ^ 13 - (a13 : ℝ) / S ≤ ((2 * 13 - 1 : ℕ) : ℝ) / S := nat_pow_lo_step hα0 hα1 ha1Lo ha1Hi hp12.1 hp12.2 (by omega)
  have hp14 : (a14 : ℝ) / S ≤ |α| ^ 14 ∧ |α| ^ 14 - (a14 : ℝ) / S ≤ ((2 * 14 - 1 : ℕ) : ℝ) / S := nat_pow_lo_step hα0 hα1 ha1Lo ha1Hi hp13.1 hp13.2 (by omega)
  clear_value a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14
  have hdiv_step : ∀ (x k : ℕ), Nat.div (x / B_M2L ^ k) B_M2L = x / B_M2L ^ (k + 1) := fun x k => by
    change (x / B_M2L ^ k) / B_M2L = x / B_M2L ^ (k + 1); rw [Nat.div_div_eq_div_mul, ← pow_succ]
  have hpL1 : pL1 = pL0 / B_M2L ^ 1 := by dsimp only [pL1]; change pL0 / B_M2L = pL0 / B_M2L ^ 1; rw [pow_one]
  have hpL2 : pL2 = pL0 / B_M2L ^ 2 := by dsimp only [pL2]; rw [hpL1]; exact hdiv_step pL0 1
  have hpL3 : pL3 = pL0 / B_M2L ^ 3 := by dsimp only [pL3]; rw [hpL2]; exact hdiv_step pL0 2
  have hpL4 : pL4 = pL0 / B_M2L ^ 4 := by dsimp only [pL4]; rw [hpL3]; exact hdiv_step pL0 3
  have hpL5 : pL5 = pL0 / B_M2L ^ 5 := by dsimp only [pL5]; rw [hpL4]; exact hdiv_step pL0 4
  have hpL6 : pL6 = pL0 / B_M2L ^ 6 := by dsimp only [pL6]; rw [hpL5]; exact hdiv_step pL0 5
  have hpL7 : pL7 = pL0 / B_M2L ^ 7 := by dsimp only [pL7]; rw [hpL6]; exact hdiv_step pL0 6
  have hpL8 : pL8 = pL0 / B_M2L ^ 8 := by dsimp only [pL8]; rw [hpL7]; exact hdiv_step pL0 7
  have hpL9 : pL9 = pL0 / B_M2L ^ 9 := by dsimp only [pL9]; rw [hpL8]; exact hdiv_step pL0 8
  have hpL10 : pL10 = pL0 / B_M2L ^ 10 := by dsimp only [pL10]; rw [hpL9]; exact hdiv_step pL0 9
  have hpL11 : pL11 = pL0 / B_M2L ^ 11 := by dsimp only [pL11]; rw [hpL10]; exact hdiv_step pL0 10
  have hpL12 : pL12 = pL0 / B_M2L ^ 12 := by dsimp only [pL12]; rw [hpL11]; exact hdiv_step pL0 11
  have hpL13 : pL13 = pL0 / B_M2L ^ 13 := by dsimp only [pL13]; rw [hpL12]; exact hdiv_step pL0 12
  clear_value pL1 pL2 pL3 pL4 pL5 pL6 pL7 pL8 pL9 pL10 pL11 pL12 pL13
  let d14 := m2lStep1Int (pL0 / B_M2L ^ 0 % B_M2L) sA0 (cBiasList2.getD 0 0) a14 (dHalfList2.getD 0 0) true
  let d13 := m2lStep1Int (pL0 / B_M2L ^ 1 % B_M2L) sA1 (cBiasList2.getD 1 0) a13 (dHalfList2.getD 1 0) negB
  let d12 := m2lStep1Int (pL0 / B_M2L ^ 2 % B_M2L) sA2 (cBiasList2.getD 2 0) a12 (dHalfList2.getD 2 0) true
  let d11 := m2lStep1Int (pL0 / B_M2L ^ 3 % B_M2L) sA3 (cBiasList2.getD 3 0) a11 (dHalfList2.getD 3 0) negB
  let d10 := m2lStep1Int (pL0 / B_M2L ^ 4 % B_M2L) sA4 (cBiasList2.getD 4 0) a10 (dHalfList2.getD 4 0) true
  let d9 := m2lStep1Int (pL0 / B_M2L ^ 5 % B_M2L) sA5 (cBiasList2.getD 5 0) a9 (dHalfList2.getD 5 0) negB
  let d8 := m2lStep1Int (pL0 / B_M2L ^ 6 % B_M2L) sA6 (cBiasList2.getD 6 0) a8 (dHalfList2.getD 6 0) true
  let d7 := m2lStep1Int (pL0 / B_M2L ^ 7 % B_M2L) sA7 (cBiasList2.getD 7 0) a7 (dHalfList2.getD 7 0) negB
  let d6 := m2lStep1Int (pL0 / B_M2L ^ 8 % B_M2L) sA8 (cBiasList2.getD 8 0) a6 (dHalfList2.getD 8 0) true
  let d5 := m2lStep1Int (pL0 / B_M2L ^ 9 % B_M2L) sA9 (cBiasList2.getD 9 0) a5 (dHalfList2.getD 9 0) negB
  let d4 := m2lStep1Int (pL0 / B_M2L ^ 10 % B_M2L) sA10 (cBiasList2.getD 10 0) a4 (dHalfList2.getD 10 0) true
  let d3 := m2lStep1Int (pL0 / B_M2L ^ 11 % B_M2L) sA11 (cBiasList2.getD 11 0) a3 (dHalfList2.getD 11 0) negB
  let d2 := m2lStep1Int (pL0 / B_M2L ^ 12 % B_M2L) sA12 (cBiasList2.getD 12 0) a2 (dHalfList2.getD 12 0) true
  let d1 := m2lStep1Int (pL0 / B_M2L ^ 13 % B_M2L) sA13 (cBiasList2.getD 13 0) a1 (dHalfList2.getD 13 0) negB
  let ds : ℕ → ℤ := fun j => match j with
    | 1 => d1 | 2 => d2 | 3 => d3 | 4 => d4 | 5 => d5 | 6 => d6 | 7 => d7
    | 8 => d8 | 9 => d9 | 10 => d10 | 11 => d11 | 12 => d12 | 13 => d13 | 14 => d14 | _ => 0
  have hmod_norm : ∀ x : ℕ, Nat.mod x B_M2L = x % B_M2L := fun _ => rfl
  refine ⟨ds, rfl, rfl, ?_, ?_⟩
  · intro j hj1 hj2
    match j with
    | 1 => simp only [List.getD_cons_zero, List.getD_cons_succ, ds, d1, r1, hpL13, cBiasList2, dHalfList2, hmod_norm]; rfl
    | 2 => simp only [List.getD_cons_zero, List.getD_cons_succ, ds, d2, r2, hpL12, cBiasList2, dHalfList2, hmod_norm]
    | 3 => simp only [List.getD_cons_zero, List.getD_cons_succ, ds, d3, r3, hpL11, cBiasList2, dHalfList2, hmod_norm]
    | 4 => simp only [List.getD_cons_zero, List.getD_cons_succ, ds, d4, r4, hpL10, cBiasList2, dHalfList2, hmod_norm]
    | 5 => simp only [List.getD_cons_zero, List.getD_cons_succ, ds, d5, r5, hpL9, cBiasList2, dHalfList2, hmod_norm]
    | 6 => simp only [List.getD_cons_zero, List.getD_cons_succ, ds, d6, r6, hpL8, cBiasList2, dHalfList2, hmod_norm]
    | 7 => simp only [List.getD_cons_zero, List.getD_cons_succ, ds, d7, r7, hpL7, cBiasList2, dHalfList2, hmod_norm]
    | 8 => simp only [List.getD_cons_zero, List.getD_cons_succ, ds, d8, r8, hpL6, cBiasList2, dHalfList2, hmod_norm]
    | 9 => simp only [List.getD_cons_zero, List.getD_cons_succ, ds, d9, r9, hpL5, cBiasList2, dHalfList2, hmod_norm]
    | 10 => simp only [List.getD_cons_zero, List.getD_cons_succ, ds, d10, r10, hpL4, cBiasList2, dHalfList2, hmod_norm]
    | 11 => simp only [List.getD_cons_zero, List.getD_cons_succ, ds, d11, r11, hpL3, cBiasList2, dHalfList2, hmod_norm]
    | 12 => simp only [List.getD_cons_zero, List.getD_cons_succ, ds, d12, r12, hpL2, cBiasList2, dHalfList2, hmod_norm]
    | 13 => simp only [List.getD_cons_zero, List.getD_cons_succ, ds, d13, r13, hpL1, cBiasList2, dHalfList2, hmod_norm]
    | 14 => simp only [List.getD_cons_zero, List.getD_cons_succ, ds, d14, r14, cBiasList2, dHalfList2, hmod_norm, pow_zero, Nat.div_one]
    | 0 => omega
    | n + 15 => omega
  · have hbnd : ∀ j ∈ Finset.Ico (1 : ℕ) 15,
        |(S : ℝ) * ((-2 : ℝ) * (α ^ j * ∑ k ∈ Finset.Ico j 15,
          (-1 : ℝ) ^ (k - 1) / (k : ℝ) * ((Nat.choose k j : ℕ) : ℝ) * (β ^ (k - j) * fM (k - j)))) - (ds j : ℝ)| ≤
        1 + 2 * (eM + ((2 * j - 1 : ℕ) : ℝ) * ((Nat.div (Nat.add wBN Sm1) S : ℕ) : ℝ)) *
          ∑ k ∈ Finset.Ico j 15, ((Nat.choose k j : ℕ) : ℝ) / (k : ℝ) := by
      intro j hj; have hj' := Finset.mem_Ico.mp hj
      have hmk := fun m hm aP nt hL hH hnt =>
        m2l_conv_step_bound (m := m) (aPow := aP) (wBN := wBN) (negB := negB) (negTerm := nt)
          hm hmA heM0 hA hβ1 hMabs hα1 hαSign hL hH hnt
      match j with
      | 1 => have h := hmk 13 (by omega) a1 negB hp1.1 hp1.2 rfl; dsimp only at h; simpa only [ds, d1, ← hsA 13 (by omega), List.getD_cons_zero, List.getD_cons_succ] using h
      | 2 => have h := hmk 12 (by omega) a2 true hp2.1 hp2.2 rfl; dsimp only at h; simpa only [ds, d2, ← hsA 12 (by omega), List.getD_cons_zero, List.getD_cons_succ] using h
      | 3 => have h := hmk 11 (by omega) a3 negB hp3.1 hp3.2 rfl; dsimp only at h; simpa only [ds, d3, ← hsA 11 (by omega), List.getD_cons_zero, List.getD_cons_succ] using h
      | 4 => have h := hmk 10 (by omega) a4 true hp4.1 hp4.2 rfl; dsimp only at h; simpa only [ds, d4, ← hsA 10 (by omega), List.getD_cons_zero, List.getD_cons_succ] using h
      | 5 => have h := hmk 9 (by omega) a5 negB hp5.1 hp5.2 rfl; dsimp only at h; simpa only [ds, d5, ← hsA 9 (by omega), List.getD_cons_zero, List.getD_cons_succ] using h
      | 6 => have h := hmk 8 (by omega) a6 true hp6.1 hp6.2 rfl; dsimp only at h; simpa only [ds, d6, ← hsA 8 (by omega), List.getD_cons_zero, List.getD_cons_succ] using h
      | 7 => have h := hmk 7 (by omega) a7 negB hp7.1 hp7.2 rfl; dsimp only at h; simpa only [ds, d7, ← hsA 7 (by omega), List.getD_cons_zero, List.getD_cons_succ] using h
      | 8 => have h := hmk 6 (by omega) a8 true hp8.1 hp8.2 rfl; dsimp only at h; simpa only [ds, d8, ← hsA 6 (by omega), List.getD_cons_zero, List.getD_cons_succ] using h
      | 9 => have h := hmk 5 (by omega) a9 negB hp9.1 hp9.2 rfl; dsimp only at h; simpa only [ds, d9, ← hsA 5 (by omega), List.getD_cons_zero, List.getD_cons_succ] using h
      | 10 => have h := hmk 4 (by omega) a10 true hp10.1 hp10.2 rfl; dsimp only at h; simpa only [ds, d10, ← hsA 4 (by omega), List.getD_cons_zero, List.getD_cons_succ] using h
      | 11 => have h := hmk 3 (by omega) a11 negB hp11.1 hp11.2 rfl; dsimp only at h; simpa only [ds, d11, ← hsA 3 (by omega), List.getD_cons_zero, List.getD_cons_succ] using h
      | 12 => have h := hmk 2 (by omega) a12 true hp12.1 hp12.2 rfl; dsimp only at h; simpa only [ds, d12, ← hsA 2 (by omega), List.getD_cons_zero, List.getD_cons_succ] using h
      | 13 => have h := hmk 1 (by omega) a13 negB hp13.1 hp13.2 rfl; dsimp only at h; simpa only [ds, d13, ← hsA 1 (by omega), List.getD_cons_zero, List.getD_cons_succ] using h
      | 14 => have h := hmk 0 (by omega) a14 true hp14.1 hp14.2 rfl; dsimp only at h; simpa only [ds, d14, ← hsA 0 (by omega), List.getD_cons_zero, List.getD_cons_succ] using h
      | 0 => omega
      | n + 15 => omega
    refine (Finset.sum_le_sum hbnd).trans ?_
    obtain ⟨hS1, hS2, _⟩ := step2_err_sums_ok
    have hsplit : ∑ j ∈ Finset.Ico (1 : ℕ) 15, (1 + 2 * (eM + ((2 * j - 1 : ℕ) : ℝ) * ((Nat.div (Nat.add wBN Sm1) S : ℕ) : ℝ)) *
          ∑ k ∈ Finset.Ico j 15, ((Nat.choose k j : ℕ) : ℝ) / (k : ℝ)) =
        14 + 2 * eM * (∑ j ∈ Finset.Ico (1 : ℕ) 15, ∑ k ∈ Finset.Ico j 15, ((Nat.choose k j : ℕ) : ℝ) / (k : ℝ)) +
        2 * ((Nat.div (Nat.add wBN Sm1) S : ℕ) : ℝ) * (∑ j ∈ Finset.Ico (1 : ℕ) 15, ((2 * j - 1 : ℕ) : ℝ) * ∑ k ∈ Finset.Ico j 15, ((Nat.choose k j : ℕ) : ℝ) / (k : ℝ)) := by
      have hcard : ∑ _ ∈ Finset.Ico (1 : ℕ) 15, (1 : ℝ) = 14 := by norm_num
      rw [Finset.sum_add_distrib, hcard, Finset.mul_sum, Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsplit]
    have hm1 := mul_le_mul_of_nonneg_left hS1 (by linarith : 0 ≤ 2 * eM)
    have hm2 := mul_le_mul_of_nonneg_left hS2 (by positivity : 0 ≤ 2 * ((Nat.div (Nat.add wBN Sm1) S : ℕ) : ℝ))
    linarith

private lemma unpack8Panel1Int_spec {a1 wBN : ℕ} {negB : Bool} {mA sAs : List ℕ} {r0 : Iv}
    {lTail res : List Iv} {α β eM : ℝ} {fM : ℕ → ℝ}
    (hmA : mA.length = 14) (hsALen : sAs.length = 14) (hLtLen : lTail.length = 8) (heM0 : 0 ≤ eM)
    (hsA : ∀ m < 14, sAs.getD m 0 = ∑ u ∈ Finset.range (m + 1), mA.getD u 0)
    (hA : ∀ t < 14, mA.getD t 0 ≤ 2 * MA_M2L ∧
      |(S : ℝ) * ((f14List.getD t 0 : ℝ) * (β ^ t * fM t)) - (((mA.getD t 0 : ℤ) - (MA_M2L : ℤ) : ℤ) : ℝ)| ≤
        (f14List.getD t 0 : ℝ) * eM)
    (hβ1 : |β| ≤ 1) (hMabs : ∀ k ≤ 14, |fM k| ≤ (wBN : ℝ) / S)
    (hα1 : |α| ≤ 1) (hαSign : α = (if negB then 1 else -1) * |α|)
    (ha1Lo : (a1 : ℝ) / S ≤ |α|) (ha1Hi : |α| - (a1 : ℝ) / S ≤ 1 / (S : ℝ))
    (hres : unpack8Panel1Int a1 negB (Nat.mul (packBase B_M2L mA) m2lPacked) sAs r0 lTail = some res) :
    ∃ ds : ℕ → ℤ,
      res.length = 9 ∧ res.getD 0 ivZero = r0 ∧
      (∀ j, 1 ≤ j → j ≤ 8 → res.getD j ivZero = ivShiftPoint (lTail.getD (j - 1) ivZero) (ds j)) ∧
      (∑ j ∈ Finset.Ico (1 : ℕ) 9, |(S : ℝ) * ((-2 : ℝ) * (α ^ j * ∑ k ∈ Finset.Ico j 15,
          (-1 : ℝ) ^ (k - 1) / (k : ℝ) * ((Nat.choose k j : ℕ) : ℝ) * (β ^ (k - j) * fM (k - j)))) - (ds j : ℝ)|) ≤
        14 + 5126 * eM + 60408 * ((Nat.div (Nat.add wBN Sm1) S : ℕ) : ℝ) := by
  obtain ⟨sA0, sA1, sA2, sA3, sA4, sA5, sA6, sA7, sA8, sA9, sA10, sA11, sA12, sA13, rfl⟩ := list_eq_14_s2 hsALen
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, rfl⟩ := list_eq_8 hLtLen
  set pL0 := Nat.mul (packBase B_M2L mA) m2lPacked
  delta unpack8Panel1Int at hres
  dsimp (config := { zeta := false }) only at hres
  extract_lets a2 a3 a4 a5 a6 a7 a8 pL6 r8 pL7 r7 pL8 r6 pL9 r5 pL10 r4 pL11 r3 pL12 r2 pL13 r1 at hres
  have hresEq := Option.some.inj hres; rw [← hresEq]
  have hα0 : 0 ≤ |α| := abs_nonneg α
  have hp1 : (a1 : ℝ) / S ≤ |α| ^ 1 ∧ |α| ^ 1 - (a1 : ℝ) / S ≤ ((2 * 1 - 1 : ℕ) : ℝ) / S :=
    ⟨by rw [pow_one]; exact ha1Lo, by rw [pow_one, show ((2 * 1 - 1 : ℕ) : ℝ) = 1 by norm_num]; exact ha1Hi⟩
  have hp2 : (a2 : ℝ) / S ≤ |α| ^ 2 ∧ |α| ^ 2 - (a2 : ℝ) / S ≤ ((2 * 2 - 1 : ℕ) : ℝ) / S := nat_pow_lo_step hα0 hα1 ha1Lo ha1Hi hp1.1 hp1.2 (by omega)
  have hp3 : (a3 : ℝ) / S ≤ |α| ^ 3 ∧ |α| ^ 3 - (a3 : ℝ) / S ≤ ((2 * 3 - 1 : ℕ) : ℝ) / S := nat_pow_lo_step hα0 hα1 ha1Lo ha1Hi hp2.1 hp2.2 (by omega)
  have hp4 : (a4 : ℝ) / S ≤ |α| ^ 4 ∧ |α| ^ 4 - (a4 : ℝ) / S ≤ ((2 * 4 - 1 : ℕ) : ℝ) / S := nat_pow_lo_step hα0 hα1 ha1Lo ha1Hi hp3.1 hp3.2 (by omega)
  have hp5 : (a5 : ℝ) / S ≤ |α| ^ 5 ∧ |α| ^ 5 - (a5 : ℝ) / S ≤ ((2 * 5 - 1 : ℕ) : ℝ) / S := nat_pow_lo_step hα0 hα1 ha1Lo ha1Hi hp4.1 hp4.2 (by omega)
  have hp6 : (a6 : ℝ) / S ≤ |α| ^ 6 ∧ |α| ^ 6 - (a6 : ℝ) / S ≤ ((2 * 6 - 1 : ℕ) : ℝ) / S := nat_pow_lo_step hα0 hα1 ha1Lo ha1Hi hp5.1 hp5.2 (by omega)
  have hp7 : (a7 : ℝ) / S ≤ |α| ^ 7 ∧ |α| ^ 7 - (a7 : ℝ) / S ≤ ((2 * 7 - 1 : ℕ) : ℝ) / S := nat_pow_lo_step hα0 hα1 ha1Lo ha1Hi hp6.1 hp6.2 (by omega)
  have hp8 : (a8 : ℝ) / S ≤ |α| ^ 8 ∧ |α| ^ 8 - (a8 : ℝ) / S ≤ ((2 * 8 - 1 : ℕ) : ℝ) / S := nat_pow_lo_step hα0 hα1 ha1Lo ha1Hi hp7.1 hp7.2 (by omega)
  clear_value a2 a3 a4 a5 a6 a7 a8
  have hB6 : B_M2L_6 = B_M2L ^ 6 := step2_consts_ok.2.2.1
  have hdiv_step : ∀ (x k : ℕ), Nat.div (x / B_M2L ^ k) B_M2L = x / B_M2L ^ (k + 1) := fun x k => by
    change (x / B_M2L ^ k) / B_M2L = x / B_M2L ^ (k + 1); rw [Nat.div_div_eq_div_mul, ← pow_succ]
  have hpL6 : pL6 = pL0 / B_M2L ^ 6 := by dsimp only [pL6]; change pL0 / B_M2L_6 = pL0 / B_M2L ^ 6; rw [hB6]
  have hpL7 : pL7 = pL0 / B_M2L ^ 7 := by dsimp only [pL7]; rw [hpL6]; exact hdiv_step pL0 6
  have hpL8 : pL8 = pL0 / B_M2L ^ 8 := by dsimp only [pL8]; rw [hpL7]; exact hdiv_step pL0 7
  have hpL9 : pL9 = pL0 / B_M2L ^ 9 := by dsimp only [pL9]; rw [hpL8]; exact hdiv_step pL0 8
  have hpL10 : pL10 = pL0 / B_M2L ^ 10 := by dsimp only [pL10]; rw [hpL9]; exact hdiv_step pL0 9
  have hpL11 : pL11 = pL0 / B_M2L ^ 11 := by dsimp only [pL11]; rw [hpL10]; exact hdiv_step pL0 10
  have hpL12 : pL12 = pL0 / B_M2L ^ 12 := by dsimp only [pL12]; rw [hpL11]; exact hdiv_step pL0 11
  have hpL13 : pL13 = pL0 / B_M2L ^ 13 := by dsimp only [pL13]; rw [hpL12]; exact hdiv_step pL0 12
  clear_value pL6 pL7 pL8 pL9 pL10 pL11 pL12 pL13
  let d8 := m2lStep1Int (pL0 / B_M2L ^ 6 % B_M2L) sA6 (cBiasList2.getD 6 0) a8 (dHalfList2.getD 6 0) true
  let d7 := m2lStep1Int (pL0 / B_M2L ^ 7 % B_M2L) sA7 (cBiasList2.getD 7 0) a7 (dHalfList2.getD 7 0) negB
  let d6 := m2lStep1Int (pL0 / B_M2L ^ 8 % B_M2L) sA8 (cBiasList2.getD 8 0) a6 (dHalfList2.getD 8 0) true
  let d5 := m2lStep1Int (pL0 / B_M2L ^ 9 % B_M2L) sA9 (cBiasList2.getD 9 0) a5 (dHalfList2.getD 9 0) negB
  let d4 := m2lStep1Int (pL0 / B_M2L ^ 10 % B_M2L) sA10 (cBiasList2.getD 10 0) a4 (dHalfList2.getD 10 0) true
  let d3 := m2lStep1Int (pL0 / B_M2L ^ 11 % B_M2L) sA11 (cBiasList2.getD 11 0) a3 (dHalfList2.getD 11 0) negB
  let d2 := m2lStep1Int (pL0 / B_M2L ^ 12 % B_M2L) sA12 (cBiasList2.getD 12 0) a2 (dHalfList2.getD 12 0) true
  let d1 := m2lStep1Int (pL0 / B_M2L ^ 13 % B_M2L) sA13 (cBiasList2.getD 13 0) a1 (dHalfList2.getD 13 0) negB
  let ds : ℕ → ℤ := fun j => match j with
    | 1 => d1 | 2 => d2 | 3 => d3 | 4 => d4 | 5 => d5 | 6 => d6 | 7 => d7 | 8 => d8 | _ => 0
  have hmod_norm : ∀ x : ℕ, Nat.mod x B_M2L = x % B_M2L := fun _ => rfl
  refine ⟨ds, rfl, rfl, ?_, ?_⟩
  · intro j hj1 hj2
    match j with
    | 1 => simp only [List.getD_cons_zero, List.getD_cons_succ, ds, d1, r1, hpL13, cBiasList2, dHalfList2, hmod_norm]; rfl
    | 2 => simp only [List.getD_cons_zero, List.getD_cons_succ, ds, d2, r2, hpL12, cBiasList2, dHalfList2, hmod_norm]
    | 3 => simp only [List.getD_cons_zero, List.getD_cons_succ, ds, d3, r3, hpL11, cBiasList2, dHalfList2, hmod_norm]
    | 4 => simp only [List.getD_cons_zero, List.getD_cons_succ, ds, d4, r4, hpL10, cBiasList2, dHalfList2, hmod_norm]
    | 5 => simp only [List.getD_cons_zero, List.getD_cons_succ, ds, d5, r5, hpL9, cBiasList2, dHalfList2, hmod_norm]
    | 6 => simp only [List.getD_cons_zero, List.getD_cons_succ, ds, d6, r6, hpL8, cBiasList2, dHalfList2, hmod_norm]
    | 7 => simp only [List.getD_cons_zero, List.getD_cons_succ, ds, d7, r7, hpL7, cBiasList2, dHalfList2, hmod_norm]
    | 8 => simp only [List.getD_cons_zero, List.getD_cons_succ, ds, d8, r8, hpL6, cBiasList2, dHalfList2, hmod_norm]
    | 0 => omega
    | n + 9 => omega
  · have hbnd : ∀ j ∈ Finset.Ico (1 : ℕ) 9,
        |(S : ℝ) * ((-2 : ℝ) * (α ^ j * ∑ k ∈ Finset.Ico j 15,
          (-1 : ℝ) ^ (k - 1) / (k : ℝ) * ((Nat.choose k j : ℕ) : ℝ) * (β ^ (k - j) * fM (k - j)))) - (ds j : ℝ)| ≤
        1 + 2 * (eM + ((2 * j - 1 : ℕ) : ℝ) * ((Nat.div (Nat.add wBN Sm1) S : ℕ) : ℝ)) *
          ∑ k ∈ Finset.Ico j 15, ((Nat.choose k j : ℕ) : ℝ) / (k : ℝ) := by
      intro j hj; have hj' := Finset.mem_Ico.mp hj
      have hmk := fun m hm aP nt hL hH hnt =>
        m2l_conv_step_bound (m := m) (aPow := aP) (wBN := wBN) (negB := negB) (negTerm := nt)
          hm hmA heM0 hA hβ1 hMabs hα1 hαSign hL hH hnt
      match j with
      | 1 => have h := hmk 13 (by omega) a1 negB hp1.1 hp1.2 rfl; dsimp only at h; simpa only [ds, d1, ← hsA 13 (by omega), List.getD_cons_zero, List.getD_cons_succ] using h
      | 2 => have h := hmk 12 (by omega) a2 true hp2.1 hp2.2 rfl; dsimp only at h; simpa only [ds, d2, ← hsA 12 (by omega), List.getD_cons_zero, List.getD_cons_succ] using h
      | 3 => have h := hmk 11 (by omega) a3 negB hp3.1 hp3.2 rfl; dsimp only at h; simpa only [ds, d3, ← hsA 11 (by omega), List.getD_cons_zero, List.getD_cons_succ] using h
      | 4 => have h := hmk 10 (by omega) a4 true hp4.1 hp4.2 rfl; dsimp only at h; simpa only [ds, d4, ← hsA 10 (by omega), List.getD_cons_zero, List.getD_cons_succ] using h
      | 5 => have h := hmk 9 (by omega) a5 negB hp5.1 hp5.2 rfl; dsimp only at h; simpa only [ds, d5, ← hsA 9 (by omega), List.getD_cons_zero, List.getD_cons_succ] using h
      | 6 => have h := hmk 8 (by omega) a6 true hp6.1 hp6.2 rfl; dsimp only at h; simpa only [ds, d6, ← hsA 8 (by omega), List.getD_cons_zero, List.getD_cons_succ] using h
      | 7 => have h := hmk 7 (by omega) a7 negB hp7.1 hp7.2 rfl; dsimp only at h; simpa only [ds, d7, ← hsA 7 (by omega), List.getD_cons_zero, List.getD_cons_succ] using h
      | 8 => have h := hmk 6 (by omega) a8 true hp8.1 hp8.2 rfl; dsimp only at h; simpa only [ds, d8, ← hsA 6 (by omega), List.getD_cons_zero, List.getD_cons_succ] using h
      | 0 => omega
      | n + 9 => omega
    have hsub : (∑ j ∈ Finset.Ico (1 : ℕ) 9, (1 + 2 * (eM + ((2 * j - 1 : ℕ) : ℝ) * ((Nat.div (Nat.add wBN Sm1) S : ℕ) : ℝ)) *
          ∑ k ∈ Finset.Ico j 15, ((Nat.choose k j : ℕ) : ℝ) / (k : ℝ))) ≤
        ∑ j ∈ Finset.Ico (1 : ℕ) 15, (1 + 2 * (eM + ((2 * j - 1 : ℕ) : ℝ) * ((Nat.div (Nat.add wBN Sm1) S : ℕ) : ℝ)) *
          ∑ k ∈ Finset.Ico j 15, ((Nat.choose k j : ℕ) : ℝ) / (k : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hj).1, by have := (Finset.mem_Ico.mp hj).2; omega⟩)
        (fun j _ _ => by
          have h1 : 0 ≤ ∑ k ∈ Finset.Ico j 15, ((Nat.choose k j : ℕ) : ℝ) / (k : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
          have h2 : 0 ≤ eM + ((2 * j - 1 : ℕ) : ℝ) * ((Nat.div (Nat.add wBN Sm1) S : ℕ) : ℝ) := by positivity
          linarith [mul_nonneg h2 h1])
    refine ((Finset.sum_le_sum hbnd).trans hsub).trans ?_
    obtain ⟨hS1, hS2, _⟩ := step2_err_sums_ok
    have hsplit : ∑ j ∈ Finset.Ico (1 : ℕ) 15, (1 + 2 * (eM + ((2 * j - 1 : ℕ) : ℝ) * ((Nat.div (Nat.add wBN Sm1) S : ℕ) : ℝ)) *
          ∑ k ∈ Finset.Ico j 15, ((Nat.choose k j : ℕ) : ℝ) / (k : ℝ)) =
        14 + 2 * eM * (∑ j ∈ Finset.Ico (1 : ℕ) 15, ∑ k ∈ Finset.Ico j 15, ((Nat.choose k j : ℕ) : ℝ) / (k : ℝ)) +
        2 * ((Nat.div (Nat.add wBN Sm1) S : ℕ) : ℝ) * (∑ j ∈ Finset.Ico (1 : ℕ) 15, ((2 * j - 1 : ℕ) : ℝ) * ∑ k ∈ Finset.Ico j 15, ((Nat.choose k j : ℕ) : ℝ) / (k : ℝ)) := by
      have hcard : ∑ _ ∈ Finset.Ico (1 : ℕ) 15, (1 : ℝ) = 14 := by norm_num
      rw [Finset.sum_add_distrib, hcard, Finset.mul_sum, Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsplit]
    have hm1 := mul_le_mul_of_nonneg_left hS1 (by linarith : 0 ≤ 2 * eM)
    have hm2 := mul_le_mul_of_nonneg_left hS2 (by positivity : 0 ≤ 2 * ((Nat.div (Nat.add wBN Sm1) S : ℕ) : ℝ))
    linarith

private lemma neg2Log_err_bound {ad wBN : ℕ} {m0 : ℝ} {m0Iv : Iv}
    (hadPos : 0 < ad) (had16 : ad ≤ S16) (hm0 : InIv m0 m0Iv) (hm0abs : |m0| ≤ (wBN : ℝ) / S) :
    let lg := logDivBiased ad S
    let dLg := Nat.sub lg.2 lg.1
    let neg2Log := intDivPos (Int.mul (Int.sub (Int.ofNat LOG_BIAS) (Int.ofNat lg.1)) m0Iv.1) S_HALF
    let wBNc := Nat.div (Nat.add wBN Sm1) S
    |(S : ℝ) * ((-2 : ℝ) * Real.log ((ad : ℝ) / S) * m0) - (neg2Log : ℝ)| ≤
      258 * ((m0Iv.2 : ℝ) - (m0Iv.1 : ℝ)) + 2 * (wBNc : ℝ) * (dLg : ℝ) + 1 := by
  intro lg dLg neg2Log wBNc
  obtain ⟨hS2, hSHpos, _, hS16, _⟩ := step2_consts_ok
  have had16' : ad ≤ 16 * S := by rwa [← hS16]
  have hlt1 : ad < S * 2 ^ 128 := by
    have h16 : 16 < 2 ^ 128 := by decide
    nlinarith [S_pos]
  have hlt2 : S ≤ ad * 2 ^ 128 := by
    have hS2' : S ≤ 2 ^ 128 := by decide
    exact hS2'.trans (Nat.le_mul_of_pos_left _ hadPos)
  have hlg := AuxCommon.logDivBiased_sound hadPos S_pos hlt1 hlt2
  have hlogSEq : logS = S := rfl
  rw [hlogSEq] at hlg
  have hlgLe : lg.1 ≤ lg.2 := by
    have h1 : (lg.1 : ℝ) ≤ (lg.2 : ℝ) := by linarith [hlg.1, hlg.2]
    exact_mod_cast h1
  have hdLgR : (dLg : ℝ) = (lg.2 : ℝ) - (lg.1 : ℝ) := by
    change ((lg.2 - lg.1 : ℕ) : ℝ) = _; exact Nat.cast_sub hlgLe
  have hadR : (ad : ℝ) / S ≤ 16 := by
    rw [div_le_iff₀ Sr_pos]; exact_mod_cast had16'
  have hadRpos : 0 < (ad : ℝ) / S := div_pos (Nat.cast_pos.mpr hadPos) Sr_pos
  have hlog16 : Real.log ((ad : ℝ) / S) ≤ 15 := by
    have hexp : (16 : ℝ) ≤ Real.exp 15 := by linarith [Real.add_one_le_exp (15 : ℝ)]
    have hle := Real.log_le_log hadRpos (hadR.trans hexp)
    rwa [Real.log_exp] at hle
  have hLB : (LOG_BIAS : ℝ) = 128 * (S : ℝ) := by exact_mod_cast log_bias_128
  have hlgAbs : |((lg.1 : ℝ) - (LOG_BIAS : ℝ)) / S| ≤ 129 := by
    rw [abs_le]; constructor
    · rw [le_div_iff₀ Sr_pos, hLB]; linarith [Nat.cast_nonneg (α := ℝ) lg.1, Sr_pos]
    · rw [div_le_iff₀ Sr_pos]; nlinarith [hlg.1, hlog16, Sr_pos]
  have hdiv := intDivPos_err (Int.mul (Int.sub (Int.ofNat LOG_BIAS) (Int.ofNat lg.1)) m0Iv.1) hSHpos
  have hS2R : (S : ℝ) = 2 * (S_HALF : ℝ) := by exact_mod_cast hS2
  have hSHR : (0 : ℝ) < (S_HALF : ℝ) := by exact_mod_cast hSHpos
  have happrox : ((Int.mul (Int.sub (Int.ofNat LOG_BIAS) (Int.ofNat lg.1)) m0Iv.1 : ℤ) : ℝ) / (S_HALF : ℝ) =
      (-2 : ℝ) * (((lg.1 : ℝ) - (LOG_BIAS : ℝ)) / S) * (m0Iv.1 : ℝ) := by
    change ((((LOG_BIAS : ℤ) - (lg.1 : ℤ)) * m0Iv.1 : ℤ) : ℝ) / (S_HALF : ℝ) = _
    push_cast; rw [hS2R]; field_simp [hSHR.ne']; ring
  rw [happrox] at hdiv
  have hwBN_le : (wBN : ℝ) / S ≤ (wBNc : ℝ) := by
    have hdm := Nat.div_add_mod (wBN + Sm1) S
    have hlt := Nat.mod_lt (wBN + Sm1) S_pos
    have hSm1 : Sm1 + 1 = S := by decide
    have hle : wBN ≤ wBNc * S := by
      change wBN ≤ ((wBN + Sm1) / S) * S; rw [Nat.mul_comm] at hdm; omega
    rw [div_le_iff₀ Sr_pos]; exact_mod_cast hle
  have hcore : |(S : ℝ) * ((-2 : ℝ) * Real.log ((ad : ℝ) / S) * m0) -
      (-2 : ℝ) * (((lg.1 : ℝ) - (LOG_BIAS : ℝ)) / S) * (m0Iv.1 : ℝ)| ≤
      258 * ((m0Iv.2 : ℝ) - (m0Iv.1 : ℝ)) + 2 * (wBNc : ℝ) * (dLg : ℝ) := by
    have hrew : (S : ℝ) * ((-2 : ℝ) * Real.log ((ad : ℝ) / S) * m0) -
        (-2 : ℝ) * (((lg.1 : ℝ) - (LOG_BIAS : ℝ)) / S) * (m0Iv.1 : ℝ) =
        (-2 : ℝ) * (Real.log ((ad : ℝ) / S) - ((lg.1 : ℝ) - (LOG_BIAS : ℝ)) / S) * ((S : ℝ) * m0) +
        (-2 : ℝ) * (((lg.1 : ℝ) - (LOG_BIAS : ℝ)) / S) * ((S : ℝ) * m0 - (m0Iv.1 : ℝ)) := by ring
    rw [hrew]
    have hlogDiff1 : 0 ≤ Real.log ((ad : ℝ) / S) - ((lg.1 : ℝ) - (LOG_BIAS : ℝ)) / S := by
      rw [sub_nonneg, div_le_iff₀ Sr_pos]; linarith [hlg.1]
    have hlogDiff2 : Real.log ((ad : ℝ) / S) - ((lg.1 : ℝ) - (LOG_BIAS : ℝ)) / S ≤ (dLg : ℝ) / S := by
      have h2 : Real.log ((ad : ℝ) / S) ≤ ((lg.2 : ℝ) - (LOG_BIAS : ℝ)) / S :=
        (le_div_iff₀ Sr_pos).mpr (by linarith [hlg.2])
      rw [sub_div] at h2
      rw [hdLgR, sub_div, sub_div]; linarith
    have t1 : |(-2 : ℝ) * (Real.log ((ad : ℝ) / S) - ((lg.1 : ℝ) - (LOG_BIAS : ℝ)) / S) * ((S : ℝ) * m0)| ≤
        2 * (wBNc : ℝ) * (dLg : ℝ) := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_nonneg hlogDiff1, abs_mul, abs_of_pos Sr_pos]
      have hm1 : (S : ℝ) * |m0| ≤ (S : ℝ) * (wBNc : ℝ) :=
        mul_le_mul_of_nonneg_left (hm0abs.trans hwBN_le) Sr_pos.le
      have hm2 := mul_le_mul (mul_le_mul_of_nonneg_left hlogDiff2 (by norm_num : (0 : ℝ) ≤ 2)) hm1 (by positivity) (by positivity)
      have hsimp : 2 * ((dLg : ℝ) / S) * ((S : ℝ) * (wBNc : ℝ)) = 2 * (wBNc : ℝ) * (dLg : ℝ) := by
        field_simp [Sr_pos.ne']
      linarith
    have t2 : |(-2 : ℝ) * (((lg.1 : ℝ) - (LOG_BIAS : ℝ)) / S) * ((S : ℝ) * m0 - (m0Iv.1 : ℝ))| ≤
        258 * ((m0Iv.2 : ℝ) - (m0Iv.1 : ℝ)) := by
      rcases hm0 with ⟨h1, h2⟩
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_nonneg (show 0 ≤ (S : ℝ) * m0 - (m0Iv.1 : ℝ) by linarith)]
      have hm1 := mul_le_mul (mul_le_mul_of_nonneg_left hlgAbs (by norm_num : (0 : ℝ) ≤ 2)) (show (S : ℝ) * m0 - (m0Iv.1 : ℝ) ≤ (m0Iv.2 : ℝ) - (m0Iv.1 : ℝ) by linarith) (by linarith) (by norm_num)
      linarith
    exact (abs_add_le _ _).trans (by linarith)
  have htri := abs_sub_le ((S : ℝ) * ((-2 : ℝ) * Real.log ((ad : ℝ) / S) * m0))
    ((-2 : ℝ) * (((lg.1 : ℝ) - (LOG_BIAS : ℝ)) / S) * (m0Iv.1 : ℝ)) (neg2Log : ℝ)
  linarith

private lemma m2l_assemble_encl {K : ℕ}
    {f pot : ℝ → ℝ} {m h : ℝ}
    {l0 : Iv} {lTail res : List Iv} {c0Delta errTot : ℤ}
    {cjExact : ℕ → ℝ} {ds : ℕ → ℤ}
    (hLlen : (l0 :: lTail).length = K + 1)
    (hL : LocalPolyEnclVar f m h (l0 :: lTail))
    (hresLen : res.length = K + 1)
    (hres0 : res.getD 0 ivZero = (Int.sub (Int.add l0.1 c0Delta) errTot, Int.add (Int.add l0.2 c0Delta) errTot))
    (hresJ : ∀ j, 1 ≤ j → j ≤ K → res.getD j ivZero = ivShiftPoint (lTail.getD (j - 1) ivZero) (ds j))
    (hremBnd : ∀ u : ℝ, |u| ≤ 1 →
      |(S : ℝ) * ((-2 : ℝ) * (pot (m + h * u) - ∑ j ∈ Finset.Ico (1 : ℕ) (K + 1), cjExact j * u ^ j) +
        ∑ j ∈ Finset.Ico (1 : ℕ) (K + 1), ((-2 : ℝ) * cjExact j - (ds j : ℝ) / S) * u ^ j) - (c0Delta : ℝ)| ≤ (errTot : ℝ)) :
    LocalPolyEnclVar (fun x => f x + (-2 : ℝ) * pot x) m h res := by
  intro u hu
  obtain ⟨cL, hcL_iv, hcL_eq⟩ := hL u hu
  let rem0 : ℝ := (-2 : ℝ) * (pot (m + h * u) - ∑ j ∈ Finset.Ico (1 : ℕ) (K + 1), cjExact j * u ^ j) +
    ∑ j ∈ Finset.Ico (1 : ℕ) (K + 1), ((-2 : ℝ) * cjExact j - (ds j : ℝ) / S) * u ^ j
  let cNew : ℕ → ℝ := fun j => if j = 0 then cL 0 + rem0 else cL j + (ds j : ℝ) / S
  refine ⟨cNew, ?_, ?_⟩
  · intro j hj; rw [hresLen] at hj
    cases j with
    | zero =>
      rw [hres0]; simp only [cNew, ↓reduceIte]
      have hcL0 : InIv (cL 0) l0 := by simpa using hcL_iv 0 (by omega)
      rcases hcL0 with ⟨h1, h2⟩; have ha := abs_le.mp (hremBnd u hu)
      dsimp only [InIv]; rw [mul_add]
      change (((l0.1 + c0Delta) - errTot : ℤ) : ℝ) ≤ _ ∧ _ ≤ (((l0.2 + c0Delta) + errTot : ℤ) : ℝ)
      push_cast; exact ⟨by linarith, by linarith⟩
    | succ j' =>
      rw [hresJ (j' + 1) (by omega) (by omega)]; simp only [cNew, Nat.succ_ne_zero, ↓reduceIte]
      have hget : lTail.getD j' ivZero = (l0 :: lTail).getD (j' + 1) ivZero := rfl
      rw [show j' + 1 - 1 = j' by omega, hget]
      exact ivShiftPoint_inIv (hcL_iv (j' + 1) (by omega))
  · rw [hresLen, Finset.sum_range_succ']
    simp only [cNew, ↓reduceIte, Nat.succ_ne_zero, pow_zero, mul_one]
    have hIco : ∑ x ∈ Finset.range K, (cL (x + 1) + (ds (x + 1) : ℝ) / S) * u ^ (x + 1) =
        (∑ x ∈ Finset.range K, cL (x + 1) * u ^ (x + 1)) +
        ∑ j ∈ Finset.Ico (1 : ℕ) (K + 1), (ds j : ℝ) / S * u ^ j := by
      have hsplit : ∑ x ∈ Finset.range K, (cL (x + 1) + (ds (x + 1) : ℝ) / S) * u ^ (x + 1) =
          (∑ x ∈ Finset.range K, cL (x + 1) * u ^ (x + 1)) + ∑ x ∈ Finset.range K, (ds (x + 1) : ℝ) / S * u ^ (x + 1) := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [hsplit]
      apply congrArg (HAdd.hAdd _)
      refine Finset.sum_bij (fun x _ => x + 1) ?_ ?_ ?_ ?_
      · intro x hx; rw [Finset.mem_range] at hx; rw [Finset.mem_Ico]; omega
      · intro x1 _ x2 _ h; omega
      · intro j hj; rw [Finset.mem_Ico] at hj; exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _; rfl
    have hfEq : f (m + h * u) = cL 0 + ∑ x ∈ Finset.range K, cL (x + 1) * u ^ (x + 1) := by
      rw [hcL_eq, hLlen, Finset.sum_range_succ']; simp [add_comm]
    have hremSum : rem0 + ∑ j ∈ Finset.Ico (1 : ℕ) (K + 1), (ds j : ℝ) / S * u ^ j = (-2 : ℝ) * pot (m + h * u) := by
      dsimp only [rem0]
      have hcancel : (∑ j ∈ Finset.Ico (1 : ℕ) (K + 1), ((-2 : ℝ) * cjExact j - (ds j : ℝ) / S) * u ^ j) +
          ∑ j ∈ Finset.Ico (1 : ℕ) (K + 1), (ds j : ℝ) / S * u ^ j =
          (-2 : ℝ) * ∑ j ∈ Finset.Ico (1 : ℕ) (K + 1), cjExact j * u ^ j := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      linarith only [hcancel]
    rw [hIco, hfEq]; linarith only [hremSum]

private lemma m2l_rem0_tri_bound {K N : ℕ} {d u eLog eSer eTail eSum err : ℝ}
    {fM : ℕ → ℝ} {β : ℝ} {cjExact : ℕ → ℝ} {ds : ℕ → ℤ} {neg2Log neg2C0Ser c0Delta : ℤ}
    (hu : |u| ≤ 1) (hc0DeltaR : (c0Delta : ℝ) = (neg2Log : ℝ) + (neg2C0Ser : ℝ))
    (hlogErr : |(S : ℝ) * ((-2 : ℝ) * Real.log |d| * fM 0) - (neg2Log : ℝ)| ≤ eLog)
    (hserErr : |(S : ℝ) * ((-2 : ℝ) * ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) * (β ^ (k + 1) * fM (k + 1))) - (neg2C0Ser : ℝ)| ≤ eSer)
    (htailS : (S : ℝ) * |err| ≤ eTail)
    (hdsErr : ∑ j ∈ Finset.Ico (1 : ℕ) (K + 1), |(S : ℝ) * ((-2 : ℝ) * cjExact j) - (ds j : ℝ)| ≤ eSum) :
    let c0Exact : ℝ := Real.log |d| * fM 0 + ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) * (β ^ (k + 1) * fM (k + 1))
    |(S : ℝ) * ((-2 : ℝ) * (c0Exact + err) +
      ∑ j ∈ Finset.Ico (1 : ℕ) (K + 1), ((-2 : ℝ) * cjExact j - (ds j : ℝ) / S) * u ^ j) - (c0Delta : ℝ)| ≤
      eLog + eSer + 2 * eTail + eSum := by
  intro c0Exact
  have hrew : (S : ℝ) * ((-2 : ℝ) * (c0Exact + err) +
        ∑ j ∈ Finset.Ico (1 : ℕ) (K + 1), ((-2 : ℝ) * cjExact j - (ds j : ℝ) / S) * u ^ j) - (c0Delta : ℝ) =
      ((S : ℝ) * ((-2 : ℝ) * Real.log |d| * fM 0) - (neg2Log : ℝ)) +
      ((S : ℝ) * ((-2 : ℝ) * ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) * (β ^ (k + 1) * fM (k + 1))) - (neg2C0Ser : ℝ)) +
      (-2 : ℝ) * ((S : ℝ) * err) +
      ∑ j ∈ Finset.Ico (1 : ℕ) (K + 1), ((S : ℝ) * ((-2 : ℝ) * cjExact j) - (ds j : ℝ)) * u ^ j := by
    dsimp only [c0Exact]; rw [hc0DeltaR, mul_add, Finset.mul_sum]
    have hmul : ∀ j ∈ Finset.Ico (1 : ℕ) (K + 1), (S : ℝ) * (((-2 : ℝ) * cjExact j - (ds j : ℝ) / S) * u ^ j) =
        ((S : ℝ) * ((-2 : ℝ) * cjExact j) - (ds j : ℝ)) * u ^ j := fun j _ => by field_simp [Sr_pos.ne']
    rw [Finset.sum_congr rfl hmul]; ring
  rw [hrew]
  have htailAbs : |(-2 : ℝ) * ((S : ℝ) * err)| ≤ 2 * eTail := by
    rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul, abs_of_pos Sr_pos]; linarith
  have hsumJ : |∑ j ∈ Finset.Ico (1 : ℕ) (K + 1), ((S : ℝ) * ((-2 : ℝ) * cjExact j) - (ds j : ℝ)) * u ^ j| ≤ eSum := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => ?_).trans hdsErr)
    rw [abs_mul, abs_pow]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg u) hu)
  have htri1 := abs_add_le (((S : ℝ) * ((-2 : ℝ) * Real.log |d| * fM 0) - (neg2Log : ℝ)) +
    ((S : ℝ) * ((-2 : ℝ) * ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) * (β ^ (k + 1) * fM (k + 1))) - (neg2C0Ser : ℝ)) +
    (-2 : ℝ) * ((S : ℝ) * err)) (∑ j ∈ Finset.Ico (1 : ℕ) (K + 1), ((S : ℝ) * ((-2 : ℝ) * cjExact j) - (ds j : ℝ)) * u ^ j)
  have htri2 := abs_add_le (((S : ℝ) * ((-2 : ℝ) * Real.log |d| * fM 0) - (neg2Log : ℝ)) +
    ((S : ℝ) * ((-2 : ℝ) * ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) * (β ^ (k + 1) * fM (k + 1))) - (neg2C0Ser : ℝ)))
    ((-2 : ℝ) * ((S : ℝ) * err))
  have htri3 := abs_add_le ((S : ℝ) * ((-2 : ℝ) * Real.log |d| * fM 0) - (neg2Log : ℝ))
    ((S : ℝ) * ((-2 : ℝ) * ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) * (β ^ (k + 1) * fM (k + 1))) - (neg2C0Ser : ℝ))
  linarith only [htri1, htri2, htri3, hlogErr, hserErr, htailAbs, hsumJ]

private lemma addM2L14Panel1IntCoreThr_sound {N : ℕ} {e G : ℕ → ℝ} {getKnot : Nat → Int} {getHeight getSlope : Nat → Iv}
    (hD : DataValid N e G getKnot getHeight getSlope)
    {f : ℝ → ℝ} {l0 : Iv} {lTail res : List Iv} {mP mB : Int} {thr b1 b2 hPN hBN wBN ad rhoHi tail a1 b1' : ℕ}
    {MB : List Iv} {negA : Bool}
    (hhPN : 0 < hPN) (hLlen : (l0 :: lTail).length = 9 ∨ (l0 :: lTail).length = 15)
    (hL : LocalPolyEnclVar f ((mP : ℝ) / S) ((hPN : ℝ) / S) (l0 :: lTail))
    (hB : NodeValid N e G (b1, b2, mB, Int.ofNat hBN, Int.ofNat wBN, MB))
    (hsa : intSignAbs (Int.sub mP mB) = (negA, ad)) (hadPos : 0 < ad)
    (hrhoLt : rhoHi < S) (had16 : ad ≤ S16)
    (hrho : rhoHi = Nat.div (Nat.add (Nat.mul S (Nat.add hPN hBN)) (Nat.sub ad 1)) ad)
    (htail : tail = panelTail15Nat wBN rhoHi)
    (ha1 : a1 = Nat.div (Nat.mul S hPN) ad) (hb1 : b1' = Nat.div (Nat.mul S hBN) ad)
    (hres : addM2L14Panel1IntCoreThr thr ad wBN rhoHi tail a1 b1' (!negA) l0 lTail MB = some res) :
    (res.length = 9 ∨ res.length = 15) ∧
    LocalPolyEnclVar (fun x => f x + (-2 : ℝ) * ∑ k ∈ Finset.Ico b1 b2, ∫ y, Real.log |x - y| * pwPiece e G k y)
      ((mP : ℝ) / S) ((hPN : ℝ) / S) res := by
  have ⟨_, _, hBhPos, _, _, hBMlen, hBM, _, _⟩ := hB
  delta addM2L14Panel1IntCoreThr at hres; dsimp only at hres
  generalize hpk : pack14Panel1Int b1' (!negA) MB = pk at hres
  rcases pk with ⟨bad, pv, neg2C0Ser, w0, sumW, sAs⟩
  dsimp only at hres
  cases hbad : Nat.beq bad 0 with
  | false => rw [hbad] at hres; cases hres
  | true =>
    rw [hbad] at hres; dsimp only at hres
    have hbad0 : bad = 0 := Nat.beq_eq.mp hbad
    subst hbad0
    have hadEq : ad = (mP - mB).natAbs := by
      have h := congrArg Prod.snd hsa; dsimp only at h
      change ad = (Int.sub mP mB).natAbs; rw [← h]; cases Int.sub mP mB <;> rfl
    have hnegAEq : negA = decide (mP < mB) := by
      have h := congrArg Prod.fst hsa; dsimp only at h; rw [← h]
      unfold intSignAbs; cases hz : Int.sub mP mB with
      | ofNat n =>
        have : ¬(mP < mB) := by change mP - mB = (n : ℤ) at hz; omega
        simp [this]
      | negSucc n =>
        have : mP < mB := by change mP - mB = Int.negSucc n at hz; omega
        simp [this]
    let m : ℝ := (mP : ℝ) / S; let h : ℝ := (hPN : ℝ) / S
    let mB_r : ℝ := (mB : ℝ) / S; let hB_r : ℝ := (hBN : ℝ) / S
    let d : ℝ := m - mB_r; let α : ℝ := h / d; let β : ℝ := -hB_r / d; let ρ : ℝ := (h + hB_r) / |d|
    have hd_eq : d = ((mP - mB : Int) : ℝ) / S := by dsimp [d, m, mB_r]; push_cast; ring
    have hd_abs : |d| = (ad : ℝ) / S := by
      rw [hd_eq, abs_div, abs_of_pos Sr_pos, hadEq, ← Int.cast_abs, Int.abs_eq_natAbs]; rfl
    have hρ_eq : ρ = ((Nat.add hPN hBN : ℕ) : ℝ) / (ad : ℝ) := by
      dsimp [ρ, h, hB_r]; rw [hd_abs]; push_cast; field_simp [Sr_pos.ne']
    have hρ0 : 0 ≤ ρ := by rw [hρ_eq]; positivity
    have hρHi : ρ ≤ (rhoHi : ℝ) / S := by
      rw [hρ_eq, hrho]; have := (nat_div_scale_bounds (hN := Nat.add hPN hBN) hadPos).2
      rwa [nat_mul_comm2 S]
    have hρ1 : ρ < 1 := lt_of_le_of_lt hρHi ((div_lt_one Sr_pos).mpr (by exact_mod_cast hrhoLt))
    have hα_abs : |α| = (hPN : ℝ) / (ad : ℝ) := by
      dsimp [α, h]; rw [abs_div, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) Sr_pos.le), hd_abs]; field_simp [Sr_pos.ne']
    have hβ_abs : |β| = (hBN : ℝ) / (ad : ℝ) := by
      dsimp [β, hB_r]; rw [abs_div, abs_neg, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) Sr_pos.le), hd_abs]; field_simp [Sr_pos.ne']
    have hρSum : |α| + |β| = ρ := by
      rw [hα_abs, hβ_abs, hρ_eq, ← add_div]
      change ((hPN : ℝ) + (hBN : ℝ)) / (ad : ℝ) = ((hPN + hBN : ℕ) : ℝ) / (ad : ℝ); push_cast; rfl
    have hα1 : |α| ≤ 1 := by linarith [abs_nonneg β, hρSum, hρ1]
    have hβ1 : |β| ≤ 1 := by linarith [abs_nonneg α, hρSum, hρ1]
    have hαSign : α = (if !negA then 1 else -1) * |α| := by
      rw [hα_abs, hnegAEq]; by_cases hlt : mP < mB
      · have hR : ((mP - mB : Int) : ℝ) = -(ad : ℝ) := by
          have hZ : mP - mB = -((ad : ℕ) : ℤ) := by rw [hadEq]; omega
          rw [hZ]; push_cast; rfl
        simp only [hlt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, α, h, hd_eq, hR]; field_simp [Sr_pos.ne']
      · have hR : ((mP - mB : Int) : ℝ) = (ad : ℝ) := by
          have hZ : mP - mB = ((ad : ℕ) : ℤ) := by rw [hadEq]; omega
          exact_mod_cast hZ
        simp only [hlt, decide_false, Bool.not_false, ↓reduceIte, α, h, hd_eq, hR]; field_simp [Sr_pos.ne']
    have hβSign : β = (if !negA then -1 else 1) * |β| := by
      rw [hβ_abs, hnegAEq]; by_cases hlt : mP < mB
      · have hR : ((mP - mB : Int) : ℝ) = -(ad : ℝ) := by
          have hZ : mP - mB = -((ad : ℕ) : ℤ) := by rw [hadEq]; omega
          rw [hZ]; push_cast; rfl
        simp only [hlt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, β, hB_r, hd_eq, hR]; field_simp [Sr_pos.ne']
      · have hR : ((mP - mB : Int) : ℝ) = (ad : ℝ) := by
          have hZ : mP - mB = ((ad : ℕ) : ℤ) := by rw [hadEq]; omega
          exact_mod_cast hZ
        simp only [hlt, decide_false, Bool.not_false, ↓reduceIte, β, hB_r, hd_eq, hR]; field_simp [Sr_pos.ne']
    have hsepNat : (Int.ofNat hPN + Int.ofNat hBN).natAbs < (mP - mB).natAbs := by
      rw [hρ_eq, div_lt_one (by exact_mod_cast hadPos)] at hρ1
      have hlt : hPN + hBN < ad := by exact_mod_cast hρ1
      rw [← hadEq]; change ((hPN + hBN : ℕ) : ℤ).natAbs < ad; simpa only [Int.natAbs_natCast] using hlt
    obtain ⟨ha1Lo, ha1Hi⟩ := nat_div_lo_err (num := hPN) hadPos
    obtain ⟨hb1Lo, hb1Hi⟩ := nat_div_lo_err (num := hBN) hadPos
    rw [← ha1, ← hα_abs] at ha1Lo ha1Hi
    rw [← hb1, ← hβ_abs] at hb1Lo hb1Hi
    let fM : ℕ → ℝ := fun r => blockNormMoment e G b1 b2 mB_r hB_r r
    have hMiv : ∀ k ≤ 14, InIv (fM k) (MB.getD k ivZero) := fun k hk => by simpa [fM, mB_r, hB_r] using hBM k hk
    have hMabs : ∀ k ≤ 14, |fM k| ≤ (wBN : ℝ) / S := fun k _ => by simpa [fM, mB_r, hB_r] using abs_blockNormMoment_le_wHi hD hB k
    obtain ⟨mA, hmA, hpv, hsALen, hsA, hA, hw0nn, hw0Eq, heM0, hserErr⟩ :=
      pack14Panel1Int_spec hBMlen hMiv hMabs hβ1 hβSign hb1Lo hb1Hi hpk
    have hm0B : InIv (fM 0) (MB.headD ivZero) := by
      have h0 := hMiv 0 (Nat.zero_le _)
      cases hc : MB with | nil => rw [hc] at hBMlen; simp [P_ORD] at hBMlen | cons _ _ => simpa [hc] using h0
    have hlogErr := neg2Log_err_bound hadPos had16 hm0B (hMabs 0 (by omega))
    dsimp only at hlogErr
    rw [← hd_abs] at hlogErr
    let lg := logDivBiased ad S
    let dLg := Nat.sub lg.2 lg.1
    let neg2Log := intDivPos (Int.mul (Int.sub (Int.ofNat LOG_BIAS) (Int.ofNat lg.1)) (MB.headD ivZero).1) S_HALF
    let wBNc := Nat.div (Nat.add wBN Sm1) S
    let eMI : ℤ := Int.add sumW (Int.ofNat (Nat.add (Nat.mul 28 wBNc) 1))
    have heMR : (eMI : ℝ) = (sumW : ℝ) + 28 * (wBNc : ℝ) + 1 := by
      dsimp only [eMI]; change ((sumW + ((28 * wBNc + 1 : ℕ) : ℤ) : ℤ) : ℝ) = _; push_cast; ring
    let errBase : ℤ := Int.add (Int.mul 5134 eMI) (Int.add (Int.mul 258 w0)
      (Int.ofNat (Nat.add (Nat.add (Nat.mul 60408 wBNc) (Nat.mul 2 (Nat.mul wBNc dLg))) 34)))
    have herrBaseR : (errBase : ℝ) = 5134 * ((sumW : ℝ) + 28 * (wBNc : ℝ) + 1) + 258 * (w0 : ℝ) +
        60408 * (wBNc : ℝ) + 2 * (wBNc : ℝ) * (dLg : ℝ) + 34 := by
      dsimp only [errBase]; change ((5134 * eMI + (258 * w0 + ((60408 * wBNc + 2 * (wBNc * dLg) + 34 : ℕ) : ℤ)) : ℤ) : ℝ) = _
      push_cast; rw [heMR]; ring
    let c0Delta : ℤ := Int.add neg2Log neg2C0Ser
    have hc0DeltaR : (c0Delta : ℝ) = (neg2Log : ℝ) + (neg2C0Ser : ℝ) := by
      dsimp only [c0Delta]; change ((neg2Log + neg2C0Ser : ℤ) : ℝ) = _; push_cast; rfl
    let c0Exact : ℝ := Real.log |d| * fM 0 + ∑ k ∈ Finset.range 14, (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) * (β ^ (k + 1) * fM (k + 1))
    let cjExact : ℕ → ℝ := fun j =>
      if j = 0 then c0Exact
      else α ^ j * ∑ k ∈ Finset.Ico j 15, (-1 : ℝ) ^ (k - 1) / (k : ℝ) * ((Nat.choose k j : ℕ) : ℝ) * (β ^ (k - j) * fM (k - j))
    have hAn_fn : ∀ u : ℝ, |u| ≤ 1 →
        |(∑ k ∈ Finset.Ico b1 b2, ∫ y, Real.log |(m + h * u) - y| * pwPiece e G k y) - ∑ j ∈ Finset.range 15, cjExact j * u ^ j| ≤
        ((wBN : ℝ) / S) * (ρ ^ 15 / (((15 : ℕ) : ℝ) * (1 - ρ))) := fun u hu => by
      have hAn := addM2LToLocal_analytic_err hD (Int.ofNat_lt.mpr hhPN) hB hsepNat hu
      simpa [P_ORD, m, h, mB_r, hB_r, d, α, β, ρ, fM, c0Exact, cjExact] using hAn
    have hrun14 : ∀ (l14 : List Iv), l14.length = 14 →
        LocalPolyEnclVar f m h (l0 :: l14) →
        let errTot := Int.add errBase (Int.ofNat (Nat.mul 2 tail))
        let r0 := (Int.sub (Int.add l0.1 c0Delta) errTot, Int.add (Int.add l0.2 c0Delta) errTot)
        unpack14Panel1Int a1 (!negA) (Nat.mul pv m2lPacked) sAs r0 l14 = some res →
        (res.length = 9 ∨ res.length = 15) ∧
        LocalPolyEnclVar (fun x => f x + (-2 : ℝ) * ∑ k ∈ Finset.Ico b1 b2, ∫ y, Real.log |x - y| * pwPiece e G k y) m h res := by
      intro l14 hl14Len hL14 errTot r0 hunp
      rw [hpv] at hunp
      obtain ⟨ds, hresLen, hres0, hresJ, hdsErr⟩ :=
        unpack14Panel1Int_spec hmA hsALen hl14Len heM0 hsA hA hβ1 hMabs hα1 hαSign ha1Lo ha1Hi hunp
      refine ⟨Or.inr hresLen, m2l_assemble_encl (K := 14) (pot := fun x => ∑ k ∈ Finset.Ico b1 b2, ∫ y, Real.log |x - y| * pwPiece e G k y)
        (cjExact := cjExact) (by simp [hl14Len]) hL14 hresLen hres0 hresJ fun u hu => ?_⟩
      let errU : ℝ := (∑ k ∈ Finset.Ico b1 b2, ∫ y, Real.log |(m + h * u) - y| * pwPiece e G k y) - ∑ j ∈ Finset.range 15, cjExact j * u ^ j
      have herrS : (S : ℝ) * |errU| ≤ (tail : ℝ) := by
        rw [htail]; exact (mul_le_mul_of_nonneg_left (hAn_fn u hu) Sr_pos.le).trans (panelTail15Nat_bound2 hρ0 hρHi hrhoLt)
      have hcj : ∑ j ∈ Finset.range 15, cjExact j * u ^ j = c0Exact + ∑ j ∈ Finset.Ico (1 : ℕ) 15, cjExact j * u ^ j := by
        rw [Finset.sum_range_succ']; simp only [cjExact, ↓reduceIte, pow_zero, mul_one, add_comm]
        apply congrArg (HAdd.hAdd _)
        refine Finset.sum_bij (fun x _ => x + 1) ?_ ?_ ?_ ?_
        · intro x hx; rw [Finset.mem_range] at hx; rw [Finset.mem_Ico]; omega
        · intro x1 _ x2 _ h; omega
        · intro j hj; rw [Finset.mem_Ico] at hj; exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro x _; simp only [Nat.succ_ne_zero, ↓reduceIte]
      have hpotEq : (∑ k ∈ Finset.Ico b1 b2, ∫ y, Real.log |(m + h * u) - y| * pwPiece e G k y) -
          ∑ j ∈ Finset.Ico (1 : ℕ) 15, cjExact j * u ^ j = c0Exact + errU := by
        dsimp only [errU]; linarith only [hcj]
      rw [hpotEq]
      have hdsErr' : ∑ j ∈ Finset.Ico (1 : ℕ) 15, |(S : ℝ) * ((-2 : ℝ) * cjExact j) - (ds j : ℝ)| ≤
          14 + 5126 * ((sumW : ℝ) + 28 * (wBNc : ℝ) + 1) + 60408 * (wBNc : ℝ) := by
        refine (le_of_eq (Finset.sum_congr rfl fun j hj => ?_)).trans hdsErr
        have hj1 : j ≠ 0 := by have := (Finset.mem_Ico.mp hj).1; omega
        simp only [cjExact, hj1, ↓reduceIte]
      have htri := m2l_rem0_tri_bound (K := 14) (N := 14) hu hc0DeltaR hlogErr hserErr herrS hdsErr'
      have herrTotR : (errTot : ℝ) = (errBase : ℝ) + 2 * (tail : ℝ) := by
        dsimp only [errTot]; change ((errBase + ((2 * tail : ℕ) : ℤ) : ℤ) : ℝ) = _; push_cast; rfl
      rw [herrTotR, herrBaseR, hw0Eq]; linarith only [htri]
    rcases hLlen with hL9 | hL15
    · have hLt8 : lTail.length = 8 := by simp at hL9; omega
      obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, rfl⟩ := list_eq_8 hLt8
      dsimp only at hres
      cases ht9 : Nat.ble (panelTail9Nat wBN rhoHi) thr with
      | false =>
        rw [ht9] at hres; dsimp only at hres
        have hpad := LocalPolyEnclVar_pad6 hL9 hL
        exact hrun14 ([l1, l2, l3, l4, l5, l6, l7, l8] ++ [ivZero, ivZero, ivZero, ivZero, ivZero, ivZero]) rfl hpad.toVar hres
      | true =>
        rw [ht9] at hres; dsimp only at hres
        rw [hpv] at hres
        let tail9 := panelTail9Nat wBN rhoHi
        let errTot := Int.add errBase (Int.ofNat (Nat.mul 2 tail9))
        let r0 : Iv := (Int.sub (Int.add l0.1 c0Delta) errTot, Int.add (Int.add l0.2 c0Delta) errTot)
        obtain ⟨ds, hresLen, hres0, hresJ, hdsErr⟩ :=
          unpack8Panel1Int_spec hmA hsALen rfl heM0 hsA hA hβ1 hMabs hα1 hαSign ha1Lo ha1Hi hres
        refine ⟨Or.inl hresLen, m2l_assemble_encl (K := 8) (pot := fun x => ∑ k ∈ Finset.Ico b1 b2, ∫ y, Real.log |x - y| * pwPiece e G k y)
          (cjExact := cjExact) hL9 hL hresLen hres0 hresJ fun u hu => ?_⟩
        let errU : ℝ := (∑ k ∈ Finset.Ico b1 b2, ∫ y, Real.log |(m + h * u) - y| * pwPiece e G k y) - ∑ j ∈ Finset.range 15, cjExact j * u ^ j
        let drop9 : ℝ := ∑ j ∈ Finset.Ico (9 : ℕ) 15, cjExact j * u ^ j
        have htail9S : (S : ℝ) * |errU + drop9| ≤ (tail9 : ℝ) := by
          have h1 : |errU + drop9| ≤ |drop9| + |errU| := by rw [add_comm]; exact abs_add_le drop9 errU
          have hdropEq : drop9 = ∑ j ∈ Finset.Ico (9 : ℕ) 15, (α ^ j * ∑ k ∈ Finset.Ico j 15, (-1 : ℝ) ^ (k - 1) / (k : ℝ) *
              ((Nat.choose k j : ℕ) : ℝ) * (β ^ (k - j) * fM (k - j))) * u ^ j := by
            dsimp only [drop9]; refine Finset.sum_congr rfl fun j hj => ?_
            have hj0 : j ≠ 0 := by have := (Finset.mem_Ico.mp hj).1; omega
            simp only [cjExact, hj0, ↓reduceIte]
          have h2 := tail9_analytic_bound hu hρSum hρ1 hMabs
          rw [← hdropEq] at h2
          have h3 : |errU + drop9| ≤ ((wBN : ℝ) / S) * (ρ ^ 9 / (((9 : ℕ) : ℝ) * (1 - ρ))) := by
            linarith only [h1, h2, hAn_fn u hu]
          exact (mul_le_mul_of_nonneg_left h3 Sr_pos.le).trans (panelTail9Nat_bound hρ0 hρHi hrhoLt)
        have hcj : ∑ j ∈ Finset.range 15, cjExact j * u ^ j =
            c0Exact + (∑ j ∈ Finset.Ico (1 : ℕ) 9, cjExact j * u ^ j) + ∑ j ∈ Finset.Ico (9 : ℕ) 15, cjExact j * u ^ j := by
          rw [Finset.sum_range_succ']; simp only [cjExact, ↓reduceIte, pow_zero, mul_one]
          have h14 : ∑ x ∈ Finset.range 14, cjExact (x + 1) * u ^ (x + 1) = ∑ j ∈ Finset.Ico (1 : ℕ) 15, cjExact j * u ^ j := by
            refine Finset.sum_bij (fun x _ => x + 1) ?_ ?_ ?_ ?_
            · intro x hx; rw [Finset.mem_range] at hx; rw [Finset.mem_Ico]; omega
            · intro x1 _ x2 _ h; omega
            · intro j hj; rw [Finset.mem_Ico] at hj; exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
            · intro _ _; rfl
          rw [h14, ← Finset.sum_Ico_consecutive (f := fun j => cjExact j * u ^ j) (by omega : 1 ≤ 9) (by omega : 9 ≤ 15)]
          ring
        have hpotEq : (∑ k ∈ Finset.Ico b1 b2, ∫ y, Real.log |(m + h * u) - y| * pwPiece e G k y) -
            ∑ j ∈ Finset.Ico (1 : ℕ) 9, cjExact j * u ^ j = c0Exact + (errU + drop9) := by
          dsimp only [errU, drop9]; linarith only [hcj]
        rw [hpotEq]
        have hdsErr' : ∑ j ∈ Finset.Ico (1 : ℕ) 9, |(S : ℝ) * ((-2 : ℝ) * cjExact j) - (ds j : ℝ)| ≤
            14 + 5126 * ((sumW : ℝ) + 28 * (wBNc : ℝ) + 1) + 60408 * (wBNc : ℝ) := by
          refine (le_of_eq (Finset.sum_congr rfl fun j hj => ?_)).trans hdsErr
          have hj1 : j ≠ 0 := by have := (Finset.mem_Ico.mp hj).1; omega
          simp only [cjExact, hj1, ↓reduceIte]
        have htri := m2l_rem0_tri_bound (K := 8) (N := 14) hu hc0DeltaR hlogErr hserErr htail9S hdsErr'
        have herrTotR : (errTot : ℝ) = (errBase : ℝ) + 2 * (tail9 : ℝ) := by
          dsimp only [errTot]; change ((errBase + ((2 * tail9 : ℕ) : ℤ) : ℤ) : ℝ) = _; push_cast; rfl
        rw [herrTotR, herrBaseR, hw0Eq]; linarith only [htri]
    · have hLt14 : lTail.length = 14 := by simp at hL15; omega
      obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, rfl⟩ := list_eq_14_s2 hLt14
      dsimp only at hres
      exact hrun14 [l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14] rfl hL hres

private lemma addM2L8Panel1IntCore_sound {N : ℕ} {e G : ℕ → ℝ} {getKnot : Nat → Int} {getHeight getSlope : Nat → Iv}
    (hD : DataValid N e G getKnot getHeight getSlope)
    {f : ℝ → ℝ} {l0 : Iv} {lTail res : List Iv} {mP mB : Int} {b1 b2 hPN hBN wBN ad rhoHi tail9 a1 b1' : ℕ}
    {MB : List Iv} {negA : Bool}
    (hhPN : 0 < hPN) (hlLen : lTail.length = 8)
    (hL : LocalPolyEnclVar f ((mP : ℝ) / S) ((hPN : ℝ) / S) (l0 :: lTail))
    (hB : NodeValid N e G (b1, b2, mB, Int.ofNat hBN, Int.ofNat wBN, MB))
    (hsa : intSignAbs (Int.sub mP mB) = (negA, ad)) (hadPos : 0 < ad)
    (hrhoLt : rhoHi < S) (had16 : ad ≤ S16)
    (hrho : rhoHi = Nat.div (Nat.add (Nat.mul S (Nat.add hPN hBN)) (Nat.sub ad 1)) ad)
    (htail9 : tail9 = panelTail9Nat wBN rhoHi)
    (ha1 : a1 = Nat.div (Nat.mul S hPN) ad) (hb1 : b1' = Nat.div (Nat.mul S hBN) ad)
    (hres : addM2L8Panel1IntCore ad wBN tail9 a1 b1' (!negA) l0 lTail MB = some res) :
    (res.length = 9 ∨ res.length = 15) ∧
    LocalPolyEnclVar (fun x => f x + (-2 : ℝ) * ∑ k ∈ Finset.Ico b1 b2, ∫ y, Real.log |x - y| * pwPiece e G k y)
      ((mP : ℝ) / S) ((hPN : ℝ) / S) res := by
  have ⟨_, _, hBhPos, _, _, hBMlen, hBM, _, _⟩ := hB
  delta addM2L8Panel1IntCore at hres; dsimp only at hres
  generalize hpk : pack8Panel1Int b1' (!negA) MB = pk at hres
  rcases pk with ⟨bad, pv, neg2C0Ser, w0, sumW, sAs⟩
  dsimp only at hres
  cases hbad : Nat.beq bad 0 with
  | false => rw [hbad] at hres; cases hres
  | true =>
    rw [hbad] at hres; dsimp only at hres
    have hbad0 : bad = 0 := Nat.beq_eq.mp hbad
    subst hbad0
    have hadEq : ad = (mP - mB).natAbs := by
      have h := congrArg Prod.snd hsa; dsimp only at h
      change ad = (Int.sub mP mB).natAbs; rw [← h]; cases Int.sub mP mB <;> rfl
    have hnegAEq : negA = decide (mP < mB) := by
      have h := congrArg Prod.fst hsa; dsimp only at h; rw [← h]
      unfold intSignAbs; cases hz : Int.sub mP mB with
      | ofNat n =>
        have hlt : ¬(mP < mB) := by change mP - mB = (n : ℤ) at hz; omega
        simp [hlt]
      | negSucc n =>
        have hlt : mP < mB := by change mP - mB = Int.negSucc n at hz; omega
        simp [hlt]
    let m : ℝ := (mP : ℝ) / S; let h : ℝ := (hPN : ℝ) / S
    let mB_r : ℝ := (mB : ℝ) / S; let hB_r : ℝ := (hBN : ℝ) / S
    let d : ℝ := m - mB_r; let α : ℝ := h / d; let β : ℝ := -hB_r / d; let ρ : ℝ := (h + hB_r) / |d|
    have hd_eq : d = ((mP - mB : Int) : ℝ) / S := by dsimp [d, m, mB_r]; push_cast; ring
    have hd_abs : |d| = (ad : ℝ) / S := by
      rw [hd_eq, abs_div, abs_of_pos Sr_pos, hadEq, ← Int.cast_abs, Int.abs_eq_natAbs]; rfl
    have hρ_eq : ρ = ((Nat.add hPN hBN : ℕ) : ℝ) / (ad : ℝ) := by
      dsimp [ρ, h, hB_r]; rw [hd_abs]; push_cast; field_simp [Sr_pos.ne']
    have hρ0 : 0 ≤ ρ := by rw [hρ_eq]; positivity
    have hρHi : ρ ≤ (rhoHi : ℝ) / S := by
      rw [hρ_eq, hrho]; have := (nat_div_scale_bounds (hN := Nat.add hPN hBN) hadPos).2
      rwa [nat_mul_comm2 S]
    have hρ1 : ρ < 1 := lt_of_le_of_lt hρHi ((div_lt_one Sr_pos).mpr (by exact_mod_cast hrhoLt))
    have hα_abs : |α| = (hPN : ℝ) / (ad : ℝ) := by
      dsimp [α, h]; rw [abs_div, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) Sr_pos.le), hd_abs]; field_simp [Sr_pos.ne']
    have hβ_abs : |β| = (hBN : ℝ) / (ad : ℝ) := by
      dsimp [β, hB_r]; rw [abs_div, abs_neg, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) Sr_pos.le), hd_abs]; field_simp [Sr_pos.ne']
    have hρSum : |α| + |β| = ρ := by
      rw [hα_abs, hβ_abs, hρ_eq, ← add_div]
      change ((hPN : ℝ) + (hBN : ℝ)) / (ad : ℝ) = ((hPN + hBN : ℕ) : ℝ) / (ad : ℝ); push_cast; rfl
    have hα1 : |α| ≤ 1 := by linarith [abs_nonneg β, hρSum, hρ1]
    have hβ1 : |β| ≤ 1 := by linarith [abs_nonneg α, hρSum, hρ1]
    have hαSign : α = (if !negA then 1 else -1) * |α| := by
      rw [hα_abs, hnegAEq]; by_cases hlt : mP < mB
      · have hR : ((mP - mB : Int) : ℝ) = -(ad : ℝ) := by
          have hZ : mP - mB = -((ad : ℕ) : ℤ) := by rw [hadEq]; omega
          rw [hZ]; push_cast; rfl
        simp only [hlt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, α, h, hd_eq, hR]; field_simp [Sr_pos.ne']
      · have hR : ((mP - mB : Int) : ℝ) = (ad : ℝ) := by
          have hZ : mP - mB = ((ad : ℕ) : ℤ) := by rw [hadEq]; omega
          exact_mod_cast hZ
        simp only [hlt, decide_false, Bool.not_false, ↓reduceIte, α, h, hd_eq, hR]; field_simp [Sr_pos.ne']
    have hβSign : β = (if !negA then -1 else 1) * |β| := by
      rw [hβ_abs, hnegAEq]; by_cases hlt : mP < mB
      · have hR : ((mP - mB : Int) : ℝ) = -(ad : ℝ) := by
          have hZ : mP - mB = -((ad : ℕ) : ℤ) := by rw [hadEq]; omega
          rw [hZ]; push_cast; rfl
        simp only [hlt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, β, hB_r, hd_eq, hR]; field_simp [Sr_pos.ne']
      · have hR : ((mP - mB : Int) : ℝ) = (ad : ℝ) := by
          have hZ : mP - mB = ((ad : ℕ) : ℤ) := by rw [hadEq]; omega
          exact_mod_cast hZ
        simp only [hlt, decide_false, Bool.not_false, ↓reduceIte, β, hB_r, hd_eq, hR]; field_simp [Sr_pos.ne']
    have hsepNat : (Int.ofNat hPN + Int.ofNat hBN).natAbs < (mP - mB).natAbs := by
      rw [hρ_eq, div_lt_one (by exact_mod_cast hadPos)] at hρ1
      have hlt : hPN + hBN < ad := by exact_mod_cast hρ1
      rw [← hadEq]; change ((hPN + hBN : ℕ) : ℤ).natAbs < ad; simpa only [Int.natAbs_natCast] using hlt
    obtain ⟨ha1Lo, ha1Hi⟩ := nat_div_lo_err (num := hPN) hadPos
    obtain ⟨hb1Lo, hb1Hi⟩ := nat_div_lo_err (num := hBN) hadPos
    rw [← ha1, ← hα_abs] at ha1Lo ha1Hi
    rw [← hb1, ← hβ_abs] at hb1Lo hb1Hi
    let fM : ℕ → ℝ := fun r => blockNormMoment e G b1 b2 mB_r hB_r r
    have hMiv : ∀ k ≤ 14, InIv (fM k) (MB.getD k ivZero) := fun k hk => by simpa [fM, mB_r, hB_r] using hBM k hk
    have hMabs : ∀ k ≤ 14, |fM k| ≤ (wBN : ℝ) / S := fun k _ => by simpa [fM, mB_r, hB_r] using abs_blockNormMoment_le_wHi hD hB k
    obtain ⟨mA, hmA, hpv, hsALen, hsA, hA, _hw0nn, hw0Eq, heM0, hserErr⟩ :=
      pack8Panel1Int_spec (by simp [P_ORD] at hBMlen; omega) (fun k hk => hMiv k (by omega)) (fun k hk => hMabs k (by omega)) hβ1 hβSign hb1Lo hb1Hi hpk
    have hm0B : InIv (fM 0) (MB.headD ivZero) := by
      have h0 := hMiv 0 (Nat.zero_le _)
      cases hc : MB with | nil => rw [hc] at hBMlen; simp [P_ORD] at hBMlen | cons _ _ => simpa [hc] using h0
    have hlogErr := neg2Log_err_bound hadPos had16 hm0B (hMabs 0 (by omega))
    dsimp only at hlogErr
    rw [← hd_abs] at hlogErr
    let lg := logDivBiased ad S; let dLg := Nat.sub lg.2 lg.1
    let neg2Log := intDivPos (Int.mul (Int.sub (Int.ofNat LOG_BIAS) (Int.ofNat lg.1)) (MB.headD ivZero).1) S_HALF
    let wBNc := Nat.div (Nat.add wBN Sm1) S
    let eMI : ℤ := Int.add sumW (Int.ofNat (Nat.add (Nat.mul 16 wBNc) 1))
    have heMR : (eMI : ℝ) = (sumW : ℝ) + 16 * (wBNc : ℝ) + 1 := by
      dsimp only [eMI]; change ((sumW + ((16 * wBNc + 1 : ℕ) : ℤ) : ℤ) : ℝ) = _; push_cast; ring
    let errBase : ℤ := Int.add (Int.mul 160 eMI) (Int.add (Int.mul 258 w0)
      (Int.ofNat (Nat.add (Nat.add (Nat.mul 1800 wBNc) (Nat.mul 2 (Nat.mul wBNc dLg))) 22)))
    have herrBaseR : (errBase : ℝ) = 160 * ((sumW : ℝ) + 16 * (wBNc : ℝ) + 1) + 258 * (w0 : ℝ) +
        1800 * (wBNc : ℝ) + 2 * (wBNc : ℝ) * (dLg : ℝ) + 22 := by
      dsimp only [errBase]; change ((160 * eMI + (258 * w0 + ((1800 * wBNc + 2 * (wBNc * dLg) + 22 : ℕ) : ℤ)) : ℤ) : ℝ) = _
      push_cast; rw [heMR]; ring
    let c0Delta : ℤ := Int.add neg2Log neg2C0Ser
    have hc0DeltaR : (c0Delta : ℝ) = (neg2Log : ℝ) + (neg2C0Ser : ℝ) := by
      dsimp only [c0Delta]; change ((neg2Log + neg2C0Ser : ℤ) : ℝ) = _; push_cast; rfl
    let errTot : ℤ := Int.add errBase (Int.ofNat (Nat.mul 2 tail9))
    let r0 : Iv := (Int.sub (Int.add l0.1 c0Delta) errTot, Int.add (Int.add l0.2 c0Delta) errTot)
    rw [hpv] at hres
    obtain ⟨ds, hresLen, hres0, hresJ, hdsErr⟩ :=
      unpack8Panel1Int8_spec hmA hsALen hlLen heM0 hsA hA hβ1 (fun k hk => hMabs k (by omega)) hα1 hαSign ha1Lo ha1Hi hres
    let c0Exact8 : ℝ := Real.log |d| * fM 0 + ∑ k ∈ Finset.range 8, (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) * (β ^ (k + 1) * fM (k + 1))
    let cjExact8 : ℕ → ℝ := fun j =>
      if j = 0 then c0Exact8
      else α ^ j * ∑ k ∈ Finset.Ico j 9, (-1 : ℝ) ^ (k - 1) / (k : ℝ) * ((Nat.choose k j : ℕ) : ℝ) * (β ^ (k - j) * fM (k - j))
    let c0Exact14 : ℝ := Real.log |d| * fM 0 + ∑ k ∈ Finset.range 14, (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) * (β ^ (k + 1) * fM (k + 1))
    let cjExact14 : ℕ → ℝ := fun j =>
      if j = 0 then c0Exact14
      else α ^ j * ∑ k ∈ Finset.Ico j 15, (-1 : ℝ) ^ (k - 1) / (k : ℝ) * ((Nat.choose k j : ℕ) : ℝ) * (β ^ (k - j) * fM (k - j))
    refine ⟨Or.inl hresLen, m2l_assemble_encl (K := 8) (pot := fun x => ∑ k ∈ Finset.Ico b1 b2, ∫ y, Real.log |x - y| * pwPiece e G k y)
      (cjExact := cjExact8) (by simp [hlLen]) hL hresLen hres0 hresJ fun u hu => ?_⟩
    have hAn_fn : |(∑ k ∈ Finset.Ico b1 b2, ∫ y, Real.log |(m + h * u) - y| * pwPiece e G k y) - ∑ j ∈ Finset.range 15, cjExact14 j * u ^ j| ≤
        ((wBN : ℝ) / S) * (ρ ^ 15 / (((15 : ℕ) : ℝ) * (1 - ρ))) := by
      have hAn := addM2LToLocal_analytic_err hD (Int.ofNat_lt.mpr hhPN) hB hsepNat hu
      simpa [P_ORD, m, h, mB_r, hB_r, d, α, β, ρ, fM, c0Exact14, cjExact14] using hAn
    let errU : ℝ := (∑ k ∈ Finset.Ico b1 b2, ∫ y, Real.log |(m + h * u) - y| * pwPiece e G k y) - ∑ j ∈ Finset.range 15, cjExact14 j * u ^ j
    let dropDiff : ℝ := (c0Exact14 - c0Exact8) + (∑ j ∈ Finset.Ico (1 : ℕ) 15, cjExact14 j * u ^ j - ∑ j ∈ Finset.Ico (1 : ℕ) 9, cjExact8 j * u ^ j)
    have hcj14 : ∑ j ∈ Finset.range 15, cjExact14 j * u ^ j = c0Exact14 + ∑ j ∈ Finset.Ico (1 : ℕ) 15, cjExact14 j * u ^ j := by
      rw [Finset.sum_range_succ']; simp only [cjExact14, ↓reduceIte, pow_zero, mul_one, add_comm]
      apply congrArg (HAdd.hAdd _)
      refine Finset.sum_bij (fun x _ => x + 1) ?_ ?_ ?_ ?_
      · intro x hx; rw [Finset.mem_range] at hx; rw [Finset.mem_Ico]; omega
      · intro x1 _ x2 _ h; omega
      · intro j hj; rw [Finset.mem_Ico] at hj; exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro x _; simp only [Nat.succ_ne_zero, ↓reduceIte]
    have hpotEq : (∑ k ∈ Finset.Ico b1 b2, ∫ y, Real.log |(m + h * u) - y| * pwPiece e G k y) -
        ∑ j ∈ Finset.Ico (1 : ℕ) 9, cjExact8 j * u ^ j = c0Exact8 + (errU + dropDiff) := by
      dsimp only [errU, dropDiff]; linarith only [hcj14]
    have htail9S : (S : ℝ) * |errU + dropDiff| ≤ (tail9 : ℝ) := by
      have h1 : |errU + dropDiff| ≤ |dropDiff| + |errU| := by rw [add_comm]; exact abs_add_le dropDiff errU
      have hdropB := tail9_full_analytic_bound hu hρSum hρ1 hMabs
      dsimp only at hdropB
      have hdropEq : dropDiff =
          (∑ k ∈ Finset.range 14, (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) * (β ^ (k + 1) * fM (k + 1)) -
           ∑ k ∈ Finset.range 8, (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) * (β ^ (k + 1) * fM (k + 1))) +
          (∑ j ∈ Finset.Ico (1 : ℕ) 15, (α ^ j * ∑ k ∈ Finset.Ico j 15, (-1 : ℝ) ^ (k - 1) / (k : ℝ) * ((Nat.choose k j : ℕ) : ℝ) * (β ^ (k - j) * fM (k - j))) * u ^ j -
           ∑ j ∈ Finset.Ico (1 : ℕ) 9, (α ^ j * ∑ k ∈ Finset.Ico j 9, (-1 : ℝ) ^ (k - 1) / (k : ℝ) * ((Nat.choose k j : ℕ) : ℝ) * (β ^ (k - j) * fM (k - j))) * u ^ j) := by
        dsimp only [dropDiff, c0Exact14, c0Exact8]
        have hs14 : ∑ j ∈ Finset.Ico (1 : ℕ) 15, cjExact14 j * u ^ j =
            ∑ j ∈ Finset.Ico (1 : ℕ) 15, (α ^ j * ∑ k ∈ Finset.Ico j 15, (-1 : ℝ) ^ (k - 1) / (k : ℝ) * ((Nat.choose k j : ℕ) : ℝ) * (β ^ (k - j) * fM (k - j))) * u ^ j :=
          Finset.sum_congr rfl fun j hj => by
            have hj0 : j ≠ 0 := by have := (Finset.mem_Ico.mp hj).1; omega
            simp only [cjExact14, hj0, ↓reduceIte]
        have hs8 : ∑ j ∈ Finset.Ico (1 : ℕ) 9, cjExact8 j * u ^ j =
            ∑ j ∈ Finset.Ico (1 : ℕ) 9, (α ^ j * ∑ k ∈ Finset.Ico j 9, (-1 : ℝ) ^ (k - 1) / (k : ℝ) * ((Nat.choose k j : ℕ) : ℝ) * (β ^ (k - j) * fM (k - j))) * u ^ j :=
          Finset.sum_congr rfl fun j hj => by
            have hj0 : j ≠ 0 := by have := (Finset.mem_Ico.mp hj).1; omega
            simp only [cjExact8, hj0, ↓reduceIte]
        rw [hs14, hs8]; ring
      rw [← hdropEq] at hdropB
      have h3 : |errU + dropDiff| ≤ ((wBN : ℝ) / S) * (ρ ^ 9 / (((9 : ℕ) : ℝ) * (1 - ρ))) := by linarith only [h1, hdropB, hAn_fn]
      rw [htail9]; exact (mul_le_mul_of_nonneg_left h3 Sr_pos.le).trans (panelTail9Nat_bound hρ0 hρHi hrhoLt)
    rw [hpotEq]
    have hdsErr' : ∑ j ∈ Finset.Ico (1 : ℕ) 9, |(S : ℝ) * ((-2 : ℝ) * cjExact8 j) - (ds j : ℝ)| ≤
        8 + 152 * ((sumW : ℝ) + 16 * (wBNc : ℝ) + 1) + 870 * (wBNc : ℝ) := by
      refine (le_of_eq (Finset.sum_congr rfl fun j hj => ?_)).trans hdsErr
      have hj1 : j ≠ 0 := by have := (Finset.mem_Ico.mp hj).1; omega
      simp only [cjExact8, hj1, ↓reduceIte]
    have htri := m2l_rem0_tri_bound (K := 8) (N := 8) hu hc0DeltaR hlogErr hserErr htail9S hdsErr'
    have herrTotR : (errTot : ℝ) = (errBase : ℝ) + 2 * (tail9 : ℝ) := by
      dsimp only [errTot]; change ((errBase + ((2 * tail9 : ℕ) : ℤ) : ℤ) : ℝ) = _; push_cast; rfl
    have hwBNc0 : (0 : ℝ) ≤ (wBNc : ℝ) := Nat.cast_nonneg _
    rw [herrTotR, herrBaseR, hw0Eq]; linarith only [htri, heM0, hwBNc0]

private lemma addM2LToLocal1IntCoreThr_sound {N : ℕ} {e G : ℕ → ℝ} {getKnot : Nat → Int} {getHeight getSlope : Nat → Iv}
    (hD : DataValid N e G getKnot getHeight getSlope)
    {f : ℝ → ℝ} {l0 : Iv} {lTail res : List Iv} {mP mB : Int} {thr b1 b2 hPN hBN wBN ad rhoHi tail a1 b1' : ℕ}
    {MB : List Iv} {negA : Bool}
    (hhPN : 0 < hPN) (hLlen : (l0 :: lTail).length = 9 ∨ (l0 :: lTail).length = 15)
    (hL : LocalPolyEnclVar f ((mP : ℝ) / S) ((hPN : ℝ) / S) (l0 :: lTail))
    (hB : NodeValid N e G (b1, b2, mB, Int.ofNat hBN, Int.ofNat wBN, MB))
    (hsa : intSignAbs (Int.sub mP mB) = (negA, ad)) (hadPos : 0 < ad)
    (hrho : rhoHi = Nat.div (Nat.add (Nat.mul S (Nat.add hPN hBN)) (Nat.sub ad 1)) ad)
    (htail : tail = panelTail15Nat wBN rhoHi)
    (ha1 : a1 = Nat.div (Nat.mul S hPN) ad) (hb1 : b1' = Nat.div (Nat.mul S hBN) ad)
    (hres : addM2LToLocal1IntCoreThr thr ad wBN rhoHi tail a1 b1' (!negA) l0 lTail MB = some res) :
    (res.length = 9 ∨ res.length = 15) ∧
    LocalPolyEnclVar (fun x => f x + (-2 : ℝ) * ∑ k ∈ Finset.Ico b1 b2, ∫ y, Real.log |x - y| * pwPiece e G k y)
      ((mP : ℝ) / S) ((hPN : ℝ) / S) res := by
  delta addM2LToLocal1IntCoreThr at hres; dsimp only at hres
  cases hgd : (Nat.ble rhoHi Sm1 && Nat.ble ad S16) with
  | false => rw [hgd] at hres; cases hres
  | true =>
    rw [hgd] at hres; dsimp only at hres
    simp only [Bool.and_eq_true] at hgd
    have hSm1Lt : Sm1 < S := by decide
    have hrhoLt : rhoHi < S := Nat.lt_of_le_of_lt (Nat.le_of_ble_eq_true hgd.1) hSm1Lt
    have had16 : ad ≤ S16 := Nat.le_of_ble_eq_true hgd.2
    rcases hLlen with hL9 | hL15
    · have hLt8 : lTail.length = 8 := by simp at hL9; omega
      obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, rfl⟩ := list_eq_8 hLt8
      dsimp only at hres
      cases ht9 : Nat.ble (panelTail9Nat wBN rhoHi) thr with
      | false =>
        rw [ht9] at hres; dsimp only at hres
        exact addM2L14Panel1IntCoreThr_sound hD hhPN (Or.inl hL9) hL hB hsa hadPos hrhoLt had16 hrho htail ha1 hb1 hres
      | true =>
        rw [ht9] at hres; dsimp only at hres
        cases hc8 : addM2L8Panel1IntCore ad wBN (panelTail9Nat wBN rhoHi) a1 b1' (!negA) l0 [l1, l2, l3, l4, l5, l6, l7, l8] MB with
        | some r =>
          rw [hc8] at hres; rw [← Option.some.inj hres]
          exact addM2L8Panel1IntCore_sound hD hhPN rfl hL hB hsa hadPos hrhoLt had16 hrho rfl ha1 hb1 hc8
        | none =>
          rw [hc8] at hres; dsimp only at hres
          exact addM2L14Panel1IntCoreThr_sound hD hhPN (Or.inl hL9) hL hB hsa hadPos hrhoLt had16 hrho htail ha1 hb1 hres
    · have hLt14 : lTail.length = 14 := by simp at hL15; omega
      obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, rfl⟩ := list_eq_14_s2 hLt14
      dsimp only at hres
      exact addM2L14Panel1IntCoreThr_sound hD hhPN (Or.inr hL15) hL hB hsa hadPos hrhoLt had16 hrho htail ha1 hb1 hres

private lemma addM2LToLocalNatOpt_of_tail2 {l0 : Iv} {lTail : List Iv} {mP mB : Int} {b1 b2 hPN hBN wBN : ℕ} {MB : List Iv}
    {negA : Bool} {ad adm1 rhoHi tail aLo aHi bLo bHi : ℕ} {res : LocalPoly}
    (hsa : intSignAbs (Int.sub mP mB) = (negA, ad))
    (had0 : Nat.beq ad 0 = false) (hadm1 : Nat.sub ad 1 = adm1)
    (hrho : Nat.div (Nat.add (Nat.mul (Nat.add hPN hBN) S) adm1) ad = rhoHi)
    (htail : panelTail15Nat wBN rhoHi = tail)
    (haLo : Nat.div (Nat.mul hPN S) ad = aLo) (haHi : Nat.div (Nat.add (Nat.mul hPN S) adm1) ad = aHi)
    (hbLo : Nat.div (Nat.mul hBN S) ad = bLo) (hbHi : Nat.div (Nat.add (Nat.mul hBN S) adm1) ad = bHi)
    (hcore : addM2LToLocalCoreNatTail ad rhoHi tail aLo aHi bLo bHi (!negA) l0 lTail MB = some res) :
    addM2LToLocalNatOpt (l0 :: lTail) mP (Int.ofNat hPN) (b1, b2, mB, Int.ofNat hBN, Int.ofNat wBN, MB) = some res := by
  unfold addM2LToLocalNatOpt addM2LToLocalCoreNat; dsimp only
  rw [hsa]; dsimp only; rw [had0]; dsimp only
  rw [hadm1, hrho, htail, haLo, haHi, hbLo, hbHi]; exact hcore

private def pad14Tail (lTail : List Iv) : List Iv :=
  match lTail with
  | [_, _, _, _, _, _, _, _] => lTail ++ [ivZero, ivZero, ivZero, ivZero, ivZero, ivZero]
  | _ => lTail

private lemma pad14_encl {f : ℝ → ℝ} {m h : ℝ} {l0 : Iv} {lTail : List Iv}
    (hLlen : (l0 :: lTail).length = 9 ∨ (l0 :: lTail).length = 15)
    (hL : LocalPolyEnclVar f m h (l0 :: lTail)) :
    LocalPolyEncl f m h (l0 :: pad14Tail lTail) := by
  rcases hLlen with h9 | h15
  · have h8 : lTail.length = 8 := by simp at h9; omega
    obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, rfl⟩ := list_eq_8 h8
    exact LocalPolyEnclVar_pad6 h9 hL
  · have h14 : lTail.length = 14 := by simp at h15; omega
    obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, rfl⟩ := list_eq_14_s2 h14
    exact hL.toLocalPolyEncl h15

theorem tryAddM2LToLocal1IntThr_sound {N : ℕ} {e G : ℕ → ℝ} {getKnot : Nat → Int} {getHeight getSlope : Nat → Iv}
    (hD : DataValid N e G getKnot getHeight getSlope)
    {f : ℝ → ℝ} {mP hP : Int} {L res : LocalPoly} {B : NodeData} {thr : ℕ}
    (hhP : 0 < hP) (hLlen : L.length = 9 ∨ L.length = 15)
    (hL : LocalPolyEnclVar f ((mP : ℝ) / S) ((hP : ℝ) / S) L)
    (hB : NodeValid N e G B) (hAdBnd : (mP - B.2.2.1).natAbs < S * 2 ^ 128)
    (hres : tryAddM2LToLocal1IntThr thr L mP hP B = some res) :
    (res.length = 9 ∨ res.length = 15) ∧
    LocalPolyEnclVar (fun x => f x + (-2 : ℝ) * ∑ k ∈ Finset.Ico B.1 B.2.1, ∫ y, Real.log |x - y| * pwPiece e G k y)
      ((mP : ℝ) / S) ((hP : ℝ) / S) res := by
  rcases B with ⟨b1, b2, mB, hBi, wBi, MB⟩
  unfold tryAddM2LToLocal1IntThr at hres; dsimp only at hres
  cases L with | nil => cases hres | cons l0 lTail =>
  cases hP with | negSucc _ => cases hres | ofNat hPN =>
  cases hBi with | negSucc _ => cases hres | ofNat hBN =>
  dsimp only at hres
  generalize hsa : intSignAbs (Int.sub mP mB) = sa at hres
  rcases sa with ⟨negA, ad⟩; dsimp only at hres
  cases had0 : Nat.beq ad 0 with | true => rw [had0] at hres; cases hres | false =>
  rw [had0] at hres; dsimp only at hres
  have hadPos : 0 < ad := by cases h : ad with | zero => rw [h] at had0; cases had0 | succ _ => exact Nat.succ_pos _
  have hhPN : 0 < hPN := Int.ofNat_lt.mp hhP
  cases h23 : Nat.ble (Nat.mul 2 ad) (Nat.mul 3 (Nat.add hPN hBN)) with | true => rw [h23] at hres; cases hres | false =>
  rw [h23] at hres; dsimp only at hres
  cases wBi with | negSucc _ => cases hres | ofNat wBN =>
  dsimp only at hres
  cases hle4 : Nat.ble ad (Nat.mul 4 (Nat.add hPN hBN)) with
  | true =>
    rw [hle4] at hres; dsimp only at hres
    cases hrhoOk : Nat.ble (Nat.div (Nat.add (Nat.mul S (Nat.add hPN hBN)) (Nat.sub ad 1)) ad) Sm1 with
    | false => rw [hrhoOk] at hres; cases hres
    | true =>
      rw [hrhoOk] at hres; dsimp only at hres
      cases ht15 : Nat.ble (panelTail15Nat wBN (Nat.div (Nat.add (Nat.mul S (Nat.add hPN hBN)) (Nat.sub ad 1)) ad)) 2535301200456458803 with
      | false => rw [ht15] at hres; cases hres
      | true =>
        rw [ht15] at hres; dsimp only at hres
        cases hc1 : addM2LToLocal1IntCoreThr thr ad wBN (Nat.div (Nat.add (Nat.mul S (Nat.add hPN hBN)) (Nat.sub ad 1)) ad)
            (panelTail15Nat wBN (Nat.div (Nat.add (Nat.mul S (Nat.add hPN hBN)) (Nat.sub ad 1)) ad))
            (Nat.div (Nat.mul S hPN) ad) (Nat.div (Nat.mul S hBN) ad) (!negA) l0 lTail MB with
        | some r =>
          rw [hc1] at hres; rw [← Option.some.inj hres]
          exact addM2LToLocal1IntCoreThr_sound hD hhPN hLlen hL hB hsa hadPos rfl rfl rfl rfl hc1
        | none =>
          rw [hc1] at hres; dsimp only at hres
          have hL15 := pad14_encl hLlen hL
          have hopt := addM2LToLocalNatOpt_of_tail2 (b1 := b1) (b2 := b2) hsa had0 rfl (by rw [nat_mul_comm2]) rfl
            (by rw [nat_mul_comm2]) (by rw [nat_mul_comm2]) (by rw [nat_mul_comm2]) (by rw [nat_mul_comm2]) hres
          have hE := addM2LToLocalNatOpt_spec hD hL15 hhP hB hAdBnd hopt
          exact ⟨Or.inr hE.1, hE.toVar⟩
  | false =>
    rw [hle4] at hres; dsimp only at hres
    cases hc1 : addM2LToLocal1IntCoreThr thr ad wBN (Nat.div (Nat.add (Nat.mul S (Nat.add hPN hBN)) (Nat.sub ad 1)) ad)
        (panelTail15Nat wBN (Nat.div (Nat.add (Nat.mul S (Nat.add hPN hBN)) (Nat.sub ad 1)) ad))
        (Nat.div (Nat.mul S hPN) ad) (Nat.div (Nat.mul S hBN) ad) (!negA) l0 lTail MB with
    | some r =>
      rw [hc1] at hres; rw [← Option.some.inj hres]
      exact addM2LToLocal1IntCoreThr_sound hD hhPN hLlen hL hB hsa hadPos rfl rfl rfl rfl hc1
    | none =>
      rw [hc1] at hres; dsimp only at hres; rw [← Option.some.inj hres]
      have hL15 := pad14_encl hLlen hL
      have hadEq : ad = (mP - mB).natAbs := by
        have h := congrArg Prod.snd hsa; dsimp only at h
        change ad = (Int.sub mP mB).natAbs; rw [← h]; cases Int.sub mP mB <;> rfl
      have hsep : isWellSep mP (Int.ofNat hPN) mB (Int.ofNat hBN) = true := by
        have h4lt : 4 * (hPN + hBN) < ad := by
          by_contra hle; push Not at hle
          have ht := Nat.ble_eq.mpr hle; change Nat.ble ad (Nat.mul 4 (Nat.add hPN hBN)) = true at ht
          rw [ht] at hle4; cases hle4
        have hhs : (Int.ofNat hPN + Int.ofNat hBN).natAbs = hPN + hBN := by
          change ((hPN : Int) + (hBN : Int)).natAbs = hPN + hBN; omega
        simp only [isWellSep, Bool.and_eq_true, decide_eq_true_eq, hhs, ← hadEq]
        exact ⟨hadPos, h4lt⟩
      have hE := addM2LToLocal_sound hD hhP hL15 hB hsep hAdBnd
      exact ⟨Or.inr hE.1, hE.toVar⟩

theorem tryAddM2LToLocal1Int_sound {N : ℕ} {e G : ℕ → ℝ} {getKnot : Nat → Int} {getHeight getSlope : Nat → Iv}
    (hD : DataValid N e G getKnot getHeight getSlope)
    {f : ℝ → ℝ} {mP hP : Int} {L res : LocalPoly} {B : NodeData}
    (hhP : 0 < hP) (hLlen : L.length = 9 ∨ L.length = 15)
    (hL : LocalPolyEnclVar f ((mP : ℝ) / S) ((hP : ℝ) / S) L)
    (hB : NodeValid N e G B) (hAdBnd : (mP - B.2.2.1).natAbs < S * 2 ^ 128)
    (hres : tryAddM2LToLocal1Int L mP hP B = some res) :
    (res.length = 9 ∨ res.length = 15) ∧
    LocalPolyEnclVar (fun x => f x + (-2 : ℝ) * ∑ k ∈ Finset.Ico B.1 B.2.1, ∫ y, Real.log |x - y| * pwPiece e G k y)
      ((mP : ℝ) / S) ((hP : ℝ) / S) res :=
  tryAddM2LToLocal1IntThr_sound hD hhP hLlen hL hB hAdBnd hres

theorem absorbFarLoop1IntThr_sound {N : ℕ} {e G : ℕ → ℝ} {getTree : Nat → TreeNode}
    {getKnot : Nat → Int} {getHeight getSlope : Nat → Iv}
    (hD : DataValid N e G getKnot getHeight getSlope) (hT : TreeValid N e G getTree)
    (thr : ℕ) {mP hP : Int} (hhP : 0 < hP) (hmPbnd : mP.natAbs ≤ 8 * S) (minSegs : Nat) :
    ∀ (fuel : ℕ) (stack : List Nat) (fL : ℝ → ℝ) (L : LocalPoly) (nearRev : List Nat),
      (L.length = 9 ∨ L.length = 15) →
      LocalPolyEnclVar fL ((mP : ℝ) / S) ((hP : ℝ) / S) L →
      let res := absorbFarLoop1IntThr thr getTree mP hP minSegs fuel stack L nearRev
      ∃ fL' : ℝ → ℝ,
        (res.1.length = 9 ∨ res.1.length = 15) ∧
        LocalPolyEnclVar fL' ((mP : ℝ) / S) ((hP : ℝ) / S) res.1 ∧
        ∀ x : ℝ, fL' x + nodesNegTwoPot e G getTree res.2 x =
          fL x + nodesNegTwoPot e G getTree (nearRev.reverse ++ stack) x := by
  intro fuel
  induction fuel with
  | zero => intro stack fL L nearRev hLlen hL; exact ⟨fL, hLlen, hL, fun _ => rfl⟩
  | succ fuel ih =>
    intro stack fL L nearRev hLlen hL
    cases stack with
    | nil => exact ⟨fL, hLlen, hL, fun x => by simp [absorbFarLoop1IntThr]⟩
    | cons idB rest =>
      unfold absorbFarLoop1IntThr; dsimp only
      obtain ⟨hVB, hmB, hChB⟩ := hT idB
      cases hms : Nat.ble minSegs (Nat.sub (getTree idB).1.2.1 (getTree idB).1.1) with
      | false =>
        dsimp only
        obtain ⟨fL', hLen', hL', hEq⟩ := ih rest fL L (idB :: nearRev) hLlen hL
        refine ⟨fL', hLen', hL', fun x => ?_⟩
        rw [hEq x, List.reverse_cons, nodesNegTwoPot_append, nodesNegTwoPot_append,
            nodesNegTwoPot_append, nodesNegTwoPot_cons, nodesNegTwoPot_cons, nodesNegTwoPot_nil]; ring
      | true =>
        dsimp only
        cases hopt : tryAddM2LToLocal1IntThr thr L mP hP (getTree idB).1 with
        | some L' =>
          dsimp only
          have hAdBnd : (mP - (getTree idB).1.2.2.1).natAbs < S * 2 ^ 128 := by
            have h1 : (mP - (getTree idB).1.2.2.1).natAbs ≤ 16 * S := by omega
            have h16 : 16 < 2 ^ 128 :=
              lt_of_lt_of_le (by decide : 16 < 2 ^ 5) (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 5 ≤ 128))
            exact lt_of_le_of_lt h1 (by rw [mul_comm S]; exact Nat.mul_lt_mul_of_pos_right h16 S_pos)
          obtain ⟨hLen1, hL1⟩ := tryAddM2LToLocal1IntThr_sound hD hhP hLlen hL hVB hAdBnd hopt
          obtain ⟨fL', hLen', hL', hEq⟩ := ih rest _ L' nearRev hLen1 hL1
          refine ⟨fL', hLen', hL', fun x => ?_⟩
          rw [hEq x]
          simp only [nodesNegTwoPot_append, nodesNegTwoPot_cons]
          ring
        | none =>
          dsimp only
          cases hleaf : Nat.beq (getTree idB).1.2.1 (Nat.add (getTree idB).1.1 1) with
          | true =>
            dsimp only
            obtain ⟨fL', hLen', hL', hEq⟩ := ih rest fL L (idB :: nearRev) hLlen hL
            refine ⟨fL', hLen', hL', fun x => ?_⟩
            rw [hEq x, List.reverse_cons, nodesNegTwoPot_append, nodesNegTwoPot_append,
                nodesNegTwoPot_append, nodesNegTwoPot_cons, nodesNegTwoPot_cons, nodesNegTwoPot_nil]; ring
          | false =>
            dsimp only
            cases hle : intLeFast hP (getTree idB).1.2.2.2.1 with
            | false =>
              dsimp only
              obtain ⟨fL', hLen', hL', hEq⟩ := ih rest fL L (idB :: nearRev) hLlen hL
              refine ⟨fL', hLen', hL', fun x => ?_⟩
              rw [hEq x, List.reverse_cons, nodesNegTwoPot_append, nodesNegTwoPot_append,
                  nodesNegTwoPot_append, nodesNegTwoPot_cons, nodesNegTwoPot_cons, nodesNegTwoPot_nil]; ring
            | true =>
              dsimp only
              have hnotLeaf : (getTree idB).1.2.1 ≠ (getTree idB).1.1 + 1 := by
                intro h; change Nat.beq _ (_ + 1) = false at hleaf; rw [h, Nat.beq_refl] at hleaf; cases hleaf
              obtain ⟨hL1, hMid, hR2⟩ := hChB hnotLeaf
              have hLlo := (hT (getTree idB).2.1).1.1
              have hRlo := (hT (getTree idB).2.2).1.1
              obtain ⟨fL', hLen', hL', hEq⟩ := ih ((getTree idB).2.1 :: (getTree idB).2.2 :: rest) fL L nearRev hLlen hL
              refine ⟨fL', hLen', hL', fun x => ?_⟩
              rw [hEq x]
              simp only [nodesNegTwoPot_append, nodesNegTwoPot_cons]
              have hsplit : ∑ k ∈ Finset.Ico (getTree idB).1.1 (getTree idB).1.2.1, ∫ y, Real.log |x - y| * pwPiece e G k y =
                  (∑ k ∈ Finset.Ico (getTree (getTree idB).2.1).1.1 (getTree (getTree idB).2.1).1.2.1, ∫ y, Real.log |x - y| * pwPiece e G k y) +
                  (∑ k ∈ Finset.Ico (getTree (getTree idB).2.2).1.1 (getTree (getTree idB).2.2).1.2.1, ∫ y, Real.log |x - y| * pwPiece e G k y) := by
                rw [← hL1, ← hR2, ← hMid]; exact (Finset.sum_Ico_consecutive _ hLlo.le (hMid.le.trans hRlo.le)).symm
              rw [hsplit]; ring

theorem absorbFarLoop1Int_sound {N : ℕ} {e G : ℕ → ℝ} {getTree : Nat → TreeNode}
    {getKnot : Nat → Int} {getHeight getSlope : Nat → Iv}
    (hD : DataValid N e G getKnot getHeight getSlope) (hT : TreeValid N e G getTree)
    {mP hP : Int} (hhP : 0 < hP) (hmPbnd : mP.natAbs ≤ 8 * S) (minSegs : Nat) :
    ∀ (fuel : ℕ) (stack : List Nat) (fL : ℝ → ℝ) (L : LocalPoly) (nearRev : List Nat),
      (L.length = 9 ∨ L.length = 15) →
      LocalPolyEnclVar fL ((mP : ℝ) / S) ((hP : ℝ) / S) L →
      let res := absorbFarLoop1Int getTree mP hP minSegs fuel stack L nearRev
      ∃ fL' : ℝ → ℝ,
        (res.1.length = 9 ∨ res.1.length = 15) ∧
        LocalPolyEnclVar fL' ((mP : ℝ) / S) ((hP : ℝ) / S) res.1 ∧
        ∀ x : ℝ, fL' x + nodesNegTwoPot e G getTree res.2 x =
          fL x + nodesNegTwoPot e G getTree (nearRev.reverse ++ stack) x :=
  absorbFarLoop1IntThr_sound hD hT 5000000000000000000 hhP hmPbnd minSegs

end Trace86.Fmm

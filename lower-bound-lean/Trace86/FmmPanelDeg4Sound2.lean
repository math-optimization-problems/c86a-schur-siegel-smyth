module

public import Trace86.FmmPanelDeg4Sound1
import Trace86.FmmEnergyStep3Sound1

@[expose] public section

open Real AuxCore

namespace Trace86.Fmm

private lemma divSInt_spec4 {pos neg den : ℕ} (hden : 0 < den) :
    |(((pos : ℝ) - (neg : ℝ)) / (den : ℝ)) - (divSInt pos neg den : ℝ)| ≤ 1 := by
  have hdenR : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  unfold divSInt
  cases h : Nat.ble neg pos with
  | true =>
    have hle : neg ≤ pos := Nat.ble_eq.mp h
    have hsub : ((Nat.sub pos neg : ℕ) : ℝ) = (pos : ℝ) - (neg : ℝ) := by
      change ((pos - neg : ℕ) : ℝ) = _; exact Nat.cast_sub hle
    have hq1 : ((Nat.div (Nat.sub pos neg) den : ℕ) : ℝ) ≤ ((Nat.sub pos neg : ℕ) : ℝ) / (den : ℝ) := Nat.cast_div_le
    have hq2 : ((Nat.sub pos neg : ℕ) : ℝ) / (den : ℝ) ≤ ((Nat.div (Nat.sub pos neg) den : ℕ) : ℝ) + 1 := by
      rw [div_le_iff₀ hdenR]
      exact_mod_cast (show (pos - neg) ≤ ((pos - neg) / den + 1) * den by
        have hdm := Nat.div_add_mod (pos - neg) den
        have hlt := Nat.mod_lt (pos - neg) hden
        have hmul := Nat.add_mul ((pos - neg) / den) 1 den
        rw [Nat.mul_comm] at hdm; rw [one_mul] at hmul; omega)
    rw [hsub] at hq1 hq2
    change |((pos : ℝ) - (neg : ℝ)) / (den : ℝ) - ((Nat.div (Nat.sub pos neg) den : ℕ) : ℝ)| ≤ 1
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  | false =>
    have hlt : pos < neg := by
      by_contra hc; have h1 : neg.ble pos = true := Nat.ble_eq.mpr (by omega); rw [h] at h1; cases h1
    have hsub : ((Nat.sub neg pos : ℕ) : ℝ) = (neg : ℝ) - (pos : ℝ) := by
      change ((neg - pos : ℕ) : ℝ) = _; exact Nat.cast_sub hlt.le
    have hq1 : ((Nat.div (Nat.sub neg pos) den : ℕ) : ℝ) ≤ ((Nat.sub neg pos : ℕ) : ℝ) / (den : ℝ) := Nat.cast_div_le
    have hq2 : ((Nat.sub neg pos : ℕ) : ℝ) / (den : ℝ) ≤ ((Nat.div (Nat.sub neg pos) den : ℕ) : ℝ) + 1 := by
      rw [div_le_iff₀ hdenR]
      exact_mod_cast (show (neg - pos) ≤ ((neg - pos) / den + 1) * den by
        have hdm := Nat.div_add_mod (neg - pos) den
        have hlt' := Nat.mod_lt (neg - pos) hden
        have hmul := Nat.add_mul ((neg - pos) / den) 1 den
        rw [Nat.mul_comm] at hdm; rw [one_mul] at hmul; omega)
    rw [hsub] at hq1 hq2
    have hnegC : ((Int.negOfNat (Nat.div (Nat.sub neg pos) den) : ℤ) : ℝ) = -((Nat.div (Nat.sub neg pos) den : ℕ) : ℝ) := by
      cases Nat.div (Nat.sub neg pos) den <;> simp [Int.negOfNat]
    rw [hnegC, abs_le]
    have hsign : ((pos : ℝ) - (neg : ℝ)) / (den : ℝ) = -(((neg : ℝ) - (pos : ℝ)) / (den : ℝ)) := by ring
    rw [hsign]; exact ⟨by linarith, by linarith⟩

private lemma nat_div_ceil_r4 {n d : ℕ} (hd : 0 < d) :
    (n : ℝ) / (d : ℝ) ≤ ((Nat.div (Nat.add n (Nat.sub d 1)) d : ℕ) : ℝ) := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [div_le_iff₀ hdR]
  exact_mod_cast (show n ≤ (n + (d - 1)) / d * d by
    have hdm := Nat.div_add_mod (n + (d - 1)) d
    have hlt := Nat.mod_lt (n + (d - 1)) hd
    rw [Nat.mul_comm] at hdm; omega)

private lemma nat_div_err_le_one4 {a b : ℕ} (hb : 0 < b) :
    0 ≤ (a : ℝ) / (b : ℝ) - ((Nat.div a b : ℕ) : ℝ) ∧
    (a : ℝ) / (b : ℝ) - ((Nat.div a b : ℕ) : ℝ) ≤ 1 := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have h1 : ((Nat.div a b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := Nat.cast_div_le
  have h2 : (a : ℝ) / (b : ℝ) ≤ ((Nat.div a b : ℕ) : ℝ) + 1 := by
    rw [div_le_iff₀ hbR]
    exact_mod_cast (show a ≤ (a / b + 1) * b by
      have hdm := Nat.div_add_mod a b
      have hlt := Nat.mod_lt a hb
      have hmul := Nat.add_mul (a / b) 1 b
      rw [Nat.mul_comm] at hdm; rw [one_mul] at hmul; omega)
  exact ⟨by linarith, by linarith⟩

lemma sp5_eqs :
    (SP2 : ℝ) = (S : ℝ) ^ 2 ∧ (SP3 : ℝ) = (S : ℝ) ^ 3 ∧ (SP4 : ℝ) = (S : ℝ) ^ 4 ∧ (SP5 : ℝ) = (S : ℝ) ^ 5 ∧
    (SP2_2 : ℝ) = 2 * (S : ℝ) ^ 2 ∧ (SP3_6 : ℝ) = 6 * (S : ℝ) ^ 3 ∧
    (SP4_12 : ℝ) = 12 * (S : ℝ) ^ 4 ∧ (SP4_24 : ℝ) = 24 * (S : ℝ) ^ 4 ∧
    (SP5_20 : ℝ) = 20 * (S : ℝ) ^ 5 ∧ (SP5_60 : ℝ) = 60 * (S : ℝ) ^ 5 ∧
    SP2m1 = Nat.sub SP2 1 ∧ SP3m1 = Nat.sub SP3 1 ∧
    SP5_20m1 = Nat.sub SP5_20 1 ∧ SP5_60m1 = Nat.sub SP5_60 1 ∧
    0 < SP2 ∧ 0 < SP3 ∧ 0 < SP2_2 ∧ 0 < SP3_6 ∧ 0 < SP4_12 ∧ 0 < SP4_24 ∧ 0 < SP5_20 ∧ 0 < SP5_60 := by
  have h2 : SP2 = S * S := by decide
  have h3 : SP3 = S * S * S := by decide
  have h4 : SP4 = S * S * S * S := by decide
  have h5 : SP5 = SP4 * S := by decide
  have h22 : SP2_2 = 2 * SP2 := by decide
  have h36 : SP3_6 = 6 * SP3 := by decide
  have h412 : SP4_12 = 12 * SP4 := by decide
  have h424 : SP4_24 = 24 * SP4 := by decide
  have h520 : SP5_20 = 20 * SP5 := by decide
  have h560 : SP5_60 = 60 * SP5 := by decide
  have h2R : (SP2 : ℝ) = (S : ℝ) ^ 2 := by rw [sq]; exact_mod_cast h2
  have h3R : (SP3 : ℝ) = (S : ℝ) ^ 3 := by rw [show (S : ℝ) ^ 3 = (S : ℝ) * (S : ℝ) * (S : ℝ) by ring]; exact_mod_cast h3
  have h4R : (SP4 : ℝ) = (S : ℝ) ^ 4 := by rw [show (S : ℝ) ^ 4 = (S : ℝ) * (S : ℝ) * (S : ℝ) * (S : ℝ) by ring]; exact_mod_cast h4
  have h5R : (SP5 : ℝ) = (S : ℝ) ^ 5 := by
    have : (SP5 : ℝ) = (SP4 : ℝ) * (S : ℝ) := by exact_mod_cast h5
    rw [this, h4R]; ring
  refine ⟨h2R, h3R, h4R, h5R, ?_, ?_, ?_, ?_, ?_, ?_,
    by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · rw [← h2R]; exact_mod_cast h22
  · rw [← h3R]; exact_mod_cast h36
  · rw [← h4R]; exact_mod_cast h412
  · rw [← h4R]; exact_mod_cast h424
  · rw [← h5R]; exact_mod_cast h520
  · rw [← h5R]; exact_mod_cast h560

lemma sNat_decomp4 {w : ℝ} {wNeg : Bool} {wLo wHi : ℕ} (hw : InSNat w (wNeg, wLo, wHi)) :
    let sw : ℝ := if wNeg then -1 else 1
    let w0 : ℝ := sw * ((wLo : ℝ) / S)
    wLo ≤ wHi ∧
    |w - w0| ≤ ((Nat.sub wHi wLo : ℕ) : ℝ) / S ∧
    |w| ≤ (wHi : ℝ) / S ∧
    |w0| = (wLo : ℝ) / S := by
  dsimp only
  cases wNeg with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul, InSNat] at hw ⊢
    have hle : wLo ≤ wHi := by exact_mod_cast (show (wLo : ℝ) ≤ (wHi : ℝ) by linarith [hw.1, hw.2])
    have hsub : ((Nat.sub wHi wLo : ℕ) : ℝ) = (wHi : ℝ) - (wLo : ℝ) := by
      change ((wHi - wLo : ℕ) : ℝ) = _; exact Nat.cast_sub hle
    refine ⟨hle, ?_, ?_, abs_of_nonneg (by positivity)⟩
    · rw [abs_le, hsub, le_div_iff₀ Sr_pos, ← neg_div, div_le_iff₀ Sr_pos]
      have h1 : (w - (wLo : ℝ) / S) * (S : ℝ) = (S : ℝ) * w - (wLo : ℝ) := by field_simp [Sr_pos.ne']
      rw [h1]; exact ⟨by linarith [hw.1, hw.2], by linarith [hw.2]⟩
    · rw [abs_le, le_div_iff₀ Sr_pos, ← neg_div, div_le_iff₀ Sr_pos]
      exact ⟨by linarith [hw.1, Nat.cast_nonneg (α := ℝ) wLo, Nat.cast_nonneg (α := ℝ) wHi], by linarith [hw.2]⟩
  | true =>
    simp only [↓reduceIte, neg_mul, one_mul, InSNat] at hw ⊢
    have hle : wLo ≤ wHi := by exact_mod_cast (show (wLo : ℝ) ≤ (wHi : ℝ) by linarith [hw.1, hw.2])
    have hsub : ((Nat.sub wHi wLo : ℕ) : ℝ) = (wHi : ℝ) - (wLo : ℝ) := by
      change ((wHi - wLo : ℕ) : ℝ) = _; exact Nat.cast_sub hle
    refine ⟨hle, ?_, ?_, by rw [abs_neg, abs_of_nonneg (by positivity)]⟩
    · rw [abs_le, hsub, le_div_iff₀ Sr_pos, ← neg_div, div_le_iff₀ Sr_pos]
      have h1 : (w - -((wLo : ℝ) / S)) * (S : ℝ) = (S : ℝ) * w + (wLo : ℝ) := by field_simp [Sr_pos.ne']; ring
      rw [h1]; exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
    · rw [abs_le, le_div_iff₀ Sr_pos, ← neg_div, div_le_iff₀ Sr_pos]
      exact ⟨by linarith [hw.1], by linarith [hw.2, Nat.cast_nonneg (α := ℝ) wLo, Nat.cast_nonneg (α := ℝ) wHi]⟩

lemma log_abs_bounds4 {at0 : ℕ} (hpos : 0 < at0) (hle : at0 ≤ 16 * S) :
    let lg := logDivBiased at0 S
    let hlg := Nat.div lg.1 2
    let dLg := Nat.sub lg.2 lg.1
    lg.1 ≤ lg.2 ∧
    |(Real.log ((at0 : ℝ) / S))| ≤ 128 ∧
    |(1 / 2 : ℝ) * Real.log ((at0 : ℝ) / S) - 3 / 4| ≤ 65 ∧
    |Real.log ((at0 : ℝ) / S) - 1| ≤ 129 ∧
    |(1 / 2 : ℝ) * Real.log ((at0 : ℝ) / S)| ≤ 64 ∧
    |Real.log ((at0 : ℝ) / S) - (((lg.1 : ℝ) - (LOG_BIAS : ℝ)) / S)| ≤ (dLg : ℝ) / S ∧
    |(Real.log ((at0 : ℝ) / S) - 1) - (((lg.1 : ℝ) - (BIAS_1 : ℝ)) / S)| ≤ (dLg : ℝ) / S ∧
    |(1 / 2 : ℝ) * Real.log ((at0 : ℝ) / S) - (((hlg : ℝ) - (BIAS_HALF : ℝ)) / S)| ≤ ((dLg : ℝ) + 1) / (2 * S) ∧
    |((1 / 2 : ℝ) * Real.log ((at0 : ℝ) / S) - 3 / 4) - (((hlg : ℝ) - (BIAS_34 : ℝ)) / S)| ≤ ((dLg : ℝ) + 1) / (2 * S) := by
  have hS128 : S ≤ 2 ^ 128 := by decide
  have h16 : 16 < 2 ^ 128 := by decide
  have hlt1 : at0 < S * 2 ^ 128 := lt_of_le_of_lt hle (by rw [mul_comm S]; exact Nat.mul_lt_mul_of_pos_right h16 S_pos)
  have hlgS : ((logDivBiased at0 S).1 : ℝ) - (LOG_BIAS : ℝ) ≤ (S : ℝ) * Real.log ((at0 : ℝ) / S) ∧
      (S : ℝ) * Real.log ((at0 : ℝ) / S) ≤ ((logDivBiased at0 S).2 : ℝ) - (LOG_BIAS : ℝ) :=
    AuxCommon.logDivBiased_sound hpos S_pos hlt1 (hS128.trans (Nat.le_mul_of_pos_left _ hpos))
  set lg := logDivBiased at0 S
  set hlg := Nat.div lg.1 2
  set dLg := Nat.sub lg.2 lg.1
  have hlgLe : lg.1 ≤ lg.2 := by exact_mod_cast (show (lg.1 : ℝ) ≤ (lg.2 : ℝ) by linarith [hlgS.1, hlgS.2])
  have hdLg : (dLg : ℝ) = (lg.2 : ℝ) - (lg.1 : ℝ) := by change ((lg.2 - lg.1 : ℕ) : ℝ) = _; exact Nat.cast_sub hlgLe
  have hLB : (LOG_BIAS : ℝ) = 128 * (S : ℝ) := by exact_mod_cast (by decide : LOG_BIAS = 128 * S)
  have hB1 : (BIAS_1 : ℝ) = (LOG_BIAS : ℝ) + (S : ℝ) := by exact_mod_cast (by decide : BIAS_1 = LOG_BIAS + S)
  have hBH : (BIAS_HALF : ℝ) = (LOG_BIAS : ℝ) / 2 := by
    have h : 2 * BIAS_HALF = LOG_BIAS := by decide
    have hR : (2 : ℝ) * (BIAS_HALF : ℝ) = (LOG_BIAS : ℝ) := by exact_mod_cast h
    linarith
  have hB34 : (BIAS_34 : ℝ) = (BIAS_HALF : ℝ) + (3 / 4 : ℝ) * (S : ℝ) := by
    have h : 4 * BIAS_34 = 4 * BIAS_HALF + 3 * S := by decide
    have hR : (4 : ℝ) * (BIAS_34 : ℝ) = 4 * (BIAS_HALF : ℝ) + 3 * (S : ℝ) := by exact_mod_cast h
    linarith
  have hloLog : -128 ≤ Real.log ((at0 : ℝ) / S) := by
    have h1 : -(128 : ℝ) * (S : ℝ) ≤ (S : ℝ) * Real.log ((at0 : ℝ) / S) := by
      linarith [hlgS.1, hLB, Nat.cast_nonneg (α := ℝ) lg.1]
    nlinarith [Sr_pos]
  have hhiLog : Real.log ((at0 : ℝ) / S) ≤ 15 := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos (Nat.cast_pos.mpr hpos) Sr_pos)
    have h2 : (at0 : ℝ) / S ≤ 16 := by rw [div_le_iff₀ Sr_pos]; exact_mod_cast hle
    linarith
  have hhlg_lo : (hlg : ℝ) ≤ (lg.1 : ℝ) / 2 := Nat.cast_div_le
  have hhlg_hi : (lg.1 : ℝ) / 2 ≤ (hlg : ℝ) + 1 / 2 := by
    have hnat : lg.1 ≤ 2 * hlg + 1 := by change lg.1 ≤ 2 * (lg.1 / 2) + 1; omega
    have hR : (lg.1 : ℝ) ≤ 2 * (hlg : ℝ) + 1 := by exact_mod_cast hnat
    linarith
  have heL : |Real.log ((at0 : ℝ) / S) - (((lg.1 : ℝ) - (LOG_BIAS : ℝ)) / S)| ≤ (dLg : ℝ) / S := by
    rw [abs_le, hdLg]
    have h1 : ((lg.1 : ℝ) - (LOG_BIAS : ℝ)) / S ≤ Real.log ((at0 : ℝ) / S) := by rw [div_le_iff₀ Sr_pos, mul_comm]; exact hlgS.1
    have h2 : Real.log ((at0 : ℝ) / S) ≤ ((lg.2 : ℝ) - (LOG_BIAS : ℝ)) / S := by rw [le_div_iff₀ Sr_pos, mul_comm]; exact hlgS.2
    have hsub : ((lg.2 : ℝ) - (LOG_BIAS : ℝ)) / S - ((lg.1 : ℝ) - (LOG_BIAS : ℝ)) / S = ((lg.2 : ℝ) - (lg.1 : ℝ)) / S := by ring
    exact ⟨by linarith [div_nonneg (show (0 : ℝ) ≤ (lg.2 : ℝ) - (lg.1 : ℝ) by linarith) Sr_pos.le], by linarith⟩
  have heL1 : |(Real.log ((at0 : ℝ) / S) - 1) - (((lg.1 : ℝ) - (BIAS_1 : ℝ)) / S)| ≤ (dLg : ℝ) / S := by
    have heq : (Real.log ((at0 : ℝ) / S) - 1) - (((lg.1 : ℝ) - (BIAS_1 : ℝ)) / S) =
        Real.log ((at0 : ℝ) / S) - (((lg.1 : ℝ) - (LOG_BIAS : ℝ)) / S) := by rw [hB1]; field_simp [Sr_pos.ne']; ring
    rw [heq]; exact heL
  have heH : |(1 / 2 : ℝ) * Real.log ((at0 : ℝ) / S) - (((hlg : ℝ) - (BIAS_HALF : ℝ)) / S)| ≤ ((dLg : ℝ) + 1) / (2 * S) := by
    rw [abs_le, hdLg]
    have h1 : ((hlg : ℝ) - (BIAS_HALF : ℝ)) / S ≤ (1 / 2 : ℝ) * Real.log ((at0 : ℝ) / S) := by
      rw [div_le_iff₀ Sr_pos, hBH]; linarith [hlgS.1]
    have h2 : (1 / 2 : ℝ) * Real.log ((at0 : ℝ) / S) ≤ (((lg.2 : ℝ) / 2) - (BIAS_HALF : ℝ)) / S := by
      rw [le_div_iff₀ Sr_pos, hBH]; linarith [hlgS.2]
    have h3 : (((lg.2 : ℝ) / 2) - (BIAS_HALF : ℝ)) / S - ((hlg : ℝ) - (BIAS_HALF : ℝ)) / S ≤
        (((lg.2 : ℝ) - (lg.1 : ℝ)) + 1) / (2 * S) := by
      have hnum : ((lg.2 : ℝ) / 2 - (hlg : ℝ)) ≤ (((lg.2 : ℝ) - (lg.1 : ℝ)) + 1) / 2 := by linarith
      have hLHS : (((lg.2 : ℝ) / 2) - (BIAS_HALF : ℝ)) / S - ((hlg : ℝ) - (BIAS_HALF : ℝ)) / S = ((lg.2 : ℝ) / 2 - (hlg : ℝ)) / S := by ring
      rw [hLHS, show (((lg.2 : ℝ) - (lg.1 : ℝ)) + 1) / (2 * S) = ((((lg.2 : ℝ) - (lg.1 : ℝ)) + 1) / 2) / S by ring]
      exact div_le_div_of_nonneg_right hnum Sr_pos.le
    exact ⟨by linarith [div_nonneg (show (0 : ℝ) ≤ ((lg.2 : ℝ) - (lg.1 : ℝ)) + 1 by linarith) (by positivity : (0 : ℝ) ≤ 2 * (S : ℝ))], by linarith⟩
  have heH34 : |((1 / 2 : ℝ) * Real.log ((at0 : ℝ) / S) - 3 / 4) - (((hlg : ℝ) - (BIAS_34 : ℝ)) / S)| ≤ ((dLg : ℝ) + 1) / (2 * S) := by
    have heq : ((1 / 2 : ℝ) * Real.log ((at0 : ℝ) / S) - 3 / 4) - (((hlg : ℝ) - (BIAS_34 : ℝ)) / S) =
        (1 / 2 : ℝ) * Real.log ((at0 : ℝ) / S) - (((hlg : ℝ) - (BIAS_HALF : ℝ)) / S) := by
      rw [hB34]; field_simp [Sr_pos.ne']; ring
    rw [heq]; exact heH
  exact ⟨hlgLe, abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩,
    abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩, heL, heL1, heH, heH34⟩

def HkMainValid4 (f : ℝ → ℝ) (m : ℝ) (hPN : ℕ) (c0 c1 c2 : HkC) (c3 c4 : ℕ × ℕ) (er : HkE) : Prop :=
  ∀ u : ℝ, |u| ≤ 1 →
    ∃ f0 f1 f2 f3 f4 : ℝ,
      f (m + ((hPN : ℝ) / S) * u) = f0 + f1 * u + f2 * u ^ 2 + f3 * u ^ 3 + f4 * u ^ 4 ∧
      |(S : ℝ) * f0 - hkCVal BIAS_34 c0 / (SP3 : ℝ)| +
      |(S : ℝ) * f1 - (hPN : ℝ) * hkCVal BIAS_1 c1 / (SP3 : ℝ)| +
      |(S : ℝ) * f2 - (hPN : ℝ) ^ 2 * hkCVal BIAS_HALF c2 / (SP3 : ℝ)| +
      |(S : ℝ) * f3 - (hPN : ℝ) ^ 3 * pairVal c3 / (SP3_6 : ℝ)| +
      |(S : ℝ) * f4 - (hPN : ℝ) ^ 4 * pairVal c4 / (SP4_24 : ℝ)| ≤
        2 * (er.1 : ℝ) / (SP3 : ℝ) +
        (hPN : ℝ) ^ 5 * ((er.2.1 : ℝ) + (er.2.2.2 : ℝ)) / (SP5_60 : ℝ) +
        17690 * (er.2.2.1 : ℝ) + (er.2.2.2 : ℝ)

def HkAcc4Valid (f : ℝ → ℝ) (m : ℝ) (hPN : ℕ) (a : HkAcc4) : Prop :=
  ∃ fE fM : ℝ → ℝ, (∀ x, f x = fE x + fM x) ∧
    Poly4LowerOn (fun _ => True) fE m ((hPN : ℝ) / S) a.2.2.2.2.2.2 ∧
    HkMainValid4 fM m hPN a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2.1

def HdMainValid4 (f : ℝ → ℝ) (m : ℝ) (hPN : ℕ) (c0 c1 : HkC) (c2 c3 c4 : ℕ × ℕ) (er : HkE) : Prop :=
  ∀ u : ℝ, |u| ≤ 1 →
    ∃ f0 f1 f2 f3 f4 : ℝ,
      f (m + ((hPN : ℝ) / S) * u) = f0 + f1 * u + f2 * u ^ 2 + f3 * u ^ 3 + f4 * u ^ 4 ∧
      |(S : ℝ) * f0 - hkCVal BIAS_1 c0 / (SP2 : ℝ)| +
      |(S : ℝ) * f1 - (hPN : ℝ) * hkCVal LOG_BIAS c1 / (SP2 : ℝ)| +
      |(S : ℝ) * f2 - (hPN : ℝ) ^ 2 * pairVal c2 / (SP2_2 : ℝ)| +
      |(S : ℝ) * f3 - (hPN : ℝ) ^ 3 * pairVal c3 / (SP3_6 : ℝ)| +
      |(S : ℝ) * f4 - (hPN : ℝ) ^ 4 * pairVal c4 / (SP4_12 : ℝ)| ≤
        2 * (er.1 : ℝ) / (SP2 : ℝ) +
        (hPN : ℝ) ^ 5 * ((er.2.1 : ℝ) + (er.2.2.2 : ℝ)) / (SP5_20 : ℝ) +
        2131 * (er.2.2.1 : ℝ) + (er.2.2.2 : ℝ)

def HdAcc4Valid (f : ℝ → ℝ) (m : ℝ) (hPN : ℕ) (a : HdAcc4) : Prop :=
  ∃ fE fM : ℝ → ℝ, (∀ x, f x = fE x + fM x) ∧
    Poly4LowerOn (fun _ => True) fE m ((hPN : ℝ) / S) a.2.2.2.2.2.2 ∧
    HdMainValid4 fM m hPN a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2.1

lemma hkAcc4Zero_valid (m : ℝ) (hPN : ℕ) : HkAcc4Valid (fun _ => 0) m hPN hkAcc4Zero := by
  refine ⟨fun _ => 0, fun _ => 0, fun _ => by ring, ?_, fun u _ => ⟨0, 0, 0, 0, 0, by ring, ?_⟩⟩
  · intro u _ _; exact ⟨0, 0, 0, 0, 0, InIv_zero, InIv_zero, InIv_zero, InIv_zero, InIv_zero, by ring_nf; exact le_refl _⟩
  · simp [hkAcc4Zero, hkCZero, hkEZero, hkCVal, pairVal]

lemma hdAcc4Zero_valid (m : ℝ) (hPN : ℕ) : HdAcc4Valid (fun _ => 0) m hPN hdAcc4Zero := by
  refine ⟨fun _ => 0, fun _ => 0, fun _ => by ring, ?_, fun u _ => ⟨0, 0, 0, 0, 0, by ring, ?_⟩⟩
  · intro u _ _; exact ⟨0, 0, 0, 0, 0, InIv_zero, InIv_zero, InIv_zero, InIv_zero, InIv_zero, by ring_nf; exact le_refl _⟩
  · simp [hdAcc4Zero, hkCZero, hkEZero, hkCVal, pairVal]

lemma poly4AddPointErr_spec {fE fM : ℝ → ℝ} {m h : ℝ} {p : Poly4} {k0 k1 k2 k3 k4 : ℤ} {err : ℕ}
    (hp : Poly4LowerOn (fun _ => True) fE m h p)
    (hM : ∀ u : ℝ, |u| ≤ 1 →
      ∃ f0 f1 f2 f3 f4 : ℝ, fM (m + h * u) = f0 + f1 * u + f2 * u ^ 2 + f3 * u ^ 3 + f4 * u ^ 4 ∧
        |(S : ℝ) * f0 - (k0 : ℝ)| + |(S : ℝ) * f1 - (k1 : ℝ)| +
        |(S : ℝ) * f2 - (k2 : ℝ)| + |(S : ℝ) * f3 - (k3 : ℝ)| + |(S : ℝ) * f4 - (k4 : ℝ)| ≤ (err : ℝ)) :
    Poly4LowerOn (fun _ => True) (fun x => fE x + fM x) m h (poly4AddPointErr p k0 k1 k2 k3 k4 err) := by
  intro u hu _
  obtain ⟨e0, e1, e2, e3, e4, he0, he1, he2, he3, he4, hEle⟩ := hp u hu trivial
  obtain ⟨f0, f1, f2, f3, f4, hMeq, hErr⟩ := hM u hu
  set d0 : ℝ := (f0 - (k0 : ℝ) / S) + (f1 - (k1 : ℝ) / S) * u + (f2 - (k2 : ℝ) / S) * u ^ 2 +
      (f3 - (k3 : ℝ) / S) * u ^ 3 + (f4 - (k4 : ℝ) / S) * u ^ 4
  have hd0Bnd : (S : ℝ) * |d0| ≤ (err : ℝ) := by
    have hSd : (S : ℝ) * d0 = ((S : ℝ) * f0 - (k0 : ℝ)) + ((S : ℝ) * f1 - (k1 : ℝ)) * u +
        ((S : ℝ) * f2 - (k2 : ℝ)) * u ^ 2 + ((S : ℝ) * f3 - (k3 : ℝ)) * u ^ 3 + ((S : ℝ) * f4 - (k4 : ℝ)) * u ^ 4 := by
      dsimp [d0]; field_simp [Sr_pos.ne']
    rw [← abs_of_pos Sr_pos, ← abs_mul, hSd]
    have hu2 : |u ^ 2| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg u) hu
    have hu3 : |u ^ 3| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg u) hu
    have hu4 : |u ^ 4| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg u) hu
    have h1 : |((S : ℝ) * f1 - (k1 : ℝ)) * u| ≤ |(S : ℝ) * f1 - (k1 : ℝ)| := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hu
    have h2 : |((S : ℝ) * f2 - (k2 : ℝ)) * u ^ 2| ≤ |(S : ℝ) * f2 - (k2 : ℝ)| := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hu2
    have h3 : |((S : ℝ) * f3 - (k3 : ℝ)) * u ^ 3| ≤ |(S : ℝ) * f3 - (k3 : ℝ)| := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hu3
    have h4 : |((S : ℝ) * f4 - (k4 : ℝ)) * u ^ 4| ≤ |(S : ℝ) * f4 - (k4 : ℝ)| := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hu4
    have ht0 := abs_add_le (((S : ℝ) * f0 - (k0 : ℝ)) + ((S : ℝ) * f1 - (k1 : ℝ)) * u + ((S : ℝ) * f2 - (k2 : ℝ)) * u ^ 2 +
      ((S : ℝ) * f3 - (k3 : ℝ)) * u ^ 3) (((S : ℝ) * f4 - (k4 : ℝ)) * u ^ 4)
    have ht1 := abs_add_le (((S : ℝ) * f0 - (k0 : ℝ)) + ((S : ℝ) * f1 - (k1 : ℝ)) * u + ((S : ℝ) * f2 - (k2 : ℝ)) * u ^ 2)
      (((S : ℝ) * f3 - (k3 : ℝ)) * u ^ 3)
    have ht2 := abs_add_le (((S : ℝ) * f0 - (k0 : ℝ)) + ((S : ℝ) * f1 - (k1 : ℝ)) * u) (((S : ℝ) * f2 - (k2 : ℝ)) * u ^ 2)
    have ht3 := abs_add_le ((S : ℝ) * f0 - (k0 : ℝ)) (((S : ℝ) * f1 - (k1 : ℝ)) * u)
    linarith
  have hd0_le : -(err : ℝ) ≤ (S : ℝ) * d0 ∧ (S : ℝ) * d0 ≤ (err : ℝ) := by
    rw [← abs_of_pos Sr_pos, ← abs_mul] at hd0Bnd; exact abs_le.mp hd0Bnd
  refine ⟨e0 + (k0 : ℝ) / S + d0, e1 + (k1 : ℝ) / S, e2 + (k2 : ℝ) / S, e3 + (k3 : ℝ) / S, e4 + (k4 : ℝ) / S,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold poly4AddPointErr InIv; dsimp only
    rcases he0 with ⟨h0a, h0b⟩
    have hS : (S : ℝ) * (e0 + (k0 : ℝ) / S + d0) = (S : ℝ) * e0 + (k0 : ℝ) + (S : ℝ) * d0 := by field_simp [Sr_pos.ne']
    rw [hS]; refine ⟨by change (((p.1.1 + k0) - (err : ℤ) : ℤ) : ℝ) ≤ _; push_cast; linarith,
                     by change _ ≤ (((p.1.2 + k0) + (err : ℤ) : ℤ) : ℝ); push_cast; linarith⟩
  · unfold poly4AddPointErr InIv; dsimp only; rcases he1 with ⟨h1a, h1b⟩
    have hS : (S : ℝ) * (e1 + (k1 : ℝ) / S) = (S : ℝ) * e1 + (k1 : ℝ) := by field_simp [Sr_pos.ne']
    rw [hS]; exact ⟨by change ((p.2.1.1 + k1 : ℤ) : ℝ) ≤ _; push_cast; linarith,
                    by change _ ≤ ((p.2.1.2 + k1 : ℤ) : ℝ); push_cast; linarith⟩
  · unfold poly4AddPointErr InIv; dsimp only; rcases he2 with ⟨h2a, h2b⟩
    have hS : (S : ℝ) * (e2 + (k2 : ℝ) / S) = (S : ℝ) * e2 + (k2 : ℝ) := by field_simp [Sr_pos.ne']
    rw [hS]; exact ⟨by change ((p.2.2.1.1 + k2 : ℤ) : ℝ) ≤ _; push_cast; linarith,
                    by change _ ≤ ((p.2.2.1.2 + k2 : ℤ) : ℝ); push_cast; linarith⟩
  · unfold poly4AddPointErr InIv; dsimp only; rcases he3 with ⟨h3a, h3b⟩
    have hS : (S : ℝ) * (e3 + (k3 : ℝ) / S) = (S : ℝ) * e3 + (k3 : ℝ) := by field_simp [Sr_pos.ne']
    rw [hS]; exact ⟨by change ((p.2.2.2.1.1 + k3 : ℤ) : ℝ) ≤ _; push_cast; linarith,
                    by change _ ≤ ((p.2.2.2.1.2 + k3 : ℤ) : ℝ); push_cast; linarith⟩
  · unfold poly4AddPointErr InIv; dsimp only; rcases he4 with ⟨h4a, h4b⟩
    have hS : (S : ℝ) * (e4 + (k4 : ℝ) / S) = (S : ℝ) * e4 + (k4 : ℝ) := by field_simp [Sr_pos.ne']
    rw [hS]; exact ⟨by change ((p.2.2.2.2.1 + k4 : ℤ) : ℝ) ≤ _; push_cast; linarith,
                    by change _ ≤ ((p.2.2.2.2.2 + k4 : ℤ) : ℝ); push_cast; linarith⟩
  · dsimp only [d0]; rw [hMeq]; linarith

private lemma hkCVal_pos_neg4 (bias : ℕ) (c : HkC) :
    hkCVal bias c =
      ((Nat.add c.1 (Nat.mul bias c.2.2.1) : ℕ) : ℝ) -
      ((Nat.add c.2.1 (Nat.mul bias c.2.2.2) : ℕ) : ℝ) := by
  unfold hkCVal; simp only [Nat.add_eq, Nat.mul_eq]; push_cast; ring

theorem hkAcc4ToPoly4_sound {f : ℝ → ℝ} {m : ℝ} {hPN hSq h3 h4 h5 : ℕ} {a : HkAcc4}
    (hhSq : hSq = Nat.mul hPN hPN) (hh3 : h3 = Nat.mul hSq hPN)
    (hh4 : h4 = Nat.mul hSq hSq) (hh5 : h5 = Nat.mul h4 hPN)
    (ha : HkAcc4Valid f m hPN a) :
    Poly4LowerOn (fun _ => True) f m ((hPN : ℝ) / S) (hkAcc4ToPoly4 hPN hSq h3 h4 h5 a) := by
  subst hhSq hh3 hh4 hh5
  obtain ⟨fE, fM, hfeq, hE, hM⟩ := ha
  have hsp := sp5_eqs
  have hfe : f = fun x => fE x + fM x := funext hfeq
  rw [hfe]; unfold hkAcc4ToPoly4; dsimp only
  refine poly4AddPointErr_spec hE fun u hu => ?_
  obtain ⟨f0, f1, f2, f3, f4, hMeq, hErr⟩ := hM u hu
  refine ⟨f0, f1, f2, f3, f4, hMeq, ?_⟩
  have hc2 : ((Nat.mul hPN hPN : ℕ) : ℝ) = (hPN : ℝ) ^ 2 := by change ((hPN * hPN : ℕ) : ℝ) = _; push_cast; ring
  have hc3 : ((Nat.mul (Nat.mul hPN hPN) hPN : ℕ) : ℝ) = (hPN : ℝ) ^ 3 := by change ((hPN * hPN * hPN : ℕ) : ℝ) = _; push_cast; ring
  have hc4 : ((Nat.mul (Nat.mul hPN hPN) (Nat.mul hPN hPN) : ℕ) : ℝ) = (hPN : ℝ) ^ 4 := by
    change ((hPN * hPN * (hPN * hPN) : ℕ) : ℝ) = _; push_cast; ring
  have hc5 : ((Nat.mul (Nat.mul (Nat.mul hPN hPN) (Nat.mul hPN hPN)) hPN : ℕ) : ℝ) = (hPN : ℝ) ^ 5 := by
    change ((hPN * hPN * (hPN * hPN) * hPN : ℕ) : ℝ) = _; push_cast; ring
  have hk0 : |hkCVal BIAS_34 a.1 / (SP3 : ℝ) -
      (divSInt (Nat.add a.1.1 (Nat.mul BIAS_34 a.1.2.2.1)) (Nat.add a.1.2.1 (Nat.mul BIAS_34 a.1.2.2.2)) SP3 : ℝ)| ≤ 1 := by
    rw [hkCVal_pos_neg4]; exact divSInt_spec4 hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hk1 : |(hPN : ℝ) * hkCVal BIAS_1 a.2.1 / (SP3 : ℝ) -
      (divSInt (Nat.mul hPN (Nat.add a.2.1.1 (Nat.mul BIAS_1 a.2.1.2.2.1)))
               (Nat.mul hPN (Nat.add a.2.1.2.1 (Nat.mul BIAS_1 a.2.1.2.2.2))) SP3 : ℝ)| ≤ 1 := by
    have hEq : (hPN : ℝ) * hkCVal BIAS_1 a.2.1 =
        ((Nat.mul hPN (Nat.add a.2.1.1 (Nat.mul BIAS_1 a.2.1.2.2.1)) : ℕ) : ℝ) -
        ((Nat.mul hPN (Nat.add a.2.1.2.1 (Nat.mul BIAS_1 a.2.1.2.2.2)) : ℕ) : ℝ) := by
      rw [hkCVal_pos_neg4]; simp only [Nat.mul_eq]; push_cast; ring
    rw [hEq]; exact divSInt_spec4 hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hk2 : |(hPN : ℝ) ^ 2 * hkCVal BIAS_HALF a.2.2.1 / (SP3 : ℝ) -
      (divSInt (Nat.mul (Nat.mul hPN hPN) (Nat.add a.2.2.1.1 (Nat.mul BIAS_HALF a.2.2.1.2.2.1)))
               (Nat.mul (Nat.mul hPN hPN) (Nat.add a.2.2.1.2.1 (Nat.mul BIAS_HALF a.2.2.1.2.2.2))) SP3 : ℝ)| ≤ 1 := by
    have hEq : (hPN : ℝ) ^ 2 * hkCVal BIAS_HALF a.2.2.1 =
        ((Nat.mul (Nat.mul hPN hPN) (Nat.add a.2.2.1.1 (Nat.mul BIAS_HALF a.2.2.1.2.2.1)) : ℕ) : ℝ) -
        ((Nat.mul (Nat.mul hPN hPN) (Nat.add a.2.2.1.2.1 (Nat.mul BIAS_HALF a.2.2.1.2.2.2)) : ℕ) : ℝ) := by
      rw [hkCVal_pos_neg4, ← hc2]; simp only [Nat.mul_eq]; push_cast; ring
    rw [hEq]; exact divSInt_spec4 hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hk3 : |(hPN : ℝ) ^ 3 * pairVal a.2.2.2.1 / (SP3_6 : ℝ) -
      (divSInt (Nat.mul (Nat.mul (Nat.mul hPN hPN) hPN) a.2.2.2.1.1)
               (Nat.mul (Nat.mul (Nat.mul hPN hPN) hPN) a.2.2.2.1.2) SP3_6 : ℝ)| ≤ 1 := by
    have hEq : (hPN : ℝ) ^ 3 * pairVal a.2.2.2.1 =
        ((Nat.mul (Nat.mul (Nat.mul hPN hPN) hPN) a.2.2.2.1.1 : ℕ) : ℝ) -
        ((Nat.mul (Nat.mul (Nat.mul hPN hPN) hPN) a.2.2.2.1.2 : ℕ) : ℝ) := by
      rw [pairVal, ← hc3]; simp only [Nat.mul_eq]; push_cast; ring
    rw [hEq]; exact divSInt_spec4 hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hk4 : |(hPN : ℝ) ^ 4 * pairVal a.2.2.2.2.1 / (SP4_24 : ℝ) -
      (divSInt (Nat.mul (Nat.mul (Nat.mul hPN hPN) (Nat.mul hPN hPN)) a.2.2.2.2.1.1)
               (Nat.mul (Nat.mul (Nat.mul hPN hPN) (Nat.mul hPN hPN)) a.2.2.2.2.1.2) SP4_24 : ℝ)| ≤ 1 := by
    have hEq : (hPN : ℝ) ^ 4 * pairVal a.2.2.2.2.1 =
        ((Nat.mul (Nat.mul (Nat.mul hPN hPN) (Nat.mul hPN hPN)) a.2.2.2.2.1.1 : ℕ) : ℝ) -
        ((Nat.mul (Nat.mul (Nat.mul hPN hPN) (Nat.mul hPN hPN)) a.2.2.2.2.1.2 : ℕ) : ℝ) := by
      rw [pairVal, ← hc4]; simp only [Nat.mul_eq]; push_cast; ring
    rw [hEq]; exact divSInt_spec4 hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have he1 : 2 * (a.2.2.2.2.2.1.1 : ℝ) / (SP3 : ℝ) ≤
      ((Nat.div (Nat.add (Nat.mul 2 a.2.2.2.2.2.1.1) SP3m1) SP3 : ℕ) : ℝ) := by
    rw [hsp.2.2.2.2.2.2.2.2.2.2.2.1]
    simpa [Nat.mul_eq] using nat_div_ceil_r4 (n := Nat.mul 2 a.2.2.2.2.2.1.1) hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have he2 : (hPN : ℝ) ^ 5 * ((a.2.2.2.2.2.1.2.1 : ℝ) + (a.2.2.2.2.2.1.2.2.2 : ℝ)) / (SP5_60 : ℝ) ≤
      ((Nat.div (Nat.add (Nat.mul (Nat.mul (Nat.mul (Nat.mul hPN hPN) (Nat.mul hPN hPN)) hPN)
        (Nat.add a.2.2.2.2.2.1.2.1 a.2.2.2.2.2.1.2.2.2)) SP5_60m1) SP5_60 : ℕ) : ℝ) := by
    rw [hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    have h := nat_div_ceil_r4 (n := Nat.mul (Nat.mul (Nat.mul (Nat.mul hPN hPN) (Nat.mul hPN hPN)) hPN)
      (Nat.add a.2.2.2.2.2.1.2.1 a.2.2.2.2.2.1.2.2.2)) hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hEq : ((Nat.mul (Nat.mul (Nat.mul (Nat.mul hPN hPN) (Nat.mul hPN hPN)) hPN)
        (Nat.add a.2.2.2.2.2.1.2.1 a.2.2.2.2.2.1.2.2.2) : ℕ) : ℝ) =
        (hPN : ℝ) ^ 5 * ((a.2.2.2.2.2.1.2.1 : ℝ) + (a.2.2.2.2.2.1.2.2.2 : ℝ)) := by
      rw [← hc5]; simp only [Nat.mul_eq, Nat.add_eq]; push_cast; ring
    rw [hEq] at h; exact h
  have ht0 := abs_sub_le ((S : ℝ) * f0) (hkCVal BIAS_34 a.1 / (SP3 : ℝ))
    (divSInt (Nat.add a.1.1 (Nat.mul BIAS_34 a.1.2.2.1)) (Nat.add a.1.2.1 (Nat.mul BIAS_34 a.1.2.2.2)) SP3 : ℝ)
  have ht1 := abs_sub_le ((S : ℝ) * f1) ((hPN : ℝ) * hkCVal BIAS_1 a.2.1 / (SP3 : ℝ))
    (divSInt (Nat.mul hPN (Nat.add a.2.1.1 (Nat.mul BIAS_1 a.2.1.2.2.1)))
             (Nat.mul hPN (Nat.add a.2.1.2.1 (Nat.mul BIAS_1 a.2.1.2.2.2))) SP3 : ℝ)
  have ht2 := abs_sub_le ((S : ℝ) * f2) ((hPN : ℝ) ^ 2 * hkCVal BIAS_HALF a.2.2.1 / (SP3 : ℝ))
    (divSInt (Nat.mul (Nat.mul hPN hPN) (Nat.add a.2.2.1.1 (Nat.mul BIAS_HALF a.2.2.1.2.2.1)))
             (Nat.mul (Nat.mul hPN hPN) (Nat.add a.2.2.1.2.1 (Nat.mul BIAS_HALF a.2.2.1.2.2.2))) SP3 : ℝ)
  have ht3 := abs_sub_le ((S : ℝ) * f3) ((hPN : ℝ) ^ 3 * pairVal a.2.2.2.1 / (SP3_6 : ℝ))
    (divSInt (Nat.mul (Nat.mul (Nat.mul hPN hPN) hPN) a.2.2.2.1.1)
             (Nat.mul (Nat.mul (Nat.mul hPN hPN) hPN) a.2.2.2.1.2) SP3_6 : ℝ)
  have ht4 := abs_sub_le ((S : ℝ) * f4) ((hPN : ℝ) ^ 4 * pairVal a.2.2.2.2.1 / (SP4_24 : ℝ))
    (divSInt (Nat.mul (Nat.mul (Nat.mul hPN hPN) (Nat.mul hPN hPN)) a.2.2.2.2.1.1)
             (Nat.mul (Nat.mul (Nat.mul hPN hPN) (Nat.mul hPN hPN)) a.2.2.2.2.1.2) SP4_24 : ℝ)
  simp only [Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hk0 hk1 hk2 hk3 hk4 he1 he2 ht0 ht1 ht2 ht3 ht4 ⊢
  linarith

theorem hdAcc4ToPoly4_sound {f : ℝ → ℝ} {m : ℝ} {hPN hSq h3 h4 h5 : ℕ} {a : HdAcc4}
    (hhSq : hSq = Nat.mul hPN hPN) (hh3 : h3 = Nat.mul hSq hPN)
    (hh4 : h4 = Nat.mul hSq hSq) (hh5 : h5 = Nat.mul h4 hPN)
    (ha : HdAcc4Valid f m hPN a) :
    Poly4LowerOn (fun _ => True) f m ((hPN : ℝ) / S) (hdAcc4ToPoly4 hPN hSq h3 h4 h5 a) := by
  subst hhSq hh3 hh4 hh5
  obtain ⟨fE, fM, hfeq, hE, hM⟩ := ha
  have hsp := sp5_eqs
  have hfe : f = fun x => fE x + fM x := funext hfeq
  rw [hfe]; unfold hdAcc4ToPoly4; dsimp only
  refine poly4AddPointErr_spec hE fun u hu => ?_
  obtain ⟨f0, f1, f2, f3, f4, hMeq, hErr⟩ := hM u hu
  refine ⟨f0, f1, f2, f3, f4, hMeq, ?_⟩
  have hc2 : ((Nat.mul hPN hPN : ℕ) : ℝ) = (hPN : ℝ) ^ 2 := by change ((hPN * hPN : ℕ) : ℝ) = _; push_cast; ring
  have hc3 : ((Nat.mul (Nat.mul hPN hPN) hPN : ℕ) : ℝ) = (hPN : ℝ) ^ 3 := by change ((hPN * hPN * hPN : ℕ) : ℝ) = _; push_cast; ring
  have hc4 : ((Nat.mul (Nat.mul hPN hPN) (Nat.mul hPN hPN) : ℕ) : ℝ) = (hPN : ℝ) ^ 4 := by
    change ((hPN * hPN * (hPN * hPN) : ℕ) : ℝ) = _; push_cast; ring
  have hc5 : ((Nat.mul (Nat.mul (Nat.mul hPN hPN) (Nat.mul hPN hPN)) hPN : ℕ) : ℝ) = (hPN : ℝ) ^ 5 := by
    change ((hPN * hPN * (hPN * hPN) * hPN : ℕ) : ℝ) = _; push_cast; ring
  have hd0 : |hkCVal BIAS_1 a.1 / (SP2 : ℝ) -
      (divSInt (Nat.add a.1.1 (Nat.mul BIAS_1 a.1.2.2.1)) (Nat.add a.1.2.1 (Nat.mul BIAS_1 a.1.2.2.2)) SP2 : ℝ)| ≤ 1 := by
    rw [hkCVal_pos_neg4]; exact divSInt_spec4 hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hd1 : |(hPN : ℝ) * hkCVal LOG_BIAS a.2.1 / (SP2 : ℝ) -
      (divSInt (Nat.mul hPN (Nat.add a.2.1.1 (Nat.mul LOG_BIAS a.2.1.2.2.1)))
               (Nat.mul hPN (Nat.add a.2.1.2.1 (Nat.mul LOG_BIAS a.2.1.2.2.2))) SP2 : ℝ)| ≤ 1 := by
    have hEq : (hPN : ℝ) * hkCVal LOG_BIAS a.2.1 =
        ((Nat.mul hPN (Nat.add a.2.1.1 (Nat.mul LOG_BIAS a.2.1.2.2.1)) : ℕ) : ℝ) -
        ((Nat.mul hPN (Nat.add a.2.1.2.1 (Nat.mul LOG_BIAS a.2.1.2.2.2)) : ℕ) : ℝ) := by
      rw [hkCVal_pos_neg4]; simp only [Nat.mul_eq]; push_cast; ring
    rw [hEq]; exact divSInt_spec4 hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hd2 : |(hPN : ℝ) ^ 2 * pairVal a.2.2.1 / (SP2_2 : ℝ) -
      (divSInt (Nat.mul (Nat.mul hPN hPN) a.2.2.1.1) (Nat.mul (Nat.mul hPN hPN) a.2.2.1.2) SP2_2 : ℝ)| ≤ 1 := by
    have hEq : (hPN : ℝ) ^ 2 * pairVal a.2.2.1 =
        ((Nat.mul (Nat.mul hPN hPN) a.2.2.1.1 : ℕ) : ℝ) - ((Nat.mul (Nat.mul hPN hPN) a.2.2.1.2 : ℕ) : ℝ) := by
      rw [pairVal, ← hc2]; simp only [Nat.mul_eq]; push_cast; ring
    rw [hEq]; exact divSInt_spec4 hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hd3 : |(hPN : ℝ) ^ 3 * pairVal a.2.2.2.1 / (SP3_6 : ℝ) -
      (divSInt (Nat.mul (Nat.mul (Nat.mul hPN hPN) hPN) a.2.2.2.1.1)
               (Nat.mul (Nat.mul (Nat.mul hPN hPN) hPN) a.2.2.2.1.2) SP3_6 : ℝ)| ≤ 1 := by
    have hEq : (hPN : ℝ) ^ 3 * pairVal a.2.2.2.1 =
        ((Nat.mul (Nat.mul (Nat.mul hPN hPN) hPN) a.2.2.2.1.1 : ℕ) : ℝ) -
        ((Nat.mul (Nat.mul (Nat.mul hPN hPN) hPN) a.2.2.2.1.2 : ℕ) : ℝ) := by
      rw [pairVal, ← hc3]; simp only [Nat.mul_eq]; push_cast; ring
    rw [hEq]; exact divSInt_spec4 hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hd4 : |(hPN : ℝ) ^ 4 * pairVal a.2.2.2.2.1 / (SP4_12 : ℝ) -
      (divSInt (Nat.mul (Nat.mul (Nat.mul hPN hPN) (Nat.mul hPN hPN)) a.2.2.2.2.1.1)
               (Nat.mul (Nat.mul (Nat.mul hPN hPN) (Nat.mul hPN hPN)) a.2.2.2.2.1.2) SP4_12 : ℝ)| ≤ 1 := by
    have hEq : (hPN : ℝ) ^ 4 * pairVal a.2.2.2.2.1 =
        ((Nat.mul (Nat.mul (Nat.mul hPN hPN) (Nat.mul hPN hPN)) a.2.2.2.2.1.1 : ℕ) : ℝ) -
        ((Nat.mul (Nat.mul (Nat.mul hPN hPN) (Nat.mul hPN hPN)) a.2.2.2.2.1.2 : ℕ) : ℝ) := by
      rw [pairVal, ← hc4]; simp only [Nat.mul_eq]; push_cast; ring
    rw [hEq]; exact divSInt_spec4 hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have he1 : 2 * (a.2.2.2.2.2.1.1 : ℝ) / (SP2 : ℝ) ≤
      ((Nat.div (Nat.add (Nat.mul 2 a.2.2.2.2.2.1.1) SP2m1) SP2 : ℕ) : ℝ) := by
    rw [hsp.2.2.2.2.2.2.2.2.2.2.1]
    simpa [Nat.mul_eq] using nat_div_ceil_r4 (n := Nat.mul 2 a.2.2.2.2.2.1.1) hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have he2 : (hPN : ℝ) ^ 5 * ((a.2.2.2.2.2.1.2.1 : ℝ) + (a.2.2.2.2.2.1.2.2.2 : ℝ)) / (SP5_20 : ℝ) ≤
      ((Nat.div (Nat.add (Nat.mul (Nat.mul (Nat.mul (Nat.mul hPN hPN) (Nat.mul hPN hPN)) hPN)
        (Nat.add a.2.2.2.2.2.1.2.1 a.2.2.2.2.2.1.2.2.2)) SP5_20m1) SP5_20 : ℕ) : ℝ) := by
    rw [hsp.2.2.2.2.2.2.2.2.2.2.2.2.1]
    have h := nat_div_ceil_r4 (n := Nat.mul (Nat.mul (Nat.mul (Nat.mul hPN hPN) (Nat.mul hPN hPN)) hPN)
      (Nat.add a.2.2.2.2.2.1.2.1 a.2.2.2.2.2.1.2.2.2)) hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hEq : ((Nat.mul (Nat.mul (Nat.mul (Nat.mul hPN hPN) (Nat.mul hPN hPN)) hPN)
        (Nat.add a.2.2.2.2.2.1.2.1 a.2.2.2.2.2.1.2.2.2) : ℕ) : ℝ) =
        (hPN : ℝ) ^ 5 * ((a.2.2.2.2.2.1.2.1 : ℝ) + (a.2.2.2.2.2.1.2.2.2 : ℝ)) := by
      rw [← hc5]; simp only [Nat.mul_eq, Nat.add_eq]; push_cast; ring
    rw [hEq] at h; exact h
  have ht0 := abs_sub_le ((S : ℝ) * f0) (hkCVal BIAS_1 a.1 / (SP2 : ℝ))
    (divSInt (Nat.add a.1.1 (Nat.mul BIAS_1 a.1.2.2.1)) (Nat.add a.1.2.1 (Nat.mul BIAS_1 a.1.2.2.2)) SP2 : ℝ)
  have ht1 := abs_sub_le ((S : ℝ) * f1) ((hPN : ℝ) * hkCVal LOG_BIAS a.2.1 / (SP2 : ℝ))
    (divSInt (Nat.mul hPN (Nat.add a.2.1.1 (Nat.mul LOG_BIAS a.2.1.2.2.1)))
             (Nat.mul hPN (Nat.add a.2.1.2.1 (Nat.mul LOG_BIAS a.2.1.2.2.2))) SP2 : ℝ)
  have ht2 := abs_sub_le ((S : ℝ) * f2) ((hPN : ℝ) ^ 2 * pairVal a.2.2.1 / (SP2_2 : ℝ))
    (divSInt (Nat.mul (Nat.mul hPN hPN) a.2.2.1.1) (Nat.mul (Nat.mul hPN hPN) a.2.2.1.2) SP2_2 : ℝ)
  have ht3 := abs_sub_le ((S : ℝ) * f3) ((hPN : ℝ) ^ 3 * pairVal a.2.2.2.1 / (SP3_6 : ℝ))
    (divSInt (Nat.mul (Nat.mul (Nat.mul hPN hPN) hPN) a.2.2.2.1.1)
             (Nat.mul (Nat.mul (Nat.mul hPN hPN) hPN) a.2.2.2.1.2) SP3_6 : ℝ)
  have ht4 := abs_sub_le ((S : ℝ) * f4) ((hPN : ℝ) ^ 4 * pairVal a.2.2.2.2.1 / (SP4_12 : ℝ))
    (divSInt (Nat.mul (Nat.mul (Nat.mul hPN hPN) (Nat.mul hPN hPN)) a.2.2.2.2.1.1)
             (Nat.mul (Nat.mul (Nat.mul hPN hPN) (Nat.mul hPN hPN)) a.2.2.2.2.1.2) SP4_12 : ℝ)
  simp only [Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hd0 hd1 hd2 hd3 hd4 he1 he2 ht0 ht1 ht2 ht3 ht4 ⊢
  linarith

end Trace86.Fmm

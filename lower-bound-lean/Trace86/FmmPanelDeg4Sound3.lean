module

public import Trace86.FmmPanelDeg4Sound2
import Trace86.FmmPoly1IntSound1

@[expose] public section

open Real AuxCore

namespace Trace86.Fmm

private lemma nat_div_err4 {a b : ℕ} (hb : 0 < b) :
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

private lemma hkCVal_add4 (bias : ℕ) (c : HkC) (neg : Bool) (vLg vB : ℕ) :
    hkCVal bias (hkCAdd c neg vLg vB) =
      hkCVal bias c + (if neg then -1 else 1) * ((vLg : ℝ) - (bias : ℝ) * (vB : ℝ)) := by
  cases neg <;> simp [hkCVal, hkCAdd, Nat.add_eq] <;> ring

private lemma pairVal_add4 (p : ℕ × ℕ) (neg : Bool) (v : ℕ) :
    pairVal (pairAdd p neg v) = pairVal p + (if neg then -1 else 1) * (v : ℝ) := by
  cases neg <;> simp [pairVal, pairAdd, Nat.add_eq] <;> ring

private lemma int_abs_sign4 (z : Int) :
    let (neg, v) := match z with | Int.ofNat n => (false, n) | Int.negSucc n => (true, Nat.add n 1)
    v = z.natAbs ∧
    ((z : ℝ) / S = if neg then -((v : ℝ) / S) else (v : ℝ) / S) ∧
    |(z : ℝ) / S| = (v : ℝ) / S := by
  cases z with
  | ofNat n =>
    dsimp only
    simp only [Int.ofNat_eq_natCast, Int.cast_natCast, Int.natAbs_natCast, Bool.false_eq_true, ↓reduceIte]
    exact ⟨trivial, trivial, abs_of_nonneg (by positivity)⟩
  | negSucc n =>
    dsimp only
    simp only [Int.cast_negSucc, ↓reduceIte]
    have heq : -((n + 1 : ℕ) : ℝ) / (S : ℝ) = -(((Nat.add n 1 : ℕ) : ℝ) / (S : ℝ)) := by
      change -((n + 1 : ℕ) : ℝ) / (S : ℝ) = -(((n + 1 : ℕ) : ℝ) / (S : ℝ)); ring
    refine ⟨rfl, heq, ?_⟩
    rw [heq, abs_neg, abs_of_nonneg (by positivity)]

private lemma hdFactStep4_err234
    {w w0 t0 h : ℝ} {wNeg negT : Bool} {wLo dW hPN at0 : ℕ}
    (hh0 : 0 < h) (hhLe : h ≤ 1 / 2) (hdefH : h = (hPN : ℝ) / S)
    (hdefW0 : w0 = (if wNeg then (-1 : ℝ) else 1) * ((wLo : ℝ) / S))
    (hhHalf : 2 * hPN ≤ S) (hatPos : 0 < at0) (ht_gt : h < |t0|)
    (hdwBnd : |w - w0| ≤ (dW : ℝ) / S)
    (htSign : t0 = (if negT then -((at0 : ℝ) / S) else (at0 : ℝ) / S))
    (htAbs : |t0| = (at0 : ℝ) / S) :
    let sgn0 := Bool.xor wNeg negT
    let q2 := Nat.div (Nat.mul S wLo) at0
    let at2 := Nat.mul at0 at0
    let q3 := Nat.div (Nat.mul SP2 wLo) at2
    let q4 := Nat.div (Nat.mul SP3 wLo) (Nat.mul at2 at0)
    |(S : ℝ) * (w * (h ^ 2 / (2 * t0))) -
        (hPN : ℝ) ^ 2 * ((if sgn0 then (-1 : ℝ) else 1) * (q2 : ℝ)) / (SP2_2 : ℝ)| ≤ (dW : ℝ) + 1 / 4 ∧
    |(S : ℝ) * (w * (h ^ 3 / (6 * t0 ^ 2))) -
        (hPN : ℝ) ^ 3 * ((if wNeg then (-1 : ℝ) else 1) * (q3 : ℝ)) / (SP3_6 : ℝ)| ≤ (dW : ℝ) + 1 / 4 ∧
    |(S : ℝ) * (w * (h ^ 4 / (12 * t0 ^ 3))) -
        (hPN : ℝ) ^ 4 * ((if sgn0 then (-1 : ℝ) else 1) * (q4 : ℝ)) / (SP4_12 : ℝ)| ≤ (dW : ℝ) + 1 / 4 := by
  dsimp only
  have hsp := sp5_eqs
  set sw : ℝ := if wNeg then -1 else 1
  set sgn0 := Bool.xor wNeg negT
  set q2 := Nat.div (Nat.mul S wLo) at0
  set at2 := Nat.mul at0 at0
  set q3 := Nat.div (Nat.mul SP2 wLo) at2
  set q4 := Nat.div (Nat.mul SP3 wLo) (Nat.mul at2 at0)
  have hsgn0 : (if sgn0 then (-1 : ℝ) else 1) = sw * (if negT then -1 else 1) := by cases wNeg <;> cases negT <;> simp [sgn0, sw]
  have ht0Eq : t0 = (if negT then (-1 : ℝ) else 1) * ((at0 : ℝ) / S) := by cases negT <;> simpa using htSign
  have hinv_t0 : 1 / t0 = (if negT then (-1 : ℝ) else 1) * ((S : ℝ) / (at0 : ℝ)) := by rw [ht0Eq]; cases negT <;> simp
  have hat2Pos : 0 < at2 := Nat.mul_pos hatPos hatPos
  have hat3Pos : 0 < Nat.mul at2 at0 := Nat.mul_pos hat2Pos hatPos
  have hq2Err := nat_div_err4 (a := Nat.mul S wLo) hatPos
  have hq3Err := nat_div_err4 (a := Nat.mul SP2 wLo) hat2Pos
  have hq4Err := nat_div_err4 (a := Nat.mul SP3 wLo) hat3Pos
  have h2hS : (hPN : ℝ) ≤ (S : ℝ) / 2 := by linarith [show (2 : ℝ) * (hPN : ℝ) ≤ (S : ℝ) by exact_mod_cast hhHalf]
  refine ⟨?_, ?_, ?_⟩
  · have hX2 : (S : ℝ) * (w0 * (h ^ 2 / (2 * t0))) =
        (hPN : ℝ) ^ 2 * ((if sgn0 then (-1 : ℝ) else 1) * (((Nat.mul S wLo : ℕ) : ℝ) / (at0 : ℝ))) / (SP2_2 : ℝ) := by
      rw [hsgn0, hsp.2.2.2.2.1]; simp only [Nat.mul_eq]; push_cast
      rw [show h ^ 2 / (2 * t0) = ((hPN : ℝ) / S) ^ 2 / 2 * (1 / t0) by rw [hdefH]; ring, hinv_t0, hdefW0]
      dsimp [sw]; field_simp [Sr_pos.ne', (show (at0 : ℝ) ≠ 0 by exact_mod_cast hatPos.ne')]
    have hdecomp : (S : ℝ) * (w * (h ^ 2 / (2 * t0))) - (hPN : ℝ) ^ 2 * ((if sgn0 then (-1 : ℝ) else 1) * (q2 : ℝ)) / (SP2_2 : ℝ) =
        (S : ℝ) * ((w - w0) * (h ^ 2 / (2 * t0))) +
        (hPN : ℝ) ^ 2 * (if sgn0 then (-1 : ℝ) else 1) * ((((Nat.mul S wLo : ℕ) : ℝ) / (at0 : ℝ)) - (q2 : ℝ)) / (SP2_2 : ℝ) := by
      rw [show (S : ℝ) * (w * (h ^ 2 / (2 * t0))) = (S : ℝ) * ((w - w0) * (h ^ 2 / (2 * t0))) + (S : ℝ) * (w0 * (h ^ 2 / (2 * t0))) by ring, hX2]; ring
    rw [hdecomp]
    have ha1 : |(S : ℝ) * ((w - w0) * (h ^ 2 / (2 * t0)))| ≤ (dW : ℝ) := by
      rw [abs_mul, abs_mul, abs_of_pos Sr_pos, abs_div, abs_pow, abs_of_pos hh0, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h1 : (S : ℝ) * |w - w0| ≤ (dW : ℝ) := by rw [← le_div_iff₀' Sr_pos]; exact hdwBnd
      have h2 : h ^ 2 / (2 * |t0|) ≤ 1 := by rw [div_le_one (by linarith only [hh0, ht_gt])]; nlinarith only [ht_gt, hh0, hhLe]
      rw [show (S : ℝ) * (|w - w0| * (h ^ 2 / (2 * |t0|))) = ((S : ℝ) * |w - w0|) * (h ^ 2 / (2 * |t0|)) by ring]
      exact (mul_le_mul h1 h2 (div_nonneg (sq_nonneg h) (by linarith only [hh0, ht_gt])) (Nat.cast_nonneg _)).trans (by linarith)
    have ha2 : |(hPN : ℝ) ^ 2 * (if sgn0 then (-1 : ℝ) else 1) * ((((Nat.mul S wLo : ℕ) : ℝ) / (at0 : ℝ)) - (q2 : ℝ)) / (SP2_2 : ℝ)| ≤ 1 / 4 := by
      have hsabs : |(if sgn0 then (-1 : ℝ) else 1)| = 1 := by cases sgn0 <;> simp
      have hdenPos : (0 : ℝ) < (SP2_2 : ℝ) := Nat.cast_pos.mpr hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      rw [abs_div, abs_of_pos hdenPos, abs_mul, abs_mul, hsabs, mul_one, abs_of_nonneg (sq_nonneg _)]
      have hqabs : |((Nat.mul S wLo : ℕ) : ℝ) / (at0 : ℝ) - (q2 : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith only [hq2Err.1], hq2Err.2⟩
      have hfrac : (hPN : ℝ) ^ 2 / (SP2_2 : ℝ) ≤ 1 / 4 := by
        rw [hsp.2.2.2.2.1, div_le_div_iff₀ (mul_pos (by norm_num) (pow_pos Sr_pos 2)) (by norm_num)]
        have hleS : (hPN : ℝ) ≤ (S : ℝ) / 2 := by linarith only [h2hS]
        have h2le : (hPN : ℝ) ^ 2 ≤ ((S : ℝ) / 2) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hleS 2
        nlinarith only [h2le, pow_pos Sr_pos 2]
      have hstep : (hPN : ℝ) ^ 2 * |((Nat.mul S wLo : ℕ) : ℝ) / (at0 : ℝ) - (q2 : ℝ)| / (SP2_2 : ℝ) ≤ (hPN : ℝ) ^ 2 / (SP2_2 : ℝ) := by
        rw [mul_div_right_comm]; exact mul_le_of_le_one_right (div_nonneg (sq_nonneg _) hdenPos.le) hqabs
      linarith only [hstep, hfrac]
    exact (abs_add_le _ _).trans (by linarith only [ha1, ha2])
  · have hX3 : (S : ℝ) * (w0 * (h ^ 3 / (6 * t0 ^ 2))) =
        (hPN : ℝ) ^ 3 * (sw * (((Nat.mul SP2 wLo : ℕ) : ℝ) / (at2 : ℝ))) / (SP3_6 : ℝ) := by
      rw [hsp.2.2.2.2.2.1]; simp only [at2, Nat.mul_eq]; push_cast; rw [hsp.1]
      rw [← sq_abs t0, htAbs, hdefW0, hdefH]; dsimp [sw]
      field_simp [Sr_pos.ne', (show (at0 : ℝ) ≠ 0 by exact_mod_cast hatPos.ne')]
    have hdecomp : (S : ℝ) * (w * (h ^ 3 / (6 * t0 ^ 2))) - (hPN : ℝ) ^ 3 * (sw * (q3 : ℝ)) / (SP3_6 : ℝ) =
        (S : ℝ) * ((w - w0) * (h ^ 3 / (6 * t0 ^ 2))) +
        (hPN : ℝ) ^ 3 * sw * ((((Nat.mul SP2 wLo : ℕ) : ℝ) / (at2 : ℝ)) - (q3 : ℝ)) / (SP3_6 : ℝ) := by
      rw [show (S : ℝ) * (w * (h ^ 3 / (6 * t0 ^ 2))) = (S : ℝ) * ((w - w0) * (h ^ 3 / (6 * t0 ^ 2))) + (S : ℝ) * (w0 * (h ^ 3 / (6 * t0 ^ 2))) by ring, hX3]; ring
    rw [hdecomp]
    have ha1 : |(S : ℝ) * ((w - w0) * (h ^ 3 / (6 * t0 ^ 2)))| ≤ (dW : ℝ) := by
      rw [abs_mul, abs_mul, abs_of_pos Sr_pos, abs_div, abs_pow, abs_of_pos hh0, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 6), abs_of_nonneg (sq_nonneg t0)]
      have h1 : (S : ℝ) * |w - w0| ≤ (dW : ℝ) := by rw [← le_div_iff₀' Sr_pos]; exact hdwBnd
      have h2 : h ^ 3 / (6 * t0 ^ 2) ≤ 1 := by
        have ht2 : h ^ 2 < t0 ^ 2 := by rw [← sq_abs t0]; nlinarith only [ht_gt, hh0]
        rw [div_le_one (by nlinarith only [ht2, hh0])]; nlinarith only [ht2, hh0, hhLe]
      rw [show (S : ℝ) * (|w - w0| * (h ^ 3 / (6 * t0 ^ 2))) = ((S : ℝ) * |w - w0|) * (h ^ 3 / (6 * t0 ^ 2)) by ring]
      exact (mul_le_mul h1 h2 (div_nonneg (pow_nonneg hh0.le 3) (by positivity)) (Nat.cast_nonneg _)).trans (by linarith)
    have ha2 : |(hPN : ℝ) ^ 3 * sw * ((((Nat.mul SP2 wLo : ℕ) : ℝ) / (at2 : ℝ)) - (q3 : ℝ)) / (SP3_6 : ℝ)| ≤ 1 / 4 := by
      have hsabs : |sw| = 1 := by cases wNeg <;> simp [sw]
      have hdenPos : (0 : ℝ) < (SP3_6 : ℝ) := Nat.cast_pos.mpr hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      rw [abs_div, abs_of_pos hdenPos, abs_mul, abs_mul, hsabs, mul_one, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg _) 3)]
      have hqabs : |((Nat.mul SP2 wLo : ℕ) : ℝ) / (at2 : ℝ) - (q3 : ℝ)| ≤ 1 := by dsimp only [q3]; exact abs_le.mpr ⟨by linarith only [hq3Err.1], hq3Err.2⟩
      have hfrac : (hPN : ℝ) ^ 3 / (SP3_6 : ℝ) ≤ 1 / 4 := by
        rw [hsp.2.2.2.2.2.1]
        have hleS : (hPN : ℝ) ≤ (S : ℝ) := by exact_mod_cast (show hPN ≤ S by omega)
        have h3le : (hPN : ℝ) ^ 3 ≤ (S : ℝ) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hleS 3
        rw [div_le_div_iff₀ (mul_pos (by norm_num) (pow_pos Sr_pos 3)) (by norm_num)]; linarith only [h3le, pow_pos Sr_pos 3]
      have hstep : (hPN : ℝ) ^ 3 * |((Nat.mul SP2 wLo : ℕ) : ℝ) / (at2 : ℝ) - (q3 : ℝ)| / (SP3_6 : ℝ) ≤ (hPN : ℝ) ^ 3 / (SP3_6 : ℝ) := by
        rw [mul_div_right_comm]; exact mul_le_of_le_one_right (div_nonneg (pow_nonneg (Nat.cast_nonneg _) 3) hdenPos.le) hqabs
      linarith only [hstep, hfrac]
    exact (abs_add_le _ _).trans (by linarith only [ha1, ha2])
  · have hX4 : (S : ℝ) * (w0 * (h ^ 4 / (12 * t0 ^ 3))) =
        (hPN : ℝ) ^ 4 * ((if sgn0 then (-1 : ℝ) else 1) * (((Nat.mul SP3 wLo : ℕ) : ℝ) / ((Nat.mul at2 at0 : ℕ) : ℝ))) / (SP4_12 : ℝ) := by
      rw [hsgn0, hsp.2.2.2.2.2.2.1]; simp only [at2, Nat.mul_eq]; push_cast; rw [hsp.2.1]
      have ht3 : t0 ^ 3 = (if negT then (-1 : ℝ) else 1) * ((at0 : ℝ) / S) ^ 3 := by
        rw [ht0Eq, mul_pow]; cases negT <;> norm_num
      rw [ht3, hdefW0, hdefH]; dsimp [sw]
      cases wNeg <;> cases negT <;> (simp; field_simp [Sr_pos.ne', (show (at0 : ℝ) ≠ 0 by exact_mod_cast hatPos.ne')])
    have hdecomp : (S : ℝ) * (w * (h ^ 4 / (12 * t0 ^ 3))) - (hPN : ℝ) ^ 4 * ((if sgn0 then (-1 : ℝ) else 1) * (q4 : ℝ)) / (SP4_12 : ℝ) =
        (S : ℝ) * ((w - w0) * (h ^ 4 / (12 * t0 ^ 3))) +
        (hPN : ℝ) ^ 4 * (if sgn0 then (-1 : ℝ) else 1) * ((((Nat.mul SP3 wLo : ℕ) : ℝ) / ((Nat.mul at2 at0 : ℕ) : ℝ)) - (q4 : ℝ)) / (SP4_12 : ℝ) := by
      rw [show (S : ℝ) * (w * (h ^ 4 / (12 * t0 ^ 3))) = (S : ℝ) * ((w - w0) * (h ^ 4 / (12 * t0 ^ 3))) + (S : ℝ) * (w0 * (h ^ 4 / (12 * t0 ^ 3))) by ring, hX4]; ring
    rw [hdecomp]
    have ha1 : |(S : ℝ) * ((w - w0) * (h ^ 4 / (12 * t0 ^ 3)))| ≤ (dW : ℝ) := by
      rw [abs_mul, abs_mul, abs_of_pos Sr_pos, abs_div, abs_pow, abs_of_pos hh0, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 12), abs_pow]
      have h1 : (S : ℝ) * |w - w0| ≤ (dW : ℝ) := by rw [← le_div_iff₀' Sr_pos]; exact hdwBnd
      have h2 : h ^ 4 / (12 * |t0| ^ 3) ≤ 1 := by
        have ht0Pos : 0 < |t0| := lt_trans hh0 ht_gt
        have ht3 : h ^ 3 < |t0| ^ 3 := pow_lt_pow_left₀ ht_gt hh0.le (by norm_num)
        have h3pos : 0 < 12 * |t0| ^ 3 := by positivity
        rw [div_le_one h3pos]
        have : h ^ 4 = h * h ^ 3 := by ring
        have h03 : 0 ≤ h ^ 3 := pow_nonneg hh0.le 3
        nlinarith only [ht3, hh0, hhLe, this, h03]
      rw [show (S : ℝ) * (|w - w0| * (h ^ 4 / (12 * |t0| ^ 3))) = ((S : ℝ) * |w - w0|) * (h ^ 4 / (12 * |t0| ^ 3)) by ring]
      exact (mul_le_mul h1 h2 (by positivity) (Nat.cast_nonneg _)).trans (by linarith)
    have ha2 : |(hPN : ℝ) ^ 4 * (if sgn0 then (-1 : ℝ) else 1) * ((((Nat.mul SP3 wLo : ℕ) : ℝ) / ((Nat.mul at2 at0 : ℕ) : ℝ)) - (q4 : ℝ)) / (SP4_12 : ℝ)| ≤ 1 / 4 := by
      have hsabs : |(if sgn0 then (-1 : ℝ) else 1)| = 1 := by cases sgn0 <;> simp
      have hdenPos : (0 : ℝ) < (SP4_12 : ℝ) := Nat.cast_pos.mpr hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      rw [abs_div, abs_of_pos hdenPos, abs_mul, abs_mul, hsabs, mul_one, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg _) 4)]
      have hqabs : |((Nat.mul SP3 wLo : ℕ) : ℝ) / ((Nat.mul at2 at0 : ℕ) : ℝ) - (q4 : ℝ)| ≤ 1 := by dsimp only [q4]; exact abs_le.mpr ⟨by linarith only [hq4Err.1], hq4Err.2⟩
      have hfrac : (hPN : ℝ) ^ 4 / (SP4_12 : ℝ) ≤ 1 / 4 := by
        rw [hsp.2.2.2.2.2.2.1]; have hleS : (hPN : ℝ) ≤ (S : ℝ) := by exact_mod_cast (show hPN ≤ S by omega)
        have h4le : (hPN : ℝ) ^ 4 ≤ (S : ℝ) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hleS 4
        rw [div_le_div_iff₀ (mul_pos (by norm_num) (pow_pos Sr_pos 4)) (by norm_num)]; linarith only [h4le, pow_pos Sr_pos 4]
      have hstep : (hPN : ℝ) ^ 4 * |((Nat.mul SP3 wLo : ℕ) : ℝ) / ((Nat.mul at2 at0 : ℕ) : ℝ) - (q4 : ℝ)| / (SP4_12 : ℝ) ≤ (hPN : ℝ) ^ 4 / (SP4_12 : ℝ) := by
        rw [mul_div_right_comm]; exact mul_le_of_le_one_right (div_nonneg (pow_nonneg (Nat.cast_nonneg _) 4) hdenPos.le) hqabs
      linarith only [hstep, hfrac]
    exact (abs_add_le _ _).trans (by linarith only [ha1, ha2])

theorem hdFactStep4_sound {fAcc : ℝ → ℝ} {acc : HdAcc4} {w : ℝ} {wNeg : Bool} {wLo wHi : ℕ}
    {eS mP : Int} {hPN : ℕ}
    (hacc : HdAcc4Valid fAcc ((mP : ℝ) / S) hPN acc)
    (hw : InSNat w (wNeg, wLo, wHi))
    (hhPN : 0 < hPN) (hhHalf : 2 * hPN ≤ S)
    (hsep : hPN < (eS - mP).natAbs) (hbnd : (eS - mP).natAbs ≤ 16 * S) :
    HdAcc4Valid (fun x => fAcc x + w * Trace86.Hd ((eS : ℝ) / S - x)) ((mP : ℝ) / S) hPN
      (hdFactStep4 acc wNeg wLo wHi eS mP hPN) := by
  obtain ⟨fE, fM, hfeq, hE, hM⟩ := hacc
  set t0 : ℝ := ((eS - mP : Int) : ℝ) / S
  set h : ℝ := (hPN : ℝ) / S
  have hh0 : 0 < h := div_pos (by exact_mod_cast hhPN) Sr_pos
  have hhLe : h ≤ 1 / 2 := by dsimp [h]; rw [div_le_iff₀ Sr_pos]; linarith [show (2 : ℝ) * (hPN : ℝ) ≤ (S : ℝ) by exact_mod_cast hhHalf]
  have hsub_eq : ∀ u : ℝ, (eS : ℝ) / S - ((mP : ℝ) / S + h * u) = t0 - h * u := fun u => by dsimp [t0, h]; push_cast; ring
  have hsp := sp5_eqs
  obtain ⟨hwLe, hdwBnd, hwAbs, hw0Abs⟩ := sNat_decomp4 hw
  set sw : ℝ := if wNeg then -1 else 1
  set w0 : ℝ := sw * ((wLo : ℝ) / S)
  set dW : ℕ := Nat.sub wHi wLo
  have hcore : ∀ (negT : Bool) (at0 : ℕ),
      at0 = (eS - mP).natAbs →
      t0 = (if negT then -((at0 : ℝ) / S) else (at0 : ℝ) / S) →
      |t0| = (at0 : ℝ) / S →
      let lg := logDivBiased at0 S
      let dLg := Nat.sub lg.2 lg.1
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
      HdMainValid4 (fun x => fM x + w * Trace86.Hd ((eS : ℝ) / S - x)) ((mP : ℝ) / S) hPN c0 c1 c2 c3 c4 er' := by
    intro negT at0 hatEq htSign htAbs; dsimp only
    have hatPos : 0 < at0 := by omega
    have hsepN : hPN < at0 := by omega
    have hatLe : at0 ≤ 16 * S := by omega
    have ht_gt : h < |t0| := by rw [htAbs]; exact div_lt_div_of_pos_right (by exact_mod_cast hsepN) Sr_pos
    have hat16 : |t0| ≤ 16 := by rw [htAbs, div_le_iff₀ Sr_pos]; exact_mod_cast hatLe
    obtain ⟨_, hLog128, _, hLog1_129, _, heL, heL1, _, _⟩ := log_abs_bounds4 hatPos hatLe
    rw [← htAbs] at hLog128 hLog1_129 heL heL1
    set lg := logDivBiased at0 S
    set dLg := Nat.sub lg.2 lg.1
    set wt0 := Nat.mul wLo at0
    set sgn0 := Bool.xor wNeg negT
    set q2 := Nat.div (Nat.mul S wLo) at0
    set at2 := Nat.mul at0 at0
    set q3 := Nat.div (Nat.mul SP2 wLo) at2
    set q4 := Nat.div (Nat.mul SP3 wLo) (Nat.mul at2 at0)
    set denom := Nat.sub at0 hPN
    set d2 := Nat.mul denom denom
    set qT := Nat.div (Nat.mul SP4 wHi) (Nat.mul d2 d2)
    have hsgn0 : (if sgn0 then (-1 : ℝ) else 1) = sw * (if negT then -1 else 1) := by cases wNeg <;> cases negT <;> simp [sgn0, sw]
    have hsgn1 : (if Bool.xor wNeg true then (-1 : ℝ) else 1) = -sw := by cases wNeg <;> simp [sw]
    have hwt0R : (wt0 : ℝ) = (wLo : ℝ) * (at0 : ℝ) := by change ((wLo * at0 : ℕ) : ℝ) = _; push_cast; rfl
    have ht0Eq : t0 = (if negT then (-1 : ℝ) else 1) * ((at0 : ℝ) / S) := by cases negT <;> simpa using htSign
    have hX0 : (if sgn0 then (-1 : ℝ) else 1) * (((Nat.mul wt0 lg.1 : ℕ) : ℝ) - (BIAS_1 : ℝ) * (wt0 : ℝ)) / (SP2 : ℝ) =
        (S : ℝ) * (w0 * t0 * (((lg.1 : ℝ) - (BIAS_1 : ℝ)) / S)) := by
      rw [hsgn0, ht0Eq, hsp.1]; simp only [Nat.mul_eq]; push_cast; dsimp [w0]; rw [hwt0R]; field_simp [Sr_pos.ne']
    have hX1 : (hPN : ℝ) * ((if Bool.xor wNeg true then (-1 : ℝ) else 1) * (((Nat.mul wLo lg.1 : ℕ) : ℝ) - (LOG_BIAS : ℝ) * (wLo : ℝ))) / (SP2 : ℝ) =
        (S : ℝ) * (-(w0 * h) * (((lg.1 : ℝ) - (LOG_BIAS : ℝ)) / S)) := by
      rw [hsgn1, hsp.1]; simp only [Nat.mul_eq]; push_cast; dsimp [w0, h]; field_simp [Sr_pos.ne']
    have hd2Pos : 0 < d2 := Nat.mul_pos (by change 0 < at0 - hPN; omega) (by change 0 < at0 - hPN; omega)
    have hd4Pos : 0 < Nat.mul d2 d2 := Nat.mul_pos hd2Pos hd2Pos
    have hqTErr := nat_div_err4 (a := Nat.mul SP4 wHi) hd4Pos
    have h234 := hdFactStep4_err234 hh0 hhLe rfl rfl hhHalf hatPos ht_gt hdwBnd htSign htAbs
    have herr2 : |(S : ℝ) * (w * (h ^ 2 / (2 * t0))) -
        (hPN : ℝ) ^ 2 * ((if sgn0 then (-1 : ℝ) else 1) * (q2 : ℝ)) / (SP2_2 : ℝ)| ≤ (dW : ℝ) + 1 / 4 := h234.1
    have herr3 : |(S : ℝ) * (w * (h ^ 3 / (6 * t0 ^ 2))) -
        (hPN : ℝ) ^ 3 * ((if wNeg then (-1 : ℝ) else 1) * (q3 : ℝ)) / (SP3_6 : ℝ)| ≤ (dW : ℝ) + 1 / 4 := h234.2.1
    have herr4 : |(S : ℝ) * (w * (h ^ 4 / (12 * t0 ^ 3))) -
        (hPN : ℝ) ^ 4 * ((if sgn0 then (-1 : ℝ) else 1) * (q4 : ℝ)) / (SP4_12 : ℝ)| ≤ (dW : ℝ) + 1 / 4 := h234.2.2
    intro u hu
    obtain ⟨m0, m1, m2, m3, m4, hMeq, hMerr⟩ := hM u hu
    have htay := Hd_deg4_taylor_bound hh0.le ht_gt hu
    set err : ℝ := Trace86.Hd (t0 - h * u) -
      (Trace86.Hd t0 - h * Real.log |t0| * u + h ^ 2 / (2 * t0) * u ^ 2 +
       h ^ 3 / (6 * t0 ^ 2) * u ^ 3 + h ^ 4 / (12 * t0 ^ 3) * u ^ 4)
    refine ⟨m0 + w * t0 * (Real.log |t0| - 1) + w * err,
            m1 + -(w * h) * Real.log |t0|,
            m2 + w * (h ^ 2 / (2 * t0)),
            m3 + w * (h ^ 3 / (6 * t0 ^ 2)),
            m4 + w * (h ^ 4 / (12 * t0 ^ 3)), ?_, ?_⟩
    · dsimp only; rw [hMeq, hsub_eq u]; dsimp [err]; unfold Trace86.Hd; rw [Real.log_abs]; ring
    · have herr0 : |(S : ℝ) * (w * t0 * (Real.log |t0| - 1) + w * err) -
          (if sgn0 then (-1 : ℝ) else 1) * (((Nat.mul wt0 lg.1 : ℕ) : ℝ) - (BIAS_1 : ℝ) * (wt0 : ℝ)) / (SP2 : ℝ)| ≤
          2064 * (dW : ℝ) + (wt0 : ℝ) * (dLg : ℝ) / (SP2 : ℝ) + (hPN : ℝ) ^ 5 * ((qT : ℝ) + 1) / (SP5_20 : ℝ) := by
        rw [hX0]
        have hdecomp : (S : ℝ) * (w * t0 * (Real.log |t0| - 1) + w * err) -
            (S : ℝ) * (w0 * t0 * (((lg.1 : ℝ) - (BIAS_1 : ℝ)) / S)) =
            (S : ℝ) * ((w - w0) * t0 * (Real.log |t0| - 1)) +
            (S : ℝ) * (w0 * t0 * ((Real.log |t0| - 1) - ((lg.1 : ℝ) - (BIAS_1 : ℝ)) / S)) +
            (S : ℝ) * (w * err) := by ring
        rw [hdecomp]
        have ha1 : |(S : ℝ) * ((w - w0) * t0 * (Real.log |t0| - 1))| ≤ 2064 * (dW : ℝ) := by
          simp only [abs_mul, abs_of_pos Sr_pos]
          have h1 : (S : ℝ) * |w - w0| ≤ (dW : ℝ) := by rw [← le_div_iff₀' Sr_pos]; exact hdwBnd
          have h2 : |t0| * |Real.log |t0| - 1| ≤ 16 * 129 := mul_le_mul hat16 hLog1_129 (abs_nonneg _) (by norm_num)
          rw [show (S : ℝ) * (|w - w0| * |t0| * |Real.log |t0| - 1|) = ((S : ℝ) * |w - w0|) * (|t0| * |Real.log |t0| - 1|) by ring]
          exact (mul_le_mul h1 h2 (by positivity) (Nat.cast_nonneg _)).trans (by linarith)
        have ha2 : |(S : ℝ) * (w0 * t0 * ((Real.log |t0| - 1) - ((lg.1 : ℝ) - (BIAS_1 : ℝ)) / S))| ≤
            (wt0 : ℝ) * (dLg : ℝ) / (SP2 : ℝ) := by
          simp only [abs_mul, abs_of_pos Sr_pos, hw0Abs, ← mul_assoc]
          have hEq : (S : ℝ) * ((wLo : ℝ) / S) * |t0| * ((dLg : ℝ) / S) = (wt0 : ℝ) * (dLg : ℝ) / (SP2 : ℝ) := by
            rw [htAbs, hsp.1, hwt0R]; field_simp [Sr_pos.ne']
          rw [← hEq]; exact mul_le_mul_of_nonneg_left heL1 (by positivity)
        have ha3 : |(S : ℝ) * (w * err)| ≤ (hPN : ℝ) ^ 5 * ((qT : ℝ) + 1) / (SP5_20 : ℝ) := by
          simp only [abs_mul, abs_of_pos Sr_pos, ← mul_assoc]
          have hsubC : (denom : ℝ) = (at0 : ℝ) - (hPN : ℝ) := by change ((at0 - hPN : ℕ) : ℝ) = _; exact Nat.cast_sub hsepN.le
          have hd4R : ((Nat.mul d2 d2 : ℕ) : ℝ) = (denom : ℝ) ^ 4 := by
            change ((denom * denom * (denom * denom) : ℕ) : ℝ) = _; push_cast; ring
          have hden_pos : (0 : ℝ) < (denom : ℝ) := by exact_mod_cast (show 0 < denom by change 0 < at0 - hPN; omega)
          have hEq : (S : ℝ) * ((wHi : ℝ) / S) * (h ^ 5 / (20 * (|t0| - h) ^ 4)) =
              (hPN : ℝ) ^ 5 * (((Nat.mul SP4 wHi : ℕ) : ℝ) / ((Nat.mul d2 d2 : ℕ) : ℝ)) / (SP5_20 : ℝ) := by
            rw [hsp.2.2.2.2.2.2.2.2.1, hd4R, htAbs]; dsimp [h]
            rw [show (at0 : ℝ) / S - (hPN : ℝ) / S = (denom : ℝ) / S by rw [hsubC]; ring]
            change _ = (hPN : ℝ) ^ 5 * (((SP4 * wHi : ℕ) : ℝ) / (denom : ℝ) ^ 4) / (20 * (S : ℝ) ^ 5)
            push_cast; rw [hsp.2.2.1]
            field_simp [Sr_pos.ne', hden_pos.ne']
          have h1 : (S : ℝ) * |w| * |err| ≤ (S : ℝ) * ((wHi : ℝ) / S) * (h ^ 5 / (20 * (|t0| - h) ^ 4)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hwAbs Sr_pos.le) htay (abs_nonneg _) (by positivity)
          rw [hEq] at h1
          have h2 : (hPN : ℝ) ^ 5 * (((Nat.mul SP4 wHi : ℕ) : ℝ) / ((Nat.mul d2 d2 : ℕ) : ℝ)) / (SP5_20 : ℝ) ≤
              (hPN : ℝ) ^ 5 * ((qT : ℝ) + 1) / (SP5_20 : ℝ) := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_left (by linarith [hqTErr.2]) (by positivity)
          linarith
        have ht1 := abs_add_le ((S : ℝ) * ((w - w0) * t0 * (Real.log |t0| - 1)) +
          (S : ℝ) * (w0 * t0 * ((Real.log |t0| - 1) - ((lg.1 : ℝ) - (BIAS_1 : ℝ)) / S))) ((S : ℝ) * (w * err))
        have ht2 := abs_add_le ((S : ℝ) * ((w - w0) * t0 * (Real.log |t0| - 1)))
          ((S : ℝ) * (w0 * t0 * ((Real.log |t0| - 1) - ((lg.1 : ℝ) - (BIAS_1 : ℝ)) / S)))
        linarith
      have herr1 : |(S : ℝ) * (-(w * h) * Real.log |t0|) -
          (hPN : ℝ) * ((if Bool.xor wNeg true then (-1 : ℝ) else 1) * (((Nat.mul wLo lg.1 : ℕ) : ℝ) - (LOG_BIAS : ℝ) * (wLo : ℝ))) / (SP2 : ℝ)| ≤
          64 * (dW : ℝ) + (wt0 : ℝ) * (dLg : ℝ) / (SP2 : ℝ) := by
        rw [hX1]
        have hdecomp : (S : ℝ) * (-(w * h) * Real.log |t0|) - (S : ℝ) * (-(w0 * h) * (((lg.1 : ℝ) - (LOG_BIAS : ℝ)) / S)) =
            -(S : ℝ) * ((w - w0) * h * Real.log |t0|) - (S : ℝ) * (w0 * h * (Real.log |t0| - ((lg.1 : ℝ) - (LOG_BIAS : ℝ)) / S)) := by ring
        rw [hdecomp, sub_eq_add_neg]
        have ha1 : |-(S : ℝ) * ((w - w0) * h * Real.log |t0|)| ≤ 64 * (dW : ℝ) := by
          simp only [abs_mul, abs_neg, abs_of_pos Sr_pos, abs_of_pos hh0]
          have h1 : (S : ℝ) * |w - w0| ≤ (dW : ℝ) := by rw [← le_div_iff₀' Sr_pos]; exact hdwBnd
          have h2 : h * abs (Real.log |t0|) ≤ (1 / 2 : ℝ) * 128 := mul_le_mul hhLe hLog128 (abs_nonneg _) (by norm_num)
          rw [show (S : ℝ) * (|w - w0| * h * abs (Real.log |t0|)) = ((S : ℝ) * |w - w0|) * (h * abs (Real.log |t0|)) by ring]
          exact (mul_le_mul h1 h2 (by positivity) (Nat.cast_nonneg _)).trans (by linarith)
        have ha2 : |-((S : ℝ) * (w0 * h * (Real.log |t0| - ((lg.1 : ℝ) - (LOG_BIAS : ℝ)) / S)))| ≤
            (wt0 : ℝ) * (dLg : ℝ) / (SP2 : ℝ) := by
          simp only [abs_neg, abs_mul, abs_of_pos Sr_pos, hw0Abs, abs_of_pos hh0, ← mul_assoc]
          have h1 : (S : ℝ) * ((wLo : ℝ) / S) * h * |Real.log |t0| - ((lg.1 : ℝ) - (LOG_BIAS : ℝ)) / S| ≤
              (S : ℝ) * ((wLo : ℝ) / S) * h * ((dLg : ℝ) / S) := mul_le_mul_of_nonneg_left heL (by positivity)
          have h2 : (S : ℝ) * ((wLo : ℝ) / S) * h * ((dLg : ℝ) / S) = (wLo : ℝ) * (hPN : ℝ) * (dLg : ℝ) / (SP2 : ℝ) := by
            rw [hsp.1]; dsimp [h]; field_simp [Sr_pos.ne']
          have h3 : (wLo : ℝ) * (hPN : ℝ) ≤ (wt0 : ℝ) := by
            rw [hwt0R]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast hsepN.le) (Nat.cast_nonneg _)
          rw [h2] at h1
          exact h1.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg _)) (by positivity))
        exact (abs_add_le _ _).trans (by linarith)
      rw [hkCVal_add4, hkCVal_add4, pairVal_add4, pairVal_add4, pairVal_add4]
      have htri0 : |(S : ℝ) * (m0 + w * t0 * (Real.log |t0| - 1) + w * err) -
          (hkCVal BIAS_1 acc.1 + (if sgn0 then -1 else 1) * (((Nat.mul wt0 lg.1 : ℕ) : ℝ) - (BIAS_1 : ℝ) * (wt0 : ℝ))) / (SP2 : ℝ)| ≤
          |(S : ℝ) * m0 - hkCVal BIAS_1 acc.1 / (SP2 : ℝ)| +
          |(S : ℝ) * (w * t0 * (Real.log |t0| - 1) + w * err) - (if sgn0 then -1 else 1) * (((Nat.mul wt0 lg.1 : ℕ) : ℝ) - (BIAS_1 : ℝ) * (wt0 : ℝ)) / (SP2 : ℝ)| := by
        rw [show (S : ℝ) * (m0 + w * t0 * (Real.log |t0| - 1) + w * err) -
            (hkCVal BIAS_1 acc.1 + (if sgn0 then -1 else 1) * (((Nat.mul wt0 lg.1 : ℕ) : ℝ) - (BIAS_1 : ℝ) * (wt0 : ℝ))) / (SP2 : ℝ) =
            ((S : ℝ) * m0 - hkCVal BIAS_1 acc.1 / (SP2 : ℝ)) +
            ((S : ℝ) * (w * t0 * (Real.log |t0| - 1) + w * err) -
             (if sgn0 then -1 else 1) * (((Nat.mul wt0 lg.1 : ℕ) : ℝ) - (BIAS_1 : ℝ) * (wt0 : ℝ)) / (SP2 : ℝ)) by ring]
        exact abs_add_le _ _
      have htri1 : |(S : ℝ) * (m1 + -(w * h) * Real.log |t0|) -
          (hPN : ℝ) * (hkCVal LOG_BIAS acc.2.1 + (if Bool.xor wNeg true then -1 else 1) * (((Nat.mul wLo lg.1 : ℕ) : ℝ) - (LOG_BIAS : ℝ) * (wLo : ℝ))) / (SP2 : ℝ)| ≤
          |(S : ℝ) * m1 - (hPN : ℝ) * hkCVal LOG_BIAS acc.2.1 / (SP2 : ℝ)| +
          |(S : ℝ) * (-(w * h) * Real.log |t0|) -
           (hPN : ℝ) * ((if Bool.xor wNeg true then -1 else 1) * (((Nat.mul wLo lg.1 : ℕ) : ℝ) - (LOG_BIAS : ℝ) * (wLo : ℝ))) / (SP2 : ℝ)| := by
        rw [show (S : ℝ) * (m1 + -(w * h) * Real.log |t0|) -
            (hPN : ℝ) * (hkCVal LOG_BIAS acc.2.1 + (if Bool.xor wNeg true then -1 else 1) * (((Nat.mul wLo lg.1 : ℕ) : ℝ) - (LOG_BIAS : ℝ) * (wLo : ℝ))) / (SP2 : ℝ) =
            ((S : ℝ) * m1 - (hPN : ℝ) * hkCVal LOG_BIAS acc.2.1 / (SP2 : ℝ)) +
            ((S : ℝ) * (-(w * h) * Real.log |t0|) -
             (hPN : ℝ) * ((if Bool.xor wNeg true then -1 else 1) * (((Nat.mul wLo lg.1 : ℕ) : ℝ) - (LOG_BIAS : ℝ) * (wLo : ℝ))) / (SP2 : ℝ)) by ring]
        exact abs_add_le _ _
      have htri2 : |(S : ℝ) * (m2 + w * (h ^ 2 / (2 * t0))) -
          (hPN : ℝ) ^ 2 * (pairVal acc.2.2.1 + (if sgn0 then -1 else 1) * (q2 : ℝ)) / (SP2_2 : ℝ)| ≤
          |(S : ℝ) * m2 - (hPN : ℝ) ^ 2 * pairVal acc.2.2.1 / (SP2_2 : ℝ)| +
          |(S : ℝ) * (w * (h ^ 2 / (2 * t0))) - (hPN : ℝ) ^ 2 * ((if sgn0 then -1 else 1) * (q2 : ℝ)) / (SP2_2 : ℝ)| := by
        rw [show (S : ℝ) * (m2 + w * (h ^ 2 / (2 * t0))) -
            (hPN : ℝ) ^ 2 * (pairVal acc.2.2.1 + (if sgn0 then -1 else 1) * (q2 : ℝ)) / (SP2_2 : ℝ) =
            ((S : ℝ) * m2 - (hPN : ℝ) ^ 2 * pairVal acc.2.2.1 / (SP2_2 : ℝ)) +
            ((S : ℝ) * (w * (h ^ 2 / (2 * t0))) - (hPN : ℝ) ^ 2 * ((if sgn0 then -1 else 1) * (q2 : ℝ)) / (SP2_2 : ℝ)) by ring]
        exact abs_add_le _ _
      have htri3 : |(S : ℝ) * (m3 + w * (h ^ 3 / (6 * t0 ^ 2))) -
          (hPN : ℝ) ^ 3 * (pairVal acc.2.2.2.1 + (if wNeg then -1 else 1) * (q3 : ℝ)) / (SP3_6 : ℝ)| ≤
          |(S : ℝ) * m3 - (hPN : ℝ) ^ 3 * pairVal acc.2.2.2.1 / (SP3_6 : ℝ)| +
          |(S : ℝ) * (w * (h ^ 3 / (6 * t0 ^ 2))) - (hPN : ℝ) ^ 3 * ((if wNeg then -1 else 1) * (q3 : ℝ)) / (SP3_6 : ℝ)| := by
        rw [show (S : ℝ) * (m3 + w * (h ^ 3 / (6 * t0 ^ 2))) -
            (hPN : ℝ) ^ 3 * (pairVal acc.2.2.2.1 + (if wNeg then -1 else 1) * (q3 : ℝ)) / (SP3_6 : ℝ) =
            ((S : ℝ) * m3 - (hPN : ℝ) ^ 3 * pairVal acc.2.2.2.1 / (SP3_6 : ℝ)) +
            ((S : ℝ) * (w * (h ^ 3 / (6 * t0 ^ 2))) - (hPN : ℝ) ^ 3 * ((if wNeg then -1 else 1) * (q3 : ℝ)) / (SP3_6 : ℝ)) by ring]
        exact abs_add_le _ _
      have htri4 : |(S : ℝ) * (m4 + w * (h ^ 4 / (12 * t0 ^ 3))) -
          (hPN : ℝ) ^ 4 * (pairVal acc.2.2.2.2.1 + (if sgn0 then -1 else 1) * (q4 : ℝ)) / (SP4_12 : ℝ)| ≤
          |(S : ℝ) * m4 - (hPN : ℝ) ^ 4 * pairVal acc.2.2.2.2.1 / (SP4_12 : ℝ)| +
          |(S : ℝ) * (w * (h ^ 4 / (12 * t0 ^ 3))) - (hPN : ℝ) ^ 4 * ((if sgn0 then -1 else 1) * (q4 : ℝ)) / (SP4_12 : ℝ)| := by
        rw [show (S : ℝ) * (m4 + w * (h ^ 4 / (12 * t0 ^ 3))) -
            (hPN : ℝ) ^ 4 * (pairVal acc.2.2.2.2.1 + (if sgn0 then -1 else 1) * (q4 : ℝ)) / (SP4_12 : ℝ) =
            ((S : ℝ) * m4 - (hPN : ℝ) ^ 4 * pairVal acc.2.2.2.2.1 / (SP4_12 : ℝ)) +
            ((S : ℝ) * (w * (h ^ 4 / (12 * t0 ^ 3))) - (hPN : ℝ) ^ 4 * ((if sgn0 then -1 else 1) * (q4 : ℝ)) / (SP4_12 : ℝ)) by ring]
        exact abs_add_le _ _
      simp only [Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_one] at hMerr herr0 herr1 herr2 herr3 herr4 htri0 htri1 htri2 htri3 htri4 ⊢
      have hrhs :
          2 * ((acc.2.2.2.2.2.1.1 : ℝ) + (wt0 : ℝ) * (dLg : ℝ)) / (SP2 : ℝ) +
          (hPN : ℝ) ^ 5 * (((acc.2.2.2.2.2.1.2.1 : ℝ) + (qT : ℝ)) + ((acc.2.2.2.2.2.1.2.2.2 : ℝ) + 1)) / (SP5_20 : ℝ) +
          2131 * ((acc.2.2.2.2.2.1.2.2.1 : ℝ) + (dW : ℝ)) + ((acc.2.2.2.2.2.1.2.2.2 : ℝ) + 1) =
          (2 * (acc.2.2.2.2.2.1.1 : ℝ) / (SP2 : ℝ) +
           (hPN : ℝ) ^ 5 * ((acc.2.2.2.2.2.1.2.1 : ℝ) + (acc.2.2.2.2.2.1.2.2.2 : ℝ)) / (SP5_20 : ℝ) +
           2131 * (acc.2.2.2.2.2.1.2.2.1 : ℝ) + (acc.2.2.2.2.2.1.2.2.2 : ℝ)) +
          2 * ((wt0 : ℝ) * (dLg : ℝ) / (SP2 : ℝ)) +
          (hPN : ℝ) ^ 5 * ((qT : ℝ) + 1) / (SP5_20 : ℝ) +
          2131 * (dW : ℝ) + 1 := by ring
      rw [hrhs]
      linarith only [hMerr, herr0, herr1, herr2, herr3, herr4, htri0, htri1, htri2, htri3, htri4]
  obtain ⟨hatEq, htSign, htAbs⟩ := int_abs_sign4 (eS - mP)
  delta hdFactStep4; dsimp only
  cases hsub : Int.sub eS mP with
  | ofNat v =>
    have hsub' : eS - mP = (v : ℤ) := hsub
    rw [hsub'] at htSign htAbs; dsimp only at htSign htAbs ⊢
    exact ⟨fE, fun x => fM x + w * Trace86.Hd ((eS : ℝ) / S - x), fun x => by dsimp only; rw [hfeq x]; ring, hE,
      hcore false v (by rw [hsub']; exact (Int.natAbs_natCast v).symm) (by dsimp [t0]; rw [hsub']; simp) (by dsimp [t0]; rw [hsub']; exact htAbs)⟩
  | negSucc v =>
    have hsub' : eS - mP = Int.negSucc v := hsub
    rw [hsub'] at htSign htAbs; dsimp only at htSign htAbs ⊢
    exact ⟨fE, fun x => fM x + w * Trace86.Hd ((eS : ℝ) / S - x), fun x => by dsimp only; rw [hfeq x]; ring, hE,
      hcore true (Nat.add v 1) (by rw [hsub']; rfl) (by dsimp [t0]; rw [hsub']; exact htSign) (by dsimp [t0]; rw [hsub']; exact htAbs)⟩

theorem hdFactStep4Iv_sound {fAcc : ℝ → ℝ} {acc : HdAcc4} {w : ℝ} {wIv : Iv}
    {eS mP : Int} {hPN hSq h3 h4 : ℕ}
    (hacc : HdAcc4Valid fAcc ((mP : ℝ) / S) hPN acc)
    (hw : InIv w wIv)
    (hhPN : 0 < hPN) (hhHalf : 2 * hPN ≤ S)
    (hhSq : hSq = Nat.mul hPN hPN) (hh3 : h3 = Nat.mul hSq hPN) (hh4 : h4 = Nat.mul hSq hSq)
    (hsep : hPN < (eS - mP).natAbs) (hbnd : (eS - mP).natAbs ≤ 16 * S) :
    HdAcc4Valid (fun x => fAcc x + w * Trace86.Hd ((eS : ℝ) / S - x)) ((mP : ℝ) / S) hPN
      (hdFactStep4Iv acc wIv eS mP hPN hSq h3 h4) := by
  have hbnd2 : (eS - mP).natAbs < S * 2 ^ 128 := by
    have h16 : 16 < 2 ^ 128 := by decide
    exact lt_of_le_of_lt hbnd (by rw [mul_comm S]; exact Nat.mul_lt_mul_of_pos_right h16 S_pos)
  rcases wIv with ⟨w1, w2⟩
  unfold hdFactStep4Iv; dsimp only
  cases w1 with
  | ofNat a =>
    cases w2 with
    | ofNat b => exact hdFactStep4_sound hacc hw hhPN hhHalf hsep hbnd
    | negSucc b =>
      obtain ⟨fE, fM, hfeq, hE, hM⟩ := hacc
      exact ⟨fun x => fE x + w * Trace86.Hd ((eS : ℝ) / S - x), fM, fun x => by dsimp only; rw [hfeq x]; ring,
        Poly4LowerOn_addPoly3 hE (Poly3Encl_mulIv hw (hdDeg3FastCore_sound hhPN hhSq hh3 hh4 hsep hbnd2)).toLowerOn, hM⟩
  | negSucc a =>
    cases w2 with
    | ofNat b =>
      obtain ⟨fE, fM, hfeq, hE, hM⟩ := hacc
      exact ⟨fun x => fE x + w * Trace86.Hd ((eS : ℝ) / S - x), fM, fun x => by dsimp only; rw [hfeq x]; ring,
        Poly4LowerOn_addPoly3 hE (Poly3Encl_mulIv hw (hdDeg3FastCore_sound hhPN hhSq hh3 hh4 hsep hbnd2)).toLowerOn, hM⟩
    | negSucc b =>
      have hwS : InSNat w (true, Nat.add b 1, Nat.add a 1) := by
        rcases hw with ⟨h1, h2⟩
        simp only [InSNat, Int.cast_negSucc] at h1 h2 ⊢
        exact ⟨by change -((a + 1 : ℕ) : ℝ) ≤ _; push_cast at h1 ⊢; linarith,
               by change _ ≤ -((b + 1 : ℕ) : ℝ); push_cast at h2 ⊢; linarith⟩
      exact hdFactStep4_sound hacc hwS hhPN hhHalf hsep hbnd

end Trace86.Fmm

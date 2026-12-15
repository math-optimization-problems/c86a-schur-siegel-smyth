module

public import Trace86.FmmPanelDeg4Sound3
public import Trace86.FmmPoly1IntSound3
public import Trace86.FmmPanelStep2L2LSound

@[expose] public section

open Real AuxCore

namespace Trace86.Fmm

private lemma nat_div_err4' {a b : ℕ} (hb : 0 < b) :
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

private lemma nat_div_ceil_S {a : ℕ} :
    ((Nat.div a S : ℕ) : ℝ) / (S : ℝ) ≤ (a : ℝ) / (S : ℝ) ^ 2 ∧
    (a : ℝ) / (S : ℝ) ^ 2 ≤ ((Nat.div (Nat.add a Sm1) S : ℕ) : ℝ) / (S : ℝ) := by
  have hS2 : (0 : ℝ) < (S : ℝ) ^ 2 := pow_pos Sr_pos 2
  have hSm1 : Sm1 = S - 1 := by decide
  constructor
  · rw [div_le_div_iff₀ Sr_pos hS2]
    have hfl : ((Nat.div a S : ℕ) : ℝ) * (S : ℝ) ≤ (a : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self a S
    nlinarith [Sr_pos]
  · rw [div_le_div_iff₀ hS2 Sr_pos]
    have hcl : a ≤ ((a + (S - 1)) / S) * S := by
      have hdm := Nat.div_add_mod (a + (S - 1)) S
      have hlt := Nat.mod_lt (a + (S - 1)) S_pos
      rw [Nat.mul_comm] at hdm; omega
    have hclR : (a : ℝ) ≤ ((Nat.div (Nat.add a Sm1) S : ℕ) : ℝ) * (S : ℝ) := by
      rw [hSm1]; exact_mod_cast hcl
    nlinarith [Sr_pos]

private lemma hkCVal_add4' (bias : ℕ) (c : HkC) (neg : Bool) (vLg vB : ℕ) :
    hkCVal bias (hkCAdd c neg vLg vB) =
      hkCVal bias c + (if neg then -1 else 1) * ((vLg : ℝ) - (bias : ℝ) * (vB : ℝ)) := by
  cases neg <;> simp [hkCVal, hkCAdd, Nat.add_eq] <;> ring

private lemma pairVal_add4' (p : ℕ × ℕ) (neg : Bool) (v : ℕ) :
    pairVal (pairAdd p neg v) = pairVal p + (if neg then -1 else 1) * (v : ℝ) := by
  cases neg <;> simp [pairVal, pairAdd, Nat.add_eq] <;> ring

private lemma int_abs_sign4' (z : Int) :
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

private lemma hkFactStep4_far_sound {fM : ℝ → ℝ} {acc : HkAcc4} {w : ℝ} {wNeg : Bool} {wLo wHi : ℕ}
    {eS mP : Int} {hPN : ℕ}
    (hM : HkMainValid4 fM ((mP : ℝ) / S) hPN acc.1 acc.2.1 acc.2.2.1 acc.2.2.2.1 acc.2.2.2.2.1 acc.2.2.2.2.2.1)
    (hw : InSNat w (wNeg, wLo, wHi))
    (hhPN : 0 < hPN) (hhHalf : 2 * hPN ≤ S)
    (hbnd : (eS - mP).natAbs ≤ 16 * S)
    (negT : Bool) (at0 : ℕ)
    (hatEq : at0 = (eS - mP).natAbs)
    (htSign : ((eS - mP : Int) : ℝ) / S = (if negT then -((at0 : ℝ) / S) else (at0 : ℝ) / S))
    (htAbs : |((eS - mP : Int) : ℝ) / S| = (at0 : ℝ) / S)
    (hfar : Nat.ble (Nat.add (Nat.mul 23 hPN) 1) (Nat.mul 20 at0) = true) :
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
    HkMainValid4 (fun x => fM x + w * Trace86.Hk ((eS : ℝ) / S - x)) ((mP : ℝ) / S) hPN c0 c1 c2 c3 c4 er' := by
  dsimp only
  set t0 : ℝ := ((eS - mP : Int) : ℝ) / S
  set h : ℝ := (hPN : ℝ) / S
  have hh0 : 0 < h := div_pos (by exact_mod_cast hhPN) Sr_pos
  have hhLe : h ≤ 1 / 2 := by dsimp [h]; rw [div_le_iff₀ Sr_pos]; linarith only [show (2 : ℝ) * (hPN : ℝ) ≤ (S : ℝ) by exact_mod_cast hhHalf]
  have hsub_eq : ∀ u : ℝ, (eS : ℝ) / S - ((mP : ℝ) / S + h * u) = t0 - h * u := fun u => by dsimp [t0, h]; push_cast; ring
  have hsp := sp5_eqs
  obtain ⟨hwLe, hdwBnd, hwAbs, hw0Abs⟩ := sNat_decomp4 hw
  set sw : ℝ := if wNeg then -1 else 1
  set w0 : ℝ := sw * ((wLo : ℝ) / S)
  set dW : ℕ := Nat.sub wHi wLo
  have hfarN : 23 * hPN + 1 ≤ 20 * at0 := Nat.ble_eq.mp hfar
  have hatPos : 0 < at0 := by omega
  have hsepN : hPN < at0 := by omega
  have hatLe : at0 ≤ 16 * S := by omega
  have ht_gt : h < |t0| := by rw [htAbs]; exact div_lt_div_of_pos_right (by exact_mod_cast hsepN) Sr_pos
  have hat16 : |t0| ≤ 16 := by rw [htAbs, div_le_iff₀ Sr_pos]; exact_mod_cast hatLe
  obtain ⟨_, _, hLog34_65, hLog1_129, hLogH_64, _, heL1, heH, heH34⟩ := log_abs_bounds4 hatPos hatLe
  rw [← htAbs] at hLog34_65 hLog1_129 hLogH_64 heL1 heH heH34
  set lg := logDivBiased at0 S
  set hlg := Nat.div lg.1 2
  set dLg := Nat.sub lg.2 lg.1
  set wt1 := Nat.mul wLo at0
  set wt0 := Nat.mul wt1 at0
  set sgn1 := Bool.xor wNeg (!negT)
  set q3 := Nat.div (Nat.mul S wLo) at0
  set q4 := Nat.div (Nat.mul SP2 wLo) (Nat.mul at0 at0)
  set denom := Nat.sub at0 hPN
  set d3 := Nat.mul denom (Nat.mul denom denom)
  set qT := Nat.div (Nat.mul SP3 wHi) d3
  have hsgn1 : (if sgn1 then (-1 : ℝ) else 1) = -sw * (if negT then -1 else 1) := by cases wNeg <;> cases negT <;> simp [sgn1, sw]
  have hsgn4 : (if !wNeg then (-1 : ℝ) else 1) = -sw := by cases wNeg <;> simp [sw]
  have hwt1R : (wt1 : ℝ) = (wLo : ℝ) * (at0 : ℝ) := by change ((wLo * at0 : ℕ) : ℝ) = _; push_cast; rfl
  have hwt0R : (wt0 : ℝ) = (wLo : ℝ) * (at0 : ℝ) ^ 2 := by change ((wLo * at0 * at0 : ℕ) : ℝ) = _; push_cast; ring
  have ht0Eq : t0 = (if negT then (-1 : ℝ) else 1) * ((at0 : ℝ) / S) := by cases negT <;> simpa using htSign
  have hinv_t0 : 1 / t0 = (if negT then (-1 : ℝ) else 1) * ((S : ℝ) / (at0 : ℝ)) := by rw [ht0Eq]; cases negT <;> simp
  have hX0 : sw * (((Nat.mul wt0 hlg : ℕ) : ℝ) - (BIAS_34 : ℝ) * (wt0 : ℝ)) / (SP3 : ℝ) =
      (S : ℝ) * (w0 * |t0| ^ 2 * (((hlg : ℝ) - (BIAS_34 : ℝ)) / S)) := by
    rw [hsp.2.1, htAbs]; simp only [Nat.mul_eq]; push_cast; dsimp [w0]; rw [hwt0R]; field_simp [Sr_pos.ne']
  have hX1 : (hPN : ℝ) * ((if sgn1 then (-1 : ℝ) else 1) * (((Nat.mul wt1 lg.1 : ℕ) : ℝ) - (BIAS_1 : ℝ) * (wt1 : ℝ))) / (SP3 : ℝ) =
      (S : ℝ) * (-(w0 * (h * t0)) * (((lg.1 : ℝ) - (BIAS_1 : ℝ)) / S)) := by
    rw [hsgn1, ht0Eq, hsp.2.1]; simp only [Nat.mul_eq]; push_cast; dsimp [w0, h]; rw [hwt1R]; field_simp [Sr_pos.ne']
  have hX2 : (hPN : ℝ) ^ 2 * (sw * (((Nat.mul wLo hlg : ℕ) : ℝ) - (BIAS_HALF : ℝ) * (wLo : ℝ))) / (SP3 : ℝ) =
      (S : ℝ) * (w0 * h ^ 2 * (((hlg : ℝ) - (BIAS_HALF : ℝ)) / S)) := by
    rw [hsp.2.1]; simp only [Nat.mul_eq]; push_cast; dsimp [w0, h]; field_simp [Sr_pos.ne']
  have hq3Err := nat_div_err4' (a := Nat.mul S wLo) hatPos
  have hq4Err := nat_div_err4' (a := Nat.mul SP2 wLo) (b := Nat.mul at0 at0) (Nat.mul_pos hatPos hatPos)
  have hd3Pos : 0 < d3 := Nat.mul_pos (by change 0 < at0 - hPN; omega)
    (Nat.mul_pos (by change 0 < at0 - hPN; omega) (by change 0 < at0 - hPN; omega))
  have hqTErr := nat_div_err4' (a := Nat.mul SP3 wHi) hd3Pos
  intro u hu
  obtain ⟨m0, m1, m2, m3, m4, hMeq, hMerr⟩ := hM u hu
  have htay := Hk_deg4_taylor_bound hh0.le ht_gt hu
  set err : ℝ := Trace86.Hk (t0 - h * u) -
    (Trace86.Hk t0 - h * Trace86.Hd t0 * u + h ^ 2 / 2 * Real.log |t0| * u ^ 2 -
     h ^ 3 / (6 * t0) * u ^ 3 - h ^ 4 / (24 * t0 ^ 2) * u ^ 4)
  refine ⟨m0 + w * |t0| ^ 2 * ((1 / 2 : ℝ) * Real.log |t0| - 3 / 4) + w * err,
          m1 + -(w * (h * t0)) * (Real.log |t0| - 1),
          m2 + w * h ^ 2 * ((1 / 2 : ℝ) * Real.log |t0|),
          m3 + w * (-(h ^ 3 / (6 * t0))),
          m4 + w * (-(h ^ 4 / (24 * t0 ^ 2))), ?_, ?_⟩
  · dsimp only; rw [hMeq, hsub_eq u]; dsimp [err]; unfold Trace86.Hk Trace86.Hd; simp only [sq_abs, Real.log_abs]; ring
  · have herr0 : |(S : ℝ) * (w * |t0| ^ 2 * ((1 / 2 : ℝ) * Real.log |t0| - 3 / 4) + w * err) -
        sw * (((Nat.mul wt0 hlg : ℕ) : ℝ) - (BIAS_34 : ℝ) * (wt0 : ℝ)) / (SP3 : ℝ)| ≤
        16640 * (dW : ℝ) + (wt0 : ℝ) * ((dLg : ℝ) + 1) / (2 * (SP3 : ℝ)) +
        (hPN : ℝ) ^ 5 * ((qT : ℝ) + 1) / (SP5_60 : ℝ) := by
      rw [hX0]
      have hdecomp : (S : ℝ) * (w * |t0| ^ 2 * ((1 / 2 : ℝ) * Real.log |t0| - 3 / 4) + w * err) -
          (S : ℝ) * (w0 * |t0| ^ 2 * (((hlg : ℝ) - (BIAS_34 : ℝ)) / S)) =
          (S : ℝ) * ((w - w0) * |t0| ^ 2 * ((1 / 2 : ℝ) * Real.log |t0| - 3 / 4)) +
          (S : ℝ) * (w0 * |t0| ^ 2 * (((1 / 2 : ℝ) * Real.log |t0| - 3 / 4) - ((hlg : ℝ) - (BIAS_34 : ℝ)) / S)) +
          (S : ℝ) * (w * err) := by ring
      rw [hdecomp]
      have ha1 : |(S : ℝ) * ((w - w0) * |t0| ^ 2 * ((1 / 2 : ℝ) * Real.log |t0| - 3 / 4))| ≤ 16640 * (dW : ℝ) := by
        simp only [abs_mul, abs_of_pos Sr_pos, abs_of_nonneg (sq_nonneg |t0|)]
        have h1 : (S : ℝ) * |w - w0| ≤ (dW : ℝ) := by rw [← le_div_iff₀' Sr_pos]; exact hdwBnd
        have ht2 : |t0| ^ 2 ≤ 256 := by nlinarith only [hat16, abs_nonneg t0]
        have h2 : |t0| ^ 2 * |(1 / 2 : ℝ) * Real.log |t0| - 3 / 4| ≤ 256 * 65 := mul_le_mul ht2 hLog34_65 (abs_nonneg _) (by norm_num)
        rw [show (S : ℝ) * (|w - w0| * |t0| ^ 2 * |(1 / 2 : ℝ) * Real.log |t0| - 3 / 4|) = ((S : ℝ) * |w - w0|) * (|t0| ^ 2 * |(1 / 2 : ℝ) * Real.log |t0| - 3 / 4|) by ring]
        linarith only [mul_le_mul h1 h2 (by positivity) (Nat.cast_nonneg _)]
      have ha2 : |(S : ℝ) * (w0 * |t0| ^ 2 * (((1 / 2 : ℝ) * Real.log |t0| - 3 / 4) - ((hlg : ℝ) - (BIAS_34 : ℝ)) / S))| ≤
          (wt0 : ℝ) * ((dLg : ℝ) + 1) / (2 * (SP3 : ℝ)) := by
        simp only [abs_mul, abs_of_pos Sr_pos, hw0Abs, abs_of_nonneg (sq_nonneg |t0|), ← mul_assoc]
        have hEq : (S : ℝ) * ((wLo : ℝ) / S) * |t0| ^ 2 * (((dLg : ℝ) + 1) / (2 * S)) = (wt0 : ℝ) * ((dLg : ℝ) + 1) / (2 * (SP3 : ℝ)) := by
          rw [htAbs, hsp.2.1, hwt0R]; field_simp [Sr_pos.ne']
        rw [← hEq]; exact mul_le_mul_of_nonneg_left heH34 (by positivity)
      have ha3 : |(S : ℝ) * (w * err)| ≤ (hPN : ℝ) ^ 5 * ((qT : ℝ) + 1) / (SP5_60 : ℝ) := by
        simp only [abs_mul, abs_of_pos Sr_pos, ← mul_assoc]
        have hsubC : (denom : ℝ) = (at0 : ℝ) - (hPN : ℝ) := by change ((at0 - hPN : ℕ) : ℝ) = _; exact Nat.cast_sub hsepN.le
        have hd3R : (d3 : ℝ) = (denom : ℝ) ^ 3 := by change ((denom * (denom * denom) : ℕ) : ℝ) = _; push_cast; ring
        have hden_pos : (0 : ℝ) < (denom : ℝ) := by exact_mod_cast (show 0 < denom by change 0 < at0 - hPN; omega)
        have hEq : (S : ℝ) * ((wHi : ℝ) / S) * (h ^ 5 / (60 * (|t0| - h) ^ 3)) =
            (hPN : ℝ) ^ 5 * (((Nat.mul SP3 wHi : ℕ) : ℝ) / (d3 : ℝ)) / (SP5_60 : ℝ) := by
          rw [hsp.2.2.2.2.2.2.2.2.2.1, hd3R, htAbs]; dsimp [h]
          rw [show (at0 : ℝ) / S - (hPN : ℝ) / S = (denom : ℝ) / S by rw [hsubC]; ring]
          change _ = (hPN : ℝ) ^ 5 * (((SP3 * wHi : ℕ) : ℝ) / (denom : ℝ) ^ 3) / (60 * (S : ℝ) ^ 5)
          push_cast; rw [hsp.2.1]; field_simp [Sr_pos.ne', hden_pos.ne']
        have h1 : (S : ℝ) * |w| * |err| ≤ (S : ℝ) * ((wHi : ℝ) / S) * (h ^ 5 / (60 * (|t0| - h) ^ 3)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hwAbs Sr_pos.le) htay (abs_nonneg _) (by positivity)
        rw [hEq] at h1
        have h2 : (hPN : ℝ) ^ 5 * (((Nat.mul SP3 wHi : ℕ) : ℝ) / (d3 : ℝ)) / (SP5_60 : ℝ) ≤
            (hPN : ℝ) ^ 5 * ((qT : ℝ) + 1) / (SP5_60 : ℝ) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left (by dsimp only [qT]; linarith only [hqTErr.2]) (by positivity)
        linarith only [h1, h2]
      have ht1 := abs_add_le ((S : ℝ) * ((w - w0) * |t0| ^ 2 * ((1 / 2 : ℝ) * Real.log |t0| - 3 / 4)) +
        (S : ℝ) * (w0 * |t0| ^ 2 * (((1 / 2 : ℝ) * Real.log |t0| - 3 / 4) - ((hlg : ℝ) - (BIAS_34 : ℝ)) / S))) ((S : ℝ) * (w * err))
      have ht2 := abs_add_le ((S : ℝ) * ((w - w0) * |t0| ^ 2 * ((1 / 2 : ℝ) * Real.log |t0| - 3 / 4)))
        ((S : ℝ) * (w0 * |t0| ^ 2 * (((1 / 2 : ℝ) * Real.log |t0| - 3 / 4) - ((hlg : ℝ) - (BIAS_34 : ℝ)) / S)))
      linarith only [ht1, ht2, ha1, ha2, ha3]
    have herr1 : |(S : ℝ) * (-(w * (h * t0)) * (Real.log |t0| - 1)) -
        (hPN : ℝ) * ((if sgn1 then (-1 : ℝ) else 1) * (((Nat.mul wt1 lg.1 : ℕ) : ℝ) - (BIAS_1 : ℝ) * (wt1 : ℝ))) / (SP3 : ℝ)| ≤
        1032 * (dW : ℝ) + (wt0 : ℝ) * ((dLg : ℝ) + 1) / (SP3 : ℝ) := by
      rw [hX1]
      have hdecomp : (S : ℝ) * (-(w * (h * t0)) * (Real.log |t0| - 1)) -
          (S : ℝ) * (-(w0 * (h * t0)) * (((lg.1 : ℝ) - (BIAS_1 : ℝ)) / S)) =
          -(S : ℝ) * ((w - w0) * (h * t0) * (Real.log |t0| - 1)) -
          (S : ℝ) * (w0 * (h * t0) * ((Real.log |t0| - 1) - ((lg.1 : ℝ) - (BIAS_1 : ℝ)) / S)) := by ring
      rw [hdecomp, sub_eq_add_neg]
      have ha1 : |-(S : ℝ) * ((w - w0) * (h * t0) * (Real.log |t0| - 1))| ≤ 1032 * (dW : ℝ) := by
        simp only [abs_mul, abs_neg, abs_of_pos Sr_pos, abs_of_pos hh0]
        have h1 : (S : ℝ) * |w - w0| ≤ (dW : ℝ) := by rw [← le_div_iff₀' Sr_pos]; exact hdwBnd
        have h2 : h * |t0| ≤ 8 := (mul_le_mul hhLe hat16 (abs_nonneg _) (by norm_num)).trans (by norm_num)
        have h3 : h * |t0| * |Real.log |t0| - 1| ≤ 8 * 129 := mul_le_mul h2 hLog1_129 (abs_nonneg _) (by norm_num)
        rw [show (S : ℝ) * (|w - w0| * (h * |t0|) * |Real.log |t0| - 1|) = ((S : ℝ) * |w - w0|) * (h * |t0| * |Real.log |t0| - 1|) by ring]
        linarith only [mul_le_mul h1 h3 (by positivity) (Nat.cast_nonneg _)]
      have ha2 : |-((S : ℝ) * (w0 * (h * t0) * ((Real.log |t0| - 1) - ((lg.1 : ℝ) - (BIAS_1 : ℝ)) / S)))| ≤
          (wt0 : ℝ) * ((dLg : ℝ) + 1) / (SP3 : ℝ) := by
        simp only [abs_neg, abs_mul, abs_of_pos Sr_pos, hw0Abs, abs_of_pos hh0, ← mul_assoc]
        have h1 : (S : ℝ) * ((wLo : ℝ) / S) * h * |t0| * |(Real.log |t0| - 1) - ((lg.1 : ℝ) - (BIAS_1 : ℝ)) / S| ≤
            (S : ℝ) * ((wLo : ℝ) / S) * h * |t0| * ((dLg : ℝ) / S) := mul_le_mul_of_nonneg_left heL1 (by positivity)
        have h2 : (S : ℝ) * ((wLo : ℝ) / S) * h * |t0| * ((dLg : ℝ) / S) = (wLo : ℝ) * (hPN : ℝ) * (at0 : ℝ) * (dLg : ℝ) / (SP3 : ℝ) := by
          rw [htAbs, hsp.2.1]; dsimp [h]; field_simp [Sr_pos.ne']
        have h3 : (wLo : ℝ) * (hPN : ℝ) * (at0 : ℝ) * (dLg : ℝ) ≤ (wt0 : ℝ) * ((dLg : ℝ) + 1) := by
          rw [hwt0R]
          have hh_le_a : (hPN : ℝ) ≤ (at0 : ℝ) := by exact_mod_cast hsepN.le
          have hstep : (wLo : ℝ) * (hPN : ℝ) * (at0 : ℝ) ≤ (wLo : ℝ) * (at0 : ℝ) ^ 2 := by
            have hwa := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh_le_a (Nat.cast_nonneg (α := ℝ) wLo)) (Nat.cast_nonneg (α := ℝ) at0)
            linarith only [hwa, show (wLo : ℝ) * (at0 : ℝ) * (at0 : ℝ) = (wLo : ℝ) * (at0 : ℝ) ^ 2 by ring]
          exact mul_le_mul hstep (by linarith only : (dLg : ℝ) ≤ (dLg : ℝ) + 1) (Nat.cast_nonneg _) (by positivity)
        rw [h2] at h1
        exact h1.trans (div_le_div_of_nonneg_right h3 (by positivity))
      exact (abs_add_le _ _).trans (by linarith only [ha1, ha2])
    have herr2 : |(S : ℝ) * (w * h ^ 2 * ((1 / 2 : ℝ) * Real.log |t0|)) -
        (hPN : ℝ) ^ 2 * (sw * (((Nat.mul wLo hlg : ℕ) : ℝ) - (BIAS_HALF : ℝ) * (wLo : ℝ))) / (SP3 : ℝ)| ≤
        16 * (dW : ℝ) + (wt0 : ℝ) * ((dLg : ℝ) + 1) / (2 * (SP3 : ℝ)) := by
      rw [hX2]
      have hdecomp : (S : ℝ) * (w * h ^ 2 * ((1 / 2 : ℝ) * Real.log |t0|)) -
          (S : ℝ) * (w0 * h ^ 2 * (((hlg : ℝ) - (BIAS_HALF : ℝ)) / S)) =
          (S : ℝ) * ((w - w0) * h ^ 2 * ((1 / 2 : ℝ) * Real.log |t0|)) +
          (S : ℝ) * (w0 * h ^ 2 * ((1 / 2 : ℝ) * Real.log |t0| - ((hlg : ℝ) - (BIAS_HALF : ℝ)) / S)) := by ring
      rw [hdecomp]
      have ha1 : |(S : ℝ) * ((w - w0) * h ^ 2 * ((1 / 2 : ℝ) * Real.log |t0|))| ≤ 16 * (dW : ℝ) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos Sr_pos, abs_of_nonneg (sq_nonneg h)]
        have h1 : (S : ℝ) * |w - w0| ≤ (dW : ℝ) := by rw [← le_div_iff₀' Sr_pos]; exact hdwBnd
        have hh2 : h ^ 2 ≤ 1 / 4 := by nlinarith only [hh0, hhLe]
        have h2 : h ^ 2 * abs ((1 / 2 : ℝ) * Real.log |t0|) ≤ (1 / 4 : ℝ) * 64 := mul_le_mul hh2 hLogH_64 (abs_nonneg _) (by norm_num)
        rw [show (S : ℝ) * (|w - w0| * h ^ 2 * abs ((1 / 2 : ℝ) * Real.log |t0|)) = ((S : ℝ) * |w - w0|) * (h ^ 2 * abs ((1 / 2 : ℝ) * Real.log |t0|)) by ring]
        linarith only [mul_le_mul h1 h2 (by positivity) (Nat.cast_nonneg _)]
      have ha2 : |(S : ℝ) * (w0 * h ^ 2 * ((1 / 2 : ℝ) * Real.log |t0| - ((hlg : ℝ) - (BIAS_HALF : ℝ)) / S))| ≤
          (wt0 : ℝ) * ((dLg : ℝ) + 1) / (2 * (SP3 : ℝ)) := by
        simp only [abs_mul, abs_of_pos Sr_pos, hw0Abs, abs_of_nonneg (sq_nonneg h), ← mul_assoc]
        have h1 : (S : ℝ) * ((wLo : ℝ) / S) * h ^ 2 * |(1 / 2 : ℝ) * Real.log |t0| - ((hlg : ℝ) - (BIAS_HALF : ℝ)) / S| ≤
            (S : ℝ) * ((wLo : ℝ) / S) * h ^ 2 * (((dLg : ℝ) + 1) / (2 * S)) := mul_le_mul_of_nonneg_left heH (by positivity)
        have h2 : (S : ℝ) * ((wLo : ℝ) / S) * h ^ 2 * (((dLg : ℝ) + 1) / (2 * S)) =
            (wLo : ℝ) * (hPN : ℝ) ^ 2 * ((dLg : ℝ) + 1) / (2 * (SP3 : ℝ)) := by rw [hsp.2.1]; dsimp [h]; field_simp [Sr_pos.ne']
        have h3 : (wLo : ℝ) * (hPN : ℝ) ^ 2 ≤ (wt0 : ℝ) := by
          rw [hwt0R]
          have h2a : (hPN : ℝ) ^ 2 ≤ (at0 : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hsepN.le) 2
          exact mul_le_mul_of_nonneg_left h2a (Nat.cast_nonneg _)
        rw [h2] at h1
        exact h1.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h3 (by positivity)) (by positivity))
      exact (abs_add_le _ _).trans (by linarith only [ha1, ha2])
    have herr3 : |(S : ℝ) * (w * (-(h ^ 3 / (6 * t0)))) -
        (hPN : ℝ) ^ 3 * ((if sgn1 then (-1 : ℝ) else 1) * (q3 : ℝ)) / (SP3_6 : ℝ)| ≤ (dW : ℝ) + 1 / 2 := by
      have hX3 : (S : ℝ) * (w0 * (-(h ^ 3 / (6 * t0)))) =
          (hPN : ℝ) ^ 3 * ((if sgn1 then (-1 : ℝ) else 1) * (((Nat.mul S wLo : ℕ) : ℝ) / (at0 : ℝ))) / (SP3_6 : ℝ) := by
        rw [hsgn1, hsp.2.2.2.2.2.1]; simp only [Nat.mul_eq]; push_cast; dsimp [w0, h]
        rw [show -(h ^ 3 / (6 * t0)) = -(((hPN : ℝ) / S) ^ 3 / 6 * (1 / t0)) by dsimp [h]; ring, hinv_t0]
        field_simp [Sr_pos.ne', (show (at0 : ℝ) ≠ 0 by exact_mod_cast hatPos.ne')]
      have hdecomp : (S : ℝ) * (w * (-(h ^ 3 / (6 * t0)))) - (hPN : ℝ) ^ 3 * ((if sgn1 then (-1 : ℝ) else 1) * (q3 : ℝ)) / (SP3_6 : ℝ) =
          (S : ℝ) * ((w - w0) * (-(h ^ 3 / (6 * t0)))) +
          (hPN : ℝ) ^ 3 * (if sgn1 then (-1 : ℝ) else 1) * ((((Nat.mul S wLo : ℕ) : ℝ) / (at0 : ℝ)) - (q3 : ℝ)) / (SP3_6 : ℝ) := by
        rw [show (S : ℝ) * (w * (-(h ^ 3 / (6 * t0)))) = (S : ℝ) * ((w - w0) * (-(h ^ 3 / (6 * t0)))) + (S : ℝ) * (w0 * (-(h ^ 3 / (6 * t0)))) by ring, hX3]; ring
      rw [hdecomp]
      have ha1 : |(S : ℝ) * ((w - w0) * (-(h ^ 3 / (6 * t0))))| ≤ (dW : ℝ) := by
        rw [abs_mul, abs_mul, abs_of_pos Sr_pos, abs_neg, abs_div, abs_pow, abs_of_pos hh0, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
        have h1 : (S : ℝ) * |w - w0| ≤ (dW : ℝ) := by rw [← le_div_iff₀' Sr_pos]; exact hdwBnd
        have h2 : h ^ 3 / (6 * |t0|) ≤ 1 := by
          have ht0Pos : 0 < |t0| := lt_trans hh0 ht_gt
          have h3eq : h ^ 3 = h * h ^ 2 := by ring
          have hh2 : h ^ 2 ≤ 1 / 4 := by nlinarith only [hh0, hhLe]
          rw [div_le_one (by positivity)]; nlinarith only [ht_gt, hh0, hhLe, h3eq, hh2]
        rw [show (S : ℝ) * (|w - w0| * (h ^ 3 / (6 * |t0|))) = ((S : ℝ) * |w - w0|) * (h ^ 3 / (6 * |t0|)) by ring]
        exact (mul_le_mul h1 h2 (by positivity) (Nat.cast_nonneg _)).trans (by linarith)
      have ha2 : |(hPN : ℝ) ^ 3 * (if sgn1 then (-1 : ℝ) else 1) * ((((Nat.mul S wLo : ℕ) : ℝ) / (at0 : ℝ)) - (q3 : ℝ)) / (SP3_6 : ℝ)| ≤ 1 / 2 := by
        have hsabs : |(if sgn1 then (-1 : ℝ) else 1)| = 1 := by cases sgn1 <;> simp
        have hdenPos : (0 : ℝ) < (SP3_6 : ℝ) := Nat.cast_pos.mpr hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        rw [abs_div, abs_of_pos hdenPos, abs_mul, abs_mul, hsabs, mul_one, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg _) 3)]
        have hqabs : |((Nat.mul S wLo : ℕ) : ℝ) / (at0 : ℝ) - (q3 : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith only [hq3Err.1], hq3Err.2⟩
        have hfrac : (hPN : ℝ) ^ 3 / (SP3_6 : ℝ) ≤ 1 / 2 := by
          rw [hsp.2.2.2.2.2.1]; have hleS : (hPN : ℝ) ≤ (S : ℝ) := by exact_mod_cast (show hPN ≤ S by omega)
          have h3le : (hPN : ℝ) ^ 3 ≤ (S : ℝ) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hleS 3
          rw [div_le_div_iff₀ (mul_pos (by norm_num) (pow_pos Sr_pos 3)) (by norm_num)]; linarith only [h3le, pow_pos Sr_pos 3]
        have hstep : (hPN : ℝ) ^ 3 * |((Nat.mul S wLo : ℕ) : ℝ) / (at0 : ℝ) - (q3 : ℝ)| / (SP3_6 : ℝ) ≤ (hPN : ℝ) ^ 3 / (SP3_6 : ℝ) := by
          rw [mul_div_right_comm]; exact mul_le_of_le_one_right (div_nonneg (pow_nonneg (Nat.cast_nonneg _) 3) hdenPos.le) hqabs
        linarith only [hstep, hfrac]
      exact (abs_add_le _ _).trans (by linarith only [ha1, ha2])
    have herr4 : |(S : ℝ) * (w * (-(h ^ 4 / (24 * t0 ^ 2)))) -
        (hPN : ℝ) ^ 4 * ((if !wNeg then (-1 : ℝ) else 1) * (q4 : ℝ)) / (SP4_24 : ℝ)| ≤ (dW : ℝ) + 1 / 2 := by
      have hX4 : (S : ℝ) * (w0 * (-(h ^ 4 / (24 * t0 ^ 2)))) =
          (hPN : ℝ) ^ 4 * ((if !wNeg then (-1 : ℝ) else 1) * (((Nat.mul SP2 wLo : ℕ) : ℝ) / ((Nat.mul at0 at0 : ℕ) : ℝ))) / (SP4_24 : ℝ) := by
        rw [hsgn4, hsp.2.2.2.2.2.2.2.1]; simp only [Nat.mul_eq]; push_cast; rw [hsp.1]
        rw [← sq_abs t0, htAbs]; dsimp [w0, h]
        field_simp [Sr_pos.ne', (show (at0 : ℝ) ≠ 0 by exact_mod_cast hatPos.ne')]
      have hdecomp : (S : ℝ) * (w * (-(h ^ 4 / (24 * t0 ^ 2)))) - (hPN : ℝ) ^ 4 * ((if !wNeg then (-1 : ℝ) else 1) * (q4 : ℝ)) / (SP4_24 : ℝ) =
          (S : ℝ) * ((w - w0) * (-(h ^ 4 / (24 * t0 ^ 2)))) +
          (hPN : ℝ) ^ 4 * (if !wNeg then (-1 : ℝ) else 1) * ((((Nat.mul SP2 wLo : ℕ) : ℝ) / ((Nat.mul at0 at0 : ℕ) : ℝ)) - (q4 : ℝ)) / (SP4_24 : ℝ) := by
        rw [show (S : ℝ) * (w * (-(h ^ 4 / (24 * t0 ^ 2)))) = (S : ℝ) * ((w - w0) * (-(h ^ 4 / (24 * t0 ^ 2)))) + (S : ℝ) * (w0 * (-(h ^ 4 / (24 * t0 ^ 2)))) by ring, hX4]; ring
      rw [hdecomp]
      have ha1 : |(S : ℝ) * ((w - w0) * (-(h ^ 4 / (24 * t0 ^ 2))))| ≤ (dW : ℝ) := by
        rw [abs_mul, abs_mul, abs_of_pos Sr_pos, abs_neg, abs_div, abs_pow, abs_of_pos hh0, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 24), abs_of_nonneg (sq_nonneg t0)]
        have h1 : (S : ℝ) * |w - w0| ≤ (dW : ℝ) := by rw [← le_div_iff₀' Sr_pos]; exact hdwBnd
        have h2 : h ^ 4 / (24 * t0 ^ 2) ≤ 1 := by
          have ht2 : h ^ 2 < t0 ^ 2 := by rw [← sq_abs t0]; nlinarith only [ht_gt, hh0]
          have h4eq : h ^ 4 = h ^ 2 * h ^ 2 := by ring
          have hh2 : h ^ 2 ≤ 1 / 4 := by nlinarith only [hh0, hhLe]
          have ht2Pos : 0 < t0 ^ 2 := lt_trans (sq_pos_of_pos hh0) ht2
          rw [div_le_one (by positivity)]; nlinarith only [ht2, hh0, hhLe, h4eq, hh2, sq_nonneg h]
        rw [show (S : ℝ) * (|w - w0| * (h ^ 4 / (24 * t0 ^ 2))) = ((S : ℝ) * |w - w0|) * (h ^ 4 / (24 * t0 ^ 2)) by ring]
        exact (mul_le_mul h1 h2 (by positivity) (Nat.cast_nonneg _)).trans (by linarith)
      have ha2 : |(hPN : ℝ) ^ 4 * (if !wNeg then (-1 : ℝ) else 1) * ((((Nat.mul SP2 wLo : ℕ) : ℝ) / ((Nat.mul at0 at0 : ℕ) : ℝ)) - (q4 : ℝ)) / (SP4_24 : ℝ)| ≤ 1 / 2 := by
        have hsabs : |(if !wNeg then (-1 : ℝ) else 1)| = 1 := by cases wNeg <;> simp
        have hdenPos : (0 : ℝ) < (SP4_24 : ℝ) := Nat.cast_pos.mpr hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        rw [abs_div, abs_of_pos hdenPos, abs_mul, abs_mul, hsabs, mul_one, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg _) 4)]
        have hqabs : |((Nat.mul SP2 wLo : ℕ) : ℝ) / ((Nat.mul at0 at0 : ℕ) : ℝ) - (q4 : ℝ)| ≤ 1 := by dsimp only [q4]; exact abs_le.mpr ⟨by linarith only [hq4Err.1], hq4Err.2⟩
        have hfrac : (hPN : ℝ) ^ 4 / (SP4_24 : ℝ) ≤ 1 / 2 := by
          rw [hsp.2.2.2.2.2.2.2.1]; have hleS : (hPN : ℝ) ≤ (S : ℝ) := by exact_mod_cast (show hPN ≤ S by omega)
          have h4le : (hPN : ℝ) ^ 4 ≤ (S : ℝ) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hleS 4
          rw [div_le_div_iff₀ (mul_pos (by norm_num) (pow_pos Sr_pos 4)) (by norm_num)]; linarith only [h4le, pow_pos Sr_pos 4]
        have hstep : (hPN : ℝ) ^ 4 * |((Nat.mul SP2 wLo : ℕ) : ℝ) / ((Nat.mul at0 at0 : ℕ) : ℝ) - (q4 : ℝ)| / (SP4_24 : ℝ) ≤ (hPN : ℝ) ^ 4 / (SP4_24 : ℝ) := by
          rw [mul_div_right_comm]; exact mul_le_of_le_one_right (div_nonneg (pow_nonneg (Nat.cast_nonneg _) 4) hdenPos.le) hqabs
        linarith only [hstep, hfrac]
      exact (abs_add_le _ _).trans (by linarith only [ha1, ha2])
    rw [hkCVal_add4', hkCVal_add4', hkCVal_add4', pairVal_add4', pairVal_add4']
    have htri0 : |(S : ℝ) * (m0 + w * |t0| ^ 2 * ((1 / 2 : ℝ) * Real.log |t0| - 3 / 4) + w * err) -
        (hkCVal BIAS_34 acc.1 + sw * (((Nat.mul wt0 hlg : ℕ) : ℝ) - (BIAS_34 : ℝ) * (wt0 : ℝ))) / (SP3 : ℝ)| ≤
        |(S : ℝ) * m0 - hkCVal BIAS_34 acc.1 / (SP3 : ℝ)| +
        |(S : ℝ) * (w * |t0| ^ 2 * ((1 / 2 : ℝ) * Real.log |t0| - 3 / 4) + w * err) -
         sw * (((Nat.mul wt0 hlg : ℕ) : ℝ) - (BIAS_34 : ℝ) * (wt0 : ℝ)) / (SP3 : ℝ)| := by
      rw [show (S : ℝ) * (m0 + w * |t0| ^ 2 * ((1 / 2 : ℝ) * Real.log |t0| - 3 / 4) + w * err) -
          (hkCVal BIAS_34 acc.1 + sw * (((Nat.mul wt0 hlg : ℕ) : ℝ) - (BIAS_34 : ℝ) * (wt0 : ℝ))) / (SP3 : ℝ) =
          ((S : ℝ) * m0 - hkCVal BIAS_34 acc.1 / (SP3 : ℝ)) +
          ((S : ℝ) * (w * |t0| ^ 2 * ((1 / 2 : ℝ) * Real.log |t0| - 3 / 4) + w * err) -
           sw * (((Nat.mul wt0 hlg : ℕ) : ℝ) - (BIAS_34 : ℝ) * (wt0 : ℝ)) / (SP3 : ℝ)) by ring]
      exact abs_add_le _ _
    have htri1 : |(S : ℝ) * (m1 + -(w * (h * t0)) * (Real.log |t0| - 1)) -
        (hPN : ℝ) * (hkCVal BIAS_1 acc.2.1 + (if sgn1 then -1 else 1) * (((Nat.mul wt1 lg.1 : ℕ) : ℝ) - (BIAS_1 : ℝ) * (wt1 : ℝ))) / (SP3 : ℝ)| ≤
        |(S : ℝ) * m1 - (hPN : ℝ) * hkCVal BIAS_1 acc.2.1 / (SP3 : ℝ)| +
        |(S : ℝ) * (-(w * (h * t0)) * (Real.log |t0| - 1)) -
         (hPN : ℝ) * ((if sgn1 then -1 else 1) * (((Nat.mul wt1 lg.1 : ℕ) : ℝ) - (BIAS_1 : ℝ) * (wt1 : ℝ))) / (SP3 : ℝ)| := by
      rw [show (S : ℝ) * (m1 + -(w * (h * t0)) * (Real.log |t0| - 1)) -
          (hPN : ℝ) * (hkCVal BIAS_1 acc.2.1 + (if sgn1 then -1 else 1) * (((Nat.mul wt1 lg.1 : ℕ) : ℝ) - (BIAS_1 : ℝ) * (wt1 : ℝ))) / (SP3 : ℝ) =
          ((S : ℝ) * m1 - (hPN : ℝ) * hkCVal BIAS_1 acc.2.1 / (SP3 : ℝ)) +
          ((S : ℝ) * (-(w * (h * t0)) * (Real.log |t0| - 1)) -
           (hPN : ℝ) * ((if sgn1 then -1 else 1) * (((Nat.mul wt1 lg.1 : ℕ) : ℝ) - (BIAS_1 : ℝ) * (wt1 : ℝ))) / (SP3 : ℝ)) by ring]
      exact abs_add_le _ _
    have htri2 : |(S : ℝ) * (m2 + w * h ^ 2 * ((1 / 2 : ℝ) * Real.log |t0|)) -
        (hPN : ℝ) ^ 2 * (hkCVal BIAS_HALF acc.2.2.1 + sw * (((Nat.mul wLo hlg : ℕ) : ℝ) - (BIAS_HALF : ℝ) * (wLo : ℝ))) / (SP3 : ℝ)| ≤
        |(S : ℝ) * m2 - (hPN : ℝ) ^ 2 * hkCVal BIAS_HALF acc.2.2.1 / (SP3 : ℝ)| +
        |(S : ℝ) * (w * h ^ 2 * ((1 / 2 : ℝ) * Real.log |t0|)) -
         (hPN : ℝ) ^ 2 * (sw * (((Nat.mul wLo hlg : ℕ) : ℝ) - (BIAS_HALF : ℝ) * (wLo : ℝ))) / (SP3 : ℝ)| := by
      rw [show (S : ℝ) * (m2 + w * h ^ 2 * ((1 / 2 : ℝ) * Real.log |t0|)) -
          (hPN : ℝ) ^ 2 * (hkCVal BIAS_HALF acc.2.2.1 + sw * (((Nat.mul wLo hlg : ℕ) : ℝ) - (BIAS_HALF : ℝ) * (wLo : ℝ))) / (SP3 : ℝ) =
          ((S : ℝ) * m2 - (hPN : ℝ) ^ 2 * hkCVal BIAS_HALF acc.2.2.1 / (SP3 : ℝ)) +
          ((S : ℝ) * (w * h ^ 2 * ((1 / 2 : ℝ) * Real.log |t0|)) -
           (hPN : ℝ) ^ 2 * (sw * (((Nat.mul wLo hlg : ℕ) : ℝ) - (BIAS_HALF : ℝ) * (wLo : ℝ))) / (SP3 : ℝ)) by ring]
      exact abs_add_le _ _
    have htri3 : |(S : ℝ) * (m3 + w * (-(h ^ 3 / (6 * t0)))) -
        (hPN : ℝ) ^ 3 * (pairVal acc.2.2.2.1 + (if sgn1 then -1 else 1) * (q3 : ℝ)) / (SP3_6 : ℝ)| ≤
        |(S : ℝ) * m3 - (hPN : ℝ) ^ 3 * pairVal acc.2.2.2.1 / (SP3_6 : ℝ)| +
        |(S : ℝ) * (w * (-(h ^ 3 / (6 * t0)))) - (hPN : ℝ) ^ 3 * ((if sgn1 then -1 else 1) * (q3 : ℝ)) / (SP3_6 : ℝ)| := by
      rw [show (S : ℝ) * (m3 + w * (-(h ^ 3 / (6 * t0)))) -
          (hPN : ℝ) ^ 3 * (pairVal acc.2.2.2.1 + (if sgn1 then -1 else 1) * (q3 : ℝ)) / (SP3_6 : ℝ) =
          ((S : ℝ) * m3 - (hPN : ℝ) ^ 3 * pairVal acc.2.2.2.1 / (SP3_6 : ℝ)) +
          ((S : ℝ) * (w * (-(h ^ 3 / (6 * t0)))) - (hPN : ℝ) ^ 3 * ((if sgn1 then -1 else 1) * (q3 : ℝ)) / (SP3_6 : ℝ)) by ring]
      exact abs_add_le _ _
    have htri4 : |(S : ℝ) * (m4 + w * (-(h ^ 4 / (24 * t0 ^ 2)))) -
        (hPN : ℝ) ^ 4 * (pairVal acc.2.2.2.2.1 + (if !wNeg then -1 else 1) * (q4 : ℝ)) / (SP4_24 : ℝ)| ≤
        |(S : ℝ) * m4 - (hPN : ℝ) ^ 4 * pairVal acc.2.2.2.2.1 / (SP4_24 : ℝ)| +
        |(S : ℝ) * (w * (-(h ^ 4 / (24 * t0 ^ 2)))) - (hPN : ℝ) ^ 4 * ((if !wNeg then -1 else 1) * (q4 : ℝ)) / (SP4_24 : ℝ)| := by
      rw [show (S : ℝ) * (m4 + w * (-(h ^ 4 / (24 * t0 ^ 2)))) -
          (hPN : ℝ) ^ 4 * (pairVal acc.2.2.2.2.1 + (if !wNeg then -1 else 1) * (q4 : ℝ)) / (SP4_24 : ℝ) =
          ((S : ℝ) * m4 - (hPN : ℝ) ^ 4 * pairVal acc.2.2.2.2.1 / (SP4_24 : ℝ)) +
          ((S : ℝ) * (w * (-(h ^ 4 / (24 * t0 ^ 2)))) - (hPN : ℝ) ^ 4 * ((if !wNeg then -1 else 1) * (q4 : ℝ)) / (SP4_24 : ℝ)) by ring]
      exact abs_add_le _ _
    simp only [Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_one] at hMerr herr0 herr1 herr2 herr3 herr4 htri0 htri1 htri2 htri3 htri4 ⊢
    have hrhs :
        2 * ((acc.2.2.2.2.2.1.1 : ℝ) + (wt0 : ℝ) * ((dLg : ℝ) + 1)) / (SP3 : ℝ) +
        (hPN : ℝ) ^ 5 * (((acc.2.2.2.2.2.1.2.1 : ℝ) + (qT : ℝ)) + ((acc.2.2.2.2.2.1.2.2.2 : ℝ) + 1)) / (SP5_60 : ℝ) +
        17690 * ((acc.2.2.2.2.2.1.2.2.1 : ℝ) + (dW : ℝ)) + ((acc.2.2.2.2.2.1.2.2.2 : ℝ) + 1) =
        (2 * (acc.2.2.2.2.2.1.1 : ℝ) / (SP3 : ℝ) +
         (hPN : ℝ) ^ 5 * ((acc.2.2.2.2.2.1.2.1 : ℝ) + (acc.2.2.2.2.2.1.2.2.2 : ℝ)) / (SP5_60 : ℝ) +
         17690 * (acc.2.2.2.2.2.1.2.2.1 : ℝ) + (acc.2.2.2.2.2.1.2.2.2 : ℝ)) +
        (wt0 : ℝ) * ((dLg : ℝ) + 1) / (2 * (SP3 : ℝ)) +
        (wt0 : ℝ) * ((dLg : ℝ) + 1) / (SP3 : ℝ) +
        (wt0 : ℝ) * ((dLg : ℝ) + 1) / (2 * (SP3 : ℝ)) +
        (hPN : ℝ) ^ 5 * ((qT : ℝ) + 1) / (SP5_60 : ℝ) +
        17690 * (dW : ℝ) + 1 := by ring
    rw [hrhs]
    linarith only [hMerr, herr0, herr1, herr2, herr3, herr4, htri0, htri1, htri2, htri3, htri4]

private lemma nat_div_ceil_mul_le {a d : ℕ} (hd : 0 < d) :
    a ≤ ((a + (d - 1)) / d) * d := by
  have hdm := Nat.div_add_mod (a + (d - 1)) d
  have hlt := Nat.mod_lt (a + (d - 1)) hd
  rw [Nat.mul_comm] at hdm; omega

private def hkNearPoly4Aux (ep : Poly4) (wNeg : Bool) (wLo wHi at0 hPN : Nat) (negT : Bool)
    (coeffIv : Iv) (e4e : Nat) : Poly4 :=
  let aIv := ivMulSignedNat1 wLo wHi wNeg coeffIv
  let t0Sq := Nat.mul at0 at0
  let c0q := ivMulSignedNat1 (Nat.div t0Sq S) (Nat.div (Nat.add t0Sq Sm1) S) false aIv
  let c0q' := match wNeg with
    | true => c0q
    | false => (Int.sub c0q.1 (Int.ofNat e4e), c0q.2)
  let th2 := Nat.mul 2 (Nat.mul at0 hPN)
  let c1q := ivMulSignedNat1 (Nat.div th2 S) (Nat.div (Nat.add th2 Sm1) S) (!negT) aIv
  let hSq := Nat.mul hPN hPN
  let c2q := ivMulSignedNat1 (Nat.div hSq S) (Nat.div (Nat.add hSq Sm1) S) false aIv
  (ivAdd ep.1 c0q', ivAdd ep.2.1 c1q, ivAdd ep.2.2.1 c2q, ep.2.2.2.1, ep.2.2.2.2)

private def hkNearPoly4 (ep : Poly4) (wNeg : Bool) (wLo wHi at0 hPN : Nat) (negT : Bool) : Poly4 :=
  let rMax := Nat.add at0 hPN
  let lg := logDivBiased rMax S
  let coeffIv := ivOfBiasedDiv (Nat.div lg.1 2) (Nat.div (Nat.add lg.2 1) 2) BIAS_34 1
  let e4e := Nat.div (Nat.add (Nat.mul (Nat.mul wHi (Nat.mul rMax rMax)) INV_4E_NUM) DEN_4E_S2m1) DEN_4E_S2
  hkNearPoly4Aux ep wNeg wLo wHi at0 hPN negT coeffIv e4e

private lemma hDen4e_pos : 0 < DEN_4E_S2 := by decide
private lemma hDen4e_m1 : DEN_4E_S2m1 = Nat.sub DEN_4E_S2 1 := by decide
private lemma hDen4e_eq : (DEN_4E_S2 : ℝ) = 10000000000 * (S : ℝ) ^ 2 := by
  have h : DEN_4E_S2 = 10000000000 * (S * S) := by decide
  have hR' : (DEN_4E_S2 : ℝ) = 10000000000 * ((S : ℝ) * (S : ℝ)) := by exact_mod_cast h
  rw [hR']; ring
private lemma hB34_eq : (BIAS_34 : ℝ) = (LOG_BIAS : ℝ) / 2 + (3 / 4 : ℝ) * (S : ℝ) := by
  have h : 4 * BIAS_34 = 2 * LOG_BIAS + 3 * S := by decide
  have hR' : (4 : ℝ) * (BIAS_34 : ℝ) = 2 * (LOG_BIAS : ℝ) + 3 * (S : ℝ) := by exact_mod_cast h
  linarith

private lemma hcoeff_near_helper {a b : ℕ} {L : ℝ}
    (h1 : (a : ℝ) - (LOG_BIAS : ℝ) ≤ (S : ℝ) * L)
    (h2 : (S : ℝ) * L ≤ (b : ℝ) - (LOG_BIAS : ℝ)) :
    InIv ((1 / 2 : ℝ) * L - 3 / 4) (ivOfBiasedDiv (Nat.div a 2) (Nat.div (Nat.add b 1) 2) BIAS_34 1) := by
  have hB34 := hB34_eq
  refine ivOfBiasedDiv_spec (by norm_num) ?_ ?_
  · have hfl : ((Nat.div a 2 : ℕ) : ℝ) ≤ (a : ℝ) / 2 := Nat.cast_div_le
    rw [hB34]; simp only [Nat.cast_one, one_mul]; linarith only [hfl, h1]
  · have hcl : (b : ℝ) / 2 ≤ ((Nat.div (Nat.add b 1) 2 : ℕ) : ℝ) := by
      have hR' : (b : ℝ) ≤ ((Nat.div (Nat.add b 1) 2 : ℕ) : ℝ) * 2 := by
        exact_mod_cast (show b ≤ ((b + 1) / 2) * 2 by omega)
      linarith only [hR']
    rw [hB34]; simp only [Nat.cast_one, one_mul]; linarith only [hcl, h2]

private lemma logDivBiased_near_coeff {rMax : ℕ} (hrPos : 0 < rMax) (hrLe : rMax ≤ 2 * S) :
    InIv ((1 / 2 : ℝ) * Real.log ((rMax : ℝ) / S) - 3 / 4)
      (ivOfBiasedDiv (Nat.div (logDivBiased rMax S).1 2) (Nat.div (Nat.add (logDivBiased rMax S).2 1) 2) BIAS_34 1) := by
  have hS128 : S ≤ 2 ^ 128 := by decide
  have h2_128 : 2 < 2 ^ 128 := by decide
  have hrLt : rMax < S * 2 ^ 128 := lt_of_le_of_lt hrLe (by rw [mul_comm S]; exact Nat.mul_lt_mul_of_pos_right h2_128 S_pos)
  have hlgS : ((logDivBiased rMax S).1 : ℝ) - (LOG_BIAS : ℝ) ≤ (S : ℝ) * Real.log ((rMax : ℝ) / S) ∧
      (S : ℝ) * Real.log ((rMax : ℝ) / S) ≤ ((logDivBiased rMax S).2 : ℝ) - (LOG_BIAS : ℝ) :=
    AuxCommon.logDivBiased_sound hrPos S_pos hrLt (hS128.trans (Nat.le_mul_of_pos_left _ hrPos))
  exact hcoeff_near_helper hlgS.1 hlgS.2

private lemma hkNear_e4e_bound {w : ℝ} {wHi rMax : ℕ} (hwHi : w ≤ (wHi : ℝ) / S) :
    (S : ℝ) * (w * (((rMax : ℝ) / S) ^ 2 / (4 * Real.exp 1))) ≤
      ((Nat.div (Nat.add (Nat.mul (Nat.mul wHi (Nat.mul rMax rMax)) INV_4E_NUM) DEN_4E_S2m1) DEN_4E_S2 : ℕ) : ℝ) := by
  set R : ℝ := (rMax : ℝ) / S
  set e4e := Nat.div (Nat.add (Nat.mul (Nat.mul wHi (Nat.mul rMax rMax)) INV_4E_NUM) DEN_4E_S2m1) DEN_4E_S2
  have hDenPos := hDen4e_pos
  have hDenm1 := hDen4e_m1
  have hDenEq := hDen4e_eq
  have h1 : w * (R ^ 2 / (4 * Real.exp 1)) ≤ ((wHi : ℝ) / S) * (R ^ 2 * ((INV_4E_NUM : ℝ) / 10000000000)) := by
    have hinv := inv_four_exp_one_le
    have hR2 : R ^ 2 / (4 * Real.exp 1) ≤ R ^ 2 * ((INV_4E_NUM : ℝ) / 10000000000) := by
      rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hinv (sq_nonneg R)
    exact mul_le_mul hwHi hR2 (by positivity) (by positivity)
  have h2 : (S : ℝ) * (((wHi : ℝ) / S) * (R ^ 2 * ((INV_4E_NUM : ℝ) / 10000000000))) =
      ((Nat.mul (Nat.mul wHi (Nat.mul rMax rMax)) INV_4E_NUM : ℕ) : ℝ) / (DEN_4E_S2 : ℝ) := by
    dsimp only [R]; rw [hDenEq]; simp only [Nat.mul_eq]; push_cast; field_simp [Sr_pos.ne']
  have h3 : ((Nat.mul (Nat.mul wHi (Nat.mul rMax rMax)) INV_4E_NUM : ℕ) : ℝ) / (DEN_4E_S2 : ℝ) ≤ (e4e : ℝ) := by
    dsimp only [e4e]; rw [hDenm1]
    have hdR : (0 : ℝ) < (DEN_4E_S2 : ℝ) := by exact_mod_cast hDenPos
    rw [div_le_iff₀ hdR]
    exact_mod_cast nat_div_ceil_mul_le (a := wHi * (rMax * rMax) * INV_4E_NUM) hDenPos
  have hm := mul_le_mul_of_nonneg_left h1 Sr_pos.le
  linarith only [hm, h2, h3]

private lemma hkFactStep4_near_aux {fE : ℝ → ℝ} {ep : Poly4} {w : ℝ} {wNeg : Bool} {wLo wHi : ℕ}
    {eS mP : Int} {hPN : ℕ} (negT : Bool) (at0 : ℕ) (coeffIv : Iv) (e4e : ℕ)
    (hE : Poly4LowerOn (fun _ => True) fE ((mP : ℝ) / S) ((hPN : ℝ) / S) ep)
    (hw : InSNat w (wNeg, wLo, wHi))
    (hhPN : 0 < hPN)
    (htSign : ((eS - mP : Int) : ℝ) / S = (if negT then -((at0 : ℝ) / S) else (at0 : ℝ) / S))
    (htAbs : |((eS - mP : Int) : ℝ) / S| = (at0 : ℝ) / S)
    (hcoeff : InIv ((1 / 2 : ℝ) * Real.log (((Nat.add at0 hPN : ℕ) : ℝ) / S) - 3 / 4) coeffIv)
    (he4e : wNeg = false → (S : ℝ) * (w * ((((Nat.add at0 hPN : ℕ) : ℝ) / S) ^ 2 / (4 * Real.exp 1))) ≤ (e4e : ℝ)) :
    Poly4LowerOn (fun _ => True) (fun x => fE x + w * Trace86.Hk ((eS : ℝ) / S - x)) ((mP : ℝ) / S) ((hPN : ℝ) / S)
      (hkNearPoly4Aux ep wNeg wLo wHi at0 hPN negT coeffIv e4e) := by
  set t0 : ℝ := ((eS - mP : Int) : ℝ) / S
  set h : ℝ := (hPN : ℝ) / S
  have hh0 : 0 < h := div_pos (by exact_mod_cast hhPN) Sr_pos
  have hsub_eq : ∀ u : ℝ, (eS : ℝ) / S - ((mP : ℝ) / S + h * u) = t0 - h * u := fun u => by dsimp [t0, h]; push_cast; ring
  set rMax := Nat.add at0 hPN
  have hrPos : 0 < rMax := by change 0 < at0 + hPN; omega
  set R : ℝ := (rMax : ℝ) / S
  have hR_pos : 0 < R := div_pos (by exact_mod_cast hrPos) Sr_pos
  have hR_eq : R = |t0| + h := by
    dsimp [R, h]; rw [htAbs]; have : (rMax : ℝ) = (at0 : ℝ) + (hPN : ℝ) := by change ((at0 + hPN : ℕ) : ℝ) = _; push_cast; rfl
    rw [this, add_div]
  set coeff : ℝ := (1 / 2 : ℝ) * Real.log R - 3 / 4
  have hwAbs_lo_hi : ∃ p : ℝ, 0 ≤ p ∧ (wLo : ℝ) / S ≤ p ∧ p ≤ (wHi : ℝ) / S ∧ w = (if wNeg then -p else p) := by
    cases wNeg with
    | false =>
      refine ⟨w, ?_, ?_, ?_, by simp⟩
      · have hsw : (0 : ℝ) ≤ (S : ℝ) * w := (Nat.cast_nonneg wLo).trans hw.1
        exact nonneg_of_mul_nonneg_right hsw Sr_pos
      · rw [div_le_iff₀ Sr_pos, mul_comm]; exact hw.1
      · rw [le_div_iff₀ Sr_pos, mul_comm]; exact hw.2
    | true =>
      refine ⟨-w, ?_, ?_, ?_, by simp⟩
      · have hsw : (S : ℝ) * w ≤ 0 := hw.2.trans (by linarith only [Nat.cast_nonneg (α := ℝ) wLo])
        nlinarith only [hsw, Sr_pos]
      · rw [div_le_iff₀ Sr_pos]; linarith only [hw.2]
      · rw [le_div_iff₀ Sr_pos]; linarith only [hw.1]
  obtain ⟨pw, hpw0, hpwLo, hpwHi, hwEq⟩ := hwAbs_lo_hi
  set aVal : ℝ := w * coeff
  set aIv := ivMulSignedNat1 wLo wHi wNeg coeffIv
  have haIv : InIv aVal aIv := by rw [show aVal = (if wNeg then -pw else pw) * coeff by rw [← hwEq]]; exact ivMulSignedNat1_spec hcoeff hpw0 hpwLo hpwHi
  have ht0Sq_bnd := nat_div_ceil_S (a := Nat.mul at0 at0)
  have ht0Sq_eq : t0 ^ 2 = ((Nat.mul at0 at0 : ℕ) : ℝ) / (S : ℝ) ^ 2 := by
    rw [← sq_abs t0, htAbs]; simp only [Nat.mul_eq]; push_cast; ring
  have hc0q : InIv (t0 ^ 2 * aVal) (ivMulSignedNat1 (Nat.div (Nat.mul at0 at0) S) (Nat.div (Nat.add (Nat.mul at0 at0) Sm1) S) false aIv) := by
    simpa only [Bool.false_eq_true, ↓reduceIte] using
      ivMulSignedNat1_spec (neg := false) haIv (sq_nonneg t0) (by rw [ht0Sq_eq]; exact ht0Sq_bnd.1) (by rw [ht0Sq_eq]; exact ht0Sq_bnd.2)
  have hth2_bnd := nat_div_ceil_S (a := Nat.mul 2 (Nat.mul at0 hPN))
  have hth2_eq : 2 * |t0| * h = ((Nat.mul 2 (Nat.mul at0 hPN) : ℕ) : ℝ) / (S : ℝ) ^ 2 := by
    rw [htAbs]; dsimp only [h]; simp only [Nat.mul_eq]; push_cast; ring
  have hth2_sign : -2 * t0 * h = (if !negT then -(2 * |t0| * h) else (2 * |t0| * h)) := by
    rw [htAbs, htSign]
    cases negT with
    | false => simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte]; ring
    | true => simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; ring
  have hc1q : InIv ((-2 * t0 * h) * aVal) (ivMulSignedNat1 (Nat.div (Nat.mul 2 (Nat.mul at0 hPN)) S)
      (Nat.div (Nat.add (Nat.mul 2 (Nat.mul at0 hPN)) Sm1) S) (!negT) aIv) := by
    rw [hth2_sign]
    exact ivMulSignedNat1_spec haIv (by positivity) (by rw [hth2_eq]; exact hth2_bnd.1) (by rw [hth2_eq]; exact hth2_bnd.2)
  have hhSq_bnd := nat_div_ceil_S (a := Nat.mul hPN hPN)
  have hhSq_eq : h ^ 2 = ((Nat.mul hPN hPN : ℕ) : ℝ) / (S : ℝ) ^ 2 := by
    dsimp only [h]; simp only [Nat.mul_eq]; push_cast; ring
  have hc2q : InIv (h ^ 2 * aVal) (ivMulSignedNat1 (Nat.div (Nat.mul hPN hPN) S) (Nat.div (Nat.add (Nat.mul hPN hPN) Sm1) S) false aIv) := by
    simpa only [Bool.false_eq_true, ↓reduceIte] using
      ivMulSignedNat1_spec (neg := false) haIv (sq_nonneg h) (by rw [hhSq_eq]; exact hhSq_bnd.1) (by rw [hhSq_eq]; exact hhSq_bnd.2)
  intro u hu _
  obtain ⟨e0, e1, e2, e3, e4, he0, he1, he2, he3, he4, hEle⟩ := hE u hu trivial
  have ht_le_R : |t0 - h * u| ≤ R := by
    have hhu : |h * u| ≤ h := by rw [abs_mul, abs_of_pos hh0]; exact mul_le_of_le_one_right hh0.le hu
    have htri : |t0 - h * u| ≤ |t0| + |h * u| := abs_sub t0 (h * u)
    linarith only [hhu, htri, hR_eq]
  have hqb := Hk_near_quad_bounds hR_pos ht_le_R
  have hquad_id : aVal * (t0 - h * u) ^ 2 = t0 ^ 2 * aVal + ((-2 * t0 * h) * aVal) * u + (h ^ 2 * aVal) * u ^ 2 := by ring
  have hcoeff_eq : (1 / 2 : ℝ) * (t0 - h * u) ^ 2 * (Real.log R - 3 / 2) = coeff * (t0 - h * u) ^ 2 := by dsimp [coeff]; ring
  cases wNeg with
  | true =>
    unfold hkNearPoly4Aux; dsimp only
    have hw_le0 : w ≤ 0 := by rw [hwEq]; simp; linarith only [hpw0]
    have hlow : aVal * (t0 - h * u) ^ 2 ≤ w * Trace86.Hk (t0 - h * u) := by
      dsimp [aVal]; rw [mul_assoc, ← hcoeff_eq]; exact mul_le_mul_of_nonpos_left hqb.2 hw_le0
    refine ⟨e0 + t0 ^ 2 * aVal, e1 + (-2 * t0 * h) * aVal, e2 + h ^ 2 * aVal, e3, e4,
      InIv_add he0 hc0q, InIv_add he1 hc1q, InIv_add he2 hc2q, he3, he4, ?_⟩
    rw [hsub_eq u]; linarith only [hEle, hlow, hquad_id]
  | false =>
    unfold hkNearPoly4Aux; dsimp only
    have hw_ge0 : 0 ≤ w := by rw [hwEq]; simp; exact hpw0
    have hlow : aVal * (t0 - h * u) ^ 2 - w * (R ^ 2 / (4 * Real.exp 1)) ≤ w * Trace86.Hk (t0 - h * u) := by
      have hm := mul_le_mul_of_nonneg_left hqb.1 hw_ge0
      dsimp [aVal]; rw [hcoeff_eq] at hm; linarith only [hm]
    have he4e_ge : (S : ℝ) * (w * (R ^ 2 / (4 * Real.exp 1))) ≤ (e4e : ℝ) := he4e rfl
    have hc0q' : InIv (t0 ^ 2 * aVal - w * (R ^ 2 / (4 * Real.exp 1)))
        (Int.sub (ivMulSignedNat1 (Nat.div (Nat.mul at0 at0) S) (Nat.div (Nat.add (Nat.mul at0 at0) Sm1) S) false aIv).1 (Int.ofNat e4e),
         (ivMulSignedNat1 (Nat.div (Nat.mul at0 at0) S) (Nat.div (Nat.add (Nat.mul at0 at0) Sm1) S) false aIv).2) := by
      rcases hc0q with ⟨h1, h2⟩
      have hnonneg : 0 ≤ (S : ℝ) * (w * (R ^ 2 / (4 * Real.exp 1))) := by positivity
      have hSsub : (S : ℝ) * (t0 ^ 2 * aVal - w * (R ^ 2 / (4 * Real.exp 1))) = (S : ℝ) * (t0 ^ 2 * aVal) - (S : ℝ) * (w * (R ^ 2 / (4 * Real.exp 1))) := by ring
      refine ⟨?_, ?_⟩
      · change ((_ - (e4e : ℤ) : ℤ) : ℝ) ≤ (S : ℝ) * (t0 ^ 2 * aVal - w * (R ^ 2 / (4 * Real.exp 1)))
        push_cast; linarith only [h1, he4e_ge, hSsub]
      · linarith only [h2, hnonneg, hSsub]
    refine ⟨e0 + (t0 ^ 2 * aVal - w * (R ^ 2 / (4 * Real.exp 1))), e1 + (-2 * t0 * h) * aVal, e2 + h ^ 2 * aVal, e3, e4,
      InIv_add he0 hc0q', InIv_add he1 hc1q, InIv_add he2 hc2q, he3, he4, ?_⟩
    rw [hsub_eq u]; linarith only [hEle, hlow, hquad_id]

private lemma hkFactStep4_near_sound {fE : ℝ → ℝ} {ep : Poly4} {w : ℝ} {wNeg : Bool} {wLo wHi : ℕ}
    {eS mP : Int} {hPN : ℕ} (negT : Bool) (at0 : ℕ)
    (hE : Poly4LowerOn (fun _ => True) fE ((mP : ℝ) / S) ((hPN : ℝ) / S) ep)
    (hw : InSNat w (wNeg, wLo, wHi))
    (hhPN : 0 < hPN) (hhHalf : 2 * hPN ≤ S)
    (htSign : ((eS - mP : Int) : ℝ) / S = (if negT then -((at0 : ℝ) / S) else (at0 : ℝ) / S))
    (htAbs : |((eS - mP : Int) : ℝ) / S| = (at0 : ℝ) / S)
    (hfar : Nat.ble (Nat.add (Nat.mul 23 hPN) 1) (Nat.mul 20 at0) = false) :
    Poly4LowerOn (fun _ => True) (fun x => fE x + w * Trace86.Hk ((eS : ℝ) / S - x)) ((mP : ℝ) / S) ((hPN : ℝ) / S)
      (hkNearPoly4 ep wNeg wLo wHi at0 hPN negT) := by
  have hnearN : 20 * at0 ≤ 23 * hPN := by
    by_contra hc; have h1 : (23 * hPN + 1).ble (20 * at0) = true := Nat.ble_eq.mpr (by omega)
    change (23 * hPN + 1).ble (20 * at0) = false at hfar; rw [hfar] at h1; cases h1
  have hrPos : 0 < Nat.add at0 hPN := by change 0 < at0 + hPN; omega
  have hrLe : Nat.add at0 hPN ≤ 2 * S := by change at0 + hPN ≤ 2 * S; omega
  refine hkFactStep4_near_aux negT at0 _ _ hE hw hhPN htSign htAbs (logDivBiased_near_coeff hrPos hrLe) ?_
  intro hwf
  rw [hwf] at hw
  have hwHi' : w ≤ (wHi : ℝ) / S := by rw [le_div_iff₀ Sr_pos, mul_comm]; exact hw.2
  exact hkNear_e4e_bound hwHi'

theorem hkFactStep4_sound {fAcc : ℝ → ℝ} {acc : HkAcc4} {w : ℝ} {wNeg : Bool} {wLo wHi : ℕ}
    {eS mP : Int} {hPN : ℕ}
    (hacc : HkAcc4Valid fAcc ((mP : ℝ) / S) hPN acc)
    (hw : InSNat w (wNeg, wLo, wHi))
    (hhPN : 0 < hPN) (hhHalf : 2 * hPN ≤ S)
    (hbnd : (eS - mP).natAbs ≤ 16 * S) :
    HkAcc4Valid (fun x => fAcc x + w * Trace86.Hk ((eS : ℝ) / S - x)) ((mP : ℝ) / S) hPN
      (hkFactStep4 acc wNeg wLo wHi eS mP hPN) := by
  obtain ⟨fE, fM, hfeq, hE, hM⟩ := hacc
  obtain ⟨_, htSign, htAbs⟩ := int_abs_sign4' (eS - mP)
  delta hkFactStep4; dsimp only
  cases hsub : Int.sub eS mP with
  | ofNat v =>
    have hsub' : eS - mP = (v : ℤ) := hsub
    rw [hsub'] at htSign htAbs; dsimp only at htSign htAbs ⊢
    cases hfar : Nat.ble (Nat.add (Nat.mul 23 hPN) 1) (Nat.mul 20 v) with
    | true =>
      dsimp only
      exact ⟨fE, fun x => fM x + w * Trace86.Hk ((eS : ℝ) / S - x), fun x => by dsimp only; rw [hfeq x]; ring, hE,
        hkFactStep4_far_sound hM hw hhPN hhHalf hbnd false v (by rw [hsub']; exact (Int.natAbs_natCast v).symm) (by simp [hsub']) (by simpa [hsub'] using htAbs) hfar⟩
    | false =>
      dsimp only
      exact ⟨fun x => fE x + w * Trace86.Hk ((eS : ℝ) / S - x), fM, fun x => by dsimp only; rw [hfeq x]; ring,
        hkFactStep4_near_sound (eS := eS) false v hE hw hhPN hhHalf (by rw [hsub']; simp) (by simpa [hsub'] using htAbs) hfar, hM⟩
  | negSucc v =>
    have hsub' : eS - mP = Int.negSucc v := hsub
    rw [hsub'] at htSign htAbs; dsimp only at htSign htAbs ⊢
    cases hfar : Nat.ble (Nat.add (Nat.mul 23 hPN) 1) (Nat.mul 20 (Nat.add v 1)) with
    | true =>
      dsimp only
      exact ⟨fE, fun x => fM x + w * Trace86.Hk ((eS : ℝ) / S - x), fun x => by dsimp only; rw [hfeq x]; ring, hE,
        hkFactStep4_far_sound hM hw hhPN hhHalf hbnd true (Nat.add v 1) (by rw [hsub']; rfl) (by simpa [hsub'] using htSign) (by simpa [hsub'] using htAbs) hfar⟩
    | false =>
      dsimp only
      exact ⟨fun x => fE x + w * Trace86.Hk ((eS : ℝ) / S - x), fM, fun x => by dsimp only; rw [hfeq x]; ring,
        hkFactStep4_near_sound (eS := eS) true (Nat.add v 1) hE hw hhPN hhHalf (by simpa [hsub'] using htSign) (by simpa [hsub'] using htAbs) hfar, hM⟩

theorem hkFactStep4Jump_sound {fAcc : ℝ → ℝ} {acc : HkAcc4} {sLR sRR : ℝ} {sL sR : Iv}
    {eS mP : Int} {hPN : ℕ}
    (hacc : HkAcc4Valid fAcc ((mP : ℝ) / S) hPN acc)
    (hsL : InIv sLR sL) (hsR : InIv sRR sR)
    (hhPN : 0 < hPN) (hhHalf : 2 * hPN ≤ S)
    (hbnd : (eS - mP).natAbs ≤ 16 * S) :
    HkAcc4Valid (fun x => fAcc x + (-2 : ℝ) * (sRR - sLR) * Trace86.Hk ((eS : ℝ) / S - x))
      ((mP : ℝ) / S) hPN (hkFactStep4Jump acc sL sR eS mP hPN) := by
  have hj : InIv (sRR - sLR) (Int.sub sR.1 sL.2, Int.sub sR.2 sL.1) := InIv_sub hsR hsL
  have hwIv : InIv ((-2 : ℝ) * (sRR - sLR)) (ivScaleInt (Int.sub sR.1 sL.2, Int.sub sR.2 sL.1) (-2)) := by
    simpa using InIv_scaleInt (-2) hj
  have hbnd2 : (eS - mP).natAbs < S * 2 ^ 128 := by
    have h16 : 16 < 2 ^ 128 := by decide
    exact lt_of_le_of_lt hbnd (by rw [mul_comm S]; exact Nat.mul_lt_mul_of_pos_right h16 S_pos)
  unfold hkFactStep4Jump; dsimp only
  cases hj1 : Int.sub sR.1 sL.2 with
  | ofNat a =>
    cases hj2 : Int.sub sR.2 sL.1 with
    | ofNat b =>
      rw [hj1, hj2] at hj; simp only [InIv, Int.ofNat_eq_natCast, Int.cast_natCast] at hj
      have hwS : InSNat ((-2 : ℝ) * (sRR - sLR)) (true, Nat.mul 2 a, Nat.mul 2 b) := by
        simp only [InSNat, Nat.mul_eq]; push_cast
        exact ⟨by linarith [hj.2], by linarith [hj.1]⟩
      exact hkFactStep4_sound hacc hwS hhPN hhHalf hbnd
    | negSucc b =>
      rw [hj1, hj2] at hwIv
      obtain ⟨fE, fM, hfeq, hE, hM⟩ := hacc
      exact ⟨fun x => fE x + (-2 : ℝ) * (sRR - sLR) * Trace86.Hk ((eS : ℝ) / S - x), fM, fun x => by dsimp only; rw [hfeq x]; ring,
        Poly4LowerOn_addPoly3 hE (Poly3Encl_mulIv hwIv (hkDeg3FastCore_sound hhPN hhHalf rfl rfl rfl rfl rfl hbnd2)).toLowerOn, hM⟩
  | negSucc a =>
    cases hj2 : Int.sub sR.2 sL.1 with
    | ofNat b =>
      rw [hj1, hj2] at hwIv
      obtain ⟨fE, fM, hfeq, hE, hM⟩ := hacc
      exact ⟨fun x => fE x + (-2 : ℝ) * (sRR - sLR) * Trace86.Hk ((eS : ℝ) / S - x), fM, fun x => by dsimp only; rw [hfeq x]; ring,
        Poly4LowerOn_addPoly3 hE (Poly3Encl_mulIv hwIv (hkDeg3FastCore_sound hhPN hhHalf rfl rfl rfl rfl rfl hbnd2)).toLowerOn, hM⟩
    | negSucc b =>
      rw [hj1, hj2] at hj; dsimp only [InIv] at hj
      have hwS : InSNat ((-2 : ℝ) * (sRR - sLR)) (false, Nat.mul 2 (Nat.add b 1), Nat.mul 2 (Nat.add a 1)) := by
        simp only [InSNat, Nat.mul_eq, Nat.add_eq, Int.cast_negSucc] at hj ⊢; push_cast at hj ⊢
        exact ⟨by linarith [hj.2], by linarith [hj.1]⟩
      exact hkFactStep4_sound hacc hwS hhPN hhHalf hbnd

private lemma evalRunHkLoopFact4_sound {N : ℕ} {e G : ℕ → ℝ}
    {getKnot : Nat → Int} {getHeight getSlope : Nat → Iv} {getKS : Nat → Int × Iv}
    (hD : DataValid N e G getKnot getHeight getSlope)
    (hKS : ∀ i ≤ N, (getKS i).1 = getKnot i ∧ (getKS i).2 = getSlope i)
    {mP : Int} {hPN r1 : ℕ}
    (hhPN : 0 < hPN) (hhHalf : 2 * hPN ≤ S) (hmPbnd : mP.natAbs ≤ 8 * S)
    (hr1N : r1 ≤ N) :
    ∀ (n i : ℕ) (sLR : ℝ) (sL : Iv) (fAcc : ℝ → ℝ) (acc : HkAcc4),
      i + n ≤ r1 + 1 → InIv sLR sL →
      HkAcc4Valid fAcc ((mP : ℝ) / S) hPN acc →
      HkAcc4Valid (fun x => fAcc x + ∑ j ∈ Finset.range n,
          (-2 : ℝ) * ((if i + j < r1 then Trace86.slope e G (i + j) else 0) -
                      (if j = 0 then sLR else Trace86.slope e G (i + j - 1))) *
          Trace86.Hk (e (i + j) - x))
        ((mP : ℝ) / S) hPN (evalRunHkLoopFact4 getKS mP hPN r1 n i sL acc) := by
  intro n
  induction n with
  | zero =>
    intro i sLR sL fAcc acc _ _ hacc
    simpa [evalRunHkLoopFact4] using hacc
  | succ n ih =>
    intro i sLR sL fAcc acc hle hsL hacc
    unfold evalRunHkLoopFact4; dsimp only
    have hiN : i ≤ N := by omega
    have hks := hKS i hiN
    set sRR : ℝ := if i < r1 then Trace86.slope e G i else 0
    set sR : Iv := match Nat.ble (Nat.add i 1) r1 with | true => (getKS i).2 | false => ivZero
    have hsR : InIv sRR sR := by
      dsimp only [sR]
      cases hlt : Nat.ble (Nat.add i 1) r1 with
      | true =>
        have hi_lt : i < r1 := by have := Nat.ble_eq.mp hlt; change i + 1 ≤ r1 at this; omega
        dsimp [sRR]; rw [ite_eq_left hi_lt, hks.2]; exact hD.2.2.2.2.2.2.2 i (lt_of_lt_of_le hi_lt hr1N)
      | false =>
        have hi_ge : ¬ i < r1 := by
          intro hc; have h1 : (i + 1).ble r1 = true := Nat.ble_eq.mpr (by omega)
          change (i + 1).ble r1 = false at hlt; rw [hlt] at h1; cases h1
        dsimp [sRR]; rw [ite_eq_right hi_ge]; exact InIv_zero
    have hbnd : ((getKS i).1 - mP).natAbs ≤ 16 * S := by
      have hSI : SI = (S : Int) := rfl
      rw [hks.1]; have hk := hD.2.2.2.2.2.1 i hiN; have hk1 := hk.1; have hk2 := hk.2; omega
    have hstep0 := hkFactStep4Jump_sound hacc hsL hsR hhPN hhHalf hbnd
    have hstep : HkAcc4Valid (fun x => fAcc x + (-2 : ℝ) * (sRR - sLR) * Trace86.Hk (e i - x))
        ((mP : ℝ) / S) hPN (hkFactStep4Jump acc sL sR (getKS i).1 mP hPN) := by
      have heEq : ((getKS i).1 : ℝ) / S = e i := by rw [hks.1, ← hD.2.2.2.2.1 i hiN]
      simpa only [heEq] using hstep0
    have hrec := ih (Nat.add i 1) sRR sR _ _ (by change i + 1 + n ≤ r1 + 1; omega) hsR hstep
    convert hrec using 1
    · funext x
      rw [Finset.sum_range_succ']
      have h0 : i + 0 = i := Nat.add_zero i
      simp only [h0, ↓reduceIte, Nat.succ_ne_zero, add_assoc]
      have hcong : ∑ j ∈ Finset.range n,
          (-2 : ℝ) * ((if Nat.add i 1 + j < r1 then Trace86.slope e G (Nat.add i 1 + j) else 0) -
            (if j = 0 then sRR else Trace86.slope e G (Nat.add i 1 + j - 1))) * Trace86.Hk (e (Nat.add i 1 + j) - x) =
          ∑ j ∈ Finset.range n,
          (-2 : ℝ) * ((if i + (j + 1) < r1 then Trace86.slope e G (i + (j + 1)) else 0) -
            Trace86.slope e G (i + (j + 1) - 1)) * Trace86.Hk (e (i + (j + 1)) - x) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjn : j < n := Finset.mem_range.mp hj
        have hidx : Nat.add i 1 + j = i + (j + 1) := by change i + 1 + j = i + (j + 1); omega
        rw [hidx]
        by_cases hj0 : j = 0
        · subst hj0
          have hi_lt : i < r1 := by omega
          dsimp [sRR]; simp only [hi_lt, ↓reduceIte]
        · rw [ite_eq_right hj0]
      rw [hcong]; dsimp [sRR]; ring
    · rfl

theorem evalRunsLoopFact4_sound {N : ℕ} {e G : ℕ → ℝ}
    {getKnot : Nat → Int} {getHeight getSlope : Nat → Iv} {getKS : Nat → Int × Iv}
    (hD : DataValid N e G getKnot getHeight getSlope)
    (hKS : ∀ i ≤ N, (getKS i).1 = getKnot i ∧ (getKS i).2 = getSlope i)
    {mP : Int} {hPN hSq h3 h4 : ℕ}
    (hhPN : 0 < hPN) (hhHalf : 2 * hPN ≤ S)
    (hhSq : hSq = Nat.mul hPN hPN) (hh3 : h3 = Nat.mul hSq hPN) (hh4 : h4 = Nat.mul hSq hSq)
    (hmPbnd : mP.natAbs ≤ 8 * S) :
    ∀ (runs : List (Nat × Nat)) (fHk fHd : ℝ → ℝ) (hkA : HkAcc4) (hdA : HdAcc4),
      HkAcc4Valid fHk ((mP : ℝ) / S) hPN hkA →
      HdAcc4Valid fHd ((mP : ℝ) / S) hPN hdA →
      (evalRunsLoopFact4 getKS getHeight mP hPN hSq h3 h4 N runs hkA hdA).1 = true →
      ∃ fHk' fHd' : ℝ → ℝ,
        (∀ x, fHk' x + fHd' x = fHk x + fHd x + runsNegTwoPot e G runs x) ∧
        HkAcc4Valid fHk' ((mP : ℝ) / S) hPN (evalRunsLoopFact4 getKS getHeight mP hPN hSq h3 h4 N runs hkA hdA).2.1 ∧
        HdAcc4Valid fHd' ((mP : ℝ) / S) hPN (evalRunsLoopFact4 getKS getHeight mP hPN hSq h3 h4 N runs hkA hdA).2.2 := by
  intro runs
  induction runs with
  | nil =>
    intro fHk fHd hkA hdA hHk hHd _
    exact ⟨fHk, fHd, fun x => by simp [runsNegTwoPot], hHk, hHd⟩
  | cons rr rest ih =>
    intro fHk fHd hkA hdA hHk hHd hok
    rcases rr with ⟨r0, r1⟩
    unfold evalRunsLoopFact4 at hok ⊢; dsimp only at hok ⊢
    cases hcond : ((Nat.beq r0 0 || Nat.ble (Nat.add hPN 1) (Int.sub (getKS r0).1 mP).natAbs) &&
        (Nat.ble N r1 || Nat.ble (Nat.add hPN 1) (Int.sub (getKS r1).1 mP).natAbs) &&
        Nat.ble (Nat.add r0 1) r1 && Nat.ble r1 N) with
    | false => rw [hcond] at hok; cases hok
    | true =>
      rw [hcond] at hok; dsimp only at hok ⊢
      let k0 := (getKS r0).1; let k1 := (getKS r1).1
      simp only [Bool.and_eq_true] at hcond
      obtain ⟨⟨⟨hokA, hokB⟩, h01_b⟩, h1N_b⟩ := hcond
      have h01 : r0 < r1 := by have := Nat.ble_eq.mp h01_b; change r0 + 1 ≤ r1 at this; omega
      have h1N : r1 ≤ N := Nat.ble_eq.mp h1N_b
      have h0N : r0 ≤ N := le_trans h01.le h1N
      have hk0_eq : k0 = getKnot r0 := (hKS r0 h0N).1
      have hk1_eq : k1 = getKnot r1 := (hKS r1 h1N).1
      have hbnd0 : (k0 - mP).natAbs ≤ 16 * S := by have hSI : SI = (S : Int) := rfl; rw [hk0_eq]; have hk := hD.2.2.2.2.2.1 r0 h0N; have hk1 := hk.1; have hk2 := hk.2; omega
      have hbnd1 : (k1 - mP).natAbs ≤ 16 * S := by have hSI : SI = (S : Int) := rfl; rw [hk1_eq]; have hk := hD.2.2.2.2.2.1 r1 h1N; have hk1 := hk.1; have hk2 := hk.2; omega
      let hd1 := match Nat.ble (Nat.add r1 1) N with
        | true =>
          let h1 := getHeight r1
          match h1.1, h1.2 with
          | Int.ofNat a, Int.ofNat b => hdFactStep4 hdA true (Nat.mul 2 a) (Nat.mul 2 b) k1 mP hPN
          | _, _ => hdFactStep4Iv hdA (ivScaleInt h1 (-2)) k1 mP hPN hSq h3 h4
        | false => hdA
      have hHd1 : HdAcc4Valid (fun x => fHd x + (if r1 < N then (-2 : ℝ) * G r1 * Trace86.Hd (e r1 - x) else 0))
          ((mP : ℝ) / S) hPN hd1 := by
        dsimp only [hd1]
        cases hlt1 : Nat.ble (Nat.add r1 1) N with
        | false =>
          have hge : ¬ r1 < N := by
            intro hc; have h1 : (r1 + 1).ble N = true := Nat.ble_eq.mpr (by omega)
            change (r1 + 1).ble N = false at hlt1; rw [hlt1] at h1; cases h1
          simpa [ite_eq_right hge] using hHd
        | true =>
          have hr1_lt : r1 < N := by have := Nat.ble_eq.mp hlt1; change r1 + 1 ≤ N at this; omega
          have hsep1 : hPN < (k1 - mP).natAbs := by
            simp only [Bool.or_eq_true] at hokB
            rcases hokB with hge | hd1b
            · have := Nat.ble_eq.mp hge; omega
            · have := Nat.ble_eq.mp hd1b; change hPN + 1 ≤ (k1 - mP).natAbs at this; omega
          have hG1 := hD.2.2.2.2.2.2.1 r1 h1N
          have hke1 : ((k1 : ℝ) / S) = e r1 := by rw [hk1_eq, hD.2.2.2.2.1 r1 h1N]
          dsimp only; simp only [hr1_lt, ↓reduceIte]
          cases hg1a : (getHeight r1).1 with
          | ofNat a =>
            cases hg1b : (getHeight r1).2 with
            | ofNat b =>
              dsimp only
              unfold InIv at hG1; rw [hg1a, hg1b] at hG1; simp only [Int.ofNat_eq_natCast, Int.cast_natCast] at hG1
              have hwS : InSNat ((-2 : ℝ) * G r1) (true, Nat.mul 2 a, Nat.mul 2 b) := by
                simp only [InSNat, Nat.mul_eq]; push_cast; exact ⟨by linarith [hG1.2], by linarith [hG1.1]⟩
              have hs := hdFactStep4_sound hHd hwS hhPN hhHalf hsep1 hbnd1
              rwa [hke1] at hs
            | negSucc b =>
              dsimp only
              have hwIv : InIv ((-2 : ℝ) * G r1) (ivScaleInt (getHeight r1) (-2)) := by
                simpa using InIv_scaleInt (-2) hG1
              have hs := hdFactStep4Iv_sound hHd hwIv hhPN hhHalf hhSq hh3 hh4 hsep1 hbnd1
              rwa [hke1] at hs
          | negSucc a =>
            dsimp only
            have hwIv : InIv ((-2 : ℝ) * G r1) (ivScaleInt (getHeight r1) (-2)) := by
              simpa using InIv_scaleInt (-2) hG1
            have hs := hdFactStep4Iv_sound hHd hwIv hhPN hhHalf hhSq hh3 hh4 hsep1 hbnd1
            rwa [hke1] at hs
      have hHd2 : HdAcc4Valid (fun x => fHd x + (if r1 < N then (-2 : ℝ) * G r1 * Trace86.Hd (e r1 - x) else 0) +
          (if 0 < r0 then (2 : ℝ) * G r0 * Trace86.Hd (e r0 - x) else 0)) ((mP : ℝ) / S) hPN
          (match Nat.ble 1 r0 with
           | true =>
             let h0 := getHeight r0
             match h0.1, h0.2 with
             | Int.ofNat a, Int.ofNat b => hdFactStep4 hd1 false (Nat.mul 2 a) (Nat.mul 2 b) k0 mP hPN
             | _, _ => hdFactStep4Iv hd1 (ivScaleInt h0 2) k0 mP hPN hSq h3 h4
           | false => hd1) := by
        cases hlt0 : Nat.ble 1 r0 with
        | false =>
          have hr0_0 : ¬ 0 < r0 := by
            intro hc; have h1 : (1 : ℕ).ble r0 = true := Nat.ble_eq.mpr (by omega)
            rw [hlt0] at h1; cases h1
          simpa [ite_eq_right hr0_0] using hHd1
        | true =>
          have hr0_pos : 0 < r0 := Nat.ble_eq.mp hlt0
          have hsep0 : hPN < (k0 - mP).natAbs := by
            simp only [Bool.or_eq_true] at hokA
            rcases hokA with hz | hd0b
            · have := Nat.eq_of_beq_eq_true hz; omega
            · have := Nat.ble_eq.mp hd0b; change hPN + 1 ≤ (k0 - mP).natAbs at this; omega
          have hG0 := hD.2.2.2.2.2.2.1 r0 h0N
          have hke0 : ((k0 : ℝ) / S) = e r0 := by rw [hk0_eq, hD.2.2.2.2.1 r0 h0N]
          dsimp only; simp only [hr0_pos, ↓reduceIte]
          cases hg0a : (getHeight r0).1 with
          | ofNat a =>
            cases hg0b : (getHeight r0).2 with
            | ofNat b =>
              dsimp only
              unfold InIv at hG0; rw [hg0a, hg0b] at hG0; simp only [Int.ofNat_eq_natCast, Int.cast_natCast] at hG0
              have hwS : InSNat ((2 : ℝ) * G r0) (false, Nat.mul 2 a, Nat.mul 2 b) := by
                simp only [InSNat, Nat.mul_eq]; push_cast; exact ⟨by linarith [hG0.1], by linarith [hG0.2]⟩
              have hs := hdFactStep4_sound hHd1 hwS hhPN hhHalf hsep0 hbnd0
              rwa [hke0] at hs
            | negSucc b =>
              dsimp only
              have hwIv : InIv ((2 : ℝ) * G r0) (ivScaleInt (getHeight r0) 2) := by
                simpa using InIv_scaleInt 2 hG0
              have hs := hdFactStep4Iv_sound hHd1 hwIv hhPN hhHalf hhSq hh3 hh4 hsep0 hbnd0
              rwa [hke0] at hs
          | negSucc a =>
            dsimp only
            have hwIv : InIv ((2 : ℝ) * G r0) (ivScaleInt (getHeight r0) 2) := by
              simpa using InIv_scaleInt 2 hG0
            have hs := hdFactStep4Iv_sound hHd1 hwIv hhPN hhHalf hhSq hh3 hh4 hsep0 hbnd0
            rwa [hke0] at hs
      have hHk1 := evalRunHkLoopFact4_sound hD hKS hhPN hhHalf hmPbnd h1N
        (Nat.sub (Nat.add r1 1) r0) r0 0 ivZero fHk hkA (by change r0 + (r1 + 1 - r0) ≤ r1 + 1; omega) InIv_zero hHk
      obtain ⟨fHk', fHd', hsum, hHk', hHd'⟩ := ih _ _ _ _ hHk1 hHd2 hok
      refine ⟨fHk', fHd', fun x => ?_, hHk', hHd'⟩
      rw [hsum x, runsNegTwoPot_cons]
      have hHd_neg : ∀ t : ℝ, Trace86.Hd (-t) = -Trace86.Hd t := fun t => by
        unfold Trace86.Hd; rw [Real.log_neg_eq_log]; ring
      have hHk_neg : ∀ t : ℝ, Trace86.Hk (-t) = Trace86.Hk t := fun t => by
        unfold Trace86.Hk; rw [abs_neg]; ring
      have hG_end1 : (if r1 < N then (-2 : ℝ) * G r1 * Trace86.Hd (e r1 - x) else 0) = (2 : ℝ) * G r1 * Trace86.Hd (x - e r1) := by
        split_ifs with hlt
        · rw [show e r1 - x = -(x - e r1) by ring, hHd_neg]; ring
        · have heq : r1 = N := by omega
          subst heq; rw [hD.2.2.2.1]; ring
      have hG_end0 : (if 0 < r0 then (2 : ℝ) * G r0 * Trace86.Hd (e r0 - x) else 0) = (-2 : ℝ) * G r0 * Trace86.Hd (x - e r0) := by
        split_ifs with hpos
        · rw [show e r0 - x = -(x - e r0) by ring, hHd_neg]; ring
        · have heq : r0 = 0 := by omega
          subst heq; rw [hD.2.2.1]; ring
      rw [hG_end1, hG_end0]
      have hrun := sum_integral_log_mul_pwPiece_run (G := G) hD.1 h01 h1N x
      have hsum_hk : ∑ j ∈ Finset.range (Nat.sub (Nat.add r1 1) r0),
          (-2 : ℝ) * ((if r0 + j < r1 then Trace86.slope e G (r0 + j) else 0) -
            (if j = 0 then 0 else Trace86.slope e G (r0 + j - 1))) * Trace86.Hk (e (r0 + j) - x) =
          (-2 : ℝ) * ∑ k ∈ Finset.Ico r0 (r1 + 1),
            ((if k < r1 then Trace86.slope e G k else 0) - (if r0 < k then Trace86.slope e G (k - 1) else 0)) *
            Trace86.Hk (x - e k) := by
        change ∑ j ∈ Finset.range (r1 + 1 - r0), _ = _
        rw [Finset.mul_sum, Finset.sum_Ico_eq_sum_range]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [show e (r0 + j) - x = -(x - e (r0 + j)) by ring, hHk_neg]
        by_cases hj0 : j = 0
        · subst hj0; simp; ring
        · have hlt : r0 < r0 + j := by omega
          rw [ite_eq_right hj0, ite_eq_left hlt]; ring
      rw [hsum_hk, hrun]; ring

private lemma LocalPolyEnclVar_toPoly4 {f : ℝ → ℝ} {cBaseR : ℝ} {cBase : Iv} {mP hP : Int} {L : LocalPoly}
    (hcBase : InIv cBaseR cBase) (hL : LocalPolyEnclVar f ((mP : ℝ) / S) ((hP : ℝ) / S) L) :
    Poly4LowerOn (fun _ => True) (fun x => cBaseR + x + f x) ((mP : ℝ) / S) ((hP : ℝ) / S)
      ((Int.sub (ivAdd (ivAdd cBase (mP, mP)) (L.getD 0 ivZero)).1 (sumAbsHi (L.drop 5)),
        Int.add (ivAdd (ivAdd cBase (mP, mP)) (L.getD 0 ivZero)).2 (sumAbsHi (L.drop 5))),
       ivAdd (hP, hP) (L.getD 1 ivZero), L.getD 2 ivZero, L.getD 3 ivZero, L.getD 4 ivZero) := by
  intro u hu _
  obtain ⟨c, hc, hfeq⟩ := hL u hu
  have hc0 : InIv (if 0 < L.length then c 0 else 0) (L.getD 0 ivZero) := by
    by_cases h0 : 0 < L.length
    · rw [ite_eq_left h0]; exact hc 0 h0
    · rw [ite_eq_right h0, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; exact InIv_zero
  have hc1 : InIv (if 1 < L.length then c 1 else 0) (L.getD 1 ivZero) := by
    by_cases h1 : 1 < L.length
    · rw [ite_eq_left h1]; exact hc 1 h1
    · rw [ite_eq_right h1, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; exact InIv_zero
  have hc2 : InIv (if 2 < L.length then c 2 else 0) (L.getD 2 ivZero) := by
    by_cases h2 : 2 < L.length
    · rw [ite_eq_left h2]; exact hc 2 h2
    · rw [ite_eq_right h2, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; exact InIv_zero
  have hc3 : InIv (if 3 < L.length then c 3 else 0) (L.getD 3 ivZero) := by
    by_cases h3 : 3 < L.length
    · rw [ite_eq_left h3]; exact hc 3 h3
    · rw [ite_eq_right h3, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; exact InIv_zero
  have hc4 : InIv (if 4 < L.length then c 4 else 0) (L.getD 4 ivZero) := by
    by_cases h4 : 4 < L.length
    · rw [ite_eq_left h4]; exact hc 4 h4
    · rw [ite_eq_right h4, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; exact InIv_zero
  set tailR : ℝ := ∑ j ∈ Finset.Ico 5 L.length, c j * u ^ j
  have htail_bnd : (S : ℝ) * |tailR| ≤ (sumAbsHi (L.drop 5) : ℝ) := by
    have hsum_abs : |tailR| ≤ ∑ j ∈ Finset.Ico 5 L.length, |c j * u ^ j| := Finset.abs_sum_le_sum_abs _ _
    have hmul := mul_le_mul_of_nonneg_left hsum_abs Sr_pos.le
    rw [Finset.mul_sum] at hmul
    have hdrop : ∀ (k : ℕ) (xs : List Iv) (g : ℕ → ℝ),
        (∀ i < xs.length, InIv (g i) (xs.getD i ivZero)) →
        ∑ i ∈ Finset.range xs.length, (S : ℝ) * |g i * u ^ (k + i)| ≤ (sumAbsHi xs : ℝ) := by
      intro k xs
      induction xs generalizing k with
      | nil => intro _ _; simp [sumAbsHi]
      | cons x xs ih =>
        intro g hg
        rw [List.length_cons, Finset.sum_range_succ', sumAbsHi]
        have h0 := InIv_abs_le (hg 0 (by simp))
        have huPow : |u ^ (k + 0)| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg u) hu
        have hterm0 : (S : ℝ) * |g 0 * u ^ (k + 0)| ≤ (ivAbsHi x : ℝ) := by
          rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _) huPow) Sr_pos.le).trans (by
            rw [← abs_of_pos Sr_pos, ← abs_mul]; simpa using h0)
        have hrest := ih (k + 1) (fun i => g (i + 1)) (fun i hi => by
          simpa using hg (i + 1) (by simp only [List.length_cons]; omega))
        have hshift : ∑ i ∈ Finset.range xs.length, (S : ℝ) * |g (i + 1) * u ^ (k + (i + 1))| =
            ∑ i ∈ Finset.range xs.length, (S : ℝ) * |g (i + 1) * u ^ (k + 1 + i)| := by
          refine Finset.sum_congr rfl fun i _ => by rw [show k + (i + 1) = k + 1 + i by omega]
        rw [hshift]; push_cast; linarith
    have hIco : ∑ j ∈ Finset.Ico 5 L.length, (S : ℝ) * |c j * u ^ j| =
        ∑ i ∈ Finset.range (L.drop 5).length, (S : ℝ) * |c (5 + i) * u ^ (5 + i)| := by
      rw [List.length_drop, Finset.sum_Ico_eq_sum_range]
    rw [hIco] at hmul
    refine hmul.trans (hdrop 5 (L.drop 5) (fun i => c (5 + i)) fun i hi => ?_)
    have hiL : 5 + i < L.length := by rw [List.length_drop] at hi; omega
    have hget : (L.drop 5).getD i ivZero = L.getD (5 + i) ivZero := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
    rw [hget]; exact hc (5 + i) hiL
  have htail_le := abs_le.mp (by rwa [← abs_of_pos Sr_pos, ← abs_mul] at htail_bnd)
  have hbase := InIv_add (InIv_add hcBase (InIv_pt mP)) hc0
  have hc1' := InIv_add (InIv_pt hP) hc1
  refine ⟨cBaseR + (mP : ℝ) / S + (if 0 < L.length then c 0 else 0) + tailR,
          (hP : ℝ) / S + (if 1 < L.length then c 1 else 0),
          (if 2 < L.length then c 2 else 0),
          (if 3 < L.length then c 3 else 0),
          (if 4 < L.length then c 4 else 0), ?_, hc1', hc2, hc3, hc4, ?_⟩
  · rcases hbase with ⟨hb1, hb2⟩
    unfold ivPt at hb1 hb2
    have hS : (S : ℝ) * (cBaseR + (mP : ℝ) / S + (if 0 < L.length then c 0 else 0) + tailR) =
        (S : ℝ) * (cBaseR + (mP : ℝ) / S + (if 0 < L.length then c 0 else 0)) + (S : ℝ) * tailR := by ring
    refine ⟨?_, ?_⟩
    · change (((ivAdd (ivAdd cBase (mP, mP)) (L.getD 0 ivZero)).1 - sumAbsHi (L.drop 5) : ℤ) : ℝ) ≤ _
      push_cast; rw [hS]; linarith only [hb1, htail_le.1]
    · change _ ≤ (((ivAdd (ivAdd cBase (mP, mP)) (L.getD 0 ivZero)).2 + sumAbsHi (L.drop 5) : ℤ) : ℝ)
      push_cast; rw [hS]; linarith only [hb2, htail_le.2]
  · dsimp only; rw [hfeq]
    have hsplit : ∑ j ∈ Finset.range L.length, c j * u ^ j =
        (if 0 < L.length then c 0 else 0) + (if 1 < L.length then c 1 else 0) * u +
        (if 2 < L.length then c 2 else 0) * u ^ 2 + (if 3 < L.length then c 3 else 0) * u ^ 3 +
        (if 4 < L.length then c 4 else 0) * u ^ 4 + tailR := by
      dsimp [tailR]
      by_cases h5 : 5 ≤ L.length
      · rw [← Finset.sum_range_add_sum_Ico _ h5]
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
        rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
        ring
      · have hIco_empty : Finset.Ico 5 L.length = ∅ := Finset.Ico_eq_empty (by omega)
        rw [hIco_empty, Finset.sum_empty, add_zero]
        have hlt5 : L.length < 5 := by omega
        interval_cases hlen : L.length
        · simp
        · simp
        · simp [Finset.sum_range_succ]
        · simp [Finset.sum_range_succ]
        · simp [Finset.sum_range_succ]
    rw [hsplit]; ring_nf; exact le_refl _

theorem checkLeafPanelDeg4Runs_sound {N : ℕ} {e G : ℕ → ℝ}
    {getKnot : Nat → Int} {getHeight getSlope : Nat → Iv} {getKS : Nat → Int × Iv}
    (hD : DataValid N e G getKnot getHeight getSlope)
    (hKS : ∀ i ≤ N, (getKS i).1 = getKnot i ∧ (getKS i).2 = getSlope i)
    {polys : List (List Int × Iv)} {ws : List ℝ} {cBaseR : ℝ} {cBase : Iv}
    (hcBase : InIv cBaseR cBase)
    (hlen : polys.length = ws.length)
    (hws : ∀ i < polys.length, 0 ≤ ws.getD i 0 ∧ InIv (ws.getD i 0) (polys.getD i ([], ivZero)).2)
    {mP hP : Int} (hmPbnd : mP.natAbs ≤ 8 * S)
    (hlog : ∀ i < polys.length, (polyShift (polys.getD i ([], ivZero)).1 mP hP).foldl (fun a x => a + (ivAbsHi x).natAbs) 0 + 1 < S * 2 ^ 128)
    {fL : ℝ → ℝ} {Lcur : LocalPoly} {runs : List (Nat × Nat)}
    (hL : LocalPolyEnclVar fL ((mP : ℝ) / S) ((hP : ℝ) / S) Lcur)
    (hok : checkLeafPanelDeg4Runs getKS getHeight polys cBase N mP hP Lcur runs = true) :
    ∀ x : ℝ, ((mP : ℝ) / S) - ((hP : ℝ) / S) ≤ x → x ≤ ((mP : ℝ) / S) + ((hP : ℝ) / S) →
      (∀ i < polys.length, evalHighToLow (polys.getD i ([], ivZero)).1 x ≠ 0) →
      0 < cBaseR + x + fL x + runsNegTwoPot e G runs x -
        ∑ i ∈ Finset.range polys.length, ws.getD i 0 * Real.log |evalHighToLow (polys.getD i ([], ivZero)).1 x| := by
  cases hP with
  | negSucc _ => simp [checkLeafPanelDeg4Runs] at hok
  | ofNat hPN =>
    unfold checkLeafPanelDeg4Runs at hok; dsimp only at hok
    cases hhok : (Nat.ble 1 hPN && Nat.ble (Nat.mul 2 hPN) S) with
    | false => rw [hhok] at hok; cases hok
    | true =>
      rw [hhok] at hok; dsimp only at hok
      simp only [Bool.and_eq_true] at hhok
      have hhPN : 0 < hPN := Nat.ble_eq.mp hhok.1
      have hhHalf : 2 * hPN ≤ S := Nat.ble_eq.mp hhok.2
      have hCastH : ((Int.ofNat hPN : Int) : ℝ) = (hPN : ℝ) := by simp
      set p0Iv : Poly4 :=
        ((Int.sub (ivAdd (ivAdd cBase (mP, mP)) (Lcur.getD 0 ivZero)).1 (sumAbsHi (Lcur.drop 5)),
          Int.add (ivAdd (ivAdd cBase (mP, mP)) (Lcur.getD 0 ivZero)).2 (sumAbsHi (Lcur.drop 5))),
         ivAdd (Int.ofNat hPN, Int.ofNat hPN) (Lcur.getD 1 ivZero), Lcur.getD 2 ivZero, Lcur.getD 3 ivZero, Lcur.getD 4 ivZero)
      have hp0 : Poly4LowerOn (fun _ => True) (fun x => cBaseR + x + fL x) ((mP : ℝ) / S) ((hPN : ℝ) / S) p0Iv := by
        rw [← hCastH]; exact LocalPolyEnclVar_toPoly4 hcBase hL
      cases hrun : evalRunsLoopFact4 getKS getHeight mP hPN (Nat.mul hPN hPN) (Nat.mul (Nat.mul hPN hPN) hPN)
          (Nat.mul (Nat.mul hPN hPN) (Nat.mul hPN hPN)) N runs hkAcc4Zero hdAcc4Zero with
      | mk okR pairA =>
        rcases pairA with ⟨hkA, hdA⟩
        cases okR with
        | false => rw [hrun] at hok; cases hok
        | true =>
          rw [hrun] at hok; dsimp only at hok
          set hSq := Nat.mul hPN hPN; set h3 := Nat.mul hSq hPN; set h4 := Nat.mul hSq hSq; set h5 := Nat.mul h4 hPN
          set pRuns := poly4Add p0Iv (poly4Add (hdAcc4ToPoly4 hPN hSq h3 h4 h5 hdA) (hkAcc4ToPoly4 hPN hSq h3 h4 h5 hkA))
          set pP3 := evalPolysLoop1Int mP (Int.ofNat hPN) polys (pRuns.1, pRuns.2.1, pRuns.2.2.1, pRuns.2.2.2.1)
          set pAll : Poly4 := (pP3.1, pP3.2.1, pP3.2.2.1, pP3.2.2.2, pRuns.2.2.2.2)
          have hposMin : 0 < quarticMinLo pAll := by
            cases hc : quarticMinLo pAll with
            | negSucc _ => dsimp only [pAll, pP3, pRuns, p0Iv, hSq, h3, h4, h5] at hc; rw [hc] at hok; cases hok
            | ofNat n =>
              dsimp only [pAll, pP3, pRuns, p0Iv, hSq, h3, h4, h5] at hc; rw [hc] at hok; dsimp only [intLeFast] at hok
              have h1n : 1 ≤ n := Nat.ble_eq.mp hok
              change 0 < (n : Int); omega
          have hruns0 := evalRunsLoopFact4_sound hD hKS hhPN hhHalf rfl rfl rfl hmPbnd runs
            (fun _ => 0) (fun _ => 0) hkAcc4Zero hdAcc4Zero (hkAcc4Zero_valid _ _) (hdAcc4Zero_valid _ _) (by rw [hrun])
          rw [hrun] at hruns0; dsimp only at hruns0
          obtain ⟨fHk', fHd', hsum, hHk', hHd'⟩ := hruns0
          have hP_hd := hdAcc4ToPoly4_sound rfl rfl rfl rfl hHd'
          have hP_hk := hkAcc4ToPoly4_sound rfl rfl rfl rfl hHk'
          have hP_runs : Poly4LowerOn (fun _ => True) (fun x => cBaseR + x + fL x + runsNegTwoPot e G runs x)
              ((mP : ℝ) / S) (((Int.ofNat hPN : Int) : ℝ) / S) pRuns := by
            rw [hCastH]
            convert Poly4LowerOn_add hp0 (Poly4LowerOn_add hP_hd hP_hk) using 1
            funext x; have hx := hsum x; linarith
          -- Split off c4 term from pRuns so evalPolysLoop1Int_sound applies to the Poly3 prefix!
          set Pnz : ℝ → Prop := fun x => ∀ i < polys.length, evalHighToLow (polys.getD i ([], ivZero)).1 x ≠ 0
          set pPolyOnly := evalPolysLoop1Int mP (Int.ofNat hPN) polys (ivZero, ivZero, ivZero, ivZero)
          have hp0_zero : Poly3LowerOn Pnz (fun _ => 0) ((mP : ℝ) / S) (((Int.ofNat hPN : Int) : ℝ) / S) (ivZero, ivZero, ivZero, ivZero) :=
            fun _ _ _ => ⟨0, 0, 0, 0, InIv_zero, InIv_zero, InIv_zero, InIv_zero, by ring_nf; exact le_refl _⟩
          have hpoly_only := evalPolysLoop1Int_sound (P := Pnz) polys ws _ _ hlen (fun _ h => h) hws hlog hp0_zero
          --Wait: evalPolysLoop1Int is additive in accumulator: evalPolysLoop1Int mP hP polys acc = poly3Add acc (evalPolysLoop1Int ... 0)!
          have heval_add : ∀ (ps : List (List Int × Iv)) (acc : Poly3),
              evalPolysLoop1Int mP (Int.ofNat hPN) ps acc =
              poly3Add acc (evalPolysLoop1Int mP (Int.ofNat hPN) ps (ivZero, ivZero, ivZero, ivZero)) := by
            intro ps
            induction ps with
            | nil =>
              intro acc; unfold evalPolysLoop1Int poly3Add ivAdd ivZero
              rcases acc with ⟨⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩⟩; simp
            | cons pr prs ih =>
              intro acc; unfold evalPolysLoop1Int
              rw [ih, ih (poly3Add (ivZero, ivZero, ivZero, ivZero) _)]
              set q := polyDeg3Lower1Int pr.1 pr.2 mP (Int.ofNat hPN)
              set r := evalPolysLoop1Int mP (Int.ofNat hPN) prs (ivZero, ivZero, ivZero, ivZero)
              rcases acc with ⟨⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩⟩
              rcases q with ⟨⟨q0, q0'⟩, ⟨q1, q1'⟩, ⟨q2, q2'⟩, ⟨q3, q3'⟩⟩
              rcases r with ⟨⟨r0, r0'⟩, ⟨r1, r1'⟩, ⟨r2, r2'⟩, ⟨r3, r3'⟩⟩
              simp [poly3Add, ivAdd, ivZero, Int.add_assoc]
          have hP_all : Poly4LowerOn Pnz
              (fun x => cBaseR + x + fL x + runsNegTwoPot e G runs x -
                ∑ i ∈ Finset.range polys.length, ws.getD i 0 * Real.log |evalHighToLow (polys.getD i ([], ivZero)).1 x|)
              ((mP : ℝ) / S) (((Int.ofNat hPN : Int) : ℝ) / S) pAll := by
            have hpAll_eq : pAll = poly4AddPoly3 pRuns pPolyOnly := by
              dsimp only [pAll, pP3, pPolyOnly]; rw [heval_add]; rfl
            rw [hpAll_eq]
            have hR_Pnz : Poly4LowerOn Pnz (fun x => cBaseR + x + fL x + runsNegTwoPot e G runs x)
                ((mP : ℝ) / S) (((Int.ofNat hPN : Int) : ℝ) / S) pRuns :=
              fun u hu _ => hP_runs u hu trivial
            convert Poly4LowerOn_addPoly3 hR_Pnz hpoly_only using 1
            funext x; ring
          exact quarticMinLo_sound (div_pos (by rw [hCastH]; exact_mod_cast hhPN) Sr_pos) hP_all hposMin

theorem checkLeafPanelDeg4_sound {N : ℕ} {e G : ℕ → ℝ} {getTree : Nat → TreeNode}
    {getKnot : Nat → Int} {getHeight getSlope : Nat → Iv} {getKS : Nat → Int × Iv}
    (hD : DataValid N e G getKnot getHeight getSlope)
    (hKS : ∀ i ≤ N, (getKS i).1 = getKnot i ∧ (getKS i).2 = getSlope i)
    {polys : List (List Int × Iv)} {ws : List ℝ} {cBaseR : ℝ} {cBase : Iv}
    (hcBase : InIv cBaseR cBase)
    (hlen : polys.length = ws.length)
    (hws : ∀ i < polys.length, 0 ≤ ws.getD i 0 ∧ InIv (ws.getD i 0) (polys.getD i ([], ivZero)).2)
    {mP hP : Int} (hmPbnd : mP.natAbs ≤ 8 * S)
    (hlog : ∀ i < polys.length, (polyShift (polys.getD i ([], ivZero)).1 mP hP).foldl (fun a x => a + (ivAbsHi x).natAbs) 0 + 1 < S * 2 ^ 128)
    {fL : ℝ → ℝ} {Lcur : LocalPoly} {stillNear : List Nat}
    (hL : LocalPolyEnclVar fL ((mP : ℝ) / S) ((hP : ℝ) / S) Lcur)
    (hok : checkLeafPanelDeg4 getTree getKS getHeight polys cBase N mP hP Lcur stillNear = true) :
    ∀ x : ℝ, ((mP : ℝ) / S) - ((hP : ℝ) / S) ≤ x → x ≤ ((mP : ℝ) / S) + ((hP : ℝ) / S) →
      (∀ i < polys.length, evalHighToLow (polys.getD i ([], ivZero)).1 x ≠ 0) →
      0 < cBaseR + x + fL x + nodesNegTwoPot e G getTree stillNear x -
        ∑ i ∈ Finset.range polys.length, ws.getD i 0 * Real.log |evalHighToLow (polys.getD i ([], ivZero)).1 x| := by
  unfold checkLeafPanelDeg4 at hok
  rw [mergeNodeRunsNat_eq] at hok
  cases hmr : mergeNodeRuns getTree stillNear with
  | mk okM runs =>
    cases okM with
    | false => rw [hmr] at hok; cases hok
    | true =>
      rw [hmr] at hok; dsimp only at hok
      intro x hx1 hx2 hnz
      have hres := checkLeafPanelDeg4Runs_sound hD hKS hcBase hlen hws hmPbnd hlog hL hok x hx1 hx2 hnz
      have hmrs := mergeNodeRuns_sound e G getTree stillNear (by rw [hmr]) x
      rw [hmr] at hmrs; dsimp only at hmrs; rwa [← hmrs]

end Trace86.Fmm

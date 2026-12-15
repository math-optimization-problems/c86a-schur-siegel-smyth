module

public import Trace86.FmmPureNatSound1
public import Trace86.FmmPanelSound6

@[expose] public section

open MeasureTheory Set Real AuxCore

namespace Trace86.Fmm

private lemma int_abs_sign_pn (tS : Int) :
    let (negT, atVal) := match tS with | Int.ofNat v => (false, v) | Int.negSucc v => (true, Nat.add v 1)
    atVal = tS.natAbs ∧
    ((tS : ℝ) / (S : ℝ)) = (if negT then -((atVal : ℝ) / (S : ℝ)) else (atVal : ℝ) / (S : ℝ)) ∧
    |((tS : ℝ) / (S : ℝ))| = (atVal : ℝ) / (S : ℝ) := by
  cases tS with
  | ofNat v =>
    refine ⟨rfl, by simp, ?_⟩
    rw [abs_div, abs_of_pos Sr_pos]; simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) v)]
  | negSucc v =>
    refine ⟨rfl, ?_, ?_⟩
    · simp only [↓reduceIte, Int.cast_negSucc]
      change -((v + 1 : ℕ) : ℝ) / (S : ℝ) = -(((v + 1 : ℕ) : ℝ) / (S : ℝ)); ring
    · rw [abs_div, abs_of_pos Sr_pos, Int.cast_negSucc, abs_neg]
      change |((v + 1 : ℕ) : ℝ)| / (S : ℝ) = ((v + 1 : ℕ) : ℝ) / (S : ℝ)
      rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]

private lemma nat_div_floor_r {n d : ℕ} :
    ((Nat.div n d : ℕ) : ℝ) ≤ (n : ℝ) / (d : ℝ) := Nat.cast_div_le

private lemma nat_div_ceil_r {n d : ℕ} (hd : 0 < d) :
    (n : ℝ) / (d : ℝ) ≤ ((Nat.div (Nat.add n (Nat.sub d 1)) d : ℕ) : ℝ) := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [div_le_iff₀ hdR]
  exact_mod_cast (show n ≤ ((n + (d - 1)) / d) * d by
    have hdm := Nat.div_add_mod (n + (d - 1)) d
    have hlt := Nat.mod_lt (n + (d - 1)) hd
    rw [Nat.mul_comm] at hdm; omega)

private lemma sNat_mul_pos {w t : ℝ} {wNeg : Bool} {wLo wHi tLo tHi : ℕ}
    (hw : InSNat w (wNeg, wLo, wHi)) (ht0 : 0 ≤ t)
    (ht1 : (tLo : ℝ) / S ≤ t) (ht2 : t ≤ (tHi : ℝ) / S) :
    InSNat (w * t) (wNeg, Nat.div (Nat.mul wLo tLo) S, Nat.div (Nat.add (Nat.mul wHi tHi) Sm1) S) := by
  have ht1' : (tLo : ℝ) ≤ (S : ℝ) * t := by rwa [div_le_iff₀ Sr_pos, mul_comm] at ht1
  have ht2' : (S : ℝ) * t ≤ (tHi : ℝ) := by rwa [le_div_iff₀ Sr_pos, mul_comm] at ht2
  have hlo : ∀ {a : ℝ}, (wLo : ℝ) ≤ (S : ℝ) * a → (S : ℝ) * a ≤ (wHi : ℝ) →
      ((Nat.div (Nat.mul wLo tLo) S : ℕ) : ℝ) ≤ (S : ℝ) * (a * t) ∧
      (S : ℝ) * (a * t) ≤ ((Nat.div (Nat.add (Nat.mul wHi tHi) Sm1) S : ℕ) : ℝ) := by
    intro a ha1 ha2
    have hEq : (S : ℝ) * (a * t) = ((S : ℝ) * a) * ((S : ℝ) * t) / (S : ℝ) := by field_simp [Sr_pos.ne']
    rw [hEq]
    have h1 : ((Nat.mul wLo tLo : ℕ) : ℝ) ≤ ((S : ℝ) * a) * ((S : ℝ) * t) := by
      change ((wLo * tLo : ℕ) : ℝ) ≤ _; push_cast
      exact mul_le_mul ha1 ht1' (Nat.cast_nonneg _) (le_trans (Nat.cast_nonneg _) ha1)
    have h2 : ((S : ℝ) * a) * ((S : ℝ) * t) ≤ ((Nat.mul wHi tHi : ℕ) : ℝ) := by
      change _ ≤ ((wHi * tHi : ℕ) : ℝ); push_cast
      exact mul_le_mul ha2 ht2' (mul_nonneg Sr_pos.le ht0) (le_trans (le_trans (Nat.cast_nonneg _) ha1) ha2)
    refine ⟨(Nat.cast_div_le : ((Nat.div (Nat.mul wLo tLo) S : ℕ) : ℝ) ≤ _).trans (div_le_div_of_nonneg_right h1 Sr_pos.le),
            (div_le_div_of_nonneg_right h2 Sr_pos.le).trans ?_⟩
    rw [div_le_iff₀ Sr_pos]
    have hSm1 : Sm1 = S - 1 := by decide
    have hnat : wHi * tHi ≤ ((wHi * tHi + (S - 1)) / S) * S := by
      have hdm := Nat.div_add_mod (wHi * tHi + (S - 1)) S
      have hlt := Nat.mod_lt (wHi * tHi + (S - 1)) S_pos
      rw [Nat.mul_comm] at hdm; omega
    have hR : ((wHi * tHi : ℕ) : ℝ) ≤ ((((wHi * tHi + (S - 1)) / S : ℕ) : ℝ)) * (S : ℝ) := by exact_mod_cast hnat
    have hEq : Nat.div (Nat.add (Nat.mul wHi tHi) Sm1) S = (wHi * tHi + (S - 1)) / S := by
      change (wHi * tHi + Sm1) / S = _; rw [hSm1]
    rw [hEq]; exact hR
  cases wNeg with
  | false =>
    dsimp only [InSNat] at hw ⊢; exact hlo hw.1 hw.2
  | true =>
    dsimp only [InSNat] at hw ⊢
    have h1 := hlo (a := -w) (by linarith [hw.2]) (by linarith [hw.1])
    have heq : (S : ℝ) * (w * t) = -((S : ℝ) * ((-w) * t)) := by ring
    exact ⟨by linarith [h1.2], by linarith [h1.1]⟩

private lemma sNat_neg_flip {x : ℝ} {neg : Bool} {lo hi : ℕ} (hx : InSNat x (neg, lo, hi)) :
    InSNat (-x) (!neg, lo, hi) := by
  cases neg <;> simp only [InSNat, Bool.not_false, Bool.not_true, mul_neg] at hx ⊢ <;>
    exact ⟨by linarith [hx.2], by linarith [hx.1]⟩

private lemma sNat_abs_err {w err : ℝ} {wNeg : Bool} {wLo wHi tail : ℕ}
    (hw : InSNat w (wNeg, wLo, wHi)) (herr : (S : ℝ) * |err| ≤ (tail : ℝ)) :
    -((Nat.div (Nat.add (Nat.mul wHi tail) Sm1) S : ℕ) : ℝ) ≤ (S : ℝ) * (w * err) ∧
    (S : ℝ) * (w * err) ≤ ((Nat.div (Nat.add (Nat.mul wHi tail) Sm1) S : ℕ) : ℝ) := by
  have hwAbs : (S : ℝ) * |w| ≤ (wHi : ℝ) := by
    rw [← abs_of_pos Sr_pos, ← abs_mul, abs_le]
    cases wNeg <;> dsimp only [InSNat] at hw <;>
      exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) wLo], by linarith [Nat.cast_nonneg (α := ℝ) wLo]⟩
  have h1 : (S : ℝ) * |w * err| ≤ ((wHi : ℝ) * (tail : ℝ)) / (S : ℝ) := by
    have hEq : (S : ℝ) * |w * err| = ((S : ℝ) * |w|) * ((S : ℝ) * |err|) / (S : ℝ) := by
      rw [abs_mul]; field_simp [Sr_pos.ne']
    rw [hEq]
    exact div_le_div_of_nonneg_right (mul_le_mul hwAbs herr (mul_nonneg Sr_pos.le (abs_nonneg _)) (Nat.cast_nonneg _)) Sr_pos.le
  have hceil : ((wHi : ℝ) * (tail : ℝ)) / (S : ℝ) ≤ ((Nat.div (Nat.add (Nat.mul wHi tail) Sm1) S : ℕ) : ℝ) := by
    rw [div_le_iff₀ Sr_pos]
    have hSm1 : Sm1 = S - 1 := by decide
    have hnat : wHi * tail ≤ ((wHi * tail + (S - 1)) / S) * S := by
      have hdm := Nat.div_add_mod (wHi * tail + (S - 1)) S
      have hlt := Nat.mod_lt (wHi * tail + (S - 1)) S_pos
      rw [Nat.mul_comm] at hdm; omega
    have hR : ((wHi * tail : ℕ) : ℝ) ≤ ((((wHi * tail + (S - 1)) / S : ℕ) : ℝ)) * (S : ℝ) := by exact_mod_cast hnat
    have hEq : Nat.div (Nat.add (Nat.mul wHi tail) Sm1) S = (wHi * tail + (S - 1)) / S := by
      change (wHi * tail + Sm1) / S = _; rw [hSm1]
    rw [hEq]; push_cast at hR; exact hR
  have h2 := h1.trans hceil
  rw [← abs_of_pos Sr_pos, ← abs_mul] at h2
  exact abs_le.mp h2

theorem hdDeg3Acc_sound {fAcc : ℝ → ℝ} {acc : Acc4} {w : ℝ} {wNeg : Bool} {wLo wHi : ℕ}
    {eS mP : Int} {hPN hSq h3 h4 : ℕ}
    (hacc : Acc4Encl fAcc ((mP : ℝ) / S) ((hPN : ℝ) / S) acc)
    (hw : InSNat w (wNeg, wLo, wHi))
    (hhPN : 0 < hPN) (hhSq : hSq = Nat.mul hPN hPN)
    (hh3 : h3 = Nat.mul hSq hPN) (hh4 : h4 = Nat.mul hSq hSq)
    (hsep : hPN < (eS - mP).natAbs) (hbnd : (eS - mP).natAbs < S * 2 ^ 128) :
    Acc4Encl (fun x => fAcc x + w * Trace86.Hd ((eS : ℝ) / S - x)) ((mP : ℝ) / S) ((hPN : ℝ) / S)
      (hdDeg3Acc acc wNeg wLo wHi eS mP hPN hSq h3 h4) := by
  subst hhSq hh3 hh4
  intro u hu
  obtain ⟨f0, f1, f2, f3, hf0, hf1, hf2, hf3, hfeq⟩ := hacc u hu
  set t0 : ℝ := ((eS - mP : Int) : ℝ) / S
  set h : ℝ := (hPN : ℝ) / S
  have hh0 : 0 < h := div_pos (by exact_mod_cast hhPN) Sr_pos
  have hsub_eq : (eS : ℝ) / S - ((mP : ℝ) / S + h * u) = t0 - h * u := by dsimp [t0, h]; push_cast; ring
  have hcore : ∀ (negT : Bool) (at0 : ℕ),
      at0 = (eS - mP).natAbs →
      t0 = (if negT then -((at0 : ℝ) / S) else (at0 : ℝ) / S) →
      |t0| = (at0 : ℝ) / S →
      let lg := logDivBiased at0 S
      let wt0Lo := Nat.div (Nat.mul wLo at0) S
      let wt0Hi := Nat.div (Nat.add (Nat.mul wHi at0) Sm1) S
      let denom := Nat.sub at0 hPN
      let d12 := Nat.mul 12 (Nat.mul (Nat.mul denom denom) denom)
      let tail := Nat.div (Nat.add (Nat.mul (Nat.mul hPN hPN) (Nat.mul hPN hPN)) (Nat.sub d12 1)) d12
      let wTail := Nat.div (Nat.add (Nat.mul wHi tail) Sm1) S
      let a0 := acc1AddPosNeg (acc1AddMulBiased acc.1 (Bool.xor wNeg negT) wt0Lo wt0Hi lg.1 lg.2 BIAS_1) wTail wTail
      let wt1Lo := Nat.div (Nat.mul wLo hPN) S
      let wt1Hi := Nat.div (Nat.add (Nat.mul wHi hPN) Sm1) S
      let a1 := acc1AddMulBiased acc.2.1 (Bool.xor wNeg true) wt1Lo wt1Hi lg.1 lg.2 LOG_BIAS
      let d2 := Nat.mul 2 at0
      let c2Lo := Nat.div (Nat.mul hPN hPN) d2
      let c2Hi := Nat.div (Nat.add (Nat.mul hPN hPN) (Nat.sub d2 1)) d2
      let a2 := acc1AddMulSNat acc.2.2.1 wNeg wLo wHi (negT, c2Lo, c2Hi)
      let d6 := Nat.mul 6 (Nat.mul at0 at0)
      let c3Lo := Nat.div (Nat.mul (Nat.mul hPN hPN) hPN) d6
      let c3Hi := Nat.div (Nat.add (Nat.mul (Nat.mul hPN hPN) hPN) (Nat.sub d6 1)) d6
      let a3 := acc1AddMulSNat acc.2.2.2 wNeg wLo wHi (false, c3Lo, c3Hi)
      ∃ c0 c1 c2 c3 : ℝ,
        InAcc1 c0 a0 ∧ InAcc1 c1 a1 ∧ InAcc1 c2 a2 ∧ InAcc1 c3 a3 ∧
        fAcc ((mP : ℝ) / S + h * u) + w * Trace86.Hd ((eS : ℝ) / S - ((mP : ℝ) / S + h * u)) =
          c0 + c1 * u + c2 * u ^ 2 + c3 * u ^ 3 := by
    intro negT at0 hatEq htSign htAbs
    dsimp only
    have hatPos : 0 < at0 := by omega
    have hsepN : hPN < at0 := by omega
    have ht_gt : h < |t0| := by rw [htAbs]; exact div_lt_div_of_pos_right (by exact_mod_cast hsepN) Sr_pos
    have htay := Hd_deg3_taylor_bound hh0.le ht_gt hu
    set err : ℝ := Trace86.Hd (t0 - h * u) -
      (Trace86.Hd t0 - h * Real.log |t0| * u + h ^ 2 / (2 * t0) * u ^ 2 + h ^ 3 / (6 * t0 ^ 2) * u ^ 3)
    have hS128 : S ≤ 2 ^ 128 := by decide
    have hlg : ((logDivBiased at0 S).1 : ℝ) - (LOG_BIAS : ℝ) ≤ (S : ℝ) * Real.log ((at0 : ℝ) / S) ∧
        (S : ℝ) * Real.log ((at0 : ℝ) / S) ≤ ((logDivBiased at0 S).2 : ℝ) - (LOG_BIAS : ℝ) :=
      AuxCommon.logDivBiased_sound hatPos S_pos (by omega) (hS128.trans (Nat.le_mul_of_pos_left _ hatPos))
    rw [← htAbs] at hlg
    have hlg1 : ((logDivBiased at0 S).1 : ℝ) - (BIAS_1 : ℝ) ≤ (S : ℝ) * (Real.log |t0| - 1) ∧
        (S : ℝ) * (Real.log |t0| - 1) ≤ ((logDivBiased at0 S).2 : ℝ) - (BIAS_1 : ℝ) := by
      have hB : (BIAS_1 : ℝ) = (LOG_BIAS : ℝ) + (S : ℝ) := by exact_mod_cast (by decide : BIAS_1 = LOG_BIAS + S)
      rw [hB, mul_sub, mul_one]; exact ⟨by linarith [hlg.1], by linarith [hlg.2]⟩
    have hwt0 : InSNat (w * t0) (Bool.xor wNeg negT, Nat.div (Nat.mul wLo at0) S, Nat.div (Nat.add (Nat.mul wHi at0) Sm1) S) := by
      have h0 := sNat_mul_pos hw (by positivity : (0 : ℝ) ≤ (at0 : ℝ) / S) le_rfl le_rfl
      cases negT with
      | false =>
        have hteq : t0 = (at0 : ℝ) / S := by simpa using htSign
        rw [hteq, Bool.xor_false]; exact h0
      | true =>
        have hteq : t0 = -((at0 : ℝ) / S) := by simpa using htSign
        rw [hteq, mul_neg, Bool.xor_true]; exact sNat_neg_flip h0
    have hdenPos : 0 < Nat.sub at0 hPN := by change 0 < at0 - hPN; omega
    have hd12Pos : 0 < Nat.mul 12 (Nat.mul (Nat.mul (Nat.sub at0 hPN) (Nat.sub at0 hPN)) (Nat.sub at0 hPN)) :=
      Nat.mul_pos (by decide) (Nat.mul_pos (Nat.mul_pos hdenPos hdenPos) hdenPos)
    have h4eq : (S : ℝ) * (h ^ 4 / (12 * (|t0| - h) ^ 3)) =
        ((Nat.mul (Nat.mul hPN hPN) (Nat.mul hPN hPN) : ℕ) : ℝ) / ((Nat.mul 12 (Nat.mul (Nat.mul (Nat.sub at0 hPN) (Nat.sub at0 hPN)) (Nat.sub at0 hPN)) : ℕ) : ℝ) := by
      have hsubCast : ((Nat.sub at0 hPN : ℕ) : ℝ) = (at0 : ℝ) - (hPN : ℝ) := by change ((at0 - hPN : ℕ) : ℝ) = _; rw [Nat.cast_sub hsepN.le]
      have hne : (at0 : ℝ) - (hPN : ℝ) ≠ 0 := by rw [← hsubCast]; exact_mod_cast hdenPos.ne'
      dsimp [h]; rw [htAbs, ← sub_div]
      change _ = ((hPN * hPN * (hPN * hPN) : ℕ) : ℝ) / ((12 * (Nat.sub at0 hPN * Nat.sub at0 hPN * Nat.sub at0 hPN) : ℕ) : ℝ)
      push_cast; rw [hsubCast]; field_simp [Sr_pos.ne', hne]
    have htail : (S : ℝ) * |err| ≤ ((Nat.div (Nat.add (Nat.mul (Nat.mul hPN hPN) (Nat.mul hPN hPN)) (Nat.sub (Nat.mul 12 (Nat.mul (Nat.mul (Nat.sub at0 hPN) (Nat.sub at0 hPN)) (Nat.sub at0 hPN))) 1)) (Nat.mul 12 (Nat.mul (Nat.mul (Nat.sub at0 hPN) (Nat.sub at0 hPN)) (Nat.sub at0 hPN))) : ℕ) : ℝ) := by
      exact (mul_le_mul_of_nonneg_left htay Sr_pos.le).trans (by rw [h4eq]; exact nat_div_ceil_r hd12Pos)
    have ha0_1 := acc1AddMulBiased_spec hf0 hwt0 hlg1.1 hlg1.2
    have hwErr := sNat_abs_err hw htail
    have ha0 := acc1AddPosNeg_spec ha0_1 hwErr.1 hwErr.2
    have hwt1 : InSNat (-(w * h)) (Bool.xor wNeg true, Nat.div (Nat.mul wLo hPN) S, Nat.div (Nat.add (Nat.mul wHi hPN) Sm1) S) := by
      rw [Bool.xor_true]; exact sNat_neg_flip (sNat_mul_pos hw hh0.le le_rfl le_rfl)
    have ha1 := acc1AddMulBiased_spec hf1 hwt1 hlg.1 hlg.2
    have hd2Pos : 0 < Nat.mul 2 at0 := by change 0 < 2 * at0; omega
    have h2eq : (S : ℝ) * (h ^ 2 / (2 * |t0|)) = ((Nat.mul hPN hPN : ℕ) : ℝ) / ((Nat.mul 2 at0 : ℕ) : ℝ) := by
      dsimp [h]; rw [htAbs]; change _ = ((hPN * hPN : ℕ) : ℝ) / ((2 * at0 : ℕ) : ℝ)
      push_cast; field_simp [Sr_pos.ne', (show (at0 : ℝ) ≠ 0 by exact_mod_cast hatPos.ne')]
    have hc2S : InSNat (h ^ 2 / (2 * t0)) (negT, Nat.div (Nat.mul hPN hPN) (Nat.mul 2 at0), Nat.div (Nat.add (Nat.mul hPN hPN) (Nat.sub (Nat.mul 2 at0) 1)) (Nat.mul 2 at0)) := by
      have hlo2 : ((Nat.div (Nat.mul hPN hPN) (Nat.mul 2 at0) : ℕ) : ℝ) ≤ (S : ℝ) * (h ^ 2 / (2 * |t0|)) := by rw [h2eq]; exact nat_div_floor_r
      have hhi2 : (S : ℝ) * (h ^ 2 / (2 * |t0|)) ≤ ((Nat.div (Nat.add (Nat.mul hPN hPN) (Nat.sub (Nat.mul 2 at0) 1)) (Nat.mul 2 at0) : ℕ) : ℝ) := by rw [h2eq]; exact nat_div_ceil_r hd2Pos
      cases negT with
      | false =>
        have htpos : t0 = |t0| := by rw [htAbs]; simpa using htSign
        dsimp only [InSNat]; rw [← htpos] at hlo2 hhi2; exact ⟨hlo2, hhi2⟩
      | true =>
        have htneg : t0 = -|t0| := by rw [htAbs]; simpa using htSign
        dsimp only [InSNat]
        have hEq : (S : ℝ) * (h ^ 2 / (2 * t0)) = -((S : ℝ) * (h ^ 2 / (2 * |t0|))) := by
          conv_lhs => rw [htneg]
          rw [mul_neg, div_neg]; ring
        rw [hEq]; exact ⟨by linarith, by linarith⟩
    have ha2 := acc1AddMulSNat_spec hf2 hw hc2S
    have hd6Pos : 0 < Nat.mul 6 (Nat.mul at0 at0) := by change 0 < 6 * (at0 * at0); nlinarith
    have h3eq : (S : ℝ) * (h ^ 3 / (6 * t0 ^ 2)) = ((Nat.mul (Nat.mul hPN hPN) hPN : ℕ) : ℝ) / ((Nat.mul 6 (Nat.mul at0 at0) : ℕ) : ℝ) := by
      dsimp [h]; rw [← sq_abs t0, htAbs]; change _ = ((hPN * hPN * hPN : ℕ) : ℝ) / ((6 * (at0 * at0) : ℕ) : ℝ)
      push_cast; field_simp [Sr_pos.ne', (show (at0 : ℝ) ≠ 0 by exact_mod_cast hatPos.ne')]
    have hc3S : InSNat (h ^ 3 / (6 * t0 ^ 2)) (false, Nat.div (Nat.mul (Nat.mul hPN hPN) hPN) (Nat.mul 6 (Nat.mul at0 at0)),
        Nat.div (Nat.add (Nat.mul (Nat.mul hPN hPN) hPN) (Nat.sub (Nat.mul 6 (Nat.mul at0 at0)) 1)) (Nat.mul 6 (Nat.mul at0 at0))) := by
      dsimp only [InSNat]; rw [h3eq]; exact ⟨nat_div_floor_r, nat_div_ceil_r hd6Pos⟩
    have ha3 := acc1AddMulSNat_spec hf3 hw hc3S
    refine ⟨f0 + w * t0 * (Real.log |t0| - 1) + w * err, f1 + -(w * h) * Real.log |t0|,
            f2 + w * (h ^ 2 / (2 * t0)), f3 + w * (h ^ 3 / (6 * t0 ^ 2)), ha0, ha1, ha2, ha3, ?_⟩
    rw [hfeq, hsub_eq]; dsimp [err]; unfold Trace86.Hd; rw [Real.log_abs]; ring
  obtain ⟨hatEq, htSign, htAbs⟩ := int_abs_sign_pn (eS - mP)
  delta hdDeg3Acc; dsimp only
  cases hsub : Int.sub eS mP with
  | ofNat v =>
    have hsub' : eS - mP = (v : ℤ) := hsub
    rw [hsub'] at htSign htAbs; dsimp only at htSign htAbs ⊢
    exact hcore false v (by rw [hsub']; exact (Int.natAbs_natCast v).symm) (by simp [t0, hsub']) (by simpa [t0, hsub'] using htAbs)
  | negSucc v =>
    have hsub' : eS - mP = Int.negSucc v := hsub
    rw [hsub'] at htSign htAbs; dsimp only at htSign htAbs ⊢
    exact hcore true (Nat.add v 1) (by rw [hsub']; rfl) (by simpa [t0, hsub'] using htSign) (by simpa [t0, hsub'] using htAbs)

theorem hdDeg3AccIv_sound {fAcc : ℝ → ℝ} {acc : Acc4} {w : ℝ} {wIv : Iv}
    {eS mP : Int} {hPN hSq h3 h4 : ℕ}
    (hacc : Acc4Encl fAcc ((mP : ℝ) / S) ((hPN : ℝ) / S) acc) (hw : InIv w wIv)
    (hhPN : 0 < hPN) (hhSq : hSq = Nat.mul hPN hPN)
    (hh3 : h3 = Nat.mul hSq hPN) (hh4 : h4 = Nat.mul hSq hSq)
    (hsep : hPN < (eS - mP).natAbs) (hbnd : (eS - mP).natAbs < S * 2 ^ 128) :
    Acc4Encl (fun x => fAcc x + w * Trace86.Hd ((eS : ℝ) / S - x)) ((mP : ℝ) / S) ((hPN : ℝ) / S)
      (hdDeg3AccIv acc wIv eS mP hPN hSq h3 h4) := by
  rcases wIv with ⟨w1, w2⟩
  unfold hdDeg3AccIv; dsimp only
  cases w1 with
  | ofNat a =>
    cases w2 with
    | ofNat b => exact hdDeg3Acc_sound hacc hw hhPN hhSq hh3 hh4 hsep hbnd
    | negSucc b => exact acc4AddPoly3_spec hacc (Poly3Encl_mulIv hw (hdDeg3FastCore_sound hhPN hhSq hh3 hh4 hsep hbnd))
  | negSucc a =>
    cases w2 with
    | ofNat b => exact acc4AddPoly3_spec hacc (Poly3Encl_mulIv hw (hdDeg3FastCore_sound hhPN hhSq hh3 hh4 hsep hbnd))
    | negSucc b =>
      have hwS : InSNat w (true, Nat.add b 1, Nat.add a 1) := by
        rcases hw with ⟨h1, h2⟩
        simp only [InSNat, Int.cast_negSucc] at h1 h2 ⊢
        exact ⟨by change -((a + 1 : ℕ) : ℝ) ≤ _; push_cast at h1 ⊢; linarith,
               by change _ ≤ -((b + 1 : ℕ) : ℝ); push_cast at h2 ⊢; linarith⟩
      exact hdDeg3Acc_sound hacc hwS hhPN hhSq hh3 hh4 hsep hbnd

private lemma hkNearIvBiased_sound {r : ℕ} (hr : r ≤ 2 * S) :
    InIv (Trace86.Hk ((r : ℝ) / S)) (hkNearIvBiased r) := by
  unfold hkNearIvBiased
  cases hrz : Nat.beq r 0 with
  | true =>
    have hr0 : r = 0 := Nat.eq_of_beq_eq_true hrz; subst hr0
    simp [Trace86.Hk, InIv_zero]
  | false =>
    dsimp only
    have hrPos : 0 < r := by cases r with | zero => simp at hrz | succ _ => exact Nat.succ_pos _
    have hlt1 : r < S * 2 ^ 128 := by
      have h2 : 2 < 2 ^ 128 := by decide
      calc r ≤ 2 * S := hr
        _ < 2 ^ 128 * S := Nat.mul_lt_mul_of_pos_right h2 S_pos
        _ = S * 2 ^ 128 := Nat.mul_comm _ _
    have hlt2 : S ≤ r * 2 ^ 128 := (by decide : S ≤ 2 ^ 128).trans (Nat.le_mul_of_pos_left _ hrPos)
    have hlg : ((logDivBiased r S).1 : ℝ) - (LOG_BIAS : ℝ) ≤ (S : ℝ) * Real.log ((r : ℝ) / S) ∧
        (S : ℝ) * Real.log ((r : ℝ) / S) ≤ ((logDivBiased r S).2 : ℝ) - (LOG_BIAS : ℝ) :=
      AuxCommon.logDivBiased_sound hrPos S_pos hlt1 hlt2
    have hr0 : (0 : ℝ) ≤ (r : ℝ) / S := by positivity
    have hr_ne : (r : ℝ) / S ≠ 0 := (div_pos (by exact_mod_cast hrPos) Sr_pos).ne'
    have hr2L : ((Nat.div (Nat.mul r r) S : ℕ) : ℝ) / S ≤ ((r : ℝ) / S) ^ 2 := by rw [sq]; exact nat_pow_mul_lo le_rfl le_rfl
    have hr2H : ((r : ℝ) / S) ^ 2 ≤ ((Nat.div (Nat.add (Nat.mul r r) Sm1) S : ℕ) : ℝ) / S := by rw [sq]; exact nat_pow_mul_hi hr0 hr0 le_rfl le_rfl
    have hB34 : (BIAS_34 : ℝ) = (LOG_BIAS : ℝ) / 2 + (3 / 4 : ℝ) * (S : ℝ) := by
      have h : 4 * BIAS_34 = 2 * LOG_BIAS + 3 * S := by decide
      have hR : (4 : ℝ) * (BIAS_34 : ℝ) = 2 * (LOG_BIAS : ℝ) + 3 * (S : ℝ) := by exact_mod_cast h
      linarith
    have hf : InIv ((1 / 2 : ℝ) * Real.log ((r : ℝ) / S) - 3 / 4)
        (ivOfBiasedDiv (Nat.div (logDivBiased r S).1 2) (Nat.div (Nat.add (logDivBiased r S).2 1) 2) BIAS_34 1) := by
      apply ivOfBiasedDiv_spec (by decide)
      · have hfl : ((Nat.div (logDivBiased r S).1 2 : ℕ) : ℝ) ≤ ((logDivBiased r S).1 : ℝ) / 2 := Nat.cast_div_le
        rw [Nat.cast_one, one_mul, hB34]; linarith [hlg.1]
      · have hcl : ((logDivBiased r S).2 : ℝ) / 2 ≤ ((Nat.div (Nat.add (logDivBiased r S).2 1) 2 : ℕ) : ℝ) := by
          rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
          exact_mod_cast (show (logDivBiased r S).2 ≤ (((logDivBiased r S).2 + 1) / 2) * 2 by omega)
        rw [Nat.cast_one, one_mul, hB34]; linarith [hlg.2]
    convert ivMulSignedNat1_spec (neg := false) hf (sq_nonneg _) hr2L hr2H using 1
    unfold Trace86.Hk; rw [abs_of_nonneg hr0]; simp only [Bool.false_eq_true, ↓reduceIte]; ring

theorem hkDeg3Acc_sound {fAcc : ℝ → ℝ} {acc : Acc4} {w : ℝ} {wNeg : Bool} {wLo wHi : ℕ}
    {eS mP : Int} {hPN hSq h3 h4 h2Lo h2Hi : ℕ}
    (hacc : Acc4Encl fAcc ((mP : ℝ) / S) ((hPN : ℝ) / S) acc)
    (hw : InSNat w (wNeg, wLo, wHi))
    (hhPN : 0 < hPN) (hhHalf : 2 * hPN ≤ S)
    (hhSq : hSq = Nat.mul hPN hPN) (hh3 : h3 = Nat.mul hSq hPN) (hh4 : h4 = Nat.mul hSq hSq)
    (hh2Lo : h2Lo = Nat.div hSq S) (hh2Hi : h2Hi = Nat.div (Nat.add hSq Sm1) S)
    (hbnd : (eS - mP).natAbs < S * 2 ^ 128) :
    Acc4Encl (fun x => fAcc x + w * Trace86.Hk ((eS : ℝ) / S - x)) ((mP : ℝ) / S) ((hPN : ℝ) / S)
      (hkDeg3Acc acc wNeg wLo wHi eS mP hPN h3 h4 h2Lo h2Hi) := by
  subst hhSq hh3 hh4 hh2Lo hh2Hi
  intro u hu
  obtain ⟨f0, f1, f2, f3, hf0, hf1, hf2, hf3, hfeq⟩ := hacc u hu
  set t0 : ℝ := ((eS - mP : Int) : ℝ) / S
  set h : ℝ := (hPN : ℝ) / S
  have hh0 : 0 < h := div_pos (by exact_mod_cast hhPN) Sr_pos
  have hsub_eq : (eS : ℝ) / S - ((mP : ℝ) / S + h * u) = t0 - h * u := by dsimp [t0, h]; push_cast; ring
  have hcore_far : ∀ (negT : Bool) (at0 : ℕ),
      at0 = (eS - mP).natAbs →
      t0 = (if negT then -((at0 : ℝ) / S) else (at0 : ℝ) / S) →
      |t0| = (at0 : ℝ) / S →
      Nat.ble (Nat.add (Nat.mul 23 hPN) 1) (Nat.mul 20 at0) = true →
      let lg := logDivBiased at0 S
      let hlgLo := Nat.div lg.1 2; let hlgHi := Nat.div (Nat.add lg.2 1) 2
      let atSq := Nat.mul at0 at0
      let t2Lo := Nat.div atSq S; let t2Hi := Nat.div (Nat.add atSq Sm1) S
      let wt0Lo := Nat.div (Nat.mul wLo t2Lo) S; let wt0Hi := Nat.div (Nat.add (Nat.mul wHi t2Hi) Sm1) S
      let denom := Nat.sub at0 hPN
      let d24 := Nat.mul 24 (Nat.mul S (Nat.mul denom denom))
      let tail := Nat.div (Nat.add (Nat.mul (Nat.mul hPN hPN) (Nat.mul hPN hPN)) (Nat.sub d24 1)) d24
      let wTail := Nat.div (Nat.add (Nat.mul wHi tail) Sm1) S
      let a0 := acc1AddPosNeg (acc1AddMulBiased acc.1 wNeg wt0Lo wt0Hi hlgLo hlgHi BIAS_34) wTail wTail
      let hpat := Nat.mul hPN at0
      let htLo := Nat.div hpat S; let htHi := Nat.div (Nat.add hpat Sm1) S
      let wt1Lo := Nat.div (Nat.mul wLo htLo) S; let wt1Hi := Nat.div (Nat.add (Nat.mul wHi htHi) Sm1) S
      let a1 := acc1AddMulBiased acc.2.1 (Bool.xor wNeg (!negT)) wt1Lo wt1Hi lg.1 lg.2 BIAS_1
      let wt2Lo := Nat.div (Nat.mul wLo (Nat.div (Nat.mul hPN hPN) S)) S
      let wt2Hi := Nat.div (Nat.add (Nat.mul wHi (Nat.div (Nat.add (Nat.mul hPN hPN) Sm1) S)) Sm1) S
      let a2 := acc1AddMulBiased acc.2.2.1 wNeg wt2Lo wt2Hi hlgLo hlgHi BIAS_HALF
      let d6 := Nat.mul 6 (Nat.mul S at0)
      let c3Lo := Nat.div (Nat.mul (Nat.mul hPN hPN) hPN) d6
      let c3Hi := Nat.div (Nat.add (Nat.mul (Nat.mul hPN hPN) hPN) (Nat.sub d6 1)) d6
      let a3 := acc1AddMulSNat acc.2.2.2 wNeg wLo wHi (!negT, c3Lo, c3Hi)
      ∃ c0 c1 c2 c3 : ℝ,
        InAcc1 c0 a0 ∧ InAcc1 c1 a1 ∧ InAcc1 c2 a2 ∧ InAcc1 c3 a3 ∧
        fAcc ((mP : ℝ) / S + h * u) + w * Trace86.Hk ((eS : ℝ) / S - ((mP : ℝ) / S + h * u)) =
          c0 + c1 * u + c2 * u ^ 2 + c3 * u ^ 3 := by
    intro negT at0 hatEq htSign htAbs hfar
    dsimp only
    have hS128 : S ≤ 2 ^ 128 := by decide
    have hfarN : 23 * hPN + 1 ≤ 20 * at0 := Nat.ble_eq.mp hfar
    have hatPos : 0 < at0 := by omega
    have hsepN : hPN < at0 := by omega
    have ht_gt : h < |t0| := by rw [htAbs]; exact div_lt_div_of_pos_right (by exact_mod_cast hsepN) Sr_pos
    have htay := Hk_deg3_taylor_bound hh0.le ht_gt hu
    set err : ℝ := Trace86.Hk (t0 - h * u) -
      (Trace86.Hk t0 - h * Trace86.Hd t0 * u + h ^ 2 / 2 * Real.log |t0| * u ^ 2 - h ^ 3 / (6 * t0) * u ^ 3)
    have hlg : ((logDivBiased at0 S).1 : ℝ) - (LOG_BIAS : ℝ) ≤ (S : ℝ) * Real.log ((at0 : ℝ) / S) ∧
        (S : ℝ) * Real.log ((at0 : ℝ) / S) ≤ ((logDivBiased at0 S).2 : ℝ) - (LOG_BIAS : ℝ) :=
      AuxCommon.logDivBiased_sound hatPos S_pos (by omega) (hS128.trans (Nat.le_mul_of_pos_left _ hatPos))
    rw [← htAbs] at hlg
    have hhlg : ((Nat.div (logDivBiased at0 S).1 2 : ℕ) : ℝ) - (BIAS_HALF : ℝ) ≤ (S : ℝ) * ((1 / 2 : ℝ) * Real.log |t0|) ∧
        (S : ℝ) * ((1 / 2 : ℝ) * Real.log |t0|) ≤ ((Nat.div (Nat.add (logDivBiased at0 S).2 1) 2 : ℕ) : ℝ) - (BIAS_HALF : ℝ) := by
      have hB : (BIAS_HALF : ℝ) = (LOG_BIAS : ℝ) / 2 := by
        have h : 2 * BIAS_HALF = LOG_BIAS := by decide
        have hR : (2 : ℝ) * (BIAS_HALF : ℝ) = (LOG_BIAS : ℝ) := by exact_mod_cast h
        linarith
      have hfl : ((Nat.div (logDivBiased at0 S).1 2 : ℕ) : ℝ) ≤ ((logDivBiased at0 S).1 : ℝ) / 2 := Nat.cast_div_le
      have hcl : ((logDivBiased at0 S).2 : ℝ) / 2 ≤ ((Nat.div (Nat.add (logDivBiased at0 S).2 1) 2 : ℕ) : ℝ) := by
        rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
        exact_mod_cast (show (logDivBiased at0 S).2 ≤ (((logDivBiased at0 S).2 + 1) / 2) * 2 by omega)
      rw [hB]; exact ⟨by linarith [hlg.1], by linarith [hlg.2]⟩
    have hhlg34 : ((Nat.div (logDivBiased at0 S).1 2 : ℕ) : ℝ) - (BIAS_34 : ℝ) ≤ (S : ℝ) * ((1 / 2 : ℝ) * Real.log |t0| - 3 / 4) ∧
        (S : ℝ) * ((1 / 2 : ℝ) * Real.log |t0| - 3 / 4) ≤ ((Nat.div (Nat.add (logDivBiased at0 S).2 1) 2 : ℕ) : ℝ) - (BIAS_34 : ℝ) := by
      have hB : (BIAS_34 : ℝ) = (BIAS_HALF : ℝ) + (3 / 4 : ℝ) * (S : ℝ) := by
        have h : 4 * BIAS_34 = 4 * BIAS_HALF + 3 * S := by decide
        have hR : (4 : ℝ) * (BIAS_34 : ℝ) = 4 * (BIAS_HALF : ℝ) + 3 * (S : ℝ) := by exact_mod_cast h
        linarith
      rw [hB, mul_sub]; exact ⟨by linarith [hhlg.1], by linarith [hhlg.2]⟩
    have hlg1 : ((logDivBiased at0 S).1 : ℝ) - (BIAS_1 : ℝ) ≤ (S : ℝ) * (Real.log |t0| - 1) ∧
        (S : ℝ) * (Real.log |t0| - 1) ≤ ((logDivBiased at0 S).2 : ℝ) - (BIAS_1 : ℝ) := by
      have hB : (BIAS_1 : ℝ) = (LOG_BIAS : ℝ) + (S : ℝ) := by exact_mod_cast (by decide : BIAS_1 = LOG_BIAS + S)
      rw [hB, mul_sub, mul_one]; exact ⟨by linarith [hlg.1], by linarith [hlg.2]⟩
    have hat0_nn : 0 ≤ (at0 : ℝ) / S := by positivity
    have ht2L : ((Nat.div (Nat.mul at0 at0) S : ℕ) : ℝ) / S ≤ |t0| ^ 2 := by rw [htAbs, sq]; exact nat_pow_mul_lo le_rfl le_rfl
    have ht2H : |t0| ^ 2 ≤ ((Nat.div (Nat.add (Nat.mul at0 at0) Sm1) S : ℕ) : ℝ) / S := by rw [htAbs, sq]; exact nat_pow_mul_hi hat0_nn hat0_nn le_rfl le_rfl
    have hwt0 := sNat_mul_pos hw (sq_nonneg _) ht2L ht2H
    have hdenPos : 0 < Nat.sub at0 hPN := by change 0 < at0 - hPN; omega
    have hd24Pos : 0 < Nat.mul 24 (Nat.mul S (Nat.mul (Nat.sub at0 hPN) (Nat.sub at0 hPN))) :=
      Nat.mul_pos (by decide) (Nat.mul_pos S_pos (Nat.mul_pos hdenPos hdenPos))
    have h4eq : (S : ℝ) * (h ^ 4 / (24 * (|t0| - h) ^ 2)) =
        ((Nat.mul (Nat.mul hPN hPN) (Nat.mul hPN hPN) : ℕ) : ℝ) / ((Nat.mul 24 (Nat.mul S (Nat.mul (Nat.sub at0 hPN) (Nat.sub at0 hPN))) : ℕ) : ℝ) := by
      have hsubCast : ((Nat.sub at0 hPN : ℕ) : ℝ) = (at0 : ℝ) - (hPN : ℝ) := by change ((at0 - hPN : ℕ) : ℝ) = _; rw [Nat.cast_sub hsepN.le]
      have hne : (at0 : ℝ) - (hPN : ℝ) ≠ 0 := by rw [← hsubCast]; exact_mod_cast hdenPos.ne'
      dsimp [h]; rw [htAbs, ← sub_div]
      change _ = ((hPN * hPN * (hPN * hPN) : ℕ) : ℝ) / ((24 * (S * (Nat.sub at0 hPN * Nat.sub at0 hPN)) : ℕ) : ℝ)
      push_cast; rw [hsubCast]; field_simp [Sr_pos.ne', hne]
    have htail : (S : ℝ) * |err| ≤ ((Nat.div (Nat.add (Nat.mul (Nat.mul hPN hPN) (Nat.mul hPN hPN)) (Nat.sub (Nat.mul 24 (Nat.mul S (Nat.mul (Nat.sub at0 hPN) (Nat.sub at0 hPN)))) 1)) (Nat.mul 24 (Nat.mul S (Nat.mul (Nat.sub at0 hPN) (Nat.sub at0 hPN)))) : ℕ) : ℝ) :=
      (mul_le_mul_of_nonneg_left htay Sr_pos.le).trans (by rw [h4eq]; exact nat_div_ceil_r hd24Pos)
    have ha0_1 := acc1AddMulBiased_spec hf0 hwt0 hhlg34.1 hhlg34.2
    have hwErr := sNat_abs_err hw htail
    have ha0 := acc1AddPosNeg_spec ha0_1 hwErr.1 hwErr.2
    have hhtL : ((Nat.div (Nat.mul hPN at0) S : ℕ) : ℝ) / S ≤ h * |t0| := by rw [htAbs]; exact nat_pow_mul_lo le_rfl le_rfl
    have hhtH : h * |t0| ≤ ((Nat.div (Nat.add (Nat.mul hPN at0) Sm1) S : ℕ) : ℝ) / S := by rw [htAbs]; exact nat_pow_mul_hi hh0.le hat0_nn le_rfl le_rfl
    have hwt1 : InSNat (-(w * (h * t0))) (Bool.xor wNeg (!negT), Nat.div (Nat.mul wLo (Nat.div (Nat.mul hPN at0) S)) S,
        Nat.div (Nat.add (Nat.mul wHi (Nat.div (Nat.add (Nat.mul hPN at0) Sm1) S)) Sm1) S) := by
      have h1 := sNat_mul_pos hw (mul_nonneg hh0.le (abs_nonneg _)) hhtL hhtH
      cases negT with
      | false =>
        have hteq : t0 = |t0| := by rw [htAbs]; simpa using htSign
        rw [hteq]; simp only [Bool.not_false, Bool.xor_true]; exact sNat_neg_flip h1
      | true =>
        have hteq : t0 = -|t0| := by rw [htAbs]; simpa using htSign
        rw [hteq]; simp only [Bool.not_true, Bool.xor_false, mul_neg, neg_neg]; exact h1
    have ha1 := acc1AddMulBiased_spec hf1 hwt1 hlg1.1 hlg1.2
    have hh2L : ((Nat.div (Nat.mul hPN hPN) S : ℕ) : ℝ) / S ≤ h ^ 2 := by rw [sq]; exact nat_pow_mul_lo le_rfl le_rfl
    have hh2H : h ^ 2 ≤ ((Nat.div (Nat.add (Nat.mul hPN hPN) Sm1) S : ℕ) : ℝ) / S := by rw [sq]; exact nat_pow_mul_hi hh0.le hh0.le le_rfl le_rfl
    have hwt2 := sNat_mul_pos hw (sq_nonneg _) hh2L hh2H
    have ha2 := acc1AddMulBiased_spec hf2 hwt2 hhlg.1 hhlg.2
    have hd6Pos : 0 < Nat.mul 6 (Nat.mul S at0) := by change 0 < 6 * (S * at0); have := S_pos; positivity
    have h3eq : (S : ℝ) * (h ^ 3 / (6 * |t0|)) = ((Nat.mul (Nat.mul hPN hPN) hPN : ℕ) : ℝ) / ((Nat.mul 6 (Nat.mul S at0) : ℕ) : ℝ) := by
      dsimp [h]; rw [htAbs]; change _ = ((hPN * hPN * hPN : ℕ) : ℝ) / ((6 * (S * at0) : ℕ) : ℝ)
      push_cast; field_simp [Sr_pos.ne', (show (at0 : ℝ) ≠ 0 by exact_mod_cast hatPos.ne')]
    have hc3S : InSNat (-(h ^ 3 / (6 * t0))) (!negT, Nat.div (Nat.mul (Nat.mul hPN hPN) hPN) (Nat.mul 6 (Nat.mul S at0)),
        Nat.div (Nat.add (Nat.mul (Nat.mul hPN hPN) hPN) (Nat.sub (Nat.mul 6 (Nat.mul S at0)) 1)) (Nat.mul 6 (Nat.mul S at0))) := by
      have hlo6 : ((Nat.div (Nat.mul (Nat.mul hPN hPN) hPN) (Nat.mul 6 (Nat.mul S at0)) : ℕ) : ℝ) ≤ (S : ℝ) * (h ^ 3 / (6 * |t0|)) := by rw [h3eq]; exact nat_div_floor_r
      have hhi6 : (S : ℝ) * (h ^ 3 / (6 * |t0|)) ≤ ((Nat.div (Nat.add (Nat.mul (Nat.mul hPN hPN) hPN) (Nat.sub (Nat.mul 6 (Nat.mul S at0)) 1)) (Nat.mul 6 (Nat.mul S at0)) : ℕ) : ℝ) := by rw [h3eq]; exact nat_div_ceil_r hd6Pos
      cases negT with
      | true =>
        have htneg : t0 = -|t0| := by rw [htAbs]; simpa using htSign
        dsimp only [InSNat, Bool.not_true]
        have hEq : -(h ^ 3 / (6 * t0)) = h ^ 3 / (6 * |t0|) := by
          conv_lhs => rw [htneg]
          rw [mul_neg, div_neg]; ring
        rw [hEq]; exact ⟨hlo6, hhi6⟩
      | false =>
        have htpos : t0 = |t0| := by rw [htAbs]; simpa using htSign
        dsimp only [InSNat, Bool.not_false]
        have hEq : (S : ℝ) * (-(h ^ 3 / (6 * t0))) = -((S : ℝ) * (h ^ 3 / (6 * |t0|))) := by
          conv_lhs => rw [htpos]
          ring
        rw [hEq]; exact ⟨by linarith, by linarith⟩
    have ha3 := acc1AddMulSNat_spec hf3 hw hc3S
    refine ⟨f0 + w * |t0| ^ 2 * ((1 / 2 : ℝ) * Real.log |t0| - 3 / 4) + w * err,
            f1 + -(w * (h * t0)) * (Real.log |t0| - 1),
            f2 + w * h ^ 2 * ((1 / 2 : ℝ) * Real.log |t0|),
            f3 + w * (-(h ^ 3 / (6 * t0))), ha0, ha1, ha2, ha3, ?_⟩
    rw [hfeq, hsub_eq]; dsimp [err]; unfold Trace86.Hk Trace86.Hd; simp only [sq_abs, Real.log_abs]; ring
  have hcore_near : ∀ (at0 : ℕ) (wIv : Iv),
      |t0| = (at0 : ℝ) / S →
      Nat.ble (Nat.add (Nat.mul 23 hPN) 1) (Nat.mul 20 at0) = false →
      InIv w wIv →
      let loIv := hkNearIvBiased (Nat.add at0 hPN)
      let hiIv := hkNearIvBiased (Nat.sub at0 hPN)
      let c0Iv : Iv := (loIv.1, hiIv.2)
      ∃ c0 c1 c2 c3 : ℝ,
        InAcc1 c0 (acc1AddIv acc.1 (ivMul wIv c0Iv)) ∧ InAcc1 c1 acc.2.1 ∧ InAcc1 c2 acc.2.2.1 ∧ InAcc1 c3 acc.2.2.2 ∧
        fAcc ((mP : ℝ) / S + h * u) + w * Trace86.Hk ((eS : ℝ) / S - ((mP : ℝ) / S + h * u)) =
          c0 + c1 * u + c2 * u ^ 2 + c3 * u ^ 3 := by
    intro at0 wIv htAbs hfar hwIv
    dsimp only
    have hnearN : 20 * at0 ≤ 23 * hPN := by
      by_contra hc; have h1 : (23 * hPN + 1).ble (20 * at0) = true := Nat.ble_eq.mpr (by omega)
      change (23 * hPN + 1).ble (20 * at0) = false at hfar; rw [hfar] at h1; cases h1
    set rMax := Nat.add at0 hPN; set rMin := Nat.sub at0 hPN
    have hrMin0 : 0 ≤ (rMin : ℝ) / S := by positivity
    have hrMax2 : (rMax : ℝ) / S ≤ 2 := by
      rw [div_le_iff₀ Sr_pos]; exact_mod_cast (show rMax ≤ 2 * S by change at0 + hPN ≤ 2 * S; omega)
    have habs_lo : (rMin : ℝ) / S ≤ |t0 - h * u| := by
      have hhu : |h * u| ≤ h := by rw [abs_mul, abs_of_pos hh0]; nlinarith
      have htri : |t0| - |h * u| ≤ |t0 - h * u| := by have := abs_sub_abs_le_abs_sub t0 (h * u); linarith
      by_cases hle : hPN ≤ at0
      · have hsubR : (rMin : ℝ) = (at0 : ℝ) - (hPN : ℝ) := by change ((at0 - hPN : ℕ) : ℝ) = _; rw [Nat.cast_sub hle]
        rw [hsubR, sub_div]; rw [htAbs] at htri; dsimp [h] at htri ⊢; linarith
      · have hr0 : rMin = 0 := by change at0 - hPN = 0; omega
        rw [hr0]; simp only [Nat.cast_zero, zero_div]; exact abs_nonneg _
    have habs_hi : |t0 - h * u| ≤ (rMax : ℝ) / S := by
      have hhu : |h * u| ≤ h := by rw [abs_mul, abs_of_pos hh0]; nlinarith
      have htri : |t0 - h * u| ≤ |t0| + |h * u| := abs_sub t0 (h * u)
      have haddR : (rMax : ℝ) = (at0 : ℝ) + (hPN : ℝ) := by change ((at0 + hPN : ℕ) : ℝ) = _; push_cast; rfl
      rw [haddR, add_div]; rw [htAbs] at htri; dsimp [h] at htri ⊢; linarith
    have hmon := Hk_bounds_of_abs_mem hrMin0 habs_lo habs_hi hrMax2
    have hloIv := hkNearIvBiased_sound (r := rMax) (by change at0 + hPN ≤ 2 * S; omega)
    have hhiIv := hkNearIvBiased_sound (r := rMin) (by change at0 - hPN ≤ 2 * S; omega)
    have hc0Iv : InIv (Trace86.Hk (t0 - h * u)) ((hkNearIvBiased rMax).1, (hkNearIvBiased rMin).2) :=
      ⟨hloIv.1.trans (mul_le_mul_of_nonneg_left hmon.1 Sr_pos.le),
       (mul_le_mul_of_nonneg_left hmon.2 Sr_pos.le).trans hhiIv.2⟩
    have ha0 := acc1AddIv_spec hf0 (InIv_mul hwIv hc0Iv)
    refine ⟨f0 + w * Trace86.Hk (t0 - h * u), f1, f2, f3, ha0, hf1, hf2, hf3, ?_⟩
    rw [hfeq, hsub_eq]; ring
  have hwIv_ok : InIv w (match wNeg with | false => (Int.ofNat wLo, Int.ofNat wHi) | true => (Int.negOfNat wHi, Int.negOfNat wLo)) := by
    have hnegC : ∀ n : ℕ, ((Int.negOfNat n : ℤ) : ℝ) = -(n : ℝ) := fun n => by cases n <;> simp [Int.negOfNat]
    cases wNeg with
    | false => exact hw
    | true => dsimp only [InIv]; rw [hnegC, hnegC]; exact hw
  obtain ⟨hatEq, htSign, htAbs⟩ := int_abs_sign_pn (eS - mP)
  delta hkDeg3Acc; dsimp only
  cases hsub : Int.sub eS mP with
  | ofNat v =>
    have hsub' : eS - mP = (v : ℤ) := hsub
    rw [hsub'] at htSign htAbs; dsimp only at htSign htAbs ⊢
    cases hfar : Nat.ble (Nat.add (Nat.mul 23 hPN) 1) (Nat.mul 20 v) with
    | true => exact hcore_far false v (by rw [hsub']; exact (Int.natAbs_natCast v).symm) (by simp [t0, hsub']) (by simpa [t0, hsub'] using htAbs) hfar
    | false =>
      cases wNeg <;> exact hcore_near v _ (by simpa [t0, hsub'] using htAbs) hfar hwIv_ok
  | negSucc v =>
    have hsub' : eS - mP = Int.negSucc v := hsub
    rw [hsub'] at htSign htAbs; dsimp only at htSign htAbs ⊢
    cases hfar : Nat.ble (Nat.add (Nat.mul 23 hPN) 1) (Nat.mul 20 (Nat.add v 1)) with
    | true => exact hcore_far true (Nat.add v 1) (by rw [hsub']; rfl) (by simpa [t0, hsub'] using htSign) (by simpa [t0, hsub'] using htAbs) hfar
    | false =>
      cases wNeg <;> exact hcore_near (Nat.add v 1) _ (by simpa [t0, hsub'] using htAbs) hfar hwIv_ok

theorem hkDeg3AccJump_sound {fAcc : ℝ → ℝ} {acc : Acc4} {sLR sRR : ℝ} {sL sR : Iv}
    {eS mP : Int} {hPN hSq h3 h4 h2Lo h2Hi : ℕ}
    (hacc : Acc4Encl fAcc ((mP : ℝ) / S) ((hPN : ℝ) / S) acc)
    (hsL : InIv sLR sL) (hsR : InIv sRR sR)
    (hhPN : 0 < hPN) (hhHalf : 2 * hPN ≤ S)
    (hhSq : hSq = Nat.mul hPN hPN) (hh3 : h3 = Nat.mul hSq hPN) (hh4 : h4 = Nat.mul hSq hSq)
    (hh2Lo : h2Lo = Nat.div hSq S) (hh2Hi : h2Hi = Nat.div (Nat.add hSq Sm1) S)
    (hbnd : (eS - mP).natAbs < S * 2 ^ 128) :
    Acc4Encl (fun x => fAcc x + (-2 : ℝ) * (sRR - sLR) * Trace86.Hk ((eS : ℝ) / S - x))
      ((mP : ℝ) / S) ((hPN : ℝ) / S)
      (hkDeg3AccJump acc sL sR eS mP hPN h3 h4 h2Lo h2Hi) := by
  have hj := InIv_sub hsR hsL
  unfold hkDeg3AccJump; dsimp only
  cases hlo : Int.sub sR.1 sL.2 with
  | ofNat a =>
    cases hhi : Int.sub sR.2 sL.1 with
    | ofNat b =>
      dsimp only
      have hwS : InSNat ((-2 : ℝ) * (sRR - sLR)) (true, Nat.mul 2 a, Nat.mul 2 b) := by
        rcases hj with ⟨h1, h2⟩
        change ((Int.sub sR.1 sL.2 : Int) : ℝ) ≤ _ at h1
        change _ ≤ ((Int.sub sR.2 sL.1 : Int) : ℝ) at h2
        rw [hlo] at h1; rw [hhi] at h2
        dsimp only [InSNat]; change -((2 * b : ℕ) : ℝ) ≤ _ ∧ _ ≤ -((2 * a : ℕ) : ℝ)
        simp only [Int.ofNat_eq_natCast, Int.cast_natCast] at h1 h2
        push_cast at h1 h2 ⊢; exact ⟨by linarith, by linarith⟩
      exact hkDeg3Acc_sound hacc hwS hhPN hhHalf hhSq hh3 hh4 hh2Lo hh2Hi hbnd
    | negSucc b =>
      dsimp only
      have hwIv : InIv ((-2 : ℝ) * (sRR - sLR)) (ivScaleInt (Int.ofNat a, Int.negSucc b) (-2)) := by
        have h0 := InIv_scaleInt (-2) hj
        change InIv _ (ivScaleInt (Int.sub sR.1 sL.2, Int.sub sR.2 sL.1) (-2)) at h0
        rw [hlo, hhi] at h0; simpa using h0
      exact acc4AddPoly3_spec hacc (Poly3Encl_mulIv hwIv (hkDeg3FastCore_sound hhPN hhHalf hhSq hh3 hh4 hh2Lo hh2Hi hbnd))
  | negSucc a =>
    cases hhi : Int.sub sR.2 sL.1 with
    | negSucc b =>
      dsimp only
      have hwS : InSNat ((-2 : ℝ) * (sRR - sLR)) (false, Nat.mul 2 (Nat.add b 1), Nat.mul 2 (Nat.add a 1)) := by
        rcases hj with ⟨h1, h2⟩
        change ((Int.sub sR.1 sL.2 : Int) : ℝ) ≤ _ at h1
        change _ ≤ ((Int.sub sR.2 sL.1 : Int) : ℝ) at h2
        rw [hlo] at h1; rw [hhi] at h2
        simp only [Int.cast_negSucc] at h1 h2
        dsimp only [InSNat]; change ((2 * (b + 1) : ℕ) : ℝ) ≤ _ ∧ _ ≤ ((2 * (a + 1) : ℕ) : ℝ)
        push_cast at h1 h2 ⊢; exact ⟨by linarith, by linarith⟩
      exact hkDeg3Acc_sound hacc hwS hhPN hhHalf hhSq hh3 hh4 hh2Lo hh2Hi hbnd
    | ofNat b =>
      dsimp only
      have hwIv : InIv ((-2 : ℝ) * (sRR - sLR)) (ivScaleInt (Int.negSucc a, Int.ofNat b) (-2)) := by
        have h0 := InIv_scaleInt (-2) hj
        change InIv _ (ivScaleInt (Int.sub sR.1 sL.2, Int.sub sR.2 sL.1) (-2)) at h0
        rw [hlo, hhi] at h0; simpa using h0
      exact acc4AddPoly3_spec hacc (Poly3Encl_mulIv hwIv (hkDeg3FastCore_sound hhPN hhHalf hhSq hh3 hh4 hh2Lo hh2Hi hbnd))

theorem evalRunHkLoopAcc_sound {N : ℕ} {e G : ℕ → ℝ} {getKnot : Nat → Int} {getHeight getSlope : Nat → Iv}
    {getKS : Nat → Int × Iv}
    (hD : DataValid N e G getKnot getHeight getSlope)
    (hKS : ∀ i ≤ N, (getKS i).1 = getKnot i ∧ (getKS i).2 = getSlope i)
    {mP : Int} {hPN hSq h3 h4 h2Lo h2Hi r0 r1 : ℕ}
    (hhPN : 0 < hPN) (hhHalf : 2 * hPN ≤ S)
    (hhSq : hSq = Nat.mul hPN hPN) (hh3 : h3 = Nat.mul hSq hPN) (hh4 : h4 = Nat.mul hSq hSq)
    (hh2Lo : h2Lo = Nat.div hSq S) (hh2Hi : h2Hi = Nat.div (Nat.add hSq Sm1) S)
    (hmPbnd : mP.natAbs ≤ 8 * S) (hr1N : r1 ≤ N) :
    ∀ (n i0 : ℕ) (sL : Iv) (fAcc : ℝ → ℝ) (acc : Acc4),
      r0 ≤ i0 → i0 + n ≤ r1 + 1 →
      (0 < n → InIv (if r0 < i0 then slope e G (i0 - 1) else 0) sL) →
      Acc4Encl fAcc ((mP : ℝ) / S) ((hPN : ℝ) / S) acc →
      Acc4Encl (fun x => fAcc x + ∑ i ∈ Finset.Ico i0 (i0 + n),
          (-2 : ℝ) * (((if i < r1 then slope e G i else 0) - (if r0 < i then slope e G (i - 1) else 0)) * Hk (x - e i)))
        ((mP : ℝ) / S) ((hPN : ℝ) / S)
        (evalRunHkLoopAcc getKS mP hPN h3 h4 h2Lo h2Hi r1 n i0 sL acc) := by
  intro n
  induction n with
  | zero => intro i0 sL fAcc acc _ _ _ hacc; simpa [evalRunHkLoopAcc] using hacc
  | succ n ih =>
    intro i0 sL fAcc acc hi0 hi1 hsL_hyp hacc
    have hi0N : i0 ≤ N := by omega
    obtain ⟨hkEq, hsEq⟩ := hKS i0 hi0N
    have hsL : InIv (if r0 < i0 then slope e G (i0 - 1) else 0) sL := hsL_hyp (Nat.succ_pos n)
    have hsR : InIv (if i0 < r1 then slope e G i0 else 0)
        (match Nat.ble (Nat.add i0 1) r1 with | true => (getKS i0).2 | false => ivZero) := by
      rw [hsEq]
      cases h1 : Nat.ble (Nat.add i0 1) r1 with
      | true =>
        have hlt : i0 < r1 := by have := Nat.le_of_ble_eq_true h1; change i0 + 1 ≤ r1 at this; omega
        simp only [hlt, ↓reduceIte]; exact hD.2.2.2.2.2.2.2 i0 (by omega)
      | false =>
        have hge : ¬(i0 < r1) := by intro hc; have := Nat.ble_eq.mpr (show Nat.add i0 1 ≤ r1 by change i0 + 1 ≤ r1; omega); rw [this] at h1; cases h1
        simp only [hge, ↓reduceIte]; exact InIv_zero
    have hkb := hD.2.2.2.2.2.1 i0 hi0N
    have hbnd : ((getKS i0).1 - mP).natAbs < S * 2 ^ 128 := by
      rw [hkEq]; have hkb1 : (0 : Int) ≤ getKnot i0 := hkb.1; have hkb2 : getKnot i0 ≤ 8 * (S : Int) := hkb.2
      have h1 : (getKnot i0 - mP).natAbs ≤ 16 * S := by omega
      have h16 : 16 < 2 ^ 128 := by decide
      nlinarith [S_pos]
    have hadd0 := hkDeg3AccJump_sound hacc hsL hsR hhPN hhHalf hhSq hh3 hh4 hh2Lo hh2Hi hbnd
    have hadd : Acc4Encl
        (fun x => fAcc x + (-2 : ℝ) * (((if i0 < r1 then slope e G i0 else 0) - (if r0 < i0 then slope e G (i0 - 1) else 0)) * Hk (x - e i0)))
        ((mP : ℝ) / S) ((hPN : ℝ) / S)
        (hkDeg3AccJump acc sL (match Nat.ble (Nat.add i0 1) r1 with | true => (getKS i0).2 | false => ivZero) (getKS i0).1 mP hPN h3 h4 h2Lo h2Hi) := by
      convert hadd0 using 1; funext x
      rw [hkEq, hD.2.2.2.2.1 i0 hi0N, ← Hk_neg, neg_sub]; ring
    have hsNext : 0 < n → InIv (if r0 < i0 + 1 then slope e G (i0 + 1 - 1) else 0)
        (match Nat.ble (Nat.add i0 1) r1 with | true => (getKS i0).2 | false => ivZero) := fun hn => by
      have hi0lt : i0 < r1 := by omega
      have hr0lt : r0 < i0 + 1 := by omega
      simpa only [hi0lt, hr0lt, Nat.add_sub_cancel, ↓reduceIte] using hsR
    have hrec := ih (i0 + 1) _ _ _ (by omega) (by omega) hsNext hadd
    unfold evalRunHkLoopAcc; dsimp only
    convert hrec using 1
    · funext x
      rw [show i0 + (n + 1) = (i0 + 1) + n by omega, Finset.sum_eq_sum_Ico_succ_bot (by omega : i0 < i0 + 1 + n)]; ring
    · rfl

theorem evalRunsLoopAcc_sound {N : ℕ} {e G : ℕ → ℝ} {getKnot : Nat → Int} {getHeight getSlope : Nat → Iv}
    {getKS : Nat → Int × Iv}
    (hD : DataValid N e G getKnot getHeight getSlope)
    (hKS : ∀ i ≤ N, (getKS i).1 = getKnot i ∧ (getKS i).2 = getSlope i)
    {mP : Int} {hPN hSq h3 h4 h2Lo h2Hi : ℕ}
    (hhPN : 0 < hPN) (hhHalf : 2 * hPN ≤ S)
    (hhSq : hSq = Nat.mul hPN hPN) (hh3 : h3 = Nat.mul hSq hPN) (hh4 : h4 = Nat.mul hSq hSq)
    (hh2Lo : h2Lo = Nat.div hSq S) (hh2Hi : h2Hi = Nat.div (Nat.add hSq Sm1) S)
    (hmPbnd : mP.natAbs ≤ 8 * S) :
    ∀ (runs : List (Nat × Nat)) (fAcc : ℝ → ℝ) (acc : Acc4),
      Acc4Encl fAcc ((mP : ℝ) / S) ((hPN : ℝ) / S) acc →
      (evalRunsLoopAcc getKS getHeight mP hPN hSq h3 h4 h2Lo h2Hi N runs acc).1 = true →
      Acc4Encl (fun x => fAcc x + runsNegTwoPot e G runs x) ((mP : ℝ) / S) ((hPN : ℝ) / S)
        (evalRunsLoopAcc getKS getHeight mP hPN hSq h3 h4 h2Lo h2Hi N runs acc).2 := by
  intro runs
  induction runs with
  | nil => intro fAcc acc hacc _; simpa [evalRunsLoopAcc, runsNegTwoPot_nil] using hacc
  | cons r rest ih =>
    rcases r with ⟨r0, r1⟩
    intro fAcc acc hacc hok
    unfold evalRunsLoopAcc at hok ⊢; dsimp only at hok ⊢
    cases hchk : ((Nat.beq r0 0 || Nat.ble (Nat.add hPN 1) (Int.sub (getKS r0).1 mP).natAbs) &&
        (Nat.ble N r1 || Nat.ble (Nat.add hPN 1) (Int.sub (getKS r1).1 mP).natAbs) &&
        Nat.ble (Nat.add r0 1) r1 && Nat.ble r1 N) with
    | false => rw [hchk] at hok; cases hok
    | true =>
      rw [hchk] at hok; dsimp only at hok ⊢
      simp only [Bool.and_eq_true, Bool.or_eq_true] at hchk
      obtain ⟨⟨⟨hokA0, hokB0⟩, h01_b⟩, h1N_b⟩ := hchk
      have h01 : r0 < r1 := Nat.ble_eq.mp h01_b
      have h1N : r1 ≤ N := Nat.ble_eq.mp h1N_b
      have hokA : r0 = 0 ∨ hPN < ((getKS r0).1 - mP).natAbs :=
        hokA0.imp Nat.eq_of_beq_eq_true (fun h => Nat.ble_eq.mp h)
      have hokB : N ≤ r1 ∨ hPN < ((getKS r1).1 - mP).natAbs :=
        hokB0.imp (fun h => Nat.ble_eq.mp h) (fun h => Nat.ble_eq.mp h)
      have hk0Eq : (getKS r0).1 = getKnot r0 := (hKS r0 (by omega)).1
      have hk1Eq : (getKS r1).1 = getKnot r1 := (hKS r1 h1N).1
      have hHd_neg : ∀ t : ℝ, Trace86.Hd (-t) = -Trace86.Hd t := fun t => by
        unfold Trace86.Hd; rw [Real.log_neg_eq_log]; ring
      set acc1 := match Nat.ble (Nat.add r1 1) N with
        | true =>
          let h1 := getHeight r1
          match h1.1, h1.2 with
          | Int.ofNat a, Int.ofNat b => hdDeg3Acc acc true (Nat.mul 2 a) (Nat.mul 2 b) (getKS r1).1 mP hPN hSq h3 h4
          | _, _ => hdDeg3AccIv acc (ivScaleInt h1 (-2)) (getKS r1).1 mP hPN hSq h3 h4
        | false => acc
      have hacc1 : Acc4Encl (fun x => fAcc x + 2 * G r1 * Trace86.Hd (x - e r1)) ((mP : ℝ) / S) ((hPN : ℝ) / S) acc1 := by
        dsimp only [acc1]
        cases hlt : Nat.ble (Nat.add r1 1) N with
        | true =>
          have hr1lt : r1 < N := Nat.ble_eq.mp hlt
          have hsep : hPN < ((getKS r1).1 - mP).natAbs := hokB.resolve_left (by omega)
          have hkb := hD.2.2.2.2.2.1 r1 h1N
          have hbnd : ((getKS r1).1 - mP).natAbs < S * 2 ^ 128 := by
            rw [hk1Eq]; have hkb1 : (0 : Int) ≤ getKnot r1 := hkb.1; have hkb2 : getKnot r1 ≤ 8 * (S : Int) := hkb.2
            have h1 : (getKnot r1 - mP).natAbs ≤ 16 * S := by omega
            have h16 : 16 < 2 ^ 128 := by decide
            nlinarith [S_pos]
          have hG1 := hD.2.2.2.2.2.2.1 r1 h1N
          have hconv : (fun x => fAcc x + 2 * G r1 * Trace86.Hd (x - e r1)) =
              (fun x => fAcc x + ((-2 : ℝ) * G r1) * Trace86.Hd (((getKS r1).1 : ℝ) / S - x)) := by
            funext x; rw [hk1Eq, hD.2.2.2.2.1 r1 h1N, show (getKnot r1 : ℝ) / S - x = -(x - (getKnot r1 : ℝ) / S) by ring, hHd_neg]; ring
          rw [hconv]
          cases h1a : (getHeight r1).1 with
          | ofNat a =>
            cases h1b : (getHeight r1).2 with
            | ofNat b =>
              dsimp only
              have hwS : InSNat ((-2 : ℝ) * G r1) (true, Nat.mul 2 a, Nat.mul 2 b) := by
                rcases hG1 with ⟨g1, g2⟩; rw [h1a] at g1; rw [h1b] at g2
                dsimp only [InSNat]; change -((2 * b : ℕ) : ℝ) ≤ _ ∧ _ ≤ -((2 * a : ℕ) : ℝ)
                simp only [Int.ofNat_eq_natCast, Int.cast_natCast] at g1 g2
                push_cast at g1 g2 ⊢; exact ⟨by linarith, by linarith⟩
              exact hdDeg3Acc_sound hacc hwS hhPN hhSq hh3 hh4 hsep hbnd
            | negSucc b =>
              dsimp only; exact hdDeg3AccIv_sound hacc (by simpa using InIv_scaleInt (-2) hG1) hhPN hhSq hh3 hh4 hsep hbnd
          | negSucc a =>
            dsimp only; exact hdDeg3AccIv_sound hacc (by simpa using InIv_scaleInt (-2) hG1) hhPN hhSq hh3 hh4 hsep hbnd
        | false =>
          have hr1N : r1 = N := by
            by_contra hc; have := Nat.ble_eq.mpr (show Nat.add r1 1 ≤ N by change r1 + 1 ≤ N; omega); rw [this] at hlt; cases hlt
          have hGN : G r1 = 0 := by rw [hr1N]; exact hD.2.2.2.1
          simpa [hGN] using hacc
      set acc2 := match Nat.ble 1 r0 with
        | true =>
          let h0 := getHeight r0
          match h0.1, h0.2 with
          | Int.ofNat a, Int.ofNat b => hdDeg3Acc acc1 false (Nat.mul 2 a) (Nat.mul 2 b) (getKS r0).1 mP hPN hSq h3 h4
          | _, _ => hdDeg3AccIv acc1 (ivScaleInt h0 2) (getKS r0).1 mP hPN hSq h3 h4
        | false => acc1
      have hacc2 : Acc4Encl (fun x => fAcc x + 2 * G r1 * Trace86.Hd (x - e r1) - 2 * G r0 * Trace86.Hd (x - e r0))
          ((mP : ℝ) / S) ((hPN : ℝ) / S) acc2 := by
        dsimp only [acc2]
        cases hpos : Nat.ble 1 r0 with
        | true =>
          have hr0pos : 0 < r0 := Nat.ble_eq.mp hpos
          have hsep : hPN < ((getKS r0).1 - mP).natAbs := hokA.resolve_left (by omega)
          have hkb := hD.2.2.2.2.2.1 r0 (by omega)
          have hbnd : ((getKS r0).1 - mP).natAbs < S * 2 ^ 128 := by
            rw [hk0Eq]; have hkb1 : (0 : Int) ≤ getKnot r0 := hkb.1; have hkb2 : getKnot r0 ≤ 8 * (S : Int) := hkb.2
            have h1 : (getKnot r0 - mP).natAbs ≤ 16 * S := by omega
            have h16 : 16 < 2 ^ 128 := by decide
            nlinarith [S_pos]
          have hG0 := hD.2.2.2.2.2.2.1 r0 (by omega)
          have hconv : (fun x => fAcc x + 2 * G r1 * Trace86.Hd (x - e r1) - 2 * G r0 * Trace86.Hd (x - e r0)) =
              (fun x => (fAcc x + 2 * G r1 * Trace86.Hd (x - e r1)) + (2 * G r0) * Trace86.Hd (((getKS r0).1 : ℝ) / S - x)) := by
            funext x; rw [hk0Eq, hD.2.2.2.2.1 r0 (by omega), show (getKnot r0 : ℝ) / S - x = -(x - (getKnot r0 : ℝ) / S) by ring, hHd_neg]; ring
          rw [hconv]
          cases h0a : (getHeight r0).1 with
          | ofNat a =>
            cases h0b : (getHeight r0).2 with
            | ofNat b =>
              dsimp only
              have hwS : InSNat (2 * G r0) (false, Nat.mul 2 a, Nat.mul 2 b) := by
                rcases hG0 with ⟨g1, g2⟩; rw [h0a] at g1; rw [h0b] at g2
                dsimp only [InSNat]; change ((2 * a : ℕ) : ℝ) ≤ _ ∧ _ ≤ ((2 * b : ℕ) : ℝ)
                simp only [Int.ofNat_eq_natCast, Int.cast_natCast] at g1 g2
                push_cast at g1 g2 ⊢; exact ⟨by linarith, by linarith⟩
              exact hdDeg3Acc_sound hacc1 hwS hhPN hhSq hh3 hh4 hsep hbnd
            | negSucc b =>
              dsimp only; exact hdDeg3AccIv_sound hacc1 (by simpa using InIv_scaleInt 2 hG0) hhPN hhSq hh3 hh4 hsep hbnd
          | negSucc a =>
            dsimp only; exact hdDeg3AccIv_sound hacc1 (by simpa using InIv_scaleInt 2 hG0) hhPN hhSq hh3 hh4 hsep hbnd
        | false =>
          have hr00 : r0 = 0 := by
            by_contra hc; have := Nat.ble_eq.mpr (show 1 ≤ r0 by omega); rw [this] at hpos; cases hpos
          have hG0 : G r0 = 0 := by rw [hr00]; exact hD.2.2.1
          simpa [hG0] using hacc1
      have hacc3 := evalRunHkLoopAcc_sound hD hKS hhPN hhHalf hhSq hh3 hh4 hh2Lo hh2Hi hmPbnd h1N
        (Nat.sub (Nat.add r1 1) r0) r0 ivZero _ acc2 le_rfl (by change r0 + (r1 + 1 - r0) ≤ r1 + 1; omega)
        (fun _ => by simp [InIv_zero]) hacc2
      have hacc3' : Acc4Encl (fun x => fAcc x + (-2) * ∑ k ∈ Finset.Ico r0 r1, ∫ y, Real.log |x - y| * pwPiece e G k y)
          ((mP : ℝ) / S) ((hPN : ℝ) / S)
          (evalRunHkLoopAcc getKS mP hPN h3 h4 h2Lo h2Hi r1 (Nat.sub (Nat.add r1 1) r0) r0 ivZero acc2) := by
        convert hacc3 using 1; funext x
        have hsubEq : r0 + Nat.sub (Nat.add r1 1) r0 = r1 + 1 := by change r0 + (r1 + 1 - r0) = r1 + 1; omega
        rw [hsubEq, sum_integral_log_mul_pwPiece_run hD.1 h01 h1N x, ← Finset.mul_sum]; ring
      have hrec := ih _ _ hacc3' hok
      convert hrec using 1
      · funext x; rw [runsNegTwoPot_cons]; ring
      · rfl

noncomputable def hkCVal (bias : ℕ) (c : HkC) : ℝ :=
  (c.1 : ℝ) - (c.2.1 : ℝ) + (bias : ℝ) * ((c.2.2.1 : ℝ) - (c.2.2.2 : ℝ))

noncomputable def pairVal (p : ℕ × ℕ) : ℝ :=
  (p.1 : ℝ) - (p.2 : ℝ)

private lemma poly3Encl_add {f g : ℝ → ℝ} {m h : ℝ} {p q : Poly3}
    (hf : Poly3Encl f m h p) (hg : Poly3Encl g m h q) :
    Poly3Encl (fun x => f x + g x) m h (poly3Add p q) := fun u hu => by
  obtain ⟨a0, a1, a2, a3, ha0, ha1, ha2, ha3, hfeq⟩ := hf u hu
  obtain ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, hgeq⟩ := hg u hu
  exact ⟨a0 + b0, a1 + b1, a2 + b2, a3 + b3,
    InIv_add ha0 hb0, InIv_add ha1 hb1, InIv_add ha2 hb2, InIv_add ha3 hb3, by dsimp only; rw [hfeq, hgeq]; ring⟩

private lemma hkCVal_add (bias : ℕ) (c : HkC) (neg : Bool) (vLg vB : ℕ) :
    hkCVal bias (hkCAdd c neg vLg vB) =
      hkCVal bias c + (if neg then -1 else 1) * ((vLg : ℝ) - (bias : ℝ) * (vB : ℝ)) := by
  cases neg <;> simp only [hkCVal, hkCAdd, Bool.false_eq_true, ↓reduceIte, Nat.add_eq] <;> push_cast <;> ring

private lemma hkCVal_pos_neg (bias : ℕ) (c : HkC) :
    hkCVal bias c =
      ((Nat.add c.1 (Nat.mul bias c.2.2.1) : ℕ) : ℝ) -
      ((Nat.add c.2.1 (Nat.mul bias c.2.2.2) : ℕ) : ℝ) := by
  simp only [hkCVal, Nat.add_eq, Nat.mul_eq]; push_cast; ring

private lemma pairVal_add (p : ℕ × ℕ) (neg : Bool) (v : ℕ) :
    pairVal (pairAdd p neg v) = pairVal p + (if neg then -1 else 1) * (v : ℝ) := by
  cases neg <;> simp only [pairVal, pairAdd, Bool.false_eq_true, ↓reduceIte, Nat.add_eq] <;> push_cast <;> ring

private lemma divSInt_spec {pos neg den : ℕ} (hden : 0 < den) :
    |((pos : ℝ) - (neg : ℝ)) / (den : ℝ) - (divSInt pos neg den : ℝ)| ≤ 1 := by
  have hdR : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  have hnegC : ∀ n : ℕ, ((Int.negOfNat n : ℤ) : ℝ) = -(n : ℝ) := fun n => by cases n <;> simp [Int.negOfNat]
  have hdiv_bnd : ∀ n : ℕ, ((Nat.div n den : ℕ) : ℝ) ≤ (n : ℝ) / (den : ℝ) ∧
      (n : ℝ) / (den : ℝ) ≤ ((Nat.div n den : ℕ) : ℝ) + 1 := fun n => by
    refine ⟨Nat.cast_div_le, ?_⟩
    rw [div_le_iff₀ hdR]
    exact_mod_cast (show n ≤ (n / den + 1) * den by
      have hdm := Nat.div_add_mod n den
      have hlt := Nat.mod_lt n hden
      have hmul := Nat.add_mul (n / den) 1 den
      rw [Nat.mul_comm] at hdm; rw [one_mul] at hmul; omega)
  unfold divSInt
  cases h : Nat.ble neg pos with
  | true =>
    have hle : neg ≤ pos := Nat.ble_eq.mp h
    have hsub : ((Nat.sub pos neg : ℕ) : ℝ) = (pos : ℝ) - (neg : ℝ) := by
      change ((pos - neg : ℕ) : ℝ) = _; exact Nat.cast_sub hle
    obtain ⟨h1, h2⟩ := hdiv_bnd (Nat.sub pos neg)
    rw [hsub] at h1 h2
    simp only [Int.ofNat_eq_natCast, Int.cast_natCast, abs_le]
    exact ⟨by linarith, by linarith⟩
  | false =>
    have hlt : pos < neg := Nat.lt_of_not_ge (fun hc => by rw [Nat.ble_eq.mpr hc] at h; cases h)
    have hsub : ((Nat.sub neg pos : ℕ) : ℝ) = (neg : ℝ) - (pos : ℝ) := by
      change ((neg - pos : ℕ) : ℝ) = _; exact Nat.cast_sub hlt.le
    obtain ⟨h1, h2⟩ := hdiv_bnd (Nat.sub neg pos)
    rw [hsub] at h1 h2
    rw [hnegC, abs_le]
    have hnegdiv : ((pos : ℝ) - (neg : ℝ)) / (den : ℝ) = -(((neg : ℝ) - (pos : ℝ)) / (den : ℝ)) := by ring
    rw [hnegdiv]; exact ⟨by linarith, by linarith⟩

private lemma nat_div_err_le_one {a b : ℕ} (hb : 0 < b) :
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

private lemma sp_eqs :
    (SP2 : ℝ) = (S : ℝ) ^ 2 ∧ (SP3 : ℝ) = (S : ℝ) ^ 3 ∧ (SP4 : ℝ) = (S : ℝ) ^ 4 ∧
    (SP2_2 : ℝ) = 2 * (S : ℝ) ^ 2 ∧ (SP3_6 : ℝ) = 6 * (S : ℝ) ^ 3 ∧
    (SP4_12 : ℝ) = 12 * (S : ℝ) ^ 4 ∧ (SP4_24 : ℝ) = 24 * (S : ℝ) ^ 4 ∧
    SP2m1 = Nat.sub SP2 1 ∧ SP3m1 = Nat.sub SP3 1 ∧
    SP4_12m1 = Nat.sub SP4_12 1 ∧ SP4_24m1 = Nat.sub SP4_24 1 ∧
    0 < SP2 ∧ 0 < SP3 ∧ 0 < SP2_2 ∧ 0 < SP3_6 ∧ 0 < SP4_12 ∧ 0 < SP4_24 := by
  have h2 : SP2 = S * S := by decide
  have h3 : SP3 = S * S * S := by decide
  have h4 : SP4 = S * S * S * S := by decide
  have h22 : SP2_2 = 2 * SP2 := by decide
  have h36 : SP3_6 = 6 * SP3 := by decide
  have h412 : SP4_12 = 12 * SP4 := by decide
  have h424 : SP4_24 = 24 * SP4 := by decide
  have h2R : (SP2 : ℝ) = (S : ℝ) ^ 2 := by rw [sq]; exact_mod_cast h2
  have h3R : (SP3 : ℝ) = (S : ℝ) ^ 3 := by rw [show (S : ℝ) ^ 3 = (S : ℝ) * (S : ℝ) * (S : ℝ) by ring]; exact_mod_cast h3
  have h4R : (SP4 : ℝ) = (S : ℝ) ^ 4 := by rw [show (S : ℝ) ^ 4 = (S : ℝ) * (S : ℝ) * (S : ℝ) * (S : ℝ) by ring]; exact_mod_cast h4
  refine ⟨h2R, h3R, h4R, ?_, ?_, ?_, ?_, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide⟩
  · rw [← h2R]; exact_mod_cast h22
  · rw [← h3R]; exact_mod_cast h36
  · rw [← h4R]; exact_mod_cast h412
  · rw [← h4R]; exact_mod_cast h424

private lemma sNat_decomp {w : ℝ} {wNeg : Bool} {wLo wHi : ℕ} (hw : InSNat w (wNeg, wLo, wHi)) :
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

private lemma log_abs_bounds {at0 : ℕ} (hpos : 0 < at0) (hle : at0 ≤ 16 * S) :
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

def HkMainValid (f : ℝ → ℝ) (m : ℝ) (hPN : ℕ) (c0 c1 c2 : HkC) (c3 : ℕ × ℕ) (er : HkE) : Prop :=
  ∀ u : ℝ, |u| ≤ 1 →
    ∃ f0 f1 f2 f3 : ℝ,
      f (m + ((hPN : ℝ) / S) * u) = f0 + f1 * u + f2 * u ^ 2 + f3 * u ^ 3 ∧
      |(S : ℝ) * f0 - hkCVal BIAS_34 c0 / (SP3 : ℝ)| +
      |(S : ℝ) * f1 - (hPN : ℝ) * hkCVal BIAS_1 c1 / (SP3 : ℝ)| +
      |(S : ℝ) * f2 - (hPN : ℝ) ^ 2 * hkCVal BIAS_HALF c2 / (SP3 : ℝ)| +
      |(S : ℝ) * f3 - (hPN : ℝ) ^ 3 * pairVal c3 / (SP3_6 : ℝ)| ≤
        2 * (er.1 : ℝ) / (SP3 : ℝ) +
        (hPN : ℝ) ^ 4 * ((er.2.1 : ℝ) + (er.2.2.2 : ℝ)) / (SP4_24 : ℝ) +
        17689 * (er.2.2.1 : ℝ) + (er.2.2.2 : ℝ)

def HkAccValid (f : ℝ → ℝ) (m : ℝ) (hPN : ℕ) (a : HkAcc) : Prop :=
  ∃ fE fM : ℝ → ℝ, (∀ x, f x = fE x + fM x) ∧
    Poly3Encl fE m ((hPN : ℝ) / S) a.2.2.2.2.2 ∧
    HkMainValid fM m hPN a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1

def HdMainValid (f : ℝ → ℝ) (m : ℝ) (hPN : ℕ) (c0 c1 : HkC) (c2 c3 : ℕ × ℕ) (er : HkE) : Prop :=
  ∀ u : ℝ, |u| ≤ 1 →
    ∃ f0 f1 f2 f3 : ℝ,
      f (m + ((hPN : ℝ) / S) * u) = f0 + f1 * u + f2 * u ^ 2 + f3 * u ^ 3 ∧
      |(S : ℝ) * f0 - hkCVal BIAS_1 c0 / (SP2 : ℝ)| +
      |(S : ℝ) * f1 - (hPN : ℝ) * hkCVal LOG_BIAS c1 / (SP2 : ℝ)| +
      |(S : ℝ) * f2 - (hPN : ℝ) ^ 2 * pairVal c2 / (SP2_2 : ℝ)| +
      |(S : ℝ) * f3 - (hPN : ℝ) ^ 3 * pairVal c3 / (SP3_6 : ℝ)| ≤
        2 * (er.1 : ℝ) / (SP2 : ℝ) +
        (hPN : ℝ) ^ 4 * ((er.2.1 : ℝ) + (er.2.2.2 : ℝ)) / (SP4_12 : ℝ) +
        2130 * (er.2.2.1 : ℝ) + (er.2.2.2 : ℝ)

def HdAccValid (f : ℝ → ℝ) (m : ℝ) (hPN : ℕ) (a : HdAcc) : Prop :=
  ∃ fE fM : ℝ → ℝ, (∀ x, f x = fE x + fM x) ∧
    Poly3Encl fE m ((hPN : ℝ) / S) a.2.2.2.2.2 ∧
    HdMainValid fM m hPN a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1

private lemma hkAccZero_valid (m : ℝ) (hPN : ℕ) : HkAccValid (fun _ => 0) m hPN hkAccZero := by
  refine ⟨fun _ => 0, fun _ => 0, fun _ => by ring, ?_, fun u _ => ⟨0, 0, 0, 0, by ring, ?_⟩⟩
  · intro u _; exact ⟨0, 0, 0, 0, InIv_zero, InIv_zero, InIv_zero, InIv_zero, by ring⟩
  · simp [hkAccZero, hkCZero, hkEZero, hkCVal, pairVal]

private lemma hdAccZero_valid (m : ℝ) (hPN : ℕ) : HdAccValid (fun _ => 0) m hPN hdAccZero := by
  refine ⟨fun _ => 0, fun _ => 0, fun _ => by ring, ?_, fun u _ => ⟨0, 0, 0, 0, by ring, ?_⟩⟩
  · intro u _; exact ⟨0, 0, 0, 0, InIv_zero, InIv_zero, InIv_zero, InIv_zero, by ring⟩
  · simp [hdAccZero, hkCZero, hkEZero, hkCVal, pairVal]

private lemma poly3AddPointErr_spec {fE fM : ℝ → ℝ} {m h : ℝ} {p : Poly3} {k0 k1 k2 k3 : ℤ} {err : ℕ}
    (hp : Poly3Encl fE m h p)
    (hM : ∀ u : ℝ, |u| ≤ 1 →
      ∃ f0 f1 f2 f3 : ℝ, fM (m + h * u) = f0 + f1 * u + f2 * u ^ 2 + f3 * u ^ 3 ∧
        |(S : ℝ) * f0 - (k0 : ℝ)| + |(S : ℝ) * f1 - (k1 : ℝ)| +
        |(S : ℝ) * f2 - (k2 : ℝ)| + |(S : ℝ) * f3 - (k3 : ℝ)| ≤ (err : ℝ)) :
    Poly3Encl (fun x => fE x + fM x) m h (poly3AddPointErr p k0 k1 k2 k3 err) := by
  intro u hu
  obtain ⟨e0, e1, e2, e3, he0, he1, he2, he3, hEeq⟩ := hp u hu
  obtain ⟨f0, f1, f2, f3, hMeq, hErr⟩ := hM u hu
  set d0 : ℝ := (f0 - (k0 : ℝ) / S) + (f1 - (k1 : ℝ) / S) * u + (f2 - (k2 : ℝ) / S) * u ^ 2 + (f3 - (k3 : ℝ) / S) * u ^ 3
  have hd0Bnd : (S : ℝ) * |d0| ≤ (err : ℝ) := by
    have hSd : (S : ℝ) * d0 = ((S : ℝ) * f0 - (k0 : ℝ)) + ((S : ℝ) * f1 - (k1 : ℝ)) * u +
        ((S : ℝ) * f2 - (k2 : ℝ)) * u ^ 2 + ((S : ℝ) * f3 - (k3 : ℝ)) * u ^ 3 := by
      dsimp [d0]; field_simp [Sr_pos.ne']
    rw [← abs_of_pos Sr_pos, ← abs_mul, hSd]
    have hu2 : |u ^ 2| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg u) hu
    have hu3 : |u ^ 3| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg u) hu
    have h1 : |((S : ℝ) * f1 - (k1 : ℝ)) * u| ≤ |(S : ℝ) * f1 - (k1 : ℝ)| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hu
    have h2 : |((S : ℝ) * f2 - (k2 : ℝ)) * u ^ 2| ≤ |(S : ℝ) * f2 - (k2 : ℝ)| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hu2
    have h3 : |((S : ℝ) * f3 - (k3 : ℝ)) * u ^ 3| ≤ |(S : ℝ) * f3 - (k3 : ℝ)| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hu3
    have htri1 := abs_add_le (((S : ℝ) * f0 - (k0 : ℝ)) + ((S : ℝ) * f1 - (k1 : ℝ)) * u + ((S : ℝ) * f2 - (k2 : ℝ)) * u ^ 2)
      (((S : ℝ) * f3 - (k3 : ℝ)) * u ^ 3)
    have htri2 := abs_add_le (((S : ℝ) * f0 - (k0 : ℝ)) + ((S : ℝ) * f1 - (k1 : ℝ)) * u) (((S : ℝ) * f2 - (k2 : ℝ)) * u ^ 2)
    have htri3 := abs_add_le ((S : ℝ) * f0 - (k0 : ℝ)) (((S : ℝ) * f1 - (k1 : ℝ)) * u)
    linarith
  have hd0_le : -(err : ℝ) ≤ (S : ℝ) * d0 ∧ (S : ℝ) * d0 ≤ (err : ℝ) := by
    rw [← abs_of_pos Sr_pos, ← abs_mul] at hd0Bnd; exact abs_le.mp hd0Bnd
  refine ⟨e0 + (k0 : ℝ) / S + d0, e1 + (k1 : ℝ) / S, e2 + (k2 : ℝ) / S, e3 + (k3 : ℝ) / S, ?_, ?_, ?_, ?_, ?_⟩
  · unfold poly3AddPointErr InIv; dsimp only
    rcases he0 with ⟨h0a, h0b⟩
    have hS : (S : ℝ) * (e0 + (k0 : ℝ) / S + d0) = (S : ℝ) * e0 + (k0 : ℝ) + (S : ℝ) * d0 := by field_simp [Sr_pos.ne']
    rw [hS]
    refine ⟨?_, ?_⟩
    · change (((p.1.1 + k0) - (err : ℤ) : ℤ) : ℝ) ≤ _; push_cast; linarith
    · change _ ≤ (((p.1.2 + k0) + (err : ℤ) : ℤ) : ℝ); push_cast; linarith
  · unfold poly3AddPointErr InIv; dsimp only
    rcases he1 with ⟨h1a, h1b⟩
    have hS : (S : ℝ) * (e1 + (k1 : ℝ) / S) = (S : ℝ) * e1 + (k1 : ℝ) := by field_simp [Sr_pos.ne']
    rw [hS]; exact ⟨by change ((p.2.1.1 + k1 : ℤ) : ℝ) ≤ _; push_cast; linarith,
                    by change _ ≤ ((p.2.1.2 + k1 : ℤ) : ℝ); push_cast; linarith⟩
  · unfold poly3AddPointErr InIv; dsimp only
    rcases he2 with ⟨h2a, h2b⟩
    have hS : (S : ℝ) * (e2 + (k2 : ℝ) / S) = (S : ℝ) * e2 + (k2 : ℝ) := by field_simp [Sr_pos.ne']
    rw [hS]; exact ⟨by change ((p.2.2.1.1 + k2 : ℤ) : ℝ) ≤ _; push_cast; linarith,
                    by change _ ≤ ((p.2.2.1.2 + k2 : ℤ) : ℝ); push_cast; linarith⟩
  · unfold poly3AddPointErr InIv; dsimp only
    rcases he3 with ⟨h3a, h3b⟩
    have hS : (S : ℝ) * (e3 + (k3 : ℝ) / S) = (S : ℝ) * e3 + (k3 : ℝ) := by field_simp [Sr_pos.ne']
    rw [hS]; exact ⟨by change ((p.2.2.2.1 + k3 : ℤ) : ℝ) ≤ _; push_cast; linarith,
                    by change _ ≤ ((p.2.2.2.2 + k3 : ℤ) : ℝ); push_cast; linarith⟩
  · dsimp only [d0]; rw [hEeq, hMeq]; ring

theorem hkAccToPoly3_sound {f : ℝ → ℝ} {m : ℝ} {hPN hSq h3 h4 : ℕ} {a : HkAcc}
    (hhSq : hSq = Nat.mul hPN hPN) (hh3 : h3 = Nat.mul hSq hPN) (hh4 : h4 = Nat.mul hSq hSq)
    (ha : HkAccValid f m hPN a) :
    Poly3Encl f m ((hPN : ℝ) / S) (hkAccToPoly3 hPN hSq h3 h4 a) := by
  subst hhSq hh3 hh4
  obtain ⟨fE, fM, hfeq, hE, hM⟩ := ha
  have hsp := sp_eqs
  have hfe : f = fun x => fE x + fM x := funext hfeq
  rw [hfe]
  unfold hkAccToPoly3; dsimp only
  refine poly3AddPointErr_spec hE fun u hu => ?_
  obtain ⟨f0, f1, f2, f3, hMeq, hErr⟩ := hM u hu
  refine ⟨f0, f1, f2, f3, hMeq, ?_⟩
  have hcast2 : ((Nat.mul hPN hPN : ℕ) : ℝ) = (hPN : ℝ) ^ 2 := by change ((hPN * hPN : ℕ) : ℝ) = _; push_cast; ring
  have hcast3 : ((Nat.mul (Nat.mul hPN hPN) hPN : ℕ) : ℝ) = (hPN : ℝ) ^ 3 := by change ((hPN * hPN * hPN : ℕ) : ℝ) = _; push_cast; ring
  have hcast4 : ((Nat.mul (Nat.mul hPN hPN) (Nat.mul hPN hPN) : ℕ) : ℝ) = (hPN : ℝ) ^ 4 := by
    change ((hPN * hPN * (hPN * hPN) : ℕ) : ℝ) = _; push_cast; ring
  have hk0 : |hkCVal BIAS_34 a.1 / (SP3 : ℝ) -
      (divSInt (Nat.add a.1.1 (Nat.mul BIAS_34 a.1.2.2.1)) (Nat.add a.1.2.1 (Nat.mul BIAS_34 a.1.2.2.2)) SP3 : ℝ)| ≤ 1 := by
    rw [hkCVal_pos_neg]; exact divSInt_spec hsp.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hk1 : |(hPN : ℝ) * hkCVal BIAS_1 a.2.1 / (SP3 : ℝ) -
      (divSInt (Nat.mul hPN (Nat.add a.2.1.1 (Nat.mul BIAS_1 a.2.1.2.2.1)))
               (Nat.mul hPN (Nat.add a.2.1.2.1 (Nat.mul BIAS_1 a.2.1.2.2.2))) SP3 : ℝ)| ≤ 1 := by
    have hEq : (hPN : ℝ) * hkCVal BIAS_1 a.2.1 =
        ((Nat.mul hPN (Nat.add a.2.1.1 (Nat.mul BIAS_1 a.2.1.2.2.1)) : ℕ) : ℝ) -
        ((Nat.mul hPN (Nat.add a.2.1.2.1 (Nat.mul BIAS_1 a.2.1.2.2.2)) : ℕ) : ℝ) := by
      rw [hkCVal_pos_neg]; simp only [Nat.mul_eq]; push_cast; ring
    rw [hEq]; exact divSInt_spec hsp.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hk2 : |(hPN : ℝ) ^ 2 * hkCVal BIAS_HALF a.2.2.1 / (SP3 : ℝ) -
      (divSInt (Nat.mul (Nat.mul hPN hPN) (Nat.add a.2.2.1.1 (Nat.mul BIAS_HALF a.2.2.1.2.2.1)))
               (Nat.mul (Nat.mul hPN hPN) (Nat.add a.2.2.1.2.1 (Nat.mul BIAS_HALF a.2.2.1.2.2.2))) SP3 : ℝ)| ≤ 1 := by
    have hEq : (hPN : ℝ) ^ 2 * hkCVal BIAS_HALF a.2.2.1 =
        ((Nat.mul (Nat.mul hPN hPN) (Nat.add a.2.2.1.1 (Nat.mul BIAS_HALF a.2.2.1.2.2.1)) : ℕ) : ℝ) -
        ((Nat.mul (Nat.mul hPN hPN) (Nat.add a.2.2.1.2.1 (Nat.mul BIAS_HALF a.2.2.1.2.2.2)) : ℕ) : ℝ) := by
      rw [hkCVal_pos_neg, ← hcast2]; simp only [Nat.mul_eq]; push_cast; ring
    rw [hEq]; exact divSInt_spec hsp.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hk3 : |(hPN : ℝ) ^ 3 * pairVal a.2.2.2.1 / (SP3_6 : ℝ) -
      (divSInt (Nat.mul (Nat.mul (Nat.mul hPN hPN) hPN) a.2.2.2.1.1)
               (Nat.mul (Nat.mul (Nat.mul hPN hPN) hPN) a.2.2.2.1.2) SP3_6 : ℝ)| ≤ 1 := by
    have hEq : (hPN : ℝ) ^ 3 * pairVal a.2.2.2.1 =
        ((Nat.mul (Nat.mul (Nat.mul hPN hPN) hPN) a.2.2.2.1.1 : ℕ) : ℝ) -
        ((Nat.mul (Nat.mul (Nat.mul hPN hPN) hPN) a.2.2.2.1.2 : ℕ) : ℝ) := by
      rw [pairVal, ← hcast3]; simp only [Nat.mul_eq]; push_cast; ring
    rw [hEq]; exact divSInt_spec hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have he1 : 2 * (a.2.2.2.2.1.1 : ℝ) / (SP3 : ℝ) ≤
      ((Nat.div (Nat.add (Nat.mul 2 a.2.2.2.2.1.1) SP3m1) SP3 : ℕ) : ℝ) := by
    rw [hsp.2.2.2.2.2.2.2.2.1]
    have h := nat_div_ceil_r (n := Nat.mul 2 a.2.2.2.2.1.1) hsp.2.2.2.2.2.2.2.2.2.2.2.2.1
    simpa [Nat.mul_eq] using h
  have he2 : (hPN : ℝ) ^ 4 * ((a.2.2.2.2.1.2.1 : ℝ) + (a.2.2.2.2.1.2.2.2 : ℝ)) / (SP4_24 : ℝ) ≤
      ((Nat.div (Nat.add (Nat.mul (Nat.mul (Nat.mul hPN hPN) (Nat.mul hPN hPN))
        (Nat.add a.2.2.2.2.1.2.1 a.2.2.2.2.1.2.2.2)) SP4_24m1) SP4_24 : ℕ) : ℝ) := by
    rw [hsp.2.2.2.2.2.2.2.2.2.2.1]
    have h := nat_div_ceil_r (n := Nat.mul (Nat.mul (Nat.mul hPN hPN) (Nat.mul hPN hPN))
      (Nat.add a.2.2.2.2.1.2.1 a.2.2.2.2.1.2.2.2)) hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hEq : ((Nat.mul (Nat.mul (Nat.mul hPN hPN) (Nat.mul hPN hPN))
        (Nat.add a.2.2.2.2.1.2.1 a.2.2.2.2.1.2.2.2) : ℕ) : ℝ) =
        (hPN : ℝ) ^ 4 * ((a.2.2.2.2.1.2.1 : ℝ) + (a.2.2.2.2.1.2.2.2 : ℝ)) := by
      rw [← hcast4]; simp only [Nat.mul_eq, Nat.add_eq]; push_cast; ring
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
  simp only [Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hk0 hk1 hk2 hk3 he1 he2 ht0 ht1 ht2 ht3 ⊢
  linarith

theorem hdAccToPoly3_sound {f : ℝ → ℝ} {m : ℝ} {hPN hSq h3 h4 : ℕ} {a : HdAcc}
    (hhSq : hSq = Nat.mul hPN hPN) (hh3 : h3 = Nat.mul hSq hPN) (hh4 : h4 = Nat.mul hSq hSq)
    (ha : HdAccValid f m hPN a) :
    Poly3Encl f m ((hPN : ℝ) / S) (hdAccToPoly3 hPN hSq h3 h4 a) := by
  subst hhSq hh3 hh4
  obtain ⟨fE, fM, hfeq, hE, hM⟩ := ha
  have hsp := sp_eqs
  have hfe : f = fun x => fE x + fM x := funext hfeq
  rw [hfe]
  unfold hdAccToPoly3; dsimp only
  refine poly3AddPointErr_spec hE fun u hu => ?_
  obtain ⟨f0, f1, f2, f3, hMeq, hErr⟩ := hM u hu
  refine ⟨f0, f1, f2, f3, hMeq, ?_⟩
  have hcast2 : ((Nat.mul hPN hPN : ℕ) : ℝ) = (hPN : ℝ) ^ 2 := by change ((hPN * hPN : ℕ) : ℝ) = _; push_cast; ring
  have hcast3 : ((Nat.mul (Nat.mul hPN hPN) hPN : ℕ) : ℝ) = (hPN : ℝ) ^ 3 := by change ((hPN * hPN * hPN : ℕ) : ℝ) = _; push_cast; ring
  have hcast4 : ((Nat.mul (Nat.mul hPN hPN) (Nat.mul hPN hPN) : ℕ) : ℝ) = (hPN : ℝ) ^ 4 := by
    change ((hPN * hPN * (hPN * hPN) : ℕ) : ℝ) = _; push_cast; ring
  have hd0 : |hkCVal BIAS_1 a.1 / (SP2 : ℝ) -
      (divSInt (Nat.add a.1.1 (Nat.mul BIAS_1 a.1.2.2.1)) (Nat.add a.1.2.1 (Nat.mul BIAS_1 a.1.2.2.2)) SP2 : ℝ)| ≤ 1 := by
    rw [hkCVal_pos_neg]; exact divSInt_spec hsp.2.2.2.2.2.2.2.2.2.2.2.1
  have hd1 : |(hPN : ℝ) * hkCVal LOG_BIAS a.2.1 / (SP2 : ℝ) -
      (divSInt (Nat.mul hPN (Nat.add a.2.1.1 (Nat.mul LOG_BIAS a.2.1.2.2.1)))
               (Nat.mul hPN (Nat.add a.2.1.2.1 (Nat.mul LOG_BIAS a.2.1.2.2.2))) SP2 : ℝ)| ≤ 1 := by
    have hEq : (hPN : ℝ) * hkCVal LOG_BIAS a.2.1 =
        ((Nat.mul hPN (Nat.add a.2.1.1 (Nat.mul LOG_BIAS a.2.1.2.2.1)) : ℕ) : ℝ) -
        ((Nat.mul hPN (Nat.add a.2.1.2.1 (Nat.mul LOG_BIAS a.2.1.2.2.2)) : ℕ) : ℝ) := by
      rw [hkCVal_pos_neg]; simp only [Nat.mul_eq]; push_cast; ring
    rw [hEq]; exact divSInt_spec hsp.2.2.2.2.2.2.2.2.2.2.2.1
  have hd2 : |(hPN : ℝ) ^ 2 * pairVal a.2.2.1 / (SP2_2 : ℝ) -
      (divSInt (Nat.mul (Nat.mul hPN hPN) a.2.2.1.1)
               (Nat.mul (Nat.mul hPN hPN) a.2.2.1.2) SP2_2 : ℝ)| ≤ 1 := by
    have hEq : (hPN : ℝ) ^ 2 * pairVal a.2.2.1 =
        ((Nat.mul (Nat.mul hPN hPN) a.2.2.1.1 : ℕ) : ℝ) -
        ((Nat.mul (Nat.mul hPN hPN) a.2.2.1.2 : ℕ) : ℝ) := by
      rw [pairVal, ← hcast2]; simp only [Nat.mul_eq]; push_cast; ring
    rw [hEq]; exact divSInt_spec hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hd3 : |(hPN : ℝ) ^ 3 * pairVal a.2.2.2.1 / (SP3_6 : ℝ) -
      (divSInt (Nat.mul (Nat.mul (Nat.mul hPN hPN) hPN) a.2.2.2.1.1)
               (Nat.mul (Nat.mul (Nat.mul hPN hPN) hPN) a.2.2.2.1.2) SP3_6 : ℝ)| ≤ 1 := by
    have hEq : (hPN : ℝ) ^ 3 * pairVal a.2.2.2.1 =
        ((Nat.mul (Nat.mul (Nat.mul hPN hPN) hPN) a.2.2.2.1.1 : ℕ) : ℝ) -
        ((Nat.mul (Nat.mul (Nat.mul hPN hPN) hPN) a.2.2.2.1.2 : ℕ) : ℝ) := by
      rw [pairVal, ← hcast3]; simp only [Nat.mul_eq]; push_cast; ring
    rw [hEq]; exact divSInt_spec hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have he1 : 2 * (a.2.2.2.2.1.1 : ℝ) / (SP2 : ℝ) ≤
      ((Nat.div (Nat.add (Nat.mul 2 a.2.2.2.2.1.1) SP2m1) SP2 : ℕ) : ℝ) := by
    rw [hsp.2.2.2.2.2.2.2.1]
    have h := nat_div_ceil_r (n := Nat.mul 2 a.2.2.2.2.1.1) hsp.2.2.2.2.2.2.2.2.2.2.2.1
    simpa [Nat.mul_eq] using h
  have he2 : (hPN : ℝ) ^ 4 * ((a.2.2.2.2.1.2.1 : ℝ) + (a.2.2.2.2.1.2.2.2 : ℝ)) / (SP4_12 : ℝ) ≤
      ((Nat.div (Nat.add (Nat.mul (Nat.mul (Nat.mul hPN hPN) (Nat.mul hPN hPN))
        (Nat.add a.2.2.2.2.1.2.1 a.2.2.2.2.1.2.2.2)) SP4_12m1) SP4_12 : ℕ) : ℝ) := by
    rw [hsp.2.2.2.2.2.2.2.2.2.1]
    have h := nat_div_ceil_r (n := Nat.mul (Nat.mul (Nat.mul hPN hPN) (Nat.mul hPN hPN))
      (Nat.add a.2.2.2.2.1.2.1 a.2.2.2.2.1.2.2.2)) hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hEq : ((Nat.mul (Nat.mul (Nat.mul hPN hPN) (Nat.mul hPN hPN))
        (Nat.add a.2.2.2.2.1.2.1 a.2.2.2.2.1.2.2.2) : ℕ) : ℝ) =
        (hPN : ℝ) ^ 4 * ((a.2.2.2.2.1.2.1 : ℝ) + (a.2.2.2.2.1.2.2.2 : ℝ)) := by
      rw [← hcast4]; simp only [Nat.mul_eq, Nat.add_eq]; push_cast; ring
    rw [hEq] at h; exact h
  have ht0 := abs_sub_le ((S : ℝ) * f0) (hkCVal BIAS_1 a.1 / (SP2 : ℝ))
    (divSInt (Nat.add a.1.1 (Nat.mul BIAS_1 a.1.2.2.1)) (Nat.add a.1.2.1 (Nat.mul BIAS_1 a.1.2.2.2)) SP2 : ℝ)
  have ht1 := abs_sub_le ((S : ℝ) * f1) ((hPN : ℝ) * hkCVal LOG_BIAS a.2.1 / (SP2 : ℝ))
    (divSInt (Nat.mul hPN (Nat.add a.2.1.1 (Nat.mul LOG_BIAS a.2.1.2.2.1)))
             (Nat.mul hPN (Nat.add a.2.1.2.1 (Nat.mul LOG_BIAS a.2.1.2.2.2))) SP2 : ℝ)
  have ht2 := abs_sub_le ((S : ℝ) * f2) ((hPN : ℝ) ^ 2 * pairVal a.2.2.1 / (SP2_2 : ℝ))
    (divSInt (Nat.mul (Nat.mul hPN hPN) a.2.2.1.1)
             (Nat.mul (Nat.mul hPN hPN) a.2.2.1.2) SP2_2 : ℝ)
  have ht3 := abs_sub_le ((S : ℝ) * f3) ((hPN : ℝ) ^ 3 * pairVal a.2.2.2.1 / (SP3_6 : ℝ))
    (divSInt (Nat.mul (Nat.mul (Nat.mul hPN hPN) hPN) a.2.2.2.1.1)
             (Nat.mul (Nat.mul (Nat.mul hPN hPN) hPN) a.2.2.2.1.2) SP3_6 : ℝ)
  simp only [Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hd0 hd1 hd2 hd3 he1 he2 ht0 ht1 ht2 ht3 ⊢
  linarith

theorem hdFactStep_sound {fAcc : ℝ → ℝ} {acc : HdAcc} {w : ℝ} {wNeg : Bool} {wLo wHi : ℕ}
    {eS mP : Int} {hPN : ℕ}
    (hacc : HdAccValid fAcc ((mP : ℝ) / S) hPN acc)
    (hw : InSNat w (wNeg, wLo, wHi))
    (hhPN : 0 < hPN) (hhHalf : 2 * hPN ≤ S)
    (hsep : hPN < (eS - mP).natAbs) (hbnd : (eS - mP).natAbs ≤ 16 * S) :
    HdAccValid (fun x => fAcc x + w * Trace86.Hd ((eS : ℝ) / S - x)) ((mP : ℝ) / S) hPN
      (hdFactStep acc wNeg wLo wHi eS mP hPN) := by
  obtain ⟨fE, fM, hfeq, hE, hM⟩ := hacc
  set t0 : ℝ := ((eS - mP : Int) : ℝ) / S
  set h : ℝ := (hPN : ℝ) / S
  have hh0 : 0 < h := div_pos (by exact_mod_cast hhPN) Sr_pos
  have hhLe : h ≤ 1 / 2 := by dsimp [h]; rw [div_le_iff₀ Sr_pos]; linarith [show (2 : ℝ) * (hPN : ℝ) ≤ (S : ℝ) by exact_mod_cast hhHalf]
  have hsub_eq : ∀ u : ℝ, (eS : ℝ) / S - ((mP : ℝ) / S + h * u) = t0 - h * u := fun u => by dsimp [t0, h]; push_cast; ring
  have hsp := sp_eqs
  obtain ⟨hwLe, hdwBnd, hwAbs, hw0Abs⟩ := sNat_decomp hw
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
      let q3 := Nat.div (Nat.mul SP2 wLo) (Nat.mul at0 at0)
      let c3 := pairAdd acc.2.2.2.1 wNeg q3
      let denom := Nat.sub at0 hPN
      let d3 := Nat.mul denom (Nat.mul denom denom)
      let qT := Nat.div (Nat.mul SP3 wHi) d3
      let er := acc.2.2.2.2.1
      let er' := (Nat.add er.1 (Nat.mul wt0 dLg), Nat.add er.2.1 qT,
                  Nat.add er.2.2.1 dW, Nat.add er.2.2.2 1)
      HdMainValid (fun x => fM x + w * Trace86.Hd ((eS : ℝ) / S - x)) ((mP : ℝ) / S) hPN c0 c1 c2 c3 er' := by
    intro negT at0 hatEq htSign htAbs
    dsimp only
    have hatPos : 0 < at0 := by omega
    have hsepN : hPN < at0 := by omega
    have hatLe : at0 ≤ 16 * S := by omega
    have ht_gt : h < |t0| := by rw [htAbs]; exact div_lt_div_of_pos_right (by exact_mod_cast hsepN) Sr_pos
    have hat16 : |t0| ≤ 16 := by rw [htAbs, div_le_iff₀ Sr_pos]; exact_mod_cast hatLe
    obtain ⟨_, hLog128, _, hLog1_129, _, heL, heL1, _, _⟩ := log_abs_bounds hatPos hatLe
    rw [← htAbs] at hLog128 hLog1_129 heL heL1
    set lg := logDivBiased at0 S
    set dLg := Nat.sub lg.2 lg.1
    set wt0 := Nat.mul wLo at0
    set sgn0 := Bool.xor wNeg negT
    set q2 := Nat.div (Nat.mul S wLo) at0
    set q3 := Nat.div (Nat.mul SP2 wLo) (Nat.mul at0 at0)
    set denom := Nat.sub at0 hPN
    set d3 := Nat.mul denom (Nat.mul denom denom)
    set qT := Nat.div (Nat.mul SP3 wHi) d3
    have hsgn0 : (if sgn0 then (-1 : ℝ) else 1) = sw * (if negT then -1 else 1) := by
      cases wNeg <;> cases negT <;> simp [sgn0, sw]
    have hsgn1 : (if Bool.xor wNeg true then (-1 : ℝ) else 1) = -sw := by
      cases wNeg <;> simp [sw]
    have hwt0R : (wt0 : ℝ) = (wLo : ℝ) * (at0 : ℝ) := by change ((wLo * at0 : ℕ) : ℝ) = _; push_cast; rfl
    have ht0Eq : t0 = (if negT then (-1 : ℝ) else 1) * ((at0 : ℝ) / S) := by cases negT <;> simpa using htSign
    have hinv_t0 : 1 / t0 = (if negT then (-1 : ℝ) else 1) * ((S : ℝ) / (at0 : ℝ)) := by
      rw [ht0Eq]; cases negT <;> simp
    have hX0 : (if sgn0 then (-1 : ℝ) else 1) * (((Nat.mul wt0 lg.1 : ℕ) : ℝ) - (BIAS_1 : ℝ) * (wt0 : ℝ)) / (SP2 : ℝ) =
        (S : ℝ) * (w0 * t0 * (((lg.1 : ℝ) - (BIAS_1 : ℝ)) / S)) := by
      rw [hsgn0, ht0Eq, hsp.1]; simp only [Nat.mul_eq]; push_cast; dsimp [w0]; rw [hwt0R]; field_simp [Sr_pos.ne']
    have hX1 : (hPN : ℝ) * ((if Bool.xor wNeg true then (-1 : ℝ) else 1) * (((Nat.mul wLo lg.1 : ℕ) : ℝ) - (LOG_BIAS : ℝ) * (wLo : ℝ))) / (SP2 : ℝ) =
        (S : ℝ) * (-(w0 * h) * (((lg.1 : ℝ) - (LOG_BIAS : ℝ)) / S)) := by
      rw [hsgn1, hsp.1]; simp only [Nat.mul_eq]; push_cast; dsimp [w0, h]; field_simp [Sr_pos.ne']
    have hq2Err := nat_div_err_le_one (a := Nat.mul S wLo) hatPos
    have hq3Err := nat_div_err_le_one (a := Nat.mul SP2 wLo) (b := Nat.mul at0 at0) (Nat.mul_pos hatPos hatPos)
    have hd3Pos : 0 < d3 := Nat.mul_pos (by change 0 < at0 - hPN; omega)
      (Nat.mul_pos (by change 0 < at0 - hPN; omega) (by change 0 < at0 - hPN; omega))
    have hqTErr := nat_div_err_le_one (a := Nat.mul SP3 wHi) hd3Pos
    intro u hu
    obtain ⟨m0, m1, m2, m3, hMeq, hMerr⟩ := hM u hu
    have htay := Hd_deg3_taylor_bound hh0.le ht_gt hu
    set err : ℝ := Trace86.Hd (t0 - h * u) -
      (Trace86.Hd t0 - h * Real.log |t0| * u + h ^ 2 / (2 * t0) * u ^ 2 + h ^ 3 / (6 * t0 ^ 2) * u ^ 3)
    refine ⟨m0 + w * t0 * (Real.log |t0| - 1) + w * err,
            m1 + -(w * h) * Real.log |t0|,
            m2 + w * (h ^ 2 / (2 * t0)),
            m3 + w * (h ^ 3 / (6 * t0 ^ 2)), ?_, ?_⟩
    · dsimp only; rw [hMeq, hsub_eq u]; dsimp [err]; unfold Trace86.Hd; rw [Real.log_abs]; ring
    · have herr0 : |(S : ℝ) * (w * t0 * (Real.log |t0| - 1) + w * err) -
          (if sgn0 then (-1 : ℝ) else 1) * (((Nat.mul wt0 lg.1 : ℕ) : ℝ) - (BIAS_1 : ℝ) * (wt0 : ℝ)) / (SP2 : ℝ)| ≤
          2064 * (dW : ℝ) + (wt0 : ℝ) * (dLg : ℝ) / (SP2 : ℝ) + (hPN : ℝ) ^ 4 * ((qT : ℝ) + 1) / (SP4_12 : ℝ) := by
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
          have h3 : (S : ℝ) * (|w - w0| * |t0| * |Real.log |t0| - 1|) = ((S : ℝ) * |w - w0|) * (|t0| * |Real.log |t0| - 1|) := by ring
          rw [h3]
          exact (mul_le_mul h1 h2 (by positivity) (Nat.cast_nonneg _)).trans (by linarith)
        have ha2 : |(S : ℝ) * (w0 * t0 * ((Real.log |t0| - 1) - ((lg.1 : ℝ) - (BIAS_1 : ℝ)) / S))| ≤
            (wt0 : ℝ) * (dLg : ℝ) / (SP2 : ℝ) := by
          simp only [abs_mul, abs_of_pos Sr_pos, hw0Abs, ← mul_assoc]
          have hEq : (S : ℝ) * ((wLo : ℝ) / S) * |t0| * ((dLg : ℝ) / S) = (wt0 : ℝ) * (dLg : ℝ) / (SP2 : ℝ) := by
            rw [htAbs, hsp.1, hwt0R]; field_simp [Sr_pos.ne']
          rw [← hEq]
          exact mul_le_mul_of_nonneg_left heL1 (by positivity)
        have ha3 : |(S : ℝ) * (w * err)| ≤ (hPN : ℝ) ^ 4 * ((qT : ℝ) + 1) / (SP4_12 : ℝ) := by
          simp only [abs_mul, abs_of_pos Sr_pos, ← mul_assoc]
          have hsubC : (denom : ℝ) = (at0 : ℝ) - (hPN : ℝ) := by change ((at0 - hPN : ℕ) : ℝ) = _; exact Nat.cast_sub hsepN.le
          have hd3R : (d3 : ℝ) = (denom : ℝ) ^ 3 := by change ((denom * (denom * denom) : ℕ) : ℝ) = _; push_cast; ring
          have hden_pos : (0 : ℝ) < (denom : ℝ) := by exact_mod_cast (show 0 < denom by change 0 < at0 - hPN; omega)
          have hEq : (S : ℝ) * ((wHi : ℝ) / S) * (h ^ 4 / (12 * (|t0| - h) ^ 3)) =
              (hPN : ℝ) ^ 4 * (((Nat.mul SP3 wHi : ℕ) : ℝ) / (d3 : ℝ)) / (SP4_12 : ℝ) := by
            rw [hsp.2.2.2.2.2.1, hd3R, htAbs]; dsimp [h]
            rw [show (at0 : ℝ) / S - (hPN : ℝ) / S = (denom : ℝ) / S by rw [hsubC]; ring]
            change _ = (hPN : ℝ) ^ 4 * (((SP3 * wHi : ℕ) : ℝ) / (denom : ℝ) ^ 3) / (12 * (S : ℝ) ^ 4)
            push_cast; rw [hsp.2.1]
            field_simp [Sr_pos.ne', hden_pos.ne']
          have h1 : (S : ℝ) * |w| * |err| ≤ (S : ℝ) * ((wHi : ℝ) / S) * (h ^ 4 / (12 * (|t0| - h) ^ 3)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hwAbs Sr_pos.le) htay (abs_nonneg _) (by positivity)
          rw [hEq] at h1
          have h2 : (hPN : ℝ) ^ 4 * (((Nat.mul SP3 wHi : ℕ) : ℝ) / (d3 : ℝ)) / (SP4_12 : ℝ) ≤
              (hPN : ℝ) ^ 4 * ((qT : ℝ) + 1) / (SP4_12 : ℝ) := by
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
          have h3 : (S : ℝ) * (|w - w0| * h * abs (Real.log |t0|)) = ((S : ℝ) * |w - w0|) * (h * abs (Real.log |t0|)) := by ring
          rw [h3]
          exact (mul_le_mul h1 h2 (by positivity) (Nat.cast_nonneg _)).trans (by linarith)
        have ha2 : |-((S : ℝ) * (w0 * h * (Real.log |t0| - ((lg.1 : ℝ) - (LOG_BIAS : ℝ)) / S)))| ≤
            (wt0 : ℝ) * (dLg : ℝ) / (SP2 : ℝ) := by
          simp only [abs_neg, abs_mul, abs_of_pos Sr_pos, hw0Abs, abs_of_pos hh0, ← mul_assoc]
          have h1 : (S : ℝ) * ((wLo : ℝ) / S) * h * |Real.log |t0| - ((lg.1 : ℝ) - (LOG_BIAS : ℝ)) / S| ≤
              (S : ℝ) * ((wLo : ℝ) / S) * h * ((dLg : ℝ) / S) :=
            mul_le_mul_of_nonneg_left heL (by positivity)
          have h2 : (S : ℝ) * ((wLo : ℝ) / S) * h * ((dLg : ℝ) / S) = (wLo : ℝ) * (hPN : ℝ) * (dLg : ℝ) / (SP2 : ℝ) := by
            rw [hsp.1]; dsimp [h]; field_simp [Sr_pos.ne']
          have h3 : (wLo : ℝ) * (hPN : ℝ) ≤ (wt0 : ℝ) := by
            rw [hwt0R]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast hsepN.le) (Nat.cast_nonneg _)
          rw [h2] at h1
          exact h1.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg _)) (by positivity))
        exact (abs_add_le _ _).trans (by linarith)
      have herr2 : |(S : ℝ) * (w * (h ^ 2 / (2 * t0))) -
          (hPN : ℝ) ^ 2 * ((if sgn0 then (-1 : ℝ) else 1) * (q2 : ℝ)) / (SP2_2 : ℝ)| ≤ (dW : ℝ) + 1 / 2 := by
        have hX2 : (S : ℝ) * (w0 * (h ^ 2 / (2 * t0))) =
            (hPN : ℝ) ^ 2 * ((if sgn0 then (-1 : ℝ) else 1) * (((Nat.mul S wLo : ℕ) : ℝ) / (at0 : ℝ))) / (SP2_2 : ℝ) := by
          rw [hsgn0, hsp.2.2.2.1]; simp only [Nat.mul_eq]; push_cast; dsimp [w0, h]
          rw [show h ^ 2 / (2 * t0) = ((hPN : ℝ) / S) ^ 2 / 2 * (1 / t0) by dsimp [h]; ring, hinv_t0]
          field_simp [Sr_pos.ne', (show (at0 : ℝ) ≠ 0 by exact_mod_cast hatPos.ne')]
        have hdecomp : (S : ℝ) * (w * (h ^ 2 / (2 * t0))) - (hPN : ℝ) ^ 2 * ((if sgn0 then (-1 : ℝ) else 1) * (q2 : ℝ)) / (SP2_2 : ℝ) =
            (S : ℝ) * ((w - w0) * (h ^ 2 / (2 * t0))) +
            (hPN : ℝ) ^ 2 * (if sgn0 then (-1 : ℝ) else 1) * ((((Nat.mul S wLo : ℕ) : ℝ) / (at0 : ℝ)) - (q2 : ℝ)) / (SP2_2 : ℝ) := by
          rw [show (S : ℝ) * (w * (h ^ 2 / (2 * t0))) = (S : ℝ) * ((w - w0) * (h ^ 2 / (2 * t0))) + (S : ℝ) * (w0 * (h ^ 2 / (2 * t0))) by ring, hX2]
          ring
        rw [hdecomp]
        have ha1 : |(S : ℝ) * ((w - w0) * (h ^ 2 / (2 * t0)))| ≤ (dW : ℝ) := by
          rw [abs_mul, abs_mul, abs_of_pos Sr_pos, abs_div, abs_pow, abs_of_pos hh0, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          have h1 : (S : ℝ) * |w - w0| ≤ (dW : ℝ) := by rw [← le_div_iff₀' Sr_pos]; exact hdwBnd
          have h2 : h ^ 2 / (2 * |t0|) ≤ 1 := by
            rw [div_le_one (by linarith only [hh0, ht_gt])]; nlinarith only [ht_gt, hh0, hhLe]
          have h3 : (S : ℝ) * (|w - w0| * (h ^ 2 / (2 * |t0|))) = ((S : ℝ) * |w - w0|) * (h ^ 2 / (2 * |t0|)) := by ring
          rw [h3]
          exact (mul_le_mul h1 h2 (div_nonneg (sq_nonneg h) (by linarith only [hh0, ht_gt])) (Nat.cast_nonneg _)).trans (by linarith)
        have ha2 : |(hPN : ℝ) ^ 2 * (if sgn0 then (-1 : ℝ) else 1) * ((((Nat.mul S wLo : ℕ) : ℝ) / (at0 : ℝ)) - (q2 : ℝ)) / (SP2_2 : ℝ)| ≤ 1 / 2 := by
          have hsabs : |(if sgn0 then (-1 : ℝ) else 1)| = 1 := by cases sgn0 <;> simp
          have hdenPos : (0 : ℝ) < (SP2_2 : ℝ) := Nat.cast_pos.mpr hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          rw [abs_div, abs_of_pos hdenPos, abs_mul, abs_mul, hsabs, mul_one, abs_of_nonneg (sq_nonneg _)]
          have hqabs : |((Nat.mul S wLo : ℕ) : ℝ) / (at0 : ℝ) - (q2 : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith only [hq2Err.1], hq2Err.2⟩
          have hfrac : (hPN : ℝ) ^ 2 / (SP2_2 : ℝ) ≤ 1 / 2 := by
            rw [hsp.2.2.2.1]
            have hleS : (hPN : ℝ) ≤ (S : ℝ) := by exact_mod_cast (show hPN ≤ S by omega)
            have h2le : (hPN : ℝ) ^ 2 ≤ (S : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hleS 2
            rw [div_le_div_iff₀ (mul_pos (by norm_num) (pow_pos Sr_pos 2)) (by norm_num)]; linarith only [h2le]
          have hstep : (hPN : ℝ) ^ 2 * |((Nat.mul S wLo : ℕ) : ℝ) / (at0 : ℝ) - (q2 : ℝ)| / (SP2_2 : ℝ) ≤ (hPN : ℝ) ^ 2 / (SP2_2 : ℝ) := by
            rw [mul_div_right_comm]; exact mul_le_of_le_one_right (div_nonneg (sq_nonneg _) hdenPos.le) hqabs
          linarith only [hstep, hfrac]
        exact (abs_add_le _ _).trans (by linarith only [ha1, ha2])
      have herr3 : |(S : ℝ) * (w * (h ^ 3 / (6 * t0 ^ 2))) -
          (hPN : ℝ) ^ 3 * ((if wNeg then (-1 : ℝ) else 1) * (q3 : ℝ)) / (SP3_6 : ℝ)| ≤ (dW : ℝ) + 1 / 2 := by
        have hX3 : (S : ℝ) * (w0 * (h ^ 3 / (6 * t0 ^ 2))) =
            (hPN : ℝ) ^ 3 * (sw * (((Nat.mul SP2 wLo : ℕ) : ℝ) / ((Nat.mul at0 at0 : ℕ) : ℝ))) / (SP3_6 : ℝ) := by
          rw [hsp.2.2.2.2.1]; simp only [Nat.mul_eq]; push_cast; rw [hsp.1]
          rw [← sq_abs t0, htAbs]; dsimp [w0, h]
          field_simp [Sr_pos.ne', (show (at0 : ℝ) ≠ 0 by exact_mod_cast hatPos.ne')]
        have hdecomp : (S : ℝ) * (w * (h ^ 3 / (6 * t0 ^ 2))) - (hPN : ℝ) ^ 3 * (sw * (q3 : ℝ)) / (SP3_6 : ℝ) =
            (S : ℝ) * ((w - w0) * (h ^ 3 / (6 * t0 ^ 2))) +
            (hPN : ℝ) ^ 3 * sw * ((((Nat.mul SP2 wLo : ℕ) : ℝ) / ((Nat.mul at0 at0 : ℕ) : ℝ)) - (q3 : ℝ)) / (SP3_6 : ℝ) := by
          rw [show (S : ℝ) * (w * (h ^ 3 / (6 * t0 ^ 2))) = (S : ℝ) * ((w - w0) * (h ^ 3 / (6 * t0 ^ 2))) + (S : ℝ) * (w0 * (h ^ 3 / (6 * t0 ^ 2))) by ring, hX3]
          ring
        rw [hdecomp]
        have ha1 : |(S : ℝ) * ((w - w0) * (h ^ 3 / (6 * t0 ^ 2)))| ≤ (dW : ℝ) := by
          rw [abs_mul, abs_mul, abs_of_pos Sr_pos, abs_div, abs_pow, abs_of_pos hh0, abs_mul,
              abs_of_pos (by norm_num : (0 : ℝ) < 6), abs_of_nonneg (sq_nonneg t0)]
          have h1 : (S : ℝ) * |w - w0| ≤ (dW : ℝ) := by rw [← le_div_iff₀' Sr_pos]; exact hdwBnd
          have h2 : h ^ 3 / (6 * t0 ^ 2) ≤ 1 := by
            have ht2 : h ^ 2 < t0 ^ 2 := by rw [← sq_abs t0]; nlinarith only [ht_gt, hh0]
            rw [div_le_one (by nlinarith only [ht2, hh0])]; nlinarith only [ht2, hh0, hhLe]
          have h3 : (S : ℝ) * (|w - w0| * (h ^ 3 / (6 * t0 ^ 2))) = ((S : ℝ) * |w - w0|) * (h ^ 3 / (6 * t0 ^ 2)) := by ring
          rw [h3]
          exact (mul_le_mul h1 h2 (div_nonneg (pow_nonneg hh0.le 3) (by positivity)) (Nat.cast_nonneg _)).trans (by linarith)
        have ha2 : |(hPN : ℝ) ^ 3 * sw * ((((Nat.mul SP2 wLo : ℕ) : ℝ) / ((Nat.mul at0 at0 : ℕ) : ℝ)) - (q3 : ℝ)) / (SP3_6 : ℝ)| ≤ 1 / 2 := by
          have hsabs : |sw| = 1 := by cases wNeg <;> simp [sw]
          have hdenPos : (0 : ℝ) < (SP3_6 : ℝ) := Nat.cast_pos.mpr hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          rw [abs_div, abs_of_pos hdenPos, abs_mul, abs_mul, hsabs, mul_one, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg _) 3)]
          have hqabs : |((Nat.mul SP2 wLo : ℕ) : ℝ) / ((Nat.mul at0 at0 : ℕ) : ℝ) - (q3 : ℝ)| ≤ 1 := by
            dsimp only [q3]; exact abs_le.mpr ⟨by linarith only [hq3Err.1], hq3Err.2⟩
          have hfrac : (hPN : ℝ) ^ 3 / (SP3_6 : ℝ) ≤ 1 / 2 := by
            rw [hsp.2.2.2.2.1]; have hleS : (hPN : ℝ) ≤ (S : ℝ) := by exact_mod_cast (show hPN ≤ S by omega)
            have h3le : (hPN : ℝ) ^ 3 ≤ (S : ℝ) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hleS 3
            rw [div_le_div_iff₀ (mul_pos (by norm_num) (pow_pos Sr_pos 3)) (by norm_num)]; linarith only [h3le, pow_pos Sr_pos 3]
          have hstep : (hPN : ℝ) ^ 3 * |((Nat.mul SP2 wLo : ℕ) : ℝ) / ((Nat.mul at0 at0 : ℕ) : ℝ) - (q3 : ℝ)| / (SP3_6 : ℝ) ≤ (hPN : ℝ) ^ 3 / (SP3_6 : ℝ) := by
            rw [mul_div_right_comm]; exact mul_le_of_le_one_right (div_nonneg (pow_nonneg (Nat.cast_nonneg _) 3) hdenPos.le) hqabs
          linarith only [hstep, hfrac]
        exact (abs_add_le _ _).trans (by linarith only [ha1, ha2])
      rw [hkCVal_add, hkCVal_add, pairVal_add, pairVal_add]
      have htri0 : |(S : ℝ) * (m0 + w * t0 * (Real.log |t0| - 1) + w * err) -
          (hkCVal BIAS_1 acc.1 + (if sgn0 then -1 else 1) * (((Nat.mul wt0 lg.1 : ℕ) : ℝ) - (BIAS_1 : ℝ) * (wt0 : ℝ))) / (SP2 : ℝ)| ≤
          |(S : ℝ) * m0 - hkCVal BIAS_1 acc.1 / (SP2 : ℝ)| +
          |(S : ℝ) * (w * t0 * (Real.log |t0| - 1) + w * err) - (if sgn0 then -1 else 1) * (((Nat.mul wt0 lg.1 : ℕ) : ℝ) - (BIAS_1 : ℝ) * (wt0 : ℝ)) / (SP2 : ℝ)| := by
        rw [show (S : ℝ) * (m0 + w * t0 * (Real.log |t0| - 1) + w * err) -
            (hkCVal BIAS_1 acc.1 + (if sgn0 then -1 else 1) * (((Nat.mul wt0 lg.1 : ℕ) : ℝ) - (BIAS_1 : ℝ) * (wt0 : ℝ))) / (SP2 : ℝ) =
            ((S : ℝ) * m0 - hkCVal BIAS_1 acc.1 / (SP2 : ℝ)) +
            ((S : ℝ) * (w * t0 * (Real.log |t0| - 1) + w * err) - (if sgn0 then -1 else 1) * (((Nat.mul wt0 lg.1 : ℕ) : ℝ) - (BIAS_1 : ℝ) * (wt0 : ℝ)) / (SP2 : ℝ)) by ring]
        exact abs_add_le _ _
      have htri1 : |(S : ℝ) * (m1 + -(w * h) * Real.log |t0|) -
          (hPN : ℝ) * (hkCVal LOG_BIAS acc.2.1 + (if Bool.xor wNeg true then -1 else 1) * (((Nat.mul wLo lg.1 : ℕ) : ℝ) - (LOG_BIAS : ℝ) * (wLo : ℝ))) / (SP2 : ℝ)| ≤
          |(S : ℝ) * m1 - (hPN : ℝ) * hkCVal LOG_BIAS acc.2.1 / (SP2 : ℝ)| +
          |(S : ℝ) * (-(w * h) * Real.log |t0|) - (hPN : ℝ) * ((if Bool.xor wNeg true then -1 else 1) * (((Nat.mul wLo lg.1 : ℕ) : ℝ) - (LOG_BIAS : ℝ) * (wLo : ℝ))) / (SP2 : ℝ)| := by
        rw [show (S : ℝ) * (m1 + -(w * h) * Real.log |t0|) -
            (hPN : ℝ) * (hkCVal LOG_BIAS acc.2.1 + (if Bool.xor wNeg true then -1 else 1) * (((Nat.mul wLo lg.1 : ℕ) : ℝ) - (LOG_BIAS : ℝ) * (wLo : ℝ))) / (SP2 : ℝ) =
            ((S : ℝ) * m1 - (hPN : ℝ) * hkCVal LOG_BIAS acc.2.1 / (SP2 : ℝ)) +
            ((S : ℝ) * (-(w * h) * Real.log |t0|) - (hPN : ℝ) * ((if Bool.xor wNeg true then -1 else 1) * (((Nat.mul wLo lg.1 : ℕ) : ℝ) - (LOG_BIAS : ℝ) * (wLo : ℝ))) / (SP2 : ℝ)) by ring]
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
      simp only [Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_one] at herr0 herr1 htri0 htri1 ⊢
      have hsumR : 2 * ((acc.2.2.2.2.1.1 : ℝ) + (wt0 : ℝ) * (dLg : ℝ)) / (SP2 : ℝ) +
          (hPN : ℝ) ^ 4 * (((acc.2.2.2.2.1.2.1 : ℝ) + (qT : ℝ)) + ((acc.2.2.2.2.1.2.2.2 : ℝ) + 1)) / (SP4_12 : ℝ) +
          2130 * ((acc.2.2.2.2.1.2.2.1 : ℝ) + (dW : ℝ)) + ((acc.2.2.2.2.1.2.2.2 : ℝ) + 1) =
          (2 * (acc.2.2.2.2.1.1 : ℝ) / (SP2 : ℝ) +
           (hPN : ℝ) ^ 4 * ((acc.2.2.2.2.1.2.1 : ℝ) + (acc.2.2.2.2.1.2.2.2 : ℝ)) / (SP4_12 : ℝ) +
           2130 * (acc.2.2.2.2.1.2.2.1 : ℝ) + (acc.2.2.2.2.1.2.2.2 : ℝ)) +
          (2 * ((wt0 : ℝ) * (dLg : ℝ) / (SP2 : ℝ)) + (hPN : ℝ) ^ 4 * ((qT : ℝ) + 1) / (SP4_12 : ℝ) + 2130 * (dW : ℝ) + 1) := by ring
      rw [hsumR]; linarith
  obtain ⟨hatEq, htSign, htAbs⟩ := int_abs_sign_pn (eS - mP)
  delta hdFactStep; dsimp only
  cases hsub : Int.sub eS mP with
  | ofNat v =>
    have hsub' : eS - mP = (v : ℤ) := hsub
    rw [hsub'] at htSign htAbs; dsimp only at htSign htAbs ⊢
    exact ⟨fE, fun x => fM x + w * Trace86.Hd ((eS : ℝ) / S - x), fun x => by dsimp only; rw [hfeq x]; ring, hE,
      hcore false v (by rw [hsub']; exact (Int.natAbs_natCast v).symm) (by simp [t0, hsub']) (by simpa [t0, hsub'] using htAbs)⟩
  | negSucc v =>
    have hsub' : eS - mP = Int.negSucc v := hsub
    rw [hsub'] at htSign htAbs; dsimp only at htSign htAbs ⊢
    exact ⟨fE, fun x => fM x + w * Trace86.Hd ((eS : ℝ) / S - x), fun x => by dsimp only; rw [hfeq x]; ring, hE,
      hcore true (Nat.add v 1) (by rw [hsub']; rfl) (by simpa [t0, hsub'] using htSign) (by simpa [t0, hsub'] using htAbs)⟩

theorem hdFactStepIv_sound {fAcc : ℝ → ℝ} {acc : HdAcc} {w : ℝ} {wIv : Iv}
    {eS mP : Int} {hPN hSq h3 h4 : ℕ}
    (hacc : HdAccValid fAcc ((mP : ℝ) / S) hPN acc) (hw : InIv w wIv)
    (hhPN : 0 < hPN) (hhHalf : 2 * hPN ≤ S)
    (hhSq : hSq = Nat.mul hPN hPN) (hh3 : h3 = Nat.mul hSq hPN) (hh4 : h4 = Nat.mul hSq hSq)
    (hsep : hPN < (eS - mP).natAbs) (hbnd : (eS - mP).natAbs ≤ 16 * S) :
    HdAccValid (fun x => fAcc x + w * Trace86.Hd ((eS : ℝ) / S - x)) ((mP : ℝ) / S) hPN
      (hdFactStepIv acc wIv eS mP hPN hSq h3 h4) := by
  have hbnd2 : (eS - mP).natAbs < S * 2 ^ 128 := by
    have h16 : 16 < 2 ^ 128 := by decide
    exact lt_of_le_of_lt hbnd (by rw [mul_comm S]; exact Nat.mul_lt_mul_of_pos_right h16 S_pos)
  rcases wIv with ⟨w1, w2⟩
  unfold hdFactStepIv; dsimp only
  cases w1 with
  | ofNat a =>
    cases w2 with
    | ofNat b => exact hdFactStep_sound hacc hw hhPN hhHalf hsep hbnd
    | negSucc b =>
      obtain ⟨fE, fM, hfeq, hE, hM⟩ := hacc
      exact ⟨fun x => fE x + w * Trace86.Hd ((eS : ℝ) / S - x), fM, fun x => by dsimp only; rw [hfeq x]; ring,
        poly3Encl_add hE (Poly3Encl_mulIv hw (hdDeg3FastCore_sound hhPN hhSq hh3 hh4 hsep hbnd2)), hM⟩
  | negSucc a =>
    cases w2 with
    | ofNat b =>
      obtain ⟨fE, fM, hfeq, hE, hM⟩ := hacc
      exact ⟨fun x => fE x + w * Trace86.Hd ((eS : ℝ) / S - x), fM, fun x => by dsimp only; rw [hfeq x]; ring,
        poly3Encl_add hE (Poly3Encl_mulIv hw (hdDeg3FastCore_sound hhPN hhSq hh3 hh4 hsep hbnd2)), hM⟩
    | negSucc b =>
      have hwS : InSNat w (true, Nat.add b 1, Nat.add a 1) := by
        rcases hw with ⟨h1, h2⟩
        simp only [InSNat, Int.cast_negSucc] at h1 h2 ⊢
        exact ⟨by change -((a + 1 : ℕ) : ℝ) ≤ _; push_cast at h1 ⊢; linarith,
               by change _ ≤ -((b + 1 : ℕ) : ℝ); push_cast at h2 ⊢; linarith⟩
      exact hdFactStep_sound hacc hwS hhPN hhHalf hsep hbnd

private lemma hkFactStep_far_sound {fM : ℝ → ℝ} {acc : HkAcc} {w : ℝ} {wNeg : Bool} {wLo wHi : ℕ}
    {eS mP : Int} {hPN : ℕ}
    (hM : HkMainValid fM ((mP : ℝ) / S) hPN acc.1 acc.2.1 acc.2.2.1 acc.2.2.2.1 acc.2.2.2.2.1)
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
    let denom := Nat.sub at0 hPN
    let tden := Nat.mul denom denom
    let qT := Nat.div (Nat.mul SP2 wHi) tden
    let er := acc.2.2.2.2.1
    let er' := (Nat.add er.1 (Nat.mul wt0 (Nat.add dLg 1)), Nat.add er.2.1 qT,
                Nat.add er.2.2.1 dW, Nat.add er.2.2.2 1)
    HkMainValid (fun x => fM x + w * Trace86.Hk ((eS : ℝ) / S - x)) ((mP : ℝ) / S) hPN c0 c1 c2 c3 er' := by
  dsimp only
  set t0 : ℝ := ((eS - mP : Int) : ℝ) / S
  set h : ℝ := (hPN : ℝ) / S
  have hh0 : 0 < h := div_pos (by exact_mod_cast hhPN) Sr_pos
  have hhLe : h ≤ 1 / 2 := by dsimp [h]; rw [div_le_iff₀ Sr_pos]; linarith only [show (2 : ℝ) * (hPN : ℝ) ≤ (S : ℝ) by exact_mod_cast hhHalf]
  have hsub_eq : ∀ u : ℝ, (eS : ℝ) / S - ((mP : ℝ) / S + h * u) = t0 - h * u := fun u => by dsimp [t0, h]; push_cast; ring
  have hsp := sp_eqs
  obtain ⟨hwLe, hdwBnd, hwAbs, hw0Abs⟩ := sNat_decomp hw
  set sw : ℝ := if wNeg then -1 else 1
  set w0 : ℝ := sw * ((wLo : ℝ) / S)
  set dW : ℕ := Nat.sub wHi wLo
  have hfarN : 23 * hPN + 1 ≤ 20 * at0 := Nat.ble_eq.mp hfar
  have hatPos : 0 < at0 := by omega
  have hsepN : hPN < at0 := by omega
  have hatLe : at0 ≤ 16 * S := by omega
  have ht_gt : h < |t0| := by rw [htAbs]; exact div_lt_div_of_pos_right (by exact_mod_cast hsepN) Sr_pos
  have hat16 : |t0| ≤ 16 := by rw [htAbs, div_le_iff₀ Sr_pos]; exact_mod_cast hatLe
  obtain ⟨_, _, hLog34_65, hLog1_129, hLogH_64, _, heL1, heH, heH34⟩ := log_abs_bounds hatPos hatLe
  rw [← htAbs] at hLog34_65 hLog1_129 hLogH_64 heL1 heH heH34
  set lg := logDivBiased at0 S
  set hlg := Nat.div lg.1 2
  set dLg := Nat.sub lg.2 lg.1
  set wt1 := Nat.mul wLo at0
  set wt0 := Nat.mul wt1 at0
  set sgn1 := Bool.xor wNeg (!negT)
  set q3 := Nat.div (Nat.mul S wLo) at0
  set denom := Nat.sub at0 hPN
  set tden := Nat.mul denom denom
  set qT := Nat.div (Nat.mul SP2 wHi) tden
  have hsgn1 : (if sgn1 then (-1 : ℝ) else 1) = -sw * (if negT then -1 else 1) := by
    cases wNeg <;> cases negT <;> simp [sgn1, sw]
  have hwt1R : (wt1 : ℝ) = (wLo : ℝ) * (at0 : ℝ) := by change ((wLo * at0 : ℕ) : ℝ) = _; push_cast; rfl
  have hwt0R : (wt0 : ℝ) = (wLo : ℝ) * (at0 : ℝ) ^ 2 := by
    change ((wLo * at0 * at0 : ℕ) : ℝ) = _; push_cast; ring
  have ht0Eq : t0 = (if negT then (-1 : ℝ) else 1) * ((at0 : ℝ) / S) := by cases negT <;> simpa using htSign
  have hinv_t0 : 1 / t0 = (if negT then (-1 : ℝ) else 1) * ((S : ℝ) / (at0 : ℝ)) := by
    rw [ht0Eq]; cases negT <;> simp
  have hX0 : sw * (((Nat.mul wt0 hlg : ℕ) : ℝ) - (BIAS_34 : ℝ) * (wt0 : ℝ)) / (SP3 : ℝ) =
      (S : ℝ) * (w0 * |t0| ^ 2 * (((hlg : ℝ) - (BIAS_34 : ℝ)) / S)) := by
    rw [hsp.2.1, htAbs]; simp only [Nat.mul_eq]; push_cast; dsimp [w0]; rw [hwt0R]; field_simp [Sr_pos.ne']
  have hX1 : (hPN : ℝ) * ((if sgn1 then (-1 : ℝ) else 1) * (((Nat.mul wt1 lg.1 : ℕ) : ℝ) - (BIAS_1 : ℝ) * (wt1 : ℝ))) / (SP3 : ℝ) =
      (S : ℝ) * (-(w0 * (h * t0)) * (((lg.1 : ℝ) - (BIAS_1 : ℝ)) / S)) := by
    rw [hsgn1, ht0Eq, hsp.2.1]; simp only [Nat.mul_eq]; push_cast; dsimp [w0, h]; rw [hwt1R]; field_simp [Sr_pos.ne']
  have hX2 : (hPN : ℝ) ^ 2 * (sw * (((Nat.mul wLo hlg : ℕ) : ℝ) - (BIAS_HALF : ℝ) * (wLo : ℝ))) / (SP3 : ℝ) =
      (S : ℝ) * (w0 * h ^ 2 * (((hlg : ℝ) - (BIAS_HALF : ℝ)) / S)) := by
    rw [hsp.2.1]; simp only [Nat.mul_eq]; push_cast; dsimp [w0, h]; field_simp [Sr_pos.ne']
  have hq3Err := nat_div_err_le_one (a := Nat.mul S wLo) hatPos
  have htdenPos : 0 < tden := Nat.mul_pos (by change 0 < at0 - hPN; omega) (by change 0 < at0 - hPN; omega)
  have hqTErr := nat_div_err_le_one (a := Nat.mul SP2 wHi) htdenPos
  intro u hu
  obtain ⟨m0, m1, m2, m3, hMeq, hMerr⟩ := hM u hu
  have htay := Hk_deg3_taylor_bound hh0.le ht_gt hu
  set err : ℝ := Trace86.Hk (t0 - h * u) -
    (Trace86.Hk t0 - h * Trace86.Hd t0 * u + h ^ 2 / 2 * Real.log |t0| * u ^ 2 - h ^ 3 / (6 * t0) * u ^ 3)
  refine ⟨m0 + w * |t0| ^ 2 * ((1 / 2 : ℝ) * Real.log |t0| - 3 / 4) + w * err,
          m1 + -(w * (h * t0)) * (Real.log |t0| - 1),
          m2 + w * h ^ 2 * ((1 / 2 : ℝ) * Real.log |t0|),
          m3 + w * (-(h ^ 3 / (6 * t0))), ?_, ?_⟩
  · dsimp only; rw [hMeq, hsub_eq u]; dsimp [err]; unfold Trace86.Hk Trace86.Hd; simp only [sq_abs, Real.log_abs]; ring
  · have herr0 : |(S : ℝ) * (w * |t0| ^ 2 * ((1 / 2 : ℝ) * Real.log |t0| - 3 / 4) + w * err) -
        sw * (((Nat.mul wt0 hlg : ℕ) : ℝ) - (BIAS_34 : ℝ) * (wt0 : ℝ)) / (SP3 : ℝ)| ≤
        16640 * (dW : ℝ) + (wt0 : ℝ) * ((dLg : ℝ) + 1) / (2 * (SP3 : ℝ)) +
        (hPN : ℝ) ^ 4 * ((qT : ℝ) + 1) / (SP4_24 : ℝ) := by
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
        have h2 : |t0| ^ 2 * |(1 / 2 : ℝ) * Real.log |t0| - 3 / 4| ≤ 256 * 65 :=
          mul_le_mul ht2 hLog34_65 (abs_nonneg _) (by norm_num)
        have h3 : (S : ℝ) * (|w - w0| * |t0| ^ 2 * |(1 / 2 : ℝ) * Real.log |t0| - 3 / 4|) =
            ((S : ℝ) * |w - w0|) * (|t0| ^ 2 * |(1 / 2 : ℝ) * Real.log |t0| - 3 / 4|) := by ring
        rw [h3]
        have h4 := mul_le_mul h1 h2 (by positivity) (Nat.cast_nonneg _)
        linarith only [h4]
      have ha2 : |(S : ℝ) * (w0 * |t0| ^ 2 * (((1 / 2 : ℝ) * Real.log |t0| - 3 / 4) - ((hlg : ℝ) - (BIAS_34 : ℝ)) / S))| ≤
          (wt0 : ℝ) * ((dLg : ℝ) + 1) / (2 * (SP3 : ℝ)) := by
        simp only [abs_mul, abs_of_pos Sr_pos, hw0Abs, abs_of_nonneg (sq_nonneg |t0|), ← mul_assoc]
        have hEq : (S : ℝ) * ((wLo : ℝ) / S) * |t0| ^ 2 * (((dLg : ℝ) + 1) / (2 * S)) =
            (wt0 : ℝ) * ((dLg : ℝ) + 1) / (2 * (SP3 : ℝ)) := by
          rw [htAbs, hsp.2.1, hwt0R]; field_simp [Sr_pos.ne']
        rw [← hEq]; exact mul_le_mul_of_nonneg_left heH34 (by positivity)
      have ha3 : |(S : ℝ) * (w * err)| ≤ (hPN : ℝ) ^ 4 * ((qT : ℝ) + 1) / (SP4_24 : ℝ) := by
        simp only [abs_mul, abs_of_pos Sr_pos, ← mul_assoc]
        have hsubC : (denom : ℝ) = (at0 : ℝ) - (hPN : ℝ) := by change ((at0 - hPN : ℕ) : ℝ) = _; exact Nat.cast_sub hsepN.le
        have htdenR : (tden : ℝ) = (denom : ℝ) ^ 2 := by change ((denom * denom : ℕ) : ℝ) = _; push_cast; ring
        have hden_pos : (0 : ℝ) < (denom : ℝ) := by exact_mod_cast (show 0 < denom by change 0 < at0 - hPN; omega)
        have hEq : (S : ℝ) * ((wHi : ℝ) / S) * (h ^ 4 / (24 * (|t0| - h) ^ 2)) =
            (hPN : ℝ) ^ 4 * (((Nat.mul SP2 wHi : ℕ) : ℝ) / (tden : ℝ)) / (SP4_24 : ℝ) := by
          rw [hsp.2.2.2.2.2.2.1, htdenR, htAbs]; dsimp [h]
          rw [show (at0 : ℝ) / S - (hPN : ℝ) / S = (denom : ℝ) / S by rw [hsubC]; ring]
          change _ = (hPN : ℝ) ^ 4 * (((SP2 * wHi : ℕ) : ℝ) / (denom : ℝ) ^ 2) / (24 * (S : ℝ) ^ 4)
          push_cast; rw [hsp.1]
          field_simp [Sr_pos.ne', hden_pos.ne']
        have h1 : (S : ℝ) * |w| * |err| ≤ (S : ℝ) * ((wHi : ℝ) / S) * (h ^ 4 / (24 * (|t0| - h) ^ 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hwAbs Sr_pos.le) htay (abs_nonneg _) (by positivity)
        rw [hEq] at h1
        have h2 : (hPN : ℝ) ^ 4 * (((Nat.mul SP2 wHi : ℕ) : ℝ) / (tden : ℝ)) / (SP4_24 : ℝ) ≤
            (hPN : ℝ) ^ 4 * ((qT : ℝ) + 1) / (SP4_24 : ℝ) := by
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
        have h4 : (S : ℝ) * (|w - w0| * (h * |t0|) * |Real.log |t0| - 1|) = ((S : ℝ) * |w - w0|) * (h * |t0| * |Real.log |t0| - 1|) := by ring
        rw [h4]
        have h5 := mul_le_mul h1 h3 (by positivity) (Nat.cast_nonneg _)
        linarith only [h5]
      have ha2 : |-((S : ℝ) * (w0 * (h * t0) * ((Real.log |t0| - 1) - ((lg.1 : ℝ) - (BIAS_1 : ℝ)) / S)))| ≤
          (wt0 : ℝ) * ((dLg : ℝ) + 1) / (SP3 : ℝ) := by
        simp only [abs_neg, abs_mul, abs_of_pos Sr_pos, hw0Abs, abs_of_pos hh0, ← mul_assoc]
        have h1 : (S : ℝ) * ((wLo : ℝ) / S) * h * |t0| * |(Real.log |t0| - 1) - ((lg.1 : ℝ) - (BIAS_1 : ℝ)) / S| ≤
            (S : ℝ) * ((wLo : ℝ) / S) * h * |t0| * ((dLg : ℝ) / S) :=
          mul_le_mul_of_nonneg_left heL1 (by positivity)
        have h2 : (S : ℝ) * ((wLo : ℝ) / S) * h * |t0| * ((dLg : ℝ) / S) =
            (wLo : ℝ) * (hPN : ℝ) * (at0 : ℝ) * (dLg : ℝ) / (SP3 : ℝ) := by
          rw [htAbs, hsp.2.1]; dsimp [h]; field_simp [Sr_pos.ne']
        have h3 : (wLo : ℝ) * (hPN : ℝ) * (at0 : ℝ) * (dLg : ℝ) ≤ (wt0 : ℝ) * ((dLg : ℝ) + 1) := by
          rw [hwt0R]
          have hh_le_a : (hPN : ℝ) ≤ (at0 : ℝ) := by exact_mod_cast hsepN.le
          have hstep : (wLo : ℝ) * (hPN : ℝ) * (at0 : ℝ) ≤ (wLo : ℝ) * (at0 : ℝ) ^ 2 := by
            have hwa : (wLo : ℝ) * (hPN : ℝ) ≤ (wLo : ℝ) * (at0 : ℝ) := mul_le_mul_of_nonneg_left hh_le_a (Nat.cast_nonneg _)
            have hwa2 := mul_le_mul_of_nonneg_right hwa (Nat.cast_nonneg (α := ℝ) at0)
            linarith only [hwa2, show (wLo : ℝ) * (at0 : ℝ) * (at0 : ℝ) = (wLo : ℝ) * (at0 : ℝ) ^ 2 by ring]
          have hd1 : (dLg : ℝ) ≤ (dLg : ℝ) + 1 := by linarith only
          exact mul_le_mul hstep hd1 (Nat.cast_nonneg _) (by positivity)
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
        have h3 : (S : ℝ) * (|w - w0| * h ^ 2 * abs ((1 / 2 : ℝ) * Real.log |t0|)) = ((S : ℝ) * |w - w0|) * (h ^ 2 * abs ((1 / 2 : ℝ) * Real.log |t0|)) := by ring
        rw [h3]
        have h4 := mul_le_mul h1 h2 (by positivity) (Nat.cast_nonneg _)
        linarith only [h4]
      have ha2 : |(S : ℝ) * (w0 * h ^ 2 * ((1 / 2 : ℝ) * Real.log |t0| - ((hlg : ℝ) - (BIAS_HALF : ℝ)) / S))| ≤
          (wt0 : ℝ) * ((dLg : ℝ) + 1) / (2 * (SP3 : ℝ)) := by
        simp only [abs_mul, abs_of_pos Sr_pos, hw0Abs, abs_of_nonneg (sq_nonneg h), ← mul_assoc]
        have h1 : (S : ℝ) * ((wLo : ℝ) / S) * h ^ 2 * |(1 / 2 : ℝ) * Real.log |t0| - ((hlg : ℝ) - (BIAS_HALF : ℝ)) / S| ≤
            (S : ℝ) * ((wLo : ℝ) / S) * h ^ 2 * (((dLg : ℝ) + 1) / (2 * S)) :=
          mul_le_mul_of_nonneg_left heH (by positivity)
        have h2 : (S : ℝ) * ((wLo : ℝ) / S) * h ^ 2 * (((dLg : ℝ) + 1) / (2 * S)) =
            (wLo : ℝ) * (hPN : ℝ) ^ 2 * ((dLg : ℝ) + 1) / (2 * (SP3 : ℝ)) := by
          rw [hsp.2.1]; dsimp [h]; field_simp [Sr_pos.ne']
        have h3 : (wLo : ℝ) * (hPN : ℝ) ^ 2 ≤ (wt0 : ℝ) := by
          rw [hwt0R]
          have hh_le_a : (hPN : ℝ) ^ 2 ≤ (at0 : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hsepN.le) 2
          exact mul_le_mul_of_nonneg_left hh_le_a (Nat.cast_nonneg _)
        rw [h2] at h1
        exact h1.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h3 (by positivity)) (by positivity))
      exact (abs_add_le _ _).trans (by linarith only [ha1, ha2])
    have herr3 : |(S : ℝ) * (w * (-(h ^ 3 / (6 * t0)))) -
        (hPN : ℝ) ^ 3 * ((if sgn1 then (-1 : ℝ) else 1) * (q3 : ℝ)) / (SP3_6 : ℝ)| ≤ (dW : ℝ) + 1 := by
      have hX3 : (S : ℝ) * (w0 * (-(h ^ 3 / (6 * t0)))) =
          (hPN : ℝ) ^ 3 * ((if sgn1 then (-1 : ℝ) else 1) * (((Nat.mul S wLo : ℕ) : ℝ) / (at0 : ℝ))) / (SP3_6 : ℝ) := by
        rw [hsgn1, hsp.2.2.2.2.1]; simp only [Nat.mul_eq]; push_cast; dsimp [w0, h]
        rw [show -(h ^ 3 / (6 * t0)) = -(((hPN : ℝ) / S) ^ 3 / 6) * (1 / t0) by dsimp [h]; ring, hinv_t0]
        field_simp [Sr_pos.ne', (show (at0 : ℝ) ≠ 0 by exact_mod_cast hatPos.ne')]
      have hdecomp : (S : ℝ) * (w * (-(h ^ 3 / (6 * t0)))) - (hPN : ℝ) ^ 3 * ((if sgn1 then (-1 : ℝ) else 1) * (q3 : ℝ)) / (SP3_6 : ℝ) =
          (S : ℝ) * ((w - w0) * (-(h ^ 3 / (6 * t0)))) +
          (hPN : ℝ) ^ 3 * (if sgn1 then (-1 : ℝ) else 1) * ((((Nat.mul S wLo : ℕ) : ℝ) / (at0 : ℝ)) - (q3 : ℝ)) / (SP3_6 : ℝ) := by
        rw [show (S : ℝ) * (w * (-(h ^ 3 / (6 * t0)))) = (S : ℝ) * ((w - w0) * (-(h ^ 3 / (6 * t0)))) + (S : ℝ) * (w0 * (-(h ^ 3 / (6 * t0)))) by ring, hX3]
        ring
      rw [hdecomp]
      have ha1 : |(S : ℝ) * ((w - w0) * (-(h ^ 3 / (6 * t0))))| ≤ (dW : ℝ) := by
        rw [abs_mul, abs_mul, abs_of_pos Sr_pos, abs_neg, abs_div, abs_pow, abs_of_pos hh0, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
        have h1 : (S : ℝ) * |w - w0| ≤ (dW : ℝ) := by rw [← le_div_iff₀' Sr_pos]; exact hdwBnd
        have h2 : h ^ 3 / (6 * |t0|) ≤ 1 := by
          have hh2 : h ^ 2 ≤ 1 / 4 := by nlinarith only [hh0, hhLe]
          rw [div_le_one (by linarith only [hh0, ht_gt])]; nlinarith only [ht_gt, hh0, hh2]
        have h3 : (S : ℝ) * (|w - w0| * (h ^ 3 / (6 * |t0|))) = ((S : ℝ) * |w - w0|) * (h ^ 3 / (6 * |t0|)) := by ring
        rw [h3]
        have h4 := mul_le_mul h1 h2 (div_nonneg (pow_nonneg hh0.le 3) (by linarith only [hh0, ht_gt])) (Nat.cast_nonneg _)
        linarith only [h4]
      have ha2 : |(hPN : ℝ) ^ 3 * (if sgn1 then (-1 : ℝ) else 1) * ((((Nat.mul S wLo : ℕ) : ℝ) / (at0 : ℝ)) - (q3 : ℝ)) / (SP3_6 : ℝ)| ≤ 1 := by
        have hsabs : |(if sgn1 then (-1 : ℝ) else 1)| = 1 := by cases sgn1 <;> simp
        have hdenPos : (0 : ℝ) < (SP3_6 : ℝ) := Nat.cast_pos.mpr hsp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        rw [abs_div, abs_of_pos hdenPos, abs_mul, abs_mul, hsabs, mul_one, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg _) 3)]
        have hqabs : |((Nat.mul S wLo : ℕ) : ℝ) / (at0 : ℝ) - (q3 : ℝ)| ≤ 1 := by
          dsimp only [q3]; exact abs_le.mpr ⟨by linarith only [hq3Err.1], hq3Err.2⟩
        have hfrac : (hPN : ℝ) ^ 3 / (SP3_6 : ℝ) ≤ 1 := by
          rw [hsp.2.2.2.2.1]; have hleS : (hPN : ℝ) ≤ (S : ℝ) := by exact_mod_cast (show hPN ≤ S by omega)
          have h3le : (hPN : ℝ) ^ 3 ≤ (S : ℝ) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hleS 3
          rw [div_le_one (mul_pos (by norm_num) (pow_pos Sr_pos 3))]; linarith only [h3le, pow_pos Sr_pos 3]
        have hstep : (hPN : ℝ) ^ 3 * |((Nat.mul S wLo : ℕ) : ℝ) / (at0 : ℝ) - (q3 : ℝ)| / (SP3_6 : ℝ) ≤ (hPN : ℝ) ^ 3 / (SP3_6 : ℝ) := by
          rw [mul_div_right_comm]; exact mul_le_of_le_one_right (div_nonneg (pow_nonneg (Nat.cast_nonneg _) 3) hdenPos.le) hqabs
        linarith only [hstep, hfrac]
      exact (abs_add_le _ _).trans (by linarith only [ha1, ha2])
    rw [hkCVal_add, hkCVal_add, hkCVal_add, pairVal_add]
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
        |(S : ℝ) * (w * (-(h ^ 3 / (6 * t0)))) -
         (hPN : ℝ) ^ 3 * ((if sgn1 then -1 else 1) * (q3 : ℝ)) / (SP3_6 : ℝ)| := by
      rw [show (S : ℝ) * (m3 + w * (-(h ^ 3 / (6 * t0)))) -
          (hPN : ℝ) ^ 3 * (pairVal acc.2.2.2.1 + (if sgn1 then -1 else 1) * (q3 : ℝ)) / (SP3_6 : ℝ) =
          ((S : ℝ) * m3 - (hPN : ℝ) ^ 3 * pairVal acc.2.2.2.1 / (SP3_6 : ℝ)) +
          ((S : ℝ) * (w * (-(h ^ 3 / (6 * t0)))) -
           (hPN : ℝ) ^ 3 * ((if sgn1 then -1 else 1) * (q3 : ℝ)) / (SP3_6 : ℝ)) by ring]
      exact abs_add_le _ _
    simp only [Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_one] at herr0 herr1 herr2 htri0 htri1 htri2 ⊢
    have hsumR : 2 * ((acc.2.2.2.2.1.1 : ℝ) + (wt0 : ℝ) * ((dLg : ℝ) + 1)) / (SP3 : ℝ) +
        (hPN : ℝ) ^ 4 * (((acc.2.2.2.2.1.2.1 : ℝ) + (qT : ℝ)) + ((acc.2.2.2.2.1.2.2.2 : ℝ) + 1)) / (SP4_24 : ℝ) +
        17689 * ((acc.2.2.2.2.1.2.2.1 : ℝ) + (dW : ℝ)) + ((acc.2.2.2.2.1.2.2.2 : ℝ) + 1) =
        (2 * (acc.2.2.2.2.1.1 : ℝ) / (SP3 : ℝ) +
         (hPN : ℝ) ^ 4 * ((acc.2.2.2.2.1.2.1 : ℝ) + (acc.2.2.2.2.1.2.2.2 : ℝ)) / (SP4_24 : ℝ) +
         17689 * (acc.2.2.2.2.1.2.2.1 : ℝ) + (acc.2.2.2.2.1.2.2.2 : ℝ)) +
        ((wt0 : ℝ) * ((dLg : ℝ) + 1) / (2 * (SP3 : ℝ)) + (wt0 : ℝ) * ((dLg : ℝ) + 1) / (SP3 : ℝ) +
         (wt0 : ℝ) * ((dLg : ℝ) + 1) / (2 * (SP3 : ℝ)) + (hPN : ℝ) ^ 4 * ((qT : ℝ) + 1) / (SP4_24 : ℝ) +
         17689 * (dW : ℝ) + 1) := by ring
    rw [hsumR]; linarith only [hMerr, htri0, htri1, htri2, htri3, herr0, herr1, herr2, herr3]

theorem hkFactStep_sound {fAcc : ℝ → ℝ} {acc : HkAcc} {w : ℝ} {wNeg : Bool} {wLo wHi : ℕ}
    {eS mP : Int} {hPN : ℕ}
    (hacc : HkAccValid fAcc ((mP : ℝ) / S) hPN acc)
    (hw : InSNat w (wNeg, wLo, wHi))
    (hhPN : 0 < hPN) (hhHalf : 2 * hPN ≤ S)
    (hbnd : (eS - mP).natAbs ≤ 16 * S) :
    HkAccValid (fun x => fAcc x + w * Trace86.Hk ((eS : ℝ) / S - x)) ((mP : ℝ) / S) hPN
      (hkFactStep acc wNeg wLo wHi eS mP hPN) := by
  obtain ⟨fE, fM, hfeq, hE, hM⟩ := hacc
  set t0 : ℝ := ((eS - mP : Int) : ℝ) / S
  set h : ℝ := (hPN : ℝ) / S
  have hh0 : 0 < h := div_pos (by exact_mod_cast hhPN) Sr_pos
  have hsub_eq : ∀ u : ℝ, (eS : ℝ) / S - ((mP : ℝ) / S + h * u) = t0 - h * u := fun u => by dsimp [t0, h]; push_cast; ring
  have hcore_near : ∀ (at0 : ℕ) (wIv : Iv),
      |t0| = (at0 : ℝ) / S →
      Nat.ble (Nat.add (Nat.mul 23 hPN) 1) (Nat.mul 20 at0) = false →
      InIv w wIv →
      let loIv := hkNearIvBiased (Nat.add at0 hPN)
      let hiIv := hkNearIvBiased (Nat.sub at0 hPN)
      let c0Iv : Iv := (loIv.1, hiIv.2)
      let ep := acc.2.2.2.2.2
      Poly3Encl (fun x => fE x + w * Trace86.Hk ((eS : ℝ) / S - x)) ((mP : ℝ) / S) h
        (ivAdd ep.1 (ivMul wIv c0Iv), ep.2.1, ep.2.2.1, ep.2.2.2) := by
    intro at0 wIv htAbs hfar hwIv; dsimp only; intro u hu
    obtain ⟨e0, e1, e2, e3, he0, he1, he2, he3, hEeq⟩ := hE u hu
    have hnearN : 20 * at0 ≤ 23 * hPN := by
      by_contra hc; have h1 : (23 * hPN + 1).ble (20 * at0) = true := Nat.ble_eq.mpr (by omega)
      change (23 * hPN + 1).ble (20 * at0) = false at hfar; rw [hfar] at h1; cases h1
    set rMax := Nat.add at0 hPN; set rMin := Nat.sub at0 hPN
    have hrMin0 : 0 ≤ (rMin : ℝ) / S := by positivity
    have hrMax2 : (rMax : ℝ) / S ≤ 2 := by
      rw [div_le_iff₀ Sr_pos]; exact_mod_cast (show rMax ≤ 2 * S by change at0 + hPN ≤ 2 * S; omega)
    have habs_lo : (rMin : ℝ) / S ≤ |t0 - h * u| := by
      have hhu : |h * u| ≤ h := by rw [abs_mul, abs_of_pos hh0]; nlinarith
      have htri : |t0| - |h * u| ≤ |t0 - h * u| := by have := abs_sub_abs_le_abs_sub t0 (h * u); linarith
      by_cases hle : hPN ≤ at0
      · have hsubR : (rMin : ℝ) = (at0 : ℝ) - (hPN : ℝ) := by change ((at0 - hPN : ℕ) : ℝ) = _; rw [Nat.cast_sub hle]
        rw [hsubR, sub_div]; rw [htAbs] at htri; dsimp [h] at htri ⊢; linarith
      · have hr0 : rMin = 0 := by change at0 - hPN = 0; omega
        rw [hr0]; simp only [Nat.cast_zero, zero_div]; exact abs_nonneg _
    have habs_hi : |t0 - h * u| ≤ (rMax : ℝ) / S := by
      have hhu : |h * u| ≤ h := by rw [abs_mul, abs_of_pos hh0]; nlinarith
      have htri : |t0 - h * u| ≤ |t0| + |h * u| := abs_sub t0 (h * u)
      have haddR : (rMax : ℝ) = (at0 : ℝ) + (hPN : ℝ) := by change ((at0 + hPN : ℕ) : ℝ) = _; push_cast; rfl
      rw [haddR, add_div]; rw [htAbs] at htri; dsimp [h] at htri ⊢; linarith
    have hmon := Hk_bounds_of_abs_mem hrMin0 habs_lo habs_hi hrMax2
    have hloIv := hkNearIvBiased_sound (r := rMax) (by change at0 + hPN ≤ 2 * S; omega)
    have hhiIv := hkNearIvBiased_sound (r := rMin) (by change at0 - hPN ≤ 2 * S; omega)
    have hc0Iv : InIv (Trace86.Hk (t0 - h * u)) ((hkNearIvBiased rMax).1, (hkNearIvBiased rMin).2) :=
      ⟨hloIv.1.trans (mul_le_mul_of_nonneg_left hmon.1 Sr_pos.le),
       (mul_le_mul_of_nonneg_left hmon.2 Sr_pos.le).trans hhiIv.2⟩
    refine ⟨e0 + w * Trace86.Hk (t0 - h * u), e1, e2, e3, InIv_add he0 (InIv_mul hwIv hc0Iv), he1, he2, he3, ?_⟩
    dsimp only; rw [hEeq, hsub_eq u]; ring
  have hwIv_ok : InIv w (match wNeg with | false => (Int.ofNat wLo, Int.ofNat wHi) | true => (Int.negOfNat wHi, Int.negOfNat wLo)) := by
    have hnegC : ∀ n : ℕ, ((Int.negOfNat n : ℤ) : ℝ) = -(n : ℝ) := fun n => by cases n <;> simp [Int.negOfNat]
    cases wNeg with
    | false => exact hw
    | true => dsimp only [InIv]; rw [hnegC, hnegC]; exact hw
  obtain ⟨hatEq, htSign, htAbs⟩ := int_abs_sign_pn (eS - mP)
  delta hkFactStep; dsimp only
  cases hsub : Int.sub eS mP with
  | ofNat v =>
    have hsub' : eS - mP = (v : ℤ) := hsub
    rw [hsub'] at htSign htAbs; dsimp only at htSign htAbs ⊢
    cases hfar : Nat.ble (Nat.add (Nat.mul 23 hPN) 1) (Nat.mul 20 v) with
    | true =>
      exact ⟨fE, fun x => fM x + w * Trace86.Hk ((eS : ℝ) / S - x), fun x => by dsimp only; rw [hfeq x]; ring, hE,
        hkFactStep_far_sound hM hw hhPN hhHalf hbnd false v (by rw [hsub']; exact (Int.natAbs_natCast v).symm) (by simp [hsub']) (by simpa [hsub'] using htAbs) hfar⟩
    | false =>
      cases wNeg <;>
        exact ⟨fun x => fE x + w * Trace86.Hk ((eS : ℝ) / S - x), fM, fun x => by dsimp only; rw [hfeq x]; ring,
          hcore_near v _ (by simpa [t0, hsub'] using htAbs) hfar hwIv_ok, hM⟩
  | negSucc v =>
    have hsub' : eS - mP = Int.negSucc v := hsub
    rw [hsub'] at htSign htAbs; dsimp only at htSign htAbs ⊢
    cases hfar : Nat.ble (Nat.add (Nat.mul 23 hPN) 1) (Nat.mul 20 (Nat.add v 1)) with
    | true =>
      exact ⟨fE, fun x => fM x + w * Trace86.Hk ((eS : ℝ) / S - x), fun x => by dsimp only; rw [hfeq x]; ring, hE,
        hkFactStep_far_sound hM hw hhPN hhHalf hbnd true (Nat.add v 1) (by rw [hsub']; rfl) (by simpa [hsub'] using htSign) (by simpa [hsub'] using htAbs) hfar⟩
    | false =>
      cases wNeg <;>
        exact ⟨fun x => fE x + w * Trace86.Hk ((eS : ℝ) / S - x), fM, fun x => by dsimp only; rw [hfeq x]; ring,
          hcore_near (Nat.add v 1) _ (by simpa [t0, hsub'] using htAbs) hfar hwIv_ok, hM⟩

theorem hkFactStepJump_sound {fAcc : ℝ → ℝ} {acc : HkAcc} {sLR sRR : ℝ} {sL sR : Iv}
    {eS mP : Int} {hPN : ℕ}
    (hacc : HkAccValid fAcc ((mP : ℝ) / S) hPN acc)
    (hsL : InIv sLR sL) (hsR : InIv sRR sR)
    (hhPN : 0 < hPN) (hhHalf : 2 * hPN ≤ S)
    (hbnd : (eS - mP).natAbs ≤ 16 * S) :
    HkAccValid (fun x => fAcc x + (-2 : ℝ) * (sRR - sLR) * Trace86.Hk ((eS : ℝ) / S - x))
      ((mP : ℝ) / S) hPN (hkFactStepJump acc sL sR eS mP hPN) := by
  have hbnd2 : (eS - mP).natAbs < S * 2 ^ 128 := by
    have h16 : 16 < 2 ^ 128 := by decide
    exact lt_of_le_of_lt hbnd (by rw [mul_comm S]; exact Nat.mul_lt_mul_of_pos_right h16 S_pos)
  have hj := InIv_sub hsR hsL
  unfold hkFactStepJump; dsimp only
  cases hlo : Int.sub sR.1 sL.2 with
  | ofNat a =>
    cases hhi : Int.sub sR.2 sL.1 with
    | ofNat b =>
      dsimp only
      have hwS : InSNat ((-2 : ℝ) * (sRR - sLR)) (true, Nat.mul 2 a, Nat.mul 2 b) := by
        rcases hj with ⟨h1, h2⟩
        change ((Int.sub sR.1 sL.2 : Int) : ℝ) ≤ _ at h1
        change _ ≤ ((Int.sub sR.2 sL.1 : Int) : ℝ) at h2
        rw [hlo] at h1; rw [hhi] at h2
        dsimp only [InSNat]; change -((2 * b : ℕ) : ℝ) ≤ _ ∧ _ ≤ -((2 * a : ℕ) : ℝ)
        simp only [Int.ofNat_eq_natCast, Int.cast_natCast] at h1 h2
        push_cast at h1 h2 ⊢; exact ⟨by linarith, by linarith⟩
      exact hkFactStep_sound hacc hwS hhPN hhHalf hbnd
    | negSucc b =>
      dsimp only
      obtain ⟨fE, fM, hfeq, hE, hM⟩ := hacc
      have hwIv : InIv ((-2 : ℝ) * (sRR - sLR)) (ivScaleInt (Int.ofNat a, Int.negSucc b) (-2)) := by
        have h0 := InIv_scaleInt (-2) hj
        change InIv _ (ivScaleInt (Int.sub sR.1 sL.2, Int.sub sR.2 sL.1) (-2)) at h0
        rw [hlo, hhi] at h0; simpa using h0
      exact ⟨fun x => fE x + (-2 : ℝ) * (sRR - sLR) * Trace86.Hk ((eS : ℝ) / S - x), fM,
        fun x => by dsimp only; rw [hfeq x]; ring,
        poly3Encl_add hE (Poly3Encl_mulIv hwIv (hkDeg3FastCore_sound hhPN hhHalf rfl rfl rfl rfl rfl hbnd2)), hM⟩
  | negSucc a =>
    cases hhi : Int.sub sR.2 sL.1 with
    | negSucc b =>
      dsimp only
      have hwS : InSNat ((-2 : ℝ) * (sRR - sLR)) (false, Nat.mul 2 (Nat.add b 1), Nat.mul 2 (Nat.add a 1)) := by
        rcases hj with ⟨h1, h2⟩
        change ((Int.sub sR.1 sL.2 : Int) : ℝ) ≤ _ at h1
        change _ ≤ ((Int.sub sR.2 sL.1 : Int) : ℝ) at h2
        rw [hlo] at h1; rw [hhi] at h2
        simp only [Int.cast_negSucc] at h1 h2
        dsimp only [InSNat]; change ((2 * (b + 1) : ℕ) : ℝ) ≤ _ ∧ _ ≤ ((2 * (a + 1) : ℕ) : ℝ)
        push_cast at h1 h2 ⊢; exact ⟨by linarith, by linarith⟩
      exact hkFactStep_sound hacc hwS hhPN hhHalf hbnd
    | ofNat b =>
      dsimp only
      obtain ⟨fE, fM, hfeq, hE, hM⟩ := hacc
      have hwIv : InIv ((-2 : ℝ) * (sRR - sLR)) (ivScaleInt (Int.negSucc a, Int.ofNat b) (-2)) := by
        have h0 := InIv_scaleInt (-2) hj
        change InIv _ (ivScaleInt (Int.sub sR.1 sL.2, Int.sub sR.2 sL.1) (-2)) at h0
        rw [hlo, hhi] at h0; simpa using h0
      exact ⟨fun x => fE x + (-2 : ℝ) * (sRR - sLR) * Trace86.Hk ((eS : ℝ) / S - x), fM,
        fun x => by dsimp only; rw [hfeq x]; ring,
        poly3Encl_add hE (Poly3Encl_mulIv hwIv (hkDeg3FastCore_sound hhPN hhHalf rfl rfl rfl rfl rfl hbnd2)), hM⟩

theorem evalRunHkLoopFact_sound {N : ℕ} {e G : ℕ → ℝ} {getKnot : Nat → Int} {getHeight getSlope : Nat → Iv}
    {getKS : Nat → Int × Iv}
    (hD : DataValid N e G getKnot getHeight getSlope)
    (hKS : ∀ i ≤ N, (getKS i).1 = getKnot i ∧ (getKS i).2 = getSlope i)
    {mP : Int} {hPN r0 r1 : ℕ}
    (hhPN : 0 < hPN) (hhHalf : 2 * hPN ≤ S)
    (hmPbnd : mP.natAbs ≤ 8 * S) (hr1N : r1 ≤ N) :
    ∀ (n i0 : ℕ) (sL : Iv) (fAcc : ℝ → ℝ) (acc : HkAcc),
      r0 ≤ i0 → i0 + n ≤ r1 + 1 →
      (0 < n → InIv (if r0 < i0 then slope e G (i0 - 1) else 0) sL) →
      HkAccValid fAcc ((mP : ℝ) / S) hPN acc →
      HkAccValid (fun x => fAcc x + ∑ i ∈ Finset.Ico i0 (i0 + n),
          (-2 : ℝ) * (((if i < r1 then slope e G i else 0) - (if r0 < i then slope e G (i - 1) else 0)) * Hk (x - e i)))
        ((mP : ℝ) / S) hPN
        (evalRunHkLoopFact getKS mP hPN r1 n i0 sL acc) := by
  intro n
  induction n with
  | zero => intro i0 sL fAcc acc _ _ _ hacc; simpa [evalRunHkLoopFact] using hacc
  | succ n ih =>
    intro i0 sL fAcc acc hi0 hi1 hsL_hyp hacc
    have hi0N : i0 ≤ N := by omega
    obtain ⟨hkEq, hsEq⟩ := hKS i0 hi0N
    have hsL : InIv (if r0 < i0 then slope e G (i0 - 1) else 0) sL := hsL_hyp (Nat.succ_pos n)
    have hsR : InIv (if i0 < r1 then slope e G i0 else 0)
        (match Nat.ble (Nat.add i0 1) r1 with | true => (getKS i0).2 | false => ivZero) := by
      rw [hsEq]
      cases h1 : Nat.ble (Nat.add i0 1) r1 with
      | true =>
        have hlt : i0 < r1 := by have := Nat.le_of_ble_eq_true h1; change i0 + 1 ≤ r1 at this; omega
        simp only [hlt, ↓reduceIte]; exact hD.2.2.2.2.2.2.2 i0 (by omega)
      | false =>
        have hge : ¬(i0 < r1) := by intro hc; have := Nat.ble_eq.mpr (show Nat.add i0 1 ≤ r1 by change i0 + 1 ≤ r1; omega); rw [this] at h1; cases h1
        simp only [hge, ↓reduceIte]; exact InIv_zero
    have hkb := hD.2.2.2.2.2.1 i0 hi0N
    have hbnd : ((getKS i0).1 - mP).natAbs ≤ 16 * S := by
      rw [hkEq]; have hkb1 : (0 : Int) ≤ getKnot i0 := hkb.1; have hkb2 : getKnot i0 ≤ 8 * (S : Int) := hkb.2
      omega
    have hadd0 := hkFactStepJump_sound hacc hsL hsR hhPN hhHalf hbnd
    have hadd : HkAccValid
        (fun x => fAcc x + (-2 : ℝ) * (((if i0 < r1 then slope e G i0 else 0) - (if r0 < i0 then slope e G (i0 - 1) else 0)) * Hk (x - e i0)))
        ((mP : ℝ) / S) hPN
        (hkFactStepJump acc sL (match Nat.ble (Nat.add i0 1) r1 with | true => (getKS i0).2 | false => ivZero) (getKS i0).1 mP hPN) := by
      convert hadd0 using 1; funext x
      rw [hkEq, hD.2.2.2.2.1 i0 hi0N, ← Hk_neg, neg_sub]; ring
    have hsNext : 0 < n → InIv (if r0 < i0 + 1 then slope e G (i0 + 1 - 1) else 0)
        (match Nat.ble (Nat.add i0 1) r1 with | true => (getKS i0).2 | false => ivZero) := fun hn => by
      have hi0lt : i0 < r1 := by omega
      have hr0lt : r0 < i0 + 1 := by omega
      simpa only [hi0lt, hr0lt, Nat.add_sub_cancel, ↓reduceIte] using hsR
    have hrec := ih (i0 + 1) _ _ _ (by omega) (by omega) hsNext hadd
    unfold evalRunHkLoopFact; dsimp only
    convert hrec using 1
    · funext x
      rw [show i0 + (n + 1) = (i0 + 1) + n by omega, Finset.sum_eq_sum_Ico_succ_bot (by omega : i0 < i0 + 1 + n)]; ring
    · rfl

theorem evalRunsLoopFact_sound {N : ℕ} {e G : ℕ → ℝ} {getKnot : Nat → Int} {getHeight getSlope : Nat → Iv}
    {getKS : Nat → Int × Iv}
    (hD : DataValid N e G getKnot getHeight getSlope)
    (hKS : ∀ i ≤ N, (getKS i).1 = getKnot i ∧ (getKS i).2 = getSlope i)
    {mP : Int} {hPN hSq h3 h4 : ℕ}
    (hhPN : 0 < hPN) (hhHalf : 2 * hPN ≤ S)
    (hhSq : hSq = Nat.mul hPN hPN) (hh3 : h3 = Nat.mul hSq hPN) (hh4 : h4 = Nat.mul hSq hSq)
    (hmPbnd : mP.natAbs ≤ 8 * S) :
    ∀ (runs : List (Nat × Nat)) (fHk fHd : ℝ → ℝ) (hkA : HkAcc) (hdA : HdAcc),
      HkAccValid fHk ((mP : ℝ) / S) hPN hkA →
      HdAccValid fHd ((mP : ℝ) / S) hPN hdA →
      (evalRunsLoopFact getKS getHeight mP hPN hSq h3 h4 N runs hkA hdA).1 = true →
      ∃ fHk' fHd' : ℝ → ℝ,
        (∀ x, fHk' x + fHd' x = fHk x + fHd x + runsNegTwoPot e G runs x) ∧
        HkAccValid fHk' ((mP : ℝ) / S) hPN (evalRunsLoopFact getKS getHeight mP hPN hSq h3 h4 N runs hkA hdA).2.1 ∧
        HdAccValid fHd' ((mP : ℝ) / S) hPN (evalRunsLoopFact getKS getHeight mP hPN hSq h3 h4 N runs hkA hdA).2.2 := by
  intro runs
  induction runs with
  | nil =>
    intro fHk fHd hkA hdA hHk hHd _
    exact ⟨fHk, fHd, fun x => by simp [runsNegTwoPot_nil], hHk, hHd⟩
  | cons r rest ih =>
    rcases r with ⟨r0, r1⟩
    intro fHk fHd hkA hdA hHk hHd hok
    unfold evalRunsLoopFact at hok ⊢; dsimp only at hok ⊢
    cases hchk : ((Nat.beq r0 0 || Nat.ble (Nat.add hPN 1) (Int.sub (getKS r0).1 mP).natAbs) &&
        (Nat.ble N r1 || Nat.ble (Nat.add hPN 1) (Int.sub (getKS r1).1 mP).natAbs) &&
        Nat.ble (Nat.add r0 1) r1 && Nat.ble r1 N) with
    | false => rw [hchk] at hok; cases hok
    | true =>
      rw [hchk] at hok; dsimp only at hok ⊢
      simp only [Bool.and_eq_true, Bool.or_eq_true] at hchk
      obtain ⟨⟨⟨hokA0, hokB0⟩, h01_b⟩, h1N_b⟩ := hchk
      have h01 : r0 < r1 := Nat.ble_eq.mp h01_b
      have h1N : r1 ≤ N := Nat.ble_eq.mp h1N_b
      have hokA : r0 = 0 ∨ hPN < ((getKS r0).1 - mP).natAbs :=
        hokA0.imp Nat.eq_of_beq_eq_true (fun h => Nat.ble_eq.mp h)
      have hokB : N ≤ r1 ∨ hPN < ((getKS r1).1 - mP).natAbs :=
        hokB0.imp (fun h => Nat.ble_eq.mp h) (fun h => Nat.ble_eq.mp h)
      have hk0Eq : (getKS r0).1 = getKnot r0 := (hKS r0 (by omega)).1
      have hk1Eq : (getKS r1).1 = getKnot r1 := (hKS r1 h1N).1
      have hHd_neg : ∀ t : ℝ, Trace86.Hd (-t) = -Trace86.Hd t := fun t => by
        unfold Trace86.Hd; rw [Real.log_neg_eq_log]; ring
      set hd1 := match Nat.ble (Nat.add r1 1) N with
        | true =>
          let h1 := getHeight r1
          match h1.1, h1.2 with
          | Int.ofNat a, Int.ofNat b => hdFactStep hdA true (Nat.mul 2 a) (Nat.mul 2 b) (getKS r1).1 mP hPN
          | _, _ => hdFactStepIv hdA (ivScaleInt h1 (-2)) (getKS r1).1 mP hPN hSq h3 h4
        | false => hdA
      have hhd1 : HdAccValid (fun x => fHd x + 2 * G r1 * Trace86.Hd (x - e r1)) ((mP : ℝ) / S) hPN hd1 := by
        dsimp only [hd1]
        cases hlt : Nat.ble (Nat.add r1 1) N with
        | true =>
          have hr1lt : r1 < N := Nat.ble_eq.mp hlt
          have hsep : hPN < ((getKS r1).1 - mP).natAbs := hokB.resolve_left (by omega)
          have hkb := hD.2.2.2.2.2.1 r1 h1N
          have hbnd : ((getKS r1).1 - mP).natAbs ≤ 16 * S := by
            rw [hk1Eq]; have hkb1 : (0 : Int) ≤ getKnot r1 := hkb.1; have hkb2 : getKnot r1 ≤ 8 * (S : Int) := hkb.2
            omega
          have hG1 := hD.2.2.2.2.2.2.1 r1 h1N
          have hconv : (fun x => fHd x + 2 * G r1 * Trace86.Hd (x - e r1)) =
              (fun x => fHd x + ((-2 : ℝ) * G r1) * Trace86.Hd (((getKS r1).1 : ℝ) / S - x)) := by
            funext x; rw [hk1Eq, hD.2.2.2.2.1 r1 h1N, show (getKnot r1 : ℝ) / S - x = -(x - (getKnot r1 : ℝ) / S) by ring, hHd_neg]; ring
          rw [hconv]
          cases h1a : (getHeight r1).1 with
          | ofNat a =>
            cases h1b : (getHeight r1).2 with
            | ofNat b =>
              dsimp only
              have hwS : InSNat ((-2 : ℝ) * G r1) (true, Nat.mul 2 a, Nat.mul 2 b) := by
                rcases hG1 with ⟨g1, g2⟩; rw [h1a] at g1; rw [h1b] at g2
                dsimp only [InSNat]; change -((2 * b : ℕ) : ℝ) ≤ _ ∧ _ ≤ -((2 * a : ℕ) : ℝ)
                simp only [Int.ofNat_eq_natCast, Int.cast_natCast] at g1 g2
                push_cast at g1 g2 ⊢; exact ⟨by linarith, by linarith⟩
              exact hdFactStep_sound hHd hwS hhPN hhHalf hsep hbnd
            | negSucc b =>
              dsimp only; exact hdFactStepIv_sound hHd (by simpa using InIv_scaleInt (-2) hG1) hhPN hhHalf hhSq hh3 hh4 hsep hbnd
          | negSucc a =>
            dsimp only; exact hdFactStepIv_sound hHd (by simpa using InIv_scaleInt (-2) hG1) hhPN hhHalf hhSq hh3 hh4 hsep hbnd
        | false =>
          have hr1N : r1 = N := by
            by_contra hc; have := Nat.ble_eq.mpr (show Nat.add r1 1 ≤ N by change r1 + 1 ≤ N; omega); rw [this] at hlt; cases hlt
          have hGN : G r1 = 0 := by rw [hr1N]; exact hD.2.2.2.1
          simpa [hGN] using hHd
      set hd2 := match Nat.ble 1 r0 with
        | true =>
          let h0 := getHeight r0
          match h0.1, h0.2 with
          | Int.ofNat a, Int.ofNat b => hdFactStep hd1 false (Nat.mul 2 a) (Nat.mul 2 b) (getKS r0).1 mP hPN
          | _, _ => hdFactStepIv hd1 (ivScaleInt h0 2) (getKS r0).1 mP hPN hSq h3 h4
        | false => hd1
      have hhd2 : HdAccValid (fun x => fHd x + 2 * G r1 * Trace86.Hd (x - e r1) - 2 * G r0 * Trace86.Hd (x - e r0))
          ((mP : ℝ) / S) hPN hd2 := by
        dsimp only [hd2]
        cases hpos : Nat.ble 1 r0 with
        | true =>
          have hr0pos : 0 < r0 := Nat.ble_eq.mp hpos
          have hsep : hPN < ((getKS r0).1 - mP).natAbs := hokA.resolve_left (by omega)
          have hkb := hD.2.2.2.2.2.1 r0 (by omega)
          have hbnd : ((getKS r0).1 - mP).natAbs ≤ 16 * S := by
            rw [hk0Eq]; have hkb1 : (0 : Int) ≤ getKnot r0 := hkb.1; have hkb2 : getKnot r0 ≤ 8 * (S : Int) := hkb.2
            omega
          have hG0 := hD.2.2.2.2.2.2.1 r0 (by omega)
          have hconv : (fun x => fHd x + 2 * G r1 * Trace86.Hd (x - e r1) - 2 * G r0 * Trace86.Hd (x - e r0)) =
              (fun x => (fHd x + 2 * G r1 * Trace86.Hd (x - e r1)) + (2 * G r0) * Trace86.Hd (((getKS r0).1 : ℝ) / S - x)) := by
            funext x; rw [hk0Eq, hD.2.2.2.2.1 r0 (by omega), show (getKnot r0 : ℝ) / S - x = -(x - (getKnot r0 : ℝ) / S) by ring, hHd_neg]; ring
          rw [hconv]
          cases h0a : (getHeight r0).1 with
          | ofNat a =>
            cases h0b : (getHeight r0).2 with
            | ofNat b =>
              dsimp only
              have hwS : InSNat (2 * G r0) (false, Nat.mul 2 a, Nat.mul 2 b) := by
                rcases hG0 with ⟨g1, g2⟩; rw [h0a] at g1; rw [h0b] at g2
                dsimp only [InSNat]; change ((2 * a : ℕ) : ℝ) ≤ _ ∧ _ ≤ ((2 * b : ℕ) : ℝ)
                simp only [Int.ofNat_eq_natCast, Int.cast_natCast] at g1 g2
                push_cast at g1 g2 ⊢; exact ⟨by linarith, by linarith⟩
              exact hdFactStep_sound hhd1 hwS hhPN hhHalf hsep hbnd
            | negSucc b =>
              dsimp only; exact hdFactStepIv_sound hhd1 (by simpa using InIv_scaleInt 2 hG0) hhPN hhHalf hhSq hh3 hh4 hsep hbnd
          | negSucc a =>
            dsimp only; exact hdFactStepIv_sound hhd1 (by simpa using InIv_scaleInt 2 hG0) hhPN hhHalf hhSq hh3 hh4 hsep hbnd
        | false =>
          have hr00 : r0 = 0 := by
            by_contra hc; have := Nat.ble_eq.mpr (show 1 ≤ r0 by omega); rw [this] at hpos; cases hpos
          have hG0 : G r0 = 0 := by rw [hr00]; exact hD.2.2.1
          simpa [hG0] using hhd1
      have hhk1 := evalRunHkLoopFact_sound hD hKS hhPN hhHalf hmPbnd h1N
        (Nat.sub (Nat.add r1 1) r0) r0 ivZero fHk hkA le_rfl (by change r0 + (r1 + 1 - r0) ≤ r1 + 1; omega)
        (fun _ => by simp [InIv_zero]) hHk
      obtain ⟨fHk', fHd', hsum, hHk', hHd'⟩ := ih _ _ _ _ hhk1 hhd2 hok
      refine ⟨fHk', fHd', fun x => ?_, hHk', hHd'⟩
      rw [hsum x, runsNegTwoPot_cons]
      have hsubEq : r0 + Nat.sub (Nat.add r1 1) r0 = r1 + 1 := by change r0 + (r1 + 1 - r0) = r1 + 1; omega
      rw [hsubEq, sum_integral_log_mul_pwPiece_run hD.1 h01 h1N x, ← Finset.mul_sum]; ring

theorem checkLeafPanelAccRuns_sound {N : ℕ} {e G : ℕ → ℝ}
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
    (hL : LocalPolyEncl fL ((mP : ℝ) / S) ((hP : ℝ) / S) Lcur)
    (hok : checkLeafPanelAccRuns getKS getHeight polys cBase N mP hP Lcur runs = true) :
    ∀ x : ℝ, ((mP : ℝ) / S) - ((hP : ℝ) / S) ≤ x → x ≤ ((mP : ℝ) / S) + ((hP : ℝ) / S) →
      (∀ i < polys.length, evalHighToLow (polys.getD i ([], ivZero)).1 x ≠ 0) →
      0 < cBaseR + x + fL x + runsNegTwoPot e G runs x -
        ∑ i ∈ Finset.range polys.length, ws.getD i 0 * Real.log |evalHighToLow (polys.getD i ([], ivZero)).1 x| := by
  cases hP with
  | negSucc _ => simp [checkLeafPanelAccRuns] at hok
  | ofNat hPN =>
    unfold checkLeafPanelAccRuns at hok; dsimp only at hok
    cases hhok : (Nat.ble 1 hPN && Nat.ble (Nat.mul 2 hPN) S) with
    | false => rw [hhok] at hok; cases hok
    | true =>
      rw [hhok] at hok; dsimp only at hok
      simp only [Bool.and_eq_true] at hhok
      have hhPN : 0 < hPN := Nat.ble_eq.mp hhok.1
      have hhHalf : 2 * hPN ≤ S := Nat.ble_eq.mp hhok.2
      have hCastH : ((Int.ofNat hPN : Int) : ℝ) = (hPN : ℝ) := by simp
      have hL3 := LocalPolyEncl_to_Poly3Encl hL
      set p0Iv : Poly3 :=
        ((Int.sub (ivAdd (ivAdd cBase (mP, mP)) (Lcur.getD 0 ivZero)).1 (sumAbsHi (Lcur.drop 4)),
          Int.add (ivAdd (ivAdd cBase (mP, mP)) (Lcur.getD 0 ivZero)).2 (sumAbsHi (Lcur.drop 4))),
         ivAdd (Int.ofNat hPN, Int.ofNat hPN) (Lcur.getD 1 ivZero), Lcur.getD 2 ivZero, Lcur.getD 3 ivZero)
      have hp0 : Poly3Encl (fun x => cBaseR + x + fL x) ((mP : ℝ) / S) ((hPN : ℝ) / S) p0Iv := by
        rw [← hCastH]
        intro u hu
        obtain ⟨c0, c1, c2, c3, hc0, hc1, hc2, hc3, hfeq⟩ := hL3 u hu
        have hc1' := InIv_add (InIv_pt (Int.ofNat hPN)) hc1; dsimp [ivPt] at hc1'
        refine ⟨cBaseR + (mP : ℝ) / S + c0, ((Int.ofNat hPN : Int) : ℝ) / S + c1, c2, c3, ?_, hc1', hc2, hc3, ?_⟩
        · have hbase := InIv_add hcBase (InIv_pt mP); dsimp [ivPt] at hbase
          rcases hbase with ⟨hb1, hb2⟩; rcases hc0 with ⟨h0a, h0b⟩
          change ((cBase.1 + mP : Int) : ℝ) ≤ _ at hb1; change _ ≤ ((cBase.2 + mP : Int) : ℝ) at hb2
          refine ⟨?_, ?_⟩
          · change ((((cBase.1 + mP) + (Lcur.getD 0 ivZero).1) - sumAbsHi (Lcur.drop 4) : Int) : ℝ) ≤ _
            push_cast at hb1 h0a ⊢; linarith
          · change _ ≤ ((((cBase.2 + mP) + (Lcur.getD 0 ivZero).2) + sumAbsHi (Lcur.drop 4) : Int) : ℝ)
            push_cast at hb2 h0b ⊢; linarith
        · dsimp only; rw [hfeq]; ring
      cases hrun : evalRunsLoopFact getKS getHeight mP hPN (Nat.mul hPN hPN) (Nat.mul (Nat.mul hPN hPN) hPN)
          (Nat.mul (Nat.mul hPN hPN) (Nat.mul hPN hPN)) N runs hkAccZero hdAccZero with
      | mk okR pairA =>
        rcases pairA with ⟨hkA, hdA⟩
        cases okR with
        | false => rw [hrun] at hok; cases hok
        | true =>
          rw [hrun] at hok; dsimp only at hok
          rw [evalPolysLoopFast_eq] at hok
          set pRuns := poly3Add p0Iv (poly3Add (hdAccToPoly3 hPN (Nat.mul hPN hPN) (Nat.mul (Nat.mul hPN hPN) hPN)
            (Nat.mul (Nat.mul hPN hPN) (Nat.mul hPN hPN)) hdA)
            (hkAccToPoly3 hPN (Nat.mul hPN hPN) (Nat.mul (Nat.mul hPN hPN) hPN)
            (Nat.mul (Nat.mul hPN hPN) (Nat.mul hPN hPN)) hkA))
          have hposMin : 0 < cubicMinLo (evalPolysLoop mP (Int.ofNat hPN) polys pRuns) := by
            cases hc : cubicMinLo (evalPolysLoop mP (Int.ofNat hPN) polys pRuns) with
            | negSucc _ => dsimp only [pRuns, p0Iv] at hc; rw [hc] at hok; cases hok
            | ofNat n =>
              dsimp only [pRuns, p0Iv] at hc; rw [hc] at hok; dsimp only [intLeFast] at hok
              have h1n : 1 ≤ n := Nat.ble_eq.mp hok
              change 0 < (n : Int); omega
          have hruns0 := evalRunsLoopFact_sound hD hKS hhPN hhHalf rfl rfl rfl hmPbnd runs
            (fun _ => 0) (fun _ => 0) hkAccZero hdAccZero
            (hkAccZero_valid _ _) (hdAccZero_valid _ _) (by rw [hrun])
          rw [hrun] at hruns0; dsimp only at hruns0
          obtain ⟨fHk', fHd', hsum, hHk', hHd'⟩ := hruns0
          have hP_hd := hdAccToPoly3_sound rfl rfl rfl hHd'
          have hP_hk := hkAccToPoly3_sound rfl rfl rfl hHk'
          have hP_all : Poly3Encl (fun x => cBaseR + x + fL x + runsNegTwoPot e G runs x)
              ((mP : ℝ) / S) (((Int.ofNat hPN : Int) : ℝ) / S) pRuns := by
            rw [hCastH]
            convert poly3Encl_add hp0 (poly3Encl_add hP_hd hP_hk) using 1
            funext x; have hx := hsum x; linarith
          have hpolys := evalPolysLoop_sound (P := fun x => ∀ i < polys.length, evalHighToLow (polys.getD i ([], ivZero)).1 x ≠ 0)
            polys ws _ _ hlen (fun _ h => h) hws hlog hP_all.toLowerOn
          exact cubicMinLo_sound (div_pos (by rw [hCastH]; exact_mod_cast hhPN) Sr_pos) hpolys hposMin

theorem checkLeafPanelAcc_sound {N : ℕ} {e G : ℕ → ℝ} {getTree : Nat → TreeNode}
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
    (hL : LocalPolyEncl fL ((mP : ℝ) / S) ((hP : ℝ) / S) Lcur)
    (hok : checkLeafPanelAcc getTree getKS getHeight polys cBase N mP hP Lcur stillNear = true) :
    ∀ x : ℝ, ((mP : ℝ) / S) - ((hP : ℝ) / S) ≤ x → x ≤ ((mP : ℝ) / S) + ((hP : ℝ) / S) →
      (∀ i < polys.length, evalHighToLow (polys.getD i ([], ivZero)).1 x ≠ 0) →
      0 < cBaseR + x + fL x + nodesNegTwoPot e G getTree stillNear x -
        ∑ i ∈ Finset.range polys.length, ws.getD i 0 * Real.log |evalHighToLow (polys.getD i ([], ivZero)).1 x| := by
  unfold checkLeafPanelAcc at hok
  rw [mergeNodeRunsNat_eq] at hok
  cases hmr : mergeNodeRuns getTree stillNear with
  | mk okM runs =>
    cases okM with
    | false => rw [hmr] at hok; cases hok
    | true =>
      rw [hmr] at hok; dsimp only at hok
      intro x hx1 hx2 hnz
      have hres := checkLeafPanelAccRuns_sound hD hKS hcBase hlen hws hmPbnd hlog hL hok x hx1 hx2 hnz
      have hmrs := mergeNodeRuns_sound e G getTree stillNear (by rw [hmr]) x
      rw [hmr] at hmrs; dsimp only at hmrs; rwa [← hmrs]

end Trace86.Fmm

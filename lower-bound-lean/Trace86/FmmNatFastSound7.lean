module

public import Trace86.FmmNatFastSound3
public import Trace86.FmmEnergySound
public import Trace86.FmmPanelSound2
import Trace86.FmmPanelSound3

@[expose] public section

open MeasureTheory Set Real AuxCore

namespace Trace86.Fmm

private lemma int_abs_sign (tS : Int) :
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
      change -((v + 1 : ℕ) : ℝ) / (S : ℝ) = -(((v + 1 : ℕ) : ℝ) / (S : ℝ))
      ring
    · rw [abs_div, abs_of_pos Sr_pos, Int.cast_negSucc, abs_neg]
      change |((v + 1 : ℕ) : ℝ)| / (S : ℝ) = ((v + 1 : ℕ) : ℝ) / (S : ℝ)
      rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]

private lemma nat_div_ceil_bound {x : ℝ} {n d : ℕ} (hd : 0 < d) (hx : (S : ℝ) * x ≤ (n : ℝ)) :
    (S : ℝ) * (x / (d : ℝ)) ≤ ((Nat.div (Nat.add n (Nat.sub d 1)) d : ℕ) : ℝ) := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have h1 : (S : ℝ) * (x / (d : ℝ)) = ((S : ℝ) * x) / (d : ℝ) := by ring
  rw [h1, div_le_iff₀ hdR]
  have hceil : (n : ℝ) ≤ (((n + (d - 1)) / d : ℕ) : ℝ) * (d : ℝ) := by
    exact_mod_cast (show n ≤ ((n + (d - 1)) / d) * d by
      have hdm := Nat.div_add_mod (n + (d - 1)) d
      have hlt := Nat.mod_lt (n + (d - 1)) hd
      rw [Nat.mul_comm] at hdm; omega)
  exact hx.trans hceil

private lemma nat_div_floor_bound {x : ℝ} {n d : ℕ} (hd : 0 < d) (hx : (n : ℝ) ≤ (S : ℝ) * x) :
    ((Nat.div n d : ℕ) : ℝ) ≤ (S : ℝ) * (x / (d : ℝ)) := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have h1 : (S : ℝ) * (x / (d : ℝ)) = ((S : ℝ) * x) / (d : ℝ) := by ring
  rw [h1]
  exact (Nat.cast_div_le : ((n / d : ℕ) : ℝ) ≤ (n : ℝ) / (d : ℝ)).trans (div_le_div_of_nonneg_right hx hdR.le)

theorem evalSegTripletFast_sound {tS : Int} {lg : Iv}
    (hlg : tS ≠ 0 → InIv (Real.log |((tS : ℝ) / (S : ℝ))|) lg) :
    let r := evalSegTripletFast tS lg
    InIv (Trace86.Hk ((tS : ℝ) / S)) r.1 ∧
    InIv (Trace86.Ld ((tS : ℝ) / S)) r.2.1 ∧
    InIv (Trace86.Lk ((tS : ℝ) / S)) r.2.2 := by
  set t : ℝ := (tS : ℝ) / S
  obtain ⟨hatEq, htSign, htAbs⟩ := int_abs_sign tS
  delta evalSegTripletFast; dsimp only
  cases htS : tS with
  | ofNat v =>
    rw [htS] at hatEq htSign htAbs hlg; dsimp only at hatEq htSign htAbs ⊢
    cases hv : Nat.beq v 0 with
    | true =>
      have hv0 : v = 0 := by simpa [Nat.beq_eq] using hv
      subst hv0
      unfold Trace86.Hk Trace86.Ld Trace86.Lk
      dsimp only [t]; rw [htS]
      rw [show ((Int.ofNat 0 : Int) : ℝ) = 0 by change ((0 : Int) : ℝ) = 0; simp]
      simp only [zero_div, zero_pow (by decide : 2 ≠ 0),
        zero_pow (by decide : 3 ≠ 0), zero_pow (by decide : 4 ≠ 0), zero_mul, sub_self, mul_zero]
      exact ⟨InIv_zero, InIv_zero, InIv_zero⟩
    | false =>
      have hvNe : (Int.ofNat v : Int) ≠ 0 := by
        intro hc; have : v = 0 := by omega
        subst this; simp at hv
      have hlg' := hlg hvNe
      have ha0 : (0 : ℝ) ≤ (v : ℝ) / (S : ℝ) := by positivity
      have ht2L : ((Nat.div (Nat.mul v v) S : ℕ) : ℝ) / S ≤ ((v : ℝ) / S) ^ 2 := by
        rw [sq]; exact nat_pow_mul_lo le_rfl le_rfl
      have ht2H : ((v : ℝ) / S) ^ 2 ≤ ((Nat.div (Nat.add (Nat.mul v v) Sm1) S : ℕ) : ℝ) / S := by
        rw [sq]; exact nat_pow_mul_hi ha0 ha0 le_rfl le_rfl
      have ht3L : ((Nat.div (Nat.mul (Nat.div (Nat.mul v v) S) v) S : ℕ) : ℝ) / S ≤ ((v : ℝ) / S) ^ 3 := by
        rw [pow_succ]; exact nat_pow_mul_lo ht2L le_rfl
      have ht3H : ((v : ℝ) / S) ^ 3 ≤ ((Nat.div (Nat.add (Nat.mul (Nat.div (Nat.add (Nat.mul v v) Sm1) S) v) Sm1) S : ℕ) : ℝ) / S := by
        rw [pow_succ]; exact nat_pow_mul_hi (sq_nonneg _) ha0 ht2H le_rfl
      have ht4L : ((Nat.div (Nat.mul (Nat.div (Nat.mul v v) S) (Nat.div (Nat.mul v v) S)) S : ℕ) : ℝ) / S ≤ ((v : ℝ) / S) ^ 4 := by
        rw [show ((v : ℝ) / S) ^ 4 = ((v : ℝ) / S) ^ 2 * ((v : ℝ) / S) ^ 2 by ring]
        exact nat_pow_mul_lo ht2L ht2L
      have ht4H : ((v : ℝ) / S) ^ 4 ≤ ((Nat.div (Nat.add (Nat.mul (Nat.div (Nat.add (Nat.mul v v) Sm1) S) (Nat.div (Nat.add (Nat.mul v v) Sm1) S)) Sm1) S : ℕ) : ℝ) / S := by
        rw [show ((v : ℝ) / S) ^ 4 = ((v : ℝ) / S) ^ 2 * ((v : ℝ) / S) ^ 2 by ring]
        exact nat_pow_mul_hi (sq_nonneg _) (sq_nonneg _) ht2H ht2H
      have h1 := ivMulSignedNat1_spec (neg := false) (InIv_sub (InIv_scalePos (num := 1) (den := 2) (by decide) hlg') InIv_c34) (sq_nonneg _) ht2L ht2H
      have h2 := ivMulSignedNat1_spec (neg := false) (InIv_sub (InIv_scalePos (num := 1) (den := 6) (by decide) hlg') InIv_c1136) (pow_nonneg ha0 3) ht3L ht3H
      have h3 := ivMulSignedNat1_spec (neg := false) (InIv_sub (InIv_scalePos (num := 1) (den := 24) (by decide) hlg') InIv_c25288) (pow_nonneg ha0 4) ht4L ht4H
      have htEq : ((Int.ofNat v : ℤ) : ℝ) / (S : ℝ) = (v : ℝ) / (S : ℝ) := rfl
      refine ⟨?_, ?_, ?_⟩
      · convert h1 using 1; unfold Trace86.Hk; dsimp only [t]; rw [htS, htEq, Real.log_abs]; simp; ring
      · convert h2 using 1; unfold Trace86.Ld; dsimp only [t]; rw [htS, htEq, Real.log_abs]; simp; ring
      · convert h3 using 1; unfold Trace86.Lk; dsimp only [t]; rw [htS, htEq, Real.log_abs]; simp; ring
  | negSucc v =>
    rw [htS] at hatEq htSign htAbs hlg; dsimp only at hatEq htSign htAbs ⊢
    have hvNe : (Int.negSucc v : Int) ≠ 0 := by omega
    have hlg' := hlg hvNe
    set av := Nat.add v 1
    have hne0 : Nat.beq av 0 = false := by change Nat.beq (v + 1) 0 = false; rfl
    rw [hne0]; dsimp only
    have ha0 : (0 : ℝ) ≤ (av : ℝ) / (S : ℝ) := by positivity
    have ht2L : ((Nat.div (Nat.mul av av) S : ℕ) : ℝ) / S ≤ ((av : ℝ) / S) ^ 2 := by
      rw [sq]; exact nat_pow_mul_lo le_rfl le_rfl
    have ht2H : ((av : ℝ) / S) ^ 2 ≤ ((Nat.div (Nat.add (Nat.mul av av) Sm1) S : ℕ) : ℝ) / S := by
      rw [sq]; exact nat_pow_mul_hi ha0 ha0 le_rfl le_rfl
    have ht3L : ((Nat.div (Nat.mul (Nat.div (Nat.mul av av) S) av) S : ℕ) : ℝ) / S ≤ ((av : ℝ) / S) ^ 3 := by
      rw [pow_succ]; exact nat_pow_mul_lo ht2L le_rfl
    have ht3H : ((av : ℝ) / S) ^ 3 ≤ ((Nat.div (Nat.add (Nat.mul (Nat.div (Nat.add (Nat.mul av av) Sm1) S) av) Sm1) S : ℕ) : ℝ) / S := by
      rw [pow_succ]; exact nat_pow_mul_hi (sq_nonneg _) ha0 ht2H le_rfl
    have ht4L : ((Nat.div (Nat.mul (Nat.div (Nat.mul av av) S) (Nat.div (Nat.mul av av) S)) S : ℕ) : ℝ) / S ≤ ((av : ℝ) / S) ^ 4 := by
      rw [show ((av : ℝ) / S) ^ 4 = ((av : ℝ) / S) ^ 2 * ((av : ℝ) / S) ^ 2 by ring]
      exact nat_pow_mul_lo ht2L ht2L
    have ht4H : ((av : ℝ) / S) ^ 4 ≤ ((Nat.div (Nat.add (Nat.mul (Nat.div (Nat.add (Nat.mul av av) Sm1) S) (Nat.div (Nat.add (Nat.mul av av) Sm1) S)) Sm1) S : ℕ) : ℝ) / S := by
      rw [show ((av : ℝ) / S) ^ 4 = ((av : ℝ) / S) ^ 2 * ((av : ℝ) / S) ^ 2 by ring]
      exact nat_pow_mul_hi (sq_nonneg _) (sq_nonneg _) ht2H ht2H
    have h1 := ivMulSignedNat1_spec (neg := false) (InIv_sub (InIv_scalePos (num := 1) (den := 2) (by decide) hlg') InIv_c34) (sq_nonneg _) ht2L ht2H
    have h2 := ivMulSignedNat1_spec (neg := true) (InIv_sub (InIv_scalePos (num := 1) (den := 6) (by decide) hlg') InIv_c1136) (pow_nonneg ha0 3) ht3L ht3H
    have h3 := ivMulSignedNat1_spec (neg := false) (InIv_sub (InIv_scalePos (num := 1) (den := 24) (by decide) hlg') InIv_c25288) (pow_nonneg ha0 4) ht4L ht4H
    have htEq : ((Int.negSucc v : ℤ) : ℝ) / (S : ℝ) = -((av : ℝ) / (S : ℝ)) := by simpa [av] using htSign
    refine ⟨?_, ?_, ?_⟩
    · convert h1 using 1; unfold Trace86.Hk; dsimp only [t]; rw [htS, htEq, Real.log_abs]; simp; ring
    · convert h2 using 1; unfold Trace86.Ld; dsimp only [t]; rw [htS, htEq, Real.log_abs]; simp; ring
    · convert h3 using 1; unfold Trace86.Lk; dsimp only [t]; rw [htS, htEq, Real.log_abs]; simp; ring

theorem evalSegPairFast_sound {N : ℕ} {e G : ℕ → ℝ} {getKnot : Nat → Int} {getHeight getSlope : Nat → Iv}
    (hD : DataValid N e G getKnot getHeight getSlope) {k1 k2 : ℕ} (hk1 : k1 < N) (hk2 : k2 < N) :
    InIv (∫ x, (∫ y, Real.log |x - y| * pwPiece e G k2 y) * pwPiece e G k1 x)
      (evalSegPairFast getKnot getHeight getSlope k1 k2) := by
  obtain ⟨he, _, _, _, heq, hkb, hGiv, hSiv⟩ := hD
  rw [integral_log_pwPiece_pair (he k1 hk1) (he k2 hk2)]
  have hlogDiff : ∀ i j, i ≤ N → j ≤ N → getKnot i - getKnot j ≠ 0 →
      InIv (Real.log |((getKnot i - getKnot j : Int) : ℝ) / (S : ℝ)|)
        (logDiv (getKnot i - getKnot j).natAbs S) := by
    intro i j hi hj hne
    have hpos : 0 < (getKnot i - getKnot j).natAbs := Int.natAbs_pos.mpr hne
    have habs_le : (getKnot i - getKnot j).natAbs ≤ 8 * S := by
      have hi' := hkb i hi; have hj' := hkb j hj
      have hnat : ((getKnot i - getKnot j).natAbs : Int) ≤ 8 * SI := by omega
      exact Int.ofNat_le.mp (show ((getKnot i - getKnot j).natAbs : Int) ≤ ((8 * S : Nat) : Int) by
        change ((getKnot i - getKnot j).natAbs : Int) ≤ 8 * SI; exact hnat)
    have hlt1 : (getKnot i - getKnot j).natAbs < S * 2 ^ 128 := by
      have hS := S_pos
      have : 8 < 2 ^ 128 := by decide
      nlinarith
    have hlt2 : S ≤ (getKnot i - getKnot j).natAbs * 2 ^ 128 := by
      have hS128 : S ≤ 2 ^ 128 := by decide
      nlinarith
    have heq_abs : |((getKnot i - getKnot j : Int) : ℝ) / (S : ℝ)| =
        ((getKnot i - getKnot j).natAbs : ℝ) / (S : ℝ) := by
      rw [abs_div, abs_of_pos Sr_pos]; simp
    rw [heq_abs]
    exact InIv_logRat hpos S_pos hlt1 hlt2
  have hlog_eq : ∀ a b : Int, a.natAbs = b.natAbs →
      Real.log |(a : ℝ) / (S : ℝ)| = Real.log |(b : ℝ) / (S : ℝ)| := by
    intro a b hab
    rw [abs_div, abs_div, abs_of_pos Sr_pos]
    have : |(a : ℝ)| = |(b : ℝ)| := by
      rw [← Int.cast_abs, ← Int.cast_abs, ← Int.natCast_natAbs, ← Int.natCast_natAbs, hab]
    rw [this]
  have hdiff_eq : ∀ i j, i ≤ N → j ≤ N → e i - e j = ((getKnot i - getKnot j : Int) : ℝ) / (S : ℝ) := by
    intro i j hi hj; rw [heq i hi, heq j hj]; push_cast; ring
  rw [hdiff_eq (k1 + 1) k2 hk1 hk2.le, hdiff_eq k1 k2 hk1.le hk2.le,
      hdiff_eq (k1 + 1) (k2 + 1) hk1 hk2, hdiff_eq k1 (k2 + 1) hk1.le hk2]
  delta evalSegPairFast; dsimp only
  set tbA := Int.sub (getKnot (Nat.add k1 1)) (getKnot k2)
  set taA := Int.sub (getKnot k1) (getKnot k2)
  set tbB := Int.sub (getKnot (Nat.add k1 1)) (getKnot (Nat.add k2 1))
  set taB := Int.sub (getKnot k1) (getKnot (Nat.add k2 1))
  set lgbA := match Nat.beq tbA.natAbs 0 with | true => ivZero | false => logDiv tbA.natAbs S
  set lgaA := match Nat.beq taA.natAbs 0 with | true => ivZero | false => logDiv taA.natAbs S
  set lgbB := match Nat.beq tbB.natAbs 0 with
    | true => ivZero
    | false => match Nat.beq tbB.natAbs tbA.natAbs with
      | true => lgbA
      | false => match Nat.beq tbB.natAbs taA.natAbs with | true => lgaA | false => logDiv tbB.natAbs S
  set lgaB := match Nat.beq taB.natAbs 0 with
    | true => ivZero
    | false => match Nat.beq taB.natAbs tbA.natAbs with
      | true => lgbA
      | false => match Nat.beq taB.natAbs taA.natAbs with
        | true => lgaA
        | false => match Nat.beq taB.natAbs tbB.natAbs with | true => lgbB | false => logDiv taB.natAbs S
  have hlg_bA : tbA ≠ 0 → InIv (Real.log |(tbA : ℝ) / S|) lgbA := fun hne => by
    dsimp only [lgbA]
    cases h0 : Nat.beq tbA.natAbs 0 with
    | true =>
      exfalso
      have h0' : tbA.natAbs = 0 := by simpa [Nat.beq_eq] using h0
      exact hne (Int.natAbs_eq_zero.mp h0')
    | false => exact hlogDiff (k1 + 1) k2 hk1 hk2.le hne
  have hlg_aA : taA ≠ 0 → InIv (Real.log |(taA : ℝ) / S|) lgaA := fun hne => by
    dsimp only [lgaA]
    cases h0 : Nat.beq taA.natAbs 0 with
    | true =>
      exfalso
      have h0' : taA.natAbs = 0 := by simpa [Nat.beq_eq] using h0
      exact hne (Int.natAbs_eq_zero.mp h0')
    | false => exact hlogDiff k1 k2 hk1.le hk2.le hne
  have hlg_bB : tbB ≠ 0 → InIv (Real.log |(tbB : ℝ) / S|) lgbB := fun hne => by
    dsimp only [lgbB]
    cases h0 : Nat.beq tbB.natAbs 0 with
    | true =>
      exfalso
      have h0' : tbB.natAbs = 0 := by simpa [Nat.beq_eq] using h0
      exact hne (Int.natAbs_eq_zero.mp h0')
    | false =>
      cases h1 : Nat.beq tbB.natAbs tbA.natAbs with
      | true =>
        have heq1 : tbB.natAbs = tbA.natAbs := by simpa [Nat.beq_eq] using h1
        rw [hlog_eq _ _ heq1]; exact hlg_bA (fun hc => hne (Int.natAbs_eq_zero.mp (by rw [heq1, hc]; rfl)))
      | false =>
        cases h2 : Nat.beq tbB.natAbs taA.natAbs with
        | true =>
          have heq2 : tbB.natAbs = taA.natAbs := by simpa [Nat.beq_eq] using h2
          rw [hlog_eq _ _ heq2]; exact hlg_aA (fun hc => hne (Int.natAbs_eq_zero.mp (by rw [heq2, hc]; rfl)))
        | false => exact hlogDiff (k1 + 1) (k2 + 1) hk1 hk2 hne
  have hlg_aB : taB ≠ 0 → InIv (Real.log |(taB : ℝ) / S|) lgaB := fun hne => by
    dsimp only [lgaB]
    cases h0 : Nat.beq taB.natAbs 0 with
    | true =>
      exfalso
      have h0' : taB.natAbs = 0 := by simpa [Nat.beq_eq] using h0
      exact hne (Int.natAbs_eq_zero.mp h0')
    | false =>
      cases h1 : Nat.beq taB.natAbs tbA.natAbs with
      | true =>
        have heq1 : taB.natAbs = tbA.natAbs := by simpa [Nat.beq_eq] using h1
        rw [hlog_eq _ _ heq1]; exact hlg_bA (fun hc => hne (Int.natAbs_eq_zero.mp (by rw [heq1, hc]; rfl)))
      | false =>
        cases h2 : Nat.beq taB.natAbs taA.natAbs with
        | true =>
          have heq2 : taB.natAbs = taA.natAbs := by simpa [Nat.beq_eq] using h2
          rw [hlog_eq _ _ heq2]; exact hlg_aA (fun hc => hne (Int.natAbs_eq_zero.mp (by rw [heq2, hc]; rfl)))
        | false =>
          cases h3 : Nat.beq taB.natAbs tbB.natAbs with
          | true =>
            have heq3 : taB.natAbs = tbB.natAbs := by simpa [Nat.beq_eq] using h3
            rw [hlog_eq _ _ heq3]; exact hlg_bB (fun hc => hne (Int.natAbs_eq_zero.mp (by rw [heq3, hc]; rfl)))
          | false => exact hlogDiff k1 (k2 + 1) hk1.le hk2 hne
  obtain ⟨hbA1, hbA2, hbA3⟩ := evalSegTripletFast_sound hlg_bA
  obtain ⟨haA1, haA2, haA3⟩ := evalSegTripletFast_sound hlg_aA
  obtain ⟨hbB1, hbB2, hbB3⟩ := evalSegTripletFast_sound hlg_bB
  obtain ⟨haB1, haB2, haB3⟩ := evalSegTripletFast_sound hlg_aB
  exact InIv_add
    (InIv_sub
      (InIv_mul (hGiv k2 hk2.le)
        (InIv_sub
          (InIv_sub (InIv_mul (hGiv (k1 + 1) hk1) hbA1) (InIv_mul (hSiv k1 hk1) hbA2))
          (InIv_sub (InIv_mul (hGiv k1 hk1.le) haA1) (InIv_mul (hSiv k1 hk1) haA2))))
      (InIv_mul (hGiv (k2 + 1) hk2)
        (InIv_sub
          (InIv_sub (InIv_mul (hGiv (k1 + 1) hk1) hbB1) (InIv_mul (hSiv k1 hk1) hbB2))
          (InIv_sub (InIv_mul (hGiv k1 hk1.le) haB1) (InIv_mul (hSiv k1 hk1) haB2)))))
    (InIv_mul (hSiv k2 hk2)
      (InIv_sub
        (InIv_sub
          (InIv_sub (InIv_mul (hGiv (k1 + 1) hk1) hbA2) (InIv_mul (hSiv k1 hk1) hbA3))
          (InIv_sub (InIv_mul (hGiv k1 hk1.le) haA2) (InIv_mul (hSiv k1 hk1) haA3)))
        (InIv_sub
          (InIv_sub (InIv_mul (hGiv (k1 + 1) hk1) hbB2) (InIv_mul (hSiv k1 hk1) hbB3))
          (InIv_sub (InIv_mul (hGiv k1 hk1.le) haB2) (InIv_mul (hSiv k1 hk1) haB3)))))

end Trace86.Fmm

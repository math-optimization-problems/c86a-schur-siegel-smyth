module

public import Trace86.FmmNatFastSound7

@[expose] public section

open MeasureTheory Set Real AuxCore

namespace Trace86.Fmm

private lemma int_abs_sign' (tS : Int) :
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

private lemma nat_div_ceil_S {x : ℝ} {n d : ℕ} (hd : 0 < d) (hx : (S : ℝ) * x ≤ (n : ℝ)) :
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

private lemma nat_div_floor_S {x : ℝ} {n d : ℕ} (hd : 0 < d) (hx : (n : ℝ) ≤ (S : ℝ) * x) :
    ((Nat.div n d : ℕ) : ℝ) ≤ (S : ℝ) * (x / (d : ℝ)) := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have h1 : (S : ℝ) * (x / (d : ℝ)) = ((S : ℝ) * x) / (d : ℝ) := by ring
  rw [h1]
  exact (Nat.cast_div_le : ((n / d : ℕ) : ℝ) ≤ (n : ℝ) / (d : ℝ)).trans (div_le_div_of_nonneg_right hx hdR.le)

private lemma int_cast_negOfNat' (n : ℕ) : ((Int.negOfNat n : ℤ) : ℝ) = -(n : ℝ) := by
  cases n with | zero => simp [Int.negOfNat] | succ n => simp [Int.negOfNat]

private lemma ivHalfNat_eq (x : Iv) : ivHalfNat x = ivScalePos x 1 2 := by
  rcases x with ⟨x1, x2⟩
  unfold ivHalfNat ivScalePos fdiv cdiv; dsimp only
  rw [show Int.mul x1 (Int.ofNat 1) = x1 from Int.mul_one x1,
      show Int.mul x2 (Int.ofNat 1) = x2 from Int.mul_one x2]
  rfl

private lemma nat_div_floor_ratio {n d : ℕ} :
    ((Nat.div n d : ℕ) : ℝ) ≤ (n : ℝ) / (d : ℝ) :=
  Nat.cast_div_le

private lemma nat_div_ceil_ratio {n d : ℕ} (hd : 0 < d) :
    (n : ℝ) / (d : ℝ) ≤ ((Nat.div (Nat.add n (Nat.sub d 1)) d : ℕ) : ℝ) := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [div_le_iff₀ hdR]
  exact_mod_cast (show n ≤ ((n + (d - 1)) / d) * d by
    have hdm := Nat.div_add_mod (n + (d - 1)) d
    have hlt := Nat.mod_lt (n + (d - 1)) hd
    rw [Nat.mul_comm] at hdm; omega)

theorem hdDeg3FastCore_sound {eS mP : Int} {hPN hSq h3 h4 : ℕ}
    (hhPN : 0 < hPN) (hhSq : hSq = Nat.mul hPN hPN)
    (hh3 : h3 = Nat.mul hSq hPN) (hh4 : h4 = Nat.mul hSq hSq)
    (hsep : hPN < (eS - mP).natAbs)
    (hbnd : (eS - mP).natAbs < S * 2 ^ 128) :
    Poly3Encl (fun x => Trace86.Hd ((eS : ℝ) / S - x)) ((mP : ℝ) / S) ((hPN : ℝ) / S)
      (hdDeg3FastCore eS mP hPN hSq h3 h4) := by
  subst hhSq hh3 hh4
  intro u hu
  set t0 : ℝ := ((eS - mP : Int) : ℝ) / S
  set h : ℝ := (hPN : ℝ) / S
  have hh0 : 0 < h := div_pos (by exact_mod_cast hhPN) Sr_pos
  have hsub_eq : (eS : ℝ) / S - ((mP : ℝ) / S + h * u) = t0 - h * u := by dsimp [t0, h]; push_cast; ring
  have hcore : ∀ (negT : Bool) (at0 : ℕ),
      at0 = (eS - mP).natAbs →
      t0 = (if negT then -((at0 : ℝ) / S) else (at0 : ℝ) / S) →
      |t0| = (at0 : ℝ) / S →
      let lg := logDiv at0 S
      let c0 := ivMulSignedNat1 at0 at0 negT (ivSub lg ivOne)
      let c1 := ivMulSignedNat1 hPN hPN true lg
      let d2 := Nat.mul 2 at0
      let c2Lo := Nat.div (Nat.mul hPN hPN) d2; let c2Hi := Nat.div (Nat.add (Nat.mul hPN hPN) (Nat.sub d2 1)) d2
      let c2 : Iv := match negT with | true => (Int.negOfNat c2Hi, Int.negOfNat c2Lo) | false => (Int.ofNat c2Lo, Int.ofNat c2Hi)
      let d6 := Nat.mul 6 (Nat.mul at0 at0)
      let c3 : Iv := (Int.ofNat (Nat.div (Nat.mul (Nat.mul hPN hPN) hPN) d6), Int.ofNat (Nat.div (Nat.add (Nat.mul (Nat.mul hPN hPN) hPN) (Nat.sub d6 1)) d6))
      let denom := Nat.sub at0 hPN
      let d12 := Nat.mul 12 (Nat.mul (Nat.mul denom denom) denom)
      let tail := Nat.div (Nat.add (Nat.mul (Nat.mul hPN hPN) (Nat.mul hPN hPN)) (Nat.sub d12 1)) d12
      ∃ a0 a1 a2 a3 : ℝ,
        InIv a0 (Int.sub c0.1 (Int.ofNat tail), Int.add c0.2 (Int.ofNat tail)) ∧
        InIv a1 c1 ∧ InIv a2 c2 ∧ InIv a3 c3 ∧
        Trace86.Hd ((eS : ℝ) / S - ((mP : ℝ) / S + h * u)) = a0 + a1 * u + a2 * u ^ 2 + a3 * u ^ 3 := by
    intro negT at0 hatEq htSign htAbs
    dsimp only
    have hatPos : 0 < at0 := by omega
    have hsepN : hPN < at0 := by omega
    have ht_gt : h < |t0| := by rw [htAbs]; exact div_lt_div_of_pos_right (by exact_mod_cast hsepN) Sr_pos
    have htay := Hd_deg3_taylor_bound hh0.le ht_gt hu
    set err : ℝ := Trace86.Hd (t0 - h * u) -
      (Trace86.Hd t0 - h * Real.log |t0| * u + h ^ 2 / (2 * t0) * u ^ 2 + h ^ 3 / (6 * t0 ^ 2) * u ^ 3)
    have hS128 : S ≤ 2 ^ 128 := by decide
    have hlg : InIv (Real.log |t0|) (logDiv at0 S) := by
      rw [htAbs]; exact InIv_logRat hatPos S_pos (by omega) (by nlinarith)
    have hc0 : InIv (Trace86.Hd t0) (ivMulSignedNat1 at0 at0 negT (ivSub (logDiv at0 S) ivOne)) := by
      have h1 := ivMulSignedNat1_spec (neg := negT) (InIv_sub hlg InIv_one) (by positivity : (0 : ℝ) ≤ (at0 : ℝ) / S) le_rfl le_rfl
      convert h1 using 1; unfold Trace86.Hd; rw [htSign, Real.log_abs]; ring
    have hc1 : InIv (-(h * Real.log |t0|)) (ivMulSignedNat1 hPN hPN true (logDiv at0 S)) := by
      have h1 := ivMulSignedNat1_spec (neg := true) hlg hh0.le le_rfl le_rfl
      convert h1 using 1; simp [h]
    have ht0_ne : t0 ≠ 0 := by intro h0; rw [h0, abs_zero] at ht_gt; linarith
    have hd2Pos : 0 < Nat.mul 2 at0 := by change 0 < 2 * at0; omega
    have h2eq : (S : ℝ) * (h ^ 2 / (2 * |t0|)) = ((Nat.mul hPN hPN : ℕ) : ℝ) / ((Nat.mul 2 at0 : ℕ) : ℝ) := by
      dsimp [h]; rw [htAbs]; change _ = ((hPN * hPN : ℕ) : ℝ) / ((2 * at0 : ℕ) : ℝ)
      push_cast; field_simp [Sr_pos.ne', (show (at0 : ℝ) ≠ 0 by exact_mod_cast hatPos.ne')]
    have hc2 : InIv (h ^ 2 / (2 * t0))
        (match negT with
         | true => (Int.negOfNat (Nat.div (Nat.add (Nat.mul hPN hPN) (Nat.sub (Nat.mul 2 at0) 1)) (Nat.mul 2 at0)),
                    Int.negOfNat (Nat.div (Nat.mul hPN hPN) (Nat.mul 2 at0)))
         | false => (Int.ofNat (Nat.div (Nat.mul hPN hPN) (Nat.mul 2 at0)),
                     Int.ofNat (Nat.div (Nat.add (Nat.mul hPN hPN) (Nat.sub (Nat.mul 2 at0) 1)) (Nat.mul 2 at0)))) := by
      have hlo2 : ((Nat.div (Nat.mul hPN hPN) (Nat.mul 2 at0) : ℕ) : ℝ) ≤ (S : ℝ) * (h ^ 2 / (2 * |t0|)) := by
        rw [h2eq]; exact nat_div_floor_ratio
      have hhi2 : (S : ℝ) * (h ^ 2 / (2 * |t0|)) ≤ ((Nat.div (Nat.add (Nat.mul hPN hPN) (Nat.sub (Nat.mul 2 at0) 1)) (Nat.mul 2 at0) : ℕ) : ℝ) := by
        rw [h2eq]; exact nat_div_ceil_ratio hd2Pos
      cases negT with
      | false =>
        have htpos : t0 = |t0| := by rw [htAbs]; simpa using htSign
        dsimp only [InIv]
        have hposEq : (S : ℝ) * (h ^ 2 / (2 * t0)) = (S : ℝ) * (h ^ 2 / (2 * |t0|)) := by
          conv_lhs => rw [htpos]
        rw [hposEq]; exact ⟨hlo2, hhi2⟩
      | true =>
        have htneg : t0 = -|t0| := by rw [htAbs]; simpa using htSign
        dsimp only [InIv]; rw [int_cast_negOfNat', int_cast_negOfNat']
        have hnegEq : (S : ℝ) * (h ^ 2 / (2 * t0)) = -((S : ℝ) * (h ^ 2 / (2 * |t0|))) := by
          conv_lhs => rw [htneg]
          rw [mul_neg, div_neg]; ring
        rw [hnegEq]; exact ⟨neg_le_neg hhi2, neg_le_neg hlo2⟩
    have hd6Pos : 0 < Nat.mul 6 (Nat.mul at0 at0) := by change 0 < 6 * (at0 * at0); nlinarith
    have h3eq : (S : ℝ) * (h ^ 3 / (6 * t0 ^ 2)) = ((Nat.mul (Nat.mul hPN hPN) hPN : ℕ) : ℝ) / ((Nat.mul 6 (Nat.mul at0 at0) : ℕ) : ℝ) := by
      dsimp [h]; rw [← sq_abs t0, htAbs]
      change _ = ((hPN * hPN * hPN : ℕ) : ℝ) / ((6 * (at0 * at0) : ℕ) : ℝ)
      push_cast; field_simp [Sr_pos.ne', (show (at0 : ℝ) ≠ 0 by exact_mod_cast hatPos.ne')]
    have hc3 : InIv (h ^ 3 / (6 * t0 ^ 2))
        (Int.ofNat (Nat.div (Nat.mul (Nat.mul hPN hPN) hPN) (Nat.mul 6 (Nat.mul at0 at0))),
         Int.ofNat (Nat.div (Nat.add (Nat.mul (Nat.mul hPN hPN) hPN) (Nat.sub (Nat.mul 6 (Nat.mul at0 at0)) 1)) (Nat.mul 6 (Nat.mul at0 at0)))) := by
      dsimp only [InIv]; rw [h3eq]; exact ⟨nat_div_floor_ratio, nat_div_ceil_ratio hd6Pos⟩
    have hdenPos : 0 < Nat.sub at0 hPN := by change 0 < at0 - hPN; omega
    have hd12Pos : 0 < Nat.mul 12 (Nat.mul (Nat.mul (Nat.sub at0 hPN) (Nat.sub at0 hPN)) (Nat.sub at0 hPN)) :=
      Nat.mul_pos (by decide) (Nat.mul_pos (Nat.mul_pos hdenPos hdenPos) hdenPos)
    have h4eq : (S : ℝ) * (h ^ 4 / (12 * (|t0| - h) ^ 3)) =
        ((Nat.mul (Nat.mul hPN hPN) (Nat.mul hPN hPN) : ℕ) : ℝ) / ((Nat.mul 12 (Nat.mul (Nat.mul (Nat.sub at0 hPN) (Nat.sub at0 hPN)) (Nat.sub at0 hPN)) : ℕ) : ℝ) := by
      have hsubCast : ((Nat.sub at0 hPN : ℕ) : ℝ) = (at0 : ℝ) - (hPN : ℝ) := by
        change ((at0 - hPN : ℕ) : ℝ) = _; rw [Nat.cast_sub hsepN.le]
      have hne : (at0 : ℝ) - (hPN : ℝ) ≠ 0 := by rw [← hsubCast]; exact_mod_cast hdenPos.ne'
      dsimp [h]; rw [htAbs, ← sub_div]
      change _ = ((hPN * hPN * (hPN * hPN) : ℕ) : ℝ) / ((12 * (Nat.sub at0 hPN * Nat.sub at0 hPN * Nat.sub at0 hPN) : ℕ) : ℝ)
      push_cast; rw [hsubCast]; field_simp [Sr_pos.ne', hne]
    have htail : (S : ℝ) * (h ^ 4 / (12 * (|t0| - h) ^ 3)) ≤
        ((Nat.div (Nat.add (Nat.mul (Nat.mul hPN hPN) (Nat.mul hPN hPN)) (Nat.sub (Nat.mul 12 (Nat.mul (Nat.mul (Nat.sub at0 hPN) (Nat.sub at0 hPN)) (Nat.sub at0 hPN))) 1)) (Nat.mul 12 (Nat.mul (Nat.mul (Nat.sub at0 hPN) (Nat.sub at0 hPN)) (Nat.sub at0 hPN))) : ℕ) : ℝ) := by
      rw [h4eq]; exact nat_div_ceil_ratio hd12Pos
    have herrS := (mul_le_mul_of_nonneg_left htay Sr_pos.le).trans htail
    rw [← abs_of_pos Sr_pos, ← abs_mul] at herrS
    have habs := abs_le.mp herrS
    refine ⟨Trace86.Hd t0 + err, -(h * Real.log |t0|), h ^ 2 / (2 * t0), h ^ 3 / (6 * t0 ^ 2),
            ?_, hc1, (by cases negT <;> exact hc2), hc3, ?_⟩
    · rcases hc0 with ⟨hc0a, hc0b⟩
      have hia : ∀ x y : ℤ, Int.add x y = x + y := fun _ _ => rfl
      have his : ∀ x y : ℤ, Int.sub x y = x - y := fun _ _ => rfl
      dsimp only [InIv]; rw [mul_add]
      simp only [hia, his, Int.ofNat_eq_natCast]; push_cast
      exact ⟨by linarith, by linarith⟩
    · rw [hsub_eq]; dsimp [err]; ring
  obtain ⟨hatEq, htSign, htAbs⟩ := int_abs_sign' (eS - mP)
  delta hdDeg3FastCore; dsimp only
  cases hsub : Int.sub eS mP with
  | ofNat v =>
    have hsub' : eS - mP = (v : ℤ) := hsub
    rw [hsub'] at htSign htAbs; dsimp only at htSign htAbs ⊢
    exact hcore false v (by rw [hsub']; exact (Int.natAbs_natCast v).symm) (by simp [t0, hsub']) (by simpa [t0, hsub'] using htAbs)
  | negSucc v =>
    have hsub' : eS - mP = Int.negSucc v := hsub
    rw [hsub'] at htSign htAbs; dsimp only at htSign htAbs ⊢
    exact hcore true (Nat.add v 1) (by rw [hsub']; rfl) (by simpa [t0, hsub'] using htSign) (by simpa [t0, hsub'] using htAbs)

theorem hdDeg3Fast_sound {eS mP hP : Int}
    (hh : 0 < hP) (hsep : hP.natAbs < (eS - mP).natAbs)
    (hbnd : (eS - mP).natAbs < S * 2 ^ 128) :
    Poly3Encl (fun x => Trace86.Hd ((eS : ℝ) / S - x)) ((mP : ℝ) / S) ((hP : ℝ) / S)
      (hdDeg3Fast eS mP hP) := by
  cases hP with
  | negSucc _ => omega
  | ofNat hPN =>
    exact hdDeg3FastCore_sound (Int.ofNat_lt.mp hh) rfl rfl rfl hsep hbnd

theorem hkDeg3FastCore_sound {eS mP : Int} {hPN hSq h3 h4 h2Lo h2Hi : ℕ}
    (hhPN : 0 < hPN) (hhHalf : 2 * hPN ≤ S)
    (hhSq : hSq = Nat.mul hPN hPN) (hh3 : h3 = Nat.mul hSq hPN) (hh4 : h4 = Nat.mul hSq hSq)
    (hh2Lo : h2Lo = Nat.div hSq S) (hh2Hi : h2Hi = Nat.div (Nat.add hSq Sm1) S)
    (hbnd : (eS - mP).natAbs < S * 2 ^ 128) :
    Poly3Encl (fun x => Trace86.Hk ((eS : ℝ) / S - x)) ((mP : ℝ) / S) ((hPN : ℝ) / S)
      (hkDeg3FastCore eS mP hPN h3 h4 h2Lo h2Hi) := by
  subst hhSq hh3 hh4 hh2Lo hh2Hi
  intro u hu
  set t0 : ℝ := ((eS - mP : Int) : ℝ) / S
  set h : ℝ := (hPN : ℝ) / S
  have hh0 : 0 < h := div_pos (by exact_mod_cast hhPN) Sr_pos
  have hsub_eq : (eS : ℝ) / S - ((mP : ℝ) / S + h * u) = t0 - h * u := by dsimp [t0, h]; push_cast; ring
  have hcore : ∀ (negT : Bool) (at0 : ℕ),
      at0 = (eS - mP).natAbs →
      t0 = (if negT then -((at0 : ℝ) / S) else (at0 : ℝ) / S) →
      |t0| = (at0 : ℝ) / S →
      let p := match Nat.ble (Nat.add (Nat.mul 23 hPN) 1) (Nat.mul 20 at0) with
        | true =>
          let lg := logDiv at0 S
          let hlg := ivHalfNat lg
          let atSq := Nat.mul at0 at0
          let t2Lo := Nat.div atSq S; let t2Hi := Nat.div (Nat.add atSq Sm1) S
          let c0 := ivMulSignedNat1 t2Lo t2Hi false (ivSub hlg c34Iv)
          let ht := Nat.div (Nat.mul hPN at0) S; let htH := Nat.div (Nat.add (Nat.mul hPN at0) Sm1) S
          let c1 := ivMulSignedNat1 ht htH (!negT) (ivSub lg ivOne)
          let c2 := ivMulSignedNat1 (Nat.div (Nat.mul hPN hPN) S) (Nat.div (Nat.add (Nat.mul hPN hPN) Sm1) S) false hlg
          let d6 := Nat.mul 6 (Nat.mul S at0)
          let c3Lo := Nat.div (Nat.mul (Nat.mul hPN hPN) hPN) d6
          let c3Hi := Nat.div (Nat.add (Nat.mul (Nat.mul hPN hPN) hPN) (Nat.sub d6 1)) d6
          let c3 : Iv := match negT with | true => (Int.ofNat c3Lo, Int.ofNat c3Hi) | false => (Int.negOfNat c3Hi, Int.negOfNat c3Lo)
          let denom := Nat.sub at0 hPN
          let d24 := Nat.mul 24 (Nat.mul S (Nat.mul denom denom))
          let tail := Nat.div (Nat.add (Nat.mul (Nat.mul hPN hPN) (Nat.mul hPN hPN)) (Nat.sub d24 1)) d24
          ((Int.sub c0.1 (Int.ofNat tail), Int.add c0.2 (Int.ofNat tail)), c1, c2, c3)
        | false =>
          let rMax := Nat.add at0 hPN
          let rMin := Nat.sub at0 hPN
          let loIv := match Nat.beq rMax 0 with
            | true => ivZero
            | false =>
              let rSq := Nat.mul rMax rMax
              ivMulSignedNat1 (Nat.div rSq S) (Nat.div (Nat.add rSq Sm1) S) false (ivSub (ivHalfNat (logDiv rMax S)) c34Iv)
          let hiIv := match Nat.beq rMin 0 with
            | true => ivZero
            | false =>
              let rSq := Nat.mul rMin rMin
              ivMulSignedNat1 (Nat.div rSq S) (Nat.div (Nat.add rSq Sm1) S) false (ivSub (ivHalfNat (logDiv rMin S)) c34Iv)
          ((loIv.1, hiIv.2), ivZero, ivZero, ivZero)
      ∃ a0 a1 a2 a3 : ℝ,
        InIv a0 p.1 ∧ InIv a1 p.2.1 ∧ InIv a2 p.2.2.1 ∧ InIv a3 p.2.2.2 ∧
        Trace86.Hk ((eS : ℝ) / S - ((mP : ℝ) / S + h * u)) = a0 + a1 * u + a2 * u ^ 2 + a3 * u ^ 3 := by
    intro negT at0 hatEq htSign htAbs
    have hS128 : S ≤ 2 ^ 128 := by decide
    cases hfar : Nat.ble (Nat.add (Nat.mul 23 hPN) 1) (Nat.mul 20 at0) with
    | true =>
      dsimp only
      have hfarN : 23 * hPN + 1 ≤ 20 * at0 := Nat.ble_eq.mp hfar
      have hatPos : 0 < at0 := by omega
      have hsepN : hPN < at0 := by omega
      have ht_gt : h < |t0| := by rw [htAbs]; exact div_lt_div_of_pos_right (by exact_mod_cast hsepN) Sr_pos
      have ht0_ne : t0 ≠ 0 := by intro h0; rw [h0, abs_zero] at ht_gt; linarith
      have htay := Hk_deg3_taylor_bound hh0.le ht_gt hu
      set err : ℝ := Trace86.Hk (t0 - h * u) -
        (Trace86.Hk t0 - h * Trace86.Hd t0 * u + h ^ 2 / 2 * Real.log |t0| * u ^ 2 - h ^ 3 / (6 * t0) * u ^ 3)
      have hlg : InIv (Real.log |t0|) (logDiv at0 S) := by
        rw [htAbs]; exact InIv_logRat hatPos S_pos (by omega) (by nlinarith)
      have hhlg : InIv (Real.log |t0| * (1 : ℕ) / (2 : ℕ)) (ivHalfNat (logDiv at0 S)) := by
        rw [ivHalfNat_eq]; exact InIv_scalePos (num := 1) (den := 2) (by decide) hlg
      have ha0 : (0 : ℝ) ≤ (at0 : ℝ) / S := by positivity
      have ht2L : ((Nat.div (Nat.mul at0 at0) S : ℕ) : ℝ) / S ≤ |t0| ^ 2 := by rw [htAbs, sq]; exact nat_pow_mul_lo le_rfl le_rfl
      have ht2H : |t0| ^ 2 ≤ ((Nat.div (Nat.add (Nat.mul at0 at0) Sm1) S : ℕ) : ℝ) / S := by rw [htAbs, sq]; exact nat_pow_mul_hi ha0 ha0 le_rfl le_rfl
      have hc0 : InIv (Trace86.Hk t0) (ivMulSignedNat1 (Nat.div (Nat.mul at0 at0) S) (Nat.div (Nat.add (Nat.mul at0 at0) Sm1) S) false (ivSub (ivHalfNat (logDiv at0 S)) c34Iv)) := by
        have h1 := ivMulSignedNat1_spec (neg := false) (InIv_sub hhlg InIv_c34) (sq_nonneg _) ht2L ht2H
        convert h1 using 1; unfold Trace86.Hk; rw [sq_abs, Real.log_abs]; simp; ring
      have hhtL : ((Nat.div (Nat.mul hPN at0) S : ℕ) : ℝ) / S ≤ h * |t0| := by rw [htAbs]; exact nat_pow_mul_lo le_rfl le_rfl
      have hhtH : h * |t0| ≤ ((Nat.div (Nat.add (Nat.mul hPN at0) Sm1) S : ℕ) : ℝ) / S := by rw [htAbs]; exact nat_pow_mul_hi hh0.le ha0 le_rfl le_rfl
      have hc1 : InIv (-(h * Trace86.Hd t0)) (ivMulSignedNat1 (Nat.div (Nat.mul hPN at0) S) (Nat.div (Nat.add (Nat.mul hPN at0) Sm1) S) (!negT) (ivSub (logDiv at0 S) ivOne)) := by
        have h1 := ivMulSignedNat1_spec (neg := !negT) (InIv_sub hlg InIv_one) (mul_nonneg hh0.le (abs_nonneg _)) hhtL hhtH
        convert h1 using 1; unfold Trace86.Hd; rw [htAbs, htSign]; cases negT <;> simp [Real.log_neg_eq_log] <;> ring
      have hh2L : ((Nat.div (Nat.mul hPN hPN) S : ℕ) : ℝ) / S ≤ h ^ 2 := by rw [sq]; exact nat_pow_mul_lo le_rfl le_rfl
      have hh2H : h ^ 2 ≤ ((Nat.div (Nat.add (Nat.mul hPN hPN) Sm1) S : ℕ) : ℝ) / S := by rw [sq]; exact nat_pow_mul_hi hh0.le hh0.le le_rfl le_rfl
      have hc2 : InIv (h ^ 2 / 2 * Real.log |t0|) (ivMulSignedNat1 (Nat.div (Nat.mul hPN hPN) S) (Nat.div (Nat.add (Nat.mul hPN hPN) Sm1) S) false (ivHalfNat (logDiv at0 S))) := by
        have h1 := ivMulSignedNat1_spec (neg := false) hhlg (sq_nonneg _) hh2L hh2H
        convert h1 using 1; simp; ring
      have hd6Pos : 0 < Nat.mul 6 (Nat.mul S at0) := by change 0 < 6 * (S * at0); have := S_pos; positivity
      have h3eq : (S : ℝ) * (h ^ 3 / (6 * |t0|)) = ((Nat.mul (Nat.mul hPN hPN) hPN : ℕ) : ℝ) / ((Nat.mul 6 (Nat.mul S at0) : ℕ) : ℝ) := by
        dsimp [h]; rw [htAbs]
        change _ = ((hPN * hPN * hPN : ℕ) : ℝ) / ((6 * (S * at0) : ℕ) : ℝ)
        push_cast; field_simp [Sr_pos.ne', (show (at0 : ℝ) ≠ 0 by exact_mod_cast hatPos.ne')]
      have hc3 : InIv (-(h ^ 3 / (6 * t0)))
          (match negT with
           | true => (Int.ofNat (Nat.div (Nat.mul (Nat.mul hPN hPN) hPN) (Nat.mul 6 (Nat.mul S at0))),
                      Int.ofNat (Nat.div (Nat.add (Nat.mul (Nat.mul hPN hPN) hPN) (Nat.sub (Nat.mul 6 (Nat.mul S at0)) 1)) (Nat.mul 6 (Nat.mul S at0))))
           | false => (Int.negOfNat (Nat.div (Nat.add (Nat.mul (Nat.mul hPN hPN) hPN) (Nat.sub (Nat.mul 6 (Nat.mul S at0)) 1)) (Nat.mul 6 (Nat.mul S at0))),
                       Int.negOfNat (Nat.div (Nat.mul (Nat.mul hPN hPN) hPN) (Nat.mul 6 (Nat.mul S at0))))) := by
        have hlo6 : ((Nat.div (Nat.mul (Nat.mul hPN hPN) hPN) (Nat.mul 6 (Nat.mul S at0)) : ℕ) : ℝ) ≤ (S : ℝ) * (h ^ 3 / (6 * |t0|)) := by
          rw [h3eq]; exact nat_div_floor_ratio
        have hhi6 : (S : ℝ) * (h ^ 3 / (6 * |t0|)) ≤ ((Nat.div (Nat.add (Nat.mul (Nat.mul hPN hPN) hPN) (Nat.sub (Nat.mul 6 (Nat.mul S at0)) 1)) (Nat.mul 6 (Nat.mul S at0)) : ℕ) : ℝ) := by
          rw [h3eq]; exact nat_div_ceil_ratio hd6Pos
        cases negT with
        | true =>
          have htneg : t0 = -|t0| := by rw [htAbs]; simpa using htSign
          have heq3 : -(h ^ 3 / (6 * t0)) = h ^ 3 / (6 * |t0|) := by
            conv_lhs => rw [htneg]
            rw [mul_neg, div_neg]; ring
          dsimp only [InIv]; rw [heq3]; exact ⟨hlo6, hhi6⟩
        | false =>
          have htpos : t0 = |t0| := by rw [htAbs]; simpa using htSign
          have heq3 : (S : ℝ) * (-(h ^ 3 / (6 * t0))) = -((S : ℝ) * (h ^ 3 / (6 * |t0|))) := by
            conv_lhs => rw [htpos]
            ring
          dsimp only [InIv]; rw [int_cast_negOfNat', int_cast_negOfNat', heq3]
          exact ⟨neg_le_neg hhi6, neg_le_neg hlo6⟩
      have hdenPos : 0 < Nat.sub at0 hPN := by change 0 < at0 - hPN; omega
      have hd24Pos : 0 < Nat.mul 24 (Nat.mul S (Nat.mul (Nat.sub at0 hPN) (Nat.sub at0 hPN))) :=
        Nat.mul_pos (by decide) (Nat.mul_pos S_pos (Nat.mul_pos hdenPos hdenPos))
      have h4eq : (S : ℝ) * (h ^ 4 / (24 * (|t0| - h) ^ 2)) =
          ((Nat.mul (Nat.mul hPN hPN) (Nat.mul hPN hPN) : ℕ) : ℝ) / ((Nat.mul 24 (Nat.mul S (Nat.mul (Nat.sub at0 hPN) (Nat.sub at0 hPN))) : ℕ) : ℝ) := by
        have hsubCast : ((Nat.sub at0 hPN : ℕ) : ℝ) = (at0 : ℝ) - (hPN : ℝ) := by
          change ((at0 - hPN : ℕ) : ℝ) = _; rw [Nat.cast_sub hsepN.le]
        have hne : (at0 : ℝ) - (hPN : ℝ) ≠ 0 := by rw [← hsubCast]; exact_mod_cast hdenPos.ne'
        dsimp [h]; rw [htAbs, ← sub_div]
        change _ = ((hPN * hPN * (hPN * hPN) : ℕ) : ℝ) / ((24 * (S * (Nat.sub at0 hPN * Nat.sub at0 hPN)) : ℕ) : ℝ)
        push_cast; rw [hsubCast]; field_simp [Sr_pos.ne', hne]
      have htail : (S : ℝ) * (h ^ 4 / (24 * (|t0| - h) ^ 2)) ≤
          ((Nat.div (Nat.add (Nat.mul (Nat.mul hPN hPN) (Nat.mul hPN hPN)) (Nat.sub (Nat.mul 24 (Nat.mul S (Nat.mul (Nat.sub at0 hPN) (Nat.sub at0 hPN)))) 1)) (Nat.mul 24 (Nat.mul S (Nat.mul (Nat.sub at0 hPN) (Nat.sub at0 hPN)))) : ℕ) : ℝ) := by
        rw [h4eq]; exact nat_div_ceil_ratio hd24Pos
      have herrS := (mul_le_mul_of_nonneg_left htay Sr_pos.le).trans htail
      rw [← abs_of_pos Sr_pos, ← abs_mul] at herrS
      have habs := abs_le.mp herrS
      refine ⟨Trace86.Hk t0 + err, -(h * Trace86.Hd t0), h ^ 2 / 2 * Real.log |t0|, -(h ^ 3 / (6 * t0)),
              ?_, hc1, hc2, (by cases negT <;> exact hc3), ?_⟩
      · rcases hc0 with ⟨hc0a, hc0b⟩
        have hia : ∀ x y : ℤ, Int.add x y = x + y := fun _ _ => rfl
        have his : ∀ x y : ℤ, Int.sub x y = x - y := fun _ _ => rfl
        dsimp only [InIv]; rw [mul_add]
        simp only [hia, his, Int.ofNat_eq_natCast]; push_cast
        exact ⟨by linarith, by linarith⟩
      · rw [hsub_eq]; dsimp [err]; ring
    | false =>
      dsimp only
      have hnearN : 20 * at0 ≤ 23 * hPN := by
        by_contra hc; have h1 : (23 * hPN + 1).ble (20 * at0) = true := Nat.ble_eq.mpr (by omega)
        change (23 * hPN + 1).ble (20 * at0) = false at hfar; rw [hfar] at h1; cases h1
      have h2hS : 2 * hPN ≤ S := hhHalf
      set rMax := Nat.add at0 hPN
      set rMin := Nat.sub at0 hPN
      have hrMin0 : 0 ≤ (rMin : ℝ) / S := by positivity
      have hrMax2 : (rMax : ℝ) / S ≤ 2 := by
        rw [div_le_iff₀ Sr_pos]
        have : rMax ≤ 2 * S := by change at0 + hPN ≤ 2 * S; omega
        exact_mod_cast this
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
      have hHkNat : ∀ r : ℕ, r ≤ 2 * S →
          InIv (Trace86.Hk ((r : ℝ) / S))
            (match Nat.beq r 0 with
             | true => ivZero
             | false =>
               let rSq := Nat.mul r r
               ivMulSignedNat1 (Nat.div rSq S) (Nat.div (Nat.add rSq Sm1) S) false (ivSub (ivHalfNat (logDiv r S)) c34Iv)) := by
        intro r hr2S
        cases hrz : Nat.beq r 0 with
        | true =>
          have hr0 : r = 0 := by simpa [Nat.beq_eq] using hrz
          subst hr0
          simp only [Nat.cast_zero, zero_div, Trace86.Hk, zero_pow (by decide : 2 ≠ 0), zero_mul, mul_zero, sub_self]
          exact InIv_zero
        | false =>
          have hrPos : 0 < r := by cases r with | zero => simp at hrz | succ _ => exact Nat.succ_pos _
          have hlt1 : r < S * 2 ^ 128 := by
            have : 2 < 2 ^ 128 := by decide
            have := S_pos
            nlinarith
          have hlg : InIv (Real.log ((r : ℝ) / S)) (logDiv r S) :=
            InIv_logRat hrPos S_pos hlt1 (by have hS128 : S ≤ 2 ^ 128 := (by decide); nlinarith)
          have hr0 : (0 : ℝ) ≤ (r : ℝ) / S := by positivity
          have hr2L : ((Nat.div (Nat.mul r r) S : ℕ) : ℝ) / S ≤ ((r : ℝ) / S) ^ 2 := by rw [sq]; exact nat_pow_mul_lo le_rfl le_rfl
          have hr2H : ((r : ℝ) / S) ^ 2 ≤ ((Nat.div (Nat.add (Nat.mul r r) Sm1) S : ℕ) : ℝ) / S := by rw [sq]; exact nat_pow_mul_hi hr0 hr0 le_rfl le_rfl
          have hhlg_r : InIv (Real.log ((r : ℝ) / S) * (1 : ℕ) / (2 : ℕ)) (ivHalfNat (logDiv r S)) := by
            rw [ivHalfNat_eq]; exact InIv_scalePos (num := 1) (den := 2) (by decide) hlg
          have h1 := ivMulSignedNat1_spec (neg := false) (InIv_sub hhlg_r InIv_c34) (sq_nonneg _) hr2L hr2H
          convert h1 using 1; unfold Trace86.Hk; simp; ring
      have hloIv := hHkNat rMax (by change at0 + hPN ≤ 2 * S; omega)
      have hhiIv := hHkNat rMin (by change at0 - hPN ≤ 2 * S; omega)
      refine ⟨Trace86.Hk (t0 - h * u), 0, 0, 0, ?_, InIv_zero, InIv_zero, InIv_zero, ?_⟩
      · exact ⟨hloIv.1.trans (mul_le_mul_of_nonneg_left hmon.1 Sr_pos.le),
               (mul_le_mul_of_nonneg_left hmon.2 Sr_pos.le).trans hhiIv.2⟩
      · rw [hsub_eq]; ring
  obtain ⟨hatEq, htSign, htAbs⟩ := int_abs_sign' (eS - mP)
  delta hkDeg3FastCore; dsimp only
  cases hsub : Int.sub eS mP with
  | ofNat v =>
    have hsub' : eS - mP = (v : ℤ) := hsub
    rw [hsub'] at htSign htAbs; dsimp only at htSign htAbs ⊢
    exact hcore false v (by rw [hsub']; exact (Int.natAbs_natCast v).symm) (by simp [t0, hsub']) (by simpa [t0, hsub'] using htAbs)
  | negSucc v =>
    have hsub' : eS - mP = Int.negSucc v := hsub
    rw [hsub'] at htSign htAbs; dsimp only at htSign htAbs ⊢
    exact hcore true (Nat.add v 1) (by rw [hsub']; rfl) (by simpa [t0, hsub'] using htSign) (by simpa [t0, hsub'] using htAbs)

theorem hkDeg3Fast_sound {eS mP hP : Int}
    (hh : 0 < hP) (hhHalf : 2 * hP ≤ SI)
    (hbnd : (eS - mP).natAbs < S * 2 ^ 128) :
    Poly3Encl (fun x => Trace86.Hk ((eS : ℝ) / S - x)) ((mP : ℝ) / S) ((hP : ℝ) / S)
      (hkDeg3Fast eS mP hP) := by
  cases hP with
  | negSucc _ => omega
  | ofNat hPN =>
    have hSI : SI = (S : Int) := rfl
    have h2h : 2 * hPN ≤ S := by
      have hZ : ((2 * hPN : ℕ) : Int) ≤ (S : Int) := by push_cast; exact hhHalf
      exact_mod_cast hZ
    exact hkDeg3FastCore_sound (Int.ofNat_lt.mp hh) h2h rfl rfl rfl rfl rfl hbnd

end Trace86.Fmm

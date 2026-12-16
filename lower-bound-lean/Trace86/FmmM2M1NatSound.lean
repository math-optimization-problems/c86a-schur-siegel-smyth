module

public import Trace86.FmmM2M1Nat
public import Trace86.FmmEnergyStep3Sound2
import Trace86.FmmPoly1IntSound2

@[expose] public section

open Real AuxCore

namespace Trace86.Fmm

private def wM14 : List Nat :=
  [87178291200, 87178291200, 43589145600, 14529715200, 3632428800, 726485760,
   121080960, 17297280, 2162160, 240240, 24024, 2184, 182, 14, 1]

private def dM14 : List Nat :=
  [9634213593615369365975678310686264293263346237440000,
   9634213593615369365975678310686264293263346237440000,
   4817106796807684682987839155343132146631673118720000,
   1605702265602561560995946385114377382210557706240000,
   401425566400640390248986596278594345552639426560000,
   80285113280128078049797319255718869110527885312000,
   13380852213354679674966219875953144851754647552000,
   1911550316193525667852317125136163550250663936000,
   238943789524190708481539640642020443781332992000,
   26549309947132300942393293404668938197925888000,
   2654930994713230094239329340466893819792588800,
   241357363155748190385393576406081256344780800,
   20113113596312349198782798033840104695398400,
   1547162584331719169137138310295392668876800,
   110511613166551369224081307878242333491200]

private theorem m2m1_consts_ok :
    0 < B_E14 ∧ 15 * ((2 * M_E14) * (2 * M_E14)) < B_E14 ∧ M2_E14 = M_E14 * M_E14 ∧
    (List.range 15).all (fun k =>
      let dk := dM14.getD k 0
      decide (0 < dk) &&
      (List.range (k + 1)).all (fun r =>
        wM14.getD r 0 * wM14.getD (k - r) 0 * S == Nat.choose k r * dk)) = true := by
  decide +kernel

private def mrVal (mr : Bool × Nat × Nat) : Int :=
  if mr.1 then -(mr.2.1 : Int) else (mr.2.1 : Int)

private lemma ivMidRad_spec {x : ℝ} {iv : Iv} (h : InIv x iv) :
    |(S : ℝ) * x - (mrVal (ivMidRad iv) : ℝ)| ≤ ((ivMidRad iv).2.2 : ℝ) ∧
    (S : ℝ) * |x| ≤ (((ivMidRad iv).2.1 + (ivMidRad iv).2.2 : ℕ) : ℝ) := by
  have hbound : |(S : ℝ) * x - (mrVal (ivMidRad iv) : ℝ)| ≤ ((ivMidRad iv).2.2 : ℝ) := by
    rcases iv with ⟨lo, hi⟩; rcases h with ⟨h1, h2⟩
    cases lo with
    | ofNat a =>
      cases hi with
      | ofNat b =>
        simp only [Int.ofNat_eq_natCast, Int.cast_natCast] at h1 h2
        have hab : a ≤ b := by exact_mod_cast (h1.trans h2)
        unfold ivMidRad mrVal; dsimp only; simp only [Bool.false_eq_true, ↓reduceIte]
        change |(S : ℝ) * x - ((a + (b - a) / 2 : ℕ) : ℝ)| ≤ (((b - a + 1) / 2 : ℕ) : ℝ)
        have hsum : (b - a) / 2 + (b - a + 1) / 2 = b - a := by omega
        have hle : (b - a) / 2 ≤ (b - a + 1) / 2 := by omega
        have hsumR : (((b - a) / 2 : ℕ) : ℝ) + (((b - a + 1) / 2 : ℕ) : ℝ) = (b : ℝ) - (a : ℝ) := by
          have : (((b - a) / 2 + (b - a + 1) / 2 : ℕ) : ℝ) = ((b - a : ℕ) : ℝ) := by exact_mod_cast hsum
          rw [Nat.cast_add, Nat.cast_sub hab] at this; exact this
        have hleR : (((b - a) / 2 : ℕ) : ℝ) ≤ (((b - a + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hle
        push_cast; exact abs_le.mpr ⟨by linarith, by linarith⟩
      | negSucc b =>
        simp only [Int.ofNat_eq_natCast, Int.cast_natCast, Int.cast_negSucc, Nat.cast_add, Nat.cast_one] at h1 h2
        linarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) b]
    | negSucc a =>
      cases hi with
      | negSucc b =>
        simp only [Int.cast_negSucc, Nat.cast_add, Nat.cast_one] at h1 h2
        have hba : b ≤ a := by exact_mod_cast (show (b : ℝ) ≤ (a : ℝ) by linarith)
        unfold ivMidRad mrVal; dsimp only; simp only [↓reduceIte, Int.cast_neg, Int.cast_natCast]
        change |(S : ℝ) * x - -(((b + 1) + (a - b) / 2 : ℕ) : ℝ)| ≤ (((a - b + 1) / 2 : ℕ) : ℝ)
        have hsum : (a - b) / 2 + (a - b + 1) / 2 = a - b := by omega
        have hle : (a - b) / 2 ≤ (a - b + 1) / 2 := by omega
        have hsumR : (((a - b) / 2 : ℕ) : ℝ) + (((a - b + 1) / 2 : ℕ) : ℝ) = (a : ℝ) - (b : ℝ) := by
          have : (((a - b) / 2 + (a - b + 1) / 2 : ℕ) : ℝ) = ((a - b : ℕ) : ℝ) := by exact_mod_cast hsum
          rw [Nat.cast_add, Nat.cast_sub hba] at this; exact this
        have hleR : (((a - b) / 2 : ℕ) : ℝ) ≤ (((a - b + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hle
        push_cast; exact abs_le.mpr ⟨by linarith, by linarith⟩
      | ofNat b =>
        simp only [Int.cast_negSucc, Int.ofNat_eq_natCast, Int.cast_natCast, Nat.cast_add, Nat.cast_one] at h1 h2
        unfold ivMidRad mrVal; dsimp only
        set w := (a + 1) + b
        have hsum : w / 2 + (w + 1) / 2 = w := by omega
        have hle : w / 2 ≤ (w + 1) / 2 := by omega
        have hsumR : ((w / 2 : ℕ) : ℝ) + (((w + 1) / 2 : ℕ) : ℝ) = ((a : ℝ) + 1) + (b : ℝ) := by
          have : ((w / 2 + (w + 1) / 2 : ℕ) : ℝ) = (w : ℝ) := by exact_mod_cast hsum
          dsimp [w] at this; push_cast at this; linarith
        have hleR : ((w / 2 : ℕ) : ℝ) ≤ (((w + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hle
        by_cases hcmp : Nat.ble (Nat.add a 1) (Nat.div (Nat.add (Nat.add a 1) b) 2) = true
        · simp only [hcmp, Bool.false_eq_true, ↓reduceIte, Int.cast_natCast]
          have ha1 : a + 1 ≤ w / 2 := Nat.ble_eq.mp hcmp
          change |(S : ℝ) * x - ((w / 2 - (a + 1) : ℕ) : ℝ)| ≤ (((w + 1) / 2 : ℕ) : ℝ)
          rw [Nat.cast_sub ha1]; push_cast
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        · have hf : Nat.ble (Nat.add a 1) (Nat.div (Nat.add (Nat.add a 1) b) 2) = false := Bool.eq_false_iff.mpr hcmp
          simp only [hf, ↓reduceIte, Int.cast_neg, Int.cast_natCast]
          have ha1 : w / 2 < a + 1 := by
            by_contra hc
            have h1 : (Nat.add a 1).ble (Nat.div (Nat.add (Nat.add a 1) b) 2) = true :=
              Nat.ble_eq.mpr (by change a + 1 ≤ (a + 1 + b) / 2; dsimp [w] at hc; omega)
            rw [hf] at h1; cases h1
          change |(S : ℝ) * x - -(((a + 1) - w / 2 : ℕ) : ℝ)| ≤ (((w + 1) / 2 : ℕ) : ℝ)
          rw [Nat.cast_sub ha1.le]; push_cast
          exact abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨hbound, ?_⟩
  have h1 := abs_sub_abs_le_abs_sub ((S : ℝ) * x) (mrVal (ivMidRad iv) : ℝ)
  have h2 : |(mrVal (ivMidRad iv) : ℝ)| = ((ivMidRad iv).2.1 : ℝ) := by
    unfold mrVal; cases (ivMidRad iv).1 <;> simp
  rw [abs_mul, abs_of_pos Sr_pos, h2] at h1
  push_cast; linarith

private lemma biasPurePowM2M_spec {w a : Nat} {neg : Bool}
    (h0 : (biasPurePowM2M w a neg).1 = 0) :
    ((biasPurePowM2M w a neg).2 : Int) = (w : Int) * (if neg then -(a : Int) else (a : Int)) + (M_E14 : Int) ∧
    (biasPurePowM2M w a neg).2 ≤ 2 * M_E14 := by
  unfold biasPurePowM2M at h0 ⊢
  cases neg with
  | false =>
    dsimp only at h0 ⊢; simp only [Bool.false_eq_true, ↓reduceIte]
    have hle : w * a ≤ M_E14 := by change w * a - M_E14 = 0 at h0; omega
    exact ⟨by change ((M_E14 + w * a : ℕ) : Int) = _; push_cast; ring, by change M_E14 + w * a ≤ 2 * M_E14; omega⟩
  | true =>
    dsimp only at h0 ⊢; simp only [↓reduceIte]
    have hle : w * a ≤ M_E14 := by change w * a - M_E14 = 0 at h0; omega
    have hsub : ((M_E14 - w * a : ℕ) : Int) = (M_E14 : Int) - ((w * a : ℕ) : Int) := by omega
    refine ⟨?_, by change M_E14 - w * a ≤ 2 * M_E14; omega⟩
    change ((M_E14 - w * a : ℕ) : Int) = _; rw [hsub]; push_cast; ring

private lemma biasMid0M2M_spec {w : Nat} {mr : Bool × Nat × Nat}
    (h0 : (biasMid0M2M w mr).1 = 0) :
    ((biasMid0M2M w mr).2 : Int) = (w : Int) * mrVal mr + (M_E14 : Int) ∧
    (biasMid0M2M w mr).2 ≤ 2 * M_E14 := by
  rcases mr with ⟨neg, m, r⟩
  unfold biasMid0M2M at h0 ⊢; unfold mrVal; dsimp only at h0 ⊢
  exact biasPurePowM2M_spec (w := w) (a := m) (neg := neg) h0

private def scaledMidVal (s : Nat) (mr : Bool × Nat × Nat) : Int :=
  if mr.1 then -((Nat.div (Nat.mul mr.2.1 s) S : ℕ) : Int) else ((Nat.div (Nat.mul mr.2.1 s) S : ℕ) : Int)

private lemma biasMidScaledM2M_spec {w s : Nat} {mr : Bool × Nat × Nat}
    (h0 : (biasMidScaledM2M w s mr).1 = 0) :
    ((biasMidScaledM2M w s mr).2 : Int) = (w : Int) * scaledMidVal s mr + (M_E14 : Int) ∧
    (biasMidScaledM2M w s mr).2 ≤ 2 * M_E14 := by
  rcases mr with ⟨neg, m, r⟩
  unfold biasMidScaledM2M at h0 ⊢; unfold scaledMidVal; dsimp only at h0 ⊢
  exact biasPurePowM2M_spec (w := w) (a := Nat.div (Nat.mul m s) S) (neg := neg) h0

private lemma m2m1Step_spec {M2k Dk w sA sB err : Nat} {val : ℝ}
    (hDk : 0 < Dk)
    (hEq : |(S : ℝ) * val - (e1IntStep M_E14 M2k Dk w sA sB : ℝ)| ≤ (err : ℝ)) :
    InIv val (m2m1Step M2k Dk w sA sB err) := by
  have heq : (match Nat.ble (Nat.mul M_E14 (Nat.add sA sB)) (Nat.add w M2k) with
      | true => (Int.ofNat (Nat.div (Nat.sub (Nat.add w M2k) (Nat.mul M_E14 (Nat.add sA sB))) Dk) : Int)
      | false => Int.negOfNat (Nat.div (Nat.sub (Nat.mul M_E14 (Nat.add sA sB)) (Nat.add w M2k)) Dk)) =
      e1IntStep M_E14 M2k Dk w sA sB := by
    have h1 := e1NatStep_eq M_E14 M2k Dk w sA sB
    rw [← h1]; unfold e1NatStep; dsimp only
    cases Nat.ble (Nat.mul M_E14 (Nat.add sA sB)) (Nat.add w M2k) with
    | true => dsimp only; exact (Int.sub_zero _).symm
    | false =>
      dsimp only
      cases Nat.div (Nat.sub (Nat.mul M_E14 (Nat.add sA sB)) (Nat.add w M2k)) Dk with
      | zero => rfl
      | succ q => simp only [Int.negOfNat, Int.negSucc_eq]; change _ = (0 : Int) - ((q + 1 : ℕ) : Int); push_cast; ring
  have _ := hDk
  have ha := abs_le.mp hEq
  rw [← heq] at ha
  unfold m2m1Step InIv; dsimp only
  cases hb : Nat.ble (Nat.mul M_E14 (Nat.add sA sB)) (Nat.add w M2k) with
  | true =>
    rw [hb] at ha; dsimp only at ha ⊢
    set q := Nat.div (Nat.sub (Nat.add w M2k) (Nat.mul M_E14 (Nat.add sA sB))) Dk
    simp only [Int.ofNat_eq_natCast, Int.cast_natCast] at ha
    refine ⟨?_, ?_⟩
    · change (((q : Int) - (err : Int) : Int) : ℝ) ≤ _; push_cast; linarith
    · change _ ≤ ((q + err : ℕ) : ℝ); push_cast; linarith
  | false =>
    rw [hb] at ha; dsimp only at ha ⊢
    set q := Nat.div (Nat.sub (Nat.mul M_E14 (Nat.add sA sB)) (Nat.add w M2k)) Dk
    have hneg : ((Int.negOfNat q : Int) : ℝ) = -(q : ℝ) := by cases q <;> simp [Int.negOfNat]
    have hneg2 : ((Int.negOfNat (Nat.add q err) : Int) : ℝ) = -((q + err : ℕ) : ℝ) := by
      generalize hn : Nat.add q err = n
      have hcast : (n : ℝ) = ((q + err : ℕ) : ℝ) := by exact_mod_cast hn.symm
      rw [← hcast]; cases n <;> simp [Int.negOfNat]
    rw [hneg] at ha; rw [hneg2]
    refine ⟨?_, ?_⟩
    · push_cast; linarith
    · change _ ≤ (((err : Int) - (q : Int) : Int) : ℝ); push_cast; linarith

private lemma natConvCoeff_le_mul_m {as bs : List ℕ} {n MA MB k : ℕ}
    (ha : as.length = n) (hb : bs.length = n)
    (haM : ∀ i < n, as.getD i 0 ≤ MA) (hbM : ∀ j < n, bs.getD j 0 ≤ MB) :
    natConvCoeff as bs k ≤ n * (MA * MB) := by
  unfold natConvCoeff; rw [ha, hb]
  have h1 : ∀ i ∈ Finset.range n,
      (∑ j ∈ Finset.range n, if i + j = k then as.getD i 0 * bs.getD j 0 else 0) ≤ MA * MB := by
    intro i hi; have hin : i < n := Finset.mem_range.mp hi
    by_cases h : i ≤ k ∧ k - i < n
    · rw [Finset.sum_eq_single (k - i)]
      · rw [ite_eq_left (by omega)]; exact Nat.mul_le_mul (haM i hin) (hbM (k - i) h.2)
      · intro j _ hne; rw [ite_eq_right (by omega)]
      · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr h.2)
    · rw [Finset.sum_eq_zero]
      · exact Nat.zero_le _
      · intro j hj; have hjn := Finset.mem_range.mp hj; rw [ite_eq_right (by omega)]
  exact (Finset.sum_le_sum h1).trans (by simp [Finset.sum_const])

private lemma natConvCoeff_eq_sum_m {as bs : List ℕ} {n k : ℕ}
    (ha : as.length = n) (hb : bs.length = n) (hk : k < n) :
    natConvCoeff as bs k = ∑ r ∈ Finset.range (k + 1), as.getD r 0 * bs.getD (k - r) 0 := by
  unfold natConvCoeff; rw [ha, hb]
  have hinner : ∀ i ∈ Finset.range n,
      (∑ j ∈ Finset.range n, if i + j = k then as.getD i 0 * bs.getD j 0 else 0) =
      if i < k + 1 then as.getD i 0 * bs.getD (k - i) 0 else 0 := by
    intro i hi; have hin := Finset.mem_range.mp hi
    by_cases hik : i < k + 1
    · rw [ite_eq_left hik, Finset.sum_eq_single (k - i)]
      · rw [ite_eq_left (by omega)]
      · intro j _ hne; rw [ite_eq_right (by omega)]
      · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (by omega))
    · rw [ite_eq_right hik, Finset.sum_eq_zero]; intro j _; rw [ite_eq_right (by omega)]
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
  have hfilt : (Finset.range n).filter (fun i => i < k + 1) = Finset.range (k + 1) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hfilt]

private lemma packBase_horner14_m (B a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : ℕ) :
    packBase B [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14] =
    Nat.add a0 (Nat.mul B (Nat.add a1 (Nat.mul B (Nat.add a2
      (Nat.mul B (Nat.add a3 (Nat.mul B (Nat.add a4 (Nat.mul B (Nat.add a5
      (Nat.mul B (Nat.add a6 (Nat.mul B (Nat.add a7 (Nat.mul B (Nat.add a8
      (Nat.mul B (Nat.add a9 (Nat.mul B (Nat.add a10 (Nat.mul B (Nat.add a11
      (Nat.mul B (Nat.add a12 (Nat.mul B (Nat.add a13 (Nat.mul B a14))))))))))))))))))))))))))) := by
  simp only [packBase, Nat.add_eq, Nat.mul_eq]; ring

private theorem m2m1_kron_step {k Dk sA sB : Nat} {as bs : List Nat} {cA cB : ℕ → Int}
    (ha : as.length = 15) (hb : bs.length = 15) (hk : k < 15)
    (haBnd : ∀ i < 15, as.getD i 0 ≤ 2 * M_E14) (hbBnd : ∀ j < 15, bs.getD j 0 ≤ 2 * M_E14)
    (haVal : ∀ r ≤ k, (as.getD r 0 : Int) = (wM14.getD r 0 : Int) * cA r + (M_E14 : Int))
    (hbVal : ∀ s ≤ k, (bs.getD s 0 : Int) = (wM14.getD s 0 : Int) * cB s + (M_E14 : Int))
    (hsA : sA = ∑ r ∈ Finset.range (k + 1), as.getD r 0)
    (hsB : sB = ∑ s ∈ Finset.range (k + 1), bs.getD s 0)
    (hDkPos : 0 < Dk)
    (hDkEq : ∀ r ≤ k, wM14.getD r 0 * wM14.getD (k - r) 0 * S = Nat.choose k r * Dk) :
    |(S : ℝ) * (∑ r ∈ Finset.range (k + 1), ((Nat.choose k r : ℕ) : ℝ) *
        (((cA r : ℝ) / S) * ((cB (k - r) : ℝ) / S))) -
      (e1IntStep M_E14 (Nat.mul (k + 1) M2_E14) Dk
        (Nat.mod (Nat.mul (packBase B_E14 as) (packBase B_E14 bs) / B_E14 ^ k) B_E14) sA sB : ℝ)| ≤ 1 := by
  have hC := m2m1_consts_ok
  have hex : Nat.mod (Nat.mul (packBase B_E14 as) (packBase B_E14 bs) / B_E14 ^ k) B_E14 =
      ∑ r ∈ Finset.range (k + 1), as.getD r 0 * bs.getD (k - r) 0 := by
    change ((packBase B_E14 as * packBase B_E14 bs) / B_E14 ^ k) % B_E14 = _
    rw [packBase_mul_eq, radix_extract hC.1
      (fun m _ => lt_of_le_of_lt (natConvCoeff_le_mul_m ha hb haBnd hbBnd) hC.2.1) (by omega)]
    exact natConvCoeff_eq_sum_m ha hb hk
  rw [hex]
  set val : Int := ∑ r ∈ Finset.range (k + 1), ((wM14.getD r 0 : Int) * cA r) * ((wM14.getD (k - r) 0 : Int) * cB (k - r))
  have hEq : ((∑ r ∈ Finset.range (k + 1), as.getD r 0 * bs.getD (k - r) 0 : ℕ) : Int) +
      ((Nat.mul (k + 1) M2_E14 : ℕ) : Int) - (M_E14 : Int) * ((sA : Int) + (sB : Int)) = val := by
    have hsB_rev : sB = ∑ r ∈ Finset.range (k + 1), bs.getD (k - r) 0 := by
      rw [hsB]
      refine Finset.sum_bij (fun r _ => k - r) ?_ ?_ ?_ ?_
      · intro r hr; rw [Finset.mem_range] at hr ⊢; omega
      · intro r1 h1 r2 h2 heq; rw [Finset.mem_range] at h1 h2; omega
      · intro r hr; rw [Finset.mem_range] at hr; exact ⟨k - r, Finset.mem_range.mpr (by omega), by omega⟩
      · intro r hr; have := Finset.mem_range.mp hr; rw [show k - (k - r) = r by omega]
    rw [hsA, hsB_rev, hC.2.2.1]; push_cast
    have hM2 : ((Nat.mul (k + 1) (M_E14 * M_E14) : ℕ) : Int) = ∑ _r ∈ Finset.range (k + 1), (M_E14 : Int) * (M_E14 : Int) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      change (((k + 1) * (M_E14 * M_E14) : ℕ) : Int) = _; push_cast; ring
    rw [hM2, mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [haVal r hrk, hbVal (k - r) (by omega)]; ring
  have hstep := e1IntStep_spec hDkPos hEq
  have hreal : (val : ℝ) / (Dk : ℝ) = (S : ℝ) * (∑ r ∈ Finset.range (k + 1),
      ((Nat.choose k r : ℕ) : ℝ) * (((cA r : ℝ) / S) * ((cB (k - r) : ℝ) / S))) := by
    have hDkR : (0 : ℝ) < (Dk : ℝ) := Nat.cast_pos.mpr hDkPos
    dsimp [val]; push_cast; rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hDR : ((wM14.getD r 0 : ℕ) : ℝ) * ((wM14.getD (k - r) 0 : ℕ) : ℝ) * (S : ℝ) =
        ((Nat.choose k r : ℕ) : ℝ) * (Dk : ℝ) := by exact_mod_cast hDkEq r hrk
    field_simp [Sr_pos.ne', hDkR.ne']
    calc (wM14.getD r 0 : ℝ) * (cA r : ℝ) * (wM14.getD (k - r) 0 : ℝ) * (cB (k - r) : ℝ) * (S : ℝ)
        = ((wM14.getD r 0 : ℝ) * (wM14.getD (k - r) 0 : ℝ) * (S : ℝ)) * (cA r : ℝ) * (cB (k - r) : ℝ) := by ring
      _ = _ := by rw [hDR]; ring
  rwa [hreal] at hstep

private lemma scaledMid_err {σ f : ℝ} {s rMax : Nat} {mr : Bool × Nat × Nat}
    (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hf2 : |f| ≤ 2)
    (hsL : (s : ℝ) ≤ (S : ℝ) * σ) (hsE : (S : ℝ) * σ - (s : ℝ) ≤ 28)
    (hmr : |(S : ℝ) * f - (mrVal mr : ℝ)| ≤ (rMax : ℝ)) :
    |(S : ℝ) * (σ * f) - (scaledMidVal s mr : ℝ)| ≤ σ * (rMax : ℝ) + 57 := by
  have hsDiv : (s : ℝ) / (S : ℝ) ≤ σ := (div_le_iff₀ Sr_pos).mpr (by linarith)
  have hs0 : 0 ≤ (s : ℝ) / (S : ℝ) := div_nonneg (Nat.cast_nonneg _) Sr_pos.le
  have hdiv1 : |((s : ℝ) * (mrVal mr : ℝ)) / (S : ℝ) - (scaledMidVal s mr : ℝ)| ≤ 1 := by
    rcases mr with ⟨neg, m, r⟩
    unfold mrVal scaledMidVal; dsimp only
    have hdm := Nat.div_add_mod (Nat.mul m s) S
    have hlt := Nat.mod_lt (Nat.mul m s) S_pos
    have hR : ((m * s : ℕ) : ℝ) = (S : ℝ) * (((m * s) / S : ℕ) : ℝ) + (((m * s) % S : ℕ) : ℝ) := by exact_mod_cast hdm.symm
    have hsub : ((m * s : ℕ) : ℝ) / (S : ℝ) - (((m * s) / S : ℕ) : ℝ) = (((m * s) % S : ℕ) : ℝ) / (S : ℝ) := by
      rw [hR]; field_simp [Sr_pos.ne']; ring
    have hb : |((m * s : ℕ) : ℝ) / (S : ℝ) - (((m * s) / S : ℕ) : ℝ)| ≤ 1 := by
      rw [hsub, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) Sr_pos.le), div_le_one Sr_pos]
      exact_mod_cast hlt.le
    cases neg with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_natCast]
      have : (s : ℝ) * (m : ℝ) / (S : ℝ) = ((m * s : ℕ) : ℝ) / (S : ℝ) := by push_cast; ring
      rw [this]; exact hb
    | true =>
      simp only [↓reduceIte, Int.cast_neg, Int.cast_natCast]
      have : (s : ℝ) * -(m : ℝ) / (S : ℝ) - -(((m * s) / S : ℕ) : ℝ) = -(((m * s : ℕ) : ℝ) / (S : ℝ) - (((m * s) / S : ℕ) : ℝ)) := by
        push_cast; ring
      change |(s : ℝ) * -(m : ℝ) / (S : ℝ) - -(((m * s) / S : ℕ) : ℝ)| ≤ 1
      rw [this, abs_neg]; exact hb
  have hsplit : (S : ℝ) * (σ * f) - (scaledMidVal s mr : ℝ) =
      ((S : ℝ) * σ - (s : ℝ)) * f + ((s : ℝ) / (S : ℝ)) * ((S : ℝ) * f - (mrVal mr : ℝ)) +
      (((s : ℝ) * (mrVal mr : ℝ)) / (S : ℝ) - (scaledMidVal s mr : ℝ)) := by
    field_simp [Sr_pos.ne']; ring
  rw [hsplit]
  have t1 := abs_add_le (((S : ℝ) * σ - (s : ℝ)) * f + ((s : ℝ) / (S : ℝ)) * ((S : ℝ) * f - (mrVal mr : ℝ)))
    (((s : ℝ) * (mrVal mr : ℝ)) / (S : ℝ) - (scaledMidVal s mr : ℝ))
  have t2 := abs_add_le (((S : ℝ) * σ - (s : ℝ)) * f) (((s : ℝ) / (S : ℝ)) * ((S : ℝ) * f - (mrVal mr : ℝ)))
  have b1 : |((S : ℝ) * σ - (s : ℝ)) * f| ≤ 56 := by
    rw [abs_mul, abs_of_nonneg (by linarith)]
    nlinarith [abs_nonneg f]
  have b2 : |((s : ℝ) / (S : ℝ)) * ((S : ℝ) * f - (mrVal mr : ℝ))| ≤ σ * (rMax : ℝ) := by
    rw [abs_mul, abs_of_nonneg hs0]
    exact (mul_le_mul_of_nonneg_left hmr hs0).trans (mul_le_mul_of_nonneg_right hsDiv (Nat.cast_nonneg _))
  have _ := hσ0; have _ := hσ1
  linarith

private theorem m2m1_perturb_bound {δ σ : ℝ} {fc : ℕ → ℝ} {cA cB : ℕ → Int} {rMax k : Nat}
    (hσ0 : 0 ≤ σ) (hsum1 : |δ| + σ ≤ 1) (hrGuard : Nat.mul 28 (Nat.add rMax 57) ≤ S)
    (hfc2 : ∀ j ≤ k, |fc j| ≤ 2)
    (hXe : ∀ i ≤ k, |(S : ℝ) * δ ^ i - (cA i : ℝ)| ≤ 28)
    (hYe : ∀ j ≤ k, |(S : ℝ) * (σ ^ j * fc j) - (cB j : ℝ)| ≤ σ ^ j * (rMax : ℝ) + 57) :
    |(S : ℝ) * (∑ j ∈ Finset.range (k + 1), ((Nat.choose k j : ℕ) : ℝ) * (δ ^ (k - j) * (σ ^ j * fc j))) -
      (S : ℝ) * (∑ r ∈ Finset.range (k + 1), ((Nat.choose k r : ℕ) : ℝ) * (((cA r : ℝ) / S) * ((cB (k - r) : ℝ) / S)))| ≤
      (rMax : ℝ) + 114 * (2 : ℝ) ^ k := by
  have hd1 : |δ| ≤ 1 := by linarith
  have hs1 : σ ≤ 1 := by linarith [abs_nonneg δ]
  have hrev : ∑ r ∈ Finset.range (k + 1), ((Nat.choose k r : ℕ) : ℝ) * (((cA r : ℝ) / S) * ((cB (k - r) : ℝ) / S)) =
      ∑ j ∈ Finset.range (k + 1), ((Nat.choose k j : ℕ) : ℝ) * (((cA (k - j) : ℝ) / S) * ((cB j : ℝ) / S)) := by
    refine Finset.sum_bij (fun r _ => k - r) ?_ ?_ ?_ ?_
    · intro r hr; rw [Finset.mem_range] at hr ⊢; omega
    · intro r1 h1 r2 h2 heq; rw [Finset.mem_range] at h1 h2; omega
    · intro j hj; rw [Finset.mem_range] at hj; exact ⟨k - j, Finset.mem_range.mpr (by omega), by omega⟩
    · intro r hr; have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [Nat.choose_symm hrk, show k - (k - r) = r by omega]
  rw [hrev, ← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ j ∈ Finset.range (k + 1),
      |(S : ℝ) * (((Nat.choose k j : ℕ) : ℝ) * (δ ^ (k - j) * (σ ^ j * fc j)) -
        ((Nat.choose k j : ℕ) : ℝ) * (((cA (k - j) : ℝ) / S) * ((cB j : ℝ) / S)))| ≤
      ((Nat.choose k j : ℕ) : ℝ) * (|δ| ^ (k - j) * σ ^ j * (rMax : ℝ) + 114) := by
    intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hrew : (S : ℝ) * (((Nat.choose k j : ℕ) : ℝ) * (δ ^ (k - j) * (σ ^ j * fc j)) -
        ((Nat.choose k j : ℕ) : ℝ) * (((cA (k - j) : ℝ) / S) * ((cB j : ℝ) / S))) =
        ((Nat.choose k j : ℕ) : ℝ) * ((S : ℝ) * (δ ^ (k - j) * (σ ^ j * fc j) - ((cA (k - j) : ℝ) / S) * ((cB j : ℝ) / S))) := by ring
    rw [hrew, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (Nat.choose k j))]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    set X := δ ^ (k - j); set Y := σ ^ j * fc j
    have hid : (S : ℝ) * (X * Y - ((cA (k - j) : ℝ) / S) * ((cB j : ℝ) / S)) =
        ((S : ℝ) * X - (cA (k - j) : ℝ)) * Y + X * ((S : ℝ) * Y - (cB j : ℝ)) -
        (((S : ℝ) * X - (cA (k - j) : ℝ)) * ((S : ℝ) * Y - (cB j : ℝ))) / (S : ℝ) := by
      field_simp [Sr_pos.ne']; ring
    rw [hid]
    have eX := hXe (k - j) (by omega)
    have eY := hYe j hjk
    have hY2 : |Y| ≤ 2 := by
      dsimp [Y]; rw [abs_mul, abs_pow, abs_of_nonneg hσ0]
      exact (mul_le_mul_of_nonneg_right (pow_le_one₀ hσ0 hs1) (abs_nonneg _)).trans (by simpa using hfc2 j hjk)
    have hX1 : |X| ≤ 1 := by dsimp [X]; rw [abs_pow]; exact pow_le_one₀ (abs_nonneg δ) hd1
    have eYu : |(S : ℝ) * Y - (cB j : ℝ)| ≤ (rMax : ℝ) + 57 := by
      have hsp : σ ^ j * (rMax : ℝ) ≤ (rMax : ℝ) := by
        simpa using mul_le_mul_of_nonneg_right (pow_le_one₀ hσ0 hs1 (n := j)) (Nat.cast_nonneg (α := ℝ) rMax)
      linarith
    have b1 : |((S : ℝ) * X - (cA (k - j) : ℝ)) * Y| ≤ 56 := by
      rw [abs_mul]; exact (mul_le_mul eX hY2 (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have b2 : |X * ((S : ℝ) * Y - (cB j : ℝ))| ≤ |δ| ^ (k - j) * σ ^ j * (rMax : ℝ) + 57 := by
      rw [abs_mul]
      have h1 : |X| * |(S : ℝ) * Y - (cB j : ℝ)| ≤ |X| * (σ ^ j * (rMax : ℝ) + 57) :=
        mul_le_mul_of_nonneg_left eY (abs_nonneg X)
      have hXabs : |X| = |δ| ^ (k - j) := by dsimp [X]; rw [abs_pow]
      rw [hXabs] at h1 hX1
      have h57 : |δ| ^ (k - j) * 57 ≤ 57 := by linarith only [hX1]
      have hdist : |δ| ^ (k - j) * (σ ^ j * (rMax : ℝ) + 57) = |δ| ^ (k - j) * σ ^ j * (rMax : ℝ) + |δ| ^ (k - j) * 57 := by ring
      rw [hXabs]
      linarith only [h1, h57, hdist]
    have b3 : |(((S : ℝ) * X - (cA (k - j) : ℝ)) * ((S : ℝ) * Y - (cB j : ℝ))) / (S : ℝ)| ≤ 1 := by
      rw [abs_div, abs_of_pos Sr_pos, abs_mul, div_le_one Sr_pos]
      have hgR : (28 : ℝ) * ((rMax : ℝ) + 57) ≤ (S : ℝ) := by
        have : ((28 * (rMax + 57) : ℕ) : ℝ) ≤ (S : ℝ) := by exact_mod_cast hrGuard
        push_cast at this; linarith
      have hp := mul_le_mul eX eYu (abs_nonneg _) (by norm_num)
      linarith
    have t1 := abs_sub (((S : ℝ) * X - (cA (k - j) : ℝ)) * Y + X * ((S : ℝ) * Y - (cB j : ℝ)))
      ((((S : ℝ) * X - (cA (k - j) : ℝ)) * ((S : ℝ) * Y - (cB j : ℝ))) / (S : ℝ))
    have t2 := abs_add_le (((S : ℝ) * X - (cA (k - j) : ℝ)) * Y) (X * ((S : ℝ) * Y - (cB j : ℝ)))
    linarith
  refine (Finset.sum_le_sum hterm).trans ?_
  have hsplitSum : ∑ j ∈ Finset.range (k + 1), ((Nat.choose k j : ℕ) : ℝ) * (|δ| ^ (k - j) * σ ^ j * (rMax : ℝ) + 114) =
      (∑ j ∈ Finset.range (k + 1), ((Nat.choose k j : ℕ) : ℝ) * |δ| ^ (k - j) * σ ^ j) * (rMax : ℝ) +
      114 * ∑ j ∈ Finset.range (k + 1), ((Nat.choose k j : ℕ) : ℝ) := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsplitSum]
  have hbin1 : ∑ j ∈ Finset.range (k + 1), ((Nat.choose k j : ℕ) : ℝ) * |δ| ^ (k - j) * σ ^ j = (σ + |δ|) ^ k := by
    rw [add_pow]; refine Finset.sum_congr rfl fun j _ => by ring
  have hbin2 : ∑ j ∈ Finset.range (k + 1), ((Nat.choose k j : ℕ) : ℝ) = (2 : ℝ) ^ k := by
    exact_mod_cast Nat.sum_range_choose k
  rw [hbin1, hbin2]
  have hpow1 : (σ + |δ|) ^ k ≤ 1 := pow_le_one₀ (by linarith [abs_nonneg δ]) (by linarith)
  have hr1 : (σ + |δ|) ^ k * (rMax : ℝ) ≤ (rMax : ℝ) := mul_le_of_le_one_left (Nat.cast_nonneg _) hpow1
  linarith only [hr1]

private lemma m2m1_pow_step {t : ℝ} {a1 ar : Nat} {k : Nat}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (ha1L : (a1 : ℝ) ≤ (S : ℝ) * t) (ha1E : (S : ℝ) * t - (a1 : ℝ) ≤ 1)
    (har : (ar : ℝ) ≤ (S : ℝ) * t ^ k ∧ (S : ℝ) * t ^ k - (ar : ℝ) ≤ 2 * (k : ℝ)) :
    ((mulFloorS ar a1 : ℕ) : ℝ) ≤ (S : ℝ) * t ^ (k + 1) ∧
    (S : ℝ) * t ^ (k + 1) - ((mulFloorS ar a1 : ℕ) : ℝ) ≤ 2 * ((k + 1 : ℕ) : ℝ) := by
  have h := mulFloorS_pow_step ht0 ht1 ha1L ha1E har.1 har.2
  exact ⟨h.1, by push_cast; linarith [h.2]⟩

private lemma m2m1_ratio_err {n d : Nat} (hd : 0 < d) (hnd : n ≤ d) :
    let t : ℝ := (n : ℝ) / (d : ℝ)
    let f := Nat.div (Nat.mul n S) d
    0 ≤ t ∧ t ≤ 1 ∧ (f : ℝ) ≤ (S : ℝ) * t ∧ (S : ℝ) * t - (f : ℝ) ≤ 1 := by
  intro t f
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hmul : (S : ℝ) * t = ((Nat.mul n S : ℕ) : ℝ) / (d : ℝ) := by
    dsimp [t]; change _ = ((n * S : ℕ) : ℝ) / (d : ℝ); push_cast; ring
  have hdm := Nat.div_add_mod (Nat.mul n S) d
  have hlt := Nat.mod_lt (Nat.mul n S) hd
  have hR : ((Nat.mul n S : ℕ) : ℝ) = (d : ℝ) * (f : ℝ) + ((Nat.mod (Nat.mul n S) d : ℕ) : ℝ) := by
    dsimp [f]; exact_mod_cast hdm.symm
  have hdiff : (S : ℝ) * t - (f : ℝ) = ((Nat.mod (Nat.mul n S) d : ℕ) : ℝ) / (d : ℝ) := by
    rw [hmul, hR]; field_simp [hdR.ne']; ring
  refine ⟨div_nonneg (Nat.cast_nonneg _) hdR.le, (div_le_one hdR).mpr (by exact_mod_cast hnd),
    by linarith only [hdiff, div_nonneg (Nat.cast_nonneg (α := ℝ) (Nat.mod (Nat.mul n S) d)) hdR.le],
    by rw [hdiff, div_le_one hdR]; exact_mod_cast hlt.le⟩

private lemma maxNat_split_m {x y w : Nat} (h : maxNat x y ≤ w) : x ≤ w ∧ y ≤ w :=
  ⟨(maxNat_le_left x y).trans h, (maxNat_le_right x y).trans h⟩

private lemma nat_add_eq0_m {a b : Nat} (h : Nat.add a b = 0) : a = 0 ∧ b = 0 := by
  change a + b = 0 at h; omega

private lemma m2m1_sgn_pow_err {δ : ℝ} {negD : Bool} (hδSgn : δ = if negD then -|δ| else |δ|)
    (i a : ℕ) (hL : (a : ℝ) ≤ (S : ℝ) * |δ| ^ i) (hE : (S : ℝ) * |δ| ^ i - (a : ℝ) ≤ 28) :
    |(S : ℝ) * δ ^ i - ((if i % 2 = 0 then (a : Int) else if negD then -(a : Int) else (a : Int) : Int) : ℝ)| ≤ 28 := by
  have hpow : δ ^ i = (if i % 2 = 0 then (1 : ℝ) else if negD then -1 else 1) * |δ| ^ i := by
    rw [hδSgn]; cases negD with
    | false => simp
    | true =>
      simp only [↓reduceIte]; rw [neg_pow]
      rcases Nat.even_or_odd i with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have hev : (m + m) % 2 = 0 := by omega
        rw [hev, show m + m = 2 * m by omega, pow_mul]; norm_num
      · simp [pow_succ, pow_mul]
  rw [hpow]
  by_cases hev : i % 2 = 0
  · simp only [hev, ↓reduceIte, one_mul, Int.cast_natCast]; rw [abs_of_nonneg (by linarith only [hL])]; exact hE
  · simp only [hev, ↓reduceIte]; cases negD with
    | false => simp only [Bool.false_eq_true, ↓reduceIte, one_mul, Int.cast_natCast]; rw [abs_of_nonneg (by linarith only [hL])]; exact hE
    | true =>
      simp only [↓reduceIte, neg_one_mul, Int.cast_neg, Int.cast_natCast]
      rw [show (S : ℝ) * -|δ| ^ i - -(a : ℝ) = -((S : ℝ) * |δ| ^ i - (a : ℝ)) by ring, abs_neg, abs_of_nonneg (by linarith only [hL])]
      exact hE

private def pack14TupleB (B : Nat) (q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 : Nat × Nat) :
    Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat :=
  let bad := Nat.add q0.1 (Nat.add q1.1 (Nat.add q2.1 (Nat.add q3.1 (Nat.add q4.1
    (Nat.add q5.1 (Nat.add q6.1 (Nat.add q7.1 (Nat.add q8.1 (Nat.add q9.1
    (Nat.add q10.1 (Nat.add q11.1 (Nat.add q12.1 (Nat.add q13.1 q14.1)))))))))))))
  let p := Nat.add q0.2 (Nat.mul B (Nat.add q1.2 (Nat.mul B (Nat.add q2.2
    (Nat.mul B (Nat.add q3.2 (Nat.mul B (Nat.add q4.2 (Nat.mul B (Nat.add q5.2
    (Nat.mul B (Nat.add q6.2 (Nat.mul B (Nat.add q7.2 (Nat.mul B (Nat.add q8.2
    (Nat.mul B (Nat.add q9.2 (Nat.mul B (Nat.add q10.2 (Nat.mul B (Nat.add q11.2
    (Nat.mul B (Nat.add q12.2 (Nat.mul B (Nat.add q13.2 (Nat.mul B q14.2)))))))))))))))))))))))))))
  let s0 := q0.2
  let s1 := Nat.add s0 q1.2; let s2 := Nat.add s1 q2.2; let s3 := Nat.add s2 q3.2
  let s4 := Nat.add s3 q4.2; let s5 := Nat.add s4 q5.2; let s6 := Nat.add s5 q6.2
  let s7 := Nat.add s6 q7.2; let s8 := Nat.add s7 q8.2; let s9 := Nat.add s8 q9.2
  let s10 := Nat.add s9 q10.2; let s11 := Nat.add s10 q11.2; let s12 := Nat.add s11 q12.2
  let s13 := Nat.add s12 q13.2; let s14 := Nat.add s13 q14.2
  (bad, p, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14)

private abbrev pack14Tuple := pack14TupleB B_E14

private def tupleSums (p : Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat) : List Nat :=
  [p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2.1,
   p.2.2.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2.2.2.2.2.1,
   p.2.2.2.2.2.2.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]

private lemma pack14TupleB_p (B : Nat) (q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 : Nat × Nat) :
    (pack14TupleB B q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14).2.1 =
      packBase B [q0.2, q1.2, q2.2, q3.2, q4.2, q5.2, q6.2, q7.2, q8.2, q9.2, q10.2, q11.2, q12.2, q13.2, q14.2] := by
  unfold pack14TupleB; dsimp only
  exact (packBase_horner14_m B q0.2 q1.2 q2.2 q3.2 q4.2 q5.2 q6.2 q7.2 q8.2 q9.2 q10.2 q11.2 q12.2 q13.2 q14.2).symm

private lemma pack14TupleB_s (B : Nat) (q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 : Nat × Nat) :
    ∀ k < 15, (tupleSums (pack14TupleB B q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14)).getD k 0 =
      ∑ r ∈ Finset.range (k + 1), [q0.2, q1.2, q2.2, q3.2, q4.2, q5.2, q6.2, q7.2, q8.2, q9.2, q10.2, q11.2, q12.2, q13.2, q14.2].getD r 0 := by
  intro k hk
  have ht : tupleSums (pack14TupleB B q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14) =
      [q0.2, q0.2.add q1.2, (q0.2.add q1.2).add q2.2, ((q0.2.add q1.2).add q2.2).add q3.2,
       (((q0.2.add q1.2).add q2.2).add q3.2).add q4.2,
       ((((q0.2.add q1.2).add q2.2).add q3.2).add q4.2).add q5.2,
       (((((q0.2.add q1.2).add q2.2).add q3.2).add q4.2).add q5.2).add q6.2,
       ((((((q0.2.add q1.2).add q2.2).add q3.2).add q4.2).add q5.2).add q6.2).add q7.2,
       (((((((q0.2.add q1.2).add q2.2).add q3.2).add q4.2).add q5.2).add q6.2).add q7.2).add q8.2,
       ((((((((q0.2.add q1.2).add q2.2).add q3.2).add q4.2).add q5.2).add q6.2).add q7.2).add q8.2).add q9.2,
       (((((((((q0.2.add q1.2).add q2.2).add q3.2).add q4.2).add q5.2).add q6.2).add q7.2).add q8.2).add q9.2).add q10.2,
       ((((((((((q0.2.add q1.2).add q2.2).add q3.2).add q4.2).add q5.2).add q6.2).add q7.2).add q8.2).add q9.2).add q10.2).add q11.2,
       (((((((((((q0.2.add q1.2).add q2.2).add q3.2).add q4.2).add q5.2).add q6.2).add q7.2).add q8.2).add q9.2).add q10.2).add q11.2).add q12.2,
       ((((((((((((q0.2.add q1.2).add q2.2).add q3.2).add q4.2).add q5.2).add q6.2).add q7.2).add q8.2).add q9.2).add q10.2).add q11.2).add q12.2).add q13.2,
       (((((((((((((q0.2.add q1.2).add q2.2).add q3.2).add q4.2).add q5.2).add q6.2).add q7.2).add q8.2).add q9.2).add q10.2).add q11.2).add q12.2).add q13.2).add q14.2] := rfl
  rw [ht]
  interval_cases k
  · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, List.getD_cons_zero]
  all_goals
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      List.getD_cons_zero, List.getD_cons_succ, Nat.add_eq]

private lemma pack14Tuple_props (q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 : Nat × Nat) :
    let p := pack14Tuple q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14
    let xs : List Nat := [q0.2, q1.2, q2.2, q3.2, q4.2, q5.2, q6.2, q7.2, q8.2, q9.2, q10.2, q11.2, q12.2, q13.2, q14.2]
    p.2.1 = packBase B_E14 xs ∧
    ∀ k < 15, (tupleSums p).getD k 0 = ∑ r ∈ Finset.range (k + 1), xs.getD r 0 :=
  ⟨pack14TupleB_p B_E14 q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14,
   pack14TupleB_s B_E14 q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14⟩

private theorem unpackM2M1Nat_spec {δ σ : ℝ} {rMax pAB : Nat} {fc : ℕ → ℝ} {cA cB : ℕ → Int}
    {as bs : List Nat}
    (sA0 sA1 sA2 sA3 sA4 sA5 sA6 sA7 sA8 sA9 sA10 sA11 sA12 sA13 sA14 : Nat)
    (sB0 sB1 sB2 sB3 sB4 sB5 sB6 sB7 sB8 sB9 sB10 sB11 sB12 sB13 sB14 : Nat)
    (hσ0 : 0 ≤ σ) (hsum1 : |δ| + σ ≤ 1) (hrGuard : Nat.mul 28 (Nat.add rMax 57) ≤ S)
    (haLen : as.length = 15) (hbLen : bs.length = 15)
    (hpAB : pAB = Nat.mul (packBase B_E14 as) (packBase B_E14 bs))
    (hf2 : ∀ j < 15, |fc j| ≤ 2)
    (hXe : ∀ i < 15, |(S : ℝ) * δ ^ i - (cA i : ℝ)| ≤ 28)
    (hYe : ∀ j < 15, |(S : ℝ) * (σ ^ j * fc j) - (cB j : ℝ)| ≤ σ ^ j * (rMax : ℝ) + 57)
    (haBnd : ∀ i < 15, as.getD i 0 ≤ 2 * M_E14)
    (hbBnd : ∀ j < 15, bs.getD j 0 ≤ 2 * M_E14)
    (haVal : ∀ i < 15, (as.getD i 0 : Int) = (wM14.getD i 0 : Int) * cA i + (M_E14 : Int))
    (hbVal : ∀ j < 15, (bs.getD j 0 : Int) = (wM14.getD j 0 : Int) * cB j + (M_E14 : Int))
    (hsA : ∀ k < 15, [sA0, sA1, sA2, sA3, sA4, sA5, sA6, sA7, sA8, sA9, sA10, sA11, sA12, sA13, sA14].getD k 0 = ∑ r ∈ Finset.range (k + 1), as.getD r 0)
    (hsB : ∀ k < 15, [sB0, sB1, sB2, sB3, sB4, sB5, sB6, sB7, sB8, sB9, sB10, sB11, sB12, sB13, sB14].getD k 0 = ∑ s ∈ Finset.range (k + 1), bs.getD s 0) :
    let res := unpackM2M1Nat rMax pAB sA0 sA1 sA2 sA3 sA4 sA5 sA6 sA7 sA8 sA9 sA10 sA11 sA12 sA13 sA14
      sB0 sB1 sB2 sB3 sB4 sB5 sB6 sB7 sB8 sB9 sB10 sB11 sB12 sB13 sB14
    res.length = 15 ∧
    ∀ k < 15, InIv (∑ j ∈ Finset.range (k + 1), ((Nat.choose k j : ℕ) : ℝ) * (δ ^ (k - j) * (σ ^ j * fc j)))
      (res.getD k ivZero) := by
  have hDall := List.all_eq_true.mp m2m1_consts_ok.2.2.2
  have hstepK : ∀ (k sA sB err : Nat) (hk : k < 15),
      sA = ∑ r ∈ Finset.range (k + 1), as.getD r 0 →
      sB = ∑ s ∈ Finset.range (k + 1), bs.getD s 0 →
      err = Nat.add rMax (114 * 2 ^ k + 1) →
      InIv (∑ j ∈ Finset.range (k + 1), ((Nat.choose k j : ℕ) : ℝ) * (δ ^ (k - j) * (σ ^ j * fc j)))
        (m2m1Step (Nat.mul (k + 1) M2_E14) (dM14.getD k 0)
          (Nat.mod (pAB / B_E14 ^ k) B_E14) sA sB err) := by
    intro k sA sB err hk hsAk hsBk herr
    rw [hpAB]
    have hDk := hDall k (List.mem_range.mpr hk)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hDk
    have hDkPos : 0 < dM14.getD k 0 := hDk.1
    have hDkEq : ∀ r ≤ k, wM14.getD r 0 * wM14.getD (k - r) 0 * S = Nat.choose k r * dM14.getD k 0 := fun r hr => by
      have := List.all_eq_true.mp hDk.2 r (List.mem_range.mpr (by omega)); simpa using this
    have hkr := m2m1_kron_step (k := k) (Dk := dM14.getD k 0) haLen hbLen hk haBnd hbBnd
      (fun r hr => haVal r (by omega)) (fun s hs => hbVal s (by omega)) hsAk hsBk hDkPos hDkEq
    have hpt := m2m1_perturb_bound (k := k) hσ0 hsum1 hrGuard
      (fun j hj => hf2 j (by omega)) (fun i hi => hXe i (by omega)) (fun j hj => hYe j (by omega))
    apply m2m1Step_spec hDkPos
    have htri := abs_add_le
      ((S : ℝ) * (∑ j ∈ Finset.range (k + 1), ((Nat.choose k j : ℕ) : ℝ) * (δ ^ (k - j) * (σ ^ j * fc j))) -
        (S : ℝ) * (∑ r ∈ Finset.range (k + 1), ((Nat.choose k r : ℕ) : ℝ) * (((cA r : ℝ) / S) * ((cB (k - r) : ℝ) / S))))
      ((S : ℝ) * (∑ r ∈ Finset.range (k + 1), ((Nat.choose k r : ℕ) : ℝ) * (((cA r : ℝ) / S) * ((cB (k - r) : ℝ) / S))) -
        (e1IntStep M_E14 (Nat.mul (k + 1) M2_E14) (dM14.getD k 0)
          (Nat.mod (Nat.mul (packBase B_E14 as) (packBase B_E14 bs) / B_E14 ^ k) B_E14) sA sB : ℝ))
    have herrR : (err : ℝ) = (rMax : ℝ) + 114 * (2 : ℝ) ^ k + 1 := by
      rw [herr]; change ((rMax + (114 * 2 ^ k + 1) : ℕ) : ℝ) = _; push_cast; ring
    rw [herrR]
    have hsubEq : (S : ℝ) * (∑ j ∈ Finset.range (k + 1), ((Nat.choose k j : ℕ) : ℝ) * (δ ^ (k - j) * (σ ^ j * fc j))) -
        (e1IntStep M_E14 (Nat.mul (k + 1) M2_E14) (dM14.getD k 0)
          (Nat.mod (Nat.mul (packBase B_E14 as) (packBase B_E14 bs) / B_E14 ^ k) B_E14) sA sB : ℝ) =
        ((S : ℝ) * (∑ j ∈ Finset.range (k + 1), ((Nat.choose k j : ℕ) : ℝ) * (δ ^ (k - j) * (σ ^ j * fc j))) -
          (S : ℝ) * (∑ r ∈ Finset.range (k + 1), ((Nat.choose k r : ℕ) : ℝ) * (((cA r : ℝ) / S) * ((cB (k - r) : ℝ) / S)))) +
        ((S : ℝ) * (∑ r ∈ Finset.range (k + 1), ((Nat.choose k r : ℕ) : ℝ) * (((cA r : ℝ) / S) * ((cB (k - r) : ℝ) / S))) -
          (e1IntStep M_E14 (Nat.mul (k + 1) M2_E14) (dM14.getD k 0)
            (Nat.mod (Nat.mul (packBase B_E14 as) (packBase B_E14 bs) / B_E14 ^ k) B_E14) sA sB : ℝ)) := by ring
    rw [hsubEq]; linarith only [htri, hpt, hkr]
  have hdiv0 (p : ℕ) : p = p / B_E14 ^ 0 := (Nat.div_one p).symm
  have hdiv1 (p : ℕ) : Nat.div p B_E14 = p / B_E14 ^ 1 := by change p / B_E14 = _; rw [pow_one]
  have hdiv_step (p k : ℕ) : (p / B_E14 ^ k) / B_E14 ^ 1 = p / B_E14 ^ (k + 1) := by
    rw [pow_one, Nat.div_div_eq_div_mul, pow_succ]
  have hm0 : M2_E14 = Nat.mul (0 + 1) M2_E14 := by change M2_E14 = 1 * M2_E14; rw [one_mul]
  refine ⟨rfl, fun k hk => ?_⟩
  unfold unpackM2M1Nat; dsimp only
  interval_cases k
  · simp only [List.getD_cons_zero]
    rw [hm0, hdiv0 pAB]
    exact hstepK 0 sA0 sB0 _ (by omega) (hsA 0 (by omega)) (hsB 0 (by omega)) rfl
  · simp only [List.getD_cons_zero, List.getD_cons_succ, hdiv1]
    exact hstepK 1 sA1 sB1 _ (by omega) (hsA 1 (by omega)) (hsB 1 (by omega)) rfl
  · simp only [List.getD_cons_zero, List.getD_cons_succ, hdiv1, hdiv_step]
    exact hstepK 2 sA2 sB2 _ (by omega) (hsA 2 (by omega)) (hsB 2 (by omega)) rfl
  · simp only [List.getD_cons_zero, List.getD_cons_succ, hdiv1, hdiv_step]
    exact hstepK 3 sA3 sB3 _ (by omega) (hsA 3 (by omega)) (hsB 3 (by omega)) rfl
  · simp only [List.getD_cons_zero, List.getD_cons_succ, hdiv1, hdiv_step]
    exact hstepK 4 sA4 sB4 _ (by omega) (hsA 4 (by omega)) (hsB 4 (by omega)) rfl
  · simp only [List.getD_cons_zero, List.getD_cons_succ, hdiv1, hdiv_step]
    exact hstepK 5 sA5 sB5 _ (by omega) (hsA 5 (by omega)) (hsB 5 (by omega)) rfl
  · simp only [List.getD_cons_zero, List.getD_cons_succ, hdiv1, hdiv_step]
    exact hstepK 6 sA6 sB6 _ (by omega) (hsA 6 (by omega)) (hsB 6 (by omega)) rfl
  · simp only [List.getD_cons_zero, List.getD_cons_succ, hdiv1, hdiv_step]
    exact hstepK 7 sA7 sB7 _ (by omega) (hsA 7 (by omega)) (hsB 7 (by omega)) rfl
  · simp only [List.getD_cons_zero, List.getD_cons_succ, hdiv1, hdiv_step]
    exact hstepK 8 sA8 sB8 _ (by omega) (hsA 8 (by omega)) (hsB 8 (by omega)) rfl
  · simp only [List.getD_cons_zero, List.getD_cons_succ, hdiv1, hdiv_step]
    exact hstepK 9 sA9 sB9 _ (by omega) (hsA 9 (by omega)) (hsB 9 (by omega)) rfl
  · simp only [List.getD_cons_zero, List.getD_cons_succ, hdiv1, hdiv_step]
    exact hstepK 10 sA10 sB10 _ (by omega) (hsA 10 (by omega)) (hsB 10 (by omega)) rfl
  · simp only [List.getD_cons_zero, List.getD_cons_succ, hdiv1, hdiv_step]
    exact hstepK 11 sA11 sB11 _ (by omega) (hsA 11 (by omega)) (hsB 11 (by omega)) rfl
  · simp only [List.getD_cons_zero, List.getD_cons_succ, hdiv1, hdiv_step]
    exact hstepK 12 sA12 sB12 _ (by omega) (hsA 12 (by omega)) (hsB 12 (by omega)) rfl
  · simp only [List.getD_cons_zero, List.getD_cons_succ, hdiv1, hdiv_step]
    exact hstepK 13 sA13 sB13 _ (by omega) (hsA 13 (by omega)) (hsB 13 (by omega)) rfl
  · simp only [List.getD_cons_zero, List.getD_cons_succ, hdiv1, hdiv_step]
    exact hstepK 14 sA14 sB14 _ (by omega) (hsA 14 (by omega)) (hsB 14 (by omega)) rfl

private lemma q0_pure_le : (biasPurePowM2M 87178291200 S false).2 ≤ 2 * M_E14 := by decide

private lemma q0_pure_val :
    ((biasPurePowM2M 87178291200 S false).2 : Int) = (wM14.getD 0 0 : Int) * (S : Int) + (M_E14 : Int) := by decide

private lemma finishM2M1Packed_eq_some {rMax : Nat}
    {pA pB : Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat}
    {res : List Iv} (h : finishM2M1Packed rMax pA pB = some res) :
    pA.1 = 0 ∧ pB.1 = 0 ∧
    res = unpackM2M1Nat rMax (Nat.mul pA.2.1 pB.2.1)
      pA.2.2.1 pA.2.2.2.1 pA.2.2.2.2.1 pA.2.2.2.2.2.1 pA.2.2.2.2.2.2.1 pA.2.2.2.2.2.2.2.1 pA.2.2.2.2.2.2.2.2.1
      pA.2.2.2.2.2.2.2.2.2.1 pA.2.2.2.2.2.2.2.2.2.2.1 pA.2.2.2.2.2.2.2.2.2.2.2.1 pA.2.2.2.2.2.2.2.2.2.2.2.2.1
      pA.2.2.2.2.2.2.2.2.2.2.2.2.2.1 pA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 pA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 pA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      pB.2.2.1 pB.2.2.2.1 pB.2.2.2.2.1 pB.2.2.2.2.2.1 pB.2.2.2.2.2.2.1 pB.2.2.2.2.2.2.2.1 pB.2.2.2.2.2.2.2.2.1
      pB.2.2.2.2.2.2.2.2.2.1 pB.2.2.2.2.2.2.2.2.2.2.1 pB.2.2.2.2.2.2.2.2.2.2.2.1 pB.2.2.2.2.2.2.2.2.2.2.2.2.1
      pB.2.2.2.2.2.2.2.2.2.2.2.2.2.1 pB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 pB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 pB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 := by
  unfold finishM2M1Packed at h
  cases hbad : Nat.beq (Nat.add pA.1 pB.1) 0 with
  | false => rw [hbad] at h; cases h
  | true =>
    rw [hbad] at h
    have ⟨hA, hB⟩ := nat_add_eq0_m (Nat.eq_of_beq_eq_true hbad)
    exact ⟨hA, hB, (Option.some.inj h).symm⟩

private lemma match_bool_eq_some {α : Type} {b : Bool} {x : Option α} {v : α}
    (h : (match b with | false => none | true => x) = some v) : b = true ∧ x = some v := by
  cases b with
  | false => cases h
  | true => exact ⟨rfl, h⟩

private theorem packPurePowM2M14_spec {δ : ℝ} {d1 : Nat} {negD : Bool}
    (hd1_le : |δ| ≤ 1) (hδSgn : δ = if negD then -|δ| else |δ|)
    (hd1L : (d1 : ℝ) ≤ (S : ℝ) * |δ|) (hd1E : (S : ℝ) * |δ| - (d1 : ℝ) ≤ 1)
    (hbadA : (packPurePowM2M14 d1 negD).1 = 0) :
    ∃ (as : List Nat) (cA : ℕ → Int),
      as.length = 15 ∧
      (packPurePowM2M14 d1 negD).2.1 = packBase B_E14 as ∧
      (∀ k < 15, (tupleSums (packPurePowM2M14 d1 negD)).getD k 0 = ∑ r ∈ Finset.range (k + 1), as.getD r 0) ∧
      (∀ i < 15, |(S : ℝ) * δ ^ i - (cA i : ℝ)| ≤ 28) ∧
      (∀ i < 15, as.getD i 0 ≤ 2 * M_E14) ∧
      (∀ i < 15, (as.getD i 0 : Int) = (wM14.getD i 0 : Int) * cA i + (M_E14 : Int)) := by
  have ha1 : (d1 : ℝ) ≤ (S : ℝ) * |δ| ^ 1 ∧ (S : ℝ) * |δ| ^ 1 - (d1 : ℝ) ≤ 2 * ((1 : ℕ) : ℝ) := by
    rw [pow_one]; push_cast; exact ⟨hd1L, by linarith⟩
  have ha2 := m2m1_pow_step (abs_nonneg δ) hd1_le hd1L hd1E ha1
  have ha3 := m2m1_pow_step (abs_nonneg δ) hd1_le hd1L hd1E ha2
  have ha4 := m2m1_pow_step (abs_nonneg δ) hd1_le hd1L hd1E ha3
  have ha5 := m2m1_pow_step (abs_nonneg δ) hd1_le hd1L hd1E ha4
  have ha6 := m2m1_pow_step (abs_nonneg δ) hd1_le hd1L hd1E ha5
  have ha7 := m2m1_pow_step (abs_nonneg δ) hd1_le hd1L hd1E ha6
  have ha8 := m2m1_pow_step (abs_nonneg δ) hd1_le hd1L hd1E ha7
  have ha9 := m2m1_pow_step (abs_nonneg δ) hd1_le hd1L hd1E ha8
  have ha10 := m2m1_pow_step (abs_nonneg δ) hd1_le hd1L hd1E ha9
  have ha11 := m2m1_pow_step (abs_nonneg δ) hd1_le hd1L hd1E ha10
  have ha12 := m2m1_pow_step (abs_nonneg δ) hd1_le hd1L hd1E ha11
  have ha13 := m2m1_pow_step (abs_nonneg δ) hd1_le hd1L hd1E ha12
  have ha14 := m2m1_pow_step (abs_nonneg δ) hd1_le hd1L hd1E ha13
  set a2 := mulFloorS d1 d1; set a3 := mulFloorS a2 d1; set a4 := mulFloorS a3 d1
  set a5 := mulFloorS a4 d1; set a6 := mulFloorS a5 d1; set a7 := mulFloorS a6 d1
  set a8 := mulFloorS a7 d1; set a9 := mulFloorS a8 d1; set a10 := mulFloorS a9 d1
  set a11 := mulFloorS a10 d1; set a12 := mulFloorS a11 d1; set a13 := mulFloorS a12 d1; set a14 := mulFloorS a13 d1
  let aArr : ℕ → Nat := fun i => match i with
    | 0 => S | 1 => d1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5 | 6 => a6 | 7 => a7
    | 8 => a8 | 9 => a9 | 10 => a10 | 11 => a11 | 12 => a12 | 13 => a13 | 14 => a14 | _ => 0
  let cA : ℕ → Int := fun i => if i % 2 = 0 then (aArr i : Int) else if negD then -(aArr i : Int) else (aArr i : Int)
  set q0 := biasPurePowM2M 87178291200 S false; set q1 := biasPurePowM2M 87178291200 d1 negD
  set q2 := biasPurePowM2M 43589145600 a2 false; set q3 := biasPurePowM2M 14529715200 a3 negD
  set q4 := biasPurePowM2M 3632428800 a4 false; set q5 := biasPurePowM2M 726485760 a5 negD
  set q6 := biasPurePowM2M 121080960 a6 false; set q7 := biasPurePowM2M 17297280 a7 negD
  set q8 := biasPurePowM2M 2162160 a8 false; set q9 := biasPurePowM2M 240240 a9 negD
  set q10 := biasPurePowM2M 24024 a10 false; set q11 := biasPurePowM2M 2184 a11 negD
  set q12 := biasPurePowM2M 182 a12 false; set q13 := biasPurePowM2M 14 a13 negD
  set q14 := biasPurePowM2M 1 a14 false
  have hEq : packPurePowM2M14 d1 negD = pack14Tuple q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 := rfl
  obtain ⟨hpEq, hsEq⟩ := pack14Tuple_props q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14
  rw [← hEq] at hpEq hsEq
  rw [hEq] at hbadA; dsimp only [pack14Tuple, pack14TupleB] at hbadA
  obtain ⟨_, hbadA⟩ := nat_add_eq0_m hbadA; obtain ⟨ha1b, hbadA⟩ := nat_add_eq0_m hbadA
  obtain ⟨ha2b, hbadA⟩ := nat_add_eq0_m hbadA; obtain ⟨ha3b, hbadA⟩ := nat_add_eq0_m hbadA
  obtain ⟨ha4b, hbadA⟩ := nat_add_eq0_m hbadA; obtain ⟨ha5b, hbadA⟩ := nat_add_eq0_m hbadA
  obtain ⟨ha6b, hbadA⟩ := nat_add_eq0_m hbadA; obtain ⟨ha7b, hbadA⟩ := nat_add_eq0_m hbadA
  obtain ⟨ha8b, hbadA⟩ := nat_add_eq0_m hbadA; obtain ⟨ha9b, hbadA⟩ := nat_add_eq0_m hbadA
  obtain ⟨ha10b, hbadA⟩ := nat_add_eq0_m hbadA; obtain ⟨ha11b, hbadA⟩ := nat_add_eq0_m hbadA
  obtain ⟨ha12b, hbadA⟩ := nat_add_eq0_m hbadA; obtain ⟨ha13b, ha14b⟩ := nat_add_eq0_m hbadA
  refine ⟨[q0.2, q1.2, q2.2, q3.2, q4.2, q5.2, q6.2, q7.2, q8.2, q9.2, q10.2, q11.2, q12.2, q13.2, q14.2], cA, rfl, hpEq, hsEq, ?_, ?_, ?_⟩
  · intro i hi; interval_cases i
    · exact m2m1_sgn_pow_err hδSgn 0 S (by simp) (by simp)
    · exact m2m1_sgn_pow_err hδSgn 1 d1 ha1.1 (ha1.2.trans (by norm_num))
    · exact m2m1_sgn_pow_err hδSgn 2 a2 ha2.1 (ha2.2.trans (by norm_num))
    · exact m2m1_sgn_pow_err hδSgn 3 a3 ha3.1 (ha3.2.trans (by norm_num))
    · exact m2m1_sgn_pow_err hδSgn 4 a4 ha4.1 (ha4.2.trans (by norm_num))
    · exact m2m1_sgn_pow_err hδSgn 5 a5 ha5.1 (ha5.2.trans (by norm_num))
    · exact m2m1_sgn_pow_err hδSgn 6 a6 ha6.1 (ha6.2.trans (by norm_num))
    · exact m2m1_sgn_pow_err hδSgn 7 a7 ha7.1 (ha7.2.trans (by norm_num))
    · exact m2m1_sgn_pow_err hδSgn 8 a8 ha8.1 (ha8.2.trans (by norm_num))
    · exact m2m1_sgn_pow_err hδSgn 9 a9 ha9.1 (ha9.2.trans (by norm_num))
    · exact m2m1_sgn_pow_err hδSgn 10 a10 ha10.1 (ha10.2.trans (by norm_num))
    · exact m2m1_sgn_pow_err hδSgn 11 a11 ha11.1 (ha11.2.trans (by norm_num))
    · exact m2m1_sgn_pow_err hδSgn 12 a12 ha12.1 (ha12.2.trans (by norm_num))
    · exact m2m1_sgn_pow_err hδSgn 13 a13 ha13.1 (ha13.2.trans (by norm_num))
    · exact m2m1_sgn_pow_err hδSgn 14 a14 ha14.1 (ha14.2.trans (by norm_num))
  · intro i hi; interval_cases i
    · simp only [List.getD_cons_zero]; exact q0_pure_le
    · exact (biasPurePowM2M_spec ha1b).2
    · exact (biasPurePowM2M_spec ha2b).2
    · exact (biasPurePowM2M_spec ha3b).2
    · exact (biasPurePowM2M_spec ha4b).2
    · exact (biasPurePowM2M_spec ha5b).2
    · exact (biasPurePowM2M_spec ha6b).2
    · exact (biasPurePowM2M_spec ha7b).2
    · exact (biasPurePowM2M_spec ha8b).2
    · exact (biasPurePowM2M_spec ha9b).2
    · exact (biasPurePowM2M_spec ha10b).2
    · exact (biasPurePowM2M_spec ha11b).2
    · exact (biasPurePowM2M_spec ha12b).2
    · exact (biasPurePowM2M_spec ha13b).2
    · exact (biasPurePowM2M_spec ha14b).2
  · intro i hi; interval_cases i
    · simp only [List.getD_cons_zero, cA, aArr, ↓reduceIte]; exact q0_pure_val
    · exact (biasPurePowM2M_spec ha1b).1
    · exact (biasPurePowM2M_spec ha2b).1
    · exact (biasPurePowM2M_spec ha3b).1
    · exact (biasPurePowM2M_spec ha4b).1
    · exact (biasPurePowM2M_spec ha5b).1
    · exact (biasPurePowM2M_spec ha6b).1
    · exact (biasPurePowM2M_spec ha7b).1
    · exact (biasPurePowM2M_spec ha8b).1
    · exact (biasPurePowM2M_spec ha9b).1
    · exact (biasPurePowM2M_spec ha10b).1
    · exact (biasPurePowM2M_spec ha11b).1
    · exact (biasPurePowM2M_spec ha12b).1
    · exact (biasPurePowM2M_spec ha13b).1
    · exact (biasPurePowM2M_spec ha14b).1

private theorem packMidM2M14_spec {σ : ℝ} {s1 rMax : Nat} {fc : ℕ → ℝ}
    (mr0 mr1 mr2 mr3 mr4 mr5 mr6 mr7 mr8 mr9 mr10 mr11 mr12 mr13 mr14 : Bool × Nat × Nat)
    (hσ0 : 0 ≤ σ) (hs1_le : σ ≤ 1)
    (hs1L : (s1 : ℝ) ≤ (S : ℝ) * σ) (hs1E : (S : ℝ) * σ - (s1 : ℝ) ≤ 1)
    (hfc_mr : ∀ j < 15, |(S : ℝ) * fc j - (mrVal ([mr0, mr1, mr2, mr3, mr4, mr5, mr6, mr7, mr8, mr9, mr10, mr11, mr12, mr13, mr14].getD j (false, 0, 0)) : ℝ)| ≤ (rMax : ℝ) ∧ |fc j| ≤ 2)
    (hbadB : (packMidM2M14 s1 mr0 mr1 mr2 mr3 mr4 mr5 mr6 mr7 mr8 mr9 mr10 mr11 mr12 mr13 mr14).1 = 0) :
    ∃ (bs : List Nat) (cB : ℕ → Int),
      bs.length = 15 ∧
      (packMidM2M14 s1 mr0 mr1 mr2 mr3 mr4 mr5 mr6 mr7 mr8 mr9 mr10 mr11 mr12 mr13 mr14).2.1 = packBase B_E14 bs ∧
      (∀ k < 15, (tupleSums (packMidM2M14 s1 mr0 mr1 mr2 mr3 mr4 mr5 mr6 mr7 mr8 mr9 mr10 mr11 mr12 mr13 mr14)).getD k 0 = ∑ s ∈ Finset.range (k + 1), bs.getD s 0) ∧
      (∀ j < 15, |(S : ℝ) * (σ ^ j * fc j) - (cB j : ℝ)| ≤ σ ^ j * (rMax : ℝ) + 57) ∧
      (∀ j < 15, bs.getD j 0 ≤ 2 * M_E14) ∧
      (∀ j < 15, (bs.getD j 0 : Int) = (wM14.getD j 0 : Int) * cB j + (M_E14 : Int)) := by
  have hb1 : (s1 : ℝ) ≤ (S : ℝ) * σ ^ 1 ∧ (S : ℝ) * σ ^ 1 - (s1 : ℝ) ≤ 2 * ((1 : ℕ) : ℝ) := by
    rw [pow_one]; push_cast; exact ⟨hs1L, by linarith⟩
  have hb2 := m2m1_pow_step hσ0 hs1_le hs1L hs1E hb1
  have hb3 := m2m1_pow_step hσ0 hs1_le hs1L hs1E hb2
  have hb4 := m2m1_pow_step hσ0 hs1_le hs1L hs1E hb3
  have hb5 := m2m1_pow_step hσ0 hs1_le hs1L hs1E hb4
  have hb6 := m2m1_pow_step hσ0 hs1_le hs1L hs1E hb5
  have hb7 := m2m1_pow_step hσ0 hs1_le hs1L hs1E hb6
  have hb8 := m2m1_pow_step hσ0 hs1_le hs1L hs1E hb7
  have hb9 := m2m1_pow_step hσ0 hs1_le hs1L hs1E hb8
  have hb10 := m2m1_pow_step hσ0 hs1_le hs1L hs1E hb9
  have hb11 := m2m1_pow_step hσ0 hs1_le hs1L hs1E hb10
  have hb12 := m2m1_pow_step hσ0 hs1_le hs1L hs1E hb11
  have hb13 := m2m1_pow_step hσ0 hs1_le hs1L hs1E hb12
  have hb14 := m2m1_pow_step hσ0 hs1_le hs1L hs1E hb13
  set b2 := mulFloorS s1 s1; set b3 := mulFloorS b2 s1; set b4 := mulFloorS b3 s1
  set b5 := mulFloorS b4 s1; set b6 := mulFloorS b5 s1; set b7 := mulFloorS b6 s1
  set b8 := mulFloorS b7 s1; set b9 := mulFloorS b8 s1; set b10 := mulFloorS b9 s1
  set b11 := mulFloorS b10 s1; set b12 := mulFloorS b11 s1; set b13 := mulFloorS b12 s1; set b14 := mulFloorS b13 s1
  let bArr : ℕ → Nat := fun j => match j with
    | 0 => S | 1 => s1 | 2 => b2 | 3 => b3 | 4 => b4 | 5 => b5 | 6 => b6 | 7 => b7
    | 8 => b8 | 9 => b9 | 10 => b10 | 11 => b11 | 12 => b12 | 13 => b13 | 14 => b14 | _ => 0
  let mrList : List (Bool × Nat × Nat) := [mr0, mr1, mr2, mr3, mr4, mr5, mr6, mr7, mr8, mr9, mr10, mr11, mr12, mr13, mr14]
  let cB : ℕ → Int := fun j => if j = 0 then mrVal mr0 else scaledMidVal (bArr j) (mrList.getD j (false, 0, 0))
  set q0 := biasMid0M2M 87178291200 mr0; set q1 := biasMidScaledM2M 87178291200 s1 mr1
  set q2 := biasMidScaledM2M 43589145600 b2 mr2; set q3 := biasMidScaledM2M 14529715200 b3 mr3
  set q4 := biasMidScaledM2M 3632428800 b4 mr4; set q5 := biasMidScaledM2M 726485760 b5 mr5
  set q6 := biasMidScaledM2M 121080960 b6 mr6; set q7 := biasMidScaledM2M 17297280 b7 mr7
  set q8 := biasMidScaledM2M 2162160 b8 mr8; set q9 := biasMidScaledM2M 240240 b9 mr9
  set q10 := biasMidScaledM2M 24024 b10 mr10; set q11 := biasMidScaledM2M 2184 b11 mr11
  set q12 := biasMidScaledM2M 182 b12 mr12; set q13 := biasMidScaledM2M 14 b13 mr13
  set q14 := biasMidScaledM2M 1 b14 mr14
  have hEq : packMidM2M14 s1 mr0 mr1 mr2 mr3 mr4 mr5 mr6 mr7 mr8 mr9 mr10 mr11 mr12 mr13 mr14 =
      pack14Tuple q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 := rfl
  obtain ⟨hpEq, hsEq⟩ := pack14Tuple_props q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14
  rw [← hEq] at hpEq hsEq
  rw [hEq] at hbadB; dsimp only [pack14Tuple, pack14TupleB] at hbadB
  obtain ⟨hb0, hbadB⟩ := nat_add_eq0_m hbadB; obtain ⟨hb1b, hbadB⟩ := nat_add_eq0_m hbadB
  obtain ⟨hb2b, hbadB⟩ := nat_add_eq0_m hbadB; obtain ⟨hb3b, hbadB⟩ := nat_add_eq0_m hbadB
  obtain ⟨hb4b, hbadB⟩ := nat_add_eq0_m hbadB; obtain ⟨hb5b, hbadB⟩ := nat_add_eq0_m hbadB
  obtain ⟨hb6b, hbadB⟩ := nat_add_eq0_m hbadB; obtain ⟨hb7b, hbadB⟩ := nat_add_eq0_m hbadB
  obtain ⟨hb8b, hbadB⟩ := nat_add_eq0_m hbadB; obtain ⟨hb9b, hbadB⟩ := nat_add_eq0_m hbadB
  obtain ⟨hb10b, hbadB⟩ := nat_add_eq0_m hbadB; obtain ⟨hb11b, hbadB⟩ := nat_add_eq0_m hbadB
  obtain ⟨hb12b, hbadB⟩ := nat_add_eq0_m hbadB; obtain ⟨hb13b, hb14b⟩ := nat_add_eq0_m hbadB
  refine ⟨[q0.2, q1.2, q2.2, q3.2, q4.2, q5.2, q6.2, q7.2, q8.2, q9.2, q10.2, q11.2, q12.2, q13.2, q14.2], cB, rfl, hpEq, hsEq, ?_, ?_, ?_⟩
  · intro j hj
    have ⟨hmrj, hf2j⟩ := hfc_mr j hj
    interval_cases j
    · simp only [cB, ↓reduceIte, pow_zero, one_mul]
      exact (show |(S : ℝ) * fc 0 - (mrVal mr0 : ℝ)| ≤ (rMax : ℝ) from hmrj).trans (by linarith)
    · exact scaledMid_err (pow_nonneg hσ0 1) (pow_le_one₀ hσ0 hs1_le) hf2j hb1.1 (hb1.2.trans (by norm_num)) hmrj
    · exact scaledMid_err (pow_nonneg hσ0 2) (pow_le_one₀ hσ0 hs1_le) hf2j hb2.1 (hb2.2.trans (by norm_num)) hmrj
    · exact scaledMid_err (pow_nonneg hσ0 3) (pow_le_one₀ hσ0 hs1_le) hf2j hb3.1 (hb3.2.trans (by norm_num)) hmrj
    · exact scaledMid_err (pow_nonneg hσ0 4) (pow_le_one₀ hσ0 hs1_le) hf2j hb4.1 (hb4.2.trans (by norm_num)) hmrj
    · exact scaledMid_err (pow_nonneg hσ0 5) (pow_le_one₀ hσ0 hs1_le) hf2j hb5.1 (hb5.2.trans (by norm_num)) hmrj
    · exact scaledMid_err (pow_nonneg hσ0 6) (pow_le_one₀ hσ0 hs1_le) hf2j hb6.1 (hb6.2.trans (by norm_num)) hmrj
    · exact scaledMid_err (pow_nonneg hσ0 7) (pow_le_one₀ hσ0 hs1_le) hf2j hb7.1 (hb7.2.trans (by norm_num)) hmrj
    · exact scaledMid_err (pow_nonneg hσ0 8) (pow_le_one₀ hσ0 hs1_le) hf2j hb8.1 (hb8.2.trans (by norm_num)) hmrj
    · exact scaledMid_err (pow_nonneg hσ0 9) (pow_le_one₀ hσ0 hs1_le) hf2j hb9.1 (hb9.2.trans (by norm_num)) hmrj
    · exact scaledMid_err (pow_nonneg hσ0 10) (pow_le_one₀ hσ0 hs1_le) hf2j hb10.1 (hb10.2.trans (by norm_num)) hmrj
    · exact scaledMid_err (pow_nonneg hσ0 11) (pow_le_one₀ hσ0 hs1_le) hf2j hb11.1 (hb11.2.trans (by norm_num)) hmrj
    · exact scaledMid_err (pow_nonneg hσ0 12) (pow_le_one₀ hσ0 hs1_le) hf2j hb12.1 (hb12.2.trans (by norm_num)) hmrj
    · exact scaledMid_err (pow_nonneg hσ0 13) (pow_le_one₀ hσ0 hs1_le) hf2j hb13.1 (hb13.2.trans (by norm_num)) hmrj
    · exact scaledMid_err (pow_nonneg hσ0 14) (pow_le_one₀ hσ0 hs1_le) hf2j hb14.1 (hb14.2.trans (by norm_num)) hmrj
  · intro j hj; interval_cases j
    · exact (biasMid0M2M_spec hb0).2
    · exact (biasMidScaledM2M_spec hb1b).2
    · exact (biasMidScaledM2M_spec hb2b).2
    · exact (biasMidScaledM2M_spec hb3b).2
    · exact (biasMidScaledM2M_spec hb4b).2
    · exact (biasMidScaledM2M_spec hb5b).2
    · exact (biasMidScaledM2M_spec hb6b).2
    · exact (biasMidScaledM2M_spec hb7b).2
    · exact (biasMidScaledM2M_spec hb8b).2
    · exact (biasMidScaledM2M_spec hb9b).2
    · exact (biasMidScaledM2M_spec hb10b).2
    · exact (biasMidScaledM2M_spec hb11b).2
    · exact (biasMidScaledM2M_spec hb12b).2
    · exact (biasMidScaledM2M_spec hb13b).2
    · exact (biasMidScaledM2M_spec hb14b).2
  · intro j hj; interval_cases j
    · exact (biasMid0M2M_spec hb0).1
    · exact (biasMidScaledM2M_spec hb1b).1
    · exact (biasMidScaledM2M_spec hb2b).1
    · exact (biasMidScaledM2M_spec hb3b).1
    · exact (biasMidScaledM2M_spec hb4b).1
    · exact (biasMidScaledM2M_spec hb5b).1
    · exact (biasMidScaledM2M_spec hb6b).1
    · exact (biasMidScaledM2M_spec hb7b).1
    · exact (biasMidScaledM2M_spec hb8b).1
    · exact (biasMidScaledM2M_spec hb9b).1
    · exact (biasMidScaledM2M_spec hb10b).1
    · exact (biasMidScaledM2M_spec hb11b).1
    · exact (biasMidScaledM2M_spec hb12b).1
    · exact (biasMidScaledM2M_spec hb13b).1
    · exact (biasMidScaledM2M_spec hb14b).1

private lemma m2m1_ivMidRad_bounds {fc : ℕ → ℝ}
    (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Iv)
    (hfc : ∀ j < 15, InIv (fc j) ([x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14].getD j ivZero))
    (hmMax : maxNat (Nat.add (ivMidRad x0).2.1 (ivMidRad x0).2.2)
      (maxNat (Nat.add (ivMidRad x1).2.1 (ivMidRad x1).2.2)
      (maxNat (Nat.add (ivMidRad x2).2.1 (ivMidRad x2).2.2)
      (maxNat (Nat.add (ivMidRad x3).2.1 (ivMidRad x3).2.2)
      (maxNat (Nat.add (ivMidRad x4).2.1 (ivMidRad x4).2.2)
      (maxNat (Nat.add (ivMidRad x5).2.1 (ivMidRad x5).2.2)
      (maxNat (Nat.add (ivMidRad x6).2.1 (ivMidRad x6).2.2)
      (maxNat (Nat.add (ivMidRad x7).2.1 (ivMidRad x7).2.2)
      (maxNat (Nat.add (ivMidRad x8).2.1 (ivMidRad x8).2.2)
      (maxNat (Nat.add (ivMidRad x9).2.1 (ivMidRad x9).2.2)
      (maxNat (Nat.add (ivMidRad x10).2.1 (ivMidRad x10).2.2)
      (maxNat (Nat.add (ivMidRad x11).2.1 (ivMidRad x11).2.2)
      (maxNat (Nat.add (ivMidRad x12).2.1 (ivMidRad x12).2.2)
      (maxNat (Nat.add (ivMidRad x13).2.1 (ivMidRad x13).2.2)
        (Nat.add (ivMidRad x14).2.1 (ivMidRad x14).2.2)))))))))))))) ≤ S2_M2M) :
    let mr0 := ivMidRad x0; let mr1 := ivMidRad x1; let mr2 := ivMidRad x2
    let mr3 := ivMidRad x3; let mr4 := ivMidRad x4; let mr5 := ivMidRad x5
    let mr6 := ivMidRad x6; let mr7 := ivMidRad x7; let mr8 := ivMidRad x8
    let mr9 := ivMidRad x9; let mr10 := ivMidRad x10; let mr11 := ivMidRad x11
    let mr12 := ivMidRad x12; let mr13 := ivMidRad x13; let mr14 := ivMidRad x14
    let rMax := maxNat mr0.2.2 (maxNat mr1.2.2 (maxNat mr2.2.2 (maxNat mr3.2.2
      (maxNat mr4.2.2 (maxNat mr5.2.2 (maxNat mr6.2.2 (maxNat mr7.2.2
      (maxNat mr8.2.2 (maxNat mr9.2.2 (maxNat mr10.2.2 (maxNat mr11.2.2
      (maxNat mr12.2.2 (maxNat mr13.2.2 mr14.2.2)))))))))))))
    ∀ j < 15, |(S : ℝ) * fc j - (mrVal ([mr0, mr1, mr2, mr3, mr4, mr5, mr6, mr7, mr8, mr9, mr10, mr11, mr12, mr13, mr14].getD j (false, 0, 0)) : ℝ)| ≤ (rMax : ℝ) ∧ |fc j| ≤ 2 := by
  dsimp only
  set mr0 := ivMidRad x0; set mr1 := ivMidRad x1; set mr2 := ivMidRad x2
  set mr3 := ivMidRad x3; set mr4 := ivMidRad x4; set mr5 := ivMidRad x5
  set mr6 := ivMidRad x6; set mr7 := ivMidRad x7; set mr8 := ivMidRad x8
  set mr9 := ivMidRad x9; set mr10 := ivMidRad x10; set mr11 := ivMidRad x11
  set mr12 := ivMidRad x12; set mr13 := ivMidRad x13; set mr14 := ivMidRad x14
  set rMax := maxNat mr0.2.2 (maxNat mr1.2.2 (maxNat mr2.2.2 (maxNat mr3.2.2
    (maxNat mr4.2.2 (maxNat mr5.2.2 (maxNat mr6.2.2 (maxNat mr7.2.2
    (maxNat mr8.2.2 (maxNat mr9.2.2 (maxNat mr10.2.2 (maxNat mr11.2.2
    (maxNat mr12.2.2 (maxNat mr13.2.2 mr14.2.2)))))))))))))
  have ⟨hr0, hr⟩ := maxNat_split_m (le_refl rMax); have ⟨hr1, hr⟩ := maxNat_split_m hr
  have ⟨hr2, hr⟩ := maxNat_split_m hr; have ⟨hr3, hr⟩ := maxNat_split_m hr
  have ⟨hr4, hr⟩ := maxNat_split_m hr; have ⟨hr5, hr⟩ := maxNat_split_m hr
  have ⟨hr6, hr⟩ := maxNat_split_m hr; have ⟨hr7, hr⟩ := maxNat_split_m hr
  have ⟨hr8, hr⟩ := maxNat_split_m hr; have ⟨hr9, hr⟩ := maxNat_split_m hr
  have ⟨hr10, hr⟩ := maxNat_split_m hr; have ⟨hr11, hr⟩ := maxNat_split_m hr
  have ⟨hr12, hr⟩ := maxNat_split_m hr; have ⟨hr13, hr14⟩ := maxNat_split_m hr
  have ⟨hm0, hm⟩ := maxNat_split_m hmMax; have ⟨hm1, hm⟩ := maxNat_split_m hm
  have ⟨hm2, hm⟩ := maxNat_split_m hm; have ⟨hm3, hm⟩ := maxNat_split_m hm
  have ⟨hm4, hm⟩ := maxNat_split_m hm; have ⟨hm5, hm⟩ := maxNat_split_m hm
  have ⟨hm6, hm⟩ := maxNat_split_m hm; have ⟨hm7, hm⟩ := maxNat_split_m hm
  have ⟨hm8, hm⟩ := maxNat_split_m hm; have ⟨hm9, hm⟩ := maxNat_split_m hm
  have ⟨hm10, hm⟩ := maxNat_split_m hm; have ⟨hm11, hm⟩ := maxNat_split_m hm
  have ⟨hm12, hm⟩ := maxNat_split_m hm; have ⟨hm13, hm14⟩ := maxNat_split_m hm
  have hS2R : (S2_M2M : ℝ) = 2 * (S : ℝ) := by unfold S2_M2M; change ((2 * S : ℕ) : ℝ) = _; push_cast; rfl
  intro j hj
  have hmk : ∀ (iv : Iv), InIv (fc j) iv → [mr0, mr1, mr2, mr3, mr4, mr5, mr6, mr7, mr8, mr9, mr10, mr11, mr12, mr13, mr14].getD j (false, 0, 0) = ivMidRad iv →
      (ivMidRad iv).2.2 ≤ rMax → Nat.add (ivMidRad iv).2.1 (ivMidRad iv).2.2 ≤ S2_M2M →
      |(S : ℝ) * fc j - (mrVal ([mr0, mr1, mr2, mr3, mr4, mr5, mr6, mr7, mr8, mr9, mr10, mr11, mr12, mr13, mr14].getD j (false, 0, 0)) : ℝ)| ≤ (rMax : ℝ) ∧ |fc j| ≤ 2 := by
    intro iv hiv heq hrr hmm
    have hsp := ivMidRad_spec hiv
    rw [heq]
    exact ⟨hsp.1.trans (Nat.cast_le.mpr hrr), by
      have h2 := hsp.2
      have hleS : (((ivMidRad iv).2.1 + (ivMidRad iv).2.2 : ℕ) : ℝ) ≤ 2 * (S : ℝ) := by
        rw [← hS2R]; exact_mod_cast hmm
      nlinarith only [h2, hleS, Sr_pos]⟩
  interval_cases j
  · exact hmk x0 (hfc 0 (by omega)) rfl hr0 hm0
  · exact hmk x1 (hfc 1 (by omega)) rfl hr1 hm1
  · exact hmk x2 (hfc 2 (by omega)) rfl hr2 hm2
  · exact hmk x3 (hfc 3 (by omega)) rfl hr3 hm3
  · exact hmk x4 (hfc 4 (by omega)) rfl hr4 hm4
  · exact hmk x5 (hfc 5 (by omega)) rfl hr5 hm5
  · exact hmk x6 (hfc 6 (by omega)) rfl hr6 hm6
  · exact hmk x7 (hfc 7 (by omega)) rfl hr7 hm7
  · exact hmk x8 (hfc 8 (by omega)) rfl hr8 hm8
  · exact hmk x9 (hfc 9 (by omega)) rfl hr9 hm9
  · exact hmk x10 (hfc 10 (by omega)) rfl hr10 hm10
  · exact hmk x11 (hfc 11 (by omega)) rfl hr11 hm11
  · exact hmk x12 (hfc 12 (by omega)) rfl hr12 hm12
  · exact hmk x13 (hfc 13 (by omega)) rfl hr13 hm13
  · exact hmk x14 (hfc 14 (by omega)) rfl hr14 hm14

theorem m2mCore1Nat_spec {δ σ : ℝ} {d1 s1 : Nat} {negD : Bool} {cM res : List Iv} {fc : ℕ → ℝ}
    (hσ0 : 0 ≤ σ) (hsum1 : |δ| + σ ≤ 1)
    (hδSgn : δ = if negD then -|δ| else |δ|)
    (hd1L : (d1 : ℝ) ≤ (S : ℝ) * |δ|) (hd1E : (S : ℝ) * |δ| - (d1 : ℝ) ≤ 1)
    (hs1L : (s1 : ℝ) ≤ (S : ℝ) * σ) (hs1E : (S : ℝ) * σ - (s1 : ℝ) ≤ 1)
    (hcLen : cM.length = 15)
    (hfc : ∀ j < 15, InIv (fc j) (cM.getD j ivZero))
    (hres : m2mCore1Nat d1 s1 negD cM = some res) :
    res.length = 15 ∧
    ∀ k < 15, InIv (∑ j ∈ Finset.range (k + 1), ((Nat.choose k j : ℕ) : ℝ) * (δ ^ (k - j) * (σ ^ j * fc j)))
      (res.getD k ivZero) := by
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, rfl⟩ := list_eq_15 hcLen
  unfold m2mCore1Nat at hres; dsimp only at hres
  set mr0 := ivMidRad x0; set mr1 := ivMidRad x1; set mr2 := ivMidRad x2
  set mr3 := ivMidRad x3; set mr4 := ivMidRad x4; set mr5 := ivMidRad x5
  set mr6 := ivMidRad x6; set mr7 := ivMidRad x7; set mr8 := ivMidRad x8
  set mr9 := ivMidRad x9; set mr10 := ivMidRad x10; set mr11 := ivMidRad x11
  set mr12 := ivMidRad x12; set mr13 := ivMidRad x13; set mr14 := ivMidRad x14
  set rMax := maxNat mr0.2.2 (maxNat mr1.2.2 (maxNat mr2.2.2 (maxNat mr3.2.2
    (maxNat mr4.2.2 (maxNat mr5.2.2 (maxNat mr6.2.2 (maxNat mr7.2.2
    (maxNat mr8.2.2 (maxNat mr9.2.2 (maxNat mr10.2.2 (maxNat mr11.2.2
    (maxNat mr12.2.2 (maxNat mr13.2.2 mr14.2.2)))))))))))))
  set mMax := maxNat (Nat.add mr0.2.1 mr0.2.2) (maxNat (Nat.add mr1.2.1 mr1.2.2)
    (maxNat (Nat.add mr2.2.1 mr2.2.2) (maxNat (Nat.add mr3.2.1 mr3.2.2)
    (maxNat (Nat.add mr4.2.1 mr4.2.2) (maxNat (Nat.add mr5.2.1 mr5.2.2)
    (maxNat (Nat.add mr6.2.1 mr6.2.2) (maxNat (Nat.add mr7.2.1 mr7.2.2)
    (maxNat (Nat.add mr8.2.1 mr8.2.2) (maxNat (Nat.add mr9.2.1 mr9.2.2)
    (maxNat (Nat.add mr10.2.1 mr10.2.2) (maxNat (Nat.add mr11.2.1 mr11.2.2)
    (maxNat (Nat.add mr12.2.1 mr12.2.2) (maxNat (Nat.add mr13.2.1 mr13.2.2)
      (Nat.add mr14.2.1 mr14.2.2))))))))))))))
  obtain ⟨hg, hfin⟩ := match_bool_eq_some hres
  simp only [Bool.and_eq_true] at hg
  have hmMax : mMax ≤ S2_M2M := Nat.ble_eq.mp hg.1
  have hrGuard : Nat.mul 28 (Nat.add rMax 57) ≤ S := Nat.ble_eq.mp hg.2
  set pA := packPurePowM2M14 d1 negD
  set pB := packMidM2M14 s1 mr0 mr1 mr2 mr3 mr4 mr5 mr6 mr7 mr8 mr9 mr10 mr11 mr12 mr13 mr14
  obtain ⟨hbadA, hbadB, hresEq⟩ := finishM2M1Packed_eq_some hfin
  rw [hresEq]
  have hd1_le : |δ| ≤ 1 := by linarith
  have hs1_le : σ ≤ 1 := by linarith [abs_nonneg δ]
  have hfc_mr := m2m1_ivMidRad_bounds x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 hfc hmMax
  obtain ⟨as, cA, haLen, hpAEq, hsA, hXe, haBnd, haVal⟩ :=
    packPurePowM2M14_spec hd1_le hδSgn hd1L hd1E hbadA
  obtain ⟨bs, cB, hbLen, hpBEq, hsB, hYe, hbBnd, hbVal⟩ :=
    packMidM2M14_spec mr0 mr1 mr2 mr3 mr4 mr5 mr6 mr7 mr8 mr9 mr10 mr11 mr12 mr13 mr14 hσ0 hs1_le hs1L hs1E hfc_mr hbadB
  exact unpackM2M1Nat_spec
    pA.2.2.1 pA.2.2.2.1 pA.2.2.2.2.1 pA.2.2.2.2.2.1 pA.2.2.2.2.2.2.1 pA.2.2.2.2.2.2.2.1 pA.2.2.2.2.2.2.2.2.1
    pA.2.2.2.2.2.2.2.2.2.1 pA.2.2.2.2.2.2.2.2.2.2.1 pA.2.2.2.2.2.2.2.2.2.2.2.1 pA.2.2.2.2.2.2.2.2.2.2.2.2.1
    pA.2.2.2.2.2.2.2.2.2.2.2.2.2.1 pA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 pA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 pA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    pB.2.2.1 pB.2.2.2.1 pB.2.2.2.2.1 pB.2.2.2.2.2.1 pB.2.2.2.2.2.2.1 pB.2.2.2.2.2.2.2.1 pB.2.2.2.2.2.2.2.2.1
    pB.2.2.2.2.2.2.2.2.2.1 pB.2.2.2.2.2.2.2.2.2.2.1 pB.2.2.2.2.2.2.2.2.2.2.2.1 pB.2.2.2.2.2.2.2.2.2.2.2.2.1
    pB.2.2.2.2.2.2.2.2.2.2.2.2.2.1 pB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 pB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 pB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    hσ0 hsum1 hrGuard haLen hbLen (by rw [hpAEq, hpBEq])
    (fun j hj => (hfc_mr j hj).2) hXe hYe haBnd hbBnd haVal hbVal hsA hsB

theorem m2mChildContrib1NatOpt_spec {mP hP mC hC : Int} {cM res : List Iv} {fc : ℕ → ℝ}
    (hhP : 0 < hP) (hhC : 0 < hC) (hcLen : cM.length = 15)
    (hfc : ∀ r < 15, InIv (fc r) (cM.getD r ivZero))
    (hres : m2mChildContrib1NatOpt mP hP mC hC cM = some res) :
    res.length = 15 ∧
    ∀ r < 15, InIv (∑ j ∈ Finset.range (r + 1), ((Nat.choose r j : ℕ) : ℝ) *
        ((((mC : ℝ) / S - (mP : ℝ) / S) / ((hP : ℝ) / S)) ^ (r - j) *
         ((((hC : ℝ) / S) / ((hP : ℝ) / S)) ^ j * fc j)))
      (res.getD r ivZero) := by
  cases hP with
  | negSucc _ => omega
  | ofNat hPN =>
    cases hC with
    | negSucc _ => omega
    | ofNat hCN =>
      have hhPN : 0 < hPN := Int.ofNat_lt.mp hhP
      have hhPNR : (0 : ℝ) < (hPN : ℝ) := Nat.cast_pos.mpr hhPN
      unfold m2mChildContrib1NatOpt at hres; dsimp only at hres
      have hne0 : Nat.beq hPN 0 = false := by cases hPN with | zero => omega | succ _ => rfl
      rw [hne0] at hres; dsimp only at hres
      have hsigEq : ((Int.ofNat hCN : Int) : ℝ) / S / (((Int.ofNat hPN : Int) : ℝ) / S) = (hCN : ℝ) / (hPN : ℝ) := by
        simp; field_simp [Sr_pos.ne']
      cases hsub : Int.sub mC mP with
      | ofNat v =>
        rw [hsub] at hres; dsimp only at hres
        cases hle : Nat.ble (Nat.add v hCN) hPN with
        | false => rw [hle] at hres; cases hres
        | true =>
          rw [hle] at hres; dsimp only at hres
          have hsumN : v + hCN ≤ hPN := Nat.ble_eq.mp hle
          have hdel : ((mC : ℝ) / S - (mP : ℝ) / S) / (((Int.ofNat hPN : Int) : ℝ) / S) = (v : ℝ) / (hPN : ℝ) := by
            have hR : (mC : ℝ) - (mP : ℝ) = (v : ℝ) := by exact_mod_cast (show mC - mP = (v : Int) from hsub)
            rw [← sub_div, hR]; simp; field_simp [Sr_pos.ne']
          have hrD := m2m1_ratio_err hhPN (by omega : v ≤ hPN)
          have hrS := m2m1_ratio_err hhPN (by omega : hCN ≤ hPN)
          have hsumR : |(v : ℝ) / (hPN : ℝ)| + (hCN : ℝ) / (hPN : ℝ) ≤ 1 := by
            rw [abs_of_nonneg hrD.1, ← add_div, div_le_one hhPNR]; exact_mod_cast hsumN
          have hres' := m2mCore1Nat_spec (δ := (v : ℝ) / (hPN : ℝ)) (σ := (hCN : ℝ) / (hPN : ℝ))
            hrS.1 hsumR (by simp [abs_of_nonneg hrD.1])
            (by rw [abs_of_nonneg hrD.1]; exact hrD.2.2.1) (by rw [abs_of_nonneg hrD.1]; exact hrD.2.2.2)
            hrS.2.2.1 hrS.2.2.2 hcLen hfc hres
          rw [hdel, hsigEq]; exact hres'
      | negSucc v =>
        rw [hsub] at hres; dsimp only at hres
        cases hle : Nat.ble (Nat.add (Nat.add v 1) hCN) hPN with
        | false => rw [hle] at hres; cases hres
        | true =>
          rw [hle] at hres; dsimp only at hres
          have hsumN : (v + 1) + hCN ≤ hPN := Nat.ble_eq.mp hle
          have hdel : ((mC : ℝ) / S - (mP : ℝ) / S) / (((Int.ofNat hPN : Int) : ℝ) / S) = -(((v + 1 : ℕ) : ℝ) / (hPN : ℝ)) := by
            have hR : (mC : ℝ) - (mP : ℝ) = -((v + 1 : ℕ) : ℝ) := by
              have := congrArg (Int.cast (R := ℝ)) (show mC - mP = Int.negSucc v from hsub)
              rw [Int.cast_sub, Int.cast_negSucc] at this; push_cast at this ⊢; linarith
            rw [← sub_div, hR]; change (-((v + 1 : ℕ) : ℝ) / (S : ℝ)) / ((hPN : ℝ) / (S : ℝ)) = _
            field_simp [Sr_pos.ne']
          have hrD := m2m1_ratio_err hhPN (by change v + 1 ≤ hPN; omega : Nat.add v 1 ≤ hPN)
          have hrS := m2m1_ratio_err hhPN (by omega : hCN ≤ hPN)
          have hsumR : |-(((v + 1 : ℕ) : ℝ) / (hPN : ℝ))| + (hCN : ℝ) / (hPN : ℝ) ≤ 1 := by
            rw [abs_neg, abs_of_nonneg hrD.1, ← add_div, div_le_one hhPNR]; exact_mod_cast hsumN
          have hres' := m2mCore1Nat_spec (δ := -(((v + 1 : ℕ) : ℝ) / (hPN : ℝ))) (σ := (hCN : ℝ) / (hPN : ℝ))
            hrS.1 hsumR (by simp only [↓reduceIte, abs_neg]; rw [abs_of_nonneg hrD.1])
            (by rw [abs_neg, abs_of_nonneg hrD.1]; exact hrD.2.2.1) (by rw [abs_neg, abs_of_nonneg hrD.1]; exact hrD.2.2.2)
            hrS.2.2.1 hrS.2.2.2 hcLen hfc hres
          rw [hdel, hsigEq]; exact hres'

end Trace86.Fmm

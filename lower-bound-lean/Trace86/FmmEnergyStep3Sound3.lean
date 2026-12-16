module

public import Trace86.FmmEnergyStep3Sound2
import Trace86.FmmPanelStep2M2LSound2

@[expose] public section

open MeasureTheory Set Real AuxCore

namespace Trace86.Fmm

private lemma nat_div_floor_s3 {a b : ℕ} : ((Nat.div a b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · change ((a / 0 : ℕ) : ℝ) ≤ _; simp
  · change ((a / b : ℕ) : ℝ) ≤ _
    rw [le_div_iff₀ (Nat.cast_pos.mpr hb)]
    have h : a / b * b ≤ a := Nat.div_mul_le_self a b
    exact_mod_cast h

private lemma nat_div_ceil_s3 {a b : ℕ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ ((Nat.div (Nat.add a (Nat.sub b 1)) b : ℕ) : ℝ) := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hb)]
  have h1 : a ≤ (a + (b - 1)) / b * b := by
    have hdm := Nat.div_add_mod (a + (b - 1)) b
    have hlt := Nat.mod_lt (a + (b - 1)) hb
    rw [Nat.mul_comm] at hdm
    omega
  change (a : ℝ) ≤ (((a + (b - 1)) / b : ℕ) : ℝ) * (b : ℝ)
  exact_mod_cast h1

private lemma list_eq_15_s3 {α : Type*} {l : List α} (h : l.length = P_ORD + 1) :
    ∃ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14,
      l = [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14] := by
  have h15 : l.length = 15 := h
  cases l with | nil => simp at h15 | cons x0 l =>
  cases l with | nil => simp at h15 | cons x1 l =>
  cases l with | nil => simp at h15 | cons x2 l =>
  cases l with | nil => simp at h15 | cons x3 l =>
  cases l with | nil => simp at h15 | cons x4 l =>
  cases l with | nil => simp at h15 | cons x5 l =>
  cases l with | nil => simp at h15 | cons x6 l =>
  cases l with | nil => simp at h15 | cons x7 l =>
  cases l with | nil => simp at h15 | cons x8 l =>
  cases l with | nil => simp at h15 | cons x9 l =>
  cases l with | nil => simp at h15 | cons x10 l =>
  cases l with | nil => simp at h15 | cons x11 l =>
  cases l with | nil => simp at h15 | cons x12 l =>
  cases l with | nil => simp at h15 | cons x13 l =>
  cases l with | nil => simp at h15 | cons x14 l =>
  cases l with | cons _ _ => simp at h15 | nil =>
  exact ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, rfl⟩

private lemma step3_ratio_bounds {hN ad : Nat} (hadPos : 0 < ad) (hhLe : hN ≤ ad) :
    let t : ℝ := (hN : ℝ) / (ad : ℝ)
    let f := Nat.div (Nat.mul S hN) ad
    let c := Nat.div (Nat.add (Nat.mul S hN) (Nat.sub ad 1)) ad
    0 ≤ t ∧ t ≤ 1 ∧ (f : ℝ) ≤ (S : ℝ) * t ∧ (S : ℝ) * t - (f : ℝ) ≤ 1 ∧ (S : ℝ) * t ≤ (c : ℝ) := by
  intro t f c
  have hadR : (0 : ℝ) < (ad : ℝ) := Nat.cast_pos.mpr hadPos
  have ht0 : 0 ≤ t := div_nonneg (Nat.cast_nonneg _) hadR.le
  have ht1 : t ≤ 1 := (div_le_one hadR).mpr (by exact_mod_cast hhLe)
  have hmulEq : (S : ℝ) * t = ((Nat.mul S hN : ℕ) : ℝ) / (ad : ℝ) := by
    dsimp [t]; change _ = ((S * hN : ℕ) : ℝ) / (ad : ℝ); push_cast; ring
  have hfLe : (f : ℝ) ≤ (S : ℝ) * t := by rw [hmulEq]; exact nat_div_floor_s3
  have hfErr : (S : ℝ) * t - (f : ℝ) ≤ 1 := by
    rw [hmulEq]
    have hdm := Nat.div_add_mod (Nat.mul S hN) ad
    have hlt := Nat.mod_lt (Nat.mul S hN) hadPos
    have hR : ((Nat.mul S hN : ℕ) : ℝ) = (ad : ℝ) * (f : ℝ) + ((Nat.mod (Nat.mul S hN) ad : ℕ) : ℝ) := by
      dsimp [f]; exact_mod_cast hdm.symm
    have hmR : ((Nat.mod (Nat.mul S hN) ad : ℕ) : ℝ) ≤ (ad : ℝ) := by exact_mod_cast hlt.le
    have hsub : ((Nat.mul S hN : ℕ) : ℝ) / (ad : ℝ) - (f : ℝ) =
        ((Nat.mod (Nat.mul S hN) ad : ℕ) : ℝ) / (ad : ℝ) := by
      rw [hR]; field_simp [hadR.ne']; ring
    rw [hsub, div_le_one hadR]; exact hmR
  have hcGe : (S : ℝ) * t ≤ (c : ℝ) := by rw [hmulEq]; exact nat_div_ceil_s3 hadPos
  exact ⟨ht0, ht1, hfLe, hfErr, hcGe⟩

private lemma step3_intSignAbs_eq {mA mB : Int} {negA : Bool} {ad : Nat}
    (hsa : intSignAbs (Int.sub mA mB) = (negA, ad)) (_hadPos : 0 < ad) :
    ad = (mA - mB).natAbs ∧
    |(mA : ℝ) / S - (mB : ℝ) / S| = (ad : ℝ) / S ∧
    (mA : ℝ) / S - (mB : ℝ) / S = (if negA then -1 else 1) * |(mA : ℝ) / S - (mB : ℝ) / S| := by
  set dR : ℝ := (mA : ℝ) / S - (mB : ℝ) / S
  have hdEq : dR = ((Int.sub mA mB : Int) : ℝ) / S := by
    dsimp [dR]; change _ = ((mA - mB : Int) : ℝ) / S; push_cast; ring
  have hadEq : ad = (mA - mB).natAbs := by
    have h := congrArg Prod.snd hsa; dsimp only at h
    change ad = (Int.sub mA mB).natAbs; rw [← h]; cases Int.sub mA mB <;> rfl
  have hdAbs : |dR| = (ad : ℝ) / S := by
    rw [hdEq, abs_div, abs_of_pos Sr_pos, hadEq]
    change |((mA - mB : Int) : ℝ)| / S = _; simp
  have hdSgn : dR = (if negA then -1 else 1) * |dR| := by
    unfold intSignAbs at hsa
    cases hs : Int.sub mA mB with
    | ofNat v =>
      rw [hs] at hsa; have h1 := congrArg Prod.fst hsa; dsimp only at h1
      rw [← h1]; simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
      rw [hdEq, hs, abs_div, abs_of_pos Sr_pos]; simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) v)]
    | negSucc v =>
      rw [hs] at hsa; have h1 := congrArg Prod.fst hsa; dsimp only at h1
      rw [← h1]; simp only [↓reduceIte, neg_one_mul]
      rw [hdEq, hs, abs_div, abs_of_pos Sr_pos]
      have hneg : ((Int.negSucc v : Int) : ℝ) ≤ 0 := by simp; linarith [Nat.cast_nonneg (α := ℝ) v]
      rw [abs_of_nonpos hneg]; ring
  exact ⟨hadEq, hdAbs, hdSgn⟩

private lemma step3_v2_spec {a b mA0 mA1 mA2 mB0 mB1 mB2 : ℝ}
    {a2H b2H abH nA0 nA1 nA2 nB0 nB1 nB2 : Nat}
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (ha2 : (S : ℝ) * a ^ 2 ≤ (a2H : ℝ)) (hb2 : (S : ℝ) * b ^ 2 ≤ (b2H : ℝ)) (hab : (S : ℝ) * (a * b) ≤ (abH : ℝ))
    (hmA0 : (S : ℝ) * |mA0| ≤ (nA0 : ℝ)) (hmA1 : (S : ℝ) * |mA1| ≤ (nA1 : ℝ)) (hmA2 : (S : ℝ) * |mA2| ≤ (nA2 : ℝ))
    (hmB0 : (S : ℝ) * |mB0| ≤ (nB0 : ℝ)) (hmB1 : (S : ℝ) * |mB1| ≤ (nB1 : ℝ)) (hmB2 : (S : ℝ) * |mB2| ≤ (nB2 : ℝ)) :
    (S : ℝ) * (a ^ 2 * |mA2| * |mB0| + 2 * (a * b) * |mA1| * |mB1| + b ^ 2 * |mA0| * |mB2|) ≤
      ((Nat.add (mulCeilS a2H (mulCeilS nA2 nB0))
        (Nat.add (Nat.mul 2 (mulCeilS abH (mulCeilS nA1 nB1)))
                 (mulCeilS b2H (mulCeilS nA0 nB2))) : ℕ) : ℝ) := by
  have h1 := mulCeilS_spec (sq_nonneg a) (mul_nonneg (abs_nonneg mA2) (abs_nonneg mB0)) ha2
    (mulCeilS_spec (abs_nonneg mA2) (abs_nonneg mB0) hmA2 hmB0)
  have h2 := mulCeilS_spec (mul_nonneg ha0 hb0) (mul_nonneg (abs_nonneg mA1) (abs_nonneg mB1)) hab
    (mulCeilS_spec (abs_nonneg mA1) (abs_nonneg mB1) hmA1 hmB1)
  have h3 := mulCeilS_spec (sq_nonneg b) (mul_nonneg (abs_nonneg mA0) (abs_nonneg mB2)) hb2
    (mulCeilS_spec (abs_nonneg mA0) (abs_nonneg mB2) hmA0 hmB2)
  change _ ≤ (((mulCeilS a2H (mulCeilS nA2 nB0) + (2 * mulCeilS abH (mulCeilS nA1 nB1) +
    mulCeilS b2H (mulCeilS nA0 nB2))) : ℕ) : ℝ)
  push_cast; linarith

private lemma step3_v4_spec {a b mA0 mA1 mA2 mA3 mA4 mB0 mB1 mB2 mB3 mB4 : ℝ}
    {a4H b4H a3bH a2b2H ab3H nA0 nA1 nA2 nA3 nA4 nB0 nB1 nB2 nB3 nB4 : Nat}
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (ha4 : (S : ℝ) * a ^ 4 ≤ (a4H : ℝ)) (hb4 : (S : ℝ) * b ^ 4 ≤ (b4H : ℝ))
    (ha3b : (S : ℝ) * (a ^ 3 * b) ≤ (a3bH : ℝ)) (ha2b2 : (S : ℝ) * (a ^ 2 * b ^ 2) ≤ (a2b2H : ℝ))
    (hab3 : (S : ℝ) * (a * b ^ 3) ≤ (ab3H : ℝ))
    (hmA0 : (S : ℝ) * |mA0| ≤ (nA0 : ℝ)) (hmA1 : (S : ℝ) * |mA1| ≤ (nA1 : ℝ)) (hmA2 : (S : ℝ) * |mA2| ≤ (nA2 : ℝ))
    (hmA3 : (S : ℝ) * |mA3| ≤ (nA3 : ℝ)) (hmA4 : (S : ℝ) * |mA4| ≤ (nA4 : ℝ))
    (hmB0 : (S : ℝ) * |mB0| ≤ (nB0 : ℝ)) (hmB1 : (S : ℝ) * |mB1| ≤ (nB1 : ℝ)) (hmB2 : (S : ℝ) * |mB2| ≤ (nB2 : ℝ))
    (hmB3 : (S : ℝ) * |mB3| ≤ (nB3 : ℝ)) (hmB4 : (S : ℝ) * |mB4| ≤ (nB4 : ℝ)) :
    (S : ℝ) * (a ^ 4 * |mA4| * |mB0| + 4 * (a ^ 3 * b) * |mA3| * |mB1| + 6 * (a ^ 2 * b ^ 2) * |mA2| * |mB2| +
        4 * (a * b ^ 3) * |mA1| * |mB3| + b ^ 4 * |mA0| * |mB4|) ≤
      ((Nat.add (mulCeilS a4H (mulCeilS nA4 nB0))
        (Nat.add (Nat.mul 4 (mulCeilS a3bH (mulCeilS nA3 nB1)))
        (Nat.add (Nat.mul 6 (mulCeilS a2b2H (mulCeilS nA2 nB2)))
        (Nat.add (Nat.mul 4 (mulCeilS ab3H (mulCeilS nA1 nB3)))
                 (mulCeilS b4H (mulCeilS nA0 nB4))))) : ℕ) : ℝ) := by
  have h1 := mulCeilS_spec (pow_nonneg ha0 4) (mul_nonneg (abs_nonneg mA4) (abs_nonneg mB0)) ha4
    (mulCeilS_spec (abs_nonneg mA4) (abs_nonneg mB0) hmA4 hmB0)
  have h2 := mulCeilS_spec (mul_nonneg (pow_nonneg ha0 3) hb0) (mul_nonneg (abs_nonneg mA3) (abs_nonneg mB1)) ha3b
    (mulCeilS_spec (abs_nonneg mA3) (abs_nonneg mB1) hmA3 hmB1)
  have h3 := mulCeilS_spec (mul_nonneg (sq_nonneg a) (sq_nonneg b)) (mul_nonneg (abs_nonneg mA2) (abs_nonneg mB2)) ha2b2
    (mulCeilS_spec (abs_nonneg mA2) (abs_nonneg mB2) hmA2 hmB2)
  have h4 := mulCeilS_spec (mul_nonneg ha0 (pow_nonneg hb0 3)) (mul_nonneg (abs_nonneg mA1) (abs_nonneg mB3)) hab3
    (mulCeilS_spec (abs_nonneg mA1) (abs_nonneg mB3) hmA1 hmB3)
  have h5 := mulCeilS_spec (pow_nonneg hb0 4) (mul_nonneg (abs_nonneg mA0) (abs_nonneg mB4)) hb4
    (mulCeilS_spec (abs_nonneg mA0) (abs_nonneg mB4) hmA0 hmB4)
  change _ ≤ (((mulCeilS a4H (mulCeilS nA4 nB0) + (4 * mulCeilS a3bH (mulCeilS nA3 nB1) +
    (6 * mulCeilS a2b2H (mulCeilS nA2 nB2) + (4 * mulCeilS ab3H (mulCeilS nA1 nB3) +
    mulCeilS b4H (mulCeilS nA0 nB4))))) : ℕ) : ℝ)
  push_cast; linarith

private lemma step_pow_fl {t : ℝ} {a1 ar : Nat} {k k1 : Nat} (hk : k1 = k + 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (ha1L : (a1 : ℝ) ≤ (S : ℝ) * t) (ha1E : (S : ℝ) * t - (a1 : ℝ) ≤ 1)
    (har : (ar : ℝ) ≤ (S : ℝ) * t ^ k ∧ (S : ℝ) * t ^ k - (ar : ℝ) ≤ 2 * (k : ℝ)) :
    ((mulFloorS ar a1 : ℕ) : ℝ) ≤ (S : ℝ) * t ^ k1 ∧
    (S : ℝ) * t ^ k1 - ((mulFloorS ar a1 : ℕ) : ℝ) ≤ 2 * (k1 : ℝ) := by
  subst hk
  have h := mulFloorS_pow_step ht0 ht1 ha1L ha1E har.1 har.2
  exact ⟨h.1, by push_cast; linarith [h.2]⟩

private lemma c0_err (α : ℝ) {M : ℝ} {m0 : Iv} {w P : Nat} (hM : InIv M m0) (hw : ivWidthNat m0 ≤ w) :
    |(S : ℝ) * (α ^ 0 * M) - (m0.1 : ℝ)| ≤ ((Nat.add w (2 * P + 1) : ℕ) : ℝ) := by
  have h := ivWidthNat_spec hM
  rw [pow_zero, one_mul, abs_of_nonneg h.1]
  have hwR : (ivWidthNat m0 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
  change _ ≤ ((w + (2 * P + 1) : ℕ) : ℝ); push_cast; linarith

private lemma cr_err {α M : ℝ} {neg : Bool} {mIv : Iv} {ar r w P : Nat}
    (hαSgn : α = (if neg then -1 else 1) * |α|) (hα1 : |α| ≤ 1)
    (hM1 : |M| ≤ 1) (hM : InIv M mIv) (hrP : r ≤ P) (hw : ivWidthNat mIv ≤ w)
    (har : (ar : ℝ) ≤ (S : ℝ) * |α| ^ r ∧ (S : ℝ) * |α| ^ r - (ar : ℝ) ≤ 2 * (r : ℝ)) :
    |(S : ℝ) * (α ^ r * M) - (mkScaled1Int mIv.1 ar (if r % 2 = 0 then false else neg) : ℝ)| ≤
      ((Nat.add w (2 * P + 1) : ℕ) : ℝ) := by
  rw [signed_pow_eq hαSgn r]
  have h := mkScaled1Int_err (neg := if r % 2 = 0 then false else neg) (abs_nonneg α) hα1 hM1 hM har.1 har.2
  have hwR : (ivWidthNat mIv : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
  have hrR : (r : ℝ) ≤ (P : ℝ) := by exact_mod_cast hrP
  change _ ≤ ((w + (2 * P + 1) : ℕ) : ℝ); push_cast; linarith

private lemma pwr1 {t : ℝ} {a1 : Nat} (hL : (a1 : ℝ) ≤ (S : ℝ) * t) (hE : (S : ℝ) * t - (a1 : ℝ) ≤ 1) :
    (a1 : ℝ) ≤ (S : ℝ) * t ^ 1 ∧ (S : ℝ) * t ^ 1 - (a1 : ℝ) ≤ 2 * ((1 : ℕ) : ℝ) := by
  rw [pow_one]; push_cast; exact ⟨hL, by linarith⟩

private lemma maxN_le1 {a b : Nat} : a ≤ maxNat a b := maxNat_le_left a b
private lemma maxN_step {x a b : Nat} (h : x ≤ b) : x ≤ maxNat a b := h.trans (maxNat_le_right a b)

private lemma max_split {x y w : Nat} (h : maxNat x y ≤ w) : x ≤ w ∧ y ≤ w :=
  ⟨(maxNat_le_left x y).trans h, (maxNat_le_right x y).trans h⟩

private lemma opt_guard1_true {α : Type} {b : Bool} {e : Option α} {r : α}
    (h : (match b with | false => none | true => e) = some r) :
    b = true ∧ e = some r := by
  cases b with | false => cases h | true => exact ⟨rfl, h⟩

private lemma finishP10Packed_some {ad tail eA eB : Nat} {ma0 mb0 res : Iv}
    {pA pB : Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat}
    (h : finishP10Packed ad tail eA eB ma0 mb0 pA pB = some res) :
    pA.1 = 0 ∧ pB.1 = 0 ∧
    res = finishEnergy1Int ad ma0 mb0
      (unpack1IntE10 (Nat.mul pA.2.1 pB.2.1)
        pA.2.2.1 pA.2.2.2.1 pA.2.2.2.2.1 pA.2.2.2.2.2.1 pA.2.2.2.2.2.2.1
        pA.2.2.2.2.2.2.2.1 pA.2.2.2.2.2.2.2.2.1 pA.2.2.2.2.2.2.2.2.2.1
        pA.2.2.2.2.2.2.2.2.2.2.1 pA.2.2.2.2.2.2.2.2.2.2.2
        pB.2.2.1 pB.2.2.2.1 pB.2.2.2.2.1 pB.2.2.2.2.2.1 pB.2.2.2.2.2.2.1
        pB.2.2.2.2.2.2.2.1 pB.2.2.2.2.2.2.2.2.1 pB.2.2.2.2.2.2.2.2.2.1
        pB.2.2.2.2.2.2.2.2.2.2.1 pB.2.2.2.2.2.2.2.2.2.2.2)
      (Nat.add tail (Nat.add (Nat.mul 238 (Nat.add (Nat.add eA eB) 1)) 10)) := by
  unfold finishP10Packed at h
  cases hb : Nat.beq (Nat.add pA.1 pB.1) 0 with
  | false => rw [hb] at h; cases h
  | true =>
    rw [hb] at h
    have hb0 := Nat.eq_of_beq_eq_true hb
    exact ⟨by change pA.1 + pB.1 = 0 at hb0; omega,
           by change pA.1 + pB.1 = 0 at hb0; omega,
           (Option.some.inj h).symm⟩

private lemma finishP14Packed_some {ad tail eA eB : Nat} {ma0 mb0 res : Iv}
    {pA pB : Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat}
    (h : finishP14Packed ad tail eA eB ma0 mb0 pA pB = some res) :
    pA.1 = 0 ∧ pB.1 = 0 ∧
    res = finishEnergy1Int ad ma0 mb0
      (unpack1IntE14 (Nat.mul pA.2.1 pB.2.1)
        pA.2.2.1 pA.2.2.2.1 pA.2.2.2.2.1 pA.2.2.2.2.2.1 pA.2.2.2.2.2.2.1
        pA.2.2.2.2.2.2.2.1 pA.2.2.2.2.2.2.2.2.1 pA.2.2.2.2.2.2.2.2.2.1
        pA.2.2.2.2.2.2.2.2.2.2.1 pA.2.2.2.2.2.2.2.2.2.2.2.1
        pA.2.2.2.2.2.2.2.2.2.2.2.2.1 pA.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        pA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 pA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        pB.2.2.1 pB.2.2.2.1 pB.2.2.2.2.1 pB.2.2.2.2.2.1 pB.2.2.2.2.2.2.1
        pB.2.2.2.2.2.2.2.1 pB.2.2.2.2.2.2.2.2.1 pB.2.2.2.2.2.2.2.2.2.1
        pB.2.2.2.2.2.2.2.2.2.2.1 pB.2.2.2.2.2.2.2.2.2.2.2.1
        pB.2.2.2.2.2.2.2.2.2.2.2.2.1 pB.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        pB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 pB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
      (Nat.add tail (Nat.add (Nat.mul 2566 (Nat.add (Nat.add eA eB) 1)) 14)) := by
  unfold finishP14Packed at h
  cases hb : Nat.beq (Nat.add pA.1 pB.1) 0 with
  | false => rw [hb] at h; cases h
  | true =>
    rw [hb] at h
    have hb0 := Nat.eq_of_beq_eq_true hb
    exact ⟨by change pA.1 + pB.1 = 0 at hb0; omega,
           by change pA.1 + pB.1 = 0 at hb0; omega,
           (Option.some.inj h).symm⟩

private lemma step3Stage14_step {A B : NodeData} {ad hs a1 b1 t14 : Nat} {negA : Bool}
    {ma0 ma1 ma2 ma3 ma4 ma5 ma6 ma7 ma8 ma9 ma10 ma11 ma12 ma13 ma14
     mb0 mb1 mb2 mb3 mb4 mb5 mb6 mb7 mb8 mb9 mb10 mb11 mb12 mb13 mb14 res : Iv}
    (h : step3Stage14 A B ad hs a1 b1 t14 negA
        ma0 ma1 ma2 ma3 ma4 ma5 ma6 ma7 ma8 ma9 ma10 ma11 ma12 ma13 ma14
        mb0 mb1 mb2 mb3 mb4 mb5 mb6 mb7 mb8 mb9 mb10 mb11 mb12 mb13 mb14 = some res) :
    evalM2LEnergy1IntP14 ad a1 b1 t14 negA
      ma0 ma1 ma2 ma3 ma4 ma5 ma6 ma7 ma8 ma9 ma10 ma11 ma12 ma13 ma14
      mb0 mb1 mb2 mb3 mb4 mb5 mb6 mb7 mb8 mb9 mb10 mb11 mb12 mb13 mb14 = some res ∨
    (Nat.ble ad (Nat.mul 4 hs) = false ∧ res = evalM2LEnergy A B) := by
  unfold step3Stage14 at h
  cases hb : Nat.ble t14 E_M2_THR with
  | true => rw [hb] at h; exact Or.inl h
  | false =>
    rw [hb] at h
    cases h4 : Nat.ble ad (Nat.mul 4 hs) with
    | true => rw [h4] at h; cases h
    | false =>
      rw [h4] at h
      cases he : evalM2LEnergy1IntP14 ad a1 b1 t14 negA
          ma0 ma1 ma2 ma3 ma4 ma5 ma6 ma7 ma8 ma9 ma10 ma11 ma12 ma13 ma14
          mb0 mb1 mb2 mb3 mb4 mb5 mb6 mb7 mb8 mb9 mb10 mb11 mb12 mb13 mb14 with
      | some v => rw [he] at h; rw [← Option.some.inj h]; exact Or.inl rfl
      | none => rw [he] at h; exact Or.inr ⟨rfl, (Option.some.inj h).symm⟩

private lemma opt_branch {α : Type} {b : Bool} {eT eF : Option α} {r : α}
    (h : (match b with | true => eT | false => eF) = some r) :
    eT = some r ∨ eF = some r := by
  cases b with | true => exact Or.inl h | false => exact Or.inr h

private lemma step3Stage10_step {A B : NodeData} {ad hs rhoHi a1 b1 v4 rp4 rp7 : Nat} {negA : Bool}
    {ma0 ma1 ma2 ma3 ma4 ma5 ma6 ma7 ma8 ma9 ma10 ma11 ma12 ma13 ma14
     mb0 mb1 mb2 mb3 mb4 mb5 mb6 mb7 mb8 mb9 mb10 mb11 mb12 mb13 mb14 res : Iv}
    (h : step3Stage10 A B ad hs rhoHi a1 b1 v4 rp4 rp7 negA
        ma0 ma1 ma2 ma3 ma4 ma5 ma6 ma7 ma8 ma9 ma10 ma11 ma12 ma13 ma14
        mb0 mb1 mb2 mb3 mb4 mb5 mb6 mb7 mb8 mb9 mb10 mb11 mb12 mb13 mb14 = some res) :
    evalM2LEnergy1IntP10 ad a1 b1 (energyTailFromVar v4 rp7 rhoHi 10) negA
      ma0 ma1 ma2 ma3 ma4 ma5 ma6 ma7 ma8 ma9 ma10
      mb0 mb1 mb2 mb3 mb4 mb5 mb6 mb7 mb8 mb9 mb10 = some res ∨
    step3Stage14 A B ad hs a1 b1 (energyTailFromVar v4 (mulCeilS rp7 rp4) rhoHi 14) negA
      ma0 ma1 ma2 ma3 ma4 ma5 ma6 ma7 ma8 ma9 ma10 ma11 ma12 ma13 ma14
      mb0 mb1 mb2 mb3 mb4 mb5 mb6 mb7 mb8 mb9 mb10 mb11 mb12 mb13 mb14 = some res :=
  opt_branch (b := Nat.ble (energyTailFromVar v4 rp7 rhoHi 10) E_M2_THR) h

private lemma step3Stage6_step {A B : NodeData} {ad hs rhoHi a1 b1 v4 rp2 rp3 : Nat} {negA : Bool}
    {ma0 ma1 ma2 ma3 ma4 ma5 ma6 ma7 ma8 ma9 ma10 ma11 ma12 ma13 ma14
     mb0 mb1 mb2 mb3 mb4 mb5 mb6 mb7 mb8 mb9 mb10 mb11 mb12 mb13 mb14 res : Iv}
    (h : step3Stage6 A B ad hs rhoHi a1 b1 v4 rp2 rp3 negA
        ma0 ma1 ma2 ma3 ma4 ma5 ma6 ma7 ma8 ma9 ma10 ma11 ma12 ma13 ma14
        mb0 mb1 mb2 mb3 mb4 mb5 mb6 mb7 mb8 mb9 mb10 mb11 mb12 mb13 mb14 = some res) :
    evalM2LEnergy1IntP6 ad a1 b1 (energyTailFromVar v4 rp3 rhoHi 6) negA
      ma0 ma1 ma2 ma3 ma4 ma5 ma6 mb0 mb1 mb2 mb3 mb4 mb5 mb6 = some res ∨
    step3Stage10 A B ad hs rhoHi a1 b1 v4 (mulCeilS rp2 rp2) (mulCeilS (mulCeilS rp2 rp2) rp3) negA
      ma0 ma1 ma2 ma3 ma4 ma5 ma6 ma7 ma8 ma9 ma10 ma11 ma12 ma13 ma14
      mb0 mb1 mb2 mb3 mb4 mb5 mb6 mb7 mb8 mb9 mb10 mb11 mb12 mb13 mb14 = some res :=
  opt_branch (b := Nat.ble (energyTailFromVar v4 rp3 rhoHi 6) E_M2_THR) h

private lemma step3Stage4_step {A B : NodeData} {ad hs rhoHi a1 b1 v4 : Nat} {negA : Bool}
    {ma0 ma1 ma2 ma3 ma4 ma5 ma6 ma7 ma8 ma9 ma10 ma11 ma12 ma13 ma14
     mb0 mb1 mb2 mb3 mb4 mb5 mb6 mb7 mb8 mb9 mb10 mb11 mb12 mb13 mb14 res : Iv}
    (h : step3Stage4 A B ad hs rhoHi a1 b1 v4 negA
        ma0 ma1 ma2 ma3 ma4 ma5 ma6 ma7 ma8 ma9 ma10 ma11 ma12 ma13 ma14
        mb0 mb1 mb2 mb3 mb4 mb5 mb6 mb7 mb8 mb9 mb10 mb11 mb12 mb13 mb14 = some res) :
    evalM2LEnergy1IntP4 ad a1 b1 (energyTailFromVar v4 rhoHi rhoHi 4) negA
      ma0 ma1 ma2 ma3 ma4 mb0 mb1 mb2 mb3 mb4 = some res ∨
    step3Stage6 A B ad hs rhoHi a1 b1 v4 (mulCeilS rhoHi rhoHi) (mulCeilS (mulCeilS rhoHi rhoHi) rhoHi) negA
      ma0 ma1 ma2 ma3 ma4 ma5 ma6 ma7 ma8 ma9 ma10 ma11 ma12 ma13 ma14
      mb0 mb1 mb2 mb3 mb4 mb5 mb6 mb7 mb8 mb9 mb10 mb11 mb12 mb13 mb14 = some res :=
  opt_branch (b := Nat.ble (energyTailFromVar v4 rhoHi rhoHi 4) E_M2_THR) h

private lemma step3Stage2_step {A B : NodeData} {ad hs rhoHi a1 b1 a2H b2H abH : Nat} {negA : Bool}
    {ma0 ma1 ma2 ma3 ma4 ma5 ma6 ma7 ma8 ma9 ma10 ma11 ma12 ma13 ma14
     mb0 mb1 mb2 mb3 mb4 mb5 mb6 mb7 mb8 mb9 mb10 mb11 mb12 mb13 mb14 res : Iv}
    (h : step3Stage2 A B ad hs rhoHi a1 b1 a2H b2H abH negA
        ma0 ma1 ma2 ma3 ma4 ma5 ma6 ma7 ma8 ma9 ma10 ma11 ma12 ma13 ma14
        mb0 mb1 mb2 mb3 mb4 mb5 mb6 mb7 mb8 mb9 mb10 mb11 mb12 mb13 mb14 = some res) :
    let v2 := Nat.add (mulCeilS a2H (mulCeilS (ivAbsHiNat ma2) (ivAbsHiNat mb0)))
      (Nat.add (Nat.mul 2 (mulCeilS abH (mulCeilS (ivAbsHiNat ma1) (ivAbsHiNat mb1))))
               (mulCeilS b2H (mulCeilS (ivAbsHiNat ma0) (ivAbsHiNat mb2))))
    let v4 := Nat.add (mulCeilS (mulCeilS a2H a2H) (mulCeilS (ivAbsHiNat ma4) (ivAbsHiNat mb0)))
      (Nat.add (Nat.mul 4 (mulCeilS (mulCeilS a2H abH) (mulCeilS (ivAbsHiNat ma3) (ivAbsHiNat mb1))))
      (Nat.add (Nat.mul 6 (mulCeilS (mulCeilS a2H b2H) (mulCeilS (ivAbsHiNat ma2) (ivAbsHiNat mb2))))
      (Nat.add (Nat.mul 4 (mulCeilS (mulCeilS abH b2H) (mulCeilS (ivAbsHiNat ma1) (ivAbsHiNat mb3))))
               (mulCeilS (mulCeilS b2H b2H) (mulCeilS (ivAbsHiNat ma0) (ivAbsHiNat mb4))))))
    evalM2LEnergy1IntP2 ad a1 b1 (energyTailFromVar v2 rhoHi rhoHi 2) negA
      ma0 ma1 ma2 mb0 mb1 mb2 = some res ∨
    step3Stage4 A B ad hs rhoHi a1 b1 v4 negA
      ma0 ma1 ma2 ma3 ma4 ma5 ma6 ma7 ma8 ma9 ma10 ma11 ma12 ma13 ma14
      mb0 mb1 mb2 mb3 mb4 mb5 mb6 mb7 mb8 mb9 mb10 mb11 mb12 mb13 mb14 = some res :=
  opt_branch (b := Nat.ble (energyTailFromVar
    (Nat.add (mulCeilS a2H (mulCeilS (ivAbsHiNat ma2) (ivAbsHiNat mb0)))
      (Nat.add (Nat.mul 2 (mulCeilS abH (mulCeilS (ivAbsHiNat ma1) (ivAbsHiNat mb1))))
               (mulCeilS b2H (mulCeilS (ivAbsHiNat ma0) (ivAbsHiNat mb2))))) rhoHi rhoHi 2) E_M2_THR) h

private theorem step3_P2_sound {ad a1N b1N tail : Nat} {negA : Bool}
    {dR α β blkE : ℝ} {fA fB : ℕ → ℝ} {ma0 ma1 ma2 mb0 mb1 mb2 res : Iv}
    (hadPos : 0 < ad) (hAdBnd : ad < S * 2 ^ 128) (hdAbs : |dR| = (ad : ℝ) / S)
    (hαSgn : α = (if negA then -1 else 1) * |α|) (hβSgn : β = (if !negA then -1 else 1) * |β|)
    (hα1 : |α| ≤ 1) (hβ1 : |β| ≤ 1)
    (ha1L : (a1N : ℝ) ≤ (S : ℝ) * |α|) (ha1E : (S : ℝ) * |α| - (a1N : ℝ) ≤ 1)
    (hb1L : (b1N : ℝ) ≤ (S : ℝ) * |β|) (hb1E : (S : ℝ) * |β| - (b1N : ℝ) ≤ 1)
    (hfA1 : ∀ r, |fA r| ≤ 1) (hfB1 : ∀ s, |fB s| ≤ 1)
    (hX1 : ∀ r, |α ^ r * fA r| ≤ 1) (hY1 : ∀ s, |β ^ s * fB s| ≤ 1)
    (hma0 : InIv (fA 0) ma0) (hma1 : InIv (fA 1) ma1) (hma2 : InIv (fA 2) ma2)
    (hmb0 : InIv (fB 0) mb0) (hmb1 : InIv (fB 1) mb1) (hmb2 : InIv (fB 2) mb2)
    (hAn : (S : ℝ) * |blkE - (fA 0 * fB 0 * Real.log |dR| +
      ∑ k ∈ Finset.range 2, (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) *
        ∑ r ∈ Finset.range (k + 2), ((Nat.choose (k + 1) r : ℕ) : ℝ) * ((α ^ r * fA r) * (β ^ (k + 1 - r) * fB (k + 1 - r))))| ≤ (tail : ℝ))
    (hres : evalM2LEnergy1IntP2 ad a1N b1N tail negA ma0 ma1 ma2 mb0 mb1 mb2 = some res) :
    InIv blkE res := by
  unfold evalM2LEnergy1IntP2 at hres; dsimp only at hres
  set wA := maxNat (ivWidthNat ma0) (maxNat (ivWidthNat ma1) (ivWidthNat ma2))
  set wB := maxNat (ivWidthNat mb0) (maxNat (ivWidthNat mb1) (ivWidthNat mb2))
  cases he : Nat.ble (Nat.mul (Nat.add wA 5) (Nat.add wB 5)) S with
  | false => rw [he] at hres; cases hres
  | true =>
    rw [he] at hres; rw [← Option.some.inj hres]
    rw [evalSeriesNatP2_eq, snVal_intToSN, snVal_intToSN, snVal_mkScaledSN, snVal_mkScaledSN, snVal_mkScaledSN, snVal_mkScaledSN]
    have ha1 := pwr1 ha1L ha1E; have ha2 := step_pow_fl rfl (abs_nonneg α) hα1 ha1L ha1E ha1
    have hb1 := pwr1 hb1L hb1E; have hb2 := step_pow_fl rfl (abs_nonneg β) hβ1 hb1L hb1E hb1
    let cA : ℕ → Int := fun r => match r with
      | 0 => ma0.1 | 1 => mkScaled1Int ma1.1 a1N negA | 2 => mkScaled1Int ma2.1 (mulFloorS a1N a1N) false | _ => 0
    let cB : ℕ → Int := fun s => match s with
      | 0 => mb0.1 | 1 => mkScaled1Int mb1.1 b1N (!negA) | 2 => mkScaled1Int mb2.1 (mulFloorS b1N b1N) false | _ => 0
    refine step3_assemble (P := 2) (CP := 4) (tail := tail) (eA := Nat.add wA 5) (eB := Nat.add wB 5)
      (X := fun r => α ^ r * fA r) (Y := fun s => β ^ s * fB s) (cA := cA) (cB := cB)
      hadPos hAdBnd hdAbs hma0 hmb0 hAn step3_CP_all.1 (Nat.ble_eq.mp he) (fun r _ => hX1 r) (fun s _ => hY1 s)
      ?_ ?_ (evalSeries1IntP2_err cA cB)
    · intro r hr; interval_cases r
      · exact c0_err α (P := 2) hma0 maxN_le1
      · exact cr_err hαSgn hα1 (hfA1 1) hma1 (by omega) (maxN_step maxN_le1) ha1
      · exact cr_err hαSgn hα1 (hfA1 2) hma2 (by omega) (maxN_step (maxN_step le_rfl)) ha2
    · intro s hs; interval_cases s
      · exact c0_err β (P := 2) hmb0 maxN_le1
      · exact cr_err hβSgn hβ1 (hfB1 1) hmb1 (by omega) (maxN_step maxN_le1) hb1
      · exact cr_err hβSgn hβ1 (hfB1 2) hmb2 (by omega) (maxN_step (maxN_step le_rfl)) hb2

private theorem step3_P4_sound {ad a1N b1N tail : Nat} {negA : Bool}
    {dR α β blkE : ℝ} {fA fB : ℕ → ℝ} {ma0 ma1 ma2 ma3 ma4 mb0 mb1 mb2 mb3 mb4 res : Iv}
    (hadPos : 0 < ad) (hAdBnd : ad < S * 2 ^ 128) (hdAbs : |dR| = (ad : ℝ) / S)
    (hαSgn : α = (if negA then -1 else 1) * |α|) (hβSgn : β = (if !negA then -1 else 1) * |β|)
    (hα1 : |α| ≤ 1) (hβ1 : |β| ≤ 1)
    (ha1L : (a1N : ℝ) ≤ (S : ℝ) * |α|) (ha1E : (S : ℝ) * |α| - (a1N : ℝ) ≤ 1)
    (hb1L : (b1N : ℝ) ≤ (S : ℝ) * |β|) (hb1E : (S : ℝ) * |β| - (b1N : ℝ) ≤ 1)
    (hfA1 : ∀ r, |fA r| ≤ 1) (hfB1 : ∀ s, |fB s| ≤ 1)
    (hX1 : ∀ r, |α ^ r * fA r| ≤ 1) (hY1 : ∀ s, |β ^ s * fB s| ≤ 1)
    (hma0 : InIv (fA 0) ma0) (hma1 : InIv (fA 1) ma1) (hma2 : InIv (fA 2) ma2) (hma3 : InIv (fA 3) ma3) (hma4 : InIv (fA 4) ma4)
    (hmb0 : InIv (fB 0) mb0) (hmb1 : InIv (fB 1) mb1) (hmb2 : InIv (fB 2) mb2) (hmb3 : InIv (fB 3) mb3) (hmb4 : InIv (fB 4) mb4)
    (hAn : (S : ℝ) * |blkE - (fA 0 * fB 0 * Real.log |dR| +
      ∑ k ∈ Finset.range 4, (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) *
        ∑ r ∈ Finset.range (k + 2), ((Nat.choose (k + 1) r : ℕ) : ℝ) * ((α ^ r * fA r) * (β ^ (k + 1 - r) * fB (k + 1 - r))))| ≤ (tail : ℝ))
    (hres : evalM2LEnergy1IntP4 ad a1N b1N tail negA ma0 ma1 ma2 ma3 ma4 mb0 mb1 mb2 mb3 mb4 = some res) :
    InIv blkE res := by
  unfold evalM2LEnergy1IntP4 at hres; dsimp only at hres
  set wA := maxNat (ivWidthNat ma0) (maxNat (ivWidthNat ma1) (maxNat (ivWidthNat ma2) (maxNat (ivWidthNat ma3) (ivWidthNat ma4))))
  set wB := maxNat (ivWidthNat mb0) (maxNat (ivWidthNat mb1) (maxNat (ivWidthNat mb2) (maxNat (ivWidthNat mb3) (ivWidthNat mb4))))
  cases he : Nat.ble (Nat.mul (Nat.add wA 9) (Nat.add wB 9)) S with
  | false => rw [he] at hres; cases hres
  | true =>
    rw [he] at hres; rw [← Option.some.inj hres]
    rw [evalSeriesNatP4_eq, snVal_intToSN, snVal_intToSN, snVal_mkScaledSN, snVal_mkScaledSN, snVal_mkScaledSN, snVal_mkScaledSN,
      snVal_mkScaledSN, snVal_mkScaledSN, snVal_mkScaledSN, snVal_mkScaledSN]
    have ha1 := pwr1 ha1L ha1E
    have ha2 := step_pow_fl rfl (abs_nonneg α) hα1 ha1L ha1E ha1
    have ha3 := step_pow_fl rfl (abs_nonneg α) hα1 ha1L ha1E ha2
    have ha4 := step_pow_fl rfl (abs_nonneg α) hα1 ha1L ha1E ha3
    have hb1 := pwr1 hb1L hb1E
    have hb2 := step_pow_fl rfl (abs_nonneg β) hβ1 hb1L hb1E hb1
    have hb3 := step_pow_fl rfl (abs_nonneg β) hβ1 hb1L hb1E hb2
    have hb4 := step_pow_fl rfl (abs_nonneg β) hβ1 hb1L hb1E hb3
    let a2N := mulFloorS a1N a1N; let a3N := mulFloorS a2N a1N; let a4N := mulFloorS a3N a1N
    let b2N := mulFloorS b1N b1N; let b3N := mulFloorS b2N b1N; let b4N := mulFloorS b3N b1N
    let cA : ℕ → Int := fun r => match r with
      | 0 => ma0.1 | 1 => mkScaled1Int ma1.1 a1N negA | 2 => mkScaled1Int ma2.1 a2N false
      | 3 => mkScaled1Int ma3.1 a3N negA | 4 => mkScaled1Int ma4.1 a4N false | _ => 0
    let cB : ℕ → Int := fun s => match s with
      | 0 => mb0.1 | 1 => mkScaled1Int mb1.1 b1N (!negA) | 2 => mkScaled1Int mb2.1 b2N false
      | 3 => mkScaled1Int mb3.1 b3N (!negA) | 4 => mkScaled1Int mb4.1 b4N false | _ => 0
    refine step3_assemble (P := 4) (CP := 11) (tail := tail) (eA := Nat.add wA 9) (eB := Nat.add wB 9)
      (X := fun r => α ^ r * fA r) (Y := fun s => β ^ s * fB s) (cA := cA) (cB := cB)
      hadPos hAdBnd hdAbs hma0 hmb0 hAn step3_CP_all.2.1 (Nat.ble_eq.mp he) (fun r _ => hX1 r) (fun s _ => hY1 s)
      ?_ ?_ (evalSeries1IntP4_err cA cB)
    · intro r hr; interval_cases r
      · exact c0_err α (P := 4) hma0 maxN_le1
      · exact cr_err hαSgn hα1 (hfA1 1) hma1 (by omega) (maxN_step maxN_le1) ha1
      · exact cr_err hαSgn hα1 (hfA1 2) hma2 (by omega) (maxN_step (maxN_step maxN_le1)) ha2
      · exact cr_err hαSgn hα1 (hfA1 3) hma3 (by omega) (maxN_step (maxN_step (maxN_step maxN_le1))) ha3
      · exact cr_err hαSgn hα1 (hfA1 4) hma4 (by omega) (maxN_step (maxN_step (maxN_step (maxN_step le_rfl)))) ha4
    · intro s hs; interval_cases s
      · exact c0_err β (P := 4) hmb0 maxN_le1
      · exact cr_err hβSgn hβ1 (hfB1 1) hmb1 (by omega) (maxN_step maxN_le1) hb1
      · exact cr_err hβSgn hβ1 (hfB1 2) hmb2 (by omega) (maxN_step (maxN_step maxN_le1)) hb2
      · exact cr_err hβSgn hβ1 (hfB1 3) hmb3 (by omega) (maxN_step (maxN_step (maxN_step maxN_le1))) hb3
      · exact cr_err hβSgn hβ1 (hfB1 4) hmb4 (by omega) (maxN_step (maxN_step (maxN_step (maxN_step le_rfl)))) hb4

private theorem step3_P6_sound {ad a1N b1N tail : Nat} {negA : Bool}
    {dR α β blkE : ℝ} {fA fB : ℕ → ℝ} {ma0 ma1 ma2 ma3 ma4 ma5 ma6 mb0 mb1 mb2 mb3 mb4 mb5 mb6 res : Iv}
    (hadPos : 0 < ad) (hAdBnd : ad < S * 2 ^ 128) (hdAbs : |dR| = (ad : ℝ) / S)
    (hαSgn : α = (if negA then -1 else 1) * |α|) (hβSgn : β = (if !negA then -1 else 1) * |β|)
    (hα1 : |α| ≤ 1) (hβ1 : |β| ≤ 1)
    (ha1L : (a1N : ℝ) ≤ (S : ℝ) * |α|) (ha1E : (S : ℝ) * |α| - (a1N : ℝ) ≤ 1)
    (hb1L : (b1N : ℝ) ≤ (S : ℝ) * |β|) (hb1E : (S : ℝ) * |β| - (b1N : ℝ) ≤ 1)
    (hfA1 : ∀ r, |fA r| ≤ 1) (hfB1 : ∀ s, |fB s| ≤ 1)
    (hX1 : ∀ r, |α ^ r * fA r| ≤ 1) (hY1 : ∀ s, |β ^ s * fB s| ≤ 1)
    (hma0 : InIv (fA 0) ma0) (hma1 : InIv (fA 1) ma1) (hma2 : InIv (fA 2) ma2) (hma3 : InIv (fA 3) ma3)
    (hma4 : InIv (fA 4) ma4) (hma5 : InIv (fA 5) ma5) (hma6 : InIv (fA 6) ma6)
    (hmb0 : InIv (fB 0) mb0) (hmb1 : InIv (fB 1) mb1) (hmb2 : InIv (fB 2) mb2) (hmb3 : InIv (fB 3) mb3)
    (hmb4 : InIv (fB 4) mb4) (hmb5 : InIv (fB 5) mb5) (hmb6 : InIv (fB 6) mb6)
    (hAn : (S : ℝ) * |blkE - (fA 0 * fB 0 * Real.log |dR| +
      ∑ k ∈ Finset.range 6, (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) *
        ∑ r ∈ Finset.range (k + 2), ((Nat.choose (k + 1) r : ℕ) : ℝ) * ((α ^ r * fA r) * (β ^ (k + 1 - r) * fB (k + 1 - r))))| ≤ (tail : ℝ))
    (hres : evalM2LEnergy1IntP6 ad a1N b1N tail negA ma0 ma1 ma2 ma3 ma4 ma5 ma6 mb0 mb1 mb2 mb3 mb4 mb5 mb6 = some res) :
    InIv blkE res := by
  unfold evalM2LEnergy1IntP6 at hres; dsimp only at hres
  set wA := maxNat (ivWidthNat ma0) (maxNat (ivWidthNat ma1) (maxNat (ivWidthNat ma2) (maxNat (ivWidthNat ma3)
    (maxNat (ivWidthNat ma4) (maxNat (ivWidthNat ma5) (ivWidthNat ma6))))))
  set wB := maxNat (ivWidthNat mb0) (maxNat (ivWidthNat mb1) (maxNat (ivWidthNat mb2) (maxNat (ivWidthNat mb3)
    (maxNat (ivWidthNat mb4) (maxNat (ivWidthNat mb5) (ivWidthNat mb6))))))
  cases he : Nat.ble (Nat.mul (Nat.add wA 13) (Nat.add wB 13)) S with
  | false => rw [he] at hres; cases hres
  | true =>
    rw [he] at hres; rw [← Option.some.inj hres]
    rw [evalSeriesNatP6_eq, snVal_intToSN, snVal_intToSN, snVal_mkScaledSN, snVal_mkScaledSN, snVal_mkScaledSN, snVal_mkScaledSN,
      snVal_mkScaledSN, snVal_mkScaledSN, snVal_mkScaledSN, snVal_mkScaledSN, snVal_mkScaledSN, snVal_mkScaledSN, snVal_mkScaledSN, snVal_mkScaledSN]
    have ha1 := pwr1 ha1L ha1E
    have ha2 := step_pow_fl rfl (abs_nonneg α) hα1 ha1L ha1E ha1
    have ha3 := step_pow_fl rfl (abs_nonneg α) hα1 ha1L ha1E ha2
    have ha4 := step_pow_fl rfl (abs_nonneg α) hα1 ha1L ha1E ha3
    have ha5 := step_pow_fl rfl (abs_nonneg α) hα1 ha1L ha1E ha4
    have ha6 := step_pow_fl rfl (abs_nonneg α) hα1 ha1L ha1E ha5
    have hb1 := pwr1 hb1L hb1E
    have hb2 := step_pow_fl rfl (abs_nonneg β) hβ1 hb1L hb1E hb1
    have hb3 := step_pow_fl rfl (abs_nonneg β) hβ1 hb1L hb1E hb2
    have hb4 := step_pow_fl rfl (abs_nonneg β) hβ1 hb1L hb1E hb3
    have hb5 := step_pow_fl rfl (abs_nonneg β) hβ1 hb1L hb1E hb4
    have hb6 := step_pow_fl rfl (abs_nonneg β) hβ1 hb1L hb1E hb5
    let a2N := mulFloorS a1N a1N; let a3N := mulFloorS a2N a1N; let a4N := mulFloorS a3N a1N
    let a5N := mulFloorS a4N a1N; let a6N := mulFloorS a5N a1N
    let b2N := mulFloorS b1N b1N; let b3N := mulFloorS b2N b1N; let b4N := mulFloorS b3N b1N
    let b5N := mulFloorS b4N b1N; let b6N := mulFloorS b5N b1N
    let cA : ℕ → Int := fun r => match r with
      | 0 => ma0.1 | 1 => mkScaled1Int ma1.1 a1N negA | 2 => mkScaled1Int ma2.1 a2N false
      | 3 => mkScaled1Int ma3.1 a3N negA | 4 => mkScaled1Int ma4.1 a4N false | 5 => mkScaled1Int ma5.1 a5N negA
      | 6 => mkScaled1Int ma6.1 a6N false | _ => 0
    let cB : ℕ → Int := fun s => match s with
      | 0 => mb0.1 | 1 => mkScaled1Int mb1.1 b1N (!negA) | 2 => mkScaled1Int mb2.1 b2N false
      | 3 => mkScaled1Int mb3.1 b3N (!negA) | 4 => mkScaled1Int mb4.1 b4N false | 5 => mkScaled1Int mb5.1 b5N (!negA)
      | 6 => mkScaled1Int mb6.1 b6N false | _ => 0
    refine step3_assemble (P := 6) (CP := 28) (tail := tail) (eA := Nat.add wA 13) (eB := Nat.add wB 13)
      (X := fun r => α ^ r * fA r) (Y := fun s => β ^ s * fB s) (cA := cA) (cB := cB)
      hadPos hAdBnd hdAbs hma0 hmb0 hAn step3_CP_all.2.2.1 (Nat.ble_eq.mp he) (fun r _ => hX1 r) (fun s _ => hY1 s)
      ?_ ?_ (evalSeries1IntP6_err cA cB)
    · intro r hr; interval_cases r
      · exact c0_err α (P := 6) hma0 maxN_le1
      · exact cr_err hαSgn hα1 (hfA1 1) hma1 (by omega) (maxN_step maxN_le1) ha1
      · exact cr_err hαSgn hα1 (hfA1 2) hma2 (by omega) (maxN_step (maxN_step maxN_le1)) ha2
      · exact cr_err hαSgn hα1 (hfA1 3) hma3 (by omega) (maxN_step (maxN_step (maxN_step maxN_le1))) ha3
      · exact cr_err hαSgn hα1 (hfA1 4) hma4 (by omega) (maxN_step (maxN_step (maxN_step (maxN_step maxN_le1)))) ha4
      · exact cr_err hαSgn hα1 (hfA1 5) hma5 (by omega) (maxN_step (maxN_step (maxN_step (maxN_step (maxN_step maxN_le1))))) ha5
      · exact cr_err hαSgn hα1 (hfA1 6) hma6 (by omega) (maxN_step (maxN_step (maxN_step (maxN_step (maxN_step (maxN_step le_rfl)))))) ha6
    · intro s hs; interval_cases s
      · exact c0_err β (P := 6) hmb0 maxN_le1
      · exact cr_err hβSgn hβ1 (hfB1 1) hmb1 (by omega) (maxN_step maxN_le1) hb1
      · exact cr_err hβSgn hβ1 (hfB1 2) hmb2 (by omega) (maxN_step (maxN_step maxN_le1)) hb2
      · exact cr_err hβSgn hβ1 (hfB1 3) hmb3 (by omega) (maxN_step (maxN_step (maxN_step maxN_le1))) hb3
      · exact cr_err hβSgn hβ1 (hfB1 4) hmb4 (by omega) (maxN_step (maxN_step (maxN_step (maxN_step maxN_le1)))) hb4
      · exact cr_err hβSgn hβ1 (hfB1 5) hmb5 (by omega) (maxN_step (maxN_step (maxN_step (maxN_step (maxN_step maxN_le1))))) hb5
      · exact cr_err hβSgn hβ1 (hfB1 6) hmb6 (by omega) (maxN_step (maxN_step (maxN_step (maxN_step (maxN_step (maxN_step le_rfl)))))) hb6

private theorem step3_P10_sound {ad a1N b1N tail : Nat} {negA : Bool}
    {dR α β blkE : ℝ} {fA fB : ℕ → ℝ}
    {ma0 ma1 ma2 ma3 ma4 ma5 ma6 ma7 ma8 ma9 ma10 mb0 mb1 mb2 mb3 mb4 mb5 mb6 mb7 mb8 mb9 mb10 res : Iv}
    (hadPos : 0 < ad) (hAdBnd : ad < S * 2 ^ 128) (hdAbs : |dR| = (ad : ℝ) / S)
    (hαSgn : α = (if negA then -1 else 1) * |α|) (hβSgn : β = (if !negA then -1 else 1) * |β|)
    (hα1 : |α| ≤ 1) (hβ1 : |β| ≤ 1)
    (ha1L : (a1N : ℝ) ≤ (S : ℝ) * |α|) (ha1E : (S : ℝ) * |α| - (a1N : ℝ) ≤ 1)
    (hb1L : (b1N : ℝ) ≤ (S : ℝ) * |β|) (hb1E : (S : ℝ) * |β| - (b1N : ℝ) ≤ 1)
    (hfA1 : ∀ r, |fA r| ≤ 1) (hfB1 : ∀ s, |fB s| ≤ 1)
    (hX1 : ∀ r, |α ^ r * fA r| ≤ 1) (hY1 : ∀ s, |β ^ s * fB s| ≤ 1)
    (hma0 : InIv (fA 0) ma0) (hma1 : InIv (fA 1) ma1) (hma2 : InIv (fA 2) ma2) (hma3 : InIv (fA 3) ma3)
    (hma4 : InIv (fA 4) ma4) (hma5 : InIv (fA 5) ma5) (hma6 : InIv (fA 6) ma6) (hma7 : InIv (fA 7) ma7)
    (hma8 : InIv (fA 8) ma8) (hma9 : InIv (fA 9) ma9) (hma10 : InIv (fA 10) ma10)
    (hmb0 : InIv (fB 0) mb0) (hmb1 : InIv (fB 1) mb1) (hmb2 : InIv (fB 2) mb2) (hmb3 : InIv (fB 3) mb3)
    (hmb4 : InIv (fB 4) mb4) (hmb5 : InIv (fB 5) mb5) (hmb6 : InIv (fB 6) mb6) (hmb7 : InIv (fB 7) mb7)
    (hmb8 : InIv (fB 8) mb8) (hmb9 : InIv (fB 9) mb9) (hmb10 : InIv (fB 10) mb10)
    (hAn : (S : ℝ) * |blkE - (fA 0 * fB 0 * Real.log |dR| +
      ∑ k ∈ Finset.range 10, (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) *
        ∑ r ∈ Finset.range (k + 2), ((Nat.choose (k + 1) r : ℕ) : ℝ) * ((α ^ r * fA r) * (β ^ (k + 1 - r) * fB (k + 1 - r))))| ≤ (tail : ℝ))
    (hres : evalM2LEnergy1IntP10 ad a1N b1N tail negA
      ma0 ma1 ma2 ma3 ma4 ma5 ma6 ma7 ma8 ma9 ma10
      mb0 mb1 mb2 mb3 mb4 mb5 mb6 mb7 mb8 mb9 mb10 = some res) :
    InIv blkE res := by
  let wA := maxNat (ivWidthNat ma0) (maxNat (ivWidthNat ma1) (maxNat (ivWidthNat ma2) (maxNat (ivWidthNat ma3)
    (maxNat (ivWidthNat ma4) (maxNat (ivWidthNat ma5) (maxNat (ivWidthNat ma6) (maxNat (ivWidthNat ma7)
    (maxNat (ivWidthNat ma8) (maxNat (ivWidthNat ma9) (ivWidthNat ma10))))))))))
  let wB := maxNat (ivWidthNat mb0) (maxNat (ivWidthNat mb1) (maxNat (ivWidthNat mb2) (maxNat (ivWidthNat mb3)
    (maxNat (ivWidthNat mb4) (maxNat (ivWidthNat mb5) (maxNat (ivWidthNat mb6) (maxNat (ivWidthNat mb7)
    (maxNat (ivWidthNat mb8) (maxNat (ivWidthNat mb9) (ivWidthNat mb10))))))))))
  let a2N := mulFloorS a1N a1N; let a3N := mulFloorS a2N a1N; let a4N := mulFloorS a3N a1N
  let a5N := mulFloorS a4N a1N; let a6N := mulFloorS a5N a1N; let a7N := mulFloorS a6N a1N
  let a8N := mulFloorS a7N a1N; let a9N := mulFloorS a8N a1N; let a10N := mulFloorS a9N a1N
  let b2N := mulFloorS b1N b1N; let b3N := mulFloorS b2N b1N; let b4N := mulFloorS b3N b1N
  let b5N := mulFloorS b4N b1N; let b6N := mulFloorS b5N b1N; let b7N := mulFloorS b6N b1N
  let b8N := mulFloorS b7N b1N; let b9N := mulFloorS b8N b1N; let b10N := mulFloorS b9N b1N
  let aF : ℕ → Nat := fun r => match r with
    | 1 => a1N | 2 => a2N | 3 => a3N | 4 => a4N | 5 => a5N
    | 6 => a6N | 7 => a7N | 8 => a8N | 9 => a9N | 10 => a10N | _ => 0
  let bF : ℕ → Nat := fun s => match s with
    | 1 => b1N | 2 => b2N | 3 => b3N | 4 => b4N | 5 => b5N
    | 6 => b6N | 7 => b7N | 8 => b8N | 9 => b9N | 10 => b10N | _ => 0
  let lA : ℕ → Int := fun r => match r with
    | 0 => ma0.1 | 1 => ma1.1 | 2 => ma2.1 | 3 => ma3.1 | 4 => ma4.1 | 5 => ma5.1
    | 6 => ma6.1 | 7 => ma7.1 | 8 => ma8.1 | 9 => ma9.1 | 10 => ma10.1 | _ => 0
  let lB : ℕ → Int := fun s => match s with
    | 0 => mb0.1 | 1 => mb1.1 | 2 => mb2.1 | 3 => mb3.1 | 4 => mb4.1 | 5 => mb5.1
    | 6 => mb6.1 | 7 => mb7.1 | 8 => mb8.1 | 9 => mb9.1 | 10 => mb10.1 | _ => 0
  let cA : ℕ → Int := fun r => if r = 0 then lA 0 else mkScaled1Int (lA r) (aF r) (if r % 2 = 0 then false else negA)
  let cB : ℕ → Int := fun s => if s = 0 then lB 0 else mkScaled1Int (lB s) (bF s) (if s % 2 = 0 then false else (!negA))
  let pA := pack1NatE10 (aF 1) (aF 2) (aF 3) (aF 4) (aF 5) (aF 6) (aF 7) (aF 8) (aF 9) (aF 10) negA
    (lA 0) (lA 1) (lA 2) (lA 3) (lA 4) (lA 5) (lA 6) (lA 7) (lA 8) (lA 9) (lA 10)
  let pB := pack1NatE10 (bF 1) (bF 2) (bF 3) (bF 4) (bF 5) (bF 6) (bF 7) (bF 8) (bF 9) (bF 10) (!negA)
    (lB 0) (lB 1) (lB 2) (lB 3) (lB 4) (lB 5) (lB 6) (lB 7) (lB 8) (lB 9) (lB 10)
  obtain ⟨he, hp⟩ := opt_guard1_true
    (b := Nat.ble (Nat.mul (Nat.add wA 21) (Nat.add wB 21)) S)
    (e := finishP10Packed ad tail (Nat.add wA 21) (Nat.add wB 21) ma0 mb0 pA pB) hres
  obtain ⟨hba, hbb, rfl⟩ := finishP10Packed_some hp
  have ha1 := pwr1 ha1L ha1E
  have ha2 := step_pow_fl rfl (abs_nonneg α) hα1 ha1L ha1E ha1
  have ha3 := step_pow_fl rfl (abs_nonneg α) hα1 ha1L ha1E ha2
  have ha4 := step_pow_fl rfl (abs_nonneg α) hα1 ha1L ha1E ha3
  have ha5 := step_pow_fl rfl (abs_nonneg α) hα1 ha1L ha1E ha4
  have ha6 := step_pow_fl rfl (abs_nonneg α) hα1 ha1L ha1E ha5
  have ha7 := step_pow_fl rfl (abs_nonneg α) hα1 ha1L ha1E ha6
  have ha8 := step_pow_fl rfl (abs_nonneg α) hα1 ha1L ha1E ha7
  have ha9 := step_pow_fl rfl (abs_nonneg α) hα1 ha1L ha1E ha8
  have ha10 := step_pow_fl rfl (abs_nonneg α) hα1 ha1L ha1E ha9
  have hb1 := pwr1 hb1L hb1E
  have hb2 := step_pow_fl rfl (abs_nonneg β) hβ1 hb1L hb1E hb1
  have hb3 := step_pow_fl rfl (abs_nonneg β) hβ1 hb1L hb1E hb2
  have hb4 := step_pow_fl rfl (abs_nonneg β) hβ1 hb1L hb1E hb3
  have hb5 := step_pow_fl rfl (abs_nonneg β) hβ1 hb1L hb1E hb4
  have hb6 := step_pow_fl rfl (abs_nonneg β) hβ1 hb1L hb1E hb5
  have hb7 := step_pow_fl rfl (abs_nonneg β) hβ1 hb1L hb1E hb6
  have hb8 := step_pow_fl rfl (abs_nonneg β) hβ1 hb1L hb1E hb7
  have hb9 := step_pow_fl rfl (abs_nonneg β) hβ1 hb1L hb1E hb8
  have hb10 := step_pow_fl rfl (abs_nonneg β) hβ1 hb1L hb1E hb9
  have hSer := unpack1IntE10_err aF bF negA (!negA) lA lB hba hbb
  obtain ⟨wa0, wa⟩ := max_split (le_refl wA); obtain ⟨wa1, wa⟩ := max_split wa
  obtain ⟨wa2, wa⟩ := max_split wa; obtain ⟨wa3, wa⟩ := max_split wa
  obtain ⟨wa4, wa⟩ := max_split wa; obtain ⟨wa5, wa⟩ := max_split wa
  obtain ⟨wa6, wa⟩ := max_split wa; obtain ⟨wa7, wa⟩ := max_split wa
  obtain ⟨wa8, wa⟩ := max_split wa; obtain ⟨wa9, wa10⟩ := max_split wa
  obtain ⟨wb0, wb⟩ := max_split (le_refl wB); obtain ⟨wb1, wb⟩ := max_split wb
  obtain ⟨wb2, wb⟩ := max_split wb; obtain ⟨wb3, wb⟩ := max_split wb
  obtain ⟨wb4, wb⟩ := max_split wb; obtain ⟨wb5, wb⟩ := max_split wb
  obtain ⟨wb6, wb⟩ := max_split wb; obtain ⟨wb7, wb⟩ := max_split wb
  obtain ⟨wb8, wb⟩ := max_split wb; obtain ⟨wb9, wb10⟩ := max_split wb
  refine step3_assemble (P := 10) (CP := 238) (tail := tail) (eA := Nat.add wA 21) (eB := Nat.add wB 21)
    (X := fun r => α ^ r * fA r) (Y := fun s => β ^ s * fB s) (cA := cA) (cB := cB)
    hadPos hAdBnd hdAbs hma0 hmb0 hAn step3_CP_all.2.2.2.1 (Nat.ble_eq.mp he) (fun r _ => hX1 r) (fun s _ => hY1 s)
    ?_ ?_ hSer
  · intro r hr; interval_cases r
    · exact c0_err α (P := 10) hma0 wa0
    · exact cr_err (P := 10) hαSgn hα1 (hfA1 1) hma1 (by decide) wa1 ha1
    · exact cr_err (P := 10) hαSgn hα1 (hfA1 2) hma2 (by decide) wa2 ha2
    · exact cr_err (P := 10) hαSgn hα1 (hfA1 3) hma3 (by decide) wa3 ha3
    · exact cr_err (P := 10) hαSgn hα1 (hfA1 4) hma4 (by decide) wa4 ha4
    · exact cr_err (P := 10) hαSgn hα1 (hfA1 5) hma5 (by decide) wa5 ha5
    · exact cr_err (P := 10) hαSgn hα1 (hfA1 6) hma6 (by decide) wa6 ha6
    · exact cr_err (P := 10) hαSgn hα1 (hfA1 7) hma7 (by decide) wa7 ha7
    · exact cr_err (P := 10) hαSgn hα1 (hfA1 8) hma8 (by decide) wa8 ha8
    · exact cr_err (P := 10) hαSgn hα1 (hfA1 9) hma9 (by decide) wa9 ha9
    · exact cr_err (P := 10) hαSgn hα1 (hfA1 10) hma10 (by decide) wa10 ha10
  · intro s hs; interval_cases s
    · exact c0_err β (P := 10) hmb0 wb0
    · exact cr_err (P := 10) hβSgn hβ1 (hfB1 1) hmb1 (by decide) wb1 hb1
    · exact cr_err (P := 10) hβSgn hβ1 (hfB1 2) hmb2 (by decide) wb2 hb2
    · exact cr_err (P := 10) hβSgn hβ1 (hfB1 3) hmb3 (by decide) wb3 hb3
    · exact cr_err (P := 10) hβSgn hβ1 (hfB1 4) hmb4 (by decide) wb4 hb4
    · exact cr_err (P := 10) hβSgn hβ1 (hfB1 5) hmb5 (by decide) wb5 hb5
    · exact cr_err (P := 10) hβSgn hβ1 (hfB1 6) hmb6 (by decide) wb6 hb6
    · exact cr_err (P := 10) hβSgn hβ1 (hfB1 7) hmb7 (by decide) wb7 hb7
    · exact cr_err (P := 10) hβSgn hβ1 (hfB1 8) hmb8 (by decide) wb8 hb8
    · exact cr_err (P := 10) hβSgn hβ1 (hfB1 9) hmb9 (by decide) wb9 hb9
    · exact cr_err (P := 10) hβSgn hβ1 (hfB1 10) hmb10 (by decide) wb10 hb10

private theorem step3_P14_sound {ad a1N b1N tail : Nat} {negA : Bool}
    {dR α β blkE : ℝ} {fA fB : ℕ → ℝ}
    {ma0 ma1 ma2 ma3 ma4 ma5 ma6 ma7 ma8 ma9 ma10 ma11 ma12 ma13 ma14
     mb0 mb1 mb2 mb3 mb4 mb5 mb6 mb7 mb8 mb9 mb10 mb11 mb12 mb13 mb14 res : Iv}
    (hadPos : 0 < ad) (hAdBnd : ad < S * 2 ^ 128) (hdAbs : |dR| = (ad : ℝ) / S)
    (hαSgn : α = (if negA then -1 else 1) * |α|) (hβSgn : β = (if !negA then -1 else 1) * |β|)
    (hα1 : |α| ≤ 1) (hβ1 : |β| ≤ 1)
    (ha1L : (a1N : ℝ) ≤ (S : ℝ) * |α|) (ha1E : (S : ℝ) * |α| - (a1N : ℝ) ≤ 1)
    (hb1L : (b1N : ℝ) ≤ (S : ℝ) * |β|) (hb1E : (S : ℝ) * |β| - (b1N : ℝ) ≤ 1)
    (hfA1 : ∀ r, |fA r| ≤ 1) (hfB1 : ∀ s, |fB s| ≤ 1)
    (hX1 : ∀ r, |α ^ r * fA r| ≤ 1) (hY1 : ∀ s, |β ^ s * fB s| ≤ 1)
    (hma0 : InIv (fA 0) ma0) (hma1 : InIv (fA 1) ma1) (hma2 : InIv (fA 2) ma2) (hma3 : InIv (fA 3) ma3)
    (hma4 : InIv (fA 4) ma4) (hma5 : InIv (fA 5) ma5) (hma6 : InIv (fA 6) ma6) (hma7 : InIv (fA 7) ma7)
    (hma8 : InIv (fA 8) ma8) (hma9 : InIv (fA 9) ma9) (hma10 : InIv (fA 10) ma10) (hma11 : InIv (fA 11) ma11)
    (hma12 : InIv (fA 12) ma12) (hma13 : InIv (fA 13) ma13) (hma14 : InIv (fA 14) ma14)
    (hmb0 : InIv (fB 0) mb0) (hmb1 : InIv (fB 1) mb1) (hmb2 : InIv (fB 2) mb2) (hmb3 : InIv (fB 3) mb3)
    (hmb4 : InIv (fB 4) mb4) (hmb5 : InIv (fB 5) mb5) (hmb6 : InIv (fB 6) mb6) (hmb7 : InIv (fB 7) mb7)
    (hmb8 : InIv (fB 8) mb8) (hmb9 : InIv (fB 9) mb9) (hmb10 : InIv (fB 10) mb10) (hmb11 : InIv (fB 11) mb11)
    (hmb12 : InIv (fB 12) mb12) (hmb13 : InIv (fB 13) mb13) (hmb14 : InIv (fB 14) mb14)
    (hAn : (S : ℝ) * |blkE - (fA 0 * fB 0 * Real.log |dR| +
      ∑ k ∈ Finset.range 14, (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) *
        ∑ r ∈ Finset.range (k + 2), ((Nat.choose (k + 1) r : ℕ) : ℝ) * ((α ^ r * fA r) * (β ^ (k + 1 - r) * fB (k + 1 - r))))| ≤ (tail : ℝ))
    (hres : evalM2LEnergy1IntP14 ad a1N b1N tail negA
      ma0 ma1 ma2 ma3 ma4 ma5 ma6 ma7 ma8 ma9 ma10 ma11 ma12 ma13 ma14
      mb0 mb1 mb2 mb3 mb4 mb5 mb6 mb7 mb8 mb9 mb10 mb11 mb12 mb13 mb14 = some res) :
    InIv blkE res := by
  let wA := maxNat (ivWidthNat ma0) (maxNat (ivWidthNat ma1) (maxNat (ivWidthNat ma2) (maxNat (ivWidthNat ma3)
    (maxNat (ivWidthNat ma4) (maxNat (ivWidthNat ma5) (maxNat (ivWidthNat ma6) (maxNat (ivWidthNat ma7)
    (maxNat (ivWidthNat ma8) (maxNat (ivWidthNat ma9) (maxNat (ivWidthNat ma10) (maxNat (ivWidthNat ma11)
    (maxNat (ivWidthNat ma12) (maxNat (ivWidthNat ma13) (ivWidthNat ma14))))))))))))))
  let wB := maxNat (ivWidthNat mb0) (maxNat (ivWidthNat mb1) (maxNat (ivWidthNat mb2) (maxNat (ivWidthNat mb3)
    (maxNat (ivWidthNat mb4) (maxNat (ivWidthNat mb5) (maxNat (ivWidthNat mb6) (maxNat (ivWidthNat mb7)
    (maxNat (ivWidthNat mb8) (maxNat (ivWidthNat mb9) (maxNat (ivWidthNat mb10) (maxNat (ivWidthNat mb11)
    (maxNat (ivWidthNat mb12) (maxNat (ivWidthNat mb13) (ivWidthNat mb14))))))))))))))
  let a2N := mulFloorS a1N a1N; let a3N := mulFloorS a2N a1N; let a4N := mulFloorS a3N a1N
  let a5N := mulFloorS a4N a1N; let a6N := mulFloorS a5N a1N; let a7N := mulFloorS a6N a1N
  let a8N := mulFloorS a7N a1N; let a9N := mulFloorS a8N a1N; let a10N := mulFloorS a9N a1N
  let a11N := mulFloorS a10N a1N; let a12N := mulFloorS a11N a1N; let a13N := mulFloorS a12N a1N
  let a14N := mulFloorS a13N a1N
  let b2N := mulFloorS b1N b1N; let b3N := mulFloorS b2N b1N; let b4N := mulFloorS b3N b1N
  let b5N := mulFloorS b4N b1N; let b6N := mulFloorS b5N b1N; let b7N := mulFloorS b6N b1N
  let b8N := mulFloorS b7N b1N; let b9N := mulFloorS b8N b1N; let b10N := mulFloorS b9N b1N
  let b11N := mulFloorS b10N b1N; let b12N := mulFloorS b11N b1N; let b13N := mulFloorS b12N b1N
  let b14N := mulFloorS b13N b1N
  let aF : ℕ → Nat := fun r => match r with
    | 1 => a1N | 2 => a2N | 3 => a3N | 4 => a4N | 5 => a5N
    | 6 => a6N | 7 => a7N | 8 => a8N | 9 => a9N | 10 => a10N
    | 11 => a11N | 12 => a12N | 13 => a13N | 14 => a14N | _ => 0
  let bF : ℕ → Nat := fun s => match s with
    | 1 => b1N | 2 => b2N | 3 => b3N | 4 => b4N | 5 => b5N
    | 6 => b6N | 7 => b7N | 8 => b8N | 9 => b9N | 10 => b10N
    | 11 => b11N | 12 => b12N | 13 => b13N | 14 => b14N | _ => 0
  let lA : ℕ → Int := fun r => match r with
    | 0 => ma0.1 | 1 => ma1.1 | 2 => ma2.1 | 3 => ma3.1 | 4 => ma4.1 | 5 => ma5.1
    | 6 => ma6.1 | 7 => ma7.1 | 8 => ma8.1 | 9 => ma9.1 | 10 => ma10.1 | 11 => ma11.1
    | 12 => ma12.1 | 13 => ma13.1 | 14 => ma14.1 | _ => 0
  let lB : ℕ → Int := fun s => match s with
    | 0 => mb0.1 | 1 => mb1.1 | 2 => mb2.1 | 3 => mb3.1 | 4 => mb4.1 | 5 => mb5.1
    | 6 => mb6.1 | 7 => mb7.1 | 8 => mb8.1 | 9 => mb9.1 | 10 => mb10.1 | 11 => mb11.1
    | 12 => mb12.1 | 13 => mb13.1 | 14 => mb14.1 | _ => 0
  let cA : ℕ → Int := fun r => if r = 0 then lA 0 else mkScaled1Int (lA r) (aF r) (if r % 2 = 0 then false else negA)
  let cB : ℕ → Int := fun s => if s = 0 then lB 0 else mkScaled1Int (lB s) (bF s) (if s % 2 = 0 then false else (!negA))
  let pA := pack1NatE14 (aF 1) (aF 2) (aF 3) (aF 4) (aF 5) (aF 6) (aF 7) (aF 8) (aF 9) (aF 10) (aF 11) (aF 12) (aF 13) (aF 14) negA
    (lA 0) (lA 1) (lA 2) (lA 3) (lA 4) (lA 5) (lA 6) (lA 7) (lA 8) (lA 9) (lA 10) (lA 11) (lA 12) (lA 13) (lA 14)
  let pB := pack1NatE14 (bF 1) (bF 2) (bF 3) (bF 4) (bF 5) (bF 6) (bF 7) (bF 8) (bF 9) (bF 10) (bF 11) (bF 12) (bF 13) (bF 14) (!negA)
    (lB 0) (lB 1) (lB 2) (lB 3) (lB 4) (lB 5) (lB 6) (lB 7) (lB 8) (lB 9) (lB 10) (lB 11) (lB 12) (lB 13) (lB 14)
  obtain ⟨he, hp⟩ := opt_guard1_true
    (b := Nat.ble (Nat.mul (Nat.add wA 29) (Nat.add wB 29)) S)
    (e := finishP14Packed ad tail (Nat.add wA 29) (Nat.add wB 29) ma0 mb0 pA pB) hres
  obtain ⟨hba, hbb, rfl⟩ := finishP14Packed_some hp
  have ha1 := pwr1 ha1L ha1E
  have ha2 := step_pow_fl rfl (abs_nonneg α) hα1 ha1L ha1E ha1
  have ha3 := step_pow_fl rfl (abs_nonneg α) hα1 ha1L ha1E ha2
  have ha4 := step_pow_fl rfl (abs_nonneg α) hα1 ha1L ha1E ha3
  have ha5 := step_pow_fl rfl (abs_nonneg α) hα1 ha1L ha1E ha4
  have ha6 := step_pow_fl rfl (abs_nonneg α) hα1 ha1L ha1E ha5
  have ha7 := step_pow_fl rfl (abs_nonneg α) hα1 ha1L ha1E ha6
  have ha8 := step_pow_fl rfl (abs_nonneg α) hα1 ha1L ha1E ha7
  have ha9 := step_pow_fl rfl (abs_nonneg α) hα1 ha1L ha1E ha8
  have ha10 := step_pow_fl rfl (abs_nonneg α) hα1 ha1L ha1E ha9
  have ha11 := step_pow_fl rfl (abs_nonneg α) hα1 ha1L ha1E ha10
  have ha12 := step_pow_fl rfl (abs_nonneg α) hα1 ha1L ha1E ha11
  have ha13 := step_pow_fl rfl (abs_nonneg α) hα1 ha1L ha1E ha12
  have ha14 := step_pow_fl rfl (abs_nonneg α) hα1 ha1L ha1E ha13
  have hb1 := pwr1 hb1L hb1E
  have hb2 := step_pow_fl rfl (abs_nonneg β) hβ1 hb1L hb1E hb1
  have hb3 := step_pow_fl rfl (abs_nonneg β) hβ1 hb1L hb1E hb2
  have hb4 := step_pow_fl rfl (abs_nonneg β) hβ1 hb1L hb1E hb3
  have hb5 := step_pow_fl rfl (abs_nonneg β) hβ1 hb1L hb1E hb4
  have hb6 := step_pow_fl rfl (abs_nonneg β) hβ1 hb1L hb1E hb5
  have hb7 := step_pow_fl rfl (abs_nonneg β) hβ1 hb1L hb1E hb6
  have hb8 := step_pow_fl rfl (abs_nonneg β) hβ1 hb1L hb1E hb7
  have hb9 := step_pow_fl rfl (abs_nonneg β) hβ1 hb1L hb1E hb8
  have hb10 := step_pow_fl rfl (abs_nonneg β) hβ1 hb1L hb1E hb9
  have hb11 := step_pow_fl rfl (abs_nonneg β) hβ1 hb1L hb1E hb10
  have hb12 := step_pow_fl rfl (abs_nonneg β) hβ1 hb1L hb1E hb11
  have hb13 := step_pow_fl rfl (abs_nonneg β) hβ1 hb1L hb1E hb12
  have hb14 := step_pow_fl rfl (abs_nonneg β) hβ1 hb1L hb1E hb13
  have hSer := unpack1IntE14_err aF bF negA (!negA) lA lB hba hbb
  obtain ⟨wa0, wa⟩ := max_split (le_refl wA); obtain ⟨wa1, wa⟩ := max_split wa
  obtain ⟨wa2, wa⟩ := max_split wa; obtain ⟨wa3, wa⟩ := max_split wa
  obtain ⟨wa4, wa⟩ := max_split wa; obtain ⟨wa5, wa⟩ := max_split wa
  obtain ⟨wa6, wa⟩ := max_split wa; obtain ⟨wa7, wa⟩ := max_split wa
  obtain ⟨wa8, wa⟩ := max_split wa; obtain ⟨wa9, wa⟩ := max_split wa
  obtain ⟨wa10, wa⟩ := max_split wa; obtain ⟨wa11, wa⟩ := max_split wa
  obtain ⟨wa12, wa⟩ := max_split wa; obtain ⟨wa13, wa14⟩ := max_split wa
  obtain ⟨wb0, wb⟩ := max_split (le_refl wB); obtain ⟨wb1, wb⟩ := max_split wb
  obtain ⟨wb2, wb⟩ := max_split wb; obtain ⟨wb3, wb⟩ := max_split wb
  obtain ⟨wb4, wb⟩ := max_split wb; obtain ⟨wb5, wb⟩ := max_split wb
  obtain ⟨wb6, wb⟩ := max_split wb; obtain ⟨wb7, wb⟩ := max_split wb
  obtain ⟨wb8, wb⟩ := max_split wb; obtain ⟨wb9, wb⟩ := max_split wb
  obtain ⟨wb10, wb⟩ := max_split wb; obtain ⟨wb11, wb⟩ := max_split wb
  obtain ⟨wb12, wb⟩ := max_split wb; obtain ⟨wb13, wb14⟩ := max_split wb
  refine step3_assemble (P := 14) (CP := 2566) (tail := tail) (eA := Nat.add wA 29) (eB := Nat.add wB 29)
    (X := fun r => α ^ r * fA r) (Y := fun s => β ^ s * fB s) (cA := cA) (cB := cB)
    hadPos hAdBnd hdAbs hma0 hmb0 hAn step3_CP_all.2.2.2.2 (Nat.ble_eq.mp he) (fun r _ => hX1 r) (fun s _ => hY1 s)
    ?_ ?_ hSer
  · intro r hr; interval_cases r
    · exact c0_err α (P := 14) hma0 wa0
    · exact cr_err (P := 14) hαSgn hα1 (hfA1 1) hma1 (by decide) wa1 ha1
    · exact cr_err (P := 14) hαSgn hα1 (hfA1 2) hma2 (by decide) wa2 ha2
    · exact cr_err (P := 14) hαSgn hα1 (hfA1 3) hma3 (by decide) wa3 ha3
    · exact cr_err (P := 14) hαSgn hα1 (hfA1 4) hma4 (by decide) wa4 ha4
    · exact cr_err (P := 14) hαSgn hα1 (hfA1 5) hma5 (by decide) wa5 ha5
    · exact cr_err (P := 14) hαSgn hα1 (hfA1 6) hma6 (by decide) wa6 ha6
    · exact cr_err (P := 14) hαSgn hα1 (hfA1 7) hma7 (by decide) wa7 ha7
    · exact cr_err (P := 14) hαSgn hα1 (hfA1 8) hma8 (by decide) wa8 ha8
    · exact cr_err (P := 14) hαSgn hα1 (hfA1 9) hma9 (by decide) wa9 ha9
    · exact cr_err (P := 14) hαSgn hα1 (hfA1 10) hma10 (by decide) wa10 ha10
    · exact cr_err (P := 14) hαSgn hα1 (hfA1 11) hma11 (by decide) wa11 ha11
    · exact cr_err (P := 14) hαSgn hα1 (hfA1 12) hma12 (by decide) wa12 ha12
    · exact cr_err (P := 14) hαSgn hα1 (hfA1 13) hma13 (by decide) wa13 ha13
    · exact cr_err (P := 14) hαSgn hα1 (hfA1 14) hma14 (by decide) wa14 ha14
  · intro s hs; interval_cases s
    · exact c0_err β (P := 14) hmb0 wb0
    · exact cr_err (P := 14) hβSgn hβ1 (hfB1 1) hmb1 (by decide) wb1 hb1
    · exact cr_err (P := 14) hβSgn hβ1 (hfB1 2) hmb2 (by decide) wb2 hb2
    · exact cr_err (P := 14) hβSgn hβ1 (hfB1 3) hmb3 (by decide) wb3 hb3
    · exact cr_err (P := 14) hβSgn hβ1 (hfB1 4) hmb4 (by decide) wb4 hb4
    · exact cr_err (P := 14) hβSgn hβ1 (hfB1 5) hmb5 (by decide) wb5 hb5
    · exact cr_err (P := 14) hβSgn hβ1 (hfB1 6) hmb6 (by decide) wb6 hb6
    · exact cr_err (P := 14) hβSgn hβ1 (hfB1 7) hmb7 (by decide) wb7 hb7
    · exact cr_err (P := 14) hβSgn hβ1 (hfB1 8) hmb8 (by decide) wb8 hb8
    · exact cr_err (P := 14) hβSgn hβ1 (hfB1 9) hmb9 (by decide) wb9 hb9
    · exact cr_err (P := 14) hβSgn hβ1 (hfB1 10) hmb10 (by decide) wb10 hb10
    · exact cr_err (P := 14) hβSgn hβ1 (hfB1 11) hmb11 (by decide) wb11 hb11
    · exact cr_err (P := 14) hβSgn hβ1 (hfB1 12) hmb12 (by decide) wb12 hb12
    · exact cr_err (P := 14) hβSgn hβ1 (hfB1 13) hmb13 (by decide) wb13 hb13
    · exact cr_err (P := 14) hβSgn hβ1 (hfB1 14) hmb14 (by decide) wb14 hb14

theorem evalM2LEnergyStep3Body_sound {N : ℕ} {e G : ℕ → ℝ} {getKnot : Nat → Int} {getHeight getSlope : Nat → Iv}
    (hD : DataValid N e G getKnot getHeight getSlope)
    {a1 a2 b1 b2 : ℕ} {mA mB : Int} {hAN hBN wAN wBN : ℕ} {MA MB : List Iv}
    {negA : Bool} {ad : ℕ} {res : Iv}
    (hA : NodeValid N e G (a1, a2, mA, Int.ofNat hAN, Int.ofNat wAN, MA))
    (hB : NodeValid N e G (b1, b2, mB, Int.ofNat hBN, Int.ofNat wBN, MB))
    (hAdBnd : (mA - mB).natAbs < S * 2 ^ 128)
    (hsa : intSignAbs (Int.sub mA mB) = (negA, ad))
    (had0 : Nat.beq ad 0 = false)
    (hres : evalM2LEnergyStep3Body (a1, a2, mA, Int.ofNat hAN, Int.ofNat wAN, MA)
      (b1, b2, mB, Int.ofNat hBN, Int.ofNat wBN, MB) hAN hBN wAN wBN ad negA = some res) :
    InIv (blockEnergy e G a1 a2 b1 b2) res := by
  obtain ⟨ma0, ma1, ma2, ma3, ma4, ma5, ma6, ma7, ma8, ma9, ma10, ma11, ma12, ma13, ma14, rfl⟩ := list_eq_15_s3 hA.2.2.2.2.2.1
  obtain ⟨mb0, mb1, mb2, mb3, mb4, mb5, mb6, mb7, mb8, mb9, mb10, mb11, mb12, mb13, mb14, rfl⟩ := list_eq_15_s3 hB.2.2.2.2.2.1
  have hadPos : 0 < ad := by cases h : ad with | zero => rw [h] at had0; cases had0 | succ _ => exact Nat.succ_pos _
  obtain ⟨hadEq, hdAbs, hdSgn⟩ := step3_intSignAbs_eq hsa hadPos
  have hAdBnd' : ad < S * 2 ^ 128 := by rw [hadEq]; exact hAdBnd
  let hs := Nat.add hAN hBN
  let adm1 := Nat.sub ad 1
  let rhoHi := Nat.div (Nat.add (Nat.mul S hs) adm1) ad
  let a1N := Nat.div (Nat.mul S hAN) ad
  let aHiN := Nat.div (Nat.add (Nat.mul S hAN) adm1) ad
  let b1N := Nat.div (Nat.mul S hBN) ad
  let bHiN := Nat.div (Nat.add (Nat.mul S hBN) adm1) ad
  let a2H := mulCeilS aHiN aHiN; let b2H := mulCeilS bHiN bHiN; let abH := mulCeilS aHiN bHiN
  let v2N := Nat.add (mulCeilS a2H (mulCeilS (ivAbsHiNat ma2) (ivAbsHiNat mb0)))
    (Nat.add (Nat.mul 2 (mulCeilS abH (mulCeilS (ivAbsHiNat ma1) (ivAbsHiNat mb1))))
             (mulCeilS b2H (mulCeilS (ivAbsHiNat ma0) (ivAbsHiNat mb2))))
  let t2 := energyTailFromVar v2N rhoHi rhoHi 2
  let a4H := mulCeilS a2H a2H; let b4H := mulCeilS b2H b2H
  let a3bH := mulCeilS a2H abH; let a2b2H := mulCeilS a2H b2H; let ab3H := mulCeilS abH b2H
  let v4N := Nat.add (mulCeilS a4H (mulCeilS (ivAbsHiNat ma4) (ivAbsHiNat mb0)))
    (Nat.add (Nat.mul 4 (mulCeilS a3bH (mulCeilS (ivAbsHiNat ma3) (ivAbsHiNat mb1))))
    (Nat.add (Nat.mul 6 (mulCeilS a2b2H (mulCeilS (ivAbsHiNat ma2) (ivAbsHiNat mb2))))
    (Nat.add (Nat.mul 4 (mulCeilS ab3H (mulCeilS (ivAbsHiNat ma1) (ivAbsHiNat mb3))))
             (mulCeilS b4H (mulCeilS (ivAbsHiNat ma0) (ivAbsHiNat mb4))))))
  let t4 := energyTailFromVar v4N rhoHi rhoHi 4
  let rp2 := mulCeilS rhoHi rhoHi; let rp3 := mulCeilS rp2 rhoHi
  let t6 := energyTailFromVar v4N rp3 rhoHi 6
  let rp4 := mulCeilS rp2 rp2; let rp7 := mulCeilS rp4 rp3
  let t10 := energyTailFromVar v4N rp7 rhoHi 10
  let rp11 := mulCeilS rp7 rp4
  let t14 := energyTailFromVar v4N rp11 rhoHi 14
  obtain ⟨hok, hres1⟩ := opt_guard1_true (b := Nat.ble rhoHi Sm1 && Nat.ble wAN S && Nat.ble wBN S) hres
  have hs2 : step3Stage2
      (a1, a2, mA, Int.ofNat hAN, Int.ofNat wAN,
        [ma0, ma1, ma2, ma3, ma4, ma5, ma6, ma7, ma8, ma9, ma10, ma11, ma12, ma13, ma14])
      (b1, b2, mB, Int.ofNat hBN, Int.ofNat wBN,
        [mb0, mb1, mb2, mb3, mb4, mb5, mb6, mb7, mb8, mb9, mb10, mb11, mb12, mb13, mb14])
      ad hs rhoHi a1N b1N a2H b2H abH negA
      ma0 ma1 ma2 ma3 ma4 ma5 ma6 ma7 ma8 ma9 ma10 ma11 ma12 ma13 ma14
      mb0 mb1 mb2 mb3 mb4 mb5 mb6 mb7 mb8 mb9 mb10 mb11 mb12 mb13 mb14 = some res := hres1
  have hcase :
      evalM2LEnergy1IntP2 ad a1N b1N t2 negA ma0 ma1 ma2 mb0 mb1 mb2 = some res ∨
      evalM2LEnergy1IntP4 ad a1N b1N t4 negA ma0 ma1 ma2 ma3 ma4 mb0 mb1 mb2 mb3 mb4 = some res ∨
      evalM2LEnergy1IntP6 ad a1N b1N t6 negA ma0 ma1 ma2 ma3 ma4 ma5 ma6 mb0 mb1 mb2 mb3 mb4 mb5 mb6 = some res ∨
      evalM2LEnergy1IntP10 ad a1N b1N t10 negA
        ma0 ma1 ma2 ma3 ma4 ma5 ma6 ma7 ma8 ma9 ma10 mb0 mb1 mb2 mb3 mb4 mb5 mb6 mb7 mb8 mb9 mb10 = some res ∨
      evalM2LEnergy1IntP14 ad a1N b1N t14 negA
        ma0 ma1 ma2 ma3 ma4 ma5 ma6 ma7 ma8 ma9 ma10 ma11 ma12 ma13 ma14
        mb0 mb1 mb2 mb3 mb4 mb5 mb6 mb7 mb8 mb9 mb10 mb11 mb12 mb13 mb14 = some res ∨
      (Nat.ble ad (Nat.mul 4 hs) = false ∧
        res = evalM2LEnergy (a1, a2, mA, Int.ofNat hAN, Int.ofNat wAN,
          [ma0, ma1, ma2, ma3, ma4, ma5, ma6, ma7, ma8, ma9, ma10, ma11, ma12, ma13, ma14])
        (b1, b2, mB, Int.ofNat hBN, Int.ofNat wBN,
          [mb0, mb1, mb2, mb3, mb4, mb5, mb6, mb7, mb8, mb9, mb10, mb11, mb12, mb13, mb14])) := by
    rcases step3Stage2_step hs2 with h2 | hs4
    · exact Or.inl h2
    rcases step3Stage4_step (v4 := v4N) hs4 with h4 | hs6
    · exact Or.inr (Or.inl h4)
    rcases step3Stage6_step (rp2 := rp2) (rp3 := rp3) hs6 with h6 | hs10
    · exact Or.inr (Or.inr (Or.inl h6))
    rcases step3Stage10_step (rp4 := rp4) (rp7 := rp7) hs10 with h10 | hs14
    · exact Or.inr (Or.inr (Or.inr (Or.inl h10)))
    rcases step3Stage14_step (t14 := t14) hs14 with h14 | hfb
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h14))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hfb))))
  simp only [Bool.and_eq_true] at hok
  have hrhoLt : rhoHi < S := by have := Nat.ble_eq.mp hok.1.1; change rhoHi ≤ S - 1 at this; have := S_pos; omega
  have hwAS : wAN ≤ S := Nat.ble_eq.mp hok.1.2
  have hwBS : wBN ≤ S := Nat.ble_eq.mp hok.2
  have hhsLt : hAN + hBN < ad := by
    by_contra hge; push Not at hge
    have h1 : S * ad ≤ S * (hAN + hBN) := Nat.mul_le_mul_left S hge
    have h2 : S ≤ (S * (hAN + hBN) + (ad - 1)) / ad := by
      rw [Nat.le_div_iff_mul_le hadPos]; nlinarith
    change (S * (hAN + hBN) + (ad - 1)) / ad < S at hrhoLt; omega
  have hsep : (Int.ofNat hAN + Int.ofNat hBN).natAbs < (mA - mB).natAbs := by
    rw [← hadEq]; change ((hAN : Int) + (hBN : Int)).natAbs < ad; omega
  set mAR : ℝ := (mA : ℝ) / S; set hAR : ℝ := ((Int.ofNat hAN : Int) : ℝ) / S
  set mBR : ℝ := (mB : ℝ) / S; set hBR : ℝ := ((Int.ofNat hBN : Int) : ℝ) / S
  set dR : ℝ := mAR - mBR
  set α : ℝ := hAR / dR; set β : ℝ := -hBR / dR
  set ρ : ℝ := (hAR + hBR) / |dR|
  set fA : ℕ → ℝ := fun r => blockNormMoment e G a1 a2 mAR hAR r
  set fB : ℕ → ℝ := fun s => blockNormMoment e G b1 b2 mBR hBR s
  have hAR_eq : hAR = (hAN : ℝ) / S := by simp [hAR]
  have hBR_eq : hBR = (hBN : ℝ) / S := by simp [hBR]
  have hαAbs : |α| = (hAN : ℝ) / (ad : ℝ) := by
    dsimp [α, dR, mAR, mBR]; rw [abs_div, hAR_eq, hdAbs, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) Sr_pos.le),
      div_div_div_cancel_right₀ Sr_pos.ne']
  have hβAbs : |β| = (hBN : ℝ) / (ad : ℝ) := by
    dsimp [β, dR, mAR, mBR]; rw [abs_div, abs_neg, hBR_eq, hdAbs, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) Sr_pos.le),
      div_div_div_cancel_right₀ Sr_pos.ne']
  have hρEq : ρ = ((hs : ℕ) : ℝ) / (ad : ℝ) := by
    dsimp [ρ, dR, mAR, mBR, hs]; rw [hAR_eq, hBR_eq, hdAbs, ← add_div, div_div_div_cancel_right₀ Sr_pos.ne']; push_cast; rfl
  have hαSgn : α = (if negA then -1 else 1) * |α| := by
    rw [hαAbs]; dsimp only [α]; rw [hdSgn, hAR_eq, hdAbs]
    have hd0 : (ad : ℝ) ≠ 0 := (Nat.cast_pos.mpr hadPos).ne'
    cases negA <;> simp <;> field_simp [Sr_pos.ne', hd0]
  have hβSgn : β = (if !negA then -1 else 1) * |β| := by
    rw [hβAbs]; dsimp only [β]; rw [hdSgn, hBR_eq, hdAbs]
    have hd0 : (ad : ℝ) ≠ 0 := (Nat.cast_pos.mpr hadPos).ne'
    cases negA <;> simp <;> field_simp [Sr_pos.ne', hd0]
  have hαBnd := step3_ratio_bounds (hN := hAN) hadPos (by omega)
  have hβBnd := step3_ratio_bounds (hN := hBN) hadPos (by omega)
  have hρBnd := step3_ratio_bounds (hN := hs) hadPos (by dsimp [hs]; omega)
  rw [← hαAbs] at hαBnd; rw [← hβAbs] at hβBnd; rw [← hρEq] at hρBnd
  have hρ1 : ρ < 1 := by
    rw [hρEq, div_lt_one (Nat.cast_pos.mpr hadPos)]; exact_mod_cast hhsLt
  have hfA1 : ∀ r, |fA r| ≤ 1 := fun r =>
    (blockNormMoment_abs_le_w hD hA r).trans ((div_le_one Sr_pos).mpr (by simpa using (Nat.cast_le (α := ℝ).mpr hwAS)))
  have hfB1 : ∀ s, |fB s| ≤ 1 := fun s =>
    (blockNormMoment_abs_le_w hD hB s).trans ((div_le_one Sr_pos).mpr (by simpa using (Nat.cast_le (α := ℝ).mpr hwBS)))
  have hX1 : ∀ r, |α ^ r * fA r| ≤ 1 := fun r => by
    rw [abs_mul, abs_pow]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg α) hαBnd.2.1)).trans (hfA1 r)
  have hY1 : ∀ s, |β ^ s * fB s| ≤ 1 := fun s => by
    rw [abs_mul, abs_pow]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg β) hβBnd.2.1)).trans (hfB1 s)
  have hmA := hA.2.2.2.2.2.2.1; have hmB := hB.2.2.2.2.2.2.1
  have hma0 : InIv (fA 0) ma0 := by simpa [fA, mAR, hAR] using hmA 0 (by decide)
  have hma1 : InIv (fA 1) ma1 := by simpa [fA, mAR, hAR] using hmA 1 (by decide)
  have hma2 : InIv (fA 2) ma2 := by simpa [fA, mAR, hAR] using hmA 2 (by decide)
  have hma3 : InIv (fA 3) ma3 := by simpa [fA, mAR, hAR] using hmA 3 (by decide)
  have hma4 : InIv (fA 4) ma4 := by simpa [fA, mAR, hAR] using hmA 4 (by decide)
  have hma5 : InIv (fA 5) ma5 := by simpa [fA, mAR, hAR] using hmA 5 (by decide)
  have hma6 : InIv (fA 6) ma6 := by simpa [fA, mAR, hAR] using hmA 6 (by decide)
  have hma7 : InIv (fA 7) ma7 := by simpa [fA, mAR, hAR] using hmA 7 (by decide)
  have hma8 : InIv (fA 8) ma8 := by simpa [fA, mAR, hAR] using hmA 8 (by decide)
  have hma9 : InIv (fA 9) ma9 := by simpa [fA, mAR, hAR] using hmA 9 (by decide)
  have hma10 : InIv (fA 10) ma10 := by simpa [fA, mAR, hAR] using hmA 10 (by decide)
  have hma11 : InIv (fA 11) ma11 := by simpa [fA, mAR, hAR] using hmA 11 (by decide)
  have hma12 : InIv (fA 12) ma12 := by simpa [fA, mAR, hAR] using hmA 12 (by decide)
  have hma13 : InIv (fA 13) ma13 := by simpa [fA, mAR, hAR] using hmA 13 (by decide)
  have hma14 : InIv (fA 14) ma14 := by simpa [fA, mAR, hAR] using hmA 14 (by decide)
  have hmb0 : InIv (fB 0) mb0 := by simpa [fB, mBR, hBR] using hmB 0 (by decide)
  have hmb1 : InIv (fB 1) mb1 := by simpa [fB, mBR, hBR] using hmB 1 (by decide)
  have hmb2 : InIv (fB 2) mb2 := by simpa [fB, mBR, hBR] using hmB 2 (by decide)
  have hmb3 : InIv (fB 3) mb3 := by simpa [fB, mBR, hBR] using hmB 3 (by decide)
  have hmb4 : InIv (fB 4) mb4 := by simpa [fB, mBR, hBR] using hmB 4 (by decide)
  have hmb5 : InIv (fB 5) mb5 := by simpa [fB, mBR, hBR] using hmB 5 (by decide)
  have hmb6 : InIv (fB 6) mb6 := by simpa [fB, mBR, hBR] using hmB 6 (by decide)
  have hmb7 : InIv (fB 7) mb7 := by simpa [fB, mBR, hBR] using hmB 7 (by decide)
  have hmb8 : InIv (fB 8) mb8 := by simpa [fB, mBR, hBR] using hmB 8 (by decide)
  have hmb9 : InIv (fB 9) mb9 := by simpa [fB, mBR, hBR] using hmB 9 (by decide)
  have hmb10 : InIv (fB 10) mb10 := by simpa [fB, mBR, hBR] using hmB 10 (by decide)
  have hmb11 : InIv (fB 11) mb11 := by simpa [fB, mBR, hBR] using hmB 11 (by decide)
  have hmb12 : InIv (fB 12) mb12 := by simpa [fB, mBR, hBR] using hmB 12 (by decide)
  have hmb13 : InIv (fB 13) mb13 := by simpa [fB, mBR, hBR] using hmB 13 (by decide)
  have hmb14 : InIv (fB 14) mb14 := by simpa [fB, mBR, hBR] using hmB 14 (by decide)
  have ha2H : (S : ℝ) * |α| ^ 2 ≤ (a2H : ℝ) := by
    rw [sq]; exact mulCeilS_spec (abs_nonneg α) (abs_nonneg α) hαBnd.2.2.2.2 hαBnd.2.2.2.2
  have hb2H : (S : ℝ) * |β| ^ 2 ≤ (b2H : ℝ) := by
    rw [sq]; exact mulCeilS_spec (abs_nonneg β) (abs_nonneg β) hβBnd.2.2.2.2 hβBnd.2.2.2.2
  have habH : (S : ℝ) * (|α| * |β|) ≤ (abH : ℝ) :=
    mulCeilS_spec (abs_nonneg α) (abs_nonneg β) hαBnd.2.2.2.2 hβBnd.2.2.2.2
  have hv4 : (S : ℝ) * (∑ r ∈ Finset.range 5, ((Nat.choose 4 r : ℕ) : ℝ) *
      ((|α| ^ r * |fA r|) * (|β| ^ (4 - r) * |fB (4 - r)|))) ≤ (v4N : ℝ) := by
    have hrew : ∑ r ∈ Finset.range 5, ((Nat.choose 4 r : ℕ) : ℝ) * ((|α| ^ r * |fA r|) * (|β| ^ (4 - r) * |fB (4 - r)|)) =
        |α| ^ 4 * |fA 4| * |fB 0| + 4 * (|α| ^ 3 * |β|) * |fA 3| * |fB 1| + 6 * (|α| ^ 2 * |β| ^ 2) * |fA 2| * |fB 2| +
        4 * (|α| * |β| ^ 3) * |fA 1| * |fB 3| + |β| ^ 4 * |fA 0| * |fB 4| := by
      simp [Finset.sum_range_succ, Nat.choose]; ring
    rw [hrew]
    exact step3_v4_spec (abs_nonneg α) (abs_nonneg β)
      (by rw [show |α| ^ 4 = |α| ^ 2 * |α| ^ 2 by ring]; exact mulCeilS_spec (sq_nonneg _) (sq_nonneg _) ha2H ha2H)
      (by rw [show |β| ^ 4 = |β| ^ 2 * |β| ^ 2 by ring]; exact mulCeilS_spec (sq_nonneg _) (sq_nonneg _) hb2H hb2H)
      (by rw [show |α| ^ 3 * |β| = |α| ^ 2 * (|α| * |β|) by ring]; exact mulCeilS_spec (sq_nonneg _) (mul_nonneg (abs_nonneg _) (abs_nonneg _)) ha2H habH)
      (mulCeilS_spec (sq_nonneg _) (sq_nonneg _) ha2H hb2H)
      (by rw [show |α| * |β| ^ 3 = (|α| * |β|) * |β| ^ 2 by ring]; exact mulCeilS_spec (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (sq_nonneg _) habH hb2H)
      (ivAbsHiNat_spec hma0) (ivAbsHiNat_spec hma1) (ivAbsHiNat_spec hma2) (ivAbsHiNat_spec hma3) (ivAbsHiNat_spec hma4)
      (ivAbsHiNat_spec hmb0) (ivAbsHiNat_spec hmb1) (ivAbsHiNat_spec hmb2) (ivAbsHiNat_spec hmb3) (ivAbsHiNat_spec hmb4)
  have hAnM4 : ∀ (P rp : Nat), 4 ≤ P → (S : ℝ) * ρ ^ (P - 3) ≤ (rp : ℝ) →
      (S : ℝ) * |blockEnergy e G a1 a2 b1 b2 - (fA 0 * fB 0 * Real.log |dR| +
        ∑ k ∈ Finset.range P, (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) *
          ∑ r ∈ Finset.range (k + 2), ((Nat.choose (k + 1) r : ℕ) : ℝ) * ((α ^ r * fA r) * (β ^ (k + 1 - r) * fB (k + 1 - r))))| ≤
      (energyTailFromVar v4N rp rhoHi P : ℝ) := fun P rp hP4 hrp => by
    have han := evalM2LEnergy_analytic_err_even 2 P (by omega) hD hA hB hsep
    refine (mul_le_mul_of_nonneg_left han Sr_pos.le).trans ?_
    have hV0 : 0 ≤ ∑ r ∈ Finset.range 5, ((Nat.choose 4 r : ℕ) : ℝ) * ((|α| ^ r * |fA r|) * (|β| ^ (4 - r) * |fB (4 - r)|)) :=
      Finset.sum_nonneg fun r _ => by positivity
    have htail := energyTailFromVar_spec (P := P) hV0 (pow_nonneg hρBnd.1 (P - 3)) hρ1 hv4 hrp hρBnd.2.2.2.2 hrhoLt
    have hsub : P + 1 - 2 * 2 = P - 3 := by omega
    have hrew : (S : ℝ) * (ρ ^ (P + 1 - 2 * 2) / (((P + 1 : ℕ) : ℝ) * (1 - ρ)) *
          ∑ r ∈ Finset.range 5, ((Nat.choose 4 r : ℕ) : ℝ) * ((|α| ^ r * |fA r|) * (|β| ^ (4 - r) * |fB (4 - r)|))) =
        (S : ℝ) * ((∑ r ∈ Finset.range 5, ((Nat.choose 4 r : ℕ) : ℝ) * ((|α| ^ r * |fA r|) * (|β| ^ (4 - r) * |fB (4 - r)|))) *
          (ρ ^ (P - 3) / (((P + 1 : ℕ) : ℝ) * (1 - ρ)))) := by
      rw [hsub]; ring
    rw [hrew]; exact htail
  have hrp2 : (S : ℝ) * ρ ^ 2 ≤ (rp2 : ℝ) := by rw [sq]; exact mulCeilS_spec hρBnd.1 hρBnd.1 hρBnd.2.2.2.2 hρBnd.2.2.2.2
  have hrp3 : (S : ℝ) * ρ ^ 3 ≤ (rp3 : ℝ) := by rw [pow_succ]; exact mulCeilS_spec (sq_nonneg ρ) hρBnd.1 hrp2 hρBnd.2.2.2.2
  have hrp4 : (S : ℝ) * ρ ^ 4 ≤ (rp4 : ℝ) := by
    rw [show ρ ^ 4 = ρ ^ 2 * ρ ^ 2 by ring]; exact mulCeilS_spec (sq_nonneg _) (sq_nonneg _) hrp2 hrp2
  have hrp7 : (S : ℝ) * ρ ^ 7 ≤ (rp7 : ℝ) := by
    rw [show ρ ^ 7 = ρ ^ 4 * ρ ^ 3 by ring]; exact mulCeilS_spec (pow_nonneg hρBnd.1 4) (pow_nonneg hρBnd.1 3) hrp4 hrp3
  have hrp11 : (S : ℝ) * ρ ^ 11 ≤ (rp11 : ℝ) := by
    rw [show ρ ^ 11 = ρ ^ 7 * ρ ^ 4 by ring]; exact mulCeilS_spec (pow_nonneg hρBnd.1 7) (pow_nonneg hρBnd.1 4) hrp7 hrp4
  rcases hcase with h2 | h4 | h6 | h10 | h14 | ⟨h4x, hfb⟩
  · have hv2 : (S : ℝ) * (∑ r ∈ Finset.range 3, ((Nat.choose 2 r : ℕ) : ℝ) *
        ((|α| ^ r * |fA r|) * (|β| ^ (2 - r) * |fB (2 - r)|))) ≤ (v2N : ℝ) := by
      have hrew : ∑ r ∈ Finset.range 3, ((Nat.choose 2 r : ℕ) : ℝ) * ((|α| ^ r * |fA r|) * (|β| ^ (2 - r) * |fB (2 - r)|)) =
          |α| ^ 2 * |fA 2| * |fB 0| + 2 * (|α| * |β|) * |fA 1| * |fB 1| + |β| ^ 2 * |fA 0| * |fB 2| := by
        simp [Finset.sum_range_succ, Nat.choose]; ring
      rw [hrew]
      exact step3_v2_spec (abs_nonneg α) (abs_nonneg β) ha2H hb2H habH
        (ivAbsHiNat_spec hma0) (ivAbsHiNat_spec hma1) (ivAbsHiNat_spec hma2)
        (ivAbsHiNat_spec hmb0) (ivAbsHiNat_spec hmb1) (ivAbsHiNat_spec hmb2)
    have ht2_an : (S : ℝ) * |blockEnergy e G a1 a2 b1 b2 - (fA 0 * fB 0 * Real.log |dR| +
        ∑ k ∈ Finset.range 2, (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) *
          ∑ r ∈ Finset.range (k + 2), ((Nat.choose (k + 1) r : ℕ) : ℝ) * ((α ^ r * fA r) * (β ^ (k + 1 - r) * fB (k + 1 - r))))| ≤
        (t2 : ℝ) := by
      have han := evalM2LEnergy_analytic_err_even 1 2 (by omega) hD hA hB hsep
      refine (mul_le_mul_of_nonneg_left han Sr_pos.le).trans ?_
      have hV0 : 0 ≤ ∑ r ∈ Finset.range 3, ((Nat.choose 2 r : ℕ) : ℝ) * ((|α| ^ r * |fA r|) * (|β| ^ (2 - r) * |fB (2 - r)|)) :=
        Finset.sum_nonneg fun r _ => by positivity
      have htail := energyTailFromVar_spec (P := 2) hV0 hρBnd.1 hρ1 hv2 hρBnd.2.2.2.2 hρBnd.2.2.2.2 hrhoLt
      have hrew : (S : ℝ) * (ρ ^ (2 + 1 - 2 * 1) / (((2 + 1 : ℕ) : ℝ) * (1 - ρ)) *
            ∑ r ∈ Finset.range 3, ((Nat.choose 2 r : ℕ) : ℝ) * ((|α| ^ r * |fA r|) * (|β| ^ (2 - r) * |fB (2 - r)|))) =
          (S : ℝ) * ((∑ r ∈ Finset.range 3, ((Nat.choose 2 r : ℕ) : ℝ) * ((|α| ^ r * |fA r|) * (|β| ^ (2 - r) * |fB (2 - r)|))) *
            (ρ / (((2 + 1 : ℕ) : ℝ) * (1 - ρ)))) := by
        rw [show (2 + 1 - 2 * 1 : ℕ) = 1 from rfl, pow_one]; ring
      rw [hrew]; exact htail
    exact step3_P2_sound hadPos hAdBnd' hdAbs hαSgn hβSgn hαBnd.2.1 hβBnd.2.1
      hαBnd.2.2.1 hαBnd.2.2.2.1 hβBnd.2.2.1 hβBnd.2.2.2.1 hfA1 hfB1 hX1 hY1
      hma0 hma1 hma2 hmb0 hmb1 hmb2 ht2_an h2
  · exact step3_P4_sound hadPos hAdBnd' hdAbs hαSgn hβSgn hαBnd.2.1 hβBnd.2.1
      hαBnd.2.2.1 hαBnd.2.2.2.1 hβBnd.2.2.1 hβBnd.2.2.2.1 hfA1 hfB1 hX1 hY1
      hma0 hma1 hma2 hma3 hma4 hmb0 hmb1 hmb2 hmb3 hmb4
      (hAnM4 4 rhoHi (by omega) (by rw [show (4 - 3 : ℕ) = 1 from rfl, pow_one]; exact hρBnd.2.2.2.2)) h4
  · exact step3_P6_sound hadPos hAdBnd' hdAbs hαSgn hβSgn hαBnd.2.1 hβBnd.2.1
      hαBnd.2.2.1 hαBnd.2.2.2.1 hβBnd.2.2.1 hβBnd.2.2.2.1 hfA1 hfB1 hX1 hY1
      hma0 hma1 hma2 hma3 hma4 hma5 hma6 hmb0 hmb1 hmb2 hmb3 hmb4 hmb5 hmb6
      (hAnM4 6 rp3 (by omega) hrp3) h6
  · exact step3_P10_sound hadPos hAdBnd' hdAbs hαSgn hβSgn hαBnd.2.1 hβBnd.2.1
      hαBnd.2.2.1 hαBnd.2.2.2.1 hβBnd.2.2.1 hβBnd.2.2.2.1 hfA1 hfB1 hX1 hY1
      hma0 hma1 hma2 hma3 hma4 hma5 hma6 hma7 hma8 hma9 hma10
      hmb0 hmb1 hmb2 hmb3 hmb4 hmb5 hmb6 hmb7 hmb8 hmb9 hmb10
      (hAnM4 10 rp7 (by omega) hrp7) h10
  · exact step3_P14_sound hadPos hAdBnd' hdAbs hαSgn hβSgn hαBnd.2.1 hβBnd.2.1
      hαBnd.2.2.1 hαBnd.2.2.2.1 hβBnd.2.2.1 hβBnd.2.2.2.1 hfA1 hfB1 hX1 hY1
      hma0 hma1 hma2 hma3 hma4 hma5 hma6 hma7 hma8 hma9 hma10 hma11 hma12 hma13 hma14
      hmb0 hmb1 hmb2 hmb3 hmb4 hmb5 hmb6 hmb7 hmb8 hmb9 hmb10 hmb11 hmb12 hmb13 hmb14
      (hAnM4 14 rp11 (by omega) hrp11) h14
  · subst hfb
    have hws : isWellSep mA (Int.ofNat hAN) mB (Int.ofNat hBN) = true := by
      have h4lt : 4 * (hAN + hBN) < ad := by
        by_contra hle; push Not at hle
        have ht := Nat.ble_eq.mpr hle; change Nat.ble ad (Nat.mul 4 hs) = true at ht
        rw [ht] at h4x; cases h4x
      have hhs : (Int.ofNat hAN + Int.ofNat hBN).natAbs = hAN + hBN := by
        change ((hAN : Int) + (hBN : Int)).natAbs = hAN + hBN; omega
      simp only [isWellSep, Bool.and_eq_true, decide_eq_true_eq, hhs, ← hadEq]
      exact ⟨hadPos, h4lt⟩
    exact evalM2LEnergy_sound hD hA hB hws hAdBnd

end Trace86.Fmm

module

public import Trace86.FmmPureNat
public import AuxCommon.LogDivSound
public import Trace86.FmmEnergySound3
public import Trace86.FmmNatFastSound7b
import Trace86.FmmPanelSound4

@[expose] public section

open MeasureTheory Set Real AuxCore

namespace Trace86.Fmm

def InSNat (x : ℝ) (s : SNat) : Prop :=
  match s.1 with
  | false => (s.2.1 : ℝ) ≤ (S : ℝ) * x ∧ (S : ℝ) * x ≤ (s.2.2 : ℝ)
  | true => -(s.2.2 : ℝ) ≤ (S : ℝ) * x ∧ (S : ℝ) * x ≤ -(s.2.1 : ℝ)

def InAcc1 (x : ℝ) (a : Acc1) : Prop :=
  (a.1 : ℝ) - (a.2.1 : ℝ) ≤ (S : ℝ) * x ∧ (S : ℝ) * x ≤ (a.2.2.1 : ℝ) - (a.2.2.2 : ℝ)

def Acc4Encl (f : ℝ → ℝ) (m h : ℝ) (a : Acc4) : Prop :=
  ∀ u : ℝ, |u| ≤ 1 →
    ∃ c0 c1 c2 c3 : ℝ,
      InAcc1 c0 a.1 ∧ InAcc1 c1 a.2.1 ∧ InAcc1 c2 a.2.2.1 ∧ InAcc1 c3 a.2.2.2 ∧
      f (m + h * u) = c0 + c1 * u + c2 * u ^ 2 + c3 * u ^ 3

lemma acc1Zero_spec : InAcc1 0 acc1Zero := by
  simp [InAcc1, acc1Zero]

lemma acc1FromIv_spec {x : ℝ} {v : Iv} (hv : InIv x v) : InAcc1 x (acc1FromIv v) := by
  rcases v with ⟨v1, v2⟩
  rcases hv with ⟨h1, h2⟩
  cases v1 <;> cases v2 <;> simp only [acc1FromIv, InAcc1, Int.ofNat_eq_natCast, Int.cast_negSucc,
    Int.cast_natCast, Nat.cast_zero, sub_zero, zero_sub, Nat.add_eq] at h1 h2 ⊢ <;>
    exact ⟨by push_cast at h1 ⊢; linarith, by push_cast at h2 ⊢; linarith⟩

lemma acc1ToIv_spec {x : ℝ} {a : Acc1} (ha : InAcc1 x a) : InIv x (acc1ToIv a) := by
  rcases ha with ⟨h1, h2⟩
  dsimp only [InIv, acc1ToIv]
  change ((Int.ofNat a.1 - Int.ofNat a.2.1 : Int) : ℝ) ≤ _ ∧ _ ≤ ((Int.ofNat a.2.2.1 - Int.ofNat a.2.2.2 : Int) : ℝ)
  push_cast; exact ⟨h1, h2⟩

lemma acc4FromPoly3_spec {f : ℝ → ℝ} {m h : ℝ} {p : Poly3} (hp : Poly3Encl f m h p) :
    Acc4Encl f m h (acc4FromPoly3 p) := fun u hu => by
  obtain ⟨c0, c1, c2, c3, h0, h1, h2, h3, heq⟩ := hp u hu
  exact ⟨c0, c1, c2, c3, acc1FromIv_spec h0, acc1FromIv_spec h1, acc1FromIv_spec h2, acc1FromIv_spec h3, heq⟩

lemma acc4ToPoly3_spec {f : ℝ → ℝ} {m h : ℝ} {a : Acc4} (ha : Acc4Encl f m h a) :
    Poly3Encl f m h (acc4ToPoly3 a) := fun u hu => by
  obtain ⟨c0, c1, c2, c3, h0, h1, h2, h3, heq⟩ := ha u hu
  exact ⟨c0, c1, c2, c3, acc1ToIv_spec h0, acc1ToIv_spec h1, acc1ToIv_spec h2, acc1ToIv_spec h3, heq⟩

lemma acc1AddIv_spec {x y : ℝ} {a : Acc1} {v : Iv} (ha : InAcc1 x a) (hv : InIv y v) :
    InAcc1 (x + y) (acc1AddIv a v) := by
  rcases v with ⟨v1, v2⟩
  rcases ha with ⟨ha1, ha2⟩; rcases hv with ⟨hv1, hv2⟩
  cases v1 <;> cases v2 <;> simp only [acc1AddIv, InAcc1, Int.ofNat_eq_natCast, Int.cast_negSucc,
    Int.cast_natCast, Nat.add_eq] at hv1 hv2 ⊢ <;>
    exact ⟨by push_cast at hv1 ⊢; linarith, by push_cast at hv2 ⊢; linarith⟩

lemma acc4AddPoly3_spec {f g : ℝ → ℝ} {m h : ℝ} {a : Acc4} {p : Poly3}
    (ha : Acc4Encl f m h a) (hp : Poly3Encl g m h p) :
    Acc4Encl (fun x => f x + g x) m h (acc4AddPoly3 a p) := fun u hu => by
  obtain ⟨a0, a1, a2, a3, ha0, ha1, ha2, ha3, hfeq⟩ := ha u hu
  obtain ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, hgeq⟩ := hp u hu
  refine ⟨a0 + b0, a1 + b1, a2 + b2, a3 + b3, acc1AddIv_spec ha0 hb0, acc1AddIv_spec ha1 hb1,
    acc1AddIv_spec ha2 hb2, acc1AddIv_spec ha3 hb3, ?_⟩
  dsimp only; rw [hfeq, hgeq]; ring

lemma acc1AddSNat_spec {x y : ℝ} {a : Acc1} {s : SNat} (ha : InAcc1 x a) (hs : InSNat y s) :
    InAcc1 (x + y) (acc1AddSNat a s) := by
  rcases s with ⟨neg, lo, hi⟩
  rcases ha with ⟨ha1, ha2⟩
  have hadd : ∀ u v : ℕ, ((Nat.add u v : ℕ) : ℝ) = (u : ℝ) + (v : ℝ) := fun u v => by
    change ((u + v : ℕ) : ℝ) = _; push_cast; rfl
  cases neg <;> simp only [InSNat, acc1AddSNat, InAcc1] at hs ⊢ <;>
    rcases hs with ⟨hs1, hs2⟩ <;> rw [hadd, hadd, mul_add] <;>
    exact ⟨by linarith, by linarith⟩

lemma acc1AddPosNeg_spec {x y : ℝ} {a : Acc1} {loNeg hiPos : ℕ}
    (ha : InAcc1 x a) (h1 : -(loNeg : ℝ) ≤ (S : ℝ) * y) (h2 : (S : ℝ) * y ≤ (hiPos : ℝ)) :
    InAcc1 (x + y) (acc1AddPosNeg a loNeg hiPos) := by
  rcases ha with ⟨ha1, ha2⟩
  dsimp only [InAcc1, acc1AddPosNeg]
  have hadd : ∀ u v : ℕ, ((Nat.add u v : ℕ) : ℝ) = (u : ℝ) + (v : ℝ) := fun u v => by
    change ((u + v : ℕ) : ℝ) = _; push_cast; rfl
  rw [hadd, hadd, mul_add]
  exact ⟨by linarith, by linarith⟩

private lemma nat_div_S_lo {u v : ℕ} :
    ((Nat.div (Nat.mul u v) S : ℕ) : ℝ) ≤ ((u : ℝ) * (v : ℝ)) / (S : ℝ) := by
  have h : ((Nat.div (Nat.mul u v) S : ℕ) : ℝ) ≤ ((Nat.mul u v : ℕ) : ℝ) / (S : ℝ) := Nat.cast_div_le
  simpa [Nat.mul_eq] using h

private lemma nat_div_S_hi {u v : ℕ} :
    ((u : ℝ) * (v : ℝ)) / (S : ℝ) ≤ ((Nat.div (Nat.add (Nat.mul u v) Sm1) S : ℕ) : ℝ) := by
  rw [div_le_iff₀ Sr_pos]
  have hSm1 : Sm1 = S - 1 := by decide
  have hnat : u * v ≤ ((u * v + (S - 1)) / S) * S := by
    have hdm := Nat.div_add_mod (u * v + (S - 1)) S
    have hlt := Nat.mod_lt (u * v + (S - 1)) S_pos
    rw [Nat.mul_comm] at hdm; omega
  have hR : ((u * v : ℕ) : ℝ) ≤ ((((u * v + (S - 1)) / S : ℕ) : ℝ)) * (S : ℝ) := by exact_mod_cast hnat
  have hEq : Nat.div (Nat.add (Nat.mul u v) Sm1) S = (u * v + (S - 1)) / S := by
    change (u * v + Sm1) / S = _; rw [hSm1]
  rw [hEq]; push_cast at hR; exact hR

lemma acc1AddMulSNat_spec {x w y : ℝ} {a : Acc1} {wNeg : Bool} {wLo wHi : ℕ} {s : SNat}
    (ha : InAcc1 x a) (hw : InSNat w (wNeg, wLo, wHi)) (hy : InSNat y s) :
    InAcc1 (x + w * y) (acc1AddMulSNat a wNeg wLo wHi s) := by
  rcases s with ⟨xNeg, xLo, xHi⟩
  have hadd : ∀ u v : ℕ, ((Nat.add u v : ℕ) : ℝ) = (u : ℝ) + (v : ℝ) := fun u v => by
    change ((u + v : ℕ) : ℝ) = _; push_cast; rfl
  have hprod : ∀ {p q : ℝ} {pLo pHi qLo qHi : ℕ},
      (pLo : ℝ) ≤ (S : ℝ) * p → (S : ℝ) * p ≤ (pHi : ℝ) →
      (qLo : ℝ) ≤ (S : ℝ) * q → (S : ℝ) * q ≤ (qHi : ℝ) →
      ((Nat.div (Nat.mul pLo qLo) S : ℕ) : ℝ) ≤ (S : ℝ) * (p * q) ∧
      (S : ℝ) * (p * q) ≤ ((Nat.div (Nat.add (Nat.mul pHi qHi) Sm1) S : ℕ) : ℝ) := by
    intro p q pLo pHi qLo qHi hp1 hp2 hq1 hq2
    have hEq : (S : ℝ) * (p * q) = ((S : ℝ) * p) * ((S : ℝ) * q) / (S : ℝ) := by field_simp [Sr_pos.ne']
    rw [hEq]
    have h1 : (pLo : ℝ) * (qLo : ℝ) ≤ ((S : ℝ) * p) * ((S : ℝ) * q) :=
      mul_le_mul hp1 hq1 (Nat.cast_nonneg _) (le_trans (Nat.cast_nonneg _) hp1)
    have h2 : ((S : ℝ) * p) * ((S : ℝ) * q) ≤ (pHi : ℝ) * (qHi : ℝ) :=
      mul_le_mul hp2 hq2 (le_trans (Nat.cast_nonneg _) hq1) (le_trans (le_trans (Nat.cast_nonneg _) hp1) hp2)
    exact ⟨nat_div_S_lo.trans (div_le_div_of_nonneg_right h1 Sr_pos.le),
           (div_le_div_of_nonneg_right h2 Sr_pos.le).trans nat_div_S_hi⟩
  rcases ha with ⟨ha1, ha2⟩
  cases wNeg <;> cases xNeg <;>
    simp only [InSNat, acc1AddMulSNat, InAcc1, Bool.xor_false, Bool.xor_true,
      Bool.not_false, Bool.not_true] at hw hy ⊢
  · obtain ⟨h1, h2⟩ := hprod hw.1 hw.2 hy.1 hy.2
    rw [hadd, hadd, mul_add]; exact ⟨by linarith, by linarith⟩
  · have hy' : (xLo : ℝ) ≤ (S : ℝ) * (-y) ∧ (S : ℝ) * (-y) ≤ (xHi : ℝ) := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    obtain ⟨h1, h2⟩ := hprod hw.1 hw.2 hy'.1 hy'.2
    rw [hadd, hadd, mul_add]
    have hneg : (S : ℝ) * (w * y) = -((S : ℝ) * (w * (-y))) := by ring
    exact ⟨by linarith, by linarith⟩
  · have hw' : (wLo : ℝ) ≤ (S : ℝ) * (-w) ∧ (S : ℝ) * (-w) ≤ (wHi : ℝ) := ⟨by linarith [hw.2], by linarith [hw.1]⟩
    obtain ⟨h1, h2⟩ := hprod hw'.1 hw'.2 hy.1 hy.2
    rw [hadd, hadd, mul_add]
    have hneg : (S : ℝ) * (w * y) = -((S : ℝ) * ((-w) * y)) := by ring
    exact ⟨by linarith, by linarith⟩
  · have hw' : (wLo : ℝ) ≤ (S : ℝ) * (-w) ∧ (S : ℝ) * (-w) ≤ (wHi : ℝ) := ⟨by linarith [hw.2], by linarith [hw.1]⟩
    have hy' : (xLo : ℝ) ≤ (S : ℝ) * (-y) ∧ (S : ℝ) * (-y) ≤ (xHi : ℝ) := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    obtain ⟨h1, h2⟩ := hprod hw'.1 hw'.2 hy'.1 hy'.2
    rw [hadd, hadd, mul_add]
    have hpos : (S : ℝ) * (w * y) = (S : ℝ) * ((-w) * (-y)) := by ring
    exact ⟨by linarith, by linarith⟩

private lemma acc1AddMulBiased_straddle {x w y : ℝ} {a : Acc1} {wNeg : Bool} {wLo wHi nLo nHi p1 p2 : ℕ}
    (ha : InAcc1 x a) (hw : InSNat w (wNeg, wLo, wHi))
    (hy1 : -(nLo : ℝ) ≤ (S : ℝ) * y) (hy2 : (S : ℝ) * y ≤ (nHi : ℝ))
    (hp1 : ((wHi : ℝ) * (nLo : ℝ)) / (S : ℝ) ≤ (p1 : ℝ))
    (hp2 : ((wHi : ℝ) * (nHi : ℝ)) / (S : ℝ) ≤ (p2 : ℝ)) :
    InAcc1 (x + w * y)
      (match wNeg with
       | false => (a.1, Nat.add a.2.1 p1, Nat.add a.2.2.1 p2, a.2.2.2)
       | true => (a.1, Nat.add a.2.1 p2, Nat.add a.2.2.1 p1, a.2.2.2)) := by
  have hadd : ∀ u v : ℕ, ((Nat.add u v : ℕ) : ℝ) = (u : ℝ) + (v : ℝ) := fun u v => by
    change ((u + v : ℕ) : ℝ) = _; push_cast; rfl
  have hEq : (S : ℝ) * (w * y) = ((S : ℝ) * w) * ((S : ℝ) * y) / (S : ℝ) := by field_simp [Sr_pos.ne']
  have hmulBnd : ∀ (u v B1 B2 : ℝ), 0 ≤ u → u ≤ B1 → 0 ≤ B2 → v ≤ B2 → u * v ≤ B1 * B2 := by
    intro u v B1 B2 hu0 huB hB2 hv
    by_cases hv0 : 0 ≤ v
    · exact mul_le_mul huB hv hv0 (le_trans hu0 huB)
    · exact le_trans (mul_nonpos_of_nonneg_of_nonpos hu0 (le_of_not_ge hv0)) (mul_nonneg (le_trans hu0 huB) hB2)
  rcases ha with ⟨ha1, ha2⟩
  cases wNeg with
  | false =>
    dsimp only [InSNat, InAcc1] at hw ⊢
    have hw0 : 0 ≤ (S : ℝ) * w := le_trans (Nat.cast_nonneg _) hw.1
    have hlo : -(((wHi : ℝ) * (nLo : ℝ)) / (S : ℝ)) ≤ (S : ℝ) * (w * y) := by
      rw [hEq, ← neg_div]
      apply div_le_div_of_nonneg_right _ Sr_pos.le
      have h := hmulBnd ((S : ℝ) * w) (-((S : ℝ) * y)) (wHi : ℝ) (nLo : ℝ) hw0 hw.2 (Nat.cast_nonneg _) (by linarith only [hy1])
      linarith only [h]
    have hhi : (S : ℝ) * (w * y) ≤ ((wHi : ℝ) * (nHi : ℝ)) / (S : ℝ) := by
      rw [hEq]
      exact div_le_div_of_nonneg_right (hmulBnd ((S : ℝ) * w) ((S : ℝ) * y) (wHi : ℝ) (nHi : ℝ) hw0 hw.2 (Nat.cast_nonneg _) hy2) Sr_pos.le
    rw [hadd, hadd, mul_add]
    exact ⟨by linarith only [ha1, hlo, hp1], by linarith only [ha2, hhi, hp2]⟩
  | true =>
    dsimp only [InSNat, InAcc1] at hw ⊢
    have hw0 : 0 ≤ -((S : ℝ) * w) := by linarith only [hw.2, Nat.cast_nonneg (α := ℝ) wLo]
    have hlo : -(((wHi : ℝ) * (nHi : ℝ)) / (S : ℝ)) ≤ (S : ℝ) * (w * y) := by
      rw [hEq, ← neg_div]
      apply div_le_div_of_nonneg_right _ Sr_pos.le
      have h := hmulBnd (-((S : ℝ) * w)) ((S : ℝ) * y) (wHi : ℝ) (nHi : ℝ) hw0 (by linarith only [hw.1]) (Nat.cast_nonneg _) hy2
      linarith only [h]
    have hhi : (S : ℝ) * (w * y) ≤ ((wHi : ℝ) * (nLo : ℝ)) / (S : ℝ) := by
      rw [hEq]
      apply div_le_div_of_nonneg_right _ Sr_pos.le
      have h := hmulBnd (-((S : ℝ) * w)) (-((S : ℝ) * y)) (wHi : ℝ) (nLo : ℝ) hw0 (by linarith only [hw.1]) (Nat.cast_nonneg _) (by linarith only [hy1])
      linarith only [h]
    rw [hadd, hadd, mul_add]
    exact ⟨by linarith only [ha1, hlo, hp2], by linarith only [ha2, hhi, hp1]⟩

lemma acc1AddMulBiased_spec {x w y : ℝ} {a : Acc1} {wNeg : Bool} {wLo wHi bLo bHi bias : ℕ}
    (ha : InAcc1 x a) (hw : InSNat w (wNeg, wLo, wHi))
    (hy1 : (bLo : ℝ) - (bias : ℝ) ≤ (S : ℝ) * y) (hy2 : (S : ℝ) * y ≤ (bHi : ℝ) - (bias : ℝ)) :
    InAcc1 (x + w * y) (acc1AddMulBiased a wNeg wLo wHi bLo bHi bias) := by
  unfold acc1AddMulBiased; dsimp only
  cases h1 : Nat.ble bias bLo with
  | true =>
    dsimp only
    have hle : bias ≤ bLo := Nat.ble_eq.mp h1
    have hle2 : bias ≤ bHi := hle.trans (by exact_mod_cast (show (bLo : ℝ) ≤ (bHi : ℝ) by linarith only [hy1, hy2]))
    refine acc1AddMulSNat_spec ha hw ?_
    dsimp only [InSNat]
    have hs1 : ((Nat.sub bLo bias : ℕ) : ℝ) = (bLo : ℝ) - (bias : ℝ) := by change ((bLo - bias : ℕ) : ℝ) = _; exact Nat.cast_sub hle
    have hs2 : ((Nat.sub bHi bias : ℕ) : ℝ) = (bHi : ℝ) - (bias : ℝ) := by change ((bHi - bias : ℕ) : ℝ) = _; exact Nat.cast_sub hle2
    rw [hs1, hs2]; exact ⟨hy1, hy2⟩
  | false =>
    dsimp only
    have hlt1 : bLo < bias := Nat.lt_of_not_ge (fun hc => by rw [Nat.ble_eq.mpr hc] at h1; cases h1)
    cases h2 : Nat.ble bHi bias with
    | true =>
      dsimp only
      have hle : bHi ≤ bias := Nat.ble_eq.mp h2
      refine acc1AddMulSNat_spec ha hw ?_
      dsimp only [InSNat]
      have hs1 : ((Nat.sub bias bHi : ℕ) : ℝ) = (bias : ℝ) - (bHi : ℝ) := by change ((bias - bHi : ℕ) : ℝ) = _; exact Nat.cast_sub hle
      have hs2 : ((Nat.sub bias bLo : ℕ) : ℝ) = (bias : ℝ) - (bLo : ℝ) := by change ((bias - bLo : ℕ) : ℝ) = _; exact Nat.cast_sub hlt1.le
      rw [hs1, hs2]; exact ⟨by linarith only [hy1], by linarith only [hy2]⟩
    | false =>
      dsimp only
      have hlt2 : bias < bHi := Nat.lt_of_not_ge (fun hc => by rw [Nat.ble_eq.mpr hc] at h2; cases h2)
      have hs1 : ((Nat.sub bias bLo : ℕ) : ℝ) = (bias : ℝ) - (bLo : ℝ) := by change ((bias - bLo : ℕ) : ℝ) = _; exact Nat.cast_sub hlt1.le
      have hs2 : ((Nat.sub bHi bias : ℕ) : ℝ) = (bHi : ℝ) - (bias : ℝ) := by change ((bHi - bias : ℕ) : ℝ) = _; exact Nat.cast_sub hlt2.le
      cases wNeg with
      | false =>
        refine acc1AddMulBiased_straddle (wNeg := false) ha hw ?_ ?_ nat_div_S_hi nat_div_S_hi
        · rw [hs1]; linarith only [hy1]
        · rw [hs2]; exact hy2
      | true =>
        refine acc1AddMulBiased_straddle (wNeg := true) ha hw ?_ ?_ nat_div_S_hi nat_div_S_hi
        · rw [hs1]; linarith only [hy1]
        · rw [hs2]; exact hy2

lemma ivOfBiasedDiv_spec {y : ℝ} {bLo bHi bias den : ℕ} (hden : 0 < den)
    (hy1 : (bLo : ℝ) - (bias : ℝ) ≤ (den : ℝ) * ((S : ℝ) * y))
    (hy2 : (den : ℝ) * ((S : ℝ) * y) ≤ (bHi : ℝ) - (bias : ℝ)) :
    InIv y (ivOfBiasedDiv bLo bHi bias den) := by
  have hdR : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  have hnegC : ∀ n : ℕ, ((Int.negOfNat n : ℤ) : ℝ) = -(n : ℝ) := fun n => by cases n <;> simp [Int.negOfNat]
  have hfl : ∀ n : ℕ, ((Nat.div n den : ℕ) : ℝ) ≤ (n : ℝ) / (den : ℝ) := fun _ => Nat.cast_div_le
  have hcl : ∀ n : ℕ, (n : ℝ) / (den : ℝ) ≤ ((Nat.div (Nat.add n (Nat.sub den 1)) den : ℕ) : ℝ) := fun n => by
    rw [div_le_iff₀ hdR]
    exact_mod_cast (show n ≤ ((n + (den - 1)) / den) * den by
      have hdm := Nat.div_add_mod (n + (den - 1)) den
      have hlt := Nat.mod_lt (n + (den - 1)) hden
      rw [Nat.mul_comm] at hdm; omega)
  unfold ivOfBiasedDiv; dsimp only
  cases h1 : Nat.ble bias bLo with
  | true =>
    dsimp only [InIv]
    have hle : bias ≤ bLo := Nat.ble_eq.mp h1
    have hle2 : bias ≤ bHi := hle.trans (by exact_mod_cast (show (bLo : ℝ) ≤ (bHi : ℝ) by linarith))
    have hs1 : ((Nat.sub bLo bias : ℕ) : ℝ) = (bLo : ℝ) - (bias : ℝ) := by change ((bLo - bias : ℕ) : ℝ) = _; exact Nat.cast_sub hle
    have hs2 : ((Nat.sub bHi bias : ℕ) : ℝ) = (bHi : ℝ) - (bias : ℝ) := by change ((bHi - bias : ℕ) : ℝ) = _; exact Nat.cast_sub hle2
    refine ⟨(hfl _).trans ?_, ?_⟩
    · rw [hs1, div_le_iff₀ hdR]; linarith
    · exact le_trans (by rw [hs2, le_div_iff₀ hdR]; linarith) (hcl _)
  | false =>
    dsimp only
    have hlt1 : bLo < bias := Nat.lt_of_not_ge (fun hc => by rw [Nat.ble_eq.mpr hc] at h1; cases h1)
    have hs1 : ((Nat.sub bias bLo : ℕ) : ℝ) = (bias : ℝ) - (bLo : ℝ) := by change ((bias - bLo : ℕ) : ℝ) = _; exact Nat.cast_sub hlt1.le
    cases h2 : Nat.ble bHi bias with
    | true =>
      dsimp only [InIv]; rw [hnegC, hnegC]
      have hle : bHi ≤ bias := Nat.ble_eq.mp h2
      have hs2 : ((Nat.sub bias bHi : ℕ) : ℝ) = (bias : ℝ) - (bHi : ℝ) := by change ((bias - bHi : ℕ) : ℝ) = _; exact Nat.cast_sub hle
      have hA := hcl (Nat.sub bias bLo); rw [hs1] at hA
      have hB := hfl (Nat.sub bias bHi); rw [hs2] at hB
      have hlo : -(((bias : ℝ) - (bLo : ℝ)) / (den : ℝ)) ≤ (S : ℝ) * y := by rw [← neg_div, div_le_iff₀ hdR]; linarith
      have hhi : (S : ℝ) * y ≤ -(((bias : ℝ) - (bHi : ℝ)) / (den : ℝ)) := by rw [← neg_div, le_div_iff₀ hdR]; linarith
      exact ⟨by linarith, by linarith⟩
    | false =>
      dsimp only [InIv]; rw [hnegC]
      have hlt2 : bias < bHi := Nat.lt_of_not_ge (fun hc => by rw [Nat.ble_eq.mpr hc] at h2; cases h2)
      have hs2 : ((Nat.sub bHi bias : ℕ) : ℝ) = (bHi : ℝ) - (bias : ℝ) := by change ((bHi - bias : ℕ) : ℝ) = _; exact Nat.cast_sub hlt2.le
      have hA := hcl (Nat.sub bias bLo); rw [hs1] at hA
      have hB := hcl (Nat.sub bHi bias); rw [hs2] at hB
      have hlo : -(((bias : ℝ) - (bLo : ℝ)) / (den : ℝ)) ≤ (S : ℝ) * y := by rw [← neg_div, div_le_iff₀ hdR]; linarith
      have hhi : (S : ℝ) * y ≤ ((bHi : ℝ) - (bias : ℝ)) / (den : ℝ) := by rw [le_div_iff₀ hdR]; linarith
      exact ⟨by linarith, hhi.trans hB⟩

private lemma ivMulNatPos_le (mN : ℕ) {x : Iv} (hx : x.1 ≤ x.2) :
    (ivMulNatPos mN x).1 ≤ (ivMulNatPos mN x).2 := by
  rcases x with ⟨x1, x2⟩
  cases x1 with
  | ofNat a =>
    cases x2 with
    | ofNat b =>
      dsimp only [ivMulNatPos]
      have hab : a ≤ b := Int.ofNat_le.mp hx
      have hle : Nat.div (Nat.mul mN a) S ≤ Nat.div (Nat.add (Nat.mul mN b) Sm1) S :=
        Nat.div_le_div_right (le_trans (Nat.mul_le_mul_left mN hab) (Nat.le_add_right _ _))
      exact Int.ofNat_le.mpr hle
    | negSucc b =>
      exfalso; change (a : Int) ≤ Int.negSucc b at hx; omega
  | negSucc a =>
    cases x2 with
    | ofNat b =>
      dsimp only [ivMulNatPos]
      have hneg : ∀ n : ℕ, Int.negOfNat n ≤ 0 := fun n => by
        cases n with | zero => simp [Int.negOfNat] | succ k => simp [Int.negOfNat]; omega
      exact (hneg _).trans (Int.natCast_nonneg _)
    | negSucc b =>
      dsimp only [ivMulNatPos]
      have hba : b ≤ a := by change Int.negSucc a ≤ Int.negSucc b at hx; omega
      have hle : Nat.div (Nat.mul mN (Nat.add b 1)) S ≤ Nat.div (Nat.add (Nat.mul mN (Nat.add a 1)) Sm1) S :=
        Nat.div_le_div_right (le_trans (Nat.mul_le_mul_left mN (Nat.add_le_add_right hba 1)) (Nat.le_add_right _ _))
      have hneg : ∀ u v : ℕ, u ≤ v → Int.negOfNat v ≤ Int.negOfNat u := fun u v huv => by
        cases u <;> cases v <;> simp [Int.negOfNat] <;> omega
      exact hneg _ _ hle

lemma ivMulNatPos_eq_right (mN : ℕ) {x : Iv} (hx : x.1 ≤ x.2) :
    ivMulNatPos mN x = ivMul x (Int.ofNat mN, Int.ofNat mN) := by
  have hmc : ∀ u v : ℕ, Nat.mul u v = Nat.mul v u := Nat.mul_comm
  rcases x with ⟨x1, x2⟩
  cases x1 with
  | ofNat a =>
    cases x2 with
    | ofNat b =>
      unfold ivMulNatPos ivMul; dsimp only
      rw [hmc mN a, hmc mN b]
    | negSucc b =>
      exfalso; change (a : Int) ≤ Int.negSucc b at hx; omega
  | negSucc a =>
    cases x2 with
    | ofNat b =>
      unfold ivMulNatPos ivMul; dsimp only
      rw [hmc mN (Nat.add a 1), hmc mN b]
    | negSucc b =>
      unfold ivMulNatPos ivMul; dsimp only
      rw [hmc mN (Nat.add a 1), hmc mN (Nat.add b 1)]

private lemma polyShiftTailNat_eq (mPN hPN : ℕ) : ∀ (bs : List Iv) (prevH : Iv),
    (∀ x ∈ bs, x.1 ≤ x.2) → prevH.1 ≤ prevH.2 →
    polyShiftTailNat mPN hPN bs prevH =
      listIvAdd (bs.map fun br => ivMul br (Int.ofNat mPN, Int.ofNat mPN))
                (prevH :: bs.map fun br => ivMul br (Int.ofNat hPN, Int.ofNat hPN)) ∧
    (∀ x ∈ polyShiftTailNat mPN hPN bs prevH, x.1 ≤ x.2)
  | [], prevH, _, hp => ⟨rfl, fun x hx => by simp [polyShiftTailNat] at hx; rwa [hx]⟩
  | br :: bs, prevH, hok, hp => by
    have hbr : br.1 ≤ br.2 := hok br (List.mem_cons_self ..)
    have hbs : ∀ x ∈ bs, x.1 ≤ x.2 := fun x hx => hok x (List.mem_cons_of_mem _ hx)
    have hprev' : (ivMulNatPos hPN br).1 ≤ (ivMulNatPos hPN br).2 := ivMulNatPos_le hPN hbr
    obtain ⟨heq, hle⟩ := polyShiftTailNat_eq mPN hPN bs (ivMulNatPos hPN br) hbs hprev'
    refine ⟨?_, ?_⟩
    · unfold polyShiftTailNat; simp only [List.map_cons, listIvAdd]
      rw [heq, ivMulNatPos_eq_right mPN hbr, ivMulNatPos_eq_right hPN hbr]
    · intro x hx
      simp only [polyShiftTailNat, List.mem_cons] at hx
      rcases hx with rfl | hmem
      · exact Int.add_le_add (ivMulNatPos_le mPN hbr) hp
      · exact hle x hmem

lemma polyShiftStepNat_eq (mPN hPN : ℕ) (ci : Int) (b : List Iv) (hb : ∀ x ∈ b, x.1 ≤ x.2) :
    polyShiftStepNat mPN hPN ci b = polyShiftStep (Int.ofNat mPN) (Int.ofNat hPN) ci b ∧
    (∀ x ∈ polyShiftStepNat mPN hPN ci b, x.1 ≤ x.2) := by
  cases b with
  | nil =>
    refine ⟨?_, fun x hx => by simp [polyShiftStepNat] at hx; rw [hx]⟩
    simp only [polyShiftStepNat, polyShiftStep, List.map_nil, listIvAdd, ivAdd, ivZero]
    congr 1; exact Prod.ext (Int.zero_add _).symm (Int.zero_add _).symm
  | cons b0 bs =>
    have hb0 : b0.1 ≤ b0.2 := hb b0 (List.mem_cons_self ..)
    have hbs : ∀ x ∈ bs, x.1 ≤ x.2 := fun x hx => hb x (List.mem_cons_of_mem _ hx)
    obtain ⟨heq, hle⟩ := polyShiftTailNat_eq mPN hPN bs (ivMulNatPos hPN b0) hbs (ivMulNatPos_le hPN hb0)
    refine ⟨?_, ?_⟩
    · unfold polyShiftStepNat polyShiftStep; simp only [List.map_cons, listIvAdd]
      rw [heq, ivMulNatPos_eq_right mPN hb0, ivMulNatPos_eq_right hPN hb0]
      congr 1
      simp only [ivAdd, ivZero]
      have h0 : ∀ z : Int, Int.add z 0 = z := Int.add_zero
      exact Prod.ext (by dsimp only; rw [h0]; rfl) (by dsimp only; rw [h0]; rfl)
    · intro x hx
      simp only [polyShiftStepNat, List.mem_cons] at hx
      rcases hx with rfl | hmem
      · exact Int.add_le_add (ivMulNatPos_le mPN hb0) le_rfl
      · exact hle x hmem

private lemma polyShiftFoldNat_eq (mPN hPN : ℕ) : ∀ (cs : List Int) (acc : List Iv),
    (∀ x ∈ acc, x.1 ≤ x.2) →
    polyShiftFoldNat mPN hPN cs acc =
      cs.foldl (fun a ci => polyShiftStep (Int.ofNat mPN) (Int.ofNat hPN) ci a) acc
  | [], acc, _ => rfl
  | ci :: rest, acc, hacc => by
    obtain ⟨hstep, hstep_le⟩ := polyShiftStepNat_eq mPN hPN ci acc hacc
    simp only [polyShiftFoldNat, List.foldl_cons, hstep]
    exact polyShiftFoldNat_eq mPN hPN rest _ (by rwa [← hstep])

theorem polyShiftFast_eq (coeff : List Int) (mP hP : Int) :
    polyShiftFast coeff mP hP = polyShift coeff mP hP := by
  cases mP with
  | negSucc _ => rfl
  | ofNat mPN =>
    cases hP with
    | negSucc _ => rfl
    | ofNat hPN =>
      cases coeff with
      | nil => rfl
      | cons c0 rest =>
        exact polyShiftFoldNat_eq mPN hPN rest _ (fun x hx => by simp at hx; rw [hx])

theorem polyDeg3LowerFast_eq (coeff : List Int) (wIv : Iv) (mP hP : Int) :
    polyDeg3LowerFast coeff wIv mP hP = polyDeg3Lower coeff wIv mP hP := by
  unfold polyDeg3LowerFast polyDeg3Lower; dsimp only; rw [polyShiftFast_eq]

theorem evalPolysLoopFast_eq (mP hP : Int) : ∀ (ps : List (List Int × Iv)) (acc : Poly3),
    evalPolysLoopFast mP hP ps acc = evalPolysLoop mP hP ps acc
  | [], _ => rfl
  | (c, w) :: rest, acc => by
    unfold evalPolysLoopFast evalPolysLoop; rw [polyDeg3LowerFast_eq]; exact evalPolysLoopFast_eq mP hP rest _

private lemma ite_congr_else {α : Type} {c : Prop} [Decidable c] {a b1 b2 : α} (h : b1 = b2) :
    (if c then a else b1) = (if c then a else b2) := by rw [h]

theorem tryAbsorbPolyFast_eq (coeff : List Int) (wIv : Iv) (mP hP : Int) :
    tryAbsorbPolyFast coeff wIv mP hP = tryAbsorbPoly coeff wIv mP hP := by
  unfold tryAbsorbPolyFast tryAbsorbPoly; rw [polyShiftFast_eq]
  apply ite_congr_else
  apply ite_congr_else
  apply ite_congr_else
  apply ite_congr_else
  apply ite_congr_else
  apply ite_congr_else
  rw [polyPowLogStartPre_eq]
  cases polyPowLogLoop _ _ _ _ _ _ _ _ _ with
  | none => rfl
  | some p => cases p; rfl

theorem absorbPolysMaskedFast_eq (mP hP : Int) :
    ∀ (ps : List (List Int × Iv)) (mask : Nat) (L : LocalPoly) (remRev : List (List Int × Iv)),
      absorbPolysMaskedFast mP hP ps mask L remRev = absorbPolysMasked mP hP ps mask L remRev
  | [], _, _, _ => rfl
  | p :: rest, mask, L, remRev => by
    unfold absorbPolysMaskedFast absorbPolysMasked; dsimp only
    cases Nat.beq mask 0 with
    | true => rfl
    | false =>
      dsimp only
      cases Nat.beq (Nat.mod mask 2) 1 with
      | false => exact absorbPolysMaskedFast_eq mP hP rest _ _ _
      | true =>
        dsimp only; rw [tryAbsorbPolyFast_eq]
        cases tryAbsorbPoly p.1 p.2 mP hP with
        | some deltaL => exact absorbPolysMaskedFast_eq mP hP rest _ _ _
        | none => exact absorbPolysMaskedFast_eq mP hP rest _ _ _

private lemma mergeNodeRunsGoNat_eq (getTree : Nat → TreeNode) :
    ∀ (r0 r1 : Nat) (xs : List Nat),
      mergeNodeRunsGoNat getTree r0 r1 xs = mergeNodeRunsGo getTree r0 r1 xs
  | _, _, [] => rfl
  | r0, r1, idB :: rest => by
    unfold mergeNodeRunsGoNat mergeNodeRunsGo; dsimp only
    set lo := (getTree idB).1.1; set hi := (getTree idB).1.2.1
    by_cases h1 : lo < hi
    · have hb1 : Nat.ble (Nat.add lo 1) hi = true := Nat.ble_eq.mpr h1
      rw [hb1]; simp only [h1]
      by_cases h2 : lo = r1
      · have hb2 : Nat.beq lo r1 = true := Nat.beq_eq.mpr h2
        rw [hb2]; simp only [h2, beq_self_eq_true, ↓reduceIte]; exact mergeNodeRunsGoNat_eq getTree r0 hi rest
      · have hb2 : Nat.beq lo r1 = false := by cases h : Nat.beq lo r1 with | false => rfl | true => exact absurd (Nat.beq_eq.mp h) h2
        rw [hb2]; simp only [beq_iff_eq, h2, ↓reduceIte]
        by_cases h3 : r1 < lo
        · have hb3 : Nat.ble (Nat.add r1 1) lo = true := Nat.ble_eq.mpr h3
          rw [hb3]; simp only [h3, ↓reduceIte, mergeNodeRunsGoNat_eq getTree lo hi rest]
          cases mergeNodeRunsGo getTree lo hi rest with
          | mk b tl => cases b <;> rfl
        · have hb3 : Nat.ble (Nat.add r1 1) lo = false := by
            cases h : Nat.ble (Nat.add r1 1) lo with | false => rfl | true => exact absurd (Nat.ble_eq.mp h) h3
          rw [hb3]; simp [h3]
    · have hb1 : Nat.ble (Nat.add lo 1) hi = false := by
        cases h : Nat.ble (Nat.add lo 1) hi with | false => rfl | true => exact absurd (Nat.ble_eq.mp h) h1
      rw [hb1]; simp [h1]

theorem mergeNodeRunsNat_eq (getTree : Nat → TreeNode) (xs : List Nat) :
    mergeNodeRunsNat getTree xs = mergeNodeRuns getTree xs := by
  cases xs with
  | nil => rfl
  | cons idB rest =>
    unfold mergeNodeRunsNat mergeNodeRuns; dsimp only
    set lo := (getTree idB).1.1; set hi := (getTree idB).1.2.1
    by_cases h1 : lo < hi
    · have hb1 : Nat.ble (Nat.add lo 1) hi = true := Nat.ble_eq.mpr h1
      rw [hb1]; simp only [h1]; exact mergeNodeRunsGoNat_eq getTree lo hi rest
    · have hb1 : Nat.ble (Nat.add lo 1) hi = false := by
        cases h : Nat.ble (Nat.add lo 1) hi with | false => rfl | true => exact absurd (Nat.ble_eq.mp h) h1
      rw [hb1]; simp [h1]

theorem integral_log_pwPiece_self {e G : ℕ → ℝ} {k : ℕ} (hk : e k < e (k + 1)) :
    ∫ x, (∫ y, Real.log |x - y| * pwPiece e G k y) * pwPiece e G k x =
      ((e (k + 1) - e k) ^ 2 * (G k + G (k + 1)) ^ 2 / 4) * (Real.log (e (k + 1) - e k) - 3 / 2) -
      (e (k + 1) - e k) ^ 2 * (G (k + 1) - G k) ^ 2 / 16 := by
  rw [integral_log_pwPiece_pair hk hk]
  set d := e (k + 1) - e k
  have hd : 0 < d := sub_pos.mpr hk
  have hd_ne : d ≠ 0 := hd.ne'
  have hsub : e k - e (k + 1) = -d := by dsimp [d]; ring
  have hslope : Trace86.slope e G k = (G (k + 1) - G k) / d := rfl
  have hHk0 : Hk 0 = 0 := by simp [Hk]
  have hLd0 : Ld 0 = 0 := by simp [Ld]
  have hLk0 : Lk 0 = 0 := by simp [Lk]
  simp only [sub_self, hsub, hHk0, hLd0, hLk0, Hk_neg, Ld_neg, Lk_neg, hslope]
  unfold Hk Ld Lk
  rw [abs_of_pos hd]
  field_simp [hd_ne]; ring

theorem evalSegSelfNat_sound {e G : ℕ → ℝ} {k : ℕ} {a b : Int} {u v res : Iv}
    (hk : e k < e (k + 1))
    (ha : e k = (a : ℝ) / S) (hb : e (k + 1) = (b : ℝ) / S)
    (haBnd : 0 ≤ a ∧ a ≤ 8 * SI) (hbBnd : 0 ≤ b ∧ b ≤ 8 * SI)
    (hu : InIv (G k) u) (hv : InIv (G (k + 1)) v)
    (hres : evalSegSelfNat a b u v = some res) :
    InIv (∫ x, (∫ y, Real.log |x - y| * pwPiece e G k y) * pwPiece e G k x) res := by
  rw [integral_log_pwPiece_self hk]
  rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩
  unfold evalSegSelfNat at hres; dsimp only at hres
  cases a with | negSucc _ => cases hres | ofNat aN =>
  cases b with | negSucc _ => cases hres | ofNat bN =>
  cases u1 with | negSucc _ => cases hres | ofNat uLo =>
  cases u2 with | negSucc _ => cases hres | ofNat uHi =>
  cases v1 with | negSucc _ => cases hres | ofNat vLo =>
  cases v2 with | negSucc _ => cases hres | ofNat vHi =>
  dsimp only at hres
  cases hlt : Nat.ble (Nat.add aN 1) bN with | false => rw [hlt] at hres; cases hres | true =>
  rw [hlt] at hres; dsimp only at hres
  have hab : aN < bN := Nat.ble_eq.mp hlt
  set dN := Nat.sub bN aN
  have hdNPos : 0 < dN := by change 0 < bN - aN; omega
  have hdEq : e (k + 1) - e k = (dN : ℝ) / S := by
    rw [ha, hb, ← sub_div]; congr 1
    change (bN : ℝ) - (aN : ℝ) = ((bN - aN : ℕ) : ℝ)
    rw [Nat.cast_sub hab.le]
  have hd0 : 0 ≤ (dN : ℝ) / S := by positivity
  have hd2L : ((Nat.div (Nat.mul dN dN) S : ℕ) : ℝ) / S ≤ (e (k + 1) - e k) ^ 2 := by
    rw [hdEq, sq]; exact nat_pow_mul_lo le_rfl le_rfl
  have hd2H : (e (k + 1) - e k) ^ 2 ≤ ((Nat.div (Nat.add (Nat.mul dN dN) Sm1) S : ℕ) : ℝ) / S := by
    rw [hdEq, sq]; exact nat_pow_mul_hi hd0 hd0 le_rfl le_rfl
  have huL : (uLo : ℝ) ≤ (S : ℝ) * G k := hu.1
  have huH : (S : ℝ) * G k ≤ (uHi : ℝ) := hu.2
  have hvL : (vLo : ℝ) ≤ (S : ℝ) * G (k + 1) := hv.1
  have hvH : (S : ℝ) * G (k + 1) ≤ (vHi : ℝ) := hv.2
  have huvL : ((Nat.add uLo vLo : ℕ) : ℝ) / S ≤ G k + G (k + 1) := by
    change ((uLo + vLo : ℕ) : ℝ) / S ≤ _; rw [div_le_iff₀ Sr_pos]; push_cast; linarith
  have huvH : G k + G (k + 1) ≤ ((Nat.add uHi vHi : ℕ) : ℝ) / S := by
    change _ ≤ ((uHi + vHi : ℕ) : ℝ) / S; rw [le_div_iff₀ Sr_pos]; push_cast; linarith
  have huv0 : 0 ≤ G k + G (k + 1) := le_trans (by positivity) huvL
  have huv2L : ((Nat.div (Nat.mul (Nat.add uLo vLo) (Nat.add uLo vLo)) S : ℕ) : ℝ) / S ≤ (G k + G (k + 1)) ^ 2 := by
    rw [sq]; exact nat_pow_mul_lo huvL huvL
  have huv2H : (G k + G (k + 1)) ^ 2 ≤ ((Nat.div (Nat.add (Nat.mul (Nat.add uHi vHi) (Nat.add uHi vHi)) Sm1) S : ℕ) : ℝ) / S := by
    rw [sq]; exact nat_pow_mul_hi huv0 huv0 huvH huvH
  have hS4Pos : 0 < S4 := by decide
  have hS4R : (S4 : ℝ) = 4 * (S : ℝ) := by exact_mod_cast (by decide : S4 = 4 * S)
  have hS4m1 : S4m1 = S4 - 1 := by decide
  have hS16Pos : 0 < S16 := by decide
  have hS16R : (S16 : ℝ) = 16 * (S : ℝ) := by exact_mod_cast (by decide : S16 = 16 * S)
  have hS16m1 : S16m1 = S16 - 1 := by decide
  have hdivMul : ∀ {x y : ℝ} {xL xH yL yH K Km1 : ℕ} {c : ℝ},
      0 < K → Km1 = K - 1 → (K : ℝ) = c * (S : ℝ) → 0 < c →
      0 ≤ x → 0 ≤ y →
      (xL : ℝ) / S ≤ x → x ≤ (xH : ℝ) / S →
      (yL : ℝ) / S ≤ y → y ≤ (yH : ℝ) / S →
      ((Nat.div (Nat.mul xL yL) K : ℕ) : ℝ) ≤ (S : ℝ) * (x * y / c) ∧
      (S : ℝ) * (x * y / c) ≤ ((Nat.div (Nat.add (Nat.mul xH yH) Km1) K : ℕ) : ℝ) := by
    intro x y xL xH yL yH K Km1 c hK hKm1 hKR hc hx0 hy0 hxL hxH hyL hyH
    have hKposR : (0 : ℝ) < K := by exact_mod_cast hK
    have hEq : (S : ℝ) * (x * y / c) = (((S : ℝ) * x) * ((S : ℝ) * y)) / (K : ℝ) := by
      rw [hKR]; field_simp [Sr_pos.ne', hc.ne']
    rw [hEq]
    have hxL' : (xL : ℝ) ≤ (S : ℝ) * x := by rwa [div_le_iff₀ Sr_pos, mul_comm] at hxL
    have hxH' : (S : ℝ) * x ≤ (xH : ℝ) := by rwa [le_div_iff₀ Sr_pos, mul_comm] at hxH
    have hyL' : (yL : ℝ) ≤ (S : ℝ) * y := by rwa [div_le_iff₀ Sr_pos, mul_comm] at hyL
    have hyH' : (S : ℝ) * y ≤ (yH : ℝ) := by rwa [le_div_iff₀ Sr_pos, mul_comm] at hyH
    have h1 : ((Nat.mul xL yL : ℕ) : ℝ) ≤ ((S : ℝ) * x) * ((S : ℝ) * y) := by
      change ((xL * yL : ℕ) : ℝ) ≤ _; push_cast
      exact mul_le_mul hxL' hyL' (Nat.cast_nonneg _) (mul_nonneg Sr_pos.le hx0)
    have h2 : ((S : ℝ) * x) * ((S : ℝ) * y) ≤ ((Nat.mul xH yH : ℕ) : ℝ) := by
      change _ ≤ ((xH * yH : ℕ) : ℝ); push_cast
      exact mul_le_mul hxH' hyH' (mul_nonneg Sr_pos.le hy0) (le_trans (mul_nonneg Sr_pos.le hx0) hxH')
    refine ⟨(Nat.cast_div_le : ((Nat.div (Nat.mul xL yL) K : ℕ) : ℝ) ≤ _).trans (div_le_div_of_nonneg_right h1 hKposR.le), ?_⟩
    refine (div_le_div_of_nonneg_right h2 hKposR.le).trans ?_
    rw [div_le_iff₀ hKposR, hKm1]
    exact_mod_cast (show xH * yH ≤ ((xH * yH + (K - 1)) / K) * K by
      have hdm := Nat.div_add_mod (xH * yH + (K - 1)) K
      have hlt := Nat.mod_lt (xH * yH + (K - 1)) hK
      rw [Nat.mul_comm] at hdm; omega)
  have hc1 := hdivMul hS4Pos hS4m1 hS4R (by norm_num) (sq_nonneg _) (sq_nonneg _) hd2L hd2H huv2L huv2H
  have hlog : ((logDivBiased dN S).1 : ℝ) - (BIAS_32 : ℝ) ≤ (S : ℝ) * (Real.log (e (k + 1) - e k) - 3 / 2) ∧
      (S : ℝ) * (Real.log (e (k + 1) - e k) - 3 / 2) ≤ ((logDivBiased dN S).2 : ℝ) - (BIAS_32 : ℝ) := by
    have hlt1 : dN < S * 2 ^ 128 := by
      have hb2 : (bN : Int) ≤ 8 * (S : Int) := hbBnd.2
      have h8 : bN ≤ 8 * S := by omega
      have h16 : 8 < 2 ^ 128 := by decide
      have : dN ≤ 8 * S := by change bN - aN ≤ 8 * S; omega
      nlinarith [S_pos]
    have hlt2 : S ≤ dN * 2 ^ 128 := by
      have hS2 : S ≤ 2 ^ 128 := by decide
      exact hS2.trans (Nat.le_mul_of_pos_left _ hdNPos)
    have hlg := AuxCommon.logDivBiased_sound hdNPos S_pos hlt1 hlt2
    have hB32nat : 2 * BIAS_32 = 2 * LOG_BIAS + 3 * S := by decide
    have hB32R : (2 : ℝ) * (BIAS_32 : ℝ) = 2 * (LOG_BIAS : ℝ) + 3 * (S : ℝ) := by exact_mod_cast hB32nat
    have hB32 : (BIAS_32 : ℝ) = (LOG_BIAS : ℝ) + (3 / 2 : ℝ) * (S : ℝ) := by linarith
    have hlg' : ((logDivBiased dN S).1 : ℝ) - (LOG_BIAS : ℝ) ≤ (S : ℝ) * Real.log ((dN : ℝ) / (S : ℝ)) ∧
        (S : ℝ) * Real.log ((dN : ℝ) / (S : ℝ)) ≤ ((logDivBiased dN S).2 : ℝ) - (LOG_BIAS : ℝ) := hlg
    rw [hdEq, mul_sub, hB32]
    exact ⟨by linarith [hlg'.1], by linarith [hlg'.2]⟩
  have hterm1 := acc1AddMulBiased_spec acc1Zero_spec (wNeg := false) hc1 hlog.1 hlog.2
  simp only [zero_add] at hterm1
  set vdLo := match Nat.ble uHi vLo with | true => Nat.sub vLo uHi | false => match Nat.ble vHi uLo with | true => Nat.sub uLo vHi | false => 0
  set vdHi := match Nat.ble (Nat.sub vHi uLo) (Nat.sub uHi vLo) with | true => Nat.sub uHi vLo | false => Nat.sub vHi uLo
  have hvdL : (vdLo : ℝ) / S ≤ |G (k + 1) - G k| := by
    rw [div_le_iff₀ Sr_pos, mul_comm, ← abs_of_pos Sr_pos, ← abs_mul, mul_sub]
    dsimp only [vdLo]
    cases h1 : Nat.ble uHi vLo with
    | true =>
      have hle : uHi ≤ vLo := Nat.ble_eq.mp h1
      have hs : ((Nat.sub vLo uHi : ℕ) : ℝ) = (vLo : ℝ) - (uHi : ℝ) := by change ((vLo - uHi : ℕ) : ℝ) = _; exact Nat.cast_sub hle
      rw [hs, abs_of_nonneg (by linarith)]; linarith
    | false =>
      cases h2 : Nat.ble vHi uLo with
      | true =>
        have hle : vHi ≤ uLo := Nat.ble_eq.mp h2
        have hs : ((Nat.sub uLo vHi : ℕ) : ℝ) = (uLo : ℝ) - (vHi : ℝ) := by change ((uLo - vHi : ℕ) : ℝ) = _; exact Nat.cast_sub hle
        rw [hs, abs_of_nonpos (by linarith)]; linarith
      | false => simp [abs_nonneg]
  have hvdH : |G (k + 1) - G k| ≤ (vdHi : ℝ) / S := by
    rw [le_div_iff₀ Sr_pos, mul_comm, ← abs_of_pos Sr_pos, ← abs_mul, mul_sub, abs_le]
    dsimp only [vdHi]
    have h1 : (S : ℝ) * G (k + 1) - (S : ℝ) * G k ≤ ((Nat.sub vHi uLo : ℕ) : ℝ) := by
      by_cases hle : uLo ≤ vHi
      · change _ ≤ ((vHi - uLo : ℕ) : ℝ); rw [Nat.cast_sub hle]; linarith
      · have : (vHi : ℝ) < (uLo : ℝ) := by exact_mod_cast (show vHi < uLo by omega)
        linarith [Nat.cast_nonneg (α := ℝ) (Nat.sub vHi uLo)]
    have h2 : (S : ℝ) * G k - (S : ℝ) * G (k + 1) ≤ ((Nat.sub uHi vLo : ℕ) : ℝ) := by
      by_cases hle : vLo ≤ uHi
      · change _ ≤ ((uHi - vLo : ℕ) : ℝ); rw [Nat.cast_sub hle]; linarith
      · have : (uHi : ℝ) < (vLo : ℝ) := by exact_mod_cast (show uHi < vLo by omega)
        linarith [Nat.cast_nonneg (α := ℝ) (Nat.sub uHi vLo)]
    cases hc : Nat.ble (Nat.sub vHi uLo) (Nat.sub uHi vLo) with
    | true =>
      have hle : ((Nat.sub vHi uLo : ℕ) : ℝ) ≤ ((Nat.sub uHi vLo : ℕ) : ℝ) := by exact_mod_cast Nat.ble_eq.mp hc
      exact ⟨by linarith, by linarith⟩
    | false =>
      have hgt : ((Nat.sub uHi vLo : ℕ) : ℝ) ≤ ((Nat.sub vHi uLo : ℕ) : ℝ) := by
        exact_mod_cast (Nat.lt_of_not_ge (fun hx => by rw [Nat.ble_eq.mpr hx] at hc; cases hc)).le
      exact ⟨by linarith, by linarith⟩
  have hvd2L : ((Nat.div (Nat.mul vdLo vdLo) S : ℕ) : ℝ) / S ≤ (G (k + 1) - G k) ^ 2 := by
    rw [← sq_abs, sq]; exact nat_pow_mul_lo hvdL hvdL
  have hvd2H : (G (k + 1) - G k) ^ 2 ≤ ((Nat.div (Nat.add (Nat.mul vdHi vdHi) Sm1) S : ℕ) : ℝ) / S := by
    rw [← sq_abs, sq]; exact nat_pow_mul_hi (abs_nonneg _) (abs_nonneg _) hvdH hvdH
  have hc2 := hdivMul hS16Pos hS16m1 hS16R (by norm_num) (sq_nonneg _) (sq_nonneg _) hd2L hd2H hvd2L hvd2H
  have hc2N : InSNat (-((e (k + 1) - e k) ^ 2 * (G (k + 1) - G k) ^ 2 / 16))
      (true, Nat.div (Nat.mul (Nat.div (Nat.mul dN dN) S) (Nat.div (Nat.mul vdLo vdLo) S)) S16,
             Nat.div (Nat.add (Nat.mul (Nat.div (Nat.add (Nat.mul dN dN) Sm1) S) (Nat.div (Nat.add (Nat.mul vdHi vdHi) Sm1) S)) S16m1) S16) := by
    dsimp only [InSNat]; rw [mul_neg]; exact ⟨by linarith [hc2.2], by linarith [hc2.1]⟩
  have htot := acc1AddSNat_spec hterm1 hc2N
  have hEq := Option.some.inj hres
  rw [← hEq]
  have hfin := acc1ToIv_spec htot
  rw [← sub_eq_add_neg] at hfin
  exact hfin

lemma evalSegTripletBiased_sound {tS : Int} {lg : Nat × Nat}
    (hlg : tS ≠ 0 →
      (lg.1 : ℝ) - (LOG_BIAS : ℝ) ≤ (S : ℝ) * Real.log |(tS : ℝ) / S| ∧
      (S : ℝ) * Real.log |(tS : ℝ) / S| ≤ (lg.2 : ℝ) - (LOG_BIAS : ℝ)) :
    let r := evalSegTripletBiased tS lg
    InIv (Trace86.Hk ((tS : ℝ) / S)) r.1 ∧
    InIv (Trace86.Ld ((tS : ℝ) / S)) r.2.1 ∧
    InIv (Trace86.Lk ((tS : ℝ) / S)) r.2.2 := by
  set t : ℝ := (tS : ℝ) / S
  have habs_s : let (negT, atVal) := match tS with | Int.ofNat v => (false, v) | Int.negSucc v => (true, Nat.add v 1)
      atVal = tS.natAbs ∧ t = (if negT then -((atVal : ℝ) / S) else (atVal : ℝ) / S) ∧ |t| = (atVal : ℝ) / S := by
    cases tS with
    | ofNat v =>
      refine ⟨rfl, by simp [t], ?_⟩
      dsimp [t]; rw [abs_div, abs_of_pos Sr_pos]; simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) v)]
    | negSucc v =>
      refine ⟨rfl, ?_, ?_⟩
      · dsimp [t]; simp only [Int.cast_negSucc]; change -((v + 1 : ℕ) : ℝ) / S = -(((v + 1 : ℕ) : ℝ) / S); ring
      · dsimp [t]; rw [abs_div, abs_of_pos Sr_pos, Int.cast_negSucc, abs_neg]
        change |((v + 1 : ℕ) : ℝ)| / S = ((v + 1 : ℕ) : ℝ) / S; rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
  have hB34 : (BIAS_34 : ℝ) = (LOG_BIAS : ℝ) / 2 + (3 / 4 : ℝ) * (S : ℝ) := by
    have h : 4 * BIAS_34 = 2 * LOG_BIAS + 3 * S := by decide
    have hR : (4 : ℝ) * (BIAS_34 : ℝ) = 2 * (LOG_BIAS : ℝ) + 3 * (S : ℝ) := by exact_mod_cast h
    linarith
  have hBLD6 : (BIAS_LD6 : ℝ) = 6 * (LOG_BIAS : ℝ) + 11 * (S : ℝ) := by
    have h : BIAS_LD6 = 6 * LOG_BIAS + 11 * S := by decide
    exact_mod_cast h
  have hBLK12 : (BIAS_LK12 : ℝ) = 12 * (LOG_BIAS : ℝ) + 25 * (S : ℝ) := by
    have h : BIAS_LK12 = 12 * LOG_BIAS + 25 * S := by decide
    exact_mod_cast h
  unfold evalSegTripletBiased; dsimp only
  cases hts : tS with
  | ofNat v =>
    rw [hts] at habs_s hlg; dsimp only at habs_s hlg ⊢
    cases hv : Nat.beq v 0 with
    | true =>
      have hv0 : v = 0 := Nat.eq_of_beq_eq_true hv
      subst hv0; simp [t, hts, Trace86.Hk, Trace86.Ld, Trace86.Lk, InIv_zero]
    | false =>
      have hvPos : 0 < v := Nat.pos_of_ne_zero (fun hc => by subst hc; cases hv)
      have hne : (Int.ofNat v) ≠ 0 := by intro hc; cases hc; cases hv
      obtain ⟨hL1, hL2⟩ := hlg hne
      have ht_eq : t = (v : ℝ) / S := by simp [t, hts]
      have ha0 : 0 ≤ (v : ℝ) / S := by positivity
      have hL1' : (lg.1 : ℝ) - (LOG_BIAS : ℝ) ≤ (S : ℝ) * Real.log ((v : ℝ) / S) := by
        simpa [ht_eq, abs_of_nonneg ha0] using hL1
      have hL2' : (S : ℝ) * Real.log ((v : ℝ) / S) ≤ (lg.2 : ℝ) - (LOG_BIAS : ℝ) := by
        simpa [ht_eq, abs_of_nonneg ha0] using hL2
      have ht2L : ((Nat.div (Nat.mul v v) S : ℕ) : ℝ) / S ≤ ((v : ℝ) / S) ^ 2 := by rw [sq]; exact nat_pow_mul_lo le_rfl le_rfl
      have ht2H : ((v : ℝ) / S) ^ 2 ≤ ((Nat.div (Nat.add (Nat.mul v v) Sm1) S : ℕ) : ℝ) / S := by rw [sq]; exact nat_pow_mul_hi ha0 ha0 le_rfl le_rfl
      have ht3L : ((Nat.div (Nat.mul (Nat.div (Nat.mul v v) S) v) S : ℕ) : ℝ) / S ≤ ((v : ℝ) / S) ^ 3 := by rw [pow_succ]; exact nat_pow_mul_lo ht2L le_rfl
      have ht3H : ((v : ℝ) / S) ^ 3 ≤ ((Nat.div (Nat.add (Nat.mul (Nat.div (Nat.add (Nat.mul v v) Sm1) S) v) Sm1) S : ℕ) : ℝ) / S := by
        rw [pow_succ]; exact nat_pow_mul_hi (sq_nonneg _) ha0 ht2H le_rfl
      have ht4L : ((Nat.div (Nat.mul (Nat.div (Nat.mul v v) S) (Nat.div (Nat.mul v v) S)) S : ℕ) : ℝ) / S ≤ ((v : ℝ) / S) ^ 4 := by
        rw [show ((v : ℝ) / S) ^ 4 = ((v : ℝ) / S) ^ 2 * ((v : ℝ) / S) ^ 2 by ring]; exact nat_pow_mul_lo ht2L ht2L
      have ht4H : ((v : ℝ) / S) ^ 4 ≤ ((Nat.div (Nat.add (Nat.mul (Nat.div (Nat.add (Nat.mul v v) Sm1) S) (Nat.div (Nat.add (Nat.mul v v) Sm1) S)) Sm1) S : ℕ) : ℝ) / S := by
        rw [show ((v : ℝ) / S) ^ 4 = ((v : ℝ) / S) ^ 2 * ((v : ℝ) / S) ^ 2 by ring]; exact nat_pow_mul_hi (sq_nonneg _) (sq_nonneg _) ht2H ht2H
      have hhkF : InIv ((1 / 2 : ℝ) * Real.log ((v : ℝ) / S) - 3 / 4) (ivOfBiasedDiv (Nat.div lg.1 2) (Nat.div (Nat.add lg.2 1) 2) BIAS_34 1) := by
        apply ivOfBiasedDiv_spec (by decide)
        · have hfl : ((Nat.div lg.1 2 : ℕ) : ℝ) ≤ (lg.1 : ℝ) / 2 := Nat.cast_div_le
          rw [Nat.cast_one, one_mul, hB34]; linarith [hL1']
        · have hcl : (lg.2 : ℝ) / 2 ≤ ((Nat.div (Nat.add lg.2 1) 2 : ℕ) : ℝ) := by
            rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
            exact_mod_cast (show lg.2 ≤ ((lg.2 + 1) / 2) * 2 by omega)
          rw [Nat.cast_one, one_mul, hB34]; linarith [hL2']
      have hldF : InIv ((1 / 6 : ℝ) * Real.log ((v : ℝ) / S) - 11 / 36) (ivOfBiasedDiv (Nat.mul 6 lg.1) (Nat.mul 6 lg.2) BIAS_LD6 36) := by
        apply ivOfBiasedDiv_spec (by decide)
        · change ((6 * lg.1 : ℕ) : ℝ) - _ ≤ _; push_cast; rw [hBLD6]; linarith [hL1']
        · change _ ≤ ((6 * lg.2 : ℕ) : ℝ) - _; push_cast; rw [hBLD6]; linarith [hL2']
      have hlkF : InIv ((1 / 24 : ℝ) * Real.log ((v : ℝ) / S) - 25 / 288) (ivOfBiasedDiv (Nat.mul 12 lg.1) (Nat.mul 12 lg.2) BIAS_LK12 288) := by
        apply ivOfBiasedDiv_spec (by decide)
        · change ((12 * lg.1 : ℕ) : ℝ) - _ ≤ _; push_cast; rw [hBLK12]; linarith [hL1']
        · change _ ≤ ((12 * lg.2 : ℕ) : ℝ) - _; push_cast; rw [hBLK12]; linarith [hL2']
      refine ⟨?_, ?_, ?_⟩
      · convert ivMulSignedNat1_spec (neg := false) hhkF (sq_nonneg _) ht2L ht2H using 1
        unfold Trace86.Hk; rw [ht_eq, abs_of_nonneg ha0]; simp only [Bool.false_eq_true, ↓reduceIte]; ring
      · convert ivMulSignedNat1_spec (neg := false) hldF (pow_nonneg ha0 3) ht3L ht3H using 1
        unfold Trace86.Ld; rw [ht_eq]; simp only [Bool.false_eq_true, ↓reduceIte]; ring
      · convert ivMulSignedNat1_spec (neg := false) hlkF (pow_nonneg ha0 4) ht4L ht4H using 1
        unfold Trace86.Lk; rw [ht_eq, abs_of_nonneg ha0]; simp only [Bool.false_eq_true, ↓reduceIte]; ring
  | negSucc v =>
    rw [hts] at habs_s hlg; dsimp only at habs_s hlg ⊢
    set atVal := Nat.add v 1
    have hne : Int.negSucc v ≠ 0 := by intro hc; cases hc
    have hbz : Nat.beq atVal 0 = false := rfl
    rw [hbz]; dsimp only
    obtain ⟨hL1, hL2⟩ := hlg hne
    have ht_eq : t = -((atVal : ℝ) / S) := by
      dsimp only [t]; rw [hts]; simp only [Int.cast_negSucc, atVal]; change -((v + 1 : ℕ) : ℝ) / S = -(((v + 1 : ℕ) : ℝ) / S); ring
    have ha0 : 0 ≤ (atVal : ℝ) / S := by positivity
    have hL1' : (lg.1 : ℝ) - (LOG_BIAS : ℝ) ≤ (S : ℝ) * Real.log ((atVal : ℝ) / S) := by
      simpa [ht_eq, abs_neg, abs_of_nonneg ha0] using hL1
    have hL2' : (S : ℝ) * Real.log ((atVal : ℝ) / S) ≤ (lg.2 : ℝ) - (LOG_BIAS : ℝ) := by
      simpa [ht_eq, abs_neg, abs_of_nonneg ha0] using hL2
    have ht2L : ((Nat.div (Nat.mul atVal atVal) S : ℕ) : ℝ) / S ≤ ((atVal : ℝ) / S) ^ 2 := by rw [sq]; exact nat_pow_mul_lo le_rfl le_rfl
    have ht2H : ((atVal : ℝ) / S) ^ 2 ≤ ((Nat.div (Nat.add (Nat.mul atVal atVal) Sm1) S : ℕ) : ℝ) / S := by rw [sq]; exact nat_pow_mul_hi ha0 ha0 le_rfl le_rfl
    have ht3L : ((Nat.div (Nat.mul (Nat.div (Nat.mul atVal atVal) S) atVal) S : ℕ) : ℝ) / S ≤ ((atVal : ℝ) / S) ^ 3 := by rw [pow_succ]; exact nat_pow_mul_lo ht2L le_rfl
    have ht3H : ((atVal : ℝ) / S) ^ 3 ≤ ((Nat.div (Nat.add (Nat.mul (Nat.div (Nat.add (Nat.mul atVal atVal) Sm1) S) atVal) Sm1) S : ℕ) : ℝ) / S := by
      rw [pow_succ]; exact nat_pow_mul_hi (sq_nonneg _) ha0 ht2H le_rfl
    have ht4L : ((Nat.div (Nat.mul (Nat.div (Nat.mul atVal atVal) S) (Nat.div (Nat.mul atVal atVal) S)) S : ℕ) : ℝ) / S ≤ ((atVal : ℝ) / S) ^ 4 := by
      rw [show ((atVal : ℝ) / S) ^ 4 = ((atVal : ℝ) / S) ^ 2 * ((atVal : ℝ) / S) ^ 2 by ring]; exact nat_pow_mul_lo ht2L ht2L
    have ht4H : ((atVal : ℝ) / S) ^ 4 ≤ ((Nat.div (Nat.add (Nat.mul (Nat.div (Nat.add (Nat.mul atVal atVal) Sm1) S) (Nat.div (Nat.add (Nat.mul atVal atVal) Sm1) S)) Sm1) S : ℕ) : ℝ) / S := by
      rw [show ((atVal : ℝ) / S) ^ 4 = ((atVal : ℝ) / S) ^ 2 * ((atVal : ℝ) / S) ^ 2 by ring]; exact nat_pow_mul_hi (sq_nonneg _) (sq_nonneg _) ht2H ht2H
    have hhkF : InIv ((1 / 2 : ℝ) * Real.log ((atVal : ℝ) / S) - 3 / 4) (ivOfBiasedDiv (Nat.div lg.1 2) (Nat.div (Nat.add lg.2 1) 2) BIAS_34 1) := by
      apply ivOfBiasedDiv_spec (by decide)
      · have hfl : ((Nat.div lg.1 2 : ℕ) : ℝ) ≤ (lg.1 : ℝ) / 2 := Nat.cast_div_le
        rw [Nat.cast_one, one_mul, hB34]; linarith [hL1']
      · have hcl : (lg.2 : ℝ) / 2 ≤ ((Nat.div (Nat.add lg.2 1) 2 : ℕ) : ℝ) := by
          rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
          exact_mod_cast (show lg.2 ≤ ((lg.2 + 1) / 2) * 2 by omega)
        rw [Nat.cast_one, one_mul, hB34]; linarith [hL2']
    have hldF : InIv ((1 / 6 : ℝ) * Real.log ((atVal : ℝ) / S) - 11 / 36) (ivOfBiasedDiv (Nat.mul 6 lg.1) (Nat.mul 6 lg.2) BIAS_LD6 36) := by
      apply ivOfBiasedDiv_spec (by decide)
      · change ((6 * lg.1 : ℕ) : ℝ) - _ ≤ _; push_cast; rw [hBLD6]; linarith [hL1']
      · change _ ≤ ((6 * lg.2 : ℕ) : ℝ) - _; push_cast; rw [hBLD6]; linarith [hL2']
    have hlkF : InIv ((1 / 24 : ℝ) * Real.log ((atVal : ℝ) / S) - 25 / 288) (ivOfBiasedDiv (Nat.mul 12 lg.1) (Nat.mul 12 lg.2) BIAS_LK12 288) := by
      apply ivOfBiasedDiv_spec (by decide)
      · change ((12 * lg.1 : ℕ) : ℝ) - _ ≤ _; push_cast; rw [hBLK12]; linarith [hL1']
      · change _ ≤ ((12 * lg.2 : ℕ) : ℝ) - _; push_cast; rw [hBLK12]; linarith [hL2']
    refine ⟨?_, ?_, ?_⟩
    · convert ivMulSignedNat1_spec (neg := false) hhkF (sq_nonneg _) ht2L ht2H using 1
      unfold Trace86.Hk; rw [ht_eq, abs_neg, abs_of_nonneg ha0]; simp only [Bool.false_eq_true, ↓reduceIte]; ring
    · convert ivMulSignedNat1_spec (neg := true) hldF (pow_nonneg ha0 3) ht3L ht3H using 1
      unfold Trace86.Ld; rw [ht_eq, Real.log_neg_eq_log]; simp only [↓reduceIte]; ring
    · convert ivMulSignedNat1_spec (neg := false) hlkF (pow_nonneg ha0 4) ht4L ht4H using 1
      unfold Trace86.Lk; rw [ht_eq, abs_neg, abs_of_nonneg ha0]; simp only [Bool.false_eq_true, ↓reduceIte]; ring

theorem evalSegPairNat_sound {N : ℕ} {e G : ℕ → ℝ} {getKnot : Nat → Int} {getHeight getSlope : Nat → Iv}
    (hD : DataValid N e G getKnot getHeight getSlope) {k1 k2 : ℕ} (hk1 : k1 < N) (hk2 : k2 < N) :
    InIv (∫ x, (∫ y, Real.log |x - y| * pwPiece e G k2 y) * pwPiece e G k1 x)
      (evalSegPairNat getKnot getHeight getSlope k1 k2) := by
  unfold evalSegPairNat
  cases heq : Nat.beq k1 k2 with
  | true =>
    dsimp only
    have hkEq : k1 = k2 := Nat.eq_of_beq_eq_true heq
    subst hkEq
    cases hopt : evalSegSelfNat (getKnot k1) (getKnot (Nat.add k1 1)) (getHeight k1) (getHeight (Nat.add k1 1)) with
    | none => exact evalSegPairFast_sound hD hk1 hk1
    | some r =>
      exact evalSegSelfNat_sound (hD.1 k1 hk1) (hD.2.2.2.2.1 k1 hk1.le) (hD.2.2.2.2.1 (k1 + 1) hk1)
        (hD.2.2.2.2.2.1 k1 hk1.le) (hD.2.2.2.2.2.1 (k1 + 1) hk1)
        (hD.2.2.2.2.2.2.1 k1 hk1.le) (hD.2.2.2.2.2.2.1 (k1 + 1) hk1) hopt
  | false =>
    dsimp only
    obtain ⟨he, _, _, _, heqK, hkbnd, hGiv, hSiv⟩ := hD
    rw [integral_log_pwPiece_pair (he k1 hk1) (he k2 hk2)]
    have hlogB : ∀ i j : ℕ, i ≤ N → j ≤ N → Int.sub (getKnot i) (getKnot j) ≠ 0 →
        let lg := logDivBiased (Int.sub (getKnot i) (getKnot j)).natAbs S
        (lg.1 : ℝ) - (LOG_BIAS : ℝ) ≤ (S : ℝ) * Real.log |((Int.sub (getKnot i) (getKnot j) : Int) : ℝ) / S| ∧
        (S : ℝ) * Real.log |((Int.sub (getKnot i) (getKnot j) : Int) : ℝ) / S| ≤ (lg.2 : ℝ) - (LOG_BIAS : ℝ) := by
      intro i j hi hj hne
      have habPos : 0 < (Int.sub (getKnot i) (getKnot j)).natAbs := Int.natAbs_pos.mpr hne
      have hbi := hkbnd i hi; have hbj := hkbnd j hj
      have hbi1 : (0 : Int) ≤ getKnot i := hbi.1
      have hbi2 : getKnot i ≤ 8 * (S : Int) := hbi.2
      have hbj1 : (0 : Int) ≤ getKnot j := hbj.1
      have hbj2 : getKnot j ≤ 8 * (S : Int) := hbj.2
      have hlt1 : (Int.sub (getKnot i) (getKnot j)).natAbs < S * 2 ^ 128 := by
        have h1 : (Int.sub (getKnot i) (getKnot j)).natAbs ≤ 8 * S := by
          change (getKnot i - getKnot j).natAbs ≤ 8 * S; omega
        have h16 : 8 < 2 ^ 128 := by decide
        nlinarith [S_pos]
      have hlt2 : S ≤ (Int.sub (getKnot i) (getKnot j)).natAbs * 2 ^ 128 := by
        have hS2 : S ≤ 2 ^ 128 := by decide
        exact hS2.trans (Nat.le_mul_of_pos_left _ habPos)
      have hlg := AuxCommon.logDivBiased_sound habPos S_pos hlt1 hlt2
      have habs : |((Int.sub (getKnot i) (getKnot j) : Int) : ℝ) / S| = ((Int.sub (getKnot i) (getKnot j)).natAbs : ℝ) / S := by
        rw [abs_div, abs_of_pos Sr_pos]; congr 1
        cases Int.sub (getKnot i) (getKnot j) with
        | ofNat n => simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
        | negSucc n =>
          rw [Int.cast_negSucc, abs_neg]
          change |((n + 1 : ℕ) : ℝ)| = ((n + 1 : ℕ) : ℝ)
          exact abs_of_nonneg (Nat.cast_nonneg _)
      rw [habs]; exact hlg
    have hsubEq : ∀ i j : ℕ, i ≤ N → j ≤ N → e i - e j = ((Int.sub (getKnot i) (getKnot j) : Int) : ℝ) / S := by
      intro i j hi hj; rw [heqK i hi, heqK j hj, ← sub_div]
      change _ = ((getKnot i - getKnot j : Int) : ℝ) / S; push_cast; rfl
    have htr : ∀ (i j : ℕ) (lg : Nat × Nat), i ≤ N → j ≤ N →
        (Int.sub (getKnot i) (getKnot j) ≠ 0 → lg = logDivBiased (Int.sub (getKnot i) (getKnot j)).natAbs S) →
        let r := evalSegTripletBiased (Int.sub (getKnot i) (getKnot j)) lg
        InIv (Hk (e i - e j)) r.1 ∧ InIv (Ld (e i - e j)) r.2.1 ∧ InIv (Lk (e i - e j)) r.2.2 := by
      intro i j lg hi hj hlgEq
      rw [hsubEq i j hi hj]
      exact evalSegTripletBiased_sound (fun hne => by rw [hlgEq hne]; exact hlogB i j hi hj hne)
    set tbA := Int.sub (getKnot (Nat.add k1 1)) (getKnot k2)
    set taA := Int.sub (getKnot k1) (getKnot k2)
    set tbB := Int.sub (getKnot (Nat.add k1 1)) (getKnot (Nat.add k2 1))
    set taB := Int.sub (getKnot k1) (getKnot (Nat.add k2 1))
    set lgbA := match Nat.beq tbA.natAbs 0 with | true => (0, 0) | false => logDivBiased tbA.natAbs S
    set lgaA := match Nat.beq taA.natAbs 0 with | true => (0, 0) | false => logDivBiased taA.natAbs S
    set lgbB := match Nat.beq tbB.natAbs 0 with
      | true => (0, 0)
      | false => match Nat.beq tbB.natAbs tbA.natAbs with
        | true => lgbA
        | false => match Nat.beq tbB.natAbs taA.natAbs with | true => lgaA | false => logDivBiased tbB.natAbs S
    set lgaB := match Nat.beq taB.natAbs 0 with
      | true => (0, 0)
      | false => match Nat.beq taB.natAbs tbA.natAbs with
        | true => lgbA
        | false => match Nat.beq taB.natAbs taA.natAbs with
          | true => lgaA
          | false => match Nat.beq taB.natAbs tbB.natAbs with | true => lgbB | false => logDivBiased taB.natAbs S
    have h1 := htr (k1 + 1) k2 lgbA hk1 hk2.le (fun hne => by
      have hnz : Nat.beq tbA.natAbs 0 = false := by
        cases h : Nat.beq tbA.natAbs 0 with | false => rfl | true => exact absurd (Int.natAbs_eq_zero.mp (Nat.eq_of_beq_eq_true h)) hne
      dsimp only [lgbA]; rw [hnz])
    have h2 := htr k1 k2 lgaA hk1.le hk2.le (fun hne => by
      have hnz : Nat.beq taA.natAbs 0 = false := by
        cases h : Nat.beq taA.natAbs 0 with | false => rfl | true => exact absurd (Int.natAbs_eq_zero.mp (Nat.eq_of_beq_eq_true h)) hne
      dsimp only [lgaA]; rw [hnz])
    have h3 := htr (k1 + 1) (k2 + 1) lgbB hk1 hk2 (fun hne => by
      have hnz : Nat.beq tbB.natAbs 0 = false := by
        cases h : Nat.beq tbB.natAbs 0 with | false => rfl | true => exact absurd (Int.natAbs_eq_zero.mp (Nat.eq_of_beq_eq_true h)) hne
      dsimp only [lgbB]; rw [hnz]; dsimp only
      cases hc1 : Nat.beq tbB.natAbs tbA.natAbs with
      | true =>
        have heq1 := Nat.eq_of_beq_eq_true hc1
        dsimp only [lgbA]; rw [← heq1, hnz]
      | false =>
        cases hc2 : Nat.beq tbB.natAbs taA.natAbs with
        | true =>
          have heq2 := Nat.eq_of_beq_eq_true hc2
          dsimp only [lgaA]; rw [← heq2, hnz]
        | false => rfl)
    have h4 := htr k1 (k2 + 1) lgaB hk1.le hk2 (fun hne => by
      have hnz : Nat.beq taB.natAbs 0 = false := by
        cases h : Nat.beq taB.natAbs 0 with | false => rfl | true => exact absurd (Int.natAbs_eq_zero.mp (Nat.eq_of_beq_eq_true h)) hne
      dsimp only [lgaB]; rw [hnz]; dsimp only
      cases hc1 : Nat.beq taB.natAbs tbA.natAbs with
      | true =>
        have heq1 := Nat.eq_of_beq_eq_true hc1
        dsimp only [lgbA]; rw [← heq1, hnz]
      | false =>
        cases hc2 : Nat.beq taB.natAbs taA.natAbs with
        | true =>
          have heq2 := Nat.eq_of_beq_eq_true hc2
          dsimp only [lgaA]; rw [← heq2, hnz]
        | false =>
          cases hc3 : Nat.beq taB.natAbs tbB.natAbs with
          | true =>
            have heq3 := Nat.eq_of_beq_eq_true hc3
            dsimp only [lgbB]; rw [← heq3, hnz]; dsimp only
            cases hc4 : Nat.beq taB.natAbs tbA.natAbs with
            | true => rw [hc1] at hc4; cases hc4
            | false =>
              cases hc5 : Nat.beq taB.natAbs taA.natAbs with
              | true => rw [hc2] at hc5; cases hc5
              | false => rfl
          | false => rfl)
    have hu1 := hGiv k1 hk1.le; have hv1 := hGiv (k1 + 1) hk1; have hm1 := hSiv k1 hk1
    have hu2 := hGiv k2 hk2.le; have hv2 := hGiv (k2 + 1) hk2; have hm2 := hSiv k2 hk2
    have hiHda := InIv_sub (InIv_sub (InIv_mul hv1 h1.1) (InIv_mul hm1 h1.2.1)) (InIv_sub (InIv_mul hu1 h2.1) (InIv_mul hm1 h2.2.1))
    have hiHka := InIv_sub (InIv_sub (InIv_mul hv1 h1.2.1) (InIv_mul hm1 h1.2.2)) (InIv_sub (InIv_mul hu1 h2.2.1) (InIv_mul hm1 h2.2.2))
    have hiHdb := InIv_sub (InIv_sub (InIv_mul hv1 h3.1) (InIv_mul hm1 h3.2.1)) (InIv_sub (InIv_mul hu1 h4.1) (InIv_mul hm1 h4.2.1))
    have hiHkb := InIv_sub (InIv_sub (InIv_mul hv1 h3.2.1) (InIv_mul hm1 h3.2.2)) (InIv_sub (InIv_mul hu1 h4.2.1) (InIv_mul hm1 h4.2.2))
    exact InIv_add (InIv_sub (InIv_mul hu2 hiHda) (InIv_mul hv2 hiHdb)) (InIv_mul hm2 (InIv_sub hiHka hiHkb))

end Trace86.Fmm

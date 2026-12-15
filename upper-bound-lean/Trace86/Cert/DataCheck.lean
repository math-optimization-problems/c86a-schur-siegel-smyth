module

public import Trace86.ApproxPoly
public import Trace86.FmmEnergySound3
public import Trace86.Cert.DataCheckCore

@[expose] public section

open MeasureTheory Set Real AuxCore Trace86 Trace86.Fmm

namespace Trace86.Cert

noncomputable def eCert (k : ℕ) : ℝ :=
  (knotInt k : ℝ) / (D_GRID : ℝ)

noncomputable def GCert (k : ℕ) : ℝ :=
  if k = 0 ∨ N_SEGS ≤ k then 0
  else 2 * (massNum k : ℝ) / ((MASS_DEN : ℝ) * (eCert (k + 1) - eCert (k - 1)))

noncomputable def aCert : ℝ := eCert 0
noncomputable def bCert : ℝ := eCert N_SEGS
noncomputable def upperBoundCert : ℝ := (UPPER_BOUND_NUM : ℝ) / (UPPER_BOUND_DEN : ℝ)

theorem D_GRID_pos : (0 : ℝ) < (D_GRID : ℝ) := by unfold D_GRID; positivity
theorem MASS_DEN_pos : (0 : ℝ) < (MASS_DEN : ℝ) := by unfold MASS_DEN; positivity
theorem UPPER_BOUND_DEN_pos : (0 : ℝ) < (UPPER_BOUND_DEN : ℝ) := by unfold UPPER_BOUND_DEN; positivity

theorem SHIFT_D_mul_D_GRID : (D_GRID : ℝ) * (SHIFT_D_MUL : ℝ) = (S : ℝ) := by
  have h : (D_GRID : Int) * SHIFT_D_MUL = SI := by decide +kernel
  have hR : (((D_GRID : Int) * SHIFT_D_MUL : Int) : ℝ) = (SI : ℝ) := by exact_mod_cast h
  push_cast at hR; rwa [SI_cast] at hR

theorem eCert_eq_getKnot (k : ℕ) : eCert k = (getKnot k : ℝ) / (S : ℝ) := by
  unfold eCert getKnot
  have hk : ((getDataRec k).1 : ℝ) = (knotInt k : ℝ) := rfl
  change (knotInt k : ℝ) / (D_GRID : ℝ) = ((((getDataRec k).1 : Int) * SHIFT_D_MUL : Int) : ℝ) / (S : ℝ)
  rw [← SHIFT_D_mul_D_GRID, Int.cast_mul, Int.cast_natCast, hk]
  have hsh : (SHIFT_D_MUL : ℝ) ≠ 0 := by unfold SHIFT_D_MUL; norm_num
  field_simp [D_GRID_pos.ne', hsh]

private theorem intLeDC_eq (a b : Int) : intLeDC a b = decide (a ≤ b) := by
  cases a with
  | ofNat x =>
    cases b with
    | ofNat y =>
      unfold intLeDC; dsimp only
      cases h : Nat.ble x y with
      | true => exact (decide_eq_true (Int.ofNat_le.mpr (Nat.ble_eq.mp h))).symm
      | false =>
        have hgt : ¬(x ≤ y) := fun hc => by rw [Nat.ble_eq.mpr hc] at h; cases h
        exact (decide_eq_false (fun hc => hgt (Int.ofNat_le.mp hc))).symm
    | negSucc y =>
      unfold intLeDC; dsimp only
      exact (decide_eq_false (by change ¬((x : Int) ≤ Int.negSucc y); omega)).symm
  | negSucc x =>
    cases b with
    | ofNat y =>
      unfold intLeDC; dsimp only
      exact (decide_eq_true (by change Int.negSucc x ≤ (y : Int); omega)).symm
    | negSucc y =>
      unfold intLeDC; dsimp only
      cases h : Nat.ble y x with
      | true =>
        have hle : y ≤ x := Nat.ble_eq.mp h
        exact (decide_eq_true (show Int.negSucc x ≤ Int.negSucc y by omega)).symm
      | false =>
        have hgt : ¬(Int.negSucc x ≤ Int.negSucc y) := fun hc => by
          have : y ≤ x := by omega
          rw [Nat.ble_eq.mpr this] at h; cases h
        exact (decide_eq_false hgt).symm

private lemma nat_beq_false_of_ne {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b with | false => rfl | true => exact absurd (Nat.eq_of_beq_eq_true hb) h

private lemma nat_beq_true_of_eq {a b : ℕ} (h : a = b) : Nat.beq a b = true := by
  subst h; exact Nat.beq_refl a

private theorem checkKnotsFastRange_extract : ∀ (n k0 : ℕ), checkKnotsFastRange n k0 = true →
    ∀ k, k0 ≤ k → k < k0 + n → checkKnotsFastStep k = true
  | 0, _, _, _, h1, h2 => by omega
  | n + 1, k0, h, k, h1, h2 => by
    unfold checkKnotsFastRange at h
    cases hs : checkKnotsFastStep k0 with
    | false => rw [hs] at h; cases h
    | true =>
      rw [hs] at h; dsimp only at h
      by_cases hk : k = k0
      · subst hk; exact hs
      · exact checkKnotsFastRange_extract n (k0 + 1) h k (by omega) (by omega)

private theorem checkSlopesFastRange_extract : ∀ (n k0 : ℕ), checkSlopesFastRange n k0 = true →
    ∀ k, k0 ≤ k → k < k0 + n → checkSlopesFastStep k = true
  | 0, _, _, _, h1, h2 => by omega
  | n + 1, k0, h, k, h1, h2 => by
    unfold checkSlopesFastRange at h
    cases hs : checkSlopesFastStep k0 with
    | false => rw [hs] at h; cases h
    | true =>
      rw [hs] at h; dsimp only at h
      by_cases hk : k = k0
      · subst hk; exact hs
      · exact checkSlopesFastRange_extract n (k0 + 1) h k (by omega) (by omega)

theorem checkKnots_props (k : ℕ) (hk : k ≤ N_SEGS) :
    (k < N_SEGS → knotInt k < knotInt (k + 1)) ∧
    1 ≤ knotInt k ∧ knotInt k ≤ 8 * D_GRID ∧
    InIv (GCert k) (getHeight k) ∧ GCert k ≤ 1000 := by
  have hN : N_KNOTS = N_SEGS + 1 := rfl
  have h := checkKnotsFastRange_extract N_KNOTS 0 checkKnotsFast_ok k (Nat.zero_le _) (by omega)
  unfold checkKnotsFastStep at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hOrd, hBnd1, hBnd2⟩, hH⟩ := h
  have h1 : 1 ≤ knotInt k := Nat.ble_eq.mp hBnd1
  have h8 : knotInt k ≤ 8 * D_GRID := by
    have hle : knotInt k ≤ C_8D := Nat.ble_eq.mp hBnd2
    have hc : C_8D = 8 * D_GRID := by decide
    omega
  refine ⟨?_, h1, h8, ?_, ?_⟩
  · intro hlt
    have hble : Nat.ble N_SEGS k = false := by
      cases hb : Nat.ble N_SEGS k with | false => rfl | true => have := Nat.ble_eq.mp hb; omega
    rw [hble] at hOrd; dsimp only at hOrd
    have h1 := Nat.ble_eq.mp hOrd
    change knotInt k + 1 ≤ knotInt (k + 1) at h1; omega
  · unfold GCert
    by_cases hend : k = 0 ∨ N_SEGS ≤ k
    · have hb1 : (Nat.beq k 0 || Nat.ble N_SEGS k) = true := by
        rcases hend with rfl | hge
        · rfl
        · simp [Nat.ble_eq.mpr hge]
      rw [hb1] at hH; dsimp only at hH
      simp only [Bool.and_eq_true, intLeDC_eq, decide_eq_true_eq] at hH
      rw [ite_eq_left hend]
      exact ⟨by simpa using (show ((getHeight k).1 : ℝ) ≤ 0 by exact_mod_cast hH.1.2),
             by simpa using (show (0 : ℝ) ≤ ((getHeight k).2 : ℝ) by exact_mod_cast hH.2)⟩
    · push Not at hend
      have hb1 : (Nat.beq k 0 || Nat.ble N_SEGS k) = false := by
        have hne0 := nat_beq_false_of_ne hend.1
        have hltN : Nat.ble N_SEGS k = false := by
          cases hb : Nat.ble N_SEGS k with | false => rfl | true => have := Nat.ble_eq.mp hb; omega
        simp [hne0, hltN]
      rw [hb1] at hH; dsimp only at hH
      simp only [Bool.and_eq_true, intLeDC_eq, decide_eq_true_eq] at hH
      obtain ⟨⟨⟨hd2, hlo⟩, hhi⟩, _⟩ := hH
      have hd2' : 1 ≤ knotInt (k + 1) - knotInt (k - 1) := Nat.ble_eq.mp hd2
      have hd2_lt : knotInt (k - 1) < knotInt (k + 1) := by omega
      have hediff : eCert (k + 1) - eCert (k - 1) = ((knotInt (k + 1) - knotInt (k - 1) : ℕ) : ℝ) / (D_GRID : ℝ) := by
        unfold eCert; rw [← sub_div, Nat.cast_sub hd2_lt.le]
      have hdenPos : (0 : ℝ) < ((MASS_DEN * (knotInt (k + 1) - knotInt (k - 1)) : ℕ) : ℝ) := by
        have : 0 < MASS_DEN * (knotInt (k + 1) - knotInt (k - 1)) := Nat.mul_pos (by unfold MASS_DEN; decide) hd2'
        exact_mod_cast this
      have hc1 : C_2DS = 2 * D_GRID * S := by decide
      have hloR : ((getHeight k).1 : ℝ) * ((MASS_DEN * (knotInt (k + 1) - knotInt (k - 1)) : ℕ) : ℝ) ≤
          ((2 * massNum k * D_GRID * S : ℕ) : ℝ) := by
        have h1' : (getHeight k).1 * ((MASS_DEN * (knotInt (k + 1) - knotInt (k - 1)) : ℕ) : Int) ≤
            ((2 * massNum k * D_GRID * S : ℕ) : Int) := by
          change (getHeight k).1 * ((MASS_DEN * (knotInt (k + 1) - knotInt (k - 1)) : ℕ) : Int) ≤ ((C_2DS * massNum k : ℕ) : Int) at hlo
          have heq : C_2DS * massNum k = 2 * massNum k * D_GRID * S := by rw [hc1]; ac_rfl
          rwa [heq] at hlo
        exact_mod_cast h1'
      have hhiR : ((2 * massNum k * D_GRID * S : ℕ) : ℝ) ≤
          ((getHeight k).2 : ℝ) * ((MASS_DEN * (knotInt (k + 1) - knotInt (k - 1)) : ℕ) : ℝ) := by
        have h2' : ((2 * massNum k * D_GRID * S : ℕ) : Int) ≤
            (getHeight k).2 * ((MASS_DEN * (knotInt (k + 1) - knotInt (k - 1)) : ℕ) : Int) := by
          change ((C_2DS * massNum k : ℕ) : Int) ≤ (getHeight k).2 * ((MASS_DEN * (knotInt (k + 1) - knotInt (k - 1)) : ℕ) : Int) at hhi
          have heq : C_2DS * massNum k = 2 * massNum k * D_GRID * S := by rw [hc1]; ac_rfl
          rwa [heq] at hhi
        exact_mod_cast h2'
      rw [ite_eq_right (by omega : ¬(k = 0 ∨ N_SEGS ≤ k))]
      have hval : (S : ℝ) * (2 * (massNum k : ℝ) / ((MASS_DEN : ℝ) * (eCert (k + 1) - eCert (k - 1)))) =
          ((2 * massNum k * D_GRID * S : ℕ) : ℝ) / ((MASS_DEN * (knotInt (k + 1) - knotInt (k - 1)) : ℕ) : ℝ) := by
        rw [hediff]; push_cast
        field_simp [D_GRID_pos.ne', MASS_DEN_pos.ne', (show ((knotInt (k + 1) - knotInt (k - 1) : ℕ) : ℝ) ≠ 0 by exact_mod_cast (by omega : knotInt (k + 1) - knotInt (k - 1) ≠ 0))]
      unfold InIv; rw [hval]
      exact ⟨(le_div_iff₀ hdenPos).mpr hloR, (div_le_iff₀ hdenPos).mpr hhiR⟩
  · unfold GCert
    by_cases hend : k = 0 ∨ N_SEGS ≤ k
    · rw [ite_eq_left hend]; norm_num
    · push Not at hend
      have hb1 : (Nat.beq k 0 || Nat.ble N_SEGS k) = false := by
        have hne0 := nat_beq_false_of_ne hend.1
        have hltN : Nat.ble N_SEGS k = false := by
          cases hb : Nat.ble N_SEGS k with | false => rfl | true => have := Nat.ble_eq.mp hb; omega
        simp [hne0, hltN]
      rw [hb1] at hH; dsimp only at hH
      simp only [Bool.and_eq_true] at hH
      have hd2' : 1 ≤ knotInt (k + 1) - knotInt (k - 1) := Nat.ble_eq.mp hH.1.1.1
      have h1000' : C_2D * massNum k ≤ C_1000M * (knotInt (k + 1) - knotInt (k - 1)) := Nat.ble_eq.mp hH.2
      have hc2 : C_2D = 2 * D_GRID := by decide
      have hc3 : C_1000M = 1000 * MASS_DEN := by decide
      have h1000 : 2 * massNum k * D_GRID ≤ 1000 * MASS_DEN * (knotInt (k + 1) - knotInt (k - 1)) := by
        rw [hc2, hc3] at h1000'; nlinarith
      have hd2_lt : knotInt (k - 1) < knotInt (k + 1) := by omega
      have hediff : eCert (k + 1) - eCert (k - 1) = ((knotInt (k + 1) - knotInt (k - 1) : ℕ) : ℝ) / (D_GRID : ℝ) := by
        unfold eCert; rw [← sub_div, Nat.cast_sub hd2_lt.le]
      have hdenPos : (0 : ℝ) < ((MASS_DEN * (knotInt (k + 1) - knotInt (k - 1)) : ℕ) : ℝ) := by
        have : 0 < MASS_DEN * (knotInt (k + 1) - knotInt (k - 1)) := Nat.mul_pos (by unfold MASS_DEN; decide) hd2'
        exact_mod_cast this
      rw [ite_eq_right (by omega : ¬(k = 0 ∨ N_SEGS ≤ k)), hediff]
      have h1000R : ((2 * massNum k * D_GRID : ℕ) : ℝ) ≤ ((1000 * MASS_DEN * (knotInt (k + 1) - knotInt (k - 1)) : ℕ) : ℝ) := by
        exact_mod_cast h1000
      have heq : 2 * (massNum k : ℝ) / ((MASS_DEN : ℝ) * (((knotInt (k + 1) - knotInt (k - 1) : ℕ) : ℝ) / (D_GRID : ℝ))) =
          ((2 * massNum k * D_GRID : ℕ) : ℝ) / ((MASS_DEN * (knotInt (k + 1) - knotInt (k - 1)) : ℕ) : ℝ) := by
        push_cast
        field_simp [D_GRID_pos.ne', MASS_DEN_pos.ne', (show ((knotInt (k + 1) - knotInt (k - 1) : ℕ) : ℝ) ≠ 0 by exact_mod_cast (by omega : knotInt (k + 1) - knotInt (k - 1) ≠ 0))]
      rw [heq, div_le_iff₀ hdenPos]; push_cast at h1000R ⊢; linarith

theorem checkSlopes_props (k : ℕ) (hk : k < N_SEGS) :
    InIv (Trace86.slope eCert GCert k) (getSlope k) := by
  have h := checkSlopesFastRange_extract N_SEGS 0 checkSlopesFast_ok k (Nat.zero_le _) (by omega)
  unfold checkSlopesFastStep at h
  unfold Trace86.slope GCert
  have hc : C_2DDS = 2 * D_GRID * D_GRID * S := by decide
  by_cases h0 : k = 0
  · subst h0
    have hbeq0 : Nat.beq 0 0 = true := rfl
    rw [hbeq0] at h; dsimp only at h
    simp only [Bool.and_eq_true, intLeDC_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hdk, hdR⟩, hlo⟩, hhi⟩ := h
    have hdk' : 1 ≤ knotInt 1 - knotInt 0 := Nat.ble_eq.mp hdk
    have hdR' : 1 ≤ knotInt 2 - knotInt 0 := Nat.ble_eq.mp hdR
    have hN2 : ¬(N_SEGS ≤ 1) := by unfold N_SEGS; decide
    simp only [true_or, ↓reduceIte, Nat.zero_add, Nat.one_ne_zero, hN2, or_self, sub_zero, Nat.sub_self]
    have h1lt : knotInt 0 < knotInt 1 := by omega
    have h2lt : knotInt 0 < knotInt 2 := by omega
    have he1 : eCert 1 - eCert 0 = ((knotInt 1 - knotInt 0 : ℕ) : ℝ) / D_GRID := by
      unfold eCert; rw [← sub_div, Nat.cast_sub h1lt.le]
    have he2 : eCert 2 - eCert 0 = ((knotInt 2 - knotInt 0 : ℕ) : ℝ) / D_GRID := by
      unfold eCert; rw [← sub_div, Nat.cast_sub h2lt.le]
    have hdenPos : (0 : ℝ) < ((MASS_DEN * (knotInt 1 - knotInt 0) * (knotInt 2 - knotInt 0) : ℕ) : ℝ) := by
      have : 0 < MASS_DEN * (knotInt 1 - knotInt 0) * (knotInt 2 - knotInt 0) :=
        Nat.mul_pos (Nat.mul_pos (by unfold MASS_DEN; decide) hdk') hdR'
      exact_mod_cast this
    have hnum : C_2DDS * massNum 1 = 2 * massNum 1 * D_GRID * D_GRID * S := by rw [hc]; ac_rfl
    have hlo' : (getSlope 0).1 * ((MASS_DEN * (knotInt 1 - knotInt 0) * (knotInt 2 - knotInt 0) : ℕ) : Int) ≤
        ((2 * massNum 1 * D_GRID * D_GRID * S : ℕ) : Int) := by
      change (getSlope 0).1 * ((MASS_DEN * (knotInt 1 - knotInt 0) * (knotInt 2 - knotInt 0) : ℕ) : Int) ≤ ((C_2DDS * massNum 1 : ℕ) : Int) at hlo
      rwa [hnum] at hlo
    have hhi' : ((2 * massNum 1 * D_GRID * D_GRID * S : ℕ) : Int) ≤
        (getSlope 0).2 * ((MASS_DEN * (knotInt 1 - knotInt 0) * (knotInt 2 - knotInt 0) : ℕ) : Int) := by
      change ((C_2DDS * massNum 1 : ℕ) : Int) ≤ (getSlope 0).2 * ((MASS_DEN * (knotInt 1 - knotInt 0) * (knotInt 2 - knotInt 0) : ℕ) : Int) at hhi
      rwa [hnum] at hhi
    have hval : (S : ℝ) * (2 * (massNum 1 : ℝ) / ((MASS_DEN : ℝ) * (eCert 2 - eCert 0)) / (eCert 1 - eCert 0)) =
        ((2 * massNum 1 * D_GRID * D_GRID * S : ℕ) : ℝ) /
          ((MASS_DEN * (knotInt 1 - knotInt 0) * (knotInt 2 - knotInt 0) : ℕ) : ℝ) := by
      rw [he1, he2]; push_cast
      field_simp [D_GRID_pos.ne', MASS_DEN_pos.ne',
        (show ((knotInt 1 - knotInt 0 : ℕ) : ℝ) ≠ 0 by exact_mod_cast (by omega : knotInt 1 - knotInt 0 ≠ 0)),
        (show ((knotInt 2 - knotInt 0 : ℕ) : ℝ) ≠ 0 by exact_mod_cast (by omega : knotInt 2 - knotInt 0 ≠ 0))]
    unfold InIv; rw [hval]
    exact ⟨(le_div_iff₀ hdenPos).mpr (by exact_mod_cast hlo'), (div_le_iff₀ hdenPos).mpr (by exact_mod_cast hhi')⟩
  · have hb0 : Nat.beq k 0 = false := nat_beq_false_of_ne h0
    rw [hb0] at h; dsimp only at h
    by_cases hlast : k + 1 = N_SEGS
    · have hbl : Nat.beq (Nat.add k 1) N_SEGS = true := nat_beq_true_of_eq hlast
      rw [hbl] at h; dsimp only at h
      simp only [Bool.and_eq_true, intLeDC_eq, decide_eq_true_eq] at h
      obtain ⟨⟨⟨hdk, hdL⟩, hlo⟩, hhi⟩ := h
      have hdk' : 1 ≤ knotInt (k + 1) - knotInt k := Nat.ble_eq.mp hdk
      have hdL' : 1 ≤ knotInt (k + 1) - knotInt (k - 1) := Nat.ble_eq.mp hdL
      have hnot : ¬(k = 0 ∨ N_SEGS ≤ k) := by omega
      simp only [show k + 1 = 0 ∨ N_SEGS ≤ k + 1 from Or.inr (by omega), ↓reduceIte, hnot, zero_sub]
      have h1lt : knotInt k < knotInt (k + 1) := by omega
      have h2lt : knotInt (k - 1) < knotInt (k + 1) := by omega
      have he1 : eCert (k + 1) - eCert k = ((knotInt (k + 1) - knotInt k : ℕ) : ℝ) / D_GRID := by
        unfold eCert; rw [← sub_div, Nat.cast_sub h1lt.le]
      have he2 : eCert (k + 1) - eCert (k - 1) = ((knotInt (k + 1) - knotInt (k - 1) : ℕ) : ℝ) / D_GRID := by
        unfold eCert; rw [← sub_div, Nat.cast_sub h2lt.le]
      have hdenPos : (0 : ℝ) < ((MASS_DEN * (knotInt (k + 1) - knotInt k) * (knotInt (k + 1) - knotInt (k - 1)) : ℕ) : ℝ) := by
        have : 0 < MASS_DEN * (knotInt (k + 1) - knotInt k) * (knotInt (k + 1) - knotInt (k - 1)) :=
          Nat.mul_pos (Nat.mul_pos (by unfold MASS_DEN; decide) hdk') hdL'
        exact_mod_cast this
      have hneg : ∀ n : ℕ, Int.negOfNat n = -(n : Int) := fun n => by cases n <;> rfl
      have hnum : Int.negOfNat (Nat.mul C_2DDS (getDataRec k).2.1) = -((2 * massNum k * D_GRID * D_GRID * S : ℕ) : Int) := by
        have hmul : Nat.mul C_2DDS (getDataRec k).2.1 = 2 * massNum k * D_GRID * D_GRID * S := by
          change C_2DDS * massNum k = _; rw [hc]; ac_rfl
        rw [hmul, hneg]
      have hlo' : (getSlope k).1 * ((MASS_DEN * (knotInt (k + 1) - knotInt k) * (knotInt (k + 1) - knotInt (k - 1)) : ℕ) : Int) ≤
          -((2 * massNum k * D_GRID * D_GRID * S : ℕ) : Int) := by rw [hnum] at hlo; exact hlo
      have hhi' : -((2 * massNum k * D_GRID * D_GRID * S : ℕ) : Int) ≤
          (getSlope k).2 * ((MASS_DEN * (knotInt (k + 1) - knotInt k) * (knotInt (k + 1) - knotInt (k - 1)) : ℕ) : Int) := by
        rw [hnum] at hhi; exact hhi
      have hval : (S : ℝ) * (-(2 * (massNum k : ℝ) / ((MASS_DEN : ℝ) * (eCert (k + 1) - eCert (k - 1)))) / (eCert (k + 1) - eCert k)) =
          (-((2 * massNum k * D_GRID * D_GRID * S : ℕ) : ℝ)) /
            ((MASS_DEN * (knotInt (k + 1) - knotInt k) * (knotInt (k + 1) - knotInt (k - 1)) : ℕ) : ℝ) := by
        rw [he1, he2]; push_cast
        field_simp [D_GRID_pos.ne', MASS_DEN_pos.ne',
          (show ((knotInt (k + 1) - knotInt k : ℕ) : ℝ) ≠ 0 by exact_mod_cast (by omega : knotInt (k + 1) - knotInt k ≠ 0)),
          (show ((knotInt (k + 1) - knotInt (k - 1) : ℕ) : ℝ) ≠ 0 by exact_mod_cast (by omega : knotInt (k + 1) - knotInt (k - 1) ≠ 0))]
      unfold InIv; rw [hval]
      exact ⟨(le_div_iff₀ hdenPos).mpr (by exact_mod_cast hlo'), (div_le_iff₀ hdenPos).mpr (by exact_mod_cast hhi')⟩
    · have hbl : Nat.beq (Nat.add k 1) N_SEGS = false := nat_beq_false_of_ne hlast
      rw [hbl] at h; dsimp only at h
      simp only [Bool.and_eq_true, intLeDC_eq, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨hdk, hdL⟩, hdR⟩, hlo⟩, hhi⟩ := h
      have hdk' : 1 ≤ knotInt (k + 1) - knotInt k := Nat.ble_eq.mp hdk
      have hdL' : 1 ≤ knotInt (k + 1) - knotInt (k - 1) := Nat.ble_eq.mp hdL
      have hdR' : 1 ≤ knotInt (k + 2) - knotInt k := Nat.ble_eq.mp hdR
      have hnot1 : ¬(k = 0 ∨ N_SEGS ≤ k) := by omega
      have hnot2 : ¬(k + 1 = 0 ∨ N_SEGS ≤ k + 1) := by omega
      simp only [hnot1, hnot2, ↓reduceIte, Nat.add_sub_cancel]
      set dk := knotInt (k + 1) - knotInt k
      set dL := knotInt (k + 1) - knotInt (k - 1)
      set dR := knotInt (k + 2) - knotInt k
      have he1 : eCert (k + 1) - eCert k = (dk : ℝ) / D_GRID := by
        unfold eCert; rw [← sub_div, Nat.cast_sub (by omega : knotInt k ≤ knotInt (k + 1))]
      have heL : eCert (k + 1) - eCert (k - 1) = (dL : ℝ) / D_GRID := by
        unfold eCert; rw [← sub_div, Nat.cast_sub (by omega : knotInt (k - 1) ≤ knotInt (k + 1))]
      have heR : eCert (k + 2) - eCert k = (dR : ℝ) / D_GRID := by
        unfold eCert; rw [← sub_div, Nat.cast_sub (by omega : knotInt k ≤ knotInt (k + 2))]
      have hdenPos : (0 : ℝ) < ((MASS_DEN * dk * dL * dR : ℕ) : ℝ) := by
        have : 0 < MASS_DEN * dk * dL * dR :=
          Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by unfold MASS_DEN; decide) hdk') hdL') hdR'
        exact_mod_cast this
      have hcI : Int.ofNat C_2DDS = ((2 * D_GRID * D_GRID * S : ℕ) : Int) := by
        change ((C_2DDS : ℕ) : Int) = _; rw [hc]
      have hlo' : (getSlope k).1 * ((MASS_DEN * dk * dL * dR : ℕ) : Int) ≤
          ((2 * D_GRID * D_GRID * S : ℕ) : Int) * (((massNum (k + 1) * dL : ℕ) : Int) - ((massNum k * dR : ℕ) : Int)) := by
        rw [hcI] at hlo; exact hlo
      have hhi' : ((2 * D_GRID * D_GRID * S : ℕ) : Int) * (((massNum (k + 1) * dL : ℕ) : Int) - ((massNum k * dR : ℕ) : Int)) ≤
          (getSlope k).2 * ((MASS_DEN * dk * dL * dR : ℕ) : Int) := by
        rw [hcI] at hhi; exact hhi
      have hval : (S : ℝ) * ((2 * (massNum (k + 1) : ℝ) / ((MASS_DEN : ℝ) * (eCert (k + 2) - eCert k)) -
          2 * (massNum k : ℝ) / ((MASS_DEN : ℝ) * (eCert (k + 1) - eCert (k - 1)))) / (eCert (k + 1) - eCert k)) =
          (((2 * D_GRID * D_GRID * S : ℕ) : ℝ) * (((massNum (k + 1) * dL : ℕ) : ℝ) - ((massNum k * dR : ℕ) : ℝ))) /
            ((MASS_DEN * dk * dL * dR : ℕ) : ℝ) := by
        rw [he1, heL, heR]; push_cast
        field_simp [D_GRID_pos.ne', MASS_DEN_pos.ne',
          (show (dk : ℝ) ≠ 0 by exact_mod_cast (by omega : dk ≠ 0)),
          (show (dL : ℝ) ≠ 0 by exact_mod_cast (by omega : dL ≠ 0)),
          (show (dR : ℝ) ≠ 0 by exact_mod_cast (by omega : dR ≠ 0))]
      unfold InIv; rw [hval]
      have hloR : ((getSlope k).1 : ℝ) * ((MASS_DEN * dk * dL * dR : ℕ) : ℝ) ≤
          (((2 * D_GRID * D_GRID * S : ℕ) : ℝ) * (((massNum (k + 1) * dL : ℕ) : ℝ) - ((massNum k * dR : ℕ) : ℝ))) := by
        have h' : (((getSlope k).1 * ((MASS_DEN * dk * dL * dR : ℕ) : Int) : Int) : ℝ) ≤
            ((((2 * D_GRID * D_GRID * S : ℕ) : Int) * (((massNum (k + 1) * dL : ℕ) : Int) - ((massNum k * dR : ℕ) : Int)) : Int) : ℝ) := by
          exact_mod_cast hlo'
        push_cast at h' ⊢; exact h'
      have hhiR : (((2 * D_GRID * D_GRID * S : ℕ) : ℝ) * (((massNum (k + 1) * dL : ℕ) : ℝ) - ((massNum k * dR : ℕ) : ℝ))) ≤
          ((getSlope k).2 : ℝ) * ((MASS_DEN * dk * dL * dR : ℕ) : ℝ) := by
        have h' : ((((2 * D_GRID * D_GRID * S : ℕ) : Int) * (((massNum (k + 1) * dL : ℕ) : Int) - ((massNum k * dR : ℕ) : Int)) : Int) : ℝ) ≤
            (((getSlope k).2 * ((MASS_DEN * dk * dL * dR : ℕ) : Int) : Int) : ℝ) := by
          exact_mod_cast hhi'
        push_cast at h' ⊢; exact h'
      exact ⟨(le_div_iff₀ hdenPos).mpr hloR, (div_le_iff₀ hdenPos).mpr hhiR⟩

theorem certDataValid : DataValid N_SEGS eCert GCert getKnot getHeight getSlope := by
  have he_lt : ∀ k < N_SEGS, eCert k < eCert (k + 1) := fun k hk => by
    unfold eCert
    exact div_lt_div_of_pos_right (by exact_mod_cast (checkKnots_props k hk.le).1 hk) D_GRID_pos
  refine ⟨he_lt, ?_, by simp [GCert], by simp [GCert], fun k _ => eCert_eq_getKnot k, ?_, ?_, ?_⟩
  · intro k hk
    unfold GCert; split_ifs with h
    · exact le_rfl
    · push Not at h
      have h1 := he_lt (k - 1) (by omega)
      have h2 := he_lt k (by omega)
      have hdiff : 0 < eCert (k + 1) - eCert (k - 1) := by
        rw [show k - 1 + 1 = k by omega] at h1; linarith
      exact div_nonneg (by positivity) (mul_nonneg MASS_DEN_pos.le hdiff.le)
  · intro k hk
    have hle := (checkKnots_props k hk).2.2.1
    unfold getKnot
    change (0 : Int) ≤ ((getDataRec k).1 : Int) * SHIFT_D_MUL ∧ ((getDataRec k).1 : Int) * SHIFT_D_MUL ≤ 8 * SI
    have hk_eq : (getDataRec k).1 = knotInt k := rfl
    rw [hk_eq]
    refine ⟨by unfold SHIFT_D_MUL; positivity, ?_⟩
    have hmul : (8 * D_GRID : Int) * SHIFT_D_MUL = 8 * SI := by decide +kernel
    have hleI : ((knotInt k : Nat) : Int) ≤ (8 * D_GRID : Int) := by exact_mod_cast hle
    have hsh : (0 : Int) ≤ SHIFT_D_MUL := by decide +kernel
    nlinarith
  · intro k hk; exact (checkKnots_props k hk).2.2.2.1
  · intro k hk; exact checkSlopes_props k hk

private theorem sumMassFast_eq : ∀ n k acc, sumMassFast n k acc = acc + ∑ i ∈ Finset.Ico k (k + n), massNum i
  | 0, k, acc => by simp [sumMassFast]
  | n + 1, k, acc => by
    unfold sumMassFast
    change sumMassFast n (k + 1) (acc + massNum k) = _
    rw [sumMassFast_eq n (k + 1) (acc + massNum k),
      Finset.sum_eq_sum_Ico_succ_bot (by omega : k < k + (n + 1)),
      show k + 1 + n = k + (n + 1) by omega]
    omega

private theorem sumTraceFast_eq : ∀ n k acc,
    sumTraceFast n k acc = acc + ∑ i ∈ Finset.Ico k (k + n), massNum i * (knotInt (i - 1) + knotInt i + knotInt (i + 1))
  | 0, k, acc => by simp [sumTraceFast]
  | n + 1, k, acc => by
    unfold sumTraceFast
    change sumTraceFast n (k + 1) (acc + massNum k * (knotInt (k - 1) + (knotInt k + knotInt (k + 1)))) = _
    rw [sumTraceFast_eq n (k + 1) _,
      Finset.sum_eq_sum_Ico_succ_bot (by omega : k < k + (n + 1)),
      show k + 1 + n = k + (n + 1) by omega]
    ring

theorem cert_total_mass : ∫ y : ℝ, pwLin N_SEGS eCert GCert y = 1 := by
  have he := certDataValid.1
  rw [integral_pwLin he]
  have hsplit : ∑ k ∈ Finset.range N_SEGS, (eCert (k + 1) - eCert k) * (GCert k + GCert (k + 1)) / 2 =
      (∑ k ∈ Finset.range N_SEGS, (eCert (k + 1) - eCert k) * GCert k / 2) +
      (∑ k ∈ Finset.range N_SEGS, (eCert (k + 1) - eCert k) * GCert (k + 1) / 2) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hsplit]
  have h1 : ∑ k ∈ Finset.range N_SEGS, (eCert (k + 1) - eCert k) * GCert k / 2 =
      ∑ k ∈ Finset.Ico 1 N_SEGS, (eCert (k + 1) - eCert k) * GCert k / 2 := by
    rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (by unfold N_SEGS; decide : 0 < N_SEGS)]
    simp [GCert]
  have h2 : ∑ k ∈ Finset.range N_SEGS, (eCert (k + 1) - eCert k) * GCert (k + 1) / 2 =
      ∑ k ∈ Finset.Ico 1 N_SEGS, (eCert k - eCert (k - 1)) * GCert k / 2 := by
    have hNpos : 1 ≤ N_SEGS := by unfold N_SEGS; decide
    rw [← Nat.sub_add_cancel hNpos, Finset.sum_range_succ, Nat.sub_add_cancel hNpos]
    have hGN : GCert N_SEGS = 0 := by simp [GCert]
    rw [hGN, mul_zero, zero_div, add_zero]
    have hshift := Finset.sum_Ico_add (fun k => (eCert k - eCert (k - 1)) * GCert k / 2) 0 (N_SEGS - 1) 1
    rw [Nat.zero_add, Nat.sub_add_cancel hNpos] at hshift
    rw [← Nat.Ico_zero_eq_range, ← hshift]
    exact Finset.sum_congr rfl fun k _ => by rw [Nat.add_comm 1 k, Nat.add_sub_cancel]
  rw [h1, h2, ← Finset.sum_add_distrib]
  have hterm : ∀ k ∈ Finset.Ico 1 N_SEGS,
      (eCert (k + 1) - eCert k) * GCert k / 2 + (eCert k - eCert (k - 1)) * GCert k / 2 =
        (massNum k : ℝ) / (MASS_DEN : ℝ) := by
    intro k hk
    have hk' := Finset.mem_Ico.mp hk
    have hnot : ¬(k = 0 ∨ N_SEGS ≤ k) := by omega
    unfold GCert; rw [ite_eq_right hnot]
    have hlt1 := he (k - 1) (by omega)
    have hlt2 := he k (by omega)
    have hdiff : eCert (k + 1) - eCert (k - 1) ≠ 0 := by
      rw [show k - 1 + 1 = k by omega] at hlt1; linarith
    have hcomb : (eCert (k + 1) - eCert k) * (2 * (massNum k : ℝ) / ((MASS_DEN : ℝ) * (eCert (k + 1) - eCert (k - 1)))) / 2 +
        (eCert k - eCert (k - 1)) * (2 * (massNum k : ℝ) / ((MASS_DEN : ℝ) * (eCert (k + 1) - eCert (k - 1)))) / 2 =
        (eCert (k + 1) - eCert (k - 1)) * (massNum k : ℝ) / ((MASS_DEN : ℝ) * (eCert (k + 1) - eCert (k - 1))) := by ring
    rw [hcomb]; field_simp [hdiff, MASS_DEN_pos.ne']
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
  have hms := sumMassFast_eq N_INT 1 0
  rw [sumMassFast_ok, Nat.zero_add, show 1 + N_INT = N_SEGS by unfold N_INT N_SEGS; decide] at hms
  rw [← Nat.cast_sum, ← hms, div_self MASS_DEN_pos.ne']

theorem aCert_pos : 0 < aCert := by
  unfold aCert eCert
  have h1 : 1 ≤ knotInt 0 := (checkKnots_props 0 (Nat.zero_le _)).2.1
  exact div_pos (by exact_mod_cast h1) D_GRID_pos

theorem bCert_le_8 : bCert ≤ 8 := by
  unfold bCert eCert
  have h8 : knotInt N_SEGS ≤ 8 * D_GRID := (checkKnots_props N_SEGS le_rfl).2.2.1
  have h8R : (knotInt N_SEGS : ℝ) ≤ 8 * (D_GRID : ℝ) := by exact_mod_cast h8
  exact (div_le_iff₀ D_GRID_pos).mpr h8R

theorem span_gt_four : 4 < bCert - aCert := by
  have hlt : 4 * D_GRID < knotInt N_SEGS - knotInt 0 := Nat.blt_eq.mp span_gt_four_nat
  have h0N : knotInt 0 ≤ knotInt N_SEGS := by omega
  have hR : 4 * (D_GRID : ℝ) < ((knotInt N_SEGS - knotInt 0 : ℕ) : ℝ) := by exact_mod_cast hlt
  rw [Nat.cast_sub h0N] at hR
  unfold aCert bCert eCert
  rw [← sub_div, lt_div_iff₀ D_GRID_pos]; exact hR

theorem endpoints_exact : knotInt 0 = 245760 ∧ knotInt N_SEGS = 96468992 := by
  have h := endpoints_exact_nat
  simp only [Bool.and_eq_true] at h
  exact ⟨Nat.eq_of_beq_eq_true h.1, Nat.eq_of_beq_eq_true h.2⟩

theorem pwLin_cert_le_1000 (y : ℝ) : pwLin N_SEGS eCert GCert y ≤ 1000 :=
  pwLin_le certDataValid.1 certDataValid.2.1 (fun k hk => (checkKnots_props k hk).2.2.2.2) y

theorem pwLin_cert_nonneg (y : ℝ) : 0 ≤ pwLin N_SEGS eCert GCert y :=
  pwLin_nonneg certDataValid.2.1 y

theorem pwLin_cert_supp (y : ℝ) (hy : y ∉ Set.Icc aCert bCert) : pwLin N_SEGS eCert GCert y = 0 := by
  apply pwLin_eq_zero_of_notMem certDataValid.1
  simp only [Set.mem_Icc, not_and_or, not_le] at hy
  rcases hy with h | h
  · exact Or.inl h
  · exact Or.inr h.le

theorem pwLin_cert_supp_08 (y : ℝ) (hy : y ∉ Set.Icc (0 : ℝ) 8) : pwLin N_SEGS eCert GCert y = 0 :=
  pwLin_cert_supp y fun h => hy ⟨aCert_pos.le.trans h.1, h.2.trans bCert_le_8⟩

noncomputable def bdCert : BoundedDensityProb aCert bCert where
  hab := by linarith [span_gt_four]
  M := 1000
  hM_pos := by norm_num
  ρ := pwLin N_SEGS eCert GCert
  hρ_meas := measurable_pwLin N_SEGS eCert GCert
  hρ_nonneg := pwLin_cert_nonneg
  hρ_le := pwLin_cert_le_1000
  hρ_supp := pwLin_cert_supp
  hmass := cert_total_mass

theorem bdCert_integral_eq (f : ℝ → ℝ) :
    ∫ y, f y ∂bdCert.meas = ∫ y, f y * pwLin N_SEGS eCert GCert y := by
  rw [bdCert.integral_eq]
  dsimp only [bdCert]
  exact integral_congr_ae (ae_of_all _ fun y => mul_comm _ _)

private lemma integral_mul_pwPiece (e G : ℕ → ℝ) (k : ℕ) (hk : e k < e (k + 1)) :
    ∫ x : ℝ, x * pwPiece e G k x =
      (e (k + 1) - e k) * (G k * (2 * e k + e (k + 1)) + G (k + 1) * (e k + 2 * e (k + 1))) / 6 := by
  have hne : e (k + 1) - e k ≠ 0 := sub_ne_zero.mpr hk.ne'
  have hind : (fun x : ℝ => x * pwPiece e G k x) = Set.indicator (Set.Ico (e k) (e (k + 1))) (fun x => x * pwAff e G k x) := by
    funext x; rw [pwPiece_eq_indicator]; by_cases hx : x ∈ Set.Ico (e k) (e (k + 1))
    · simp only [Set.indicator_of_mem hx]
    · simp only [Set.indicator_of_notMem hx, mul_zero]
  rw [hind, integral_indicator measurableSet_Ico, integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hk.le]
  have hrew : ∀ x : ℝ, x * pwAff e G k x =
      ((G k * e (k + 1) - G (k + 1) * e k) / (e (k + 1) - e k)) * x +
      ((G (k + 1) - G k) / (e (k + 1) - e k)) * x ^ 2 := fun x => by
    unfold pwAff; field_simp; ring
  simp_rw [hrew]
  have hi1 : IntervalIntegrable (fun x : ℝ => ((G k * e (k + 1) - G (k + 1) * e k) / (e (k + 1) - e k)) * x)
      volume (e k) (e (k + 1)) := (by fun_prop : Continuous fun x : ℝ => _).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun x : ℝ => ((G (k + 1) - G k) / (e (k + 1) - e k)) * x ^ 2)
      volume (e k) (e (k + 1)) := (by fun_prop : Continuous fun x : ℝ => _).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_id, integral_pow]
  field_simp; ring

theorem cert_mean_lt_upperBound : ∫ x, x ∂bdCert.meas < upperBoundCert := by
  rw [bdCert_integral_eq]
  have he := certDataValid.1
  have hfun : (fun x : ℝ => x * pwLin N_SEGS eCert GCert x) =
      fun x => ∑ k ∈ Finset.range N_SEGS, x * pwPiece eCert GCert k x := by
    funext x; rw [pwLin_eq_sum_pwPiece, Finset.mul_sum]
  have hint : ∀ k ∈ Finset.range N_SEGS, Integrable (fun x : ℝ => x * pwPiece eCert GCert k x) := fun k _ => by
    have hind : (fun x : ℝ => x * pwPiece eCert GCert k x) =
        Set.indicator (Set.Ico (eCert k) (eCert (k + 1))) (fun x => x * pwAff eCert GCert k x) := by
      funext x; rw [pwPiece_eq_indicator]; by_cases hx : x ∈ Set.Ico (eCert k) (eCert (k + 1))
      · simp only [Set.indicator_of_mem hx]
      · simp only [Set.indicator_of_notMem hx, mul_zero]
    rw [hind]
    exact (integrable_indicator_iff measurableSet_Ico).mpr
      ((continuous_id.mul (continuous_pwAff eCert GCert k)).integrableOn_Icc.mono_set Ico_subset_Icc_self)
  rw [hfun, integral_finsetSum _ hint]
  have hpieces : ∑ k ∈ Finset.range N_SEGS, ∫ x : ℝ, x * pwPiece eCert GCert k x =
      ∑ k ∈ Finset.range N_SEGS,
        (eCert (k + 1) - eCert k) * (GCert k * (2 * eCert k + eCert (k + 1)) + GCert (k + 1) * (eCert k + 2 * eCert (k + 1))) / 6 :=
    Finset.sum_congr rfl fun k hk => integral_mul_pwPiece eCert GCert k (he k (Finset.mem_range.mp hk))
  rw [hpieces]
  have hsplit : ∑ k ∈ Finset.range N_SEGS,
        (eCert (k + 1) - eCert k) * (GCert k * (2 * eCert k + eCert (k + 1)) + GCert (k + 1) * (eCert k + 2 * eCert (k + 1))) / 6 =
      (∑ k ∈ Finset.range N_SEGS, (eCert (k + 1) - eCert k) * (2 * eCert k + eCert (k + 1)) * GCert k / 6) +
      (∑ k ∈ Finset.range N_SEGS, (eCert (k + 1) - eCert k) * (eCert k + 2 * eCert (k + 1)) * GCert (k + 1) / 6) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hsplit]
  have h1 : ∑ k ∈ Finset.range N_SEGS, (eCert (k + 1) - eCert k) * (2 * eCert k + eCert (k + 1)) * GCert k / 6 =
      ∑ k ∈ Finset.Ico 1 N_SEGS, (eCert (k + 1) - eCert k) * (2 * eCert k + eCert (k + 1)) * GCert k / 6 := by
    rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (by unfold N_SEGS; decide : 0 < N_SEGS)]
    simp [GCert]
  have h2 : ∑ k ∈ Finset.range N_SEGS, (eCert (k + 1) - eCert k) * (eCert k + 2 * eCert (k + 1)) * GCert (k + 1) / 6 =
      ∑ k ∈ Finset.Ico 1 N_SEGS, (eCert k - eCert (k - 1)) * (eCert (k - 1) + 2 * eCert k) * GCert k / 6 := by
    have hNpos : 1 ≤ N_SEGS := by unfold N_SEGS; decide
    rw [← Nat.sub_add_cancel hNpos, Finset.sum_range_succ, Nat.sub_add_cancel hNpos]
    have hGN : GCert N_SEGS = 0 := by simp [GCert]
    rw [hGN, mul_zero, zero_div, add_zero]
    have hshift := Finset.sum_Ico_add (fun k => (eCert k - eCert (k - 1)) * (eCert (k - 1) + 2 * eCert k) * GCert k / 6) 0 (N_SEGS - 1) 1
    rw [Nat.zero_add, Nat.sub_add_cancel hNpos] at hshift
    rw [← Nat.Ico_zero_eq_range, ← hshift]
    exact Finset.sum_congr rfl fun k _ => by rw [Nat.add_comm 1 k, Nat.add_sub_cancel]
  rw [h1, h2, ← Finset.sum_add_distrib]
  have hterm : ∀ k ∈ Finset.Ico 1 N_SEGS,
      (eCert (k + 1) - eCert k) * (2 * eCert k + eCert (k + 1)) * GCert k / 6 +
      (eCert k - eCert (k - 1)) * (eCert (k - 1) + 2 * eCert k) * GCert k / 6 =
      ((massNum k * (knotInt (k - 1) + knotInt k + knotInt (k + 1)) : ℕ) : ℝ) / (3 * (D_GRID : ℝ) * (MASS_DEN : ℝ)) := by
    intro k hk
    have hk' := Finset.mem_Ico.mp hk
    have hnot : ¬(k = 0 ∨ N_SEGS ≤ k) := by omega
    unfold GCert; rw [ite_eq_right hnot]
    have hlt1 := he (k - 1) (by omega)
    have hlt2 := he k (by omega)
    have hdiff : eCert (k + 1) - eCert (k - 1) ≠ 0 := by
      rw [show k - 1 + 1 = k by omega] at hlt1; linarith
    have halg : (eCert (k + 1) - eCert k) * (2 * eCert k + eCert (k + 1)) *
          (2 * (massNum k : ℝ) / ((MASS_DEN : ℝ) * (eCert (k + 1) - eCert (k - 1)))) / 6 +
        (eCert k - eCert (k - 1)) * (eCert (k - 1) + 2 * eCert k) *
          (2 * (massNum k : ℝ) / ((MASS_DEN : ℝ) * (eCert (k + 1) - eCert (k - 1)))) / 6 =
        (massNum k : ℝ) * (eCert (k - 1) + eCert k + eCert (k + 1)) / (3 * (MASS_DEN : ℝ)) := by
      field_simp [hdiff, MASS_DEN_pos.ne']; ring
    rw [halg]; unfold eCert; push_cast; field_simp [D_GRID_pos.ne', MASS_DEN_pos.ne']
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, ← Nat.cast_sum]
  have hts := sumTraceFast_eq N_INT 1 0
  rw [sumTraceFast_ok, Nat.zero_add, show 1 + N_INT = N_SEGS by unfold N_INT N_SEGS; decide] at hts
  rw [← hts]
  have hlt : TOTAL_TRACE_INT * UPPER_BOUND_DEN < UPPER_BOUND_NUM * (3 * (D_GRID * MASS_DEN)) :=
    Nat.blt_eq.mp trace_lt_upper_bound_nat
  have hltR : (TOTAL_TRACE_INT : ℝ) * (UPPER_BOUND_DEN : ℝ) <
      (UPPER_BOUND_NUM : ℝ) * (3 * (D_GRID : ℝ) * (MASS_DEN : ℝ)) := by
    have : ((TOTAL_TRACE_INT * UPPER_BOUND_DEN : ℕ) : ℝ) <
        ((UPPER_BOUND_NUM * (3 * (D_GRID * MASS_DEN)) : ℕ) : ℝ) := by exact_mod_cast hlt
    push_cast at this; linarith
  unfold upperBoundCert
  have hden3 : (0 : ℝ) < 3 * (D_GRID : ℝ) * (MASS_DEN : ℝ) := mul_pos (mul_pos (by norm_num) D_GRID_pos) MASS_DEN_pos
  rw [div_lt_div_iff₀ hden3 UPPER_BOUND_DEN_pos]
  exact hltR

end Trace86.Cert

module

public import Trace86.FmmEnergySound3
public import Trace86.Cert.DataCheckCore

@[expose] public section

open Real AuxCore Trace86 Trace86.Fmm

namespace Trace86.Cert

noncomputable def eCert (k : ℕ) : ℝ :=
  (knotInt k : ℝ) / (D_GRID : ℝ)

noncomputable def GCert (k : ℕ) : ℝ :=
  if k = 0 ∨ N_SEGS ≤ k then 0
  else 2 * (massNum k : ℝ) / ((MASS_DEN : ℝ) * (eCert (k + 1) - eCert (k - 1)))

noncomputable def sCert : ℝ := (S_NUM : ℝ) / (MASS_DEN : ℝ)
noncomputable def targetCert : ℝ := (TARGET_NUM : ℝ) / (TARGET_DEN : ℝ)
noncomputable def eLoCert : ℝ := (E_LO_NUM : ℝ) / (E_LO_DEN : ℝ)

theorem D_GRID_pos : (0 : ℝ) < (D_GRID : ℝ) := by unfold D_GRID; positivity
theorem MASS_DEN_pos : (0 : ℝ) < (MASS_DEN : ℝ) := by unfold MASS_DEN; positivity
theorem sCert_pos : 0 < sCert := by unfold sCert S_NUM MASS_DEN; positivity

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

def checkKnotsAndHeights : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, k =>
    let okOrd := if k < N_SEGS then decide (knotInt k < knotInt (k + 1)) else true
    let okBnd := decide (0 ≤ knotInt k) && decide (knotInt k ≤ 8 * D_GRID)
    let h := getHeight k
    let okH :=
      if k == 0 || N_SEGS ≤ k then
        decide (h.1 ≤ 0) && decide (0 ≤ h.2)
      else
        let d2 := knotInt (k + 1) - knotInt (k - 1)
        let den : Int := (MASS_DEN * d2 : Nat)
        let num : Int := (2 * massNum k * D_GRID * S : Nat)
        decide (0 < d2) && decide (h.1 * den ≤ num) && decide (num ≤ h.2 * den) &&
          decide (2 * massNum k * D_GRID ≤ 1000 * MASS_DEN * d2)
    okOrd && okBnd && okH && checkKnotsAndHeights n (k + 1)

def checkSlopes : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, k =>
    let sl := getSlope k
    let dk := knotInt (k + 1) - knotInt k
    let okS :=
      if k == 0 then
        let dR := knotInt 2 - knotInt 0
        let den : Int := (MASS_DEN * dk * dR : Nat)
        let num : Int := (2 * massNum 1 * D_GRID * D_GRID * S : Nat)
        decide (0 < dk) && decide (0 < dR) && decide (sl.1 * den ≤ num) && decide (num ≤ sl.2 * den)
      else if k + 1 == N_SEGS then
        let dL := knotInt (k + 1) - knotInt (k - 1)
        let den : Int := (MASS_DEN * dk * dL : Nat)
        let num : Int := -((2 * massNum k * D_GRID * D_GRID * S : Nat) : Int)
        decide (0 < dk) && decide (0 < dL) && decide (sl.1 * den ≤ num) && decide (num ≤ sl.2 * den)
      else
        let dL := knotInt (k + 1) - knotInt (k - 1)
        let dR := knotInt (k + 2) - knotInt k
        let den : Int := (MASS_DEN * dk * dL * dR : Nat)
        let diff : Int := ((massNum (k + 1) * dL : Nat) : Int) - ((massNum k * dR : Nat) : Int)
        let num : Int := (2 * D_GRID * D_GRID * S : Nat) * diff
        decide (0 < dk) && decide (0 < dL) && decide (0 < dR) &&
          decide (sl.1 * den ≤ num) && decide (num ≤ sl.2 * den)
    okS && checkSlopes n (k + 1)

def sumMassTree : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | _ + 1, 0, _ => 0
  | _ + 1, 1, k => massNum k
  | f + 1, n, k =>
    let h := n / 2
    sumMassTree f h k + sumMassTree f (n - h) (k + h)

def checkKnotsTree : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | _ + 1, 0, _ => true
  | _ + 1, 1, k => checkKnotsAndHeights 1 k
  | f + 1, n, k =>
    let h := n / 2
    checkKnotsTree f h k && checkKnotsTree f (n - h) (k + h)

def checkSlopesTree : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | _ + 1, 0, _ => true
  | _ + 1, 1, k => checkSlopes 1 k
  | f + 1, n, k =>
    let h := n / 2
    checkSlopesTree f h k && checkSlopesTree f (n - h) (k + h)

private theorem checkKnotsAndHeights_append : ∀ (n1 n2 k0 : ℕ),
    checkKnotsAndHeights n1 k0 = true → checkKnotsAndHeights n2 (k0 + n1) = true →
    checkKnotsAndHeights (n1 + n2) k0 = true := by
  intro n1; induction n1 with
  | zero => intro n2 k0 _ h2; simpa using h2
  | succ n1 ih =>
    intro n2 k0 h1 h2; rw [Nat.succ_add]; unfold checkKnotsAndHeights at h1 ⊢
    simp only [Bool.and_eq_true] at h1 ⊢
    exact ⟨h1.1, ih n2 (k0 + 1) h1.2 (by rw [show k0 + 1 + n1 = k0 + (n1 + 1) by omega]; exact h2)⟩

private theorem checkSlopes_append : ∀ (n1 n2 k0 : ℕ),
    checkSlopes n1 k0 = true → checkSlopes n2 (k0 + n1) = true →
    checkSlopes (n1 + n2) k0 = true := by
  intro n1; induction n1 with
  | zero => intro n2 k0 _ h2; simpa using h2
  | succ n1 ih =>
    intro n2 k0 h1 h2; rw [Nat.succ_add]; unfold checkSlopes at h1 ⊢
    simp only [Bool.and_eq_true] at h1 ⊢
    exact ⟨h1.1, ih n2 (k0 + 1) h1.2 (by rw [show k0 + 1 + n1 = k0 + (n1 + 1) by omega]; exact h2)⟩

private theorem checkKnotsTree_sound : ∀ f n k, checkKnotsTree f n k = true → checkKnotsAndHeights n k = true := by
  intro f
  induction f with
  | zero => intro n k h; simp [checkKnotsTree] at h
  | succ f ih =>
    intro n k h
    match n with
    | 0 => rfl
    | 1 => exact h
    | m + 2 =>
      unfold checkKnotsTree at h
      simp only [Bool.and_eq_true] at h
      have h1 := ih ((m + 2) / 2) k h.1
      have h2 := ih (m + 2 - (m + 2) / 2) (k + (m + 2) / 2) h.2
      have heq : (m + 2) / 2 + (m + 2 - (m + 2) / 2) = m + 2 := by omega
      rw [← heq]
      exact checkKnotsAndHeights_append _ _ k h1 h2

private theorem checkSlopesTree_sound : ∀ f n k, checkSlopesTree f n k = true → checkSlopes n k = true := by
  intro f
  induction f with
  | zero => intro n k h; simp [checkSlopesTree] at h
  | succ f ih =>
    intro n k h
    match n with
    | 0 => rfl
    | 1 => exact h
    | m + 2 =>
      unfold checkSlopesTree at h
      simp only [Bool.and_eq_true] at h
      have h1 := ih ((m + 2) / 2) k h.1
      have h2 := ih (m + 2 - (m + 2) / 2) (k + (m + 2) / 2) h.2
      have heq : (m + 2) / 2 + (m + 2 - (m + 2) / 2) = m + 2 := by omega
      rw [← heq]
      exact checkSlopes_append _ _ k h1 h2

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

private theorem checkKnotsFastStep_imp (k : ℕ) (h : checkKnotsFastStep k = true) :
    checkKnotsAndHeights 1 k = true := by
  unfold checkKnotsFastStep at h
  simp only [checkKnotsAndHeights, Bool.and_true, Bool.and_eq_true] at h ⊢
  obtain ⟨⟨hOrd, hBnd⟩, hH⟩ := h
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · by_cases hlt : k < N_SEGS
    · have hble : Nat.ble N_SEGS k = false := by
        cases hb : Nat.ble N_SEGS k with
        | false => rfl
        | true => have := Nat.ble_eq.mp hb; omega
      rw [hble] at hOrd; dsimp only at hOrd
      have h1 : knotInt k + 1 ≤ knotInt (k + 1) := Nat.ble_eq.mp hOrd
      simp only [hlt, ↓reduceIte, decide_eq_true_eq]; omega
    · simp only [hlt, ↓reduceIte]
  · simp
  · have h1 : knotInt k ≤ C_8D := Nat.ble_eq.mp hBnd
    have h8 : C_8D = 8 * D_GRID := by decide
    simp only [decide_eq_true_eq]; omega
  · have hh1 : (getHeight k).1 = (getDataRec k).2.2.1 := rfl
    have hh2 : (getHeight k).2 = Int.add (getDataRec k).2.2.1 (Int.ofNat (getDataRec k).2.2.2.1) := rfl
    by_cases hend : k = 0 ∨ N_SEGS ≤ k
    · have hb1 : (Nat.beq k 0 || Nat.ble N_SEGS k) = true := by
        rcases hend with rfl | hge
        · rfl
        · simp [Nat.ble_eq.mpr hge]
      have hb2 : (k == 0 || N_SEGS ≤ k) = true := by
        rcases hend with rfl | hge
        · simp
        · simp [hge]
      rw [hb1] at hH; dsimp only at hH
      simp only [hb2, ↓reduceIte, Bool.and_eq_true, intLeDC_eq] at hH ⊢
      rw [hh1, hh2]; exact hH
    · push Not at hend
      have hb1 : (Nat.beq k 0 || Nat.ble N_SEGS k) = false := by
        have h1 : Nat.beq k 0 = false := nat_beq_false_of_ne hend.1
        have h2 : Nat.ble N_SEGS k = false := by
          cases hb : Nat.ble N_SEGS k with | false => rfl | true => have := Nat.ble_eq.mp hb; omega
        simp [h1, h2]
      have hb2 : (k == 0 || N_SEGS ≤ k) = false := by
        simp [hend.1, show ¬(N_SEGS ≤ k) by omega]
      rw [hb1] at hH; dsimp only at hH
      simp only [hb2, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, intLeDC_eq, decide_eq_true_eq] at hH ⊢
      obtain ⟨⟨⟨hd2, hlo⟩, hhi⟩, h1000⟩ := hH
      have hd2' : 1 ≤ knotInt (k + 1) - knotInt (k - 1) := Nat.ble_eq.mp hd2
      have h1000' : C_2D * massNum k ≤ C_1000M * (knotInt (k + 1) - knotInt (k - 1)) := Nat.ble_eq.mp h1000
      have hc1 : C_2DS = 2 * D_GRID * S := by decide
      have hc2 : C_2D = 2 * D_GRID := by decide
      have hc3 : C_1000M = 1000 * MASS_DEN := by decide
      have hnum : (Int.ofNat (Nat.mul C_2DS (getDataRec k).2.1)) = ((2 * massNum k * D_GRID * S : Nat) : Int) := by
        change ((C_2DS * massNum k : Nat) : Int) = ((2 * massNum k * D_GRID * S : Nat) : Int)
        congr 1; rw [hc1]; ac_rfl
      rw [hnum] at hlo hhi
      refine ⟨⟨⟨by omega, ?_⟩, ?_⟩, ?_⟩
      · rw [hh1]; exact hlo
      · rw [hh2]; exact hhi
      · rw [hc2, hc3] at h1000'; nlinarith

private theorem checkKnotsFastRange_imp : ∀ n k0, checkKnotsFastRange n k0 = true → checkKnotsAndHeights n k0 = true
  | 0, _, _ => rfl
  | n + 1, k0, h => by
    unfold checkKnotsFastRange at h
    cases hs : checkKnotsFastStep k0 with
    | false => rw [hs] at h; cases h
    | true =>
      rw [hs] at h; dsimp only at h
      have h1 := checkKnotsFastStep_imp k0 hs
      have h2 := checkKnotsFastRange_imp n (k0 + 1) h
      have := checkKnotsAndHeights_append 1 n k0 h1 h2
      rwa [Nat.add_comm 1 n] at this

private theorem checkSlopesFastStep_imp (k : ℕ) (h : checkSlopesFastStep k = true) :
    checkSlopes 1 k = true := by
  unfold checkSlopesFastStep at h
  simp only [checkSlopes, Bool.and_true]
  have hsl1 : (getSlope k).1 = (getDataRec k).2.2.2.2.1 := rfl
  have hsl2 : (getSlope k).2 = Int.add (getDataRec k).2.2.2.2.1 (Int.ofNat (getDataRec k).2.2.2.2.2) := rfl
  have hc : C_2DDS = 2 * D_GRID * D_GRID * S := by decide
  by_cases h0 : k = 0
  · subst h0
    have hbeq0 : Nat.beq 0 0 = true := rfl
    rw [hbeq0] at h; dsimp only at h
    simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, intLeDC_eq, decide_eq_true_eq] at h ⊢
    obtain ⟨⟨⟨hdk, hdR⟩, hlo⟩, hhi⟩ := h
    have hdk' : 1 ≤ knotInt 1 - knotInt 0 := Nat.ble_eq.mp hdk
    have hdR' : 1 ≤ knotInt 2 - knotInt 0 := Nat.ble_eq.mp hdR
    have hnum : Int.ofNat (Nat.mul C_2DDS (getDataRec 1).2.1) = ((2 * massNum 1 * D_GRID * D_GRID * S : Nat) : Int) := by
      decide +kernel
    rw [hnum] at hlo hhi
    exact ⟨⟨⟨Nat.lt_of_succ_le hdk', Nat.lt_of_succ_le hdR'⟩, by rw [hsl1]; exact hlo⟩, by rw [hsl2]; exact hhi⟩
  · have hb0 : Nat.beq k 0 = false := nat_beq_false_of_ne h0
    have hbeq0 : (k == 0) = false := beq_false_of_ne h0
    rw [hb0] at h; dsimp only at h
    simp only [hbeq0, Bool.false_eq_true, ↓reduceIte]
    by_cases hlast : k + 1 = N_SEGS
    · have hbl : Nat.beq (Nat.add k 1) N_SEGS = true := nat_beq_true_of_eq hlast
      have hbl2 : (k + 1 == N_SEGS) = true := beq_iff_eq.mpr hlast
      rw [hbl] at h; dsimp only at h
      simp only [hbl2, ↓reduceIte, Bool.and_eq_true, intLeDC_eq, decide_eq_true_eq] at h ⊢
      obtain ⟨⟨⟨hdk, hdL⟩, hlo⟩, hhi⟩ := h
      have hdk' : 1 ≤ knotInt (k + 1) - knotInt k := Nat.ble_eq.mp hdk
      have hdL' : 1 ≤ knotInt (k + 1) - knotInt (k - 1) := Nat.ble_eq.mp hdL
      have hneg : ∀ n : ℕ, Int.negOfNat n = -(n : Int) := fun n => by cases n <;> rfl
      have hnum : Int.negOfNat (Nat.mul C_2DDS (getDataRec k).2.1) = -((2 * massNum k * D_GRID * D_GRID * S : Nat) : Int) := by
        have hmul : Nat.mul C_2DDS (getDataRec k).2.1 = 2 * massNum k * D_GRID * D_GRID * S := by
          change C_2DDS * massNum k = _; rw [hc]; ac_rfl
        rw [hmul, hneg]
      rw [hnum] at hlo hhi
      exact ⟨⟨⟨Nat.lt_of_succ_le hdk', Nat.lt_of_succ_le hdL'⟩, by rw [hsl1]; exact hlo⟩, by rw [hsl2]; exact hhi⟩
    · have hbl : Nat.beq (Nat.add k 1) N_SEGS = false := nat_beq_false_of_ne hlast
      have hbl2 : (k + 1 == N_SEGS) = false := beq_false_of_ne hlast
      rw [hbl] at h; dsimp only at h
      simp only [hbl2, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, intLeDC_eq, decide_eq_true_eq] at h ⊢
      obtain ⟨⟨⟨⟨hdk, hdL⟩, hdR⟩, hlo⟩, hhi⟩ := h
      have hdk' : 1 ≤ knotInt (k + 1) - knotInt k := Nat.ble_eq.mp hdk
      have hdL' : 1 ≤ knotInt (k + 1) - knotInt (k - 1) := Nat.ble_eq.mp hdL
      have hdR' : 1 ≤ knotInt (k + 2) - knotInt k := Nat.ble_eq.mp hdR
      have hcI : Int.ofNat C_2DDS = ((2 * D_GRID * D_GRID * S : Nat) : Int) := by
        change ((C_2DDS : Nat) : Int) = _; rw [hc]
      rw [hcI] at hlo hhi
      exact ⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by rw [hsl1]; exact hlo⟩, by rw [hsl2]; exact hhi⟩

private theorem checkSlopesFastRange_imp : ∀ n k0, checkSlopesFastRange n k0 = true → checkSlopes n k0 = true
  | 0, _, _ => rfl
  | n + 1, k0, h => by
    unfold checkSlopesFastRange at h
    cases hs : checkSlopesFastStep k0 with
    | false => rw [hs] at h; cases h
    | true =>
      rw [hs] at h; dsimp only at h
      have h1 := checkSlopesFastStep_imp k0 hs
      have h2 := checkSlopesFastRange_imp n (k0 + 1) h
      have := checkSlopes_append 1 n k0 h1 h2
      rwa [Nat.add_comm 1 n] at this

theorem knotsAndHeights_ok : checkKnotsAndHeights (N_SEGS + 1) 0 = true :=
  checkKnotsFastRange_imp (N_SEGS + 1) 0 knotsFast_ok

theorem slopes_ok : checkSlopes N_SEGS 0 = true :=
  checkSlopesFastRange_imp N_SEGS 0 slopesFast_ok

private theorem sumMassFast_eq : ∀ n k acc, sumMassFast n k acc = acc + ∑ i ∈ Finset.Ico k (k + n), massNum i
  | 0, k, acc => by simp [sumMassFast]
  | n + 1, k, acc => by
    unfold sumMassFast
    change sumMassFast n (k + 1) (acc + massNum k) = _
    rw [sumMassFast_eq n (k + 1) (acc + massNum k)]
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : k < k + (n + 1))]
    rw [show k + 1 + n = k + (n + 1) by omega]
    omega

theorem checkKnotsAndHeights_extract : ∀ (n k0 : ℕ), checkKnotsAndHeights n k0 = true →
    ∀ k, k0 ≤ k → k < k0 + n →
      (k < N_SEGS → knotInt k < knotInt (k + 1)) ∧
      knotInt k ≤ 8 * D_GRID ∧
      InIv (GCert k) (getHeight k) ∧
      GCert k ≤ 1000 := by
  intro n
  induction n with
  | zero => intro k0 _ k h1 h2; omega
  | succ n ih =>
    intro k0 hchk k h1 h2
    unfold checkKnotsAndHeights at hchk
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨⟨⟨hOrd, hBnd⟩, hH⟩, hRest⟩ := hchk
    by_cases hk : k = k0
    · subst hk
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro hlt; simpa [hlt] using hOrd
      · simp only [decide_eq_true_eq] at hBnd; exact hBnd.2
      · unfold GCert
        by_cases hend : k = 0 ∨ N_SEGS ≤ k
        · have hb : (k == 0 || N_SEGS ≤ k) = true := by
            rcases hend with rfl | hge
            · simp
            · simp [hge]
          rw [ite_eq_left hend]; rw [ite_eq_left hb] at hH
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hH
          exact ⟨by simpa using (show ((getHeight k).1 : ℝ) ≤ 0 by exact_mod_cast hH.1),
                 by simpa using (show (0 : ℝ) ≤ ((getHeight k).2 : ℝ) by exact_mod_cast hH.2)⟩
        · have hb : (k == 0 || N_SEGS ≤ k) = false := by
            push Not at hend; simp [hend.1, show ¬(N_SEGS ≤ k) by omega]
          rw [ite_eq_right hend]; rw [ite_eq_right (by simp [hb])] at hH
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hH
          obtain ⟨⟨⟨hd2, hlo⟩, hhi⟩, _⟩ := hH
          have hd2_lt : knotInt (k - 1) < knotInt (k + 1) := by omega
          have hediff : eCert (k + 1) - eCert (k - 1) = ((knotInt (k + 1) - knotInt (k - 1) : ℕ) : ℝ) / (D_GRID : ℝ) := by
            unfold eCert; rw [← sub_div, Nat.cast_sub hd2_lt.le]
          have hdenPos : (0 : ℝ) < ((MASS_DEN * (knotInt (k + 1) - knotInt (k - 1)) : ℕ) : ℝ) := by
            have : 0 < MASS_DEN * (knotInt (k + 1) - knotInt (k - 1)) := Nat.mul_pos (by unfold MASS_DEN; decide) hd2
            exact_mod_cast this
          have hloR : ((getHeight k).1 : ℝ) * ((MASS_DEN * (knotInt (k + 1) - knotInt (k - 1)) : ℕ) : ℝ) ≤
              ((2 * massNum k * D_GRID * S : ℕ) : ℝ) := by exact_mod_cast hlo
          have hhiR : ((2 * massNum k * D_GRID * S : ℕ) : ℝ) ≤
              ((getHeight k).2 : ℝ) * ((MASS_DEN * (knotInt (k + 1) - knotInt (k - 1)) : ℕ) : ℝ) := by exact_mod_cast hhi
          have hval : (S : ℝ) * (2 * (massNum k : ℝ) / ((MASS_DEN : ℝ) * (eCert (k + 1) - eCert (k - 1)))) =
              ((2 * massNum k * D_GRID * S : ℕ) : ℝ) / ((MASS_DEN * (knotInt (k + 1) - knotInt (k - 1)) : ℕ) : ℝ) := by
            rw [hediff]; push_cast; field_simp [D_GRID_pos.ne', MASS_DEN_pos.ne', (show ((knotInt (k + 1) - knotInt (k - 1) : ℕ) : ℝ) ≠ 0 by exact_mod_cast hd2.ne')]
          unfold InIv; rw [hval]
          exact ⟨(le_div_iff₀ hdenPos).mpr hloR, (div_le_iff₀ hdenPos).mpr hhiR⟩
      · unfold GCert
        by_cases hend : k = 0 ∨ N_SEGS ≤ k
        · rw [ite_eq_left hend]; norm_num
        · have hb : (k == 0 || N_SEGS ≤ k) = false := by
            push Not at hend; simp [hend.1, show ¬(N_SEGS ≤ k) by omega]
          rw [ite_eq_right hend]; rw [ite_eq_right (by simp [hb])] at hH
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hH
          obtain ⟨⟨⟨hd2, _⟩, _⟩, h1000⟩ := hH
          have hd2_lt : knotInt (k - 1) < knotInt (k + 1) := by omega
          have hediff : eCert (k + 1) - eCert (k - 1) = ((knotInt (k + 1) - knotInt (k - 1) : ℕ) : ℝ) / (D_GRID : ℝ) := by
            unfold eCert; rw [← sub_div, Nat.cast_sub hd2_lt.le]
          have hdenPos : (0 : ℝ) < ((MASS_DEN * (knotInt (k + 1) - knotInt (k - 1)) : ℕ) : ℝ) := by
            have : 0 < MASS_DEN * (knotInt (k + 1) - knotInt (k - 1)) := Nat.mul_pos (by unfold MASS_DEN; decide) hd2
            exact_mod_cast this
          rw [hediff]
          have h1000R : ((2 * massNum k * D_GRID : ℕ) : ℝ) ≤ ((1000 * MASS_DEN * (knotInt (k + 1) - knotInt (k - 1)) : ℕ) : ℝ) := by
            exact_mod_cast h1000
          have heq : 2 * (massNum k : ℝ) / ((MASS_DEN : ℝ) * (((knotInt (k + 1) - knotInt (k - 1) : ℕ) : ℝ) / (D_GRID : ℝ))) =
              ((2 * massNum k * D_GRID : ℕ) : ℝ) / ((MASS_DEN * (knotInt (k + 1) - knotInt (k - 1)) : ℕ) : ℝ) := by
            push_cast; field_simp [D_GRID_pos.ne', MASS_DEN_pos.ne', (show ((knotInt (k + 1) - knotInt (k - 1) : ℕ) : ℝ) ≠ 0 by exact_mod_cast hd2.ne')]
          rw [heq, div_le_iff₀ hdenPos]; push_cast at h1000R ⊢; linarith
    · exact ih (k0 + 1) hRest k (by omega) (by omega)

theorem checkSlopes_extract : ∀ (n k0 : ℕ), checkSlopes n k0 = true →
    ∀ k, k0 ≤ k → k < k0 + n → k < N_SEGS →
      InIv (Trace86.slope eCert GCert k) (getSlope k) := by
  intro n
  induction n with
  | zero => intro k0 _ k h1 h2; omega
  | succ n ih =>
    intro k0 hchk k h1 h2 hkN
    unfold checkSlopes at hchk
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨hS, hRest⟩ := hchk
    by_cases hk : k = k0
    · subst hk
      unfold Trace86.slope GCert
      by_cases h0 : k = 0
      · subst h0
        simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, Nat.zero_add] at hS
        obtain ⟨⟨⟨hdk, hdR⟩, hlo⟩, hhi⟩ := hS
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
            Nat.mul_pos (Nat.mul_pos (by unfold MASS_DEN; decide) hdk) hdR
          exact_mod_cast this
        have hval : (S : ℝ) * (2 * (massNum 1 : ℝ) / ((MASS_DEN : ℝ) * (eCert 2 - eCert 0)) / (eCert 1 - eCert 0)) =
            ((2 * massNum 1 * D_GRID * D_GRID * S : ℕ) : ℝ) /
              ((MASS_DEN * (knotInt 1 - knotInt 0) * (knotInt 2 - knotInt 0) : ℕ) : ℝ) := by
          rw [he1, he2]; push_cast
          field_simp [D_GRID_pos.ne', MASS_DEN_pos.ne',
            (show ((knotInt 1 - knotInt 0 : ℕ) : ℝ) ≠ 0 by exact_mod_cast hdk.ne'),
            (show ((knotInt 2 - knotInt 0 : ℕ) : ℝ) ≠ 0 by exact_mod_cast hdR.ne')]
        unfold InIv; rw [hval]
        exact ⟨(le_div_iff₀ hdenPos).mpr (by exact_mod_cast hlo), (div_le_iff₀ hdenPos).mpr (by exact_mod_cast hhi)⟩
      · by_cases hlast : k + 1 = N_SEGS
        · have hb0 : (k == 0) = false := beq_false_of_ne h0
          have hb1 : (k + 1 == N_SEGS) = true := beq_iff_eq.mpr hlast
          rw [ite_eq_right (by simp [hb0]), ite_eq_left hb1] at hS
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hS
          obtain ⟨⟨⟨hdk, hdL⟩, hlo⟩, hhi⟩ := hS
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
              Nat.mul_pos (Nat.mul_pos (by unfold MASS_DEN; decide) hdk) hdL
            exact_mod_cast this
          have hval : (S : ℝ) * (-(2 * (massNum k : ℝ) / ((MASS_DEN : ℝ) * (eCert (k + 1) - eCert (k - 1)))) / (eCert (k + 1) - eCert k)) =
              (-((2 * massNum k * D_GRID * D_GRID * S : ℕ) : ℝ)) /
                ((MASS_DEN * (knotInt (k + 1) - knotInt k) * (knotInt (k + 1) - knotInt (k - 1)) : ℕ) : ℝ) := by
            rw [he1, he2]; push_cast
            field_simp [D_GRID_pos.ne', MASS_DEN_pos.ne',
              (show ((knotInt (k + 1) - knotInt k : ℕ) : ℝ) ≠ 0 by exact_mod_cast hdk.ne'),
              (show ((knotInt (k + 1) - knotInt (k - 1) : ℕ) : ℝ) ≠ 0 by exact_mod_cast hdL.ne')]
          unfold InIv; rw [hval]
          exact ⟨(le_div_iff₀ hdenPos).mpr (by exact_mod_cast hlo), (div_le_iff₀ hdenPos).mpr (by exact_mod_cast hhi)⟩
        · have hb0 : (k == 0) = false := beq_false_of_ne h0
          have hb1 : (k + 1 == N_SEGS) = false := beq_false_of_ne hlast
          rw [ite_eq_right (by simp [hb0]), ite_eq_right (by simp [hb1])] at hS
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hS
          obtain ⟨⟨⟨⟨hdk, hdL⟩, hdR⟩, hlo⟩, hhi⟩ := hS
          have hnot1 : ¬(k = 0 ∨ N_SEGS ≤ k) := by omega
          have hnot2 : ¬(k + 1 = 0 ∨ N_SEGS ≤ k + 1) := by omega
          simp only [hnot1, hnot2, ↓reduceIte, Nat.add_sub_cancel]
          have h1lt : knotInt k < knotInt (k + 1) := by omega
          have hLlt : knotInt (k - 1) < knotInt (k + 1) := by omega
          have hRlt : knotInt k < knotInt (k + 2) := by omega
          have he1 : eCert (k + 1) - eCert k = ((knotInt (k + 1) - knotInt k : ℕ) : ℝ) / D_GRID := by
            unfold eCert; rw [← sub_div, Nat.cast_sub h1lt.le]
          have heL : eCert (k + 1) - eCert (k - 1) = ((knotInt (k + 1) - knotInt (k - 1) : ℕ) : ℝ) / D_GRID := by
            unfold eCert; rw [← sub_div, Nat.cast_sub hLlt.le]
          have heR : eCert (k + 2) - eCert k = ((knotInt (k + 2) - knotInt k : ℕ) : ℝ) / D_GRID := by
            unfold eCert; rw [← sub_div, Nat.cast_sub hRlt.le]
          set dk := knotInt (k + 1) - knotInt k
          set dL := knotInt (k + 1) - knotInt (k - 1)
          set dR := knotInt (k + 2) - knotInt k
          have hdenPos : (0 : ℝ) < ((MASS_DEN * dk * dL * dR : ℕ) : ℝ) := by
            have : 0 < MASS_DEN * dk * dL * dR :=
              Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by unfold MASS_DEN; decide) hdk) hdL) hdR
            exact_mod_cast this
          have hval : (S : ℝ) * ((2 * (massNum (k + 1) : ℝ) / ((MASS_DEN : ℝ) * (eCert (k + 2) - eCert k)) -
              2 * (massNum k : ℝ) / ((MASS_DEN : ℝ) * (eCert (k + 1) - eCert (k - 1)))) / (eCert (k + 1) - eCert k)) =
              (((2 * D_GRID * D_GRID * S : ℕ) : ℝ) * (((massNum (k + 1) * dL : ℕ) : ℝ) - ((massNum k * dR : ℕ) : ℝ))) /
                ((MASS_DEN * dk * dL * dR : ℕ) : ℝ) := by
            rw [he1, heL, heR]; push_cast
            field_simp [D_GRID_pos.ne', MASS_DEN_pos.ne',
              (show (dk : ℝ) ≠ 0 by exact_mod_cast hdk.ne'),
              (show (dL : ℝ) ≠ 0 by exact_mod_cast hdL.ne'),
              (show (dR : ℝ) ≠ 0 by exact_mod_cast hdR.ne')]
          unfold InIv; rw [hval]
          have hloR : ((getSlope k).1 : ℝ) * ((MASS_DEN * dk * dL * dR : ℕ) : ℝ) ≤
              (((2 * D_GRID * D_GRID * S : ℕ) : ℝ) * (((massNum (k + 1) * dL : ℕ) : ℝ) - ((massNum k * dR : ℕ) : ℝ))) := by
            have h := (show (((getSlope k).1 * ((MASS_DEN * dk * dL * dR : ℕ) : Int) : Int) : ℝ) ≤
              (((2 * D_GRID * D_GRID * S : ℕ) * (((massNum (k + 1) * dL : ℕ) : Int) - ((massNum k * dR : ℕ) : Int)) : Int) : ℝ) by exact_mod_cast hlo)
            push_cast at h ⊢; exact h
          have hhiR : (((2 * D_GRID * D_GRID * S : ℕ) : ℝ) * (((massNum (k + 1) * dL : ℕ) : ℝ) - ((massNum k * dR : ℕ) : ℝ))) ≤
              ((getSlope k).2 : ℝ) * ((MASS_DEN * dk * dL * dR : ℕ) : ℝ) := by
            have h := (show (((2 * D_GRID * D_GRID * S : ℕ) * (((massNum (k + 1) * dL : ℕ) : Int) - ((massNum k * dR : ℕ) : Int)) : Int) : ℝ) ≤
              (((getSlope k).2 * ((MASS_DEN * dk * dL * dR : ℕ) : Int) : Int) : ℝ) by exact_mod_cast hhi)
            push_cast at h ⊢; exact h
          exact ⟨(le_div_iff₀ hdenPos).mpr hloR, (div_le_iff₀ hdenPos).mpr hhiR⟩
    · exact ih (k0 + 1) hRest k (by omega) (by omega) hkN

theorem certDataValid : DataValid N_SEGS eCert GCert getKnot getHeight getSlope := by
  have hKH := checkKnotsAndHeights_extract (N_SEGS + 1) 0 knotsAndHeights_ok
  have hSl := checkSlopes_extract N_SEGS 0 slopes_ok
  have he_lt : ∀ k < N_SEGS, eCert k < eCert (k + 1) := fun k hk => by
    unfold eCert
    exact div_lt_div_of_pos_right (by exact_mod_cast (hKH k (Nat.zero_le _) (by omega)).1 hk) D_GRID_pos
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
    have hle := (hKH k (Nat.zero_le _) (by omega)).2.1
    unfold getKnot
    change (0 : Int) ≤ ((getDataRec k).1 : Int) * SHIFT_D_MUL ∧ ((getDataRec k).1 : Int) * SHIFT_D_MUL ≤ 8 * SI
    have hk_eq : (getDataRec k).1 = knotInt k := rfl
    rw [hk_eq]
    refine ⟨by unfold SHIFT_D_MUL; positivity, ?_⟩
    have hmul : (8 * D_GRID : Int) * SHIFT_D_MUL = 8 * SI := by decide +kernel
    have hleI : ((knotInt k : Nat) : Int) ≤ (8 * D_GRID : Int) := by exact_mod_cast hle
    have hsh : (0 : Int) ≤ SHIFT_D_MUL := by decide +kernel
    nlinarith
  · intro k hk; exact (hKH k (Nat.zero_le _) (by omega)).2.2.1
  · intro k hk; exact hSl k (Nat.zero_le _) (by omega) hk

theorem sumMassTree_eq : ∀ f n k, n ≤ 2 ^ f → sumMassTree (f + 1) n k = ∑ i ∈ Finset.Ico k (k + n), massNum i := by
  intro f
  induction f with
  | zero =>
    intro n k hn
    match n with
    | 0 => simp [sumMassTree]
    | 1 => simp [sumMassTree]
    | m + 2 => omega
  | succ f ih =>
    intro n k hn
    match n with
    | 0 => simp [sumMassTree]
    | 1 => simp [sumMassTree]
    | m + 2 =>
      have hpow : 2 ^ (f + 1) = 2 * 2 ^ f := by rw [Nat.pow_succ, Nat.mul_comm]
      have h1 : (m + 2) / 2 ≤ 2 ^ f := by omega
      have h2 : m + 2 - (m + 2) / 2 ≤ 2 ^ f := by omega
      change sumMassTree (f + 1) ((m + 2) / 2) k + sumMassTree (f + 1) (m + 2 - (m + 2) / 2) (k + (m + 2) / 2) = _
      rw [ih _ k h1, ih _ (k + (m + 2) / 2) h2]
      have hmid : k + (m + 2) / 2 + (m + 2 - (m + 2) / 2) = k + (m + 2) := by omega
      rw [hmid, Finset.sum_Ico_consecutive _ (by omega : k ≤ k + (m + 2) / 2) (by omega : k + (m + 2) / 2 ≤ k + (m + 2))]

theorem cert_total_mass :
    ∑ k ∈ Finset.range N_SEGS, (eCert (k + 1) - eCert k) * (GCert k + GCert (k + 1)) / 2 = sCert := by
  have he := certDataValid.1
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
  have hms := sumMassFast_eq (N_SEGS - 1) 1 0
  rw [massSumFast_ok, Nat.zero_add, show 1 + (N_SEGS - 1) = N_SEGS by unfold N_SEGS; decide] at hms
  unfold sCert; rw [← Nat.cast_sum, ← hms]

theorem cBaseIv_sound : InIv (eLoCert - targetCert) cBaseIv := by
  unfold InIv eLoCert targetCert cBaseIv E_LO_NUM E_LO_DEN TARGET_NUM TARGET_DEN S
  have h1 : (cBaseIv.1 : Int) * (E_LO_DEN * TARGET_DEN : Nat) ≤
      (S : Nat) * (((E_LO_NUM * TARGET_DEN : Nat) : Int) - ((TARGET_NUM * E_LO_DEN : Nat) : Int)) := by decide +kernel
  have h2 : (S : Nat) * (((E_LO_NUM * TARGET_DEN : Nat) : Int) - ((TARGET_NUM * E_LO_DEN : Nat) : Int)) ≤
      (cBaseIv.2 : Int) * (E_LO_DEN * TARGET_DEN : Nat) := by decide +kernel
  have hden : (0 : ℝ) < ((E_LO_DEN * TARGET_DEN : Nat) : ℝ) := by unfold E_LO_DEN TARGET_DEN; positivity
  have h1R : (cBaseIv.1 : ℝ) * ((E_LO_DEN * TARGET_DEN : Nat) : ℝ) ≤
      (S : ℝ) * (((E_LO_NUM * TARGET_DEN : Nat) : ℝ) - ((TARGET_NUM * E_LO_DEN : Nat) : ℝ)) := by
    have := (show (((cBaseIv.1 * (E_LO_DEN * TARGET_DEN : Nat) : Int)) : ℝ) ≤
      (((S : Nat) * (((E_LO_NUM * TARGET_DEN : Nat) : Int) - ((TARGET_NUM * E_LO_DEN : Nat) : Int)) : Int) : ℝ) by exact_mod_cast h1)
    push_cast at this ⊢; exact this
  have h2R : (S : ℝ) * (((E_LO_NUM * TARGET_DEN : Nat) : ℝ) - ((TARGET_NUM * E_LO_DEN : Nat) : ℝ)) ≤
      (cBaseIv.2 : ℝ) * ((E_LO_DEN * TARGET_DEN : Nat) : ℝ) := by
    have := (show (((S : Nat) * (((E_LO_NUM * TARGET_DEN : Nat) : Int) - ((TARGET_NUM * E_LO_DEN : Nat) : Int)) : Int) : ℝ) ≤
      (((cBaseIv.2 * (E_LO_DEN * TARGET_DEN : Nat) : Int)) : ℝ) by exact_mod_cast h2)
    push_cast at this ⊢; exact this
  have heq : (S : ℝ) * ((E_LO_NUM : ℝ) / E_LO_DEN - (TARGET_NUM : ℝ) / TARGET_DEN) =
      ((S : ℝ) * (((E_LO_NUM * TARGET_DEN : Nat) : ℝ) - ((TARGET_NUM * E_LO_DEN : Nat) : ℝ))) /
        ((E_LO_DEN * TARGET_DEN : Nat) : ℝ) := by
    push_cast; field_simp [show (E_LO_DEN : ℝ) ≠ 0 by unfold E_LO_DEN; norm_num,
      show (TARGET_DEN : ℝ) ≠ 0 by unfold TARGET_DEN; norm_num]
  change (cBaseIv.1 : ℝ) ≤ (S : ℝ) * ((E_LO_NUM : ℝ) / E_LO_DEN - (TARGET_NUM : ℝ) / TARGET_DEN) ∧
    (S : ℝ) * ((E_LO_NUM : ℝ) / E_LO_DEN - (TARGET_NUM : ℝ) / TARGET_DEN) ≤ (cBaseIv.2 : ℝ)
  rw [heq]
  exact ⟨(le_div_iff₀ hden).mpr h1R, (div_le_iff₀ hden).mpr h2R⟩

end Trace86.Cert

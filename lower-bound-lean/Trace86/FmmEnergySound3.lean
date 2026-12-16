module

public import Trace86.FmmEnergySound2
import Trace86.FmmNatFastSound5


@[expose] public section

open MeasureTheory Set Real AuxCore

namespace Trace86.Fmm

theorem leafMomentsGo_spec {a b : ℝ} {gsum gdif : Iv} (hsum : InIv a gsum) (hdif : InIv b gdif) :
    ∀ (n r0 : ℕ),
      (leafMomentsGo gsum gdif n r0).length = n ∧
      ∀ j < n, InIv (if (r0 + j) % 2 = 0 then a / (((r0 + j) + 1 : ℕ) : ℝ)
                     else b / (((r0 + j) + 2 : ℕ) : ℝ))
        ((leafMomentsGo gsum gdif n r0).getD j ivZero) := by
  intro n
  induction n with
  | zero => intro r0; exact ⟨rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | succ n ih =>
    intro r0
    obtain ⟨hlen, hget⟩ := ih (r0 + 1)
    refine ⟨by simp [leafMomentsGo, hlen], fun j hj => ?_⟩
    cases j with
    | zero =>
      simp only [leafMomentsGo, List.getD_cons_zero, Nat.add_zero]
      by_cases hev : r0 % 2 = 0
      · simp only [hev, ↓reduceIte, beq_iff_eq]
        simpa [mul_one] using InIv_scalePos (num := 1) (den := r0 + 1) (Nat.succ_pos r0) hsum
      · simp only [hev, ↓reduceIte, beq_iff_eq]
        simpa [mul_one] using InIv_scalePos (num := 1) (den := r0 + 2) (Nat.succ_pos _) hdif
    | succ j' =>
      simp only [leafMomentsGo, List.getD_cons_succ]
      have h := hget j' (Nat.lt_of_succ_lt_succ hj)
      simpa [show r0 + 1 + j' = r0 + (j' + 1) by omega] using h

theorem checkLeafNode_sound {N : ℕ} {e G : ℕ → ℝ} {getKnot : Nat → Int} {getHeight getSlope : Nat → Iv}
    (hD : DataValid N e G getKnot getHeight getSlope) {nd : NodeData}
    (hloN : nd.1 < N) (hchk : checkLeafNode getKnot getHeight nd = true) :
    NodeValid N e G nd := by
  obtain ⟨he, hG, _, _, heq, _, hGiv, _⟩ := hD
  unfold checkLeafNode at hchk
  dsimp only at hchk
  by_cases hhi : nd.2.1 ≠ nd.1 + 1
  · simp [hhi] at hchk
  push Not at hhi
  have h1 : (nd.2.1 != nd.1 + 1) = false := by simp [hhi]
  rw [h1] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  by_cases hbad : (!(getKnot nd.1 < getKnot (nd.1 + 1)) || (getKnot (nd.1 + 1) - getKnot nd.1) % 2 != 0) = true
  · rw [hbad] at hchk; simp at hchk
  rw [Bool.eq_false_iff.mpr hbad] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨hmEq, hhEq⟩, hMsub⟩, hwLe⟩ := hchk
  have hlt_k : getKnot nd.1 < getKnot (nd.1 + 1) := by
    by_contra hc; apply hbad; simp [hc]
  have heven : (getKnot (nd.1 + 1) - getKnot nd.1) % 2 = 0 := by
    by_contra hc; apply hbad; simp [hc]
  have h2h : 2 * ((getKnot (nd.1 + 1) - getKnot nd.1) / 2) = getKnot (nd.1 + 1) - getKnot nd.1 := by omega
  have hhPos : 0 < nd.2.2.2.1 := by rw [hhEq]; unfold computeLeafMoments; dsimp only; omega
  have hm_eq : (nd.2.2.1 : ℝ) / (S : ℝ) = (e nd.1 + e (nd.1 + 1)) / 2 := by
    rw [hmEq, heq nd.1 hloN.le, heq (nd.1 + 1) hloN]
    unfold computeLeafMoments; dsimp only
    have h2hR : (2 : ℝ) * (((getKnot (nd.1 + 1) - getKnot nd.1) / 2 : Int) : ℝ) =
        (getKnot (nd.1 + 1) : ℝ) - (getKnot nd.1 : ℝ) := by exact_mod_cast h2h
    push_cast; field_simp [Sr_pos.ne']; linarith
  have hh_eq : (nd.2.2.2.1 : ℝ) / (S : ℝ) = (e (nd.1 + 1) - e nd.1) / 2 := by
    rw [hhEq, heq nd.1 hloN.le, heq (nd.1 + 1) hloN]
    unfold computeLeafMoments; dsimp only
    have h2hR : (2 : ℝ) * (((getKnot (nd.1 + 1) - getKnot nd.1) / 2 : Int) : ℝ) =
        (getKnot (nd.1 + 1) : ℝ) - (getKnot nd.1 : ℝ) := by exact_mod_cast h2h
    field_simp [Sr_pos.ne']; linarith
  obtain ⟨hMlen, hMget⟩ := listIvContains_getD hMsub
  have hgsum : InIv (((e (nd.1 + 1) - e nd.1) / 2) * (G nd.1 + G (nd.1 + 1)))
      (ivMul ((getKnot (nd.1 + 1) - getKnot nd.1) / 2, (getKnot (nd.1 + 1) - getKnot nd.1) / 2)
        (ivAdd (getHeight nd.1) (getHeight (nd.1 + 1)))) := by
    have hpt : InIv ((e (nd.1 + 1) - e nd.1) / 2)
        ((getKnot (nd.1 + 1) - getKnot nd.1) / 2, (getKnot (nd.1 + 1) - getKnot nd.1) / 2) := by
      rw [← hh_eq, hhEq]; exact InIv_pt _
    exact InIv_mul hpt (InIv_add (hGiv nd.1 hloN.le) (hGiv (nd.1 + 1) hloN))
  have hgdif : InIv (((e (nd.1 + 1) - e nd.1) / 2) * (G (nd.1 + 1) - G nd.1))
      (ivMul ((getKnot (nd.1 + 1) - getKnot nd.1) / 2, (getKnot (nd.1 + 1) - getKnot nd.1) / 2)
        (ivSub (getHeight (nd.1 + 1)) (getHeight nd.1))) := by
    have hpt : InIv ((e (nd.1 + 1) - e nd.1) / 2)
        ((getKnot (nd.1 + 1) - getKnot nd.1) / 2, (getKnot (nd.1 + 1) - getKnot nd.1) / 2) := by
      rw [← hh_eq, hhEq]; exact InIv_pt _
    exact InIv_mul hpt (InIv_sub (hGiv (nd.1 + 1) hloN) (hGiv nd.1 hloN.le))
  obtain ⟨hlm_len, hlm_get⟩ := leafMomentsGo_spec hgsum hgdif (P_ORD + 1) 0
  have hMlen_eq : nd.2.2.2.2.2.length = P_ORD + 1 := by
    rw [hMlen]; unfold computeLeafMoments; dsimp only; exact hlm_len
  have hMvalid : ∀ r ≤ P_ORD, InIv (blockNormMoment e G nd.1 nd.2.1 ((nd.2.2.1 : ℝ) / S) ((nd.2.2.2.1 : ℝ) / S) r)
      (nd.2.2.2.2.2.getD r ivZero) := by
    intro r hr
    have h1 := hMget r (by omega)
    have h2 := hlm_get r (by omega)
    simp only [Nat.zero_add] at h2
    have hmom : blockNormMoment e G nd.1 nd.2.1 ((nd.2.2.1 : ℝ) / S) ((nd.2.2.2.1 : ℝ) / S) r =
        if r % 2 = 0 then ((e (nd.1 + 1) - e nd.1) / 2) * (G nd.1 + G (nd.1 + 1)) / ((r + 1 : ℕ) : ℝ)
        else ((e (nd.1 + 1) - e nd.1) / 2) * (G (nd.1 + 1) - G nd.1) / ((r + 2 : ℕ) : ℝ) := by
      unfold blockNormMoment
      rw [hhi, Nat.Ico_succ_singleton, Finset.sum_singleton, hm_eq, hh_eq]
      exact integral_norm_pow_mul_pwPiece (he nd.1 hloN) r
    rw [hmom]
    exact InIv_contains h1 h2
  have hmass_eq : ∑ k ∈ Finset.Ico nd.1 nd.2.1, ∫ x, pwPiece e G k x =
      blockNormMoment e G nd.1 nd.2.1 ((nd.2.2.1 : ℝ) / S) ((nd.2.2.2.1 : ℝ) / S) 0 := by
    unfold blockNormMoment; simp
  have hmass0 : 0 ≤ ∑ k ∈ Finset.Ico nd.1 nd.2.1, ∫ x, pwPiece e G k x := by
    rw [hhi, Nat.Ico_succ_singleton, Finset.sum_singleton]
    exact integral_nonneg fun x => pwPiece_nonneg (hG nd.1 hloN.le) (hG (nd.1 + 1) hloN) x
  have hm0 := hMvalid 0 (Nat.zero_le _)
  have hhead_eq : nd.2.2.2.2.2.headD ivZero = nd.2.2.2.2.2.getD 0 ivZero := by
    cases nd.2.2.2.2.2 <;> rfl
  have hmass_le : (S : ℝ) * (∑ k ∈ Finset.Ico nd.1 nd.2.1, ∫ x, pwPiece e G k x) ≤ (nd.2.2.2.2.1 : ℝ) := by
    rw [hmass_eq]
    have h1 := hm0.2
    rw [← hhead_eq] at h1
    exact h1.trans (by exact_mod_cast hwLe)
  have hw0 : 0 ≤ nd.2.2.2.2.1 := by
    have : (0 : ℝ) ≤ (nd.2.2.2.2.1 : ℝ) := (mul_nonneg Sr_pos.le hmass0).trans hmass_le
    exact_mod_cast this
  refine ⟨by omega, by omega, hhPos, ?_, ?_, hMlen_eq, hMvalid, hmass_le, hw0⟩
  · rw [hm_eq, hh_eq]; linarith
  · rw [hm_eq, hh_eq, hhi]; linarith

theorem m2mShiftRows_spec {dpw scM : List Iv} {fd fs : ℕ → ℝ}
    (hdLen : P_ORD + 1 ≤ dpw.length) (hsLen : P_ORD + 1 ≤ scM.length)
    (hfd : ∀ r ≤ P_ORD, InIv (fd r) (dpw.getD r ivZero))
    (hfs : ∀ r ≤ P_ORD, InIv (fs r) (scM.getD r ivZero)) :
    ∀ (n r0 : ℕ), r0 + n ≤ P_ORD + 1 →
      (m2mShiftRows dpw scM n r0).length = n ∧
      ∀ i < n, InIv (∑ j ∈ Finset.range (r0 + i + 1),
          ((Nat.choose (r0 + i) j : ℕ) : ℝ) * (fd (r0 + i - j) * fs j))
        ((m2mShiftRows dpw scM n r0).getD i ivZero) := by
  intro n
  induction n with
  | zero => intro r0 _; exact ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ n ih =>
    intro r0 hr0
    obtain ⟨hlen, hget⟩ := ih (r0 + 1) (by omega)
    refine ⟨by simp [m2mShiftRows, hlen], fun i hi => ?_⟩
    cases i with
    | zero =>
      simp only [m2mShiftRows, List.getD_cons_zero, Nat.add_zero]
      have hblen : (binomRow r0).length = r0 + 1 := by
        have hchk : (List.range (P_ORD + 1)).all (fun k' => (binomRow k').length == k' + 1) = true := by decide
        exact beq_iff_eq.mp (List.all_eq_true.mp hchk r0 (List.mem_range.mpr (by omega)))
      have h1 : (dpw.take (r0 + 1)).reverse.length = (binomRow r0).length := by
        rw [List.length_reverse, List.length_take, hblen]; omega
      have h2 : (scM.take (r0 + 1)).length = (binomRow r0).length := by
        rw [List.length_take, hblen]; omega
      have hdot := dotBinomIv_spec (binomRow r0) (dpw.take (r0 + 1)).reverse (scM.take (r0 + 1))
        (fun j => fd (r0 - j)) fs h1 h2
        (fun j hj => by
          have hj' : j < r0 + 1 := by omega
          have hlt_t : (dpw.take (r0 + 1)).length = r0 + 1 := by rw [List.length_take]; omega
          have hrev : (dpw.take (r0 + 1)).reverse.getD j ivZero = dpw.getD (r0 - j) ivZero := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_reverse (by omega : j < (dpw.take (r0 + 1)).length),
              hlt_t, show r0 + 1 - 1 - j = r0 - j by omega, List.getElem?_take_of_lt (by omega : r0 - j < r0 + 1)]
          rw [hrev]; exact hfd (r0 - j) (by omega))
        (fun j hj => by
          have hj' : j < r0 + 1 := by omega
          have hgt : (scM.take (r0 + 1)).getD j ivZero = scM.getD j ivZero := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj']
          rw [hgt]; exact hfs j (by omega))
      rw [hblen] at hdot
      convert hdot using 1
      refine Finset.sum_congr rfl fun j hj => by
        rw [binomRow_spec (by omega) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
    | succ i' =>
      simp only [m2mShiftRows, List.getD_cons_succ]
      have h := hget i' (Nat.lt_of_succ_lt_succ hi)
      simpa [show r0 + 1 + i' = r0 + (i' + 1) by omega] using h

theorem checkInternalNode_sound {N : ℕ} {e G : ℕ → ℝ} {getKnot : Nat → Int} {getHeight getSlope : Nat → Iv}
    (hD : DataValid N e G getKnot getHeight getSlope) {nd ndL ndR : NodeData}
    (hL : NodeValid N e G ndL) (hR : NodeValid N e G ndR)
    (hchk : checkInternalNode getKnot nd ndL ndR = true) :
    NodeValid N e G nd := by
  obtain ⟨_, _, _, _, heq, _, _, _⟩ := hD
  obtain ⟨hLlo, hLhi, hLhPos, hLmL, hLmR, hLMlen, hLM, hLw, hLw0⟩ := hL
  obtain ⟨hRlo, hRhi, hRhPos, hRmL, hRmR, hRMlen, hRM, hRw, hRw0⟩ := hR
  unfold checkInternalNode at hchk
  dsimp only at hchk
  by_cases hbad1 : (nd.1 != ndL.1 || ndL.2.1 != ndR.1 || ndR.2.1 != nd.2.1 || !(ndL.1 < ndL.2.1) || !(ndR.1 < ndR.2.1)) = true
  · rw [hbad1] at hchk; simp at hchk
  rw [Bool.eq_false_iff.mpr hbad1] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  by_cases hbad2 : (!(0 < nd.2.2.2.1) || !(nd.2.2.1 - nd.2.2.2.1 ≤ getKnot nd.1) || !(getKnot nd.2.1 ≤ nd.2.2.1 + nd.2.2.2.1)) = true
  · rw [hbad2] at hchk; simp at hchk
  rw [Bool.eq_false_iff.mpr hbad2] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hMsub, hwLe⟩ := hchk
  have hloEq : nd.1 = ndL.1 := by by_contra hc; apply hbad1; simp [hc]
  have hmidEq : ndL.2.1 = ndR.1 := by by_contra hc; apply hbad1; simp [hc]
  have hhiEq : ndR.2.1 = nd.2.1 := by by_contra hc; apply hbad1; simp [hc]
  have hhPos : 0 < nd.2.2.2.1 := by by_contra hc; apply hbad2; simp [hc]
  have haMin : nd.2.2.1 - nd.2.2.2.1 ≤ getKnot nd.1 := by by_contra hc; apply hbad2; simp [hc]
  have hbMax : getKnot nd.2.1 ≤ nd.2.2.1 + nd.2.2.2.1 := by by_contra hc; apply hbad2; simp [hc]
  have hhiN : nd.2.1 ≤ N := by omega
  have hChild : ∀ (C : NodeData), NodeValid N e G C →
      (m2mChildContrib nd.2.2.1 nd.2.2.2.1 C.2.2.1 C.2.2.2.1 C.2.2.2.2.2).length = P_ORD + 1 ∧
      ∀ r ≤ P_ORD, InIv (blockNormMoment e G C.1 C.2.1 ((nd.2.2.1 : ℝ) / S) ((nd.2.2.2.1 : ℝ) / S) r)
        ((m2mChildContrib nd.2.2.1 nd.2.2.2.1 C.2.2.1 C.2.2.2.1 C.2.2.2.2.2).getD r ivZero) := by
    intro C hC
    obtain ⟨_, _, hChPos, _, _, hCMlen, hCM, _, _⟩ := hC
    unfold m2mChildContrib; dsimp only
    set mP : ℝ := (nd.2.2.1 : ℝ) / S; set hP : ℝ := (nd.2.2.2.1 : ℝ) / S
    set mC : ℝ := (C.2.2.1 : ℝ) / S; set hC_r : ℝ := (C.2.2.2.1 : ℝ) / S
    have hhP0 : 0 < hP := div_pos (by exact_mod_cast hhPos) Sr_pos
    have hhC0 : 0 < hC_r := div_pos (by exact_mod_cast hChPos) Sr_pos
    have hhPNat : 0 < nd.2.2.2.1.natAbs := by omega
    have hhP_nat_eq : (nd.2.2.2.1.natAbs : ℝ) = (nd.2.2.2.1 : ℝ) := by
      have hZ : (nd.2.2.2.1.natAbs : Int) = nd.2.2.2.1 := by omega
      have hR := congrArg (Int.cast (R := ℝ)) hZ; rwa [Int.cast_natCast] at hR
    have hdel : InIv ((mC - mP) / hP) (fdiv ((C.2.2.1 - nd.2.2.1) * SI) nd.2.2.2.1.natAbs,
        cdiv ((C.2.2.1 - nd.2.2.1) * SI) nd.2.2.2.1.natAbs) := by
      have heq' : (S : ℝ) * ((mC - mP) / hP) = (((C.2.2.1 - nd.2.2.1) * SI : Int) : ℝ) / (nd.2.2.2.1.natAbs : ℝ) := by
        dsimp [mC, mP, hP]; rw [hhP_nat_eq]; push_cast; rw [SI_cast]; field_simp [Sr_pos.ne']
      exact ⟨by rw [heq']; exact fdiv_le hhPNat, by rw [heq']; exact le_cdiv hhPNat⟩
    have hsig : InIv (hC_r / hP) (fdiv (C.2.2.2.1 * SI) nd.2.2.2.1.natAbs,
        cdiv (C.2.2.2.1 * SI) nd.2.2.2.1.natAbs) := by
      have heq' : (S : ℝ) * (hC_r / hP) = ((C.2.2.2.1 * SI : Int) : ℝ) / (nd.2.2.2.1.natAbs : ℝ) := by
        dsimp [hC_r, hP]; rw [hhP_nat_eq]; push_cast; rw [SI_cast]; field_simp [Sr_pos.ne']
      exact ⟨by rw [heq']; exact fdiv_le hhPNat, by rw [heq']; exact le_cdiv hhPNat⟩
    obtain ⟨hdl, hd⟩ := ivPowList_spec hdel P_ORD
    obtain ⟨hsl, hs⟩ := ivPowList_spec hsig P_ORD
    obtain ⟨hzl, hz⟩ := ivZipMul_spec hsl hCMlen (fun j hj => hs j (by omega)) (fun j hj => hCM j (by omega))
    have hrows :
        (m2mShiftOpt (ivPowList (fdiv ((C.2.2.1 - nd.2.2.1) * SI) nd.2.2.2.1.natAbs, cdiv ((C.2.2.1 - nd.2.2.1) * SI) nd.2.2.2.1.natAbs) P_ORD)
            (ivZipMul (ivPowList (fdiv (C.2.2.2.1 * SI) nd.2.2.2.1.natAbs, cdiv (C.2.2.2.1 * SI) nd.2.2.2.1.natAbs) P_ORD) C.2.2.2.2.2)).length = P_ORD + 1 ∧
        ∀ r ≤ P_ORD, InIv (∑ j ∈ Finset.range (r + 1), ((Nat.choose r j : ℕ) : ℝ) *
            (((mC - mP) / hP) ^ (r - j) * ((hC_r / hP) ^ j * blockNormMoment e G C.1 C.2.1 mC hC_r j)))
          ((m2mShiftOpt (ivPowList (fdiv ((C.2.2.1 - nd.2.2.1) * SI) nd.2.2.2.1.natAbs, cdiv ((C.2.2.1 - nd.2.2.1) * SI) nd.2.2.2.1.natAbs) P_ORD)
              (ivZipMul (ivPowList (fdiv (C.2.2.2.1 * SI) nd.2.2.2.1.natAbs, cdiv (C.2.2.2.1 * SI) nd.2.2.2.1.natAbs) P_ORD) C.2.2.2.2.2)).getD r ivZero) := by
      unfold m2mShiftOpt
      cases hkr : kronConvBinomOpt _ _ with
      | none =>
        obtain ⟨hrl, hr⟩ := m2mShiftRows_spec (le_of_eq hdl.symm) (le_of_eq hzl.symm)
          (fun j hj => hd j hj) (fun j hj => hz j (by omega)) (P_ORD + 1) 0 le_rfl
        exact ⟨hrl, fun r hrr => by simpa [Nat.zero_add] using hr r (by omega)⟩
      | some res =>
        have hP14 : P_ORD = 14 := rfl
        obtain ⟨hrl, hr⟩ := kronConvBinomOpt_spec hdl hzl (fun j hj => hd j (by omega)) (fun j hj => hz j (by omega)) hkr
        refine ⟨hrl, fun r hrr => ?_⟩
        have h1 := hr r (by omega)
        convert h1 using 1
        refine Finset.sum_bij (fun j _ => r - j) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
        · intro j1 h1 j2 h2 heq; rw [Finset.mem_range] at h1 h2; omega
        · intro i hi; rw [Finset.mem_range] at hi; exact ⟨r - i, Finset.mem_range.mpr (by omega), by omega⟩
        · intro j hj
          have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [Nat.choose_symm hjr, show r - (r - j) = j by omega]
    obtain ⟨hrl, hr⟩ := hrows
    refine ⟨hrl, fun r hrr => ?_⟩
    have h1 := hr r hrr
    convert h1 using 1
    unfold blockNormMoment
    have hpiece : ∀ k ∈ Finset.Ico C.1 C.2.1,
        ∫ x, ((x - mP) / hP) ^ r * pwPiece e G k x =
          ∑ j ∈ Finset.range (r + 1), ((Nat.choose r j : ℕ) : ℝ) *
            (((mC - mP) / hP) ^ (r - j) * ((hC_r / hP) ^ j * ∫ x, ((x - mC) / hC_r) ^ j * pwPiece e G k x)) := by
      intro k _
      have hint_j : ∀ j ∈ Finset.range (r + 1),
          Integrable (fun x => (((Nat.choose r j : ℕ) : ℝ) * (((mC - mP) / hP) ^ (r - j) * (hC_r / hP) ^ j)) *
            (((x - mC) / hC_r) ^ j * pwPiece e G k x)) := fun j _ => by
        refine Integrable.const_mul ?_ _
        have mul_pw : (fun x => ((x - mC) / hC_r) ^ j * pwPiece e G k x) =
            Set.indicator (Set.Ico (e k) (e (k + 1))) (fun x => ((x - mC) / hC_r) ^ j * pwAff e G k x) := by
          funext x; unfold pwPiece pwAff
          by_cases hy : e k ≤ x ∧ x < e (k + 1)
          · rw [ite_eq_left hy, Set.indicator_of_mem (Set.mem_Ico.mpr hy)]
          · rw [ite_eq_right hy, Set.indicator_of_notMem (fun h' => hy (Set.mem_Ico.mp h')), mul_zero]
        rw [mul_pw]
        exact (integrable_indicator_iff measurableSet_Ico).mpr
          ((((continuous_id.sub continuous_const).div_const hC_r).pow j |>.mul (continuous_pwAff e G k)).integrableOn_Icc.mono_set Ico_subset_Icc_self)
      have hfun : (fun x => ((x - mP) / hP) ^ r * pwPiece e G k x) =
          fun x => ∑ j ∈ Finset.range (r + 1),
            (((Nat.choose r j : ℕ) : ℝ) * (((mC - mP) / hP) ^ (r - j) * (hC_r / hP) ^ j)) *
              (((x - mC) / hC_r) ^ j * pwPiece e G k x) := by
        funext x; rw [norm_pow_shift (mC := mC) hhP0.ne' hhC0.ne' r, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hfun, integral_finsetSum _ hint_j]
      refine Finset.sum_congr rfl fun j _ => by rw [integral_const_mul]; ring
    rw [Finset.sum_congr rfl hpiece, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Finset.mul_sum]
  obtain ⟨hcL_len, hcL⟩ := hChild ndL ⟨hLlo, hLhi, hLhPos, hLmL, hLmR, hLMlen, hLM, hLw, hLw0⟩
  obtain ⟨hcR_len, hcR⟩ := hChild ndR ⟨hRlo, hRhi, hRhPos, hRmL, hRmR, hRMlen, hRM, hRw, hRw0⟩
  obtain ⟨hMlen, hMget⟩ := listIvContains_getD hMsub
  have hsum_len : (listIvAdd (m2mChildContrib nd.2.2.1 nd.2.2.2.1 ndL.2.2.1 ndL.2.2.2.1 ndL.2.2.2.2.2)
      (m2mChildContrib nd.2.2.1 nd.2.2.2.1 ndR.2.2.1 ndR.2.2.2.1 ndR.2.2.2.2.2)).length = P_ORD + 1 := by
    rw [listIvAdd_length (by omega), hcL_len]
  have hMvalid : ∀ r ≤ P_ORD, InIv (blockNormMoment e G nd.1 nd.2.1 ((nd.2.2.1 : ℝ) / S) ((nd.2.2.2.1 : ℝ) / S) r)
      (nd.2.2.2.2.2.getD r ivZero) := by
    intro r hr
    have hsplit : blockNormMoment e G nd.1 nd.2.1 ((nd.2.2.1 : ℝ) / S) ((nd.2.2.2.1 : ℝ) / S) r =
        blockNormMoment e G ndL.1 ndL.2.1 ((nd.2.2.1 : ℝ) / S) ((nd.2.2.2.1 : ℝ) / S) r +
        blockNormMoment e G ndR.1 ndR.2.1 ((nd.2.2.1 : ℝ) / S) ((nd.2.2.2.1 : ℝ) / S) r := by
      unfold blockNormMoment
      rw [hloEq, ← hhiEq, ← hmidEq]
      exact (Finset.sum_Ico_consecutive _ hLlo.le (by omega)).symm
    rw [hsplit]
    have hadd := InIv_add (hcL r hr) (hcR r hr)
    rw [← listIvAdd_getD (by omega : (m2mChildContrib _ _ _ _ _).length = (m2mChildContrib _ _ _ _ _).length) (by omega)] at hadd
    exact InIv_contains (hMget r (by omega)) hadd
  have hmass_split : ∑ k ∈ Finset.Ico nd.1 nd.2.1, ∫ x, pwPiece e G k x =
      (∑ k ∈ Finset.Ico ndL.1 ndL.2.1, ∫ x, pwPiece e G k x) +
      (∑ k ∈ Finset.Ico ndR.1 ndR.2.1, ∫ x, pwPiece e G k x) := by
    rw [hloEq, ← hhiEq, ← hmidEq]
    exact (Finset.sum_Ico_consecutive _ hLlo.le (by omega)).symm
  have hmass_le : (S : ℝ) * (∑ k ∈ Finset.Ico nd.1 nd.2.1, ∫ x, pwPiece e G k x) ≤ (nd.2.2.2.2.1 : ℝ) := by
    rw [hmass_split, mul_add]
    have hwR : ((ndL.2.2.2.2.1 + ndR.2.2.2.2.1 : Int) : ℝ) ≤ (nd.2.2.2.2.1 : ℝ) := by exact_mod_cast hwLe
    push_cast at hwR; linarith
  refine ⟨by omega, hhiN, hhPos, ?_, ?_, by omega, hMvalid, hmass_le, by omega⟩
  · rw [heq nd.1 (by omega), ← sub_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast haMin) Sr_pos.le
  · rw [heq nd.2.1 hhiN, ← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hbMax) Sr_pos.le

def TreeValid (N : ℕ) (e G : ℕ → ℝ) (getTree : Nat → TreeNode) : Prop :=
  ∀ id : Nat,
    let t := getTree id
    let nd := t.1
    NodeValid N e G nd ∧
    (nd.2.2.1.natAbs ≤ 8 * S) ∧
    (nd.2.1 ≠ nd.1 + 1 →
      (getTree t.2.1).1.1 = nd.1 ∧
      (getTree t.2.1).1.2.1 = (getTree t.2.2).1.1 ∧
      (getTree t.2.2).1.2.1 = nd.2.1)

theorem evalEnergyOffdiag_sound {N : ℕ} {e G : ℕ → ℝ} {getTree : Nat → TreeNode}
    {getKnot : Nat → Int} {getHeight getSlope : Nat → Iv}
    (hD : DataValid N e G getKnot getHeight getSlope) (hT : TreeValid N e G getTree) :
    ∀ (fuel idA idB : Nat),
      (evalEnergyOffdiag getTree getKnot getHeight getSlope fuel idA idB).1 = true →
      InIv (2 * blockEnergy e G (getTree idA).1.1 (getTree idA).1.2.1 (getTree idB).1.1 (getTree idB).1.2.1)
        (evalEnergyOffdiag getTree getKnot getHeight getSlope fuel idA idB).2 := by
  intro fuel
  induction fuel with
  | zero => intro idA idB h; simp [evalEnergyOffdiag] at h
  | succ fuel ih =>
    intro idA idB hok
    unfold evalEnergyOffdiag at hok ⊢
    dsimp only at hok ⊢
    obtain ⟨hVA, hmA, hChA⟩ := hT idA
    obtain ⟨hVB, hmB, hChB⟩ := hT idB
    by_cases hsep : isWellSep (getTree idA).1.2.2.1 (getTree idA).1.2.2.2.1 (getTree idB).1.2.2.1 (getTree idB).1.2.2.2.1 = true
    · rw [ite_eq_left hsep]
      have hAdBnd : ((getTree idA).1.2.2.1 - (getTree idB).1.2.2.1).natAbs < S * 2 ^ 128 := by
        have h1 : ((getTree idA).1.2.2.1 - (getTree idB).1.2.2.1).natAbs ≤ 16 * S := by omega
        have hS := S_pos
        have : 16 < 2 ^ 128 := by decide
        nlinarith
      simpa using InIv_scaleInt 2 (evalM2LEnergy_sound hD hVA hVB hsep hAdBnd)
    · rw [ite_eq_right hsep] at hok ⊢
      by_cases hleaf : (decide ((getTree idA).1.2.1 = (getTree idA).1.1 + 1) && decide ((getTree idB).1.2.1 = (getTree idB).1.1 + 1)) = true
      · rw [ite_eq_left hleaf]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hleaf
        obtain ⟨hLA, hLB⟩ := hleaf
        have hAhiN := hVA.2.1
        have hBhiN := hVB.2.1
        have hbe : blockEnergy e G (getTree idA).1.1 (getTree idA).1.2.1 (getTree idB).1.1 (getTree idB).1.2.1 =
            ∫ x, (∫ y, Real.log |x - y| * pwPiece e G (getTree idB).1.1 y) * pwPiece e G (getTree idA).1.1 x := by
          unfold blockEnergy
          rw [hLA, hLB, Nat.Ico_succ_singleton, Nat.Ico_succ_singleton, Finset.sum_singleton, Finset.sum_singleton]
        rw [hbe]
        simpa using InIv_scaleInt 2 (evalSegPair_sound hD (by omega) (by omega))
      · rw [ite_eq_right hleaf] at hok ⊢
        by_cases hsplitA : (!decide ((getTree idA).1.2.1 = (getTree idA).1.1 + 1) && (decide ((getTree idA).1.2.2.2.1 ≥ (getTree idB).1.2.2.2.1) || decide ((getTree idB).1.2.1 = (getTree idB).1.1 + 1))) = true
        · rw [ite_eq_left hsplitA] at hok ⊢
          have hnotLeafA : (getTree idA).1.2.1 ≠ (getTree idA).1.1 + 1 := by
            simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hsplitA
            exact hsplitA.1
          obtain ⟨hL1, hMid, hR2⟩ := hChA hnotLeafA
          have hr1 : (evalEnergyOffdiag getTree getKnot getHeight getSlope fuel (getTree idA).2.1 idB).1 = true := by
            by_contra hc
            rw [Bool.eq_false_iff.mpr hc] at hok
            simp at hok
          rw [hr1] at hok ⊢
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok ⊢
          have h1 := ih (getTree idA).2.1 idB hr1
          have h2 := ih (getTree idA).2.2 idB hok
          have hLlo := (hT (getTree idA).2.1).1.1
          have hRlo := (hT (getTree idA).2.2).1.1
          have hsplit : 2 * blockEnergy e G (getTree idA).1.1 (getTree idA).1.2.1 (getTree idB).1.1 (getTree idB).1.2.1 =
              2 * blockEnergy e G (getTree (getTree idA).2.1).1.1 (getTree (getTree idA).2.1).1.2.1 (getTree idB).1.1 (getTree idB).1.2.1 +
              2 * blockEnergy e G (getTree (getTree idA).2.2).1.1 (getTree (getTree idA).2.2).1.2.1 (getTree idB).1.1 (getTree idB).1.2.1 := by
            rw [← mul_add, ← hL1, ← hR2, ← hMid]
            congr 1
            exact blockEnergy_split_left hLlo.le (by omega)
          rw [hsplit]
          exact InIv_add h1 h2
        · rw [ite_eq_right hsplitA] at hok ⊢
          have hnotLeafB : (getTree idB).1.2.1 ≠ (getTree idB).1.1 + 1 := by
            intro hLB
            have hLA : (getTree idA).1.2.1 = (getTree idA).1.1 + 1 := by
              by_contra hnotA; apply hsplitA
              simp [hnotA, hLB]
            apply hleaf; simp [hLA, hLB]
          obtain ⟨hL1, hMid, hR2⟩ := hChB hnotLeafB
          have hr1 : (evalEnergyOffdiag getTree getKnot getHeight getSlope fuel idA (getTree idB).2.1).1 = true := by
            by_contra hc
            rw [Bool.eq_false_iff.mpr hc] at hok
            simp at hok
          rw [hr1] at hok ⊢
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok ⊢
          have h1 := ih idA (getTree idB).2.1 hr1
          have h2 := ih idA (getTree idB).2.2 hok
          have hLlo := (hT (getTree idB).2.1).1.1
          have hRlo := (hT (getTree idB).2.2).1.1
          have hsplit : 2 * blockEnergy e G (getTree idA).1.1 (getTree idA).1.2.1 (getTree idB).1.1 (getTree idB).1.2.1 =
              2 * blockEnergy e G (getTree idA).1.1 (getTree idA).1.2.1 (getTree (getTree idB).2.1).1.1 (getTree (getTree idB).2.1).1.2.1 +
              2 * blockEnergy e G (getTree idA).1.1 (getTree idA).1.2.1 (getTree (getTree idB).2.2).1.1 (getTree (getTree idB).2.2).1.2.1 := by
            rw [← mul_add, ← hL1, ← hR2, ← hMid]
            congr 1
            exact blockEnergy_split_right hLlo.le (by omega)
          rw [hsplit]
          exact InIv_add h1 h2

theorem evalEnergyDiag_sound {N : ℕ} {e G : ℕ → ℝ} {getTree : Nat → TreeNode}
    {getKnot : Nat → Int} {getHeight getSlope : Nat → Iv}
    (hD : DataValid N e G getKnot getHeight getSlope) (hT : TreeValid N e G getTree) :
    ∀ (fuel idA : Nat),
      (evalEnergyDiag getTree getKnot getHeight getSlope fuel idA).1 = true →
      InIv (blockEnergy e G (getTree idA).1.1 (getTree idA).1.2.1 (getTree idA).1.1 (getTree idA).1.2.1)
        (evalEnergyDiag getTree getKnot getHeight getSlope fuel idA).2 := by
  intro fuel
  induction fuel with
  | zero => intro idA h; simp [evalEnergyDiag] at h
  | succ fuel ih =>
    intro idA hok
    unfold evalEnergyDiag at hok ⊢
    dsimp only at hok ⊢
    obtain ⟨hVA, _, hChA⟩ := hT idA
    by_cases hleaf : ((getTree idA).1.2.1 == (getTree idA).1.1 + 1) = true
    · rw [ite_eq_left hleaf]
      simp only [beq_iff_eq] at hleaf
      have hAhiN := hVA.2.1
      have hbe : blockEnergy e G (getTree idA).1.1 (getTree idA).1.2.1 (getTree idA).1.1 (getTree idA).1.2.1 =
          ∫ x, (∫ y, Real.log |x - y| * pwPiece e G (getTree idA).1.1 y) * pwPiece e G (getTree idA).1.1 x := by
        unfold blockEnergy
        rw [hleaf, Nat.Ico_succ_singleton, Finset.sum_singleton, Finset.sum_singleton]
      rw [hbe]
      exact evalSegPair_sound hD (by omega) (by omega)
    · rw [ite_eq_right hleaf] at hok ⊢
      have hnotLeaf : (getTree idA).1.2.1 ≠ (getTree idA).1.1 + 1 := by
        intro heq; apply hleaf; simp [heq]
      obtain ⟨hL1, hMid, hR2⟩ := hChA hnotLeaf
      have hrL : (evalEnergyDiag getTree getKnot getHeight getSlope fuel (getTree idA).2.1).1 = true := by
        by_contra hc
        rw [Bool.eq_false_iff.mpr hc] at hok
        simp at hok
      rw [hrL] at hok ⊢
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok ⊢
      have hrR : (evalEnergyDiag getTree getKnot getHeight getSlope fuel (getTree idA).2.2).1 = true := by
        by_contra hc
        rw [Bool.eq_false_iff.mpr hc] at hok
        simp at hok
      rw [hrR] at hok ⊢
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok ⊢
      have h1 := ih (getTree idA).2.1 hrL
      have h2 := ih (getTree idA).2.2 hrR
      have h3 := evalEnergyOffdiag_sound hD hT fuel (getTree idA).2.1 (getTree idA).2.2 hok
      have hLlo := (hT (getTree idA).2.1).1.1
      have hRlo := (hT (getTree idA).2.2).1.1
      have hsplit := blockEnergy_diag_split (G := G) hD.1 (lo := (getTree idA).1.1) (mid := (getTree (getTree idA).2.1).1.2.1)
        (hi := (getTree idA).1.2.1) (by omega) (by omega) hVA.2.1
      rw [hsplit, ← hL1, ← hR2, hMid]
      rw [hMid] at h1 h3
      exact InIv_add (InIv_add h1 h2) h3

end Trace86.Fmm

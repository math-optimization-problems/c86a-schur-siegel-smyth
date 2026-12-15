module

public import Trace86.FmmKronSound

@[expose] public section

open Real AuxCore

namespace Trace86.Fmm

private theorem natConvCoeff_le_mul {as bs : List ℕ} {n MA MB k : ℕ}
    (ha : as.length = n) (hb : bs.length = n)
    (haM : ∀ i < n, as.getD i 0 ≤ MA) (hbM : ∀ j < n, bs.getD j 0 ≤ MB) :
    natConvCoeff as bs k ≤ n * (MA * MB) := by
  unfold natConvCoeff
  rw [ha, hb]
  have h1 : ∀ i ∈ Finset.range n,
      (∑ j ∈ Finset.range n, if i + j = k then as.getD i 0 * bs.getD j 0 else 0) ≤ MA * MB := by
    intro i hi
    have hin : i < n := Finset.mem_range.mp hi
    by_cases h : i ≤ k ∧ k - i < n
    · rw [Finset.sum_eq_single (k - i)]
      · rw [ite_eq_left (by omega)]
        exact Nat.mul_le_mul (haM i hin) (hbM (k - i) h.2)
      · intro j _ hne; rw [ite_eq_right (by omega)]
      · intro hnot; exfalso; apply hnot; exact Finset.mem_range.mpr h.2
    · rw [Finset.sum_eq_zero]
      · exact Nat.zero_le _
      · intro j hj; have hjn := Finset.mem_range.mp hj; rw [ite_eq_right (by omega)]
  exact (Finset.sum_le_sum h1).trans (by simp [Finset.sum_const])

private theorem binom_f14_ident :
    (List.range 15).all (fun k =>
      (List.range (k + 1)).all (fun i =>
        f14List.getD i 0 * f14List.getD (k - i) 0 == Nat.choose k i * (fact14 * f14List.getD k 0))) = true := by
  decide

private theorem binomDens14_eq :
    (List.range 15).all (fun k =>
      binomDens14.getD k 0 == S * (fact14 * f14List.getD k 0) && decide (0 < binomDens14.getD k 0)) = true := by
  decide

private theorem binom_bounds_ok :
    0 < B_BIN ∧ 15 * (M2_BIN * M2_BIN) < B_BIN ∧ 15 * (M_BIN * M2_BIN) < B_BIN ∧
    15 * (M_BIN * M_BIN) < B_BIN ∧ f14List.length = 15 ∧ binomDens14.length = 15 := by
  decide

theorem kronConvBinomOpt_spec {a b res : List Iv} {fa fb : ℕ → ℝ}
    (haLen : a.length = 15) (hbLen : b.length = 15)
    (hfa : ∀ i < 15, InIv (fa i) (a.getD i ivZero))
    (hfb : ∀ j < 15, InIv (fb j) (b.getD j ivZero))
    (hres : kronConvBinomOpt a b = some res) :
    res.length = 15 ∧
    ∀ k < 15, InIv (∑ r ∈ Finset.range (k + 1), ((Nat.choose k r : ℕ) : ℝ) * (fa r * fb (k - r)))
      (res.getD k ivZero) := by
  obtain ⟨hBpos, hB1, hB2, hB3, hf14Len, hdenLen⟩ := binom_bounds_ok
  unfold kronConvBinomOpt at hres
  dsimp only at hres
  set aSc := scaleIvNatList f14List a
  set bSc := scaleIvNatList f14List b
  set sa := splitMidRad aSc
  set sb := splitMidRad bSc
  have haSc := scaleIvNatList_spec f14List a fa (by omega) (fun i hi => hfa i (by omega))
  have hbSc := scaleIvNatList_spec f14List b fb (by omega) (fun j hj => hfb j (by omega))
  have hsaLen := splitMidRad_len aSc
  have hsbLen := splitMidRad_len bSc
  cases hpa : (packBiasedChk B_BIN M2_BIN MI_BIN sa.1).1 <;> rw [hpa] at hres
  · simp at hres
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hres
  cases hpb : (packBiasedChk B_BIN M2_BIN MI_BIN sb.1).1 <;> rw [hpb] at hres
  · simp at hres
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hres
  cases hpra : (packNatChk B_BIN M_BIN sa.2.1).1 <;> rw [hpra] at hres
  · simp at hres
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hres
  cases hprb : (packNatChk B_BIN M_BIN sb.2.1).1 <;> rw [hprb] at hres
  · simp at hres
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hres
  cases hpma : (packNatChk B_BIN M_BIN sa.2.2.1).1 <;> rw [hpma] at hres
  · simp at hres
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hres
  cases hphb : (packNatChk B_BIN M2_BIN sb.2.2.2).1 <;> rw [hphb] at hres
  · simp at hres
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hres
  obtain ⟨haB, haPk⟩ := packBiasedChk_spec B_BIN M2_BIN MI_BIN sa.1 hpa
  obtain ⟨hbB, hbPk⟩ := packBiasedChk_spec B_BIN M2_BIN MI_BIN sb.1 hpb
  obtain ⟨hraB, hraPk⟩ := packNatChk_spec B_BIN M_BIN sa.2.1 hpra
  obtain ⟨hrbB, hrbPk⟩ := packNatChk_spec B_BIN M_BIN sb.2.1 hprb
  obtain ⟨hmaB, hmaPk⟩ := packNatChk_spec B_BIN M_BIN sa.2.2.1 hpma
  obtain ⟨hhbB, hhbPk⟩ := packNatChk_spec B_BIN M2_BIN sb.2.2.2 hphb
  have h15a : sa.1.length = 15 := by rw [hsaLen.1, haSc.1, hf14Len]
  have h15b : sb.1.length = 15 := by rw [hsbLen.1, hbSc.1, hf14Len]
  have h15ra : sa.2.1.length = 15 := by rw [hsaLen.2.1, haSc.1, hf14Len]
  have h15rb : sb.2.1.length = 15 := by rw [hsbLen.2.1, hbSc.1, hf14Len]
  have h15ma : sa.2.2.1.length = 15 := by rw [hsaLen.2.2.1, haSc.1, hf14Len]
  have h15hb : sb.2.2.2.length = 15 := by rw [hsbLen.2.2.2, hbSc.1, hf14Len]
  set asN := sa.1.map fun x => (x + MI_BIN).toNat
  set bsN := sb.1.map fun x => (x + MI_BIN).toNat
  have hasNLen : asN.length = 15 := by simp [asN, h15a]
  have hbsNLen : bsN.length = 15 := by simp [bsN, h15b]
  have hasNM : ∀ i < 15, asN.getD i 0 ≤ M2_BIN := fun i hi => by
    have h0 := (haB i (by omega)).2
    simpa [asN, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (by omega : i < sa.1.length)] using h0
  have hbsNM : ∀ j < 15, bsN.getD j 0 ≤ M2_BIN := fun j hj => by
    have h0 := (hbB j (by omega)).2
    simpa [bsN, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (by omega : j < sb.1.length)] using h0
  have hpAs := prefixSums_spec sa.1
  have hpBs := prefixSums_spec sb.1
  have hrads := listNatAdd_spec (unpackBase B_BIN 15 (Nat.mul (packNatChk B_BIN M_BIN sa.2.1).2 (packNatChk B_BIN M2_BIN sb.2.2.2).2))
    (unpackBase B_BIN 15 (Nat.mul (packNatChk B_BIN M_BIN sa.2.2.1).2 (packNatChk B_BIN M_BIN sb.2.1).2))
    (by simp [unpackBase_len])
  have hunb := unbiasDivPrefix_spec MI_BIN MI_BIN MM_BIN 0 binomDens14
    (unpackBase B_BIN 15 (Nat.mul (packBiasedChk B_BIN M2_BIN MI_BIN sa.1).2 (packBiasedChk B_BIN M2_BIN MI_BIN sb.1).2))
    (prefixSums sa.1) (prefixSums sb.1)
    (listNatAdd (unpackBase B_BIN 15 (Nat.mul (packNatChk B_BIN M_BIN sa.2.1).2 (packNatChk B_BIN M2_BIN sb.2.2.2).2))
      (unpackBase B_BIN 15 (Nat.mul (packNatChk B_BIN M_BIN sa.2.2.1).2 (packNatChk B_BIN M_BIN sb.2.1).2)))
    (by simp [unpackBase_len, hdenLen]) (by omega) (by omega) (by rw [hrads.1, unpackBase_len, hdenLen])
  rw [← hres]
  refine ⟨by rw [hunb.1, hdenLen], fun k hk => ?_⟩
  rw [hunb.2 k (by omega)]
  have hl_eq : (unpackBase B_BIN 15 (Nat.mul (packBiasedChk B_BIN M2_BIN MI_BIN sa.1).2 (packBiasedChk B_BIN M2_BIN MI_BIN sb.1).2)).getD k 0 =
      natConvCoeff asN bsN k := by
    rw [haPk, hbPk]
    exact unpackBase_mul_getD hBpos (fun m _ => lt_of_le_of_lt (natConvCoeff_le_mul hasNLen hbsNLen hasNM hbsNM) hB1) hk (by omega)
  have hr1_eq : (unpackBase B_BIN 15 (Nat.mul (packNatChk B_BIN M_BIN sa.2.1).2 (packNatChk B_BIN M2_BIN sb.2.2.2).2)).getD k 0 =
      natConvCoeff sa.2.1 sb.2.2.2 k := by
    rw [hraPk, hhbPk]
    exact unpackBase_mul_getD hBpos (fun m _ => lt_of_le_of_lt (natConvCoeff_le_mul h15ra h15hb (fun i hi => hraB i (by omega)) (fun j hj => hhbB j (by omega))) hB2) hk (by omega)
  have hr2_eq : (unpackBase B_BIN 15 (Nat.mul (packNatChk B_BIN M_BIN sa.2.2.1).2 (packNatChk B_BIN M_BIN sb.2.1).2)).getD k 0 =
      natConvCoeff sa.2.2.1 sb.2.1 k := by
    rw [hmaPk, hrbPk]
    exact unpackBase_mul_getD hBpos (fun m _ => lt_of_le_of_lt (natConvCoeff_le_mul h15ma h15rb (fun i hi => hmaB i (by omega)) (fun j hj => hrbB j (by omega))) hB3) hk (by omega)
  rw [hl_eq, hpAs.2 k (by omega), hpBs.2 k (by omega), hrads.2 k (by rw [unpackBase_len]; exact hk), hr1_eq, hr2_eq]
  have hunb_mid : (natConvCoeff asN bsN k : ℤ) - MI_BIN * ∑ i ∈ Finset.range (k + 1), sa.1.getD i 0 -
      MI_BIN * ∑ j ∈ Finset.range (k + 1), sb.1.getD j 0 - (((0 + k + 1) * MM_BIN : ℕ) : ℤ) =
      ∑ i ∈ Finset.range (k + 1), sa.1.getD i 0 * sb.1.getD (k - i) 0 := by
    have hMM : MM_BIN = M_BIN * M_BIN := rfl
    simpa [asN, bsN, MI_BIN, hMM, Nat.zero_add] using
      biased_conv_unbias hk h15a h15b (fun i hi => (haB i (by omega)).1) (fun j hj => (hbB j (by omega)).1)
  rw [hunb_mid, natConvCoeff_prefix h15ra h15hb hk, natConvCoeff_prefix h15ma h15rb hk]
  have hden_chk := List.all_eq_true.mp binomDens14_eq k (List.mem_range.mpr hk)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hden_chk
  obtain ⟨hdenEq, hdenPos⟩ := hden_chk
  have hAerr : ∀ i ≤ k, |(S : ℝ) * ((f14List.getD i 0 : ℝ) * fa i) - (sa.1.getD i 0 : ℝ)| ≤ (sa.2.1.getD i 0 : ℝ) := by
    intro i hi
    have hgd := splitMidRad_getD aSc i (by rw [haSc.1, hf14Len]; omega)
    rw [hgd.1, hgd.2.1]
    exact ivToMidRad_spec (haSc.2 i (by omega))
  have hBerr : ∀ j ≤ k, |(S : ℝ) * ((f14List.getD j 0 : ℝ) * fb j) - (sb.1.getD j 0 : ℝ)| ≤ (sb.2.1.getD j 0 : ℝ) := by
    intro j hj
    have hgd := splitMidRad_getD bSc j (by rw [hbSc.1, hf14Len]; omega)
    rw [hgd.1, hgd.2.1]
    exact ivToMidRad_spec (hbSc.2 j (by omega))
  have herr := conv_err_bound hAerr hBerr
  have hsum_eq : ∑ i ∈ Finset.range (k + 1),
      ((S : ℝ) * ((f14List.getD i 0 : ℝ) * fa i)) * ((S : ℝ) * ((f14List.getD (k - i) 0 : ℝ) * fb (k - i))) =
      (S : ℝ) * ((binomDens14.getD k 0 : ℝ) * ∑ r ∈ Finset.range (k + 1), ((Nat.choose k r : ℕ) : ℝ) * (fa r * fb (k - r))) := by
    rw [hdenEq, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hfi := beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp binom_f14_ident k (List.mem_range.mpr hk)) i (List.mem_range.mpr (by omega)))
    have hfiR : (f14List.getD i 0 : ℝ) * (f14List.getD (k - i) 0 : ℝ) =
        ((Nat.choose k i : ℕ) : ℝ) * ((fact14 : ℝ) * (f14List.getD k 0 : ℝ)) := by exact_mod_cast hfi
    push_cast
    linear_combination (S : ℝ) ^ 2 * fa i * fb (k - i) * hfiR
  have hr1R : (∑ i ∈ Finset.range (k + 1), (sa.2.1.getD i 0 : ℝ) * (((sb.1.getD (k - i) 0).natAbs + sb.2.1.getD (k - i) 0 : ℕ) : ℝ)) =
      ((∑ i ∈ Finset.range (k + 1), sa.2.1.getD i 0 * sb.2.2.2.getD (k - i) 0 : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hgd := splitMidRad_getD bSc (k - i) (by rw [hbSc.1, hf14Len]; omega)
    rw [hgd.1, hgd.2.1, hgd.2.2.2]; push_cast; rfl
  have hr2R : (∑ i ∈ Finset.range (k + 1), ((sa.1.getD i 0).natAbs : ℝ) * (sb.2.1.getD (k - i) 0 : ℝ)) =
      ((∑ i ∈ Finset.range (k + 1), sa.2.2.1.getD i 0 * sb.2.1.getD (k - i) 0 : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hgd := splitMidRad_getD aSc i (by rw [haSc.1, hf14Len]; omega)
    rw [hgd.1, hgd.2.2.1]; push_cast; rfl
  rw [hsum_eq, hr1R, hr2R, abs_le] at herr
  have hdenR : (0 : ℝ) < (binomDens14.getD k 0 : ℝ) := by exact_mod_cast hdenPos
  constructor
  · refine (fdiv_le hdenPos).trans ?_
    rw [div_le_iff₀ hdenR]
    push_cast at herr ⊢; linarith [herr.1]
  · refine le_trans ?_ (le_cdiv hdenPos)
    rw [le_div_iff₀ hdenR]
    push_cast at herr ⊢; linarith [herr.2]

private theorem l2l_const_check :
    l2lPosPacked = (packBiasedChk B_L2L M2B_L2L MBI_L2L l2lPosK).2 ∧
    (packBiasedChk B_L2L M2B_L2L MBI_L2L l2lPosK).1 = true ∧
    l2lNegPacked = (packBiasedChk B_L2L M2B_L2L MBI_L2L l2lNegK).2 ∧
    (packBiasedChk B_L2L M2B_L2L MBI_L2L l2lNegK).1 = true ∧
    l2lAbsPacked = (packNatChk B_L2L MB_L2L l2lAbsK).2 ∧
    (packNatChk B_L2L MB_L2L l2lAbsK).1 = true ∧
    l2lPosPB = prefixSums l2lPosK ∧
    l2lNegPB = prefixSums l2lNegK := by
  decide +kernel

private theorem l2l_meta_check :
    0 < B_L2L ∧ 15 * (M2A_L2L * M2B_L2L) < B_L2L ∧ 15 * (MA_L2L * MB_L2L) < B_L2L ∧
    fact15Rev.length = 15 ∧ l2lDens.length = 15 ∧ l2lPosK.length = 15 ∧ l2lNegK.length = 15 ∧ l2lAbsK.length = 15 ∧
    (List.range 15).all (fun t => l2lAbsK.getD t 0 == (l2lPosK.getD t 0).natAbs && l2lAbsK.getD t 0 == (l2lNegK.getD t 0).natAbs) = true ∧
    (List.range 15).all (fun m => decide (0 < l2lDens.getD m 0) &&
      (List.range (m + 1)).all (fun u =>
        (fact15Rev.getD u 0 : ℤ) * l2lPosK.getD (m - u) 0 == ((Nat.choose (14 - u) (14 - m) * l2lDens.getD m 0 : ℕ) : ℤ) &&
        (fact15Rev.getD u 0 : ℤ) * l2lNegK.getD (m - u) 0 == (-1 : ℤ) ^ (m - u) * ((Nat.choose (14 - u) (14 - m) * l2lDens.getD m 0 : ℕ) : ℤ))) = true := by
  decide

theorem kronL2LShiftOpt_spec {Ls res : List Iv} {f : ℕ → ℝ} {sign : ℤ}
    (hLen : Ls.length = 15) (hsign : sign = 1 ∨ sign = -1)
    (hLs : ∀ k < 15, InIv (f k) (Ls.getD k ivZero))
    (hres : kronL2LShiftOpt Ls sign = some res) :
    res.length = 15 ∧
    ∀ j < 15, InIv (∑ k ∈ Finset.Ico j 15, ((Nat.choose k j : ℕ) : ℝ) * (sign : ℝ) ^ (k - j) * f k)
      (res.getD j ivZero) := by
  obtain ⟨hpPk, hpOk, hnPk, hnOk, haPk, haOk, hpPB, hnPB⟩ := l2l_const_check
  obtain ⟨hBpos, hB1, hB2, hfLen, hdLen, hkpLen, hknLen, hkaLen, habsChk, hidChk⟩ := l2l_meta_check
  unfold kronL2LShiftOpt at hres
  dsimp only at hres
  set vSc := scaleIvNatList fact15Rev Ls.reverse
  set sv := splitMidRad vSc
  have hLsRev : ∀ u < 15, InIv (f (14 - u)) (Ls.reverse.getD u ivZero) := fun u hu => by
    have hget : Ls.reverse.getD u ivZero = Ls.getD (14 - u) ivZero := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_reverse (by rw [hLen]; exact hu), hLen]
    rw [hget]; exact hLs (14 - u) (by omega)
  have hvSc := scaleIvNatList_spec fact15Rev Ls.reverse (fun u => f (14 - u)) (by simp [hLen, hfLen])
    (fun u hu => hLsRev u (by omega))
  have hsvLen := splitMidRad_len vSc
  cases hpv : (packBiasedChk B_L2L M2A_L2L MAI_L2L sv.1).1 <;> rw [hpv] at hres
  · simp at hres
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hres
  cases hprv : (packNatChk B_L2L MA_L2L sv.2.1).1 <;> rw [hprv] at hres
  · simp at hres
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hres
  obtain ⟨hvB, hvPk⟩ := packBiasedChk_spec B_L2L M2A_L2L MAI_L2L sv.1 hpv
  obtain ⟨hrvB, hrvPk⟩ := packNatChk_spec B_L2L MA_L2L sv.2.1 hprv
  obtain ⟨habsB, habsPk⟩ := packNatChk_spec B_L2L MB_L2L l2lAbsK haOk
  have h15v : sv.1.length = 15 := by rw [hsvLen.1, hvSc.1, hfLen]
  have h15rv : sv.2.1.length = 15 := by rw [hsvLen.2.1, hvSc.1, hfLen]
  set kList : List ℤ := if sign = -1 then l2lNegK else l2lPosK
  have hkOk : (packBiasedChk B_L2L M2B_L2L MBI_L2L kList).1 = true := by
    rcases hsign with rfl | rfl
    · simpa [kList] using hpOk
    · simpa [kList] using hnOk
  have hkLen : kList.length = 15 := by
    rcases hsign with rfl | rfl
    · simpa [kList] using hkpLen
    · simpa [kList] using hknLen
  have hres' : (unbiasDivPrefix MAI_L2L MBI_L2L MAMB_L2L 0 l2lDens
      (unpackBase B_L2L 15 (Nat.mul (packBiasedChk B_L2L M2A_L2L MAI_L2L sv.1).2 (packBiasedChk B_L2L M2B_L2L MBI_L2L kList).2))
      (prefixSums sv.1) (prefixSums kList)
      (unpackBase B_L2L 15 (Nat.mul (packNatChk B_L2L MA_L2L sv.2.1).2 l2lAbsPacked))).reverse = res := by
    rcases hsign with rfl | rfl
    · simp only [kList, show ¬((1 : ℤ) = -1) by decide, ↓reduceIte, ← hpPk, ← hpPB]; exact hres
    · simp only [kList, ↓reduceIte, ← hnPk, ← hnPB]; exact hres
  obtain ⟨hkB, hkPk⟩ := packBiasedChk_spec B_L2L M2B_L2L MBI_L2L kList hkOk
  set vsN := sv.1.map fun x => (x + MAI_L2L).toNat
  set ksN := kList.map fun x => (x + MBI_L2L).toNat
  have hvsNLen : vsN.length = 15 := by simp [vsN, h15v]
  have hksNLen : ksN.length = 15 := by simp [ksN, hkLen]
  have hvsNM : ∀ i < 15, vsN.getD i 0 ≤ M2A_L2L := fun i hi => by
    have h0 := (hvB i (by omega)).2
    simpa [vsN, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (by omega : i < sv.1.length)] using h0
  have hksNM : ∀ t < 15, ksN.getD t 0 ≤ M2B_L2L := fun t ht => by
    have h0 := (hkB t (by omega)).2
    simpa [ksN, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (by omega : t < kList.length)] using h0
  have hpAs := prefixSums_spec sv.1
  have hpKs := prefixSums_spec kList
  have hunb := unbiasDivPrefix_spec MAI_L2L MBI_L2L MAMB_L2L 0 l2lDens
    (unpackBase B_L2L 15 (Nat.mul (packBiasedChk B_L2L M2A_L2L MAI_L2L sv.1).2 (packBiasedChk B_L2L M2B_L2L MBI_L2L kList).2))
    (prefixSums sv.1) (prefixSums kList)
    (unpackBase B_L2L 15 (Nat.mul (packNatChk B_L2L MA_L2L sv.2.1).2 l2lAbsPacked))
    (by simp [unpackBase_len, hdLen]) (by omega) (by omega) (by simp [unpackBase_len, hdLen])
  rw [← hres']
  refine ⟨by rw [List.length_reverse, hunb.1, hdLen], fun j hj => ?_⟩
  simp only [List.getD_eq_getElem?_getD, List.getElem?_reverse (by rw [hunb.1, hdLen]; exact hj), hunb.1, hdLen]
  rw [← List.getD_eq_getElem?_getD, hunb.2 (14 - j) (by omega)]
  set m := 14 - j
  have hm15 : m < 15 := by omega
  have hl_eq : (unpackBase B_L2L 15 (Nat.mul (packBiasedChk B_L2L M2A_L2L MAI_L2L sv.1).2 (packBiasedChk B_L2L M2B_L2L MBI_L2L kList).2)).getD m 0 =
      natConvCoeff vsN ksN m := by
    rw [hvPk, hkPk]
    exact unpackBase_mul_getD hBpos (fun k' _ => lt_of_le_of_lt (natConvCoeff_le_mul hvsNLen hksNLen hvsNM hksNM) hB1) hm15 (by omega)
  have hr_eq : (unpackBase B_L2L 15 (Nat.mul (packNatChk B_L2L MA_L2L sv.2.1).2 l2lAbsPacked)).getD m 0 =
      natConvCoeff sv.2.1 l2lAbsK m := by
    rw [hrvPk, haPk, habsPk]
    exact unpackBase_mul_getD hBpos (fun k' _ => lt_of_le_of_lt (natConvCoeff_le_mul h15rv hkaLen (fun i hi => hrvB i (by omega)) (fun t ht => habsB t (by omega))) hB2) hm15 (by omega)
  rw [hl_eq, hpAs.2 m (by omega), hpKs.2 m (by omega), hr_eq]
  have hunb_mid : (natConvCoeff vsN ksN m : ℤ) - MBI_L2L * ∑ i ∈ Finset.range (m + 1), sv.1.getD i 0 -
      MAI_L2L * ∑ t ∈ Finset.range (m + 1), kList.getD t 0 - (((0 + m + 1) * MAMB_L2L : ℕ) : ℤ) =
      ∑ u ∈ Finset.range (m + 1), sv.1.getD u 0 * kList.getD (m - u) 0 := by
    have hMM : MAMB_L2L = MA_L2L * MB_L2L := rfl
    simpa [vsN, ksN, MAI_L2L, MBI_L2L, hMM, Nat.zero_add] using
      biased_conv_unbias hm15 h15v hkLen (fun i hi => (hvB i (by omega)).1) (fun t ht => (hkB t (by omega)).1)
  rw [hunb_mid, natConvCoeff_prefix h15rv hkaLen hm15]
  have hmChk := List.all_eq_true.mp hidChk m (List.mem_range.mpr hm15)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hmChk
  obtain ⟨hdenPos, hidentAll⟩ := hmChk
  have hAerr : ∀ u ≤ m, |(S : ℝ) * ((fact15Rev.getD u 0 : ℝ) * f (14 - u)) - (sv.1.getD u 0 : ℝ)| ≤ (sv.2.1.getD u 0 : ℝ) := by
    intro u hu
    have hgd := splitMidRad_getD vSc u (by rw [hvSc.1, hfLen]; omega)
    rw [hgd.1, hgd.2.1]
    exact ivToMidRad_spec (hvSc.2 u (by omega))
  have herr := conv_err_bound (fy := fun t => (kList.getD t 0 : ℝ)) (mB := fun t => kList.getD t 0)
    (rB := fun _ => 0) hAerr (fun _ _ => by simp)
  have hradR : (∑ u ∈ Finset.range (m + 1), (sv.2.1.getD u 0 : ℝ) * (((kList.getD (m - u) 0).natAbs + 0 : ℕ) : ℝ)) +
      (∑ u ∈ Finset.range (m + 1), ((sv.1.getD u 0).natAbs : ℝ) * ((0 : ℕ) : ℝ)) =
      ((∑ u ∈ Finset.range (m + 1), sv.2.1.getD u 0 * l2lAbsK.getD (m - u) 0 : ℕ) : ℝ) := by
    simp only [Nat.cast_zero, mul_zero, Finset.sum_const_zero, add_zero, Nat.cast_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hum : m - u < 15 := by have := Finset.mem_range.mp hu; omega
    have ha0 := List.all_eq_true.mp habsChk (m - u) (List.mem_range.mpr hum)
    simp only [Bool.and_eq_true, beq_iff_eq] at ha0
    rcases hsign with rfl | rfl
    · dsimp [kList]; rw [← ha0.1]; push_cast; rfl
    · dsimp [kList]; rw [← ha0.2]; push_cast; rfl
  have hsum_eq : ∑ u ∈ Finset.range (m + 1),
      ((S : ℝ) * ((fact15Rev.getD u 0 : ℝ) * f (14 - u))) * (kList.getD (m - u) 0 : ℝ) =
      (S : ℝ) * ((l2lDens.getD m 0 : ℝ) * ∑ k ∈ Finset.Ico j 15, ((Nat.choose k j : ℕ) : ℝ) * (sign : ℝ) ^ (k - j) * f k) := by
    have hIco : ∑ k ∈ Finset.Ico j 15, ((Nat.choose k j : ℕ) : ℝ) * (sign : ℝ) ^ (k - j) * f k =
        ∑ u ∈ Finset.range (m + 1), ((Nat.choose (14 - u) j : ℕ) : ℝ) * (sign : ℝ) ^ (m - u) * f (14 - u) := by
      refine Finset.sum_bij (fun k _ => 14 - k) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega
      · intro k1 hk1 k2 hk2 heq; rw [Finset.mem_Ico] at hk1 hk2; omega
      · intro u hu; rw [Finset.mem_range] at hu; exact ⟨14 - u, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk; rw [Finset.mem_Ico] at hk
        simp only [show 14 - (14 - k) = k by omega, show m - (14 - k) = k - j by omega]
    rw [hIco, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hum : u ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
    have hid := List.all_eq_true.mp hidentAll u (List.mem_range.mpr (by omega))
    simp only [Bool.and_eq_true, beq_iff_eq] at hid
    have hmj : 14 - m = j := by omega
    rcases hsign with rfl | rfl
    · have hR : ((fact15Rev.getD u 0 : ℝ) * (l2lPosK.getD (m - u) 0 : ℝ)) =
          ((Nat.choose (14 - u) j : ℕ) : ℝ) * (l2lDens.getD m 0 : ℝ) := by
        have := congrArg (Int.cast (R := ℝ)) hid.1
        rw [hmj] at this; push_cast at this; exact this
      dsimp [kList]; simp only [Int.cast_one, one_pow, mul_one]
      linear_combination (S : ℝ) * f (14 - u) * hR
    · have hR : ((fact15Rev.getD u 0 : ℝ) * (l2lNegK.getD (m - u) 0 : ℝ)) =
          (-1 : ℝ) ^ (m - u) * (((Nat.choose (14 - u) j : ℕ) : ℝ) * (l2lDens.getD m 0 : ℝ)) := by
        have := congrArg (Int.cast (R := ℝ)) hid.2
        rw [hmj] at this; push_cast at this; exact this
      dsimp [kList]; simp only [Int.cast_neg, Int.cast_one]
      linear_combination (S : ℝ) * f (14 - u) * hR
  rw [hsum_eq, hradR, abs_le] at herr
  have hdenR : (0 : ℝ) < (l2lDens.getD m 0 : ℝ) := by exact_mod_cast hdenPos
  constructor
  · refine (fdiv_le hdenPos).trans ?_
    rw [div_le_iff₀ hdenR]; push_cast at herr ⊢; linarith [herr.1]
  · refine le_trans ?_ (le_cdiv hdenPos)
    rw [le_div_iff₀ hdenR]; push_cast at herr ⊢; linarith [herr.2]

private theorem m2l_const_check :
    m2lPacked = (packBiasedChk B_M2L M2B_M2L MBI_M2L m2lK).2 ∧
    (packBiasedChk B_M2L M2B_M2L MBI_M2L m2lK).1 = true ∧
    m2lAbsPacked = (packNatChk B_M2L MB_M2L m2lAbsK).2 ∧
    (packNatChk B_M2L MB_M2L m2lAbsK).1 = true ∧
    m2lPB = prefixSums m2lK := by
  decide +kernel

private theorem m2l_meta_check :
    0 < B_M2L ∧ 14 * (M2A_M2L * M2B_M2L) < B_M2L ∧ 14 * (MA_M2L * MB_M2L) < B_M2L ∧
    f14List14.length = 14 ∧ m2lDens.length = 14 ∧ m2lK.length = 14 ∧ m2lAbsK.length = 14 ∧
    (List.range 14).all (fun u => m2lAbsK.getD u 0 == (m2lK.getD u 0).natAbs) = true ∧
    (List.range 14).all (fun m => decide (0 < m2lDens.getD m 0) &&
      (List.range (m + 1)).all (fun t =>
        ((14 - (m - t) : ℕ) : ℤ) * ((f14List14.getD t 0 : ℕ) : ℤ) * m2lK.getD (m - t) 0 ==
        (-1 : ℤ) ^ (14 - (m - t) - 1) * ((Nat.choose (14 - (m - t)) (14 - m) * m2lDens.getD m 0 : ℕ) : ℤ))) = true := by
  decide

theorem kronAddM2LJsOpt_spec {bM res : List Iv} {fb : ℕ → ℝ}
    (hbLen : 14 ≤ bM.length)
    (hfb : ∀ k < 15, InIv (fb k) (bM.getD k ivZero))
    (hres : kronAddM2LJsOpt bM = some res) :
    res.length = 14 ∧
    ∀ (i : ℕ), i < 14 → InIv (∑ k ∈ Finset.Ico (1 + i) (15 : ℕ),
        (-1 : ℝ) ^ (k - 1) / (k : ℝ) * ((Nat.choose k (1 + i) : ℕ) : ℝ) * fb (k - (1 + i)))
      (res.getD i ivZero) := by
  obtain ⟨hmPk, hmOk, haPk, haOk, hmPB⟩ := m2l_const_check
  obtain ⟨hBpos, hB1, hB2, hfLen, hdLen, hkLen, hkaLen, habsChk, hidChk⟩ := m2l_meta_check
  unfold kronAddM2LJsOpt at hres
  dsimp only at hres
  set vSc := scaleIvNatList f14List14 bM
  set sv := splitMidRad vSc
  have hvSc := scaleIvNatList_spec f14List14 bM fb (by omega) (fun t ht => hfb t (by omega))
  have hsvLen := splitMidRad_len vSc
  cases hpv : (packBiasedChk B_M2L M2A_M2L MAI_M2L sv.1).1 <;> rw [hpv] at hres
  · simp at hres
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hres
  cases hprv : (packNatChk B_M2L MA_M2L sv.2.1).1 <;> rw [hprv] at hres
  · simp at hres
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hres
  obtain ⟨hvB, hvPk⟩ := packBiasedChk_spec B_M2L M2A_M2L MAI_M2L sv.1 hpv
  obtain ⟨hrvB, hrvPk⟩ := packNatChk_spec B_M2L MA_M2L sv.2.1 hprv
  obtain ⟨hkB, hkPk⟩ := packBiasedChk_spec B_M2L M2B_M2L MBI_M2L m2lK hmOk
  obtain ⟨habsB, habsPk⟩ := packNatChk_spec B_M2L MB_M2L m2lAbsK haOk
  have h14v : sv.1.length = 14 := by rw [hsvLen.1, hvSc.1, hfLen]
  have h14rv : sv.2.1.length = 14 := by rw [hsvLen.2.1, hvSc.1, hfLen]
  set vsN := sv.1.map fun x => (x + MAI_M2L).toNat
  set ksN := m2lK.map fun x => (x + MBI_M2L).toNat
  have hvsNLen : vsN.length = 14 := by simp [vsN, h14v]
  have hksNLen : ksN.length = 14 := by simp [ksN, hkLen]
  have hvsNM : ∀ t < 14, vsN.getD t 0 ≤ M2A_M2L := fun t ht => by
    have h0 := (hvB t (by omega)).2
    simpa [vsN, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (by omega : t < sv.1.length)] using h0
  have hksNM : ∀ u < 14, ksN.getD u 0 ≤ M2B_M2L := fun u hu => by
    have h0 := (hkB u (by omega)).2
    simpa [ksN, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (by omega : u < m2lK.length)] using h0
  rw [hmPk, hmPB] at hres
  have hpAs := prefixSums_spec sv.1
  have hpKs := prefixSums_spec m2lK
  have hunb := unbiasDivPrefix_spec MAI_M2L MBI_M2L MAMB_M2L 0 m2lDens
    (unpackBase B_M2L 14 (Nat.mul (packBiasedChk B_M2L M2A_M2L MAI_M2L sv.1).2 (packBiasedChk B_M2L M2B_M2L MBI_M2L m2lK).2))
    (prefixSums sv.1) (prefixSums m2lK)
    (unpackBase B_M2L 14 (Nat.mul (packNatChk B_M2L MA_M2L sv.2.1).2 m2lAbsPacked))
    (by simp [unpackBase_len, hdLen]) (by omega) (by omega) (by simp [unpackBase_len, hdLen])
  rw [← hres]
  refine ⟨by rw [List.length_reverse, hunb.1, hdLen], fun i hi => ?_⟩
  simp only [List.getD_eq_getElem?_getD, List.getElem?_reverse (by rw [hunb.1, hdLen]; exact hi), hunb.1, hdLen]
  rw [← List.getD_eq_getElem?_getD, hunb.2 (13 - i) (by omega)]
  set m := 13 - i
  have hm14 : m < 14 := by omega
  have hl_eq : (unpackBase B_M2L 14 (Nat.mul (packBiasedChk B_M2L M2A_M2L MAI_M2L sv.1).2 (packBiasedChk B_M2L M2B_M2L MBI_M2L m2lK).2)).getD m 0 =
      natConvCoeff vsN ksN m := by
    rw [hvPk, hkPk]
    exact unpackBase_mul_getD hBpos (fun k' _ => lt_of_le_of_lt (natConvCoeff_le_mul hvsNLen hksNLen hvsNM hksNM) hB1) hm14 (by omega)
  have hr_eq : (unpackBase B_M2L 14 (Nat.mul (packNatChk B_M2L MA_M2L sv.2.1).2 m2lAbsPacked)).getD m 0 =
      natConvCoeff sv.2.1 m2lAbsK m := by
    rw [hrvPk, haPk, habsPk]
    exact unpackBase_mul_getD hBpos (fun k' _ => lt_of_le_of_lt (natConvCoeff_le_mul h14rv hkaLen (fun t ht => hrvB t (by omega)) (fun u hu => habsB u (by omega))) hB2) hm14 (by omega)
  rw [hl_eq, hpAs.2 m (by omega), hpKs.2 m (by omega), hr_eq]
  have hunb_mid : (natConvCoeff vsN ksN m : ℤ) - MBI_M2L * ∑ t ∈ Finset.range (m + 1), sv.1.getD t 0 -
      MAI_M2L * ∑ u ∈ Finset.range (m + 1), m2lK.getD u 0 - (((0 + m + 1) * MAMB_M2L : ℕ) : ℤ) =
      ∑ t ∈ Finset.range (m + 1), sv.1.getD t 0 * m2lK.getD (m - t) 0 := by
    have hMM : MAMB_M2L = MA_M2L * MB_M2L := rfl
    simpa [vsN, ksN, MAI_M2L, MBI_M2L, hMM, Nat.zero_add] using
      biased_conv_unbias hm14 h14v hkLen (fun t ht => (hvB t (by omega)).1) (fun u hu => (hkB u (by omega)).1)
  rw [hunb_mid, natConvCoeff_prefix h14rv hkaLen hm14]
  have hmChk := List.all_eq_true.mp hidChk m (List.mem_range.mpr hm14)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hmChk
  obtain ⟨hdenPos, hidentAll⟩ := hmChk
  have hAerr : ∀ t ≤ m, |(S : ℝ) * ((f14List14.getD t 0 : ℝ) * fb t) - (sv.1.getD t 0 : ℝ)| ≤ (sv.2.1.getD t 0 : ℝ) := by
    intro t ht
    have hgd := splitMidRad_getD vSc t (by rw [hvSc.1, hfLen]; omega)
    rw [hgd.1, hgd.2.1]
    exact ivToMidRad_spec (hvSc.2 t (by omega))
  have herr := conv_err_bound (fy := fun u => (m2lK.getD u 0 : ℝ)) (mB := fun u => m2lK.getD u 0)
    (rB := fun _ => 0) hAerr (fun _ _ => by simp)
  have hradR : (∑ t ∈ Finset.range (m + 1), (sv.2.1.getD t 0 : ℝ) * (((m2lK.getD (m - t) 0).natAbs + 0 : ℕ) : ℝ)) +
      (∑ t ∈ Finset.range (m + 1), ((sv.1.getD t 0).natAbs : ℝ) * ((0 : ℕ) : ℝ)) =
      ((∑ t ∈ Finset.range (m + 1), sv.2.1.getD t 0 * m2lAbsK.getD (m - t) 0 : ℕ) : ℝ) := by
    simp only [Nat.cast_zero, mul_zero, Finset.sum_const_zero, add_zero, Nat.cast_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    have htm : m - t < 14 := by have := Finset.mem_range.mp ht; omega
    have ha0 := beq_iff_eq.mp (List.all_eq_true.mp habsChk (m - t) (List.mem_range.mpr htm))
    rw [← ha0]; push_cast; rfl
  have hsum_eq : ∑ t ∈ Finset.range (m + 1),
      ((S : ℝ) * ((f14List14.getD t 0 : ℝ) * fb t)) * (m2lK.getD (m - t) 0 : ℝ) =
      (S : ℝ) * ((m2lDens.getD m 0 : ℝ) * ∑ k ∈ Finset.Ico (1 + i) 15,
        (-1 : ℝ) ^ (k - 1) / (k : ℝ) * ((Nat.choose k (1 + i) : ℕ) : ℝ) * fb (k - (1 + i))) := by
    have hIco : ∑ k ∈ Finset.Ico (1 + i) 15, (-1 : ℝ) ^ (k - 1) / (k : ℝ) * ((Nat.choose k (1 + i) : ℕ) : ℝ) * fb (k - (1 + i)) =
        ∑ t ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ (14 - (m - t) - 1) / ((14 - (m - t) : ℕ) : ℝ) * ((Nat.choose (14 - (m - t)) (1 + i) : ℕ) : ℝ) * fb t := by
      refine Finset.sum_bij (fun k _ => k - (1 + i)) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega
      · intro k1 hk1 k2 hk2 heq; rw [Finset.mem_Ico] at hk1 hk2; omega
      · intro t ht; rw [Finset.mem_range] at ht; exact ⟨1 + i + t, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk; rw [Finset.mem_Ico] at hk
        simp only [show 14 - (m - (k - (1 + i))) = k by omega]
    rw [hIco, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    have htm : t ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    have hid := beq_iff_eq.mp (List.all_eq_true.mp hidentAll t (List.mem_range.mpr (by omega)))
    have hmi : 14 - m = 1 + i := by omega
    have hkpos : (0 : ℝ) < ((14 - (m - t) : ℕ) : ℝ) := by exact_mod_cast (show 0 < 14 - (m - t) by omega)
    have hR : ((14 - (m - t) : ℕ) : ℝ) * ((f14List14.getD t 0 : ℝ) * (m2lK.getD (m - t) 0 : ℝ)) =
        (-1 : ℝ) ^ (14 - (m - t) - 1) * (((Nat.choose (14 - (m - t)) (1 + i) : ℕ) : ℝ) * (m2lDens.getD m 0 : ℝ)) := by
      have := congrArg (Int.cast (R := ℝ)) hid
      rw [hmi] at this; push_cast at this; linarith
    have hdiv : (f14List14.getD t 0 : ℝ) * (m2lK.getD (m - t) 0 : ℝ) =
        (m2lDens.getD m 0 : ℝ) * ((-1 : ℝ) ^ (14 - (m - t) - 1) / ((14 - (m - t) : ℕ) : ℝ) * ((Nat.choose (14 - (m - t)) (1 + i) : ℕ) : ℝ)) := by
      field_simp [hkpos.ne']
      linarith
    linear_combination (S : ℝ) * fb t * hdiv
  rw [hsum_eq, hradR, abs_le] at herr
  have hdenR : (0 : ℝ) < (m2lDens.getD m 0 : ℝ) := by exact_mod_cast hdenPos
  constructor
  · refine (fdiv_le hdenPos).trans ?_
    rw [div_le_iff₀ hdenR]; push_cast at herr ⊢; linarith [herr.1]
  · refine le_trans ?_ (le_cdiv hdenPos)
    rw [le_div_iff₀ hdenR]; push_cast at herr ⊢; linarith [herr.2]

end Trace86.Fmm

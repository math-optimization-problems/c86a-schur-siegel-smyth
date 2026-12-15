module

public import Trace86.FmmTreeWalkFast
public import Trace86.FmmNatFastSound4
public import Trace86.FmmNatFastSound5
public import Trace86.FmmNatFastSound6
public import Trace86.FmmNatFastSound7b
public import Trace86.FmmEnergySound3
public import Trace86.FmmPanelSound6
public import Trace86.FmmPureNatSound2
public import Trace86.FmmPanelStep2M2LSound2
public import Trace86.FmmEnergyStep3Sound3
public import Trace86.FmmPoly1IntSound3

@[expose] public section

open MeasureTheory Set Real AuxCore

namespace Trace86.Fmm

private lemma m2mChildContrib_spec_aux {N : ℕ} {e G : ℕ → ℝ} {mP hP : Int} {C : NodeData}
    (hhPos : 0 < hP) (hC : NodeValid N e G C) :
    (m2mChildContribFast mP hP C.2.2.1 C.2.2.2.1 C.2.2.2.2.2).length = P_ORD + 1 ∧
    ∀ r ≤ P_ORD, InIv (blockNormMoment e G C.1 C.2.1 ((mP : ℝ) / S) ((hP : ℝ) / S) r)
      ((m2mChildContribFast mP hP C.2.2.1 C.2.2.2.1 C.2.2.2.2.2).getD r ivZero) := by
  obtain ⟨_, _, hChPos, _, _, hCMlen, hCM, _, _⟩ := hC
  set mPR : ℝ := (mP : ℝ) / S; set hPR : ℝ := (hP : ℝ) / S
  set mC : ℝ := (C.2.2.1 : ℝ) / S; set hC_r : ℝ := (C.2.2.2.1 : ℝ) / S
  have hhP0 : 0 < hPR := div_pos (by exact_mod_cast hhPos) Sr_pos
  have hhC0 : 0 < hC_r := div_pos (by exact_mod_cast hChPos) Sr_pos
  have hshift : ∀ r ≤ P_ORD,
      blockNormMoment e G C.1 C.2.1 mPR hPR r =
        ∑ j ∈ Finset.range (r + 1), ((Nat.choose r j : ℕ) : ℝ) *
          (((mC - mPR) / hPR) ^ (r - j) * ((hC_r / hPR) ^ j * blockNormMoment e G C.1 C.2.1 mC hC_r j)) := by
    intro r _
    unfold blockNormMoment
    have hpiece : ∀ k ∈ Finset.Ico C.1 C.2.1,
        ∫ x, ((x - mPR) / hPR) ^ r * pwPiece e G k x =
          ∑ j ∈ Finset.range (r + 1), ((Nat.choose r j : ℕ) : ℝ) *
            (((mC - mPR) / hPR) ^ (r - j) * ((hC_r / hPR) ^ j * ∫ x, ((x - mC) / hC_r) ^ j * pwPiece e G k x)) := by
      intro k _
      have hint_j : ∀ j ∈ Finset.range (r + 1),
          Integrable (fun x => (((Nat.choose r j : ℕ) : ℝ) * (((mC - mPR) / hPR) ^ (r - j) * (hC_r / hPR) ^ j)) *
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
      have hfun : (fun x => ((x - mPR) / hPR) ^ r * pwPiece e G k x) =
          fun x => ∑ j ∈ Finset.range (r + 1),
            (((Nat.choose r j : ℕ) : ℝ) * (((mC - mPR) / hPR) ^ (r - j) * (hC_r / hPR) ^ j)) *
              (((x - mC) / hC_r) ^ j * pwPiece e G k x) := by
        funext x; rw [norm_pow_shift (mC := mC) hhP0.ne' hhC0.ne' r, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hfun, integral_finsetSum _ hint_j]
      refine Finset.sum_congr rfl fun j _ => by rw [integral_const_mul]; ring
    rw [Finset.sum_congr rfl hpiece, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => by simp only [Finset.mul_sum]
  unfold m2mChildContribFast
  cases hopt : m2mChildContribNatOpt mP hP C.2.2.1 C.2.2.2.1 C.2.2.2.2.2 with
  | some res =>
    have hP14 : P_ORD = 14 := rfl
    obtain ⟨hrl, hr⟩ := m2mChildContribNatOpt_spec hhPos hChPos hCMlen (fun r hr => hCM r (by omega)) hopt
    exact ⟨hrl, fun r hrr => by rw [hshift r hrr]; exact hr r (by omega)⟩
  | none =>
    unfold m2mChildContrib; dsimp only
    have hhPNat : 0 < hP.natAbs := by omega
    have hhP_nat_eq : (hP.natAbs : ℝ) = (hP : ℝ) := by
      have hZ : (hP.natAbs : Int) = hP := by omega
      have hR := congrArg (Int.cast (R := ℝ)) hZ; rwa [Int.cast_natCast] at hR
    have hdel : InIv ((mC - mPR) / hPR) (fdiv ((C.2.2.1 - mP) * SI) hP.natAbs, cdiv ((C.2.2.1 - mP) * SI) hP.natAbs) := by
      have heq' : (S : ℝ) * ((mC - mPR) / hPR) = (((C.2.2.1 - mP) * SI : Int) : ℝ) / (hP.natAbs : ℝ) := by
        dsimp [mC, mPR, hPR]; rw [hhP_nat_eq]; push_cast; rw [SI_cast]; field_simp [Sr_pos.ne']
      exact ⟨by rw [heq']; exact fdiv_le hhPNat, by rw [heq']; exact le_cdiv hhPNat⟩
    have hsig : InIv (hC_r / hPR) (fdiv (C.2.2.2.1 * SI) hP.natAbs, cdiv (C.2.2.2.1 * SI) hP.natAbs) := by
      have heq' : (S : ℝ) * (hC_r / hPR) = ((C.2.2.2.1 * SI : Int) : ℝ) / (hP.natAbs : ℝ) := by
        dsimp [hC_r, hPR]; rw [hhP_nat_eq]; push_cast; rw [SI_cast]; field_simp [Sr_pos.ne']
      exact ⟨by rw [heq']; exact fdiv_le hhPNat, by rw [heq']; exact le_cdiv hhPNat⟩
    obtain ⟨hdl, hd⟩ := ivPowList_spec hdel P_ORD
    obtain ⟨hsl, hs⟩ := ivPowList_spec hsig P_ORD
    obtain ⟨hzl, hz⟩ := ivZipMul_spec hsl hCMlen (fun j hj => hs j (by omega)) (fun j hj => hCM j (by omega))
    unfold m2mShiftOpt
    cases hkr : kronConvBinomOpt _ _ with
    | none =>
      obtain ⟨hrl, hr⟩ := m2mShiftRows_spec (le_of_eq hdl.symm) (le_of_eq hzl.symm)
        (fun j hj => hd j hj) (fun j hj => hz j (by omega)) (P_ORD + 1) 0 le_rfl
      exact ⟨hrl, fun r hrr => by rw [hshift r hrr]; simpa [Nat.zero_add] using hr r (by omega)⟩
    | some res =>
      have hP14 : P_ORD = 14 := rfl
      obtain ⟨hrl, hr⟩ := kronConvBinomOpt_spec hdl hzl (fun j hj => hd j (by omega)) (fun j hj => hz j (by omega)) hkr
      refine ⟨hrl, fun r hrr => ?_⟩
      rw [hshift r hrr]
      have h1 := hr r (by omega)
      convert h1 using 1
      refine Finset.sum_bij (fun j _ => r - j) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
      · intro j1 h1' j2 h2' heq; rw [Finset.mem_range] at h1' h2'; omega
      · intro i hi; rw [Finset.mem_range] at hi; exact ⟨r - i, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j hj; have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [Nat.choose_symm hjr, show r - (r - j) = j by omega]

private lemma nat_mul_comm (a b : ℕ) : Nat.mul a b = Nat.mul b a := Nat.mul_comm a b

private lemma intLeFast_eq_decide (a b : Int) : intLeFast a b = decide (a ≤ b) := by
  cases a with
  | ofNat x =>
    cases b with
    | ofNat y =>
      unfold intLeFast; dsimp only
      cases h : Nat.ble x y with
      | true => exact (decide_eq_true (Int.ofNat_le.mpr (Nat.ble_eq.mp h))).symm
      | false =>
        have hgt : ¬(x ≤ y) := fun hc => by rw [Nat.ble_eq.mpr hc] at h; cases h
        exact (decide_eq_false (fun hc => hgt (Int.ofNat_le.mp hc))).symm
    | negSucc y =>
      unfold intLeFast; dsimp only
      exact (decide_eq_false (by change ¬((x : Int) ≤ Int.negSucc y); omega)).symm
  | negSucc x =>
    cases b with
    | ofNat y =>
      unfold intLeFast; dsimp only
      exact (decide_eq_true (by change Int.negSucc x ≤ (y : Int); omega)).symm
    | negSucc y =>
      unfold intLeFast; dsimp only
      cases h : Nat.ble y x with
      | true =>
        have hle : y ≤ x := Nat.ble_eq.mp h
        exact (decide_eq_true (show Int.negSucc x ≤ Int.negSucc y by omega)).symm
      | false =>
        have hgt : ¬(Int.negSucc x ≤ Int.negSucc y) := fun hc => by
          have : y ≤ x := by omega
          rw [Nat.ble_eq.mpr this] at h; cases h
        exact (decide_eq_false hgt).symm

private lemma ivContainsFast_eq (o i : Iv) : ivContainsFast o i = ivContains o i := by
  unfold ivContainsFast ivContains; rw [intLeFast_eq_decide, intLeFast_eq_decide]

private lemma listIvContainsFast_eq : ∀ (os is : List Iv), listIvContainsFast os is = listIvContains os is
  | [], [] => rfl
  | o :: os, i :: is => by simp only [listIvContainsFast, listIvContains, ivContainsFast_eq, listIvContainsFast_eq os is]
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl

theorem checkInternalNodeFast_children {getKnot : Nat → Int} {nd ndL ndR : NodeData}
    (hchk : checkInternalNodeFast getKnot nd ndL ndR = true) :
    ndL.1 = nd.1 ∧ ndL.2.1 = ndR.1 ∧ ndR.2.1 = nd.2.1 ∧ ndL.1 < ndL.2.1 ∧ ndR.1 < ndR.2.1 := by
  unfold checkInternalNodeFast at hchk; dsimp only at hchk
  cases hok1 : (Nat.beq nd.1 ndL.1 && Nat.beq ndL.2.1 ndR.1 && Nat.beq ndR.2.1 nd.2.1 &&
      Nat.ble (Nat.add ndL.1 1) ndL.2.1 && Nat.ble (Nat.add ndR.1 1) ndR.2.1) with
  | false => rw [hok1] at hchk; cases hchk
  | true =>
    simp only [Bool.and_eq_true] at hok1
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hok1
    exact ⟨(Nat.eq_of_beq_eq_true h1).symm, Nat.eq_of_beq_eq_true h2, Nat.eq_of_beq_eq_true h3,
           Nat.ble_eq.mp h4, Nat.ble_eq.mp h5⟩

theorem checkInternalNodeFast_sound {N : ℕ} {e G : ℕ → ℝ} {getKnot : Nat → Int} {getHeight getSlope : Nat → Iv}
    (hD : DataValid N e G getKnot getHeight getSlope) {nd ndL ndR : NodeData}
    (hL : NodeValid N e G ndL) (hR : NodeValid N e G ndR)
    (hchk : checkInternalNodeFast getKnot nd ndL ndR = true) :
    NodeValid N e G nd := by
  obtain ⟨_, _, _, _, heq, _, _, _⟩ := hD
  obtain ⟨hLlo, hLhi, hLhPos, hLmL, hLmR, hLMlen, hLM, hLw, hLw0⟩ := hL
  obtain ⟨hRlo, hRhi, hRhPos, hRmL, hRmR, hRMlen, hRM, hRw, hRw0⟩ := hR
  unfold checkInternalNodeFast at hchk; dsimp only at hchk
  cases hok1 : (Nat.beq nd.1 ndL.1 && Nat.beq ndL.2.1 ndR.1 && Nat.beq ndR.2.1 nd.2.1 &&
      Nat.ble (Nat.add ndL.1 1) ndL.2.1 && Nat.ble (Nat.add ndR.1 1) ndR.2.1) with
  | false => rw [hok1] at hchk; cases hchk
  | true =>
    rw [hok1] at hchk; dsimp only at hchk
    cases hok2 : (intLeFast 1 nd.2.2.2.1 && intLeFast (Int.sub nd.2.2.1 nd.2.2.2.1) (getKnot nd.1) &&
        intLeFast (getKnot nd.2.1) (Int.add nd.2.2.1 nd.2.2.2.1)) with
    | false => rw [hok2] at hchk; cases hchk
    | true =>
      rw [hok2] at hchk; dsimp only at hchk
      rw [listIvContainsFast_eq, intLeFast_eq_decide] at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      obtain ⟨hMsub, hwLe⟩ := hchk
      simp only [Bool.and_eq_true] at hok1
      obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, _⟩, _⟩ := hok1
      have hloEq : nd.1 = ndL.1 := Nat.eq_of_beq_eq_true h1
      have hmidEq : ndL.2.1 = ndR.1 := Nat.eq_of_beq_eq_true h2
      have hhiEq : ndR.2.1 = nd.2.1 := Nat.eq_of_beq_eq_true h3
      rw [intLeFast_eq_decide, intLeFast_eq_decide, intLeFast_eq_decide] at hok2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok2
      obtain ⟨⟨h1h, haMin0⟩, hbMax0⟩ := hok2
      have hhPos : 0 < nd.2.2.2.1 := by omega
      have haMin : nd.2.2.1 - nd.2.2.2.1 ≤ getKnot nd.1 := haMin0
      have hbMax : getKnot nd.2.1 ≤ nd.2.2.1 + nd.2.2.2.1 := hbMax0
      have hhiN : nd.2.1 ≤ N := by omega
      obtain ⟨hcL_len, hcL⟩ := m2mChildContrib_spec_aux hhPos ⟨hLlo, hLhi, hLhPos, hLmL, hLmR, hLMlen, hLM, hLw, hLw0⟩
      obtain ⟨hcR_len, hcR⟩ := m2mChildContrib_spec_aux hhPos ⟨hRlo, hRhi, hRhPos, hRmL, hRmR, hRMlen, hRM, hRw, hRw0⟩
      obtain ⟨hMlen, hMget⟩ := listIvContains_getD hMsub
      have hsum_len : (listIvAdd (m2mChildContribFast nd.2.2.1 nd.2.2.2.1 ndL.2.2.1 ndL.2.2.2.1 ndL.2.2.2.2.2)
          (m2mChildContribFast nd.2.2.1 nd.2.2.2.1 ndR.2.2.1 ndR.2.2.2.1 ndR.2.2.2.2.2)).length = P_ORD + 1 := by
        rw [listIvAdd_length (by rw [hcL_len, hcR_len]), hcL_len]
      have hMvalid : ∀ r ≤ P_ORD, InIv (blockNormMoment e G nd.1 nd.2.1 ((nd.2.2.1 : ℝ) / S) ((nd.2.2.2.1 : ℝ) / S) r)
          (nd.2.2.2.2.2.getD r ivZero) := by
        intro r hr
        have hsplit : blockNormMoment e G nd.1 nd.2.1 ((nd.2.2.1 : ℝ) / S) ((nd.2.2.2.1 : ℝ) / S) r =
            blockNormMoment e G ndL.1 ndL.2.1 ((nd.2.2.1 : ℝ) / S) ((nd.2.2.2.1 : ℝ) / S) r +
            blockNormMoment e G ndR.1 ndR.2.1 ((nd.2.2.1 : ℝ) / S) ((nd.2.2.2.1 : ℝ) / S) r := by
          unfold blockNormMoment; rw [hloEq, ← hhiEq, ← hmidEq]
          exact (Finset.sum_Ico_consecutive _ hLlo.le (by omega)).symm
        rw [hsplit]
        have hadd := InIv_add (hcL r hr) (hcR r hr)
        rw [← listIvAdd_getD (by omega : (m2mChildContribFast _ _ _ _ _).length = (m2mChildContribFast _ _ _ _ _).length) (by omega)] at hadd
        exact InIv_contains (hMget r (by omega)) hadd
      have hmass_split : ∑ k ∈ Finset.Ico nd.1 nd.2.1, ∫ x, pwPiece e G k x =
          (∑ k ∈ Finset.Ico ndL.1 ndL.2.1, ∫ x, pwPiece e G k x) +
          (∑ k ∈ Finset.Ico ndR.1 ndR.2.1, ∫ x, pwPiece e G k x) := by
        rw [hloEq, ← hhiEq, ← hmidEq]; exact (Finset.sum_Ico_consecutive _ hLlo.le (by omega)).symm
      have hmass_le : (S : ℝ) * (∑ k ∈ Finset.Ico nd.1 nd.2.1, ∫ x, pwPiece e G k x) ≤ (nd.2.2.2.2.1 : ℝ) := by
        rw [hmass_split, mul_add]
        have hwR : ((ndL.2.2.2.2.1 + ndR.2.2.2.2.1 : Int) : ℝ) ≤ (nd.2.2.2.2.1 : ℝ) := by exact_mod_cast hwLe
        push_cast at hwR; linarith
      have hwLe' : ndL.2.2.2.2.1 + ndR.2.2.2.2.1 ≤ nd.2.2.2.2.1 := hwLe
      refine ⟨by omega, hhiN, hhPos, ?_, ?_, by omega, hMvalid, hmass_le, by omega⟩
      · rw [heq nd.1 (by omega), ← sub_div]; exact div_le_div_of_nonneg_right (by exact_mod_cast haMin) Sr_pos.le
      · rw [heq nd.2.1 hhiN, ← add_div]; exact div_le_div_of_nonneg_right (by exact_mod_cast hbMax) Sr_pos.le

private lemma addM2LToLocalNatOpt_of_core {l0 : Iv} {lTail : List Iv} {mP mB : Int} {b1 b2 hPN hBN wBN : ℕ} {MB : List Iv}
    {negA : Bool} {ad adm1 rhoHi aLo aHi bLo bHi : ℕ} {res : LocalPoly}
    (hsa : intSignAbs (Int.sub mP mB) = (negA, ad))
    (had0 : Nat.beq ad 0 = false)
    (hadm1 : Nat.sub ad 1 = adm1)
    (hrho : Nat.div (Nat.add (Nat.mul (Nat.add hPN hBN) S) adm1) ad = rhoHi)
    (haLo : Nat.div (Nat.mul hPN S) ad = aLo) (haHi : Nat.div (Nat.add (Nat.mul hPN S) adm1) ad = aHi)
    (hbLo : Nat.div (Nat.mul hBN S) ad = bLo) (hbHi : Nat.div (Nat.add (Nat.mul hBN S) adm1) ad = bHi)
    (hcore : addM2LToLocalCoreNat ad wBN rhoHi aLo aHi bLo bHi (!negA) l0 lTail MB = some res) :
    addM2LToLocalNatOpt (l0 :: lTail) mP (Int.ofNat hPN) (b1, b2, mB, Int.ofNat hBN, Int.ofNat wBN, MB) = some res := by
  unfold addM2LToLocalNatOpt; dsimp only
  rw [hsa]; dsimp only; rw [had0]; dsimp only
  rw [hadm1, hrho, haLo, haHi, hbLo, hbHi]
  exact hcore

private lemma addM2LToLocalNatOpt_of_tail {l0 : Iv} {lTail : List Iv} {mP mB : Int} {b1 b2 hPN hBN wBN : ℕ} {MB : List Iv}
    {negA : Bool} {ad adm1 rhoHi tail aLo aHi bLo bHi : ℕ} {res : LocalPoly}
    (hsa : intSignAbs (Int.sub mP mB) = (negA, ad))
    (had0 : Nat.beq ad 0 = false)
    (hadm1 : Nat.sub ad 1 = adm1)
    (hrho : Nat.div (Nat.add (Nat.mul (Nat.add hPN hBN) S) adm1) ad = rhoHi)
    (htail : panelTail15Nat wBN rhoHi = tail)
    (haLo : Nat.div (Nat.mul hPN S) ad = aLo) (haHi : Nat.div (Nat.add (Nat.mul hPN S) adm1) ad = aHi)
    (hbLo : Nat.div (Nat.mul hBN S) ad = bLo) (hbHi : Nat.div (Nat.add (Nat.mul hBN S) adm1) ad = bHi)
    (hcore : addM2LToLocalCoreNatTail ad rhoHi tail aLo aHi bLo bHi (!negA) l0 lTail MB = some res) :
    addM2LToLocalNatOpt (l0 :: lTail) mP (Int.ofNat hPN) (b1, b2, mB, Int.ofNat hBN, Int.ofNat wBN, MB) = some res := by
  unfold addM2LToLocalNatOpt; dsimp only
  rw [hsa]; dsimp only; rw [had0]; dsimp only
  rw [hadm1, hrho, haLo, haHi, hbLo, hbHi]
  unfold addM2LToLocalCoreNat; rw [htail]; exact hcore

theorem evalM2LEnergyFast_sound {N : ℕ} {e G : ℕ → ℝ} {getKnot : Nat → Int} {getHeight getSlope : Nat → Iv}
    (hD : DataValid N e G getKnot getHeight getSlope) {A B : NodeData} {res : Iv}
    (hA : NodeValid N e G A) (hB : NodeValid N e G B)
    (hAdBnd : (A.2.2.1 - B.2.2.1).natAbs < S * 2 ^ 128)
    (hres : evalM2LEnergyFast A B = some res) :
    InIv (blockEnergy e G A.1 A.2.1 B.1 B.2.1) res := by
  rcases A with ⟨a1, a2, mA, hAi, wAi, MA⟩
  rcases B with ⟨b1, b2, mB, hBi, wBi, MB⟩
  unfold evalM2LEnergyFast at hres; dsimp only at hres
  cases hAi with | negSucc _ => cases hres | ofNat hAN =>
  dsimp only at hres
  cases hBi with | negSucc _ => cases hres | ofNat hBN =>
  dsimp only at hres
  cases had0 : Nat.beq (intSignAbs (Int.sub mA mB)).2 0 with | true => rw [had0] at hres; cases hres | false =>
  rw [had0] at hres; dsimp only at hres
  cases h56 : Nat.ble (Nat.mul 5 (intSignAbs (Int.sub mA mB)).2) (Nat.mul 6 (Nat.add hAN hBN)) with | true => rw [h56] at hres; cases hres | false =>
  rw [h56] at hres; dsimp only at hres
  cases wAi with | negSucc _ => cases hres | ofNat wAN =>
  dsimp only at hres
  cases wBi with | negSucc _ => cases hres | ofNat wBN =>
  dsimp only at hres
  exact evalM2LEnergyStep3Body_sound hD hA hB hAdBnd rfl had0 hres

theorem evalEnergyOffdiagFast_sound {N : ℕ} {e G : ℕ → ℝ} {getTree : Nat → TreeNode}
    {getKnot : Nat → Int} {getHeight getSlope : Nat → Iv}
    (hD : DataValid N e G getKnot getHeight getSlope) (hT : TreeValid N e G getTree) :
    ∀ (fuel idA idB : Nat),
      (evalEnergyOffdiagFast getTree getKnot getHeight getSlope fuel idA idB).1 = true →
      InIv (2 * blockEnergy e G (getTree idA).1.1 (getTree idA).1.2.1 (getTree idB).1.1 (getTree idB).1.2.1)
        (evalEnergyOffdiagFast getTree getKnot getHeight getSlope fuel idA idB).2 := by
  intro fuel
  induction fuel with
  | zero => intro _ _ h; simp [evalEnergyOffdiagFast] at h
  | succ fuel ih =>
    intro idA idB hok
    unfold evalEnergyOffdiagFast at hok ⊢; dsimp only at hok ⊢
    obtain ⟨hVA, hmA, hChA⟩ := hT idA
    obtain ⟨hVB, hmB, hChB⟩ := hT idB
    cases hm2l : evalM2LEnergyFast (getTree idA).1 (getTree idB).1 with
    | some v =>
      dsimp only
      have hAdBnd : ((getTree idA).1.2.2.1 - (getTree idB).1.2.2.1).natAbs < S * 2 ^ 128 := by
        have h1 : ((getTree idA).1.2.2.1 - (getTree idB).1.2.2.1).natAbs ≤ 16 * S := by omega
        have h16 : 16 < 2 ^ 128 :=
        lt_of_lt_of_le (by decide : 16 < 2 ^ 5) (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 5 ≤ 128))
        exact lt_of_le_of_lt h1 (by rw [mul_comm S]; exact Nat.mul_lt_mul_of_pos_right h16 S_pos)
      simpa using InIv_scaleInt 2 (evalM2LEnergyFast_sound hD hVA hVB hAdBnd hm2l)
    | none =>
      rw [hm2l] at hok; dsimp only at hok ⊢
      cases hLA : Nat.beq (getTree idA).1.2.1 (Nat.add (getTree idA).1.1 1) <;>
        cases hLB : Nat.beq (getTree idB).1.2.1 (Nat.add (getTree idB).1.1 1)
      ·
        rw [hLA, hLB] at hok; dsimp only at hok ⊢
        have hnotA : (getTree idA).1.2.1 ≠ (getTree idA).1.1 + 1 := by intro h; change Nat.beq _ (_ + 1) = false at hLA; rw [h, Nat.beq_refl] at hLA; cases hLA
        have hnotB : (getTree idB).1.2.1 ≠ (getTree idB).1.1 + 1 := by intro h; change Nat.beq _ (_ + 1) = false at hLB; rw [h, Nat.beq_refl] at hLB; cases hLB
        cases hge : intGeFast (getTree idA).1.2.2.2.1 (getTree idB).1.2.2.2.1 with
        | true =>
          rw [hge] at hok; dsimp only at hok ⊢
          obtain ⟨hL1, hMid, hR2⟩ := hChA hnotA
          cases hr1 : evalEnergyOffdiagFast getTree getKnot getHeight getSlope fuel (getTree idA).2.1 idB with
          | mk ok1 v1 =>
            cases ok1 with
            | false => rw [hr1] at hok; simp at hok
            | true =>
              rw [hr1] at hok; dsimp only at hok ⊢
              cases hr2 : evalEnergyOffdiagFast getTree getKnot getHeight getSlope fuel (getTree idA).2.2 idB with
              | mk ok2 v2 =>
                cases ok2 with
                | false => rw [hr2] at hok; simp at hok
                | true =>
                  rw [hr2] at hok; dsimp only at hok ⊢
                  have h1 := ih (getTree idA).2.1 idB (by rw [hr1]); rw [hr1] at h1; dsimp only at h1
                  have h2 := ih (getTree idA).2.2 idB (by rw [hr2]); rw [hr2] at h2; dsimp only at h2
                  have hLlo := (hT (getTree idA).2.1).1.1; have hRlo := (hT (getTree idA).2.2).1.1
                  have hsp : 2 * blockEnergy e G (getTree idA).1.1 (getTree idA).1.2.1 (getTree idB).1.1 (getTree idB).1.2.1 =
                      2 * blockEnergy e G (getTree (getTree idA).2.1).1.1 (getTree (getTree idA).2.1).1.2.1 (getTree idB).1.1 (getTree idB).1.2.1 +
                      2 * blockEnergy e G (getTree (getTree idA).2.2).1.1 (getTree (getTree idA).2.2).1.2.1 (getTree idB).1.1 (getTree idB).1.2.1 := by
                    rw [← mul_add, ← hL1, ← hR2, ← hMid]; congr 1; exact blockEnergy_split_left hLlo.le (by omega)
                  rw [hsp]; exact InIv_add h1 h2
        | false =>
          rw [hge] at hok; dsimp only at hok ⊢
          obtain ⟨hL1, hMid, hR2⟩ := hChB hnotB
          cases hr1 : evalEnergyOffdiagFast getTree getKnot getHeight getSlope fuel idA (getTree idB).2.1 with
          | mk ok1 v1 =>
            cases ok1 with
            | false => rw [hr1] at hok; simp at hok
            | true =>
              rw [hr1] at hok; dsimp only at hok ⊢
              cases hr2 : evalEnergyOffdiagFast getTree getKnot getHeight getSlope fuel idA (getTree idB).2.2 with
              | mk ok2 v2 =>
                cases ok2 with
                | false => rw [hr2] at hok; simp at hok
                | true =>
                  rw [hr2] at hok; dsimp only at hok ⊢
                  have h1 := ih idA (getTree idB).2.1 (by rw [hr1]); rw [hr1] at h1; dsimp only at h1
                  have h2 := ih idA (getTree idB).2.2 (by rw [hr2]); rw [hr2] at h2; dsimp only at h2
                  have hLlo := (hT (getTree idB).2.1).1.1; have hRlo := (hT (getTree idB).2.2).1.1
                  have hsp : 2 * blockEnergy e G (getTree idA).1.1 (getTree idA).1.2.1 (getTree idB).1.1 (getTree idB).1.2.1 =
                      2 * blockEnergy e G (getTree idA).1.1 (getTree idA).1.2.1 (getTree (getTree idB).2.1).1.1 (getTree (getTree idB).2.1).1.2.1 +
                      2 * blockEnergy e G (getTree idA).1.1 (getTree idA).1.2.1 (getTree (getTree idB).2.2).1.1 (getTree (getTree idB).2.2).1.2.1 := by
                    rw [← mul_add, ← hL1, ← hR2, ← hMid]; congr 1; exact blockEnergy_split_right hLlo.le (by omega)
                  rw [hsp]; exact InIv_add h1 h2
      ·
        rw [hLA, hLB] at hok; dsimp only at hok ⊢
        have hnotA : (getTree idA).1.2.1 ≠ (getTree idA).1.1 + 1 := by intro h; change Nat.beq _ (_ + 1) = false at hLA; rw [h, Nat.beq_refl] at hLA; cases hLA
        obtain ⟨hL1, hMid, hR2⟩ := hChA hnotA
        cases hr1 : evalEnergyOffdiagFast getTree getKnot getHeight getSlope fuel (getTree idA).2.1 idB with
        | mk ok1 v1 =>
          cases ok1 with
          | false => rw [hr1] at hok; simp at hok
          | true =>
            rw [hr1] at hok; dsimp only at hok ⊢
            cases hr2 : evalEnergyOffdiagFast getTree getKnot getHeight getSlope fuel (getTree idA).2.2 idB with
            | mk ok2 v2 =>
              cases ok2 with
              | false => rw [hr2] at hok; simp at hok
              | true =>
                rw [hr2] at hok; dsimp only at hok ⊢
                have h1 := ih (getTree idA).2.1 idB (by rw [hr1]); rw [hr1] at h1; dsimp only at h1
                have h2 := ih (getTree idA).2.2 idB (by rw [hr2]); rw [hr2] at h2; dsimp only at h2
                have hLlo := (hT (getTree idA).2.1).1.1; have hRlo := (hT (getTree idA).2.2).1.1
                have hsp : 2 * blockEnergy e G (getTree idA).1.1 (getTree idA).1.2.1 (getTree idB).1.1 (getTree idB).1.2.1 =
                    2 * blockEnergy e G (getTree (getTree idA).2.1).1.1 (getTree (getTree idA).2.1).1.2.1 (getTree idB).1.1 (getTree idB).1.2.1 +
                    2 * blockEnergy e G (getTree (getTree idA).2.2).1.1 (getTree (getTree idA).2.2).1.2.1 (getTree idB).1.1 (getTree idB).1.2.1 := by
                  rw [← mul_add, ← hL1, ← hR2, ← hMid]; congr 1; exact blockEnergy_split_left hLlo.le (by omega)
                rw [hsp]; exact InIv_add h1 h2
      ·
        rw [hLA, hLB] at hok; dsimp only at hok ⊢
        have hnotB : (getTree idB).1.2.1 ≠ (getTree idB).1.1 + 1 := by intro h; change Nat.beq _ (_ + 1) = false at hLB; rw [h, Nat.beq_refl] at hLB; cases hLB
        obtain ⟨hL1, hMid, hR2⟩ := hChB hnotB
        cases hr1 : evalEnergyOffdiagFast getTree getKnot getHeight getSlope fuel idA (getTree idB).2.1 with
        | mk ok1 v1 =>
          cases ok1 with
          | false => rw [hr1] at hok; simp at hok
          | true =>
            rw [hr1] at hok; dsimp only at hok ⊢
            cases hr2 : evalEnergyOffdiagFast getTree getKnot getHeight getSlope fuel idA (getTree idB).2.2 with
            | mk ok2 v2 =>
              cases ok2 with
              | false => rw [hr2] at hok; simp at hok
              | true =>
                rw [hr2] at hok; dsimp only at hok ⊢
                have h1 := ih idA (getTree idB).2.1 (by rw [hr1]); rw [hr1] at h1; dsimp only at h1
                have h2 := ih idA (getTree idB).2.2 (by rw [hr2]); rw [hr2] at h2; dsimp only at h2
                have hLlo := (hT (getTree idB).2.1).1.1; have hRlo := (hT (getTree idB).2.2).1.1
                have hsp : 2 * blockEnergy e G (getTree idA).1.1 (getTree idA).1.2.1 (getTree idB).1.1 (getTree idB).1.2.1 =
                    2 * blockEnergy e G (getTree idA).1.1 (getTree idA).1.2.1 (getTree (getTree idB).2.1).1.1 (getTree (getTree idB).2.1).1.2.1 +
                    2 * blockEnergy e G (getTree idA).1.1 (getTree idA).1.2.1 (getTree (getTree idB).2.2).1.1 (getTree (getTree idB).2.2).1.2.1 := by
                  rw [← mul_add, ← hL1, ← hR2, ← hMid]; congr 1; exact blockEnergy_split_right hLlo.le (by omega)
                rw [hsp]; exact InIv_add h1 h2
      ·
        dsimp only
        have hLA' : (getTree idA).1.2.1 = (getTree idA).1.1 + 1 := by simpa [Nat.beq_eq] using hLA
        have hLB' : (getTree idB).1.2.1 = (getTree idB).1.1 + 1 := by simpa [Nat.beq_eq] using hLB
        have hAhiN := hVA.2.1; have hBhiN := hVB.2.1
        have hbe : blockEnergy e G (getTree idA).1.1 (getTree idA).1.2.1 (getTree idB).1.1 (getTree idB).1.2.1 =
            ∫ x, (∫ y, Real.log |x - y| * pwPiece e G (getTree idB).1.1 y) * pwPiece e G (getTree idA).1.1 x := by
          unfold blockEnergy; rw [hLA', hLB', Nat.Ico_succ_singleton, Nat.Ico_succ_singleton, Finset.sum_singleton, Finset.sum_singleton]
        rw [hbe, evalSegPairFast3_eq]; simpa using InIv_scaleInt 2 (evalSegPairNat_sound hD (by omega) (by omega))

theorem evalEnergyDiagFast_sound {N : ℕ} {e G : ℕ → ℝ} {getTree : Nat → TreeNode}
    {getKnot : Nat → Int} {getHeight getSlope : Nat → Iv}
    (hD : DataValid N e G getKnot getHeight getSlope) (hT : TreeValid N e G getTree) :
    ∀ (fuel idA : Nat),
      (evalEnergyDiagFast getTree getKnot getHeight getSlope fuel idA).1 = true →
      InIv (blockEnergy e G (getTree idA).1.1 (getTree idA).1.2.1 (getTree idA).1.1 (getTree idA).1.2.1)
        (evalEnergyDiagFast getTree getKnot getHeight getSlope fuel idA).2 := by
  intro fuel
  induction fuel with
  | zero => intro _ h; simp [evalEnergyDiagFast] at h
  | succ fuel ih =>
    intro idA hok
    unfold evalEnergyDiagFast at hok ⊢; dsimp only at hok ⊢
    obtain ⟨hVA, _, hChA⟩ := hT idA
    cases hleaf : Nat.beq (getTree idA).1.2.1 (Nat.add (getTree idA).1.1 1) with
    | true =>
      dsimp only
      have hL' : (getTree idA).1.2.1 = (getTree idA).1.1 + 1 := by simpa [Nat.beq_eq] using hleaf
      have hAhiN := hVA.2.1
      have hbe : blockEnergy e G (getTree idA).1.1 (getTree idA).1.2.1 (getTree idA).1.1 (getTree idA).1.2.1 =
          ∫ x, (∫ y, Real.log |x - y| * pwPiece e G (getTree idA).1.1 y) * pwPiece e G (getTree idA).1.1 x := by
        unfold blockEnergy; rw [hL', Nat.Ico_succ_singleton, Finset.sum_singleton, Finset.sum_singleton]
      rw [hbe]; exact evalSegPairNat_sound hD (by omega) (by omega)
    | false =>
      rw [hleaf] at hok; dsimp only at hok ⊢
      have hnotLeaf : (getTree idA).1.2.1 ≠ (getTree idA).1.1 + 1 := by intro h; change Nat.beq _ (_ + 1) = false at hleaf; rw [h, Nat.beq_refl] at hleaf; cases hleaf
      obtain ⟨hL1, hMid, hR2⟩ := hChA hnotLeaf
      cases hrL : evalEnergyDiagFast getTree getKnot getHeight getSlope fuel (getTree idA).2.1 with
      | mk okL vL =>
        cases okL with
        | false => rw [hrL] at hok; simp at hok
        | true =>
          rw [hrL] at hok; dsimp only at hok ⊢
          cases hrR : evalEnergyDiagFast getTree getKnot getHeight getSlope fuel (getTree idA).2.2 with
          | mk okR vR =>
            cases okR with
            | false => rw [hrR] at hok; simp at hok
            | true =>
              rw [hrR] at hok; dsimp only at hok ⊢
              cases hrLR : evalEnergyOffdiagFast getTree getKnot getHeight getSlope fuel (getTree idA).2.1 (getTree idA).2.2 with
              | mk okLR vLR =>
                cases okLR with
                | false => rw [hrLR] at hok; simp at hok
                | true =>
                  rw [hrLR] at hok; dsimp only at hok ⊢
                  have h1 := ih (getTree idA).2.1 (by rw [hrL]); rw [hrL] at h1; dsimp only at h1
                  have h2 := ih (getTree idA).2.2 (by rw [hrR]); rw [hrR] at h2; dsimp only at h2
                  have h3 := evalEnergyOffdiagFast_sound hD hT fuel (getTree idA).2.1 (getTree idA).2.2 (by rw [hrLR]); rw [hrLR] at h3; dsimp only at h3
                  have hLlo := (hT (getTree idA).2.1).1.1; have hRlo := (hT (getTree idA).2.2).1.1
                  have hsplit := blockEnergy_diag_split (G := G) hD.1 (lo := (getTree idA).1.1)
                    (mid := (getTree (getTree idA).2.1).1.2.1) (hi := (getTree idA).1.2.1) (by omega) (by omega) hVA.2.1
                  rw [hsplit, ← hL1, ← hR2, hMid]; rw [hMid] at h1 h3
                  exact InIv_add (InIv_add h1 h2) h3

theorem l2lShiftHalfFast_sound {f : ℝ → ℝ} {m h : ℝ} {L : LocalPoly} {sign : ℤ}
    (hsign : sign = 1 ∨ sign = -1) (hL : LocalPolyEncl f m h L) :
    LocalPolyEncl f (m + (sign : ℝ) * (h / 2)) (h / 2) (l2lShiftHalfFast L sign) := by
  unfold l2lShiftHalfFast
  cases hopt : l2lShiftHalfNatOpt L sign with
  | none => exact l2lShiftHalf_sound hsign hL
  | some res =>
    have hP14 : P_ORD = 14 := rfl
    obtain ⟨hLlen, hLpt⟩ := hL
    refine ⟨?_, fun v hv => ?_⟩
    · obtain ⟨c0, hc0, _⟩ := hLpt 0 (by norm_num)
      exact (l2lShiftHalfNatOpt_spec hLlen hsign (fun k hk => hc0 k (by omega)) hopt).1
    · set u := ((sign : ℝ) + v) / 2
      have hu' : |u| ≤ 1 := by
        have hs : |(sign : ℝ)| = 1 := by rcases hsign with rfl | rfl <;> simp
        dsimp [u]; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have htri : |(sign : ℝ) + v| ≤ 2 := (abs_add_le _ _).trans (by linarith)
        linarith
      obtain ⟨c, hc_iv, hc_eq⟩ := hLpt u hu'
      obtain ⟨_, hres_iv⟩ := l2lShiftHalfNatOpt_spec hLlen hsign (fun k hk => hc_iv k (by omega)) hopt
      refine ⟨fun j => ∑ k ∈ Finset.Ico j (P_ORD + 1), ((Nat.choose k j : ℕ) : ℝ) * (sign : ℝ) ^ (k - j) * (c k / (2 : ℝ) ^ k),
              fun j hj => hres_iv j (by omega), ?_⟩
      have harg : m + (sign : ℝ) * (h / 2) + (h / 2) * v = m + h * u := by dsimp [u]; ring
      rw [harg, hc_eq]
      exact l2l_shift_half_eq P_ORD c (sign : ℝ) v

private lemma tryAddM2LToLocalFastAdapt_sound {N : ℕ} {e G : ℕ → ℝ} {getKnot : Nat → Int} {getHeight getSlope : Nat → Iv}
    (hD : DataValid N e G getKnot getHeight getSlope)
    {f : ℝ → ℝ} {l0 : Iv} {lTail : List Iv} {mP mB : Int} {b1 b2 hPN hBN wBN : ℕ} {MB : List Iv}
    {negA : Bool} {ad adm1 rhoHi : ℕ} {res : LocalPoly}
    (hhP : 0 < Int.ofNat hPN) (hL : LocalPolyEncl f ((mP : ℝ) / S) (((Int.ofNat hPN : Int) : ℝ) / S) (l0 :: lTail))
    (hB : NodeValid N e G (b1, b2, mB, Int.ofNat hBN, Int.ofNat wBN, MB))
    (hAdBnd : (mP - mB).natAbs < S * 2 ^ 128)
    (hsa : intSignAbs (Int.sub mP mB) = (negA, ad))
    (had0 : Nat.beq ad 0 = false)
    (hadm1 : Nat.sub ad 1 = adm1)
    (hrho : Nat.div (Nat.add (Nat.mul S (Nat.add hPN hBN)) adm1) ad = rhoHi)
    (hres : tryAddM2LToLocalFastAdapt l0 lTail ad wBN rhoHi hPN hBN adm1 (!negA) MB = some res) :
    LocalPolyEncl
      (fun x => f x + (-2) * ∑ k ∈ Finset.Ico b1 b2, ∫ y, Real.log |x - y| * pwPiece e G k y)
      ((mP : ℝ) / S) (((Int.ofNat hPN : Int) : ℝ) / S) res := by
  delta tryAddM2LToLocalFastAdapt at hres; dsimp only at hres
  cases hrhoOk : Nat.ble rhoHi Sm1 with | false => rw [hrhoOk] at hres; cases hres | true =>
  rw [hrhoOk] at hres; dsimp only at hres
  cases ht15 : Nat.ble (panelTail15Nat wBN rhoHi) 2535301200456458803 with
  | false => rw [ht15] at hres; cases hres
  | true =>
    rw [ht15] at hres; dsimp only at hres
    exact addM2LToLocalNatOpt_spec hD hL hhP hB hAdBnd
      (addM2LToLocalNatOpt_of_tail hsa had0 hadm1 (by rw [nat_mul_comm]; exact hrho) rfl
        (by rw [nat_mul_comm]) (by rw [nat_mul_comm]) (by rw [nat_mul_comm]) (by rw [nat_mul_comm]) hres)

private lemma tryAddM2LToLocalFastCore_sound {N : ℕ} {e G : ℕ → ℝ} {getKnot : Nat → Int} {getHeight getSlope : Nat → Iv}
    (hD : DataValid N e G getKnot getHeight getSlope)
    {f : ℝ → ℝ} {l0 : Iv} {lTail : List Iv} {mP mB : Int} {b1 b2 hPN hBN wBN : ℕ} {MB : List Iv} {res : LocalPoly}
    (hhP : 0 < Int.ofNat hPN) (hL : LocalPolyEncl f ((mP : ℝ) / S) (((Int.ofNat hPN : Int) : ℝ) / S) (l0 :: lTail))
    (hB : NodeValid N e G (b1, b2, mB, Int.ofNat hBN, Int.ofNat wBN, MB))
    (hAdBnd : (mP - mB).natAbs < S * 2 ^ 128)
    (hres : tryAddM2LToLocalFastCore l0 lTail mP hPN hBN wBN (b1, b2, mB, Int.ofNat hBN, Int.ofNat wBN, MB) = some res) :
    LocalPolyEncl
      (fun x => f x + (-2) * ∑ k ∈ Finset.Ico b1 b2, ∫ y, Real.log |x - y| * pwPiece e G k y)
      ((mP : ℝ) / S) (((Int.ofNat hPN : Int) : ℝ) / S) res := by
  have h := tryAddM2LToLocalFastCore_some hres
  dsimp only at h
  rcases h with ⟨had0, hadapt | hnat | ⟨hgt4, hresEq⟩⟩
  · exact tryAddM2LToLocalFastAdapt_sound hD hhP hL hB hAdBnd rfl had0 rfl rfl hadapt
  · exact addM2LToLocalNatOpt_spec hD hL hhP hB hAdBnd
      (addM2LToLocalNatOpt_of_core (hcore := hnat) rfl had0 rfl
        (by rw [nat_mul_comm]; rfl) (by rw [nat_mul_comm]; rfl) (by rw [nat_mul_comm]; rfl) (by rw [nat_mul_comm]; rfl) (by rw [nat_mul_comm]; rfl))
  · rw [hresEq]
    have hadEq : (intSignAbs (Int.sub mP mB)).2 = (Int.sub mP mB).natAbs := by
      cases Int.sub mP mB <;> rfl
    rw [hadEq] at had0 hgt4
    have hsep : isWellSep mP (Int.ofNat hPN) mB (Int.ofNat hBN) = true := by
      have hadPos : 0 < (Int.sub mP mB).natAbs := by
        have : (Int.sub mP mB).natAbs ≠ 0 := by intro hc; rw [hc] at had0; cases had0
        omega
      have h4lt : 4 * (hPN + hBN) < (Int.sub mP mB).natAbs := by
        by_contra hle; push Not at hle
        have ht := Nat.ble_eq.mpr hle; change Nat.ble _ (Nat.mul 4 (Nat.add hPN hBN)) = true at ht
        rw [ht] at hgt4; cases hgt4
      have hhs : (Int.ofNat hPN + Int.ofNat hBN).natAbs = hPN + hBN := by
        change ((hPN : Int) + (hBN : Int)).natAbs = hPN + hBN; omega
      simp only [isWellSep, Bool.and_eq_true, decide_eq_true_eq, hhs]
      exact ⟨hadPos, h4lt⟩
    exact addM2LToLocal_sound hD hhP hL hB hsep hAdBnd

theorem tryAddM2LToLocalFast_sound {N : ℕ} {e G : ℕ → ℝ} {getKnot : Nat → Int} {getHeight getSlope : Nat → Iv}
    (hD : DataValid N e G getKnot getHeight getSlope)
    {f : ℝ → ℝ} {mP hP : Int} {L res : LocalPoly} {B : NodeData}
    (hhP : 0 < hP) (hL : LocalPolyEncl f ((mP : ℝ) / S) ((hP : ℝ) / S) L)
    (hB : NodeValid N e G B) (hAdBnd : (mP - B.2.2.1).natAbs < S * 2 ^ 128)
    (hres : tryAddM2LToLocalFast L mP hP B = some res) :
    LocalPolyEncl
      (fun x => f x + (-2) * ∑ k ∈ Finset.Ico B.1 B.2.1, ∫ y, Real.log |x - y| * pwPiece e G k y)
      ((mP : ℝ) / S) ((hP : ℝ) / S) res := by
  rcases B with ⟨b1, b2, mB, hBi, wBi, MB⟩
  unfold tryAddM2LToLocalFast at hres; dsimp only at hres
  cases L with | nil => cases hres | cons l0 lTail =>
  dsimp only at hres
  cases hP with | negSucc _ => cases hres | ofNat hPN =>
  dsimp only at hres
  cases hBi with | negSucc _ => cases hres | ofNat hBN =>
  dsimp only at hres
  cases had0 : Nat.beq (intSignAbs (Int.sub mP mB)).2 0 with | true => rw [had0] at hres; cases hres | false =>
  rw [had0] at hres; dsimp only at hres
  cases h23 : Nat.ble (Nat.mul 2 (intSignAbs (Int.sub mP mB)).2) (Nat.mul 3 (Nat.add hPN hBN)) with | true => rw [h23] at hres; cases hres | false =>
  rw [h23] at hres; dsimp only at hres
  cases wBi with | negSucc _ => cases hres | ofNat wBN =>
  dsimp only at hres
  have hcore : tryAddM2LToLocalFastCore l0 lTail mP hPN hBN wBN (b1, b2, mB, Int.ofNat hBN, Int.ofNat wBN, MB) = some res := by
    unfold tryAddM2LToLocalFastCore; dsimp only; rw [had0]; dsimp only; rw [h23]; exact hres
  exact tryAddM2LToLocalFastCore_sound hD hhP hL hB hAdBnd hcore

theorem absorbFarLoopFast_sound {N : ℕ} {e G : ℕ → ℝ} {getTree : Nat → TreeNode}
    {getKnot : Nat → Int} {getHeight getSlope : Nat → Iv}
    (hD : DataValid N e G getKnot getHeight getSlope) (hT : TreeValid N e G getTree)
    {mP hP : Int} (hhP : 0 < hP) (hmPbnd : mP.natAbs ≤ 8 * S) :
    ∀ (fuel : ℕ) (stack : List Nat) (fL : ℝ → ℝ) (L : LocalPoly) (nearRev : List Nat),
      LocalPolyEncl fL ((mP : ℝ) / S) ((hP : ℝ) / S) L →
      let res := absorbFarLoopFast getTree mP hP fuel stack L nearRev
      ∃ fL' : ℝ → ℝ,
        LocalPolyEncl fL' ((mP : ℝ) / S) ((hP : ℝ) / S) res.1 ∧
        ∀ x : ℝ, fL' x + nodesNegTwoPot e G getTree res.2 x =
          fL x + nodesNegTwoPot e G getTree (nearRev.reverse ++ stack) x := by
  intro fuel
  induction fuel with
  | zero => intro _ fL _ _ hL; exact ⟨fL, hL, fun _ => rfl⟩
  | succ fuel ih =>
    intro stack fL L nearRev hL
    cases stack with
    | nil => exact ⟨fL, hL, fun x => by simp [absorbFarLoopFast]⟩
    | cons idB rest =>
      unfold absorbFarLoopFast; dsimp only
      obtain ⟨hVB, hmB, hChB⟩ := hT idB
      cases hm2l : tryAddM2LToLocalFast L mP hP (getTree idB).1 with
      | some L' =>
        have hAdBnd : (mP - (getTree idB).1.2.2.1).natAbs < S * 2 ^ 128 := by
          have h1 : (mP - (getTree idB).1.2.2.1).natAbs ≤ 16 * S := by omega
          have h16 : 16 < 2 ^ 128 :=
        lt_of_lt_of_le (by decide : 16 < 2 ^ 5) (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 5 ≤ 128))
          exact lt_of_le_of_lt h1 (by rw [mul_comm S]; exact Nat.mul_lt_mul_of_pos_right h16 S_pos)
        have hL1 := tryAddM2LToLocalFast_sound hD hhP hL hVB hAdBnd hm2l
        obtain ⟨fL', hL', hEq⟩ := ih rest _ L' nearRev hL1
        refine ⟨fL', hL', fun x => ?_⟩
        rw [hEq x, nodesNegTwoPot_append, nodesNegTwoPot_append, nodesNegTwoPot_cons]; ring
      | none =>
        cases hleaf : Nat.beq (getTree idB).1.2.1 (Nat.add (getTree idB).1.1 1) with
        | true =>
          obtain ⟨fL', hL', hEq⟩ := ih rest fL L (idB :: nearRev) hL
          refine ⟨fL', hL', fun x => ?_⟩
          rw [hEq x, List.reverse_cons, nodesNegTwoPot_append, nodesNegTwoPot_append,
              nodesNegTwoPot_append, nodesNegTwoPot_cons, nodesNegTwoPot_cons, nodesNegTwoPot_nil]; ring
        | false =>
          cases intGeFast (getTree idB).1.2.2.2.1 hP with
          | true =>
            have hnotLeaf : (getTree idB).1.2.1 ≠ (getTree idB).1.1 + 1 := by intro h; change Nat.beq _ (_ + 1) = false at hleaf; rw [h, Nat.beq_refl] at hleaf; cases hleaf
            obtain ⟨hL1, hMid, hR2⟩ := hChB hnotLeaf
            have hLlo := (hT (getTree idB).2.1).1.1; have hRlo := (hT (getTree idB).2.2).1.1
            obtain ⟨fL', hL', hEq⟩ := ih ((getTree idB).2.1 :: (getTree idB).2.2 :: rest) fL L nearRev hL
            refine ⟨fL', hL', fun x => ?_⟩
            rw [hEq x, nodesNegTwoPot_append, nodesNegTwoPot_append,
                nodesNegTwoPot_cons, nodesNegTwoPot_cons, nodesNegTwoPot_cons]
            have hsplit : ∑ k ∈ Finset.Ico (getTree idB).1.1 (getTree idB).1.2.1, ∫ y, Real.log |x - y| * pwPiece e G k y =
                (∑ k ∈ Finset.Ico (getTree (getTree idB).2.1).1.1 (getTree (getTree idB).2.1).1.2.1, ∫ y, Real.log |x - y| * pwPiece e G k y) +
                (∑ k ∈ Finset.Ico (getTree (getTree idB).2.2).1.1 (getTree (getTree idB).2.2).1.2.1, ∫ y, Real.log |x - y| * pwPiece e G k y) := by
              rw [← hL1, ← hR2, ← hMid]
              exact (Finset.sum_Ico_consecutive _ hLlo.le (hMid.le.trans hRlo.le)).symm
            rw [hsplit]; ring
          | false =>
            obtain ⟨fL', hL', hEq⟩ := ih rest fL L (idB :: nearRev) hL
            refine ⟨fL', hL', fun x => ?_⟩
            rw [hEq x, List.reverse_cons, nodesNegTwoPot_append, nodesNegTwoPot_append,
                nodesNegTwoPot_append, nodesNegTwoPot_cons, nodesNegTwoPot_cons, nodesNegTwoPot_nil]; ring

theorem absorbFarLoopMinSegs_sound {N : ℕ} {e G : ℕ → ℝ} {getTree : Nat → TreeNode}
    {getKnot : Nat → Int} {getHeight getSlope : Nat → Iv}
    (hD : DataValid N e G getKnot getHeight getSlope) (hT : TreeValid N e G getTree)
    {mP hP : Int} (hhP : 0 < hP) (hmPbnd : mP.natAbs ≤ 8 * S) (minSegs : Nat) :
    ∀ (fuel : ℕ) (stack : List Nat) (fL : ℝ → ℝ) (L : LocalPoly) (nearRev : List Nat),
      LocalPolyEncl fL ((mP : ℝ) / S) ((hP : ℝ) / S) L →
      let res := absorbFarLoopMinSegs getTree mP hP minSegs fuel stack L nearRev
      ∃ fL' : ℝ → ℝ,
        LocalPolyEncl fL' ((mP : ℝ) / S) ((hP : ℝ) / S) res.1 ∧
        ∀ x : ℝ, fL' x + nodesNegTwoPot e G getTree res.2 x =
          fL x + nodesNegTwoPot e G getTree (nearRev.reverse ++ stack) x := by
  intro fuel
  induction fuel with
  | zero => intro _ fL _ _ hL; exact ⟨fL, hL, fun _ => rfl⟩
  | succ fuel ih =>
    intro stack fL L nearRev hL
    cases stack with
    | nil => exact ⟨fL, hL, fun x => by simp [absorbFarLoopMinSegs]⟩
    | cons idB rest =>
      unfold absorbFarLoopMinSegs; dsimp only
      cases hms : Nat.ble minSegs (Nat.sub (getTree idB).1.2.1 (getTree idB).1.1) with
      | false =>
        obtain ⟨fL', hL', hEq⟩ := ih rest fL L (idB :: nearRev) hL
        refine ⟨fL', hL', fun x => ?_⟩
        rw [hEq x, List.reverse_cons, nodesNegTwoPot_append, nodesNegTwoPot_append,
            nodesNegTwoPot_append, nodesNegTwoPot_cons, nodesNegTwoPot_cons, nodesNegTwoPot_nil]; ring
      | true =>
        obtain ⟨hVB, hmB, hChB⟩ := hT idB
        cases hm2l : tryAddM2LToLocalFast L mP hP (getTree idB).1 with
        | some L' =>
          have hAdBnd : (mP - (getTree idB).1.2.2.1).natAbs < S * 2 ^ 128 := by
            have h1 : (mP - (getTree idB).1.2.2.1).natAbs ≤ 16 * S := by omega
            have h16 : 16 < 2 ^ 128 :=
        lt_of_lt_of_le (by decide : 16 < 2 ^ 5) (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 5 ≤ 128))
            exact lt_of_le_of_lt h1 (by rw [mul_comm S]; exact Nat.mul_lt_mul_of_pos_right h16 S_pos)
          have hL1 := tryAddM2LToLocalFast_sound hD hhP hL hVB hAdBnd hm2l
          obtain ⟨fL', hL', hEq⟩ := ih rest _ L' nearRev hL1
          refine ⟨fL', hL', fun x => ?_⟩
          rw [hEq x, nodesNegTwoPot_append, nodesNegTwoPot_append, nodesNegTwoPot_cons]; ring
        | none =>
          cases hleaf : Nat.beq (getTree idB).1.2.1 (Nat.add (getTree idB).1.1 1) with
          | true =>
            obtain ⟨fL', hL', hEq⟩ := ih rest fL L (idB :: nearRev) hL
            refine ⟨fL', hL', fun x => ?_⟩
            rw [hEq x, List.reverse_cons, nodesNegTwoPot_append, nodesNegTwoPot_append,
                nodesNegTwoPot_append, nodesNegTwoPot_cons, nodesNegTwoPot_cons, nodesNegTwoPot_nil]; ring
          | false =>
            cases intGeFast (getTree idB).1.2.2.2.1 hP with
            | true =>
              have hnotLeaf : (getTree idB).1.2.1 ≠ (getTree idB).1.1 + 1 := by intro h; change Nat.beq _ (_ + 1) = false at hleaf; rw [h, Nat.beq_refl] at hleaf; cases hleaf
              obtain ⟨hL1, hMid, hR2⟩ := hChB hnotLeaf
              have hLlo := (hT (getTree idB).2.1).1.1; have hRlo := (hT (getTree idB).2.2).1.1
              obtain ⟨fL', hL', hEq⟩ := ih ((getTree idB).2.1 :: (getTree idB).2.2 :: rest) fL L nearRev hL
              refine ⟨fL', hL', fun x => ?_⟩
              rw [hEq x, nodesNegTwoPot_append, nodesNegTwoPot_append,
                  nodesNegTwoPot_cons, nodesNegTwoPot_cons, nodesNegTwoPot_cons]
              have hsplit : ∑ k ∈ Finset.Ico (getTree idB).1.1 (getTree idB).1.2.1, ∫ y, Real.log |x - y| * pwPiece e G k y =
                  (∑ k ∈ Finset.Ico (getTree (getTree idB).2.1).1.1 (getTree (getTree idB).2.1).1.2.1, ∫ y, Real.log |x - y| * pwPiece e G k y) +
                  (∑ k ∈ Finset.Ico (getTree (getTree idB).2.2).1.1 (getTree (getTree idB).2.2).1.2.1, ∫ y, Real.log |x - y| * pwPiece e G k y) := by
                rw [← hL1, ← hR2, ← hMid]
                exact (Finset.sum_Ico_consecutive _ hLlo.le (hMid.le.trans hRlo.le)).symm
              rw [hsplit]; ring
            | false =>
              obtain ⟨fL', hL', hEq⟩ := ih rest fL L (idB :: nearRev) hL
              refine ⟨fL', hL', fun x => ?_⟩
              rw [hEq x, List.reverse_cons, nodesNegTwoPot_append, nodesNegTwoPot_append,
                  nodesNegTwoPot_append, nodesNegTwoPot_cons, nodesNegTwoPot_cons, nodesNegTwoPot_nil]; ring

private lemma Poly3Encl_addMulIv {f g : ℝ → ℝ} {m h c : ℝ} {acc p : Poly3} {w : Iv}
    (hacc : Poly3Encl f m h acc) (hc : InIv c w) (hp : Poly3Encl g m h p) :
    Poly3Encl (fun x => f x + c * g x) m h (poly3AddMulIv acc w p) := by
  intro u hu
  obtain ⟨a0, a1, a2, a3, ha0, ha1, ha2, ha3, ha⟩ := hacc u hu
  obtain ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, hb⟩ := hp u hu
  rcases w with ⟨w1, w2⟩
  obtain ⟨hw1, hw2⟩ := hc
  dsimp only at hw1 hw2
  cases w1 with
  | ofNat v1 =>
    cases w2 with
    | ofNat v2 =>
      dsimp only [poly3AddMulIv]
      have hw1' : (v1 : ℝ) ≤ (S : ℝ) * c := by simpa [Int.ofNat_eq_natCast] using hw1
      have hw2' : (S : ℝ) * c ≤ (v2 : ℝ) := by simpa [Int.ofNat_eq_natCast] using hw2
      have hc0 : 0 ≤ c := by nlinarith [Nat.cast_nonneg (α := ℝ) v1, Sr_pos]
      have hcLo : (v1 : ℝ) / (S : ℝ) ≤ c := (div_le_iff₀ Sr_pos).mpr (by linarith [mul_comm (S : ℝ) c])
      have hcHi : c ≤ (v2 : ℝ) / (S : ℝ) := (le_div_iff₀ Sr_pos).mpr (by linarith [mul_comm (S : ℝ) c])
      have hmul : ∀ {x : Iv} {vx : ℝ}, InIv vx x → InIv (c * vx) (ivMulSignedNat1 v1 v2 false x) := fun hx => by
        have hm := ivMulSignedNat1_spec (neg := false) hx hc0 hcLo hcHi
        simpa only [Bool.false_eq_true, ↓reduceIte] using hm
      exact ⟨a0 + c * b0, a1 + c * b1, a2 + c * b2, a3 + c * b3,
        InIv_add ha0 (hmul hb0), InIv_add ha1 (hmul hb1), InIv_add ha2 (hmul hb2), InIv_add ha3 (hmul hb3),
        by rw [ha, hb]; ring⟩
    | negSucc v2 =>
      dsimp only [poly3AddMulIv]
      exact ⟨a0 + c * b0, a1 + c * b1, a2 + c * b2, a3 + c * b3,
        InIv_add ha0 (InIv_mul ⟨hw1, hw2⟩ hb0), InIv_add ha1 (InIv_mul ⟨hw1, hw2⟩ hb1),
        InIv_add ha2 (InIv_mul ⟨hw1, hw2⟩ hb2), InIv_add ha3 (InIv_mul ⟨hw1, hw2⟩ hb3),
        by rw [ha, hb]; ring⟩
  | negSucc v1 =>
    cases w2 with
    | ofNat v2 =>
      dsimp only [poly3AddMulIv]
      exact ⟨a0 + c * b0, a1 + c * b1, a2 + c * b2, a3 + c * b3,
        InIv_add ha0 (InIv_mul ⟨hw1, hw2⟩ hb0), InIv_add ha1 (InIv_mul ⟨hw1, hw2⟩ hb1),
        InIv_add ha2 (InIv_mul ⟨hw1, hw2⟩ hb2), InIv_add ha3 (InIv_mul ⟨hw1, hw2⟩ hb3),
        by rw [ha, hb]; ring⟩
    | negSucc v2 =>
      dsimp only [poly3AddMulIv]
      have hw1' : -((Nat.add v1 1 : ℕ) : ℝ) ≤ (S : ℝ) * c := by
        change -(((v1 + 1 : ℕ) : ℝ)) ≤ _; simpa [Int.cast_negSucc] using hw1
      have hw2' : (S : ℝ) * c ≤ -((Nat.add v2 1 : ℕ) : ℝ) := by
        change _ ≤ -(((v2 + 1 : ℕ) : ℝ)); simpa [Int.cast_negSucc] using hw2
      have hnc0 : 0 ≤ -c := by nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.add v2 1), Sr_pos]
      have hncLo : ((Nat.add v2 1 : ℕ) : ℝ) / (S : ℝ) ≤ -c := (div_le_iff₀ Sr_pos).mpr (by linarith [mul_comm (S : ℝ) c])
      have hncHi : -c ≤ ((Nat.add v1 1 : ℕ) : ℝ) / (S : ℝ) := (le_div_iff₀ Sr_pos).mpr (by linarith [mul_comm (S : ℝ) c])
      have hmul : ∀ {x : Iv} {vx : ℝ}, InIv vx x → InIv (c * vx) (ivMulSignedNat1 (Nat.add v2 1) (Nat.add v1 1) true x) := fun hx => by
        have hm := ivMulSignedNat1_spec (neg := true) hx hnc0 hncLo hncHi
        simpa only [↓reduceIte, neg_neg] using hm
      exact ⟨a0 + c * b0, a1 + c * b1, a2 + c * b2, a3 + c * b3,
        InIv_add ha0 (hmul hb0), InIv_add ha1 (hmul hb1), InIv_add ha2 (hmul hb2), InIv_add ha3 (hmul hb3),
        by rw [ha, hb]; ring⟩

theorem evalRunHkLoopFast_sound {N : ℕ} {e G : ℕ → ℝ} {getKnot : Nat → Int} {getHeight getSlope : Nat → Iv}
    {getKS : Nat → Int × Iv}
    (hD : DataValid N e G getKnot getHeight getSlope)
    (hKS : ∀ i ≤ N, (getKS i).1 = getKnot i ∧ (getKS i).2 = getSlope i)
    {mP : Int} {hPN hSq h3 h4 h2Lo h2Hi : ℕ}
    (hhPN : 0 < hPN) (hhHalf : 2 * hPN ≤ S)
    (hhSq : hSq = Nat.mul hPN hPN) (hh3 : h3 = Nat.mul hSq hPN) (hh4 : h4 = Nat.mul hSq hSq)
    (hh2Lo : h2Lo = Nat.div hSq S) (hh2Hi : h2Hi = Nat.div (Nat.add hSq Sm1) S)
    (hmPbnd : mP.natAbs ≤ 8 * S)
    {r0 r1 : ℕ} (h1N : r1 ≤ N) :
    ∀ (n i0 : ℕ) (sL : Iv) (fAcc : ℝ → ℝ) (acc : Poly3),
      r0 ≤ i0 → i0 + n ≤ r1 + 1 →
      (0 < n → InIv (if r0 < i0 then slope e G (i0 - 1) else 0) sL) →
      Poly3Encl fAcc ((mP : ℝ) / S) ((hPN : ℝ) / S) acc →
      Poly3Encl
        (fun x => fAcc x + ∑ i ∈ Finset.Ico i0 (i0 + n),
          (-2 : ℝ) * (((if i < r1 then slope e G i else 0) - (if r0 < i then slope e G (i - 1) else 0)) * Hk (x - e i)))
        ((mP : ℝ) / S) ((hPN : ℝ) / S)
        (evalRunHkLoopFast getKS mP hPN h3 h4 h2Lo h2Hi r1 n i0 sL acc) := by
  intro n
  induction n with
  | zero => intro i0 _ fAcc acc _ _ _ hacc; simpa [evalRunHkLoopFast] using hacc
  | succ n ih =>
    intro i0 sL fAcc acc hr0i hi0n hsL_hyp hacc
    have hi0N : i0 ≤ N := by omega
    obtain ⟨hkEq, hsEq⟩ := hKS i0 hi0N
    have hsL : InIv (if r0 < i0 then slope e G (i0 - 1) else 0) sL := hsL_hyp (Nat.succ_pos n)
    have hsR : InIv (if i0 < r1 then slope e G i0 else 0) (match Nat.ble (Nat.add i0 1) r1 with | true => (getKS i0).2 | false => ivZero) := by
      rw [hsEq]
      cases h1 : Nat.ble (Nat.add i0 1) r1 with
      | true =>
        have hlt : i0 < r1 := by have := Nat.le_of_ble_eq_true h1; change i0 + 1 ≤ r1 at this; omega
        simp only [hlt, ↓reduceIte]; exact hD.2.2.2.2.2.2.2 i0 (by omega)
      | false =>
        have hge : ¬(i0 < r1) := by intro hc; have := Nat.ble_eq.mpr (show Nat.add i0 1 ≤ r1 by change i0 + 1 ≤ r1; omega); rw [this] at h1; cases h1
        simp only [hge, ↓reduceIte]; exact InIv_zero
    have hwHk := InIv_scaleInt (-2) (InIv_sub hsR hsL)
    have hkb := hD.2.2.2.2.2.1 i0 hi0N
    have hbnd : ((getKS i0).1 - mP).natAbs < S * 2 ^ 128 := by
      rw [hkEq]
      have hSI : SI = (S : Int) := rfl
      have h1 : (getKnot i0 - mP).natAbs ≤ 16 * S := by omega
      have h16 : 16 < 2 ^ 128 :=
        lt_of_lt_of_le (by decide : 16 < 2 ^ 5) (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 5 ≤ 128))
      exact lt_of_le_of_lt h1 (by rw [mul_comm S]; exact Nat.mul_lt_mul_of_pos_right h16 S_pos)
    have hHk0 := hkDeg3FastCore_sound (eS := (getKS i0).1) hhPN hhHalf hhSq hh3 hh4 hh2Lo hh2Hi hbnd
    have hHk_sym : Poly3Encl (fun x => Hk (x - e i0)) ((mP : ℝ) / S) ((hPN : ℝ) / S) (hkDeg3FastCore (getKS i0).1 mP hPN h3 h4 h2Lo h2Hi) := by
      intro u hu; obtain ⟨c0, c1, c2, c3, h0, h1, h2, h3', heq⟩ := hHk0 u hu
      refine ⟨c0, c1, c2, c3, h0, h1, h2, h3', ?_⟩
      dsimp only; rw [hkEq] at heq; rw [hD.2.2.2.2.1 i0 hi0N, ← Hk_neg, neg_sub]; exact heq
    have hadd : Poly3Encl
        (fun x => fAcc x + (-2 : ℝ) * (((if i0 < r1 then slope e G i0 else 0) - (if r0 < i0 then slope e G (i0 - 1) else 0)) * Hk (x - e i0)))
        ((mP : ℝ) / S) ((hPN : ℝ) / S)
        (poly3AddMulIv acc (ivScaleInt (ivSub (match Nat.ble (Nat.add i0 1) r1 with | true => (getKS i0).2 | false => ivZero) sL) (-2))
          (hkDeg3FastCore (getKS i0).1 mP hPN h3 h4 h2Lo h2Hi)) := by
      have h0 := Poly3Encl_addMulIv hacc hwHk hHk_sym
      convert h0 using 1; funext x; push_cast; ring
    have hsNext : 0 < n → InIv (if r0 < i0 + 1 then slope e G (i0 + 1 - 1) else 0)
        (match Nat.ble (Nat.add i0 1) r1 with | true => (getKS i0).2 | false => ivZero) := fun hn => by
      have hi0lt : i0 < r1 := by omega
      have hr0lt : r0 < i0 + 1 := by omega
      simpa only [hi0lt, hr0lt, Nat.add_sub_cancel, ↓reduceIte] using hsR
    have hrec := ih (i0 + 1) _ _ _ (by omega) (by omega) hsNext hadd
    unfold evalRunHkLoopFast; dsimp only
    convert hrec using 1
    · funext x
      rw [show i0 + (n + 1) = (i0 + 1) + n by omega, Finset.sum_eq_sum_Ico_succ_bot (by omega : i0 < i0 + 1 + n)]; ring
    · rfl

theorem evalRunsLoopFast_sound {N : ℕ} {e G : ℕ → ℝ} {getKnot : Nat → Int} {getHeight getSlope : Nat → Iv}
    {getKS : Nat → Int × Iv}
    (hD : DataValid N e G getKnot getHeight getSlope)
    (hKS : ∀ i ≤ N, (getKS i).1 = getKnot i ∧ (getKS i).2 = getSlope i)
    {mP : Int} {hPN hSq h3 h4 h2Lo h2Hi : ℕ}
    (hhPN : 0 < hPN) (hhHalf : 2 * hPN ≤ S)
    (hhSq : hSq = Nat.mul hPN hPN) (hh3 : h3 = Nat.mul hSq hPN) (hh4 : h4 = Nat.mul hSq hSq)
    (hh2Lo : h2Lo = Nat.div hSq S) (hh2Hi : h2Hi = Nat.div (Nat.add hSq Sm1) S)
    (hmPbnd : mP.natAbs ≤ 8 * S) :
    ∀ (runs : List (Nat × Nat)) (fAcc : ℝ → ℝ) (acc : Poly3),
      Poly3Encl fAcc ((mP : ℝ) / S) ((hPN : ℝ) / S) acc →
      (evalRunsLoopFast getKS getHeight mP hPN hSq h3 h4 h2Lo h2Hi N runs acc).1 = true →
      Poly3Encl (fun x => fAcc x + runsNegTwoPot e G runs x) ((mP : ℝ) / S) ((hPN : ℝ) / S)
        (evalRunsLoopFast getKS getHeight mP hPN hSq h3 h4 h2Lo h2Hi N runs acc).2 := by
  intro runs
  induction runs with
  | nil => intro fAcc acc hacc _; simpa [evalRunsLoopFast, runsNegTwoPot_nil] using hacc
  | cons r rest ih =>
    rcases r with ⟨r0, r1⟩
    intro fAcc acc hacc hok
    unfold evalRunsLoopFast at hok ⊢; dsimp only at hok ⊢
    by_cases hbad : (!((decide (r0 = 0) || decide (((getKS r0).1 - mP).natAbs > hPN)) &&
        (decide (r1 ≥ N) || decide (((getKS r1).1 - mP).natAbs > hPN)) &&
        decide (r0 < r1) && decide (r1 ≤ N))) = true
    · rw [hbad] at hok; simp at hok
    rw [Bool.eq_false_iff.mpr hbad] at hok ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hok ⊢
    have h01 : r0 < r1 := by by_contra hc; apply hbad; simp [hc]
    have h1N : r1 ≤ N := by by_contra hc; apply hbad; simp [hc]
    have hokA : r0 = 0 ∨ hPN < ((getKS r0).1 - mP).natAbs := by
      by_contra hc; push Not at hc; apply hbad; simp [hc.1, show ¬(((getKS r0).1 - mP).natAbs > hPN) by omega]
    have hokB : N ≤ r1 ∨ hPN < ((getKS r1).1 - mP).natAbs := by
      by_contra hc; push Not at hc; apply hbad; simp [show ¬(r1 ≥ N) by omega, show ¬(((getKS r1).1 - mP).natAbs > hPN) by omega]
    have hk0Eq : (getKS r0).1 = getKnot r0 := (hKS r0 (by omega)).1
    have hk1Eq : (getKS r1).1 = getKnot r1 := (hKS r1 h1N).1
    have hHd_neg : ∀ t : ℝ, Trace86.Hd (-t) = -Trace86.Hd t := fun t => by unfold Trace86.Hd; rw [Real.log_neg_eq_log]; ring
    set acc1Iv : Poly3 := match Nat.ble (Nat.add r1 1) N with
      | true => poly3AddMulIv acc (ivScaleInt (getHeight r1) (-2)) (hdDeg3FastCore (getKS r1).1 mP hPN hSq h3 h4)
      | false => acc
    have hacc1 : Poly3Encl (fun x => fAcc x + 2 * G r1 * Trace86.Hd (x - e r1)) ((mP : ℝ) / S) ((hPN : ℝ) / S) acc1Iv := by
      dsimp only [acc1Iv]
      cases hlt : Nat.ble (Nat.add r1 1) N with
      | true =>
        have hr1lt : r1 < N := by have := Nat.le_of_ble_eq_true hlt; change r1 + 1 ≤ N at this; omega
        have hsep : hPN < ((getKS r1).1 - mP).natAbs := hokB.resolve_left (by omega)
        have hkb := hD.2.2.2.2.2.1 r1 h1N
        have hbnd : ((getKS r1).1 - mP).natAbs < S * 2 ^ 128 := by
          rw [hk1Eq]; have hSI : SI = (S : Int) := rfl; have h1 : (getKnot r1 - mP).natAbs ≤ 16 * S := by omega
          have h16 : 16 < 2 ^ 128 :=
        lt_of_lt_of_le (by decide : 16 < 2 ^ 5) (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 5 ≤ 128))
          exact lt_of_le_of_lt h1 (by rw [mul_comm S]; exact Nat.mul_lt_mul_of_pos_right h16 S_pos)
        have hadd := Poly3Encl_addMulIv hacc (InIv_scaleInt (-2) (hD.2.2.2.2.2.2.1 r1 h1N)) (hdDeg3FastCore_sound hhPN hhSq hh3 hh4 hsep hbnd)
        convert hadd using 1; funext x
        rw [hk1Eq, hD.2.2.2.2.1 r1 h1N, show (getKnot r1 : ℝ) / S - x = -(x - (getKnot r1 : ℝ) / S) by ring, hHd_neg]; push_cast; ring
      | false =>
        have hr1N : r1 = N := by
          by_contra hc; have := Nat.ble_eq.mpr (show Nat.add r1 1 ≤ N by change r1 + 1 ≤ N; omega); rw [this] at hlt; cases hlt
        have hGN : G r1 = 0 := by rw [hr1N]; exact hD.2.2.2.1
        simpa [hGN] using hacc
    set acc2Iv : Poly3 := match Nat.ble 1 r0 with
      | true => poly3AddMulIv acc1Iv (ivScaleInt (getHeight r0) 2) (hdDeg3FastCore (getKS r0).1 mP hPN hSq h3 h4)
      | false => acc1Iv
    have hacc2 : Poly3Encl (fun x => fAcc x + 2 * G r1 * Trace86.Hd (x - e r1) - 2 * G r0 * Trace86.Hd (x - e r0))
        ((mP : ℝ) / S) ((hPN : ℝ) / S) acc2Iv := by
      dsimp only [acc2Iv]
      cases hpos : Nat.ble 1 r0 with
      | true =>
        have hr0pos : 0 < r0 := by have := Nat.le_of_ble_eq_true hpos; omega
        have hsep : hPN < ((getKS r0).1 - mP).natAbs := hokA.resolve_left (by omega)
        have hkb := hD.2.2.2.2.2.1 r0 (by omega)
        have hbnd : ((getKS r0).1 - mP).natAbs < S * 2 ^ 128 := by
          rw [hk0Eq]; have hSI : SI = (S : Int) := rfl; have h1 : (getKnot r0 - mP).natAbs ≤ 16 * S := by omega
          have h16 : 16 < 2 ^ 128 :=
        lt_of_lt_of_le (by decide : 16 < 2 ^ 5) (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 5 ≤ 128))
          exact lt_of_le_of_lt h1 (by rw [mul_comm S]; exact Nat.mul_lt_mul_of_pos_right h16 S_pos)
        have hadd := Poly3Encl_addMulIv hacc1 (InIv_scaleInt 2 (hD.2.2.2.2.2.2.1 r0 (by omega))) (hdDeg3FastCore_sound hhPN hhSq hh3 hh4 hsep hbnd)
        convert hadd using 1; funext x
        rw [hk0Eq, hD.2.2.2.2.1 r0 (by omega), show (getKnot r0 : ℝ) / S - x = -(x - (getKnot r0 : ℝ) / S) by ring, hHd_neg]; push_cast; ring
      | false =>
        have hr00 : r0 = 0 := by
          by_contra hc; have := Nat.ble_eq.mpr (show 1 ≤ r0 by omega); rw [this] at hpos; cases hpos
        have hG0 : G r0 = 0 := by rw [hr00]; exact hD.2.2.1
        simpa [hG0] using hacc1
    have hacc3 := evalRunHkLoopFast_sound hD hKS hhPN hhHalf hhSq hh3 hh4 hh2Lo hh2Hi hmPbnd h1N (Nat.sub (Nat.add r1 1) r0) r0 ivZero _ acc2Iv
      le_rfl (by change r0 + (r1 + 1 - r0) ≤ r1 + 1; omega) (fun _ => by simp [InIv_zero]) hacc2
    have hacc3' : Poly3Encl (fun x => fAcc x + (-2) * ∑ k ∈ Finset.Ico r0 r1, ∫ y, Real.log |x - y| * pwPiece e G k y)
        ((mP : ℝ) / S) ((hPN : ℝ) / S) (evalRunHkLoopFast getKS mP hPN h3 h4 h2Lo h2Hi r1 (Nat.sub (Nat.add r1 1) r0) r0 ivZero acc2Iv) := by
      convert hacc3 using 1; funext x
      have hsubEq : r0 + Nat.sub (Nat.add r1 1) r0 = r1 + 1 := by change r0 + (r1 + 1 - r0) = r1 + 1; omega
      rw [hsubEq, sum_integral_log_mul_pwPiece_run hD.1 h01 h1N x, ← Finset.mul_sum]; ring
    have hrec := ih _ _ hacc3' hok
    convert hrec using 1
    · funext x; rw [runsNegTwoPot_cons]; ring
    · rfl

theorem checkLeafPanelFast_sound {N : ℕ} {e G : ℕ → ℝ} {getTree : Nat → TreeNode}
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
    (hok : checkLeafPanelFast getTree getKS getHeight polys cBase N mP hP Lcur stillNear = true) :
    ∀ x : ℝ, ((mP : ℝ) / S) - ((hP : ℝ) / S) ≤ x → x ≤ ((mP : ℝ) / S) + ((hP : ℝ) / S) →
      (∀ i < polys.length, evalHighToLow (polys.getD i ([], ivZero)).1 x ≠ 0) →
      0 < cBaseR + x + fL x + nodesNegTwoPot e G getTree stillNear x -
        ∑ i ∈ Finset.range polys.length, ws.getD i 0 * Real.log |evalHighToLow (polys.getD i ([], ivZero)).1 x| := by
  cases hP with
  | negSucc _ => simp [checkLeafPanelFast] at hok
  | ofNat hPN =>
    unfold checkLeafPanelFast at hok; dsimp only at hok
    by_cases hhbad : (!(0 < hPN) || !(Nat.ble (Nat.mul 2 hPN) S)) = true
    · rw [hhbad] at hok; simp at hok
    rw [Bool.eq_false_iff.mpr hhbad] at hok; simp only [Bool.false_eq_true, ↓reduceIte] at hok
    have hhPN : 0 < hPN := by by_contra hc; apply hhbad; simp [hc]
    have hhHalf : 2 * hPN ≤ S := by
      cases hble : Nat.ble (Nat.mul 2 hPN) S with
      | true => exact Nat.ble_eq.mp hble
      | false => exfalso; apply hhbad; rw [hble]; simp
    have hCastH : ((Int.ofNat hPN : Int) : ℝ) = (hPN : ℝ) := by simp
    cases hmr : mergeNodeRuns getTree stillNear with
    | mk okM runs =>
      cases okM with
      | false => rw [hmr] at hok; simp at hok
      | true =>
        rw [hmr] at hok; dsimp only at hok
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
        cases hrun : evalRunsLoopFast getKS getHeight mP hPN (Nat.mul hPN hPN) (Nat.mul (Nat.mul hPN hPN) hPN)
            (Nat.mul (Nat.mul hPN hPN) (Nat.mul hPN hPN)) (Nat.div (Nat.mul hPN hPN) S)
            (Nat.div (Nat.add (Nat.mul hPN hPN) Sm1) S) N runs p0Iv with
        | mk okR pRuns =>
          cases okR with
          | false => dsimp only [p0Iv] at hrun; rw [hrun] at hok; simp at hok
          | true =>
            dsimp only [p0Iv] at hrun; rw [hrun] at hok; dsimp only at hok; simp only [decide_eq_true_eq] at hok
            have hruns := evalRunsLoopFast_sound hD hKS hhPN hhHalf rfl rfl rfl rfl rfl hmPbnd runs _ p0Iv hp0 (by dsimp only [p0Iv]; rw [hrun])
            dsimp only [p0Iv] at hruns; rw [hrun] at hruns; dsimp only at hruns
            have hruns_near : Poly3Encl (fun x => cBaseR + x + fL x + nodesNegTwoPot e G getTree stillNear x)
                ((mP : ℝ) / S) (((Int.ofNat hPN : Int) : ℝ) / S) pRuns := by
              rw [hCastH]
              convert hruns using 1; funext x
              have hmrs := mergeNodeRuns_sound e G getTree stillNear (by rw [hmr]) x
              rw [hmr] at hmrs; dsimp only at hmrs; rw [hmrs]
            have hpolys := evalPolysLoop_sound (P := fun x => ∀ i < polys.length, evalHighToLow (polys.getD i ([], ivZero)).1 x ≠ 0)
              polys ws _ _ hlen (fun _ h => h) hws hlog hruns_near.toLowerOn
            exact cubicMinLo_sound (div_pos (by rw [hCastH]; exact_mod_cast hhPN) Sr_pos) hpolys hok

private lemma poly3Encl_add_v {f g : ℝ → ℝ} {m h : ℝ} {p q : Poly3}
    (hf : Poly3Encl f m h p) (hg : Poly3Encl g m h q) :
    Poly3Encl (fun x => f x + g x) m h (poly3Add p q) := fun u hu => by
  obtain ⟨a0, a1, a2, a3, ha0, ha1, ha2, ha3, hfeq⟩ := hf u hu
  obtain ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, hgeq⟩ := hg u hu
  exact ⟨a0 + b0, a1 + b1, a2 + b2, a3 + b3,
    InIv_add ha0 hb0, InIv_add ha1 hb1, InIv_add ha2 hb2, InIv_add ha3 hb3, by dsimp only; rw [hfeq, hgeq]; ring⟩

private lemma hkAccZero_valid_v (m : ℝ) (hPN : ℕ) : HkAccValid (fun _ => 0) m hPN hkAccZero := by
  refine ⟨fun _ => 0, fun _ => 0, fun _ => by ring, ?_, fun u _ => ⟨0, 0, 0, 0, by ring, ?_⟩⟩
  · intro u _; exact ⟨0, 0, 0, 0, InIv_zero, InIv_zero, InIv_zero, InIv_zero, by ring⟩
  · simp [hkAccZero, hkCZero, hkEZero, hkCVal, pairVal]

private lemma hdAccZero_valid_v (m : ℝ) (hPN : ℕ) : HdAccValid (fun _ => 0) m hPN hdAccZero := by
  refine ⟨fun _ => 0, fun _ => 0, fun _ => by ring, ?_, fun u _ => ⟨0, 0, 0, 0, by ring, ?_⟩⟩
  · intro u _; exact ⟨0, 0, 0, 0, InIv_zero, InIv_zero, InIv_zero, InIv_zero, by ring⟩
  · simp [hdAccZero, hkCZero, hkEZero, hkCVal, pairVal]

private theorem checkLeafPanelAccRuns1IntVar_sound {N : ℕ} {e G : ℕ → ℝ}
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
    (hL : LocalPolyEnclVar fL ((mP : ℝ) / S) ((hP : ℝ) / S) Lcur)
    (hok : checkLeafPanelAccRuns1Int getKS getHeight polys cBase N mP hP Lcur runs = true) :
    ∀ x : ℝ, ((mP : ℝ) / S) - ((hP : ℝ) / S) ≤ x → x ≤ ((mP : ℝ) / S) + ((hP : ℝ) / S) →
      (∀ i < polys.length, evalHighToLow (polys.getD i ([], ivZero)).1 x ≠ 0) →
      0 < cBaseR + x + fL x + runsNegTwoPot e G runs x -
        ∑ i ∈ Finset.range polys.length, ws.getD i 0 * Real.log |evalHighToLow (polys.getD i ([], ivZero)).1 x| := by
  cases hP with
  | negSucc _ => simp [checkLeafPanelAccRuns1Int] at hok
  | ofNat hPN =>
    unfold checkLeafPanelAccRuns1Int at hok; dsimp only at hok
    cases hhok : (Nat.ble 1 hPN && Nat.ble (Nat.mul 2 hPN) S) with
    | false => rw [hhok] at hok; cases hok
    | true =>
      rw [hhok] at hok; dsimp only at hok
      simp only [Bool.and_eq_true] at hhok
      have hhPN : 0 < hPN := Nat.ble_eq.mp hhok.1
      have hhHalf : 2 * hPN ≤ S := Nat.ble_eq.mp hhok.2
      have hCastH : ((Int.ofNat hPN : Int) : ℝ) = (hPN : ℝ) := by simp
      set p0Iv : Poly3 :=
        ((Int.sub (ivAdd (ivAdd cBase (mP, mP)) (Lcur.getD 0 ivZero)).1 (sumAbsHi (Lcur.drop 4)),
          Int.add (ivAdd (ivAdd cBase (mP, mP)) (Lcur.getD 0 ivZero)).2 (sumAbsHi (Lcur.drop 4))),
         ivAdd (Int.ofNat hPN, Int.ofNat hPN) (Lcur.getD 1 ivZero), Lcur.getD 2 ivZero, Lcur.getD 3 ivZero)
      have hp0 : Poly3Encl (fun x => cBaseR + x + fL x) ((mP : ℝ) / S) ((hPN : ℝ) / S) p0Iv := by
        rw [← hCastH]; exact LocalPolyEnclVar_toPoly3 hcBase hL
      cases hrun : evalRunsLoopFact getKS getHeight mP hPN (Nat.mul hPN hPN) (Nat.mul (Nat.mul hPN hPN) hPN)
          (Nat.mul (Nat.mul hPN hPN) (Nat.mul hPN hPN)) N runs hkAccZero hdAccZero with
      | mk okR pairA =>
        rcases pairA with ⟨hkA, hdA⟩
        cases okR with
        | false => rw [hrun] at hok; cases hok
        | true =>
          rw [hrun] at hok; dsimp only at hok
          set pRuns := poly3Add p0Iv (poly3Add (hdAccToPoly3 hPN (Nat.mul hPN hPN) (Nat.mul (Nat.mul hPN hPN) hPN)
            (Nat.mul (Nat.mul hPN hPN) (Nat.mul hPN hPN)) hdA)
            (hkAccToPoly3 hPN (Nat.mul hPN hPN) (Nat.mul (Nat.mul hPN hPN) hPN)
            (Nat.mul (Nat.mul hPN hPN) (Nat.mul hPN hPN)) hkA))
          have hposMin : 0 < cubicMinLo (evalPolysLoop1Int mP (Int.ofNat hPN) polys pRuns) := by
            cases hc : cubicMinLo (evalPolysLoop1Int mP (Int.ofNat hPN) polys pRuns) with
            | negSucc _ => dsimp only [pRuns, p0Iv] at hc; rw [hc] at hok; cases hok
            | ofNat n =>
              dsimp only [pRuns, p0Iv] at hc; rw [hc] at hok; dsimp only [intLeFast] at hok
              have h1n : 1 ≤ n := Nat.ble_eq.mp hok
              change 0 < (n : Int); omega
          have hruns0 := evalRunsLoopFact_sound hD hKS hhPN hhHalf rfl rfl rfl hmPbnd runs
            (fun _ => 0) (fun _ => 0) hkAccZero hdAccZero
            (hkAccZero_valid_v _ _) (hdAccZero_valid_v _ _) (by rw [hrun])
          rw [hrun] at hruns0; dsimp only at hruns0
          obtain ⟨fHk', fHd', hsum, hHk', hHd'⟩ := hruns0
          have hP_hd := hdAccToPoly3_sound rfl rfl rfl hHd'
          have hP_hk := hkAccToPoly3_sound rfl rfl rfl hHk'
          have hP_all : Poly3Encl (fun x => cBaseR + x + fL x + runsNegTwoPot e G runs x)
              ((mP : ℝ) / S) (((Int.ofNat hPN : Int) : ℝ) / S) pRuns := by
            rw [hCastH]
            convert poly3Encl_add_v hp0 (poly3Encl_add_v hP_hd hP_hk) using 1
            funext x; have hx := hsum x; linarith
          have hpolys := evalPolysLoop1Int_sound (P := fun x => ∀ i < polys.length, evalHighToLow (polys.getD i ([], ivZero)).1 x ≠ 0)
            polys ws _ _ hlen (fun _ h => h) hws hlog hP_all.toLowerOn
          exact cubicMinLo_sound (div_pos (by rw [hCastH]; exact_mod_cast hhPN) Sr_pos) hpolys hposMin

private theorem checkLeafPanelAcc1IntVar_sound {N : ℕ} {e G : ℕ → ℝ} {getTree : Nat → TreeNode}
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
    (hL : LocalPolyEnclVar fL ((mP : ℝ) / S) ((hP : ℝ) / S) Lcur)
    (hok : checkLeafPanelAcc1Int getTree getKS getHeight polys cBase N mP hP Lcur stillNear = true) :
    ∀ x : ℝ, ((mP : ℝ) / S) - ((hP : ℝ) / S) ≤ x → x ≤ ((mP : ℝ) / S) + ((hP : ℝ) / S) →
      (∀ i < polys.length, evalHighToLow (polys.getD i ([], ivZero)).1 x ≠ 0) →
      0 < cBaseR + x + fL x + nodesNegTwoPot e G getTree stillNear x -
        ∑ i ∈ Finset.range polys.length, ws.getD i 0 * Real.log |evalHighToLow (polys.getD i ([], ivZero)).1 x| := by
  unfold checkLeafPanelAcc1Int at hok
  rw [mergeNodeRunsNat_eq] at hok
  cases hmr : mergeNodeRuns getTree stillNear with
  | mk okM runs =>
    cases okM with
    | false => rw [hmr] at hok; cases hok
    | true =>
      rw [hmr] at hok; dsimp only at hok
      intro x hx1 hx2 hnz
      have hres := checkLeafPanelAccRuns1IntVar_sound hD hKS hcBase hlen hws hmPbnd hlog hL hok x hx1 hx2 hnz
      have hmrs := mergeNodeRuns_sound e G getTree stillNear (by rw [hmr]) x
      rw [hmr] at hmrs; dsimp only at hmrs; rwa [← hmrs]

private lemma LocalPolyEncl_unpad6 {f : ℝ → ℝ} {m h : ℝ} {L : LocalPoly}
    (h9 : L.length = 9)
    (hL15 : LocalPolyEncl f m h (L ++ [ivZero, ivZero, ivZero, ivZero, ivZero, ivZero])) :
    LocalPolyEnclVar f m h L := by
  obtain ⟨_, hpt⟩ := hL15
  intro u hu
  obtain ⟨c, hc, heq⟩ := hpt u hu
  refine ⟨c, fun j hj => ?_, ?_⟩
  · have hget : (L ++ [ivZero, ivZero, ivZero, ivZero, ivZero, ivZero]).getD j ivZero = L.getD j ivZero := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]
    rw [← hget]; exact hc j (by dsimp [P_ORD]; omega)
  · rw [heq, h9]
    have h15 : P_ORD + 1 = 9 + 6 := rfl
    rw [h15, Finset.sum_range_add]
    have hz : ∑ x ∈ Finset.range 6, c (9 + x) * u ^ (9 + x) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      have hx6 := Finset.mem_range.mp hx
      have hcx := hc (9 + x) (by dsimp [P_ORD]; omega)
      have hget : (L ++ [ivZero, ivZero, ivZero, ivZero, ivZero, ivZero]).getD (9 + x) ivZero = ivZero := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : L.length ≤ 9 + x), h9,
          Nat.add_sub_cancel_left]
        interval_cases x <;> rfl
      rw [hget] at hcx
      rcases hcx with ⟨h1, h2⟩
      have h0 : c (9 + x) = 0 := by
        have hS0 : (S : ℝ) * c (9 + x) = 0 := by
          change ((0 : Int) : ℝ) ≤ _ at h1; change _ ≤ ((0 : Int) : ℝ) at h2
          simp only [Int.cast_zero] at h1 h2; linarith
        exact (mul_eq_zero.mp hS0).resolve_left Sr_pos.ne'
      rw [h0, zero_mul]
    rw [hz, add_zero]

private lemma listIvAdd_pad6_eq {L D : List Iv} (h9 : L.length = 9) (hD15 : D.length = 15) :
    listIvAdd L D = listIvAdd (L ++ [ivZero, ivZero, ivZero, ivZero, ivZero, ivZero]) D := by
  have hgo : ∀ (xs ys : List Iv), xs.length ≤ ys.length →
      listIvAdd xs ys = listIvAdd (xs ++ List.replicate (ys.length - xs.length) ivZero) ys := by
    intro xs
    induction xs with
    | nil =>
      intro ys _
      have hrep : ∀ zs : List Iv, listIvAdd (List.replicate zs.length ivZero) zs = zs := by
        intro zs; induction zs with
        | nil => rfl
        | cons z zs ih =>
          simp only [List.length_cons, List.replicate_succ, listIvAdd]
          have hz : ivAdd ivZero z = z := by
            rcases z with ⟨z1, z2⟩; exact Prod.ext (Int.zero_add z1) (Int.zero_add z2)
          rw [hz, ih]
      simpa [listIvAdd] using (hrep ys).symm
    | cons x xs ih =>
      intro ys hle
      cases ys with
      | nil => simp at hle
      | cons y ys =>
        simp only [List.length_cons] at hle ⊢
        have hsub : ys.length + 1 - (xs.length + 1) = ys.length - xs.length := by omega
        rw [hsub]; simp only [listIvAdd, List.cons_append]; rw [ih ys (by omega)]
  have h := hgo L D (by omega)
  have hsub : D.length - L.length = 6 := by omega
  rw [hsub] at h; exact h

private lemma absorbPolysMasked_pad6 {mP hP : Int} :
    ∀ (polys : List (List Int × Iv)) (mask : ℕ) (L : LocalPoly) (remRev : List (List Int × Iv)),
      L.length = 9 →
      (∀ p ∈ polys, ∀ d, tryAbsorbPoly p.1 p.2 mP hP = some d → d.length = 15) →
      let r9 := absorbPolysMasked mP hP polys mask L remRev
      let r15 := absorbPolysMasked mP hP polys mask (L ++ [ivZero, ivZero, ivZero, ivZero, ivZero, ivZero]) remRev
      r9.2 = r15.2 ∧ (r9.1 = r15.1 ∨ (r9.1 = L ∧ r15.1 = L ++ [ivZero, ivZero, ivZero, ivZero, ivZero, ivZero])) := by
  intro polys
  induction polys with
  | nil => intro _ L _ _ _; exact ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
  | cons p rest ih =>
    intro mask L remRev h9 hdel
    dsimp only [absorbPolysMasked]
    cases hm0 : Nat.beq mask 0 with
    | true => exact ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
    | false =>
      dsimp only
      have hdel' : ∀ q ∈ rest, ∀ d, tryAbsorbPoly q.1 q.2 mP hP = some d → d.length = 15 :=
        fun q hq => hdel q (List.mem_cons_of_mem p hq)
      cases hbit : Nat.beq (Nat.mod mask 2) 1 with
      | false => exact ih (Nat.div mask 2) L (p :: remRev) h9 hdel'
      | true =>
        dsimp only
        cases htry : tryAbsorbPoly p.1 p.2 mP hP with
        | none => exact ih (Nat.div mask 2) L (p :: remRev) h9 hdel'
        | some d =>
          dsimp only
          have hd15 : d.length = 15 := hdel p (List.mem_cons_self ..) d htry
          rw [listIvAdd_pad6_eq h9 hd15]
          exact ⟨rfl, Or.inl rfl⟩

private theorem absorbPolysMaskedVar_sound {mP hP : Int}
    (polys : List (List Int × Iv)) (mask : ℕ) (ws : List ℝ)
    (fL : ℝ → ℝ) (L : LocalPoly)
    (hlen : polys.length = ws.length)
    (hws : ∀ i < polys.length, 0 ≤ ws.getD i 0 ∧ InIv (ws.getD i 0) (polys.getD i ([], ivZero)).2)
    (hlog : ∀ i < polys.length, (polyShift (polys.getD i ([], ivZero)).1 mP hP).foldl (fun a x => a + (ivAbsHi x).natAbs) 0 + 1 < S * 2 ^ 128)
    (hLlen : L.length = 9 ∨ L.length = 15)
    (hL : LocalPolyEnclVar fL ((mP : ℝ) / S) ((hP : ℝ) / S) L) :
    let res := absorbPolysMasked mP hP polys mask L []
    ∃ (fL' : ℝ → ℝ) (remWs : List ℝ),
      res.2.length = remWs.length ∧
      (∀ i < res.2.length, 0 ≤ remWs.getD i 0 ∧ InIv (remWs.getD i 0) (res.2.getD i ([], ivZero)).2) ∧
      (∀ p ∈ res.2, p ∈ polys) ∧
      (res.1.length = 9 ∨ res.1.length = 15) ∧
      LocalPolyEnclVar fL' ((mP : ℝ) / S) ((hP : ℝ) / S) res.1 ∧
      ∀ x : ℝ, fL' x - ∑ i ∈ Finset.range res.2.length, remWs.getD i 0 * Real.log |evalHighToLow (res.2.getD i ([], ivZero)).1 x| =
        fL x - ∑ i ∈ Finset.range polys.length, ws.getD i 0 * Real.log |evalHighToLow (polys.getD i ([], ivZero)).1 x| := by
  rcases hLlen with h9 | h15
  · have hdelLen : ∀ p ∈ polys, ∀ d, tryAbsorbPoly p.1 p.2 mP hP = some d → d.length = 15 := by
      intro p hp d hd
      obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hp
      have hget : polys.getD k ([], ivZero) = p := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some, hkeq]
      rw [← hget] at hd
      exact (tryAbsorbPoly_sound (hws k hk).2 (hlog k hk) hd).1
    obtain ⟨hr2, hr1⟩ := absorbPolysMasked_pad6 polys mask L [] h9 hdelLen
    obtain ⟨fL', remWs, hRLen, hRWs, hRMem, hRL15, hREq⟩ :=
      absorbPolysMasked_sound polys mask ws fL (L ++ [ivZero, ivZero, ivZero, ivZero, ivZero, ivZero]) [] []
        hlen rfl hws hlog (fun _ h => absurd h (Nat.not_lt_zero _)) (LocalPolyEnclVar_pad6 h9 hL)
    dsimp only at hr2 hr1 ⊢
    rw [hr2]
    rcases hr1 with hEq | ⟨hL9, hL15⟩
    · rw [hEq]
      exact ⟨fL', remWs, hRLen, hRWs, fun p hp => by simpa using hRMem p hp, Or.inr hRL15.1, hRL15.toVar,
        fun x => by simpa using hREq x⟩
    · rw [hL9]; rw [hL15] at hRL15
      exact ⟨fL', remWs, hRLen, hRWs, fun p hp => by simpa using hRMem p hp, Or.inl h9,
        LocalPolyEncl_unpad6 h9 hRL15, fun x => by simpa using hREq x⟩
  · obtain ⟨fL', remWs, hRLen, hRWs, hRMem, hRL, hREq⟩ :=
      absorbPolysMasked_sound polys mask ws fL L [] [] hlen rfl hws hlog
        (fun _ h => absurd h (Nat.not_lt_zero _)) (hL.toLocalPolyEncl h15)
    exact ⟨fL', remWs, hRLen, hRWs, fun p hp => by simpa using hRMem p hp, Or.inr hRL.1, hRL.toVar,
      fun x => by simpa using hREq x⟩

private theorem verifyPanelTreeFastVar_sound {N : ℕ} {e G : ℕ → ℝ} {getTree : Nat → TreeNode}
    {getKnot : Nat → Int} {getHeight getSlope : Nat → Iv} {getKS : Nat → Int × Iv}
    (hD : DataValid N e G getKnot getHeight getSlope) (hT : TreeValid N e G getTree)
    (hKS : ∀ i ≤ N, (getKS i).1 = getKnot i ∧ (getKS i).2 = getSlope i)
    {polys : List (List Int × Iv)} {ws : List ℝ} {cBaseR : ℝ} {cBase : Iv}
    (hcBase : InIv cBaseR cBase)
    (hlen : polys.length = ws.length)
    (hws : ∀ i < polys.length, 0 ≤ ws.getD i 0 ∧ InIv (ws.getD i 0) (polys.getD i ([], ivZero)).2)
    (hlogAll : ∀ m h : Int, m.natAbs ≤ 8 * S → 0 < h → h ≤ 4 * SI →
      ∀ i < polys.length, (polyShift (polys.getD i ([], ivZero)).1 m h).foldl (fun a x => a + (ivAbsHi x).natAbs) 0 + 1 < S * 2 ^ 128) :
    ∀ (fuel : ℕ) (mP hP : Int) (fL : ℝ → ℝ) (L : LocalPoly) (active : List Nat) (cmds : List Nat),
      0 < hP → 0 ≤ mP - hP → mP + hP ≤ 8 * SI →
      (L.length = 9 ∨ L.length = 15) →
      LocalPolyEnclVar fL ((mP : ℝ) / S) ((hP : ℝ) / S) L →
      (verifyPanelTreeFast getTree getKS getHeight polys cBase N fuel mP hP L active cmds).1 = true →
      ∀ x : ℝ, ((mP : ℝ) / S) - ((hP : ℝ) / S) ≤ x → x ≤ ((mP : ℝ) / S) + ((hP : ℝ) / S) →
        (∀ i < polys.length, evalHighToLow (polys.getD i ([], ivZero)).1 x ≠ 0) →
        0 < cBaseR + x + fL x + nodesNegTwoPot e G getTree active x -
          ∑ i ∈ Finset.range polys.length, ws.getD i 0 * Real.log |evalHighToLow (polys.getD i ([], ivZero)).1 x| := by
  intro fuel
  induction fuel generalizing polys ws with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ h; simp [verifyPanelTreeFast] at h
  | succ fuel ih =>
    intro mP hP fL L active cmds hhP hmLo hmHi hLlen hL hok x hxLo hxHi hQne
    cases cmds with
    | nil => simp [verifyPanelTreeFast] at hok
    | cons cmd rest =>
      have hmPbnd : mP.natAbs ≤ 8 * S := by
        have hSI : SI = (S : Int) := rfl
        have hmHi' : mP + hP ≤ 8 * (S : Int) := by rwa [← hSI]
        have hnat : (mP.natAbs : Int) = mP := Int.natAbs_of_nonneg (by omega)
        have hZ : (mP.natAbs : Int) ≤ ((8 * S : Nat) : Int) := by rw [hnat]; push_cast; omega
        exact Int.ofNat_le.mp hZ
      have hhLe4 : hP ≤ 4 * SI := by omega
      cases hcmd0 : Nat.beq cmd 0 with
      | true =>
        unfold verifyPanelTreeFast at hok; dsimp only at hok; rw [hcmd0] at hok; dsimp only at hok
        exact checkLeafPanelAcc1IntVar_sound hD hKS hcBase hlen hws hmPbnd (hlogAll mP hP hmPbnd hhP hhLe4) hL hok x hxLo hxHi hQne
      | false =>
        set isSplit := Nat.mod cmd 2
        set q1 := Nat.div cmd 2
        set farMode := Nat.mod q1 8
        set mask := Nat.div q1 8
        cases hleg : (Nat.beq farMode 1 && Nat.beq L.length 15) with
        | true =>
          have hL15 : L.length = 15 := Nat.eq_of_beq_eq_true ((Bool.and_eq_true _ _).mp hleg).2
          have hL_full : LocalPolyEncl fL ((mP : ℝ) / S) ((hP : ℝ) / S) L := hL.toLocalPolyEncl hL15
          set step := absorbFarLoopMinSegs getTree mP hP 1 128 active L []
          obtain ⟨fL', hL', hPotEq⟩ := absorbFarLoopMinSegs_sound hD hT hhP hmPbnd 1 128 active fL L [] hL_full
          have hPotEq' : fL' x + nodesNegTwoPot e G getTree step.2 x = fL x + nodesNegTwoPot e G getTree active x := by
            simpa [step] using hPotEq x
          set pstep := match Nat.beq mask 0 with | true => (step.1, polys) | false => absorbPolysMasked mP hP polys mask step.1 []
          have hpstep : ∃ (fL'' : ℝ → ℝ) (remWs : List ℝ),
              pstep.2.length = remWs.length ∧
              (∀ i < pstep.2.length, 0 ≤ remWs.getD i 0 ∧ InIv (remWs.getD i 0) (pstep.2.getD i ([], ivZero)).2) ∧
              (∀ p ∈ pstep.2, p ∈ polys) ∧
              LocalPolyEncl fL'' ((mP : ℝ) / S) ((hP : ℝ) / S) pstep.1 ∧
              fL'' x - ∑ i ∈ Finset.range pstep.2.length, remWs.getD i 0 * Real.log |evalHighToLow (pstep.2.getD i ([], ivZero)).1 x| =
                fL' x - ∑ i ∈ Finset.range polys.length, ws.getD i 0 * Real.log |evalHighToLow (polys.getD i ([], ivZero)).1 x| := by
            dsimp only [pstep]
            cases hmz : Nat.beq mask 0 with
            | true => exact ⟨fL', ws, hlen, hws, fun _ hp => hp, hL', rfl⟩
            | false =>
              obtain ⟨fL'', remWs, hRLen, hRWs, hRMem, hRL, hREq⟩ :=
                absorbPolysMasked_sound polys mask ws fL' step.1 [] [] hlen rfl hws (hlogAll mP hP hmPbnd hhP hhLe4)
                  (fun _ h => absurd h (Nat.not_lt_zero _)) hL'
              exact ⟨fL'', remWs, hRLen, hRWs, fun p hp => by simpa using hRMem p hp, hRL, by simpa using hREq x⟩
          obtain ⟨fL'', remWs, hRLen, hRWs, hRMem', hRL, hREq'⟩ := hpstep
          have hgoalEq : cBaseR + x + fL x + nodesNegTwoPot e G getTree active x -
                ∑ i ∈ Finset.range polys.length, ws.getD i 0 * Real.log |evalHighToLow (polys.getD i ([], ivZero)).1 x| =
              cBaseR + x + fL'' x + nodesNegTwoPot e G getTree step.2 x -
                ∑ i ∈ Finset.range pstep.2.length, remWs.getD i 0 * Real.log |evalHighToLow (pstep.2.getD i ([], ivZero)).1 x| := by
            linarith [hPotEq', hREq']
          rw [hgoalEq]
          have hidxMap : ∀ i < pstep.2.length, ∃ k < polys.length, polys.getD k ([], ivZero) = pstep.2.getD i ([], ivZero) := fun i hi => by
            have hmem : pstep.2[i]'hi ∈ polys := hRMem' _ (List.getElem_mem hi)
            obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hmem
            refine ⟨k, hk, ?_⟩
            simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hi, Option.getD_some, hkeq]
          have hlogRem : ∀ m h : Int, m.natAbs ≤ 8 * S → 0 < h → h ≤ 4 * SI →
              ∀ i < pstep.2.length, (polyShift (pstep.2.getD i ([], ivZero)).1 m h).foldl (fun a x => a + (ivAbsHi x).natAbs) 0 + 1 < S * 2 ^ 128 := by
            intro m h hm hh1 hh2 i hi; obtain ⟨k, hk, hkeq⟩ := hidxMap i hi; rw [← hkeq]; exact hlogAll m h hm hh1 hh2 k hk
          have hQneRem : ∀ i < pstep.2.length, evalHighToLow (pstep.2.getD i ([], ivZero)).1 x ≠ 0 := fun i hi => by
            obtain ⟨k, hk, hkeq⟩ := hidxMap i hi; rw [← hkeq]; exact hQne k hk
          have hok' : (match Nat.beq isSplit 1 with
              | true =>
                if hP % 2 != 0 then (false, []) else
                let hHalf := hP / 2
                match verifyPanelTreeFast getTree getKS getHeight pstep.2 cBase N fuel
                    (Int.sub mP hHalf) hHalf (l2lShiftHalfFast pstep.1 (-1)) step.2 rest with
                | (false, _) => (false, [])
                | (true, rest2) => verifyPanelTreeFast getTree getKS getHeight pstep.2 cBase N fuel
                    (Int.add mP hHalf) hHalf (l2lShiftHalfFast pstep.1 1) step.2 rest2
              | false => (checkLeafPanelAcc1Int getTree getKS getHeight pstep.2 cBase N mP hP pstep.1 step.2, rest)).1 = true := by
            unfold verifyPanelTreeFast at hok; dsimp only at hok; rw [hcmd0] at hok; dsimp only at hok
            have hleg' : (Nat.beq (Nat.mod (Nat.div cmd 2) 8) 1 && Nat.beq L.length 15) = true := hleg
            rw [hleg'] at hok; dsimp only at hok; rw [absorbPolysMaskedFast_eq, l2lShiftHalfBothFast_eq] at hok; exact hok
          cases hsp : Nat.beq isSplit 1 with
          | false =>
            rw [hsp] at hok'; dsimp only at hok'
            exact checkLeafPanelAcc1IntVar_sound hD hKS hcBase hRLen hRWs hmPbnd (hlogRem mP hP hmPbnd hhP hhLe4) hRL.toVar hok' x hxLo hxHi hQneRem
          | true =>
            rw [hsp] at hok'; dsimp only at hok'
            by_cases hodd : (hP % 2 != 0) = true
            · rw [hodd] at hok'; simp at hok'
            rw [Bool.eq_false_iff.mpr hodd] at hok'; simp only [Bool.false_eq_true, ↓reduceIte] at hok'
            have heven : hP % 2 = 0 := by by_contra hc; apply hodd; simp [hc]
            have h2half : 2 * (hP / 2) = hP := by omega
            have hhalfPos : 0 < hP / 2 := by omega
            have hhalfR : ((hP / 2 : Int) : ℝ) / S = ((hP : ℝ) / S) / 2 := by
              have : (2 : ℝ) * ((hP / 2 : Int) : ℝ) = (hP : ℝ) := by exact_mod_cast h2half
              rw [← this]; ring
            cases hrL : verifyPanelTreeFast getTree getKS getHeight pstep.2 cBase N fuel
                (Int.sub mP (hP / 2)) (hP / 2) (l2lShiftHalfFast pstep.1 (-1)) step.2 rest with
            | mk okL rest2 =>
              cases okL with
              | false => rw [hrL] at hok'; simp at hok'
              | true =>
                rw [hrL] at hok'; dsimp only at hok'
                have hrL1 : (verifyPanelTreeFast getTree getKS getHeight pstep.2 cBase N fuel
                    (Int.sub mP (hP / 2)) (hP / 2) (l2lShiftHalfFast pstep.1 (-1)) step.2 rest).1 = true := by rw [hrL]
                rcases le_total x ((mP : ℝ) / S) with hxL | hxR
                · have hLL := l2lShiftHalfFast_sound (sign := -1) (Or.inr rfl) hRL
                  have hmL : ((Int.sub mP (hP / 2) : Int) : ℝ) / S = (mP : ℝ) / S + ((-1 : Int) : ℝ) * (((hP : ℝ) / S) / 2) := by
                    change ((mP - hP / 2 : Int) : ℝ) / S = _; push_cast; rw [sub_div, hhalfR]; ring
                  have hLL' : LocalPolyEncl fL'' (((Int.sub mP (hP / 2) : Int) : ℝ) / S) (((hP / 2 : Int) : ℝ) / S) (l2lShiftHalfFast pstep.1 (-1)) := by
                    rw [hmL, hhalfR]; exact hLL
                  exact ih hRLen hRWs hlogRem (Int.sub mP (hP / 2)) (hP / 2) fL'' (l2lShiftHalfFast pstep.1 (-1)) step.2 rest
                    hhalfPos (by change 0 ≤ mP - hP / 2 - hP / 2; omega) (by change mP - hP / 2 + hP / 2 ≤ 8 * SI; omega)
                    (Or.inr hLL'.1) hLL'.toVar hrL1 x (by rw [hmL, hhalfR]; push_cast; linarith) (by rw [hmL, hhalfR]; push_cast; linarith) hQneRem
                · have hLR := l2lShiftHalfFast_sound (sign := 1) (Or.inl rfl) hRL
                  have hmR : ((Int.add mP (hP / 2) : Int) : ℝ) / S = (mP : ℝ) / S + ((1 : Int) : ℝ) * (((hP : ℝ) / S) / 2) := by
                    change ((mP + hP / 2 : Int) : ℝ) / S = _; push_cast; rw [add_div, hhalfR]; ring
                  have hLR' : LocalPolyEncl fL'' (((Int.add mP (hP / 2) : Int) : ℝ) / S) (((hP / 2 : Int) : ℝ) / S) (l2lShiftHalfFast pstep.1 1) := by
                    rw [hmR, hhalfR]; exact hLR
                  exact ih hRLen hRWs hlogRem (Int.add mP (hP / 2)) (hP / 2) fL'' (l2lShiftHalfFast pstep.1 1) step.2 rest2
                    hhalfPos (by change 0 ≤ mP + hP / 2 - hP / 2; omega) (by change mP + hP / 2 + hP / 2 ≤ 8 * SI; omega)
                    (Or.inr hLR'.1) hLR'.toVar hok' x (by rw [hmR, hhalfR]; push_cast; linarith) (by rw [hmR, hhalfR]; push_cast; linarith) hQneRem
        | false =>
          set step := match Nat.beq farMode 0 with
            | true => (L, active)
            | false => absorbFarLoop1Int getTree mP hP (farModeToMinSegs farMode) 128 active L []
          have hstep : ∃ fL' : ℝ → ℝ,
              (step.1.length = 9 ∨ step.1.length = 15) ∧
              LocalPolyEnclVar fL' ((mP : ℝ) / S) ((hP : ℝ) / S) step.1 ∧
              fL' x + nodesNegTwoPot e G getTree step.2 x = fL x + nodesNegTwoPot e G getTree active x := by
            dsimp only [step]
            cases hfm : Nat.beq farMode 0 with
            | true => exact ⟨fL, hLlen, hL, rfl⟩
            | false =>
              obtain ⟨fL', hLen', hL', hPotEq⟩ := absorbFarLoop1Int_sound hD hT hhP hmPbnd (farModeToMinSegs farMode) 128 active fL L [] hLlen hL
              exact ⟨fL', hLen', hL', by simpa using hPotEq x⟩
          obtain ⟨fL', hLen1, hL', hPotEq'⟩ := hstep
          set pstep := match Nat.beq mask 0 with | true => (step.1, polys) | false => absorbPolysMasked1Int mP hP polys mask step.1 []
          have hpstep : ∃ (fL'' : ℝ → ℝ) (remWs : List ℝ),
              pstep.2.length = remWs.length ∧
              (∀ i < pstep.2.length, 0 ≤ remWs.getD i 0 ∧ InIv (remWs.getD i 0) (pstep.2.getD i ([], ivZero)).2) ∧
              (∀ p ∈ pstep.2, p ∈ polys) ∧
              (pstep.1.length = 9 ∨ pstep.1.length = 15) ∧
              LocalPolyEnclVar fL'' ((mP : ℝ) / S) ((hP : ℝ) / S) pstep.1 ∧
              fL'' x - ∑ i ∈ Finset.range pstep.2.length, remWs.getD i 0 * Real.log |evalHighToLow (pstep.2.getD i ([], ivZero)).1 x| =
                fL' x - ∑ i ∈ Finset.range polys.length, ws.getD i 0 * Real.log |evalHighToLow (polys.getD i ([], ivZero)).1 x| := by
            dsimp only [pstep]
            cases hmz : Nat.beq mask 0 with
            | true => exact ⟨fL', ws, hlen, hws, fun _ hp => hp, hLen1, hL', rfl⟩
            | false =>
              obtain ⟨fL'', remWs, hRLen, hRWs, hRMem, hLen2, hRL, hREq⟩ :=
                absorbPolysMasked1IntVar_sound polys mask ws fL' step.1 hlen hws (hlogAll mP hP hmPbnd hhP hhLe4) hLen1 hL'
              exact ⟨fL'', remWs, hRLen, hRWs, hRMem, hLen2, hRL, hREq x⟩
          obtain ⟨fL'', remWs, hRLen, hRWs, hRMem', hRLlen, hRL, hREq'⟩ := hpstep
          have hgoalEq : cBaseR + x + fL x + nodesNegTwoPot e G getTree active x -
                ∑ i ∈ Finset.range polys.length, ws.getD i 0 * Real.log |evalHighToLow (polys.getD i ([], ivZero)).1 x| =
              cBaseR + x + fL'' x + nodesNegTwoPot e G getTree step.2 x -
                ∑ i ∈ Finset.range pstep.2.length, remWs.getD i 0 * Real.log |evalHighToLow (pstep.2.getD i ([], ivZero)).1 x| := by
            linarith [hPotEq', hREq']
          rw [hgoalEq]
          have hidxMap : ∀ i < pstep.2.length, ∃ k < polys.length, polys.getD k ([], ivZero) = pstep.2.getD i ([], ivZero) := fun i hi => by
            have hmem : pstep.2[i]'hi ∈ polys := hRMem' _ (List.getElem_mem hi)
            obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hmem
            refine ⟨k, hk, ?_⟩
            simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hi, Option.getD_some, hkeq]
          have hlogRem : ∀ m h : Int, m.natAbs ≤ 8 * S → 0 < h → h ≤ 4 * SI →
              ∀ i < pstep.2.length, (polyShift (pstep.2.getD i ([], ivZero)).1 m h).foldl (fun a x => a + (ivAbsHi x).natAbs) 0 + 1 < S * 2 ^ 128 := by
            intro m h hm hh1 hh2 i hi; obtain ⟨k, hk, hkeq⟩ := hidxMap i hi; rw [← hkeq]; exact hlogAll m h hm hh1 hh2 k hk
          have hQneRem : ∀ i < pstep.2.length, evalHighToLow (pstep.2.getD i ([], ivZero)).1 x ≠ 0 := fun i hi => by
            obtain ⟨k, hk, hkeq⟩ := hidxMap i hi; rw [← hkeq]; exact hQne k hk
          have hok' : (match Nat.beq isSplit 1 with
              | true =>
                if hP % 2 != 0 then (false, []) else
                let hHalf := hP / 2
                let Ls := shrinkLocalTo9 pstep.1
                match rest with
                | 0 :: 0 :: restTail =>
                  match mergeNodeRunsNat getTree step.2 with
                  | (false, _) => (false, [])
                  | (true, runs) =>
                    let lr := l2lDeg3Both9 Ls
                    match checkLeafPanelAccRuns1Int getKS getHeight pstep.2 cBase N (Int.sub mP hHalf) hHalf lr.1 runs with
                    | false => (false, [])
                    | true =>
                      (checkLeafPanelAccRuns1Int getKS getHeight pstep.2 cBase N (Int.add mP hHalf) hHalf lr.2 runs, restTail)
                | _ =>
                  let lr := l2lDeg8Both9 Ls
                  match verifyPanelTreeFast getTree getKS getHeight pstep.2 cBase N fuel
                      (Int.sub mP hHalf) hHalf lr.1 step.2 rest with
                  | (false, _) => (false, [])
                  | (true, rest2) =>
                    verifyPanelTreeFast getTree getKS getHeight pstep.2 cBase N fuel
                      (Int.add mP hHalf) hHalf lr.2 step.2 rest2
              | false => (checkLeafPanelAcc1Int getTree getKS getHeight pstep.2 cBase N mP hP pstep.1 step.2, rest)).1 = true := by
            unfold verifyPanelTreeFast at hok; dsimp only at hok; rw [hcmd0] at hok; dsimp only at hok
            have hleg' : (Nat.beq (Nat.mod (Nat.div cmd 2) 8) 1 && Nat.beq L.length 15) = false := hleg
            rw [hleg'] at hok; dsimp only at hok; exact hok
          cases hsp : Nat.beq isSplit 1 with
          | false =>
            rw [hsp] at hok'; dsimp only at hok'
            exact checkLeafPanelAcc1IntVar_sound hD hKS hcBase hRLen hRWs hmPbnd (hlogRem mP hP hmPbnd hhP hhLe4) hRL hok' x hxLo hxHi hQneRem
          | true =>
            rw [hsp] at hok'; dsimp only at hok'
            by_cases hodd : (hP % 2 != 0) = true
            · rw [hodd] at hok'; simp at hok'
            rw [Bool.eq_false_iff.mpr hodd] at hok'; simp only [Bool.false_eq_true, ↓reduceIte] at hok'
            have heven : hP % 2 = 0 := by by_contra hc; apply hodd; simp [hc]
            have h2half : 2 * (hP / 2) = hP := by omega
            have hhalfPos : 0 < hP / 2 := by omega
            have hhalfLe4 : hP / 2 ≤ 4 * SI := by omega
            have hhalfR : ((hP / 2 : Int) : ℝ) / S = ((hP : ℝ) / S) / 2 := by
              have : (2 : ℝ) * ((hP / 2 : Int) : ℝ) = (hP : ℝ) := by exact_mod_cast h2half
              rw [← this]; ring
            obtain ⟨hLsLen0, hLs⟩ := shrinkLocalTo9_sound hRL
            have hLsLen : (shrinkLocalTo9 pstep.1).length = 9 ∨ (shrinkLocalTo9 pstep.1).length = 15 := hLsLen0 hRLlen
            have hmL_eq : ((Int.sub mP (hP / 2) : Int) : ℝ) / S = (mP : ℝ) / S + (-1 : ℝ) * (((hP : ℝ) / S) / 2) := by
              change ((mP - hP / 2 : Int) : ℝ) / S = _; push_cast; rw [sub_div, hhalfR]; ring
            have hmR_eq : ((Int.add mP (hP / 2) : Int) : ℝ) / S = (mP : ℝ) / S + (1 : ℝ) * (((hP : ℝ) / S) / 2) := by
              change ((mP + hP / 2 : Int) : ℝ) / S = _; push_cast; rw [add_div, hhalfR]; ring
            by_cases h00 : ∃ rt, rest = 0 :: 0 :: rt
            · obtain ⟨rt, rfl⟩ := h00
              rw [mergeNodeRunsNat_eq] at hok'
              cases hmr : mergeNodeRuns getTree step.2 with
              | mk okM runs =>
                cases okM with
                | false => rw [hmr] at hok'; simp at hok'
                | true =>
                  rw [hmr] at hok'; dsimp only at hok'
                  cases hchkL : checkLeafPanelAccRuns1Int getKS getHeight pstep.2 cBase N
                      (Int.sub mP (hP / 2)) (hP / 2) (l2lDeg3Both9 (shrinkLocalTo9 pstep.1)).1 runs with
                  | false => rw [hchkL] at hok'; simp at hok'
                  | true =>
                    rw [hchkL] at hok'; dsimp only at hok'
                    obtain ⟨hLL, hLR⟩ := l2lDeg3Both9_sound hLsLen hLs
                    have hmrs := mergeNodeRuns_sound e G getTree step.2 (by rw [hmr]) x
                    rw [hmr] at hmrs; dsimp only at hmrs
                    rw [← hmrs]
                    rcases le_total x ((mP : ℝ) / S) with hxL | hxR
                    · have hmLbnd : (Int.sub mP (hP / 2)).natAbs ≤ 8 * S := by
                        have hSI : SI = (S : Int) := rfl
                        have hnat : ((Int.sub mP (hP / 2)).natAbs : Int) = mP - hP / 2 := Int.natAbs_of_nonneg (by change 0 ≤ mP - hP / 2; omega)
                        have hZ : ((Int.sub mP (hP / 2)).natAbs : Int) ≤ ((8 * S : Nat) : Int) := by
                          rw [hnat]; push_cast; rw [← hSI]; omega
                        exact Int.ofNat_le.mp hZ
                      have hLL' : LocalPolyEnclVar fL'' (((Int.sub mP (hP / 2) : Int) : ℝ) / S) (((hP / 2 : Int) : ℝ) / S)
                          (l2lDeg3Both9 (shrinkLocalTo9 pstep.1)).1 := by rw [hmL_eq, hhalfR]; exact hLL
                      exact checkLeafPanelAccRuns1IntVar_sound hD hKS hcBase hRLen hRWs hmLbnd
                        (hlogRem (Int.sub mP (hP / 2)) (hP / 2) hmLbnd hhalfPos hhalfLe4) hLL' hchkL x
                        (by rw [hmL_eq, hhalfR]; linarith) (by rw [hmL_eq, hhalfR]; linarith) hQneRem
                    · have hmRbnd : (Int.add mP (hP / 2)).natAbs ≤ 8 * S := by
                        have hSI : SI = (S : Int) := rfl
                        have hnat : ((Int.add mP (hP / 2)).natAbs : Int) = mP + hP / 2 := Int.natAbs_of_nonneg (by change 0 ≤ mP + hP / 2; omega)
                        have hZ : ((Int.add mP (hP / 2)).natAbs : Int) ≤ ((8 * S : Nat) : Int) := by
                          rw [hnat]; push_cast; rw [← hSI]; omega
                        exact Int.ofNat_le.mp hZ
                      have hLR' : LocalPolyEnclVar fL'' (((Int.add mP (hP / 2) : Int) : ℝ) / S) (((hP / 2 : Int) : ℝ) / S)
                          (l2lDeg3Both9 (shrinkLocalTo9 pstep.1)).2 := by rw [hmR_eq, hhalfR]; exact hLR
                      exact checkLeafPanelAccRuns1IntVar_sound hD hKS hcBase hRLen hRWs hmRbnd
                        (hlogRem (Int.add mP (hP / 2)) (hP / 2) hmRbnd hhalfPos hhalfLe4) hLR' hok' x
                        (by rw [hmR_eq, hhalfR]; linarith) (by rw [hmR_eq, hhalfR]; linarith) hQneRem
            · have hok_nz : (match verifyPanelTreeFast getTree getKS getHeight pstep.2 cBase N fuel
                  (Int.sub mP (hP / 2)) (hP / 2) (l2lDeg8Both9 (shrinkLocalTo9 pstep.1)).1 step.2 rest with
                  | (false, _) => (false, [])
                  | (true, rest2) =>
                    verifyPanelTreeFast getTree getKS getHeight pstep.2 cBase N fuel
                      (Int.add mP (hP / 2)) (hP / 2) (l2lDeg8Both9 (shrinkLocalTo9 pstep.1)).2 step.2 rest2).1 = true := by
                cases rest with
                | nil => exact hok'
                | cons c1 rt1 =>
                  cases c1 with
                  | succ _ => exact hok'
                  | zero =>
                    cases rt1 with
                    | nil => exact hok'
                    | cons c2 rt2 =>
                      cases c2 with
                      | succ _ => exact hok'
                      | zero => exact absurd ⟨rt2, rfl⟩ h00
              obtain ⟨hLenL, hLenR, hLL, hLR⟩ := l2lDeg8Both9_sound hLsLen hLs
              cases hrL : verifyPanelTreeFast getTree getKS getHeight pstep.2 cBase N fuel
                  (Int.sub mP (hP / 2)) (hP / 2) (l2lDeg8Both9 (shrinkLocalTo9 pstep.1)).1 step.2 rest with
              | mk okL rest2 =>
                cases okL with
                | false => rw [hrL] at hok_nz; simp at hok_nz
                | true =>
                  rw [hrL] at hok_nz; dsimp only at hok_nz
                  have hrL1 : (verifyPanelTreeFast getTree getKS getHeight pstep.2 cBase N fuel
                      (Int.sub mP (hP / 2)) (hP / 2) (l2lDeg8Both9 (shrinkLocalTo9 pstep.1)).1 step.2 rest).1 = true := by rw [hrL]
                  rcases le_total x ((mP : ℝ) / S) with hxL | hxR
                  · have hLL' : LocalPolyEnclVar fL'' (((Int.sub mP (hP / 2) : Int) : ℝ) / S) (((hP / 2 : Int) : ℝ) / S)
                        (l2lDeg8Both9 (shrinkLocalTo9 pstep.1)).1 := by rw [hmL_eq, hhalfR]; exact hLL
                    exact ih hRLen hRWs hlogRem (Int.sub mP (hP / 2)) (hP / 2) fL''
                      (l2lDeg8Both9 (shrinkLocalTo9 pstep.1)).1 step.2 rest
                      hhalfPos (by change 0 ≤ mP - hP / 2 - hP / 2; omega) (by change mP - hP / 2 + hP / 2 ≤ 8 * SI; omega)
                      hLenL hLL' hrL1 x (by rw [hmL_eq, hhalfR]; linarith) (by rw [hmL_eq, hhalfR]; linarith) hQneRem
                  · have hLR' : LocalPolyEnclVar fL'' (((Int.add mP (hP / 2) : Int) : ℝ) / S) (((hP / 2 : Int) : ℝ) / S)
                        (l2lDeg8Both9 (shrinkLocalTo9 pstep.1)).2 := by rw [hmR_eq, hhalfR]; exact hLR
                    exact ih hRLen hRWs hlogRem (Int.add mP (hP / 2)) (hP / 2) fL''
                      (l2lDeg8Both9 (shrinkLocalTo9 pstep.1)).2 step.2 rest2
                      hhalfPos (by change 0 ≤ mP + hP / 2 - hP / 2; omega) (by change mP + hP / 2 + hP / 2 ≤ 8 * SI; omega)
                      hLenR hLR' hok_nz x (by rw [hmR_eq, hhalfR]; linarith) (by rw [hmR_eq, hhalfR]; linarith) hQneRem

theorem verifyPanelTreeFast_sound {N : ℕ} {e G : ℕ → ℝ} {getTree : Nat → TreeNode}
    {getKnot : Nat → Int} {getHeight getSlope : Nat → Iv} {getKS : Nat → Int × Iv}
    (hD : DataValid N e G getKnot getHeight getSlope) (hT : TreeValid N e G getTree)
    (hKS : ∀ i ≤ N, (getKS i).1 = getKnot i ∧ (getKS i).2 = getSlope i)
    {polys : List (List Int × Iv)} {ws : List ℝ} {cBaseR : ℝ} {cBase : Iv}
    (hcBase : InIv cBaseR cBase)
    (hlen : polys.length = ws.length)
    (hws : ∀ i < polys.length, 0 ≤ ws.getD i 0 ∧ InIv (ws.getD i 0) (polys.getD i ([], ivZero)).2)
    (hlogAll : ∀ m h : Int, m.natAbs ≤ 8 * S → 0 < h → h ≤ 4 * SI →
      ∀ i < polys.length, (polyShift (polys.getD i ([], ivZero)).1 m h).foldl (fun a x => a + (ivAbsHi x).natAbs) 0 + 1 < S * 2 ^ 128) :
    ∀ (fuel : ℕ) (mP hP : Int) (fL : ℝ → ℝ) (L : LocalPoly) (active : List Nat) (cmds : List Nat),
      0 < hP → 0 ≤ mP - hP → mP + hP ≤ 8 * SI →
      LocalPolyEncl fL ((mP : ℝ) / S) ((hP : ℝ) / S) L →
      (verifyPanelTreeFast getTree getKS getHeight polys cBase N fuel mP hP L active cmds).1 = true →
      ∀ x : ℝ, ((mP : ℝ) / S) - ((hP : ℝ) / S) ≤ x → x ≤ ((mP : ℝ) / S) + ((hP : ℝ) / S) →
        (∀ i < polys.length, evalHighToLow (polys.getD i ([], ivZero)).1 x ≠ 0) →
        0 < cBaseR + x + fL x + nodesNegTwoPot e G getTree active x -
          ∑ i ∈ Finset.range polys.length, ws.getD i 0 * Real.log |evalHighToLow (polys.getD i ([], ivZero)).1 x| :=
  fun fuel mP hP fL L active cmds hhP hmLo hmHi hL hok =>
    verifyPanelTreeFastVar_sound hD hT hKS hcBase hlen hws hlogAll fuel mP hP fL L active cmds
      hhP hmLo hmHi (Or.inr hL.1) hL.toVar hok

end Trace86.Fmm

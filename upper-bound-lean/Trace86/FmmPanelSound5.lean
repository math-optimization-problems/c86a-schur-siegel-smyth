module

public import Trace86.FmmPanelSound4


@[expose] public section

open MeasureTheory Set Real AuxCore

namespace Trace86.Fmm

theorem addM2LToLocalC0_spec {bM : List Iv} {fb : ℕ → ℝ} (hfb : ∀ k ≤ P_ORD, InIv (fb k) (bM.getD k ivZero)) :
    ∀ (n k : ℕ) (sgn : Int) (base : ℝ) (acc : Iv),
      1 ≤ k → k + n ≤ P_ORD + 1 →
      (sgn = 1 ∧ k % 2 = 1 ∨ sgn = -1 ∧ k % 2 = 0) → InIv base acc →
      InIv (base + ∑ j ∈ Finset.range n, (-1 : ℝ) ^ (k + j - 1) / ((k + j : ℕ) : ℝ) * fb (k + j))
        (addM2LToLocalC0 bM n k sgn acc) := by
  intro n
  induction n with
  | zero => intro k sgn base acc _ _ _ hacc; simpa [addM2LToLocalC0] using hacc
  | succ n ih =>
    intro k sgn base acc hk1 hkn hsgn hacc
    have hkP : k ≤ P_ORD := by omega
    have hsc := InIv_scalePos (num := 1) (den := k) (by omega) (hfb k hkP)
    have hterm : InIv ((-1 : ℝ) ^ (k - 1) / (k : ℝ) * fb k)
        (if sgn < 0 then ivNeg (ivScalePos (bM.getD k ivZero) 1 k) else ivScalePos (bM.getD k ivZero) 1 k) := by
      rcases hsgn with ⟨rfl, hodd⟩ | ⟨rfl, heven⟩
      · have hp : (-1 : ℝ) ^ (k - 1) = 1 := by
          obtain ⟨t, ht⟩ : ∃ t, k - 1 = 2 * t := ⟨(k - 1) / 2, by omega⟩
          rw [ht, pow_mul]; norm_num
        simp only [show ¬((1 : Int) < 0) by decide, ↓reduceIte, hp]; convert hsc using 1; ring
      · have hp : (-1 : ℝ) ^ (k - 1) = -1 := by
          obtain ⟨t, ht⟩ : ∃ t, k - 1 = 2 * t + 1 := ⟨(k - 1) / 2, by omega⟩
          rw [ht, pow_succ, pow_mul]; norm_num
        simp only [show ((-1 : Int) < 0) by decide, ↓reduceIte, hp]; convert InIv_neg hsc using 1; ring
    have hsgn' : -sgn = 1 ∧ (k + 1) % 2 = 1 ∨ -sgn = -1 ∧ (k + 1) % 2 = 0 := by
      rcases hsgn with ⟨rfl, hodd⟩ | ⟨rfl, heven⟩
      · exact Or.inr ⟨rfl, by omega⟩
      · exact Or.inl ⟨rfl, by omega⟩
    have hrec := ih (k + 1) (-sgn) _ (ivAdd acc _) (by omega) (by omega) hsgn' (InIv_add hacc hterm)
    unfold addM2LToLocalC0; dsimp only
    convert hrec using 1
    rw [Finset.sum_range_succ']
    have hcongr : ∑ j ∈ Finset.range n, (-1 : ℝ) ^ (k + 1 + j - 1) / ((k + 1 + j : ℕ) : ℝ) * fb (k + 1 + j) =
        ∑ j ∈ Finset.range n, (-1 : ℝ) ^ (k + (j + 1) - 1) / ((k + (j + 1) : ℕ) : ℝ) * fb (k + (j + 1)) :=
      Finset.sum_congr rfl fun j _ => by simp only [show k + 1 + j = k + (j + 1) by omega]
    rw [hcongr]; simp only [Nat.add_zero]; ring

theorem addM2LToLocalCjLoop_spec {bM : List Iv} {fb : ℕ → ℝ} (hfb : ∀ k ≤ P_ORD, InIv (fb k) (bM.getD k ivZero))
    (j : ℕ) : ∀ (n k : ℕ) (sgn : Int) (base : ℝ) (acc : Iv),
      1 ≤ j → j ≤ k → k + n ≤ P_ORD + 1 →
      (sgn = 1 ∧ k % 2 = 1 ∨ sgn = -1 ∧ k % 2 = 0) → InIv base acc →
      InIv (base + ∑ i ∈ Finset.range n,
          (-1 : ℝ) ^ (k + i - 1) / ((k + i : ℕ) : ℝ) * ((Nat.choose (k + i) j : ℕ) : ℝ) * fb (k + i - j))
        (addM2LToLocalCjLoop bM j n k sgn acc) := by
  intro n
  induction n with
  | zero => intro k sgn base acc _ _ _ _ hacc; simpa [addM2LToLocalCjLoop] using hacc
  | succ n ih =>
    intro k sgn base acc hj1 hjk hkn hsgn hacc
    have hkP : k ≤ P_ORD := by omega
    have hbin : (binomRow k).getD j 0 = Nat.choose k j := binomRow_spec hkP hjk
    have hsc := InIv_scalePos (num := 1) (den := k) (by omega)
      (InIv_scaleInt (((binomRow k).getD j 0 : ℕ) : Int) (hfb (k - j) (by omega)))
    rw [hbin] at hsc
    have hterm : InIv ((-1 : ℝ) ^ (k - 1) / (k : ℝ) * ((Nat.choose k j : ℕ) : ℝ) * fb (k - j))
        (if sgn < 0 then ivNeg (ivScalePos (ivScaleInt (bM.getD (k - j) ivZero) (((binomRow k).getD j 0 : ℕ) : Int)) 1 k)
         else ivScalePos (ivScaleInt (bM.getD (k - j) ivZero) (((binomRow k).getD j 0 : ℕ) : Int)) 1 k) := by
      rw [hbin]
      rcases hsgn with ⟨rfl, hodd⟩ | ⟨rfl, heven⟩
      · have hp : (-1 : ℝ) ^ (k - 1) = 1 := by
          obtain ⟨t, ht⟩ : ∃ t, k - 1 = 2 * t := ⟨(k - 1) / 2, by omega⟩
          rw [ht, pow_mul]; norm_num
        simp only [show ¬((1 : Int) < 0) by decide, ↓reduceIte, hp]; convert hsc using 1; push_cast; ring
      · have hp : (-1 : ℝ) ^ (k - 1) = -1 := by
          obtain ⟨t, ht⟩ : ∃ t, k - 1 = 2 * t + 1 := ⟨(k - 1) / 2, by omega⟩
          rw [ht, pow_succ, pow_mul]; norm_num
        simp only [show ((-1 : Int) < 0) by decide, ↓reduceIte, hp]; convert InIv_neg hsc using 1; push_cast; ring
    have hsgn' : -sgn = 1 ∧ (k + 1) % 2 = 1 ∨ -sgn = -1 ∧ (k + 1) % 2 = 0 := by
      rcases hsgn with ⟨rfl, hodd⟩ | ⟨rfl, heven⟩
      · exact Or.inr ⟨rfl, by omega⟩
      · exact Or.inl ⟨rfl, by omega⟩
    have hrec := ih (k + 1) (-sgn) _ (ivAdd acc _) hj1 (by omega) (by omega) hsgn' (InIv_add hacc hterm)
    unfold addM2LToLocalCjLoop; dsimp only
    convert hrec using 1
    rw [Finset.sum_range_succ']
    have hcongr : ∑ i ∈ Finset.range n,
        (-1 : ℝ) ^ (k + 1 + i - 1) / ((k + 1 + i : ℕ) : ℝ) * ((Nat.choose (k + 1 + i) j : ℕ) : ℝ) * fb (k + 1 + i - j) =
        ∑ i ∈ Finset.range n,
          (-1 : ℝ) ^ (k + (i + 1) - 1) / ((k + (i + 1) : ℕ) : ℝ) * ((Nat.choose (k + (i + 1)) j : ℕ) : ℝ) * fb (k + (i + 1) - j) :=
      Finset.sum_congr rfl fun i _ => by simp only [show k + 1 + i = k + (i + 1) by omega]
    rw [hcongr]; simp only [Nat.add_zero]; ring

theorem addM2LToLocalJs_spec {apw bM : List Iv} {fa fb : ℕ → ℝ}
    (hfa : ∀ j ≤ P_ORD, InIv (fa j) (apw.getD j ivZero))
    (hfb : ∀ k ≤ P_ORD, InIv (fb k) (bM.getD k ivZero)) :
    ∀ (n j0 : ℕ), 1 ≤ j0 → j0 + n ≤ P_ORD + 1 →
      (addM2LToLocalJs apw bM n j0).length = n ∧
      ∀ i < n, InIv ((-2 : ℝ) * (fa (j0 + i) * ∑ k ∈ Finset.Ico (j0 + i) (P_ORD + 1),
          (-1 : ℝ) ^ (k - 1) / (k : ℝ) * ((Nat.choose k (j0 + i) : ℕ) : ℝ) * fb (k - (j0 + i))))
        ((addM2LToLocalJs apw bM n j0).getD i ivZero) := by
  intro n
  induction n with
  | zero => intro j0 _ _; exact ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ n ih =>
    intro j0 hj01 hj0n
    obtain ⟨hlen, hget⟩ := ih (j0 + 1) (by omega) (by omega)
    refine ⟨by simp [addM2LToLocalJs, hlen], fun i hi => ?_⟩
    cases i with
    | zero =>
      simp only [addM2LToLocalJs, List.getD_cons_zero, Nat.add_zero]
      have hsgn : (if j0 % 2 == 1 then (1 : Int) else -1) = 1 ∧ j0 % 2 = 1 ∨
                  (if j0 % 2 == 1 then (1 : Int) else -1) = -1 ∧ j0 % 2 = 0 := by
        by_cases hodd : j0 % 2 = 1
        · exact Or.inl ⟨by simp [hodd], hodd⟩
        · exact Or.inr ⟨by simp [hodd], by omega⟩
      have hloop := addM2LToLocalCjLoop_spec hfb j0 (P_ORD + 1 - j0) j0 _ 0 ivZero hj01 le_rfl (by omega) hsgn InIv_zero
      have hsum_eq : (0 : ℝ) + ∑ i ∈ Finset.range (P_ORD + 1 - j0),
          (-1 : ℝ) ^ (j0 + i - 1) / ((j0 + i : ℕ) : ℝ) * ((Nat.choose (j0 + i) j0 : ℕ) : ℝ) * fb (j0 + i - j0) =
          ∑ k ∈ Finset.Ico j0 (P_ORD + 1),
            (-1 : ℝ) ^ (k - 1) / (k : ℝ) * ((Nat.choose k j0 : ℕ) : ℝ) * fb (k - j0) := by
        rw [zero_add, ← Nat.Ico_zero_eq_range]
        have hsh := Finset.sum_Ico_add' (fun (k : ℕ) => (-1 : ℝ) ^ (k - 1) / (k : ℝ) * ((Nat.choose k j0 : ℕ) : ℝ) * fb (k - j0)) 0 (P_ORD + 1 - j0) j0
        rw [Nat.zero_add, show P_ORD + 1 - j0 + j0 = P_ORD + 1 by omega] at hsh
        rw [← hsh]
        exact Finset.sum_congr rfl fun k _ => by simp only [Nat.add_comm j0 k]
      rw [hsum_eq] at hloop
      simpa using InIv_scaleInt (-2) (InIv_mul (hfa j0 (by omega)) hloop)
    | succ i' =>
      simp only [addM2LToLocalJs, List.getD_cons_succ]
      have h := hget i' (Nat.lt_of_succ_lt_succ hi)
      simpa [show j0 + 1 + i' = j0 + (i' + 1) by omega] using h

private theorem mulApwNeg2_spec : ∀ (as ss : List Iv) (fa fs : ℕ → ℝ),
    as.length = ss.length →
    (∀ i < ss.length, InIv (fa i) (as.getD i ivZero)) →
    (∀ i < ss.length, InIv (fs i) (ss.getD i ivZero)) →
    (mulApwNeg2 as ss).length = ss.length ∧
    ∀ i < ss.length, InIv ((-2 : ℝ) * (fa i * fs i)) ((mulApwNeg2 as ss).getD i ivZero)
  | [], [], _, _, _, _, _ => ⟨rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | _ :: _, [], _, _, h, _, _ => by simp at h
  | [], _ :: _, _, _, h, _, _ => by simp at h
  | a :: as, s :: ss, fa, fs, hlen, hfa, hfs => by
    obtain ⟨hl, hg⟩ := mulApwNeg2_spec as ss (fun i => fa (i + 1)) (fun i => fs (i + 1)) (Nat.succ.inj hlen)
      (fun i hi => by simpa using hfa (i + 1) (Nat.succ_lt_succ hi))
      (fun i hi => by simpa using hfs (i + 1) (Nat.succ_lt_succ hi))
    refine ⟨by simp [mulApwNeg2, hl], fun i hi => ?_⟩
    cases i with
    | zero =>
      simp only [mulApwNeg2, List.getD_cons_zero]
      have h1 := InIv_scaleInt (-2) (InIv_mul (by simpa using hfa 0 (Nat.succ_pos _)) (by simpa using hfs 0 (Nat.succ_pos _)))
      simpa using h1
    | succ i' =>
      simp only [mulApwNeg2, List.getD_cons_succ]
      exact hg i' (Nat.lt_of_succ_lt_succ hi)

theorem addM2LToLocal_analytic_err {N : ℕ} {e G : ℕ → ℝ} {getKnot : Nat → Int} {getHeight getSlope : Nat → Iv}
    (hD : DataValid N e G getKnot getHeight getSlope)
    {mP hP : Int} {B : NodeData} {u : ℝ}
    (hhP : 0 < hP) (hB : NodeValid N e G B)
    (hsep : (hP + B.2.2.2.1).natAbs < (mP - B.2.2.1).natAbs) (hu : |u| ≤ 1) :
    let m : ℝ := (mP : ℝ) / S
    let h : ℝ := (hP : ℝ) / S
    let mB : ℝ := (B.2.2.1 : ℝ) / S
    let hB_r : ℝ := (B.2.2.2.1 : ℝ) / S
    let d : ℝ := m - mB
    let α : ℝ := h / d
    let β : ℝ := -hB_r / d
    let ρ : ℝ := (h + hB_r) / |d|
    let c0Exact : ℝ := Real.log |d| * blockNormMoment e G B.1 B.2.1 mB hB_r 0 +
      ∑ k ∈ Finset.range P_ORD, (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) *
        (β ^ (k + 1) * blockNormMoment e G B.1 B.2.1 mB hB_r (k + 1))
    let cjExact : ℕ → ℝ := fun j =>
      if j = 0 then c0Exact
      else α ^ j * ∑ k ∈ Finset.Ico j (P_ORD + 1),
        (-1 : ℝ) ^ (k - 1) / (k : ℝ) * ((Nat.choose k j : ℕ) : ℝ) *
          (β ^ (k - j) * blockNormMoment e G B.1 B.2.1 mB hB_r (k - j))
    |(∑ k ∈ Finset.Ico B.1 B.2.1, ∫ y, Real.log |(m + h * u) - y| * pwPiece e G k y) -
      ∑ j ∈ Finset.range (P_ORD + 1), cjExact j * u ^ j| ≤
      ((B.2.2.2.2.1 : ℝ) / S) * (ρ ^ (P_ORD + 1) / (((P_ORD + 1 : ℕ) : ℝ) * (1 - ρ))) := by
  intro m h mB hB_r d α β ρ c0Exact cjExact
  obtain ⟨he, hG, _, _, _, _, _, _⟩ := hD
  obtain ⟨hBlo, hBhi, hBhPos, hBmL, hBmR, _, _, hBw, _⟩ := hB
  have hadPos : 0 < (mP - B.2.2.1).natAbs := by omega
  have hh0 : 0 < h := div_pos (by exact_mod_cast hhP) Sr_pos
  have hhB0 : 0 < hB_r := div_pos (by exact_mod_cast hBhPos) Sr_pos
  have hd_eq : d = ((mP - B.2.2.1 : Int) : ℝ) / S := by dsimp [d, m, mB]; push_cast; ring
  have hd_abs : |d| = ((mP - B.2.2.1).natAbs : ℝ) / S := by
    rw [hd_eq, abs_div, abs_of_pos Sr_pos]; simp
  have hd_ne : d ≠ 0 := by
    intro h0; have : |d| = 0 := by rw [h0, abs_zero]
    rw [hd_abs] at this; have : (0 : ℝ) < ((mP - B.2.2.1).natAbs : ℝ) / S := div_pos (by exact_mod_cast hadPos) Sr_pos; linarith
  have hρ1 : ρ < 1 := by
    have hnat_sum : ((hP + B.2.2.2.1).natAbs : Int) = hP + B.2.2.2.1 := by omega
    have hgtR : (hP : ℝ) + B.2.2.2.1 < ((mP - B.2.2.1).natAbs : ℝ) := by
      have hZ : ((hP + B.2.2.2.1).natAbs : Int) < ((mP - B.2.2.1).natAbs : Int) := by exact_mod_cast hsep
      rw [hnat_sum] at hZ
      have hR : ((hP + B.2.2.2.1 : Int) : ℝ) < (((mP - B.2.2.1).natAbs : Int) : ℝ) := Int.cast_lt.mpr hZ
      rwa [Int.cast_natCast, Int.cast_add] at hR
    dsimp [ρ, h, hB_r]
    rw [hd_abs, ← add_div, div_div_div_cancel_right₀ Sr_pos.ne', div_lt_one (by exact_mod_cast hadPos : (0 : ℝ) < _)]
    exact hgtR
  have hρ0 : 0 ≤ ρ := div_nonneg (by linarith) (abs_nonneg d)
  set R := ρ ^ (P_ORD + 1) / (((P_ORD + 1 : ℕ) : ℝ) * (1 - ρ))
  set PtayY : ℝ → ℝ := fun y => Real.log |d| +
    ∑ k ∈ Finset.range P_ORD, (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) *
      ∑ j ∈ Finset.range (k + 2), ((Nat.choose (k + 1) j : ℕ) : ℝ) *
        (α * u) ^ j * (β * ((y - mB) / hB_r)) ^ (k + 1 - j)
  have hsum_P : ∑ j ∈ Finset.range (P_ORD + 1), cjExact j * u ^ j =
      ∑ k2 ∈ Finset.Ico B.1 B.2.1, ∫ y, PtayY y * pwPiece e G k2 y := by
    have hpair : ∀ k2 ∈ Finset.Ico B.1 B.2.1,
        ∫ y, PtayY y * pwPiece e G k2 y =
          Real.log |d| * (∫ y, pwPiece e G k2 y) +
          ∑ k ∈ Finset.range P_ORD, (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) *
            ∑ j ∈ Finset.range (k + 2), ((Nat.choose (k + 1) j : ℕ) : ℝ) *
              (α * u) ^ j * (β ^ (k + 1 - j) * ∫ y, ((y - mB) / hB_r) ^ (k + 1 - j) * pwPiece e G k2 y) := by
      intro k2 _
      have hpi : ∀ n : ℕ, Integrable (fun y => ((y - mB) / hB_r) ^ n * pwPiece e G k2 y) := fun n => by
        have mul_pw : (fun y => ((y - mB) / hB_r) ^ n * pwPiece e G k2 y) =
            Set.indicator (Set.Ico (e k2) (e (k2 + 1))) (fun y => ((y - mB) / hB_r) ^ n * pwAff e G k2 y) := by
          funext y; unfold pwPiece pwAff
          by_cases hy : e k2 ≤ y ∧ y < e (k2 + 1)
          · rw [ite_eq_left hy, Set.indicator_of_mem (Set.mem_Ico.mpr hy)]
          · rw [ite_eq_right hy, Set.indicator_of_notMem (fun h' => hy (Set.mem_Ico.mp h')), mul_zero]
        rw [mul_pw]
        exact (integrable_indicator_iff measurableSet_Ico).mpr
          ((((continuous_id.sub continuous_const).div_const hB_r).pow n |>.mul (continuous_pwAff e G k2)).integrableOn_Icc.mono_set Ico_subset_Icc_self)
      have hrw : (fun y => PtayY y * pwPiece e G k2 y) =
          fun y => Real.log |d| * pwPiece e G k2 y +
            ∑ k ∈ Finset.range P_ORD, ∑ j ∈ Finset.range (k + 2),
              ((-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) * ((Nat.choose (k + 1) j : ℕ) : ℝ) *
                (α * u) ^ j * β ^ (k + 1 - j)) *
                (((y - mB) / hB_r) ^ (k + 1 - j) * pwPiece e G k2 y) := by
        funext y; dsimp [PtayY]; rw [add_mul, Finset.sum_mul]; congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by rw [mul_pow β]; ring
      rw [hrw, integral_add ((integrable_pwPiece e G k2).const_mul _)
          (integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun j _ => (hpi _).const_mul _),
        integral_const_mul, integral_finsetSum _ fun k _ => integrable_finsetSum _ fun j _ => (hpi _).const_mul _]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_finsetSum _ fun j _ => (hpi _).const_mul _, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by rw [integral_const_mul]; ring
    rw [Finset.sum_congr rfl hpair, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hm0_eq : ∑ k2 ∈ Finset.Ico B.1 B.2.1, ∫ y, pwPiece e G k2 y = blockNormMoment e G B.1 B.2.1 mB hB_r 0 := by
      unfold blockNormMoment; simp
    rw [hm0_eq, Finset.sum_comm]
    have hswap : ∑ k ∈ Finset.range P_ORD, ∑ k2 ∈ Finset.Ico B.1 B.2.1,
          (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) *
            ∑ j ∈ Finset.range (k + 2), ((Nat.choose (k + 1) j : ℕ) : ℝ) *
              (α * u) ^ j * (β ^ (k + 1 - j) * ∫ y, ((y - mB) / hB_r) ^ (k + 1 - j) * pwPiece e G k2 y) =
        ∑ k ∈ Finset.range P_ORD, (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) *
          ∑ j ∈ Finset.range (k + 2), ((Nat.choose (k + 1) j : ℕ) : ℝ) *
            (α * u) ^ j * (β ^ (k + 1 - j) * blockNormMoment e G B.1 B.2.1 mB hB_r (k + 1 - j)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.mul_sum]; congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold blockNormMoment; simp only [Finset.mul_sum]
    rw [hswap, Finset.sum_range_succ']
    simp only [cjExact, ↓reduceIte, pow_zero, mul_one, c0Exact]
    have hsplit_j0 : ∀ k ∈ Finset.range P_ORD,
        (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) *
          ∑ j ∈ Finset.range (k + 2), ((Nat.choose (k + 1) j : ℕ) : ℝ) *
            (α * u) ^ j * (β ^ (k + 1 - j) * blockNormMoment e G B.1 B.2.1 mB hB_r (k + 1 - j)) =
        (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) * (β ^ (k + 1) * blockNormMoment e G B.1 B.2.1 mB hB_r (k + 1)) +
        ∑ j ∈ Finset.range P_ORD,
          if j + 1 ≤ k + 1 then
            (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) * ((Nat.choose (k + 1) (j + 1) : ℕ) : ℝ) *
              (α * u) ^ (j + 1) * (β ^ (k + 1 - (j + 1)) * blockNormMoment e G B.1 B.2.1 mB hB_r (k + 1 - (j + 1)))
          else 0 := by
      intro k hk
      have hkP := Finset.mem_range.mp hk
      rw [Finset.sum_range_succ', Nat.choose_zero_right, Nat.cast_one, pow_zero, Nat.sub_zero, one_mul, one_mul, mul_add, add_comm]
      congr 1
      rw [Finset.mul_sum, ← Finset.sum_filter]
      have hfilt : (Finset.range P_ORD).filter (fun j => j + 1 ≤ k + 1) = Finset.range (k + 1) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hfilt]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [Finset.sum_congr rfl hsplit_j0, Finset.sum_add_distrib]
    have htail_j : ∑ j ∈ Finset.range P_ORD,
        (if j + 1 = 0 then c0Exact else α ^ (j + 1) * ∑ k ∈ Finset.Ico (j + 1) (P_ORD + 1),
          (-1 : ℝ) ^ (k - 1) / (k : ℝ) * ((Nat.choose k (j + 1) : ℕ) : ℝ) *
            (β ^ (k - (j + 1)) * blockNormMoment e G B.1 B.2.1 mB hB_r (k - (j + 1)))) * u ^ (j + 1) =
        ∑ k ∈ Finset.range P_ORD, ∑ j ∈ Finset.range P_ORD,
          if j + 1 ≤ k + 1 then
            (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) * ((Nat.choose (k + 1) (j + 1) : ℕ) : ℝ) *
              (α * u) ^ (j + 1) * (β ^ (k + 1 - (j + 1)) * blockNormMoment e G B.1 B.2.1 mB hB_r (k + 1 - (j + 1)))
          else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjP := Finset.mem_range.mp hj
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      rw [← Finset.sum_filter, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
      · intro k hk; have := Finset.mem_Ico.mp hk; simp only [Finset.mem_filter, Finset.mem_range]; omega
      · intro k1 hk1 k2 hk2 h; have := Finset.mem_Ico.mp hk1; have := Finset.mem_Ico.mp hk2; omega
      · intro b hb; simp only [Finset.mem_filter, Finset.mem_range] at hb
        exact ⟨b + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk; have hk' := Finset.mem_Ico.mp hk
        have hk1 : k - 1 + 1 = k := by omega
        simp only [hk1]; rw [mul_pow]; ring
    rw [htail_j]; ring
  rw [hsum_P, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hseg : ∀ k2 ∈ Finset.Ico B.1 B.2.1,
      |(∫ y, Real.log |(m + h * u) - y| * pwPiece e G k2 y) - (∫ y, PtayY y * pwPiece e G k2 y)| ≤
        R * ∫ y, pwPiece e G k2 y := by
    intro k2 hk2
    have hk2' := Finset.mem_Ico.mp hk2
    have hk2N : k2 < N := lt_of_lt_of_le hk2'.2 hBhi
    have hpw2 : ∀ y, 0 ≤ pwPiece e G k2 y := fun y => pwPiece_nonneg (hG k2 hk2N.le) (hG (k2 + 1) hk2N) y
    have hint_l : Integrable (fun y => Real.log |(m + h * u) - y| * pwPiece e G k2 y) := by
      have hfun : (fun y => Real.log |(m + h * u) - y| * pwPiece e G k2 y) =
          fun y => Real.log (y - (m + h * u)) * pwPiece e G k2 y := by
        funext y; rw [Real.log_abs, ← Real.log_neg_eq_log, neg_sub]
      rw [hfun, mul_pwPiece_eq_indicator]
      exact (integrable_indicator_iff measurableSet_Ico).mpr
        ((intervalIntegrable_iff_integrableOn_Ico_of_le (he k2 hk2N).le).mp
          ((intervalIntegrable_log_sub _ _ _).mul_continuousOn (continuous_pwAff e G k2).continuousOn))
    have hint_p : Integrable (fun y => PtayY y * pwPiece e G k2 y) := by
      have mul_pw : (fun y => PtayY y * pwPiece e G k2 y) =
          Set.indicator (Set.Ico (e k2) (e (k2 + 1))) (fun y => PtayY y * pwAff e G k2 y) := by
        funext y; unfold pwPiece pwAff
        by_cases hy : e k2 ≤ y ∧ y < e (k2 + 1)
        · rw [ite_eq_left hy, Set.indicator_of_mem (Set.mem_Ico.mpr hy)]
        · rw [ite_eq_right hy, Set.indicator_of_notMem (fun h' => hy (Set.mem_Ico.mp h')), mul_zero]
      rw [mul_pw]
      exact (integrable_indicator_iff measurableSet_Ico).mpr
        (((by dsimp [PtayY]; fun_prop : Continuous PtayY).mul (continuous_pwAff e G k2)).integrableOn_Icc.mono_set Ico_subset_Icc_self)
    rw [← integral_sub hint_l hint_p, ← integral_const_mul, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine integral_mono (hint_l.sub hint_p).norm ((integrable_pwPiece e G k2).const_mul R) fun y => ?_
    rw [Real.norm_eq_abs, ← sub_mul, abs_mul, abs_of_nonneg (hpw2 y)]
    by_cases hy : pwPiece e G k2 y = 0
    · rw [hy, mul_zero, mul_zero]
    · have hmem : e k2 ≤ y ∧ y < e (k2 + 1) := by
        by_contra hc; apply hy; unfold pwPiece; rw [ite_eq_right hc]
      have hlo_e := nodes_mono he hk2'.1 hk2N.le
      have hhi_e := nodes_mono he hk2'.2 hBhi
      have hv : |(y - mB) / hB_r| ≤ 1 := by
        rw [abs_div, abs_of_pos hhB0, div_le_one hhB0, abs_le]; exact ⟨by linarith, by linarith⟩
      have htay := log_abs_sub_norm_taylor hh0.le hhB0.le hu hv hd_ne hρ1 P_ORD
      have hy_eq : mB + hB_r * ((y - mB) / hB_r) = y := by field_simp [hhB0.ne']; ring
      rw [hy_eq] at htay
      exact mul_le_mul_of_nonneg_right htay (hpw2 y)
  have hsum_bd := (Finset.sum_le_sum hseg).trans (le_of_eq (Finset.mul_sum _ _ _).symm)
  have hR0 : 0 ≤ R := div_nonneg (pow_nonneg hρ0 _) (mul_nonneg (by positivity) (by linarith))
  have hwB_le : ∑ k2 ∈ Finset.Ico B.1 B.2.1, ∫ y, pwPiece e G k2 y ≤ (B.2.2.2.2.1 : ℝ) / S := by
    rw [le_div_iff₀ Sr_pos, mul_comm]; exact hBw
  exact hsum_bd.trans (by nlinarith [mul_le_mul_of_nonneg_left hwB_le hR0])

theorem addM2LToLocal_sound {N : ℕ} {e G : ℕ → ℝ} {getKnot : Nat → Int} {getHeight getSlope : Nat → Iv}
    (hD : DataValid N e G getKnot getHeight getSlope)
    {f : ℝ → ℝ} {mP hP : Int} {L : LocalPoly} {B : NodeData}
    (hhP : 0 < hP) (hL : LocalPolyEncl f ((mP : ℝ) / S) ((hP : ℝ) / S) L)
    (hB : NodeValid N e G B) (hsep : isWellSep mP hP B.2.2.1 B.2.2.2.1 = true)
    (hAdBnd : (mP - B.2.2.1).natAbs < S * 2 ^ 128) :
    LocalPolyEncl
      (fun x => f x + (-2) * ∑ k ∈ Finset.Ico B.1 B.2.1, ∫ y, Real.log |x - y| * pwPiece e G k y)
      ((mP : ℝ) / S) ((hP : ℝ) / S)
      (addM2LToLocal L mP hP B) := by
  have ⟨he, hG, _, _, _, _, _, _⟩ := hD
  have ⟨hBlo, hBhi, hBhPos, hBmL, hBmR, hBMlen, hBM, hBw, hBw0⟩ := hB
  simp only [isWellSep, Bool.and_eq_true, decide_eq_true_eq] at hsep
  obtain ⟨hadPos, hadGt⟩ := hsep
  set m : ℝ := (mP : ℝ) / S; set h : ℝ := (hP : ℝ) / S
  set mB : ℝ := (B.2.2.1 : ℝ) / S; set hB_r : ℝ := (B.2.2.2.1 : ℝ) / S
  set d : ℝ := m - mB
  have hh0 : 0 < h := div_pos (by exact_mod_cast hhP) Sr_pos
  have hhB0 : 0 < hB_r := div_pos (by exact_mod_cast hBhPos) Sr_pos
  have hd_eq : d = ((mP - B.2.2.1 : Int) : ℝ) / S := by dsimp [d, m, mB]; push_cast; ring
  have hd_abs : |d| = ((mP - B.2.2.1).natAbs : ℝ) / S := by
    rw [hd_eq, abs_div, abs_of_pos Sr_pos]; simp
  have hd_ne : d ≠ 0 := by
    intro h0; have : |d| = 0 := by rw [h0, abs_zero]
    rw [hd_abs] at this; have : (0 : ℝ) < ((mP - B.2.2.1).natAbs : ℝ) / S := div_pos (by exact_mod_cast hadPos) Sr_pos; linarith
  set α : ℝ := h / d; set β : ℝ := -hB_r / d; set ρ : ℝ := (h + hB_r) / |d|
  have hρ_lt_quarter : ρ < 1 / 4 := by
    have hsum_pos : 0 < hP + B.2.2.2.1 := by omega
    have hnat_sum : ((hP + B.2.2.2.1).natAbs : Int) = hP + B.2.2.2.1 := by omega
    have hgtR : (4 : ℝ) * ((hP : ℝ) + B.2.2.2.1) < ((mP - B.2.2.1).natAbs : ℝ) := by
      have hZ : (4 * (hP + B.2.2.2.1) : Int) < ((mP - B.2.2.1).natAbs : Int) := by omega
      have hR : ((4 * (hP + B.2.2.2.1) : Int) : ℝ) < (((mP - B.2.2.1).natAbs : Int) : ℝ) := Int.cast_lt.mpr hZ
      rw [Int.cast_natCast, Int.cast_mul, Int.cast_add, Int.cast_ofNat] at hR; exact hR
    dsimp [ρ, h, hB_r]
    rw [hd_abs, ← add_div, div_div_div_cancel_right₀ Sr_pos.ne', div_lt_iff₀ (by exact_mod_cast hadPos : (0 : ℝ) < _)]
    linarith
  have hρ1 : ρ < 1 := by linarith
  have hρ0 : 0 ≤ ρ := div_nonneg (by linarith) (abs_nonneg d)
  unfold addM2LToLocal; dsimp only
  refine LocalPolyEncl_add hL ?_
  have hS128 : S ≤ 2 ^ 128 := by decide
  have hlogd : InIv (Real.log |d|) (ivLogRat (mP - B.2.2.1).natAbs S) := by
    rw [hd_abs]; exact InIv_logRat hadPos S_pos hAdBnd (by nlinarith)
  have hα_iv : InIv α (if 0 < mP - B.2.2.1 then (fdiv (hP * SI) (mP - B.2.2.1).natAbs, cdiv (hP * SI) (mP - B.2.2.1).natAbs)
      else (fdiv ((-hP) * SI) (mP - B.2.2.1).natAbs, cdiv ((-hP) * SI) (mP - B.2.2.1).natAbs)) := by
    split_ifs with hp
    · have hnat : ((mP - B.2.2.1).natAbs : ℝ) = ((mP - B.2.2.1 : Int) : ℝ) := by
        have hZ : ((mP - B.2.2.1).natAbs : Int) = mP - B.2.2.1 := by omega
        have hR := congrArg (Int.cast (R := ℝ)) hZ; rwa [Int.cast_natCast] at hR
      have heq : (S : ℝ) * α = ((hP * SI : Int) : ℝ) / ((mP - B.2.2.1).natAbs : ℝ) := by
        dsimp [α, h]; rw [hd_eq, hnat]; push_cast; rw [SI_cast]; field_simp [Sr_pos.ne']
      exact ⟨by rw [heq]; exact fdiv_le hadPos, by rw [heq]; exact le_cdiv hadPos⟩
    · have hneg : mP - B.2.2.1 < 0 := by omega
      have hnat : ((mP - B.2.2.1).natAbs : ℝ) = -((mP - B.2.2.1 : Int) : ℝ) := by
        have hZ : ((mP - B.2.2.1).natAbs : Int) = -(mP - B.2.2.1) := by omega
        have hR := congrArg (Int.cast (R := ℝ)) hZ; rwa [Int.cast_natCast, Int.cast_neg] at hR
      have heq : (S : ℝ) * α = (((-hP) * SI : Int) : ℝ) / ((mP - B.2.2.1).natAbs : ℝ) := by
        dsimp [α, h]; rw [hd_eq, hnat]; push_cast; rw [SI_cast]; field_simp [Sr_pos.ne']
      exact ⟨by rw [heq]; exact fdiv_le hadPos, by rw [heq]; exact le_cdiv hadPos⟩
  have hβ_iv : InIv β (if 0 < mP - B.2.2.1 then (fdiv ((-B.2.2.2.1) * SI) (mP - B.2.2.1).natAbs, cdiv ((-B.2.2.2.1) * SI) (mP - B.2.2.1).natAbs)
      else (fdiv (B.2.2.2.1 * SI) (mP - B.2.2.1).natAbs, cdiv (B.2.2.2.1 * SI) (mP - B.2.2.1).natAbs)) := by
    split_ifs with hp
    · have hnat : ((mP - B.2.2.1).natAbs : ℝ) = ((mP - B.2.2.1 : Int) : ℝ) := by
        have hZ : ((mP - B.2.2.1).natAbs : Int) = mP - B.2.2.1 := by omega
        have hR := congrArg (Int.cast (R := ℝ)) hZ; rwa [Int.cast_natCast] at hR
      have heq : (S : ℝ) * β = (((-B.2.2.2.1) * SI : Int) : ℝ) / ((mP - B.2.2.1).natAbs : ℝ) := by
        dsimp [β, hB_r]; rw [hd_eq, hnat]; push_cast; rw [SI_cast]; field_simp [Sr_pos.ne']
      exact ⟨by rw [heq]; exact fdiv_le hadPos, by rw [heq]; exact le_cdiv hadPos⟩
    · have hneg : mP - B.2.2.1 < 0 := by omega
      have hnat : ((mP - B.2.2.1).natAbs : ℝ) = -((mP - B.2.2.1 : Int) : ℝ) := by
        have hZ : ((mP - B.2.2.1).natAbs : Int) = -(mP - B.2.2.1) := by omega
        have hR := congrArg (Int.cast (R := ℝ)) hZ; rwa [Int.cast_natCast, Int.cast_neg] at hR
      have heq : (S : ℝ) * β = ((B.2.2.2.1 * SI : Int) : ℝ) / ((mP - B.2.2.1).natAbs : ℝ) := by
        dsimp [β, hB_r]; rw [hd_eq, hnat]; push_cast; rw [SI_cast]; field_simp [Sr_pos.ne']
      exact ⟨by rw [heq]; exact fdiv_le hadPos, by rw [heq]; exact le_cdiv hadPos⟩
  obtain ⟨hapw_len, hapw⟩ := ivPowList_spec hα_iv P_ORD
  obtain ⟨hbpw_len, hbpw⟩ := ivPowList_spec hβ_iv P_ORD
  obtain ⟨hbM_len, hbM⟩ := ivZipMul_spec hbpw_len hBMlen (fun k hk => hbpw k (by omega)) (fun k hk => hBM k (by omega))
  set apw := ivPowList (if 0 < mP - B.2.2.1 then (fdiv (hP * SI) (mP - B.2.2.1).natAbs, cdiv (hP * SI) (mP - B.2.2.1).natAbs)
      else (fdiv ((-hP) * SI) (mP - B.2.2.1).natAbs, cdiv ((-hP) * SI) (mP - B.2.2.1).natAbs)) P_ORD
  set bM := ivZipMul (ivPowList (if 0 < mP - B.2.2.1 then (fdiv ((-B.2.2.2.1) * SI) (mP - B.2.2.1).natAbs, cdiv ((-B.2.2.2.1) * SI) (mP - B.2.2.1).natAbs)
      else (fdiv (B.2.2.2.1 * SI) (mP - B.2.2.1).natAbs, cdiv (B.2.2.2.1 * SI) (mP - B.2.2.1).natAbs)) P_ORD) B.2.2.2.2.2
  have hJsAll :
      (addM2LJsOpt apw bM).length = P_ORD ∧
      ∀ i < P_ORD, InIv ((-2 : ℝ) * (α ^ (1 + i) * ∑ k ∈ Finset.Ico (1 + i) (P_ORD + 1),
          (-1 : ℝ) ^ (k - 1) / (k : ℝ) * ((Nat.choose k (1 + i) : ℕ) : ℝ) *
            (β ^ (k - (1 + i)) * blockNormMoment e G B.1 B.2.1 mB hB_r (k - (1 + i)))))
        ((addM2LJsOpt apw bM).getD i ivZero) := by
    unfold addM2LJsOpt
    cases hkr : kronAddM2LJsOpt bM with
    | none => exact addM2LToLocalJs_spec (fun j hj => hapw j hj) (fun k hk => hbM k (by omega)) P_ORD 1 le_rfl le_rfl
    | some ss =>
      have hP14 : P_ORD = 14 := rfl
      obtain ⟨hssLen, hss⟩ := kronAddM2LJsOpt_spec (by omega) (fun k hk => hbM k (by omega)) hkr
      have htailLen : apw.tail.length = ss.length := by
        cases ha' : apw with
        | nil => rw [ha'] at hapw_len; simp at hapw_len
        | cons _ _ => rw [ha'] at hapw_len; simp at hapw_len ⊢; omega
      have hapwTail : ∀ i < ss.length, InIv (α ^ (1 + i)) (apw.tail.getD i ivZero) := fun i hi => by
        cases ha' : apw with
        | nil => rw [ha'] at hapw_len; simp at hapw_len
        | cons _ _ =>
          have h1 := hapw (1 + i) (by omega)
          rw [ha'] at h1; simpa [Nat.add_comm 1 i] using h1
      obtain ⟨hml, hmg⟩ := mulApwNeg2_spec apw.tail ss (fun i => α ^ (1 + i))
        (fun i => ∑ k ∈ Finset.Ico (1 + i) (P_ORD + 1), (-1 : ℝ) ^ (k - 1) / (k : ℝ) *
          ((Nat.choose k (1 + i) : ℕ) : ℝ) * (β ^ (k - (1 + i)) * blockNormMoment e G B.1 B.2.1 mB hB_r (k - (1 + i))))
        htailLen hapwTail (fun i hi => hss i (by omega))
      exact ⟨by rw [hml, hssLen]; rfl, fun i hi => hmg i (by omega)⟩
  obtain ⟨hJs_len, hJs⟩ := hJsAll
  refine ⟨by rw [List.length_cons, hJs_len], fun u hu => ?_⟩
  set c0Exact : ℝ := Real.log |d| * blockNormMoment e G B.1 B.2.1 mB hB_r 0 +
      ∑ k ∈ Finset.range P_ORD, (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) *
        (β ^ (k + 1) * blockNormMoment e G B.1 B.2.1 mB hB_r (k + 1))
  let cjExact : ℕ → ℝ := fun j =>
    if j = 0 then c0Exact
    else α ^ j * ∑ k ∈ Finset.Ico j (P_ORD + 1),
      (-1 : ℝ) ^ (k - 1) / (k : ℝ) * ((Nat.choose k j : ℕ) : ℝ) *
        (β ^ (k - j) * blockNormMoment e G B.1 B.2.1 mB hB_r (k - j))
  set errU : ℝ := (∑ k ∈ Finset.Ico B.1 B.2.1, ∫ y, Real.log |(m + h * u) - y| * pwPiece e G k y) -
      ∑ j ∈ Finset.range (P_ORD + 1), cjExact j * u ^ j
  have herr_bound : |errU| ≤ ((B.2.2.2.2.1 : ℝ) / S) * (ρ ^ (P_ORD + 1) / (((P_ORD + 1 : ℕ) : ℝ) * (1 - ρ))) :=
    addM2LToLocal_analytic_err hD hhP hB (by omega) hu
  have hm0B : InIv (blockNormMoment e G B.1 B.2.1 mB hB_r 0) (B.2.2.2.2.2.headD ivZero) := by
    have := hBM 0 (Nat.zero_le _); cases h : B.2.2.2.2.2 <;> simp_all
  set bM := ivZipMul (ivPowList (if 0 < mP - B.2.2.1 then (fdiv ((-B.2.2.2.1) * SI) (mP - B.2.2.1).natAbs, cdiv ((-B.2.2.2.1) * SI) (mP - B.2.2.1).natAbs)
      else (fdiv (B.2.2.2.1 * SI) (mP - B.2.2.1).natAbs, cdiv (B.2.2.2.1 * SI) (mP - B.2.2.1).natAbs)) P_ORD) B.2.2.2.2.2
  have hc0raw := addM2LToLocalC0_spec (fun k hk => hbM k (by omega)) P_ORD 1 1 _ _ le_rfl le_rfl (Or.inl ⟨rfl, rfl⟩)
    (InIv_mul hlogd hm0B)
  have hc0_iv : InIv c0Exact (addM2LToLocalC0 bM P_ORD 1 1 (ivMul (ivLogRat (mP - B.2.2.1).natAbs S) (B.2.2.2.2.2.headD ivZero))) := by
    have hEq : Real.log |d| * blockNormMoment e G B.1 B.2.1 mB hB_r 0 +
        ∑ j ∈ Finset.range P_ORD, (-1 : ℝ) ^ (1 + j - 1) / ((1 + j : ℕ) : ℝ) *
          (β ^ (1 + j) * blockNormMoment e G B.1 B.2.1 mB hB_r (1 + j)) = c0Exact := by
      refine congrArg (fun s => Real.log |d| * blockNormMoment e G B.1 B.2.1 mB hB_r 0 + s) ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1 : 1 + j - 1 = j := Nat.add_sub_cancel_left 1 j
      have h2 : 1 + j = j + 1 := Nat.add_comm 1 j
      rw [h1, h2]
    rwa [hEq] at hc0raw
  set rhoHi := cdiv ((hP + B.2.2.2.1) * SI) (mP - B.2.2.1).natAbs
  have hrhoHi : (S : ℝ) * ρ ≤ (rhoHi : ℝ) := by
    have heq : (S : ℝ) * ρ = (((hP + B.2.2.2.1) * SI : Int) : ℝ) / ((mP - B.2.2.1).natAbs : ℝ) := by
      dsimp [ρ, h, hB_r]; rw [hd_abs]; push_cast; rw [SI_cast]; field_simp [Sr_pos.ne']
    rw [heq]; exact le_cdiv hadPos
  have hrhoHi_lt_SI : rhoHi < SI := by
    have h4 : 4 * (hP + B.2.2.2.1) < ((mP - B.2.2.1).natAbs : Int) := by
      have : ((hP + B.2.2.2.1).natAbs : Int) = hP + B.2.2.2.1 := by omega
      omega
    have h1 : (hP + B.2.2.2.1) * SI < (SI - 1) * ((mP - B.2.2.1).natAbs : Int) := by
      have hS4 : (4 : Int) ≤ SI := by decide
      nlinarith
    have hpos : (0 : Int) < ((mP - B.2.2.1).natAbs : Int) := by exact_mod_cast hadPos
    have h3 := Int.le_ediv_of_mul_le hpos (by linarith : (-(SI - 1)) * ((mP - B.2.2.1).natAbs : Int) ≤ -((hP + B.2.2.2.1) * SI))
    change -(SI - 1) ≤ Int.ediv (-((hP + B.2.2.2.1) * SI)) ((mP - B.2.2.1).natAbs : Int) at h3
    unfold rhoHi; rw [cdiv_eq_neg_ediv hadPos]; linarith
  have hrpw := powCeilS_spec hρ0 hrhoHi (P_ORD + 1) 1 SI zero_le_one (by simp [SI_cast])
  simp only [one_mul] at hrpw
  have htail_le : (S : ℝ) * (((B.2.2.2.2.1 : ℝ) / S) * (ρ ^ (P_ORD + 1) / (((P_ORD + 1 : ℕ) : ℝ) * (1 - ρ)))) ≤
      (cdiv (cshrS (B.2.2.2.2.1 * powCeilS rhoHi (P_ORD + 1) SI) * SI) ((P_ORD + 1) * (SI - rhoHi).natAbs) : ℝ) := by
    have h1m_pos : 0 < (SI - rhoHi).natAbs := by omega
    have h1m_cast : ((SI - rhoHi).natAbs : ℝ) = (S : ℝ) - (rhoHi : ℝ) := by
      have hZ : ((SI - rhoHi).natAbs : Int) = SI - rhoHi := by omega
      have hR := congrArg (Int.cast (R := ℝ)) hZ
      rwa [Int.cast_natCast, Int.cast_sub, SI_cast] at hR
    have h1m_le : (S : ℝ) - (rhoHi : ℝ) ≤ (S : ℝ) * (1 - ρ) := by linarith
    have h1m_rpos : 0 < (S : ℝ) - (rhoHi : ℝ) := by rw [← h1m_cast]; exact_mod_cast h1m_pos
    have hnum : (B.2.2.2.2.1 : ℝ) * ((S : ℝ) * ρ ^ (P_ORD + 1)) / (S : ℝ) ≤
        (cshrS (B.2.2.2.2.1 * powCeilS rhoHi (P_ORD + 1) SI) : ℝ) := by
      refine le_trans ?_ (le_cshrS _)
      apply div_le_div_of_nonneg_right _ Sr_pos.le
      rw [Int.cast_mul]
      exact mul_le_mul_of_nonneg_left hrpw (by exact_mod_cast hBw0)
    refine le_trans ?_ (le_cdiv (Nat.mul_pos (Nat.succ_pos _) h1m_pos))
    push_cast; rw [SI_cast, h1m_cast]
    have hlhs : (S : ℝ) * (((B.2.2.2.2.1 : ℝ) / S) * (ρ ^ (P_ORD + 1) / (((P_ORD : ℝ) + 1) * (1 - ρ)))) =
        ((B.2.2.2.2.1 : ℝ) * ((S : ℝ) * ρ ^ (P_ORD + 1)) / (S : ℝ)) * (S : ℝ) / (((P_ORD : ℝ) + 1) * ((S : ℝ) * (1 - ρ))) := by
      field_simp [Sr_pos.ne']
    rw [hlhs]
    refine div_le_div₀ (mul_nonneg (le_trans (by positivity) hnum) Sr_pos.le)
      (mul_le_mul_of_nonneg_right hnum Sr_pos.le) (mul_pos (by positivity) h1m_rpos)
      (mul_le_mul_of_nonneg_left h1m_le (by positivity))
  have herrS : |(S : ℝ) * errU| ≤ (cdiv (cshrS (B.2.2.2.2.1 * powCeilS rhoHi (P_ORD + 1) SI) * SI) ((P_ORD + 1) * (SI - rhoHi).natAbs) : ℝ) := by
    rw [abs_mul, abs_of_pos Sr_pos]
    exact (mul_le_mul_of_nonneg_left herr_bound Sr_pos.le).trans htail_le
  have habs := abs_le.mp herrS
  have hc0_err : InIv (c0Exact + errU)
      ((addM2LToLocalC0 bM P_ORD 1 1 (ivMul (ivLogRat (mP - B.2.2.1).natAbs S) (B.2.2.2.2.2.headD ivZero))).1 - cdiv (cshrS (B.2.2.2.2.1 * powCeilS rhoHi (P_ORD + 1) SI) * SI) ((P_ORD + 1) * (SI - rhoHi).natAbs),
       (addM2LToLocalC0 bM P_ORD 1 1 (ivMul (ivLogRat (mP - B.2.2.1).natAbs S) (B.2.2.2.2.2.headD ivZero))).2 + cdiv (cshrS (B.2.2.2.2.1 * powCeilS rhoHi (P_ORD + 1) SI) * SI) ((P_ORD + 1) * (SI - rhoHi).natAbs)) := by
    rcases hc0_iv with ⟨h1, h2⟩
    refine ⟨?_, ?_⟩ <;> (push_cast; linarith)
  refine ⟨fun j => if j = 0 then (-2 : ℝ) * (c0Exact + errU) else (-2 : ℝ) * cjExact j, ?_, ?_⟩
  · intro j hj
    cases j with
    | zero =>
      simp only [↓reduceIte, List.getD_cons_zero]
      simpa using InIv_scaleInt (-2) hc0_err
    | succ j' =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, List.getD_cons_succ, cjExact]
      have h := hJs j' (by omega)
      simpa [show 1 + j' = j' + 1 by omega] using h
  · dsimp only
    rw [Finset.sum_range_succ']
    simp only [↓reduceIte, Nat.succ_ne_zero, pow_zero, mul_one]
    have hmul : (∑ x ∈ Finset.range P_ORD, (-2 : ℝ) * cjExact (x + 1) * u ^ (x + 1)) + (-2 : ℝ) * (c0Exact + errU) =
        (-2 : ℝ) * (c0Exact + ∑ x ∈ Finset.range P_ORD, cjExact (x + 1) * u ^ (x + 1) + errU) := by
      have hs : ∑ x ∈ Finset.range P_ORD, (-2 : ℝ) * cjExact (x + 1) * u ^ (x + 1) =
          (-2 : ℝ) * ∑ x ∈ Finset.range P_ORD, cjExact (x + 1) * u ^ (x + 1) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
      rw [hs]; ring
    have hsplit_e : c0Exact + ∑ x ∈ Finset.range P_ORD, cjExact (x + 1) * u ^ (x + 1) + errU =
        ∑ k ∈ Finset.Ico B.1 B.2.1, ∫ y, Real.log |(m + h * u) - y| * pwPiece e G k y := by
      dsimp [errU]; rw [Finset.sum_range_succ']; simp only [↓reduceIte, Nat.succ_ne_zero, pow_zero, mul_one, cjExact]; ring
    rw [hmul, hsplit_e]

end Trace86.Fmm

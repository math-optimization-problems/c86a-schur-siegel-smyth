module

public import Trace86.FmmArithSound
public import Trace86.FmmAnalytic2
public import Trace86.FmmTreeWalk
import Trace86.FmmNatFastSound2


@[expose] public section

open MeasureTheory Set Real AuxCore

namespace Trace86.Fmm

noncomputable def blockDensity (e G : ℕ → ℝ) (lo hi : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.Ico lo hi, pwPiece e G k x

noncomputable def blockEnergy (e G : ℕ → ℝ) (loA hiA loB hiB : ℕ) : ℝ :=
  ∑ k1 ∈ Finset.Ico loA hiA, ∑ k2 ∈ Finset.Ico loB hiB,
    ∫ x, (∫ y, Real.log |x - y| * pwPiece e G k2 y) * pwPiece e G k1 x

noncomputable def blockNormMoment (e G : ℕ → ℝ) (lo hi : ℕ) (m h : ℝ) (r : ℕ) : ℝ :=
  ∑ k ∈ Finset.Ico lo hi, ∫ x, ((x - m) / h) ^ r * pwPiece e G k x

theorem Ld_neg (t : ℝ) : Trace86.Ld (-t) = -Trace86.Ld t := by
  unfold Trace86.Ld
  rw [Real.log_neg_eq_log]
  ring

theorem integral_log_pwPiece_pair_symm {e G : ℕ → ℝ} {k1 k2 : ℕ}
    (h1 : e k1 < e (k1 + 1)) (h2 : e k2 < e (k2 + 1)) :
    ∫ x, (∫ y, Real.log |x - y| * pwPiece e G k2 y) * pwPiece e G k1 x =
      ∫ x, (∫ y, Real.log |x - y| * pwPiece e G k1 y) * pwPiece e G k2 x := by
  rw [integral_log_pwPiece_pair h1 h2, integral_log_pwPiece_pair h2 h1]
  have hHk : ∀ a b : ℝ, Hk (b - a) = Hk (a - b) := fun a b => by rw [← Hk_neg, neg_sub]
  have hLd : ∀ a b : ℝ, Ld (b - a) = -Ld (a - b) := fun a b => by rw [← Ld_neg, neg_sub]
  have hLk : ∀ a b : ℝ, Lk (b - a) = Lk (a - b) := fun a b => by rw [← Lk_neg, neg_sub]
  rw [hHk (e (k1 + 1)) (e (k2 + 1)), hHk (e (k1 + 1)) (e k2),
      hHk (e k1) (e (k2 + 1)), hHk (e k1) (e k2),
      hLd (e (k1 + 1)) (e (k2 + 1)), hLd (e (k1 + 1)) (e k2),
      hLd (e k1) (e (k2 + 1)), hLd (e k1) (e k2),
      hLk (e (k1 + 1)) (e (k2 + 1)), hLk (e (k1 + 1)) (e k2),
      hLk (e k1) (e (k2 + 1)), hLk (e k1) (e k2)]
  ring

theorem blockEnergy_symm {N : ℕ} {e G : ℕ → ℝ} (he : ∀ k < N, e k < e (k + 1))
    {loA hiA loB hiB : ℕ} (hA : hiA ≤ N) (hB : hiB ≤ N) :
    blockEnergy e G loA hiA loB hiB = blockEnergy e G loB hiB loA hiA := by
  unfold blockEnergy
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k2 hk2 => Finset.sum_congr rfl fun k1 hk1 => ?_
  have hk1' : k1 < N := lt_of_lt_of_le (Finset.mem_Ico.mp hk1).2 hA
  have hk2' : k2 < N := lt_of_lt_of_le (Finset.mem_Ico.mp hk2).2 hB
  exact integral_log_pwPiece_pair_symm (he k1 hk1') (he k2 hk2')

theorem blockEnergy_split_left {e G : ℕ → ℝ} {lo mid hi loB hiB : ℕ}
    (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    blockEnergy e G lo hi loB hiB =
      blockEnergy e G lo mid loB hiB + blockEnergy e G mid hi loB hiB := by
  unfold blockEnergy
  exact (Finset.sum_Ico_consecutive _ h1 h2).symm

theorem blockEnergy_split_right {e G : ℕ → ℝ} {loA hiA lo mid hi : ℕ}
    (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    blockEnergy e G loA hiA lo hi =
      blockEnergy e G loA hiA lo mid + blockEnergy e G loA hiA mid hi := by
  unfold blockEnergy
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k1 _ => (Finset.sum_Ico_consecutive _ h1 h2).symm

theorem blockEnergy_diag_split {N : ℕ} {e G : ℕ → ℝ} (he : ∀ k < N, e k < e (k + 1))
    {lo mid hi : ℕ} (h1 : lo ≤ mid) (h2 : mid ≤ hi) (hN : hi ≤ N) :
    blockEnergy e G lo hi lo hi =
      blockEnergy e G lo mid lo mid + blockEnergy e G mid hi mid hi +
        2 * blockEnergy e G lo mid mid hi := by
  rw [blockEnergy_split_left h1 h2, blockEnergy_split_right h1 h2, blockEnergy_split_right h1 h2,
      blockEnergy_symm he hN (h2.trans hN)]
  ring

theorem totalEnergy_eq_blockEnergy {N : ℕ} {e G : ℕ → ℝ} (he : ∀ k < N, e k < e (k + 1)) :
    ∫ x, (∫ y, Real.log |x - y| * pwLin N e G y) * pwLin N e G x = blockEnergy e G 0 N 0 N := by
  have hinner : ∀ x, ∫ y, Real.log |x - y| * pwLin N e G y =
      ∑ k2 ∈ Finset.range N, ∫ y, Real.log |x - y| * pwPiece e G k2 y := by
    intro x
    have hfun : (fun y => Real.log |x - y| * pwLin N e G y) =
        fun y => ∑ k2 ∈ Finset.range N, Real.log |x - y| * pwPiece e G k2 y := by
      funext y; rw [pwLin_eq_sum_pwPiece, Finset.mul_sum]
    rw [hfun, integral_finsetSum]
    intro k2 hk2
    have hlog : (fun y => Real.log |x - y| * pwPiece e G k2 y) =
        fun y => Real.log (y - x) * pwPiece e G k2 y := by
      funext y; rw [Real.log_abs, ← Real.log_neg_eq_log, neg_sub]
    rw [hlog, mul_pwPiece_eq_indicator]
    exact (integrable_indicator_iff measurableSet_Ico).mpr
      ((intervalIntegrable_iff_integrableOn_Ico_of_le (he k2 (Finset.mem_range.mp hk2)).le).mp
        ((intervalIntegrable_log_sub x _ _).mul_continuousOn (continuous_pwAff e G k2).continuousOn))
  have houter : (fun x => (∫ y, Real.log |x - y| * pwLin N e G y) * pwLin N e G x) =
      fun x => ∑ k1 ∈ Finset.range N, ∑ k2 ∈ Finset.range N,
        (∫ y, Real.log |x - y| * pwPiece e G k2 y) * pwPiece e G k1 x := by
    funext x
    rw [hinner x, pwLin_eq_sum_pwPiece, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k1 _ => by rw [Finset.mul_sum]
  have hint_pair : ∀ k1 ∈ Finset.range N, ∀ k2 ∈ Finset.range N,
      Integrable (fun x => (∫ y, Real.log |x - y| * pwPiece e G k2 y) * pwPiece e G k1 x) := by
    intro k1 hk1 k2 hk2
    have h2 := he k2 (Finset.mem_range.mp hk2)
    have hfun : (fun x => (∫ y, Real.log |x - y| * pwPiece e G k2 y) * pwPiece e G k1 x) =
        fun x => G k2 * (Hd (x - e k2) * pwPiece e G k1 x) -
          G (k2 + 1) * (Hd (x - e (k2 + 1)) * pwPiece e G k1 x) +
          slope e G k2 * (Hk (x - e k2) * pwPiece e G k1 x - Hk (x - e (k2 + 1)) * pwPiece e G k1 x) := by
      funext x; rw [integral_log_mul_pwPiece h2 x]; ring
    rw [hfun]
    have hHd : ∀ c, Integrable (fun x => Hd (x - c) * pwPiece e G k1 x) := fun c => by
      rw [mul_pwPiece_eq_indicator]
      exact (integrable_indicator_iff measurableSet_Ico).mpr
        (((continuous_Hd.comp (continuous_id.sub continuous_const)).mul (continuous_pwAff e G k1)).integrableOn_Icc.mono_set Ico_subset_Icc_self)
    have hHk : ∀ c, Integrable (fun x => Hk (x - c) * pwPiece e G k1 x) := fun c => by
      rw [mul_pwPiece_eq_indicator]
      exact (integrable_indicator_iff measurableSet_Ico).mpr
        (((continuous_Hk.comp (continuous_id.sub continuous_const)).mul (continuous_pwAff e G k1)).integrableOn_Icc.mono_set Ico_subset_Icc_self)
    exact (((hHd _).const_mul _).sub ((hHd _).const_mul _)).add (((hHk _).sub (hHk _)).const_mul _)
  rw [houter, integral_finsetSum _ fun k1 hk1 => integrable_finsetSum _ fun k2 hk2 => hint_pair k1 hk1 k2 hk2]
  unfold blockEnergy
  rw [Nat.Ico_zero_eq_range]
  refine Finset.sum_congr rfl fun k1 hk1 => integral_finsetSum _ fun k2 hk2 => hint_pair k1 hk1 k2 hk2

def NodeValid (N : ℕ) (e G : ℕ → ℝ) (nd : NodeData) : Prop :=
  let lo := nd.1
  let hi := nd.2.1
  let m := (nd.2.2.1 : ℝ) / (S : ℝ)
  let h := (nd.2.2.2.1 : ℝ) / (S : ℝ)
  let wHi := nd.2.2.2.2.1
  let M := nd.2.2.2.2.2
  lo < hi ∧ hi ≤ N ∧ 0 < nd.2.2.2.1 ∧
    m - h ≤ e lo ∧ e hi ≤ m + h ∧
    M.length = P_ORD + 1 ∧
    (∀ r ≤ P_ORD, InIv (blockNormMoment e G lo hi m h r) (M.getD r ivZero)) ∧
    (S : ℝ) * (∑ k ∈ Finset.Ico lo hi, ∫ x, pwPiece e G k x) ≤ (wHi : ℝ) ∧
    0 ≤ wHi

def DataValid (N : ℕ) (e G : ℕ → ℝ) (getKnot : Nat → Int) (getHeight getSlope : Nat → Iv) : Prop :=
  (∀ k < N, e k < e (k + 1)) ∧
  (∀ k ≤ N, 0 ≤ G k) ∧
  G 0 = 0 ∧ G N = 0 ∧
  (∀ k ≤ N, e k = (getKnot k : ℝ) / (S : ℝ)) ∧
  (∀ k ≤ N, 0 ≤ getKnot k ∧ getKnot k ≤ 8 * SI) ∧
  (∀ k ≤ N, InIv (G k) (getHeight k)) ∧
  (∀ k < N, InIv (Trace86.slope e G k) (getSlope k))

theorem InIv_contains {x : ℝ} {outer inner : Iv}
    (hsub : ivContains outer inner = true) (hin : InIv x inner) : InIv x outer := by
  simp only [ivContains, Bool.and_eq_true, decide_eq_true_eq] at hsub
  have h1 : (outer.1 : ℝ) ≤ (inner.1 : ℝ) := by exact_mod_cast hsub.1
  have h2 : (inner.2 : ℝ) ≤ (outer.2 : ℝ) := by exact_mod_cast hsub.2
  exact ⟨h1.trans hin.1, hin.2.trans h2⟩

theorem evalSegPair_sound {N : ℕ} {e G : ℕ → ℝ} {getKnot : Nat → Int} {getHeight getSlope : Nat → Iv}
    (hD : DataValid N e G getKnot getHeight getSlope) {k1 k2 : ℕ} (hk1 : k1 < N) (hk2 : k2 < N) :
    InIv (∫ x, (∫ y, Real.log |x - y| * pwPiece e G k2 y) * pwPiece e G k1 x)
      (evalSegPair getKnot getHeight getSlope k1 k2) := by
  obtain ⟨he, _, _, _, heq, hkb, hGiv, hSiv⟩ := hD
  rw [integral_log_pwPiece_pair (he k1 hk1) (he k2 hk2)]
  have hlogDiff : ∀ i j, i ≤ N → j ≤ N → getKnot i - getKnot j ≠ 0 →
      InIv (Real.log |((getKnot i - getKnot j : Int) : ℝ) / (S : ℝ)|)
        (ivLogRat (getKnot i - getKnot j).natAbs S) := by
    intro i j hi hj hne
    have hpos : 0 < (getKnot i - getKnot j).natAbs := Int.natAbs_pos.mpr hne
    have habs_le : (getKnot i - getKnot j).natAbs ≤ 8 * S := by
      have hi' := hkb i hi; have hj' := hkb j hj
      have h1 : -(8 * SI) ≤ getKnot i - getKnot j := by linarith
      have h2 : getKnot i - getKnot j ≤ 8 * SI := by linarith
      have hnat : ((getKnot i - getKnot j).natAbs : Int) ≤ 8 * SI := by omega
      exact Int.ofNat_le.mp (show ((getKnot i - getKnot j).natAbs : Int) ≤ ((8 * S : Nat) : Int) by
        change ((getKnot i - getKnot j).natAbs : Int) ≤ 8 * SI; exact hnat)
    have hlt1 : (getKnot i - getKnot j).natAbs < S * 2 ^ 128 := by
      have hS := S_pos
      have : 8 < 2 ^ 128 := by decide
      nlinarith
    have hlt2 : S ≤ (getKnot i - getKnot j).natAbs * 2 ^ 128 := by
      have hS128 : S ≤ 2 ^ 128 := by decide
      nlinarith
    have heq_abs : |((getKnot i - getKnot j : Int) : ℝ) / (S : ℝ)| =
        ((getKnot i - getKnot j).natAbs : ℝ) / (S : ℝ) := by
      rw [abs_div, abs_of_pos Sr_pos]; simp
    rw [heq_abs]
    exact InIv_logRat hpos S_pos hlt1 hlt2
  unfold evalSegPair
  dsimp only
  have hdiff_eq : ∀ i j, i ≤ N → j ≤ N → e i - e j = ((getKnot i - getKnot j : Int) : ℝ) / (S : ℝ) := by
    intro i j hi hj; rw [heq i hi, heq j hj]; push_cast; ring
  rw [hdiff_eq (k1 + 1) k2 hk1 hk2.le, hdiff_eq k1 k2 hk1.le hk2.le,
      hdiff_eq (k1 + 1) (k2 + 1) hk1 hk2, hdiff_eq k1 (k2 + 1) hk1.le hk2]
  have hlg_bA : getKnot (k1 + 1) - getKnot k2 ≠ 0 →
      InIv (Real.log |((getKnot (k1 + 1) - getKnot k2 : Int) : ℝ) / (S : ℝ)|)
        (if (getKnot (k1 + 1) - getKnot k2 == 0) = true then ivZero
         else ivLogRat (getKnot (k1 + 1) - getKnot k2).natAbs S) := by
    intro hne; rw [ite_eq_right (by simp [hne])]; exact hlogDiff (k1 + 1) k2 hk1 hk2.le hne
  have hlg_aA : getKnot k1 - getKnot k2 ≠ 0 →
      InIv (Real.log |((getKnot k1 - getKnot k2 : Int) : ℝ) / (S : ℝ)|)
        (if (getKnot k1 - getKnot k2 == 0) = true then ivZero
         else ivLogRat (getKnot k1 - getKnot k2).natAbs S) := by
    intro hne; rw [ite_eq_right (by simp [hne])]; exact hlogDiff k1 k2 hk1.le hk2.le hne
  have hlg_bB : getKnot (k1 + 1) - getKnot (k2 + 1) ≠ 0 →
      InIv (Real.log |((getKnot (k1 + 1) - getKnot (k2 + 1) : Int) : ℝ) / (S : ℝ)|)
        (if (getKnot (k1 + 1) - getKnot (k2 + 1) == 0) = true then ivZero
         else if ((getKnot (k1 + 1) - getKnot (k2 + 1)).natAbs == (getKnot (k1 + 1) - getKnot k2).natAbs) = true then
           (if (getKnot (k1 + 1) - getKnot k2 == 0) = true then ivZero else ivLogRat (getKnot (k1 + 1) - getKnot k2).natAbs S)
         else if ((getKnot (k1 + 1) - getKnot (k2 + 1)).natAbs == (getKnot k1 - getKnot k2).natAbs) = true then
           (if (getKnot k1 - getKnot k2 == 0) = true then ivZero else ivLogRat (getKnot k1 - getKnot k2).natAbs S)
         else ivLogRat (getKnot (k1 + 1) - getKnot (k2 + 1)).natAbs S) := by
    intro hne
    rw [ite_eq_right (by simp [hne])]
    have hlog_eq : ∀ a b : Int, a.natAbs = b.natAbs →
        Real.log |(a : ℝ) / (S : ℝ)| = Real.log |(b : ℝ) / (S : ℝ)| := by
      intro a b hab
      rw [abs_div, abs_div, abs_of_pos Sr_pos]
      have : |(a : ℝ)| = |(b : ℝ)| := by
        rw [← Int.cast_abs, ← Int.cast_abs, ← Int.natCast_natAbs, ← Int.natCast_natAbs, hab]
      rw [this]
    split_ifs with h1' h2' h3' h4'
    · exfalso; simp only [beq_iff_eq] at h1' h2'; omega
    · simp only [beq_iff_eq] at h1'; rw [hlog_eq _ _ h1']; exact hlogDiff (k1 + 1) k2 hk1 hk2.le (by omega)
    · exfalso; simp only [beq_iff_eq] at h3' h4'; omega
    · simp only [beq_iff_eq] at h3'; rw [hlog_eq _ _ h3']; exact hlogDiff k1 k2 hk1.le hk2.le (by omega)
    · exact hlogDiff (k1 + 1) (k2 + 1) hk1 hk2 hne
  have hlg_aB : getKnot k1 - getKnot (k2 + 1) ≠ 0 →
      InIv (Real.log |((getKnot k1 - getKnot (k2 + 1) : Int) : ℝ) / (S : ℝ)|)
        (if (getKnot k1 - getKnot (k2 + 1) == 0) = true then ivZero
         else if ((getKnot k1 - getKnot (k2 + 1)).natAbs == (getKnot (k1 + 1) - getKnot k2).natAbs) = true then
           (if (getKnot (k1 + 1) - getKnot k2 == 0) = true then ivZero else ivLogRat (getKnot (k1 + 1) - getKnot k2).natAbs S)
         else if ((getKnot k1 - getKnot (k2 + 1)).natAbs == (getKnot k1 - getKnot k2).natAbs) = true then
           (if (getKnot k1 - getKnot k2 == 0) = true then ivZero else ivLogRat (getKnot k1 - getKnot k2).natAbs S)
         else if ((getKnot k1 - getKnot (k2 + 1)).natAbs == (getKnot (k1 + 1) - getKnot (k2 + 1)).natAbs) = true then
           (if (getKnot (k1 + 1) - getKnot (k2 + 1) == 0) = true then ivZero
            else if ((getKnot (k1 + 1) - getKnot (k2 + 1)).natAbs == (getKnot (k1 + 1) - getKnot k2).natAbs) = true then
              (if (getKnot (k1 + 1) - getKnot k2 == 0) = true then ivZero else ivLogRat (getKnot (k1 + 1) - getKnot k2).natAbs S)
            else if ((getKnot (k1 + 1) - getKnot (k2 + 1)).natAbs == (getKnot k1 - getKnot k2).natAbs) = true then
              (if (getKnot k1 - getKnot k2 == 0) = true then ivZero else ivLogRat (getKnot k1 - getKnot k2).natAbs S)
            else ivLogRat (getKnot (k1 + 1) - getKnot (k2 + 1)).natAbs S)
         else ivLogRat (getKnot k1 - getKnot (k2 + 1)).natAbs S) := by
    intro hne
    rw [ite_eq_right (by simp [hne])]
    have hlog_eq : ∀ a b : Int, a.natAbs = b.natAbs →
        Real.log |(a : ℝ) / (S : ℝ)| = Real.log |(b : ℝ) / (S : ℝ)| := by
      intro a b hab
      rw [abs_div, abs_div, abs_of_pos Sr_pos]
      have : |(a : ℝ)| = |(b : ℝ)| := by
        rw [← Int.cast_abs, ← Int.cast_abs, ← Int.natCast_natAbs, ← Int.natCast_natAbs, hab]
      rw [this]
    by_cases h1' : ((getKnot k1 - getKnot (k2 + 1)).natAbs == (getKnot (k1 + 1) - getKnot k2).natAbs) = true
    · rw [ite_eq_left h1']
      simp only [beq_iff_eq] at h1'
      rw [hlog_eq _ _ h1']
      exact hlg_bA (by omega)
    · rw [ite_eq_right h1']
      by_cases h3' : ((getKnot k1 - getKnot (k2 + 1)).natAbs == (getKnot k1 - getKnot k2).natAbs) = true
      · rw [ite_eq_left h3']
        simp only [beq_iff_eq] at h3'
        rw [hlog_eq _ _ h3']
        exact hlg_aA (by omega)
      · rw [ite_eq_right h3']
        by_cases h5' : ((getKnot k1 - getKnot (k2 + 1)).natAbs == (getKnot (k1 + 1) - getKnot (k2 + 1)).natAbs) = true
        · rw [ite_eq_left h5']
          simp only [beq_iff_eq] at h5'
          rw [hlog_eq _ _ h5']
          exact hlg_bB (by omega)
        · rw [ite_eq_right h5']
          exact hlogDiff k1 (k2 + 1) hk1.le hk2 hne
  exact InIv_add
    (InIv_sub
      (InIv_mul (hGiv k2 hk2.le)
        (InIv_sub
          (InIv_sub (InIv_mul (hGiv (k1 + 1) hk1) (InIv_HkWithLog hlg_bA))
                    (InIv_mul (hSiv k1 hk1) (InIv_LdWithLog hlg_bA)))
          (InIv_sub (InIv_mul (hGiv k1 hk1.le) (InIv_HkWithLog hlg_aA))
                    (InIv_mul (hSiv k1 hk1) (InIv_LdWithLog hlg_aA)))))
      (InIv_mul (hGiv (k2 + 1) hk2)
        (InIv_sub
          (InIv_sub (InIv_mul (hGiv (k1 + 1) hk1) (InIv_HkWithLog hlg_bB))
                    (InIv_mul (hSiv k1 hk1) (InIv_LdWithLog hlg_bB)))
          (InIv_sub (InIv_mul (hGiv k1 hk1.le) (InIv_HkWithLog hlg_aB))
                    (InIv_mul (hSiv k1 hk1) (InIv_LdWithLog hlg_aB))))))
    (InIv_mul (hSiv k2 hk2)
      (InIv_sub
        (InIv_sub
          (InIv_sub (InIv_mul (hGiv (k1 + 1) hk1) (InIv_LdWithLog hlg_bA))
                    (InIv_mul (hSiv k1 hk1) (InIv_LkWithLog hlg_bA)))
          (InIv_sub (InIv_mul (hGiv k1 hk1.le) (InIv_LdWithLog hlg_aA))
                    (InIv_mul (hSiv k1 hk1) (InIv_LkWithLog hlg_aA))))
        (InIv_sub
          (InIv_sub (InIv_mul (hGiv (k1 + 1) hk1) (InIv_LdWithLog hlg_bB))
                    (InIv_mul (hSiv k1 hk1) (InIv_LkWithLog hlg_bB)))
          (InIv_sub (InIv_mul (hGiv k1 hk1.le) (InIv_LdWithLog hlg_aB))
                    (InIv_mul (hSiv k1 hk1) (InIv_LkWithLog hlg_aB))))))

end Trace86.Fmm

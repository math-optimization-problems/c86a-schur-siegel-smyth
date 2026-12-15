module

public import Trace86.FmmEnergyStep3
public import Trace86.FmmEnergySound2
public import Trace86.FmmPureNatSound2
public import Trace86.FmmPanelStep2L2LSound

@[expose] public section

open MeasureTheory Set Real AuxCore

namespace Trace86.Fmm

private lemma ivMul_ivZero (x : Iv) : ivMul x ivZero = ivZero := by
  rcases x with ⟨a, b⟩
  have hSm1 : Nat.div Sm1 S = 0 := by decide
  have h0 : Nat.div 0 S = 0 := by decide
  have hf0 : fshrS (min4 0 0 0 0) = 0 := by decide
  have hc0 : cshrS (max4 0 0 0 0) = 0 := by decide
  have hnm0 : ∀ n : Nat, Nat.mul n 0 = 0 := Nat.mul_zero
  have hna0 : ∀ n : Nat, Nat.add 0 n = n := Nat.zero_add
  have him0 : ∀ z : Int, Int.mul z 0 = 0 := Int.mul_zero
  have hnn0 : Int.negOfNat 0 = 0 := rfl
  have hon0 : Int.ofNat 0 = 0 := rfl
  cases a with
  | ofNat a1 =>
    cases b with
    | ofNat b1 => unfold ivMul ivZero; dsimp only; simp only [hnm0, hna0, h0, hSm1, hon0]
    | negSucc b1 => unfold ivMul ivZero; dsimp only; simp only [him0, hf0, hc0]
  | negSucc a1 =>
    cases b with
    | ofNat b1 => unfold ivMul ivZero; dsimp only; simp only [hnm0, hna0, hSm1, hnn0, hon0]
    | negSucc b1 => unfold ivMul ivZero; dsimp only; simp only [hnm0, hna0, h0, hSm1, hnn0]

private lemma ivNeg_ivZero : ivNeg ivZero = ivZero := rfl

private lemma ivSub_ivZero_left (x : Iv) : ivSub ivZero x = ivNeg x := by
  rcases x with ⟨a, b⟩
  exact Prod.ext (Int.zero_sub b) (Int.zero_sub a)

theorem evalSegAdjNat_eq (getKnot : Nat → Int) (getHeight getSlope : Nat → Iv) (k1 : Nat) :
    evalSegAdjNat getKnot getHeight getSlope k1 =
      evalSegPairNat getKnot getHeight getSlope k1 (Nat.add k1 1) := by
  unfold evalSegAdjNat evalSegPairNat
  have hne : Nat.beq k1 (Nat.add k1 1) = false := by
    cases h : Nat.beq k1 (Nat.add k1 1) with
    | false => rfl
    | true => have h' : k1 = k1 + 1 := Nat.eq_of_beq_eq_true h; omega
  rw [hne]; dsimp only
  have hsub0 : Int.sub (getKnot (Nat.add k1 1)) (getKnot (Nat.add k1 1)) = 0 := Int.sub_self _
  have hna0 : (0 : Int).natAbs = 0 := rfl
  have hbeq00 : Nat.beq 0 0 = true := rfl
  have htrip0 : evalSegTripletBiased 0 (0, 0) = (ivZero, ivZero, ivZero) := rfl
  rw [hsub0]
  simp only [hna0, hbeq00, htrip0, ivMul_ivZero, ivSub_ivZero_left, ivNeg_ivZero]
  cases Nat.beq (Int.sub (getKnot (Nat.add k1 1)) (getKnot (Nat.add (Nat.add k1 1) 1))).natAbs 0 <;>
  cases Nat.beq (Int.sub (getKnot k1) (getKnot (Nat.add (Nat.add k1 1) 1))).natAbs 0 <;>
  rfl

theorem evalSegPairFast3_eq (getKnot : Nat → Int) (getHeight getSlope : Nat → Iv) (k1 k2 : Nat) :
    evalSegPairFast3 getKnot getHeight getSlope k1 k2 =
      evalSegPairNat getKnot getHeight getSlope k1 k2 := by
  unfold evalSegPairFast3
  cases h : Nat.beq k2 (Nat.add k1 1) with
  | false => rfl
  | true => rw [Nat.eq_of_beq_eq_true h, evalSegAdjNat_eq]

theorem blockNormMoment_abs_le_w {N : ℕ} {e G : ℕ → ℝ} {getKnot : Nat → Int} {getHeight getSlope : Nat → Iv}
    (hD : DataValid N e G getKnot getHeight getSlope) {A : NodeData} (hA : NodeValid N e G A) (r : ℕ) :
    |blockNormMoment e G A.1 A.2.1 ((A.2.2.1 : ℝ) / S) ((A.2.2.2.1 : ℝ) / S) r| ≤
      (A.2.2.2.2.1 : ℝ) / S := by
  obtain ⟨he, hG, _, _, _, _, _, _⟩ := hD
  obtain ⟨hAlo, hAhi, hAhPos, hAmL, hAmR, _, _, hAw, _⟩ := hA
  set mA : ℝ := (A.2.2.1 : ℝ) / S; set hA_r : ℝ := (A.2.2.2.1 : ℝ) / S
  have hhA_pos : 0 < hA_r := div_pos (by exact_mod_cast hAhPos) Sr_pos
  have hpiece : ∀ k ∈ Finset.Ico A.1 A.2.1,
      |∫ x, ((x - mA) / hA_r) ^ r * pwPiece e G k x| ≤ ∫ x, pwPiece e G k x := by
    intro k hk
    have hk' := Finset.mem_Ico.mp hk
    have hkN : k < N := lt_of_lt_of_le hk'.2 hAhi
    have hpw : ∀ x, 0 ≤ pwPiece e G k x := fun x => pwPiece_nonneg (hG k hkN.le) (hG (k + 1) hkN) x
    have hint : Integrable (fun x => ((x - mA) / hA_r) ^ r * pwPiece e G k x) := by
      have hmul : (fun x => ((x - mA) / hA_r) ^ r * pwPiece e G k x) =
          Set.indicator (Set.Ico (e k) (e (k + 1))) (fun x => ((x - mA) / hA_r) ^ r * pwAff e G k x) := by
        funext x; unfold pwPiece pwAff
        by_cases hy : e k ≤ x ∧ x < e (k + 1)
        · rw [ite_eq_left hy, Set.indicator_of_mem (Set.mem_Ico.mpr hy)]
        · rw [ite_eq_right hy, Set.indicator_of_notMem (fun h' => hy (Set.mem_Ico.mp h')), mul_zero]
      rw [hmul]
      exact (integrable_indicator_iff measurableSet_Ico).mpr
        ((((continuous_id.sub continuous_const).div_const hA_r).pow r |>.mul (continuous_pwAff e G k)).integrableOn_Icc.mono_set Ico_subset_Icc_self)
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans (integral_mono hint.norm (integrable_pwPiece e G k) fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (hpw x)]
    by_cases hx : pwPiece e G k x = 0
    · rw [hx, mul_zero]
    · have hmem : e k ≤ x ∧ x < e (k + 1) := by by_contra hc; apply hx; unfold pwPiece; rw [ite_eq_right hc]
      have hlo_e := nodes_mono he hk'.1 hkN.le
      have hhi_e := nodes_mono he hk'.2 hAhi
      have hu : |(x - mA) / hA_r| ≤ 1 := by
        rw [abs_div, abs_of_pos hhA_pos, div_le_one hhA_pos, abs_le]; exact ⟨by linarith, by linarith⟩
      exact mul_le_of_le_one_left (hpw x) (pow_le_one₀ (abs_nonneg _) hu)
  have hsum : |blockNormMoment e G A.1 A.2.1 mA hA_r r| ≤ ∑ k ∈ Finset.Ico A.1 A.2.1, ∫ x, pwPiece e G k x :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hpiece)
  exact hsum.trans ((le_div_iff₀ Sr_pos).mpr (by linarith))

private theorem log_abs_sub_norm_taylor_even {mA hA mB hB u v : ℝ}
    (hhA : 0 ≤ hA) (hhB : 0 ≤ hB) (hu : |u| ≤ 1) (hv : |v| ≤ 1)
    (hd : mA - mB ≠ 0) (hρ1 : (hA + hB) / |mA - mB| < 1) (m P : ℕ) (h2m : 2 * m ≤ P + 1) :
    let d := mA - mB
    let α := hA / d
    let β := -hB / d
    let ρ := (hA + hB) / |d|
    |Real.log |(mA + hA * u) - (mB + hB * v)| -
      (Real.log |d| + ∑ k ∈ Finset.range P, (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) *
        ∑ r ∈ Finset.range (k + 2), ((Nat.choose (k + 1) r : ℕ) : ℝ) * (α * u) ^ r * (β * v) ^ (k + 1 - r))| ≤
      (ρ ^ (P + 1 - 2 * m) / (((P + 1 : ℕ) : ℝ) * (1 - ρ))) * (α * u + β * v) ^ (2 * m) := by
  intro d α β ρ
  set z := α * u + β * v
  have hd_pos : 0 < |d| := abs_pos.mpr hd
  have hz_le : |z| ≤ ρ := by
    have h1 : |α * u| ≤ hA / |d| := by
      dsimp [α]; rw [abs_mul, abs_div, abs_of_nonneg hhA]; exact mul_le_of_le_one_right (div_nonneg hhA hd_pos.le) hu
    have h2 : |β * v| ≤ hB / |d| := by
      dsimp [β]; rw [abs_mul, abs_div, abs_neg, abs_of_nonneg hhB]; exact mul_le_of_le_one_right (div_nonneg hhB hd_pos.le) hv
    calc |z| ≤ |α * u| + |β * v| := abs_add_le _ _
      _ ≤ hA / |d| + hB / |d| := add_le_add h1 h2
      _ = ρ := by dsimp [ρ]; rw [add_div]
  have h1z_pos : 0 < 1 + z := by linarith [(abs_le.mp hz_le).1]
  have hfac : (mA + hA * u) - (mB + hB * v) = d * (1 + z) := by
    dsimp [z, α, β, d]; field_simp [hd]; ring
  have hlog : Real.log |(mA + hA * u) - (mB + hB * v)| = Real.log |d| + Real.log (1 + z) := by
    rw [hfac, abs_mul, abs_of_pos h1z_pos, Real.log_mul hd_pos.ne' h1z_pos.ne']
  have hsum_eq : ∑ k ∈ Finset.range P, (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) *
      ∑ r ∈ Finset.range (k + 2), ((Nat.choose (k + 1) r : ℕ) : ℝ) * (α * u) ^ r * (β * v) ^ (k + 1 - r) =
      ∑ k ∈ Finset.range P, (-1 : ℝ) ^ k * z ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    have hbin : z ^ (k + 1) = ∑ r ∈ Finset.range (k + 2), ((Nat.choose (k + 1) r : ℕ) : ℝ) * (α * u) ^ r * (β * v) ^ (k + 1 - r) := by
      dsimp [z]; rw [add_pow]; refine Finset.sum_congr rfl fun r _ => by ring
    rw [hbin]; ring
  rw [hlog, hsum_eq,
      show Real.log |d| + Real.log (1 + z) -
          (Real.log |d| + ∑ k ∈ Finset.range P, (-1 : ℝ) ^ k * z ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) =
        Real.log (1 + z) - ∑ k ∈ Finset.range P, (-1 : ℝ) ^ k * z ^ (k + 1) / ((k + 1 : ℕ) : ℝ) by ring]
  have htb := log_one_add_taylor_bound (abs_nonneg z) (lt_of_le_of_lt hz_le hρ1) le_rfl P
  refine htb.trans ?_
  have hze : 0 ≤ z ^ (2 * m) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg z) m
  have hpow_le : |z| ^ (P + 1) ≤ ρ ^ (P + 1 - 2 * m) * z ^ (2 * m) := by
    have h1 : |z| ^ (P + 1) = |z| ^ (P + 1 - 2 * m) * z ^ (2 * m) := by
      have hev : |z| ^ (2 * m) = z ^ (2 * m) := by rw [pow_mul, pow_mul, sq_abs]
      rw [← hev, ← pow_add, Nat.sub_add_cancel h2m]
    rw [h1]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg z) hz_le _) hze
  have h1r : 0 < 1 - ρ := by linarith
  have h1z : 1 - ρ ≤ 1 - |z| := by linarith
  have hPpos : (0 : ℝ) < ((P + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos P)
  rw [← mul_div_right_comm]
  exact div_le_div₀ (mul_nonneg (pow_nonneg (le_trans (abs_nonneg z) hz_le) _) hze)
    hpow_le (mul_pos hPpos h1r) (mul_le_mul_of_nonneg_left h1z hPpos.le)

theorem evalM2LEnergy_analytic_err_even (m P : ℕ) (h2m : 2 * m ≤ P + 1)
    {N : ℕ} {e G : ℕ → ℝ} {getKnot : Nat → Int} {getHeight getSlope : Nat → Iv}
    (hD : DataValid N e G getKnot getHeight getSlope)
    {A B : NodeData} (hA : NodeValid N e G A) (hB : NodeValid N e G B)
    (hsep : (A.2.2.2.1 + B.2.2.2.1).natAbs < (A.2.2.1 - B.2.2.1).natAbs) :
    let mA : ℝ := (A.2.2.1 : ℝ) / (S : ℝ)
    let hA_r : ℝ := (A.2.2.2.1 : ℝ) / (S : ℝ)
    let mB : ℝ := (B.2.2.1 : ℝ) / (S : ℝ)
    let hB_r : ℝ := (B.2.2.2.1 : ℝ) / (S : ℝ)
    let d : ℝ := mA - mB
    let α : ℝ := hA_r / d
    let β : ℝ := -hB_r / d
    let ρ : ℝ := (hA_r + hB_r) / |d|
    let T : ℝ := blockNormMoment e G A.1 A.2.1 mA hA_r 0 * blockNormMoment e G B.1 B.2.1 mB hB_r 0 * Real.log |d| +
        ∑ k ∈ Finset.range P, (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) *
          ∑ r ∈ Finset.range (k + 2), ((Nat.choose (k + 1) r : ℕ) : ℝ) *
            ((α ^ r * blockNormMoment e G A.1 A.2.1 mA hA_r r) *
             (β ^ (k + 1 - r) * blockNormMoment e G B.1 B.2.1 mB hB_r (k + 1 - r)))
    |blockEnergy e G A.1 A.2.1 B.1 B.2.1 - T| ≤
      (ρ ^ (P + 1 - 2 * m) / (((P + 1 : ℕ) : ℝ) * (1 - ρ))) *
        ∑ r ∈ Finset.range (2 * m + 1), ((Nat.choose (2 * m) r : ℕ) : ℝ) *
          ((|α| ^ r * |blockNormMoment e G A.1 A.2.1 mA hA_r r|) *
           (|β| ^ (2 * m - r) * |blockNormMoment e G B.1 B.2.1 mB hB_r (2 * m - r)|)) := by
  intro mA hA_r mB hB_r d α β ρ T
  obtain ⟨he, hG, _, _, _, _, _, _⟩ := hD
  obtain ⟨hAlo, hAhi, hAhPos, hAmL, hAmR, _, _, _, _⟩ := hA
  obtain ⟨hBlo, hBhi, hBhPos, hBmL, hBmR, _, _, _, _⟩ := hB
  have hadPos : 0 < (A.2.2.1 - B.2.2.1).natAbs := by omega
  have hhA_pos : 0 < hA_r := div_pos (by exact_mod_cast hAhPos) Sr_pos
  have hhB_pos : 0 < hB_r := div_pos (by exact_mod_cast hBhPos) Sr_pos
  have hd_eq : d = ((A.2.2.1 - B.2.2.1 : Int) : ℝ) / (S : ℝ) := by dsimp [d, mA, mB]; push_cast; ring
  have hd_abs : |d| = ((A.2.2.1 - B.2.2.1).natAbs : ℝ) / (S : ℝ) := by
    rw [hd_eq, abs_div, abs_of_pos Sr_pos]; simp
  have hd_ne : d ≠ 0 := by
    intro h0; have : |d| = 0 := by rw [h0, abs_zero]
    rw [hd_abs] at this
    have : (0 : ℝ) < ((A.2.2.1 - B.2.2.1).natAbs : ℝ) / (S : ℝ) := div_pos (by exact_mod_cast hadPos) Sr_pos
    linarith
  have hρ1 : ρ < 1 := by
    have hnat_sum : ((A.2.2.2.1 + B.2.2.2.1).natAbs : Int) = A.2.2.2.1 + B.2.2.2.1 := by omega
    have hgtR : (A.2.2.2.1 : ℝ) + B.2.2.2.1 < ((A.2.2.1 - B.2.2.1).natAbs : ℝ) := by
      have hZ : ((A.2.2.2.1 + B.2.2.2.1).natAbs : Int) < ((A.2.2.1 - B.2.2.1).natAbs : Int) := by exact_mod_cast hsep
      rw [hnat_sum] at hZ
      have hR : ((A.2.2.2.1 + B.2.2.2.1 : Int) : ℝ) < (((A.2.2.1 - B.2.2.1).natAbs : Int) : ℝ) := Int.cast_lt.mpr hZ
      rwa [Int.cast_natCast, Int.cast_add] at hR
    dsimp [ρ, hA_r, hB_r]
    rw [hd_abs, ← add_div, div_div_div_cancel_right₀ Sr_pos.ne', div_lt_one (by exact_mod_cast hadPos : (0 : ℝ) < _)]
    exact hgtR
  have hρ0 : 0 ≤ ρ := div_nonneg (by linarith) (abs_nonneg d)
  set C : ℝ := ρ ^ (P + 1 - 2 * m) / (((P + 1 : ℕ) : ℝ) * (1 - ρ))
  have hC0 : 0 ≤ C := div_nonneg (pow_nonneg hρ0 _) (mul_nonneg (by positivity) (by linarith))
  set Ptay : ℝ → ℝ → ℝ := fun x y => Real.log |d| +
    ∑ k ∈ Finset.range P, (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) *
      ∑ r ∈ Finset.range (k + 2), ((Nat.choose (k + 1) r : ℕ) : ℝ) *
        (α * ((x - mA) / hA_r)) ^ r * (β * ((y - mB) / hB_r)) ^ (k + 1 - r)
  set Qm : ℝ → ℝ → ℝ := fun x y =>
    (α * ((x - mA) / hA_r) + β * ((y - mB) / hB_r)) ^ (2 * m)
  have mul_pw : ∀ (f : ℝ → ℝ) (k : ℕ),
      (fun y => f y * pwPiece e G k y) = Set.indicator (Set.Ico (e k) (e (k + 1))) (fun y => f y * pwAff e G k y) := by
    intro f k; funext y; unfold pwPiece pwAff
    by_cases hy : e k ≤ y ∧ y < e (k + 1)
    · rw [ite_eq_left hy, Set.indicator_of_mem (Set.mem_Ico.mpr hy)]
    · rw [ite_eq_right hy, Set.indicator_of_notMem (fun h' => hy (Set.mem_Ico.mp h')), mul_zero]
  have hpi : ∀ (m0 h0 : ℝ) (k n : ℕ), Integrable (fun z => ((z - m0) / h0) ^ n * pwPiece e G k z) := fun m0 h0 k n => by
    rw [mul_pw]
    exact (integrable_indicator_iff measurableSet_Ico).mpr
      ((((continuous_id.sub continuous_const).div_const h0).pow n |>.mul (continuous_pwAff e G k)).integrableOn_Icc.mono_set Ico_subset_Icc_self)
  have hpair_diff : ∀ k1 ∈ Finset.Ico A.1 A.2.1, ∀ k2 ∈ Finset.Ico B.1 B.2.1,
      |(∫ x, (∫ y, Real.log |x - y| * pwPiece e G k2 y) * pwPiece e G k1 x) -
        (∫ x, (∫ y, Ptay x y * pwPiece e G k2 y) * pwPiece e G k1 x)| ≤
        C * ∫ x, (∫ y, Qm x y * pwPiece e G k2 y) * pwPiece e G k1 x := by
    intro k1 hk1 k2 hk2
    have hk1' := Finset.mem_Ico.mp hk1; have hk2' := Finset.mem_Ico.mp hk2
    have hk1N : k1 < N := lt_of_lt_of_le hk1'.2 hAhi; have hk2N : k2 < N := lt_of_lt_of_le hk2'.2 hBhi
    have hpw1 : ∀ x, 0 ≤ pwPiece e G k1 x := fun x => pwPiece_nonneg (hG k1 hk1N.le) (hG (k1 + 1) hk1N) x
    have hpw2 : ∀ y, 0 ≤ pwPiece e G k2 y := fun y => pwPiece_nonneg (hG k2 hk2N.le) (hG (k2 + 1) hk2N) y
    have hpoint : ∀ x y, pwPiece e G k1 x ≠ 0 → pwPiece e G k2 y ≠ 0 →
        |Real.log |x - y| - Ptay x y| ≤ C * Qm x y := by
      intro x y hx hy
      have hmem1 : e k1 ≤ x ∧ x < e (k1 + 1) := by by_contra hc; apply hx; unfold pwPiece; rw [ite_eq_right hc]
      have hmem2 : e k2 ≤ y ∧ y < e (k2 + 1) := by by_contra hc; apply hy; unfold pwPiece; rw [ite_eq_right hc]
      have hu : |(x - mA) / hA_r| ≤ 1 := by
        have := nodes_mono he hk1'.1 hk1N.le; have := nodes_mono he hk1'.2 hAhi
        rw [abs_div, abs_of_pos hhA_pos, div_le_one hhA_pos, abs_le]; exact ⟨by linarith, by linarith⟩
      have hv : |(y - mB) / hB_r| ≤ 1 := by
        have := nodes_mono he hk2'.1 hk2N.le; have := nodes_mono he hk2'.2 hBhi
        rw [abs_div, abs_of_pos hhB_pos, div_le_one hhB_pos, abs_le]; exact ⟨by linarith, by linarith⟩
      have h1 := log_abs_sub_norm_taylor_even (mA := mA) (mB := mB) hhA_pos.le hhB_pos.le hu hv hd_ne hρ1 m P h2m
      have hx_eq : mA + hA_r * ((x - mA) / hA_r) = x := by field_simp [hhA_pos.ne']; ring
      have hy_eq : mB + hB_r * ((y - mB) / hB_r) = y := by field_simp [hhB_pos.ne']; ring
      rw [hx_eq, hy_eq] at h1; exact h1
    have hint_inner_log : ∀ x, Integrable (fun y => Real.log |x - y| * pwPiece e G k2 y) := fun x => by
      have hfun : (fun y => Real.log |x - y| * pwPiece e G k2 y) = fun y => Real.log (y - x) * pwPiece e G k2 y := by
        funext y; rw [Real.log_abs, ← Real.log_neg_eq_log, neg_sub]
      rw [hfun, mul_pwPiece_eq_indicator]
      exact (integrable_indicator_iff measurableSet_Ico).mpr
        ((intervalIntegrable_iff_integrableOn_Ico_of_le (he k2 hk2N).le).mp
          ((intervalIntegrable_log_sub x _ _).mul_continuousOn (continuous_pwAff e G k2).continuousOn))
    have hint_inner_P : ∀ x, Integrable (fun y => Ptay x y * pwPiece e G k2 y) := fun x => by
      rw [mul_pw]
      exact (integrable_indicator_iff measurableSet_Ico).mpr
        (((show Continuous (fun y => Ptay x y) by dsimp [Ptay]; fun_prop).mul (continuous_pwAff e G k2)).integrableOn_Icc.mono_set Ico_subset_Icc_self)
    have hint_inner_Q : ∀ x, Integrable (fun y => (C * Qm x y) * pwPiece e G k2 y) := fun x => by
      rw [mul_pw]
      exact (integrable_indicator_iff measurableSet_Ico).mpr
        (((show Continuous (fun y => C * Qm x y) by dsimp [Qm]; fun_prop).mul (continuous_pwAff e G k2)).integrableOn_Icc.mono_set Ico_subset_Icc_self)
    have hinner_diff : ∀ x, pwPiece e G k1 x ≠ 0 →
        |(∫ y, Real.log |x - y| * pwPiece e G k2 y) - (∫ y, Ptay x y * pwPiece e G k2 y)| ≤
          ∫ y, (C * Qm x y) * pwPiece e G k2 y := by
      intro x hx
      rw [← integral_sub (hint_inner_log x) (hint_inner_P x), ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans (integral_mono ((hint_inner_log x).sub (hint_inner_P x)).norm (hint_inner_Q x) fun y => ?_)
      rw [Real.norm_eq_abs, ← sub_mul, abs_mul, abs_of_nonneg (hpw2 y)]
      by_cases hy : pwPiece e G k2 y = 0
      · rw [hy, mul_zero, mul_zero]
      · exact mul_le_mul_of_nonneg_right (hpoint x y hx hy) (hpw2 y)
    have hint_outer_log : Integrable (fun x => (∫ y, Real.log |x - y| * pwPiece e G k2 y) * pwPiece e G k1 x) := by
      have hfun : (fun x => (∫ y, Real.log |x - y| * pwPiece e G k2 y) * pwPiece e G k1 x) =
          fun x => G k2 * (Hd (x - e k2) * pwPiece e G k1 x) -
            G (k2 + 1) * (Hd (x - e (k2 + 1)) * pwPiece e G k1 x) +
            slope e G k2 * (Hk (x - e k2) * pwPiece e G k1 x - Hk (x - e (k2 + 1)) * pwPiece e G k1 x) := by
        funext x; rw [integral_log_mul_pwPiece (he k2 hk2N) x]; ring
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
    have hinner_P_eq : ∀ x, ∫ y, Ptay x y * pwPiece e G k2 y =
        Real.log |d| * (∫ y, pwPiece e G k2 y) +
        ∑ k ∈ Finset.range P, ∑ r ∈ Finset.range (k + 2),
          ((-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) * ((Nat.choose (k + 1) r : ℕ) : ℝ) *
            α ^ r * β ^ (k + 1 - r) * ∫ y, ((y - mB) / hB_r) ^ (k + 1 - r) * pwPiece e G k2 y) *
            ((x - mA) / hA_r) ^ r := by
      intro x
      have hrw : (fun y => Ptay x y * pwPiece e G k2 y) =
          fun y => Real.log |d| * pwPiece e G k2 y +
            ∑ k ∈ Finset.range P, ∑ r ∈ Finset.range (k + 2),
              ((-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) * ((Nat.choose (k + 1) r : ℕ) : ℝ) *
                α ^ r * β ^ (k + 1 - r) * ((x - mA) / hA_r) ^ r) *
                (((y - mB) / hB_r) ^ (k + 1 - r) * pwPiece e G k2 y) := by
        funext y; dsimp [Ptay]; rw [add_mul, Finset.sum_mul]; congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by rw [mul_pow, mul_pow]; ring
      rw [hrw, integral_add ((integrable_pwPiece e G k2).const_mul _)
          (integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun r _ => (hpi mB hB_r k2 _).const_mul _),
        integral_const_mul, integral_finsetSum _ fun k _ => integrable_finsetSum _ fun r _ => (hpi mB hB_r k2 _).const_mul _]
      congr 1; refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_finsetSum _ fun r _ => (hpi mB hB_r k2 _).const_mul _]
      refine Finset.sum_congr rfl fun r _ => by rw [integral_const_mul]; ring
    have hinner_Q_eq : ∀ x, ∫ y, Qm x y * pwPiece e G k2 y =
        ∑ r ∈ Finset.range (2 * m + 1),
          (((Nat.choose (2 * m) r : ℕ) : ℝ) * α ^ r * β ^ (2 * m - r) *
            ∫ y, ((y - mB) / hB_r) ^ (2 * m - r) * pwPiece e G k2 y) *
            ((x - mA) / hA_r) ^ r := by
      intro x
      have hrw : (fun y => Qm x y * pwPiece e G k2 y) =
          fun y => ∑ r ∈ Finset.range (2 * m + 1),
            (((Nat.choose (2 * m) r : ℕ) : ℝ) * α ^ r * β ^ (2 * m - r) * ((x - mA) / hA_r) ^ r) *
              (((y - mB) / hB_r) ^ (2 * m - r) * pwPiece e G k2 y) := by
        funext y; dsimp [Qm]; rw [add_pow, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => by rw [mul_pow, mul_pow]; ring
      rw [hrw, integral_finsetSum _ fun r _ => (hpi mB hB_r k2 _).const_mul _]
      refine Finset.sum_congr rfl fun r _ => by rw [integral_const_mul]; ring
    have hint_outer_P : Integrable (fun x => (∫ y, Ptay x y * pwPiece e G k2 y) * pwPiece e G k1 x) := by
      rw [mul_pw]
      exact (integrable_indicator_iff measurableSet_Ico).mpr
        (((show Continuous (fun x => ∫ y, Ptay x y * pwPiece e G k2 y) by simp_rw [hinner_P_eq]; fun_prop).mul
          (continuous_pwAff e G k1)).integrableOn_Icc.mono_set Ico_subset_Icc_self)
    have hint_outer_Q : Integrable (fun x => (∫ y, Qm x y * pwPiece e G k2 y) * pwPiece e G k1 x) := by
      rw [mul_pw]
      exact (integrable_indicator_iff measurableSet_Ico).mpr
        (((show Continuous (fun x => ∫ y, Qm x y * pwPiece e G k2 y) by simp_rw [hinner_Q_eq]; fun_prop).mul
          (continuous_pwAff e G k1)).integrableOn_Icc.mono_set Ico_subset_Icc_self)
    rw [← integral_sub hint_outer_log hint_outer_P, ← Real.norm_eq_abs, ← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans (integral_mono (hint_outer_log.sub hint_outer_P).norm (hint_outer_Q.const_mul C) fun x => ?_)
    rw [Real.norm_eq_abs, ← sub_mul, abs_mul, abs_of_nonneg (hpw1 x)]
    have hcq : C * ((∫ y, Qm x y * pwPiece e G k2 y) * pwPiece e G k1 x) =
        (∫ y, (C * Qm x y) * pwPiece e G k2 y) * pwPiece e G k1 x := by
      have : (fun y => (C * Qm x y) * pwPiece e G k2 y) = fun y => C * (Qm x y * pwPiece e G k2 y) := by funext y; ring
      rw [this, integral_const_mul]; ring
    rw [hcq]
    by_cases hx : pwPiece e G k1 x = 0
    · rw [hx, mul_zero, mul_zero]
    · exact mul_le_mul_of_nonneg_right (hinner_diff x hx) (hpw1 x)
  have hQ_sum : ∑ k1 ∈ Finset.Ico A.1 A.2.1, ∑ k2 ∈ Finset.Ico B.1 B.2.1,
      ∫ x, (∫ y, Qm x y * pwPiece e G k2 y) * pwPiece e G k1 x =
      ∑ r ∈ Finset.range (2 * m + 1), ((Nat.choose (2 * m) r : ℕ) : ℝ) *
        ((α ^ r * blockNormMoment e G A.1 A.2.1 mA hA_r r) *
         (β ^ (2 * m - r) * blockNormMoment e G B.1 B.2.1 mB hB_r (2 * m - r))) := by
    have hpairQ : ∀ k1 k2, ∫ x, (∫ y, Qm x y * pwPiece e G k2 y) * pwPiece e G k1 x =
        ∑ r ∈ Finset.range (2 * m + 1), ((Nat.choose (2 * m) r : ℕ) : ℝ) *
          ((α ^ r * ∫ x, ((x - mA) / hA_r) ^ r * pwPiece e G k1 x) *
           (β ^ (2 * m - r) * ∫ y, ((y - mB) / hB_r) ^ (2 * m - r) * pwPiece e G k2 y)) := by
      intro k1 k2
      have hinner : ∀ x, ∫ y, Qm x y * pwPiece e G k2 y =
          ∑ r ∈ Finset.range (2 * m + 1),
            (((Nat.choose (2 * m) r : ℕ) : ℝ) * α ^ r * β ^ (2 * m - r) *
              ∫ y, ((y - mB) / hB_r) ^ (2 * m - r) * pwPiece e G k2 y) * ((x - mA) / hA_r) ^ r := by
        intro x
        have hrw : (fun y => Qm x y * pwPiece e G k2 y) =
            fun y => ∑ r ∈ Finset.range (2 * m + 1),
              (((Nat.choose (2 * m) r : ℕ) : ℝ) * α ^ r * β ^ (2 * m - r) * ((x - mA) / hA_r) ^ r) *
                (((y - mB) / hB_r) ^ (2 * m - r) * pwPiece e G k2 y) := by
          funext y; dsimp [Qm]; rw [add_pow, Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ => by rw [mul_pow, mul_pow]; ring
        rw [hrw, integral_finsetSum _ fun r _ => (hpi mB hB_r k2 _).const_mul _]
        refine Finset.sum_congr rfl fun r _ => by rw [integral_const_mul]; ring
      have houter : (fun x => (∫ y, Qm x y * pwPiece e G k2 y) * pwPiece e G k1 x) =
          fun x => ∑ r ∈ Finset.range (2 * m + 1),
            (((Nat.choose (2 * m) r : ℕ) : ℝ) * α ^ r * β ^ (2 * m - r) *
              ∫ y, ((y - mB) / hB_r) ^ (2 * m - r) * pwPiece e G k2 y) *
              (((x - mA) / hA_r) ^ r * pwPiece e G k1 x) := by
        funext x; rw [hinner x, Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => by ring
      rw [houter, integral_finsetSum _ fun r _ => (hpi mA hA_r k1 _).const_mul _]
      refine Finset.sum_congr rfl fun r _ => by rw [integral_const_mul]; ring
    simp_rw [hpairQ]
    trans ∑ r ∈ Finset.range (2 * m + 1), ∑ k1 ∈ Finset.Ico A.1 A.2.1, ∑ k2 ∈ Finset.Ico B.1 B.2.1,
        ((Nat.choose (2 * m) r : ℕ) : ℝ) *
          ((α ^ r * ∫ x, ((x - mA) / hA_r) ^ r * pwPiece e G k1 x) *
           (β ^ (2 * m - r) * ∫ y, ((y - mB) / hB_r) ^ (2 * m - r) * pwPiece e G k2 y))
    · trans ∑ k1 ∈ Finset.Ico A.1 A.2.1, ∑ r ∈ Finset.range (2 * m + 1), ∑ k2 ∈ Finset.Ico B.1 B.2.1,
          ((Nat.choose (2 * m) r : ℕ) : ℝ) *
            ((α ^ r * ∫ x, ((x - mA) / hA_r) ^ r * pwPiece e G k1 x) *
             (β ^ (2 * m - r) * ∫ y, ((y - mB) / hB_r) ^ (2 * m - r) * pwPiece e G k2 y))
      · refine Finset.sum_congr rfl fun k1 _ => Finset.sum_comm
      · exact Finset.sum_comm
    · refine Finset.sum_congr rfl fun r _ => ?_
      unfold blockNormMoment
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k1 _ => by rw [Finset.mul_sum, Finset.mul_sum]
  have hT_eq : T = ∑ k1 ∈ Finset.Ico A.1 A.2.1, ∑ k2 ∈ Finset.Ico B.1 B.2.1,
      ∫ x, (∫ y, Ptay x y * pwPiece e G k2 y) * pwPiece e G k1 x := by
    have hpair : ∀ k1 k2, ∫ x, (∫ y, Ptay x y * pwPiece e G k2 y) * pwPiece e G k1 x =
        (∫ x, pwPiece e G k1 x) * (∫ y, pwPiece e G k2 y) * Real.log |d| +
        ∑ k ∈ Finset.range P, (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) *
          ∑ r ∈ Finset.range (k + 2), ((Nat.choose (k + 1) r : ℕ) : ℝ) *
            ((α ^ r * ∫ x, ((x - mA) / hA_r) ^ r * pwPiece e G k1 x) *
             (β ^ (k + 1 - r) * ∫ y, ((y - mB) / hB_r) ^ (k + 1 - r) * pwPiece e G k2 y)) := by
      intro k1 k2
      have hinner : ∀ x, ∫ y, Ptay x y * pwPiece e G k2 y =
          Real.log |d| * (∫ y, pwPiece e G k2 y) +
          ∑ k ∈ Finset.range P, ∑ r ∈ Finset.range (k + 2),
            ((-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) * ((Nat.choose (k + 1) r : ℕ) : ℝ) *
              α ^ r * β ^ (k + 1 - r) * ∫ y, ((y - mB) / hB_r) ^ (k + 1 - r) * pwPiece e G k2 y) *
              ((x - mA) / hA_r) ^ r := by
        intro x
        have hrw : (fun y => Ptay x y * pwPiece e G k2 y) =
            fun y => Real.log |d| * pwPiece e G k2 y +
              ∑ k ∈ Finset.range P, ∑ r ∈ Finset.range (k + 2),
                ((-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) * ((Nat.choose (k + 1) r : ℕ) : ℝ) *
                  α ^ r * β ^ (k + 1 - r) * ((x - mA) / hA_r) ^ r) *
                  (((y - mB) / hB_r) ^ (k + 1 - r) * pwPiece e G k2 y) := by
          funext y; dsimp [Ptay]; rw [add_mul, Finset.sum_mul]; congr 1
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => by rw [mul_pow, mul_pow]; ring
        rw [hrw, integral_add ((integrable_pwPiece e G k2).const_mul _)
            (integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun r _ => (hpi mB hB_r k2 _).const_mul _),
          integral_const_mul, integral_finsetSum _ fun k _ => integrable_finsetSum _ fun r _ => (hpi mB hB_r k2 _).const_mul _]
        congr 1; refine Finset.sum_congr rfl fun k _ => ?_
        rw [integral_finsetSum _ fun r _ => (hpi mB hB_r k2 _).const_mul _]
        refine Finset.sum_congr rfl fun r _ => by rw [integral_const_mul]; ring
      have houter : (fun x => (∫ y, Ptay x y * pwPiece e G k2 y) * pwPiece e G k1 x) =
          fun x => (Real.log |d| * ∫ y, pwPiece e G k2 y) * pwPiece e G k1 x +
            ∑ k ∈ Finset.range P, ∑ r ∈ Finset.range (k + 2),
              ((-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) * ((Nat.choose (k + 1) r : ℕ) : ℝ) *
                α ^ r * β ^ (k + 1 - r) * ∫ y, ((y - mB) / hB_r) ^ (k + 1 - r) * pwPiece e G k2 y) *
                (((x - mA) / hA_r) ^ r * pwPiece e G k1 x) := by
        funext x; rw [hinner x, add_mul, Finset.sum_mul]; congr 1
        refine Finset.sum_congr rfl fun k _ => by rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => by ring
      rw [houter, integral_add ((integrable_pwPiece e G k1).const_mul _)
          (integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun r _ => (hpi mA hA_r k1 _).const_mul _),
        integral_const_mul, integral_finsetSum _ fun k _ => integrable_finsetSum _ fun r _ => (hpi mA hA_r k1 _).const_mul _]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [integral_finsetSum _ fun r _ => (hpi mA hA_r k1 _).const_mul _, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by rw [integral_const_mul]; ring
    simp_rw [hpair]; simp only [Finset.sum_add_distrib]; dsimp only [T]; congr 1
    · unfold blockNormMoment; simp only [pow_zero, one_mul]
      rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun k1 _ => by rw [Finset.mul_sum, Finset.sum_mul]
    · trans ∑ k ∈ Finset.range P, ∑ k1 ∈ Finset.Ico A.1 A.2.1, ∑ k2 ∈ Finset.Ico B.1 B.2.1,
          (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) *
            ∑ r ∈ Finset.range (k + 2), ((Nat.choose (k + 1) r : ℕ) : ℝ) *
              ((α ^ r * ∫ x, ((x - mA) / hA_r) ^ r * pwPiece e G k1 x) *
               (β ^ (k + 1 - r) * ∫ y, ((y - mB) / hB_r) ^ (k + 1 - r) * pwPiece e G k2 y))
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        have hmid : ∑ k1 ∈ Finset.Ico A.1 A.2.1, ∑ k2 ∈ Finset.Ico B.1 B.2.1,
            (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) *
              ∑ r ∈ Finset.range (k + 2), ((Nat.choose (k + 1) r : ℕ) : ℝ) *
                ((α ^ r * ∫ x, ((x - mA) / hA_r) ^ r * pwPiece e G k1 x) *
                 (β ^ (k + 1 - r) * ∫ y, ((y - mB) / hB_r) ^ (k + 1 - r) * pwPiece e G k2 y)) =
            (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) * ∑ k1 ∈ Finset.Ico A.1 A.2.1, ∑ k2 ∈ Finset.Ico B.1 B.2.1,
              ∑ r ∈ Finset.range (k + 2), ((Nat.choose (k + 1) r : ℕ) : ℝ) *
                ((α ^ r * ∫ x, ((x - mA) / hA_r) ^ r * pwPiece e G k1 x) *
                 (β ^ (k + 1 - r) * ∫ y, ((y - mB) / hB_r) ^ (k + 1 - r) * pwPiece e G k2 y)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k1 _ => by rw [Finset.mul_sum]
        rw [hmid, ← Finset.mul_sum]; congr 1
        trans ∑ r ∈ Finset.range (k + 2), ∑ k1 ∈ Finset.Ico A.1 A.2.1, ∑ k2 ∈ Finset.Ico B.1 B.2.1,
            ((Nat.choose (k + 1) r : ℕ) : ℝ) *
              ((α ^ r * ∫ x, ((x - mA) / hA_r) ^ r * pwPiece e G k1 x) *
               (β ^ (k + 1 - r) * ∫ y, ((y - mB) / hB_r) ^ (k + 1 - r) * pwPiece e G k2 y))
        · refine Finset.sum_congr rfl fun r _ => ?_
          unfold blockNormMoment; rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k1 _ => by rw [Finset.mul_sum, Finset.mul_sum]
        · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k1 _ => Finset.sum_comm
      · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k1 _ => Finset.sum_comm
  rw [hT_eq]; unfold blockEnergy; rw [← Finset.sum_sub_distrib]
  have h1 : |∑ k1 ∈ Finset.Ico A.1 A.2.1,
      ((∑ k2 ∈ Finset.Ico B.1 B.2.1, ∫ x, (∫ y, Real.log |x - y| * pwPiece e G k2 y) * pwPiece e G k1 x) -
       (∑ k2 ∈ Finset.Ico B.1 B.2.1, ∫ x, (∫ y, Ptay x y * pwPiece e G k2 y) * pwPiece e G k1 x))| ≤
      C * ∑ k1 ∈ Finset.Ico A.1 A.2.1, ∑ k2 ∈ Finset.Ico B.1 B.2.1,
        ∫ x, (∫ y, Qm x y * pwPiece e G k2 y) * pwPiece e G k1 x := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k1 hk1 => ?_)
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k2 hk2 => hpair_diff k1 hk1 k2 hk2)
  refine h1.trans ?_
  rw [hQ_sum]
  refine mul_le_mul_of_nonneg_left ?_ hC0
  refine (le_abs_self _).trans ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_))
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_mul, abs_mul, abs_mul, abs_pow, abs_pow]

theorem ivAbsHiNat_spec {v : ℝ} {x : Iv} (hx : InIv v x) :
    (S : ℝ) * |v| ≤ (ivAbsHiNat x : ℝ) := by
  rcases x with ⟨a, b⟩; rcases hx with ⟨h1, h2⟩
  unfold ivAbsHiNat; dsimp only
  have ha : -(a.natAbs : ℝ) ≤ (a : ℝ) := by
    have : -(a.natAbs : Int) ≤ a := by omega
    exact_mod_cast this
  have hb : (b : ℝ) ≤ (b.natAbs : ℝ) := by
    have hZ : b ≤ (b.natAbs : Int) := by omega
    have hR := Int.cast_le (R := ℝ).mpr hZ
    simpa [Int.cast_natCast] using hR
  have habs : (S : ℝ) * |v| ≤ max (a.natAbs : ℝ) (b.natAbs : ℝ) := by
    rw [← abs_of_pos Sr_pos, ← abs_mul, abs_le]
    exact ⟨by linarith [le_max_left (a.natAbs : ℝ) (b.natAbs : ℝ)],
           by linarith [le_max_right (a.natAbs : ℝ) (b.natAbs : ℝ)]⟩
  cases hc : Nat.ble a.natAbs b.natAbs with
  | true =>
    have hle : (a.natAbs : ℝ) ≤ (b.natAbs : ℝ) := by exact_mod_cast Nat.ble_eq.mp hc
    rwa [max_eq_right hle] at habs
  | false =>
    have hgt : (b.natAbs : ℝ) ≤ (a.natAbs : ℝ) := by
      have : b.natAbs ≤ a.natAbs := by by_contra h; rw [Nat.ble_eq.mpr (by omega)] at hc; cases hc
      exact_mod_cast this
    rwa [max_eq_left hgt] at habs

theorem ivWidthNat_spec {v : ℝ} {x : Iv} (hx : InIv v x) :
    0 ≤ (S : ℝ) * v - (x.1 : ℝ) ∧ (S : ℝ) * v - (x.1 : ℝ) ≤ (ivWidthNat x : ℝ) := by
  rcases x with ⟨a, b⟩; rcases hx with ⟨h1, h2⟩
  have hab : a ≤ b := by
    have hR : (a : ℝ) ≤ (b : ℝ) := h1.trans h2
    exact_mod_cast hR
  have hcast : (ivWidthNat (a, b) : ℝ) = (b : ℝ) - (a : ℝ) := by
    unfold ivWidthNat
    have hZ : (((Int.sub b a).natAbs : ℕ) : Int) = b - a := by change ((b - a).natAbs : Int) = b - a; omega
    have hR := congrArg (Int.cast (R := ℝ)) hZ
    simpa [Int.cast_natCast, Int.cast_sub] using hR
  rw [hcast]; exact ⟨by linarith, by linarith⟩

theorem maxNat_le_left (a b : Nat) : a ≤ maxNat a b := by
  unfold maxNat; cases h : Nat.ble a b with
  | true => exact Nat.ble_eq.mp h | false => exact le_rfl

theorem maxNat_le_right (a b : Nat) : b ≤ maxNat a b := by
  unfold maxNat; cases h : Nat.ble a b with
  | true => exact le_rfl
  | false => dsimp only; by_contra hc; have ht : Nat.ble a b = true := Nat.ble_eq.mpr (show a ≤ b by omega); rw [ht] at h; cases h

private lemma nat_div_floor_r3 {a b : ℕ} : ((Nat.div a b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · change ((a / 0 : ℕ) : ℝ) ≤ _; simp
  · change ((a / b : ℕ) : ℝ) ≤ _
    rw [le_div_iff₀ (Nat.cast_pos.mpr hb)]
    have h : a / b * b ≤ a := Nat.div_mul_le_self a b
    exact_mod_cast h

private lemma nat_div_ceil_r3 {a b : ℕ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ ((Nat.div (Nat.add a (Nat.sub b 1)) b : ℕ) : ℝ) := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hb)]
  have h1 : a ≤ (a + (b - 1)) / b * b := by
    have hdm := Nat.div_add_mod (a + (b - 1)) b
    have hlt := Nat.mod_lt (a + (b - 1)) hb
    rw [Nat.mul_comm] at hdm
    omega
  change (a : ℝ) ≤ (((a + (b - 1)) / b : ℕ) : ℝ) * (b : ℝ)
  exact_mod_cast h1

theorem mulCeilS_spec {x y : ℝ} {nx ny : Nat} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (hx : (S : ℝ) * x ≤ (nx : ℝ)) (hy : (S : ℝ) * y ≤ (ny : ℝ)) :
    (S : ℝ) * (x * y) ≤ (mulCeilS nx ny : ℝ) := by
  unfold mulCeilS
  have hmul : (S : ℝ) * (S : ℝ) * (x * y) ≤ ((Nat.mul nx ny : ℕ) : ℝ) := by
    have h1 := mul_le_mul hx hy (mul_nonneg Sr_pos.le hy0) (le_trans (mul_nonneg Sr_pos.le hx0) hx)
    change _ ≤ ((nx * ny : ℕ) : ℝ); push_cast; linarith
  have hdiv : (S : ℝ) * (x * y) ≤ ((Nat.mul nx ny : ℕ) : ℝ) / (S : ℝ) :=
    (le_div_iff₀ Sr_pos).mpr (by linarith)
  exact hdiv.trans (by
    have h := nat_div_ceil_r3 (a := Nat.mul nx ny) S_pos
    have hSm : Sm1 = Nat.sub S 1 := rfl
    rw [show Nat.add Sm1 (Nat.mul nx ny) = Nat.add (Nat.mul nx ny) Sm1 from Nat.add_comm _ _, hSm]; exact h)

theorem mulFloorS_pow_step {t : ℝ} {a1 ar : Nat} {k : Nat}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (ha1_le : (a1 : ℝ) ≤ (S : ℝ) * t) (ha1_err : (S : ℝ) * t - (a1 : ℝ) ≤ 1)
    (har_le : (ar : ℝ) ≤ (S : ℝ) * t ^ k) (har_err : (S : ℝ) * t ^ k - (ar : ℝ) ≤ (2 * k : ℝ)) :
    ((mulFloorS ar a1 : ℕ) : ℝ) ≤ (S : ℝ) * t ^ (k + 1) ∧
    (S : ℝ) * t ^ (k + 1) - ((mulFloorS ar a1 : ℕ) : ℝ) ≤ (2 * (k + 1) : ℝ) := by
  unfold mulFloorS
  have hfl : ((Nat.div (Nat.mul ar a1) S : ℕ) : ℝ) ≤ ((Nat.mul ar a1 : ℕ) : ℝ) / (S : ℝ) := nat_div_floor_r3
  have hmod : ((Nat.mul ar a1 : ℕ) : ℝ) / (S : ℝ) - ((Nat.div (Nat.mul ar a1) S : ℕ) : ℝ) ≤ 1 := by
    change ((ar * a1 : ℕ) : ℝ) / (S : ℝ) - ((ar * a1 / S : ℕ) : ℝ) ≤ 1
    have hdm := Nat.div_add_mod (ar * a1) S
    have hlt := Nat.mod_lt (ar * a1) S_pos
    have hR : ((ar * a1 : ℕ) : ℝ) = (S : ℝ) * ((ar * a1 / S : ℕ) : ℝ) +
        ((ar * a1 % S : ℕ) : ℝ) := by exact_mod_cast hdm.symm
    have hmR : ((ar * a1 % S : ℕ) : ℝ) ≤ (S : ℝ) := by exact_mod_cast hlt.le
    have hsub : ((ar * a1 : ℕ) : ℝ) / (S : ℝ) - ((ar * a1 / S : ℕ) : ℝ) =
        ((ar * a1 % S : ℕ) : ℝ) / (S : ℝ) := by
      rw [hR]; field_simp [Sr_pos.ne']; ring
    rw [hsub, div_le_one Sr_pos]; exact hmR
  have ha1_leS : (a1 : ℝ) ≤ (S : ℝ) := ha1_le.trans (by nlinarith [Sr_pos])
  have htk_le1 : t ^ k ≤ 1 := pow_le_one₀ ht0 ht1
  have hprod_le : ((Nat.mul ar a1 : ℕ) : ℝ) / (S : ℝ) ≤ (S : ℝ) * t ^ (k + 1) := by
    rw [div_le_iff₀ Sr_pos, pow_succ]
    have h1 := mul_le_mul har_le ha1_le (Nat.cast_nonneg _) (mul_nonneg Sr_pos.le (pow_nonneg ht0 _))
    change ((ar * a1 : ℕ) : ℝ) ≤ _; push_cast; linarith
  have hprod_err : (S : ℝ) * t ^ (k + 1) - ((Nat.mul ar a1 : ℕ) : ℝ) / (S : ℝ) ≤ (2 * k : ℝ) + 1 := by
    have hid : (S : ℝ) * t ^ (k + 1) - ((ar : ℝ) * (a1 : ℝ)) / (S : ℝ) =
        t ^ k * ((S : ℝ) * t - (a1 : ℝ)) + ((a1 : ℝ) / (S : ℝ)) * ((S : ℝ) * t ^ k - (ar : ℝ)) := by
      rw [pow_succ]; field_simp [Sr_pos.ne']; ring
    have hcast : ((Nat.mul ar a1 : ℕ) : ℝ) = (ar : ℝ) * (a1 : ℝ) := by change ((ar * a1 : ℕ) : ℝ) = _; push_cast; rfl
    rw [hcast, hid]
    have hterm1 : t ^ k * ((S : ℝ) * t - (a1 : ℝ)) ≤ 1 := by
      nlinarith [pow_nonneg ht0 k, htk_le1, ha1_err, ha1_le]
    have hterm2 : ((a1 : ℝ) / (S : ℝ)) * ((S : ℝ) * t ^ k - (ar : ℝ)) ≤ (2 * k : ℝ) := by
      have ha1_d : (a1 : ℝ) / (S : ℝ) ≤ 1 := (div_le_one Sr_pos).mpr ha1_leS
      have ha1_0 : 0 ≤ (a1 : ℝ) / (S : ℝ) := div_nonneg (Nat.cast_nonneg _) Sr_pos.le
      nlinarith [har_le, har_err]
    linarith
  exact ⟨hfl.trans hprod_le, by linarith⟩

theorem energyTailFromVar_spec {vR rR ρ : ℝ} {vN rp rhoHi P : Nat}
    (hv0 : 0 ≤ vR) (hr0 : 0 ≤ rR) (hρ1 : ρ < 1)
    (hv : (S : ℝ) * vR ≤ (vN : ℝ)) (hr : (S : ℝ) * rR ≤ (rp : ℝ))
    (hρ : (S : ℝ) * ρ ≤ (rhoHi : ℝ)) (hρLt : rhoHi < S) :
    (S : ℝ) * (vR * (rR / (((P + 1 : ℕ) : ℝ) * (1 - ρ)))) ≤ (energyTailFromVar vN rp rhoHi P : ℝ) := by
  unfold energyTailFromVar
  have hvr := mulCeilS_spec hv0 hr0 hv hr
  have hsubPos : 0 < Nat.sub S rhoHi := by change 0 < S - rhoHi; omega
  have hdenPos : 0 < Nat.mul (Nat.add P 1) (Nat.sub S rhoHi) := Nat.mul_pos (Nat.succ_pos _) hsubPos
  have hsubR : ((Nat.sub S rhoHi : ℕ) : ℝ) = (S : ℝ) - (rhoHi : ℝ) := by
    change ((S - rhoHi : ℕ) : ℝ) = _; rw [Nat.cast_sub hρLt.le]
  have hdenLe : ((Nat.mul (Nat.add P 1) (Nat.sub S rhoHi) : ℕ) : ℝ) ≤ ((P + 1 : ℕ) : ℝ) * ((S : ℝ) * (1 - ρ)) := by
    change (((P + 1) * Nat.sub S rhoHi : ℕ) : ℝ) ≤ _; push_cast; rw [hsubR]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hceil := nat_div_ceil_r3 (a := Nat.mul S (mulCeilS vN rp)) hdenPos
  refine le_trans ?_ hceil
  have hPpos : (0 : ℝ) < ((P + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos P)
  have h1r : 0 < 1 - ρ := by linarith
  have hnumEq : (S : ℝ) * (vR * (rR / (((P + 1 : ℕ) : ℝ) * (1 - ρ)))) =
      ((S : ℝ) * ((S : ℝ) * (vR * rR))) / (((P + 1 : ℕ) : ℝ) * ((S : ℝ) * (1 - ρ))) := by
    field_simp [Sr_pos.ne', hPpos.ne', h1r.ne']
  rw [hnumEq]
  have hnumLe : (S : ℝ) * ((S : ℝ) * (vR * rR)) ≤ ((Nat.mul S (mulCeilS vN rp) : ℕ) : ℝ) := by
    change _ ≤ ((S * mulCeilS vN rp : ℕ) : ℝ); push_cast; exact mul_le_mul_of_nonneg_left hvr Sr_pos.le
  exact div_le_div₀ (by positivity) hnumLe (Nat.cast_pos.mpr hdenPos) hdenLe

theorem mkScaled1Int_err {t M : ℝ} {mIv : Iv} {ar r : Nat} {neg : Bool}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hM1 : |M| ≤ 1) (hMiv : InIv M mIv)
    (har_le : (ar : ℝ) ≤ (S : ℝ) * t ^ r) (har_err : (S : ℝ) * t ^ r - (ar : ℝ) ≤ (2 * r : ℝ)) :
    let sgn : ℝ := if neg then -1 else 1
    |(S : ℝ) * (sgn * t ^ r * M) - (mkScaled1Int mIv.1 ar neg : ℝ)| ≤
      (ivWidthNat mIv : ℝ) + (2 * r : ℝ) + 1 := by
  intro sgn
  have hw := ivWidthNat_spec hMiv
  have har0 : 0 ≤ (ar : ℝ) / (S : ℝ) := div_nonneg (Nat.cast_nonneg _) Sr_pos.le
  have har1 : (ar : ℝ) / (S : ℝ) ≤ 1 := (div_le_one Sr_pos).mpr (har_le.trans (by nlinarith [pow_le_one₀ (n := r) ht0 ht1, Sr_pos]))
  have hdiv := intDivPos_err (Int.mul mIv.1 (Int.ofNat ar)) S_pos
  have hposErr : |(S : ℝ) * (t ^ r * M) - (intDivPos (Int.mul mIv.1 (Int.ofNat ar)) S : ℝ)| ≤
      (ivWidthNat mIv : ℝ) + (2 * r : ℝ) + 1 := by
    have hsplit : (S : ℝ) * (t ^ r * M) - (intDivPos (Int.mul mIv.1 (Int.ofNat ar)) S : ℝ) =
        ((S : ℝ) * t ^ r - (ar : ℝ)) * M + ((ar : ℝ) / (S : ℝ)) * ((S : ℝ) * M - (mIv.1 : ℝ)) +
        (((Int.mul mIv.1 (Int.ofNat ar) : Int) : ℝ) / (S : ℝ) - (intDivPos (Int.mul mIv.1 (Int.ofNat ar)) S : ℝ)) := by
      have hcast : ((Int.mul mIv.1 (Int.ofNat ar) : Int) : ℝ) = (mIv.1 : ℝ) * (ar : ℝ) := by
        change ((mIv.1 * (ar : Int) : Int) : ℝ) = _; push_cast; rfl
      rw [hcast]; field_simp [Sr_pos.ne']; ring
    rw [hsplit]
    have t1 := abs_add_le (((S : ℝ) * t ^ r - (ar : ℝ)) * M + ((ar : ℝ) / (S : ℝ)) * ((S : ℝ) * M - (mIv.1 : ℝ)))
      (((Int.mul mIv.1 (Int.ofNat ar) : Int) : ℝ) / (S : ℝ) - (intDivPos (Int.mul mIv.1 (Int.ofNat ar)) S : ℝ))
    have t2 := abs_add_le (((S : ℝ) * t ^ r - (ar : ℝ)) * M) (((ar : ℝ) / (S : ℝ)) * ((S : ℝ) * M - (mIv.1 : ℝ)))
    have hb1 : |((S : ℝ) * t ^ r - (ar : ℝ)) * M| ≤ (2 * r : ℝ) := by
      rw [abs_mul, abs_of_nonneg (by linarith)]
      exact (mul_le_of_le_one_right (by linarith) hM1).trans har_err
    have hb2 : |((ar : ℝ) / (S : ℝ)) * ((S : ℝ) * M - (mIv.1 : ℝ))| ≤ (ivWidthNat mIv : ℝ) := by
      rw [abs_mul, abs_of_nonneg har0, abs_of_nonneg hw.1]
      exact (mul_le_of_le_one_left hw.1 har1).trans hw.2
    linarith
  unfold mkScaled1Int
  cases neg with
  | false => simpa [sgn] using hposErr
  | true =>
    have hnegC : ((Int.neg (intDivPos (Int.mul mIv.1 (Int.ofNat ar)) S) : Int) : ℝ) =
        -(intDivPos (Int.mul mIv.1 (Int.ofNat ar)) S : ℝ) := by
      change ((-(intDivPos (Int.mul mIv.1 (Int.ofNat ar)) S) : Int) : ℝ) = _; push_cast; rfl
    dsimp only [sgn]; simp only [↓reduceIte, hnegC]
    have heq : (S : ℝ) * (-1 * t ^ r * M) - -(intDivPos (Int.mul mIv.1 (Int.ofNat ar)) S : ℝ) =
        -((S : ℝ) * (t ^ r * M) - (intDivPos (Int.mul mIv.1 (Int.ofNat ar)) S : ℝ)) := by ring
    rw [heq, abs_neg]; exact hposErr

theorem energy1Int_perturb_bound (P CP : Nat)
    (hCP : ∑ k ∈ Finset.Ico (1 : ℕ) (P + 1), (2 : ℝ) ^ k / (k : ℝ) ≤ (CP : ℝ))
    {X Y : ℕ → ℝ} {cA cB : ℕ → Int} {eA eB : Nat}
    (heAB : Nat.mul eA eB ≤ S)
    (hX1 : ∀ r ≤ P, |X r| ≤ 1) (hY1 : ∀ s ≤ P, |Y s| ≤ 1)
    (hXe : ∀ r ≤ P, |(S : ℝ) * X r - (cA r : ℝ)| ≤ (eA : ℝ))
    (hYe : ∀ s ≤ P, |(S : ℝ) * Y s - (cB s : ℝ)| ≤ (eB : ℝ)) :
    |(S : ℝ) * (∑ k ∈ Finset.range P, (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) *
        ∑ r ∈ Finset.range (k + 2), ((Nat.choose (k + 1) r : ℕ) : ℝ) * (X r * Y (k + 1 - r))) -
      (S : ℝ) * (∑ k ∈ Finset.range P, (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) *
        ∑ r ∈ Finset.range (k + 2), ((Nat.choose (k + 1) r : ℕ) : ℝ) *
          (((cA r : ℝ) / S) * ((cB (k + 1 - r) : ℝ) / S)))| ≤
      ((Nat.mul CP (Nat.add (Nat.add eA eB) 1) : ℕ) : ℝ) := by
  have hterm : ∀ r ≤ P, ∀ s ≤ P,
      |(S : ℝ) * (X r * Y s - ((cA r : ℝ) / S) * ((cB s : ℝ) / S))| ≤ (eA : ℝ) + (eB : ℝ) + 1 := by
    intro r hr s hs
    have hid : (S : ℝ) * (X r * Y s - ((cA r : ℝ) / S) * ((cB s : ℝ) / S)) =
        ((S : ℝ) * X r - (cA r : ℝ)) * Y s + X r * ((S : ℝ) * Y s - (cB s : ℝ)) -
        (((S : ℝ) * X r - (cA r : ℝ)) * ((S : ℝ) * Y s - (cB s : ℝ))) / (S : ℝ) := by
      field_simp [Sr_pos.ne']; ring
    rw [hid]
    have t1 := abs_sub (((S : ℝ) * X r - (cA r : ℝ)) * Y s + X r * ((S : ℝ) * Y s - (cB s : ℝ)))
      ((((S : ℝ) * X r - (cA r : ℝ)) * ((S : ℝ) * Y s - (cB s : ℝ))) / (S : ℝ))
    have t2 := abs_add_le (((S : ℝ) * X r - (cA r : ℝ)) * Y s) (X r * ((S : ℝ) * Y s - (cB s : ℝ)))
    have hb1 : |((S : ℝ) * X r - (cA r : ℝ)) * Y s| ≤ (eA : ℝ) := by
      rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (hY1 s hs)).trans (hXe r hr)
    have hb2 : |X r * ((S : ℝ) * Y s - (cB s : ℝ))| ≤ (eB : ℝ) := by
      rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (hX1 r hr)).trans (hYe s hs)
    have hb3 : |(((S : ℝ) * X r - (cA r : ℝ)) * ((S : ℝ) * Y s - (cB s : ℝ))) / (S : ℝ)| ≤ 1 := by
      rw [abs_div, abs_of_pos Sr_pos, abs_mul, div_le_one Sr_pos]
      have hprod := mul_le_mul (hXe r hr) (hYe s hs) (abs_nonneg _) (Nat.cast_nonneg _)
      have hleS : (eA : ℝ) * (eB : ℝ) ≤ (S : ℝ) := by exact_mod_cast heAB
      linarith
    linarith
  rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hstep : ∀ k ∈ Finset.range P,
      |(S : ℝ) * (((-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) *
          ∑ r ∈ Finset.range (k + 2), ((Nat.choose (k + 1) r : ℕ) : ℝ) * (X r * Y (k + 1 - r))) -
        ((-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) *
          ∑ r ∈ Finset.range (k + 2), ((Nat.choose (k + 1) r : ℕ) : ℝ) *
            (((cA r : ℝ) / S) * ((cB (k + 1 - r) : ℝ) / S))))| ≤
      ((eA : ℝ) + (eB : ℝ) + 1) * ((2 : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) := by
    intro k hk
    have hkP : k < P := Finset.mem_range.mp hk
    have hrew : (S : ℝ) * (((-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) *
          ∑ r ∈ Finset.range (k + 2), ((Nat.choose (k + 1) r : ℕ) : ℝ) * (X r * Y (k + 1 - r))) -
        ((-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) *
          ∑ r ∈ Finset.range (k + 2), ((Nat.choose (k + 1) r : ℕ) : ℝ) *
            (((cA r : ℝ) / S) * ((cB (k + 1 - r) : ℝ) / S)))) =
        ((-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ)) *
          ∑ r ∈ Finset.range (k + 2), ((Nat.choose (k + 1) r : ℕ) : ℝ) *
            ((S : ℝ) * (X r * Y (k + 1 - r) - ((cA r : ℝ) / S) * ((cB (k + 1 - r) : ℝ) / S))) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib, ← mul_assoc, mul_comm (S : ℝ), mul_assoc, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun r _ => by ring
    rw [hrew, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (Nat.cast_pos.mpr (Nat.succ_pos k))]
    have hsum : |∑ r ∈ Finset.range (k + 2), ((Nat.choose (k + 1) r : ℕ) : ℝ) *
        ((S : ℝ) * (X r * Y (k + 1 - r) - ((cA r : ℝ) / S) * ((cB (k + 1 - r) : ℝ) / S)))| ≤
        ∑ r ∈ Finset.range (k + 2), ((Nat.choose (k + 1) r : ℕ) : ℝ) * ((eA : ℝ) + (eB : ℝ) + 1) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r hr => ?_)
      have hr' : r < k + 2 := Finset.mem_range.mp hr
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (Nat.choose (k + 1) r))]
      exact mul_le_mul_of_nonneg_left (hterm r (by omega) (k + 1 - r) (by omega)) (Nat.cast_nonneg _)
    have hbin : ∑ r ∈ Finset.range (k + 2), ((Nat.choose (k + 1) r : ℕ) : ℝ) * ((eA : ℝ) + (eB : ℝ) + 1) =
        ((eA : ℝ) + (eB : ℝ) + 1) * (2 : ℝ) ^ (k + 1) := by
      rw [← Finset.sum_mul, mul_comm]
      congr 1
      have hnat := Nat.sum_range_choose (k + 1)
      exact_mod_cast hnat
    rw [hbin] at hsum
    have := mul_le_mul_of_nonneg_left hsum (div_nonneg zero_le_one (Nat.cast_nonneg (α := ℝ) (k + 1)))
    calc _ ≤ 1 / ((k + 1 : ℕ) : ℝ) * (((eA : ℝ) + (eB : ℝ) + 1) * (2 : ℝ) ^ (k + 1)) := this
      _ = _ := by ring
  refine (Finset.sum_le_sum hstep).trans ?_
  rw [← Finset.mul_sum]
  have hbij : ∑ k ∈ Finset.range P, (2 : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) =
      ∑ k ∈ Finset.Ico (1 : ℕ) (P + 1), (2 : ℝ) ^ k / (k : ℝ) := by
    refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Ico]; have := Finset.mem_range.mp hk; omega
    · intro k1 _ k2 _ h; omega
    · intro j hj; rw [Finset.mem_Ico] at hj; exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k _; rfl
  rw [hbij]
  have hmul := mul_le_mul_of_nonneg_left hCP (by positivity : (0 : ℝ) ≤ (eA : ℝ) + (eB : ℝ) + 1)
  have hcast : ((Nat.mul CP (Nat.add (Nat.add eA eB) 1) : ℕ) : ℝ) = ((eA : ℝ) + (eB : ℝ) + 1) * (CP : ℝ) := by
    change ((CP * ((eA + eB) + 1) : ℕ) : ℝ) = _; push_cast; ring
  rw [hcast]; exact hmul

theorem finishEnergy1Int_spec {ad : Nat} {dR mA0R mB0R totVal : ℝ} {mA0 mB0 : Iv} {ser : Int} {totErr : Nat}
    (hadPos : 0 < ad) (hAdBnd : ad < S * 2 ^ 128)
    (hdAbs : |dR| = (ad : ℝ) / (S : ℝ))
    (hmA0 : InIv mA0R mA0) (hmB0 : InIv mB0R mB0)
    (hDiff : |(S : ℝ) * (totVal - mA0R * mB0R * Real.log |dR|) - (ser : ℝ)| ≤ (totErr : ℝ)) :
    InIv totVal (finishEnergy1Int ad mA0 mB0 ser totErr) := by
  unfold finishEnergy1Int; dsimp only
  have hS128 : S ≤ ad * 2 ^ 128 := by
    have h1 : S ≤ 2 ^ 128 := by decide
    exact h1.trans (Nat.le_mul_of_pos_left _ hadPos)
  have hlg := AuxCommon.logDivBiased_sound hadPos S_pos hAdBnd hS128
  have hlogSEq : logS = S := rfl
  rw [hlogSEq] at hlg
  have hlgIv : InIv (Real.log |dR|) (Int.sub (Int.ofNat (logDivBiased ad S).1) (Int.ofNat LOG_BIAS),
      Int.sub (Int.ofNat (logDivBiased ad S).2) (Int.ofNat LOG_BIAS)) := by
    rw [hdAbs]
    rcases hlg with ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · change ((((logDivBiased ad S).1 : Int) - (LOG_BIAS : Int) : Int) : ℝ) ≤ _
      push_cast; linarith
    · change _ ≤ ((((logDivBiased ad S).2 : Int) - (LOG_BIAS : Int) : Int) : ℝ)
      push_cast; linarith
  have hacc0 : InIv (Real.log |dR| * (mA0R * mB0R)) (ivMul _ (ivMul mA0 mB0)) :=
    InIv_mul hlgIv (InIv_mul hmA0 hmB0)
  rcases hacc0 with ⟨ha1, ha2⟩
  have habs := abs_le.mp hDiff
  have hmulEq : (S : ℝ) * totVal = (S : ℝ) * (Real.log |dR| * (mA0R * mB0R)) +
      (S : ℝ) * (totVal - mA0R * mB0R * Real.log |dR|) := by ring
  refine ⟨?_, ?_⟩
  · change (((_ + ser) - (totErr : Int) : Int) : ℝ) ≤ _; push_cast; linarith
  · change _ ≤ (((_ + ser) + (totErr : Int) : Int) : ℝ); push_cast; linarith

theorem biasE1Int_spec {M w : Nat} {c : Int}
    (h0 : (biasE1Int M w c).1 = 0) :
    ((biasE1Int M w c).2 : Int) = Int.mul (Int.ofNat w) c + (M : Int) ∧
    (biasE1Int M w c).2 ≤ Nat.mul 2 M := by
  unfold biasE1Int at h0 ⊢; dsimp only at h0 ⊢
  cases hs : Int.add (Int.mul (Int.ofNat w) c) (Int.ofNat M) with
  | negSucc _ => rw [hs] at h0; cases h0
  | ofNat v =>
    rw [hs] at h0; dsimp only at h0 ⊢
    cases hb : Nat.ble v (Nat.mul 2 M) with
    | false => rw [hb] at h0; cases h0
    | true =>
      rw [hb] at h0; dsimp only
      have hEq : Int.ofNat v = Int.add (Int.mul (Int.ofNat w) c) (Int.ofNat M) := hs.symm
      exact ⟨hEq, Nat.ble_eq.mp hb⟩

theorem e1IntStep_spec {M M2k Dk w sA sB : Nat} {val : Int}
    (hDk : 0 < Dk)
    (hEq : (w : Int) + (M2k : Int) - (M : Int) * ((sA : Int) + (sB : Int)) = val) :
    |(val : ℝ) / (Dk : ℝ) - (e1IntStep M M2k Dk w sA sB : ℝ)| ≤ 1 := by
  unfold e1IntStep
  have hsum : Int.sub (Int.add (Int.ofNat w) (Int.ofNat M2k)) (Int.ofNat (Nat.mul M (Nat.add sA sB))) = val := by
    rw [← hEq]; change ((w : Int) + (M2k : Int)) - ((M * (sA + sB) : ℕ) : Int) = _; push_cast; ring
  rw [hsum]
  exact intDivPos_err val hDk

end Trace86.Fmm

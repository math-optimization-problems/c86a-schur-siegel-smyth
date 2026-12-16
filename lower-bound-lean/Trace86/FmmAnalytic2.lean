module

public import Trace86.FmmAnalytic
import AuxCommon.EnergyProof


@[expose] public section

open MeasureTheory Set Real

namespace Trace86.Fmm


theorem integral_norm_pow_mul_pwPiece {e G : ℕ → ℝ} {k : ℕ} (hk : e k < e (k + 1)) (r : ℕ) :
    let m := (e k + e (k + 1)) / 2
    let h := (e (k + 1) - e k) / 2
    ∫ x, ((x - m) / h) ^ r * pwPiece e G k x =
      if r % 2 = 0 then h * (G k + G (k + 1)) / ((r + 1 : ℕ) : ℝ)
      else h * (G (k + 1) - G k) / ((r + 2 : ℕ) : ℝ) := by
  intro m h
  have hh : 0 < h := by dsimp [h]; linarith
  have hne : h ≠ 0 := hh.ne'
  have hfun : (fun x => ((x - m) / h) ^ r * pwPiece e G k x) =
      fun x => (1 / h ^ r) * ((x - m) ^ r * pwPiece e G k x) := by
    funext x; rw [div_pow]; ring
  rw [hfun, integral_const_mul, integral_pow_sub_mul_pwPiece hk m r]
  have he1 : e (k + 1) - m = h := by dsimp [m, h]; ring
  have he0 : e k - m = -h := by dsimp [m, h]; ring
  have hba : e (k + 1) - e k = 2 * h := by dsimp [h]; ring
  rw [he1, he0]
  unfold Trace86.slope
  rw [hba]
  have hpow_neg : ∀ n : ℕ, (-h) ^ n = (-1 : ℝ) ^ n * h ^ n := fun n => by
    rw [neg_eq_neg_one_mul, mul_pow]
  rw [hpow_neg (r + 1), hpow_neg (r + 2)]
  have h1 : (r + 1 : ℕ) ≠ 0 := Nat.succ_ne_zero r
  have h2 : (r + 2 : ℕ) ≠ 0 := Nat.succ_ne_zero (r + 1)
  have hr1 : ((r + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast h1
  have hr2 : ((r + 2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast h2
  rcases Nat.even_or_odd r with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · have hmod : (t + t) % 2 = 0 := by omega
    rw [ite_eq_left hmod]
    have hp1 : (-1 : ℝ) ^ (t + t + 1) = -1 := by
      rw [show t + t + 1 = 2 * t + 1 by omega, pow_succ, pow_mul]; norm_num
    have hp2 : (-1 : ℝ) ^ (t + t + 2) = 1 := by
      rw [show t + t + 2 = 2 * (t + 1) by omega, pow_mul]; norm_num
    rw [hp1, hp2]
    have hpow1 : h ^ (t + t + 1) = h ^ (t + t) * h := pow_succ h (t + t)
    have hpow2 : h ^ (t + t + 2) = h ^ (t + t) * h ^ 2 := by rw [pow_add]
    rw [hpow1, hpow2]
    field_simp [hne, hr1, hr2]
    ring
  · have hmod : (2 * t + 1) % 2 ≠ 0 := by omega
    rw [ite_eq_right hmod]
    have hp1 : (-1 : ℝ) ^ (2 * t + 1 + 1) = 1 := by
      rw [show 2 * t + 1 + 1 = 2 * (t + 1) by omega, pow_mul]; norm_num
    have hp2 : (-1 : ℝ) ^ (2 * t + 1 + 2) = -1 := by
      rw [show 2 * t + 1 + 2 = 2 * (t + 1) + 1 by omega, pow_succ, pow_mul]; norm_num
    rw [hp1, hp2]
    have hpow1 : h ^ (2 * t + 1 + 1) = h ^ (2 * t + 1) * h := pow_succ h _
    have hpow2 : h ^ (2 * t + 1 + 2) = h ^ (2 * t + 1) * h ^ 2 := by rw [pow_add]
    rw [hpow1, hpow2]
    field_simp [hne, hr1, hr2]
    ring

theorem norm_pow_shift {mP hP mC hC x : ℝ} (hP0 : hP ≠ 0) (hC0 : hC ≠ 0) (r : ℕ) :
    ((x - mP) / hP) ^ r =
      ∑ j ∈ Finset.range (r + 1),
        ((Nat.choose r j : ℕ) : ℝ) * (((mC - mP) / hP) ^ (r - j) * ((hC / hP) ^ j * ((x - mC) / hC) ^ j)) := by
  have hsplit : (x - mP) / hP = (hC / hP) * ((x - mC) / hC) + (mC - mP) / hP := by
    field_simp [hP0, hC0]; ring
  rw [hsplit, add_pow]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_pow]; ring


theorem l2l_shift_half_eq (D : ℕ) (c : ℕ → ℝ) (s v : ℝ) :
    ∑ k ∈ Finset.range (D + 1), c k * ((s + v) / 2) ^ k =
      ∑ j ∈ Finset.range (D + 1),
        (∑ k ∈ Finset.Ico j (D + 1), ((Nat.choose k j : ℕ) : ℝ) * s ^ (k - j) * (c k / (2 : ℝ) ^ k)) * v ^ j := by
  have h1 : ∀ k ∈ Finset.range (D + 1),
      c k * ((s + v) / 2) ^ k =
        ∑ j ∈ Finset.range (k + 1), ((Nat.choose k j : ℕ) : ℝ) * s ^ (k - j) * (c k / (2 : ℝ) ^ k) * v ^ j := by
    intro k _
    rw [div_pow, show (s + v) ^ k = (v + s) ^ k by ring, add_pow]
    have hmul : c k * ((∑ j ∈ Finset.range (k + 1), v ^ j * s ^ (k - j) * (Nat.choose k j : ℝ)) / (2 : ℝ) ^ k) =
        ∑ j ∈ Finset.range (k + 1), (c k / (2 : ℝ) ^ k) * (v ^ j * s ^ (k - j) * (Nat.choose k j : ℝ)) := by
      rw [mul_div_assoc', ← div_mul_eq_mul_div, Finset.mul_sum]
    rw [hmul]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [Finset.sum_congr rfl h1]
  have h2 : ∀ k ∈ Finset.range (D + 1),
      ∑ j ∈ Finset.range (k + 1), ((Nat.choose k j : ℕ) : ℝ) * s ^ (k - j) * (c k / (2 : ℝ) ^ k) * v ^ j =
        ∑ j ∈ Finset.range (D + 1),
          if j ≤ k then ((Nat.choose k j : ℕ) : ℝ) * s ^ (k - j) * (c k / (2 : ℝ) ^ k) * v ^ j else 0 := by
    intro k hk
    have hkD : k ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext j; simp only [Finset.mem_range, Finset.mem_filter]; omega
  rw [Finset.sum_congr rfl h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.sum_mul, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega


theorem log_abs_sub_norm_taylor {mA hA mB hB u v : ℝ} (hhA : 0 ≤ hA) (hhB : 0 ≤ hB)
    (hu : |u| ≤ 1) (hv : |v| ≤ 1) (hd : mA - mB ≠ 0)
    (hρ1 : (hA + hB) / |mA - mB| < 1) (P : ℕ) :
    let d := mA - mB
    let α := hA / d
    let β := -hB / d
    let ρ := (hA + hB) / |d|
    |Real.log |(mA + hA * u) - (mB + hB * v)| -
      (Real.log |d| + ∑ k ∈ Finset.range P, (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) *
        ∑ r ∈ Finset.range (k + 2), ((Nat.choose (k + 1) r : ℕ) : ℝ) * (α * u) ^ r * (β * v) ^ (k + 1 - r))| ≤
      ρ ^ (P + 1) / (((P + 1 : ℕ) : ℝ) * (1 - ρ)) := by
  intro d α β ρ
  set w := α * u + β * v with hw_def
  have hρ0 : 0 ≤ ρ := div_nonneg (by linarith) (abs_nonneg d)
  have hw_le : |w| ≤ ρ := by
    calc |α * u + β * v| ≤ |α * u| + |β * v| := abs_add_le _ _
      _ = |α| * |u| + |β| * |v| := by rw [abs_mul, abs_mul]
      _ ≤ |α| * 1 + |β| * 1 := by gcongr
      _ = ρ := by
        dsimp [α, β, ρ]
        rw [mul_one, mul_one, abs_div, abs_div, abs_neg, abs_of_nonneg hhA, abs_of_nonneg hhB, add_div]
  have h1w_pos : 0 < 1 + w := by linarith [(abs_lt.mp (hw_le.trans_lt hρ1)).1]
  have hfac : (mA + hA * u) - (mB + hB * v) = d * (1 + w) := by
    dsimp [d, w, α, β]; field_simp [hd]; ring
  have hlog : Real.log |(mA + hA * u) - (mB + hB * v)| = Real.log |d| + Real.log (1 + w) := by
    rw [hfac, abs_mul, abs_of_pos h1w_pos, Real.log_mul (abs_ne_zero.mpr hd) h1w_pos.ne']
  rw [hlog]
  have hbin : ∀ k : ℕ, (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) *
      ∑ r ∈ Finset.range (k + 2), ((Nat.choose (k + 1) r : ℕ) : ℝ) * (α * u) ^ r * (β * v) ^ (k + 1 - r) =
      (-1 : ℝ) ^ k * w ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := by
    intro k
    rw [hw_def, add_pow]
    have hsum : ∑ r ∈ Finset.range (k + 2),
        ((Nat.choose (k + 1) r : ℕ) : ℝ) * (α * u) ^ r * (β * v) ^ (k + 1 - r) =
        ∑ r ∈ Finset.range (k + 2), (α * u) ^ r * (β * v) ^ (k + 1 - r) * (Nat.choose (k + 1) r : ℝ) :=
      Finset.sum_congr rfl fun r _ => by ring
    rw [hsum]; ring
  simp_rw [hbin]
  have hsub : Real.log |d| + Real.log (1 + w) -
      (Real.log |d| + ∑ k ∈ Finset.range P, (-1 : ℝ) ^ k * w ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) =
      Real.log (1 + w) - ∑ k ∈ Finset.range P, (-1 : ℝ) ^ k * w ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := by ring
  rw [hsub]
  exact log_one_add_taylor_bound hρ0 hρ1 hw_le P


theorem Hk_antitone_on_Icc_0_2 : AntitoneOn Trace86.Hk (Set.Icc 0 2) := by
  have hlog2 : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    linarith [Real.exp_one_gt_d9]
  refine antitoneOn_of_deriv_nonpos (convex_Icc 0 2) Trace86.continuous_Hk.continuousOn ?_ ?_
  · intro x hx
    rw [interior_Icc] at hx
    exact (Trace86.hasDerivAt_Hk hx.1.ne').differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [(Trace86.hasDerivAt_Hk hx.1.ne').deriv]
    unfold Trace86.Hd
    have hlx : Real.log x ≤ Real.log 2 := Real.log_le_log hx.1 hx.2.le
    nlinarith [hx.1]

theorem Hk_bounds_of_abs_mem {t rmin rmax : ℝ} (h0 : 0 ≤ rmin) (hlo : rmin ≤ |t|)
    (hhi : |t| ≤ rmax) (h2 : rmax ≤ 2) :
    Trace86.Hk rmax ≤ Trace86.Hk t ∧ Trace86.Hk t ≤ Trace86.Hk rmin := by
  have heq : Trace86.Hk t = Trace86.Hk |t| := by
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht]
    · rw [abs_of_nonpos ht, Trace86.Hk_neg]
  rw [heq]
  exact ⟨Hk_antitone_on_Icc_0_2 ⟨by linarith, by linarith⟩ ⟨by linarith, h2⟩ hhi,
         Hk_antitone_on_Icc_0_2 ⟨h0, by linarith⟩ ⟨by linarith, by linarith⟩ hlo⟩

theorem Hd_deg3_taylor_bound {t0 h u : ℝ} (hh : 0 ≤ h) (ht : h < |t0|) (hu : |u| ≤ 1) :
    |Trace86.Hd (t0 - h * u) -
      (Trace86.Hd t0 - h * Real.log |t0| * u + h ^ 2 / (2 * t0) * u ^ 2 + h ^ 3 / (6 * t0 ^ 2) * u ^ 3)| ≤
      h ^ 4 / (12 * (|t0| - h) ^ 3) := by
  have ht0_ne : t0 ≠ 0 := by intro h0; subst h0; simp at ht; linarith
  have h1 : ∀ s ∈ uIcc (0 : ℝ) u, t0 - h * s ≠ 0 := by
    intro s hs
    have hsabs : |s| ≤ 1 := by
      rcases le_total 0 u with hu0 | hu0
      · rw [uIcc_of_le hu0] at hs
        rw [abs_of_nonneg hs.1]; exact hs.2.trans ((le_abs_self u).trans hu)
      · rw [uIcc_of_ge hu0] at hs
        rw [abs_of_nonpos hs.2]; linarith [(abs_le.mp hu).1, hs.1]
    have hhs : |h * s| ≤ h := by rw [abs_mul, abs_of_nonneg hh]; nlinarith
    intro h0
    have : |t0| = |h * s| := by rw [show t0 = h * s by linarith]
    linarith
  set R : ℝ → ℝ := fun s => Trace86.Hd (t0 - h * s) -
    (Trace86.Hd t0 - h * Real.log |t0| * s + h ^ 2 / (2 * t0) * s ^ 2 + h ^ 3 / (6 * t0 ^ 2) * s ^ 3)
  set ρ := h / |t0|
  have hρ0 : 0 ≤ ρ := div_nonneg hh (abs_nonneg t0)
  have hρ1 : ρ < 1 := (div_lt_one (abs_pos.mpr ht0_ne)).mpr ht
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) u, HasDerivAt R
      (-h * (Real.log (1 + (-h / t0) * s) - ((-h / t0) * s - ((-h / t0) * s) ^ 2 / 2))) s := by
    intro s hs
    have hne := h1 s hs
    have hlin : HasDerivAt (fun x => t0 - h * x) (-h) s := by
      simpa only [zero_sub, mul_one] using (hasDerivAt_const s t0).fun_sub ((hasDerivAt_id' s).const_mul h)
    have hHd : HasDerivAt (fun x => Trace86.Hd (t0 - h * x)) (Real.log (t0 - h * s) * (-h)) s := by
      simpa only [Function.comp_def] using (Trace86.hasDerivAt_Hd hne).comp s hlin
    have hpoly : HasDerivAt (fun x => Trace86.Hd t0 - h * Real.log |t0| * x + h ^ 2 / (2 * t0) * x ^ 2 + h ^ 3 / (6 * t0 ^ 2) * x ^ 3)
        (0 - h * Real.log |t0| * 1 + h ^ 2 / (2 * t0) * (2 * s ^ 1) + h ^ 3 / (6 * t0 ^ 2) * (3 * s ^ 2)) s := by
      have p1 := (hasDerivAt_const s (Trace86.Hd t0)).sub ((hasDerivAt_id' s).const_mul (h * Real.log |t0|))
      have p2 := (hasDerivAt_pow 2 s).const_mul (h ^ 2 / (2 * t0))
      have p3 := (hasDerivAt_pow 3 s).const_mul (h ^ 3 / (6 * t0 ^ 2))
      convert (p1.add p2).add p3 using 1
    convert hHd.sub hpoly using 1
    have hfac : t0 - h * s = t0 * (1 + (-h / t0) * s) := by field_simp [ht0_ne]; ring
    have hsabs : |s| ≤ 1 := by
      rcases le_total 0 u with hu0 | hu0
      · rw [uIcc_of_le hu0] at hs; rw [abs_of_nonneg hs.1]; exact hs.2.trans ((le_abs_self u).trans hu)
      · rw [uIcc_of_ge hu0] at hs; rw [abs_of_nonpos hs.2]; linarith [(abs_le.mp hu).1, hs.1]
    have harg_pos : 0 < 1 + (-h / t0) * s := by
      have : |(-h / t0) * s| ≤ ρ := by
        rw [abs_mul, abs_div, abs_neg, abs_of_nonneg hh]; dsimp [ρ]; nlinarith
      linarith [(abs_lt.mp (this.trans_lt hρ1)).1]
    have hlog : Real.log (t0 - h * s) = Real.log |t0| + Real.log (1 + (-h / t0) * s) := by
      rw [← Real.log_abs, hfac, abs_mul, abs_of_pos harg_pos, Real.log_mul (abs_ne_zero.mpr ht0_ne) harg_pos.ne']
    rw [hlog]; field_simp [ht0_ne]; ring
  have hcont_d : ContinuousOn (fun s => -h * (Real.log (1 + (-h / t0) * s) - ((-h / t0) * s - ((-h / t0) * s) ^ 2 / 2)))
      (uIcc (0 : ℝ) u) := by
    refine continuousOn_const.mul (ContinuousOn.sub ?_ (by fun_prop))
    refine ContinuousOn.log (by fun_prop) fun s hs => ?_
    have hne := h1 s hs
    have hfac : t0 - h * s = t0 * (1 + (-h / t0) * s) := by field_simp [ht0_ne]; ring
    intro h0; apply hne; rw [hfac, h0, mul_zero]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_d.intervalIntegrable
  have hR0 : R 0 = 0 := by simp [R]
  rw [hR0, sub_zero] at hftc
  change |R u| ≤ _
  rw [← hftc]
  have hstep : ∀ s, |s| ≤ 1 →
      |-h * (Real.log (1 + (-h / t0) * s) - ((-h / t0) * s - ((-h / t0) * s) ^ 2 / 2))| ≤
        h * (ρ * |s|) ^ 3 / (3 * (1 - ρ)) := by
    intro s hs
    have hws : |(-h / t0) * s| ≤ ρ * |s| := by
      rw [abs_mul, abs_div, abs_neg, abs_of_nonneg hh]
    have hρs0 : 0 ≤ ρ * |s| := mul_nonneg hρ0 (abs_nonneg s)
    have hρs1 : ρ * |s| < 1 := lt_of_le_of_lt (mul_le_of_le_one_right hρ0 hs) hρ1
    have htay := log_one_add_taylor_bound hρs0 hρs1 hws 2
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at htay
    norm_num at htay
    have hden : 1 - ρ ≤ 1 - ρ * |s| := sub_le_sub_left (mul_le_of_le_one_right hρ0 hs) 1
    have h1mρ : 0 < 1 - ρ := by linarith
    have hle1 : (ρ * |s|) ^ 3 / (3 * (1 - ρ * |s|)) ≤ (ρ * |s|) ^ 3 / (3 * (1 - ρ)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    rw [abs_mul, abs_neg, abs_of_nonneg hh]
    have htay' : |Real.log (1 + -h / t0 * s) - (-h / t0 * s - (-h / t0 * s) ^ 2 / 2)| ≤
        (ρ * |s|) ^ 3 / (3 * (1 - ρ * |s|)) := by
      convert htay using 2; ring
    have hmul := mul_le_mul_of_nonneg_left (htay'.trans hle1) hh
    linarith [show h * ((ρ * |s|) ^ 3 / (3 * (1 - ρ))) = h * (ρ * |s|) ^ 3 / (3 * (1 - ρ)) by ring]
  have hfin : h * ρ ^ 3 / (12 * (1 - ρ)) ≤ h ^ 4 / (12 * (|t0| - h) ^ 3) := by
    have h1m : 1 - ρ = (|t0| - h) / |t0| := by dsimp [ρ]; field_simp [abs_ne_zero.mpr ht0_ne]
    have hsub_pos : 0 < |t0| - h := by linarith
    have hat0 : 0 < |t0| := abs_pos.mpr ht0_ne
    rw [h1m]
    dsimp [ρ]
    have hlhs : h * (h / |t0|) ^ 3 / (12 * ((|t0| - h) / |t0|)) = h ^ 4 / (12 * |t0| ^ 2 * (|t0| - h)) := by
      field_simp [hat0.ne', hsub_pos.ne']
    rw [hlhs]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    have : (|t0| - h) ^ 2 ≤ |t0| ^ 2 := by nlinarith [hh, hsub_pos]
    nlinarith
  rcases le_total 0 u with hu0 | hu0
  · have hu1 : u ≤ 1 := by rwa [abs_of_nonneg hu0] at hu
    have hmono := intervalIntegral.norm_integral_le_integral_norm (f := fun s : ℝ => -h * (Real.log (1 + (-h / t0) * s) - ((-h / t0) * s - ((-h / t0) * s) ^ 2 / 2))) (μ := volume) hu0
    rw [Real.norm_eq_abs] at hmono
    have hint2 : IntervalIntegrable (fun s : ℝ => h * (ρ * s) ^ 3 / (3 * (1 - ρ))) volume 0 u :=
      (by fun_prop : Continuous fun s : ℝ => h * (ρ * s) ^ 3 / (3 * (1 - ρ))).intervalIntegrable 0 u
    have hbound := hmono.trans (intervalIntegral.integral_mono_on hu0 hcont_d.intervalIntegrable.norm hint2 fun s hs => by
      rw [Real.norm_eq_abs]
      have hs1 : |s| ≤ 1 := by rw [abs_of_nonneg hs.1]; linarith [hs.2, hu1]
      simpa [abs_of_nonneg hs.1] using hstep s hs1)
    have heval : ∫ s in (0 : ℝ)..u, h * (ρ * s) ^ 3 / (3 * (1 - ρ)) =
        h * ρ ^ 3 / (12 * (1 - ρ)) * u ^ 4 := by
      have hf : (fun s : ℝ => h * (ρ * s) ^ 3 / (3 * (1 - ρ))) =
          fun s => (h * ρ ^ 3 / (3 * (1 - ρ))) * s ^ 3 := by funext s; ring
      rw [hf, intervalIntegral.integral_const_mul, integral_pow]
      have h1mρne : 1 - ρ ≠ 0 := by linarith
      norm_num; field_simp [h1mρne]; ring
    rw [heval] at hbound
    have hu4 : u ^ 4 ≤ 1 := by
      have : u ^ 4 ≤ 1 ^ 4 := pow_le_pow_left₀ hu0 hu1 4
      simpa using this
    have hpos_c : 0 ≤ h * ρ ^ 3 / (12 * (1 - ρ)) := by
      have : 0 < 1 - ρ := by linarith
      positivity
    exact hbound.trans ((mul_le_of_le_one_right hpos_c hu4).trans hfin)
  · rw [intervalIntegral.integral_symm, abs_neg]
    have hu1 : -u ≤ 1 := by have := abs_of_nonpos hu0; linarith
    have hmono := intervalIntegral.norm_integral_le_integral_norm (f := fun s : ℝ => -h * (Real.log (1 + (-h / t0) * s) - ((-h / t0) * s - ((-h / t0) * s) ^ 2 / 2))) (μ := volume) hu0
    rw [Real.norm_eq_abs] at hmono
    have hint2 : IntervalIntegrable (fun s : ℝ => h * (ρ * (-s)) ^ 3 / (3 * (1 - ρ))) volume u 0 :=
      (by fun_prop : Continuous fun s : ℝ => h * (ρ * (-s)) ^ 3 / (3 * (1 - ρ))).intervalIntegrable u 0
    have hbound := hmono.trans (intervalIntegral.integral_mono_on hu0 hcont_d.intervalIntegrable.symm.norm hint2 fun s hs => by
      rw [Real.norm_eq_abs]
      have hs1 : |s| ≤ 1 := by rw [abs_of_nonpos hs.2]; linarith [hs.1, hu1]
      simpa [abs_of_nonpos hs.2] using hstep s hs1)
    have heval : ∫ s in u..(0 : ℝ), h * (ρ * (-s)) ^ 3 / (3 * (1 - ρ)) =
        h * ρ ^ 3 / (12 * (1 - ρ)) * (-u) ^ 4 := by
      have hf : (fun s : ℝ => h * (ρ * (-s)) ^ 3 / (3 * (1 - ρ))) =
          fun s => (h * ρ ^ 3 / (3 * (1 - ρ))) * (-s) ^ 3 := by funext s; ring
      rw [hf, intervalIntegral.integral_const_mul]
      have hch : ∫ s in u..(0 : ℝ), (-s) ^ 3 = ∫ t in (0 : ℝ)..(-u), t ^ 3 := by
        simpa only [neg_zero] using intervalIntegral.integral_comp_neg (f := fun t : ℝ => t ^ 3) (a := u) (b := 0)
      rw [hch, integral_pow]
      have h1mρne : 1 - ρ ≠ 0 := by linarith
      norm_num; field_simp [h1mρne]; ring
    rw [heval] at hbound
    have hu4 : (-u) ^ 4 ≤ 1 := by
      have : (-u) ^ 4 ≤ 1 ^ 4 := pow_le_pow_left₀ (by linarith) hu1 4
      simpa using this
    have hpos_c : 0 ≤ h * ρ ^ 3 / (12 * (1 - ρ)) := by
      have : 0 < 1 - ρ := by linarith
      positivity
    exact hbound.trans ((mul_le_of_le_one_right hpos_c hu4).trans hfin)

theorem Hk_deg3_taylor_bound {t0 h u : ℝ} (hh : 0 ≤ h) (ht : h < |t0|) (hu : |u| ≤ 1) :
    |Trace86.Hk (t0 - h * u) -
      (Trace86.Hk t0 - h * Trace86.Hd t0 * u + h ^ 2 / 2 * Real.log |t0| * u ^ 2 - h ^ 3 / (6 * t0) * u ^ 3)| ≤
      h ^ 4 / (24 * (|t0| - h) ^ 2) := by
  have ht0_ne : t0 ≠ 0 := by intro h0; subst h0; simp at ht; linarith
  have hsub_pos : 0 < |t0| - h := by linarith
  set R : ℝ → ℝ := fun s => Trace86.Hk (t0 - h * s) -
    (Trace86.Hk t0 - h * Trace86.Hd t0 * s + h ^ 2 / 2 * Real.log |t0| * s ^ 2 - h ^ 3 / (6 * t0) * s ^ 3)
  set D : ℝ → ℝ := fun s => -h * (Trace86.Hd (t0 - h * s) -
    (Trace86.Hd t0 - h * Real.log |t0| * s + h ^ 2 / (2 * t0) * s ^ 2))
  have h1 : ∀ s ∈ uIcc (0 : ℝ) u, t0 - h * s ≠ 0 := by
    intro s hs
    have hsabs : |s| ≤ 1 := by
      rcases le_total 0 u with hu0 | hu0
      · rw [uIcc_of_le hu0] at hs; rw [abs_of_nonneg hs.1]; exact hs.2.trans ((le_abs_self u).trans hu)
      · rw [uIcc_of_ge hu0] at hs; rw [abs_of_nonpos hs.2]; linarith [(abs_le.mp hu).1, hs.1]
    have hhs : |h * s| ≤ h := by rw [abs_mul, abs_of_nonneg hh]; nlinarith
    intro h0
    have : |t0| = |h * s| := by rw [show t0 = h * s by linarith]
    linarith
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) u, HasDerivAt R (D s) s := by
    intro s hs
    have hlin : HasDerivAt (fun x => t0 - h * x) (-h) s := by
      simpa only [zero_sub, mul_one] using (hasDerivAt_const s t0).fun_sub ((hasDerivAt_id' s).const_mul h)
    have hHk : HasDerivAt (fun x => Trace86.Hk (t0 - h * x)) (Trace86.Hd (t0 - h * s) * (-h)) s := by
      simpa only [Function.comp_def] using (Trace86.hasDerivAt_Hk (h1 s hs)).comp s hlin
    have hpoly : HasDerivAt (fun x => Trace86.Hk t0 - h * Trace86.Hd t0 * x + h ^ 2 / 2 * Real.log |t0| * x ^ 2 - h ^ 3 / (6 * t0) * x ^ 3)
        (0 - h * Trace86.Hd t0 * 1 + h ^ 2 / 2 * Real.log |t0| * (2 * s ^ 1) - h ^ 3 / (6 * t0) * (3 * s ^ 2)) s := by
      have p1 := (hasDerivAt_const s (Trace86.Hk t0)).sub ((hasDerivAt_id' s).const_mul (h * Trace86.Hd t0))
      have p2 := (hasDerivAt_pow 2 s).const_mul (h ^ 2 / 2 * Real.log |t0|)
      have p3 := (hasDerivAt_pow 3 s).const_mul (h ^ 3 / (6 * t0))
      convert (p1.add p2).sub p3 using 1
    convert hHk.sub hpoly using 1; dsimp [D]; field_simp [ht0_ne]; ring
  have hcontD : Continuous D := by
    dsimp [D]
    exact continuous_const.mul ((Trace86.continuous_Hd.comp (continuous_const.sub (continuous_const.mul continuous_id))).sub (by fun_prop))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcontD.intervalIntegrable 0 u)
  have hR0 : R 0 = 0 := by simp [R]
  rw [hR0, sub_zero] at hftc
  change |R u| ≤ _
  rw [← hftc]
  have hDstep : ∀ s, |s| ≤ 1 → |D s| ≤ h ^ 4 * |s| ^ 3 / (6 * (|t0| - h) ^ 2) := by
    intro s hs
    by_cases hs0 : s = 0
    · subst hs0; simp [D]
    · have hhd2 : |Trace86.Hd (t0 - h * s) - (Trace86.Hd t0 - h * Real.log |t0| * s + h ^ 2 / (2 * t0) * s ^ 2)| ≤
          h ^ 3 * |s| ^ 3 / (6 * (|t0| - h) ^ 2) := by
        set G : ℝ → ℝ := fun v => Trace86.Hd (t0 - h * v) -
          (Trace86.Hd t0 - h * Real.log |t0| * v + h ^ 2 / (2 * t0) * v ^ 2)
        set g' : ℝ → ℝ := fun v => -h * (Real.log (1 + (-h / t0) * v) - (-h / t0) * v)
        have hv1 : ∀ v ∈ uIcc (0 : ℝ) s, t0 - h * v ≠ 0 := by
          intro v hv
          have hvabs : |v| ≤ 1 := by
            rcases le_total 0 s with hs' | hs'
            · rw [uIcc_of_le hs'] at hv; rw [abs_of_nonneg hv.1]; exact hv.2.trans ((le_abs_self s).trans hs)
            · rw [uIcc_of_ge hs'] at hv; rw [abs_of_nonpos hv.2]; linarith [(abs_le.mp hs).1, hv.1]
          have : |h * v| ≤ h := by rw [abs_mul, abs_of_nonneg hh]; nlinarith
          intro h0
          have : |t0| = |h * v| := by rw [show t0 = h * v by linarith]
          linarith
        have hgderiv : ∀ v ∈ uIcc (0 : ℝ) s, HasDerivAt G (g' v) v := by
          intro v hv
          have hlin : HasDerivAt (fun x => t0 - h * x) (-h) v := by
            simpa only [zero_sub, mul_one] using (hasDerivAt_const v t0).fun_sub ((hasDerivAt_id' v).const_mul h)
          have hHd' : HasDerivAt (fun x => Trace86.Hd (t0 - h * x)) (Real.log (t0 - h * v) * (-h)) v := by
            simpa only [Function.comp_def] using (Trace86.hasDerivAt_Hd (hv1 v hv)).comp v hlin
          have hpol : HasDerivAt (fun x => Trace86.Hd t0 - h * Real.log |t0| * x + h ^ 2 / (2 * t0) * x ^ 2)
              (0 - h * Real.log |t0| * 1 + h ^ 2 / (2 * t0) * (2 * v ^ 1)) v := by
            have p1 := (hasDerivAt_const v (Trace86.Hd t0)).sub ((hasDerivAt_id' v).const_mul (h * Real.log |t0|))
            have p2 := (hasDerivAt_pow 2 v).const_mul (h ^ 2 / (2 * t0))
            convert p1.add p2 using 1
          convert hHd'.sub hpol using 1
          have hfac : t0 - h * v = t0 * (1 + (-h / t0) * v) := by field_simp [ht0_ne]; ring
          have hvabs : |v| ≤ 1 := by
            rcases le_total 0 s with hs' | hs'
            · rw [uIcc_of_le hs'] at hv; rw [abs_of_nonneg hv.1]; exact hv.2.trans ((le_abs_self s).trans hs)
            · rw [uIcc_of_ge hs'] at hv; rw [abs_of_nonpos hv.2]; linarith [(abs_le.mp hs).1, hv.1]
          have harg_pos : 0 < 1 + (-h / t0) * v := by
            have hle_v : |(-h / t0) * v| ≤ h / |t0| := by
              rw [abs_mul, abs_div, abs_neg, abs_of_nonneg hh]; nlinarith [div_nonneg hh (abs_nonneg t0)]
            have hlt_1 : h / |t0| < 1 := (div_lt_one (abs_pos.mpr ht0_ne)).mpr ht
            linarith [(abs_lt.mp (hle_v.trans_lt hlt_1)).1]
          have hlog : Real.log (t0 - h * v) = Real.log |t0| + Real.log (1 + (-h / t0) * v) := by
            rw [← Real.log_abs, hfac, abs_mul, abs_of_pos harg_pos, Real.log_mul (abs_ne_zero.mpr ht0_ne) harg_pos.ne']
          dsimp [g']; rw [hlog]; field_simp [ht0_ne]; ring
        have hgcont : ContinuousOn g' (uIcc (0 : ℝ) s) := by
          refine continuousOn_const.mul (ContinuousOn.sub ?_ (by fun_prop))
          refine ContinuousOn.log (by fun_prop) fun v hv => ?_
          have hne := hv1 v hv
          have hfac : t0 - h * v = t0 * (1 + (-h / t0) * v) := by field_simp [ht0_ne]; ring
          intro h0; apply hne; rw [hfac, h0, mul_zero]
        have hgftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hgderiv hgcont.intervalIntegrable
        have hG0 : G 0 = 0 := by simp [G]
        rw [hG0, sub_zero] at hgftc
        change |G s| ≤ _
        rw [← hgftc]
        have hgstep : ∀ v, |v| ≤ 1 → |g' v| ≤ h ^ 3 * |v| ^ 2 / (2 * (|t0| - h) ^ 2) := by
          intro v hv
          set ρ := h / |t0|
          have hρ0 : 0 ≤ ρ := div_nonneg hh (abs_nonneg t0)
          have hρ1 : ρ < 1 := (div_lt_one (abs_pos.mpr ht0_ne)).mpr ht
          have hwv : |(-h / t0) * v| ≤ ρ * |v| := by rw [abs_mul, abs_div, abs_neg, abs_of_nonneg hh]
          have hρv1 : ρ * |v| < 1 := lt_of_le_of_lt (mul_le_of_le_one_right hρ0 hv) hρ1
          have htay := log_one_add_taylor_bound (mul_nonneg hρ0 (abs_nonneg v)) hρv1 hwv 1
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at htay
          norm_num at htay
          have h1m : 1 - ρ ≤ 1 - ρ * |v| := sub_le_sub_left (mul_le_of_le_one_right hρ0 hv) 1
          have hle1 : (ρ * |v|) ^ 2 / (2 * (1 - ρ * |v|)) ≤ (ρ * |v|) ^ 2 / (2 * (1 - ρ)) :=
            div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
          dsimp [g']; rw [abs_mul, abs_neg, abs_of_nonneg hh]
          have hmul := mul_le_mul_of_nonneg_left (htay.trans hle1) hh
          have hfin2 : h * ((ρ * |v|) ^ 2 / (2 * (1 - ρ))) ≤ h ^ 3 * |v| ^ 2 / (2 * (|t0| - h) ^ 2) := by
            have h1meq : 1 - ρ = (|t0| - h) / |t0| := by dsimp [ρ]; field_simp [abs_ne_zero.mpr ht0_ne]
            have hat0 : 0 < |t0| := abs_pos.mpr ht0_ne
            rw [h1meq]; dsimp [ρ]
            have hlhs : h * ((h / |t0| * |v|) ^ 2 / (2 * ((|t0| - h) / |t0|))) =
                h ^ 3 * |v| ^ 2 / (2 * |t0| * (|t0| - h)) := by
              field_simp [hat0.ne', hsub_pos.ne']
            rw [hlhs]
            exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
          exact hmul.trans hfin2
        rcases le_total 0 s with hs' | hs'
        · have hs1 : s ≤ 1 := by rwa [abs_of_nonneg hs'] at hs
          have hmono := intervalIntegral.norm_integral_le_integral_norm (f := g') (μ := volume) hs'
          rw [Real.norm_eq_abs] at hmono
          have hint2 : IntervalIntegrable (fun v : ℝ => h ^ 3 * v ^ 2 / (2 * (|t0| - h) ^ 2)) volume 0 s :=
            (by fun_prop : Continuous fun v : ℝ => h ^ 3 * v ^ 2 / (2 * (|t0| - h) ^ 2)).intervalIntegrable 0 s
          have hbd := hmono.trans (intervalIntegral.integral_mono_on hs' hgcont.intervalIntegrable.norm hint2 fun v hv => by
            rw [Real.norm_eq_abs]
            have hv1' : |v| ≤ 1 := by rw [abs_of_nonneg hv.1]; linarith [hv.2, hs1]
            simpa [abs_of_nonneg hv.1] using hgstep v hv1')
          have hev : ∫ v in (0 : ℝ)..s, h ^ 3 * v ^ 2 / (2 * (|t0| - h) ^ 2) = h ^ 3 * s ^ 3 / (6 * (|t0| - h) ^ 2) := by
            have hf : (fun v : ℝ => h ^ 3 * v ^ 2 / (2 * (|t0| - h) ^ 2)) =
                fun v => (h ^ 3 / (2 * (|t0| - h) ^ 2)) * v ^ 2 := by funext v; ring
            rw [hf, intervalIntegral.integral_const_mul, integral_pow]
            norm_num; field_simp [hsub_pos.ne']; ring
          rw [hev] at hbd; rw [abs_of_nonneg hs']; exact hbd
        · rw [intervalIntegral.integral_symm, abs_neg]
          have hs1 : -s ≤ 1 := by have := abs_of_nonpos hs'; linarith
          have hmono := intervalIntegral.norm_integral_le_integral_norm (f := g') (μ := volume) hs'
          rw [Real.norm_eq_abs] at hmono
          have hint2 : IntervalIntegrable (fun v : ℝ => h ^ 3 * (-v) ^ 2 / (2 * (|t0| - h) ^ 2)) volume s 0 :=
            (by fun_prop : Continuous fun v : ℝ => h ^ 3 * (-v) ^ 2 / (2 * (|t0| - h) ^ 2)).intervalIntegrable s 0
          have hbd := hmono.trans (intervalIntegral.integral_mono_on hs' hgcont.intervalIntegrable.symm.norm hint2 fun v hv => by
            rw [Real.norm_eq_abs]
            have hv1' : |v| ≤ 1 := by rw [abs_of_nonpos hv.2]; linarith [hv.1, hs1]
            simpa [abs_of_nonpos hv.2] using hgstep v hv1')
          have hev : ∫ v in s..(0 : ℝ), h ^ 3 * (-v) ^ 2 / (2 * (|t0| - h) ^ 2) = h ^ 3 * (-s) ^ 3 / (6 * (|t0| - h) ^ 2) := by
            have hf : (fun v : ℝ => h ^ 3 * (-v) ^ 2 / (2 * (|t0| - h) ^ 2)) =
                fun v => (h ^ 3 / (2 * (|t0| - h) ^ 2)) * (-v) ^ 2 := by funext v; ring
            rw [hf, intervalIntegral.integral_const_mul]
            have hch : ∫ v in s..(0 : ℝ), (-v) ^ 2 = ∫ t in (0 : ℝ)..(-s), t ^ 2 := by
              simpa only [neg_zero] using intervalIntegral.integral_comp_neg (f := fun t : ℝ => t ^ 2) (a := s) (b := 0)
            rw [hch, integral_pow]
            norm_num; field_simp [hsub_pos.ne']; ring
          rw [hev] at hbd; rw [abs_of_nonpos hs']; exact hbd
      dsimp [D]; rw [abs_mul, abs_neg, abs_of_nonneg hh]
      have := mul_le_mul_of_nonneg_left hhd2 hh
      linarith [show h * (h ^ 3 * |s| ^ 3 / (6 * (|t0| - h) ^ 2)) = h ^ 4 * |s| ^ 3 / (6 * (|t0| - h) ^ 2) by ring]
  rcases le_total 0 u with hu0 | hu0
  · have hu1 : u ≤ 1 := by rwa [abs_of_nonneg hu0] at hu
    have hmono := intervalIntegral.norm_integral_le_integral_norm (f := D) (μ := volume) hu0
    rw [Real.norm_eq_abs] at hmono
    have hint2 : IntervalIntegrable (fun s : ℝ => h ^ 4 * s ^ 3 / (6 * (|t0| - h) ^ 2)) volume 0 u :=
      (by fun_prop : Continuous fun s : ℝ => h ^ 4 * s ^ 3 / (6 * (|t0| - h) ^ 2)).intervalIntegrable 0 u
    have hbd := hmono.trans (intervalIntegral.integral_mono_on hu0 (hcontD.intervalIntegrable 0 u).norm hint2 fun s hs => by
      rw [Real.norm_eq_abs]
      have hs1 : |s| ≤ 1 := by rw [abs_of_nonneg hs.1]; linarith [hs.2, hu1]
      simpa [abs_of_nonneg hs.1] using hDstep s hs1)
    have hev : ∫ s in (0 : ℝ)..u, h ^ 4 * s ^ 3 / (6 * (|t0| - h) ^ 2) = h ^ 4 / (24 * (|t0| - h) ^ 2) * u ^ 4 := by
      have hf : (fun s : ℝ => h ^ 4 * s ^ 3 / (6 * (|t0| - h) ^ 2)) =
          fun s => (h ^ 4 / (6 * (|t0| - h) ^ 2)) * s ^ 3 := by funext s; ring
      rw [hf, intervalIntegral.integral_const_mul, integral_pow]
      norm_num; field_simp [hsub_pos.ne']; ring
    rw [hev] at hbd
    have hu4 : u ^ 4 ≤ 1 := by simpa using pow_le_pow_left₀ hu0 hu1 4
    exact hbd.trans (mul_le_of_le_one_right (by positivity) hu4)
  · rw [intervalIntegral.integral_symm, abs_neg]
    have hu1 : -u ≤ 1 := by have := abs_of_nonpos hu0; linarith
    have hmono := intervalIntegral.norm_integral_le_integral_norm (f := D) (μ := volume) hu0
    rw [Real.norm_eq_abs] at hmono
    have hint2 : IntervalIntegrable (fun s : ℝ => h ^ 4 * (-s) ^ 3 / (6 * (|t0| - h) ^ 2)) volume u 0 :=
      (by fun_prop : Continuous fun s : ℝ => h ^ 4 * (-s) ^ 3 / (6 * (|t0| - h) ^ 2)).intervalIntegrable u 0
    have hbd := hmono.trans (intervalIntegral.integral_mono_on hu0 (hcontD.intervalIntegrable 0 u).symm.norm hint2 fun s hs => by
      rw [Real.norm_eq_abs]
      have hs1 : |s| ≤ 1 := by rw [abs_of_nonpos hs.2]; linarith [hs.1, hu1]
      simpa [abs_of_nonpos hs.2] using hDstep s hs1)
    have hev : ∫ s in u..(0 : ℝ), h ^ 4 * (-s) ^ 3 / (6 * (|t0| - h) ^ 2) = h ^ 4 / (24 * (|t0| - h) ^ 2) * (-u) ^ 4 := by
      have hf : (fun s : ℝ => h ^ 4 * (-s) ^ 3 / (6 * (|t0| - h) ^ 2)) =
          fun s => (h ^ 4 / (6 * (|t0| - h) ^ 2)) * (-s) ^ 3 := by funext s; ring
      rw [hf, intervalIntegral.integral_const_mul]
      have hch : ∫ s in u..(0 : ℝ), (-s) ^ 3 = ∫ t in (0 : ℝ)..(-u), t ^ 3 := by
        simpa only [neg_zero] using intervalIntegral.integral_comp_neg (f := fun t : ℝ => t ^ 3) (a := u) (b := 0)
      rw [hch, integral_pow]
      norm_num; field_simp [hsub_pos.ne']; ring
    rw [hev] at hbd
    have hu4 : (-u) ^ 4 ≤ 1 := by simpa using pow_le_pow_left₀ (by linarith) hu1 4
    exact hbd.trans (mul_le_of_le_one_right (by positivity) hu4)


theorem quad_lower_vertex {b c u : ℝ} (hc : 0 < c) :
    -(b ^ 2 / (4 * c)) ≤ b * u + c * u ^ 2 := by
  have hsq : 0 ≤ c * (u + b / (2 * c)) ^ 2 := mul_nonneg hc.le (sq_nonneg _)
  have hid : c * (u + b / (2 * c)) ^ 2 = b * u + c * u ^ 2 + b ^ 2 / (4 * c) := by
    field_simp [hc.ne']; ring
  linarith

theorem quad_lower_endpoints {b c u : ℝ} (hu : |u| ≤ 1)
    (hcase : c ≤ 0 ∨ 2 * c < |b|) :
    min (-b + c) (b + c) ≤ b * u + c * u ^ 2 := by
  have hu1 : -1 ≤ u := (abs_le.mp hu).1
  have hu2 : u ≤ 1 := (abs_le.mp hu).2
  rcases hcase with hc | hbc
  · have hu2le : u ^ 2 ≤ 1 := by nlinarith
    have hcu : c ≤ c * u ^ 2 := by nlinarith
    rcases le_total 0 b with hb | hb
    · exact (min_le_left _ _).trans (by nlinarith)
    · exact (min_le_right _ _).trans (by nlinarith)
  · rcases le_total 0 c with hc0 | hc0
    · rcases le_total 0 b with hb | hb
      · rw [abs_of_nonneg hb] at hbc
        have : -b + c ≤ b * u + c * u ^ 2 := by
          have h1 : (b * u + c * u ^ 2) - (-b + c) = (u + 1) * (b + c * (u - 1)) := by ring
          have h2 : 0 ≤ u + 1 := by linarith
          have h3 : 0 ≤ b + c * (u - 1) := by nlinarith
          nlinarith
        exact (min_le_left _ _).trans this
      · rw [abs_of_nonpos hb] at hbc
        have : b + c ≤ b * u + c * u ^ 2 := by
          have h1 : (b * u + c * u ^ 2) - (b + c) = (1 - u) * (-b - c * (u + 1)) := by ring
          have h2 : 0 ≤ 1 - u := by linarith
          have h3 : 0 ≤ -b - c * (u + 1) := by nlinarith
          nlinarith
        exact (min_le_right _ _).trans this
    · have hu2le : u ^ 2 ≤ 1 := by nlinarith
      rcases le_total 0 b with hb | hb
      · exact (min_le_left _ _).trans (by nlinarith)
      · exact (min_le_right _ _).trans (by nlinarith)

theorem right_tail_monotone {β x : ℝ} (hβ : β ≤ 8) (hx : 8 ≤ x) :
    8 - β * Real.log 8 ≤ x - β * Real.log x := by
  have hmono : MonotoneOn (fun t : ℝ => t - β * Real.log t) (Set.Ici 8) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 8) ?_ ?_ ?_
    · exact continuousOn_id.sub (continuousOn_const.mul
        (Real.continuousOn_log.mono fun t ht => by
          have ht8 : 8 ≤ t := ht
          exact Set.mem_compl_singleton_iff.mpr (by linarith)))
    · intro t ht
      rw [interior_Ici] at ht
      have ht8 : 8 < t := ht
      exact ((hasDerivAt_id' t).fun_sub ((Real.hasDerivAt_log (by linarith)).const_mul β)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht8 : 8 < t := ht
      rw [((hasDerivAt_id' t).fun_sub ((Real.hasDerivAt_log (by linarith)).const_mul β)).deriv]
      have ht0 : 0 < t := by linarith
      rw [sub_nonneg, mul_inv_le_iff₀ ht0]
      linarith
  exact hmono (by simp) hx hx

end Trace86.Fmm

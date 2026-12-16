module

public import Trace86.FmmPanelDeg4
public import Trace86.FmmPureNatSound2
import Trace86.FmmPanelStep2L2LSound

@[expose] public section

open MeasureTheory Set Real AuxCore

namespace Trace86.Fmm

theorem Hk_near_quad_bounds {R t : ℝ} (hR : 0 < R) (ht : |t| ≤ R) :
    (1 / 2 : ℝ) * t ^ 2 * (Real.log R - 3 / 2) - R ^ 2 / (4 * Real.exp 1) ≤ Trace86.Hk t ∧
    Trace86.Hk t ≤ (1 / 2 : ℝ) * t ^ 2 * (Real.log R - 3 / 2) := by
  by_cases ht0 : t = 0
  · subst ht0
    unfold Trace86.Hk
    have hnonneg : 0 ≤ R ^ 2 / (4 * Real.exp 1) := by positivity
    constructor
    · norm_num; linarith
    · norm_num
  · have habs_pos : 0 < |t| := abs_pos.mpr ht0
    have hHk_eq : Trace86.Hk t = (1 / 2 : ℝ) * t ^ 2 * (Real.log |t| - 3 / 2) := by
      unfold Trace86.Hk; rw [Real.log_abs]; ring
    rw [hHk_eq]
    constructor
    · set v : ℝ := |t| / R
      have hv_pos : 0 < v := div_pos habs_pos hR
      have hv_sq_pos : 0 < v ^ 2 := sq_pos_of_pos hv_pos
      have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
      have hy_pos : 0 < 1 / (Real.exp 1 * v ^ 2) := by positivity
      have hlog_le := Real.log_le_sub_one_of_pos hy_pos
      have hlog_y : Real.log (1 / (Real.exp 1 * v ^ 2)) = -1 - 2 * Real.log v := by
        rw [one_div, Real.log_inv, Real.log_mul he_pos.ne' hv_sq_pos.ne', Real.log_exp, Real.log_pow]
        push_cast; ring
      rw [hlog_y] at hlog_le
      have h1 : -2 * Real.log v ≤ 1 / (Real.exp 1 * v ^ 2) := by linarith
      have h2 : -(v ^ 2 * Real.log v) ≤ 1 / (2 * Real.exp 1) := by
        have hm := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ v ^ 2 / 2)
        have hL : v ^ 2 / 2 * (-2 * Real.log v) = -(v ^ 2 * Real.log v) := by ring
        have hR' : v ^ 2 / 2 * (1 / (Real.exp 1 * v ^ 2)) = 1 / (2 * Real.exp 1) := by
          field_simp [he_pos.ne', hv_sq_pos.ne']
        linarith
      have hlog_v : Real.log |t| - Real.log R = Real.log v := by
        dsimp [v]; rw [Real.log_div habs_pos.ne' hR.ne']
      have ht2_eq : t ^ 2 = R ^ 2 * v ^ 2 := by
        dsimp [v]; rw [div_pow, sq_abs]; field_simp [hR.ne']
      have hdiff : (1 / 2 : ℝ) * t ^ 2 * (Real.log |t| - 3 / 2) - (1 / 2 : ℝ) * t ^ 2 * (Real.log R - 3 / 2) =
          (R ^ 2 / 2) * (v ^ 2 * Real.log v) := by
        rw [ht2_eq, ← hlog_v]; ring
      have h3 := mul_le_mul_of_nonneg_left (show -(1 / (2 * Real.exp 1)) ≤ v ^ 2 * Real.log v by linarith)
        (by positivity : (0 : ℝ) ≤ R ^ 2 / 2)
      have hR4e : R ^ 2 / 2 * -(1 / (2 * Real.exp 1)) = -(R ^ 2 / (4 * Real.exp 1)) := by ring
      linarith
    · have hlg : Real.log |t| ≤ Real.log R := Real.log_le_log habs_pos ht
      have ht2 : 0 ≤ (1 / 2 : ℝ) * t ^ 2 := by positivity
      exact mul_le_mul_of_nonneg_left (by linarith) ht2

theorem inv_four_exp_one_le :
    1 / (4 * Real.exp 1) ≤ (INV_4E_NUM : ℝ) / 10000000000 := by
  have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hden : 0 < 4 * Real.exp 1 := by positivity
  rw [div_le_div_iff₀ hden (by norm_num)]
  unfold INV_4E_NUM
  push_cast
  linarith

theorem Hd_deg4_taylor_bound {t0 h u : ℝ} (hh : 0 ≤ h) (ht : h < |t0|) (hu : |u| ≤ 1) :
    |Trace86.Hd (t0 - h * u) -
      (Trace86.Hd t0 - h * Real.log |t0| * u + h ^ 2 / (2 * t0) * u ^ 2 +
       h ^ 3 / (6 * t0 ^ 2) * u ^ 3 + h ^ 4 / (12 * t0 ^ 3) * u ^ 4)| ≤
      h ^ 5 / (20 * (|t0| - h) ^ 4) := by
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
    (Trace86.Hd t0 - h * Real.log |t0| * s + h ^ 2 / (2 * t0) * s ^ 2 +
     h ^ 3 / (6 * t0 ^ 2) * s ^ 3 + h ^ 4 / (12 * t0 ^ 3) * s ^ 4)
  set D : ℝ → ℝ := fun s => -h * (Real.log (1 + (-h / t0) * s) -
    ((-h / t0) * s - ((-h / t0) * s) ^ 2 / 2 + ((-h / t0) * s) ^ 3 / 3))
  set ρ := h / |t0|
  have hρ0 : 0 ≤ ρ := div_nonneg hh (abs_nonneg t0)
  have hρ1 : ρ < 1 := (div_lt_one (abs_pos.mpr ht0_ne)).mpr ht
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) u, HasDerivAt R (D s) s := by
    intro s hs
    have hne := h1 s hs
    have hlin : HasDerivAt (fun x => t0 - h * x) (-h) s := by
      simpa only [zero_sub, mul_one] using (hasDerivAt_const s t0).fun_sub ((hasDerivAt_id' s).const_mul h)
    have hHd : HasDerivAt (fun x => Trace86.Hd (t0 - h * x)) (Real.log (t0 - h * s) * (-h)) s := by
      simpa only [Function.comp_def] using (Trace86.hasDerivAt_Hd hne).comp s hlin
    have hpoly : HasDerivAt (fun x => Trace86.Hd t0 - h * Real.log |t0| * x + h ^ 2 / (2 * t0) * x ^ 2 +
        h ^ 3 / (6 * t0 ^ 2) * x ^ 3 + h ^ 4 / (12 * t0 ^ 3) * x ^ 4)
        (0 - h * Real.log |t0| * 1 + h ^ 2 / (2 * t0) * (2 * s ^ 1) +
         h ^ 3 / (6 * t0 ^ 2) * (3 * s ^ 2) + h ^ 4 / (12 * t0 ^ 3) * (4 * s ^ 3)) s := by
      have p1 := (hasDerivAt_const s (Trace86.Hd t0)).sub ((hasDerivAt_id' s).const_mul (h * Real.log |t0|))
      have p2 := (hasDerivAt_pow 2 s).const_mul (h ^ 2 / (2 * t0))
      have p3 := (hasDerivAt_pow 3 s).const_mul (h ^ 3 / (6 * t0 ^ 2))
      have p4 := (hasDerivAt_pow 4 s).const_mul (h ^ 4 / (12 * t0 ^ 3))
      convert ((p1.add p2).add p3).add p4 using 1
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
    dsimp [D]; rw [hlog]; field_simp [ht0_ne]; ring
  have hcont_d : ContinuousOn D (uIcc (0 : ℝ) u) := by
    dsimp [D]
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
  have hstep : ∀ s, |s| ≤ 1 → |D s| ≤ h * (ρ * |s|) ^ 4 / (4 * (1 - ρ)) := by
    intro s hs
    have hws : |(-h / t0) * s| ≤ ρ * |s| := by
      rw [abs_mul, abs_div, abs_neg, abs_of_nonneg hh]
    have hρs0 : 0 ≤ ρ * |s| := mul_nonneg hρ0 (abs_nonneg s)
    have hρs1 : ρ * |s| < 1 := lt_of_le_of_lt (mul_le_of_le_one_right hρ0 hs) hρ1
    have htay := log_one_add_taylor_bound hρs0 hρs1 hws 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at htay
    norm_num at htay
    have hden : 1 - ρ ≤ 1 - ρ * |s| := sub_le_sub_left (mul_le_of_le_one_right hρ0 hs) 1
    have h1mρ : 0 < 1 - ρ := by linarith
    have hle1 : (ρ * |s|) ^ 4 / (4 * (1 - ρ * |s|)) ≤ (ρ * |s|) ^ 4 / (4 * (1 - ρ)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    dsimp [D]; rw [abs_mul, abs_neg, abs_of_nonneg hh]
    have htay' : |Real.log (1 + -h / t0 * s) - (-h / t0 * s - (-h / t0 * s) ^ 2 / 2 + (-h / t0 * s) ^ 3 / 3)| ≤
        (ρ * |s|) ^ 4 / (4 * (1 - ρ * |s|)) := by
      convert htay using 2; ring
    have hmul := mul_le_mul_of_nonneg_left (htay'.trans hle1) hh
    linarith [show h * ((ρ * |s|) ^ 4 / (4 * (1 - ρ))) = h * (ρ * |s|) ^ 4 / (4 * (1 - ρ)) by ring]
  have hfin : h * ρ ^ 4 / (20 * (1 - ρ)) ≤ h ^ 5 / (20 * (|t0| - h) ^ 4) := by
    have h1m : 1 - ρ = (|t0| - h) / |t0| := by dsimp [ρ]; field_simp [abs_ne_zero.mpr ht0_ne]
    have hsub_pos : 0 < |t0| - h := by linarith
    have hat0 : 0 < |t0| := abs_pos.mpr ht0_ne
    rw [h1m]; dsimp [ρ]
    have hlhs : h * (h / |t0|) ^ 4 / (20 * ((|t0| - h) / |t0|)) = h ^ 5 / (20 * |t0| ^ 3 * (|t0| - h)) := by
      field_simp [hat0.ne', hsub_pos.ne']
    rw [hlhs]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    have : (|t0| - h) ^ 3 ≤ |t0| ^ 3 := pow_le_pow_left₀ hsub_pos.le (by linarith) 3
    nlinarith
  rcases le_total 0 u with hu0 | hu0
  · have hu1 : u ≤ 1 := by rwa [abs_of_nonneg hu0] at hu
    have hmono := intervalIntegral.norm_integral_le_integral_norm (f := D) (μ := volume) hu0
    rw [Real.norm_eq_abs] at hmono
    have hint2 : IntervalIntegrable (fun s : ℝ => h * (ρ * s) ^ 4 / (4 * (1 - ρ))) volume 0 u :=
      (by fun_prop : Continuous fun s : ℝ => h * (ρ * s) ^ 4 / (4 * (1 - ρ))).intervalIntegrable 0 u
    have hbound := hmono.trans (intervalIntegral.integral_mono_on hu0 hcont_d.intervalIntegrable.norm hint2 fun s hs => by
      rw [Real.norm_eq_abs]
      have hs1 : |s| ≤ 1 := by rw [abs_of_nonneg hs.1]; linarith [hs.2, hu1]
      simpa [abs_of_nonneg hs.1] using hstep s hs1)
    have heval : ∫ s in (0 : ℝ)..u, h * (ρ * s) ^ 4 / (4 * (1 - ρ)) =
        h * ρ ^ 4 / (20 * (1 - ρ)) * u ^ 5 := by
      have hf : (fun s : ℝ => h * (ρ * s) ^ 4 / (4 * (1 - ρ))) =
          fun s => (h * ρ ^ 4 / (4 * (1 - ρ))) * s ^ 4 := by funext s; ring
      rw [hf, intervalIntegral.integral_const_mul, integral_pow]
      have h1mρne : 1 - ρ ≠ 0 := by linarith
      norm_num; field_simp [h1mρne]; ring
    rw [heval] at hbound
    have hu5 : u ^ 5 ≤ 1 := by simpa using pow_le_pow_left₀ hu0 hu1 5
    have hpos_c : 0 ≤ h * ρ ^ 4 / (20 * (1 - ρ)) := div_nonneg (mul_nonneg hh (pow_nonneg hρ0 4)) (by linarith)
    exact hbound.trans ((mul_le_of_le_one_right hpos_c hu5).trans hfin)
  · rw [intervalIntegral.integral_symm, abs_neg]
    have hu1 : -u ≤ 1 := by have := abs_of_nonpos hu0; linarith
    have hmono := intervalIntegral.norm_integral_le_integral_norm (f := D) (μ := volume) hu0
    rw [Real.norm_eq_abs] at hmono
    have hint2 : IntervalIntegrable (fun s : ℝ => h * (ρ * (-s)) ^ 4 / (4 * (1 - ρ))) volume u 0 :=
      (by fun_prop : Continuous fun s : ℝ => h * (ρ * (-s)) ^ 4 / (4 * (1 - ρ))).intervalIntegrable u 0
    have hbound := hmono.trans (intervalIntegral.integral_mono_on hu0 hcont_d.intervalIntegrable.symm.norm hint2 fun s hs => by
      rw [Real.norm_eq_abs]
      have hs1 : |s| ≤ 1 := by rw [abs_of_nonpos hs.2]; linarith [hs.1, hu1]
      simpa [abs_of_nonpos hs.2] using hstep s hs1)
    have heval : ∫ s in u..(0 : ℝ), h * (ρ * (-s)) ^ 4 / (4 * (1 - ρ)) =
        h * ρ ^ 4 / (20 * (1 - ρ)) * (-u) ^ 5 := by
      have hf : (fun s : ℝ => h * (ρ * (-s)) ^ 4 / (4 * (1 - ρ))) =
          fun s => (h * ρ ^ 4 / (4 * (1 - ρ))) * (-s) ^ 4 := by funext s; ring
      rw [hf, intervalIntegral.integral_const_mul]
      have hch : ∫ s in u..(0 : ℝ), (-s) ^ 4 = ∫ t in (0 : ℝ)..(-u), t ^ 4 := by
        simpa only [neg_zero] using intervalIntegral.integral_comp_neg (f := fun t : ℝ => t ^ 4) (a := u) (b := 0)
      rw [hch, integral_pow]
      have h1mρne : 1 - ρ ≠ 0 := by linarith
      norm_num; field_simp [h1mρne]; ring
    rw [heval] at hbound
    have hu5 : (-u) ^ 5 ≤ 1 := by simpa using pow_le_pow_left₀ (by linarith) hu1 5
    have hpos_c : 0 ≤ h * ρ ^ 4 / (20 * (1 - ρ)) := div_nonneg (mul_nonneg hh (pow_nonneg hρ0 4)) (by linarith)
    exact hbound.trans ((mul_le_of_le_one_right hpos_c hu5).trans hfin)

theorem Hk_deg4_taylor_bound {t0 h u : ℝ} (hh : 0 ≤ h) (ht : h < |t0|) (hu : |u| ≤ 1) :
    |Trace86.Hk (t0 - h * u) -
      (Trace86.Hk t0 - h * Trace86.Hd t0 * u + h ^ 2 / 2 * Real.log |t0| * u ^ 2 -
       h ^ 3 / (6 * t0) * u ^ 3 - h ^ 4 / (24 * t0 ^ 2) * u ^ 4)| ≤
      h ^ 5 / (60 * (|t0| - h) ^ 3) := by
  have ht0_ne : t0 ≠ 0 := by intro h0; subst h0; simp at ht; linarith
  have hsub_pos : 0 < |t0| - h := by linarith
  set R : ℝ → ℝ := fun s => Trace86.Hk (t0 - h * s) -
    (Trace86.Hk t0 - h * Trace86.Hd t0 * s + h ^ 2 / 2 * Real.log |t0| * s ^ 2 -
     h ^ 3 / (6 * t0) * s ^ 3 - h ^ 4 / (24 * t0 ^ 2) * s ^ 4)
  set D : ℝ → ℝ := fun s => -h * (Trace86.Hd (t0 - h * s) -
    (Trace86.Hd t0 - h * Real.log |t0| * s + h ^ 2 / (2 * t0) * s ^ 2 + h ^ 3 / (6 * t0 ^ 2) * s ^ 3))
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
    have hpoly : HasDerivAt (fun x => Trace86.Hk t0 - h * Trace86.Hd t0 * x + h ^ 2 / 2 * Real.log |t0| * x ^ 2 -
        h ^ 3 / (6 * t0) * x ^ 3 - h ^ 4 / (24 * t0 ^ 2) * x ^ 4)
        (0 - h * Trace86.Hd t0 * 1 + h ^ 2 / 2 * Real.log |t0| * (2 * s ^ 1) -
         h ^ 3 / (6 * t0) * (3 * s ^ 2) - h ^ 4 / (24 * t0 ^ 2) * (4 * s ^ 3)) s := by
      have p1 := (hasDerivAt_const s (Trace86.Hk t0)).sub ((hasDerivAt_id' s).const_mul (h * Trace86.Hd t0))
      have p2 := (hasDerivAt_pow 2 s).const_mul (h ^ 2 / 2 * Real.log |t0|)
      have p3 := (hasDerivAt_pow 3 s).const_mul (h ^ 3 / (6 * t0))
      have p4 := (hasDerivAt_pow 4 s).const_mul (h ^ 4 / (24 * t0 ^ 2))
      convert ((p1.add p2).sub p3).sub p4 using 1
    convert hHk.sub hpoly using 1; dsimp [D]; field_simp [ht0_ne]; ring
  have hcontD : Continuous D := by
    dsimp [D]
    exact continuous_const.mul ((Trace86.continuous_Hd.comp (continuous_const.sub (continuous_const.mul continuous_id))).sub (by fun_prop))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcontD.intervalIntegrable 0 u)
  have hR0 : R 0 = 0 := by simp [R]
  rw [hR0, sub_zero] at hftc
  change |R u| ≤ _
  rw [← hftc]
  have hDstep : ∀ s, |s| ≤ 1 → |D s| ≤ h ^ 5 * |s| ^ 4 / (12 * (|t0| - h) ^ 3) := by
    intro s hs
    by_cases hs0 : s = 0
    · subst hs0; simp [D]
    · set hs' := h * |s|
      have hhs0 : 0 ≤ hs' := mul_nonneg hh (abs_nonneg s)
      have hhs_le : hs' ≤ h := mul_le_of_le_one_right hh hs
      have hhs_lt : hs' < |t0| := lt_of_le_of_lt hhs_le ht
      have hu' : |(if 0 ≤ s then (1 : ℝ) else -1)| ≤ 1 := by split_ifs <;> norm_num
      have hhd := Hd_deg3_taylor_bound (t0 := t0) (h := hs') (u := if 0 ≤ s then 1 else -1) hhs0 hhs_lt hu'
      have hs_eq : hs' * (if 0 ≤ s then (1 : ℝ) else -1) = h * s := by
        dsimp [hs']
        split_ifs with h0
        · rw [abs_of_nonneg h0]; ring
        · rw [abs_of_nonpos (le_of_not_ge h0)]; ring
      have hs_sq : hs' ^ 2 * (if 0 ≤ s then (1 : ℝ) else -1) ^ 2 = h ^ 2 * s ^ 2 := by
        dsimp [hs']; split_ifs <;> simp [mul_pow, sq_abs]
      have hs_cu : hs' ^ 3 * (if 0 ≤ s then (1 : ℝ) else -1) ^ 3 = h ^ 3 * s ^ 3 := by
        dsimp [hs']
        split_ifs with h0
        · rw [abs_of_nonneg h0]; ring
        · rw [abs_of_nonpos (le_of_not_ge h0)]; ring
      have hhd_eq : Trace86.Hd (t0 - h * s) -
          (Trace86.Hd t0 - h * Real.log |t0| * s + h ^ 2 / (2 * t0) * s ^ 2 + h ^ 3 / (6 * t0 ^ 2) * s ^ 3) =
          Trace86.Hd (t0 - hs' * (if 0 ≤ s then 1 else -1)) -
          (Trace86.Hd t0 - hs' * Real.log |t0| * (if 0 ≤ s then 1 else -1) +
           hs' ^ 2 / (2 * t0) * (if 0 ≤ s then 1 else -1) ^ 2 +
           hs' ^ 3 / (6 * t0 ^ 2) * (if 0 ≤ s then 1 else -1) ^ 3) := by
        rw [hs_eq]
        have e1 : h * Real.log |t0| * s = hs' * Real.log |t0| * (if 0 ≤ s then 1 else -1) := by
          calc h * Real.log |t0| * s = (h * s) * Real.log |t0| := by ring
            _ = (hs' * (if 0 ≤ s then 1 else -1)) * Real.log |t0| := by rw [hs_eq]
            _ = hs' * Real.log |t0| * (if 0 ≤ s then 1 else -1) := by ring
        have e2 : h ^ 2 / (2 * t0) * s ^ 2 = hs' ^ 2 / (2 * t0) * (if 0 ≤ s then 1 else -1) ^ 2 := by
          have : h ^ 2 * s ^ 2 / (2 * t0) = hs' ^ 2 * (if 0 ≤ s then 1 else -1) ^ 2 / (2 * t0) := by rw [hs_sq]
          linarith [show h ^ 2 / (2 * t0) * s ^ 2 = h ^ 2 * s ^ 2 / (2 * t0) by ring,
                    show hs' ^ 2 / (2 * t0) * (if 0 ≤ s then 1 else -1) ^ 2 = hs' ^ 2 * (if 0 ≤ s then 1 else -1) ^ 2 / (2 * t0) by ring]
        have e3 : h ^ 3 / (6 * t0 ^ 2) * s ^ 3 = hs' ^ 3 / (6 * t0 ^ 2) * (if 0 ≤ s then 1 else -1) ^ 3 := by
          have : h ^ 3 * s ^ 3 / (6 * t0 ^ 2) = hs' ^ 3 * (if 0 ≤ s then 1 else -1) ^ 3 / (6 * t0 ^ 2) := by rw [hs_cu]
          linarith [show h ^ 3 / (6 * t0 ^ 2) * s ^ 3 = h ^ 3 * s ^ 3 / (6 * t0 ^ 2) by ring,
                    show hs' ^ 3 / (6 * t0 ^ 2) * (if 0 ≤ s then 1 else -1) ^ 3 = hs' ^ 3 * (if 0 ≤ s then 1 else -1) ^ 3 / (6 * t0 ^ 2) by ring]
        rw [e1, e2, e3]
      have hden_le : (|t0| - h) ^ 3 ≤ (|t0| - hs') ^ 3 := pow_le_pow_left₀ hsub_pos.le (by linarith) 3
      have hhd_bnd : |Trace86.Hd (t0 - h * s) -
          (Trace86.Hd t0 - h * Real.log |t0| * s + h ^ 2 / (2 * t0) * s ^ 2 + h ^ 3 / (6 * t0 ^ 2) * s ^ 3)| ≤
          h ^ 4 * |s| ^ 4 / (12 * (|t0| - h) ^ 3) := by
        rw [hhd_eq]
        refine hhd.trans ?_
        have hnum : hs' ^ 4 = h ^ 4 * |s| ^ 4 := by dsimp [hs']; ring
        rw [hnum]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      dsimp [D]; rw [abs_mul, abs_neg, abs_of_nonneg hh]
      have hm := mul_le_mul_of_nonneg_left hhd_bnd hh
      linarith [show h * (h ^ 4 * |s| ^ 4 / (12 * (|t0| - h) ^ 3)) = h ^ 5 * |s| ^ 4 / (12 * (|t0| - h) ^ 3) by ring]
  rcases le_total 0 u with hu0 | hu0
  · have hu1 : u ≤ 1 := by rwa [abs_of_nonneg hu0] at hu
    have hmono := intervalIntegral.norm_integral_le_integral_norm (f := D) (μ := volume) hu0
    rw [Real.norm_eq_abs] at hmono
    have hint2 : IntervalIntegrable (fun s : ℝ => h ^ 5 * s ^ 4 / (12 * (|t0| - h) ^ 3)) volume 0 u :=
      (by fun_prop : Continuous fun s : ℝ => h ^ 5 * s ^ 4 / (12 * (|t0| - h) ^ 3)).intervalIntegrable 0 u
    have hbound := hmono.trans (intervalIntegral.integral_mono_on hu0 (hcontD.intervalIntegrable 0 u).norm hint2 fun s hs => by
      rw [Real.norm_eq_abs]
      have hs1 : |s| ≤ 1 := by rw [abs_of_nonneg hs.1]; linarith [hs.2, hu1]
      simpa [abs_of_nonneg hs.1] using hDstep s hs1)
    have heval : ∫ s in (0 : ℝ)..u, h ^ 5 * s ^ 4 / (12 * (|t0| - h) ^ 3) =
        h ^ 5 / (60 * (|t0| - h) ^ 3) * u ^ 5 := by
      have hf : (fun s : ℝ => h ^ 5 * s ^ 4 / (12 * (|t0| - h) ^ 3)) =
          fun s => (h ^ 5 / (12 * (|t0| - h) ^ 3)) * s ^ 4 := by funext s; ring
      rw [hf, intervalIntegral.integral_const_mul, integral_pow]
      have hne : (|t0| - h) ^ 3 ≠ 0 := by positivity
      field_simp [hne]; ring
    rw [heval] at hbound
    have hu5 : u ^ 5 ≤ 1 := by simpa using pow_le_pow_left₀ hu0 hu1 5
    exact hbound.trans (mul_le_of_le_one_right (by positivity) hu5)
  · rw [intervalIntegral.integral_symm, abs_neg]
    have hu1 : -u ≤ 1 := by have := abs_of_nonpos hu0; linarith
    have hmono := intervalIntegral.norm_integral_le_integral_norm (f := D) (μ := volume) hu0
    rw [Real.norm_eq_abs] at hmono
    have hint2 : IntervalIntegrable (fun s : ℝ => h ^ 5 * (-s) ^ 4 / (12 * (|t0| - h) ^ 3)) volume u 0 :=
      (by fun_prop : Continuous fun s : ℝ => h ^ 5 * (-s) ^ 4 / (12 * (|t0| - h) ^ 3)).intervalIntegrable u 0
    have hbound := hmono.trans (intervalIntegral.integral_mono_on hu0 (hcontD.intervalIntegrable u 0).norm hint2 fun s hs => by
      rw [Real.norm_eq_abs]
      have hs1 : |s| ≤ 1 := by rw [abs_of_nonpos hs.2]; linarith [hs.1, hu1]
      simpa [abs_of_nonpos hs.2] using hDstep s hs1)
    have heval : ∫ s in u..(0 : ℝ), h ^ 5 * (-s) ^ 4 / (12 * (|t0| - h) ^ 3) =
        h ^ 5 / (60 * (|t0| - h) ^ 3) * (-u) ^ 5 := by
      have hf : (fun s : ℝ => h ^ 5 * (-s) ^ 4 / (12 * (|t0| - h) ^ 3)) =
          fun s => (h ^ 5 / (12 * (|t0| - h) ^ 3)) * (-s) ^ 4 := by funext s; ring
      rw [hf, intervalIntegral.integral_const_mul]
      have hch : ∫ s in u..(0 : ℝ), (-s) ^ 4 = ∫ t in (0 : ℝ)..(-u), t ^ 4 := by
        simpa only [neg_zero] using intervalIntegral.integral_comp_neg (f := fun t : ℝ => t ^ 4) (a := u) (b := 0)
      rw [hch, integral_pow]
      have hne : (|t0| - h) ^ 3 ≠ 0 := by positivity
      field_simp [hne]; ring
    rw [heval] at hbound
    have hu5 : (-u) ^ 5 ≤ 1 := by simpa using pow_le_pow_left₀ (by linarith) hu1 5
    exact hbound.trans (mul_le_of_le_one_right (by positivity) hu5)

def Poly4LowerOn (P : ℝ → Prop) (f : ℝ → ℝ) (m h : ℝ) (p : Poly4) : Prop :=
  ∀ u : ℝ, |u| ≤ 1 → P (m + h * u) →
    ∃ c0 c1 c2 c3 c4 : ℝ,
      InIv c0 p.1 ∧ InIv c1 p.2.1 ∧ InIv c2 p.2.2.1 ∧ InIv c3 p.2.2.2.1 ∧ InIv c4 p.2.2.2.2 ∧
      c0 + c1 * u + c2 * u ^ 2 + c3 * u ^ 3 + c4 * u ^ 4 ≤ f (m + h * u)

theorem Poly4LowerOn_add {P : ℝ → Prop} {f g : ℝ → ℝ} {m h : ℝ} {a b : Poly4}
    (hf : Poly4LowerOn P f m h a) (hg : Poly4LowerOn P g m h b) :
    Poly4LowerOn P (fun x => f x + g x) m h (poly4Add a b) := fun u hu hP => by
  obtain ⟨a0, a1, a2, a3, a4, ha0, ha1, ha2, ha3, ha4, hfa⟩ := hf u hu hP
  obtain ⟨b0, b1, b2, b3, b4, hb0, hb1, hb2, hb3, hb4, hgb⟩ := hg u hu hP
  exact ⟨a0 + b0, a1 + b1, a2 + b2, a3 + b3, a4 + b4,
    InIv_add ha0 hb0, InIv_add ha1 hb1, InIv_add ha2 hb2, InIv_add ha3 hb3, InIv_add ha4 hb4, by linarith⟩

theorem Poly4LowerOn_addPoly3 {P : ℝ → Prop} {f g : ℝ → ℝ} {m h : ℝ} {a : Poly4} {b : Poly3}
    (hf : Poly4LowerOn P f m h a) (hg : Poly3LowerOn P g m h b) :
    Poly4LowerOn P (fun x => f x + g x) m h (poly4AddPoly3 a b) := fun u hu hP => by
  obtain ⟨a0, a1, a2, a3, a4, ha0, ha1, ha2, ha3, ha4, hfa⟩ := hf u hu hP
  obtain ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, hgb⟩ := hg u hu hP
  exact ⟨a0 + b0, a1 + b1, a2 + b2, a3 + b3, a4,
    InIv_add ha0 hb0, InIv_add ha1 hb1, InIv_add ha2 hb2, InIv_add ha3 hb3, ha4, by linarith⟩

theorem quarticMinLo_sound {P : ℝ → Prop} {f : ℝ → ℝ} {m h : ℝ} {p : Poly4}
    (hh : 0 < h) (hf : Poly4LowerOn P f m h p) (hpos : 0 < quarticMinLo p) :
    ∀ x : ℝ, m - h ≤ x → x ≤ m + h → P x → 0 < f x := by
  intro x hlo hhi hPx
  have hS_pos := Sr_pos
  set c4Neg : Int := match p.2.2.2.2.1 with | Int.ofNat _ => 0 | Int.negSucc _ => p.2.2.2.2.1
  set p3 : Poly3 := (p.1, p.2.1, (Int.add p.2.2.1.1 c4Neg, Int.add p.2.2.1.2 0), p.2.2.2.1)
  have hq_eq : quarticMinLo p = cubicMinLo p3 := by
    unfold quarticMinLo cubicMinLo; dsimp [p3, c4Neg]; rfl
  have hpos3 : 0 < cubicMinLo p3 := by rwa [← hq_eq]
  have hp3 : Poly3LowerOn P f m h p3 := fun u' hu' hP' => by
    obtain ⟨d0, d1, d2, d3, d4, hd0, hd1, hd2, hd3, hd4, hdle⟩ := hf u' hu' hP'
    have hu'2 : u' ^ 2 ≤ 1 := by
      have : |u'| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg u') hu' 2
      simpa [sq_abs] using this
    have hu'4 : u' ^ 4 ≤ u' ^ 2 := by nlinarith [sq_nonneg u']
    have hd4u : (c4Neg : ℝ) * u' ^ 2 ≤ (S : ℝ) * d4 * u' ^ 4 := by
      have h4a : (p.2.2.2.2.1 : ℝ) ≤ (S : ℝ) * d4 := hd4.1
      cases hcv : p.2.2.2.2.1 with
      | ofNat n =>
        dsimp [c4Neg]; rw [hcv] at h4a ⊢; simp only [Int.cast_zero, zero_mul]
        exact mul_nonneg ((Nat.cast_nonneg n).trans (by simpa using h4a)) (by positivity)
      | negSucc n =>
        dsimp [c4Neg]; rw [hcv] at h4a ⊢
        have hneg : ((Int.negSucc n : Int) : ℝ) ≤ 0 := by rw [Int.cast_negSucc]; linarith [Nat.cast_nonneg (α := ℝ) n]
        nlinarith [mul_le_mul_of_nonneg_right h4a (by positivity : 0 ≤ u' ^ 4)]
    have hc4_le0 : (c4Neg : ℝ) ≤ 0 := by
      dsimp [c4Neg]; cases p.2.2.2.2.1 with
      | ofNat _ => simp
      | negSucc n => rw [Int.cast_negSucc]; linarith [Nat.cast_nonneg (α := ℝ) n]
    refine ⟨d0, d1, d2 + (c4Neg : ℝ) / S, d3, hd0, hd1, ?_, hd3, ?_⟩
    · refine ⟨?_, ?_⟩
      · change ((p.2.2.1.1 + c4Neg : Int) : ℝ) ≤ (S : ℝ) * (d2 + (c4Neg : ℝ) / S)
        have hEq : (S : ℝ) * (d2 + (c4Neg : ℝ) / S) = (S : ℝ) * d2 + (c4Neg : ℝ) := by field_simp [hS_pos.ne']
        rw [hEq]; push_cast; linarith [hd2.1]
      · change (S : ℝ) * (d2 + (c4Neg : ℝ) / S) ≤ ((p.2.2.1.2 + 0 : Int) : ℝ)
        have hEq : (S : ℝ) * (d2 + (c4Neg : ℝ) / S) = (S : ℝ) * d2 + (c4Neg : ℝ) := by field_simp [hS_pos.ne']
        rw [hEq]; push_cast; linarith [hd2.2]
    · have hS_ineq : (S : ℝ) * (d0 + d1 * u' + (d2 + (c4Neg : ℝ) / S) * u' ^ 2 + d3 * u' ^ 3) ≤
          (S : ℝ) * (d0 + d1 * u' + d2 * u' ^ 2 + d3 * u' ^ 3 + d4 * u' ^ 4) := by
        have hEq : (S : ℝ) * (d0 + d1 * u' + (d2 + (c4Neg : ℝ) / S) * u' ^ 2 + d3 * u' ^ 3) =
            (S : ℝ) * (d0 + d1 * u' + d2 * u' ^ 2 + d3 * u' ^ 3) + (c4Neg : ℝ) * u' ^ 2 := by
          field_simp [hS_pos.ne']; ring
        have hEq2 : (S : ℝ) * (d0 + d1 * u' + d2 * u' ^ 2 + d3 * u' ^ 3 + d4 * u' ^ 4) =
            (S : ℝ) * (d0 + d1 * u' + d2 * u' ^ 2 + d3 * u' ^ 3) + (S : ℝ) * d4 * u' ^ 4 := by ring
        linarith
      exact (le_of_mul_le_mul_left hS_ineq hS_pos).trans hdle
  exact cubicMinLo_sound hh hp3 hpos3 x hlo hhi hPx

end Trace86.Fmm

module

public import Trace86.ClosedForm
import Trace86.FmmArithSound


@[expose] public section

open MeasureTheory Set Real

namespace Trace86.Fmm

theorem log_one_add_taylor_bound {u ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hu : |u| ≤ ρ) (P : ℕ) :
    |Real.log (1 + u) - ∑ k ∈ Finset.range P, (-1 : ℝ) ^ k * u ^ (k + 1) / ((k + 1 : ℕ) : ℝ)| ≤
      ρ ^ (P + 1) / (((P + 1 : ℕ) : ℝ) * (1 - ρ)) := by
  have h1u_pos : 0 < 1 + u := by linarith [(abs_le.mp hu).1]
  have hcont : ∀ t ∈ uIcc (0 : ℝ) u, 0 < 1 + t := by
    intro t ht
    have htabs : |t| ≤ |u| := by
      rcases le_total 0 u with h0u | hu0
      · rw [uIcc_of_le h0u] at ht
        rw [abs_of_nonneg ht.1, abs_of_nonneg h0u]; exact ht.2
      · rw [uIcc_of_ge hu0] at ht
        rw [abs_of_nonpos ht.2, abs_of_nonpos hu0]; linarith [ht.1]
    linarith [(abs_le.mp (htabs.trans hu)).1]
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) u,
      HasDerivAt (fun x => Real.log (1 + x) - ∑ k ∈ Finset.range P, (-1 : ℝ) ^ k * x ^ (k + 1) / ((k + 1 : ℕ) : ℝ))
        ((-t) ^ P / (1 + t)) t := by
    intro t ht
    have hpos := hcont t ht
    have hlog : HasDerivAt (fun x => Real.log (1 + x)) (1 / (1 + t)) t := by
      have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 t := (hasDerivAt_id' t).const_add 1
      simpa using h1.log hpos.ne'
    have hsum : HasDerivAt
        (fun x => ∑ k ∈ Finset.range P, (-1 : ℝ) ^ k * x ^ (k + 1) / ((k + 1 : ℕ) : ℝ))
        (∑ k ∈ Finset.range P, (-t) ^ k) t := by
      have hterm : ∀ k ∈ Finset.range P,
          HasDerivAt (fun x : ℝ => (-1 : ℝ) ^ k * x ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) ((-t) ^ k) t := by
        intro k _
        have hp1 : HasDerivAt (fun x : ℝ => (-1 : ℝ) ^ k * x ^ (k + 1))
            ((-1 : ℝ) ^ k * (((k + 1 : ℕ) : ℝ) * t ^ k)) t := by
          have hp0 := (hasDerivAt_pow (k + 1) t).const_mul ((-1 : ℝ) ^ k)
          simpa [Nat.add_sub_cancel] using hp0
        have hp := hp1.div_const ((k + 1 : ℕ) : ℝ)
        convert hp using 1
        have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        rw [neg_eq_neg_one_mul, mul_pow]
        field_simp [hne]
      exact HasDerivAt.fun_sum hterm
    convert hlog.sub hsum using 1
    have hgeom : (1 + t) * ∑ k ∈ Finset.range P, (-t) ^ k = 1 - (-t) ^ P := by
      have h1 := geom_sum_mul (-t) P
      have : (-t - 1) = -(1 + t) := by ring
      linarith
    field_simp [hpos.ne']
    linarith
  have hint : IntervalIntegrable (fun t => (-t) ^ P / (1 + t)) volume 0 u := by
    apply ContinuousOn.intervalIntegrable
    refine (continuousOn_neg.pow P).div (continuousOn_const.add continuousOn_id) ?_
    intro t ht
    exact (hcont t ht).ne'
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hzero : Real.log (1 + 0) - ∑ k ∈ Finset.range P, (-1 : ℝ) ^ k * (0 : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) = 0 := by
    simp
  rw [hzero, sub_zero] at hftc
  rw [← hftc]
  have hbound : ∀ t ∈ uIoc (0 : ℝ) u, ‖(-t) ^ P / (1 + t)‖ ≤ |t| ^ P / (1 - ρ) := by
    intro t ht
    have hmem : t ∈ uIcc (0 : ℝ) u := uIoc_subset_uIcc ht
    have htabs : |t| ≤ ρ := by
      rcases le_total 0 u with h0u | hu0
      · rw [uIcc_of_le h0u] at hmem
        rw [abs_of_nonneg hmem.1]
        exact hmem.2.trans ((le_abs_self u).trans hu)
      · rw [uIcc_of_ge hu0] at hmem
        rw [abs_of_nonpos hmem.2]
        have : -u ≤ ρ := by linarith [(abs_le.mp hu).1]
        linarith [hmem.1]
    have h1t : 1 - ρ ≤ 1 + t := by linarith [(abs_le.mp htabs).1]
    have h1r : 0 < 1 - ρ := by linarith
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_of_pos (lt_of_lt_of_le h1r h1t)]
    exact div_le_div_of_nonneg_left (by positivity) h1r h1t
  rcases le_total 0 u with h0u | hu0
  · have hle : |∫ t in (0 : ℝ)..u, (-t) ^ P / (1 + t)| ≤ ∫ t in (0 : ℝ)..u, t ^ P / (1 - ρ) := by
      have hint2 : IntervalIntegrable (fun t : ℝ => t ^ P / (1 - ρ)) volume 0 u :=
        (((continuous_pow P : Continuous fun t : ℝ => t ^ P)).div_const (1 - ρ)).intervalIntegrable 0 u
      have hmono := intervalIntegral.norm_integral_le_integral_norm (f := fun t : ℝ => (-t) ^ P / (1 + t)) (μ := volume) h0u
      rw [Real.norm_eq_abs] at hmono
      refine hmono.trans (intervalIntegral.integral_mono_on h0u hint.norm hint2 ?_)
      intro t ht
      have h1t : 1 - ρ ≤ 1 + t := by linarith [ht.1]
      have h1r : 0 < 1 - ρ := by linarith
      rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_of_nonneg ht.1, abs_of_pos (lt_of_lt_of_le h1r h1t)]
      exact div_le_div_of_nonneg_left (pow_nonneg ht.1 P) h1r h1t
    have heval : ∫ t in (0 : ℝ)..u, t ^ P / (1 - ρ) = u ^ (P + 1) / (((P + 1 : ℕ) : ℝ) * (1 - ρ)) := by
      rw [intervalIntegral.integral_div, integral_pow, zero_pow (Nat.succ_ne_zero P), sub_zero, div_div]
      push_cast; rfl
    rw [heval] at hle
    have hu_le : u ≤ ρ := by rw [abs_of_nonneg h0u] at hu; exact hu
    have hden : 0 ≤ ((P + 1 : ℕ) : ℝ) * (1 - ρ) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    exact hle.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ h0u hu_le (P + 1)) hden)
  · rw [intervalIntegral.integral_symm, abs_neg]
    have hle : |∫ t in u..(0 : ℝ), (-t) ^ P / (1 + t)| ≤ ∫ t in u..(0 : ℝ), (-t) ^ P / (1 - ρ) := by
      have hint_symm : IntervalIntegrable (fun t => (-t) ^ P / (1 + t)) volume u 0 := hint.symm
      have hint2 : IntervalIntegrable (fun t : ℝ => (-t) ^ P / (1 - ρ)) volume u 0 :=
        (((continuous_neg : Continuous fun t : ℝ => -t).pow P).div_const (1 - ρ)).intervalIntegrable u 0
      have hmono := intervalIntegral.norm_integral_le_integral_norm (f := fun t : ℝ => (-t) ^ P / (1 + t)) (μ := volume) hu0
      rw [Real.norm_eq_abs] at hmono
      refine hmono.trans (intervalIntegral.integral_mono_on hu0 hint_symm.norm hint2 ?_)
      intro t ht
      have htabs : -t ≤ ρ := by
        have : -u ≤ ρ := by rw [abs_of_nonpos hu0] at hu; exact hu
        linarith [ht.1]
      have h1t : 1 - ρ ≤ 1 + t := by linarith
      have h1r : 0 < 1 - ρ := by linarith
      rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_nonneg (by linarith [ht.2] : 0 ≤ -t),
        abs_of_pos (lt_of_lt_of_le h1r h1t)]
      exact div_le_div_of_nonneg_left (pow_nonneg (by linarith [ht.2]) P) h1r h1t
    have heval : ∫ t in u..(0 : ℝ), (-t) ^ P / (1 - ρ) = (-u) ^ (P + 1) / (((P + 1 : ℕ) : ℝ) * (1 - ρ)) := by
      rw [intervalIntegral.integral_div]
      have hch : ∫ t in u..(0 : ℝ), (-t) ^ P = ∫ s in (0 : ℝ)..(-u), s ^ P := by
        have := intervalIntegral.integral_comp_neg (f := fun s : ℝ => s ^ P) (a := u) (b := 0)
        simpa using this
      rw [hch, integral_pow, zero_pow (Nat.succ_ne_zero P), sub_zero, div_div]
      push_cast; rfl
    rw [heval] at hle
    have hnu_le : -u ≤ ρ := by rw [abs_of_nonpos hu0] at hu; exact hu
    have hden : 0 ≤ ((P + 1 : ℕ) : ℝ) * (1 - ρ) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    exact hle.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by linarith) hnu_le (P + 1)) hden)

theorem log_one_add_deg3_upper {u ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hu : |u| ≤ ρ) :
    Real.log (1 + u) ≤ u - u ^ 2 / 2 + u ^ 3 / 3 + ρ ^ 4 / (4 * (1 - ρ)) := by
  have h := (abs_le.mp (log_one_add_taylor_bound hρ0 hρ1 hu 3)).2
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h
  norm_num at h
  linarith

theorem neg_mul_log_abs_ge_of_abs_le {q M w : ℝ} (hw : 0 ≤ w) (hq : q ≠ 0) (hle : |q| ≤ M) :
    -(w * Real.log M) ≤ -(w * Real.log |q|) := by
  have hqpos : 0 < |q| := abs_pos.mpr hq
  have hlog : Real.log |q| ≤ Real.log M := Real.log_le_log hqpos hle
  nlinarith

theorem integral_log_mul_pwPiece {e G : ℕ → ℝ} {k : ℕ} (hk : e k < e (k + 1)) (x : ℝ) :
    ∫ y, Real.log |x - y| * pwPiece e G k y =
      G k * Hd (x - e k) - G (k + 1) * Hd (x - e (k + 1)) +
        slope e G k * (Hk (x - e k) - Hk (x - e (k + 1))) := by
  have hfun : (fun y => Real.log |x - y| * pwPiece e G k y) =
      fun y => Real.log (y - x) * pwPiece e G k y := by
    funext y; rw [Real.log_abs, ← Real.log_neg_eq_log, neg_sub]
  rw [hfun, mul_pwPiece_eq_indicator, integral_indicator measurableSet_Ico,
    integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hk.le]
  have h := integral_piece continuous_Hk continuous_Hd (fun _ ht => hasDerivAt_Hk ht)
    (fun _ ht => hasDerivAt_Hd ht) x hk (intervalIntegrable_log_sub x _ _) (G k) (G (k + 1))
  unfold pwAff slope
  rw [h]
  have hHd_neg : ∀ t : ℝ, Hd (-t) = -Hd t := by
    intro t; unfold Hd; rw [Real.log_neg_eq_log]; ring
  have h1 : Hd (e (k + 1) - x) = -Hd (x - e (k + 1)) := by
    rw [← hHd_neg, neg_sub]
  have h2 : Hd (e k - x) = -Hd (x - e k) := by
    rw [← hHd_neg, neg_sub]
  have h3 : Hk (e (k + 1) - x) = Hk (x - e (k + 1)) := by
    rw [← Hk_neg, neg_sub]
  have h4 : Hk (e k - x) = Hk (x - e k) := by
    rw [← Hk_neg, neg_sub]
  rw [h1, h2, h3, h4]
  ring

theorem integral_Hd_sub_mul_pwPiece {e G : ℕ → ℝ} {k : ℕ} (hk : e k < e (k + 1)) (c : ℝ) :
    ∫ x, Hd (x - c) * pwPiece e G k x =
      (G (k + 1) * Hk (e (k + 1) - c) - slope e G k * Ld (e (k + 1) - c)) -
      (G k * Hk (e k - c) - slope e G k * Ld (e k - c)) := by
  rw [mul_pwPiece_eq_indicator, integral_indicator measurableSet_Ico,
    integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hk.le]
  have hi : IntervalIntegrable (fun x => Hd (x - c)) volume (e k) (e (k + 1)) :=
    (continuous_Hd.comp (continuous_id.sub continuous_const)).intervalIntegrable _ _
  have h := integral_piece continuous_Ld continuous_Hk (fun _ ht => hasDerivAt_Ld ht)
    (fun _ ht => hasDerivAt_Hk ht) c hk hi (G k) (G (k + 1))
  unfold pwAff slope
  rw [h]; ring

theorem integral_Hk_sub_mul_pwPiece {e G : ℕ → ℝ} {k : ℕ} (hk : e k < e (k + 1)) (c : ℝ) :
    ∫ x, Hk (x - c) * pwPiece e G k x =
      (G (k + 1) * Ld (e (k + 1) - c) - slope e G k * Lk (e (k + 1) - c)) -
      (G k * Ld (e k - c) - slope e G k * Lk (e k - c)) := by
  rw [mul_pwPiece_eq_indicator, integral_indicator measurableSet_Ico,
    integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hk.le]
  have hi := intervalIntegrable_Hk_sub c (e k) (e (k + 1))
  have h := integral_piece continuous_Lk continuous_Ld (fun _ ht => hasDerivAt_Lk ht)
    (fun _ ht => hasDerivAt_Ld ht) c hk hi (G k) (G (k + 1))
  unfold pwAff slope
  rw [h]; ring

theorem integral_log_pwPiece_pair {e G : ℕ → ℝ} {k1 k2 : ℕ}
    (h1 : e k1 < e (k1 + 1)) (h2 : e k2 < e (k2 + 1)) :
    ∫ x, (∫ y, Real.log |x - y| * pwPiece e G k2 y) * pwPiece e G k1 x =
      G k2 * ((G (k1 + 1) * Hk (e (k1 + 1) - e k2) - slope e G k1 * Ld (e (k1 + 1) - e k2)) -
              (G k1 * Hk (e k1 - e k2) - slope e G k1 * Ld (e k1 - e k2))) -
      G (k2 + 1) * ((G (k1 + 1) * Hk (e (k1 + 1) - e (k2 + 1)) - slope e G k1 * Ld (e (k1 + 1) - e (k2 + 1))) -
                    (G k1 * Hk (e k1 - e (k2 + 1)) - slope e G k1 * Ld (e k1 - e (k2 + 1)))) +
      slope e G k2 *
        (((G (k1 + 1) * Ld (e (k1 + 1) - e k2) - slope e G k1 * Lk (e (k1 + 1) - e k2)) -
          (G k1 * Ld (e k1 - e k2) - slope e G k1 * Lk (e k1 - e k2))) -
         ((G (k1 + 1) * Ld (e (k1 + 1) - e (k2 + 1)) - slope e G k1 * Lk (e (k1 + 1) - e (k2 + 1))) -
          (G k1 * Ld (e k1 - e (k2 + 1)) - slope e G k1 * Lk (e k1 - e (k2 + 1))))) := by
  have hint_Hd : ∀ c, Integrable (fun x => Hd (x - c) * pwPiece e G k1 x) := fun c => by
    rw [mul_pwPiece_eq_indicator]
    exact (integrable_indicator_iff measurableSet_Ico).mpr
      (((continuous_Hd.comp (continuous_id.sub continuous_const)).mul (continuous_pwAff e G k1)).integrableOn_Icc.mono_set Ico_subset_Icc_self)
  have hint_Hk : ∀ c, Integrable (fun x => Hk (x - c) * pwPiece e G k1 x) := fun c => by
    rw [mul_pwPiece_eq_indicator]
    exact (integrable_indicator_iff measurableSet_Ico).mpr
      (((continuous_Hk.comp (continuous_id.sub continuous_const)).mul (continuous_pwAff e G k1)).integrableOn_Icc.mono_set Ico_subset_Icc_self)
  have hfun : (fun x => (∫ y, Real.log |x - y| * pwPiece e G k2 y) * pwPiece e G k1 x) =
      fun x => G k2 * (Hd (x - e k2) * pwPiece e G k1 x) -
        G (k2 + 1) * (Hd (x - e (k2 + 1)) * pwPiece e G k1 x) +
        slope e G k2 * (Hk (x - e k2) * pwPiece e G k1 x - Hk (x - e (k2 + 1)) * pwPiece e G k1 x) := by
    funext x; rw [integral_log_mul_pwPiece h2 x]; ring
  have hiA : Integrable (fun x => G k2 * (Hd (x - e k2) * pwPiece e G k1 x)) :=
    (hint_Hd (e k2)).const_mul (G k2)
  have hiB : Integrable (fun x => G (k2 + 1) * (Hd (x - e (k2 + 1)) * pwPiece e G k1 x)) :=
    (hint_Hd (e (k2 + 1))).const_mul (G (k2 + 1))
  have hiAB : Integrable (fun x => G k2 * (Hd (x - e k2) * pwPiece e G k1 x) -
      G (k2 + 1) * (Hd (x - e (k2 + 1)) * pwPiece e G k1 x)) := hiA.sub hiB
  have hiC : Integrable (fun x => slope e G k2 * (Hk (x - e k2) * pwPiece e G k1 x - Hk (x - e (k2 + 1)) * pwPiece e G k1 x)) :=
    ((hint_Hk (e k2)).sub (hint_Hk (e (k2 + 1)))).const_mul (slope e G k2)
  rw [hfun,
    integral_add hiAB hiC,
    integral_sub hiA hiB,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_sub (hint_Hk (e k2)) (hint_Hk (e (k2 + 1))),
    integral_Hd_sub_mul_pwPiece h1 (e k2), integral_Hd_sub_mul_pwPiece h1 (e (k2 + 1)),
    integral_Hk_sub_mul_pwPiece h1 (e k2), integral_Hk_sub_mul_pwPiece h1 (e (k2 + 1))]

theorem integral_pow_sub_mul_pwPiece {e G : ℕ → ℝ} {k : ℕ} (hk : e k < e (k + 1)) (m : ℝ) (r : ℕ) :
    ∫ x, (x - m) ^ r * pwPiece e G k x =
      (G k - slope e G k * (e k - m)) * (((e (k + 1) - m) ^ (r + 1) - (e k - m) ^ (r + 1)) / ((r + 1 : ℕ) : ℝ)) +
      slope e G k * (((e (k + 1) - m) ^ (r + 2) - (e k - m) ^ (r + 2)) / ((r + 2 : ℕ) : ℝ)) := by
  have hfun : (fun x => (x - m) ^ r * pwPiece e G k x) =
      Set.indicator (Set.Ico (e k) (e (k + 1))) (fun x =>
        (G k - slope e G k * (e k - m)) * (x - m) ^ r + slope e G k * (x - m) ^ (r + 1)) := by
    funext x
    rw [pwPiece_eq_indicator]
    by_cases hx : x ∈ Set.Ico (e k) (e (k + 1))
    · simp only [Set.indicator_of_mem hx, pwAff, slope]
      have hne : e (k + 1) - e k ≠ 0 := sub_ne_zero.mpr hk.ne'
      field_simp [hne]; ring
    · simp [Set.indicator_of_notMem hx]
  rw [hfun, integral_indicator measurableSet_Ico, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hk.le]
  have hi1 : IntervalIntegrable (fun x : ℝ => (G k - slope e G k * (e k - m)) * (x - m) ^ r) volume (e k) (e (k + 1)) :=
    (continuous_const.mul ((continuous_id.sub continuous_const).pow r)).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun x : ℝ => slope e G k * (x - m) ^ (r + 1)) volume (e k) (e (k + 1)) :=
    (continuous_const.mul ((continuous_id.sub continuous_const).pow (r + 1))).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hpow : ∀ n : ℕ, ∫ x in (e k)..(e (k + 1)), (x - m) ^ n =
      ((e (k + 1) - m) ^ (n + 1) - (e k - m) ^ (n + 1)) / ((n + 1 : ℕ) : ℝ) := fun n => by
    have h := intervalIntegral.integral_comp_sub_right (f := fun t : ℝ => t ^ n) (a := e k) (b := e (k + 1)) m
    rw [h, integral_pow]; push_cast; rfl
  rw [hpow r, hpow (r + 1)]

end Trace86.Fmm

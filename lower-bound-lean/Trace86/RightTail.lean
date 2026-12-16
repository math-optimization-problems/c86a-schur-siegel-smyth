module

public import Trace86.FmmAnalytic2
public import Trace86.Measure
import Trace86.FmmKronSound2


@[expose] public section

open MeasureTheory Set Real Polynomial

namespace Trace86.Fmm

theorem integral_log_mul_pwLin_le_mul_log {N : ℕ} {e G : ℕ → ℝ} {s : ℝ}
    (he : ∀ k < N, e k < e (k + 1)) (hG : ∀ k ≤ N, 0 ≤ G k)
    (he0 : 0 ≤ e 0) (heN : e N ≤ 8) (hs : ∫ y, pwLin N e G y = s)
    {x : ℝ} (hx : 8 ≤ x) :
    ∫ y, Real.log |x - y| * pwLin N e G y ≤ s * Real.log x := by
  have hint_l : Integrable (fun y => Real.log |x - y| * pwLin N e G y) := by
    have hfun : (fun y => Real.log |x - y| * pwLin N e G y) =
        fun y => Real.log (y - x) * pwLin N e G y := by
      funext y; rw [Real.log_abs, ← Real.log_neg_eq_log, neg_sub]
    rw [hfun]
    exact Trace86.integrable_mul_pwLin x (Trace86.intervalIntegrable_log_sub x) he
  have hint_r : Integrable (fun y => Real.log x * pwLin N e G y) :=
    (Trace86.integrable_pwLin N e G).const_mul (Real.log x)
  have hle : ∫ y, Real.log |x - y| * pwLin N e G y ≤ ∫ y, Real.log x * pwLin N e G y := by
    refine integral_mono hint_l hint_r fun y => ?_
    by_cases hy : y < e 0 ∨ e N ≤ y
    · rw [Trace86.pwLin_eq_zero_of_notMem he hy, mul_zero, mul_zero]
    · push Not at hy
      have hg0 : 0 ≤ pwLin N e G y := Trace86.pwLin_nonneg hG y
      have hxy_pos : 0 < x - y := by linarith [hy.2]
      have hxy_le : x - y ≤ x := by linarith [hy.1]
      have hlog : Real.log |x - y| ≤ Real.log x := by
        rw [abs_of_pos hxy_pos]
        exact Real.log_le_log hxy_pos hxy_le
      exact mul_le_mul_of_nonneg_right hlog hg0
  rw [integral_const_mul, hs, mul_comm] at hle
  exact hle

theorem aux_nonneg_of_ge_eight {J N : ℕ} {Q : Fin J → ℤ[X]} {c : Fin J → ℝ} {lc : Fin J → ℝ}
    {e G : ℕ → ℝ} {s m Elo : ℝ}
    (he : ∀ k < N, e k < e (k + 1)) (hG : ∀ k ≤ N, 0 ≤ G k)
    (he0 : 0 ≤ e 0) (heN : e N ≤ 8) (hs : ∫ y, pwLin N e G y = s)
    (hc : ∀ j, 0 ≤ c j) (hlc : ∀ j, 0 < lc j)
    (hQbound : ∀ j (x : ℝ), 8 ≤ x → 0 < evalR (Q j) x ∧ evalR (Q j) x ≤ lc j * x ^ (Q j).natDegree)
    (hbeta : (∑ j, c j * ((Q j).natDegree : ℝ)) + 2 * s ≤ 8)
    (hmargin8 : 0 ≤ 8 - m + Elo - (∑ j, c j * Real.log (lc j)) -
        ((∑ j, c j * ((Q j).natDegree : ℝ)) + 2 * s) * Real.log 8)
    {x : ℝ} (hx : 8 ≤ x) :
    0 ≤ x - m - (∑ j, c j * Real.log |evalR (Q j) x|) -
      2 * (∫ y, Real.log |x - y| * pwLin N e G y) + Elo := by
  have hxpos : 0 < x := by linarith
  have hQsum : ∑ j, c j * Real.log |evalR (Q j) x| ≤
      (∑ j, c j * Real.log (lc j)) + (∑ j, c j * ((Q j).natDegree : ℝ)) * Real.log x := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    obtain ⟨hqpos, hqle⟩ := hQbound j x hx
    have hlog1 : Real.log |evalR (Q j) x| ≤ Real.log (lc j * x ^ (Q j).natDegree) := by
      rw [abs_of_pos hqpos]
      exact Real.log_le_log hqpos hqle
    rw [Real.log_mul (hlc j).ne' (pow_pos hxpos _).ne', Real.log_pow] at hlog1
    have := mul_le_mul_of_nonneg_left hlog1 (hc j)
    linarith
  have hint := integral_log_mul_pwLin_le_mul_log he hG he0 heN hs hx
  have hmono := right_tail_monotone hbeta hx
  linarith

end Trace86.Fmm

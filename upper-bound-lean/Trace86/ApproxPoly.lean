module

public import Mathlib
public import Trace86.MinPrinciple
public import Trace86.Transference

@[expose] public section


open Polynomial MeasureTheory Set Filter Topology BigOperators
open AuxCommon

namespace Trace86


noncomputable def smithPot (μ : Measure ℝ) (x : ℝ) : ℝ :=
  -(∫ y, Real.log |x - y| ∂μ)

noncomputable def smithWeight (μ : Measure ℝ) (x : ℝ) : ℝ :=
  Real.exp (smithPot μ x)

noncomputable def smithEnergy (μ : Measure ℝ) : ℝ :=
  ∫ x, smithPot μ x ∂μ

noncomputable def smithNormC (μ : Measure ℝ) (a b : ℝ) (n : ℕ) (P : ℂ[X]) : ℝ :=
  sSup ((fun x : ℝ => (smithWeight μ x) ^ n * ‖P.eval (x : ℂ)‖) '' Icc a b)

noncomputable def smithNormR (μ : Measure ℝ) (a b : ℝ) (n : ℕ) (P : ℝ[X]) : ℝ :=
  smithNormC μ a b n (P.map Complex.ofRealHom)

noncomputable def smithNormZ (μ : Measure ℝ) (a b : ℝ) (n : ℕ) (P : ℤ[X]) : ℝ :=
  smithNormC μ a b n (toC P)

structure BoundedDensityProb (a b : ℝ) where
  hab : a < b
  M : ℝ
  hM_pos : 0 < M
  ρ : ℝ → ℝ
  hρ_meas : Measurable ρ
  hρ_nonneg : ∀ y, 0 ≤ ρ y
  hρ_le : ∀ y, ρ y ≤ M
  hρ_supp : ∀ y, y ∉ Icc a b → ρ y = 0
  hmass : ∫ y, ρ y = 1

namespace BoundedDensityProb

variable {a b : ℝ} (bd : BoundedDensityProb a b)

noncomputable def meas : Measure ℝ :=
  Measure.withDensity volume (fun y => ENNReal.ofReal (bd.ρ y))

lemma isProbabilityMeasure : IsProbabilityMeasure bd.meas := by
  constructor
  rw [meas, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint : Integrable bd.ρ volume := by
    have hdom : Integrable (Set.indicator (Icc a b) (fun _ : ℝ => bd.M)) volume :=
      (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (hs := measure_Icc_lt_top.ne))
    refine hdom.mono' bd.hρ_meas.aestronglyMeasurable (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (bd.hρ_nonneg y)]
    by_cases hy : y ∈ Icc a b
    · rw [Set.indicator_of_mem hy]; exact bd.hρ_le y
    · rw [bd.hρ_supp y hy]; exact Set.indicator_nonneg (fun _ _ => bd.hM_pos.le) y
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ bd.hρ_nonneg), bd.hmass, ENNReal.ofReal_one]

lemma supp_compl : bd.meas (Icc a b)ᶜ = 0 := by
  rw [meas, withDensity_apply _ measurableSet_Icc.compl]
  exact setLIntegral_eq_zero measurableSet_Icc.compl fun y hy => by
    simp [bd.hρ_supp y hy]

lemma integral_eq (f : ℝ → ℝ) : ∫ y, f y ∂bd.meas = ∫ y, bd.ρ y * f y := by
  rw [meas, integral_withDensity_eq_integral_toReal_smul bd.hρ_meas.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  congr 1; funext y
  rw [smul_eq_mul, ENNReal.toReal_ofReal (bd.hρ_nonneg y)]

lemma logPot_continuous : Continuous (fun z : ℂ => ∫ y, Real.log ‖z - (y : ℂ)‖ ∂bd.meas) :=
  (boundedDensity_logPot_props bd.hab.le bd.hM_pos.le bd.hρ_meas bd.hρ_nonneg bd.hρ_le bd.hρ_supp).2.2

lemma smithPot_continuous : Continuous (smithPot bd.meas) := by
  have heq : smithPot bd.meas = fun x : ℝ => -(∫ y, Real.log ‖(x : ℂ) - (y : ℂ)‖ ∂bd.meas) := by
    funext x; unfold smithPot; congr 2; ext y
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [heq]
  exact (bd.logPot_continuous.comp Complex.continuous_ofReal).neg

lemma smithWeight_continuous : Continuous (smithWeight bd.meas) :=
  Real.continuous_exp.comp bd.smithPot_continuous

lemma smithWeight_pos (x : ℝ) : 0 < smithWeight bd.meas x :=
  Real.exp_pos _

lemma smithNormC_nonneg (n : ℕ) (P : ℂ[X]) : 0 ≤ smithNormC bd.meas a b n P := by
  have hne : ((fun x : ℝ => (smithWeight bd.meas x) ^ n * ‖P.eval (x : ℂ)‖) '' Icc a b).Nonempty :=
    ⟨_, ⟨a, ⟨le_rfl, bd.hab.le⟩, rfl⟩⟩
  have hbdd : BddAbove ((fun x : ℝ => (smithWeight bd.meas x) ^ n * ‖P.eval (x : ℂ)‖) '' Icc a b) := by
    have hcont : Continuous (fun x : ℝ => (smithWeight bd.meas x) ^ n * ‖P.eval (x : ℂ)‖) :=
      (bd.smithWeight_continuous.pow n).mul ((P.continuous.comp Complex.continuous_ofReal).norm)
    exact (isCompact_Icc.image hcont).bddAbove
  exact le_csSup_of_le hbdd ⟨a, ⟨le_rfl, bd.hab.le⟩, rfl⟩
    (mul_nonneg (pow_nonneg (bd.smithWeight_pos a).le n) (norm_nonneg _))

lemma le_smithNormC (n : ℕ) (P : ℂ[X]) {x : ℝ} (hx : x ∈ Icc a b) :
    (smithWeight bd.meas x) ^ n * ‖P.eval (x : ℂ)‖ ≤ smithNormC bd.meas a b n P := by
  have hcont : Continuous (fun t : ℝ => (smithWeight bd.meas t) ^ n * ‖P.eval (t : ℂ)‖) :=
    (bd.smithWeight_continuous.pow n).mul ((P.continuous.comp Complex.continuous_ofReal).norm)
  exact le_csSup (isCompact_Icc.image hcont).bddAbove ⟨x, hx, rfl⟩

lemma smithNormC_le (n : ℕ) (P : ℂ[X]) {B : ℝ}
    (hB : ∀ x ∈ Icc a b, (smithWeight bd.meas x) ^ n * ‖P.eval (x : ℂ)‖ ≤ B) :
    smithNormC bd.meas a b n P ≤ B := by
  have hne : ((fun x : ℝ => (smithWeight bd.meas x) ^ n * ‖P.eval (x : ℂ)‖) '' Icc a b).Nonempty :=
    ⟨_, ⟨a, ⟨le_rfl, bd.hab.le⟩, rfl⟩⟩
  exact csSup_le hne fun y ⟨x, hx, hy⟩ => hy ▸ hB x hx

lemma smithNormC_add_le (n : ℕ) (P Q : ℂ[X]) :
    smithNormC bd.meas a b n (P + Q) ≤ smithNormC bd.meas a b n P + smithNormC bd.meas a b n Q := by
  refine bd.smithNormC_le n (P + Q) fun x hx => ?_
  rw [Polynomial.eval_add]
  have htri := norm_add_le (P.eval (x : ℂ)) (Q.eval (x : ℂ))
  have hmul := mul_le_mul_of_nonneg_left htri (pow_nonneg (bd.smithWeight_pos x).le n)
  rw [mul_add] at hmul
  exact hmul.trans (add_le_add (bd.le_smithNormC n P hx) (bd.le_smithNormC n Q hx))

lemma smithNormC_C_mul (n : ℕ) (c : ℂ) (P : ℂ[X]) :
    smithNormC bd.meas a b n (Polynomial.C c * P) = ‖c‖ * smithNormC bd.meas a b n P := by
  apply le_antisymm
  · refine bd.smithNormC_le n _ fun x hx => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, norm_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (bd.le_smithNormC n P hx) (norm_nonneg c)
  · by_cases hc : c = 0
    · subst hc; simp [bd.smithNormC_nonneg]
    · have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      rw [← le_div_iff₀' hcpos]
      refine bd.smithNormC_le n P fun x hx => ?_
      rw [le_div_iff₀' hcpos]
      have h := bd.le_smithNormC n (Polynomial.C c * P) hx
      rwa [Polynomial.eval_mul, Polynomial.eval_C, norm_mul, mul_left_comm] at h

lemma smithNormC_sum_le {ι : Type*} (s : Finset ι) (n : ℕ) (f : ι → ℂ[X]) :
    smithNormC bd.meas a b n (∑ i ∈ s, f i) ≤ ∑ i ∈ s, smithNormC bd.meas a b n (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact bd.smithNormC_le n 0 fun x _ => by simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (bd.smithNormC_add_le n (f i) _).trans (add_le_add le_rfl ih)


private lemma abs_log_sub_log_le' {A B c : ℝ} (hc : 0 < c) (hA : c ≤ A) (hB : c ≤ B) :
    |Real.log A - Real.log B| ≤ |A - B| / c := by
  have hA0 : 0 < A := lt_of_lt_of_le hc hA
  have hB0 : 0 < B := lt_of_lt_of_le hc hB
  have h1 : Real.log A - Real.log B ≤ |A - B| / c := by
    rw [← Real.log_div hA0.ne' hB0.ne']
    have hlog := Real.log_le_sub_one_of_pos (div_pos hA0 hB0)
    have heq : A / B - 1 = (A - B) / B := by field_simp
    rw [heq] at hlog
    exact hlog.trans ((div_le_div_of_nonneg_right (le_abs_self _) hB0.le).trans
      (div_le_div_of_nonneg_left (abs_nonneg _) hc hB))
  have h2 : Real.log B - Real.log A ≤ |A - B| / c := by
    rw [← Real.log_div hB0.ne' hA0.ne']
    have hlog := Real.log_le_sub_one_of_pos (div_pos hB0 hA0)
    have heq : B / A - 1 = (B - A) / A := by field_simp
    rw [heq] at hlog
    calc Real.log (B / A) ≤ (B - A) / A := hlog
      _ ≤ |B - A| / A := div_le_div_of_nonneg_right (le_abs_self _) hA0.le
      _ = |A - B| / A := by rw [abs_sub_comm]
      _ ≤ |A - B| / c := div_le_div_of_nonneg_left (abs_nonneg _) hc hA
  rw [abs_le]; exact ⟨by linarith, h1⟩

private lemma setIntegral_abs_log_Ioo (c δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∫ y in Ioo (c - δ) (c + δ), abs (Real.log |y - c|) = 2 * δ * (1 - Real.log δ) := by
  have hright : ∫ t in (0 : ℝ)..δ, abs (Real.log |t|) = δ * (1 - Real.log δ) := by
    have hcongr : ∫ t in (0 : ℝ)..δ, abs (Real.log |t|) = ∫ t in (0 : ℝ)..δ, -Real.log t := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with t ht
      rw [Set.uIoc_of_le hδ.le] at ht
      rw [abs_of_pos ht.1, abs_of_nonpos (Real.log_nonpos ht.1.le (ht.2.trans hδ1))]
    rw [hcongr, intervalIntegral.integral_neg, integral_log]
    simp only [zero_mul, sub_zero]; ring
  have hleft : ∫ t in (-δ)..(0 : ℝ), abs (Real.log |t|) = δ * (1 - Real.log δ) := by
    have hneg := intervalIntegral.integral_comp_neg (f := fun t : ℝ => abs (Real.log |t|)) (a := -δ) (b := 0)
    simp only [neg_neg, neg_zero, abs_neg] at hneg
    rw [hneg, hright]
  have hi1 : IntervalIntegrable (fun t : ℝ => abs (Real.log |t|)) volume 0 δ :=
    (intervalIntegral.intervalIntegrable_log' (a := 0) (b := δ)).norm.congr_ae
      (ae_of_all _ fun t => by simp [Real.norm_eq_abs, Real.log_abs])
  have hi2 : IntervalIntegrable (fun t : ℝ => abs (Real.log |t|)) volume (-δ) 0 :=
    (intervalIntegral.intervalIntegrable_log' (a := -δ) (b := 0)).norm.congr_ae
      (ae_of_all _ fun t => by simp [Real.norm_eq_abs, Real.log_abs])
  have hfull : ∫ t in (-δ)..δ, abs (Real.log |t|) = 2 * δ * (1 - Real.log δ) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hi2 hi1, hleft, hright]; ring
  have hshift : ∫ y in (c - δ)..(c + δ), abs (Real.log |y - c|) = ∫ t in (-δ)..δ, abs (Real.log |t|) := by
    have h := intervalIntegral.integral_comp_sub_right (f := fun t : ℝ => abs (Real.log |t|)) c (a := c - δ) (b := c + δ)
    simpa [sub_sub_cancel_left, add_sub_cancel_left] using h
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith : c - δ ≤ c + δ),
    hshift, hfull]

theorem smithPot_half_holder :
    ∃ CH : ℝ, 0 < CH ∧ ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      |smithPot bd.meas x - smithPot bd.meas y| ≤ CH * Real.sqrt |x - y| := by
  have := bd.isProbabilityMeasure
  obtain ⟨MU, hMU⟩ := isCompact_Icc.exists_bound_of_continuousOn bd.smithPot_continuous.continuousOn
  let L : ℝ := b - a + 1
  have hL : 1 ≤ L := by linarith [bd.hab]
  let CH : ℝ := max (4 * (|MU| + 1)) (bd.M * (40 + 8 * Real.log (L + 1) + 16))
  have hCH_pos : 0 < CH := by
    have h1 : 0 < 4 * (|MU| + 1) := by positivity
    exact lt_of_lt_of_le h1 (le_max_left _ _)
  refine ⟨CH, hCH_pos, fun x hx y hy => ?_⟩
  by_cases hxy : x = y
  · subst hxy; simp
  set d := |x - y|
  have hd_pos : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hxy)
  by_cases hd_big : 1 / 4 ≤ d
  · have hsq : 1 / 2 ≤ Real.sqrt d := by
      rw [Real.le_sqrt (by norm_num) hd_pos.le]; norm_num; linarith
    have hxU : |smithPot bd.meas x| ≤ MU := by simpa [Real.norm_eq_abs] using hMU x hx
    have hyU : |smithPot bd.meas y| ≤ MU := by simpa [Real.norm_eq_abs] using hMU y hy
    have hdiff : |smithPot bd.meas x - smithPot bd.meas y| ≤ 2 * |MU| := by
      calc |smithPot bd.meas x - smithPot bd.meas y|
          ≤ |smithPot bd.meas x| + |smithPot bd.meas y| := abs_sub _ _
        _ ≤ MU + MU := by linarith
        _ ≤ 2 * |MU| := by linarith [le_abs_self MU]
    have hCH1 : 4 * (|MU| + 1) ≤ CH := le_max_left _ _
    nlinarith [abs_nonneg MU]
  · push Not at hd_big
    have h3d1 : 3 * d ≤ 1 := by linarith
    have h2d1 : 2 * d ≤ 1 := by linarith
    have hint_log : ∀ u : ℝ, Integrable (fun t : ℝ => bd.ρ t * Real.log |u - t|) volume := by
      intro u
      have h1 := (boundedDensity_logPot_props bd.hab.le bd.hM_pos.le bd.hρ_meas bd.hρ_nonneg bd.hρ_le bd.hρ_supp).2.1 (u : ℂ)
      change Integrable _ (Measure.withDensity volume (fun y => ENNReal.ofReal (bd.ρ y))) at h1
      rw [integrable_withDensity_iff_integrable_smul₀' bd.hρ_meas.ennreal_ofReal.aemeasurable
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at h1
      refine h1.congr (ae_of_all _ fun t => ?_)
      dsimp only
      rw [smul_eq_mul, ENNReal.toReal_ofReal (bd.hρ_nonneg t), ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs]
    have hpot_sub : smithPot bd.meas x - smithPot bd.meas y =
        ∫ t, bd.ρ t * (Real.log |y - t| - Real.log |x - t|) := by
      unfold smithPot
      rw [bd.integral_eq, bd.integral_eq]
      have hsub : -(∫ t, bd.ρ t * Real.log |x - t|) - -(∫ t, bd.ρ t * Real.log |y - t|) =
          (∫ t, bd.ρ t * Real.log |y - t|) - (∫ t, bd.ρ t * Real.log |x - t|) := by ring
      rw [hsub, ← integral_sub (hint_log y) (hint_log x)]
      congr 1; funext t; ring
    rw [hpot_sub]
    let Nset : Set ℝ := Ioo (x - 2 * d) (x + 2 * d)
    have hint_diff : Integrable (fun t => bd.ρ t * (Real.log |y - t| - Real.log |x - t|)) volume :=
      ((hint_log y).sub (hint_log x)).congr (ae_of_all _ fun t => by simp only [Pi.sub_apply]; ring)
    rw [← integral_add_compl measurableSet_Ioo hint_diff]
    have hmul_log_le : ∀ u : ℝ, 0 < u → u ≤ 1 → u * (1 - Real.log u) ≤ 3 * Real.sqrt u := by
      intro u hu hu1
      have hsq_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
      have hsq_le : Real.sqrt u ≤ 1 := Real.sqrt_le_one.mpr hu1
      have hlog : -Real.log u ≤ 2 / Real.sqrt u := by
        have h1 : u = (Real.sqrt u) ^ 2 := (Real.sq_sqrt hu.le).symm
        have h2 : -Real.log u = 2 * Real.log (1 / Real.sqrt u) := by
          conv_lhs => rw [h1, Real.log_pow]
          rw [one_div, Real.log_inv]; ring
        have h3 := Real.log_le_sub_one_of_pos (one_div_pos.mpr hsq_pos)
        have h2div : 2 * (1 / Real.sqrt u) = 2 / Real.sqrt u := by ring
        linarith
      have hsimp : u * (2 / Real.sqrt u) = 2 * Real.sqrt u := by
        calc u * (2 / Real.sqrt u) = (Real.sqrt u * Real.sqrt u) * (2 / Real.sqrt u) := by rw [Real.mul_self_sqrt hu.le]
          _ = 2 * Real.sqrt u := by field_simp [hsq_pos.ne']
      have hu_le : u ≤ Real.sqrt u := by
        have := mul_le_mul_of_nonneg_left hsq_le hsq_pos.le
        simpa [Real.mul_self_sqrt hu.le] using this
      nlinarith [mul_le_mul_of_nonneg_left hlog hu.le]
    have hint_abs_log : ∀ c R : ℝ, 0 ≤ R → IntegrableOn (fun t : ℝ => abs (Real.log |t - c|)) (Icc (c - R) (c + R)) volume := by
      intro c R hR
      have hfull : IntervalIntegrable (fun t : ℝ => abs (Real.log |t|)) volume (-R) R :=
        (intervalIntegral.intervalIntegrable_log' (a := -R) (b := R)).norm.congr_ae
          (ae_of_all _ fun t => by simp [Real.norm_eq_abs, Real.log_abs])
      have hsh := hfull.comp_sub_right c
      have hsh' : IntervalIntegrable (fun t : ℝ => abs (Real.log |t - c|)) volume (c - R) (c + R) := by
        simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hsh
      exact (integrableOn_Icc_iff_integrableOn_Ioc).mpr
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp hsh')
    have hnear : |∫ t in Nset, bd.ρ t * (Real.log |y - t| - Real.log |x - t|)| ≤ 40 * bd.M * Real.sqrt d := by
      have hsub_y : Nset ⊆ Ioo (y - 3 * d) (y + 3 * d) := fun t ht => by
        have hxy_abs := abs_le.mp (le_refl d)
        exact ⟨by linarith [ht.1, hxy_abs.1, hxy_abs.2], by linarith [ht.2, hxy_abs.1, hxy_abs.2]⟩
      have hsub_x : Nset ⊆ Ioo (x - 3 * d) (x + 3 * d) := fun t ht =>
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hint_y : IntegrableOn (fun t => abs (Real.log |t - y|)) Nset volume :=
        (hint_abs_log y (3 * d) (by linarith)).mono_set (hsub_y.trans Ioo_subset_Icc_self)
      have hint_x : IntegrableOn (fun t => abs (Real.log |t - x|)) Nset volume :=
        (hint_abs_log x (3 * d) (by linarith)).mono_set (hsub_x.trans Ioo_subset_Icc_self)
      have hle1 : |∫ t in Nset, bd.ρ t * (Real.log |y - t| - Real.log |x - t|)| ≤
          ∫ t in Nset, bd.M * (abs (Real.log |t - y|) + abs (Real.log |t - x|)) := by
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le ((hint_y.add hint_x).const_mul bd.M) (ae_of_all _ fun t => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (bd.hρ_nonneg t)]
        refine mul_le_mul (bd.hρ_le t) ?_ (abs_nonneg _) bd.hM_pos.le
        rw [abs_sub_comm y t, abs_sub_comm x t]
        exact abs_sub _ _
      rw [integral_const_mul, integral_add hint_y hint_x] at hle1
      have hy_le : (∫ t in Nset, abs (Real.log |t - y|)) ≤ 2 * (3 * d) * (1 - Real.log (3 * d)) := by
        rw [← setIntegral_abs_log_Ioo y (3 * d) (by linarith) h3d1]
        exact setIntegral_mono_set ((hint_abs_log y (3 * d) (by linarith)).mono_set Ioo_subset_Icc_self)
          (ae_of_all _ fun _ => abs_nonneg _) (Eventually.of_forall hsub_y)
      have hx_le : (∫ t in Nset, abs (Real.log |t - x|)) ≤ 2 * (3 * d) * (1 - Real.log (3 * d)) := by
        rw [← setIntegral_abs_log_Ioo x (3 * d) (by linarith) h3d1]
        exact setIntegral_mono_set ((hint_abs_log x (3 * d) (by linarith)).mono_set Ioo_subset_Icc_self)
          (ae_of_all _ fun _ => abs_nonneg _) (Eventually.of_forall hsub_x)
      have h3sq := hmul_log_le (3 * d) (by linarith) h3d1
      have hsq3 : Real.sqrt (3 * d) ≤ 2 * Real.sqrt d := by
        rw [Real.sqrt_mul (by norm_num)]
        have : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
        nlinarith [Real.sqrt_nonneg d]
      have hsum : (∫ t in Nset, abs (Real.log |t - y|)) + (∫ t in Nset, abs (Real.log |t - x|)) ≤ 24 * Real.sqrt d := by
        linarith
      have hMmul := mul_le_mul_of_nonneg_left hsum bd.hM_pos.le
      nlinarith [bd.hM_pos, Real.sqrt_nonneg d]
    have hfar : |∫ t in Nsetᶜ, bd.ρ t * (Real.log |y - t| - Real.log |x - t|)| ≤
        bd.M * (8 * Real.log (L + 1) + 16) * Real.sqrt d := by
      let Fdom : ℝ → ℝ := Set.indicator (Icc (x - L) (x + L) \ Nset) (fun t => bd.M * (2 * d / |t - x|))
      have hF_meas : MeasurableSet (Icc (x - L) (x + L) \ Nset) := measurableSet_Icc.diff measurableSet_Ioo
      have h2d_le_L : 2 * d ≤ L := by linarith
      have hint_inv_R : IntervalIntegrable (fun u : ℝ => u⁻¹) volume (2 * d) L :=
        intervalIntegral.intervalIntegrable_inv (fun u hu => by
          rw [Set.uIcc_of_le h2d_le_L] at hu; linarith [hu.1]) continuousOn_id
      have hdom_int : Integrable Fdom volume := by
        have hcont_left : ContinuousOn (fun t : ℝ => bd.M * (2 * d / |t - x|)) (Icc (x - L) (x - 2 * d)) := by
          intro t ht
          have hne : |t - x| ≠ 0 := abs_ne_zero.mpr (by linarith [ht.2])
          exact (continuousAt_const.mul (continuousAt_const.div (continuous_id.sub continuous_const).abs.continuousAt hne)).continuousWithinAt
        have hcont_right : ContinuousOn (fun t : ℝ => bd.M * (2 * d / |t - x|)) (Icc (x + 2 * d) (x + L)) := by
          intro t ht
          have hne : |t - x| ≠ 0 := abs_ne_zero.mpr (by linarith [ht.1])
          exact (continuousAt_const.mul (continuousAt_const.div (continuous_id.sub continuous_const).abs.continuousAt hne)).continuousWithinAt
        have hunion : Icc (x - L) (x + L) \ Nset = Icc (x - L) (x - 2 * d) ∪ Icc (x + 2 * d) (x + L) := by
          ext t; simp only [Set.mem_sdiff, mem_Icc, Nset, mem_Ioo, mem_union, not_and_or, not_lt]
          constructor
          · rintro ⟨⟨h1, h2⟩, h3 | h3⟩
            · exact Or.inl ⟨h1, h3⟩
            · exact Or.inr ⟨h3, h2⟩
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact ⟨⟨h1, by linarith⟩, Or.inl h2⟩
            · exact ⟨⟨by linarith, h2⟩, Or.inr h1⟩
        rw [integrable_indicator_iff hF_meas, hunion]
        exact (hcont_left.integrableOn_Icc).union (hcont_right.integrableOn_Icc)
      have hle_dom : |∫ t in Nsetᶜ, bd.ρ t * (Real.log |y - t| - Real.log |x - t|)| ≤ ∫ t, Fdom t := by
        rw [← Real.norm_eq_abs]
        have h1 : ‖∫ t in Nsetᶜ, bd.ρ t * (Real.log |y - t| - Real.log |x - t|)‖ ≤
            ∫ t in Nsetᶜ, Fdom t := by
          refine norm_integral_le_of_norm_le hdom_int.integrableOn ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo.compl] with t ht
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (bd.hρ_nonneg t)]
          by_cases htI : t ∈ Icc a b
          · have htL : t ∈ Icc (x - L) (x + L) \ Nset := by
              refine ⟨⟨by linarith [htI.1, hx.2], by linarith [htI.2, hx.1]⟩, ht⟩
            simp only [Fdom, Set.indicator_of_mem htL]
            have hge2d : 2 * d ≤ |t - x| := by
              by_contra hlt; push Not at hlt; rw [abs_lt] at hlt
              exact ht ⟨by linarith, by linarith⟩
            have hc_pos : 0 < |t - x| / 2 := by linarith
            have hA : |t - x| / 2 ≤ |y - t| := by
              have htri := abs_sub_abs_le_abs_sub (t - x) (y - x)
              have hsub : (t - x) - (y - x) = t - y := by ring
              rw [hsub, abs_sub_comm t y, abs_sub_comm y x] at htri
              linarith
            have hB : |t - x| / 2 ≤ |x - t| := by rw [abs_sub_comm x t]; linarith
            have hlog := abs_log_sub_log_le' hc_pos hA hB
            have htri2 : abs (|y - t| - |x - t|) ≤ d := by
              have h1 := abs_abs_sub_abs_le_abs_sub (y - t) (x - t)
              have hsub : (y - t) - (x - t) = y - x := by ring
              rw [hsub, abs_sub_comm y x] at h1
              exact h1
            have hbd : abs (Real.log |y - t| - Real.log |x - t|) ≤ 2 * d / |t - x| := by
              calc abs (Real.log |y - t| - Real.log |x - t|)
                  ≤ abs (|y - t| - |x - t|) / (|t - x| / 2) := hlog
                _ ≤ d / (|t - x| / 2) := div_le_div_of_nonneg_right htri2 hc_pos.le
                _ = 2 * d / |t - x| := by ring
            exact mul_le_mul (bd.hρ_le t) hbd (abs_nonneg _) bd.hM_pos.le
          · rw [bd.hρ_supp t htI, zero_mul]
            exact Set.indicator_nonneg (fun u _ => mul_nonneg bd.hM_pos.le (div_nonneg (by positivity) (abs_nonneg _))) t
        exact h1.trans (setIntegral_le_integral hdom_int (ae_of_all _ fun u => Set.indicator_nonneg (fun v _ => mul_nonneg bd.hM_pos.le (div_nonneg (by positivity) (abs_nonneg _))) u))
      have hunion : Icc (x - L) (x + L) \ Nset = Icc (x - L) (x - 2 * d) ∪ Icc (x + 2 * d) (x + L) := by
        ext t; simp only [Set.mem_sdiff, mem_Icc, Nset, mem_Ioo, mem_union, not_and_or, not_lt]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3 | h3⟩; exact Or.inl ⟨h1, h3⟩; exact Or.inr ⟨h3, h2⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩); exact ⟨⟨h1, by linarith⟩, Or.inl h2⟩; exact ⟨⟨by linarith, h2⟩, Or.inr h1⟩
      have hdisj : Disjoint (Icc (x - L) (x - 2 * d)) (Icc (x + 2 * d) (x + L)) := by
        rw [Set.disjoint_left]; intro t h1 h2; linarith [h1.2, h2.1]
      have hcont_left : ContinuousOn (fun t : ℝ => bd.M * (2 * d / |t - x|)) (Icc (x - L) (x - 2 * d)) := fun t ht =>
        (continuousAt_const.mul (continuousAt_const.div (continuous_id.sub continuous_const).abs.continuousAt (abs_ne_zero.mpr (by simp only [Pi.sub_apply, id_eq]; linarith [ht.2])))).continuousWithinAt
      have hcont_right : ContinuousOn (fun t : ℝ => bd.M * (2 * d / |t - x|)) (Icc (x + 2 * d) (x + L)) := fun t ht =>
        (continuousAt_const.mul (continuousAt_const.div (continuous_id.sub continuous_const).abs.continuousAt (abs_ne_zero.mpr (by simp only [Pi.sub_apply, id_eq]; linarith [ht.1])))).continuousWithinAt
      have hval_F : ∫ t, Fdom t = 4 * bd.M * d * Real.log (L / (2 * d)) := by
        rw [integral_indicator hF_meas, hunion,
          setIntegral_union hdisj measurableSet_Icc hcont_left.integrableOn_Icc hcont_right.integrableOn_Icc]
        have hR_val : ∫ t in Icc (x + 2 * d) (x + L), bd.M * (2 * d / |t - x|) =
            2 * bd.M * d * Real.log (L / (2 * d)) := by
          rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
          have hsh := intervalIntegral.integral_comp_sub_right (f := fun u : ℝ => bd.M * (2 * d / |u|)) x
            (a := x + 2 * d) (b := x + L)
          simp only [add_sub_cancel_left] at hsh
          rw [hsh]
          have hcongr : ∫ u in (2 * d)..L, bd.M * (2 * d / |u|) = ∫ u in (2 * d)..L, (2 * bd.M * d) * u⁻¹ := by
            refine intervalIntegral.integral_congr fun u hu => ?_
            rw [Set.uIcc_of_le h2d_le_L] at hu
            rw [abs_of_pos (by linarith [hu.1]), div_eq_mul_inv]; ring
          rw [hcongr, intervalIntegral.integral_const_mul,
            integral_inv_of_pos (by linarith) (by linarith)]
        have hL_val : ∫ t in Icc (x - L) (x - 2 * d), bd.M * (2 * d / |t - x|) =
            2 * bd.M * d * Real.log (L / (2 * d)) := by
          rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
          have hsh := intervalIntegral.integral_comp_sub_right (f := fun u : ℝ => bd.M * (2 * d / |u|)) x
            (a := x - L) (b := x - 2 * d)
          simp only [sub_sub_cancel_left] at hsh
          rw [hsh]
          have hneg := intervalIntegral.integral_comp_neg (f := fun u : ℝ => bd.M * (2 * d / |u|))
            (a := -L) (b := -(2 * d))
          simp only [neg_neg, abs_neg] at hneg
          rw [hneg]
          have hcongr : ∫ u in (2 * d)..L, bd.M * (2 * d / |u|) = ∫ u in (2 * d)..L, (2 * bd.M * d) * u⁻¹ := by
            refine intervalIntegral.integral_congr fun u hu => ?_
            rw [Set.uIcc_of_le h2d_le_L] at hu
            rw [abs_of_pos (by linarith [hu.1]), div_eq_mul_inv]; ring
          rw [hcongr, intervalIntegral.integral_const_mul,
            integral_inv_of_pos (by linarith) (by linarith)]
        rw [hL_val, hR_val]; ring
      rw [hval_F] at hle_dom
      have hlog_div : Real.log (L / (2 * d)) = Real.log L - Real.log (2 * d) :=
        Real.log_div (by linarith) (by linarith)
      have hd_le_sq : d ≤ Real.sqrt d := by
        have h1 : Real.sqrt d ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
        have := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg d)
        simpa [Real.mul_self_sqrt hd_pos.le] using this
      have hlogL : Real.log L ≤ Real.log (L + 1) := Real.log_le_log (by linarith) (by linarith)
      have hlogL_nn : 0 ≤ Real.log (L + 1) := Real.log_nonneg (by linarith)
      have hsq2 : Real.sqrt (2 * d) ≤ 2 * Real.sqrt d := by
        rw [Real.sqrt_mul (by norm_num)]
        have : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
        nlinarith [Real.sqrt_nonneg d]
      have htight : (2 * d) * (-Real.log (2 * d)) ≤ 6 * Real.sqrt d := by
        have h := hmul_log_le (2 * d) (by linarith) h2d1
        have hsplit : (2 * d) * (1 - Real.log (2 * d)) = 2 * d + (2 * d) * (-Real.log (2 * d)) := by ring
        linarith
      rw [hlog_div] at hle_dom
      have hrearr : 4 * bd.M * d * (Real.log L - Real.log (2 * d)) =
          4 * bd.M * d * Real.log L + 2 * bd.M * ((2 * d) * (-Real.log (2 * d))) := by ring
      rw [hrearr] at hle_dom
      have hterm1 : 4 * bd.M * d * Real.log L ≤ 8 * bd.M * Real.log (L + 1) * Real.sqrt d := by
        have h1 : d * Real.log L ≤ Real.sqrt d * Real.log (L + 1) := by
          have hLnn : 0 ≤ Real.log L := Real.log_nonneg hL
          nlinarith
        have hM : 4 * bd.M * d * Real.log L ≤ 4 * bd.M * Real.log (L + 1) * Real.sqrt d := by
          have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4 * bd.M by linarith [bd.hM_pos])
          linarith
        have hnn : 0 ≤ 4 * bd.M * Real.log (L + 1) * Real.sqrt d :=
          mul_nonneg (mul_nonneg (by linarith [bd.hM_pos]) hlogL_nn) (Real.sqrt_nonneg d)
        linarith
      have hterm2 : 2 * bd.M * ((2 * d) * (-Real.log (2 * d))) ≤ 16 * bd.M * Real.sqrt d := by
        have hM := mul_le_mul_of_nonneg_left htight bd.hM_pos.le
        nlinarith [bd.hM_pos, Real.sqrt_nonneg d]
      nlinarith [bd.hM_pos]
    have htri := abs_add_le
      (∫ t in Nset, bd.ρ t * (Real.log |y - t| - Real.log |x - t|))
      (∫ t in Nsetᶜ, bd.ρ t * (Real.log |y - t| - Real.log |x - t|))
    have hCH2 : bd.M * (40 + 8 * Real.log (L + 1) + 16) ≤ CH := le_max_right _ _
    nlinarith [Real.sqrt_nonneg d]


theorem markov_div_root :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (n m : ℕ) (P : ℂ[X]) (α : ℂ),
      1 ≤ m → P.natDegree ≤ m → P.eval α = 0 →
      smithNormC bd.meas a b n (P /ₘ (Polynomial.X - Polynomial.C α)) ≤
        C * ((2 * (max n m : ℝ)) ^ 4) * smithNormC bd.meas a b n P := by
  obtain ⟨CH, hCH_pos, hCH⟩ := bd.smithPot_half_holder
  let C0 : ℝ := 32 * Real.exp CH * max (1 / (b - a)) 4
  have hC0_ge1 : 1 ≤ C0 := by
    have h1 : (4 : ℝ) ≤ max (1 / (b - a)) 4 := le_max_right _ _
    have h2 : (1 : ℝ) ≤ Real.exp CH := Real.one_le_exp hCH_pos.le
    nlinarith
  refine ⟨C0, hC0_ge1, fun n m P α hm hPdeg hroot => ?_⟩
  let Q : ℂ[X] := P /ₘ (Polynomial.X - Polynomial.C α)
  have hmon : (Polynomial.X - Polynomial.C α).Monic := Polynomial.monic_X_sub_C α
  have hdiv : P = (Polynomial.X - Polynomial.C α) * Q := by
    have hrem : P %ₘ (Polynomial.X - Polynomial.C α) = 0 := by
      rw [Polynomial.modByMonic_X_sub_C_eq_C_eval, hroot, map_zero]
    have h1 := (Polynomial.modByMonic_add_div P (Polynomial.X - Polynomial.C α)).symm
    rwa [hrem, zero_add] at h1
  have hQdeg : Q.natDegree ≤ m - 1 := by
    by_cases hQ0 : Q = 0
    · rw [hQ0, natDegree_zero]; omega
    · have hd := congrArg Polynomial.natDegree hdiv
      rw [Polynomial.natDegree_mul hmon.ne_zero hQ0, Polynomial.natDegree_X_sub_C] at hd
      omega
  let δ0 : ℝ := min (b - a) ((n + 1 : ℝ) ^ (-2 : ℤ))
  have hδ0_pos : 0 < δ0 := lt_min (sub_pos.mpr bd.hab) (by positivity)
  have hδ0_le_ba : δ0 ≤ b - a := min_le_left _ _
  have hδ0_inv : 1 / δ0 ≤ max (1 / (b - a)) ((n + 1 : ℝ) ^ 2) := by
    unfold δ0
    rcases le_total (b - a) ((n + 1 : ℝ) ^ (-2 : ℤ)) with hle | hle
    · rw [min_eq_left hle]; exact le_max_left _ _
    · rw [min_eq_right hle]
      have heq : 1 / ((n + 1 : ℝ) ^ (-2 : ℤ)) = (n + 1 : ℝ) ^ 2 := by
        rw [zpow_neg, zpow_ofNat, one_div, inv_inv]
      rw [heq]; exact le_max_right _ _
  have hwt_ratio : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |x - y| ≤ δ0 →
      (smithWeight bd.meas x) ^ n ≤ Real.exp CH * (smithWeight bd.meas y) ^ n := by
    intro x hx y hy hxy
    have h1 : |smithPot bd.meas x - smithPot bd.meas y| ≤ CH * Real.sqrt δ0 :=
      (hCH x hx y hy).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hxy) hCH_pos.le)
    have hsq_le : Real.sqrt δ0 ≤ 1 / (n + 1 : ℝ) := by
      have hle : δ0 ≤ (1 / (n + 1 : ℝ)) ^ 2 := by
        calc δ0 ≤ (n + 1 : ℝ) ^ (-2 : ℤ) := min_le_right _ _
          _ = (1 / (n + 1 : ℝ)) ^ 2 := by rw [zpow_neg, zpow_ofNat, one_div_pow, one_div]
      calc Real.sqrt δ0 ≤ Real.sqrt ((1 / (n + 1 : ℝ)) ^ 2) := Real.sqrt_le_sqrt hle
        _ = 1 / (n + 1 : ℝ) := Real.sqrt_sq (by positivity)
    have hn_mul : (n : ℝ) * (smithPot bd.meas x - smithPot bd.meas y) ≤ CH := by
      have hdiff : smithPot bd.meas x - smithPot bd.meas y ≤ CH / (n + 1 : ℝ) := by
        have hle := (le_abs_self _).trans h1
        have h2 : CH * Real.sqrt δ0 ≤ CH * (1 / (n + 1 : ℝ)) :=
          mul_le_mul_of_nonneg_left hsq_le hCH_pos.le
        have h3 : CH * (1 / (n + 1 : ℝ)) = CH / (n + 1 : ℝ) := by ring
        linarith
      have hmul := mul_le_mul_of_nonneg_left hdiff (Nat.cast_nonneg n)
      have hfrac : (n : ℝ) * (CH / (n + 1 : ℝ)) ≤ CH := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith [hCH_pos]
      exact hmul.trans hfrac
    unfold smithWeight
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith
  refine bd.smithNormC_le n Q fun x0 hx0 => ?_
  let lo : ℝ := min x0 (b - δ0)
  let hi : ℝ := lo + δ0
  have hlo_ge : a ≤ lo := le_min hx0.1 (by linarith)
  have hhi_le : hi ≤ b := by have := min_le_right x0 (b - δ0); linarith
  have hx0_in_I : x0 ∈ Icc lo hi := by
    refine ⟨min_le_left _ _, ?_⟩
    rcases le_total x0 (b - δ0) with h | h
    · simp only [hi, lo, min_eq_left h]; linarith
    · simp only [hi, lo, min_eq_right h]; linarith [hx0.2]
  have hI_sub : Icc lo hi ⊆ Icc a b := fun t ht => ⟨hlo_ge.trans ht.1, ht.2.trans hhi_le⟩
  have hQ_cont : Continuous (fun t : ℝ => ‖Q.eval (t : ℂ)‖) :=
    (Q.continuous.comp Complex.continuous_ofReal).norm
  obtain ⟨xs, hxs_I, hxs_max⟩ := isCompact_Icc.exists_isMaxOn ⟨x0, hx0_in_I⟩ hQ_cont.continuousOn
  set MI : ℝ := ‖Q.eval (xs : ℂ)‖
  by_cases hMI0 : MI = 0
  · have hQx0 : ‖Q.eval (x0 : ℂ)‖ = 0 :=
      le_antisymm (hMI0 ▸ hxs_max hx0_in_I) (norm_nonneg _)
    rw [hQx0, mul_zero]; exact mul_nonneg (by positivity) (bd.smithNormC_nonneg n P)
  have hMI_pos : 0 < MI := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hMI0)
  have hex_y : ∃ y ∈ Icc lo hi, δ0 / (16 * (m : ℝ) ^ 2) ≤ ‖(y : ℂ) - α‖ ∧ MI / 2 ≤ ‖Q.eval (y : ℂ)‖ := by
    by_cases hfar : δ0 / (16 * (m : ℝ) ^ 2) ≤ ‖(xs : ℂ) - α‖
    · exact ⟨xs, hxs_I, hfar, by linarith⟩
    · push Not at hfar
      let s : ℝ := δ0 / (8 * (m : ℝ) ^ 2)
      have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
      have hs_pos : 0 < s := by positivity
      have h2s_le : 2 * s ≤ δ0 := by
        rw [show 2 * s = δ0 / (4 * (m : ℝ) ^ 2) by unfold s; ring]
        exact div_le_self hδ0_pos.le (by nlinarith)
      obtain ⟨y, hy_I, hdist_ys⟩ : ∃ y ∈ Icc lo hi, |y - xs| = s := by
        by_cases hright : xs + s ≤ hi
        · exact ⟨xs + s, ⟨by linarith [hxs_I.1], hright⟩, by simp [abs_of_pos hs_pos]⟩
        · push Not at hright
          refine ⟨xs - s, ⟨by linarith [hxs_I.2, h2s_le], by linarith [hxs_I.2]⟩, ?_⟩
          simp [abs_of_neg (neg_lt_zero.mpr hs_pos)]
      refine ⟨y, hy_I, ?_, ?_⟩
      ·
        have htri := norm_sub_norm_le ((y : ℂ) - (xs : ℂ)) (α - (xs : ℂ))
        have hsub : ((y : ℂ) - (xs : ℂ)) - (α - (xs : ℂ)) = (y : ℂ) - α := by ring
        rw [hsub, norm_sub_rev α (xs : ℂ), ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs, hdist_ys] at htri
        have hs_eq : s - δ0 / (16 * (m : ℝ) ^ 2) = δ0 / (16 * (m : ℝ) ^ 2) := by unfold s; ring
        linarith
      ·
        let u : ℂ := starRingEnd ℂ (Q.eval (xs : ℂ)) / (MI : ℂ)
        have hu_norm : ‖u‖ = 1 := by
          simp only [u, norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hMI_pos.le]
          exact div_self hMI_pos.ne'
        let R : ℝ[X] := ∑ k ∈ Finset.range m, Polynomial.C (u * Q.coeff k).re * Polynomial.X ^ k
        have hR_eval : ∀ t : ℝ, R.eval t = (u * Q.eval (t : ℂ)).re := by
          intro t
          unfold R
          rw [Polynomial.eval_finsetSum]
          have hQ_sum : Q.eval (t : ℂ) = ∑ k ∈ Finset.range m, Q.coeff k * (t : ℂ) ^ k :=
            Polynomial.eval_eq_sum_range' (by omega : Q.natDegree < m) (t : ℂ)
          rw [hQ_sum, Finset.mul_sum, Complex.re_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
          have hpow : ((t : ℂ) ^ k) = ((t ^ k : ℝ) : ℂ) := by push_cast; rfl
          rw [hpow, ← mul_assoc]
          conv_rhs => rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
          ring
        have hR_xs : R.eval xs = MI := by
          rw [hR_eval]
          have hmul : u * Q.eval (xs : ℂ) = (MI : ℂ) := by
            simp only [u]
            have hconj : starRingEnd ℂ (Q.eval (xs : ℂ)) * Q.eval (xs : ℂ) = ((MI ^ 2 : ℝ) : ℂ) := by
              rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
            rw [div_mul_eq_mul_div, hconj, Complex.ofReal_pow, sq,
              mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hMI_pos.ne')]
          rw [hmul, Complex.ofReal_re]
        have hR_le : ∀ t ∈ Icc lo hi, |R.eval t| ≤ MI := by
          intro t ht
          rw [hR_eval]
          calc |(u * Q.eval (t : ℂ)).re| ≤ ‖u * Q.eval (t : ℂ)‖ := Complex.abs_re_le_norm _
            _ = ‖Q.eval (t : ℂ)‖ := by rw [norm_mul, hu_norm, one_mul]
            _ ≤ MI := hxs_max ht
        let c : ℝ := (lo + hi) / 2
        let h : ℝ := δ0 / 2
        have hh_pos : 0 < h := half_pos hδ0_pos
        let r : ℝ[X] := Polynomial.C (1 / MI) * R.comp (Polynomial.C h * Polynomial.X + Polynomial.C c)
        have hr_eval : ∀ v : ℝ, r.eval v = R.eval (c + h * v) / MI := by
          intro v; simp [r, div_eq_inv_mul, add_comm]
        have hr_deg : r.natDegree ≤ m - 1 := by
          have hR_deg : R.natDegree ≤ m - 1 := by
            refine (Polynomial.natDegree_sum_le _ _).trans ?_
            rw [Finset.fold_max_le]
            exact ⟨Nat.zero_le _, fun k hk => (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by
              have := Finset.mem_range.mp hk; omega)⟩
          have hlin_deg : (Polynomial.C h * Polynomial.X + Polynomial.C c).natDegree ≤ 1 := by
            refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
            exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
          calc r.natDegree ≤ (R.comp (Polynomial.C h * Polynomial.X + Polynomial.C c)).natDegree :=
                Polynomial.natDegree_C_mul_le _ _
            _ ≤ R.natDegree * (Polynomial.C h * Polynomial.X + Polynomial.C c).natDegree :=
                Polynomial.natDegree_comp_le
            _ ≤ (m - 1) * 1 := Nat.mul_le_mul hR_deg hlin_deg
            _ = m - 1 := mul_one _
        have hr_bd : ∀ v ∈ Icc (-1 : ℝ) 1, |r.eval v| ≤ 1 := by
          intro v hv
          rw [hr_eval, abs_div, abs_of_pos hMI_pos, div_le_one hMI_pos]
          refine hR_le (c + h * v) ?_
          exact ⟨by unfold c h hi; nlinarith [hv.1], by unfold c h hi; nlinarith [hv.2]⟩
        have hr_deriv_bd : ∀ v ∈ Icc (-1 : ℝ) 1, |r.derivative.eval v| ≤ 2 * (m : ℝ) ^ 2 := by
          have hT1_le : (Polynomial.Chebyshev.T ℝ ((m - 1 : ℕ) : ℤ)).derivative.eval 1 ≤ (m : ℝ) ^ 2 := by
            have hT_d : ∀ d : ℕ, (Polynomial.Chebyshev.T ℝ (d : ℤ)).eval 1 = 1 ∧
                (Polynomial.Chebyshev.T ℝ (d : ℤ)).derivative.eval 1 = (d : ℝ) ^ 2 := by
              intro d; induction d using Nat.strong_induction_on with
              | ind d ih =>
                match d with
                | 0 => simp [Polynomial.Chebyshev.T_zero]
                | 1 => simp [Polynomial.Chebyshev.T_one]
                | k + 2 =>
                  have hrec := Polynomial.Chebyshev.T_add_two ℝ (k : ℤ)
                  have hk1 := ih (k + 1) (by omega)
                  have hk0 := ih k (by omega)
                  have hcast : ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 := by push_cast; ring
                  have hcast1 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
                  rw [hcast, hrec]
                  constructor
                  · rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul,
                      Polynomial.eval_ofNat, Polynomial.eval_X, ← hcast1, hk1.1, hk0.1]
                    ring
                  · rw [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_mul,
                      Polynomial.derivative_ofNat, zero_mul, zero_add, Polynomial.derivative_X, mul_one,
                      Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul,
                      Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X, ← hcast1, hk1.1, hk1.2, hk0.2]
                    push_cast; ring
            rw [(hT_d (m - 1)).2]
            have : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (Nat.sub_le m 1)
            nlinarith
          have hnonneg_v : ∀ (p : ℝ[X]), p.natDegree ≤ m - 1 → (∀ u ∈ Icc (-1 : ℝ) 1, |p.eval u| ≤ 1) →
              ∀ v ∈ Icc (0 : ℝ) 1, |p.derivative.eval v| ≤ 2 * (m : ℝ) ^ 2 := by
            intro p hp_deg hp_bd v hv
            let a1 : ℝ := (v + 1) / 2
            let b1 : ℝ := (v - 1) / 2
            have ha1_ge : 1 / 2 ≤ a1 := by unfold a1; linarith [hv.1]
            let g : ℝ[X] := p.comp (Polynomial.C a1 * Polynomial.X + Polynomial.C b1)
            have hg_deg : g.degree ≤ (m - 1 : ℕ) := by
              have hlin : (Polynomial.C a1 * Polynomial.X + Polynomial.C b1).natDegree ≤ 1 :=
                (Polynomial.natDegree_add_le _ _).trans (max_le ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)) (by simp))
              exact Polynomial.degree_le_natDegree.trans (WithBot.coe_le_coe.mpr
                (Polynomial.natDegree_comp_le.trans ((Nat.mul_le_mul hp_deg hlin).trans (by simp))))
            have hg_bd : ∀ w ∈ Icc (-1 : ℝ) 1, |g.eval w| ≤ 1 := by
              intro w hw
              simp only [g, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
                Polynomial.eval_C, Polynomial.eval_X]
              exact hp_bd _ ⟨by unfold a1 b1; nlinarith [hw.1, hv.1, hv.2],
                             by unfold a1 b1; nlinarith [hw.2, hv.1, hv.2]⟩
            have h1 := Polynomial.Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one
              (n := m - 1) (P := g) (k := 1) (x := 1) le_rfl hg_deg hg_bd
            have h2 := Polynomial.Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one
              (n := m - 1) (P := -g) (k := 1) (x := 1) le_rfl (by simpa using hg_deg)
              (fun w hw => by simpa using hg_bd w hw)
            simp only [Function.iterate_one, Polynomial.derivative_neg, Polynomial.eval_neg] at h1 h2
            have hg_abs : |g.derivative.eval 1| ≤ (m : ℝ) ^ 2 :=
              abs_le.mpr ⟨by linarith [h2, hT1_le], h1.trans hT1_le⟩
            have hchain : g.derivative.eval 1 = a1 * p.derivative.eval v := by
              have hd1 : HasDerivAt (fun w => g.eval w) (g.derivative.eval 1) 1 := g.hasDerivAt 1
              have hd2 : HasDerivAt (fun w => p.eval (a1 * w + b1)) (p.derivative.eval (a1 * 1 + b1) * a1) 1 := by
                have haff : HasDerivAt (fun w => a1 * w + b1) a1 1 := by
                  simpa using ((hasDerivAt_id (1 : ℝ)).const_mul a1).add_const b1
                exact (p.hasDerivAt _).comp 1 haff
              have hfun : (fun w => g.eval w) = (fun w => p.eval (a1 * w + b1)) := by
                ext w; simp [g]
              rw [hfun] at hd1
              have hu := hd1.unique hd2
              have hv1 : a1 * 1 + b1 = v := by unfold a1 b1; ring
              rw [hv1] at hu; linarith
            rw [hchain, abs_mul, abs_of_pos (by linarith)] at hg_abs
            nlinarith [abs_nonneg (p.derivative.eval v)]
          intro v hv
          rcases le_total 0 v with hv0 | hv0
          · exact hnonneg_v r hr_deg hr_bd v ⟨hv0, hv.2⟩
          · let rneg : ℝ[X] := r.comp (-Polynomial.X)
            have hrneg_deg : rneg.natDegree ≤ m - 1 :=
              Polynomial.natDegree_comp_le.trans (by simp [hr_deg])
            have hrneg_bd : ∀ u ∈ Icc (-1 : ℝ) 1, |rneg.eval u| ≤ 1 := fun u hu => by
              simp only [rneg, Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X]
              exact hr_bd (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
            have h := hnonneg_v rneg hrneg_deg hrneg_bd (-v) ⟨by linarith, by linarith [hv.1]⟩
            have hder : rneg.derivative.eval (-v) = -r.derivative.eval v := by
              have hd1 := rneg.hasDerivAt (-v)
              have hd2 : HasDerivAt (fun w => r.eval (-w)) (r.derivative.eval (-(-v)) * (-1)) (-v) :=
                (r.hasDerivAt _).comp (-v) (hasDerivAt_id (-v)).neg
              have hfun : (fun w => rneg.eval w) = (fun w => r.eval (-w)) := by ext w; simp [rneg]
              rw [hfun] at hd1
              have hu := hd1.unique hd2
              simp at hu; exact hu
            rwa [hder, abs_neg] at h
        have hR_deriv_bd : ∀ t ∈ Icc lo hi, |R.derivative.eval t| ≤ (4 * (m : ℝ) ^ 2 / δ0) * MI := by
          intro t ht
          let v : ℝ := (t - c) / h
          have hv_mem : v ∈ Icc (-1 : ℝ) 1 := by
            unfold v c h hi
            rw [mem_Icc, le_div_iff₀ (half_pos hδ0_pos), div_le_iff₀ (half_pos hδ0_pos)]
            exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
          have htv : c + h * v = t := by unfold v; field_simp [hh_pos.ne']; ring
          have hder : r.derivative.eval v = (h / MI) * R.derivative.eval t := by
            have hd1 : HasDerivAt (fun w : ℝ => r.eval w) (r.derivative.eval v) v := r.hasDerivAt v
            have hd2 : HasDerivAt (fun w : ℝ => R.eval (c + h * w) / MI)
                (R.derivative.eval (c + h * v) * h / MI) v := by
              have haff : HasDerivAt (fun w : ℝ => c + h * w) h v := by
                simpa using ((hasDerivAt_id v).const_mul h).const_add c
              exact ((R.hasDerivAt (c + h * v)).comp v haff).div_const MI
            have heq_fn : (fun w : ℝ => r.eval w) = (fun w : ℝ => R.eval (c + h * w) / MI) := funext hr_eval
            rw [heq_fn] at hd1
            have huniq := hd1.unique hd2
            rw [htv] at huniq
            linarith [show R.derivative.eval t * h / MI = (h / MI) * R.derivative.eval t by ring]
          have hbd := hr_deriv_bd v hv_mem
          rw [hder, abs_mul, abs_of_pos (div_pos hh_pos hMI_pos)] at hbd
          have h1 := mul_le_mul_of_nonneg_left hbd (div_pos hMI_pos hh_pos).le
          rw [← mul_assoc, div_mul_div_cancel₀ hh_pos.ne', div_self hMI_pos.ne', one_mul] at h1
          have heq : MI / h * (2 * (m : ℝ) ^ 2) = (4 * (m : ℝ) ^ 2 / δ0) * MI := by unfold h; field_simp; ring
          rwa [heq] at h1
        have hmvt : |R.eval xs - R.eval y| ≤ MI / 2 := by
          have hdiff_bd : ‖R.eval xs - R.eval y‖ ≤ ((4 * (m : ℝ) ^ 2 / δ0) * MI) * ‖xs - y‖ := by
            have hconv : Convex ℝ (Icc lo hi) := convex_Icc lo hi
            refine hconv.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun t => R.eval t)
              (f' := fun t => R.derivative.eval t) (fun t _ => (R.hasDerivAt t).hasDerivWithinAt)
              (fun t ht => by simpa [Real.norm_eq_abs] using hR_deriv_bd t ht) hy_I hxs_I
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm xs y, hdist_ys] at hdiff_bd
          have hcalc : (4 * (m : ℝ) ^ 2 / δ0) * MI * s = MI / 2 := by
            unfold s; field_simp [hδ0_pos.ne', (show (m : ℝ) ≠ 0 by positivity)]; ring
          rwa [hcalc] at hdiff_bd
        have hRy_ge : MI / 2 ≤ |R.eval y| := by
          rw [hR_xs] at hmvt
          have h1 := (abs_le.mp hmvt).2
          linarith [le_abs_self (R.eval y)]
        have hRy_le_Q : |R.eval y| ≤ ‖Q.eval (y : ℂ)‖ := by
          rw [hR_eval]
          calc |(u * Q.eval (y : ℂ)).re| ≤ ‖u * Q.eval (y : ℂ)‖ := Complex.abs_re_le_norm _
            _ = ‖Q.eval (y : ℂ)‖ := by rw [norm_mul, hu_norm, one_mul]
        exact hRy_ge.trans hRy_le_Q
  obtain ⟨y, hy_I, hy_dist, hy_Q⟩ := hex_y
  have hy_ab : y ∈ Icc a b := hI_sub hy_I
  have hx0_y_dist : |x0 - y| ≤ δ0 := by
    rw [abs_le]
    exact ⟨by linarith [hx0_in_I.1, hy_I.2], by linarith [hx0_in_I.2, hy_I.1]⟩
  have hwt := hwt_ratio x0 hx0 y hy_ab hx0_y_dist
  have hQx0_le_2Qy : ‖Q.eval (x0 : ℂ)‖ ≤ 2 * ‖Q.eval (y : ℂ)‖ := by
    have h1 : ‖Q.eval (x0 : ℂ)‖ ≤ MI := hxs_max hx0_in_I
    linarith
  have hPy_eq : ‖P.eval (y : ℂ)‖ = ‖(y : ℂ) - α‖ * ‖Q.eval (y : ℂ)‖ := by
    rw [hdiv, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, norm_mul]
  have hQy_le_Py : ‖Q.eval (y : ℂ)‖ ≤ (16 * (m : ℝ) ^ 2 / δ0) * ‖P.eval (y : ℂ)‖ := by
    have hmul := mul_le_mul_of_nonneg_right hy_dist (norm_nonneg (Q.eval (y : ℂ)))
    rw [← hPy_eq] at hmul
    have h2 := mul_le_mul_of_nonneg_left hmul (show 0 ≤ 16 * (m : ℝ) ^ 2 / δ0 by positivity)
    have hcancel : (16 * (m : ℝ) ^ 2 / δ0) * (δ0 / (16 * (m : ℝ) ^ 2)) = 1 := by
      field_simp [hδ0_pos.ne', (show (m : ℝ) ≠ 0 by positivity)]
    rwa [← mul_assoc, hcancel, one_mul] at h2
  have hfac_le : 32 * Real.exp CH * ((m : ℝ) ^ 2 / δ0) ≤ C0 * ((2 * (max n m : ℝ)) ^ 4) := by
    set M : ℝ := max (n : ℝ) (m : ℝ)
    have hM_ge1 : (1 : ℝ) ≤ M := (Nat.one_le_cast.mpr hm).trans (le_max_right _ _)
    have h2M_ge1 : (1 : ℝ) ≤ 2 * M := by linarith
    have hm_le2M : (m : ℝ) ≤ 2 * M := (le_max_right (n : ℝ) (m : ℝ)).trans (by linarith)
    have hn1_le2M : (n + 1 : ℝ) ≤ 2 * M := by linarith [le_max_left (n : ℝ) (m : ℝ)]
    have hm2_le : (m : ℝ) ^ 2 ≤ (2 * M) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le2M 2
    have hn2_le : (n + 1 : ℝ) ^ 2 ≤ (2 * M) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hn1_le2M 2
    have h2M2_le4 : (2 * M) ^ 2 ≤ (2 * M) ^ 4 := by
      have h1 : (1 : ℝ) ≤ (2 * M) ^ 2 := one_le_pow₀ h2M_ge1
      calc (2 * M) ^ 2 = (2 * M) ^ 2 * 1 := (mul_one _).symm
        _ ≤ (2 * M) ^ 2 * (2 * M) ^ 2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
        _ = (2 * M) ^ 4 := by ring
    have h1_inv : (m : ℝ) ^ 2 / δ0 ≤ max (1 / (b - a)) 4 * (2 * M) ^ 4 := by
      rw [div_eq_mul_inv, ← one_div]
      refine (mul_le_mul_of_nonneg_left hδ0_inv (sq_nonneg (m : ℝ))).trans ?_
      rw [mul_max_of_nonneg _ _ (sq_nonneg (m : ℝ))]
      refine max_le ?_ ?_
      · rw [mul_comm]
        exact mul_le_mul (le_max_left _ _) (hm2_le.trans h2M2_le4) (sq_nonneg _) (by positivity)
      · have hprod : (m : ℝ) ^ 2 * (n + 1 : ℝ) ^ 2 ≤ (2 * M) ^ 4 := by
          calc (m : ℝ) ^ 2 * (n + 1 : ℝ) ^ 2
              ≤ (2 * M) ^ 2 * (2 * M) ^ 2 := mul_le_mul hm2_le hn2_le (sq_nonneg _) (sq_nonneg _)
            _ = (2 * M) ^ 4 := by ring
        calc (m : ℝ) ^ 2 * (n + 1 : ℝ) ^ 2
            ≤ 1 * (2 * M) ^ 4 := by linarith
          _ ≤ max (1 / (b - a)) 4 * (2 * M) ^ 4 :=
              mul_le_mul_of_nonneg_right ((by norm_num : (1 : ℝ) ≤ 4).trans (le_max_right _ _)) (by positivity)
    unfold C0
    calc 32 * Real.exp CH * ((m : ℝ) ^ 2 / δ0)
        ≤ 32 * Real.exp CH * (max (1 / (b - a)) 4 * (2 * M) ^ 4) :=
          mul_le_mul_of_nonneg_left h1_inv (by positivity)
      _ = 32 * Real.exp CH * max (1 / (b - a)) 4 * (2 * M) ^ 4 := by ring
  have hwt_y_nn : 0 ≤ Real.exp CH * (smithWeight bd.meas y) ^ n :=
    mul_nonneg (Real.exp_pos CH).le (pow_nonneg (bd.smithWeight_pos y).le n)
  calc (smithWeight bd.meas x0) ^ n * ‖Q.eval (x0 : ℂ)‖
      ≤ (Real.exp CH * (smithWeight bd.meas y) ^ n) * (2 * ‖Q.eval (y : ℂ)‖) :=
        mul_le_mul hwt hQx0_le_2Qy (norm_nonneg _) hwt_y_nn
    _ ≤ (Real.exp CH * (smithWeight bd.meas y) ^ n) * (2 * ((16 * (m : ℝ) ^ 2 / δ0) * ‖P.eval (y : ℂ)‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hQy_le_Py (by norm_num)) hwt_y_nn
    _ = (32 * Real.exp CH * ((m : ℝ) ^ 2 / δ0)) * ((smithWeight bd.meas y) ^ n * ‖P.eval (y : ℂ)‖) := by ring
    _ ≤ (C0 * ((2 * (max n m : ℝ)) ^ 4)) * smithNormC bd.meas a b n P :=
        mul_le_mul hfac_le (bd.le_smithNormC n P hy_ab)
          (mul_nonneg (pow_nonneg (bd.smithWeight_pos y).le n) (norm_nonneg _)) (by positivity)


theorem smith_cor33 :
    ∃ C : ℕ, ∀ (n : ℕ) (P : ℝ[X]) (Q : ℤ[X]),
      2 ≤ n → (P.natDegree < n ∨ P = 0) → Squarefree (Q.map (Int.castRingHom ℚ)) → Q.natDegree = n →
      ∃ R : ℤ[X], (R.natDegree < n ∨ R = 0) ∧
        smithNormC bd.meas a b n (P.map Complex.ofRealHom - toC R) ≤
          (n : ℝ) ^ C * smithNormZ bd.meas a b n Q := by
  obtain ⟨C0, hC0_ge1, hmark⟩ := bd.markov_div_root
  obtain ⟨K, hK⟩ := exists_nat_gt (32 * C0)
  refine ⟨K + 6, fun n P Q hn hPdeg hQsf hQdeg => ?_⟩
  have hQ0 : Q ≠ 0 := by intro h; rw [h, natDegree_zero] at hQdeg; omega
  have hQ_sep : (toC Q).Separable := by
    rw [AuxCommon.toC_eq_map_rat]
    exact (PerfectField.separable_iff_squarefree.mpr hQsf).map
  have hcard : (toC Q).roots.toFinset.card = Q.natDegree := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hQ_sep), AuxCommon.card_roots_toC]
  let e := (toC Q).roots.toFinset.equivFinOfCardEq hcard
  let α : Fin Q.natDegree → ℂ := fun i => (e.symm i).1
  have hα_inj : Function.Injective α := fun i j hij => e.symm.injective (Subtype.ext hij)
  have hα_root : ∀ i, (toC Q).eval (α i) = 0 := fun i =>
    (Polynomial.mem_roots (AuxCommon.toC_ne_zero hQ0)).mp (Multiset.mem_toFinset.mp (e.symm i).2)
  have hPdeg' : P.natDegree < Q.natDegree ∨ P = 0 := hQdeg.symm ▸ hPdeg
  obtain ⟨β, R, hRdeg, hβ_sum, hpoly_eq⟩ := smith_thm32 hQsf (by omega) hα_inj hα_root P hPdeg'
  refine ⟨R, hQdeg ▸ hRdeg, ?_⟩
  have hdiff : P.map Complex.ofRealHom - toC R =
      ∑ i : Fin Q.natDegree, Polynomial.C (β i) * ((toC Q) /ₘ (Polynomial.X - Polynomial.C (α i))) := by
    linear_combination hpoly_eq
  rw [hdiff]
  have hsum_le := bd.smithNormC_sum_le Finset.univ n
    (fun i : Fin Q.natDegree => Polynomial.C (β i) * ((toC Q) /ₘ (Polynomial.X - Polynomial.C (α i))))
  have heach : ∀ i : Fin Q.natDegree,
      smithNormC bd.meas a b n (Polynomial.C (β i) * ((toC Q) /ₘ (Polynomial.X - Polynomial.C (α i)))) ≤
        ‖β i‖ * (C0 * (2 * (n : ℝ)) ^ 4 * smithNormZ bd.meas a b n Q) := by
    intro i
    rw [bd.smithNormC_C_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hm := hmark n n (toC Q) (α i) (by omega) (by rw [AuxCommon.natDegree_toC, hQdeg]) (hα_root i)
    simpa [max_self, smithNormZ] using hm
  have htot : smithNormC bd.meas a b n (∑ i : Fin Q.natDegree,
      Polynomial.C (β i) * ((toC Q) /ₘ (Polynomial.X - Polynomial.C (α i)))) ≤
      (∑ i : Fin Q.natDegree, ‖β i‖) * (C0 * (2 * (n : ℝ)) ^ 4 * smithNormZ bd.meas a b n Q) := by
    refine hsum_le.trans ((Finset.sum_le_sum fun i _ => heach i).trans ?_)
    rw [← Finset.sum_mul]
  refine htot.trans ?_
  have hβ_le : ∑ i : Fin Q.natDegree, ‖β i‖ ≤ 2 * (n : ℝ) ^ 2 := by
    have hβ_sum' : ∑ i : Fin Q.natDegree, ‖β i‖ ≤ 2 * (n : ℝ) * Real.sqrt (n : ℝ) := by
      have hcast : (Q.natDegree : ℝ) = (n : ℝ) := congrArg Nat.cast hQdeg
      rwa [hcast] at hβ_sum
    have hsq : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
      have : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
        have h1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (by omega); nlinarith
      exact (Real.sqrt_le_sqrt this).trans (by rw [Real.sqrt_sq (Nat.cast_nonneg n)])
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hconst : (2 * (n : ℝ) ^ 2) * (C0 * (2 * (n : ℝ)) ^ 4) ≤ (n : ℝ) ^ (K + 6) := by
    have h1 : (2 * (n : ℝ) ^ 2) * (C0 * (2 * (n : ℝ)) ^ 4) = (32 * C0) * (n : ℝ) ^ 6 := by ring
    rw [h1, pow_add]
    have h2 : (32 * C0) ≤ (n : ℝ) ^ K := by
      have hK_le : (K : ℝ) ≤ (n : ℝ) ^ K := by
        exact_mod_cast (Nat.lt_pow_self (by omega : 1 < n) (n := K)).le
      linarith
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  have hnorm_nn : 0 ≤ smithNormZ bd.meas a b n Q := bd.smithNormC_nonneg n (toC Q)
  calc (∑ i : Fin Q.natDegree, ‖β i‖) * (C0 * (2 * (n : ℝ)) ^ 4 * smithNormZ bd.meas a b n Q)
      ≤ (2 * (n : ℝ) ^ 2) * (C0 * (2 * (n : ℝ)) ^ 4 * smithNormZ bd.meas a b n Q) :=
        mul_le_mul_of_nonneg_right hβ_le (by positivity)
    _ = ((2 * (n : ℝ) ^ 2) * (C0 * (2 * (n : ℝ)) ^ 4)) * smithNormZ bd.meas a b n Q := by ring
    _ ≤ (n : ℝ) ^ (K + 6) * smithNormZ bd.meas a b n Q :=
        mul_le_mul_of_nonneg_right hconst hnorm_nn


lemma mvPoly_exists_nonvanishing_grid : ∀ (r D : ℕ) (F : MvPolynomial (Fin r) ℚ),
    F ≠ 0 → (∀ i : Fin r, F.degreeOf i ≤ D) →
    ∃ b : Fin r → ℕ, (∀ i, b i ≤ D) ∧ MvPolynomial.eval (fun i => (b i : ℚ)) F ≠ 0 := by
  intro r
  induction r with
  | zero =>
    intro D F hF _
    refine ⟨Fin.elim0, fun i => i.elim0, ?_⟩
    have hconst : F = MvPolynomial.C (MvPolynomial.eval Fin.elim0 F) := by
      rw [MvPolynomial.eq_C_of_isEmpty F]; congr 1
      simp
    intro h0; apply hF
    have hfun : (fun i : Fin 0 => ((Fin.elim0 i : ℕ) : ℚ)) = Fin.elim0 := funext fun i => i.elim0
    rw [hfun] at h0
    rw [hconst, h0, map_zero]
  | succ r ih =>
    intro D F hF hdeg
    let e := MvPolynomial.finSuccEquiv ℚ r
    let P := e F
    have hP0 : P ≠ 0 := fun h => hF (e.injective (by simpa [P] using h))
    have hPdeg : P.natDegree ≤ D := by
      rw [MvPolynomial.natDegree_finSuccEquiv]; exact hdeg 0
    have hlc0 : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
    have hlc_deg : ∀ i : Fin r, P.leadingCoeff.degreeOf i ≤ D := by
      intro i
      have hle := MvPolynomial.degreeOf_coeff_finSuccEquiv F i P.natDegree
      exact hle.trans (hdeg i.succ)
    obtain ⟨bRest, hbRest_le, hbRest_ne⟩ := ih D P.leadingCoeff hlc0 hlc_deg
    let evRest : MvPolynomial (Fin r) ℚ →+* ℚ := MvPolynomial.eval (fun i => (bRest i : ℚ))
    let g : ℚ[X] := P.map evRest
    have hg0 : g ≠ 0 := by
      intro h0
      have hlc_ev : evRest P.leadingCoeff = 0 := by
        have := congrArg (fun p : ℚ[X] => p.coeff P.natDegree) h0
        simpa [g, Polynomial.coeff_map, Polynomial.coeff_natDegree] using this
      exact hbRest_ne hlc_ev
    have hg_deg : g.natDegree ≤ D := Polynomial.natDegree_map_le.trans hPdeg
    have hex0 : ∃ b0 ∈ Finset.range (D + 1), g.eval (b0 : ℚ) ≠ 0 := by
      by_contra hall
      push Not at hall
      have hsub : (Finset.range (D + 1)).image (fun k : ℕ => (k : ℚ)) ⊆ g.roots.toFinset := by
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨k, hk, rfl⟩
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hg0, IsRoot.def]
        exact hall k hk
      have hcard1 : ((Finset.range (D + 1)).image (fun k : ℕ => (k : ℚ))).card = D + 1 := by
        rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
      have hcard2 : g.roots.toFinset.card ≤ g.natDegree :=
        (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' g)
      have := Finset.card_le_card hsub
      omega
    obtain ⟨b0, hb0_mem, hb0_ne⟩ := hex0
    refine ⟨Fin.cons b0 bRest, fun i => Fin.cases (by simp only [Fin.cons_zero]; have := Finset.mem_range.mp hb0_mem; omega)
      (fun j => by simp only [Fin.cons_succ]; exact hbRest_le j) i, ?_⟩
    have heval : MvPolynomial.eval (fun i => ((Fin.cons (α := fun _ => ℕ) b0 bRest i : ℕ) : ℚ)) F = g.eval (b0 : ℚ) := by
      have h1 := MvPolynomial.eval_polynomial_eval_finSuccEquiv (x := fun i => (bRest i : ℚ)) F (MvPolynomial.C (b0 : ℚ))
      have hcases : (fun i : Fin (r + 1) => ((Fin.cons (α := fun _ => ℕ) b0 bRest i : ℕ) : ℚ)) =
          Fin.cases (MvPolynomial.eval (fun i => (bRest i : ℚ)) (MvPolynomial.C (b0 : ℚ))) (fun i => (bRest i : ℚ)) := by
        ext i; refine Fin.cases (by simp) (fun j => by simp) i
      rw [hcases, ← h1]
      have hmap_ev : MvPolynomial.eval (fun i => (bRest i : ℚ)) (Polynomial.eval (MvPolynomial.C (b0 : ℚ)) P) =
          g.eval (b0 : ℚ) := by
        change evRest (Polynomial.eval (MvPolynomial.C (b0 : ℚ)) P) = (P.map evRest).eval (b0 : ℚ)
        rw [Polynomial.eval_map, ← Polynomial.eval₂_id, Polynomial.hom_eval₂, RingHom.comp_id]
        simp [evRest]
      exact hmap_ev
    rwa [heval]

theorem exists_squarefree_lincomb {k : ℕ} (P : Fin (k + 1) → ℤ[X])
    (hP_ne : ∀ i, P i ≠ 0)
    (hcop : ∀ d : ℚ[X], (∀ i, d ∣ (P i).map (Int.castRingHom ℚ)) → IsUnit d) :
    let m := Finset.univ.sup (fun i => (P i).natDegree)
    ∃ b : Fin k → ℕ, (∀ i, b i ≤ 2 * m) ∧
      let Q := P (Fin.last k) + ∑ i : Fin k, Polynomial.C (b i : ℤ) * P i.castSucc
      Q.natDegree = m ∧ Squarefree (Q.map (Int.castRingHom ℚ)) := by
  classical
  intro m
  by_cases hm0 : m = 0
  · refine ⟨fun _ => 0, fun _ => Nat.zero_le _, ?_, ?_⟩
    · simp only [Nat.cast_zero, map_zero, zero_mul, Finset.sum_const_zero, add_zero]
      have hle : (P (Fin.last k)).natDegree ≤ m := Finset.le_sup (f := fun i => (P i).natDegree) (Finset.mem_univ (Fin.last k))
      omega
    · simp only [Nat.cast_zero, map_zero, zero_mul, Finset.sum_const_zero, add_zero]
      have hle : (P (Fin.last k)).natDegree ≤ m := Finset.le_sup (f := fun i => (P i).natDegree) (Finset.mem_univ (Fin.last k))
      obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp (by omega : (P (Fin.last k)).natDegree = 0)
      have hc0 : (c : ℚ) ≠ 0 := by
        intro h0; apply hP_ne (Fin.last k); rw [← hc, Int.cast_eq_zero.mp h0, map_zero]
      rw [← hc, Polynomial.map_C]
      exact (Polynomial.isUnit_C.mpr hc0.isUnit).squarefree
  have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero hm0
  let R := MvPolynomial (Fin k) ℚ
  let iQ : ℤ →+* R := MvPolynomial.C.comp (Int.castRingHom ℚ)
  let F : R[X] := (P (Fin.last k)).map iQ +
    ∑ i : Fin k, Polynomial.C (MvPolynomial.X i : R) * (P i.castSucc).map iQ
  have hF_coeff : ∀ j : ℕ, F.coeff j =
      MvPolynomial.C ((P (Fin.last k)).coeff j : ℚ) +
        ∑ i : Fin k, MvPolynomial.X i * MvPolynomial.C ((P i.castSucc).coeff j : ℚ) := by
    intro j
    simp only [F, Polynomial.coeff_add, Polynomial.coeff_map, Polynomial.finsetSum_coeff,
      Polynomial.coeff_C_mul, iQ, RingHom.comp_apply, Int.coe_castRingHom]
  have hF_deg_le : F.natDegree ≤ m := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact Polynomial.natDegree_map_le.trans (Finset.le_sup (f := fun i => (P i).natDegree) (Finset.mem_univ (Fin.last k)))
    · refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun i _ => ?_⟩
      exact (Polynomial.natDegree_C_mul_le _ _).trans
        (Polynomial.natDegree_map_le.trans (Finset.le_sup (f := fun i => (P i).natDegree) (Finset.mem_univ i.castSucc)))
  have hF_coeff_m_ne : F.coeff m ≠ 0 := by
    obtain ⟨j0, _, hj0⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => (P i).natDegree)
    have hlc_ne : ((P j0).coeff m : ℚ) ≠ 0 := by
      have : (P j0).coeff m = (P j0).leadingCoeff := by
        have hmj : m = (P j0).natDegree := hj0
        rw [hmj]; rfl
      rw [this]; exact Int.cast_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr (hP_ne j0))
    intro h0
    rw [hF_coeff m] at h0
    revert hlc_ne
    refine Fin.lastCases ?_ ?_ j0
    · intro hlc_ne
      have hc := congrArg (MvPolynomial.eval (fun _ : Fin k => (0 : ℚ))) h0
      simp only [map_add, MvPolynomial.eval_C, map_sum, map_mul, MvPolynomial.eval_X, zero_mul,
        Finset.sum_const_zero, add_zero, map_zero] at hc
      exact hlc_ne hc
    · intro i0 hlc_ne
      have hc := congrArg (MvPolynomial.eval (fun i : Fin k => if i = i0 then (1 : ℚ) else 0)) h0
      have hc0 := congrArg (MvPolynomial.eval (fun _ : Fin k => (0 : ℚ))) h0
      simp only [map_add, MvPolynomial.eval_C, map_sum, map_mul, MvPolynomial.eval_X, zero_mul,
        Finset.sum_const_zero, add_zero, map_zero] at hc0
      simp only [MvPolynomial.eval_C, map_sum, map_mul, MvPolynomial.eval_X, hc0, zero_add,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, map_zero] at hc
      exact hlc_ne hc
  have hF_deg : F.natDegree = m :=
    le_antisymm hF_deg_le (Polynomial.le_natDegree_of_ne_zero hF_coeff_m_ne)
  let res : R := F.resultant F.derivative m (m - 1)
  have hF_degOf : ∀ (j : ℕ) (i : Fin k), (F.coeff j).degreeOf i ≤ 1 := by
    intro j i
    rw [hF_coeff j]
    refine (MvPolynomial.degreeOf_add_le i _ _).trans (max_le (by rw [MvPolynomial.degreeOf_C]; exact Nat.zero_le 1) ?_)
    refine (MvPolynomial.degreeOf_sum_le i _ _).trans ?_
    rw [Finset.sup_le_iff]
    intro r _
    refine (MvPolynomial.degreeOf_mul_le i _ _).trans ?_
    simp only [MvPolynomial.degreeOf_C, add_zero]
    by_cases hri : r = i
    · subst hri; simp
    · rw [MvPolynomial.degreeOf_X_of_ne (Ne.symm hri)]; exact Nat.zero_le 1
  have hFd_degOf : ∀ (j : ℕ) (i : Fin k), (F.derivative.coeff j).degreeOf i ≤ 1 := by
    intro j i
    rw [Polynomial.coeff_derivative]
    have hC : ((j : R) + 1) = MvPolynomial.C ((j + 1 : ℕ) : ℚ) := by simp
    rw [mul_comm, hC]
    exact (MvPolynomial.degreeOf_mul_le i _ _).trans (by rw [MvPolynomial.degreeOf_C, zero_add]; exact hF_degOf (j + 1) i)
  have hres_degOf : ∀ i : Fin k, res.degreeOf i ≤ 2 * m := by
    intro i
    unfold res Polynomial.resultant
    rw [Matrix.det_apply]
    refine (MvPolynomial.degreeOf_sum_le i _ _).trans ?_
    rw [Finset.sup_le_iff]
    intro σ _
    have hsmul : ∀ (s : ℤ) (p : R), (s • p).degreeOf i ≤ p.degreeOf i := by
      intro s p
      rw [show s • p = MvPolynomial.C (s : ℚ) * p by simp [zsmul_eq_mul]]
      exact (MvPolynomial.degreeOf_mul_le i _ _).trans (by rw [MvPolynomial.degreeOf_C, zero_add])
    refine (hsmul _ _).trans ?_
    have hprod_deg : ∀ (s : Finset (Fin (m + (m - 1)))) (g : Fin (m + (m - 1)) → R),
        (∀ x ∈ s, (g x).degreeOf i ≤ 1) → (∏ x ∈ s, g x).degreeOf i ≤ s.card := by
      intro s g hg
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
        have h1 := MvPolynomial.degreeOf_mul_le i (g a) (∏ x ∈ s, g x)
        have h2 := hg a (Finset.mem_insert_self a s)
        have h3 := ih fun x hx => hg x (Finset.mem_insert_of_mem hx)
        omega
    refine (hprod_deg Finset.univ _ fun x _ => ?_).trans (by simp; omega)
    unfold Polynomial.sylvester
    simp only [Matrix.of_apply]
    refine Fin.addCases (fun j1 => ?_) (fun j1 => ?_) x
    · simp only [Fin.addCases_left]
      split_ifs
      · exact hFd_degOf _ i
      · rw [MvPolynomial.degreeOf_zero]; exact Nat.zero_le 1
    · simp only [Fin.addCases_right]
      split_ifs
      · exact hF_degOf _ i
      · rw [MvPolynomial.degreeOf_zero]; exact Nat.zero_le 1
  have hres_ne : res ≠ 0 := by
    intro hres0
    let K := FractionRing R
    let emb : R →+* K := algebraMap R K
    have hemb_inj : Function.Injective emb := IsFractionRing.injective R K
    let FK : K[X] := F.map emb
    have hFK_deg : FK.natDegree = m := by
      rw [Polynomial.natDegree_map_eq_of_injective hemb_inj, hF_deg]
    have hFK_ne : FK ≠ 0 := by intro h; rw [h, natDegree_zero] at hFK_deg; omega
    have hFK_res0 : FK.resultant FK.derivative m (m - 1) = 0 := by
      have h1 := Polynomial.resultant_map_map (f := F) (g := F.derivative) (m := m) (n := m - 1) emb
      rw [← Polynomial.derivative_map] at h1
      change (F.map emb).resultant (F.map emb).derivative m (m - 1) = 0
      unfold res at hres0
      rw [h1, hres0, map_zero]
    have hnot_cop : ¬ IsCoprime FK FK.derivative := by
      intro hcopK
      let L := AlgebraicClosure K
      let iL : K →+* L := algebraMap K L
      have hFL_res0 : (FK.map iL).resultant (FK.map iL).derivative m (m - 1) = 0 := by
        have h1 := Polynomial.resultant_map_map (f := FK) (g := FK.derivative) (m := m) (n := m - 1) iL
        rw [← Polynomial.derivative_map] at h1
        rw [h1, hFK_res0, map_zero]
      have hFL_deg : (FK.map iL).natDegree = m := by
        rw [Polynomial.natDegree_map_eq_of_injective iL.injective, hFK_deg]
      have hFL_prod := Polynomial.resultant_eq_prod_eval (FK.map iL) (FK.map iL).derivative (m - 1)
        (by rw [Polynomial.natDegree_derivative, hFL_deg]) (IsAlgClosed.splits _)
      rw [hFL_deg, hFL_res0] at hFL_prod
      have hlc_ne : (FK.map iL).leadingCoeff ≠ 0 :=
        Polynomial.leadingCoeff_ne_zero.mpr ((Polynomial.map_ne_zero_iff iL.injective).mpr hFK_ne)
      have hprod0 := (mul_eq_zero.mp hFL_prod.symm).resolve_left (pow_ne_zero _ hlc_ne)
      rw [Multiset.prod_eq_zero_iff, Multiset.mem_map] at hprod0
      obtain ⟨α, hα_root, hα_deriv⟩ := hprod0
      have hα_f : (FK.map iL).eval α = 0 :=
        (Polynomial.mem_roots ((Polynomial.map_ne_zero_iff iL.injective).mpr hFK_ne)).mp hα_root
      obtain ⟨u, v, huv⟩ := hcopK
      have hev := congrArg (fun p : K[X] => (p.map iL).eval α) huv
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_one, hα_f, ← Polynomial.derivative_map, hα_deriv,
        mul_zero, add_zero] at hev
      exact zero_ne_one hev
    have hgcd_nu : ¬ IsUnit (EuclideanDomain.gcd FK FK.derivative) := by
      intro hu
      apply hnot_cop
      rcases hu with ⟨u, hu⟩
      refine ⟨EuclideanDomain.gcdA FK FK.derivative * ↑u⁻¹, EuclideanDomain.gcdB FK FK.derivative * ↑u⁻¹, ?_⟩
      have hab := EuclideanDomain.gcd_eq_gcd_ab FK FK.derivative
      calc EuclideanDomain.gcdA FK FK.derivative * ↑u⁻¹ * FK + EuclideanDomain.gcdB FK FK.derivative * ↑u⁻¹ * FK.derivative
          = (FK * EuclideanDomain.gcdA FK FK.derivative + FK.derivative * EuclideanDomain.gcdB FK FK.derivative) * ↑u⁻¹ := by ring
        _ = EuclideanDomain.gcd FK FK.derivative * ↑u⁻¹ := by rw [← hab]
        _ = (u : K[X]) * ↑u⁻¹ := by rw [← hu]
        _ = 1 := Units.mul_inv u
    have hgcd_ne0 : EuclideanDomain.gcd FK FK.derivative ≠ 0 := fun h =>
      hFK_ne (zero_dvd_iff.mp (h ▸ EuclideanDomain.gcd_dvd_left FK FK.derivative))
    obtain ⟨HK, hHK_irr, hHK_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hgcd_nu hgcd_ne0
    have hHK_dvd_FK : HK ∣ FK := hHK_dvd.trans (EuclideanDomain.gcd_dvd_left _ _)
    have hHK_dvd_FK' : HK ∣ FK.derivative := hHK_dvd.trans (EuclideanDomain.gcd_dvd_right _ _)
    have hHK_deg_pos : 0 < HK.natDegree := by
      by_contra h0; have h0' : HK.natDegree = 0 := by omega
      obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp h0'
      have hc0 : c ≠ 0 := fun h => hHK_irr.ne_zero (by rw [← hc, h, map_zero])
      exact hHK_irr.not_isUnit (hc ▸ Polynomial.isUnit_C.mpr hc0.isUnit)
    let : StrongNormalizationMonoid R := UniqueFactorizationMonoid.strongNormalizationMonoid
    let : NormalizedGCDMonoid R := UniqueFactorizationMonoid.toNormalizedGCDMonoid R
    obtain ⟨s, hs⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors R)
      (HK.support.image HK.coeff)
    have hcoeff_int : ∀ j ∈ HK.support, ∃ r : R, emb r = emb s.1 * HK.coeff j := fun j hj => by
      obtain ⟨r, hr⟩ := hs (HK.coeff j) (Finset.mem_image_of_mem _ hj)
      refine ⟨r, ?_⟩
      simpa [emb, Algebra.smul_def] using hr
    let H0 : R[X] := ∑ j ∈ HK.support, Polynomial.C (if hj : j ∈ HK.support
      then Classical.choose (hcoeff_int j hj) else 0) * Polynomial.X ^ j
    have hH0_map : H0.map emb = Polynomial.C (emb s.1) * HK := by
      ext j
      simp only [H0, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
      by_cases hj : j ∈ HK.support
      · rw [Finset.sum_eq_single j (fun x _ hxj => by simp [Ne.symm hxj]) (fun h => (h hj).elim)]
        simp only [ite_true, hj, dite_true]
        exact Classical.choose_spec (hcoeff_int j hj)
      · rw [Finset.sum_eq_zero (fun x hx => by
          have hne : j ≠ x := fun h => hj (h ▸ hx)
          simp [hne])]
        rw [Polynomial.notMem_support_iff.mp hj, mul_zero]
    have hH0_ne : H0 ≠ 0 := by
      intro h0; rw [h0, Polynomial.map_zero] at hH0_map
      have hs0 : emb s.1 ≠ 0 := fun h => (nonZeroDivisors.ne_zero s.2) (hemb_inj (by rwa [map_zero]))
      exact mul_ne_zero (Polynomial.C_ne_zero.mpr hs0) hHK_irr.ne_zero hH0_map.symm
    let H : R[X] := H0.primPart
    have hH_prim : H.IsPrimitive := Polynomial.isPrimitive_primPart H0
    have hH_dvd_FK : H.map emb ∣ FK := by
      have h1 : Polynomial.C (emb H0.content) * H.map emb = Polynomial.C (emb s.1) * HK := by
        rw [← Polynomial.map_C, ← Polynomial.map_mul, ← H0.eq_C_content_mul_primPart, hH0_map]
      have hcont_ne : emb H0.content ≠ 0 := fun h =>
        (mt Polynomial.content_eq_zero_iff.mp hH0_ne) (hemb_inj (by rwa [map_zero]))
      have hs_ne : emb s.1 ≠ 0 := fun h => (nonZeroDivisors.ne_zero s.2) (hemb_inj (by rwa [map_zero]))
      rcases hHK_dvd_FK with ⟨q, hq⟩
      refine ⟨Polynomial.C (emb H0.content / emb s.1) * q, ?_⟩
      have hHK_eq : HK = Polynomial.C (emb H0.content / emb s.1) * H.map emb := by
        have h2 := congrArg (fun p : K[X] => Polynomial.C (emb s.1)⁻¹ * p) h1
        simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ hs_ne, map_one, one_mul] at h2
        rw [← h2, div_eq_inv_mul]
      rw [hq, hHK_eq]; ring
    have hH_dvd_F : H ∣ F := (hH_prim.dvd_iff_fraction_map_dvd_fraction_map (K := K)).mpr hH_dvd_FK
    rcases hH_dvd_F with ⟨G, hFG⟩
    have hH_ne : H ≠ 0 := fun h => by rw [h, zero_mul] at hFG; exact hFK_ne (by simp [FK, hFG])
    have hG_ne : G ≠ 0 := fun h => by rw [h, mul_zero] at hFG; exact hFK_ne (by simp [FK, hFG])
    let xDeg : R[X] → ℕ := fun p => p.support.sup (fun j => (p.coeff j).totalDegree)
    have hxDeg_mul : ∀ A B : R[X], A ≠ 0 → B ≠ 0 → xDeg (A * B) = xDeg A + xDeg B := by
      intro A B hA hB
      have hAne : A.support.Nonempty := Polynomial.support_nonempty.mpr hA
      have hBne : B.support.Nonempty := Polynomial.support_nonempty.mpr hB
      let SA := A.support.filter (fun j => (A.coeff j).totalDegree = xDeg A)
      let SB := B.support.filter (fun j => (B.coeff j).totalDegree = xDeg B)
      have hSA_ne : SA.Nonempty := by
        obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_sup A.support hAne (fun j => (A.coeff j).totalDegree)
        exact ⟨j, Finset.mem_filter.mpr ⟨hj, hjeq.symm⟩⟩
      have hSB_ne : SB.Nonempty := by
        obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_sup B.support hBne (fun j => (B.coeff j).totalDegree)
        exact ⟨j, Finset.mem_filter.mpr ⟨hj, hjeq.symm⟩⟩
      let jA := SA.max' hSA_ne
      let jB := SB.max' hSB_ne
      have hjA_mem := Finset.mem_filter.mp (Finset.max'_mem SA hSA_ne)
      have hjB_mem := Finset.mem_filter.mp (Finset.max'_mem SB hSB_ne)
      have hle_all : xDeg (A * B) ≤ xDeg A + xDeg B := by
        rw [Finset.sup_le_iff]; intro j _
        rw [Polynomial.coeff_mul]
        refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
        rw [Finset.sup_le_iff]; intro pq _
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        have h1 : (A.coeff pq.1).totalDegree ≤ xDeg A := by
          by_cases h : pq.1 ∈ A.support
          · exact Finset.le_sup (f := fun r => (A.coeff r).totalDegree) h
          · rw [Polynomial.notMem_support_iff.mp h, MvPolynomial.totalDegree_zero]; exact Nat.zero_le _
        have h2 : (B.coeff pq.2).totalDegree ≤ xDeg B := by
          by_cases h : pq.2 ∈ B.support
          · exact Finset.le_sup (f := fun r => (B.coeff r).totalDegree) h
          · rw [Polynomial.notMem_support_iff.mp h, MvPolynomial.totalDegree_zero]; exact Nat.zero_le _
        omega
      by_cases h0 : xDeg A + xDeg B = 0
      · omega
      · have hstrict' : ∀ pq ∈ Finset.HasAntidiagonal.antidiagonal (jA + jB), pq ≠ (jA, jB) →
            (A.coeff pq.1 * B.coeff pq.2).totalDegree < xDeg A + xDeg B := by
          intro ⟨p, q⟩ hpq hne
          by_cases hpA : p ∈ A.support
          · by_cases hqB : q ∈ B.support
            · have hsum : p + q = jA + jB := Finset.HasAntidiagonal.mem_antidiagonal.mp hpq
              have h1 : (A.coeff p).totalDegree ≤ xDeg A := Finset.le_sup (f := fun r => (A.coeff r).totalDegree) hpA
              have h2 : (B.coeff q).totalDegree ≤ xDeg B := Finset.le_sup (f := fun r => (B.coeff r).totalDegree) hqB
              have hlt_one : (A.coeff p).totalDegree < xDeg A ∨ (B.coeff q).totalDegree < xDeg B := by
                rcases lt_trichotomy p jA with hp | rfl | hp
                · right; by_contra hge
                  have := Finset.le_max' SB q (Finset.mem_filter.mpr ⟨hqB, le_antisymm h2 (not_lt.mp hge)⟩)
                  omega
                · exfalso; exact hne (Prod.ext rfl (by omega))
                · left; by_contra hge
                  have := Finset.le_max' SA p (Finset.mem_filter.mpr ⟨hpA, le_antisymm h1 (not_lt.mp hge)⟩)
                  omega
              dsimp only
              exact (MvPolynomial.totalDegree_mul _ _).trans_lt (by omega)
            · rw [Polynomial.notMem_support_iff.mp hqB, mul_zero, MvPolynomial.totalDegree_zero]; omega
          · rw [Polynomial.notMem_support_iff.mp hpA, zero_mul, MvPolynomial.totalDegree_zero]; omega
        have hlead_td : (A.coeff jA * B.coeff jB).totalDegree = xDeg A + xDeg B := by
          have hAnz : A.coeff jA ≠ 0 := Polynomial.mem_support_iff.mp hjA_mem.1
          have hBnz : B.coeff jB ≠ 0 := Polynomial.mem_support_iff.mp hjB_mem.1
          rw [MvPolynomial.totalDegree_mul_of_isDomain hAnz hBnz, hjA_mem.2, hjB_mem.2]
        have hcoeff_td : ((A * B).coeff (jA + jB)).totalDegree = xDeg A + xDeg B := by
          have hmem_ab : (jA, jB) ∈ Finset.HasAntidiagonal.antidiagonal (jA + jB) :=
            Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
          rw [Polynomial.coeff_mul, ← Finset.add_sum_erase _ _ hmem_ab]
          have hrest_lt : (∑ pq ∈ (Finset.HasAntidiagonal.antidiagonal (jA + jB)).erase (jA, jB),
              A.coeff pq.1 * B.coeff pq.2).totalDegree < xDeg A + xDeg B := by
            refine (MvPolynomial.totalDegree_finsetSum _ _).trans_lt ?_
            rw [Finset.sup_lt_iff (Nat.pos_of_ne_zero h0)]
            intro pq hpq
            exact hstrict' pq (Finset.mem_of_mem_erase hpq) (Finset.ne_of_mem_erase hpq)
          rw [MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt (hlead_td.symm ▸ hrest_lt), hlead_td]
        have hjAB_mem : jA + jB ∈ (A * B).support := by
          rw [Polynomial.mem_support_iff]
          intro hzero; rw [hzero, MvPolynomial.totalDegree_zero] at hcoeff_td; omega
        exact le_antisymm hle_all (hcoeff_td ▸ Finset.le_sup (f := fun r => ((A * B).coeff r).totalDegree) hjAB_mem)
    have hxDeg_F : xDeg F ≤ 1 := by
      rw [Finset.sup_le_iff]; intro j _
      rw [hF_coeff j]
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le 1) ?_)
      refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
      rw [Finset.sup_le_iff]; intro i _
      exact (MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C])
    have hsum_xdeg : xDeg H + xDeg G ≤ 1 := by
      rw [← hxDeg_mul H G hH_ne hG_ne, ← hFG]; exact hxDeg_F
    have hdvd_all_of_xDeg0 : ∀ D : R[X], D ∣ F → xDeg D = 0 →
        ∃ DQ : ℚ[X], D = DQ.map MvPolynomial.C ∧ ∀ i : Fin (k + 1), DQ ∣ (P i).map (Int.castRingHom ℚ) := by
      intro D hDF hxD0
      let DQ : ℚ[X] := D.map (MvPolynomial.eval (fun _ : Fin k => (0 : ℚ)))
      have hD_eq : D = DQ.map MvPolynomial.C := by
        ext j
        simp only [DQ, Polynomial.coeff_map]
        by_cases hj : j ∈ D.support
        · have htd0 : (D.coeff j).totalDegree = 0 :=
            Nat.eq_zero_of_le_zero (hxD0 ▸ Finset.le_sup (f := fun r => (D.coeff r).totalDegree) hj)
          have hconst := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp htd0
          rw [hconst, MvPolynomial.eval_C]
        · rw [Polynomial.notMem_support_iff.mp hj, map_zero, map_zero]
      refine ⟨DQ, hD_eq, fun j => ?_⟩
      rcases hDF with ⟨Q', hQ'⟩
      have hev_zero : DQ ∣ (P (Fin.last k)).map (Int.castRingHom ℚ) := by
        have h := congrArg (Polynomial.map (MvPolynomial.eval (fun _ : Fin k => (0 : ℚ)))) hQ'
        rw [Polynomial.map_mul] at h
        have hF0 : F.map (MvPolynomial.eval (fun _ : Fin k => (0 : ℚ))) = (P (Fin.last k)).map (Int.castRingHom ℚ) := by
          ext r; simp [hF_coeff r]
        rw [hF0] at h; exact ⟨_, h⟩
      refine Fin.lastCases hev_zero (fun i0 => ?_) j
      have h1 := congrArg (Polynomial.map (MvPolynomial.eval (fun i : Fin k => if i = i0 then (1 : ℚ) else 0))) hQ'
      rw [Polynomial.map_mul] at h1
      have hD1 : D.map (MvPolynomial.eval (fun i : Fin k => if i = i0 then (1 : ℚ) else 0)) = DQ := by
        rw [hD_eq, Polynomial.map_map]
        have : (MvPolynomial.eval (fun i : Fin k => if i = i0 then (1 : ℚ) else 0)).comp MvPolynomial.C = RingHom.id ℚ := by
          ext c; simp
        rw [this, Polynomial.map_id]
      have hF1 : F.map (MvPolynomial.eval (fun i : Fin k => if i = i0 then (1 : ℚ) else 0)) =
          (P (Fin.last k)).map (Int.castRingHom ℚ) + (P i0.castSucc).map (Int.castRingHom ℚ) := by
        ext r; simp [hF_coeff r]
      rw [hD1, hF1] at h1
      exact (dvd_add_right hev_zero).mp ⟨_, h1⟩
    rcases Nat.eq_zero_or_pos (xDeg H) with hxH0 | hxH1
    · obtain ⟨HQ, hH_eq, hHQ_dvd⟩ := hdvd_all_of_xDeg0 H ⟨G, hFG⟩ hxH0
      have hHQ_u : IsUnit HQ := hcop HQ hHQ_dvd
      have hH_deg0 : H.natDegree = 0 := by
        rw [hH_eq, Polynomial.natDegree_map_eq_of_injective (MvPolynomial.C_injective (Fin k) ℚ)]
        exact Polynomial.natDegree_eq_zero_of_isUnit hHQ_u
      have hH_map_deg : (H.map emb).natDegree = HK.natDegree := by
        have h1 : Polynomial.C (emb H0.content) * H.map emb = Polynomial.C (emb s.1) * HK := by
          rw [← Polynomial.map_C, ← Polynomial.map_mul, ← H0.eq_C_content_mul_primPart, hH0_map]
        have hcont_ne : emb H0.content ≠ 0 := fun h =>
          (mt Polynomial.content_eq_zero_iff.mp hH0_ne) (hemb_inj (by rwa [map_zero]))
        have hs_ne : emb s.1 ≠ 0 := fun h => (nonZeroDivisors.ne_zero s.2) (hemb_inj (by rwa [map_zero]))
        have hd := congrArg Polynomial.natDegree h1
        rw [Polynomial.natDegree_C_mul hcont_ne, Polynomial.natDegree_C_mul hs_ne] at hd
        exact hd
      rw [Polynomial.natDegree_map_eq_of_injective hemb_inj, hH_deg0] at hH_map_deg
      omega
    · have hxG0 : xDeg G = 0 := by omega
      obtain ⟨GQ, hG_eq, hGQ_dvd⟩ := hdvd_all_of_xDeg0 G ⟨H, by rw [mul_comm]; exact hFG⟩ hxG0
      have hGQ_u : IsUnit GQ := hcop GQ hGQ_dvd
      have hG_deg0 : G.natDegree = 0 := by
        rw [hG_eq, Polynomial.natDegree_map_eq_of_injective (MvPolynomial.C_injective (Fin k) ℚ)]
        exact Polynomial.natDegree_eq_zero_of_isUnit hGQ_u
      have hFK_dvd_deriv : FK ∣ FK.derivative := by
        obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hG_deg0
        have hc0 : emb c ≠ 0 := fun h => hG_ne (by
          have hc0' : c = 0 := hemb_inj (h.trans (map_zero emb).symm)
          rw [← hc, hc0', map_zero])
        have hFK_eq : FK = Polynomial.C (emb c) * H.map emb := by
          have := congrArg (Polynomial.map emb) hFG
          rw [Polynomial.map_mul, ← hc, Polynomial.map_C, mul_comm] at this
          exact this
        have h1 : Polynomial.C (emb H0.content) * H.map emb = Polynomial.C (emb s.1) * HK := by
          rw [← Polynomial.map_C, ← Polynomial.map_mul, ← H0.eq_C_content_mul_primPart, hH0_map]
        have hs_ne : emb s.1 ≠ 0 := fun h => (nonZeroDivisors.ne_zero s.2) (hemb_inj (by rwa [map_zero]))
        have hH_dvd_HK : H.map emb ∣ HK := by
          refine ⟨Polynomial.C (emb H0.content / emb s.1), ?_⟩
          have h2 := congrArg (fun p : K[X] => Polynomial.C (emb s.1)⁻¹ * p) h1
          simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ hs_ne, map_one, one_mul] at h2
          rw [← h2, div_eq_inv_mul, map_mul]; ring
        have hFK_dvd_H : FK ∣ H.map emb := by
          refine ⟨Polynomial.C (emb c)⁻¹, ?_⟩
          rw [hFK_eq, mul_comm, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc0, map_one, one_mul]
        exact (hFK_dvd_H.trans hH_dvd_HK).trans hHK_dvd_FK'
      have hchar0 : CharZero K := inferInstance
      have hFK'_ne : FK.derivative ≠ 0 := by
        intro h0
        have := Polynomial.derivative_eq_zero.mp h0
        omega
      have hle := Polynomial.natDegree_le_of_dvd hFK_dvd_deriv hFK'_ne
      have hlt : FK.derivative.natDegree < FK.natDegree :=
        Polynomial.natDegree_derivative_lt (by omega : FK.natDegree ≠ 0)
      omega
  obtain ⟨b, hb_le, hb_ne⟩ := mvPoly_exists_nonvanishing_grid k (2 * m) res hres_ne hres_degOf
  let Q : ℤ[X] := P (Fin.last k) + ∑ i : Fin k, Polynomial.C (b i : ℤ) * P i.castSucc
  let evB : R →+* ℚ := MvPolynomial.eval (fun i => (b i : ℚ))
  have hF_ev : F.map evB = Q.map (Int.castRingHom ℚ) := by
    ext j
    simp only [Polynomial.coeff_map, hF_coeff j, Q, Polynomial.coeff_add, Polynomial.finsetSum_coeff,
      Polynomial.coeff_C_mul, map_add, map_sum, map_mul, Int.coe_castRingHom, Int.cast_natCast]
    dsimp only [evB]
    rw [MvPolynomial.eval_C]
    congr 1
    refine Finset.sum_congr rfl fun x _ => by rw [MvPolynomial.eval_X, MvPolynomial.eval_C]
  have hQ_res_ne : (Q.map (Int.castRingHom ℚ)).resultant (Q.map (Int.castRingHom ℚ)).derivative m (m - 1) ≠ 0 := by
    have h1 := Polynomial.resultant_map_map (f := F) (g := F.derivative) (m := m) (n := m - 1) evB
    rw [← Polynomial.derivative_map, hF_ev] at h1
    rw [h1]; exact hb_ne
  have hQ_deg_le : Q.natDegree ≤ m := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact Finset.le_sup (f := fun i => (P i).natDegree) (Finset.mem_univ (Fin.last k))
    · refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      exact ⟨Nat.zero_le _, fun i _ => (Polynomial.natDegree_C_mul_le _ _).trans
        (Finset.le_sup (f := fun i => (P i).natDegree) (Finset.mem_univ i.castSucc))⟩
  have hQ_deg : Q.natDegree = m := by
    by_contra hne
    have hlt : (Q.map (Int.castRingHom ℚ)).natDegree < m := by
      rw [Polynomial.natDegree_map_eq_of_injective (Int.castRingHom ℚ).injective_int]; omega
    apply hQ_res_ne
    unfold Polynomial.resultant
    apply Matrix.det_eq_zero_of_row_eq_zero (⟨m + (m - 1) - 1, by omega⟩ : Fin (m + (m - 1)))
    intro j
    unfold Polynomial.sylvester
    simp only [Matrix.of_apply]
    refine Fin.addCases (fun j1 => ?_) (fun j1 => ?_) j
    · simp only [Fin.addCases_left]
      split_ifs with h1
      · have hj1 : m + (m - 1) - 1 - (j1 : ℕ) = m - 1 := by
          have := h1.2; omega
        rw [hj1, Polynomial.coeff_derivative]
        have hm_eq : m - 1 + 1 = m := by omega
        rw [hm_eq, Polynomial.coeff_eq_zero_of_natDegree_lt hlt, zero_mul]
      · rfl
    · simp only [Fin.addCases_right]
      split_ifs with h1
      · have hj1 : m + (m - 1) - 1 - (j1 : ℕ) = m := by
          have := h1.2; omega
        rw [hj1]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt hlt
      · rfl
  have hQ_sf : Squarefree (Q.map (Int.castRingHom ℚ)) := by
    rw [← PerfectField.separable_iff_squarefree]
    have hQ0 : Q ≠ 0 := by intro h; rw [h, natDegree_zero] at hQ_deg; omega
    have hQC_res : (toC Q).resultant (toC Q).derivative m (m - 1) ≠ 0 := by
      have h1 := Polynomial.resultant_map_map (f := Q.map (Int.castRingHom ℚ))
        (g := (Q.map (Int.castRingHom ℚ)).derivative) (m := m) (n := m - 1) (Rat.castHom ℂ)
      rw [← Polynomial.derivative_map, ← AuxCommon.toC_eq_map_rat] at h1
      rw [h1]
      exact (map_ne_zero_iff (Rat.castHom ℂ) (Rat.castHom ℂ).injective).mpr hQ_res_ne
    have hsepC : (toC Q).Separable := by
      have hprod := Polynomial.resultant_eq_prod_eval (toC Q) (toC Q).derivative (m - 1)
        (by rw [Polynomial.natDegree_derivative, AuxCommon.natDegree_toC, hQ_deg]) (IsAlgClosed.splits _)
      rw [AuxCommon.natDegree_toC, hQ_deg] at hprod
      rw [hprod] at hQC_res
      have hprod_ne : ((toC Q).roots.map (fun β => (toC Q).derivative.eval β)).prod ≠ 0 :=
        right_ne_zero_of_mul hQC_res
      have hcopC : IsCoprime (toC Q) (toC Q).derivative := by
        have hgcd_u : IsUnit (EuclideanDomain.gcd (toC Q) (toC Q).derivative) := by
          by_contra hnu
          have hgcd_ne0 : EuclideanDomain.gcd (toC Q) (toC Q).derivative ≠ 0 := fun h =>
            (AuxCommon.toC_ne_zero hQ0) (zero_dvd_iff.mp (h ▸ EuclideanDomain.gcd_dvd_left _ _))
          obtain ⟨r, hrirr, hrdvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hgcd_ne0
          have hr_deg : 0 < r.natDegree := by
            by_contra h0; have h0' : r.natDegree = 0 := by omega
            obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp h0'
            have hc0 : c ≠ 0 := fun h => hrirr.ne_zero (by rw [← hc, h, map_zero])
            exact hrirr.not_isUnit (hc ▸ Polynomial.isUnit_C.mpr hc0.isUnit)
          obtain ⟨α, hα⟩ := IsAlgClosed.exists_root r (Polynomial.natDegree_pos_iff_degree_pos.mp hr_deg).ne'
          have hr_Q : r ∣ toC Q := hrdvd.trans (EuclideanDomain.gcd_dvd_left _ _)
          have hr_Q' : r ∣ (toC Q).derivative := hrdvd.trans (EuclideanDomain.gcd_dvd_right _ _)
          rcases hr_Q with ⟨s1, hs1⟩; rcases hr_Q' with ⟨s2, hs2⟩
          have hαQ : (toC Q).eval α = 0 := by rw [hs1, Polynomial.eval_mul, hα, zero_mul]
          have hαQ' : (toC Q).derivative.eval α = 0 := by rw [hs2, Polynomial.eval_mul, hα, zero_mul]
          apply hprod_ne
          rw [Multiset.prod_eq_zero_iff, Multiset.mem_map]
          exact ⟨α, (Polynomial.mem_roots (AuxCommon.toC_ne_zero hQ0)).mpr hαQ, hαQ'⟩
        rcases hgcd_u with ⟨u, hu⟩
        refine ⟨EuclideanDomain.gcdA (toC Q) (toC Q).derivative * ↑u⁻¹,
          EuclideanDomain.gcdB (toC Q) (toC Q).derivative * ↑u⁻¹, ?_⟩
        have hab := EuclideanDomain.gcd_eq_gcd_ab (toC Q) (toC Q).derivative
        calc EuclideanDomain.gcdA (toC Q) (toC Q).derivative * ↑u⁻¹ * toC Q +
              EuclideanDomain.gcdB (toC Q) (toC Q).derivative * ↑u⁻¹ * (toC Q).derivative
            = (toC Q * EuclideanDomain.gcdA (toC Q) (toC Q).derivative +
                (toC Q).derivative * EuclideanDomain.gcdB (toC Q) (toC Q).derivative) * ↑u⁻¹ := by ring
          _ = EuclideanDomain.gcd (toC Q) (toC Q).derivative * ↑u⁻¹ := by rw [← hab]
          _ = (u : ℂ[X]) * ↑u⁻¹ := by rw [← hu]
          _ = 1 := Units.mul_inv u
      exact hcopC
    rw [AuxCommon.toC_eq_map_rat] at hsepC
    exact (Polynomial.separable_map (Rat.castHom ℂ)).mp hsepC
  exact ⟨b, hb_le, hQ_deg, hQ_sf⟩


private lemma approx_poly_SL_bound {n : ℕ} (hn : 2 ≤ n) (hMba : 1 ≤ bd.M * (b - a))
    (α : Fin n → ℝ) (hα_pos : ∀ i : Fin n, a < α i ∧ α i ≤ b)
    (x : ℝ) (hx : x ∈ Icc a b) (i0 : Fin n) (Icell : Fin n → ℝ)
    (hleft_cell : ∀ i : Fin n, (Fin.cons a α : Fin (n + 1) → ℝ) i.succ < x →
      Real.log (x - (Fin.cons a α : Fin (n + 1) → ℝ) i.succ) ≤ Icell i ∧
      Icell i ≤ Real.log (x - (Fin.cons a α : Fin (n + 1) → ℝ) i.castSucc))
    (hfar_other : ∀ i : Fin n, i ≠ i0 → 1 / (2 * bd.M * n) ≤ |x - α i|)
    (hSL_lt : ∀ i ∈ Finset.univ.filter (fun i : Fin n => i.val + 1 < i0.val),
      (Fin.cons a α : Fin (n + 1) → ℝ) i.succ < x) :
    -(Real.log (max (b - a) 1) + Real.log (2 * bd.M * n)) ≤
      (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val + 1 < i0.val), (Real.log |x - α i| - Icell i)) ∧
      (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val + 1 < i0.val), (Real.log |x - α i| - Icell i)) ≤ 0 := by
  have hM_pos : 0 < bd.M := bd.hM_pos
  have hM_nn : 0 ≤ bd.M := hM_pos.le
  let L : ℝ := max (b - a) 1
  have hba_le_L : b - a ≤ L := le_max_left _ _
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  let e : Fin (n + 1) → ℝ := Fin.cons a α
  have he_succ : ∀ i : Fin n, e i.succ = α i := fun i => Fin.cons_succ (α := fun _ => ℝ) a α i
  let eNat : ℕ → ℝ := fun r => if hr : r < n + 1 then e ⟨r, hr⟩ else b
  have heNat_eq : ∀ (r : ℕ) (hr : r < n + 1), eNat r = e ⟨r, hr⟩ := fun r hr => by unfold eNat; simp [hr]
  let SL : Finset (Fin n) := Finset.univ.filter (fun i => i.val + 1 < i0.val)
  change -(Real.log L + Real.log (2 * bd.M * n)) ≤ (∑ i ∈ SL, (Real.log |x - α i| - Icell i)) ∧
    (∑ i ∈ SL, (Real.log |x - α i| - Icell i)) ≤ 0
  constructor
  · have hstep_le : ∑ i ∈ SL, (Real.log (x - e i.succ) - Real.log (x - e i.castSucc)) ≤
        ∑ i ∈ SL, (Real.log |x - α i| - Icell i) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hlt := hSL_lt i hi
      have habs : |x - α i| = x - e i.succ := by
        simp only [e, Fin.cons_succ] at hlt ⊢; exact abs_of_pos (sub_pos.mpr hlt)
      rw [habs]
      linarith [(hleft_cell i hlt).2]
    let k := i0.val - 1
    have hSL_eq : SL = Finset.univ.filter (fun i : Fin n => i.val < k) := by
      ext i; simp only [SL, Finset.mem_filter, Finset.mem_univ, true_and, k]; omega
    have htele : ∑ i ∈ SL, (Real.log (x - e i.succ) - Real.log (x - e i.castSucc)) =
        if hk : 0 < k then Real.log (x - e ⟨k, by omega⟩) - Real.log (x - a) else 0 := by
      rw [hSL_eq]
      have hsum_range : ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k),
          (Real.log (x - e i.succ) - Real.log (x - e i.castSucc)) =
          ∑ r ∈ Finset.range k, (Real.log (x - eNat (r + 1)) - Real.log (x - eNat r)) := by
        refine Finset.sum_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
        · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
        · intro i _ j _ h; exact Fin.ext h
        · intro r hr; refine ⟨⟨r, by have := Finset.mem_range.mp hr; omega⟩, ?_, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hr⟩
        · intro i _
          rw [heNat_eq (i.val + 1) (by omega), heNat_eq i.val (by omega)]
          rfl
      rw [hsum_range]
      split_ifs with hk
      · rw [Finset.sum_range_sub (fun r => Real.log (x - eNat r)) k,
          heNat_eq k (by omega), heNat_eq 0 (by omega)]
        rfl
      · have hk0 : k = 0 := by omega
        rw [hk0, Finset.range_zero, Finset.sum_empty]
    rw [htele] at hstep_le
    refine le_trans ?_ hstep_le
    split_ifs with hk
    · let jlast : Fin n := ⟨k - 1, by omega⟩
      have hjlast_SL : jlast ∈ SL := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [jlast, k]; omega⟩
      have hjlast_ne : jlast ≠ i0 := by intro h; have := congrArg Fin.val h; dsimp [jlast, k] at this; omega
      have hek : e ⟨k, by omega⟩ = α jlast := by
        have : (⟨k, by omega⟩ : Fin (n + 1)) = jlast.succ := Fin.ext (by dsimp [jlast]; omega)
        rw [this]; exact he_succ _
      have hlt_j : α jlast < x := by simpa [e] using hSL_lt jlast hjlast_SL
      have hlo_ek : 1 / (2 * bd.M * n) ≤ x - e ⟨k, by omega⟩ := by
        rw [hek, ← abs_of_pos (sub_pos.mpr hlt_j)]; exact hfar_other jlast hjlast_ne
      have hxa_le : x - a ≤ L := by linarith [hx.2, hba_le_L]
      have hxa_pos : 0 < x - a := by linarith [hlo_ek, show (0 : ℝ) < 1 / (2 * bd.M * n) by positivity,
        (hα_pos jlast).1, hek]
      have hlog1 : -Real.log (2 * bd.M * n) ≤ Real.log (x - e ⟨k, by omega⟩) := by
        rw [← Real.log_inv, ← one_div]; exact Real.log_le_log (by positivity) hlo_ek
      have hlog2 : Real.log (x - a) ≤ Real.log L := Real.log_le_log hxa_pos hxa_le
      linarith
    · have hML : 1 ≤ bd.M * L := hMba.trans (mul_le_mul_of_nonneg_left hba_le_L hM_nn)
      have hlog_sum : 0 ≤ Real.log L + Real.log (2 * bd.M * n) := by
        rw [← Real.log_mul (by positivity) (by positivity)]
        exact Real.log_nonneg (by nlinarith [hML, hn_ge2])
      linarith
  · refine Finset.sum_nonpos fun i hi => ?_
    have hlt := hSL_lt i hi
    have habs : |x - α i| = x - e i.succ := by
      simp only [e, Fin.cons_succ] at hlt ⊢; exact abs_of_pos (sub_pos.mpr hlt)
    rw [habs]; linarith [(hleft_cell i hlt).1]

private lemma approx_poly_SR_bound {n : ℕ} (hn : 2 ≤ n) (hMba : 1 ≤ bd.M * (b - a))
    (α : Fin n → ℝ) (hα_Icc : ∀ i : Fin n, α i ∈ Icc a b)
    (he_strict : StrictMono (Fin.cons a α : Fin (n + 1) → ℝ))
    (x : ℝ) (hx : x ∈ Icc a b) (i0 : Fin n) (Icell : Fin n → ℝ)
    (hright_cell : ∀ i : Fin n, x < (Fin.cons a α : Fin (n + 1) → ℝ) i.castSucc →
      Real.log ((Fin.cons a α : Fin (n + 1) → ℝ) i.castSucc - x) ≤ Icell i ∧
      Icell i ≤ Real.log ((Fin.cons a α : Fin (n + 1) → ℝ) i.succ - x))
    (hfar_other : ∀ i : Fin n, i ≠ i0 → 1 / (2 * bd.M * n) ≤ |x - α i|)
    (hSR_gt : ∀ i ∈ Finset.univ.filter (fun i : Fin n => i0.val + 1 < i.val),
      x < (Fin.cons a α : Fin (n + 1) → ℝ) i.castSucc) :
    0 ≤ (∑ i ∈ Finset.univ.filter (fun i : Fin n => i0.val + 1 < i.val), (Real.log |x - α i| - Icell i)) ∧
      (∑ i ∈ Finset.univ.filter (fun i : Fin n => i0.val + 1 < i.val), (Real.log |x - α i| - Icell i)) ≤
        Real.log (max (b - a) 1) + Real.log (2 * bd.M * n) := by
  have hM_pos : 0 < bd.M := bd.hM_pos
  have hM_nn : 0 ≤ bd.M := hM_pos.le
  let L : ℝ := max (b - a) 1
  have hba_le_L : b - a ≤ L := le_max_left _ _
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  let e : Fin (n + 1) → ℝ := Fin.cons a α
  have he_succ : ∀ i : Fin n, e i.succ = α i := fun i => Fin.cons_succ (α := fun _ => ℝ) a α i
  let eNat : ℕ → ℝ := fun r => if hr : r < n + 1 then e ⟨r, hr⟩ else b
  have heNat_eq : ∀ (r : ℕ) (hr : r < n + 1), eNat r = e ⟨r, hr⟩ := fun r hr => by unfold eNat; simp [hr]
  have he_last : e (Fin.last n) = α ⟨n - 1, by omega⟩ := by
    have : (Fin.last n : Fin (n + 1)) = (⟨n - 1, by omega⟩ : Fin n).succ := Fin.ext (by simp; omega)
    rw [this, he_succ]
  let SR : Finset (Fin n) := Finset.univ.filter (fun i => i0.val + 1 < i.val)
  change 0 ≤ (∑ i ∈ SR, (Real.log |x - α i| - Icell i)) ∧
    (∑ i ∈ SR, (Real.log |x - α i| - Icell i)) ≤ Real.log L + Real.log (2 * bd.M * n)
  constructor
  · refine Finset.sum_nonneg fun i hi => ?_
    have hgt := hSR_gt i hi
    have he_eq : e i.succ = α i := he_succ i
    have habs : |x - α i| = e i.succ - x := by
      rw [he_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr (he_eq ▸ hgt.trans (he_strict i.castSucc_lt_succ)))]
    rw [habs]; linarith [(hright_cell i hgt).2]
  · have hstep_le : ∑ i ∈ SR, (Real.log |x - α i| - Icell i) ≤
        ∑ i ∈ SR, (Real.log (e i.succ - x) - Real.log (e i.castSucc - x)) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hgt := hSR_gt i hi
      have he_eq : e i.succ = α i := he_succ i
      have habs : |x - α i| = e i.succ - x := by
        rw [he_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr (he_eq ▸ hgt.trans (he_strict i.castSucc_lt_succ)))]
      rw [habs]; linarith [(hright_cell i hgt).1]
    let s0 := i0.val + 2
    have htele : ∑ i ∈ SR, (Real.log (e i.succ - x) - Real.log (e i.castSucc - x)) =
        if hs : s0 < n then Real.log (e (Fin.last n) - x) - Real.log (e ⟨s0, by omega⟩ - x) else 0 := by
      have hSR_eq : SR = Finset.univ.filter (fun i : Fin n => s0 ≤ i.val) := by
        ext i; simp only [SR, Finset.mem_filter, Finset.mem_univ, true_and, s0]; omega
      rw [hSR_eq]
      split_ifs with hs
      · have hsum_Ico : ∑ i ∈ Finset.univ.filter (fun i : Fin n => s0 ≤ i.val),
            (Real.log (e i.succ - x) - Real.log (e i.castSucc - x)) =
            ∑ r ∈ Finset.Ico s0 n, (Real.log (eNat (r + 1) - x) - Real.log (eNat r - x)) := by
          refine Finset.sum_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
          · intro i hi; exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hi).2, i.is_lt⟩
          · intro i _ j _ h; exact Fin.ext h
          · intro r hr; refine ⟨⟨r, (Finset.mem_Ico.mp hr).2⟩, ?_, rfl⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hr).1⟩
          · intro i _
            rw [heNat_eq (i.val + 1) (by omega), heNat_eq i.val (by omega)]
            rfl
        have htele_Ico : ∀ m : ℕ, s0 ≤ m →
            ∑ r ∈ Finset.Ico s0 m, (Real.log (eNat (r + 1) - x) - Real.log (eNat r - x)) =
              Real.log (eNat m - x) - Real.log (eNat s0 - x) := by
          intro m; induction m with
          | zero => intro hm; exact absurd hm (by dsimp [s0]; omega)
          | succ m ihm =>
            intro hm
            rcases eq_or_lt_of_le hm with hEq | hlt
            · rw [← hEq]; simp
            · rw [Finset.sum_Ico_succ_top (by omega), ihm (by omega)]; ring
        rw [hsum_Ico, htele_Ico n hs.le,
          heNat_eq n (by omega), heNat_eq s0 (by omega)]
        rfl
      · have hempty : Finset.univ.filter (fun i : Fin n => s0 ≤ i.val) = ∅ := by
          ext i; simp; omega
        rw [hempty, Finset.sum_empty]
    refine hstep_le.trans ?_
    rw [htele]
    split_ifs with hs
    · let jfirst : Fin n := ⟨s0 - 1, by omega⟩
      have hjfirst_ne : jfirst ≠ i0 := by intro h; have := congrArg Fin.val h; dsimp [jfirst, s0] at this; omega
      have hSR_mem : (⟨s0, hs⟩ : Fin n) ∈ SR := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [s0]; omega⟩
      have hgt_s0 := hSR_gt ⟨s0, hs⟩ hSR_mem
      have hes0 : e ⟨s0, by omega⟩ = α jfirst := by
        have : (⟨s0, by omega⟩ : Fin (n + 1)) = jfirst.succ := Fin.ext (by dsimp [jfirst, s0])
        rw [this]; exact he_succ _
      have hlo_es0 : 1 / (2 * bd.M * n) ≤ e ⟨s0, by omega⟩ - x := by
        have hpos : 0 < e ⟨s0, by omega⟩ - x := sub_pos.mpr hgt_s0
        rw [← abs_of_pos hpos, abs_sub_comm, hes0]
        exact hfar_other jfirst hjfirst_ne
      have hlast_le : e (Fin.last n) - x ≤ L := by
        have hlb : e (Fin.last n) ≤ b := by rw [he_last]; exact (hα_Icc _).2
        linarith [hx.1, hba_le_L]
      have hlast_pos : 0 < e (Fin.last n) - x := by
        have hle_last : e ⟨s0, by omega⟩ ≤ e (Fin.last n) := he_strict.monotone (Fin.le_last _)
        have h_eq : e ⟨s0, by omega⟩ = e (⟨s0, hs⟩ : Fin n).castSucc := rfl
        linarith [hgt_s0, h_eq, hle_last]
      have hlog1 : -Real.log (2 * bd.M * n) ≤ Real.log (e ⟨s0, by omega⟩ - x) := by
        rw [← Real.log_inv, ← one_div]; exact Real.log_le_log (by positivity) hlo_es0
      have hlog2 : Real.log (e (Fin.last n) - x) ≤ Real.log L := Real.log_le_log hlast_pos hlast_le
      linarith
    · have hML : 1 ≤ bd.M * L := hMba.trans (mul_le_mul_of_nonneg_left hba_le_L hM_nn)
      rw [← Real.log_mul (by positivity) (by positivity)]
      exact Real.log_nonneg (by nlinarith [hML, hn_ge2])

private lemma approx_poly_log_combine {M L nR : ℝ} {K0 : ℕ}
    (hM_pos : 0 < M) (hL_ge1 : 1 ≤ L) (hn_pos : 0 < nR) (hn_ge2 : 2 ≤ nR)
    (hlogn_ge : Real.log 2 ≤ Real.log nR)
    (hK0 : 2 * (12 * Real.log L + 2 * (6 + 18 * (M + 1)) * (Real.log (2 * (M + 1)) + 1) + 40) + 20 * (M + 1) + 20 < (K0 : ℝ))
    {sSL sSR sSM1 sSM2 : ℝ}
    (hSL_bd : -(Real.log L + Real.log (2 * M * nR)) ≤ sSL ∧ sSL ≤ 0)
    (hSR_bd : 0 ≤ sSR ∧ sSR ≤ Real.log L + Real.log (2 * M * nR))
    (hSM_log_bd : |sSM1| ≤ 2 * (Real.log L + Real.log (2 * (M + 1) * nR)))
    (hSM_cell_bd : |sSM2| ≤ 3 * (Real.log L + (1 + 6 * (M + 1)) * Real.log (2 * (M + 1) * nR) + 6)) :
    |sSL + sSR + (sSM1 - sSM2)| ≤ ((K0 + 16 : ℕ) : ℝ) * Real.log nR := by
  let B0 : ℝ := 12 * Real.log L + 2 * (6 + 18 * (M + 1)) * (Real.log (2 * (M + 1)) + 1) + 40
  have hlog_2Mn : Real.log (2 * M * nR) ≤ Real.log (2 * (M + 1) * nR) :=
    Real.log_le_log (by positivity) (by nlinarith)
  have hlog_split : Real.log (2 * (M + 1) * nR) = Real.log (2 * (M + 1)) + Real.log nR :=
    Real.log_mul (by positivity) hn_pos.ne'
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
    rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]
    have h2 : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    have he4 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hlogn_gt : (1 / 2 : ℝ) < Real.log nR := lt_of_lt_of_le hlog2_gt hlogn_ge
  have hlogL_nn : 0 ≤ Real.log L := Real.log_nonneg hL_ge1
  have hlog2M1n_nn : 0 ≤ Real.log (2 * (M + 1) * nR) :=
    Real.log_nonneg (show (1 : ℝ) ≤ 2 * (M + 1) * nR by nlinarith)
  have hSL_abs : |sSL| ≤ Real.log L + Real.log (2 * (M + 1) * nR) := by
    rw [abs_le]; constructor <;> linarith only [hSL_bd.1, hSL_bd.2, hlog_2Mn, hlogL_nn, hlog2M1n_nn]
  have hSR_abs : |sSR| ≤ Real.log L + Real.log (2 * (M + 1) * nR) := by
    rw [abs_le]; constructor <;> linarith only [hSR_bd.1, hSR_bd.2, hlog_2Mn, hlogL_nn, hlog2M1n_nn]
  have htri1 := abs_add_le (sSL + sSR) (sSM1 - sSM2)
  have htri2 := abs_add_le sSL sSR
  have htri3 := abs_sub sSM1 sSM2
  have htot_le : |sSL + sSR + (sSM1 - sSM2)| ≤
      7 * Real.log L + (7 + 18 * (M + 1)) * Real.log (2 * (M + 1) * nR) + 18 := by
    linarith only [htri1, htri2, htri3, hSL_abs, hSR_abs, hSM_log_bd, hSM_cell_bd]
  have hlog2M_nn : 0 ≤ Real.log (2 * (M + 1)) := Real.log_nonneg (by linarith)
  have hconst_le : 7 * Real.log L + (7 + 18 * (M + 1)) * Real.log (2 * (M + 1)) + 18 ≤ B0 := by
    have h1 : (7 + 18 * (M + 1)) * Real.log (2 * (M + 1)) ≤
        2 * (6 + 18 * (M + 1)) * (Real.log (2 * (M + 1)) + 1) :=
      mul_le_mul (by linarith) (by linarith) hlog2M_nn (by linarith)
    unfold B0; linarith
  have hB0_nn : 0 ≤ B0 := by
    unfold B0
    have h1 : 0 ≤ 2 * (6 + 18 * (M + 1)) * (Real.log (2 * (M + 1)) + 1) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  have hcoeff_le : 2 * B0 + (7 + 18 * (M + 1)) ≤ ((K0 + 16 : ℕ) : ℝ) := by
    push_cast; linarith [hK0]
  have hB0_log : B0 ≤ 2 * B0 * Real.log nR := by
    have := mul_le_mul_of_nonneg_left hlogn_gt.le hB0_nn
    linarith
  rw [hlog_split] at htot_le
  have hdist : (7 + 18 * (M + 1)) * (Real.log (2 * (M + 1)) + Real.log nR) =
      (7 + 18 * (M + 1)) * Real.log (2 * (M + 1)) + (7 + 18 * (M + 1)) * Real.log nR := by ring
  calc |sSL + sSR + (sSM1 - sSM2)|
      ≤ B0 + (7 + 18 * (M + 1)) * Real.log nR := by linarith only [htot_le, hdist, hconst_le]
    _ ≤ (2 * B0) * Real.log nR + (7 + 18 * (M + 1)) * Real.log nR := by linarith only [hB0_log]
    _ = (2 * B0 + (7 + 18 * (M + 1))) * Real.log nR := by ring
    _ ≤ ((K0 + 16 : ℕ) : ℝ) * Real.log nR :=
        mul_le_mul_of_nonneg_right hcoeff_le (by linarith only [hlogn_gt])

private lemma approx_poly_log_bound {n K0 : ℕ} (hn : 2 ≤ n)
    (hρ_int : Integrable bd.ρ volume)
    (hint_log_vol : ∀ x : ℝ, Integrable (fun y : ℝ => bd.ρ y * Real.log |x - y|) volume)
    (hMba : 1 ≤ bd.M * (b - a))
    (hK0 : 2 * (12 * Real.log (max (b - a) 1) + 2 * (6 + 18 * (bd.M + 1)) * (Real.log (2 * (bd.M + 1)) + 1) + 40) + 20 * (bd.M + 1) + 20 < (K0 : ℝ))
    (α : Fin n → ℝ) (hα_Icc : ∀ i : Fin n, α i ∈ Icc a b)
    (hα_step : ∀ i : Fin n, ∀ h : i.val + 1 < n, 1 / (bd.M * n) ≤ α ⟨i.val + 1, h⟩ - α i)
    (hα_strict : StrictMono α) (hα_pos : ∀ i : Fin n, a < α i ∧ α i ≤ b)
    (he_strict : StrictMono (Fin.cons a α : Fin (n + 1) → ℝ))
    (hcell_mass : ∀ i : Fin n, ∫ t in Icc ((Fin.cons a α : Fin (n + 1) → ℝ) i.castSucc) ((Fin.cons a α : Fin (n + 1) → ℝ) i.succ), bd.ρ t = 1 / (n : ℝ))
    (hcell_log_ge : ∀ (x : ℝ) (i : Fin n), x ∈ Icc a b →
      -(Real.log (2 * (bd.M + 1) * (n : ℝ)) + 6 * (bd.M + 1) * Real.log (2 * (bd.M + 1) * (n : ℝ)) + 6) ≤
        (n : ℝ) * ∫ y in Icc ((Fin.cons a α : Fin (n + 1) → ℝ) i.castSucc) ((Fin.cons a α : Fin (n + 1) → ℝ) i.succ), bd.ρ y * Real.log |x - y|)
    (hcell_log_le : ∀ (x : ℝ) (i : Fin n), x ∈ Icc a b →
      (n : ℝ) * ∫ y in Icc ((Fin.cons a α : Fin (n + 1) → ℝ) i.castSucc) ((Fin.cons a α : Fin (n + 1) → ℝ) i.succ), bd.ρ y * Real.log |x - y| ≤ Real.log (max (b - a) 1))
    (hfull_split : ∀ g : ℝ → ℝ, Integrable (fun y => bd.ρ y * g y) volume →
      ∫ y, g y ∂bd.meas = ∑ i : Fin n, ∫ y in Icc ((Fin.cons a α : Fin (n + 1) → ℝ) i.castSucc) ((Fin.cons a α : Fin (n + 1) → ℝ) i.succ), bd.ρ y * g y) :
    ∀ x ∈ Icc a b, (∀ i : Fin n, x ≠ α i) →
      let ρval := Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun i : Fin n => |x - α i|)
      |(∑ i : Fin n, Real.log |x - α i|) - Real.log ρval + (n : ℝ) * smithPot bd.meas x| ≤
        ((K0 + 16 : ℕ) : ℝ) * Real.log (n : ℝ) := by
  have hM_pos : 0 < bd.M := bd.hM_pos
  have hM_nn : 0 ≤ bd.M := hM_pos.le
  let L : ℝ := max (b - a) 1
  have hL_ge1 : 1 ≤ L := le_max_right _ _
  have hba_le_L : b - a ≤ L := le_max_left _ _
  let B0 : ℝ := 12 * Real.log L + 2 * (6 + 18 * (bd.M + 1)) * (Real.log (2 * (bd.M + 1)) + 1) + 40
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have : NeZero n := ⟨by omega⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlogn_ge : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  let e : Fin (n + 1) → ℝ := Fin.cons a α
  have he_succ : ∀ i : Fin n, e i.succ = α i := fun i => Fin.cons_succ (α := fun _ => ℝ) a α i
  intro x hx hxne
  obtain ⟨i0, _, hi0_eq⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i : Fin n => |x - α i|)
  dsimp only
  rw [hi0_eq]
  have hlog_int_x : Integrable (fun y => bd.ρ y * Real.log |x - y|) volume :=
    hint_log_vol x
  have hpot_eq : (n : ℝ) * smithPot bd.meas x =
      -(∑ i : Fin n, (n : ℝ) * ∫ y in Icc (e i.castSucc) (e i.succ), bd.ρ y * Real.log |x - y|) := by
    unfold smithPot; rw [hfull_split _ hlog_int_x, mul_neg, Finset.mul_sum]
  have hsum_erase : (∑ i : Fin n, Real.log |x - α i|) - Real.log |x - α i0| =
      ∑ i ∈ Finset.univ.erase i0, Real.log |x - α i| := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]; ring
  rw [hsum_erase, hpot_eq, ← sub_eq_add_neg]
  have hleft_cell : ∀ i : Fin n, e i.succ < x →
      Real.log (x - e i.succ) ≤ (n : ℝ) * ∫ y in Icc (e i.castSucc) (e i.succ), bd.ρ y * Real.log |x - y| ∧
      (n : ℝ) * ∫ y in Icc (e i.castSucc) (e i.succ), bd.ρ y * Real.log |x - y| ≤ Real.log (x - e i.castSucc) := by
    intro i hi
    have hlo : ∀ y ∈ Icc (e i.castSucc) (e i.succ), bd.ρ y * Real.log (x - e i.succ) ≤ bd.ρ y * Real.log |x - y| := by
      intro y hy
      have hpos : 0 < x - e i.succ := sub_pos.mpr hi
      have hxy : x - e i.succ ≤ |x - y| := by rw [abs_of_pos (by linarith [hy.2])]; linarith [hy.2]
      exact mul_le_mul_of_nonneg_left (Real.log_le_log hpos hxy) (bd.hρ_nonneg y)
    have hhi : ∀ y ∈ Icc (e i.castSucc) (e i.succ), bd.ρ y * Real.log |x - y| ≤ bd.ρ y * Real.log (x - e i.castSucc) := by
      intro y hy
      have hpos : 0 < |x - y| := abs_pos.mpr (by linarith [hy.2])
      have hxy : |x - y| ≤ x - e i.castSucc := by rw [abs_of_pos (by linarith [hy.2])]; linarith [hy.1]
      exact mul_le_mul_of_nonneg_left (Real.log_le_log hpos hxy) (bd.hρ_nonneg y)
    constructor
    · have h1 := setIntegral_mono_on (hρ_int.integrableOn.mul_const _) hlog_int_x.integrableOn measurableSet_Icc hlo
      rw [integral_mul_const, hcell_mass i] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 hn_pos.le
      rwa [← mul_assoc, mul_one_div_cancel hn_pos.ne', one_mul] at h2
    · have h1 := setIntegral_mono_on hlog_int_x.integrableOn (hρ_int.integrableOn.mul_const _) measurableSet_Icc hhi
      rw [integral_mul_const, hcell_mass i] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 hn_pos.le
      rwa [← mul_assoc, mul_one_div_cancel hn_pos.ne', one_mul] at h2
  have hright_cell : ∀ i : Fin n, x < e i.castSucc →
      Real.log (e i.castSucc - x) ≤ (n : ℝ) * ∫ y in Icc (e i.castSucc) (e i.succ), bd.ρ y * Real.log |x - y| ∧
      (n : ℝ) * ∫ y in Icc (e i.castSucc) (e i.succ), bd.ρ y * Real.log |x - y| ≤ Real.log (e i.succ - x) := by
    intro i hi
    have hlo : ∀ y ∈ Icc (e i.castSucc) (e i.succ), bd.ρ y * Real.log (e i.castSucc - x) ≤ bd.ρ y * Real.log |x - y| := by
      intro y hy
      have hpos : 0 < e i.castSucc - x := sub_pos.mpr hi
      have hxy : e i.castSucc - x ≤ |x - y| := by rw [abs_sub_comm, abs_of_pos (by linarith [hy.1])]; linarith [hy.1]
      exact mul_le_mul_of_nonneg_left (Real.log_le_log hpos hxy) (bd.hρ_nonneg y)
    have hhi : ∀ y ∈ Icc (e i.castSucc) (e i.succ), bd.ρ y * Real.log |x - y| ≤ bd.ρ y * Real.log (e i.succ - x) := by
      intro y hy
      have hpos : 0 < |x - y| := abs_pos.mpr (by linarith [hy.1])
      have hxy : |x - y| ≤ e i.succ - x := by rw [abs_sub_comm, abs_of_pos (by linarith [hy.1])]; linarith [hy.2]
      exact mul_le_mul_of_nonneg_left (Real.log_le_log hpos hxy) (bd.hρ_nonneg y)
    constructor
    · have h1 := setIntegral_mono_on (hρ_int.integrableOn.mul_const _) hlog_int_x.integrableOn measurableSet_Icc hlo
      rw [integral_mul_const, hcell_mass i] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 hn_pos.le
      rwa [← mul_assoc, mul_one_div_cancel hn_pos.ne', one_mul] at h2
    · have h1 := setIntegral_mono_on hlog_int_x.integrableOn (hρ_int.integrableOn.mul_const _) measurableSet_Icc hhi
      rw [integral_mul_const, hcell_mass i] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 hn_pos.le
      rwa [← mul_assoc, mul_one_div_cancel hn_pos.ne', one_mul] at h2
  have hfar_other : ∀ i : Fin n, i ≠ i0 → 1 / (2 * bd.M * n) ≤ |x - α i| := by
    intro i hi
    have hmin_le : |x - α i0| ≤ |x - α i| := by
      rw [← hi0_eq]; exact Finset.inf'_le _ (Finset.mem_univ i)
    have hsep : 1 / (bd.M * n) ≤ |α i - α i0| := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hi) with hlt | hgt
      · rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (hα_strict hlt))]
        have h1 : α ⟨i.val + 1, by omega⟩ ≤ α i0 := hα_strict.monotone (show (⟨i.val + 1, by omega⟩ : Fin n) ≤ i0 by exact hlt)
        linarith [hα_step i (by omega)]
      · rw [abs_of_pos (sub_pos.mpr (hα_strict hgt))]
        have h1 : α ⟨i0.val + 1, by omega⟩ ≤ α i := hα_strict.monotone (show (⟨i0.val + 1, by omega⟩ : Fin n) ≤ i by exact hgt)
        linarith [hα_step i0 (by omega)]
    have htri : |α i - α i0| ≤ |x - α i| + |x - α i0| := by
      have := abs_sub_le (α i) x (α i0); rw [abs_sub_comm (α i) x] at this; linarith
    have : 1 / (bd.M * n) ≤ 2 * |x - α i| := by linarith
    linarith [show 1 / (2 * bd.M * n) = (1 / (bd.M * n)) / 2 by ring]
  let SL : Finset (Fin n) := Finset.univ.filter (fun i => i.val + 1 < i0.val)
  let SR : Finset (Fin n) := Finset.univ.filter (fun i => i0.val + 1 < i.val)
  let SM : Finset (Fin n) := Finset.univ.filter (fun i => ¬ (i.val + 1 < i0.val) ∧ ¬ (i0.val + 1 < i.val))
  have hSM_card : SM.card ≤ 3 := by
    have hsub : SM.image Fin.val ⊆ {i0.val - 1, i0.val, i0.val + 1} := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
      have h := (Finset.mem_filter.mp hi).2
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ Fin.val_injective] at h1
    exact h1.trans ((Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp))))
  have hi0_in_SM : i0 ∈ SM := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩
  have hSL_lt : ∀ i ∈ SL, e i.succ < x := by
    intro i hi
    have hlt : i.val + 1 < i0.val := (Finset.mem_filter.mp hi).2
    simp only [e, Fin.cons_succ]
    by_contra hge; push Not at hge
    have hlt_i0 : α i < α i0 := hα_strict (show i < i0 by exact Nat.lt_of_succ_lt hlt)
    have hmin := (hi0_eq ▸ Finset.inf'_le (f := fun j : Fin n => |x - α j|) (Finset.mem_univ i))
    rw [abs_of_nonpos (sub_nonpos.mpr hge), abs_of_nonpos (sub_nonpos.mpr (hge.trans hlt_i0.le))] at hmin
    linarith
  have hSR_gt : ∀ i ∈ SR, x < e i.castSucc := by
    intro i hi
    have hgt : i0.val + 1 < i.val := (Finset.mem_filter.mp hi).2
    let prev : Fin n := ⟨i.val - 1, by omega⟩
    have hcast : e i.castSucc = α prev := by
      have : i.castSucc = prev.succ := Fin.ext (by dsimp [prev]; omega)
      rw [this]; exact he_succ _
    rw [hcast]
    by_contra hge; push Not at hge
    have hlt_prev : α i0 < α prev := hα_strict (show i0 < prev by change i0.val < prev.val; dsimp [prev]; omega)
    have hmin := (hi0_eq ▸ Finset.inf'_le (f := fun j : Fin n => |x - α j|) (Finset.mem_univ prev))
    rw [abs_of_nonneg (sub_nonneg.mpr hge), abs_of_nonneg (sub_nonneg.mpr (hlt_prev.le.trans hge))] at hmin
    linarith
  let Icell : Fin n → ℝ := fun i => (n : ℝ) * ∫ y in Icc (e i.castSucc) (e i.succ), bd.ρ y * Real.log |x - y|
  have hSL_bd := bd.approx_poly_SL_bound hn hMba α hα_pos x hx i0 Icell hleft_cell hfar_other hSL_lt
  have hSR_bd := bd.approx_poly_SR_bound hn hMba α hα_Icc he_strict x hx i0 Icell hright_cell hfar_other hSR_gt
  have hpart_all : Finset.univ = SL ∪ SR ∪ SM := by
    ext i; simp only [SL, SR, SM, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, true_iff]
    by_cases h1 : i.val + 1 < i0.val
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : i0.val + 1 < i.val
      · exact Or.inl (Or.inr h2)
      · exact Or.inr ⟨h1, h2⟩
  have hdisj_LR : Disjoint SL SR := by
    rw [Finset.disjoint_left]; intro i h1 h2
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hdisj_LR_M : Disjoint (SL ∪ SR) SM := by
    rw [Finset.disjoint_left]; intro i h1 h2
    have hM := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h1 with hL | hR
    · exact hM.1 (Finset.mem_filter.mp hL).2
    · exact hM.2 (Finset.mem_filter.mp hR).2
  have hpart_erase : Finset.univ.erase i0 = SL ∪ SR ∪ SM.erase i0 := by
    ext i
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, SL, SR, SM,
      Finset.mem_filter, true_and]
    constructor
    · intro hne
      by_cases h1 : i.val + 1 < i0.val
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : i0.val + 1 < i.val
        · exact Or.inl (Or.inr h2)
        · exact Or.inr ⟨hne, h1, h2⟩
    · rintro ((h1 | h2) | ⟨hne, _, _⟩) <;> intro heq <;> subst heq <;> omega
  have hdisj_LR_Me : Disjoint (SL ∪ SR) (SM.erase i0) :=
    hdisj_LR_M.mono_right (Finset.erase_subset _ _)
  have hdecomp : (∑ i ∈ Finset.univ.erase i0, Real.log |x - α i|) - ∑ i : Fin n, Icell i =
      (∑ i ∈ SL, (Real.log |x - α i| - Icell i)) +
      (∑ i ∈ SR, (Real.log |x - α i| - Icell i)) +
      ((∑ i ∈ SM.erase i0, Real.log |x - α i|) - ∑ i ∈ SM, Icell i) := by
    conv_lhs => rw [hpart_erase, hpart_all]
    rw [Finset.sum_union hdisj_LR_Me, Finset.sum_union hdisj_LR,
      Finset.sum_union hdisj_LR_M, Finset.sum_union hdisj_LR,
      Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    ring
  rw [hdecomp]
  have hSM_log_bd : |(∑ i ∈ SM.erase i0, Real.log |x - α i|)| ≤
      2 * (Real.log L + Real.log (2 * (bd.M + 1) * n)) := by
    have hcard_e : (SM.erase i0).card ≤ 2 := by
      have := Finset.card_erase_of_mem hi0_in_SM; omega
    have heach : ∀ i ∈ SM.erase i0, abs (Real.log |x - α i|) ≤ Real.log L + Real.log (2 * (bd.M + 1) * n) := by
      intro i hi
      have hne : i ≠ i0 := Finset.ne_of_mem_erase hi
      have hlo := hfar_other i hne
      have hhi : |x - α i| ≤ L := by
        rw [abs_le]; exact ⟨by linarith [hx.1, (hα_Icc i).2, hba_le_L], by linarith [hx.2, (hα_Icc i).1, hba_le_L]⟩
      have hlog_hi : Real.log |x - α i| ≤ Real.log L := Real.log_le_log (abs_pos.mpr (sub_ne_zero.mpr (hxne i))) hhi
      have hlog_lo : -Real.log (2 * (bd.M + 1) * n) ≤ Real.log |x - α i| := by
        rw [← Real.log_inv, ← one_div]
        refine Real.log_le_log (by positivity) ((div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)).trans hlo)
      have hL_nn : 0 ≤ Real.log L := Real.log_nonneg hL_ge1
      have hM_nn : 0 ≤ Real.log (2 * (bd.M + 1) * n) := Real.log_nonneg (by nlinarith [bd.hM_pos])
      rw [abs_le]; exact ⟨by linarith, by linarith⟩
    calc abs (∑ i ∈ SM.erase i0, Real.log |x - α i|)
        ≤ ∑ i ∈ SM.erase i0, abs (Real.log |x - α i|) := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ SM.erase i0, (Real.log L + Real.log (2 * (bd.M + 1) * n)) := Finset.sum_le_sum heach
      _ = ((SM.erase i0).card : ℝ) * (Real.log L + Real.log (2 * (bd.M + 1) * n)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * (Real.log L + Real.log (2 * (bd.M + 1) * n)) := by
          have hnn : 0 ≤ Real.log L + Real.log (2 * (bd.M + 1) * n) :=
            add_nonneg (Real.log_nonneg hL_ge1) (Real.log_nonneg (by nlinarith [hM_pos, hn_ge2]))
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_e) hnn
  have hSM_cell_bd : |∑ i ∈ SM, Icell i| ≤
      3 * (Real.log L + (1 + 6 * (bd.M + 1)) * Real.log (2 * (bd.M + 1) * n) + 6) := by
    have heach : ∀ i ∈ SM, |Icell i| ≤ Real.log L + (1 + 6 * (bd.M + 1)) * Real.log (2 * (bd.M + 1) * n) + 6 := by
      intro i _
      have hhi : Icell i ≤ Real.log L := hcell_log_le x i hx
      have hlo : -(Real.log (2 * (bd.M + 1) * (n : ℝ)) + 6 * (bd.M + 1) * Real.log (2 * (bd.M + 1) * (n : ℝ)) + 6) ≤ Icell i :=
        hcell_log_ge x i hx
      have hL_nn : 0 ≤ Real.log L := Real.log_nonneg hL_ge1
      have hM_nn : 0 ≤ Real.log (2 * (bd.M + 1) * n) := Real.log_nonneg (by nlinarith [hM_pos, hn_ge2])
      have hprod_nn : 0 ≤ (1 + 6 * (bd.M + 1)) * Real.log (2 * (bd.M + 1) * n) :=
        mul_nonneg (by linarith) hM_nn
      have hring : Real.log (2 * (bd.M + 1) * (n : ℝ)) + 6 * (bd.M + 1) * Real.log (2 * (bd.M + 1) * (n : ℝ)) =
          (1 + 6 * (bd.M + 1)) * Real.log (2 * (bd.M + 1) * (n : ℝ)) := by ring
      rw [abs_le]; exact ⟨by linarith, by linarith⟩
    calc |∑ i ∈ SM, Icell i|
        ≤ ∑ i ∈ SM, |Icell i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ SM, (Real.log L + (1 + 6 * (bd.M + 1)) * Real.log (2 * (bd.M + 1) * n) + 6) :=
          Finset.sum_le_sum heach
      _ = (SM.card : ℝ) * (Real.log L + (1 + 6 * (bd.M + 1)) * Real.log (2 * (bd.M + 1) * n) + 6) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 3 * (Real.log L + (1 + 6 * (bd.M + 1)) * Real.log (2 * (bd.M + 1) * n) + 6) := by
          have hnn : 0 ≤ Real.log L + (1 + 6 * (bd.M + 1)) * Real.log (2 * (bd.M + 1) * n) + 6 := by
            have h1 := Real.log_nonneg hL_ge1
            have h2 := Real.log_nonneg (show (1 : ℝ) ≤ 2 * (bd.M + 1) * n by nlinarith [hM_pos, hn_ge2])
            have h3 : 0 ≤ (1 + 6 * (bd.M + 1)) * Real.log (2 * (bd.M + 1) * n) := mul_nonneg (by linarith) h2
            linarith
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hSM_card) hnn
  exact approx_poly_log_combine hM_pos hL_ge1 hn_pos hn_ge2 hlogn_ge hK0 hSL_bd hSR_bd hSM_log_bd hSM_cell_bd

private lemma approx_poly_disc_bound {n K0 : ℕ} (hn : 2 ≤ n)
    (hρ_int : Integrable bd.ρ volume)
    (hint_log_vol : ∀ x : ℝ, Integrable (fun y : ℝ => bd.ρ y * Real.log |x - y|) volume)
    (hK0 : 2 * (12 * Real.log (max (b - a) 1) + 2 * (6 + 18 * (bd.M + 1)) * (Real.log (2 * (bd.M + 1)) + 1) + 40) + 20 * (bd.M + 1) + 20 < (K0 : ℝ))
    (α : Fin n → ℝ) (hα_strict : StrictMono α)
    (hlog_bound : ∀ x ∈ Icc a b, (∀ i : Fin n, x ≠ α i) →
      let ρval := Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun i : Fin n => |x - α i|)
      |(∑ i : Fin n, Real.log |x - α i|) - Real.log ρval + (n : ℝ) * smithPot bd.meas x| ≤
        ((K0 + 16 : ℕ) : ℝ) * Real.log (n : ℝ))
    (hdisc_pt : ∀ k : Fin n,
      -(((K0 + 16 : ℕ) : ℝ) * Real.log (n : ℝ)) ≤
        (∑ i ∈ Finset.univ.erase k, Real.log |α k - α i|) + (n : ℝ) * smithPot bd.meas (α k)) :
    ((n : ℝ) ^ (3 * (K0 + 16) * n))⁻¹ * Real.exp (-(n : ℝ) ^ 2 * smithEnergy bd.meas) ≤
      ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, |α i - α j| := by
  have := bd.isProbabilityMeasure
  have hM_pos : 0 < bd.M := bd.hM_pos
  let L : ℝ := max (b - a) 1
  have hL_ge1 : 1 ≤ L := le_max_right _ _
  let B0 : ℝ := 12 * Real.log L + 2 * (6 + 18 * (bd.M + 1)) * (Real.log (2 * (bd.M + 1)) + 1) + 40
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have : NeZero n := ⟨by omega⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlogn_ge : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hprod_pos : 0 < ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, |α i - α j| :=
    Finset.prod_pos fun i _ => Finset.prod_pos fun j hj =>
      abs_pos.mpr (sub_ne_zero.mpr (fun h => Finset.ne_of_mem_erase hj (hα_strict.injective h.symm)))
  have hlog_disc : Real.log (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, |α i - α j|) =
      ∑ k : Fin n, ∑ i ∈ Finset.univ.erase k, Real.log |α k - α i| := by
    rw [Real.log_prod fun k _ => (Finset.prod_pos fun i hi =>
      abs_pos.mpr (sub_ne_zero.mpr (fun h => Finset.ne_of_mem_erase hi (hα_strict.injective h.symm)))).ne']
    refine Finset.sum_congr rfl fun k _ =>
      Real.log_prod fun i hi => (abs_pos.mpr (sub_ne_zero.mpr (fun h => Finset.ne_of_mem_erase hi (hα_strict.injective h.symm)))).ne'
  have hsum_disc : -((n : ℝ) * (((K0 + 16 : ℕ) : ℝ) * Real.log (n : ℝ))) ≤
      (∑ k : Fin n, ∑ i ∈ Finset.univ.erase k, Real.log |α k - α i|) +
        (n : ℝ) * ∑ k : Fin n, smithPot bd.meas (α k) := by
    have h := Finset.sum_le_sum (s := Finset.univ) fun k _ => hdisc_pt k
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum] at h
    linarith
  have hint_k : ∀ k : Fin n, Integrable (fun x : ℝ => Real.log |x - α k|) bd.meas := by
    intro k
    have h := (boundedDensity_logPot_props bd.hab.le bd.hM_pos.le bd.hρ_meas bd.hρ_nonneg bd.hρ_le bd.hρ_supp).2.1 (α k : ℂ)
    refine h.congr (ae_of_all _ fun x => ?_)
    dsimp only
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  have hswap : ∑ k : Fin n, smithPot bd.meas (α k) =
      -(∫ x, (∑ k : Fin n, Real.log |x - α k|) ∂bd.meas) := by
    unfold smithPot
    rw [Finset.sum_neg_distrib, integral_finsetSum _ (fun k _ => hint_k k)]
    congr 1; refine Finset.sum_congr rfl fun k _ => ?_
    congr 1; ext y; rw [abs_sub_comm]
  let ρfn : ℝ → ℝ := fun x => Finset.univ.inf' Finset.univ_nonempty (fun k : Fin n => |x - α k|)
  let δρ : ℝ := 1 / (2 * (bd.M + 1) * (n : ℝ))
  have hδρ_pos : 0 < δρ := by positivity
  have hδρ_le1 : δρ ≤ 1 := by unfold δρ; rw [div_le_one (by positivity)]; nlinarith [bd.hM_pos]
  have hρ_int_lb : -(2 * Real.log (2 * (bd.M + 1) * n) + 2) ≤ ∫ x, Real.log (ρfn x) ∂bd.meas := by
    have hdom_each : ∀ k : Fin n, Integrable (Set.indicator (Ioo (α k - δρ) (α k + δρ))
        (fun x => bd.M * abs (Real.log |x - α k|))) volume := by
      intro k
      rw [integrable_indicator_iff measurableSet_Ioo]
      have hfull : IntervalIntegrable (fun t : ℝ => abs (Real.log |t|)) volume (-δρ) δρ :=
        (intervalIntegral.intervalIntegrable_log' (a := -δρ) (b := δρ)).norm.congr_ae
          (ae_of_all _ fun t => by simp [Real.norm_eq_abs, Real.log_abs])
      have hsh := hfull.comp_sub_right (α k)
      have hsh' : IntervalIntegrable (fun x : ℝ => abs (Real.log |x - α k|)) volume (α k - δρ) (α k + δρ) := by
        simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hsh
      exact (((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp hsh').mono_set Ioo_subset_Ioc_self).const_mul bd.M
    have hρ_integrable : Integrable (fun x => bd.ρ x * Real.log (ρfn x)) volume := by
      have hmeas_ρfn : Measurable ρfn := by
        unfold ρfn
        have hcont : Continuous ρfn := by
          classical
          have haux : ∀ (s : Finset (Fin n)) (hs : s.Nonempty),
              Continuous (fun x : ℝ => s.inf' hs (fun k => |x - α k|)) := by
            intro s
            induction s using Finset.induction_on with
            | empty => intro hs; exact (Finset.not_nonempty_empty hs).elim
            | insert a s ha ih =>
              intro _
              by_cases hs : s.Nonempty
              · simp only [Finset.inf'_insert hs]
                exact ((continuous_id.sub continuous_const).abs).min (ih hs)
              · have hsemp : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
                subst hsemp
                simpa using (continuous_id.sub continuous_const).abs
          exact haux Finset.univ Finset.univ_nonempty
        exact hcont.measurable
      have hdom_all : Integrable (fun x => bd.ρ x * Real.log L +
          ∑ k : Fin n, bd.ρ x * abs (Real.log |x - α k|)) volume := by
        refine (hρ_int.mul_const (Real.log L)).add (integrable_finsetSum _ fun k _ => ?_)
        refine (hint_log_vol (α k)).norm.congr (ae_of_all _ fun x => ?_)
        dsimp only
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (bd.hρ_nonneg x), abs_sub_comm]
      refine hdom_all.mono' (bd.hρ_meas.mul (Real.measurable_log.comp hmeas_ρfn)).aestronglyMeasurable (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (bd.hρ_nonneg x)]
      by_cases hx : x ∈ Icc a b
      · obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j : Fin n => |x - α j|)
        change bd.ρ x * |Real.log (ρfn x)| ≤ _
        have hρ_eq : ρfn x = |x - α k| := hk
        rw [hρ_eq]
        have h1 : bd.ρ x * abs (Real.log |x - α k|) ≤ ∑ j : Fin n, bd.ρ x * abs (Real.log |x - α j|) :=
          Finset.single_le_sum (f := fun j : Fin n => bd.ρ x * abs (Real.log |x - α j|))
            (fun j _ => mul_nonneg (bd.hρ_nonneg x) (abs_nonneg _)) (Finset.mem_univ k)
        have h2 : 0 ≤ bd.ρ x * Real.log L := mul_nonneg (bd.hρ_nonneg x) (Real.log_nonneg hL_ge1)
        linarith
      · simp only [bd.hρ_supp x hx, zero_mul, Finset.sum_const_zero, add_zero, le_rfl]
    rw [bd.integral_eq]
    let low : ℝ → ℝ := fun x => bd.ρ x * Real.log δρ -
      ∑ k : Fin n, Set.indicator (Ioo (α k - δρ) (α k + δρ)) (fun x => bd.M * abs (Real.log |x - α k|)) x
    have hlow_int : Integrable low volume :=
      (hρ_int.mul_const _).sub (integrable_finsetSum _ fun k _ => hdom_each k)
    have hpt : ∀ x : ℝ, low x ≤ bd.ρ x * Real.log (ρfn x) := by
      intro x
      obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j : Fin n => |x - α j|)
      have hρ_eq : ρfn x = |x - α k| := hk
      rw [hρ_eq]
      unfold low
      by_cases hlt : |x - α k| < δρ
      · have hmem : x ∈ Ioo (α k - δρ) (α k + δρ) := by rw [abs_lt] at hlt; exact ⟨by linarith, by linarith⟩
        have hterm : bd.M * abs (Real.log |x - α k|) ≤
            ∑ j : Fin n, Set.indicator (Ioo (α j - δρ) (α j + δρ)) (fun y => bd.M * abs (Real.log |y - α j|)) x := by
          have hle := Finset.single_le_sum
            (f := fun j : Fin n => Set.indicator (Ioo (α j - δρ) (α j + δρ)) (fun y => bd.M * abs (Real.log |y - α j|)) x)
            (fun j _ => Set.indicator_nonneg (fun _ _ => by positivity) x) (Finset.mem_univ k)
          rwa [Set.indicator_of_mem hmem] at hle
        have hlogδ : Real.log δρ ≤ 0 := Real.log_nonpos hδρ_pos.le hδρ_le1
        have h1 : bd.ρ x * Real.log δρ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (bd.hρ_nonneg x) hlogδ
        have h2 : -(bd.M * abs (Real.log |x - α k|)) ≤ bd.ρ x * Real.log |x - α k| := by
          have ha := mul_le_mul_of_nonneg_left (neg_abs_le (Real.log |x - α k|)) (bd.hρ_nonneg x)
          have hb := mul_le_mul_of_nonneg_right (bd.hρ_le x) (abs_nonneg (Real.log |x - α k|))
          linarith
        linarith
      · push Not at hlt
        have hsum_nn : 0 ≤ ∑ j : Fin n, Set.indicator (Ioo (α j - δρ) (α j + δρ)) (fun y => bd.M * abs (Real.log |y - α j|)) x :=
          Finset.sum_nonneg fun j _ => Set.indicator_nonneg (fun _ _ => by positivity) x
        have h1 : bd.ρ x * Real.log δρ ≤ bd.ρ x * Real.log |x - α k| :=
          mul_le_mul_of_nonneg_left (Real.log_le_log hδρ_pos hlt) (bd.hρ_nonneg x)
        linarith
    have hint_le := integral_mono hlow_int hρ_integrable hpt
    rw [integral_sub (hρ_int.mul_const _) (integrable_finsetSum _ fun k _ => hdom_each k),
      integral_mul_const, bd.hmass, one_mul,
      integral_finsetSum _ (fun k _ => hdom_each k)] at hint_le
    have hsum_tail : ∑ k : Fin n, ∫ x, Set.indicator (Ioo (α k - δρ) (α k + δρ))
        (fun x => bd.M * abs (Real.log |x - α k|)) x =
        (n : ℝ) * (bd.M * (2 * δρ * (1 - Real.log δρ))) := by
      have heach : ∀ k : Fin n, ∫ x, Set.indicator (Ioo (α k - δρ) (α k + δρ))
          (fun x => bd.M * abs (Real.log |x - α k|)) x = bd.M * (2 * δρ * (1 - Real.log δρ)) := fun k => by
        rw [integral_indicator measurableSet_Ioo, integral_const_mul, setIntegral_abs_log_Ioo (α k) δρ hδρ_pos hδρ_le1]
      simp_rw [heach, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum_tail] at hint_le
    have hlogδ_eq : -Real.log δρ = Real.log (2 * (bd.M + 1) * (n : ℝ)) := by
      unfold δρ; rw [one_div, Real.log_inv, neg_neg]
    have hnd : (n : ℝ) * (bd.M * (2 * δρ * (1 - Real.log δρ))) ≤ 1 + Real.log (2 * (bd.M + 1) * (n : ℝ)) := by
      have h2nd : (n : ℝ) * bd.M * (2 * δρ) ≤ 1 := by
        unfold δρ
        have hpos : (0 : ℝ) < 2 * (bd.M + 1) * (n : ℝ) := by positivity
        rw [show (n : ℝ) * bd.M * (2 * (1 / (2 * (bd.M + 1) * (n : ℝ)))) = bd.M / (bd.M + 1) by field_simp]
        rw [div_le_one (by linarith)]; linarith
      have h1mlog : 0 ≤ 1 - Real.log δρ := by
        rw [← neg_neg (Real.log δρ), hlogδ_eq]
        linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 * (bd.M + 1) * (n : ℝ) by nlinarith [hM_pos, hn_ge2])]
      have hprod : (n : ℝ) * (bd.M * (2 * δρ * (1 - Real.log δρ))) = ((n : ℝ) * bd.M * (2 * δρ)) * (1 - Real.log δρ) := by ring
      rw [hprod]
      have := mul_le_mul_of_nonneg_right h2nd h1mlog
      linarith [hlogδ_eq]
    have hlog_nn : 0 ≤ Real.log (2 * (bd.M + 1) * n) := Real.log_nonneg (by nlinarith [hM_pos, hn_ge2])
    linarith [hlogδ_eq]
  have hpot_int_bd :
      -((n : ℝ) * smithEnergy bd.meas) - ((K0 + 16 : ℕ) : ℝ) * Real.log (n : ℝ) + ∫ x, Real.log (ρfn x) ∂bd.meas ≤
        ∫ x, (∑ k : Fin n, Real.log |x - α k|) ∂bd.meas := by
    have hnoatom : ∀ c : ℝ, bd.meas {c} = 0 :=
      (boundedDensity_logPot_props bd.hab.le bd.hM_pos.le bd.hρ_meas bd.hρ_nonneg bd.hρ_le bd.hρ_supp).1
    have hroots_null : bd.meas ((Finset.univ.image α : Finset ℝ) : Set ℝ) = 0 := by
      have hbi : ((Finset.univ.image α : Finset ℝ) : Set ℝ) = ⋃ c ∈ Finset.univ.image α, ({c} : Set ℝ) := by
        ext y; simp
      rw [hbi]
      exact (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun c _ => hnoatom c
    have hU_int : Integrable (smithPot bd.meas) bd.meas := by
      obtain ⟨MU, hMU⟩ := isCompact_Icc.exists_bound_of_continuousOn bd.smithPot_continuous.continuousOn
      refine Integrable.of_bound bd.smithPot_continuous.aestronglyMeasurable MU ?_
      filter_upwards [mem_ae_iff.mpr bd.supp_compl] with x hx
      exact hMU x hx
    have hρ_int_μ : Integrable (fun x => Real.log (ρfn x)) bd.meas := by
      change Integrable _ (Measure.withDensity volume (fun y => ENNReal.ofReal (bd.ρ y)))
      rw [integrable_withDensity_iff_integrable_smul₀' bd.hρ_meas.ennreal_ofReal.aemeasurable
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      have hmeas_ρfn : Measurable ρfn := by
        have hcont : Continuous ρfn := by
          have haux : ∀ (s : Finset (Fin n)) (hs : s.Nonempty),
              Continuous (fun x : ℝ => s.inf' hs (fun k => |x - α k|)) := by
            intro s; induction s using Finset.induction_on with
            | empty => intro hs; exact (Finset.not_nonempty_empty hs).elim
            | insert a s ha ih =>
              intro _; by_cases hs : s.Nonempty
              · simp only [Finset.inf'_insert hs]; exact ((continuous_id.sub continuous_const).abs).min (ih hs)
              · have hsemp : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
                subst hsemp
                simpa using (continuous_id.sub continuous_const).abs
          exact haux Finset.univ Finset.univ_nonempty
        exact hcont.measurable
      have hdom_all : Integrable (fun x => bd.ρ x * Real.log L + ∑ k : Fin n, bd.ρ x * abs (Real.log |x - α k|)) volume := by
        refine (hρ_int.mul_const (Real.log L)).add (integrable_finsetSum _ fun k _ => ?_)
        refine (hint_log_vol (α k)).norm.congr (ae_of_all _ fun x => ?_)
        dsimp only
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (bd.hρ_nonneg x), abs_sub_comm]
      refine hdom_all.mono' ?_ (ae_of_all _ fun x => ?_)
      · exact ((bd.hρ_meas.ennreal_ofReal.ennreal_toReal).smul (Real.measurable_log.comp hmeas_ρfn)).aestronglyMeasurable
      · rw [smul_eq_mul, ENNReal.toReal_ofReal (bd.hρ_nonneg x), Real.norm_eq_abs, abs_mul, abs_of_nonneg (bd.hρ_nonneg x)]
        by_cases hx : x ∈ Icc a b
        · obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j : Fin n => |x - α j|)
          have hρ_eq : ρfn x = |x - α k| := hk
          rw [hρ_eq]
          have h1 := Finset.single_le_sum (f := fun j : Fin n => bd.ρ x * abs (Real.log |x - α j|))
            (fun j _ => mul_nonneg (bd.hρ_nonneg x) (abs_nonneg _)) (Finset.mem_univ k)
          linarith [mul_nonneg (bd.hρ_nonneg x) (Real.log_nonneg hL_ge1)]
        · simp only [bd.hρ_supp x hx, zero_mul, Finset.sum_const_zero, add_zero, le_rfl]
    have hae : ∀ᵐ x ∂bd.meas,
        -((n : ℝ) * smithPot bd.meas x) - ((K0 + 16 : ℕ) : ℝ) * Real.log (n : ℝ) + Real.log (ρfn x) ≤
          ∑ k : Fin n, Real.log |x - α k| := by
      filter_upwards [mem_ae_iff.mpr bd.supp_compl, compl_mem_ae_iff.mpr hroots_null] with x hx hne
      have hxne : ∀ i : Fin n, x ≠ α i := fun i hi => hne (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi.symm⟩))
      have hbd := (abs_le.mp (hlog_bound x hx hxne)).1
      linarith
    have hU_neg_int : Integrable (fun x => -((n : ℝ) * smithPot bd.meas x)) bd.meas :=
      (hU_int.const_mul (n : ℝ)).neg
    have hU_sub_int : Integrable (fun x => -((n : ℝ) * smithPot bd.meas x) - ((K0 + 16 : ℕ) : ℝ) * Real.log (n : ℝ)) bd.meas :=
      hU_neg_int.sub (integrable_const _)
    have hleft_int : Integrable (fun x => -((n : ℝ) * smithPot bd.meas x) - ((K0 + 16 : ℕ) : ℝ) * Real.log (n : ℝ) + Real.log (ρfn x)) bd.meas :=
      hU_sub_int.add hρ_int_μ
    have hmono := integral_mono_ae hleft_int (integrable_finsetSum _ fun k _ => hint_k k) hae
    rw [integral_add hU_sub_int hρ_int_μ, integral_sub hU_neg_int (integrable_const _),
      integral_neg, integral_const_mul, integral_const, Measure.real_def, measure_univ,
      ENNReal.toReal_one, one_smul] at hmono
    exact hmono
  rw [← Real.log_le_log_iff (by positivity) hprod_pos,
    Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_inv, Real.log_exp,
    Real.log_pow, hlog_disc]
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
    rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]
    have h2 : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2 : ℝ)]
  have hlogn_gt : (1 / 2 : ℝ) < Real.log (n : ℝ) := lt_of_lt_of_le hlog2_gt hlogn_ge
  have hρ_extra : 2 * Real.log (2 * (bd.M + 1) * n) + 2 ≤ ((K0 + 16 : ℕ) : ℝ) * Real.log (n : ℝ) := by
    have hlog_split : Real.log (2 * (bd.M + 1) * n) = Real.log (2 * (bd.M + 1)) + Real.log (n : ℝ) :=
      Real.log_mul (by positivity) hn_pos.ne'
    have hLnn : 0 ≤ Real.log L := Real.log_nonneg hL_ge1
    have hMnn : 0 ≤ Real.log (2 * (bd.M + 1)) := Real.log_nonneg (by linarith)
    have hprod_ge : 2 * Real.log (2 * (bd.M + 1)) ≤
        2 * (6 + 18 * (bd.M + 1)) * (Real.log (2 * (bd.M + 1)) + 1) :=
      mul_le_mul (by linarith) (by linarith) hMnn (by linarith)
    have hB0_ge : 2 * Real.log (2 * (bd.M + 1)) + 2 ≤ B0 := by unfold B0; linarith
    have hK_ge : 2 * B0 + 2 ≤ ((K0 + 16 : ℕ) : ℝ) := by push_cast; linarith [hK0]
    have hB0_nn : 0 ≤ B0 := by
      unfold B0
      have := mul_nonneg (show 0 ≤ 2 * (6 + 18 * (bd.M + 1)) by linarith) (by linarith : 0 ≤ Real.log (2 * (bd.M + 1)) + 1)
      linarith
    have hB0_log : B0 ≤ 2 * B0 * Real.log (n : ℝ) := by
      have := mul_le_mul_of_nonneg_left hlogn_gt.le hB0_nn
      linarith
    have hK_mul : (2 * B0 + 2) * Real.log (n : ℝ) ≤ ((K0 + 16 : ℕ) : ℝ) * Real.log (n : ℝ) :=
      mul_le_mul_of_nonneg_right hK_ge (by linarith)
    rw [hlog_split]
    linarith
  have h1 : (n : ℝ) * ∑ k : Fin n, smithPot bd.meas (α k) ≤
      (n : ℝ) ^ 2 * smithEnergy bd.meas +
        (n : ℝ) * (((K0 + 16 : ℕ) : ℝ) * Real.log (n : ℝ)) -
        (n : ℝ) * ∫ x, Real.log (ρfn x) ∂bd.meas := by
    rw [hswap]
    have hmul := mul_le_mul_of_nonneg_left hpot_int_bd hn_pos.le
    have hring : (n : ℝ) * (-((n : ℝ) * smithEnergy bd.meas) - ((K0 + 16 : ℕ) : ℝ) * Real.log (n : ℝ) +
        ∫ x, Real.log (ρfn x) ∂bd.meas) =
        -((n : ℝ) ^ 2 * smithEnergy bd.meas) - (n : ℝ) * (((K0 + 16 : ℕ) : ℝ) * Real.log (n : ℝ)) +
        (n : ℝ) * ∫ x, Real.log (ρfn x) ∂bd.meas := by ring
    linarith
  have h2 : -((n : ℝ) * ∫ x, Real.log (ρfn x) ∂bd.meas) ≤
      (n : ℝ) * (((K0 + 16 : ℕ) : ℝ) * Real.log (n : ℝ)) := by
    have := mul_le_mul_of_nonneg_left (by linarith [hρ_int_lb, hρ_extra] : -(∫ x, Real.log (ρfn x) ∂bd.meas) ≤ ((K0 + 16 : ℕ) : ℝ) * Real.log (n : ℝ)) hn_pos.le
    linarith
  have hcast : ((3 * (K0 + 16) * n : ℕ) : ℝ) * Real.log (n : ℝ) =
      3 * ((n : ℝ) * (((K0 + 16 : ℕ) : ℝ) * Real.log (n : ℝ))) := by push_cast; ring
  rw [hcast]
  linarith

theorem approx_poly_bounds :
    ∃ C : ℕ, ∀ n : ℕ, (hn : 2 ≤ n) →
      ∃ α : Fin n → ℝ,
        (∀ i : Fin n, a < α i ∧ α i ≤ b) ∧
        (∀ i : Fin n, ∀ h : i.val + 1 < n, 1 / (bd.M * n) ≤ α ⟨i.val + 1, h⟩ - α i) ∧
        (1 / (bd.M * n) ≤ α ⟨0, by omega⟩ - a) ∧
        (∀ i : Fin n, bd.meas (Icc a (α i)) = ENNReal.ofReal (((i.val : ℝ) + 1) / (n : ℝ))) ∧
        (∀ x ∈ Icc a b,
          let Pval := ∏ i : Fin n, |x - α i|
          let ρval := Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun i : Fin n => |x - α i|)
          ((n : ℝ) ^ C)⁻¹ * ρval ≤ (smithWeight bd.meas x) ^ n * Pval ∧
          (smithWeight bd.meas x) ^ n * Pval ≤ (n : ℝ) ^ C * ρval) ∧
        (((n : ℝ) ^ (C * n))⁻¹ * Real.exp (-(n : ℝ) ^ 2 * smithEnergy bd.meas) ≤
          ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, |α i - α j|) := by
  have := bd.isProbabilityMeasure
  have hM_pos : 0 < bd.M := bd.hM_pos
  have hM_nn : 0 ≤ bd.M := hM_pos.le
  let L : ℝ := max (b - a) 1
  have hL_ge1 : 1 ≤ L := le_max_right _ _
  have hba_le_L : b - a ≤ L := le_max_left _ _
  let F : ℝ → ℝ := fun x => ∫ t in Icc a x, bd.ρ t
  have hρ_int : Integrable bd.ρ volume := by
    have hdom : Integrable (Set.indicator (Icc a b) (fun _ : ℝ => bd.M)) volume :=
      (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (hs := measure_Icc_lt_top.ne) (hC := by simp))
    refine hdom.mono' bd.hρ_meas.aestronglyMeasurable (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (bd.hρ_nonneg y)]
    by_cases hy : y ∈ Icc a b
    · rw [Set.indicator_of_mem hy]; exact bd.hρ_le y
    · rw [bd.hρ_supp y hy]; exact Set.indicator_nonneg (fun _ _ => hM_nn) y
  have hint_log_vol : ∀ x : ℝ, Integrable (fun y : ℝ => bd.ρ y * Real.log |x - y|) volume := by
    intro x
    have h1 := (boundedDensity_logPot_props bd.hab.le bd.hM_pos.le bd.hρ_meas bd.hρ_nonneg bd.hρ_le bd.hρ_supp).2.1 (x : ℂ)
    change Integrable _ (Measure.withDensity volume (fun y => ENNReal.ofReal (bd.ρ y))) at h1
    rw [integrable_withDensity_iff_integrable_smul₀' bd.hρ_meas.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at h1
    refine h1.congr (ae_of_all _ fun y => ?_)
    dsimp only
    rw [smul_eq_mul, ENNReal.toReal_ofReal (bd.hρ_nonneg y), ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
  have hF_eq_int : ∀ x : ℝ, a ≤ x → F x = ∫ t in a..x, bd.ρ t := fun x hx => by
    unfold F; rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hx]
  have hF_lip : ∀ x y : ℝ, a ≤ x → x ≤ y → 0 ≤ F y - F x ∧ F y - F x ≤ bd.M * (y - x) := by
    intro x y hax hxy
    rw [hF_eq_int x hax, hF_eq_int y (hax.trans hxy)]
    have hsub : (∫ t in a..y, bd.ρ t) - (∫ t in a..x, bd.ρ t) = ∫ t in x..y, bd.ρ t := by
      have := intervalIntegral.integral_add_adjacent_intervals
        (hρ_int.intervalIntegrable (a := a) (b := x)) (hρ_int.intervalIntegrable (a := x) (b := y))
      linarith
    rw [hsub]
    constructor
    · exact intervalIntegral.integral_nonneg hxy fun t _ => bd.hρ_nonneg t
    · have hle := intervalIntegral.integral_mono_on hxy (hρ_int.intervalIntegrable) intervalIntegrable_const
        (fun t _ => bd.hρ_le t)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hle
      linarith
  have hF_cont : ContinuousOn F (Icc a b) := by
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    refine ⟨ε / (bd.M + 1), by positivity, fun y hy hdist => ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    rcases le_total x y with hxy | hyx
    · have h := hF_lip x y hx.1 hxy
      rw [abs_of_nonneg h.1]
      have h1 : y - x < ε / (bd.M + 1) := by rw [abs_of_nonneg (sub_nonneg.mpr hxy)] at hdist; exact hdist
      have : bd.M * (y - x) < bd.M * (ε / (bd.M + 1)) := mul_lt_mul_of_pos_left h1 hM_pos
      have : bd.M * (ε / (bd.M + 1)) < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith [hε]
      linarith
    · have h := hF_lip y x hy.1 hyx
      rw [abs_sub_comm, abs_of_nonneg h.1]
      have h1 : x - y < ε / (bd.M + 1) := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hyx)] at hdist; exact hdist
      have : bd.M * (x - y) < bd.M * (ε / (bd.M + 1)) := mul_lt_mul_of_pos_left h1 hM_pos
      have : bd.M * (ε / (bd.M + 1)) < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith [hε]
      linarith
  have hFa : F a = 0 := by rw [hF_eq_int a le_rfl, intervalIntegral.integral_same]
  have hFb : F b = 1 := by
    unfold F
    have h1 : ∫ t in Icc a b, bd.ρ t = ∫ t, bd.ρ t := by
      rw [← integral_indicator measurableSet_Icc]
      congr 1; funext t; by_cases ht : t ∈ Icc a b
      · rw [Set.indicator_of_mem ht]
      · rw [Set.indicator_of_notMem ht, bd.hρ_supp t ht]
    rw [h1, bd.hmass]
  have hF_meas : ∀ x : ℝ, bd.meas (Icc a x) = ENNReal.ofReal (F x) := fun x => by
    rw [BoundedDensityProb.meas, withDensity_apply _ measurableSet_Icc,
      ← ofReal_integral_eq_lintegral_ofReal hρ_int.integrableOn (ae_of_all _ bd.hρ_nonneg)]
  let B0 : ℝ := 12 * Real.log L + 2 * (6 + 18 * (bd.M + 1)) * (Real.log (2 * (bd.M + 1)) + 1) + 40
  obtain ⟨K0, hK0⟩ := exists_nat_gt (2 * B0 + 20 * (bd.M + 1) + 20)
  refine ⟨3 * (K0 + 16), fun n hn => ?_⟩
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have : NeZero n := ⟨by omega⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlogn_ge : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hex_α : ∀ i : Fin n, ∃ x ∈ Icc a b, F x = ((i.val : ℝ) + 1) / (n : ℝ) := by
    intro i
    have hmem : ((i.val : ℝ) + 1) / (n : ℝ) ∈ Icc (F a) (F b) := by
      rw [hFa, hFb, mem_Icc]
      refine ⟨by positivity, ?_⟩
      rw [div_le_one hn_pos]
      exact_mod_cast (show i.val + 1 ≤ n by omega)
    exact intermediate_value_Icc bd.hab.le hF_cont hmem
  choose α hα_Icc hα_F using hex_α
  have hα_first : 1 / (bd.M * n) ≤ α ⟨0, by omega⟩ - a := by
    have h := (hF_lip a (α ⟨0, by omega⟩) le_rfl (hα_Icc ⟨0, by omega⟩).1).2
    rw [hFa, hα_F ⟨0, by omega⟩] at h
    simp only [Nat.cast_zero, zero_add, sub_zero] at h
    rw [div_le_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left h hn_pos.le
    rw [mul_div_cancel₀ _ hn_pos.ne'] at hmul
    linarith
  have hα_step : ∀ i : Fin n, ∀ h : i.val + 1 < n, 1 / (bd.M * n) ≤ α ⟨i.val + 1, h⟩ - α i := by
    intro i h
    have hlt : α i < α ⟨i.val + 1, h⟩ := by
      by_contra hle; push Not at hle
      have hmono := (hF_lip (α ⟨i.val + 1, h⟩) (α i) (hα_Icc _).1 hle).1
      rw [hα_F i, hα_F ⟨i.val + 1, h⟩] at hmono
      have h1 : ((i.val : ℝ) + 1) / (n : ℝ) < (((i.val + 1 : ℕ) : ℝ) + 1) / (n : ℝ) := by
        apply div_lt_div_of_pos_right _ hn_pos; push_cast; linarith
      linarith
    have hlip := (hF_lip (α i) (α ⟨i.val + 1, h⟩) (hα_Icc i).1 hlt.le).2
    rw [hα_F i, hα_F ⟨i.val + 1, h⟩] at hlip
    have hdiff : (((i.val + 1 : ℕ) : ℝ) + 1) / (n : ℝ) - ((i.val : ℝ) + 1) / (n : ℝ) = 1 / (n : ℝ) := by
      push_cast; field_simp; ring
    rw [hdiff] at hlip
    rw [div_le_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hlip hn_pos.le
    rw [mul_div_cancel₀ _ hn_pos.ne'] at hmul
    linarith
  have hα_strict : StrictMono α := by
    intro i j hij
    have haux : ∀ d : ℕ, ∀ k : ℕ, (hk : k + d < n) → (k < k + d) → α ⟨k, by omega⟩ < α ⟨k + d, hk⟩ := by
      intro d
      induction d with
      | zero => intro _ _ h; omega
      | succ d ih =>
        intro k hk _
        have hstep : 1 / (bd.M * n) ≤ α ⟨k + (d + 1), hk⟩ - α ⟨k + d, by omega⟩ := hα_step ⟨k + d, by omega⟩ hk
        have hpos : (0 : ℝ) < 1 / (bd.M * n) := by positivity
        rcases Nat.eq_zero_or_pos d with rfl | hd
        · simp only [Nat.add_zero] at hstep ⊢; linarith
        · exact (ih k (by omega) (by omega)).trans (by linarith)
    have h := haux (j.val - i.val) i.val (by omega) (by omega)
    have h1 : (⟨i.val, by omega⟩ : Fin n) = i := Fin.ext rfl
    have h2 : (⟨i.val + (j.val - i.val), by omega⟩ : Fin n) = j := Fin.ext (by simp; omega)
    rwa [h1, h2] at h
  have hα_pos : ∀ i : Fin n, a < α i ∧ α i ≤ b := fun i => by
    refine ⟨?_, (hα_Icc i).2⟩
    have h0 : a < α ⟨0, by omega⟩ := by
      have hpos0 : (0 : ℝ) < 1 / (bd.M * n) := by positivity
      linarith [hα_first]
    rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
    · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hi]; exact h0
    · exact h0.trans (hα_strict (show (⟨0, by omega⟩ : Fin n) < i from hipos))
  let e : Fin (n + 1) → ℝ := Fin.cons a α
  have he_succ : ∀ i : Fin n, e i.succ = α i := fun i => Fin.cons_succ (α := fun _ => ℝ) a α i
  let eNat : ℕ → ℝ := fun r => if hr : r < n + 1 then e ⟨r, hr⟩ else b
  have heNat_eq : ∀ (r : ℕ) (hr : r < n + 1), eNat r = e ⟨r, hr⟩ := fun r hr => by
    simp only [eNat, hr, dite_true]
  have he_last : e (Fin.last n) = α ⟨n - 1, by omega⟩ := by
    have hlast : Fin.last n = Fin.succ (⟨n - 1, by omega⟩ : Fin n) := Fin.ext (by simp; omega)
    rw [hlast]; exact he_succ _
  have he_strict : StrictMono e := by
    intro i j
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;> intro hij
    · exact (lt_irrefl _ hij).elim
    · simpa [e] using (hα_pos j').1
    · exact (Fin.not_lt_zero _ hij).elim
    · simpa [e] using hα_strict (Fin.succ_lt_succ_iff.mp hij)
  have he_step : ∀ i : Fin n, 1 / (bd.M * n) ≤ e i.succ - e i.castSucc := by
    intro i
    rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
    · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hi]
      have h1 : e (⟨0, by omega⟩ : Fin n).succ = α ⟨0, by omega⟩ := he_succ _
      have h2 : e (⟨0, by omega⟩ : Fin n).castSucc = a := rfl
      rw [h1, h2]; exact hα_first
    · let prev : Fin n := ⟨i.val - 1, by omega⟩
      have h1 := hα_step prev (by dsimp [prev]; omega)
      have hEq1 : e i.succ = α ⟨prev.val + 1, by dsimp [prev]; omega⟩ := by
        rw [he_succ]; congr 1; exact Fin.ext (by dsimp [prev]; omega)
      have hEq2 : e i.castSucc = α prev := by
        have : i.castSucc = prev.succ := Fin.ext (by dsimp [prev]; omega)
        rw [this]; exact he_succ _
      rw [hEq1, hEq2]; exact h1
  have hcell_mass : ∀ i : Fin n, ∫ t in Icc (e i.castSucc) (e i.succ), bd.ρ t = 1 / (n : ℝ) := by
    intro i
    have hle1 : a ≤ e i.castSucc := by
      rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
      · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0; rw [hi]; exact le_rfl
      · exact (he_strict (show (0 : Fin (n + 1)) < i.castSucc from hipos)).le
    have hle2 : e i.castSucc ≤ e i.succ := (he_strict i.castSucc_lt_succ).le
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle2]
    have hsub : (∫ t in e i.castSucc..e i.succ, bd.ρ t) = F (e i.succ) - F (e i.castSucc) := by
      rw [hF_eq_int (e i.castSucc) hle1, hF_eq_int (e i.succ) (hle1.trans hle2)]
      have := intervalIntegral.integral_add_adjacent_intervals
        (hρ_int.intervalIntegrable (a := a) (b := e i.castSucc))
        (hρ_int.intervalIntegrable (a := e i.castSucc) (b := e i.succ))
      linarith
    rw [hsub]
    rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
    · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hi]
      have h1 : e (⟨0, by omega⟩ : Fin n).succ = α ⟨0, by omega⟩ := he_succ _
      have h2 : e (⟨0, by omega⟩ : Fin n).castSucc = a := rfl
      rw [h1, h2, hFa, hα_F]; simp
    · let prev : Fin n := ⟨i.val - 1, by omega⟩
      have hcast : e i.castSucc = α prev := by
        have : i.castSucc = prev.succ := Fin.ext (by dsimp [prev]; omega)
        rw [this]; exact he_succ _
      rw [hcast, he_succ, hα_F i, hα_F prev]
      have hp : (prev.val : ℝ) + 1 = (i.val : ℝ) := by
        simp only [prev]; norm_cast; omega
      rw [hp]; field_simp [hn_pos.ne']; ring
  have hcell_log_ge : ∀ (x : ℝ) (i : Fin n), x ∈ Icc a b →
      -(Real.log (2 * (bd.M + 1) * (n : ℝ)) + 6 * (bd.M + 1) * Real.log (2 * (bd.M + 1) * (n : ℝ)) + 6) ≤
        (n : ℝ) * ∫ y in Icc (e i.castSucc) (e i.succ), bd.ρ y * Real.log |x - y| := by
    intro x i hx
    let δ : ℝ := 1 / (2 * (bd.M + 1) * (n : ℝ))
    have hδ_pos : 0 < δ := by positivity
    have hδ_le1 : δ ≤ 1 := by
      unfold δ; rw [div_le_one (by positivity)]; nlinarith [hM_pos, hn_ge2]
    have hlog_int_I : IntegrableOn (fun y : ℝ => bd.ρ y * Real.log |x - y|) (Icc (e i.castSucc) (e i.succ)) volume :=
      (hint_log_vol x).integrableOn
    let lower : ℝ → ℝ := fun y => bd.ρ y * Real.log δ -
      Set.indicator (Ioo (x - δ) (x + δ)) (fun y => bd.M * abs (Real.log |y - x|)) y
    have hdom_oo : IntegrableOn (fun y => bd.M * abs (Real.log |y - x|)) (Ioo (x - δ) (x + δ)) volume := by
      have hfull : IntervalIntegrable (fun t : ℝ => abs (Real.log |t|)) volume (-δ) δ :=
        (intervalIntegral.intervalIntegrable_log' (a := -δ) (b := δ)).norm.congr_ae
          (ae_of_all _ fun t => by simp [Real.norm_eq_abs, Real.log_abs])
      have hsh := hfull.comp_sub_right x
      have hsh' : IntervalIntegrable (fun y : ℝ => abs (Real.log |y - x|)) volume (x - δ) (x + δ) := by
        simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hsh
      exact (((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp hsh').mono_set Ioo_subset_Ioc_self).const_mul bd.M
    have hind_int : Integrable (Set.indicator (Ioo (x - δ) (x + δ)) (fun y => bd.M * abs (Real.log |y - x|))) volume :=
      (integrable_indicator_iff measurableSet_Ioo).mpr hdom_oo
    have hlow_int : IntegrableOn lower (Icc (e i.castSucc) (e i.succ)) volume :=
      (hρ_int.integrableOn.mul_const (Real.log δ)).sub hind_int.integrableOn
    have hpt : ∀ y : ℝ, lower y ≤ bd.ρ y * Real.log |x - y| := by
      intro y
      unfold lower
      by_cases hy : y ∈ Ioo (x - δ) (x + δ)
      · rw [Set.indicator_of_mem hy]
        have hlogδ : Real.log δ ≤ 0 := Real.log_nonpos hδ_pos.le hδ_le1
        have h1 : bd.ρ y * Real.log δ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (bd.hρ_nonneg y) hlogδ
        have h2 : -bd.M * abs (Real.log |y - x|) ≤ bd.ρ y * Real.log |x - y| := by
          rw [abs_sub_comm x y]
          have hle_abs : -abs (Real.log |y - x|) ≤ Real.log |y - x| := neg_abs_le _
          have hmul1 : -(bd.ρ y * abs (Real.log |y - x|)) ≤ bd.ρ y * Real.log |y - x| := by
            have := mul_le_mul_of_nonneg_left hle_abs (bd.hρ_nonneg y); linarith
          have hmul2 : bd.ρ y * abs (Real.log |y - x|) ≤ bd.M * abs (Real.log |y - x|) :=
            mul_le_mul_of_nonneg_right (bd.hρ_le y) (abs_nonneg _)
          linarith
        linarith
      · rw [Set.indicator_of_notMem hy, sub_zero]
        have hge : δ ≤ |x - y| := by
          by_contra hlt; push Not at hlt; rw [abs_sub_comm, abs_lt] at hlt
          exact hy ⟨by linarith, by linarith⟩
        exact mul_le_mul_of_nonneg_left (Real.log_le_log hδ_pos hge) (bd.hρ_nonneg y)
    have hint_le := setIntegral_mono_on hlow_int hlog_int_I measurableSet_Icc (fun y _ => hpt y)
    rw [integral_sub (hρ_int.integrableOn.mul_const _) hind_int.integrableOn, integral_mul_const,
      hcell_mass i] at hint_le
    have htail_le : ∫ y in Icc (e i.castSucc) (e i.succ),
        Set.indicator (Ioo (x - δ) (x + δ)) (fun y => bd.M * abs (Real.log |y - x|)) y ≤
        bd.M * (2 * δ * (1 - Real.log δ)) := by
      refine (setIntegral_le_integral (s := Icc (e i.castSucc) (e i.succ)) hind_int
        (ae_of_all _ fun _ => Set.indicator_nonneg (fun _ _ => by positivity) _)).trans_eq ?_
      rw [integral_indicator measurableSet_Ioo, integral_const_mul, setIntegral_abs_log_Ioo x δ hδ_pos hδ_le1]
    have hlogδ_eq : -Real.log δ = Real.log (2 * (bd.M + 1) * (n : ℝ)) := by
      unfold δ; rw [one_div, Real.log_inv, neg_neg]
    have hmul_n := mul_le_mul_of_nonneg_left (by linarith : (1 / (n : ℝ)) * Real.log δ - bd.M * (2 * δ * (1 - Real.log δ)) ≤
      ∫ y in Icc (e i.castSucc) (e i.succ), bd.ρ y * Real.log |x - y|) hn_pos.le
    rw [mul_sub, ← mul_assoc, mul_one_div_cancel hn_pos.ne', one_mul] at hmul_n
    have hnd : (n : ℝ) * (bd.M * (2 * δ * (1 - Real.log δ))) ≤ 1 + Real.log (2 * (bd.M + 1) * (n : ℝ)) := by
      have h2nd : (n : ℝ) * bd.M * (2 * δ) ≤ 1 := by
        unfold δ
        have hpos : (0 : ℝ) < 2 * (bd.M + 1) * (n : ℝ) := by positivity
        rw [show (n : ℝ) * bd.M * (2 * (1 / (2 * (bd.M + 1) * (n : ℝ)))) = bd.M / (bd.M + 1) by field_simp]
        rw [div_le_one (by linarith)]; linarith
      have h1mlog : 0 ≤ 1 - Real.log δ := by
        rw [← neg_neg (Real.log δ), hlogδ_eq]
        linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 * (bd.M + 1) * (n : ℝ) by nlinarith [hM_pos, hn_ge2])]
      have hprod : (n : ℝ) * (bd.M * (2 * δ * (1 - Real.log δ))) = ((n : ℝ) * bd.M * (2 * δ)) * (1 - Real.log δ) := by ring
      rw [hprod]
      have := mul_le_mul_of_nonneg_right h2nd h1mlog
      linarith [hlogδ_eq]
    have hlog_nn : 0 ≤ Real.log (2 * (bd.M + 1) * (n : ℝ)) :=
      Real.log_nonneg (by nlinarith [hM_pos, hn_ge2])
    nlinarith [hlogδ_eq, hM_pos, hlog_nn]
  have hcell_log_le : ∀ (x : ℝ) (i : Fin n), x ∈ Icc a b →
      (n : ℝ) * ∫ y in Icc (e i.castSucc) (e i.succ), bd.ρ y * Real.log |x - y| ≤ Real.log L := by
    intro x i hx
    have hlog_int_I : IntegrableOn (fun y : ℝ => bd.ρ y * Real.log |x - y|) (Icc (e i.castSucc) (e i.succ)) volume :=
      (hint_log_vol x).integrableOn
    have hpt : ∀ y ∈ Icc (e i.castSucc) (e i.succ), bd.ρ y * Real.log |x - y| ≤ bd.ρ y * Real.log L := by
      intro y hy
      by_cases hyab : y ∈ Icc a b
      · by_cases hxy : x = y
        · subst hxy
          rw [sub_self, abs_zero, Real.log_zero, mul_zero]
          exact mul_nonneg (bd.hρ_nonneg x) (Real.log_nonneg hL_ge1)
        · have hle : |x - y| ≤ L := by
            rw [abs_le]; exact ⟨by linarith [hx.1, hyab.2], by linarith [hx.2, hyab.1]⟩
          exact mul_le_mul_of_nonneg_left (Real.log_le_log (abs_pos.mpr (sub_ne_zero.mpr hxy)) hle) (bd.hρ_nonneg y)
      · rw [bd.hρ_supp y hyab, zero_mul, zero_mul]
    have hle := setIntegral_mono_on hlog_int_I (hρ_int.integrableOn.mul_const _) measurableSet_Icc hpt
    rw [integral_mul_const, hcell_mass i] at hle
    have hmul := mul_le_mul_of_nonneg_left hle hn_pos.le
    rwa [← mul_assoc, mul_one_div_cancel hn_pos.ne', one_mul] at hmul
  have hfull_split : ∀ g : ℝ → ℝ, Integrable (fun y => bd.ρ y * g y) volume →
      ∫ y, g y ∂bd.meas = ∑ i : Fin n, ∫ y in Icc (e i.castSucc) (e i.succ), bd.ρ y * g y := by
    intro g hg
    rw [bd.integral_eq]
    have h1 : ∫ y, bd.ρ y * g y = ∫ y in Icc a (e (Fin.last n)), bd.ρ y * g y := by
      have hzero_tail : ∫ y in Icc (e (Fin.last n)) b, bd.ρ y = 0 := by
        have hle := (hα_Icc ⟨n - 1, by omega⟩).2
        rw [he_last, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          (hρ_int.intervalIntegrable (a := a) (b := α ⟨n - 1, by omega⟩))
          (hρ_int.intervalIntegrable (a := α ⟨n - 1, by omega⟩) (b := b))
        have hFa1 : ∫ t in a..α ⟨n - 1, by omega⟩, bd.ρ t = 1 := by
          rw [← hF_eq_int _ (hα_Icc _).1, hα_F]
          have : (((n - 1 : ℕ) : ℝ) + 1) = (n : ℝ) := by norm_cast; omega
          rw [this, div_self hn_pos.ne']
        have hFb1 : ∫ t in a..b, bd.ρ t = 1 := by rw [← hF_eq_int b bd.hab.le, hFb]
        linarith
      have hae_tail : ∀ᵐ y ∂(volume.restrict (Icc (e (Fin.last n)) b)), bd.ρ y = 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ bd.hρ_nonneg) hρ_int.integrableOn).mp hzero_tail
      have hzero_g_tail : ∫ y in Ioc (e (Fin.last n)) b, bd.ρ y * g y = 0 := by
        rw [← integral_Icc_eq_integral_Ioc]
        refine integral_eq_zero_of_ae (hae_tail.mono fun y hy => by dsimp only; rw [hy, zero_mul]; rfl)
      have hIab : ∫ y, bd.ρ y * g y = ∫ y in Icc a b, bd.ρ y * g y := by
        rw [← integral_indicator measurableSet_Icc]
        congr 1; funext y; by_cases hy : y ∈ Icc a b
        · rw [Set.indicator_of_mem hy]
        · rw [Set.indicator_of_notMem hy, bd.hρ_supp y hy, zero_mul]
      rw [hIab]
      have hle_last : e (Fin.last n) ≤ b := by rw [he_last]; exact (hα_Icc _).2
      have ha_le : a ≤ e (Fin.last n) := by rw [he_last]; exact (hα_Icc _).1
      have hunion : Icc a b = Icc a (e (Fin.last n)) ∪ Ioc (e (Fin.last n)) b :=
        (Set.Icc_union_Ioc_eq_Icc ha_le hle_last).symm
      have hdisj_tail : Disjoint (Icc a (e (Fin.last n))) (Ioc (e (Fin.last n)) b) :=
        Set.disjoint_left.mpr fun t h1 h2 => not_lt.mpr h1.2 h2.1
      rw [hunion, setIntegral_union hdisj_tail measurableSet_Ioc hg.integrableOn hg.integrableOn,
        hzero_g_tail, add_zero]
    rw [h1]
    change ∫ y in Icc (e 0) (e (Fin.last n)), bd.ρ y * g y = _
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (he_strict.monotone (Fin.zero_le _))]
    have htele : ∀ k : ℕ,
        ∫ y in eNat 0..eNat k, bd.ρ y * g y =
          ∑ i ∈ Finset.range k, ∫ y in eNat i..eNat (i + 1), bd.ρ y * g y := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ← ih]
        exact (intervalIntegral.integral_add_adjacent_intervals hg.intervalIntegrable hg.intervalIntegrable).symm
    rw [show e 0 = eNat 0 from (heNat_eq 0 (by omega)).symm,
      show e (Fin.last n) = eNat n from (heNat_eq n (by omega)).symm,
      htele n, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [heNat_eq i.val (by omega), heNat_eq (i.val + 1) (by omega),
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (he_strict i.castSucc_lt_succ).le]
    rfl
  have hMba : 1 ≤ bd.M * (b - a) := by
    have h1 := (hF_lip a b le_rfl bd.hab.le).2; rw [hFa, hFb, sub_zero] at h1; exact h1
  have hlog_bound := bd.approx_poly_log_bound hn hρ_int hint_log_vol hMba hK0 α hα_Icc hα_step hα_strict hα_pos he_strict hcell_mass hcell_log_ge hcell_log_le hfull_split
  have hdisc_pt : ∀ k : Fin n,
      -(((K0 + 16 : ℕ) : ℝ) * Real.log (n : ℝ)) ≤
        (∑ i ∈ Finset.univ.erase k, Real.log |α k - α i|) + (n : ℝ) * smithPot bd.meas (α k) := by
    intro k
    have hsep_min : 0 < 1 / (4 * bd.M * n) := by positivity
    let seq : ℕ → ℝ := fun m => α k - (1 / (4 * bd.M * n)) / ((m : ℝ) + 2)
    have hseq_Icc : ∀ m : ℕ, seq m ∈ Icc a b := by
      intro m
      have hpos : 0 < (1 / (4 * bd.M * n)) / ((m : ℝ) + 2) := div_pos hsep_min (by positivity)
      have hle_step : (1 / (4 * bd.M * n)) / ((m : ℝ) + 2) < 1 / (bd.M * n) := by
        have h1 : (1 / (4 * bd.M * n)) / ((m : ℝ) + 2) ≤ 1 / (4 * bd.M * n) :=
          div_le_self hsep_min.le (by linarith)
        have h2 : 1 / (4 * bd.M * n) < 1 / (bd.M * n) :=
          div_lt_div_of_pos_left zero_lt_one (mul_pos hM_pos hn_pos) (by linarith [mul_pos hM_pos hn_pos])
        linarith
      have hgt_a : a + 1 / (bd.M * n) ≤ α k := by
        have h0 : α ⟨0, by omega⟩ ≤ α k := hα_strict.monotone (Fin.zero_le k)
        linarith [hα_first]
      exact ⟨by unfold seq; linarith, by unfold seq; linarith [(hα_Icc k).2]⟩
    have hseq_closest : ∀ m : ℕ, (∀ i : Fin n, seq m ≠ α i) ∧
        Finset.univ.inf' Finset.univ_nonempty (fun i : Fin n => |seq m - α i|) = |seq m - α k| := by
      intro m
      have hpos : 0 < (1 / (4 * bd.M * n)) / ((m : ℝ) + 2) := by positivity
      have hdist_k : |seq m - α k| = (1 / (4 * bd.M * n)) / ((m : ℝ) + 2) := by
        unfold seq; rw [sub_sub_cancel_left, abs_neg, abs_of_pos hpos]
      have hdist_k_lt : |seq m - α k| < 1 / (4 * bd.M * n) := by
        rw [hdist_k]; exact div_lt_self hsep_min (by linarith)
      have hother_gt : ∀ i : Fin n, i ≠ k → |seq m - α k| < |seq m - α i| := by
        intro i hik
        have hsep : 1 / (bd.M * n) ≤ |α k - α i| := by
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hik) with hlt | hgt
          · rw [abs_of_pos (sub_pos.mpr (hα_strict hlt))]
            have h1 : α ⟨i.val + 1, by omega⟩ ≤ α k := hα_strict.monotone (show (⟨i.val + 1, by omega⟩ : Fin n) ≤ k by exact hlt)
            linarith [hα_step i (by omega)]
          · rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (hα_strict hgt))]
            have h1 : α ⟨k.val + 1, by omega⟩ ≤ α i := hα_strict.monotone (show (⟨k.val + 1, by omega⟩ : Fin n) ≤ i by exact hgt)
            linarith [hα_step k (by omega)]
        have htri : |α k - α i| ≤ |seq m - α k| + |seq m - α i| := by
          have := abs_sub_le (α k) (seq m) (α i); rw [abs_sub_comm (α k) (seq m)] at this; linarith
        have h4 : 1 / (bd.M * n) = 4 * (1 / (4 * bd.M * n)) := by ring
        linarith
      refine ⟨fun i => ?_, ?_⟩
      · by_cases hik : i = k
        · subst hik; exact sub_ne_zero.mp (abs_pos.mp (hdist_k.symm ▸ hpos))
        · exact sub_ne_zero.mp (abs_pos.mp (hpos.trans (hdist_k.symm ▸ hother_gt i hik)))
      · apply le_antisymm (Finset.inf'_le _ (Finset.mem_univ k))
        refine Finset.le_inf' _ _ fun i _ => ?_
        by_cases hik : i = k
        · subst hik; exact le_rfl
        · exact (hother_gt i hik).le
    have hseq_tend : Tendsto seq atTop (𝓝 (α k)) := by
      have h0 : Tendsto (fun m : ℕ => (1 / (4 * bd.M * n)) / ((m : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [seq] using (tendsto_const_nhds (x := α k)).sub h0
    have hf_cont : ContinuousAt (fun x : ℝ => (∑ i ∈ Finset.univ.erase k, Real.log |x - α i|) + (n : ℝ) * smithPot bd.meas x) (α k) := by
      refine ContinuousAt.add ?_ (continuousAt_const.mul bd.smithPot_continuous.continuousAt)
      have hsum_c : ∀ s : Finset (Fin n), (∀ i ∈ s, α k - α i ≠ 0) →
          ContinuousAt (fun x : ℝ => ∑ i ∈ s, Real.log |x - α i|) (α k) := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro _; simpa using continuousAt_const
        | insert a s ha ih =>
          intro hne
          simp_rw [Finset.sum_insert ha]
          refine ContinuousAt.add ?_ (ih fun i hi => hne i (Finset.mem_insert_of_mem hi))
          exact ((continuous_id.sub continuous_const).abs.continuousAt.log
            (abs_ne_zero.mpr (hne a (Finset.mem_insert_self a s))))
      exact hsum_c _ fun i hi => sub_ne_zero.mpr (fun h => Finset.ne_of_mem_erase hi (hα_strict.injective h.symm))
    have hle_m : ∀ m : ℕ, -(((K0 + 16 : ℕ) : ℝ) * Real.log (n : ℝ)) ≤
        (∑ i ∈ Finset.univ.erase k, Real.log |seq m - α i|) + (n : ℝ) * smithPot bd.meas (seq m) := by
      intro m
      obtain ⟨hne, hcl⟩ := hseq_closest m
      have hbd := (abs_le.mp (hlog_bound (seq m) (hseq_Icc m) hne)).1
      rw [hcl, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at hbd
      linarith
    exact ge_of_tendsto (hf_cont.tendsto.comp hseq_tend) (Eventually.of_forall hle_m)
  refine ⟨α, hα_pos, hα_step, hα_first, fun i => by rw [hF_meas, hα_F i], ?_, ?_⟩
  · intro x hx
    dsimp only
    by_cases hex : ∃ i : Fin n, x = α i
    · obtain ⟨i, rfl⟩ := hex
      have hP0 : (∏ j : Fin n, |α i - α j|) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
      have hρ0 : Finset.univ.inf' Finset.univ_nonempty (fun j : Fin n => |α i - α j|) = 0 :=
        le_antisymm ((Finset.inf'_le _ (Finset.mem_univ i)).trans (by simp))
          (Finset.le_inf' _ _ fun _ _ => abs_nonneg _)
      rw [hP0, hρ0]; simp
    · push Not at hex
      have hbd := hlog_bound x hx hex
      have hP_pos : 0 < ∏ i : Fin n, |x - α i| :=
        Finset.prod_pos fun i _ => abs_pos.mpr (sub_ne_zero.mpr (hex i))
      have hρ_pos : 0 < Finset.univ.inf' Finset.univ_nonempty (fun i : Fin n => |x - α i|) :=
        (Finset.lt_inf'_iff _).mpr fun i _ => abs_pos.mpr (sub_ne_zero.mpr (hex i))
      have hlog_P : Real.log (∏ i : Fin n, |x - α i|) = ∑ i : Fin n, Real.log |x - α i| :=
        Real.log_prod fun i _ => (abs_pos.mpr (sub_ne_zero.mpr (hex i))).ne'
      have hlog_wt : Real.log ((smithWeight bd.meas x) ^ n) = (n : ℝ) * smithPot bd.meas x := by
        unfold smithWeight; rw [← Real.exp_nat_mul, Real.log_exp]
      have hlog_pow : Real.log ((n : ℝ) ^ (3 * (K0 + 16))) = ((3 * (K0 + 16) : ℕ) : ℝ) * Real.log (n : ℝ) :=
        Real.log_pow _ _
      have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
      have hC_ge : ((K0 + 16 : ℕ) : ℝ) * Real.log (n : ℝ) ≤ ((3 * (K0 + 16) : ℕ) : ℝ) * Real.log (n : ℝ) := by
        push_cast; nlinarith
      rw [abs_le] at hbd
      have hwt_pos : 0 < smithWeight bd.meas x := bd.smithWeight_pos x
      constructor
      · rw [← Real.log_le_log_iff (by positivity) (by positivity),
          Real.log_mul (by positivity) hρ_pos.ne', Real.log_inv,
          Real.log_mul (pow_pos hwt_pos n).ne' hP_pos.ne', hlog_wt, hlog_P, hlog_pow]
        linarith [hbd.1]
      · rw [← Real.log_le_log_iff (by positivity) (by positivity),
          Real.log_mul (pow_pos hwt_pos n).ne' hP_pos.ne',
          Real.log_mul (by positivity) hρ_pos.ne', hlog_wt, hlog_P, hlog_pow]
        linarith [hbd.2]
  · exact bd.approx_poly_disc_bound hn hρ_int hint_log_vol hK0 α hα_strict hlog_bound hdisc_pt

end BoundedDensityProb

end Trace86

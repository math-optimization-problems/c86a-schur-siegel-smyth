module

public import Trace86.Statement
public import AuxCommon.Resultant
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

open Polynomial MeasureTheory Filter Topology Real Complex Set Metric
open AuxCommon

namespace Trace86


private lemma circleAverage_log_norm_sub_eq_of_le (a c : ℂ) {R : ℝ} (hR : 0 < R) (hle : R ≤ ‖c - a‖) :
    Real.circleAverage (fun z => Real.log ‖z - a‖) c R = Real.log ‖c - a‖ := by
  rw [circleAverage_log_norm_sub_const_eq_log_radius_add_posLog hR.ne']
  have h1 : 1 ≤ R⁻¹ * ‖c - a‖ := by
    rw [← div_eq_inv_mul, one_le_div hR]
    exact hle
  rw [Real.posLog_eq_log (by rwa [abs_of_nonneg (by positivity)]),
    Real.log_mul (inv_ne_zero hR.ne') (lt_of_lt_of_le hR hle).ne', Real.log_inv]
  ring

private lemma circleIntegrable_and_average_multiset_sum {α : Type*} (s : Multiset α)
    (f : α → ℂ → ℝ) (c : ℂ) (R : ℝ) (h : ∀ a ∈ s, CircleIntegrable (f a) c R) :
    CircleIntegrable (fun z => (s.map (fun a => f a z)).sum) c R ∧
      Real.circleAverage (fun z => (s.map (fun a => f a z)).sum) c R =
        (s.map (fun a => Real.circleAverage (f a) c R)).sum := by
  induction s using Multiset.induction_on with
  | empty =>
    refine ⟨circleIntegrable_const (0 : ℝ) c R, Real.circleAverage_const 0 c R⟩
  | cons a s ih =>
    have ha : CircleIntegrable (f a) c R := h a (Multiset.mem_cons_self a s)
    have hs := ih fun b hb => h b (Multiset.mem_cons_of_mem hb)
    refine ⟨?_, ?_⟩
    · simpa only [Multiset.map_cons, Multiset.sum_cons] using ha.fun_add hs.1
    · simp only [Multiset.map_cons, Multiset.sum_cons]
      rw [Real.circleAverage_fun_add ha hs.1, hs.2]

private lemma log_norm_eval_eq_sum_roots (Q : ℤ[X]) (hQ : Q ≠ 0) (z : ℂ)
    (hne : ∀ α ∈ (toC Q).roots, z - α ≠ 0) :
    Real.log ‖(toC Q).eval z‖ =
      Real.log ‖(toC Q).leadingCoeff‖ + ((toC Q).roots.map (fun α => Real.log ‖z - α‖)).sum := by
  have hQ' : toC Q ≠ 0 := toC_ne_zero hQ
  have hlc : (toC Q).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hQ'
  have hfac : (toC Q).eval z =
      (toC Q).leadingCoeff * ((toC Q).roots.map (fun α => z - α)).prod := by
    conv_lhs => rw [(IsAlgClosed.splits (toC Q)).eq_prod_roots]
    rw [eval_mul, eval_C, eval_multiset_prod]
    congr 1
    simp [Multiset.map_map]
  rw [hfac, norm_mul, Multiset.norm_prod, Multiset.map_map]
  simp only [Function.comp_def]
  have hprod_ne : (((toC Q).roots.map (fun α => ‖z - α‖)).prod) ≠ 0 := by
    apply Multiset.prod_ne_zero
    rw [Multiset.mem_map]
    rintro ⟨α, hα, h0⟩
    exact hne α hα (norm_eq_zero.mp h0)
  rw [Real.log_mul (norm_ne_zero_iff.mpr hlc) hprod_ne, Real.log_multiset_prod, Multiset.map_map]
  · simp only [Function.comp_def]
  · intro x hx
    rw [Multiset.mem_map] at hx
    obtain ⟨α, hα, rfl⟩ := hx
    exact norm_ne_zero_iff.mpr (hne α hα)

private lemma circleAverage_log_norm_eval_eq (Q : ℤ[X]) (hQ : Q ≠ 0) (c : ℂ) {R : ℝ} (hR : 0 < R)
    (hdist : ∀ α ∈ (toC Q).roots, R < ‖c - α‖) :
    Real.circleAverage (fun z => Real.log ‖(toC Q).eval z‖) c R = Real.log ‖(toC Q).eval c‖ := by
  have hne_c : ∀ α ∈ (toC Q).roots, c - α ≠ 0 := fun α hα =>
    norm_ne_zero_iff.mp (lt_trans hR (hdist α hα)).ne'
  have hne_sph : ∀ z ∈ sphere c |R|, ∀ α ∈ (toC Q).roots, z - α ≠ 0 := by
    intro z hz α hα
    rw [mem_sphere_iff_norm, abs_of_pos hR] at hz
    intro h0
    have hza : z = α := sub_eq_zero.mp h0
    rw [hza] at hz
    have : ‖c - α‖ = R := by rw [← norm_neg, neg_sub]; exact hz
    linarith [hdist α hα]
  have hcongr : Real.circleAverage (fun z => Real.log ‖(toC Q).eval z‖) c R =
      Real.circleAverage (fun z => Real.log ‖(toC Q).leadingCoeff‖ +
        ((toC Q).roots.map (fun α => Real.log ‖z - α‖)).sum) c R :=
    Real.circleAverage_congr_sphere fun z hz => log_norm_eval_eq_sum_roots Q hQ z (hne_sph z hz)
  rw [hcongr, log_norm_eval_eq_sum_roots Q hQ c hne_c]
  have hint_root : ∀ α ∈ (toC Q).roots, CircleIntegrable (fun z => Real.log ‖z - α‖) c R := by
    intro α hα
    have hcont : ContinuousOn (fun z => Real.log ‖z - α‖) (sphere c |R|) := fun z hz =>
      ((continuous_id.sub continuous_const).norm.continuousAt.log
        (norm_ne_zero_iff.mpr (hne_sph z hz α hα))).continuousWithinAt
    exact hcont.circleIntegrable'
  have hms := circleIntegrable_and_average_multiset_sum (toC Q).roots
    (fun α z => Real.log ‖z - α‖) c R hint_root
  rw [Real.circleAverage_fun_add (circleIntegrable_const _ c R) hms.1,
    Real.circleAverage_const, hms.2]
  congr 1
  congr 1
  exact Multiset.map_congr rfl fun α hα =>
    circleAverage_log_norm_sub_eq_of_le α c hR (hdist α hα).le

private lemma circleAverage_logPot_eq {a b : ℝ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hsupp : μ (Icc a b)ᶜ = 0) (c : ℂ) {R : ℝ} (hR : 0 < R)
    (hdist : ∀ y ∈ Icc a b, R < ‖c - (y : ℂ)‖) :
    Real.circleAverage (fun z => ∫ y, Real.log ‖z - (y : ℂ)‖ ∂μ) c R =
      ∫ y, Real.log ‖c - (y : ℂ)‖ ∂μ := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hne_pair : ∀ θ : ℝ, ∀ y ∈ Icc a b, circleMap c R θ - (y : ℂ) ≠ 0 := by
    intro θ y hy h0
    have h1 : circleMap c R θ = (y : ℂ) := sub_eq_zero.mp h0
    have h2 : ‖circleMap c R θ - c‖ = R := by
      simp [circleMap, abs_of_pos hR]
    rw [h1, ← norm_neg, neg_sub] at h2
    linarith [hdist y hy]
  have hcont_g : ContinuousOn (fun p : ℝ × ℝ => Real.log ‖circleMap c R p.1 - (p.2 : ℂ)‖)
      (Icc 0 (2 * Real.pi) ×ˢ Icc a b) := by
    intro p hp
    have h1 : ContinuousAt (fun q : ℝ × ℝ => circleMap c R q.1 - (q.2 : ℂ)) p :=
      (((continuous_circleMap c R).comp continuous_fst).sub
        (Complex.continuous_ofReal.comp continuous_snd)).continuousAt
    exact (h1.norm.log (norm_ne_zero_iff.mpr (hne_pair p.1 p.2 hp.2))).continuousWithinAt
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hcont_g
  set ν : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))
  have : IsFiniteMeasure ν :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hmeas_g : AEStronglyMeasurable
      (fun p : ℝ × ℝ => Real.log ‖circleMap c R p.1 - (p.2 : ℂ)‖) (ν.prod μ) :=
    ((Real.measurable_log.comp continuous_norm.measurable).comp
      (((continuous_circleMap c R).comp continuous_fst).sub
        (Complex.continuous_ofReal.comp continuous_snd)).measurable).aestronglyMeasurable
  have hprod_ae : ∀ᵐ p : ℝ × ℝ ∂(ν.prod μ), p.1 ∈ Icc (0 : ℝ) (2 * Real.pi) ∧ p.2 ∈ Icc a b := by
    have h1 : ∀ᵐ θ ∂ν, θ ∈ Icc (0 : ℝ) (2 * Real.pi) := by
      have hae : ∀ᵐ θ ∂ν, θ ∈ Ioc (0 : ℝ) (2 * Real.pi) :=
        ae_restrict_mem measurableSet_Ioc
      exact hae.mono fun θ hθ => Ioc_subset_Icc_self hθ
    have h2 : ∀ᵐ y ∂μ, y ∈ Icc a b := mem_ae_iff.mpr hsupp
    exact (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.prod measurableSet_Icc)).mpr
      (h1.mono fun θ hθ => h2.mono fun y hy => ⟨hθ, hy⟩)
  have hint_prod : Integrable (Function.uncurry fun θ y : ℝ => Real.log ‖circleMap c R θ - (y : ℂ)‖)
      (ν.prod μ) :=
    Integrable.of_bound hmeas_g M (hprod_ae.mono fun p hp => hM p hp)
  have hswap := MeasureTheory.integral_integral_swap hint_prod
  have hca_def : ∀ F : ℂ → ℝ, Real.circleAverage F c R =
      (2 * Real.pi)⁻¹ * ∫ θ, F (circleMap c R θ) ∂ν := by
    intro F
    rw [Real.circleAverage_def, smul_eq_mul, intervalIntegral.integral_of_le h2pi.le]
  rw [hca_def, hswap, ← MeasureTheory.integral_const_mul]
  have hae_supp : ∀ᵐ y ∂μ, y ∈ Icc a b := mem_ae_iff.mpr hsupp
  refine MeasureTheory.integral_congr_ae (hae_supp.mono fun y hy => ?_)
  dsimp only
  rw [← hca_def (fun z : ℂ => Real.log ‖z - (y : ℂ)‖)]
  exact circleAverage_log_norm_sub_eq_of_le (y : ℂ) c hR (hdist y hy).le

private lemma joinedIn_segment {Ω : Set ℂ} {z₁ z₂ : ℂ}
    (h : ∀ t : ℝ, t ∈ Icc (0 : ℝ) 1 → (1 - t) • z₁ + t • z₂ ∈ Ω) :
    JoinedIn Ω z₁ z₂ := by
  refine ⟨⟨⟨fun t : unitInterval => (1 - (t : ℝ)) • z₁ + (t : ℝ) • z₂, ?_⟩, ?_, ?_⟩, ?_⟩
  · fun_prop
  · simp
  · simp
  · intro t
    exact h t t.2

private lemma exists_line_avoiding_finite {a b H : ℝ} {Z : Set ℂ} (hZ : Z.Finite)
    (hH : 0 < H) {z : ℂ} (hzΩ : z ∈ (Complex.ofReal '' Icc a b ∪ Z)ᶜ)
    (hz_im : 0 ≤ z.im) (hz_ne : z.im ≠ H) :
    ∃ u : ℝ, ∀ t ∈ Icc (0 : ℝ) 1,
      (1 - t) • z + t • ((u : ℂ) + (H : ℂ) * Complex.I) ∈ (Complex.ofReal '' Icc a b ∪ Z)ᶜ := by
  let bad : Set ℝ := (fun w : ℂ =>
    let t := (w.im - z.im) / (H - z.im)
    (w.re - (1 - t) * z.re) / t) '' Z
  have hbad_fin : bad.Finite := hZ.image _
  have huniv_inf : (Set.univ : Set ℝ).Infinite := Set.infinite_univ
  obtain ⟨u, _, hu_not⟩ := (huniv_inf.sdiff hbad_fin).nonempty
  refine ⟨u, fun t ht => ?_⟩
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simpa using hzΩ
  · intro hmem
    rcases hmem with hIcc | hwZ
    · rcases hIcc with ⟨x, _, hx⟩
      have him := congrArg Complex.im hx
      simp only [Complex.ofReal_im, Complex.add_im, Complex.real_smul, Complex.mul_im,
        Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero,
        zero_mul, zero_add] at him
      have hpos : 0 < (1 - t) * z.im + t * H :=
        add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) hz_im) (mul_pos ht_pos hH)
      linarith
    · apply hu_not
      set w := (1 - t) • z + t • ((u : ℂ) + (H : ℂ) * Complex.I)
      have hw_im : w.im = (1 - t) * z.im + t * H := by
        simp [w, Complex.real_smul]
      have hw_re : w.re = (1 - t) * z.re + t * u := by
        simp [w, Complex.real_smul]
      have ht_eq : (w.im - z.im) / (H - z.im) = t := by
        rw [hw_im]
        have hne : H - z.im ≠ 0 := sub_ne_zero.mpr (Ne.symm hz_ne)
        field_simp [hne]
        ring
      refine ⟨w, hwZ, ?_⟩
      dsimp only
      rw [ht_eq, hw_re]
      field_simp [ht_pos.ne']
      ring

private lemma exists_line_avoiding_finite_neg {a b H : ℝ} {Z : Set ℂ} (hZ : Z.Finite)
    (hH : 0 < H) {z : ℂ} (hzΩ : z ∈ (Complex.ofReal '' Icc a b ∪ Z)ᶜ)
    (hz_im : z.im < 0) (hz_ne : z.im ≠ -H) :
    ∃ u : ℝ, ∀ t ∈ Icc (0 : ℝ) 1,
      (1 - t) • z + t • ((u : ℂ) + ((-H : ℝ) : ℂ) * Complex.I) ∈ (Complex.ofReal '' Icc a b ∪ Z)ᶜ := by
  let bad : Set ℝ := (fun w : ℂ =>
    let t := (w.im - z.im) / (-H - z.im)
    (w.re - (1 - t) * z.re) / t) '' Z
  have hbad_fin : bad.Finite := hZ.image _
  obtain ⟨u, _, hu_not⟩ := (Set.infinite_univ.sdiff hbad_fin).nonempty
  refine ⟨u, fun t ht => ?_⟩
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simpa using hzΩ
  · intro hmem
    rcases hmem with hIcc | hwZ
    · rcases hIcc with ⟨x, _, hx⟩
      have him := congrArg Complex.im hx
      simp only [Complex.ofReal_im, Complex.add_im, Complex.real_smul, Complex.mul_im,
        Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero,
        zero_mul, zero_add] at him
      have hneg : (1 - t) * z.im + t * (-H) < 0 :=
        add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) hz_im.le)
          (mul_neg_of_pos_of_neg ht_pos (neg_lt_zero.mpr hH))
      linarith
    · apply hu_not
      set w := (1 - t) • z + t • ((u : ℂ) + ((-H : ℝ) : ℂ) * Complex.I)
      have hw_im : w.im = (1 - t) * z.im + t * (-H) := by
        simp [w, Complex.real_smul]
      have hw_re : w.re = (1 - t) * z.re + t * u := by
        simp [w, Complex.real_smul]
      have ht_eq : (w.im - z.im) / (-H - z.im) = t := by
        rw [hw_im]
        have hne : -H - z.im ≠ 0 := sub_ne_zero.mpr (Ne.symm hz_ne)
        field_simp [hne]
        ring
      refine ⟨w, hwZ, ?_⟩
      dsimp only
      rw [ht_eq, hw_re]
      field_simp [ht_pos.ne']
      ring

private lemma isPreconnected_compl_Icc_union_finite (a b : ℝ) {Z : Set ℂ} (hZ : Z.Finite) :
    IsPreconnected ((Complex.ofReal '' Icc a b ∪ Z)ᶜ) := by
  set Ω : Set ℂ := (Complex.ofReal '' Icc a b ∪ Z)ᶜ
  set F : Finset ℂ := hZ.toFinset
  let Bz : ℝ := ∑ w ∈ F, (|w.re| + |w.im|)
  let H : ℝ := max (max |a| |b|) Bz + 2
  have hH_pos : 0 < H := by
    have hBz : 0 ≤ Bz := Finset.sum_nonneg fun w _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
    have : 0 ≤ max (max |a| |b|) Bz := le_trans hBz (le_max_right _ _)
    linarith
  have hH_ab : max |a| |b| < H := by
    have := le_max_left (max |a| |b|) Bz; linarith
  have hH_Z : ∀ w ∈ Z, |w.re| < H ∧ |w.im| < H := by
    intro w hw
    have hwF : w ∈ F := hZ.mem_toFinset.mpr hw
    have hle : |w.re| + |w.im| ≤ Bz :=
      Finset.single_le_sum (fun u _ => add_nonneg (abs_nonneg u.re) (abs_nonneg u.im)) hwF
    have hBzH : Bz < H := by have := le_max_right (max |a| |b|) Bz; linarith
    exact ⟨by linarith [abs_nonneg w.im], by linarith [abs_nonneg w.re]⟩
  have hmem_top : ∀ x : ℝ, (x : ℂ) + (H : ℂ) * Complex.I ∈ Ω := by
    intro x hmem
    rcases hmem with ⟨y, _, hy⟩ | hwZ
    · have him := congrArg Complex.im hy; simp at him; linarith
    · have := (hH_Z _ hwZ).2; simp [abs_of_pos hH_pos] at this
  have hmem_bot : ∀ x : ℝ, (x : ℂ) + ((-H : ℝ) : ℂ) * Complex.I ∈ Ω := by
    intro x hmem
    rcases hmem with ⟨y, _, hy⟩ | hwZ
    · have him := congrArg Complex.im hy; simp at him; linarith
    · have := (hH_Z _ hwZ).2; simp [abs_of_pos hH_pos] at this
  have hmem_right : ∀ y : ℝ, (H : ℂ) + (y : ℂ) * Complex.I ∈ Ω := by
    intro y hmem
    rcases hmem with ⟨x, hx, hxy⟩ | hwZ
    · have hre := congrArg Complex.re hxy; simp at hre
      have hxab : |x| ≤ max |a| |b| := by
        rw [abs_le]
        exact ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, hx.1],
               by linarith [le_abs_self b, le_max_right |a| |b|, hx.2]⟩
      linarith [le_abs_self x]
    · have := (hH_Z _ hwZ).1; simp [abs_of_pos hH_pos] at this
  set p0 : ℂ := (0 : ℂ) + (H : ℂ) * Complex.I
  have hp0 : p0 ∈ Ω := by simpa [p0] using hmem_top 0
  have hjoin_top : ∀ x : ℝ, JoinedIn Ω ((x : ℂ) + (H : ℂ) * Complex.I) p0 := by
    intro x
    apply joinedIn_segment
    intro t _
    have heq : (1 - t) • ((x : ℂ) + (H : ℂ) * Complex.I) + t • p0 =
        (((1 - t) * x : ℝ) : ℂ) + (H : ℂ) * Complex.I := by
      apply Complex.ext
      · simp [p0, Complex.real_smul]
      · simp [p0, Complex.real_smul]; ring
    rw [heq]; exact hmem_top _
  have hjoin_bot : ∀ x : ℝ, JoinedIn Ω ((x : ℂ) + ((-H : ℝ) : ℂ) * Complex.I) p0 := by
    intro x
    have h1 : JoinedIn Ω ((x : ℂ) + ((-H : ℝ) : ℂ) * Complex.I) ((H : ℂ) + ((-H : ℝ) : ℂ) * Complex.I) := by
      apply joinedIn_segment; intro t _
      have heq : (1 - t) • ((x : ℂ) + ((-H : ℝ) : ℂ) * Complex.I) +
          t • ((H : ℂ) + ((-H : ℝ) : ℂ) * Complex.I) =
          (((1 - t) * x + t * H : ℝ) : ℂ) + ((-H : ℝ) : ℂ) * Complex.I := by
        apply Complex.ext
        · simp [Complex.real_smul]
        · simp [Complex.real_smul]; ring
      rw [heq]; exact hmem_bot _
    have h2 : JoinedIn Ω ((H : ℂ) + ((-H : ℝ) : ℂ) * Complex.I) ((H : ℂ) + (H : ℂ) * Complex.I) := by
      apply joinedIn_segment; intro t _
      have heq : (1 - t) • ((H : ℂ) + ((-H : ℝ) : ℂ) * Complex.I) +
          t • ((H : ℂ) + (H : ℂ) * Complex.I) =
          (H : ℂ) + ((((1 - t) * (-H) + t * H : ℝ) : ℂ)) * Complex.I := by
        apply Complex.ext
        · simp [Complex.real_smul]; ring
        · simp [Complex.real_smul]
      rw [heq]; exact hmem_right _
    exact (h1.trans h2).trans (hjoin_top H)
  have hpc : IsPathConnected Ω := by
    refine ⟨p0, hp0, fun z hz => ?_⟩
    suffices h : JoinedIn Ω z p0 from h.symm
    rcases le_or_gt 0 z.im with hz_nonneg | hz_neg
    · by_cases hEq : z.im = H
      · have hz' : z = (z.re : ℂ) + (H : ℂ) * Complex.I := by
          apply Complex.ext <;> simp [hEq]
        rw [hz']; exact hjoin_top z.re
      · obtain ⟨u, hu⟩ := exists_line_avoiding_finite hZ hH_pos hz hz_nonneg hEq
        exact (joinedIn_segment hu).trans (hjoin_top u)
    · by_cases hEq : z.im = -H
      · have hz' : z = (z.re : ℂ) + ((-H : ℝ) : ℂ) * Complex.I := by
          apply Complex.ext <;> simp [hEq]
        rw [hz']; exact hjoin_bot z.re
      · obtain ⟨u, hu⟩ := exists_line_avoiding_finite_neg hZ hH_pos hz hz_neg hEq
        exact (joinedIn_segment hu).trans (hjoin_bot u)
  exact hpc.isConnected.isPreconnected

private lemma eq_const_on_sphere_of_circleAverage_eq {f : ℂ → ℝ} {c : ℂ} {R m : ℝ} (hR : 0 < R)
    (hcont : ContinuousOn f (sphere c R))
    (hle : ∀ z ∈ sphere c R, m ≤ f z)
    (havg : Real.circleAverage f c R = m) :
    ∀ z ∈ sphere c R, f z = m := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hg_cont : Continuous (fun θ : ℝ => f (circleMap c R θ) - m) := by
    have hcm : Continuous (circleMap c R) := continuous_circleMap c R
    have hmem : ∀ θ : ℝ, circleMap c R θ ∈ sphere c R := fun θ => by
      simp [circleMap, abs_of_pos hR]
    exact (hcont.comp_continuous hcm hmem).sub continuous_const
  have hg_nonneg : ∀ θ : ℝ, 0 ≤ f (circleMap c R θ) - m := fun θ =>
    sub_nonneg.mpr (hle _ (by simp [circleMap, abs_of_pos hR]))
  have hg_int0 : ∫ θ in (0 : ℝ)..(2 * Real.pi), (f (circleMap c R θ) - m) = 0 := by
    have hi1 : IntervalIntegrable (fun θ => f (circleMap c R θ)) volume 0 (2 * Real.pi) :=
      (hcont.comp_continuous (continuous_circleMap c R) fun θ => by
        simp [circleMap, abs_of_pos hR]).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub hi1 intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    rw [Real.circleAverage_def, smul_eq_mul] at havg
    have hmul := congrArg (fun x => (2 * Real.pi) * x) havg
    rw [mul_inv_cancel_left₀ h2pi.ne'] at hmul
    linarith
  have hg_zero : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), f (circleMap c R θ) - m = 0 := by
    intro θ0 hθ0
    by_contra hne
    have hpos : 0 < f (circleMap c R θ0) - m := lt_of_le_of_ne (hg_nonneg θ0) (Ne.symm hne)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hg_cont.continuousAt (x := θ0))
      ((f (circleMap c R θ0) - m) / 2) (half_pos hpos)
    let lo := max 0 (θ0 - δ / 2)
    let hi := min (2 * Real.pi) (θ0 + δ / 2)
    have hlo_lt_hi : lo < hi := by
      simp only [lo, hi, max_lt_iff, lt_min_iff]
      refine ⟨⟨h2pi, by linarith [hθ0.1, hθ0.2]⟩, ⟨by linarith [hθ0.1, hθ0.2], by linarith⟩⟩
    have hsub : Icc lo hi ⊆ Icc (0 : ℝ) (2 * Real.pi) := fun θ hθ =>
      ⟨(le_max_left _ _).trans hθ.1, hθ.2.trans (min_le_left _ _)⟩
    have hlow_on : ∀ θ ∈ Icc lo hi, (f (circleMap c R θ0) - m) / 2 ≤ f (circleMap c R θ) - m := by
      intro θ hθ
      have hdist : dist θ θ0 < δ := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [le_max_right (0 : ℝ) (θ0 - δ / 2), hθ.1],
               by linarith [min_le_right (2 * Real.pi) (θ0 + δ / 2), hθ.2]⟩
      have hlt := hδ hdist
      rw [Real.dist_eq, abs_lt] at hlt
      linarith [hlt.1]
    have hi_g : IntervalIntegrable (fun θ => f (circleMap c R θ) - m) volume 0 (2 * Real.pi) :=
      hg_cont.intervalIntegrable _ _
    have h0_lo : 0 ≤ ∫ θ in (0 : ℝ)..lo, (f (circleMap c R θ) - m) :=
      intervalIntegral.integral_nonneg (le_max_left _ _) fun θ _ => hg_nonneg θ
    have hhi_2pi : 0 ≤ ∫ θ in hi..(2 * Real.pi), (f (circleMap c R θ) - m) :=
      intervalIntegral.integral_nonneg (min_le_left _ _) fun θ _ => hg_nonneg θ
    have hmid_pos : 0 < ∫ θ in lo..hi, (f (circleMap c R θ) - m) := by
      have h1 : ∫ θ in lo..hi, ((f (circleMap c R θ0) - m) / 2) ≤
          ∫ θ in lo..hi, (f (circleMap c R θ) - m) :=
        intervalIntegral.integral_mono_on hlo_lt_hi.le intervalIntegrable_const
          (hg_cont.intervalIntegrable _ _) hlow_on
      rw [intervalIntegral.integral_const, smul_eq_mul] at h1
      have hprod : 0 < (hi - lo) * ((f (circleMap c R θ0) - m) / 2) :=
        mul_pos (sub_pos.mpr hlo_lt_hi) (half_pos hpos)
      linarith
    have hsplit1 : (∫ θ in (0 : ℝ)..lo, (f (circleMap c R θ) - m)) +
        (∫ θ in lo..hi, (f (circleMap c R θ) - m)) =
        ∫ θ in (0 : ℝ)..hi, (f (circleMap c R θ) - m) :=
      intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)
    have hsplit2 : (∫ θ in (0 : ℝ)..hi, (f (circleMap c R θ) - m)) +
        (∫ θ in hi..(2 * Real.pi), (f (circleMap c R θ) - m)) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), (f (circleMap c R θ) - m) :=
      intervalIntegral.integral_add_adjacent_intervals
        (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)
    linarith
  intro z hz
  have hnorm : ‖z - c‖ = R := by simpa [mem_sphere_iff_norm] using hz
  set θ := Complex.arg (z - c)
  have hθ_mem : (if 0 ≤ θ then θ else θ + 2 * Real.pi) ∈ Icc (0 : ℝ) (2 * Real.pi) := by
    have harg := Complex.neg_pi_lt_arg (z - c)
    have harg2 := Complex.arg_le_pi (z - c)
    split_ifs with h
    · exact ⟨h, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
  have hcm_eq : circleMap c R (if 0 ≤ θ then θ else θ + 2 * Real.pi) = z := by
    have hexp : Complex.exp ((if 0 ≤ θ then θ else θ + 2 * Real.pi) * Complex.I) =
        Complex.exp (θ * Complex.I) := by
      split_ifs
      · rfl
      · push_cast; rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    have hre := Complex.norm_mul_exp_arg_mul_I (z - c)
    rw [circleMap, hexp, ← hnorm]
    calc c + ↑‖z - c‖ * Complex.exp (↑θ * Complex.I) = c + (z - c) := by rw [hre]
      _ = z := add_sub_cancel c z
  have h0 := hg_zero _ hθ_mem
  rw [hcm_eq] at h0
  linarith

theorem minPrinciple_proof : MinPrinciple := by
  intro a b hab μ hprob hsupp hUcont m Q w hQ hwnonneg hdeg_lt hOnIcc z hQz
  let Jpos : Finset (Fin m) := Finset.univ.filter (fun j => 0 < w j)
  have hsum_eq : ∀ u : ℂ,
      (∑ j : Fin m, w j * Real.log ‖(toC (Q j)).eval u‖) =
      ∑ j ∈ Jpos, w j * Real.log ‖(toC (Q j)).eval u‖ := by
    intro u
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => 0 < w j)]
    have hzero : (∑ j ∈ Finset.univ.filter (fun j => ¬ 0 < w j),
        w j * Real.log ‖(toC (Q j)).eval u‖) = 0 := by
      apply Finset.sum_eq_zero; intro j hj
      have hle : w j ≤ 0 := not_lt.mp (Finset.mem_filter.mp hj).2
      have hw0 : w j = 0 := le_antisymm hle (hwnonneg j)
      rw [hw0, zero_mul]
    rw [hzero, add_zero]
  have hdeg_pos : ∑ j ∈ Jpos, w j * ((Q j).natDegree : ℝ) < 1 := by
    have heq : (∑ j : Fin m, w j * ((Q j).natDegree : ℝ)) =
        ∑ j ∈ Jpos, w j * ((Q j).natDegree : ℝ) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => 0 < w j)]
      have h0 : (∑ j ∈ Finset.univ.filter (fun j => ¬ 0 < w j),
          w j * ((Q j).natDegree : ℝ)) = 0 := by
        apply Finset.sum_eq_zero; intro j hj
        have hw0 : w j = 0 := le_antisymm (not_lt.mp (Finset.mem_filter.mp hj).2) (hwnonneg j)
        rw [hw0, zero_mul]
      rw [h0, add_zero]
    linarith
  let Z : Set ℂ := ⋃ j ∈ Jpos, ((toC (Q j)).roots.toFinset : Set ℂ)
  have hZ_fin : Z.Finite := Jpos.finite_toSet.biUnion fun j _ => (toC (Q j)).roots.toFinset.finite_toSet
  let f : ℂ → ℝ := fun u =>
    (∫ y, Real.log ‖u - (y : ℂ)‖ ∂μ) - ∑ j ∈ Jpos, w j * Real.log ‖(toC (Q j)).eval u‖
  rw [hsum_eq z]
  change 0 ≤ f z
  have hz_notZ : z ∉ Z := by
    intro hzZ
    simp only [Z, mem_iUnion, Finset.mem_coe, Multiset.mem_toFinset] at hzZ
    obtain ⟨j, _, hjr⟩ := hzZ
    exact hQz j ((mem_roots (toC_ne_zero (hQ j))).mp hjr)
  have hf_cont : ContinuousOn f Zᶜ := by
    refine hUcont.continuousOn.sub (continuousOn_finsetSum Jpos fun j hj => ?_)
    refine continuousOn_const.mul ?_
    intro u hu
    have hne : (toC (Q j)).eval u ≠ 0 := by
      intro h0
      apply hu
      simp only [Z, mem_iUnion, Finset.mem_coe, Multiset.mem_toFinset]
      exact ⟨j, hj, (mem_roots (toC_ne_zero (hQ j))).mpr h0⟩
    exact ((toC (Q j)).continuous.continuousAt.norm.log (norm_ne_zero_iff.mpr hne)).continuousWithinAt
  have hf_on_Icc : ∀ x : ℝ, a ≤ x → x ≤ b → (x : ℂ) ∉ Z → 0 ≤ f x := by
    intro x hax hxb hxZ
    let Zall : Set ℝ := ⋃ j : Fin m, {t : ℝ | evalR (Q j) t = 0}
    have hZall_fin : Zall.Finite := Set.finite_iUnion fun j => by
      have hne : (Q j).map (Int.castRingHom ℝ) ≠ 0 :=
        (Polynomial.map_ne_zero_iff (Int.castRingHom ℝ).injective_int).mpr (hQ j)
      exact ((Q j).map (Int.castRingHom ℝ)).roots.toFinset.finite_toSet.subset fun t ht => by
        simp only [mem_ofPred_eq, Finset.mem_coe, Multiset.mem_toFinset, mem_roots hne, IsRoot.def] at ht ⊢
        exact ht
    have hseq : ∀ n : ℕ, ∃ t ∈ Icc a b, t ∉ Zall ∧ |t - x| < 1 / (n + 1 : ℝ) := by
      intro n
      let ε : ℝ := min ((b - a) / 2) (1 / (n + 1 : ℝ))
      have hε : 0 < ε := lt_min (by linarith) (by positivity)
      let lo := max a (x - ε / 2)
      let hi := min b (x + ε / 2)
      have hlt : lo < hi := by
        simp only [lo, hi, max_lt_iff, lt_min_iff]
        exact ⟨⟨hab, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      obtain ⟨t, htI, htnot⟩ := ((Set.Ioo_infinite hlt).sdiff hZall_fin).nonempty
      refine ⟨t, ⟨(le_max_left _ _).trans htI.1.le, htI.2.le.trans (min_le_left _ _)⟩, htnot, ?_⟩
      rw [abs_lt]
      have hε2 : ε ≤ 1 / (n + 1 : ℝ) := min_le_right _ _
      exact ⟨by linarith [le_max_right a (x - ε / 2), htI.1],
             by linarith [min_le_right b (x + ε / 2), htI.2]⟩
    choose t htI htnot htdist using hseq
    have ht_tend : Tendsto (fun n => (t n : ℂ)) atTop (𝓝 (x : ℂ)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun n hn => ?_⟩
      rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have hle : (1 : ℝ) / (n + 1 : ℝ) ≤ 1 / (N + 1 : ℝ) := by
        gcongr
      exact (htdist n).trans (hle.trans_lt hN)
    have hf_nonneg_n : ∀ n, 0 ≤ f (t n) := by
      intro n
      have hne_all : ∀ j, evalR (Q j) (t n) ≠ 0 := fun j h0 =>
        htnot n (mem_iUnion.mpr ⟨j, h0⟩)
      have h1 := hOnIcc (t n) (htI n).1 (htI n).2 hne_all
      have hUeq : (∫ y, Real.log ‖(t n : ℂ) - (y : ℂ)‖ ∂μ) = ∫ y, Real.log |t n - y| ∂μ := by
        congr 1; ext y; rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have hQeq : ∀ j : Fin m, Real.log ‖(toC (Q j)).eval (t n : ℂ)‖ = Real.log |evalR (Q j) (t n)| := by
        intro j
        have hev : (toC (Q j)).eval (t n : ℂ) = ((evalR (Q j) (t n) : ℝ) : ℂ) := by
          unfold evalR toC
          have hhom : Int.castRingHom ℂ = Complex.ofRealHom.comp (Int.castRingHom ℝ) := by
            ext; simp
          rw [hhom, ← Polynomial.map_map]
          exact Polynomial.eval_map_apply (f := Complex.ofRealHom) (p := (Q j).map (Int.castRingHom ℝ)) (x := t n)
        rw [hev, Complex.norm_real, Real.norm_eq_abs]
      dsimp only [f]
      rw [← hsum_eq (t n : ℂ), hUeq]
      simp_rw [hQeq]
      exact h1
    have hf_cont_at : ContinuousAt f (x : ℂ) :=
      hf_cont.continuousAt (hZ_fin.isClosed.isOpen_compl.mem_nhds hxZ)
    exact ge_of_tendsto (hf_cont_at.tendsto.comp ht_tend) (Eventually.of_forall hf_nonneg_n)
  have hgrowth : ∃ R : ℝ, max |a| |b| + 1 < R ∧ ‖z‖ < R ∧
      ∀ u : ℂ, R ≤ ‖u‖ → u ∉ Z → 0 ≤ f u := by
    let M0 : ℝ := max |a| |b| + 1
    let Mr : ℝ := M0 + ∑ j ∈ Jpos, ∑ α ∈ (toC (Q j)).roots.toFinset, ‖α‖
    have hMr_ge_M0 : M0 ≤ Mr := by
      have : 0 ≤ ∑ j ∈ Jpos, ∑ α ∈ (toC (Q j)).roots.toFinset, ‖α‖ :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
      linarith
    have hMr_pos : 0 < Mr := by
      have : 0 ≤ max |a| |b| := le_trans (abs_nonneg a) (le_max_left _ _)
      linarith
    let Cpoly : ℝ := ∑ j ∈ Jpos, w j * (|Real.log ‖(toC (Q j)).leadingCoeff‖| + ((Q j).natDegree : ℝ) * Real.log 2)
    let gap : ℝ := 1 - ∑ j ∈ Jpos, w j * ((Q j).natDegree : ℝ)
    have hgap : 0 < gap := sub_pos.mpr hdeg_pos
    let R0 : ℝ := max (max (2 * Mr + 2) (‖z‖ + 1)) (Real.exp ((Cpoly + Real.log 2 + 1) / gap) + 1)
    refine ⟨R0, ?_, ?_, ?_⟩
    · have h1 : 2 * Mr + 2 ≤ R0 := le_trans (le_max_left _ _) (le_max_left _ _)
      linarith
    · have h1 : ‖z‖ + 1 ≤ R0 := le_trans (le_max_right _ _) (le_max_left _ _)
      linarith
    · intro u huR huZ
      have hu_ge_2Mr : 2 * Mr ≤ ‖u‖ := by
        have : 2 * Mr + 2 ≤ R0 := le_trans (le_max_left _ _) (le_max_left _ _)
        linarith
      have hu_pos : 0 < ‖u‖ := by linarith
      have hU_lo : Real.log (‖u‖ / 2) ≤ ∫ y, Real.log ‖u - (y : ℂ)‖ ∂μ := by
        have hconst : ∫ _ : ℝ, Real.log (‖u‖ / 2) ∂μ = Real.log (‖u‖ / 2) := by
          simp
        rw [← hconst]
        have hint_U : Integrable (fun y : ℝ => Real.log ‖u - (y : ℂ)‖) μ := by
          have hne_y : ∀ y ∈ Icc a b, u - (y : ℂ) ≠ 0 := by
            intro y hy h0
            have huy : u = (y : ℂ) := sub_eq_zero.mp h0
            have hy_le : ‖(y : ℂ)‖ ≤ M0 := by
              rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
              exact ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, hy.1],
                     by linarith [le_abs_self b, le_max_right |a| |b|, hy.2]⟩
            rw [huy] at hu_ge_2Mr; linarith
          obtain ⟨Mu, hMu⟩ := isCompact_Icc.exists_bound_of_continuousOn
            (fun y hy => ((continuous_const.sub Complex.continuous_ofReal).norm.continuousAt.log
              (norm_ne_zero_iff.mpr (hne_y y hy))).continuousWithinAt)
          have hae_supp : ∀ᵐ y ∂μ, y ∈ Icc a b := mem_ae_iff.mpr hsupp
          exact Integrable.of_bound
            ((Real.measurable_log.comp continuous_norm.measurable).comp
              (continuous_const.sub Complex.continuous_ofReal).measurable).aestronglyMeasurable
            Mu (hae_supp.mono fun y hy => hMu y hy)
        have hae_supp : ∀ᵐ y ∂μ, y ∈ Icc a b := mem_ae_iff.mpr hsupp
        refine MeasureTheory.integral_mono_ae (integrable_const _) hint_U
          (hae_supp.mono fun y hy => ?_)
        have hy_le : ‖(y : ℂ)‖ ≤ Mr := by
          have : ‖(y : ℂ)‖ ≤ M0 := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
            exact ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, hy.1],
                   by linarith [le_abs_self b, le_max_right |a| |b|, hy.2]⟩
          linarith
        have hsub : ‖u‖ / 2 ≤ ‖u - (y : ℂ)‖ := by
          have := norm_sub_norm_le u (y : ℂ)
          linarith
        exact Real.log_le_log (half_pos hu_pos) hsub
      have hQ_hi : ∀ j ∈ Jpos, Real.log ‖(toC (Q j)).eval u‖ ≤
          |Real.log ‖(toC (Q j)).leadingCoeff‖| + ((Q j).natDegree : ℝ) * Real.log (2 * ‖u‖) := by
        intro j hj
        have hne_r : ∀ α ∈ (toC (Q j)).roots, u - α ≠ 0 := by
          intro α hα h0
          apply huZ
          simp only [Z, mem_iUnion, Finset.mem_coe, Multiset.mem_toFinset]
          exact ⟨j, hj, (sub_eq_zero.mp h0) ▸ hα⟩
        rw [log_norm_eval_eq_sum_roots (Q j) (hQ j) u hne_r]
        have h1 : Real.log ‖(toC (Q j)).leadingCoeff‖ ≤ |Real.log ‖(toC (Q j)).leadingCoeff‖| :=
          le_abs_self _
        have h2 : ((toC (Q j)).roots.map (fun α => Real.log ‖u - α‖)).sum ≤
            ((Q j).natDegree : ℝ) * Real.log (2 * ‖u‖) := by
          have hcard : (((toC (Q j)).roots.map (fun α => Real.log ‖u - α‖)).card : ℝ) =
              ((Q j).natDegree : ℝ) := by
            rw [Multiset.card_map, card_roots_toC]
          have hle_each : ∀ x ∈ (toC (Q j)).roots.map (fun α => Real.log ‖u - α‖),
              x ≤ Real.log (2 * ‖u‖) := by
            intro x hx
            rw [Multiset.mem_map] at hx
            obtain ⟨α, hα, rfl⟩ := hx
            have hα_le : ‖α‖ ≤ Mr := by
              have h1' : ‖α‖ ≤ ∑ β ∈ (toC (Q j)).roots.toFinset, ‖β‖ :=
                Finset.single_le_sum (fun β _ => norm_nonneg β) (Multiset.mem_toFinset.mpr hα)
              have h2' : (∑ β ∈ (toC (Q j)).roots.toFinset, ‖β‖) ≤
                  ∑ j' ∈ Jpos, ∑ β ∈ (toC (Q j')).roots.toFinset, ‖β‖ :=
                Finset.single_le_sum (f := fun j' => ∑ β ∈ (toC (Q j')).roots.toFinset, ‖β‖)
                  (fun j' _ => Finset.sum_nonneg fun β _ => norm_nonneg β) hj
              have hM0_nn : 0 ≤ M0 := by
                have := abs_nonneg a; have := le_max_left |a| |b|; linarith
              linarith
            have htri : ‖u - α‖ ≤ 2 * ‖u‖ := by
              calc ‖u - α‖ ≤ ‖u‖ + ‖α‖ := norm_sub_le u α
                _ ≤ ‖u‖ + Mr := by linarith
                _ ≤ 2 * ‖u‖ := by linarith
            exact Real.log_le_log (norm_pos_iff.mpr (hne_r α hα)) htri
          have hsum_le := Multiset.sum_le_card_nsmul ((toC (Q j)).roots.map (fun α => Real.log ‖u - α‖))
            (Real.log (2 * ‖u‖)) hle_each
          rw [nsmul_eq_mul, hcard] at hsum_le
          exact hsum_le
        linarith
      have hsum_hi : (∑ j ∈ Jpos, w j * Real.log ‖(toC (Q j)).eval u‖) ≤
          Cpoly + (∑ j ∈ Jpos, w j * ((Q j).natDegree : ℝ)) * Real.log ‖u‖ := by
        calc (∑ j ∈ Jpos, w j * Real.log ‖(toC (Q j)).eval u‖)
            ≤ ∑ j ∈ Jpos, w j * (|Real.log ‖(toC (Q j)).leadingCoeff‖| +
                ((Q j).natDegree : ℝ) * Real.log (2 * ‖u‖)) :=
              Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hQ_hi j hj) (hwnonneg j)
          _ = Cpoly + (∑ j ∈ Jpos, w j * ((Q j).natDegree : ℝ)) * Real.log ‖u‖ := by
              have hlog2u : Real.log (2 * ‖u‖) = Real.log 2 + Real.log ‖u‖ :=
                Real.log_mul two_ne_zero hu_pos.ne'
              simp_rw [hlog2u, Cpoly, Finset.sum_mul, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ => by ring
      have hlog_div : Real.log (‖u‖ / 2) = Real.log ‖u‖ - Real.log 2 :=
        Real.log_div hu_pos.ne' two_ne_zero
      have hlog_u_big : (Cpoly + Real.log 2 + 1) / gap ≤ Real.log ‖u‖ := by
        have hexp_le : Real.exp ((Cpoly + Real.log 2 + 1) / gap) ≤ ‖u‖ := by
          have : Real.exp ((Cpoly + Real.log 2 + 1) / gap) + 1 ≤ R0 := le_max_right _ _
          linarith
        rw [← Real.log_exp ((Cpoly + Real.log 2 + 1) / gap)]
        exact Real.log_le_log (Real.exp_pos _) hexp_le
      have hgap_mul : Cpoly + Real.log 2 + 1 ≤ gap * Real.log ‖u‖ := by
        have := (div_le_iff₀ hgap).mp hlog_u_big
        linarith
      dsimp only [f]
      have hgap_def : gap * Real.log ‖u‖ =
          Real.log ‖u‖ - (∑ j ∈ Jpos, w j * ((Q j).natDegree : ℝ)) * Real.log ‖u‖ := by
        dsimp only [gap]; ring
      linarith
  obtain ⟨R, hR_ab, hz_lt_R, hR_nonneg⟩ := hgrowth
  have hblowup_one : ∀ α ∈ Z, ∃ δ > 0, ∀ u ∈ ball α δ, u ∉ Z → 0 ≤ f u := by
    intro α hα
    simp only [Z, mem_iUnion, Finset.mem_coe, Multiset.mem_toFinset] at hα
    obtain ⟨j0, hj0, hα0⟩ := hα
    have hw0_pos : 0 < w j0 := (Finset.mem_filter.mp hj0).2
    obtain ⟨MU, hMU⟩ := (isCompact_closedBall α 1).exists_bound_of_continuousOn hUcont.continuousOn
    let g_other : ℂ → ℝ := fun u =>
      ∑ j ∈ Jpos.erase j0, w j * Real.log (max 1 ‖(toC (Q j)).eval u‖)
    have hg_cont : Continuous g_other :=
      continuous_finsetSum _ fun j _ =>
        continuous_const.mul ((continuous_const.max (toC (Q j)).continuous.norm).log
          fun u => (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne')
    obtain ⟨MG, hMG⟩ := (isCompact_closedBall α 1).exists_bound_of_continuousOn hg_cont.continuousOn
    let thresh : ℝ := Real.exp (-((MU + MG + 1) / w j0))
    have hthresh : 0 < thresh := Real.exp_pos _
    have hev0 : (toC (Q j0)).eval α = 0 := (mem_roots (toC_ne_zero (hQ j0))).mp hα0
    obtain ⟨δ0, hδ0_pos, hδ0⟩ := Metric.continuousAt_iff.mp (toC (Q j0)).continuous.continuousAt thresh hthresh
    refine ⟨min 1 δ0, lt_min zero_lt_one hδ0_pos, fun u hu huZ => ?_⟩
    have hu_cb : u ∈ closedBall α 1 := by
      rw [mem_closedBall]; exact (mem_ball.mp hu).le.trans (min_le_left _ _)
    have hu_U : -MU ≤ ∫ y, Real.log ‖u - (y : ℂ)‖ ∂μ := by
      have := hMU u hu_cb; rw [Real.norm_eq_abs, abs_le] at this; exact this.1
    have hu_other : (∑ j ∈ Jpos.erase j0, w j * Real.log ‖(toC (Q j)).eval u‖) ≤ MG := by
      have h1 : (∑ j ∈ Jpos.erase j0, w j * Real.log ‖(toC (Q j)).eval u‖) ≤ g_other u := by
        apply Finset.sum_le_sum; intro j hj
        have hne : (toC (Q j)).eval u ≠ 0 := by
          intro h0; apply huZ
          simp only [Z, mem_iUnion, Finset.mem_coe, Multiset.mem_toFinset]
          exact ⟨j, Finset.mem_of_mem_erase hj, (mem_roots (toC_ne_zero (hQ j))).mpr h0⟩
        exact mul_le_mul_of_nonneg_left
          (Real.log_le_log (norm_pos_iff.mpr hne) (le_max_right _ _)) (hwnonneg j)
      have h2 := hMG u hu_cb; rw [Real.norm_eq_abs, abs_le] at h2; linarith
    have hu_j0_ne : (toC (Q j0)).eval u ≠ 0 := by
      intro h0; apply huZ
      simp only [Z, mem_iUnion, Finset.mem_coe, Multiset.mem_toFinset]
      exact ⟨j0, hj0, (mem_roots (toC_ne_zero (hQ j0))).mpr h0⟩
    have hu_j0_lt : ‖(toC (Q j0)).eval u‖ < thresh := by
      have hlt := hδ0 ((mem_ball.mp hu).trans_le (min_le_right _ _))
      simpa [Complex.dist_eq, hev0] using hlt
    have hu_j0_log : Real.log ‖(toC (Q j0)).eval u‖ ≤ -((MU + MG + 1) / w j0) := by
      have := Real.log_le_log (norm_pos_iff.mpr hu_j0_ne) hu_j0_lt.le
      rwa [Real.log_exp] at this
    have hw_j0_mul : w j0 * Real.log ‖(toC (Q j0)).eval u‖ ≤ -(MU + MG + 1) := by
      have := mul_le_mul_of_nonneg_left hu_j0_log hw0_pos.le
      rwa [mul_neg, mul_div_cancel₀ _ hw0_pos.ne'] at this
    dsimp only [f]
    rw [← Finset.add_sum_erase _ _ hj0]
    linarith
  have hblowup : ∃ δ > 0, ∀ α ∈ Z, ∀ u ∈ ball α δ, u ∉ Z → 0 ≤ f u := by
    classical
    choose δf hδf_pos hδf using fun α : hZ_fin.toFinset => hblowup_one α.1 (hZ_fin.mem_toFinset.mp α.2)
    by_cases hne : hZ_fin.toFinset.Nonempty
    · let δ := hZ_fin.toFinset.attach.inf' (Finset.attach_nonempty_iff.mpr hne) δf
      have hδ_pos : 0 < δ := (Finset.lt_inf'_iff _).mpr fun α _ => hδf_pos α
      refine ⟨δ, hδ_pos, fun α hα u hu huZ => ?_⟩
      let α' : hZ_fin.toFinset := ⟨α, hZ_fin.mem_toFinset.mpr hα⟩
      have hle : δ ≤ δf α' := Finset.inf'_le _ (Finset.mem_attach _ α')
      exact hδf α' u (Metric.ball_subset_ball hle hu) huZ
    · refine ⟨1, zero_lt_one, fun α hα => False.elim (hne ⟨α, hZ_fin.mem_toFinset.mpr hα⟩)⟩
  obtain ⟨δ, hδ_pos, hδ_nonneg⟩ := hblowup
  by_contra hlt_zero
  push Not at hlt_zero
  let Uopen : Set ℂ := ⋃ α ∈ Z, ball α δ
  have hUopen : IsOpen Uopen := isOpen_biUnion fun _ _ => isOpen_ball
  let K : Set ℂ := closedBall (0 : ℂ) R \ Uopen
  have hK_comp : IsCompact K := (isCompact_closedBall 0 R).diff hUopen
  have hK_sub_Zc : K ⊆ Zᶜ := by
    intro u hu huZ
    exact hu.2 (mem_iUnion₂.mpr ⟨u, huZ, mem_ball_self hδ_pos⟩)
  have hz_mem_K : z ∈ K := by
    refine ⟨mem_closedBall_zero_iff.mpr hz_lt_R.le, fun hzU => ?_⟩
    simp only [Uopen, mem_iUnion] at hzU
    obtain ⟨α, hα, hball⟩ := hzU
    linarith [hδ_nonneg α hα z hball hz_notZ]
  obtain ⟨z0, hz0K, hz0_min⟩ := hK_comp.exists_isMinOn ⟨z, hz_mem_K⟩ (hf_cont.mono hK_sub_Zc)
  have hf_z0_neg : f z0 < 0 := lt_of_le_of_lt (hz0_min hz_mem_K) hlt_zero
  have hf_z0_le_all : ∀ u : ℂ, u ∉ Z → f z0 ≤ f u := by
    intro u huZ
    by_cases huR : R ≤ ‖u‖
    · exact hf_z0_neg.le.trans (hR_nonneg u huR huZ)
    · by_cases huU : u ∈ Uopen
      · simp only [Uopen, mem_iUnion] at huU
        obtain ⟨α, hα, hball⟩ := huU
        exact hf_z0_neg.le.trans (hδ_nonneg α hα u hball huZ)
      · exact hz0_min ⟨mem_closedBall_zero_iff.mpr (le_of_not_ge huR), huU⟩
  let Ω : Set ℂ := (Complex.ofReal '' Icc a b ∪ Z)ᶜ
  have hz0_notZ : z0 ∉ Z := hK_sub_Zc hz0K
  have hz0_mem_Ω : z0 ∈ Ω := by
    intro hmem
    rcases hmem with ⟨x, hx, rfl⟩ | hZ0
    · linarith [hf_on_Icc x hx.1 hx.2 hz0_notZ]
    · exact hz0_notZ hZ0
  let S : Set ℂ := {u ∈ Ω | f u = f z0}
  have hΩ_open : IsOpen Ω := ((isCompact_Icc.image Complex.continuous_ofReal).isClosed.union hZ_fin.isClosed).isOpen_compl
  have hS_open : IsOpen S := by
    rw [Metric.isOpen_iff]
    intro u huS
    have huΩ : u ∈ Ω := huS.1
    obtain ⟨r0, hr0_pos, hr0_sub⟩ := Metric.isOpen_iff.mp hΩ_open u huΩ
    refine ⟨r0, hr0_pos, fun v hv => ?_⟩
    have hvΩ : v ∈ Ω := hr0_sub hv
    refine ⟨hvΩ, ?_⟩
    by_cases hvu : v = u
    · rw [hvu]; exact huS.2
    · set r := dist v u
      have hr_pos : 0 < r := dist_pos.mpr hvu
      have hr_lt : r < r0 := mem_ball.mp hv
      have hsph_sub : sphere u r ⊆ Ω := fun w hw =>
        hr0_sub (mem_ball.mpr (by rw [mem_sphere.mp hw]; exact hr_lt))
      have hdist_Icc : ∀ y ∈ Icc a b, r < ‖u - (y : ℂ)‖ := by
        intro y hy
        have hnot : (y : ℂ) ∉ ball u r0 := fun h => hr0_sub h (Or.inl ⟨y, hy, rfl⟩)
        rw [mem_ball, not_lt, dist_comm, Complex.dist_eq] at hnot
        linarith
      have hdist_Q : ∀ j ∈ Jpos, ∀ α ∈ (toC (Q j)).roots, r < ‖u - α‖ := by
        intro j hj α hα
        have hnot : α ∉ ball u r0 := fun h =>
          hr0_sub h (Or.inr (mem_iUnion₂.mpr ⟨j, hj, Multiset.mem_toFinset.mpr hα⟩))
        rw [mem_ball, not_lt, dist_comm, Complex.dist_eq] at hnot
        linarith
      have havg_U : Real.circleAverage (fun w => ∫ y, Real.log ‖w - (y : ℂ)‖ ∂μ) u r =
          ∫ y, Real.log ‖u - (y : ℂ)‖ ∂μ :=
        circleAverage_logPot_eq μ hsupp u hr_pos hdist_Icc
      have hci_U : CircleIntegrable (fun w => ∫ y, Real.log ‖w - (y : ℂ)‖ ∂μ) u r :=
        hUcont.continuousOn.circleIntegrable'
      have hci_Q : ∀ j ∈ Jpos, CircleIntegrable (fun ζ => w j * Real.log ‖(toC (Q j)).eval ζ‖) u r := by
        intro j hj
        have hcont_j : ContinuousOn (fun ζ => w j * Real.log ‖(toC (Q j)).eval ζ‖) (sphere u |r|) := by
          rw [abs_of_pos hr_pos]
          refine continuousOn_const.mul fun ζ hζ => ?_
          have hne : (toC (Q j)).eval ζ ≠ 0 := by
            intro h0
            exact hsph_sub hζ (Or.inr (mem_iUnion₂.mpr ⟨j, hj, Multiset.mem_toFinset.mpr ((mem_roots (toC_ne_zero (hQ j))).mpr h0)⟩))
          exact ((toC (Q j)).continuous.continuousAt.norm.log (norm_ne_zero_iff.mpr hne)).continuousWithinAt
        exact hcont_j.circleIntegrable'
      have havg_f : Real.circleAverage f u r = f u := by
        dsimp only [f]
        have hci_sum : CircleIntegrable (fun ζ => ∑ j ∈ Jpos, w j * Real.log ‖(toC (Q j)).eval ζ‖) u r :=
          CircleIntegrable.fun_sum Jpos hci_Q
        rw [Real.circleAverage_fun_sub hci_U hci_sum, havg_U, Real.circleAverage_fun_sum hci_Q]
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        have hsmul : Real.circleAverage (fun ζ => w j * Real.log ‖(toC (Q j)).eval ζ‖) u r =
            w j * Real.circleAverage (fun ζ => Real.log ‖(toC (Q j)).eval ζ‖) u r := by
          simpa [smul_eq_mul] using
            Real.circleAverage_fun_smul (f := fun ζ => Real.log ‖(toC (Q j)).eval ζ‖) (a := w j) (c := u) (R := r)
        rw [hsmul, circleAverage_log_norm_eval_eq (Q j) (hQ j) u hr_pos (hdist_Q j hj)]
      have havg_eq : Real.circleAverage f u r = f z0 := havg_f.trans huS.2
      have hf_cont_sph : ContinuousOn f (sphere u r) :=
        hf_cont.mono (fun w hw => fun hwZ => hsph_sub hw (Or.inr hwZ))
      have hf_le_sph : ∀ w ∈ sphere u r, f z0 ≤ f w := fun w hw =>
        hf_z0_le_all w (fun hwZ => hsph_sub hw (Or.inr hwZ))
      exact eq_const_on_sphere_of_circleAverage_eq hr_pos hf_cont_sph hf_le_sph havg_eq v
        (mem_sphere.mpr rfl)
  have hS_closed_in : ∀ u ∈ Ω, u ∉ S → ∃ r > 0, ball u r ∩ Ω ⊆ Sᶜ := by
    intro u huΩ huNotS
    have hne : f u ≠ f z0 := fun h => huNotS ⟨huΩ, h⟩
    have hgt : f z0 < f u := lt_of_le_of_ne (hf_z0_le_all u fun h => huΩ (Or.inr h)) (Ne.symm hne)
    have hf_at : ContinuousAt f u :=
      hf_cont.continuousAt (hZ_fin.isClosed.isOpen_compl.mem_nhds fun h => huΩ (Or.inr h))
    obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp hf_at ((f u - f z0) / 2) (half_pos (sub_pos.mpr hgt))
    refine ⟨r, hr_pos, fun v hv hvS => ?_⟩
    have hlt := hr (mem_ball.mp hv.1)
    rw [Real.dist_eq, abs_lt, hvS.2] at hlt
    linarith [hlt.1]
  have hSc_open : IsOpen (Ω \ S) := by
    rw [Metric.isOpen_iff]
    intro u hu
    obtain ⟨r1, hr1, hsub1⟩ := Metric.isOpen_iff.mp hΩ_open u hu.1
    obtain ⟨r2, hr2, hsub2⟩ := hS_closed_in u hu.1 hu.2
    refine ⟨min r1 r2, lt_min hr1 hr2, fun v hv => ?_⟩
    have hvΩ : v ∈ Ω := hsub1 (Metric.ball_subset_ball (min_le_left _ _) hv)
    exact ⟨hvΩ, hsub2 ⟨Metric.ball_subset_ball (min_le_right _ _) hv, hvΩ⟩⟩
  have hpre : IsPreconnected Ω := isPreconnected_compl_Icc_union_finite a b hZ_fin
  have hΩ_sub_S : Ω ⊆ S := by
    by_contra hnot
    rw [Set.not_subset] at hnot
    obtain ⟨u1, hu1Ω, hu1NotS⟩ := hnot
    have hcov : Ω ⊆ S ∪ (Ω \ S) := fun u hu => by
      by_cases h : u ∈ S; exact Or.inl h; exact Or.inr ⟨hu, h⟩
    obtain ⟨w, hwΩ, hw1, hw2⟩ := hpre S (Ω \ S) hS_open hSc_open hcov ⟨z0, hz0_mem_Ω, hz0_mem_Ω, rfl⟩
      ⟨u1, hu1Ω, hu1Ω, hu1NotS⟩
    exact hw2.2 hw1
  obtain ⟨y_far, hy_pos, hy_not⟩ : ∃ y : ℝ, 0 < y ∧ ((R + 1 : ℝ) : ℂ) + (y : ℂ) * Complex.I ∉ Z := by
    have hinf : (Set.Ioi (0 : ℝ)).Infinite := Set.Ioi_infinite 0
    have hbad : {y : ℝ | ((R + 1 : ℝ) : ℂ) + (y : ℂ) * Complex.I ∈ Z}.Finite :=
      (hZ_fin.image Complex.im).subset fun y hy => ⟨_, hy, by simp⟩
    obtain ⟨y, hy1, hy2⟩ := (hinf.sdiff hbad).nonempty
    exact ⟨y, hy1, hy2⟩
  set u_big : ℂ := ((R + 1 : ℝ) : ℂ) + (y_far : ℂ) * Complex.I
  have hu_big_Ω : u_big ∈ Ω := by
    intro hmem
    rcases hmem with ⟨x, _, hx⟩ | hZ'
    · have him := congrArg Complex.im hx; simp [u_big] at him; linarith
    · exact hy_not hZ'
  have hu_big_norm : R ≤ ‖u_big‖ := by
    have hre : u_big.re = R + 1 := by simp [u_big]
    have hR0 : 0 ≤ R + 1 := by
      have : 0 ≤ max |a| |b| := le_trans (abs_nonneg a) (le_max_left _ _)
      linarith
    have := Complex.abs_re_le_norm u_big
    rw [hre, abs_of_nonneg hR0] at this
    linarith
  have hS_eq : f u_big = f z0 := (hΩ_sub_S hu_big_Ω).2
  have hnonneg_big : 0 ≤ f u_big := hR_nonneg u_big hu_big_norm hy_not
  linarith


theorem integral_log_abs_evalR_eq_sum_roots (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hnoatom : ∀ x : ℝ, μ {x} = 0)
    (hlog_int : ∀ z : ℂ, Integrable (fun y : ℝ => Real.log ‖z - (y : ℂ)‖) μ)
    (P : ℤ[X]) (hP : P ≠ 0) :
    μ {y : ℝ | evalR P y = 0} = 0 ∧
    Integrable (fun y : ℝ => Real.log |evalR P y|) μ ∧
    (∫ y, Real.log |evalR P y| ∂μ) =
      Real.log |(P.leadingCoeff : ℝ)| +
        ((toC P).roots.map (fun β => ∫ y, Real.log ‖β - (y : ℂ)‖ ∂μ)).sum := by
  have hP' : toC P ≠ 0 := toC_ne_zero hP
  have hlc_abs : ‖(toC P).leadingCoeff‖ = |(P.leadingCoeff : ℝ)| := by
    rw [leadingCoeff_toC, Complex.norm_intCast]
  have hevalC : ∀ y : ℝ, (toC P).eval (y : ℂ) = ((evalR P y : ℝ) : ℂ) := by
    intro y
    unfold evalR toC
    have hhom : Int.castRingHom ℂ = Complex.ofRealHom.comp (Int.castRingHom ℝ) := by
      ext; simp
    rw [hhom, ← Polynomial.map_map]
    exact Polynomial.eval_map_apply (f := Complex.ofRealHom) (p := P.map (Int.castRingHom ℝ)) (x := y)
  let S : Set ℝ := {y : ℝ | evalR P y = 0}
  have hS_fin : S.Finite := by
    have hsub : S ⊆ Complex.re '' ((toC P).roots.toFinset : Set ℂ) := by
      intro y hy
      refine ⟨(y : ℂ), ?_, Complex.ofReal_re y⟩
      rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hP', IsRoot.def, hevalC y, hy, Complex.ofReal_zero]
    exact ((toC P).roots.toFinset.finite_toSet.image Complex.re).subset hsub
  have hS_null : μ S = 0 := by
    have hbi : S = ⋃ x ∈ hS_fin.toFinset, ({x} : Set ℝ) := by
      ext y; simp [hS_fin.mem_toFinset]
    rw [hbi]
    exact measure_biUnion_null_iff (Finset.countable_toSet _) |>.mpr fun x _ => hnoatom x
  have hsum_int : ∀ s : Multiset ℂ,
      Integrable (fun y : ℝ => (s.map (fun β => Real.log ‖β - (y : ℂ)‖)).sum) μ ∧
      (∫ y, (s.map (fun β => Real.log ‖β - (y : ℂ)‖)).sum ∂μ) =
        (s.map (fun β => ∫ y, Real.log ‖β - (y : ℂ)‖ ∂μ)).sum := by
    intro s
    induction s using Multiset.induction_on with
    | empty =>
      simp
    | cons β t ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons]
      exact ⟨(hlog_int β).add ih.1, by rw [integral_add (hlog_int β) ih.1, ih.2]⟩
  obtain ⟨hroots_int, hroots_eq⟩ := hsum_int (toC P).roots
  have hae : (fun y : ℝ => Real.log |evalR P y|) =ᵐ[μ]
      (fun y : ℝ => Real.log |(P.leadingCoeff : ℝ)| +
        ((toC P).roots.map (fun β => Real.log ‖β - (y : ℂ)‖)).sum) := by
    filter_upwards [compl_mem_ae_iff.mpr hS_null] with y hy
    have hne : ∀ β ∈ (toC P).roots, (y : ℂ) - β ≠ 0 := by
      intro β hβ h0
      apply hy
      have hyβ : (y : ℂ) = β := sub_eq_zero.mp h0
      have h0C : (toC P).eval (y : ℂ) = 0 := by
        rw [hyβ]; exact (mem_roots hP').mp hβ
      rw [hevalC y] at h0C
      exact Complex.ofReal_eq_zero.mp h0C
    have hnorm : |evalR P y| = ‖(toC P).eval (y : ℂ)‖ := by
      rw [hevalC y, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm, log_norm_eval_eq_sum_roots P hP (y : ℂ) hne, hlc_abs]
    congr 1
    congr 1
    exact Multiset.map_congr rfl fun β _ => by rw [norm_sub_rev]
  have hrhs_int : Integrable (fun y : ℝ => Real.log |(P.leadingCoeff : ℝ)| +
      ((toC P).roots.map (fun β => Real.log ‖β - (y : ℂ)‖)).sum) μ :=
    (integrable_const _).add hroots_int
  refine ⟨hS_null, hrhs_int.congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, integral_add (integrable_const _) hroots_int, integral_const,
    Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul, hroots_eq]

private lemma eval_toC_ne_zero_of_not_associated {P Q : ℤ[X]} (hPirr : Irreducible P)
    (hQirr : Irreducible Q) (hPdeg : 0 < P.natDegree) (hna : ¬ Associated P Q)
    {β : ℂ} (hβ : β ∈ (toC P).roots) : (toC Q).eval β ≠ 0 := by
  have hP0 : P ≠ 0 := hPirr.ne_zero
  have hQ0 : Q ≠ 0 := hQirr.ne_zero
  have hPprim : P.IsPrimitive := hPirr.isPrimitive hPdeg.ne'
  have hPirrQ : Irreducible (P.map (Int.castRingHom ℚ)) := by
    rw [← algebraMap_int_eq]
    exact (hPprim.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp hPirr
  have hndvd : ¬ P.map (Int.castRingHom ℚ) ∣ Q.map (Int.castRingHom ℚ) := by
    intro hdvd
    have hdvdZ : P ∣ Q := by
      rw [← algebraMap_int_eq] at hdvd
      exact (hPprim.dvd_iff_fraction_map_dvd_fraction_map (K := ℚ)).mpr hdvd
    rcases hdvdZ with ⟨R, hR⟩
    rcases hQirr.isUnit_or_isUnit hR with hPu | hRu
    · exact hPirr.not_isUnit hPu
    · exact hna ⟨hRu.unit, hR.symm⟩
  obtain ⟨u, v, huv⟩ := hPirrQ.coprime_iff_not_dvd.mpr hndvd
  have hβ0 : aeval β P = 0 := by
    rw [← eval_toC]; exact (mem_roots (toC_ne_zero hP0)).mp hβ
  have h := congrArg (aeval β) huv
  rw [map_add, map_mul, map_mul, map_one, ← algebraMap_int_eq, aeval_map_algebraMap,
    aeval_map_algebraMap, hβ0, mul_zero, zero_add] at h
  intro hQβ
  rw [eval_toC] at hQβ
  rw [hQβ, mul_zero] at h
  exact zero_ne_one h

private lemma abs_evalR_eq_of_associated {P Q : ℤ[X]} (h : Associated P Q) (y : ℝ) :
    |evalR P y| = |evalR Q y| := by
  rcases h with ⟨u, rfl⟩
  obtain ⟨c, hcu, hc⟩ := Polynomial.isUnit_iff.mp u.isUnit
  have hc1 : c = 1 ∨ c = -1 := Int.isUnit_iff.mp hcu
  have hu_eval : |evalR (u : ℤ[X]) y| = 1 := by
    rw [← hc]
    unfold evalR
    rw [Polynomial.map_C, Polynomial.eval_C]
    rcases hc1 with rfl | rfl <;> simp
  have hmul : evalR (P * (u : ℤ[X])) y = evalR P y * evalR (u : ℤ[X]) y := by
    unfold evalR
    rw [Polynomial.map_mul, Polynomial.eval_mul]
  rw [hmul, abs_mul, hu_eval, mul_one]

theorem arithmetic_of_minPrinciple {a b : ℝ} (hab : a < b) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hsupp : μ (Icc a b)ᶜ = 0)
    (hnoatom : ∀ x : ℝ, μ {x} = 0)
    (hlog_int : ∀ z : ℂ, Integrable (fun y : ℝ => Real.log ‖z - (y : ℂ)‖) μ)
    (hUcont : Continuous (fun z : ℂ => ∫ y, Real.log ‖z - (y : ℂ)‖ ∂μ))
    {m : ℕ} (Q : Fin m → ℤ[X]) (w : Fin m → ℝ)
    (hQirr : ∀ j, Irreducible (Q j)) (hwnonneg : ∀ j, 0 ≤ w j)
    (hdeg_lt : ∑ j, w j * ((Q j).natDegree : ℝ) < 1)
    (hQint : ∀ j, 0 ≤ ∫ y, Real.log |evalR (Q j) y| ∂μ)
    (hOnIcc : ∀ x : ℝ, a ≤ x → x ≤ b → (∀ j, evalR (Q j) x ≠ 0) →
      0 ≤ (∫ y, Real.log |x - y| ∂μ) - ∑ j, w j * Real.log |evalR (Q j) x|) :
    ∀ P : ℤ[X], P ≠ 0 →
      μ {x | evalR P x = 0} = 0 ∧
      Integrable (fun x => Real.log |evalR P x|) μ ∧
      0 ≤ ∫ x, Real.log |evalR P x| ∂μ := by
  have hQne : ∀ j, Q j ≠ 0 := fun j => (hQirr j).ne_zero
  have hirr_nonneg : ∀ P : ℤ[X], Irreducible P → 0 ≤ ∫ x, Real.log |evalR P x| ∂μ := by
    intro P hPirr
    have hP0 : P ≠ 0 := hPirr.ne_zero
    by_cases hdeg0 : P.natDegree = 0
    · obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp hdeg0
      have hc0 : c ≠ 0 := fun h => hP0 (by rw [h, map_zero])
      have hge1 : (1 : ℝ) ≤ |(c : ℝ)| := by exact_mod_cast Int.one_le_abs hc0
      have hval : ∀ x : ℝ, Real.log |evalR (Polynomial.C c) x| = Real.log |(c : ℝ)| := by
        intro x; unfold evalR; rw [Polynomial.map_C, Polynomial.eval_C]; rfl
      simp_rw [hval]
      rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
      exact Real.log_nonneg hge1
    · have hPdeg : 0 < P.natDegree := Nat.pos_of_ne_zero hdeg0
      by_cases hassoc : ∃ j : Fin m, Associated P (Q j)
      · obtain ⟨j, hj⟩ := hassoc
        have heq : (fun y : ℝ => Real.log |evalR P y|) = (fun y : ℝ => Real.log |evalR (Q j) y|) := by
          funext y; rw [abs_evalR_eq_of_associated hj y]
        rw [heq]; exact hQint j
      · push Not at hassoc
        have hroot_ne : ∀ j : Fin m, ∀ β ∈ (toC P).roots, (toC (Q j)).eval β ≠ 0 := fun j β hβ =>
          eval_toC_ne_zero_of_not_associated hPirr (hQirr j) hPdeg (hassoc j) hβ
        have hmin_each : ∀ β ∈ (toC P).roots,
            ∑ j, w j * Real.log ‖(toC (Q j)).eval β‖ ≤ ∫ y, Real.log ‖β - (y : ℂ)‖ ∂μ := by
          intro β hβ
          have h := minPrinciple_proof a b hab μ ‹_› hsupp hUcont m Q w hQne hwnonneg hdeg_lt
            hOnIcc β (fun j => hroot_ne j β hβ)
          linarith
        have hsum_min :
            ((toC P).roots.map (fun β => ∑ j, w j * Real.log ‖(toC (Q j)).eval β‖)).sum ≤
              ((toC P).roots.map (fun β => ∫ y, Real.log ‖β - (y : ℂ)‖ ∂μ)).sum := by
          have hsub : 0 ≤ ((toC P).roots.map (fun β =>
              (∫ y, Real.log ‖β - (y : ℂ)‖ ∂μ) - ∑ j, w j * Real.log ‖(toC (Q j)).eval β‖)).sum :=
            Multiset.sum_nonneg fun x hx => by
              rw [Multiset.mem_map] at hx
              obtain ⟨β, hβ, rfl⟩ := hx
              linarith [hmin_each β hβ]
          have hsplit : ∀ s : Multiset ℂ,
              (s.map (fun β => (∫ y, Real.log ‖β - (y : ℂ)‖ ∂μ) -
                ∑ j, w j * Real.log ‖(toC (Q j)).eval β‖)).sum =
              (s.map (fun β => ∫ y, Real.log ‖β - (y : ℂ)‖ ∂μ)).sum -
              (s.map (fun β => ∑ j, w j * Real.log ‖(toC (Q j)).eval β‖)).sum := by
            intro s
            induction s using Multiset.induction_on with
            | empty => simp
            | cons a t ih => simp only [Multiset.map_cons, Multiset.sum_cons, ih]; ring
          rw [hsplit] at hsub
          linarith
        have hswap : ((toC P).roots.map (fun β => ∑ j, w j * Real.log ‖(toC (Q j)).eval β‖)).sum =
            ∑ j : Fin m, w j * ((toC P).roots.map (fun β => Real.log ‖(toC (Q j)).eval β‖)).sum := by
          have haux : ∀ s : Multiset ℂ,
              (s.map (fun β => ∑ j : Fin m, w j * Real.log ‖(toC (Q j)).eval β‖)).sum =
              ∑ j : Fin m, w j * (s.map (fun β => Real.log ‖(toC (Q j)).eval β‖)).sum := by
            intro s
            induction s using Multiset.induction_on with
            | empty => simp
            | cons a t ih =>
              simp only [Multiset.map_cons, Multiset.sum_cons, ih, mul_add, Finset.sum_add_distrib]
          exact haux (toC P).roots
        have hres : -(∑ j : Fin m, w j * ((Q j).natDegree : ℝ)) * Real.log |(P.leadingCoeff : ℝ)| ≤
            ∑ j : Fin m, w j * ((toC P).roots.map (fun β => Real.log ‖(toC (Q j)).eval β‖)).sum := by
          rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
          refine Finset.sum_le_sum fun j _ => ?_
          have hj := neg_mul_log_le_sum_log_norm_eval hP0 (Q j) (Q j).natDegree le_rfl (hroot_ne j)
          have hmul := mul_le_mul_of_nonneg_left hj (hwnonneg j)
          linarith
        have hlc_nonneg : 0 ≤ Real.log |(P.leadingCoeff : ℝ)| := by
          apply Real.log_nonneg
          exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.mpr hP0)
        have hgap : 0 ≤ (1 - ∑ j : Fin m, w j * ((Q j).natDegree : ℝ)) * Real.log |(P.leadingCoeff : ℝ)| :=
          mul_nonneg (by linarith) hlc_nonneg
        have hform := (integral_log_abs_evalR_eq_sum_roots μ hnoatom hlog_int P hP0).2.2
        rw [hform]
        linarith
  have hall_nonneg : ∀ P : ℤ[X], P ≠ 0 → 0 ≤ ∫ x, Real.log |evalR P x| ∂μ := by
    intro P
    refine WfDvdMonoid.induction_on_irreducible P (by intro h; exact (h rfl).elim) ?_ ?_
    · intro u hu _
      obtain ⟨c, hcu, hc⟩ := Polynomial.isUnit_iff.mp hu
      have hc1 : c = 1 ∨ c = -1 := Int.isUnit_iff.mp hcu
      have hval : ∀ x : ℝ, Real.log |evalR u x| = 0 := by
        intro x; rw [← hc]; unfold evalR; rw [Polynomial.map_C, Polynomial.eval_C]
        rcases hc1 with rfl | rfl <;> simp
      simp_rw [hval, integral_zero]
      exact le_rfl
    · intro B A hB0 hAirr ih _
      have hA0 : A ≠ 0 := hAirr.ne_zero
      have hA_info := integral_log_abs_evalR_eq_sum_roots μ hnoatom hlog_int A hA0
      have hB_info := integral_log_abs_evalR_eq_sum_roots μ hnoatom hlog_int B hB0
      have hmul_ae : (fun y : ℝ => Real.log |evalR (A * B) y|) =ᵐ[μ]
          (fun y : ℝ => Real.log |evalR A y| + Real.log |evalR B y|) := by
        filter_upwards [compl_mem_ae_iff.mpr hA_info.1, compl_mem_ae_iff.mpr hB_info.1] with y hyA hyB
        have hev : evalR (A * B) y = evalR A y * evalR B y := by
          unfold evalR; rw [Polynomial.map_mul, Polynomial.eval_mul]
        rw [hev, abs_mul, Real.log_mul (abs_ne_zero.mpr hyA) (abs_ne_zero.mpr hyB)]
      rw [integral_congr_ae hmul_ae, integral_add hA_info.2.1 hB_info.2.1]
      exact add_nonneg (hirr_nonneg A hAirr) (ih hB0)
  intro P hP
  have hinfo := integral_log_abs_evalR_eq_sum_roots μ hnoatom hlog_int P hP
  exact ⟨hinfo.1, hinfo.2.1, hall_nonneg P hP⟩


private lemma abs_log_sub_log_le {A B c : ℝ} (hc : 0 < c) (hA : c ≤ A) (hB : c ≤ B) :
    |Real.log A - Real.log B| ≤ |A - B| / c := by
  have hA0 : 0 < A := lt_of_lt_of_le hc hA
  have hB0 : 0 < B := lt_of_lt_of_le hc hB
  have h1 : Real.log A - Real.log B ≤ |A - B| / c := by
    rw [← Real.log_div hA0.ne' hB0.ne']
    have hlog := Real.log_le_sub_one_of_pos (div_pos hA0 hB0)
    have heq : A / B - 1 = (A - B) / B := by field_simp
    rw [heq] at hlog
    calc Real.log (A / B) ≤ (A - B) / B := hlog
      _ ≤ |A - B| / B := div_le_div_of_nonneg_right (le_abs_self _) hB0.le
      _ ≤ |A - B| / c := div_le_div_of_nonneg_left (abs_nonneg _) hc hB
  have h2 : Real.log B - Real.log A ≤ |A - B| / c := by
    rw [← Real.log_div hB0.ne' hA0.ne']
    have hlog := Real.log_le_sub_one_of_pos (div_pos hB0 hA0)
    have heq : B / A - 1 = (B - A) / A := by field_simp
    rw [heq] at hlog
    calc Real.log (B / A) ≤ (B - A) / A := hlog
      _ ≤ |B - A| / A := div_le_div_of_nonneg_right (le_abs_self _) hA0.le
      _ = |A - B| / A := by rw [abs_sub_comm]
      _ ≤ |A - B| / c := div_le_div_of_nonneg_left (abs_nonneg _) hc hA
  rw [abs_le]
  exact ⟨by linarith, h1⟩

private lemma mul_one_sub_log_le_three_sqrt {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) :
    u * (1 - Real.log u) ≤ 3 * Real.sqrt u := by
  have hsq_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
  have hsq_le : Real.sqrt u ≤ 1 := Real.sqrt_le_one.mpr hu1
  have hlog : -Real.log u ≤ 2 / Real.sqrt u := by
    have h1 : u = (Real.sqrt u) ^ 2 := (Real.sq_sqrt hu.le).symm
    have h2 : -Real.log u = 2 * Real.log (1 / Real.sqrt u) := by
      conv_lhs => rw [h1, Real.log_pow]
      rw [one_div, Real.log_inv]
      ring
    have h3 : Real.log (1 / Real.sqrt u) ≤ 1 / Real.sqrt u - 1 :=
      Real.log_le_sub_one_of_pos (one_div_pos.mpr hsq_pos)
    have h4 : 2 * (1 / Real.sqrt u) = 2 / Real.sqrt u := by ring
    linarith
  have hmul : u * (-Real.log u) ≤ u * (2 / Real.sqrt u) :=
    mul_le_mul_of_nonneg_left hlog hu.le
  have hsimp : u * (2 / Real.sqrt u) = 2 * Real.sqrt u := by
    calc u * (2 / Real.sqrt u)
        = (Real.sqrt u * Real.sqrt u) * (2 / Real.sqrt u) := by rw [Real.mul_self_sqrt hu.le]
      _ = 2 * Real.sqrt u := by field_simp [hsq_pos.ne']
  have hu_le_sq : u ≤ Real.sqrt u := by
    have := mul_le_mul_of_nonneg_left hsq_le hsq_pos.le
    simpa [Real.mul_self_sqrt hu.le] using this
  linarith

private lemma integrable_abs_log_abs_Icc (c R : ℝ) (hR : 0 ≤ R) :
    IntegrableOn (fun y : ℝ => abs (Real.log |y - c|)) (Icc (c - R) (c + R)) volume := by
  have hi : IntervalIntegrable (fun t : ℝ => abs (Real.log |t|)) volume (-R) R := by
    have h : IntervalIntegrable Real.log volume (-R) R := intervalIntegral.intervalIntegrable_log'
    simpa only [Real.norm_eq_abs, Real.log_abs] using h.norm
  have hshift : IntervalIntegrable (fun y : ℝ => abs (Real.log |y - c|)) volume (c - R) (c + R) := by
    have := IntervalIntegrable.comp_sub_right hi c
    simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using this
  have hle : c - R ≤ c + R := by linarith
  have hioc : IntegrableOn (fun y : ℝ => abs (Real.log |y - c|)) (Ioc (c - R) (c + R)) volume := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle] at hshift
    exact hshift
  exact (integrableOn_Icc_iff_integrableOn_Ioc).mpr hioc

private lemma setIntegral_abs_log_abs_Ioo (c δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∫ y in Ioo (c - δ) (c + δ), abs (Real.log |y - c|) = 2 * δ * (1 - Real.log δ) := by
  have hright : ∫ t in (0 : ℝ)..δ, abs (Real.log |t|) = δ * (1 - Real.log δ) := by
    have hcongr : ∫ t in (0 : ℝ)..δ, abs (Real.log |t|) = ∫ t in (0 : ℝ)..δ, -Real.log t := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with t ht
      rw [Set.uIoc_of_le hδ.le] at ht
      rw [abs_of_pos ht.1, abs_of_nonpos (Real.log_nonpos ht.1.le (ht.2.trans hδ1))]
    rw [hcongr, intervalIntegral.integral_neg, integral_log]
    simp only [zero_mul, sub_zero]
    ring
  have hleft : ∫ t in (-δ)..(0 : ℝ), abs (Real.log |t|) = δ * (1 - Real.log δ) := by
    have hneg := intervalIntegral.integral_comp_neg (f := fun t : ℝ => abs (Real.log |t|)) (a := -δ) (b := 0)
    simp only [neg_neg, neg_zero, abs_neg] at hneg
    rw [hneg, hright]
  have hi1 : IntervalIntegrable (fun t : ℝ => abs (Real.log |t|)) volume 0 δ := by
    have h : IntervalIntegrable Real.log volume 0 δ := intervalIntegral.intervalIntegrable_log'
    simpa only [Real.norm_eq_abs, Real.log_abs] using h.norm
  have hi2 : IntervalIntegrable (fun t : ℝ => abs (Real.log |t|)) volume (-δ) 0 := by
    have h : IntervalIntegrable Real.log volume (-δ) 0 := intervalIntegral.intervalIntegrable_log'
    simpa only [Real.norm_eq_abs, Real.log_abs] using h.norm
  have hfull : ∫ t in (-δ)..δ, abs (Real.log |t|) = 2 * δ * (1 - Real.log δ) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hi2 hi1, hleft, hright]
    ring
  have hshift : ∫ y in (c - δ)..(c + δ), abs (Real.log |y - c|) = ∫ t in (-δ)..δ, abs (Real.log |t|) := by
    have h := intervalIntegral.integral_comp_sub_right (f := fun t : ℝ => abs (Real.log |t|)) c (a := c - δ) (b := c + δ)
    simpa [sub_sub_cancel_left, add_sub_cancel_left] using h
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith : c - δ ≤ c + δ),
    hshift, hfull]

theorem boundedDensity_logPot_props {a b M : ℝ} (hab : a ≤ b) (hM : 0 ≤ M)
    {ρ : ℝ → ℝ} (hρ_meas : Measurable ρ) (hρ_nonneg : ∀ y, 0 ≤ ρ y)
    (hρ_le : ∀ y, ρ y ≤ M) (hρ_supp : ∀ y, y ∉ Icc a b → ρ y = 0) :
    let μ : Measure ℝ := Measure.withDensity volume (fun y => ENNReal.ofReal (ρ y))
    (∀ x : ℝ, μ {x} = 0) ∧
    (∀ z : ℂ, Integrable (fun y : ℝ => Real.log ‖z - (y : ℂ)‖) μ) ∧
    Continuous (fun z : ℂ => ∫ y, Real.log ‖z - (y : ℂ)‖ ∂μ) := by
  intro μ
  have hnoatom : ∀ x : ℝ, μ {x} = 0 := fun x => by
    rw [withDensity_apply _ (measurableSet_singleton x)]
    exact setLIntegral_measure_zero _ _ Real.volume_singleton
  have hint_iff : ∀ f : ℝ → ℝ, Integrable f μ ↔ Integrable (fun y => ρ y * f y) volume := by
    intro f
    rw [integrable_withDensity_iff_integrable_smul₀' hρ_meas.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun y => ENNReal.ofReal_lt_top)]
    refine integrable_congr (ae_of_all _ fun y => ?_)
    dsimp only
    rw [smul_eq_mul, ENNReal.toReal_ofReal (hρ_nonneg y)]
  have hint_eq : ∀ f : ℝ → ℝ, ∫ y, f y ∂μ = ∫ y, ρ y * f y := by
    intro f
    rw [integral_withDensity_eq_integral_toReal_smul hρ_meas.ennreal_ofReal
      (ae_of_all _ fun y => ENNReal.ofReal_lt_top)]
    congr 1; funext y
    rw [smul_eq_mul, ENNReal.toReal_ofReal (hρ_nonneg y)]
  have hlog_int : ∀ z : ℂ, Integrable (fun y : ℝ => Real.log ‖z - (y : ℂ)‖) μ := by
    intro z
    rw [hint_iff]
    let R : ℝ := max |a - z.re| |b - z.re| + 1
    have hR : 0 ≤ R := by positivity
    let B : ℝ := Real.log (‖z‖ + max |a| |b| + 1)
    have hB : 0 ≤ B := Real.log_nonneg (by have := norm_nonneg z; have := le_max_left |a| |b|; have := abs_nonneg a; linarith)
    have hdom_int : Integrable (Set.indicator (Icc (z.re - R) (z.re + R))
        (fun y : ℝ => M * (abs (Real.log |y - z.re|) + B))) volume := by
      rw [integrable_indicator_iff measurableSet_Icc]
      exact ((integrable_abs_log_abs_Icc z.re R hR).add (integrableOn_const (hs := measure_Icc_lt_top.ne))).const_mul M
    have hmeas : AEStronglyMeasurable (fun y : ℝ => ρ y * Real.log ‖z - (y : ℂ)‖) volume :=
      (hρ_meas.mul ((Real.measurable_log.comp continuous_norm.measurable).comp
        (continuous_const.sub Complex.continuous_ofReal).measurable)).aestronglyMeasurable
    refine hdom_int.mono' hmeas ?_
    filter_upwards [compl_mem_ae_iff.mpr (Real.volume_singleton (a := z.re))] with y hy
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ_nonneg y)]
    by_cases hyI : y ∈ Icc a b
    · have hyR : y ∈ Icc (z.re - R) (z.re + R) := by
        have h1 : |y - z.re| ≤ max |a - z.re| |b - z.re| := by
          rw [abs_le]
          exact ⟨by linarith [neg_abs_le (a - z.re), le_max_left |a - z.re| |b - z.re|, hyI.1],
                 by linarith [le_abs_self (b - z.re), le_max_right |a - z.re| |b - z.re|, hyI.2]⟩
        have h2 : |y - z.re| ≤ R := by linarith
        rw [abs_le] at h2
        exact ⟨by linarith, by linarith⟩
      rw [Set.indicator_of_mem hyR]
      have hlog_bd : |Real.log ‖z - (y : ℂ)‖| ≤ abs (Real.log |y - z.re|) + B := by
        by_cases h1 : 1 ≤ ‖z - (y : ℂ)‖
        · rw [abs_of_nonneg (Real.log_nonneg h1)]
          have hy_le : ‖(y : ℂ)‖ ≤ max |a| |b| := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
            exact ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, hyI.1],
                   by linarith [le_abs_self b, le_max_right |a| |b|, hyI.2]⟩
          have htri : ‖z - (y : ℂ)‖ ≤ ‖z‖ + max |a| |b| + 1 := by
            have := norm_sub_le z (y : ℂ); linarith
          have hlog_le : Real.log ‖z - (y : ℂ)‖ ≤ B :=
            Real.log_le_log (by linarith) htri
          linarith [abs_nonneg (Real.log |y - z.re|)]
        · push Not at h1
          have hre_pos : 0 < |y - z.re| := abs_pos.mpr (sub_ne_zero.mpr (Set.mem_compl_singleton_iff.mp hy))
          have hre_le : |y - z.re| ≤ ‖z - (y : ℂ)‖ := by
            have := Complex.abs_re_le_norm (z - (y : ℂ))
            rw [Complex.sub_re, Complex.ofReal_re, abs_sub_comm] at this
            exact this
          have hre_lt1 : |y - z.re| < 1 := lt_of_le_of_lt hre_le h1
          rw [abs_of_nonpos (Real.log_nonpos (norm_nonneg _) h1.le),
            abs_of_nonpos (Real.log_nonpos hre_pos.le hre_lt1.le)]
          have hlog_mono := Real.log_le_log hre_pos hre_le
          linarith
      exact mul_le_mul (hρ_le y) hlog_bd (abs_nonneg _) hM
    · rw [hρ_supp y hyI, zero_mul]
      exact Set.indicator_nonneg (fun _ _ => mul_nonneg hM (add_nonneg (abs_nonneg _) hB)) y
  have hcont : Continuous (fun z : ℂ => ∫ y, Real.log ‖z - (y : ℂ)‖ ∂μ) := by
    rw [continuous_iff_continuousAt]
    intro z0
    rw [Metric.continuousAt_iff]
    intro ε hε
    simp_rw [hint_eq]
    by_cases him : z0.im ≠ 0
    ·
      let c : ℝ := |z0.im| / 2
      have hc : 0 < c := half_pos (abs_pos.mpr him)
      let L : ℝ := b - a + 1
      have hL : 0 < L := by linarith
      let η : ℝ := min c (ε * c / (2 * (M + 1) * L))
      have hη : 0 < η := lt_min hc (by positivity)
      refine ⟨η, hη, fun z hz => ?_⟩
      rw [Complex.dist_eq] at hz
      rw [Real.dist_eq]
      have hz_c : ‖z - z0‖ < c := lt_of_lt_of_le hz (min_le_left _ _)
      have hsub_int : (∫ y, ρ y * Real.log ‖z - (y : ℂ)‖) - (∫ y, ρ y * Real.log ‖z0 - (y : ℂ)‖) =
          ∫ y, ρ y * (Real.log ‖z - (y : ℂ)‖ - Real.log ‖z0 - (y : ℂ)‖) := by
        rw [← integral_sub ((hint_iff _).mp (hlog_int z)) ((hint_iff _).mp (hlog_int z0))]
        congr 1; funext y; ring
      rw [hsub_int]
      have hpt : ∀ y : ℝ, ‖ρ y * (Real.log ‖z - (y : ℂ)‖ - Real.log ‖z0 - (y : ℂ)‖)‖ ≤
          Set.indicator (Icc a b) (fun _ => M * (‖z - z0‖ / c)) y := by
        intro y
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ_nonneg y)]
        by_cases hyI : y ∈ Icc a b
        · rw [Set.indicator_of_mem hyI]
          have hB0 : c ≤ ‖z0 - (y : ℂ)‖ := by
            have := Complex.abs_im_le_norm (z0 - (y : ℂ))
            simp only [Complex.sub_im, Complex.ofReal_im, sub_zero] at this
            dsimp only [c]; linarith [abs_nonneg z0.im]
          have hA0 : c ≤ ‖z - (y : ℂ)‖ := by
            have h1 := norm_sub_norm_le (z0 - (y : ℂ)) (z0 - z)
            have h2 : (z0 - (y : ℂ)) - (z0 - z) = z - (y : ℂ) := by ring
            rw [h2, norm_sub_rev z0 z] at h1
            have := Complex.abs_im_le_norm (z0 - (y : ℂ))
            simp only [Complex.sub_im, Complex.ofReal_im, sub_zero] at this
            dsimp only [c] at hz_c ⊢; linarith
          have hdiff := abs_log_sub_log_le hc hA0 hB0
          have htri : |‖z - (y : ℂ)‖ - ‖z0 - (y : ℂ)‖| ≤ ‖z - z0‖ := by
            have := abs_norm_sub_norm_le (z - (y : ℂ)) (z0 - (y : ℂ))
            rwa [sub_sub_sub_cancel_right] at this
          have hdiv : |Real.log ‖z - (y : ℂ)‖ - Real.log ‖z0 - (y : ℂ)‖| ≤ ‖z - z0‖ / c :=
            hdiff.trans (div_le_div_of_nonneg_right htri hc.le)
          exact mul_le_mul (hρ_le y) hdiv (abs_nonneg _) hM
        · rw [hρ_supp y hyI, zero_mul]
          exact Set.indicator_nonneg (fun _ _ => by positivity) y
      have hnorm_le : ‖∫ y, ρ y * (Real.log ‖z - (y : ℂ)‖ - Real.log ‖z0 - (y : ℂ)‖)‖ ≤
          ∫ y, Set.indicator (Icc a b) (fun _ => M * (‖z - z0‖ / c)) y :=
        norm_integral_le_of_norm_le ((integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (hs := measure_Icc_lt_top.ne)))
          (ae_of_all _ hpt)
      rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
        Real.volume_real_Icc_of_le hab] at hnorm_le
      rw [Real.norm_eq_abs] at hnorm_le
      have hη2 : ‖z - z0‖ < ε * c / (2 * (M + 1) * L) := lt_of_lt_of_le hz (min_le_right _ _)
      have hmul_lt : (b - a) * (M * (‖z - z0‖ / c)) < ε := by
        have h1 : (b - a) * M ≤ L * (M + 1) := by nlinarith
        have h2 : (b - a) * (M * (‖z - z0‖ / c)) ≤ L * (M + 1) * (‖z - z0‖ / c) := by
          have : 0 ≤ ‖z - z0‖ / c := by positivity
          nlinarith
        have h3 : L * (M + 1) * (‖z - z0‖ / c) < L * (M + 1) * ((ε * c / (2 * (M + 1) * L)) / c) := by
          gcongr
        have h4 : L * (M + 1) * ((ε * c / (2 * (M + 1) * L)) / c) = ε / 2 := by
          have hM1 : (M + 1 : ℝ) ≠ 0 := by linarith
          field_simp
        linarith
      exact hnorm_le.trans_lt hmul_lt
    ·
      push Not at him
      have hz0_eq : z0 = (z0.re : ℂ) := Complex.ext rfl (by simpa using him)
      let δ : ℝ := min (1 / 4) ((ε / (96 * (M + 1))) ^ 2)
      have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
      have hδ14 : δ ≤ 1 / 4 := min_le_left _ _
      have h2δ1 : 2 * δ ≤ 1 := by linarith
      have hsqrt_bd : 12 * M * Real.sqrt (2 * δ) ≤ ε / 4 := by
        have hsq : Real.sqrt δ ≤ ε / (96 * (M + 1)) := by
          have hle : δ ≤ (ε / (96 * (M + 1))) ^ 2 := min_le_right _ _
          calc Real.sqrt δ ≤ Real.sqrt ((ε / (96 * (M + 1))) ^ 2) := Real.sqrt_le_sqrt hle
            _ = ε / (96 * (M + 1)) := Real.sqrt_sq (by positivity)
        have hsq2 : Real.sqrt (2 * δ) ≤ 2 * Real.sqrt δ := by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
          have : Real.sqrt 2 ≤ 2 := by
            rw [Real.sqrt_le_left (by norm_num)]; norm_num
          nlinarith [Real.sqrt_nonneg δ]
        have hM_le : M ≤ M + 1 := by linarith
        calc 12 * M * Real.sqrt (2 * δ)
            ≤ 12 * (M + 1) * (2 * Real.sqrt δ) := by nlinarith [Real.sqrt_nonneg (2 * δ)]
          _ = 24 * (M + 1) * Real.sqrt δ := by ring
          _ ≤ 24 * (M + 1) * (ε / (96 * (M + 1))) := by nlinarith
          _ = ε / 4 := by
              have hM1 : (M + 1 : ℝ) ≠ 0 := by linarith
              field_simp [hM1]
              ring
      let L : ℝ := b - a + 1
      have hL : 0 < L := by linarith
      let η : ℝ := min (δ / 2) (ε * (δ / 2) / (4 * (M + 1) * L))
      have hη : 0 < η := lt_min (half_pos hδ) (by positivity)
      refine ⟨η, hη, fun z hz => ?_⟩
      rw [Complex.dist_eq] at hz
      rw [Real.dist_eq]
      have hz_half : ‖z - z0‖ < δ / 2 := lt_of_lt_of_le hz (min_le_left _ _)
      have hz_re_dist : |z.re - z0.re| < δ / 2 := by
        have := Complex.abs_re_le_norm (z - z0)
        rw [Complex.sub_re] at this
        exact lt_of_le_of_lt this hz_half
      let Nset : Set ℝ := Ioo (z0.re - δ) (z0.re + δ)
      let Fset : Set ℝ := Icc a b \ Nset
      have hsub_int : (∫ y, ρ y * Real.log ‖z - (y : ℂ)‖) - (∫ y, ρ y * Real.log ‖z0 - (y : ℂ)‖) =
          ∫ y, ρ y * (Real.log ‖z - (y : ℂ)‖ - Real.log ‖z0 - (y : ℂ)‖) := by
        rw [← integral_sub ((hint_iff _).mp (hlog_int z)) ((hint_iff _).mp (hlog_int z0))]
        congr 1; funext y; ring
      rw [hsub_int]
      have hint_diff : Integrable (fun y => ρ y * (Real.log ‖z - (y : ℂ)‖ - Real.log ‖z0 - (y : ℂ)‖)) volume := by
        have h := ((hint_iff _).mp (hlog_int z)).sub ((hint_iff _).mp (hlog_int z0))
        exact h.congr (ae_of_all _ fun y => by simp only [Pi.sub_apply]; ring)
      have hsplit : (∫ y, ρ y * (Real.log ‖z - (y : ℂ)‖ - Real.log ‖z0 - (y : ℂ)‖)) =
          (∫ y in Nset, ρ y * (Real.log ‖z - (y : ℂ)‖ - Real.log ‖z0 - (y : ℂ)‖)) +
          (∫ y in Nsetᶜ, ρ y * (Real.log ‖z - (y : ℂ)‖ - Real.log ‖z0 - (y : ℂ)‖)) :=
        (integral_add_compl measurableSet_Ioo hint_diff).symm
      have hnear_dom_int : IntegrableOn (fun y : ℝ => M * (abs (Real.log |y - z.re|) + abs (Real.log |y - z0.re|))) Nset volume := by
        have h1 : IntegrableOn (fun y : ℝ => abs (Real.log |y - z.re|)) Nset volume := by
          refine (integrable_abs_log_abs_Icc z.re (2 * δ) (by linarith)).mono_set fun y hy => ?_
          rw [abs_lt] at hz_re_dist
          exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
        have h2 : IntegrableOn (fun y : ℝ => abs (Real.log |y - z0.re|)) Nset volume :=
          (integrable_abs_log_abs_Icc z0.re δ hδ.le).mono_set Ioo_subset_Icc_self
        exact (h1.add h2).const_mul M
      have hnear_le : |∫ y in Nset, ρ y * (Real.log ‖z - (y : ℂ)‖ - Real.log ‖z0 - (y : ℂ)‖)| ≤
          ∫ y in Nset, M * (abs (Real.log |y - z.re|) + abs (Real.log |y - z0.re|)) := by
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le hnear_dom_int ?_
        have hnull : volume ({z.re, z0.re} : Set ℝ) = 0 := by
          rw [Set.insert_eq, measure_union_null_iff]
          exact ⟨Real.volume_singleton, Real.volume_singleton⟩
        filter_upwards [ae_restrict_mem measurableSet_Ioo,
          ae_restrict_of_ae (compl_mem_ae_iff.mpr hnull)] with y hy hyne
        have hnez : y ≠ z.re := fun h => hyne (Or.inl h)
        have hnez0 : y ≠ z0.re := fun h => hyne (Or.inr h)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ_nonneg y)]
        have hy_dist : |y - z0.re| < δ := abs_lt.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
        have hnorm_z0 : ‖z0 - (y : ℂ)‖ = |y - z0.re| := by
          conv_lhs => rw [hz0_eq]
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
        have hnorm_z_lt1 : ‖z - (y : ℂ)‖ < 1 := by
          have h1 : ‖z - (y : ℂ)‖ ≤ ‖z - z0‖ + ‖z0 - (y : ℂ)‖ := by
            have := norm_add_le (z - z0) (z0 - (y : ℂ)); rwa [sub_add_sub_cancel] at this
          rw [hnorm_z0] at h1; linarith
        have hlog_z0 : |Real.log ‖z0 - (y : ℂ)‖| = abs (Real.log |y - z0.re|) := by rw [hnorm_z0]
        have hlog_z : |Real.log ‖z - (y : ℂ)‖| ≤ abs (Real.log |y - z.re|) := by
          have hre_pos : 0 < |y - z.re| := abs_pos.mpr (sub_ne_zero.mpr hnez)
          have hre_le : |y - z.re| ≤ ‖z - (y : ℂ)‖ := by
            have := Complex.abs_re_le_norm (z - (y : ℂ))
            rw [Complex.sub_re, Complex.ofReal_re, abs_sub_comm] at this
            exact this
          rw [abs_of_nonpos (Real.log_nonpos (norm_nonneg _) hnorm_z_lt1.le),
            abs_of_nonpos (Real.log_nonpos hre_pos.le (lt_of_le_of_lt hre_le hnorm_z_lt1).le)]
          linarith [Real.log_le_log hre_pos hre_le]
        have habs_sub : |Real.log ‖z - (y : ℂ)‖ - Real.log ‖z0 - (y : ℂ)‖| ≤
            abs (Real.log |y - z.re|) + abs (Real.log |y - z0.re|) := by
          calc |Real.log ‖z - (y : ℂ)‖ - Real.log ‖z0 - (y : ℂ)‖|
              ≤ |Real.log ‖z - (y : ℂ)‖| + |Real.log ‖z0 - (y : ℂ)‖| := abs_sub _ _
            _ ≤ abs (Real.log |y - z.re|) + abs (Real.log |y - z0.re|) := by linarith
        exact mul_le_mul (hρ_le y) habs_sub (abs_nonneg _) hM
      have hnear_val : (∫ y in Nset, M * (abs (Real.log |y - z.re|) + abs (Real.log |y - z0.re|))) ≤ ε / 2 := by
        have h1_int : IntegrableOn (fun y : ℝ => abs (Real.log |y - z.re|)) Nset volume := by
          refine (integrable_abs_log_abs_Icc z.re (2 * δ) (by linarith)).mono_set fun y hy => ?_
          rw [abs_lt] at hz_re_dist
          exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
        have h2_int : IntegrableOn (fun y : ℝ => abs (Real.log |y - z0.re|)) Nset volume :=
          (integrable_abs_log_abs_Icc z0.re δ hδ.le).mono_set Ioo_subset_Icc_self
        rw [integral_const_mul, integral_add h1_int h2_int]
        have hsub_z : Nset ⊆ Ioo (z.re - 2 * δ) (z.re + 2 * δ) := by
          intro y hy; rw [abs_lt] at hz_re_dist
          exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
        have hsub_z0 : Nset ⊆ Ioo (z0.re - 2 * δ) (z0.re + 2 * δ) := fun y hy =>
          ⟨by linarith [hy.1], by linarith [hy.2]⟩
        have hint_z_big : IntegrableOn (fun y : ℝ => abs (Real.log |y - z.re|)) (Ioo (z.re - 2 * δ) (z.re + 2 * δ)) volume :=
          (integrable_abs_log_abs_Icc z.re (2 * δ) (by linarith)).mono_set Ioo_subset_Icc_self
        have hint_z0_big : IntegrableOn (fun y : ℝ => abs (Real.log |y - z0.re|)) (Ioo (z0.re - 2 * δ) (z0.re + 2 * δ)) volume :=
          (integrable_abs_log_abs_Icc z0.re (2 * δ) (by linarith)).mono_set Ioo_subset_Icc_self
        have hle1 : (∫ y in Nset, abs (Real.log |y - z.re|)) ≤ ∫ y in Ioo (z.re - 2 * δ) (z.re + 2 * δ), abs (Real.log |y - z.re|) :=
          setIntegral_mono_set hint_z_big (ae_of_all _ fun _ => abs_nonneg _) (Eventually.of_forall hsub_z)
        have hle2 : (∫ y in Nset, abs (Real.log |y - z0.re|)) ≤ ∫ y in Ioo (z0.re - 2 * δ) (z0.re + 2 * δ), abs (Real.log |y - z0.re|) :=
          setIntegral_mono_set hint_z0_big (ae_of_all _ fun _ => abs_nonneg _) (Eventually.of_forall hsub_z0)
        rw [setIntegral_abs_log_abs_Ioo z.re (2 * δ) (by linarith) h2δ1] at hle1
        rw [setIntegral_abs_log_abs_Ioo z0.re (2 * δ) (by linarith) h2δ1] at hle2
        have h3sq := mul_one_sub_log_le_three_sqrt (show 0 < 2 * δ by linarith) h2δ1
        have hsum_le : (∫ y in Nset, abs (Real.log |y - z.re|)) + (∫ y in Nset, abs (Real.log |y - z0.re|)) ≤
            12 * Real.sqrt (2 * δ) := by linarith
        have hMmul : M * ((∫ y in Nset, abs (Real.log |y - z.re|)) + (∫ y in Nset, abs (Real.log |y - z0.re|))) ≤
            M * (12 * Real.sqrt (2 * δ)) := mul_le_mul_of_nonneg_left hsum_le hM
        linarith
      have hfar_le : |∫ y in Nsetᶜ, ρ y * (Real.log ‖z - (y : ℂ)‖ - Real.log ‖z0 - (y : ℂ)‖)| < ε / 2 := by
        rw [← Real.norm_eq_abs]
        have hfar_dom : IntegrableOn (Set.indicator (Icc a b) (fun _ => M * (‖z - z0‖ / (δ / 2)))) Nsetᶜ volume :=
          ((integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (hs := measure_Icc_lt_top.ne))).integrableOn
        have hle_dom : ‖∫ y in Nsetᶜ, ρ y * (Real.log ‖z - (y : ℂ)‖ - Real.log ‖z0 - (y : ℂ)‖)‖ ≤
            ∫ y in Nsetᶜ, Set.indicator (Icc a b) (fun _ => M * (‖z - z0‖ / (δ / 2))) y := by
          refine norm_integral_le_of_norm_le hfar_dom ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo.compl] with y hy
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ_nonneg y)]
          by_cases hyI : y ∈ Icc a b
          · rw [Set.indicator_of_mem hyI]
            have hge_δ : δ ≤ |y - z0.re| := by
              by_contra hlt; push Not at hlt
              rw [abs_lt] at hlt
              exact hy ⟨by linarith, by linarith⟩
            have hB0 : δ / 2 ≤ ‖z0 - (y : ℂ)‖ := by
              have heq : ‖z0 - (y : ℂ)‖ = |y - z0.re| := by
                conv_lhs => rw [hz0_eq]
                rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
              rw [heq]; linarith
            have hA0 : δ / 2 ≤ ‖z - (y : ℂ)‖ := by
              have h1 := norm_sub_norm_le (z0 - (y : ℂ)) (z0 - z)
              have h2 : (z0 - (y : ℂ)) - (z0 - z) = z - (y : ℂ) := by ring
              have heq : ‖z0 - (y : ℂ)‖ = |y - z0.re| := by
                conv_lhs => rw [hz0_eq]
                rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
              rw [h2, norm_sub_rev z0 z, heq] at h1
              linarith
            have hdiff := abs_log_sub_log_le (half_pos hδ) hA0 hB0
            have htri : |‖z - (y : ℂ)‖ - ‖z0 - (y : ℂ)‖| ≤ ‖z - z0‖ := by
              have := abs_norm_sub_norm_le (z - (y : ℂ)) (z0 - (y : ℂ))
              rwa [sub_sub_sub_cancel_right] at this
            exact mul_le_mul (hρ_le y) (hdiff.trans (div_le_div_of_nonneg_right htri (half_pos hδ).le)) (abs_nonneg _) hM
          · rw [hρ_supp y hyI, zero_mul]
            exact Set.indicator_nonneg (fun _ _ => by positivity) y
        have hle_full : (∫ y in Nsetᶜ, Set.indicator (Icc a b) (fun _ => M * (‖z - z0‖ / (δ / 2))) y) ≤
            ∫ y, Set.indicator (Icc a b) (fun _ => M * (‖z - z0‖ / (δ / 2))) y :=
          setIntegral_le_integral ((integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (hs := measure_Icc_lt_top.ne)))
            (ae_of_all _ fun _ => Set.indicator_nonneg (fun _ _ => by positivity) _)
        have hrhs_val : (∫ y, Set.indicator (Icc a b) (fun _ => M * (‖z - z0‖ / (δ / 2))) y) =
            (b - a) * (M * (‖z - z0‖ / (δ / 2))) := by
          rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
            Real.volume_real_Icc_of_le hab]
        rw [hrhs_val] at hle_full
        have hη2 : ‖z - z0‖ < ε * (δ / 2) / (4 * (M + 1) * L) := lt_of_lt_of_le hz (min_le_right _ _)
        have hmul_lt : (b - a) * (M * (‖z - z0‖ / (δ / 2))) < ε / 2 := by
          have h1 : (b - a) * M ≤ L * (M + 1) := by nlinarith
          have h2 : (b - a) * (M * (‖z - z0‖ / (δ / 2))) ≤ L * (M + 1) * (‖z - z0‖ / (δ / 2)) := by
            have : 0 ≤ ‖z - z0‖ / (δ / 2) := by positivity
            nlinarith
          have h3 : L * (M + 1) * (‖z - z0‖ / (δ / 2)) <
              L * (M + 1) * ((ε * (δ / 2) / (4 * (M + 1) * L)) / (δ / 2)) := by gcongr
          have h4 : L * (M + 1) * ((ε * (δ / 2) / (4 * (M + 1) * L)) / (δ / 2)) = ε / 4 := by
            have hM1 : (M + 1 : ℝ) ≠ 0 := by linarith
            have hδ2 : (δ / 2 : ℝ) ≠ 0 := (half_pos hδ).ne'
            field_simp
          linarith
        exact (hle_dom.trans hle_full).trans_lt hmul_lt
      rw [hsplit]
      have htri := abs_add_le
        (∫ y in Nset, ρ y * (Real.log ‖z - (y : ℂ)‖ - Real.log ‖z0 - (y : ℂ)‖))
        (∫ y in Nsetᶜ, ρ y * (Real.log ‖z - (y : ℂ)‖ - Real.log ‖z0 - (y : ℂ)‖))
      linarith
  exact ⟨hnoatom, hlog_int, hcont⟩

end Trace86

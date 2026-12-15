module

public import Trace86.MinPrinciple
public import Trace86.FmmTreeWalkFastSound
public import Trace86.ComplexPotCore


@[expose] public section

open MeasureTheory Set Real AuxCore AuxCommon Polynomial Trace86 Trace86.Fmm Filter Topology

namespace Trace86.ComplexPotCert


theorem InIv_Hd {tS : Int} (hlo : tS.natAbs < S * 2 ^ 128)
    (hhi : tS ≠ 0 → S ≤ tS.natAbs * 2 ^ 128) :
    InIv (Trace86.Hd ((tS : ℝ) / (S : ℝ))) (ivHd tS) := by
  unfold ivHd
  by_cases hz : tS = 0
  · subst hz; simp [Trace86.Hd, InIv_zero]
  · have hbeq : (tS == 0) = false := by simp [hz]
    rw [hbeq]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hna : 0 < tS.natAbs := Int.natAbs_pos.mpr hz
    have hlog : InIv (Real.log |(tS : ℝ) / (S : ℝ)|) (ivLogRat tS.natAbs S) := by
      have habs : |(tS : ℝ) / (S : ℝ)| = (tS.natAbs : ℝ) / (S : ℝ) := by
        rw [abs_div, abs_of_pos Sr_pos, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rw [habs]
      exact InIv_logRat hna S_pos hlo (hhi hz)
    have hmul := InIv_mul (InIv_pt tS) (InIv_sub hlog InIv_one)
    dsimp only [ivPt] at hmul
    convert hmul using 1
    unfold Trace86.Hd
    rw [Real.log_abs]
    ring

theorem evalRealSegPotOpt_sound {N : ℕ} {e G : ℕ → ℝ} {getKnot : Nat → Int}
    {getHeight getSlope : Nat → Iv}
    (hD : DataValid N e G getKnot getHeight getSlope)
    {uS : Int} {k : ℕ} {v : Iv} (hk : k < N)
    (hres : evalRealSegPotOpt getKnot getHeight getSlope uS k = some v) :
    InIv (∫ y : ℝ, Real.log ‖(((uS : ℝ) / (S : ℝ)) : ℂ) - (y : ℂ)‖ * pwPiece e G k y) v := by
  obtain ⟨he, _, _, _, heq, _, hGiv, hSliv⟩ := hD
  unfold evalRealSegPotOpt at hres; dsimp only at hres
  set t0 := Int.sub (getKnot k) uS
  set t1 := Int.sub (getKnot (Nat.add k 1)) uS
  cases hok : ((Nat.blt t0.natAbs (Nat.mul S (Nat.pow 2 128)) &&
      (Nat.beq t0.natAbs 0 || Nat.ble S (Nat.mul t0.natAbs (Nat.pow 2 128)))) &&
    (Nat.blt t1.natAbs (Nat.mul S (Nat.pow 2 128)) &&
      (Nat.beq t1.natAbs 0 || Nat.ble S (Nat.mul t1.natAbs (Nat.pow 2 128))))) with
  | false => rw [hok] at hres; cases hres
  | true =>
    rw [hok] at hres; dsimp only at hres
    have hv : v = ivSub (ivSub (ivMul (ivHd t1) (getHeight (Nat.add k 1))) (ivMul (ivHd t0) (getHeight k)))
        (ivMul (getSlope k) (ivSub (ivHk t1) (ivHk t0))) := (Option.some.inj hres).symm
    subst hv
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hok
    have h0lo : t0.natAbs < S * 2 ^ 128 := Nat.blt_eq.mp hok.1.1
    have h1lo : t1.natAbs < S * 2 ^ 128 := Nat.blt_eq.mp hok.2.1
    have h0hi : t0 ≠ 0 → S ≤ t0.natAbs * 2 ^ 128 := fun hne => by
      rcases hok.1.2 with h0 | h0
      · exact absurd (Int.natAbs_eq_zero.mp (Nat.eq_of_beq_eq_true h0)) hne
      · exact Nat.ble_eq.mp h0
    have h1hi : t1 ≠ 0 → S ≤ t1.natAbs * 2 ^ 128 := fun hne => by
      rcases hok.2.2 with h1 | h1
      · exact absurd (Int.natAbs_eq_zero.mp (Nat.eq_of_beq_eq_true h1)) hne
      · exact Nat.ble_eq.mp h1
    have ht0R : ((t0 : ℝ) / (S : ℝ)) = e k - (uS : ℝ) / (S : ℝ) := by
      rw [heq k hk.le]; dsimp only [t0]; change ((getKnot k - uS : Int) : ℝ) / S = _
      push_cast; rw [sub_div]
    have ht1R : ((t1 : ℝ) / (S : ℝ)) = e (k + 1) - (uS : ℝ) / (S : ℝ) := by
      rw [heq (k + 1) hk]; dsimp only [t1]; change ((getKnot (k + 1) - uS : Int) : ℝ) / S = _
      push_cast; rw [sub_div]
    have hHd0 : InIv (Trace86.Hd (e k - (uS : ℝ) / (S : ℝ))) (ivHd t0) := by
      rw [← ht0R]; exact InIv_Hd h0lo h0hi
    have hHd1 : InIv (Trace86.Hd (e (k + 1) - (uS : ℝ) / (S : ℝ))) (ivHd t1) := by
      rw [← ht1R]; exact InIv_Hd h1lo h1hi
    have hHk0 : InIv (Trace86.Hk (e k - (uS : ℝ) / (S : ℝ))) (ivHk t0) := by
      rw [← ht0R]; exact InIv_Hk h0lo h0hi
    have hHk1 : InIv (Trace86.Hk (e (k + 1) - (uS : ℝ) / (S : ℝ))) (ivHk t1) := by
      rw [← ht1R]; exact InIv_Hk h1lo h1hi
    have hint_eq : ∫ y : ℝ, Real.log ‖(((uS : ℝ) / (S : ℝ)) : ℂ) - (y : ℂ)‖ * pwPiece e G k y =
        Trace86.Hd (e (k + 1) - (uS : ℝ) / (S : ℝ)) * G (k + 1) -
        Trace86.Hd (e k - (uS : ℝ) / (S : ℝ)) * G k -
        slope e G k * (Trace86.Hk (e (k + 1) - (uS : ℝ) / (S : ℝ)) - Trace86.Hk (e k - (uS : ℝ) / (S : ℝ))) := by
      have hfun : (fun y : ℝ => Real.log ‖(((uS : ℝ) / (S : ℝ)) : ℂ) - (y : ℂ)‖ * pwPiece e G k y) =
          fun y : ℝ => Real.log (y - (uS : ℝ) / (S : ℝ)) * pwPiece e G k y := by
        funext y
        have hsub : (((uS : ℝ) / (S : ℝ)) : ℂ) - (y : ℂ) = ((((uS : ℝ) / (S : ℝ) - y : ℝ)) : ℂ) := by
          push_cast; rfl
        rw [hsub, Complex.norm_real, Real.norm_eq_abs, Real.log_abs, ← Real.log_neg_eq_log, neg_sub]
      rw [hfun, mul_pwPiece_eq_indicator Real.log ((uS : ℝ) / (S : ℝ)) k,
        integral_indicator measurableSet_Ico, integral_Ico_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (he k hk).le]
      exact integral_piece continuous_Hk continuous_Hd (fun _ ht => hasDerivAt_Hk ht)
        (fun _ ht => hasDerivAt_Hd ht) ((uS : ℝ) / (S : ℝ)) (he k hk)
        (intervalIntegrable_log_sub _ _ _) (G k) (G (k + 1))
    rw [hint_eq]
    exact InIv_sub (InIv_sub (InIv_mul hHd1 (hGiv (k + 1) hk)) (InIv_mul hHd0 (hGiv k hk.le)))
      (InIv_mul (hSliv k hk) (InIv_sub hHk1 hHk0))


private lemma intervalIntegral_sum_range (f : ℕ → ℝ → ℝ) (a b : ℝ) :
    ∀ n : ℕ, (∀ r < n, IntervalIntegrable (f r) volume a b) →
      ∫ t in a..b, ∑ r ∈ Finset.range n, f r t = ∑ r ∈ Finset.range n, ∫ t in a..b, f r t
  | 0, _ => by simp
  | n + 1, hf => by
    have h1 : (fun t => ∑ r ∈ Finset.range (n + 1), f r t) =
        fun t => (∑ r ∈ Finset.range n, f r t) + f n t := funext fun t => Finset.sum_range_succ _ n
    rw [h1, Finset.sum_range_succ]
    have hsum : IntervalIntegrable (fun t => ∑ r ∈ Finset.range n, f r t) volume a b := by
      clear h1
      induction n with
      | zero => simp
      | succ k ih =>
        have h2 : (fun t => ∑ r ∈ Finset.range (k + 1), f r t) =
            fun t => (∑ r ∈ Finset.range k, f r t) + f k t := funext fun t => Finset.sum_range_succ _ k
        rw [h2]; exact (ih fun r hr => hf r (by omega)).add (hf k (by omega))
    rw [intervalIntegral.integral_add hsum (hf n (Nat.lt_succ_self n)),
      intervalIntegral_sum_range f a b n (fun r hr => hf r (by omega))]

private lemma integrable_sum_range (f : ℕ → ℝ → ℝ) :
    ∀ n : ℕ, (∀ r < n, Integrable (f r) volume) →
      Integrable (fun y : ℝ => ∑ r ∈ Finset.range n, f r y) volume
  | 0, _ => by simp
  | n + 1, hf => by
    have h1 : (fun y : ℝ => ∑ r ∈ Finset.range (n + 1), f r y) =
        fun y => (∑ r ∈ Finset.range n, f r y) + f n y := funext fun y => Finset.sum_range_succ _ n
    rw [h1]
    exact (integrable_sum_range f n (fun r hr => hf r (by omega))).add (hf n (Nat.lt_succ_self n))

private lemma integral_sum_range (f : ℕ → ℝ → ℝ) :
    ∀ n : ℕ, (∀ r < n, Integrable (f r) volume) →
      ∫ y : ℝ, ∑ r ∈ Finset.range n, f r y = ∑ r ∈ Finset.range n, ∫ y : ℝ, f r y
  | 0, _ => by simp
  | n + 1, hf => by
    have h1 : (fun y : ℝ => ∑ r ∈ Finset.range (n + 1), f r y) =
        fun y => (∑ r ∈ Finset.range n, f r y) + f n y := funext fun y => Finset.sum_range_succ _ n
    rw [h1, Finset.sum_range_succ,
      integral_add (integrable_sum_range f n (fun r hr => hf r (by omega))) (hf n (Nat.lt_succ_self n)),
      integral_sum_range f n (fun r hr => hf r (by omega))]

theorem complex_log_one_sub_taylor (ζ : ℂ) (hζ : ‖ζ‖ ≤ 1 / 4) :
    |Real.log ‖1 - ζ‖ + ∑ r ∈ Finset.range 14, (ζ ^ (r + 1)).re / ((r + 1 : ℕ) : ℝ)| ≤
      (1 / 4 : ℝ) ^ 15 / (15 * (3 / 4 : ℝ)) := by
  let a : ℝ := ζ.re
  let b : ℝ := ζ.im
  let Q : ℝ → ℝ := fun t => (1 - t * a) ^ 2 + (t * b) ^ 2
  have hQeq : ∀ t : ℝ, Q t = ‖1 - (t : ℂ) * ζ‖ ^ 2 := fun t => by
    have hre : (1 - (t : ℂ) * ζ).re = 1 - t * a := by simp [a]
    have him : (1 - (t : ℂ) * ζ).im = -(t * b) := by simp [b]
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]; dsimp only [Q]; ring
  have hnorm_lo : ∀ t ∈ Set.uIcc (0 : ℝ) 1, (3 / 4 : ℝ) ≤ ‖1 - (t : ℂ) * ζ‖ := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    have ht1 : ‖(t : ℂ) * ζ‖ ≤ 1 / 4 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
      nlinarith [norm_nonneg ζ, ht.2]
    have htri := norm_sub_norm_le (1 : ℂ) ((t : ℂ) * ζ)
    rw [norm_one] at htri
    linarith
  have hQpos : ∀ t ∈ Set.uIcc (0 : ℝ) 1, 0 < Q t := fun t ht => by
    rw [hQeq t]; have := hnorm_lo t ht; positivity
  let g : ℝ → ℝ := fun t => (1 / 2 : ℝ) * Real.log (Q t)
  let gp : ℝ → ℝ := fun t => -((ζ / (1 - (t : ℂ) * ζ)).re)
  have hgp_eq : ∀ t ∈ Set.uIcc (0 : ℝ) 1, gp t = (-(1 - t * a) * a + t * b ^ 2) / Q t := by
    intro t ht
    have hQp := (hQpos t ht).ne'
    dsimp only [gp]
    rw [Complex.div_re, ← Complex.sq_norm, ← hQeq t]
    have hre : (1 - (t : ℂ) * ζ).re = 1 - t * a := by simp [a]
    have him : (1 - (t : ℂ) * ζ).im = -(t * b) := by simp [b]
    rw [hre, him]; change -((a * (1 - t * a) / Q t + b * -(t * b) / Q t)) = _
    field_simp [hQp]; ring
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt g (gp t) t := by
    intro t ht
    have hQp := (hQpos t ht).ne'
    have hd1 : HasDerivAt (fun s : ℝ => 1 - s * a) (-a) t := by
      convert (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).mul_const a) using 1
      · funext s; simp
      · ring
    have hd2 : HasDerivAt (fun s : ℝ => s * b) b t := by
      convert (hasDerivAt_id t).mul_const b using 1
      · funext s; simp
      · ring
    have hdQ : HasDerivAt Q (2 * (1 - t * a) * (-a) + 2 * (t * b) * b) t := by
      have h1 := hd1.pow 2
      have h2 := hd2.pow 2
      convert h1.add h2 using 1; ring
    have hdg : HasDerivAt g ((1 / 2 : ℝ) * ((2 * (1 - t * a) * (-a) + 2 * (t * b) * b) / Q t)) t :=
      (hdQ.log hQp).const_mul (1 / 2 : ℝ)
    rw [hgp_eq t ht]
    have hEqD : (-(1 - t * a) * a + t * b ^ 2) / Q t =
        (1 / 2 : ℝ) * ((2 * (1 - t * a) * (-a) + 2 * (t * b) * b) / Q t) := by
      field_simp [hQp]
    rw [hEqD]; exact hdg
  have hcont_gp : ContinuousOn gp (Set.uIcc (0 : ℝ) 1) := by
    have hQcont : ContinuousOn Q (Set.uIcc (0 : ℝ) 1) := by fun_prop
    have hnum : ContinuousOn (fun t : ℝ => -(1 - t * a) * a + t * b ^ 2) (Set.uIcc (0 : ℝ) 1) := by fun_prop
    exact (hnum.div hQcont fun t ht => (hQpos t ht).ne').congr fun t ht => hgp_eq t ht
  have hftc : ∫ t in (0 : ℝ)..1, gp t = g 1 - g 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_gp.intervalIntegrable
  have hg1 : g 1 = Real.log ‖1 - ζ‖ := by
    dsimp only [g]; rw [hQeq 1]; simp only [Complex.ofReal_one, one_mul, Real.log_pow]; ring
  have hg0 : g 0 = 0 := by
    dsimp only [g, Q]; simp
  rw [hg1, hg0, sub_zero] at hftc
  let rem : ℝ → ℝ := fun t => -(((t : ℂ) ^ 14 * ζ ^ 15 / (1 - (t : ℂ) * ζ)).re)
  have hsplit : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      gp t = -(∑ r ∈ Finset.range 14, t ^ r * (ζ ^ (r + 1)).re) + rem t := by
    intro t ht
    have hne : (1 - (t : ℂ) * ζ) ≠ 0 := fun h => by
      have := hQpos t ht; rw [hQeq t, h, norm_zero, sq, mul_zero] at this; exact lt_irrefl 0 this
    have hgeom : ζ / (1 - (t : ℂ) * ζ) =
        (∑ r ∈ Finset.range 14, (t : ℂ) ^ r * ζ ^ (r + 1)) + (t : ℂ) ^ 14 * ζ ^ 15 / (1 - (t : ℂ) * ζ) := by
      have h1 : (∑ r ∈ Finset.range 14, ((t : ℂ) * ζ) ^ r) * (1 - (t : ℂ) * ζ) = 1 - ((t : ℂ) * ζ) ^ 14 := by
        have := geom_sum_mul ((t : ℂ) * ζ) 14
        linear_combination -this
      have h2 : (∑ r ∈ Finset.range 14, (t : ℂ) ^ r * ζ ^ (r + 1)) =
          ζ * ∑ r ∈ Finset.range 14, ((t : ℂ) * ζ) ^ r := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by rw [mul_pow, pow_succ]; ring
      apply mul_right_cancel₀ hne
      rw [div_mul_cancel₀ _ hne, add_mul, div_mul_cancel₀ _ hne, h2, mul_assoc, h1, mul_pow,
        show (15 : ℕ) = 14 + 1 from rfl, pow_succ]
      ring
    dsimp only [gp, rem]
    rw [hgeom, Complex.add_re, Complex.re_sum]
    have hterm : ∀ r ∈ Finset.range 14, ((t : ℂ) ^ r * ζ ^ (r + 1)).re = t ^ r * (ζ ^ (r + 1)).re := fun r _ => by
      rw [← Complex.ofReal_pow, Complex.re_ofReal_mul]
    rw [Finset.sum_congr rfl hterm]; ring
  have hint_poly : ∫ t in (0 : ℝ)..1, (∑ r ∈ Finset.range 14, t ^ r * (ζ ^ (r + 1)).re) =
      ∑ r ∈ Finset.range 14, (ζ ^ (r + 1)).re / ((r + 1 : ℕ) : ℝ) := by
    rw [intervalIntegral_sum_range (fun r t => t ^ r * (ζ ^ (r + 1)).re) 0 1 14
      (fun r _ => ((continuous_pow r).mul continuous_const).intervalIntegrable 0 1)]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [intervalIntegral.integral_mul_const, integral_pow, one_pow, zero_pow (Nat.succ_ne_zero r), sub_zero]
    push_cast; ring
  have hcont_rem : ContinuousOn rem (Set.uIcc (0 : ℝ) 1) := by
    have hpolyC : ContinuousOn (fun t : ℝ => ∑ r ∈ Finset.range 14, t ^ r * (ζ ^ (r + 1)).re) (Set.uIcc (0 : ℝ) 1) := by
      fun_prop
    refine (hcont_gp.add hpolyC).congr fun t ht => ?_
    have hs := hsplit t ht
    change rem t = gp t + ∑ r ∈ Finset.range 14, t ^ r * (ζ ^ (r + 1)).re
    linarith
  have hlog_eq : Real.log ‖1 - ζ‖ + ∑ r ∈ Finset.range 14, (ζ ^ (r + 1)).re / ((r + 1 : ℕ) : ℝ) =
      ∫ t in (0 : ℝ)..1, rem t := by
    rw [← hftc, ← hint_poly]
    have hcongr : ∫ t in (0 : ℝ)..1, gp t =
        ∫ t in (0 : ℝ)..1, (-(∑ r ∈ Finset.range 14, t ^ r * (ζ ^ (r + 1)).re) + rem t) :=
      intervalIntegral.integral_congr fun t ht => hsplit t ht
    have hpInt : IntervalIntegrable (fun t : ℝ => ∑ r ∈ Finset.range 14, t ^ r * (ζ ^ (r + 1)).re) volume 0 1 := by
      have : Continuous (fun t : ℝ => ∑ r ∈ Finset.range 14, t ^ r * (ζ ^ (r + 1)).re) := by fun_prop
      exact this.intervalIntegrable 0 1
    have hnegInt : IntervalIntegrable (fun t : ℝ => -(∑ r ∈ Finset.range 14, t ^ r * (ζ ^ (r + 1)).re)) volume 0 1 :=
      hpInt.neg
    rw [hcongr, intervalIntegral.integral_add hnegInt hcont_rem.intervalIntegrable, intervalIntegral.integral_neg]
    ring
  rw [hlog_eq]
  have hrem_bnd : ∀ t ∈ Set.Icc (0 : ℝ) 1, |rem t| ≤ t ^ 14 * ((1 / 4 : ℝ) ^ 15 / (3 / 4 : ℝ)) := by
    intro t ht
    have htu : t ∈ Set.uIcc (0 : ℝ) 1 := by rwa [Set.uIcc_of_le (by norm_num)]
    dsimp only [rem]
    rw [abs_neg]
    calc |((t : ℂ) ^ 14 * ζ ^ 15 / (1 - (t : ℂ) * ζ)).re|
        ≤ ‖(t : ℂ) ^ 14 * ζ ^ 15 / (1 - (t : ℂ) * ζ)‖ := Complex.abs_re_le_norm _
      _ = t ^ 14 * ‖ζ‖ ^ 15 / ‖1 - (t : ℂ) * ζ‖ := by
          rw [norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
      _ ≤ t ^ 14 * (1 / 4 : ℝ) ^ 15 / (3 / 4 : ℝ) := by
          have h1 : t ^ 14 * ‖ζ‖ ^ 15 ≤ t ^ 14 * (1 / 4 : ℝ) ^ 15 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg ζ) hζ 15) (pow_nonneg ht.1 14)
          exact div_le_div₀ (by positivity) h1 (by norm_num) (hnorm_lo t htu)
      _ = t ^ 14 * ((1 / 4 : ℝ) ^ 15 / (3 / 4 : ℝ)) := by ring
  have h1 := intervalIntegral.abs_integral_le_integral_abs (f := rem) (μ := volume) (by norm_num : (0 : ℝ) ≤ 1)
  have h2 : ∫ t in (0 : ℝ)..1, |rem t| ≤ ∫ t in (0 : ℝ)..1, t ^ 14 * ((1 / 4 : ℝ) ^ 15 / (3 / 4 : ℝ)) :=
    intervalIntegral.integral_mono_on (by norm_num) hcont_rem.abs.intervalIntegrable
      (((continuous_pow 14).mul continuous_const).intervalIntegrable 0 1) hrem_bnd
  have h3 : ∫ t in (0 : ℝ)..1, t ^ 14 * ((1 / 4 : ℝ) ^ 15 / (3 / 4 : ℝ)) = (1 / 4 : ℝ) ^ 15 / (15 * (3 / 4 : ℝ)) := by
    rw [intervalIntegral.integral_mul_const, integral_pow, one_pow, zero_pow (by decide), sub_zero]
    ring
  exact (h1.trans h2).trans_eq h3


private lemma e_mono_of_step {N : ℕ} {e : ℕ → ℝ} (he : ∀ k < N, e k < e (k + 1)) :
    ∀ {i j : ℕ}, i ≤ j → j ≤ N → e i ≤ e j := by
  intro i j hij hjN
  induction j with
  | zero => obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hij; exact le_rfl
  | succ j ih =>
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact (ih (by omega) (by omega)).trans (he j (by omega)).le

private lemma pwPiece_nonneg {N : ℕ} {e G : ℕ → ℝ} (he : ∀ k < N, e k < e (k + 1))
    (hG : ∀ k ≤ N, 0 ≤ G k) {k : ℕ} (hk : k < N) (y : ℝ) : 0 ≤ pwPiece e G k y := by
  have hlt := he k hk
  unfold pwPiece
  split_ifs with hy
  · exact div_nonneg
      (add_nonneg (mul_nonneg (hG k hk.le) (by linarith [hy.2]))
        (mul_nonneg (hG (k + 1) hk) (by linarith [hy.1])))
      (sub_nonneg.mpr hlt.le)
  · exact le_rfl

private lemma complexPowSumLoop_sound {aIv bIv : Iv} {w : ℂ} {M : List Iv} {fM : ℕ → ℝ}
    (ha : InIv w.re aIv) (hb : InIv w.im bIv)
    (hM : ∀ r ≤ 14, InIv (fM r) (M.getD r ivZero)) :
    ∀ (n r : ℕ) (pRe pIm acc : Iv) (accR : ℝ),
      1 ≤ r → r + n ≤ 15 →
      InIv (w ^ (r - 1)).re pRe → InIv (w ^ (r - 1)).im pIm →
      InIv accR acc →
      InIv (accR - ∑ j ∈ Finset.range n, ((w ^ (r + j)).re / ((r + j : ℕ) : ℝ)) * fM (r + j))
        (complexPowSumLoop aIv bIv M n r pRe pIm acc)
  | 0, _, _, _, _, _, _, _, _, _, hacc => by simpa [complexPowSumLoop] using hacc
  | n + 1, r, pRe, pIm, acc, accR, hr1, hrn, hpRe, hpIm, hacc => by
    unfold complexPowSumLoop; dsimp only
    rcases hnReEq : ivSub (ivMul pRe aIv) (ivMul pIm bIv) with ⟨nRe1, nRe2⟩
    rcases hnImEq : ivAdd (ivMul pRe bIv) (ivMul pIm aIv) with ⟨nIm1, nIm2⟩
    rcases hacEq : ivSub acc (ivMul (ivDivNat (nRe1, nRe2) r) (M.getD r ivZero)) with ⟨ac1, ac2⟩
    dsimp only
    have hrEq : r = (r - 1) + 1 := by omega
    have hpowRe : (w ^ r).re = (w ^ (r - 1)).re * w.re - (w ^ (r - 1)).im * w.im := by
      conv_lhs => rw [hrEq, pow_succ, Complex.mul_re]
    have hpowIm : (w ^ r).im = (w ^ (r - 1)).re * w.im + (w ^ (r - 1)).im * w.re := by
      conv_lhs => rw [hrEq, pow_succ, Complex.mul_im]
    have hnRe : InIv (w ^ r).re (ivSub (ivMul pRe aIv) (ivMul pIm bIv)) := by
      rw [hpowRe]; exact InIv_sub (InIv_mul hpRe ha) (InIv_mul hpIm hb)
    have hnIm : InIv (w ^ r).im (ivAdd (ivMul pRe bIv) (ivMul pIm aIv)) := by
      rw [hpowIm]; exact InIv_add (InIv_mul hpRe hb) (InIv_mul hpIm ha)
    have hdiv : InIv ((w ^ r).re / (r : ℝ)) (ivDivNat (ivSub (ivMul pRe aIv) (ivMul pIm bIv)) r) := by
      have hsc := InIv_scalePos (num := 1) (den := r) (by omega) hnRe
      have heq : ivDivNat (ivSub (ivMul pRe aIv) (ivMul pIm bIv)) r =
          ivScalePos (ivSub (ivMul pRe aIv) (ivMul pIm bIv)) 1 r := by
        rcases ivSub (ivMul pRe aIv) (ivMul pIm bIv) with ⟨x1, x2⟩
        unfold ivDivNat ivScalePos fdiv cdiv; dsimp only
        rw [show Int.mul x1 (Int.ofNat 1) = x1 from Int.mul_one x1,
            show Int.mul x2 (Int.ofNat 1) = x2 from Int.mul_one x2]
      rw [heq]; simpa using hsc
    have hterm : InIv (((w ^ r).re / (r : ℝ)) * fM r)
        (ivMul (ivDivNat (ivSub (ivMul pRe aIv) (ivMul pIm bIv)) r) (M.getD r ivZero)) :=
      InIv_mul hdiv (hM r (by omega))
    rw [hnReEq] at hnRe hdiv hterm
    rw [hnImEq] at hnIm
    have hacc' := InIv_sub hacc hterm
    rw [hacEq] at hacc'
    have hrec := complexPowSumLoop_sound ha hb hM n (r + 1) (nRe1, nRe2) (nIm1, nIm2) (ac1, ac2)
      (accR - ((w ^ r).re / (r : ℝ)) * fM r) (by omega) (by omega)
      (by simpa using hnRe) (by simpa using hnIm) hacc'
    convert hrec using 1
    rw [Finset.sum_range_succ']
    have hshift : ∑ j ∈ Finset.range n, ((w ^ (r + (j + 1))).re / (((r + (j + 1) : ℕ) : ℝ))) * fM (r + (j + 1)) =
        ∑ j ∈ Finset.range n, ((w ^ (r + 1 + j)).re / (((r + 1 + j : ℕ) : ℝ))) * fM (r + 1 + j) :=
      Finset.sum_congr rfl fun j _ => by rw [Nat.add_assoc, Nat.add_comm 1 j]
    rw [hshift, Nat.add_zero]; ring

theorem evalFarNodeComplexPotOpt_sound {N : ℕ} {e G : ℕ → ℝ} {getKnot : Nat → Int}
    {getHeight getSlope : Nat → Iv} {nd : NodeData} {uS vS : Int} {v : Iv}
    (hD : DataValid N e G getKnot getHeight getSlope)
    (hN : NodeValid N e G nd)
    (hres : evalFarNodeComplexPotOpt uS vS nd = some v) :
    InIv (∑ k ∈ Finset.Ico nd.1 nd.2.1,
        ∫ y : ℝ, Real.log ‖((((uS : ℝ) / (S : ℝ)) : ℂ) + (((vS : ℝ) / (S : ℝ)) : ℂ) * Complex.I) - (y : ℂ)‖ * pwPiece e G k y) v := by
  obtain ⟨he, hG, _, _, _, _, _, _⟩ := hD
  rcases nd with ⟨lo, hi, mB, hBi, wHiI, M⟩
  obtain ⟨hlo, hhi, hhPos, hmL, hmR, hMlen, hMval, hMass, _⟩ := hN
  unfold evalFarNodeComplexPotOpt at hres; dsimp only at hres
  cases hBi with | negSucc _ => cases hres | ofNat hBN =>
  cases wHiI with | negSucc _ => cases hres | ofNat wHiN =>
  dsimp only at hres
  set dx := Int.sub uS mB
  set r2N := Nat.add (Nat.mul dx.natAbs dx.natAbs) (Nat.mul vS.natAbs vS.natAbs)
  set s2 := Nat.mul S S
  cases hok : (Nat.ble 1 hBN && Nat.beq M.length 15 &&
      Nat.ble (Nat.mul 16 (Nat.mul hBN hBN)) r2N &&
      Nat.blt r2N (Nat.mul s2 (Nat.pow 2 128)) &&
      Nat.ble s2 (Nat.mul r2N (Nat.pow 2 128))) with
  | false => rw [hok] at hres; cases hres
  | true =>
    rw [hok] at hres; dsimp only at hres
    set r2Iv := ivAdd (ivMul (dx, dx) (dx, dx)) (ivMul (vS, vS) (vS, vS))
    cases hrpos : intLeFast 1 r2Iv.1 with
    | false => rw [hrpos] at hres; cases hres
    | true =>
      rw [hrpos] at hres; dsimp only at hres
      have hvEq : v = ivAdd (complexPowSumLoop
          (ivDivPos (ivMul (Int.ofNat hBN, Int.ofNat hBN) (dx, dx)) r2Iv)
          (ivDivPos (ivNeg (ivMul (Int.ofNat hBN, Int.ofNat hBN) (vS, vS))) r2Iv)
          M 14 1 ivOne ivZero
          (ivMul (ivScalePos (ivLogRat r2N s2) 1 2) (M.getD 0 ivZero)))
          (Int.neg (Int.ofNat (Nat.add 1 (Nat.div wHiN (Nat.pow 2 33)))),
           Int.ofNat (Nat.add 1 (Nat.div wHiN (Nat.pow 2 33)))) := (Option.some.inj hres).symm
      subst hvEq
      simp only [Bool.and_eq_true] at hok
      have hh1 : 1 ≤ hBN := Nat.ble_eq.mp hok.1.1.1.1
      have h16 : 16 * (hBN * hBN) ≤ r2N := Nat.ble_eq.mp hok.1.1.2
      have hr2_lt : r2N < s2 * 2 ^ 128 := Nat.blt_eq.mp hok.1.2
      have hr2_ge : s2 ≤ r2N * 2 ^ 128 := Nat.ble_eq.mp hok.2
      have hr2_pos : 0 < r2N := by nlinarith
      have hs2_pos : 0 < s2 := Nat.mul_pos S_pos S_pos
      have hr2Iv_pos : 0 < r2Iv.1 := by
        cases h1 : r2Iv.1 with
        | negSucc _ => rw [h1] at hrpos; cases hrpos
        | ofNat n =>
          rw [h1] at hrpos; dsimp only [intLeFast] at hrpos
          have hn : 1 ≤ n := Nat.ble_eq.mp hrpos
          change (0 : Int) < (n : Int); omega
      set z : ℂ := (((uS : ℝ) / (S : ℝ)) : ℂ) + (((vS : ℝ) / (S : ℝ)) : ℂ) * Complex.I
      set mBR : ℝ := (mB : ℝ) / (S : ℝ)
      set hBR : ℝ := (hBN : ℝ) / (S : ℝ)
      set dC : ℂ := z - (mBR : ℂ)
      have hhBR_pos : 0 < hBR := div_pos (by exact_mod_cast hh1) Sr_pos
      have hdC_re : dC.re = (dx : ℝ) / (S : ℝ) := by
        have hre : z.re = (uS : ℝ) / (S : ℝ) := by
          dsimp only [z]
          have h1 : (((uS : ℝ) / (S : ℝ)) : ℂ) = Complex.ofReal ((uS : ℝ) / (S : ℝ)) := by push_cast; rfl
          have h2 : (((vS : ℝ) / (S : ℝ)) : ℂ) = Complex.ofReal ((vS : ℝ) / (S : ℝ)) := by push_cast; rfl
          rw [h1, h2]; simp
        dsimp only [dC, mBR, dx]
        rw [Complex.sub_re, hre, Complex.ofReal_re]
        change (uS : ℝ) / S - (mB : ℝ) / S = ((uS - mB : Int) : ℝ) / S
        push_cast; rw [sub_div]
      have hdC_im : dC.im = (vS : ℝ) / (S : ℝ) := by
        have him : z.im = (vS : ℝ) / (S : ℝ) := by
          dsimp only [z]
          have h1 : (((uS : ℝ) / (S : ℝ)) : ℂ) = Complex.ofReal ((uS : ℝ) / (S : ℝ)) := by push_cast; rfl
          have h2 : (((vS : ℝ) / (S : ℝ)) : ℂ) = Complex.ofReal ((vS : ℝ) / (S : ℝ)) := by push_cast; rfl
          rw [h1, h2]; simp
        dsimp only [dC, mBR]; rw [Complex.sub_im, him, Complex.ofReal_im, sub_zero]
      have hnorm_sq : ‖dC‖ ^ 2 = (r2N : ℝ) / (s2 : ℝ) := by
        rw [Complex.sq_norm, Complex.normSq_apply, hdC_re, hdC_im]
        have hdx2 : ((dx : ℝ)) ^ 2 = ((dx.natAbs * dx.natAbs : ℕ) : ℝ) := by
          push_cast; rw [← sq, ← sq_abs (dx : ℝ), ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        have hv2 : ((vS : ℝ)) ^ 2 = ((vS.natAbs * vS.natAbs : ℕ) : ℝ) := by
          push_cast; rw [← sq, ← sq_abs (vS : ℝ), ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        have hr2R : (r2N : ℝ) = ((dx.natAbs * dx.natAbs : ℕ) : ℝ) + ((vS.natAbs * vS.natAbs : ℕ) : ℝ) := by
          change ((dx.natAbs * dx.natAbs + vS.natAbs * vS.natAbs : ℕ) : ℝ) = _
          push_cast; ring
        have hs2R : (s2 : ℝ) = (S : ℝ) ^ 2 := by
          change ((S * S : ℕ) : ℝ) = _; push_cast; ring
        rw [hr2R, hs2R, ← hdx2, ← hv2]; field_simp [Sr_pos.ne']
      have hdC_pos : 0 < ‖dC‖ := by
        have : 0 < ‖dC‖ ^ 2 := by rw [hnorm_sq]; positivity
        nlinarith [norm_nonneg dC]
      have hdC_ne : dC ≠ 0 := norm_pos_iff.mp hdC_pos
      have hratio : hBR / ‖dC‖ ≤ 1 / 4 := by
        have hsq : (hBR / ‖dC‖) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
          rw [div_pow, hnorm_sq]
          have h16R : (16 : ℝ) * ((hBN : ℝ) ^ 2) ≤ (r2N : ℝ) := by
            have h16' : (16 : ℝ) * ((hBN : ℝ) * (hBN : ℝ)) ≤ (r2N : ℝ) := by exact_mod_cast h16
            linarith [sq (hBN : ℝ)]
          have hs2R : (s2 : ℝ) = (S : ℝ) ^ 2 := by
            change ((S * S : ℕ) : ℝ) = _; push_cast; ring
          rw [hs2R]; dsimp only [hBR]; rw [div_pow]
          have hr2Rpos : (0 : ℝ) < (r2N : ℝ) := by exact_mod_cast hr2_pos
          rw [div_div_div_cancel_right₀ (pow_ne_zero 2 Sr_pos.ne')]
          rw [div_le_iff₀ hr2Rpos]; linarith
        nlinarith [div_nonneg hhBR_pos.le hdC_pos.le]
      have hr2_in : InIv (‖dC‖ ^ 2) r2Iv := by
        have hsq : ‖dC‖ ^ 2 = ((dx : ℝ) / S) * ((dx : ℝ) / S) + ((vS : ℝ) / S) * ((vS : ℝ) / S) := by
          rw [Complex.sq_norm, Complex.normSq_apply, hdC_re, hdC_im]
        rw [hsq]
        exact InIv_add (InIv_mul (InIv_pt dx) (InIv_pt dx)) (InIv_mul (InIv_pt vS) (InIv_pt vS))
      set wC : ℂ := (hBR : ℂ) / dC
      have hwC_norm : ‖wC‖ ≤ 1 / 4 := by
        dsimp only [wC]; rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hhBR_pos]; exact hratio
      have hwC_re : wC.re = (hBR * ((dx : ℝ) / S)) / ‖dC‖ ^ 2 := by
        dsimp only [wC]; rw [Complex.div_re, Complex.ofReal_re, Complex.ofReal_im, hdC_re, ← Complex.sq_norm]; ring
      have hwC_im : wC.im = (-(hBR * ((vS : ℝ) / S))) / ‖dC‖ ^ 2 := by
        dsimp only [wC]; rw [Complex.div_im, Complex.ofReal_re, Complex.ofReal_im, hdC_im, ← Complex.sq_norm]; ring
      have haIn : InIv wC.re (ivDivPos (ivMul (Int.ofNat hBN, Int.ofNat hBN) (dx, dx)) r2Iv) := by
        rw [hwC_re]
        exact InIv_divPos hr2Iv_pos (InIv_mul (InIv_pt (Int.ofNat hBN)) (InIv_pt dx)) hr2_in
      have hbIn : InIv wC.im (ivDivPos (ivNeg (ivMul (Int.ofNat hBN, Int.ofNat hBN) (vS, vS))) r2Iv) := by
        rw [hwC_im]
        exact InIv_divPos hr2Iv_pos (InIv_neg (InIv_mul (InIv_pt (Int.ofNat hBN)) (InIv_pt vS))) hr2_in
      have hlogIn : InIv (Real.log ‖dC‖) (ivScalePos (ivLogRat r2N s2) 1 2) := by
        have hl := InIv_logRat hr2_pos hs2_pos hr2_lt hr2_ge
        have hsc := InIv_scalePos (num := 1) (den := 2) (by decide) hl
        have heq : Real.log ((r2N : ℝ) / (s2 : ℝ)) * ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = Real.log ‖dC‖ := by
          rw [← hnorm_sq, Real.log_pow]; push_cast; ring
        rwa [heq] at hsc
      have hfM : ∀ r ≤ 14, InIv (blockNormMoment e G lo hi mBR hBR r) (M.getD r ivZero) := fun r hr => by
        simpa [mBR, hBR] using hMval r (by dsimp [P_ORD]; exact hr)
      set mainVal : ℝ := Real.log ‖dC‖ * blockNormMoment e G lo hi mBR hBR 0 -
          ∑ j ∈ Finset.range 14, ((wC ^ (1 + j)).re / ((1 + j : ℕ) : ℝ)) * blockNormMoment e G lo hi mBR hBR (1 + j)
      have hmainIn : InIv mainVal
          (complexPowSumLoop (ivDivPos (ivMul (Int.ofNat hBN, Int.ofNat hBN) (dx, dx)) r2Iv)
            (ivDivPos (ivNeg (ivMul (Int.ofNat hBN, Int.ofNat hBN) (vS, vS))) r2Iv)
            M 14 1 ivOne ivZero (ivMul (ivScalePos (ivLogRat r2N s2) 1 2) (M.getD 0 ivZero))) :=
        complexPowSumLoop_sound haIn hbIn hfM 14 1 ivOne ivZero _ _ le_rfl le_rfl
          (by simpa using InIv_one) (by simpa using InIv_zero) (InIv_mul hlogIn (hfM 0 (Nat.zero_le _)))
      set exactVal : ℝ := ∑ k ∈ Finset.Ico lo hi, ∫ y : ℝ, Real.log ‖z - (y : ℂ)‖ * pwPiece e G k y
      set epsR : ℝ := (1 / 4 : ℝ) ^ 15 / (15 * (3 / 4 : ℝ))
      have hpiece_bnd : ∀ k ∈ Finset.Ico lo hi,
          |(∫ y : ℝ, Real.log ‖z - (y : ℂ)‖ * pwPiece e G k y) -
            (Real.log ‖dC‖ * (∫ y : ℝ, pwPiece e G k y) -
              ∑ j ∈ Finset.range 14, ((wC ^ (1 + j)).re / ((1 + j : ℕ) : ℝ)) *
                ∫ y : ℝ, ((y - mBR) / hBR) ^ (1 + j) * pwPiece e G k y)| ≤
          epsR * ∫ y : ℝ, pwPiece e G k y := by
        intro k hk
        have hk' := Finset.mem_Ico.mp hk
        have hkN : k < N := lt_of_lt_of_le hk'.2 hhi
        have hIcc : ∀ y, e k ≤ y → y < e (k + 1) → |(y - mBR) / hBR| ≤ 1 := by
          intro y hy1 hy2
          have h1 : e lo ≤ e k := e_mono_of_step he hk'.1 (by omega)
          have h2 : e (k + 1) ≤ e hi := e_mono_of_step he hk'.2 hhi
          have hmL' : mBR - hBR ≤ e lo := by simpa [mBR, hBR] using hmL
          have hmR' : e hi ≤ mBR + hBR := by simpa [mBR, hBR] using hmR
          rw [abs_div, abs_of_pos hhBR_pos, div_le_one hhBR_pos, abs_le]
          constructor <;> linarith
        have hpt : ∀ y : ℝ,
            |Real.log ‖z - (y : ℂ)‖ * pwPiece e G k y -
              (Real.log ‖dC‖ * pwPiece e G k y -
                ∑ j ∈ Finset.range 14, ((wC ^ (1 + j)).re / ((1 + j : ℕ) : ℝ)) *
                  (((y - mBR) / hBR) ^ (1 + j) * pwPiece e G k y))| ≤
            epsR * pwPiece e G k y := by
          intro y
          by_cases hy : e k ≤ y ∧ y < e (k + 1)
          · have hpw0 : 0 ≤ pwPiece e G k y := pwPiece_nonneg he hG hkN y
            set t : ℝ := (y - mBR) / hBR
            have ht1 : |t| ≤ 1 := hIcc y hy.1 hy.2
            set ζ : ℂ := (t : ℂ) * wC
            have hζ : ‖ζ‖ ≤ 1 / 4 := by
              dsimp only [ζ]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
              calc |t| * ‖wC‖ ≤ 1 * (1 / 4) := mul_le_mul ht1 hwC_norm (norm_nonneg _) zero_le_one
                _ = 1 / 4 := one_mul _
            have hfac : z - (y : ℂ) = dC * (1 - ζ) := by
              dsimp only [ζ, wC, t]
              have hhNe : (hBR : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hhBR_pos.ne'
              push_cast; field_simp [hdC_ne, hhNe]
              dsimp only [dC]; ring
            have h1z_ne : ‖1 - ζ‖ ≠ 0 := by
              have htri := norm_sub_norm_le (1 : ℂ) ζ
              rw [norm_one] at htri; linarith
            have hlog_fac : Real.log ‖z - (y : ℂ)‖ = Real.log ‖dC‖ + Real.log ‖1 - ζ‖ := by
              rw [hfac, norm_mul, Real.log_mul hdC_pos.ne' h1z_ne]
            have hpow_re : ∀ j ∈ Finset.range 14, (ζ ^ (j + 1)).re = (wC ^ (1 + j)).re * t ^ (1 + j) := fun j _ => by
              dsimp only [ζ]; rw [mul_pow, ← Complex.ofReal_pow, Complex.re_ofReal_mul, Nat.add_comm j 1]; ring
            have herr := complex_log_one_sub_taylor ζ hζ
            have hrew : Real.log ‖z - (y : ℂ)‖ * pwPiece e G k y -
                (Real.log ‖dC‖ * pwPiece e G k y -
                  ∑ j ∈ Finset.range 14, ((wC ^ (1 + j)).re / ((1 + j : ℕ) : ℝ)) *
                    (t ^ (1 + j) * pwPiece e G k y)) =
                (Real.log ‖1 - ζ‖ + ∑ j ∈ Finset.range 14, (ζ ^ (j + 1)).re / ((j + 1 : ℕ) : ℝ)) * pwPiece e G k y := by
              rw [hlog_fac, add_mul, add_mul, Finset.sum_mul]
              have hsc : ∑ j ∈ Finset.range 14, ((wC ^ (1 + j)).re / ((1 + j : ℕ) : ℝ)) * (t ^ (1 + j) * pwPiece e G k y) =
                  ∑ j ∈ Finset.range 14, (ζ ^ (j + 1)).re / ((j + 1 : ℕ) : ℝ) * pwPiece e G k y := by
                refine Finset.sum_congr rfl fun j hj => ?_
                rw [hpow_re j hj, Nat.add_comm 1 j]; ring
              rw [hsc]; ring
            rw [hrew, abs_mul, abs_of_nonneg hpw0]
            exact mul_le_mul_of_nonneg_right herr hpw0
          · have hp0 : pwPiece e G k y = 0 := by unfold pwPiece; simp only [hy, ↓reduceIte]
            simp [hp0]
        let pieceFn : ℝ → ℝ := fun y => (G k * (e (k + 1) - y) + G (k + 1) * (y - e k)) / (e (k + 1) - e k)
        have hcont_piece : Continuous pieceFn := by dsimp only [pieceFn]; fun_prop
        have hpw_ind : (fun y : ℝ => pwPiece e G k y) = Set.indicator (Set.Ico (e k) (e (k + 1))) pieceFn := by
          funext y; unfold pwPiece
          split_ifs with hy
          · rw [Set.indicator_of_mem (Set.mem_Ico.mpr hy)]
          · rw [Set.indicator_of_notMem (fun h => hy (Set.mem_Ico.mp h))]
        have hint_pw : Integrable (fun y : ℝ => pwPiece e G k y) := by
          rw [hpw_ind]
          exact (integrable_indicator_iff measurableSet_Ico).mpr
            (hcont_piece.integrableOn_Icc.mono_set Ico_subset_Icc_self)
        have hint_pow : ∀ j : ℕ, Integrable (fun y : ℝ => ((y - mBR) / hBR) ^ j * pwPiece e G k y) := fun j => by
          have h1 : (fun y : ℝ => ((y - mBR) / hBR) ^ j * pwPiece e G k y) =
              Set.indicator (Set.Ico (e k) (e (k + 1))) (fun y : ℝ => ((y - mBR) / hBR) ^ j * pieceFn y) := by
            funext y; rw [congrFun hpw_ind y]; by_cases hy : y ∈ Set.Ico (e k) (e (k + 1))
            · simp only [Set.indicator_of_mem hy]
            · simp only [Set.indicator_of_notMem hy, mul_zero]
          rw [h1]
          exact (integrable_indicator_iff measurableSet_Ico).mpr
            ((((continuous_id.sub continuous_const).div_const hBR).pow j |>.mul hcont_piece).integrableOn_Icc.mono_set Ico_subset_Icc_self)
        have hint_log : Integrable (fun y : ℝ => Real.log ‖z - (y : ℂ)‖ * pwPiece e G k y) := by
          have hcont : ContinuousOn (fun y : ℝ => Real.log ‖z - (y : ℂ)‖ * pieceFn y) (Set.Icc (e k) (e (k + 1))) := by
            refine ContinuousOn.mul ?_ hcont_piece.continuousOn
            refine ContinuousOn.log (by fun_prop) fun y hy => ?_
            have h1 : e lo ≤ e k := e_mono_of_step he hk'.1 (by omega)
            have h2 : e (k + 1) ≤ e hi := e_mono_of_step he hk'.2 hhi
            have hmL' : mBR - hBR ≤ e lo := by simpa [mBR, hBR] using hmL
            have hmR' : e hi ≤ mBR + hBR := by simpa [mBR, hBR] using hmR
            have hy_bnd : |y - mBR| ≤ hBR := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
            have hsub : z - (y : ℂ) = dC - ((y - mBR : ℝ) : ℂ) := by dsimp only [dC]; push_cast; ring
            have hge : ‖z - (y : ℂ)‖ ≥ (3 / 4 : ℝ) * ‖dC‖ := by
              rw [hsub]
              have htri := norm_sub_norm_le dC ((y - mBR : ℝ) : ℂ)
              rw [Complex.norm_real, Real.norm_eq_abs] at htri
              have h4 : hBR ≤ (1 / 4 : ℝ) * ‖dC‖ := (div_le_iff₀ hdC_pos).mp hratio
              linarith
            exact ne_of_gt (lt_of_lt_of_le (mul_pos (by norm_num) hdC_pos) hge)
          have h1 : (fun y : ℝ => Real.log ‖z - (y : ℂ)‖ * pwPiece e G k y) =
              Set.indicator (Set.Ico (e k) (e (k + 1))) (fun y : ℝ => Real.log ‖z - (y : ℂ)‖ * pieceFn y) := by
            funext y; rw [congrFun hpw_ind y]; by_cases hy : y ∈ Set.Ico (e k) (e (k + 1))
            · simp only [Set.indicator_of_mem hy]
            · simp only [Set.indicator_of_notMem hy, mul_zero]
          rw [h1]
          exact (integrable_indicator_iff measurableSet_Ico).mpr
            ((hcont.integrableOn_Icc).mono_set Ico_subset_Icc_self)
        have hint_sum : Integrable (fun y : ℝ => ∑ j ∈ Finset.range 14,
            ((wC ^ (1 + j)).re / ((1 + j : ℕ) : ℝ)) * (((y - mBR) / hBR) ^ (1 + j) * pwPiece e G k y)) :=
          integrable_sum_range (fun j y => ((wC ^ (1 + j)).re / ((1 + j : ℕ) : ℝ)) * (((y - mBR) / hBR) ^ (1 + j) * pwPiece e G k y))
            14 (fun j _ => (hint_pow (1 + j)).const_mul _)
        have hint_sub : Integrable (fun y : ℝ => Real.log ‖dC‖ * pwPiece e G k y -
            ∑ j ∈ Finset.range 14, ((wC ^ (1 + j)).re / ((1 + j : ℕ) : ℝ)) * (((y - mBR) / hBR) ^ (1 + j) * pwPiece e G k y)) :=
          (hint_pw.const_mul _).sub hint_sum
        have hlin : (∫ y : ℝ, Real.log ‖z - (y : ℂ)‖ * pwPiece e G k y) -
            (Real.log ‖dC‖ * (∫ y : ℝ, pwPiece e G k y) -
              ∑ j ∈ Finset.range 14, ((wC ^ (1 + j)).re / ((1 + j : ℕ) : ℝ)) *
                ∫ y : ℝ, ((y - mBR) / hBR) ^ (1 + j) * pwPiece e G k y) =
            ∫ y : ℝ, (Real.log ‖z - (y : ℂ)‖ * pwPiece e G k y -
              (Real.log ‖dC‖ * pwPiece e G k y -
                ∑ j ∈ Finset.range 14, ((wC ^ (1 + j)).re / ((1 + j : ℕ) : ℝ)) *
                  (((y - mBR) / hBR) ^ (1 + j) * pwPiece e G k y))) := by
          rw [integral_sub hint_log hint_sub,
            integral_sub (hint_pw.const_mul _) hint_sum, integral_const_mul,
            integral_sum_range (fun j y => ((wC ^ (1 + j)).re / ((1 + j : ℕ) : ℝ)) * (((y - mBR) / hBR) ^ (1 + j) * pwPiece e G k y))
              14 (fun j _ => (hint_pow (1 + j)).const_mul _)]
          congr 2; refine Finset.sum_congr rfl fun j _ => (integral_const_mul _ _).symm
        rw [hlin]
        have habs_int : |∫ y : ℝ, (Real.log ‖z - (y : ℂ)‖ * pwPiece e G k y -
              (Real.log ‖dC‖ * pwPiece e G k y -
                ∑ j ∈ Finset.range 14, ((wC ^ (1 + j)).re / ((1 + j : ℕ) : ℝ)) *
                  (((y - mBR) / hBR) ^ (1 + j) * pwPiece e G k y)))| ≤
            ∫ y : ℝ, |Real.log ‖z - (y : ℂ)‖ * pwPiece e G k y -
              (Real.log ‖dC‖ * pwPiece e G k y -
                ∑ j ∈ Finset.range 14, ((wC ^ (1 + j)).re / ((1 + j : ℕ) : ℝ)) *
                  (((y - mBR) / hBR) ^ (1 + j) * pwPiece e G k y))| := by
          have hni := norm_integral_le_integral_norm (μ := volume) (fun y : ℝ => Real.log ‖z - (y : ℂ)‖ * pwPiece e G k y -
              (Real.log ‖dC‖ * pwPiece e G k y -
                ∑ j ∈ Finset.range 14, ((wC ^ (1 + j)).re / ((1 + j : ℕ) : ℝ)) *
                  (((y - mBR) / hBR) ^ (1 + j) * pwPiece e G k y)))
          simpa only [Real.norm_eq_abs] using hni
        have hmono : ∫ y : ℝ, |Real.log ‖z - (y : ℂ)‖ * pwPiece e G k y -
              (Real.log ‖dC‖ * pwPiece e G k y -
                ∑ j ∈ Finset.range 14, ((wC ^ (1 + j)).re / ((1 + j : ℕ) : ℝ)) *
                  (((y - mBR) / hBR) ^ (1 + j) * pwPiece e G k y))| ≤
            ∫ y : ℝ, epsR * pwPiece e G k y :=
          integral_mono (hint_log.sub ((hint_pw.const_mul _).sub hint_sum)).abs (hint_pw.const_mul _) hpt
        exact (habs_int.trans hmono).trans_eq (integral_const_mul _ _)
      have hmain_sum : mainVal = ∑ k ∈ Finset.Ico lo hi,
          (Real.log ‖dC‖ * (∫ y, pwPiece e G k y) -
            ∑ j ∈ Finset.range 14, ((wC ^ (1 + j)).re / ((1 + j : ℕ) : ℝ)) *
              ∫ y, ((y - mBR) / hBR) ^ (1 + j) * pwPiece e G k y) := by
        dsimp only [mainVal]; unfold blockNormMoment
        simp only [pow_zero, one_mul, Finset.mul_sum, Finset.sum_sub_distrib]
        congr 1; rw [Finset.sum_comm]
      have hdiff : |exactVal - mainVal| ≤ epsR * ∑ k ∈ Finset.Ico lo hi, ∫ y, pwPiece e G k y := by
        rw [hmain_sum]; dsimp only [exactVal]; rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hpiece_bnd)
      have heps_lt : epsR ≤ 1 / (2 ^ 33 : ℝ) := by dsimp only [epsR]; norm_num
      have hmass0 : 0 ≤ ∑ k ∈ Finset.Ico lo hi, ∫ y, pwPiece e G k y :=
        Finset.sum_nonneg fun k hk => integral_nonneg (pwPiece_nonneg he hG (lt_of_lt_of_le (Finset.mem_Ico.mp hk).2 hhi))
      have htail_in : InIv (exactVal - mainVal)
          (Int.neg (Int.ofNat (Nat.add 1 (Nat.div wHiN (Nat.pow 2 33)))),
           Int.ofNat (Nat.add 1 (Nat.div wHiN (Nat.pow 2 33)))) := by
        have hSdiff : (S : ℝ) * |exactVal - mainVal| ≤ ((1 + wHiN / 2 ^ 33 : ℕ) : ℝ) := by
          have h1 : (S : ℝ) * |exactVal - mainVal| ≤ epsR * ((S : ℝ) * ∑ k ∈ Finset.Ico lo hi, ∫ y, pwPiece e G k y) := by
            have := mul_le_mul_of_nonneg_left hdiff Sr_pos.le; linarith
          have h2 : epsR * ((S : ℝ) * ∑ k ∈ Finset.Ico lo hi, ∫ y, pwPiece e G k y) ≤ (1 / (2 ^ 33 : ℝ)) * (wHiN : ℝ) := by
            have hM' : (S : ℝ) * ∑ k ∈ Finset.Ico lo hi, ∫ y, pwPiece e G k y ≤ (wHiN : ℝ) := by
              simpa using hMass
            exact mul_le_mul heps_lt hM' (mul_nonneg Sr_pos.le hmass0) (by positivity)
          have h3 : (1 / (2 ^ 33 : ℝ)) * (wHiN : ℝ) ≤ ((1 + wHiN / 2 ^ 33 : ℕ) : ℝ) := by
            have hdiv : wHiN < (wHiN / 2 ^ 33 + 1) * 2 ^ 33 := by
              have := Nat.div_add_mod wHiN (2 ^ 33)
              have hmod := Nat.mod_lt wHiN (by decide : 0 < 2 ^ 33)
              omega
            have hdivR : (wHiN : ℝ) ≤ ((1 + wHiN / 2 ^ 33 : ℕ) : ℝ) * (2 ^ 33 : ℝ) := by
              have : wHiN ≤ (1 + wHiN / 2 ^ 33) * 2 ^ 33 := by omega
              exact_mod_cast this
            linarith
          exact (h1.trans h2).trans h3
        have habs := abs_le.mp (show |(S : ℝ) * (exactVal - mainVal)| ≤ ((1 + wHiN / 2 ^ 33 : ℕ) : ℝ) by
          rw [abs_mul, abs_of_pos Sr_pos]; exact hSdiff)
        refine ⟨?_, ?_⟩
        · dsimp only
          change (((-(Int.ofNat (1 + wHiN / 2 ^ 33)) : Int) : ℝ)) ≤ _
          rw [Int.cast_neg]
          change -(((1 + wHiN / 2 ^ 33 : ℕ) : ℝ)) ≤ _; linarith [habs.1]
        · dsimp only
          change _ ≤ (((1 + wHiN / 2 ^ 33 : ℕ) : ℝ))
          linarith [habs.2]
      have htot := InIv_add hmainIn htail_in
      simpa [exactVal] using htot

theorem evalComplexPotTree_sound {N : ℕ} {e G : ℕ → ℝ} {getTree : Nat → TreeNode}
    {getKnot : Nat → Int} {getHeight getSlope : Nat → Iv}
    (hD : DataValid N e G getKnot getHeight getSlope) (hT : TreeValid N e G getTree)
    (uS vS : Int) :
    ∀ (fuel idB : ℕ),
      (evalComplexPotTree getTree getKnot getHeight getSlope uS vS fuel idB).1 = true →
      InIv (∑ k ∈ Finset.Ico (getTree idB).1.1 (getTree idB).1.2.1,
        ∫ y : ℝ, Real.log ‖((((uS : ℝ) / (S : ℝ)) : ℂ) + (((vS : ℝ) / (S : ℝ)) : ℂ) * Complex.I) - (y : ℂ)‖ * pwPiece e G k y)
        (evalComplexPotTree getTree getKnot getHeight getSlope uS vS fuel idB).2 := by
  intro fuel
  induction fuel with
  | zero => intro _ h; simp [evalComplexPotTree] at h
  | succ fuel ih =>
    intro idB hok
    unfold evalComplexPotTree at hok ⊢; dsimp only at hok ⊢
    obtain ⟨hVB, _, hChB⟩ := hT idB
    rcases htB : getTree idB with ⟨nd, lId, rId⟩
    rw [htB] at hVB hChB hok; dsimp only at hVB hChB hok ⊢
    cases hfar : evalFarNodeComplexPotOpt uS vS nd with
    | some v =>
      simp only [hfar] at hok ⊢
      exact evalFarNodeComplexPotOpt_sound hD hVB hfar
    | none =>
      simp only [hfar] at hok ⊢
      cases hleaf : Nat.beq nd.2.1 (Nat.add nd.1 1) with
      | true =>
        simp only [hleaf] at hok ⊢
        have hhiEq : nd.2.1 = nd.1 + 1 := Nat.eq_of_beq_eq_true hleaf
        cases hv0 : (vS == 0) with
        | false => simp only [hv0] at hok; simp at hok
        | true =>
          simp only [hv0] at hok ⊢
          have hvZ : vS = 0 := beq_iff_eq.mp hv0
          cases hseg : evalRealSegPotOpt getKnot getHeight getSlope uS nd.1 with
          | none => simp only [hseg] at hok; simp at hok
          | some v =>
            simp only [hseg] at hok ⊢
            have hloN : nd.1 < N := by have := hVB.1; have := hVB.2.1; omega
            have h1 := evalRealSegPotOpt_sound hD hloN hseg
            rw [hhiEq, Nat.Ico_succ_singleton, Finset.sum_singleton, hvZ]
            simpa using h1
      | false =>
        simp only [hleaf] at hok ⊢
        have hnotLeaf : nd.2.1 ≠ nd.1 + 1 := by
          intro h; change Nat.beq _ (_ + 1) = false at hleaf; rw [h, Nat.beq_refl] at hleaf; cases hleaf
        obtain ⟨hL1, hMid, hR2⟩ := hChB hnotLeaf
        have hLlo := (hT lId).1.1
        have hRlo := (hT rId).1.1
        cases hrL : evalComplexPotTree getTree getKnot getHeight getSlope uS vS fuel lId with
        | mk okL vL =>
          cases okL with
          | false => simp only [hrL] at hok; simp at hok
          | true =>
            simp only [hrL] at hok ⊢
            cases hrR : evalComplexPotTree getTree getKnot getHeight getSlope uS vS fuel rId with
            | mk okR vR =>
              cases okR with
              | false => simp only [hrR] at hok; simp at hok
              | true =>
                simp only [hrR] at hok ⊢
                have h1 := ih lId (by rw [hrL])
                have h2 := ih rId (by rw [hrR])
                rw [hrL] at h1; rw [hrR] at h2; dsimp only at h1 h2
                have hsplit : ∑ k ∈ Finset.Ico nd.1 nd.2.1,
                      ∫ y : ℝ, Real.log ‖((((uS : ℝ) / (S : ℝ)) : ℂ) + (((vS : ℝ) / (S : ℝ)) : ℂ) * Complex.I) - (y : ℂ)‖ * pwPiece e G k y =
                    (∑ k ∈ Finset.Ico (getTree lId).1.1 (getTree lId).1.2.1,
                      ∫ y : ℝ, Real.log ‖((((uS : ℝ) / (S : ℝ)) : ℂ) + (((vS : ℝ) / (S : ℝ)) : ℂ) * Complex.I) - (y : ℂ)‖ * pwPiece e G k y) +
                    (∑ k ∈ Finset.Ico (getTree rId).1.1 (getTree rId).1.2.1,
                      ∫ y : ℝ, Real.log ‖((((uS : ℝ) / (S : ℝ)) : ℂ) + (((vS : ℝ) / (S : ℝ)) : ℂ) * Complex.I) - (y : ℂ)‖ * pwPiece e G k y) := by
                  rw [← hL1, ← hR2, ← hMid]
                  exact (Finset.sum_Ico_consecutive _ hLlo.le (hMid.le.trans hRlo.le)).symm
                rw [hsplit]
                exact InIv_add h1 h2


noncomputable def polyOfListZ : List Int → ℤ[X]
  | [] => 0
  | c :: cs => Polynomial.C c + Polynomial.X * polyOfListZ cs

private lemma ivAbsLoNat_le {x : ℝ} {iv : Iv} (hx : InIv x iv) :
    (ivAbsLoNat iv : ℝ) ≤ (S : ℝ) * |x| := by
  rcases iv with ⟨a, b⟩
  rcases hx with ⟨h1, h2⟩
  unfold ivAbsLoNat
  cases a with
  | ofNat m =>
    cases b with
    | ofNat _ =>
      have hm : (m : ℝ) ≤ (S : ℝ) * x := by simpa using h1
      have hx0 : 0 ≤ x := by nlinarith [Sr_pos, Nat.cast_nonneg (α := ℝ) m]
      rw [abs_of_nonneg hx0]; exact hm
    | negSucc _ => simp; positivity
  | negSucc _ =>
    cases b with
    | ofNat _ => simp; positivity
    | negSucc n =>
      have hn : (S : ℝ) * x ≤ -((n + 1 : ℕ) : ℝ) := by
        have : ((Int.negSucc n : ℤ) : ℝ) = -((n + 1 : ℕ) : ℝ) := by push_cast; ring
        linarith
      have hx0 : x ≤ 0 := by nlinarith [Sr_pos, Nat.cast_nonneg (α := ℝ) (n + 1)]
      rw [abs_of_nonpos hx0]; linarith

private lemma ivAbsHiNat_ge {x : ℝ} {iv : Iv} (hx : InIv x iv) :
    (S : ℝ) * |x| ≤ (ivAbsHiNat iv : ℝ) := by
  rcases iv with ⟨a, b⟩
  rcases hx with ⟨h1, h2⟩
  unfold ivAbsHiNat
  have ha : -(a.natAbs : ℝ) ≤ (a : ℝ) := by
    rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]; exact neg_abs_le (a : ℝ)
  have hb : (b : ℝ) ≤ (b.natAbs : ℝ) := by
    rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]; exact le_abs_self (b : ℝ)
  have hm1 : (a.natAbs : ℝ) ≤ ((max a.natAbs b.natAbs : ℕ) : ℝ) := by exact_mod_cast le_max_left a.natAbs b.natAbs
  have hm2 : (b.natAbs : ℝ) ≤ ((max a.natAbs b.natAbs : ℕ) : ℝ) := by exact_mod_cast le_max_right a.natAbs b.natAbs
  rw [← abs_of_pos Sr_pos, ← abs_mul, abs_le]
  exact ⟨by linarith, by linarith⟩

private lemma polyOfListZ_coeff : ∀ (cs : List Int) (k : ℕ),
    (polyOfListZ cs).coeff k = cs.getD k 0
  | [], k => by simp [polyOfListZ]
  | c :: cs, 0 => by simp [polyOfListZ]
  | c :: cs, k + 1 => by
    simp only [polyOfListZ, Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add,
      Polynomial.coeff_X_mul, List.getD_cons_succ]
    exact polyOfListZ_coeff cs k

private lemma polyOfListZ_natDegree_le : ∀ (cs : List Int),
    (polyOfListZ cs).natDegree ≤ cs.length - 1
  | [] => by simp [polyOfListZ]
  | [c] => by simp [polyOfListZ]
  | c :: c1 :: cs => by
    have ih := polyOfListZ_natDegree_le (c1 :: cs)
    unfold polyOfListZ
    calc (Polynomial.C c + Polynomial.X * polyOfListZ (c1 :: cs)).natDegree
        ≤ max (Polynomial.C c).natDegree (Polynomial.X * polyOfListZ (c1 :: cs)).natDegree :=
          Polynomial.natDegree_add_le _ _
      _ ≤ (c :: c1 :: cs).length - 1 := by
          rw [Polynomial.natDegree_C]
          refine max_le (Nat.zero_le _) ?_
          calc (Polynomial.X * polyOfListZ (c1 :: cs)).natDegree
              ≤ Polynomial.X.natDegree + (polyOfListZ (c1 :: cs)).natDegree := Polynomial.natDegree_mul_le
            _ ≤ 1 + ((c1 :: cs).length - 1) := by rw [Polynomial.natDegree_X]; omega
            _ = (c :: c1 :: cs).length - 1 := by simp; omega

private lemma deriv_polyOfListZ_go : ∀ (cs : List Int) (k : ℕ),
    ∀ j, (polyOfListZ (derivCoeffsGo k cs)).coeff j = ((k + j : ℕ) : ℤ) * cs.getD j 0
  | [], _, _ => by simp [derivCoeffsGo, polyOfListZ]
  | c :: cs, k, 0 => by simp [derivCoeffsGo, polyOfListZ]
  | c :: cs, k, j + 1 => by
    simp only [derivCoeffsGo, polyOfListZ, Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add,
      Polynomial.coeff_X_mul, List.getD_cons_succ]
    have h := deriv_polyOfListZ_go cs (k + 1) j
    simpa [Nat.add_assoc, Nat.add_comm 1 j] using h

private lemma polyOfListZ_deriv (cs : List Int) :
    polyOfListZ (derivCoeffs cs) = (polyOfListZ cs).derivative := by
  ext j
  cases cs with
  | nil => simp [derivCoeffs, polyOfListZ]
  | cons c cs =>
    simp only [derivCoeffs, Polynomial.coeff_derivative]
    rw [deriv_polyOfListZ_go cs 1 j, polyOfListZ_coeff (c :: cs) (j + 1)]
    simp [Nat.add_comm 1 j]; ring

private lemma evalPolyC_sound {z : ℂ} {zRe zIm : Iv} (hRe : InIv z.re zRe) (hIm : InIv z.im zIm) :
    ∀ (cs : List Int),
      InIv ((toC (polyOfListZ cs)).eval z).re (evalPolyC cs zRe zIm).1 ∧
      InIv ((toC (polyOfListZ cs)).eval z).im (evalPolyC cs zRe zIm).2
  | [] => by simp [evalPolyC, polyOfListZ, toC, InIv_zero]
  | c :: cs => by
    obtain ⟨ihRe, ihIm⟩ := evalPolyC_sound hRe hIm cs
    have hev : (toC (polyOfListZ (c :: cs))).eval z = (c : ℂ) + z * (toC (polyOfListZ cs)).eval z := by
      simp [polyOfListZ, toC]
    have hcIv : InIv (c : ℝ) (Int.mul c SI, Int.mul c SI) := by
      have h1 := InIv_pt (Int.mul c SI)
      have hcast : ((Int.mul c SI : Int) : ℝ) / (S : ℝ) = (c : ℝ) := by
        change ((c * SI : Int) : ℝ) / (S : ℝ) = _
        push_cast; rw [SI_cast]; field_simp [Sr_pos.ne']
      rw [← hcast]; exact h1
    unfold evalPolyC at *; simp only [List.foldr_cons] at *
    rcases hfold : List.foldr _ (ivZero, ivZero) cs with ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩
    rw [hfold] at ihRe ihIm; dsimp only at ihRe ihIm ⊢
    rcases hrEq : ivAdd (Int.mul c SI, Int.mul c SI) (ivSub (ivMul zRe (a1, a2)) (ivMul zIm (b1, b2))) with ⟨r1, r2⟩
    rcases hiEq : ivAdd (ivMul zRe (b1, b2)) (ivMul zIm (a1, a2)) with ⟨i1, i2⟩
    dsimp only
    refine ⟨?_, ?_⟩
    · rw [hev, Complex.add_re, Complex.intCast_re, Complex.mul_re, ← hrEq]
      exact InIv_add hcIv (InIv_sub (InIv_mul hRe ihRe) (InIv_mul hIm ihIm))
    · rw [hev, Complex.add_im, Complex.intCast_im, zero_add, Complex.mul_im, ← hiEq]
      exact InIv_add (InIv_mul hRe ihIm) (InIv_mul hIm ihRe)

private lemma nat_le_ceil_div_mul (a s : ℕ) (hs : 0 < s) : a ≤ ((a + (s - 1)) / s) * s := by
  have hdiv := Nat.div_add_mod (a + (s - 1)) s
  have hmod := Nat.mod_lt (a + (s - 1)) hs
  rw [Nat.mul_comm] at hdiv
  omega

private lemma Sm1_eq_S_sub_one : Sm1 = S - 1 := rfl

private lemma evalAbsPolyNat_step {s sm1 c acc mS : ℕ} {m sumR : ℝ}
    (hs : 0 < s) (hsm1 : sm1 = s - 1) (hsum0 : 0 ≤ sumR)
    (hm : (s : ℝ) * m ≤ (mS : ℝ)) (hacc : (s : ℝ) * sumR ≤ (acc : ℝ)) :
    (s : ℝ) * ((c : ℝ) + m * sumR) ≤
      ((Nat.add (Nat.mul c s) (Nat.div (Nat.add (Nat.mul acc mS) sm1) s) : ℕ) : ℝ) := by
  have hsR : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have h1 : (s : ℝ) * ((s : ℝ) * (m * sumR)) ≤ (acc : ℝ) * (mS : ℝ) := by
    have hmul := mul_le_mul hm hacc (mul_nonneg hsR.le hsum0) (Nat.cast_nonneg mS)
    have hrew : (s : ℝ) * ((s : ℝ) * (m * sumR)) = ((s : ℝ) * m) * ((s : ℝ) * sumR) := by ring
    rw [hrew]; exact hmul.trans_eq (mul_comm _ _)
  have hceil : ((acc * mS : ℕ) : ℝ) ≤
      ((Nat.div (Nat.add (Nat.mul acc mS) sm1) s : ℕ) : ℝ) * (s : ℝ) := by
    have hnat := nat_le_ceil_div_mul (acc * mS) s hs
    have heqD : Nat.div (Nat.add (Nat.mul acc mS) sm1) s = (acc * mS + (s - 1)) / s := by
      change (acc * mS + sm1) / s = _; rw [hsm1]
    rw [heqD]; exact_mod_cast hnat
  have h3 : (s : ℝ) * ((s : ℝ) * (m * sumR)) ≤
      (s : ℝ) * ((Nat.div (Nat.add (Nat.mul acc mS) sm1) s : ℕ) : ℝ) := by
    calc _ ≤ (acc : ℝ) * (mS : ℝ) := h1
      _ = ((acc * mS : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ ((Nat.div (Nat.add (Nat.mul acc mS) sm1) s : ℕ) : ℝ) * (s : ℝ) := hceil
      _ = (s : ℝ) * ((Nat.div (Nat.add (Nat.mul acc mS) sm1) s : ℕ) : ℝ) := mul_comm _ _
  have hstep : (s : ℝ) * (m * sumR) ≤ ((Nat.div (Nat.add (Nat.mul acc mS) sm1) s : ℕ) : ℝ) :=
    le_of_mul_le_mul_left h3 hsR
  rw [mul_add]
  change (s : ℝ) * (c : ℝ) + (s : ℝ) * (m * sumR) ≤
      ((c * s + Nat.div (Nat.add (Nat.mul acc mS) sm1) s : ℕ) : ℝ)
  push_cast
  exact add_le_add (by rw [mul_comm]) hstep

private lemma evalAbsPolyNat_ge {m : ℝ} {mS : ℕ} (hm0 : 0 ≤ m) (hm : (S : ℝ) * m ≤ (mS : ℝ)) :
    ∀ (cs : List Nat),
      (S : ℝ) * (∑ j ∈ Finset.range cs.length, (cs.getD j 0 : ℝ) * m ^ j) ≤ (evalAbsPolyNat cs mS : ℝ)
  | [] => by simp [evalAbsPolyNat]
  | c :: cs => by
    have ih := evalAbsPolyNat_ge hm0 hm cs
    simp only [evalAbsPolyNat, List.length_cons]
    have hsplit : ∑ j ∈ Finset.range (cs.length + 1), ((c :: cs).getD j 0 : ℝ) * m ^ j =
        (c : ℝ) + m * ∑ j ∈ Finset.range cs.length, (cs.getD j 0 : ℝ) * m ^ j := by
      rw [Finset.sum_range_succ', add_comm, Finset.mul_sum]
      congr 1
      · simp
      · refine Finset.sum_congr rfl fun j _ => by simp [pow_succ]; ring
    rw [hsplit]
    have hsum0 : 0 ≤ ∑ j ∈ Finset.range cs.length, (cs.getD j 0 : ℝ) * m ^ j :=
      Finset.sum_nonneg fun j _ => by positivity
    exact evalAbsPolyNat_step S_pos Sm1_eq_S_sub_one hsum0 hm ih

private lemma pow_pair_sub_bound {z w z0 : ℂ} {M r : ℝ}
    (hz : ‖z‖ ≤ M) (hw : ‖w‖ ≤ M) (hz0 : ‖z0‖ ≤ M)
    (hdz : ‖z - z0‖ ≤ r) (hdw : ‖w - z0‖ ≤ r) :
    ∀ (a b : ℕ), ‖z ^ a * w ^ b - z0 ^ (a + b)‖ ≤ ((a + b : ℕ) : ℝ) * M ^ (a + b - 1) * r := by
  have hM0 : 0 ≤ M := (norm_nonneg z).trans hz
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hdz
  intro a
  induction a with
  | zero =>
    intro b
    induction b with
    | zero => simp
    | succ b ih =>
      simp only [pow_zero, one_mul, Nat.zero_add] at ih ⊢
      have hrew : w ^ (b + 1) - z0 ^ (b + 1) = (w - z0) * w ^ b + z0 * (w ^ b - z0 ^ b) := by ring
      rw [hrew]
      calc ‖(w - z0) * w ^ b + z0 * (w ^ b - z0 ^ b)‖
          ≤ ‖w - z0‖ * ‖w‖ ^ b + ‖z0‖ * ‖w ^ b - z0 ^ b‖ := by
            simpa [norm_mul, norm_pow] using norm_add_le ((w - z0) * w ^ b) (z0 * (w ^ b - z0 ^ b))
        _ ≤ r * M ^ b + M * ((b : ℝ) * M ^ (b - 1) * r) := by
            have h1 := mul_le_mul hdw (pow_le_pow_left₀ (norm_nonneg w) hw b) (pow_nonneg (norm_nonneg w) b) hr0
            have h2 := mul_le_mul hz0 ih (norm_nonneg _) hM0
            exact add_le_add h1 h2
        _ = ((b + 1 : ℕ) : ℝ) * M ^ b * r := by
            cases b with
            | zero => simp
            | succ b' =>
              simp only [Nat.add_sub_cancel]
              push_cast; rw [show M * ((b' + 1 : ℝ) * M ^ b' * r) = (b' + 1 : ℝ) * (M * M ^ b') * r by ring, ← pow_succ']
              ring
  | succ a ih =>
    intro b
    have hrew : z ^ (a + 1) * w ^ b - z0 ^ (a + 1 + b) =
        (z - z0) * (z ^ a * w ^ b) + z0 * (z ^ a * w ^ b - z0 ^ (a + b)) := by
      rw [show a + 1 + b = (a + b) + 1 by omega, pow_succ, pow_succ]; ring
    rw [hrew]
    calc ‖(z - z0) * (z ^ a * w ^ b) + z0 * (z ^ a * w ^ b - z0 ^ (a + b))‖
        ≤ ‖z - z0‖ * (‖z‖ ^ a * ‖w‖ ^ b) + ‖z0‖ * ‖z ^ a * w ^ b - z0 ^ (a + b)‖ := by
          simpa [norm_mul, norm_pow] using norm_add_le ((z - z0) * (z ^ a * w ^ b)) (z0 * (z ^ a * w ^ b - z0 ^ (a + b)))
      _ ≤ r * (M ^ a * M ^ b) + M * (((a + b : ℕ) : ℝ) * M ^ (a + b - 1) * r) := by
          have h1 : ‖z - z0‖ * (‖z‖ ^ a * ‖w‖ ^ b) ≤ r * (M ^ a * M ^ b) :=
            mul_le_mul hdz (mul_le_mul (pow_le_pow_left₀ (norm_nonneg z) hz a)
              (pow_le_pow_left₀ (norm_nonneg w) hw b) (by positivity) (by positivity)) (by positivity) hr0
          have h2 := mul_le_mul hz0 (ih b) (norm_nonneg _) hM0
          exact add_le_add h1 h2
      _ = ((a + 1 + b : ℕ) : ℝ) * M ^ (a + 1 + b - 1) * r := by
          rw [← pow_add, show a + 1 + b - 1 = a + b by omega]
          cases h : a + b with
          | zero => simp [show a + 1 + b = 1 by omega]
          | succ m =>
            rw [Nat.add_sub_cancel]
            have hcast : ((a + 1 + b : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 := by
              have : a + 1 + b = m + 1 + 1 := by omega
              rw [this]; push_cast; ring
            rw [hcast, show M * (((m + 1 : ℕ) : ℝ) * M ^ m * r) = ((m + 1 : ℕ) : ℝ) * (M * M ^ m) * r by ring, ← pow_succ']
            ring

private lemma poly_taylor1_lip (P : ℂ[X]) (z0 z w : ℂ) (M r : ℝ)
    (hz : ‖z‖ ≤ M) (hw : ‖w‖ ≤ M) (hz0 : ‖z0‖ ≤ M)
    (hdz : ‖z - z0‖ ≤ r) (hdw : ‖w - z0‖ ≤ r) :
    ‖P.eval z - P.eval w - P.derivative.eval z0 * (z - w)‖ ≤
      ‖z - w‖ * r * ∑ k ∈ Finset.Ico 2 (P.natDegree + 1),
        ‖P.coeff k‖ * ((k * (k - 1) : ℕ) : ℝ) * M ^ (k - 2) := by
  have hM0 : 0 ≤ M := (norm_nonneg z).trans hz
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hdz
  have hdiff : P.eval z - P.eval w - P.derivative.eval z0 * (z - w) =
      (z - w) * ∑ k ∈ Finset.Ico 2 (P.natDegree + 1),
        P.coeff k * ∑ j ∈ Finset.range k, (z ^ j * w ^ (k - 1 - j) - z0 ^ (k - 1)) := by
    rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range,
      Polynomial.eval_eq_sum_range' (n := P.natDegree + 1) (by have := Polynomial.natDegree_derivative_le (p := P); omega)]
    have hsub : (∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * z ^ k) -
        (∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * w ^ k) -
        (∑ k ∈ Finset.range (P.natDegree + 1), P.derivative.coeff k * z0 ^ k) * (z - w) =
        ∑ k ∈ Finset.range (P.natDegree + 1),
          (P.coeff k * (z ^ k - w ^ k) - (k : ℂ) * P.coeff k * z0 ^ (k - 1) * (z - w)) := by
      have hderiv_sum : ∑ k ∈ Finset.range (P.natDegree + 1), P.derivative.coeff k * z0 ^ k =
          ∑ k ∈ Finset.range (P.natDegree + 1), (k : ℂ) * P.coeff k * z0 ^ (k - 1) := by
        cases hd : P.natDegree with
        | zero => simp [Polynomial.coeff_derivative, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < 1)]
        | succ d =>
          conv_lhs => rw [Finset.sum_range_succ]
          conv_rhs => rw [Finset.sum_range_succ']
          have hlast : P.derivative.coeff (d + 1) = 0 := by
            rw [Polynomial.coeff_derivative]
            have : P.coeff (d + 2) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
            simp [this]
          rw [hlast, zero_mul, add_zero, Nat.cast_zero, zero_mul, zero_mul, add_zero]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Polynomial.coeff_derivative, Nat.add_sub_cancel]; push_cast; ring
      rw [hderiv_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsub]
    have hterm : ∀ k ∈ Finset.range (P.natDegree + 1),
        P.coeff k * (z ^ k - w ^ k) - (k : ℂ) * P.coeff k * z0 ^ (k - 1) * (z - w) =
        (z - w) * (if 2 ≤ k then P.coeff k * ∑ j ∈ Finset.range k, (z ^ j * w ^ (k - 1 - j) - z0 ^ (k - 1)) else 0) := by
      intro k _
      cases k with
      | zero => simp
      | succ k' =>
        cases k' with
        | zero => simp
        | succ k'' =>
          have h2 : 2 ≤ k'' + 2 := by omega
          simp only [h2, ↓reduceIte]
          have hgeom : z ^ (k'' + 2) - w ^ (k'' + 2) = (z - w) * ∑ j ∈ Finset.range (k'' + 2), z ^ j * w ^ (k'' + 1 - j) := by
            have := geom_sum₂_mul z w (k'' + 2)
            rw [mul_comm] at this
            simpa [show k'' + 2 - 1 = k'' + 1 by omega] using this.symm
          rw [hgeom, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            show k'' + 2 - 1 = k'' + 1 by omega]
          ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Finset.sum_filter]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [hdiff, norm_mul]
  have hsum_le : ‖∑ k ∈ Finset.Ico 2 (P.natDegree + 1),
      P.coeff k * ∑ j ∈ Finset.range k, (z ^ j * w ^ (k - 1 - j) - z0 ^ (k - 1))‖ ≤
      r * ∑ k ∈ Finset.Ico 2 (P.natDegree + 1),
        ‖P.coeff k‖ * ((k * (k - 1) : ℕ) : ℝ) * M ^ (k - 2) := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    have hk2 : 2 ≤ k := (Finset.mem_Ico.mp hk).1
    rw [norm_mul]
    have hinner : ‖∑ j ∈ Finset.range k, (z ^ j * w ^ (k - 1 - j) - z0 ^ (k - 1))‖ ≤
        (k : ℝ) * ((k - 1 : ℕ) : ℝ) * M ^ (k - 2) * r := by
      have h1 : ‖∑ j ∈ Finset.range k, (z ^ j * w ^ (k - 1 - j) - z0 ^ (k - 1))‖ ≤
          ∑ _j ∈ Finset.range k, ((k - 1 : ℕ) : ℝ) * M ^ (k - 2) * r := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
        have hj' := Finset.mem_range.mp hj
        have hadd : j + (k - 1 - j) = k - 1 := by omega
        have hb := pow_pair_sub_bound hz hw hz0 hdz hdw j (k - 1 - j)
        rw [hadd, show k - 1 - 1 = k - 2 by omega] at hb
        exact hb
      simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc] using h1
    calc ‖P.coeff k‖ * ‖∑ j ∈ Finset.range k, (z ^ j * w ^ (k - 1 - j) - z0 ^ (k - 1))‖
        ≤ ‖P.coeff k‖ * ((k : ℝ) * ((k - 1 : ℕ) : ℝ) * M ^ (k - 2) * r) :=
          mul_le_mul_of_nonneg_left hinner (norm_nonneg _)
      _ = r * (‖P.coeff k‖ * ((k * (k - 1) : ℕ) : ℝ) * M ^ (k - 2)) := by push_cast; ring
  calc ‖z - w‖ * ‖∑ k ∈ Finset.Ico 2 (P.natDegree + 1),
          P.coeff k * ∑ j ∈ Finset.range k, (z ^ j * w ^ (k - 1 - j) - z0 ^ (k - 1))‖
      ≤ ‖z - w‖ * (r * ∑ k ∈ Finset.Ico 2 (P.natDegree + 1),
          ‖P.coeff k‖ * ((k * (k - 1) : ℕ) : ℝ) * M ^ (k - 2)) :=
        mul_le_mul_of_nonneg_left hsum_le (norm_nonneg _)
    _ = ‖z - w‖ * r * ∑ k ∈ Finset.Ico 2 (P.natDegree + 1),
          ‖P.coeff k‖ * ((k * (k - 1) : ℕ) : ℝ) * M ^ (k - 2) := by ring

theorem checkRootDisk_sound {cs : List Int} {uS vS : Int} {radS : ℕ}
    (hok : checkRootDisk cs uS vS radS = true) :
    ∃ β : ℂ,
      ‖β - ((((uS : ℝ) / (S : ℝ)) : ℂ) + (((vS : ℝ) / (S : ℝ)) : ℂ) * Complex.I)‖ ≤ (radS : ℝ) / (S : ℝ) ∧
      (toC (polyOfListZ cs)).eval β = 0 := by
  unfold checkRootDisk at hok; dsimp only at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨hrad1, hdp1⟩, hlipN⟩, hstepN⟩ := hok
  have hradPos : 0 < radS := Nat.ble_eq.mp hrad1
  have hdpPos : 0 < max (ivAbsLoNat (evalPolyC (derivCoeffs cs) (uS, uS) (vS, vS)).1)
      (ivAbsLoNat (evalPolyC (derivCoeffs cs) (uS, uS) (vS, vS)).2) := Nat.ble_eq.mp hdp1
  set z0 : ℂ := (((uS : ℝ) / (S : ℝ)) : ℂ) + (((vS : ℝ) / (S : ℝ)) : ℂ) * Complex.I
  set r : ℝ := (radS : ℝ) / (S : ℝ)
  have hrPos : 0 < r := div_pos (by exact_mod_cast hradPos) Sr_pos
  set P : ℂ[X] := toC (polyOfListZ cs)
  have hz0_re : z0.re = (uS : ℝ) / (S : ℝ) := by dsimp only [z0]; simp
  have hz0_im : z0.im = (vS : ℝ) / (S : ℝ) := by dsimp only [z0]; simp
  have hP0 := evalPolyC_sound (z := z0) (by rw [hz0_re]; exact InIv_pt uS) (by rw [hz0_im]; exact InIv_pt vS) cs
  have hD0 := evalPolyC_sound (z := z0) (by rw [hz0_re]; exact InIv_pt uS) (by rw [hz0_im]; exact InIv_pt vS) (derivCoeffs cs)
  dsimp only [ivPt] at hP0 hD0
  have hderivEq : toC (polyOfListZ (derivCoeffs cs)) = P.derivative := by
    rw [polyOfListZ_deriv]; dsimp only [P, toC]; exact (Polynomial.derivative_map (p := polyOfListZ cs) (f := Int.castRingHom ℂ)).symm
  rw [hderivEq] at hD0
  set dpLo : ℕ := max (ivAbsLoNat (evalPolyC (derivCoeffs cs) (uS, uS) (vS, vS)).1)
      (ivAbsLoNat (evalPolyC (derivCoeffs cs) (uS, uS) (vS, vS)).2)
  set pHi : ℕ := Nat.add (ivAbsHiNat (evalPolyC cs (uS, uS) (vS, vS)).1)
      (ivAbsHiNat (evalPolyC cs (uS, uS) (vS, vS)).2)
  set mHi : ℕ := Nat.add (Nat.add uS.natAbs vS.natAbs) radS
  set b2Hi : ℕ := evalAbsPolyNat (deriv2AbsCoeffs cs) mHi
  have hdp_ge : (dpLo : ℝ) / (S : ℝ) ≤ ‖P.derivative.eval z0‖ := by
    rw [div_le_iff₀ Sr_pos, mul_comm]
    have h1 : (ivAbsLoNat (evalPolyC (derivCoeffs cs) (uS, uS) (vS, vS)).1 : ℝ) ≤ (S : ℝ) * ‖P.derivative.eval z0‖ :=
      (ivAbsLoNat_le hD0.1).trans (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) Sr_pos.le)
    have h2 : (ivAbsLoNat (evalPolyC (derivCoeffs cs) (uS, uS) (vS, vS)).2 : ℝ) ≤ (S : ℝ) * ‖P.derivative.eval z0‖ :=
      (ivAbsLoNat_le hD0.2).trans (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) Sr_pos.le)
    dsimp only [dpLo]; push_cast; exact max_le h1 h2
  have hdp_pos_R : 0 < ‖P.derivative.eval z0‖ := lt_of_lt_of_le (div_pos (by exact_mod_cast hdpPos) Sr_pos) hdp_ge
  have hdp_ne : P.derivative.eval z0 ≠ 0 := norm_pos_iff.mp hdp_pos_R
  have hp_le : ‖P.eval z0‖ ≤ (pHi : ℝ) / (S : ℝ) := by
    rw [le_div_iff₀ Sr_pos, mul_comm]
    have h1 := ivAbsHiNat_ge hP0.1
    have h2 := ivAbsHiNat_ge hP0.2
    have hnorm : ‖P.eval z0‖ ≤ |(P.eval z0).re| + |(P.eval z0).im| := Complex.norm_le_abs_re_add_abs_im _
    have hpHiR : (pHi : ℝ) = (ivAbsHiNat (evalPolyC cs (uS, uS) (vS, vS)).1 : ℝ) +
        (ivAbsHiNat (evalPolyC cs (uS, uS) (vS, vS)).2 : ℝ) := by
      change ((ivAbsHiNat _ + ivAbsHiNat _ : ℕ) : ℝ) = _; push_cast; rfl
    rw [hpHiR]
    nlinarith [Sr_pos]
  set M : ℝ := ‖z0‖ + r
  have hM0 : 0 ≤ M := by positivity
  have hM_le : (S : ℝ) * M ≤ (mHi : ℝ) := by
    have hz_le : ‖z0‖ ≤ |z0.re| + |z0.im| := Complex.norm_le_abs_re_add_abs_im _
    have hre_abs : (S : ℝ) * |z0.re| = (uS.natAbs : ℝ) := by
      rw [hz0_re, abs_div, abs_of_pos Sr_pos, mul_div_cancel₀ _ Sr_pos.ne', ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have him_abs : (S : ℝ) * |z0.im| = (vS.natAbs : ℝ) := by
      rw [hz0_im, abs_div, abs_of_pos Sr_pos, mul_div_cancel₀ _ Sr_pos.ne', ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have hr_abs : (S : ℝ) * r = (radS : ℝ) := mul_div_cancel₀ _ Sr_pos.ne'
    have hmHiR : (mHi : ℝ) = (uS.natAbs : ℝ) + (vS.natAbs : ℝ) + (radS : ℝ) := by
      change ((uS.natAbs + vS.natAbs + radS : ℕ) : ℝ) = _; push_cast; rfl
    rw [hmHiR]; dsimp only [M]; nlinarith [Sr_pos]
  have hb2_ge : ∑ k ∈ Finset.Ico 2 (P.natDegree + 1),
      ‖P.coeff k‖ * ((k * (k - 1) : ℕ) : ℝ) * M ^ (k - 2) ≤ (b2Hi : ℝ) / (S : ℝ) := by
    have hdeg : P.natDegree ≤ cs.length - 1 := by
      calc P.natDegree ≤ (polyOfListZ cs).natDegree := Polynomial.natDegree_map_le
        _ ≤ cs.length - 1 := polyOfListZ_natDegree_le cs
    have hlen_d2 : (deriv2AbsCoeffs cs).length = cs.length - 2 := by
      have hgo : ∀ (k : ℕ) (l : List Int), (deriv2AbsCoeffsGo k l).length = l.length := fun k l => by
        induction l generalizing k with | nil => rfl | cons _ _ ih => simp [deriv2AbsCoeffsGo, ih]
      cases cs with | nil => rfl | cons _ l => cases l with | nil => rfl | cons _ l2 => simp [deriv2AbsCoeffs, hgo]
    have hget_d2 : ∀ j < cs.length - 2,
        (deriv2AbsCoeffs cs).getD j 0 = (j + 2) * (j + 1) * (cs.getD (j + 2) 0).natAbs := by
      have hgo : ∀ (k : ℕ) (l : List Int) (j : ℕ), j < l.length →
          (deriv2AbsCoeffsGo k l).getD j 0 = (k + j) * (k + j - 1) * (l.getD j 0).natAbs := by
        intro k l; induction l generalizing k with
        | nil => intro _ h; simp at h
        | cons x xs ih =>
          intro j hj; cases j with
          | zero => simp [deriv2AbsCoeffsGo]
          | succ j' =>
            simp only [deriv2AbsCoeffsGo, List.getD_cons_succ]
            have := ih (k + 1) j' (by simpa using hj)
            simpa [Nat.add_assoc, Nat.add_comm 1 j'] using this
      cases cs with
      | nil => intro _ h; simp at h
      | cons _ l =>
        cases l with
        | nil => intro _ h; simp at h
        | cons _ l2 =>
          intro j hj; simp only [deriv2AbsCoeffs, List.length_cons] at hj ⊢
          have := hgo 2 l2 j (by omega)
          simpa [Nat.add_comm 2 j, show j + 2 - 1 = j + 1 by omega] using this
    have hsum_le : ∑ k ∈ Finset.Ico 2 (P.natDegree + 1),
        ‖P.coeff k‖ * ((k * (k - 1) : ℕ) : ℝ) * M ^ (k - 2) ≤
        ∑ j ∈ Finset.range (deriv2AbsCoeffs cs).length, ((deriv2AbsCoeffs cs).getD j 0 : ℝ) * M ^ j := by
      have hsub : Finset.Ico 2 (P.natDegree + 1) ⊆ Finset.Ico 2 cs.length := by
        intro k hk; rw [Finset.mem_Ico] at hk ⊢; omega
      calc ∑ k ∈ Finset.Ico 2 (P.natDegree + 1), ‖P.coeff k‖ * ((k * (k - 1) : ℕ) : ℝ) * M ^ (k - 2)
          ≤ ∑ k ∈ Finset.Ico 2 cs.length, ‖P.coeff k‖ * ((k * (k - 1) : ℕ) : ℝ) * M ^ (k - 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ = ∑ j ∈ Finset.range (deriv2AbsCoeffs cs).length, ((deriv2AbsCoeffs cs).getD j 0 : ℝ) * M ^ j := by
            rw [hlen_d2]
            refine Finset.sum_bij (fun k _ => k - 2) ?_ ?_ ?_ ?_
            · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega
            · intro k1 h1 k2 h2 heq; rw [Finset.mem_Ico] at h1 h2; omega
            · intro j hj; rw [Finset.mem_range] at hj; exact ⟨j + 2, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro k hk
              have hk' := Finset.mem_Ico.mp hk
              have hget := hget_d2 (k - 2) (by omega)
              rw [show k - 2 + 2 = k by omega, show k - 2 + 1 = k - 1 by omega] at hget
              rw [hget]
              have hcoeff : ‖P.coeff k‖ = ((cs.getD k 0).natAbs : ℝ) := by
                dsimp only [P, toC]; rw [Polynomial.coeff_map, polyOfListZ_coeff]
                simp only [Int.coe_castRingHom]
                rw [Complex.norm_intCast, ← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]
              rw [hcoeff]; push_cast; ring
    rw [le_div_iff₀ Sr_pos, mul_comm]
    exact (mul_le_mul_of_nonneg_left hsum_le Sr_pos.le).trans (evalAbsPolyNat_ge hM0 hM_le (deriv2AbsCoeffs cs))
  let T : ℂ → ℂ := fun z => z - P.eval z / P.derivative.eval z0
  have hT_lip : ∀ z w : ℂ, ‖z - z0‖ ≤ r → ‖w - z0‖ ≤ r → ‖T z - T w‖ ≤ (1 / 2 : ℝ) * ‖z - w‖ := by
    intro z w hdz hdw
    have hzM : ‖z‖ ≤ M := by
      have := norm_add_le (z - z0) z0; simp only [sub_add_cancel] at this; dsimp only [M]; linarith
    have hwM : ‖w‖ ≤ M := by
      have := norm_add_le (w - z0) z0; simp only [sub_add_cancel] at this; dsimp only [M]; linarith
    have hz0M : ‖z0‖ ≤ M := by dsimp only [M]; linarith
    have hrew : T z - T w = -(P.eval z - P.eval w - P.derivative.eval z0 * (z - w)) / P.derivative.eval z0 := by
      dsimp only [T]; field_simp [hdp_ne]; ring
    rw [hrew, norm_div, norm_neg]
    have ht1 := poly_taylor1_lip P z0 z w M r hzM hwM hz0M hdz hdw
    have hlipR : (2 : ℝ) * ((radS : ℝ) * (b2Hi : ℝ)) ≤ (S : ℝ) * (dpLo : ℝ) := by
      have : 2 * (radS * b2Hi) ≤ S * dpLo := Nat.ble_eq.mp hlipN
      exact_mod_cast this
    have hrB2 : r * ((b2Hi : ℝ) / (S : ℝ)) ≤ (1 / 2 : ℝ) * ‖P.derivative.eval z0‖ := by
      have h1 : r * ((b2Hi : ℝ) / (S : ℝ)) ≤ (1 / 2 : ℝ) * ((dpLo : ℝ) / (S : ℝ)) := by
        dsimp only [r]; rw [div_mul_div_comm, div_le_iff₀ (mul_pos Sr_pos Sr_pos)]
        have : (1 / 2 : ℝ) * ((dpLo : ℝ) / (S : ℝ)) * ((S : ℝ) * (S : ℝ)) = (1 / 2 : ℝ) * ((S : ℝ) * (dpLo : ℝ)) := by
          field_simp [Sr_pos.ne']
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_left hdp_ge (by norm_num))
    rw [div_le_iff₀ hdp_pos_R]
    calc ‖P.eval z - P.eval w - P.derivative.eval z0 * (z - w)‖
        ≤ ‖z - w‖ * r * ∑ k ∈ Finset.Ico 2 (P.natDegree + 1),
            ‖P.coeff k‖ * ((k * (k - 1) : ℕ) : ℝ) * M ^ (k - 2) := ht1
      _ ≤ ‖z - w‖ * r * ((b2Hi : ℝ) / (S : ℝ)) :=
          mul_le_mul_of_nonneg_left hb2_ge (mul_nonneg (norm_nonneg _) hrPos.le)
      _ = ‖z - w‖ * (r * ((b2Hi : ℝ) / (S : ℝ))) := by ring
      _ ≤ ‖z - w‖ * ((1 / 2 : ℝ) * ‖P.derivative.eval z0‖) := mul_le_mul_of_nonneg_left hrB2 (norm_nonneg _)
      _ = (1 / 2 : ℝ) * ‖z - w‖ * ‖P.derivative.eval z0‖ := by ring
  have hT0 : ‖T z0 - z0‖ ≤ r / 2 := by
    have hrew : T z0 - z0 = -(P.eval z0 / P.derivative.eval z0) := by dsimp only [T]; ring
    rw [hrew, norm_neg, norm_div, div_le_iff₀ hdp_pos_R]
    have hstepR : (2 : ℝ) * ((S : ℝ) * (pHi : ℝ)) ≤ (radS : ℝ) * (dpLo : ℝ) := by
      have : 2 * (S * pHi) ≤ radS * dpLo := Nat.ble_eq.mp hstepN
      exact_mod_cast this
    have h1 : (pHi : ℝ) / (S : ℝ) ≤ (r / 2) * ((dpLo : ℝ) / (S : ℝ)) := by
      dsimp only [r]; rw [div_le_iff₀ Sr_pos]
      have : (radS : ℝ) / (S : ℝ) / 2 * ((dpLo : ℝ) / (S : ℝ)) * (S : ℝ) = ((radS : ℝ) * (dpLo : ℝ)) / (2 * (S : ℝ)) := by
        field_simp [Sr_pos.ne']
      rw [this, le_div_iff₀ (mul_pos two_pos Sr_pos)]; linarith
    exact hp_le.trans (h1.trans (mul_le_mul_of_nonneg_left hdp_ge (by positivity)))
  let seq : ℕ → ℂ := fun n => T^[n] z0
  have hseq : ∀ n : ℕ, ‖seq n - z0‖ ≤ r * (1 - (1 / 2 : ℝ) ^ n) ∧ ‖seq (n + 1) - seq n‖ ≤ (r / 2) * (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero =>
      refine ⟨by simp [seq], by simpa [seq] using hT0⟩
    | succ n ih =>
      have hball_n : ‖seq n - z0‖ ≤ r := ih.1.trans (by
        have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
        nlinarith)
      have hball_succ : ‖seq (n + 1) - z0‖ ≤ r * (1 - (1 / 2 : ℝ) ^ (n + 1)) := by
        have htri : ‖seq (n + 1) - z0‖ ≤ ‖seq (n + 1) - seq n‖ + ‖seq n - z0‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (seq (n + 1) - seq n) (seq n - z0)
        calc ‖seq (n + 1) - z0‖
            ≤ ‖seq (n + 1) - seq n‖ + ‖seq n - z0‖ := htri
          _ ≤ (r / 2) * (1 / 2 : ℝ) ^ n + r * (1 - (1 / 2 : ℝ) ^ n) := add_le_add ih.2 ih.1
          _ = r * (1 - (1 / 2 : ℝ) ^ (n + 1)) := by rw [pow_succ]; ring
      have hball_succ' : ‖seq (n + 1) - z0‖ ≤ r := hball_succ.trans (by
        have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n + 1) := by positivity
        nlinarith)
      refine ⟨hball_succ, ?_⟩
      have hstep_n : seq (n + 2) - seq (n + 1) = T (seq (n + 1)) - T (seq n) := by
        simp [seq, Function.iterate_succ_apply']
      rw [hstep_n]
      calc ‖T (seq (n + 1)) - T (seq n)‖ ≤ (1 / 2 : ℝ) * ‖seq (n + 1) - seq n‖ := hT_lip _ _ hball_succ' hball_n
        _ ≤ (1 / 2 : ℝ) * ((r / 2) * (1 / 2 : ℝ) ^ n) := mul_le_mul_of_nonneg_left ih.2 (by norm_num)
        _ = (r / 2) * (1 / 2 : ℝ) ^ (n + 1) := by rw [pow_succ]; ring
  have hcauchy : CauchySeq seq :=
    cauchySeq_of_le_geometric (1 / 2 : ℝ) (r / 2) (by norm_num) fun n => by
      rw [dist_eq_norm, norm_sub_rev]; exact (hseq n).2
  obtain ⟨β, hlim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hβ_ball : ‖β - z0‖ ≤ r := by
    have hmem : ∀ n, seq n ∈ Metric.closedBall z0 r := fun n => by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hp0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
      exact (hseq n).1.trans (by nlinarith [hrPos])
    have hcl := Metric.isClosed_closedBall.mem_of_tendsto hlim (Eventually.of_forall hmem)
    rwa [Metric.mem_closedBall, dist_eq_norm] at hcl
  have hT_cont : Continuous T := by
    dsimp only [T]
    exact continuous_id.sub (P.continuous.div_const _)
  have hTβ : T β = β := by
    have h1 : Tendsto (fun n => T (seq n)) atTop (𝓝 (T β)) := (hT_cont.tendsto β).comp hlim
    have h2 : Tendsto (fun n => T (seq n)) atTop (𝓝 β) := by
      have heq : (fun n => T (seq n)) = fun n => seq (n + 1) := funext fun n => by
        simp [seq, Function.iterate_succ_apply']
      rw [heq]; exact hlim.comp (tendsto_add_atTop_nat 1)
    exact tendsto_nhds_unique h1 h2
  have hPβ : P.eval β = 0 := by
    dsimp only [T] at hTβ
    have hdiv0 : P.eval β / P.derivative.eval z0 = 0 := by
      have : β - P.eval β / P.derivative.eval z0 = β := hTβ
      linear_combination -this
    exact (div_eq_zero_iff.mp hdiv0).resolve_right hdp_ne
  exact ⟨β, hβ_ball, hPβ⟩

private lemma checkDisjointFrom_sound {u0 v0 : Int} {radS : ℕ} :
    ∀ {rs : List (Int × Int)}, checkDisjointFrom u0 v0 radS rs = true →
      ∀ j < rs.length,
        2 * ((radS : ℝ) / (S : ℝ)) <
          ‖((((u0 : ℝ) / S) : ℂ) + (((v0 : ℝ) / S) : ℂ) * Complex.I) -
            ((((((rs.getD j (0, 0)).1 : Int) : ℝ) / S) : ℂ) + (((((rs.getD j (0, 0)).2 : Int) : ℝ) / S) : ℂ) * Complex.I)‖
  | [], _, j, hj => absurd hj (Nat.not_lt_zero _)
  | (u1, v1) :: rest, hok, j, hj => by
    unfold checkDisjointFrom at hok; simp only [Bool.and_eq_true] at hok
    cases j with
    | zero =>
      simp only [List.getD_cons_zero]
      have hlt : 2 * radS < max (Int.sub u0 u1).natAbs (Int.sub v0 v1).natAbs := Nat.blt_eq.mp hok.1
      set z0 : ℂ := (((u0 : ℝ) / S) : ℂ) + (((v0 : ℝ) / S) : ℂ) * Complex.I
      set z1 : ℂ := (((u1 : ℝ) / S) : ℂ) + (((v1 : ℝ) / S) : ℂ) * Complex.I
      have hre : |(z0 - z1).re| = ((Int.sub u0 u1).natAbs : ℝ) / (S : ℝ) := by
        have h0 : z0.re = (u0 : ℝ) / (S : ℝ) := by
          dsimp only [z0]
          have a1 : (((u0 : ℝ) / S) : ℂ) = Complex.ofReal ((u0 : ℝ) / S) := by push_cast; rfl
          have a2 : (((v0 : ℝ) / S) : ℂ) = Complex.ofReal ((v0 : ℝ) / S) := by push_cast; rfl
          rw [a1, a2]; simp
        have h1 : z1.re = (u1 : ℝ) / (S : ℝ) := by
          dsimp only [z1]
          have a1 : (((u1 : ℝ) / S) : ℂ) = Complex.ofReal ((u1 : ℝ) / S) := by push_cast; rfl
          have a2 : (((v1 : ℝ) / S) : ℂ) = Complex.ofReal ((v1 : ℝ) / S) := by push_cast; rfl
          rw [a1, a2]; simp
        rw [Complex.sub_re, h0, h1, ← sub_div, abs_div, abs_of_pos Sr_pos,
          ← Int.cast_sub, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]; rfl
      have him : |(z0 - z1).im| = ((Int.sub v0 v1).natAbs : ℝ) / (S : ℝ) := by
        have h0 : z0.im = (v0 : ℝ) / (S : ℝ) := by
          dsimp only [z0]
          have a1 : (((u0 : ℝ) / S) : ℂ) = Complex.ofReal ((u0 : ℝ) / S) := by push_cast; rfl
          have a2 : (((v0 : ℝ) / S) : ℂ) = Complex.ofReal ((v0 : ℝ) / S) := by push_cast; rfl
          rw [a1, a2]; simp
        have h1 : z1.im = (v1 : ℝ) / (S : ℝ) := by
          dsimp only [z1]
          have a1 : (((u1 : ℝ) / S) : ℂ) = Complex.ofReal ((u1 : ℝ) / S) := by push_cast; rfl
          have a2 : (((v1 : ℝ) / S) : ℂ) = Complex.ofReal ((v1 : ℝ) / S) := by push_cast; rfl
          rw [a1, a2]; simp
        rw [Complex.sub_im, h0, h1, ← sub_div, abs_div, abs_of_pos Sr_pos,
          ← Int.cast_sub, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]; rfl
      have hmax : ((max (Int.sub u0 u1).natAbs (Int.sub v0 v1).natAbs : ℕ) : ℝ) / (S : ℝ) ≤ ‖z0 - z1‖ := by
        have h1 : ((Int.sub u0 u1).natAbs : ℝ) / (S : ℝ) ≤ ‖z0 - z1‖ := hre ▸ Complex.abs_re_le_norm _
        have h2 : ((Int.sub v0 v1).natAbs : ℝ) / (S : ℝ) ≤ ‖z0 - z1‖ := him ▸ Complex.abs_im_le_norm _
        rcases le_total (Int.sub u0 u1).natAbs (Int.sub v0 v1).natAbs with hle | hle
        · rwa [max_eq_right hle]
        · rwa [max_eq_left hle]
      have hltR : 2 * ((radS : ℝ) / (S : ℝ)) < ((max (Int.sub u0 u1).natAbs (Int.sub v0 v1).natAbs : ℕ) : ℝ) / (S : ℝ) := by
        have hlt' : (2 : ℝ) * (radS : ℝ) < ((max (Int.sub u0 u1).natAbs (Int.sub v0 v1).natAbs : ℕ) : ℝ) := by
          have : ((2 * radS : ℕ) : ℝ) < ((max (Int.sub u0 u1).natAbs (Int.sub v0 v1).natAbs : ℕ) : ℝ) := by exact_mod_cast hlt
          simpa [Nat.cast_mul] using this
        rw [← mul_div_assoc]; exact div_lt_div_of_pos_right hlt' Sr_pos
      exact hltR.trans_le hmax
    | succ j' =>
      simp only [List.getD_cons_succ]
      exact checkDisjointFrom_sound hok.2 j' (Nat.lt_of_succ_lt_succ hj)

private lemma checkDisjointDisks_sound {radS : ℕ} :
    ∀ {rs : List (Int × Int)}, checkDisjointDisks radS rs = true →
      ∀ i j, i < j → j < rs.length →
        2 * ((radS : ℝ) / (S : ℝ)) <
          ‖((((((rs.getD i (0, 0)).1 : Int) : ℝ) / S) : ℂ) + (((((rs.getD i (0, 0)).2 : Int) : ℝ) / S) : ℂ) * Complex.I) -
            ((((((rs.getD j (0, 0)).1 : Int) : ℝ) / S) : ℂ) + (((((rs.getD j (0, 0)).2 : Int) : ℝ) / S) : ℂ) * Complex.I)‖
  | [], _, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | (u0, v0) :: rest, hok, i, j, hij, hj => by
    unfold checkDisjointDisks at hok; simp only [Bool.and_eq_true] at hok
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.getD_cons_zero, List.getD_cons_succ]
        exact checkDisjointFrom_sound hok.1 j' (Nat.lt_of_succ_lt_succ hj)
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.getD_cons_succ]
        exact checkDisjointDisks_sound hok.2 i' j' (Nat.lt_of_succ_lt_succ hij) (Nat.lt_of_succ_lt_succ hj)

private lemma checkAllRootDisks_sound {cs : List Int} {radS : ℕ} :
    ∀ {rs : List (Int × Int)}, checkAllRootDisks cs radS rs = true →
      ∀ i < rs.length, checkRootDisk cs (rs.getD i (0, 0)).1 (rs.getD i (0, 0)).2 radS = true
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | (u0, v0) :: rest, hok, i, hi => by
    unfold checkAllRootDisks at hok; simp only [Bool.and_eq_true] at hok
    cases i with
    | zero => simpa using hok.1
    | succ i' => simpa using checkAllRootDisks_sound hok.2 i' (Nat.lt_of_succ_lt_succ hi)

theorem roots_bijection_of_disks {cs : List Int} {rs : List (Int × Int)} {radS : ℕ}
    (hQ_deg : (polyOfListZ cs).natDegree = rs.length)
    (hQ_ne : polyOfListZ cs ≠ 0)
    (hAll : checkAllRootDisks cs radS rs = true)
    (hDisj : checkDisjointDisks radS rs = true) :
    ∃ β : Fin rs.length → ℂ,
      (toC (polyOfListZ cs)).roots = Finset.univ.val.map β ∧
      ∀ k : Fin rs.length,
        ‖β k - ((((((rs.getD k.val (0, 0)).1 : Int) : ℝ) / S) : ℂ) +
          (((((rs.getD k.val (0, 0)).2 : Int) : ℝ) / S) : ℂ) * Complex.I)‖ ≤ (radS : ℝ) / (S : ℝ) := by
  have hex : ∀ k : Fin rs.length, ∃ b : ℂ,
      ‖b - ((((((rs.getD k.val (0, 0)).1 : Int) : ℝ) / S) : ℂ) +
        (((((rs.getD k.val (0, 0)).2 : Int) : ℝ) / S) : ℂ) * Complex.I)‖ ≤ (radS : ℝ) / (S : ℝ) ∧
      (toC (polyOfListZ cs)).eval b = 0 := fun k =>
    checkRootDisk_sound (checkAllRootDisks_sound hAll k.val k.isLt)
  choose β hβ_ball hβ_root using hex
  have hβ_inj : Function.Injective β := by
    intro i j hij
    by_contra hne
    have hsep : 2 * ((radS : ℝ) / (S : ℝ)) <
        ‖((((((rs.getD i.val (0, 0)).1 : Int) : ℝ) / S) : ℂ) + (((((rs.getD i.val (0, 0)).2 : Int) : ℝ) / S) : ℂ) * Complex.I) -
          ((((((rs.getD j.val (0, 0)).1 : Int) : ℝ) / S) : ℂ) + (((((rs.getD j.val (0, 0)).2 : Int) : ℝ) / S) : ℂ) * Complex.I)‖ := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact checkDisjointDisks_sound hDisj i.val j.val hlt j.isLt
      · rw [norm_sub_rev]; exact checkDisjointDisks_sound hDisj j.val i.val hgt i.isLt
    set zi := (((((rs.getD i.val (0, 0)).1 : Int) : ℝ) / S) : ℂ) + (((((rs.getD i.val (0, 0)).2 : Int) : ℝ) / S) : ℂ) * Complex.I
    set zj := (((((rs.getD j.val (0, 0)).1 : Int) : ℝ) / S) : ℂ) + (((((rs.getD j.val (0, 0)).2 : Int) : ℝ) / S) : ℂ) * Complex.I
    have hdiff : zj - zi = (β i - zi) - (β j - zj) := by rw [hij]; ring
    have hle : ‖zi - zj‖ ≤ (radS : ℝ) / S + (radS : ℝ) / S := by
      rw [norm_sub_rev, hdiff]
      exact (norm_sub_le _ _).trans (add_le_add (hβ_ball i) (hβ_ball j))
    linarith
  have hPne : toC (polyOfListZ cs) ≠ 0 := toC_ne_zero hQ_ne
  have hnodup : (Finset.univ.val.map β).Nodup := Finset.univ.nodup.map hβ_inj
  have hle : Finset.univ.val.map β ≤ (toC (polyOfListZ cs)).roots := by
    rw [Multiset.le_iff_count]
    intro x
    by_cases hx : x ∈ Finset.univ.val.map β
    · rw [Multiset.nodup_iff_count_le_one.mp hnodup x |> fun h => le_antisymm h (Multiset.count_pos.mpr hx)]
      obtain ⟨k, _, rfl⟩ := Multiset.mem_map.mp hx
      exact Multiset.count_pos.mpr ((Polynomial.mem_roots hPne).mpr (hβ_root k))
    · rw [Multiset.count_eq_zero_of_notMem hx]; exact Nat.zero_le _
  have hcard : (toC (polyOfListZ cs)).roots.card = (Finset.univ.val.map β).card := by
    rw [IsAlgClosed.card_roots_eq_natDegree, AuxCommon.natDegree_toC, hQ_deg]
    simp
  have heq : (toC (polyOfListZ cs)).roots = Finset.univ.val.map β :=
    (Multiset.eq_of_le_of_card_le hle hcard.le).symm
  exact ⟨β, heq, hβ_ball⟩


private lemma abs_log_sub_log_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    |Real.log a - Real.log b| ≤ |a - b| / min a b := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log ha hab)),
      abs_of_nonpos (sub_nonpos.mpr hab), neg_sub, neg_sub, ← Real.log_div hb.ne' ha.ne']
    have h1 := Real.log_le_sub_one_of_pos (div_pos hb ha)
    have h2 : b / a - 1 = (b - a) / a := by field_simp [ha.ne']
    linarith
  · rw [min_eq_right hba, abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hb hba)),
      abs_of_nonneg (sub_nonneg.mpr hba), ← Real.log_div ha.ne' hb.ne']
    have h1 := Real.log_le_sub_one_of_pos (div_pos ha hb)
    have h2 : a / b - 1 = (a - b) / b := by field_simp [hb.ne']
    linarith

private lemma integral_neg_log_abs_Icc (c δ : ℝ) (hδ0 : 0 < δ) (_hδ1 : δ ≤ 1 / 4) :
    ∫ y in Set.Icc (c - δ) (c + δ), (-Real.log |y - c|) = 2 * δ * (1 - Real.log δ) := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : c - δ ≤ c + δ)]
  have hcomp : ∫ y in (c - δ)..(c + δ), (-Real.log |y - c|) = ∫ t in (-δ)..δ, (-Real.log |t|) := by
    have h := intervalIntegral.integral_comp_sub_right (fun t : ℝ => -Real.log |t|) c (a := c - δ) (b := c + δ)
    simp [sub_sub_cancel_left, add_sub_cancel_left] at h ⊢
  rw [hcomp]
  have hint_pos : ∫ t in (0 : ℝ)..δ, (-Real.log t) = δ * (1 - Real.log δ) := by
    have hftc : ∫ t in (0 : ℝ)..δ, Real.log t = Trace86.Hd δ - Trace86.Hd 0 := by
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hδ0.le continuous_Hd.continuousOn
        (fun t ht => hasDerivAt_Hd ht.1.ne') (intervalIntegral.intervalIntegrable_log' (a := 0) (b := δ))
    rw [intervalIntegral.integral_neg, hftc, show Trace86.Hd 0 = 0 by simp [Trace86.Hd], sub_zero]
    unfold Trace86.Hd; ring
  have hsplit : ∫ t in (-δ)..δ, (-Real.log |t|) =
      (∫ t in (-δ)..(0 : ℝ), (-Real.log |t|)) + (∫ t in (0 : ℝ)..δ, (-Real.log |t|)) := by
    have hint : ∀ a b : ℝ, IntervalIntegrable (fun t : ℝ => -Real.log |t|) volume a b := fun a b => by
      have : (fun t : ℝ => -Real.log |t|) = fun t => -Real.log t := funext fun t => by rw [Real.log_abs]
      rw [this]; exact (intervalIntegral.intervalIntegrable_log' (a := a) (b := b)).neg
    exact (intervalIntegral.integral_add_adjacent_intervals (hint (-δ) 0) (hint 0 δ)).symm
  rw [hsplit]
  have hleft : ∫ t in (-δ)..(0 : ℝ), (-Real.log |t|) = ∫ t in (0 : ℝ)..δ, (-Real.log |t|) := by
    have h := intervalIntegral.integral_comp_neg (f := fun t : ℝ => -Real.log |t|) (a := 0) (b := δ)
    simp only [abs_neg, neg_zero] at h
    exact h.symm
  have hright : ∫ t in (0 : ℝ)..δ, (-Real.log |t|) = ∫ t in (0 : ℝ)..δ, (-Real.log t) :=
    intervalIntegral.integral_congr fun t ht => by
      rw [Set.uIcc_of_le hδ0.le] at ht
      rcases eq_or_lt_of_le ht.1 with rfl | hpos
      · simp
      · rw [abs_of_pos hpos]
  rw [hleft, hright, hint_pos]; ring

theorem potential_perturb_bound {ρ : ℝ → ℝ} {β z0 : ℂ}
    (hρ_meas : Measurable ρ)
    (hρ_nonneg : ∀ y, 0 ≤ ρ y)
    (hρ_le : ∀ y, ρ y ≤ 1000)
    (hρ_supp : ∀ y, y ∉ Set.Icc (0 : ℝ) 8 → ρ y = 0)
    (hz0 : ‖z0‖ ≤ 16)
    (hdist : ‖β - z0‖ ≤ (1 / 2 : ℝ) ^ 50) :
    |(∫ y : ℝ, Real.log ‖β - (y : ℂ)‖ * ρ y) - (∫ y : ℝ, Real.log ‖z0 - (y : ℂ)‖ * ρ y)| ≤ (1 / 2 : ℝ) ^ 28 := by
  set δ : ℝ := (1 / 2 : ℝ) ^ 50
  have hδ0 : 0 < δ := by positivity
  set u0 : ℝ := z0.re
  set u1 : ℝ := β.re
  have hu0_abs : |u0| ≤ 16 := (Complex.abs_re_le_norm z0).trans hz0
  have hu1_diff : |u1 - u0| ≤ δ := by
    have h := Complex.abs_re_le_norm (β - z0); simpa [u0, u1] using h.trans hdist
  have hβ_norm : ‖β‖ ≤ 17 := by
    have := norm_add_le (β - z0) z0; simp only [sub_add_cancel] at this
    have hδ1 : δ ≤ 1 := by dsimp only [δ]; norm_num
    linarith
  have hint_log : ∀ z : ℂ, Integrable (fun y : ℝ => Real.log ‖z - (y : ℂ)‖ * ρ y) volume := fun z => by
    have hdom : Integrable (fun y : ℝ => (|Real.log (|y - z.re|)| + Real.log (‖z‖ + 9)) * Set.indicator (Set.Icc (0 : ℝ) 8) (fun _ => (1000 : ℝ)) y) volume := by
      have h1 : IntegrableOn (fun y : ℝ => |Real.log (|y - z.re|)| + Real.log (‖z‖ + 9)) (Set.Icc (0 : ℝ) 8) volume := by
        have hl : IntervalIntegrable (fun y : ℝ => Real.log (y - z.re)) volume 0 8 := intervalIntegrable_log_sub z.re 0 8
        have hla : IntegrableOn (fun y : ℝ => |Real.log (|y - z.re|)|) (Set.Icc (0 : ℝ) 8) volume := by
          have : (fun y : ℝ => |Real.log (|y - z.re|)|) = fun y => |Real.log (y - z.re)| := funext fun y => by rw [Real.log_abs]
          rw [this]
          exact ((intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mp hl).abs
        exact hla.add (integrableOn_const (hs := measure_Icc_lt_top.ne))
      have h2 := h1.const_mul (1000 : ℝ)
      have heq : (fun y : ℝ => (|Real.log (|y - z.re|)| + Real.log (‖z‖ + 9)) * Set.indicator (Set.Icc (0 : ℝ) 8) (fun _ => (1000 : ℝ)) y) =
          Set.indicator (Set.Icc (0 : ℝ) 8) (fun y => 1000 * (|Real.log (|y - z.re|)| + Real.log (‖z‖ + 9))) := by
        funext y; by_cases hy : y ∈ Set.Icc (0 : ℝ) 8 <;> simp [hy, mul_comm]
      rw [heq]; exact (integrable_indicator_iff measurableSet_Icc).mpr h2
    refine hdom.mono' ((((continuous_const.sub Complex.continuous_ofReal).norm.measurable.log).mul hρ_meas).aestronglyMeasurable) ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton z.re)] with y hy_ne
    have hy0 : y ≠ z.re := by simpa [Set.mem_compl_iff, Set.mem_singleton_iff] using hy_ne
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ_nonneg y)]
    by_cases hy : y ∈ Set.Icc (0 : ℝ) 8
    · rw [Set.indicator_of_mem hy]
      have h9 : 0 ≤ Real.log (‖z‖ + 9) := Real.log_nonneg (by linarith [norm_nonneg z])
      have hlog_bnd : |Real.log ‖z - (y : ℂ)‖| ≤ |Real.log (|y - z.re|)| + Real.log (‖z‖ + 9) := by
        have hup : ‖z - (y : ℂ)‖ ≤ ‖z‖ + 9 := by
          have := norm_sub_le z (y : ℂ)
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hy.1] at this; linarith [hy.2]
        have hlo : |y - z.re| ≤ ‖z - (y : ℂ)‖ := by
          have h := Complex.abs_re_le_norm (z - (y : ℂ))
          simpa [abs_sub_comm] using h
        have hypos : 0 < |y - z.re| := abs_pos.mpr (sub_ne_zero.mpr hy0)
        have hpos : 0 < ‖z - (y : ℂ)‖ := lt_of_lt_of_le hypos hlo
        rw [abs_le]; constructor
        · have hle := Real.log_le_log hypos hlo
          linarith [neg_abs_le (Real.log (|y - z.re|))]
        · exact (Real.log_le_log hpos hup).trans (by linarith [abs_nonneg (Real.log (|y - z.re|))])
      exact mul_le_mul hlog_bnd (hρ_le y) (hρ_nonneg y) (add_nonneg (abs_nonneg _) h9)
    · rw [hρ_supp y hy, mul_zero, Set.indicator_of_notMem hy, mul_zero]
  have hsub_int : (∫ y : ℝ, Real.log ‖β - (y : ℂ)‖ * ρ y) - (∫ y : ℝ, Real.log ‖z0 - (y : ℂ)‖ * ρ y) =
      ∫ y : ℝ, (Real.log ‖β - (y : ℂ)‖ - Real.log ‖z0 - (y : ℂ)‖) * ρ y := by
    rw [← integral_sub (hint_log β) (hint_log z0)]
    refine integral_congr_ae (ae_of_all _ fun y => by ring)
  rw [hsub_int]
  set f : ℝ → ℝ := fun y => |Real.log ‖β - (y : ℂ)‖ - Real.log ‖z0 - (y : ℂ)‖| * ρ y
  have hf_int : Integrable f volume := by
    have h1 : Integrable (fun y : ℝ => |(Real.log ‖β - (y : ℂ)‖ - Real.log ‖z0 - (y : ℂ)‖) * ρ y|) volume :=
      ((hint_log β).sub (hint_log z0)).abs.congr (ae_of_all _ fun y => by
        change |Real.log ‖β - (y : ℂ)‖ * ρ y - Real.log ‖z0 - (y : ℂ)‖ * ρ y| = _
        congr 1; ring)
    exact h1.congr (ae_of_all _ fun y => by dsimp only [f]; rw [abs_mul, abs_of_nonneg (hρ_nonneg y)])
  have habs_le_f : |∫ y : ℝ, (Real.log ‖β - (y : ℂ)‖ - Real.log ‖z0 - (y : ℂ)‖) * ρ y| ≤ ∫ y : ℝ, f y := by
    have h1 := norm_integral_le_integral_norm (μ := volume) (fun y : ℝ => (Real.log ‖β - (y : ℂ)‖ - Real.log ‖z0 - (y : ℂ)‖) * ρ y)
    simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ_nonneg _), f] using h1
  set I08 : Set ℝ := Set.Icc (0 : ℝ) 8
  set A : Set ℝ := Set.Icc (u0 - 2 * δ) (u0 + 2 * δ)
  have hf_eq_I08 : ∫ y, f y = ∫ y in I08, f y := by
    rw [← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    by_cases hy : y ∈ I08
    · rw [Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy]; dsimp only [f]; rw [hρ_supp y hy, mul_zero]
  have hf_split : ∫ y in I08, f y = (∫ y in (I08 ∩ A), f y) + (∫ y in (I08 \ A), f y) := by
    have hu : (I08 ∩ A) ∪ (I08 \ A) = I08 := Set.inter_union_sdiff I08 A
    have hdj : Disjoint (I08 ∩ A) (I08 \ A) := Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2
    conv_lhs => rw [← hu]
    exact setIntegral_union hdj (measurableSet_Icc.diff measurableSet_Icc) hf_int.integrableOn hf_int.integrableOn
  set BL : Set ℝ := Set.Icc (u0 - 24) (u0 - 2 * δ)
  set BR : Set ℝ := Set.Icc (u0 + 2 * δ) (u0 + 24)
  have hB_sub : I08 \ A ⊆ BL ∪ BR := by
    intro y hy
    have h1 : 0 ≤ y ∧ y ≤ 8 := hy.1
    have h2 : ¬(u0 - 2 * δ ≤ y ∧ y ≤ u0 + 2 * δ) := hy.2
    have hu0 := abs_le.mp hu0_abs
    by_cases hlt : y < u0 - 2 * δ
    · exact Or.inl ⟨by linarith, hlt.le⟩
    · have hgt : u0 + 2 * δ < y := by by_contra hc; exact h2 ⟨le_of_not_gt hlt, le_of_not_gt hc⟩
      exact Or.inr ⟨hgt.le, by linarith⟩
  have hB_int_inv : IntegrableOn (fun y : ℝ => (2000 * δ) / |y - u0|) (BL ∪ BR) volume := by
    have hL : ContinuousOn (fun y : ℝ => (2000 * δ) / |y - u0|) BL := by
      refine ContinuousOn.div continuousOn_const (continuous_id.sub continuous_const).abs.continuousOn fun y hy => ?_
      exact abs_ne_zero.mpr (by linarith [hy.2])
    have hR : ContinuousOn (fun y : ℝ => (2000 * δ) / |y - u0|) BR := by
      refine ContinuousOn.div continuousOn_const (continuous_id.sub continuous_const).abs.continuousOn fun y hy => ?_
      exact abs_ne_zero.mpr (by linarith [hy.1])
    exact hL.integrableOn_Icc.union hR.integrableOn_Icc
  have hB_bound : ∫ y in (I08 \ A), f y ≤ 4000 * δ * Real.log (12 / δ) := by
    have hmono1 : ∫ y in (I08 \ A), f y ≤ ∫ y in (I08 \ A), (2000 * δ) / |y - u0| := by
      refine setIntegral_mono_on hf_int.integrableOn (hB_int_inv.mono_set hB_sub) (measurableSet_Icc.diff measurableSet_Icc) fun y hy => ?_
      have hfar : 2 * δ < |y - u0| := by
        have hnot : ¬(u0 - 2 * δ ≤ y ∧ y ≤ u0 + 2 * δ) := hy.2
        rw [abs_sub_comm]
        rcases lt_or_ge y (u0 - 2 * δ) with h1 | h1
        · rw [abs_of_pos (by linarith)]; linarith
        · have h2 : u0 + 2 * δ < y := by
            by_contra hc; exact hnot ⟨h1, le_of_not_gt hc⟩
          rw [abs_of_neg (by linarith)]; linarith
      have hz0_ge : |y - u0| ≤ ‖z0 - (y : ℂ)‖ := by
        have h := Complex.abs_re_le_norm (z0 - (y : ℂ)); simpa [u0, abs_sub_comm] using h
      have hz0_pos : 0 < ‖z0 - (y : ℂ)‖ := lt_of_lt_of_le (by linarith) hz0_ge
      have hβ_ge : (1 / 2 : ℝ) * |y - u0| ≤ ‖β - (y : ℂ)‖ := by
        have htri := norm_sub_norm_le (z0 - (y : ℂ)) (z0 - β)
        have hrew : (z0 - (y : ℂ)) - (z0 - β) = β - (y : ℂ) := by ring
        rw [hrew, norm_sub_rev z0 β] at htri
        linarith
      have hβ_pos : 0 < ‖β - (y : ℂ)‖ := by linarith
      have hmin_ge : (1 / 2 : ℝ) * |y - u0| ≤ min ‖β - (y : ℂ)‖ ‖z0 - (y : ℂ)‖ :=
        le_min hβ_ge (by linarith)
      have hlog_d : |Real.log ‖β - (y : ℂ)‖ - Real.log ‖z0 - (y : ℂ)‖| ≤ (2 * δ) / |y - u0| := by
        have h1 := abs_log_sub_log_le hβ_pos hz0_pos
        have hnd : |‖β - (y : ℂ)‖ - ‖z0 - (y : ℂ)‖| ≤ δ := by
          have := abs_norm_sub_norm_le (β - (y : ℂ)) (z0 - (y : ℂ))
          have hrew : (β - (y : ℂ)) - (z0 - (y : ℂ)) = β - z0 := by ring
          rw [hrew] at this; exact this.trans hdist
        have h2 : |‖β - (y : ℂ)‖ - ‖z0 - (y : ℂ)‖| / min ‖β - (y : ℂ)‖ ‖z0 - (y : ℂ)‖ ≤ δ / ((1 / 2 : ℝ) * |y - u0|) :=
          div_le_div₀ hδ0.le hnd (by positivity) hmin_ge
        have h3 : δ / ((1 / 2 : ℝ) * |y - u0|) = (2 * δ) / |y - u0| := by field_simp [(show (0 : ℝ) < |y - u0| by linarith).ne']
        exact h1.trans (h2.trans_eq h3)
      dsimp only [f]
      calc |Real.log ‖β - (y : ℂ)‖ - Real.log ‖z0 - (y : ℂ)‖| * ρ y
          ≤ ((2 * δ) / |y - u0|) * 1000 := mul_le_mul hlog_d (hρ_le y) (hρ_nonneg y) (by positivity)
        _ = (2000 * δ) / |y - u0| := by ring
    have hmono2 : ∫ y in (I08 \ A), (2000 * δ) / |y - u0| ≤ ∫ y in (BL ∪ BR), (2000 * δ) / |y - u0| :=
      setIntegral_mono_set hB_int_inv (ae_of_all _ fun y => by positivity) (Eventually.of_forall hB_sub)
    have hdjB : Disjoint BL BR := Set.disjoint_left.mpr fun y h1 h2 => by linarith [h1.2, h2.1]
    have hsplitB : ∫ y in (BL ∪ BR), (2000 * δ) / |y - u0| =
        (∫ y in BL, (2000 * δ) / |y - u0|) + (∫ y in BR, (2000 * δ) / |y - u0|) :=
      setIntegral_union hdjB measurableSet_Icc (hB_int_inv.mono_set Set.subset_union_left)
        (hB_int_inv.mono_set Set.subset_union_right)
    have h2δ_lt_24 : 2 * δ < 24 := by dsimp only [δ]; norm_num
    have hBR_eval : ∫ y in BR, (2000 * δ) / |y - u0| = 2000 * δ * Real.log (12 / δ) := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : u0 + 2 * δ ≤ u0 + 24)]
      have hcongr : ∫ y in (u0 + 2 * δ)..(u0 + 24), (2000 * δ) / |y - u0| =
          ∫ t in (2 * δ)..(24 : ℝ), (2000 * δ) * t⁻¹ := by
        have hcomp := intervalIntegral.integral_comp_sub_right (fun t : ℝ => (2000 * δ) / |t|) u0 (a := u0 + 2 * δ) (b := u0 + 24)
        simp only [add_sub_cancel_left] at hcomp
        rw [hcomp]
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [Set.uIcc_of_le h2δ_lt_24.le] at ht
        rw [abs_of_pos (by linarith [ht.1]), div_eq_mul_inv]
      rw [hcongr, intervalIntegral.integral_const_mul, integral_inv_of_pos (by linarith) (by norm_num)]
      have : (24 : ℝ) / (2 * δ) = 12 / δ := by field_simp [hδ0.ne']; ring
      rw [this]
    have hBL_eval : ∫ y in BL, (2000 * δ) / |y - u0| = 2000 * δ * Real.log (12 / δ) := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : u0 - 24 ≤ u0 - 2 * δ)]
      have hcongr : ∫ y in (u0 - 24)..(u0 - 2 * δ), (2000 * δ) / |y - u0| =
          ∫ t in (2 * δ)..(24 : ℝ), (2000 * δ) * t⁻¹ := by
        have hcomp := intervalIntegral.integral_comp_sub_right (fun t : ℝ => (2000 * δ) / |t|) u0 (a := u0 - 24) (b := u0 - 2 * δ)
        simp only [sub_sub_cancel_left] at hcomp
        rw [hcomp]
        have hneg := intervalIntegral.integral_comp_neg (f := fun t : ℝ => (2000 * δ) / |t|) (a := 2 * δ) (b := 24)
        simp only [abs_neg] at hneg
        rw [← hneg]
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [Set.uIcc_of_le h2δ_lt_24.le] at ht
        rw [abs_of_pos (by linarith [ht.1]), div_eq_mul_inv]
      rw [hcongr, intervalIntegral.integral_const_mul, integral_inv_of_pos (by linarith) (by norm_num)]
      have : (24 : ℝ) / (2 * δ) = 12 / δ := by field_simp [hδ0.ne']; ring
      rw [this]
    calc ∫ y in (I08 \ A), f y ≤ ∫ y in (BL ∪ BR), (2000 * δ) / |y - u0| := hmono1.trans hmono2
      _ = 2000 * δ * Real.log (12 / δ) + 2000 * δ * Real.log (12 / δ) := by rw [hsplitB, hBL_eval, hBR_eval]
      _ = 4000 * δ * Real.log (12 / δ) := by ring
  have hsingle_A : ∀ z : ℂ, ‖z‖ ≤ 17 → |z.re - u0| ≤ δ →
      ∫ y in (I08 ∩ A), |Real.log ‖z - (y : ℂ)‖| * ρ y ≤ 6000 * δ * (5 - Real.log (3 * δ)) := by
    intro z hz17 hre_d
    set Az : Set ℝ := Set.Icc (z.re - 3 * δ) (z.re + 3 * δ)
    have hsub : I08 ∩ A ⊆ Az := by
      intro y hy
      have h1 := hy.2
      have h2 := abs_le.mp hre_d
      exact ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
    have h3δ_le : 3 * δ ≤ 1 / 4 := by dsimp only [δ]; norm_num
    have hint_g : IntegrableOn (fun y : ℝ => 1000 * (4 - Real.log |y - z.re|)) Az volume := by
      have hl : IntervalIntegrable (fun y : ℝ => Real.log (y - z.re)) volume (z.re - 3 * δ) (z.re + 3 * δ) :=
        intervalIntegrable_log_sub z.re _ _
      have hl' : IntegrableOn (fun y : ℝ => Real.log |y - z.re|) Az volume := by
        have : (fun y : ℝ => Real.log |y - z.re|) = fun y => Real.log (y - z.re) := funext fun y => by rw [Real.log_abs]
        rw [this]; exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mp hl
      exact ((integrableOn_const (hs := measure_Icc_lt_top.ne)).sub hl').const_mul 1000
    have hmono1 : ∫ y in (I08 ∩ A), |Real.log ‖z - (y : ℂ)‖| * ρ y ≤
        ∫ y in (I08 ∩ A), 1000 * (4 - Real.log |y - z.re|) := by
      refine setIntegral_mono_ae_restrict ((hint_log z).abs.congr (ae_of_all _ fun y => by
          dsimp only; rw [abs_mul, abs_of_nonneg (hρ_nonneg y)])).integrableOn
        (hint_g.mono_set hsub) ?_
      filter_upwards [ae_restrict_mem (measurableSet_Icc.inter measurableSet_Icc),
        ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton z.re))] with y hy hy_ne
      have hy0 : y ≠ z.re := by simpa [Set.mem_compl_iff, Set.mem_singleton_iff] using hy_ne
      have hyAz := hsub hy
      have hdist_y : |y - z.re| ≤ 3 * δ := abs_le.mpr ⟨by linarith [hyAz.1], by linarith [hyAz.2]⟩
      have hypos : 0 < |y - z.re| := abs_pos.mpr (sub_ne_zero.mpr hy0)
      have hlo : |y - z.re| ≤ ‖z - (y : ℂ)‖ := by
        have h := Complex.abs_re_le_norm (z - (y : ℂ)); simpa [abs_sub_comm] using h
      have hpos : 0 < ‖z - (y : ℂ)‖ := lt_of_lt_of_le hypos hlo
      have hup : ‖z - (y : ℂ)‖ ≤ Real.exp 4 := by
        have h25 : ‖z - (y : ℂ)‖ ≤ 25 := by
          have := norm_sub_le z (y : ℂ)
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hy.1.1] at this; linarith [hy.1.2]
        have hexp4 : (25 : ℝ) ≤ Real.exp 4 := by
          have h1 : (2.5 : ℝ) ≤ Real.exp 1 := by
            have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 4
            simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at this
            norm_num at this; linarith
          have hp : (2.5 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) h1 4
          rw [← Real.exp_nat_mul] at hp; norm_num at hp; linarith
        exact h25.trans hexp4
      have hlog_up : Real.log ‖z - (y : ℂ)‖ ≤ 4 := by
        have := Real.log_le_log hpos hup; rwa [Real.log_exp] at this
      have hlog_lo : Real.log |y - z.re| ≤ Real.log ‖z - (y : ℂ)‖ := Real.log_le_log hypos hlo
      have hlog_neg : Real.log |y - z.re| ≤ 0 := Real.log_nonpos hypos.le (hdist_y.trans (h3δ_le.trans (by norm_num)))
      have habs_log : |Real.log ‖z - (y : ℂ)‖| ≤ 4 - Real.log |y - z.re| :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      calc |Real.log ‖z - (y : ℂ)‖| * ρ y ≤ (4 - Real.log |y - z.re|) * 1000 :=
            mul_le_mul habs_log (hρ_le y) (hρ_nonneg y) (by linarith)
        _ = 1000 * (4 - Real.log |y - z.re|) := by ring
    have hmono2 : ∫ y in (I08 ∩ A), 1000 * (4 - Real.log |y - z.re|) ≤
        ∫ y in Az, 1000 * (4 - Real.log |y - z.re|) := by
      refine setIntegral_mono_set hint_g ?_ (Eventually.of_forall hsub)
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      have hdist_y : |y - z.re| ≤ 3 * δ := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hlog_neg : Real.log |y - z.re| ≤ 0 := by
        by_cases h0 : |y - z.re| = 0
        · rw [h0, Real.log_zero]
        · exact Real.log_nonpos (abs_nonneg _) (hdist_y.trans (h3δ_le.trans (by norm_num)))
      exact mul_nonneg (by norm_num) (by linarith [hlog_neg])
    have hAz_eval : ∫ y in Az, 1000 * (4 - Real.log |y - z.re|) = 6000 * δ * (5 - Real.log (3 * δ)) := by
      have hl : IntegrableOn (fun y : ℝ => -Real.log |y - z.re|) Az volume := by
        have : (fun y : ℝ => -Real.log |y - z.re|) = fun y => -Real.log (y - z.re) := funext fun y => by rw [Real.log_abs]
        rw [this]
        exact ((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [hδ0])).mp (intervalIntegrable_log_sub z.re _ _)).neg
      have hrew : (fun y : ℝ => 1000 * (4 - Real.log |y - z.re|)) = fun y => 1000 * (4 + (-Real.log |y - z.re|)) := by
        funext y; ring
      rw [hrew, integral_const_mul, integral_add (integrableOn_const (hs := measure_Icc_lt_top.ne)) hl, setIntegral_const, smul_eq_mul,
        Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith [hδ0]),
        integral_neg_log_abs_Icc z.re (3 * δ) (by positivity) h3δ_le]
      ring
    exact (hmono1.trans hmono2).trans_eq hAz_eval
  have hA_bound : ∫ y in (I08 ∩ A), f y ≤ 12000 * δ * (5 - Real.log (3 * δ)) := by
    have htri : ∫ y in (I08 ∩ A), f y ≤
        (∫ y in (I08 ∩ A), |Real.log ‖β - (y : ℂ)‖| * ρ y) + (∫ y in (I08 ∩ A), |Real.log ‖z0 - (y : ℂ)‖| * ρ y) := by
      have hiβ : IntegrableOn (fun y : ℝ => |Real.log ‖β - (y : ℂ)‖| * ρ y) (I08 ∩ A) volume :=
        ((hint_log β).abs.congr (ae_of_all _ fun y => by dsimp only; rw [abs_mul, abs_of_nonneg (hρ_nonneg y)])).integrableOn
      have hiz : IntegrableOn (fun y : ℝ => |Real.log ‖z0 - (y : ℂ)‖| * ρ y) (I08 ∩ A) volume :=
        ((hint_log z0).abs.congr (ae_of_all _ fun y => by dsimp only; rw [abs_mul, abs_of_nonneg (hρ_nonneg y)])).integrableOn
      rw [← integral_add hiβ hiz]
      refine setIntegral_mono_on hf_int.integrableOn (hiβ.add hiz) (measurableSet_Icc.inter measurableSet_Icc) fun y _ => ?_
      dsimp only [f]
      have := abs_sub (Real.log ‖β - (y : ℂ)‖) (Real.log ‖z0 - (y : ℂ)‖)
      nlinarith [hρ_nonneg y]
    have h1 := hsingle_A β hβ_norm hu1_diff
    have h2 := hsingle_A z0 (by linarith) (by simp [u0, hδ0.le])
    linarith
  have hlog2_lt : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
  have hlog12 : Real.log (12 / δ) ≤ 54 := by
    have hle : 12 / δ ≤ (2 : ℝ) ^ 54 := by dsimp only [δ]; norm_num
    have h1 := Real.log_le_log (by positivity) hle
    rw [Real.log_pow] at h1; linarith
  have hlog3 : -Real.log (3 * δ) ≤ 50 := by
    have hrew : -Real.log (3 * δ) = Real.log ((3 * δ)⁻¹) := (Real.log_inv (3 * δ)).symm
    rw [hrew]
    have hle : (3 * δ)⁻¹ ≤ (2 : ℝ) ^ 50 := by dsimp only [δ]; norm_num
    have h1 := Real.log_le_log (by positivity) hle
    rw [Real.log_pow] at h1; linarith
  have htot : 12000 * δ * (5 - Real.log (3 * δ)) + 4000 * δ * Real.log (12 / δ) ≤ (1 / 2 : ℝ) ^ 28 := by
    have h1 : 12000 * δ * (5 - Real.log (3 * δ)) ≤ 12000 * δ * 55 := by nlinarith
    have h2 : 4000 * δ * Real.log (12 / δ) ≤ 4000 * δ * 54 := by nlinarith
    have h3 : 12000 * δ * 55 + 4000 * δ * 54 ≤ (1 / 2 : ℝ) ^ 28 := by dsimp only [δ]; norm_num
    exact (add_le_add h1 h2).trans h3
  calc |∫ y : ℝ, (Real.log ‖β - (y : ℂ)‖ - Real.log ‖z0 - (y : ℂ)‖) * ρ y|
      ≤ ∫ y : ℝ, f y := habs_le_f
    _ = ∫ y in I08, f y := hf_eq_I08
    _ = (∫ y in (I08 ∩ A), f y) + (∫ y in (I08 \ A), f y) := hf_split
    _ ≤ 12000 * δ * (5 - Real.log (3 * δ)) + 4000 * δ * Real.log (12 / δ) := add_le_add hA_bound hB_bound
    _ ≤ (1 / 2 : ℝ) ^ 28 := htot


private lemma polyOfListZ_leadingCoeff_of_getLast {cs : List Int} {lc : Int}
    (hlast : cs.getLast? = some lc) (hlc : lc ≠ 0) :
    (polyOfListZ cs).natDegree = cs.length - 1 ∧ (polyOfListZ cs).leadingCoeff = lc ∧ polyOfListZ cs ≠ 0 := by
  have hlen : 0 < cs.length := by cases cs with | nil => simp at hlast | cons _ _ => simp
  have hcoeff : (polyOfListZ cs).coeff (cs.length - 1) = lc := by
    rw [polyOfListZ_coeff, List.getD_eq_getElem?_getD]
    have h1 : cs[cs.length - 1]? = cs.getLast? := by
      rw [List.getLast?_eq_getElem?]
    rw [h1, hlast]; rfl
  have hne : polyOfListZ cs ≠ 0 := fun h => by rw [h, Polynomial.coeff_zero] at hcoeff; exact hlc hcoeff.symm
  have hdeg_ge : cs.length - 1 ≤ (polyOfListZ cs).natDegree :=
    Polynomial.le_natDegree_of_ne_zero (by rwa [hcoeff])
  have hdeg_eq : (polyOfListZ cs).natDegree = cs.length - 1 :=
    le_antisymm (polyOfListZ_natDegree_le cs) hdeg_ge
  refine ⟨hdeg_eq, ?_, hne⟩
  rw [Polynomial.leadingCoeff, hdeg_eq, hcoeff]

private lemma evalRootsPotSum_sound {N : ℕ} {e G : ℕ → ℝ} {getTree : Nat → TreeNode}
    {getKnot : Nat → Int} {getHeight getSlope : Nat → Iv}
    (hD : DataValid N e G getKnot getHeight getSlope) (hT : TreeValid N e G getTree)
    {fuel rootId : ℕ} (hrootLo : (getTree rootId).1.1 = 0) (hrootHi : (getTree rootId).1.2.1 = N)
    (hρ_meas : Measurable (pwLin N e G))
    (hρ_nonneg : ∀ y, 0 ≤ pwLin N e G y)
    (hρ_le : ∀ y, pwLin N e G y ≤ 1000)
    (hρ_supp : ∀ y, y ∉ Set.Icc (0 : ℝ) 8 → pwLin N e G y = 0) :
    ∀ (rs : List (Int × Int)) (β : Fin rs.length → ℂ),
      (∀ k : Fin rs.length,
        ‖β k - ((((((rs.getD k.val (0, 0)).1 : Int) : ℝ) / S) : ℂ) +
          (((((rs.getD k.val (0, 0)).2 : Int) : ℝ) / S) : ℂ) * Complex.I)‖ ≤ (1 / 2 : ℝ) ^ 50) →
      (evalRootsPotSum getTree getKnot getHeight getSlope fuel rootId rs).1 = true →
      InIv (∑ k : Fin rs.length, ∫ y : ℝ, Real.log ‖β k - (y : ℂ)‖ * pwLin N e G y)
        (evalRootsPotSum getTree getKnot getHeight getSlope fuel rootId rs).2
  | [], _, _, _ => by simp [evalRootsPotSum, InIv_zero]
  | (uS, vS) :: rest, β, hβ, hok => by
    unfold evalRootsPotSum at hok ⊢
    cases hbnd : Nat.ble (Nat.add uS.natAbs vS.natAbs) (Nat.mul 16 S) with
    | false => simp only [hbnd] at hok; simp at hok
    | true =>
      simp only [hbnd] at hok ⊢
      cases hpot : evalComplexPotTree getTree getKnot getHeight getSlope uS vS fuel rootId with
      | mk ok1 v1 =>
        cases ok1 with
        | false => simp only [hpot] at hok; simp at hok
        | true =>
          simp only [hpot] at hok ⊢
          cases hrec : evalRootsPotSum getTree getKnot getHeight getSlope fuel rootId rest with
          | mk ok2 v2 =>
            cases ok2 with
            | false => simp only [hrec] at hok; simp at hok
            | true =>
              simp only [hrec] at hok ⊢
              set z0 : ℂ := (((uS : ℝ) / S) : ℂ) + (((vS : ℝ) / S) : ℂ) * Complex.I
              have hz0_bnd : ‖z0‖ ≤ 16 := by
                have hnat : uS.natAbs + vS.natAbs ≤ 16 * S := Nat.ble_eq.mp hbnd
                have hR : (uS.natAbs : ℝ) + (vS.natAbs : ℝ) ≤ 16 * (S : ℝ) := by exact_mod_cast hnat
                have h1 : ‖z0‖ ≤ |z0.re| + |z0.im| := Complex.norm_le_abs_re_add_abs_im _
                have hre0 : z0.re = (uS : ℝ) / (S : ℝ) := by
                  dsimp only [z0]
                  have a1 : (((uS : ℝ) / S) : ℂ) = Complex.ofReal ((uS : ℝ) / S) := by push_cast; rfl
                  have a2 : (((vS : ℝ) / S) : ℂ) = Complex.ofReal ((vS : ℝ) / S) := by push_cast; rfl
                  rw [a1, a2]; simp
                have him0 : z0.im = (vS : ℝ) / (S : ℝ) := by
                  dsimp only [z0]
                  have a1 : (((uS : ℝ) / S) : ℂ) = Complex.ofReal ((uS : ℝ) / S) := by push_cast; rfl
                  have a2 : (((vS : ℝ) / S) : ℂ) = Complex.ofReal ((vS : ℝ) / S) := by push_cast; rfl
                  rw [a1, a2]; simp
                have hre : |z0.re| = (uS.natAbs : ℝ) / (S : ℝ) := by
                  rw [hre0, abs_div, abs_of_pos Sr_pos, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
                have him : |z0.im| = (vS.natAbs : ℝ) / (S : ℝ) := by
                  rw [him0, abs_div, abs_of_pos Sr_pos, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
                rw [hre, him, ← add_div] at h1
                exact h1.trans ((div_le_iff₀ Sr_pos).mpr hR)
              have hv1_in : InIv (∫ y : ℝ, Real.log ‖z0 - (y : ℂ)‖ * pwLin N e G y) v1 := by
                have htr := evalComplexPotTree_sound hD hT uS vS fuel rootId (by rw [hpot])
                rw [hpot, hrootLo, hrootHi] at htr; dsimp only at htr
                have hsum_eq : ∑ k ∈ Finset.Ico 0 N, ∫ y : ℝ, Real.log ‖z0 - (y : ℂ)‖ * pwPiece e G k y =
                    ∫ y : ℝ, Real.log ‖z0 - (y : ℂ)‖ * pwLin N e G y := by
                  rw [Nat.Ico_zero_eq_range]
                  have hint_k : ∀ k ∈ Finset.range N, Integrable (fun y : ℝ => Real.log ‖z0 - (y : ℂ)‖ * pwPiece e G k y) volume := fun k hk => by
                    have hkN : k < N := Finset.mem_range.mp hk
                    have hpw_le : ∀ y, pwPiece e G k y ≤ 1000 := fun y => by
                      have h1 : pwPiece e G k y ≤ pwLin N e G y := by
                        rw [pwLin_eq_sum_pwPiece]
                        exact Finset.single_le_sum (fun j hj => pwPiece_nonneg hD.1 hD.2.1 (Finset.mem_range.mp hj) y) hk
                      exact h1.trans (hρ_le y)
                    have hpw_supp : ∀ y, y ∉ Set.Icc (0 : ℝ) 8 → pwPiece e G k y = 0 := fun y hy => by
                      have h0 : 0 ≤ pwPiece e G k y := pwPiece_nonneg hD.1 hD.2.1 hkN y
                      have h1 : pwPiece e G k y ≤ pwLin N e G y := by
                        rw [pwLin_eq_sum_pwPiece]
                        exact Finset.single_le_sum (fun j hj => pwPiece_nonneg hD.1 hD.2.1 (Finset.mem_range.mp hj) y) hk
                      linarith [hρ_supp y hy]
                    have hpw_meas : Measurable (pwPiece e G k) := by
                      let pieceFn : ℝ → ℝ := fun y => (G k * (e (k + 1) - y) + G (k + 1) * (y - e k)) / (e (k + 1) - e k)
                      have hcont_p : Continuous pieceFn := by dsimp only [pieceFn]; fun_prop
                      have : pwPiece e G k = Set.indicator (Set.Ico (e k) (e (k + 1))) pieceFn := by
                        funext y; unfold pwPiece
                        split_ifs with hy
                        · rw [Set.indicator_of_mem (Set.mem_Ico.mpr hy)]
                        · rw [Set.indicator_of_notMem (fun h => hy (Set.mem_Ico.mp h))]
                      rw [this]; exact hcont_p.measurable.indicator measurableSet_Ico
                    have hdom : Integrable (fun y : ℝ => (|Real.log (|y - z0.re|)| + Real.log (‖z0‖ + 9)) * Set.indicator (Set.Icc (0 : ℝ) 8) (fun _ => (1000 : ℝ)) y) volume := by
                      have h1 : IntegrableOn (fun y : ℝ => |Real.log (|y - z0.re|)| + Real.log (‖z0‖ + 9)) (Set.Icc (0 : ℝ) 8) volume := by
                        have hl : IntervalIntegrable (fun y : ℝ => Real.log (y - z0.re)) volume 0 8 := intervalIntegrable_log_sub z0.re 0 8
                        have hla : IntegrableOn (fun y : ℝ => |Real.log (|y - z0.re|)|) (Set.Icc (0 : ℝ) 8) volume := by
                          have : (fun y : ℝ => |Real.log (|y - z0.re|)|) = fun y => |Real.log (y - z0.re)| := funext fun y => by rw [Real.log_abs]
                          rw [this]; exact ((intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mp hl).abs
                        exact hla.add (integrableOn_const (hs := measure_Icc_lt_top.ne))
                      have heq : (fun y : ℝ => (|Real.log (|y - z0.re|)| + Real.log (‖z0‖ + 9)) * Set.indicator (Set.Icc (0 : ℝ) 8) (fun _ => (1000 : ℝ)) y) =
                          Set.indicator (Set.Icc (0 : ℝ) 8) (fun y => 1000 * (|Real.log (|y - z0.re|)| + Real.log (‖z0‖ + 9))) := by
                        funext y; by_cases hy : y ∈ Set.Icc (0 : ℝ) 8 <;> simp [hy, mul_comm]
                      rw [heq]; exact (integrable_indicator_iff measurableSet_Icc).mpr (h1.const_mul 1000)
                    refine hdom.mono' ((((continuous_const.sub Complex.continuous_ofReal).norm.measurable.log).mul hpw_meas).aestronglyMeasurable) ?_
                    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton z0.re)] with y hy_ne
                    have hy0 : y ≠ z0.re := by simpa [Set.mem_compl_iff, Set.mem_singleton_iff] using hy_ne
                    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pwPiece_nonneg hD.1 hD.2.1 hkN y)]
                    by_cases hy : y ∈ Set.Icc (0 : ℝ) 8
                    · rw [Set.indicator_of_mem hy]
                      have hup : ‖z0 - (y : ℂ)‖ ≤ ‖z0‖ + 9 := by
                        have := norm_sub_le z0 (y : ℂ)
                        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hy.1] at this; linarith [hy.2]
                      have hlo : |y - z0.re| ≤ ‖z0 - (y : ℂ)‖ := by
                        have h := Complex.abs_re_le_norm (z0 - (y : ℂ)); simpa [abs_sub_comm] using h
                      have hypos : 0 < |y - z0.re| := abs_pos.mpr (sub_ne_zero.mpr hy0)
                      have hpos : 0 < ‖z0 - (y : ℂ)‖ := lt_of_lt_of_le hypos hlo
                      have h9 : 0 ≤ Real.log (‖z0‖ + 9) := Real.log_nonneg (by linarith [norm_nonneg z0])
                      have hlb : |Real.log ‖z0 - (y : ℂ)‖| ≤ |Real.log (|y - z0.re|)| + Real.log (‖z0‖ + 9) :=
                        abs_le.mpr ⟨by linarith [Real.log_le_log hypos hlo, neg_abs_le (Real.log (|y - z0.re|))],
                          (Real.log_le_log hpos hup).trans (by linarith [abs_nonneg (Real.log (|y - z0.re|))])⟩
                      exact mul_le_mul hlb (hpw_le y) (pwPiece_nonneg hD.1 hD.2.1 hkN y) (add_nonneg (abs_nonneg _) h9)
                    · rw [hpw_supp y hy, mul_zero, Set.indicator_of_notMem hy, mul_zero]
                  rw [← integral_sum_range (fun k y => Real.log ‖z0 - (y : ℂ)‖ * pwPiece e G k y) N
                    (fun k hk => hint_k k (Finset.mem_range.mpr hk))]
                  refine integral_congr_ae (ae_of_all _ fun y => ?_)
                  dsimp only
                  rw [pwLin_eq_sum_pwPiece, Finset.mul_sum]
                change InIv (∑ k ∈ Finset.Ico 0 N, ∫ y : ℝ, Real.log ‖z0 - (y : ℂ)‖ * pwPiece e G k y) v1 at htr
                rwa [hsum_eq] at htr
              have hpert := potential_perturb_bound hρ_meas hρ_nonneg hρ_le hρ_supp hz0_bnd (by simpa [z0] using hβ ⟨0, Nat.succ_pos _⟩)
              have hpert_in : InIv ((∫ y : ℝ, Real.log ‖β ⟨0, Nat.succ_pos _⟩ - (y : ℂ)‖ * pwLin N e G y) -
                  (∫ y : ℝ, Real.log ‖z0 - (y : ℂ)‖ * pwLin N e G y)) (Int.neg PERT_PAD_28, PERT_PAD_28) := by
                have hS28 : (S : ℝ) * (1 / 2 : ℝ) ^ 28 = (PERT_PAD_28 : ℝ) := by
                  unfold PERT_PAD_28 S logS; push_cast; norm_num
                have habs := abs_le.mp (show |(S : ℝ) * ((∫ y : ℝ, Real.log ‖β ⟨0, Nat.succ_pos _⟩ - (y : ℂ)‖ * pwLin N e G y) -
                    (∫ y : ℝ, Real.log ‖z0 - (y : ℂ)‖ * pwLin N e G y))| ≤ (PERT_PAD_28 : ℝ) by
                  rw [abs_mul, abs_of_pos Sr_pos, ← hS28]; exact mul_le_mul_of_nonneg_left hpert Sr_pos.le)
                refine ⟨?_, ?_⟩
                · dsimp only
                  change (((-PERT_PAD_28 : Int) : ℝ)) ≤ _
                  rw [Int.cast_neg]; linarith [habs.1]
                · exact habs.2
              have hhead_in : InIv (∫ y : ℝ, Real.log ‖β ⟨0, Nat.succ_pos _⟩ - (y : ℂ)‖ * pwLin N e G y)
                  (ivAdd v1 (Int.neg PERT_PAD_28, PERT_PAD_28)) := by
                have := InIv_add hv1_in hpert_in
                simpa using this
              have htail_in := evalRootsPotSum_sound hD hT hrootLo hrootHi hρ_meas hρ_nonneg hρ_le hρ_supp rest
                (fun k => β ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩)
                (fun k => by simpa using hβ ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩)
                (by rw [hrec])
              rw [hrec] at htail_in; dsimp only at htail_in
              have hsum_split : ∑ k : Fin ((uS, vS) :: rest).length, ∫ y : ℝ, Real.log ‖β k - (y : ℂ)‖ * pwLin N e G y =
                  (∫ y : ℝ, Real.log ‖β ⟨0, Nat.succ_pos _⟩ - (y : ℂ)‖ * pwLin N e G y) +
                  ∑ k : Fin rest.length, ∫ y : ℝ, Real.log ‖β ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ - (y : ℂ)‖ * pwLin N e G y := by
                exact Fin.sum_univ_succ fun k => ∫ y : ℝ, Real.log ‖β k - (y : ℂ)‖ * pwLin N e G y
              rw [hsum_split]
              exact InIv_add hhead_in htail_in

theorem checkPolyU2_sound {N : ℕ} {e G : ℕ → ℝ} {getTree : Nat → TreeNode}
    {getKnot : Nat → Int} {getHeight getSlope : Nat → Iv}
    (hD : DataValid N e G getKnot getHeight getSlope) (hT : TreeValid N e G getTree)
    {fuel rootId : ℕ} (hrootLo : (getTree rootId).1.1 = 0) (hrootHi : (getTree rootId).1.2.1 = N)
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ_eq : ∀ f : ℝ → ℝ, ∫ y, f y ∂μ = ∫ y, f y * pwLin N e G y)
    (hnoatom : ∀ x : ℝ, μ {x} = 0)
    (hlog_int : ∀ z : ℂ, Integrable (fun y : ℝ => Real.log ‖z - (y : ℂ)‖) μ)
    (hρ_meas : Measurable (pwLin N e G))
    (hρ_nonneg : ∀ y, 0 ≤ pwLin N e G y)
    (hρ_le : ∀ y, pwLin N e G y ≤ 1000)
    (hρ_supp : ∀ y, y ∉ Set.Icc (0 : ℝ) 8 → pwLin N e G y = 0)
    {cs : List Int} {rs : List (Int × Int)} {radS : ℕ}
    (hok : checkPolyU2 getTree getKnot getHeight getSlope fuel rootId cs rs radS = true) :
    0 < (polyOfListZ cs).natDegree ∧
    0 < (polyOfListZ cs).leadingCoeff ∧
    0 ≤ ∫ y, Real.log |evalR (polyOfListZ cs) y| ∂μ := by
  unfold checkPolyU2 at hok; dsimp only at hok
  cases hlast : cs.getLast? with
  | none => rw [hlast] at hok; simp at hok
  | some lc =>
    rw [hlast] at hok; dsimp only at hok
    cases lc with
    | negSucc _ => simp at hok
    | ofNat lcN =>
      dsimp only at hok
      cases hpre : ((Nat.ble 1 lcN && Nat.blt lcN (Nat.pow 2 128) &&
          Nat.beq rs.length (Nat.sub cs.length 1) && Nat.ble 1 rs.length &&
          Nat.ble radS (Nat.pow 2 50)) &&
          checkAllRootDisks cs radS rs && checkDisjointDisks radS rs) with
      | false => rw [hpre] at hok; simp at hok
      | true =>
        rw [hpre] at hok; dsimp only at hok
        cases hsum : evalRootsPotSum getTree getKnot getHeight getSlope fuel rootId rs with
        | mk okS sumIv =>
          cases okS with
          | false => rw [hsum] at hok; simp at hok
          | true =>
            rw [hsum] at hok; dsimp only at hok
            simp only [Bool.and_eq_true] at hpre
            obtain ⟨⟨⟨⟨⟨⟨hlc1, hlc128⟩, hrlen⟩, hr1⟩, hrad50⟩, hAll⟩, hDisj⟩ := hpre
            have hlcPos : 0 < lcN := Nat.ble_eq.mp hlc1
            have hlcLt : lcN < 1 * 2 ^ 128 := by simpa using Nat.blt_eq.mp hlc128
            have hrLenEq : rs.length = cs.length - 1 := Nat.eq_of_beq_eq_true hrlen
            have hrPos : 1 ≤ rs.length := Nat.ble_eq.mp hr1
            have hradLe : radS ≤ 2 ^ 50 := Nat.ble_eq.mp hrad50
            have hlcNeZ : (Int.ofNat lcN : Int) ≠ 0 := by change (lcN : Int) ≠ 0; omega
            obtain ⟨hdegEq, hlcEq, hQne⟩ := polyOfListZ_leadingCoeff_of_getLast hlast hlcNeZ
            have hQdeg : (polyOfListZ cs).natDegree = rs.length := hdegEq.trans hrLenEq.symm
            refine ⟨by rw [hQdeg]; omega, by rw [hlcEq]; change (0 : Int) < (lcN : Int); exact_mod_cast hlcPos, ?_⟩
            obtain ⟨β, hrootsEq, hβball⟩ := roots_bijection_of_disks hQdeg hQne hAll hDisj
            have hβ50 : ∀ k : Fin rs.length,
                ‖β k - ((((((rs.getD k.val (0, 0)).1 : Int) : ℝ) / S) : ℂ) +
                  (((((rs.getD k.val (0, 0)).2 : Int) : ℝ) / S) : ℂ) * Complex.I)‖ ≤ (1 / 2 : ℝ) ^ 50 := fun k => by
              refine (hβball k).trans ?_
              have hradR : (radS : ℝ) ≤ (2 ^ 50 : ℝ) := by exact_mod_cast hradLe
              have hS2 : (S : ℝ) = (2 ^ 100 : ℝ) := by unfold S logS; norm_num
              rw [hS2, div_le_iff₀ (by positivity : (0 : ℝ) < (2 ^ 100 : ℝ))]
              linarith [show (1 / 2 : ℝ) ^ 50 * (2 ^ 100 : ℝ) = (2 ^ 50 : ℝ) by norm_num]
            have hsumIv := evalRootsPotSum_sound hD hT hrootLo hrootHi hρ_meas hρ_nonneg hρ_le hρ_supp rs β hβ50 (by rw [hsum])
            rw [hsum] at hsumIv; dsimp only at hsumIv
            have hlogLc : InIv (Real.log |((polyOfListZ cs).leadingCoeff : ℝ)|) (ivLogRat lcN 1) := by
              rw [hlcEq]
              change InIv (Real.log |(lcN : ℝ)|) (ivLogRat lcN 1)
              rw [abs_of_pos (by exact_mod_cast hlcPos : (0 : ℝ) < lcN)]
              simpa [div_one] using InIv_logRat hlcPos (by decide : 0 < 1) hlcLt (by omega : 1 ≤ lcN * 2 ^ 128)
            have htotIv : InIv (Real.log |((polyOfListZ cs).leadingCoeff : ℝ)| +
                ∑ k : Fin rs.length, ∫ y : ℝ, Real.log ‖β k - (y : ℂ)‖ * pwLin N e G y) (ivAdd (ivLogRat lcN 1) sumIv) :=
              InIv_add hlogLc hsumIv
            have hlo0 : (0 : Int) ≤ (ivAdd (ivLogRat lcN 1) sumIv).1 := by
              cases h0 : (ivAdd (ivLogRat lcN 1) sumIv).1 with
              | ofNat _ => exact Int.natCast_nonneg _
              | negSucc _ => rw [h0] at hok; cases hok
            have hnonneg : 0 ≤ Real.log |((polyOfListZ cs).leadingCoeff : ℝ)| +
                ∑ k : Fin rs.length, ∫ y : ℝ, Real.log ‖β k - (y : ℂ)‖ * pwLin N e G y := by
              have h1 := htotIv.1
              have h0R : (0 : ℝ) ≤ ((ivAdd (ivLogRat lcN 1) sumIv).1 : ℝ) := by exact_mod_cast hlo0
              nlinarith [Sr_pos]
            have hform := (Trace86.integral_log_abs_evalR_eq_sum_roots μ hnoatom hlog_int (polyOfListZ cs) hQne).2.2
            rw [hform, hrootsEq, Multiset.map_map]
            have hmap : ((Finset.univ.val.map ((fun z => ∫ y : ℝ, Real.log ‖z - (y : ℂ)‖ ∂μ) ∘ β)).sum) =
                ∑ k : Fin rs.length, ∫ y : ℝ, Real.log ‖β k - (y : ℂ)‖ * pwLin N e G y := by
              change ∑ k : Fin rs.length, ∫ y : ℝ, Real.log ‖β k - (y : ℂ)‖ ∂μ = _
              refine Finset.sum_congr rfl fun k _ => hμ_eq _
            rwa [hmap]

end Trace86.ComplexPotCert

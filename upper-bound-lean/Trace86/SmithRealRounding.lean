module

public import Mathlib
public import Trace86.MinkowskiMahler

@[expose] public section


open Polynomial MeasureTheory Set Filter Topology BigOperators
open AuxCommon

namespace Trace86


noncomputable def chebMonic (a b : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | r + 1 =>
    Polynomial.C (2 * ((b - a) / 4) ^ (r + 1)) *
      (Polynomial.Chebyshev.T ℝ ((r + 1 : ℕ) : ℤ)).comp
        (Polynomial.C (2 / (b - a)) * Polynomial.X - Polynomial.C ((a + b) / (b - a)))

noncomputable def chebRoot (a b : ℝ) (m : ℕ) (k : Fin m) : ℝ :=
  (a + b) / 2 + (b - a) / 2 * Real.cos ((2 * ((m - 1 - k.val : ℕ) : ℝ) + 1) * Real.pi / (2 * (m : ℝ)))

noncomputable def chebExt (a b : ℝ) (r : ℕ) (j : Fin (r + 1)) : ℝ :=
  (a + b) / 2 + (b - a) / 2 * Real.cos (((r + 1 - j.val : ℕ) : ℝ) * Real.pi / ((r + 2 : ℕ) : ℝ))

noncomputable def chebPruned (a b : ℝ) (r : ℕ) : ℝ[X] :=
  ∏ k : Fin r, (Polynomial.X - Polynomial.C (chebRoot a b (r + 2) ⟨k.val + 1, by omega⟩))

lemma chebMonic_eval_cos {a b : ℝ} (hab : a < b) {r : ℕ} (hr : 1 ≤ r) (θ : ℝ) :
    (chebMonic a b r).eval ((a + b) / 2 + (b - a) / 2 * Real.cos θ) =
      2 * ((b - a) / 4) ^ r * Real.cos ((r : ℝ) * θ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  simp only [chebMonic, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
    Polynomial.eval_sub, Polynomial.eval_X]
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  have hlin : 2 / (b - a) * ((a + b) / 2 + (b - a) / 2 * Real.cos θ) - (a + b) / (b - a) = Real.cos θ := by
    field_simp; ring
  rw [hlin, Polynomial.Chebyshev.T_real_cos]
  norm_cast

lemma chebMonic_natDegree {a b : ℝ} (hab : a < b) (r : ℕ) :
    (chebMonic a b r).natDegree = r := by
  cases r with
  | zero => simp [chebMonic]
  | succ k =>
    have hba : 0 < b - a := sub_pos.mpr hab
    have hlin_deg : (Polynomial.C (2 / (b - a)) * Polynomial.X - Polynomial.C ((a + b) / (b - a))).natDegree = 1 := by
      rw [sub_eq_add_neg, ← Polynomial.C_neg, Polynomial.natDegree_add_C,
        Polynomial.natDegree_C_mul_X _ (by positivity : (2 / (b - a) : ℝ) ≠ 0)]
    have hT_deg : (Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).natDegree = k + 1 := by
      rw [Polynomial.Chebyshev.natDegree_T, Int.natAbs_natCast]
    have hc_ne : (2 * ((b - a) / 4) ^ (k + 1) : ℝ) ≠ 0 := by positivity
    simp only [chebMonic]
    rw [Polynomial.natDegree_C_mul hc_ne, Polynomial.natDegree_comp, hT_deg, hlin_deg, mul_one]

lemma chebMonic_monic {a b : ℝ} (hab : a < b) (r : ℕ) :
    (chebMonic a b r).Monic := by
  cases r with
  | zero => simp [chebMonic]
  | succ k =>
    have hba : 0 < b - a := sub_pos.mpr hab
    have hba_ne : b - a ≠ 0 := hba.ne'
    have hlin_deg : (Polynomial.C (2 / (b - a)) * Polynomial.X - Polynomial.C ((a + b) / (b - a))).natDegree = 1 := by
      rw [sub_eq_add_neg, ← Polynomial.C_neg, Polynomial.natDegree_add_C,
        Polynomial.natDegree_C_mul_X _ (by positivity : (2 / (b - a) : ℝ) ≠ 0)]
    have hlin_lc : (Polynomial.C (2 / (b - a)) * Polynomial.X - Polynomial.C ((a + b) / (b - a))).leadingCoeff = 2 / (b - a) := by
      rw [sub_eq_add_neg, ← Polynomial.C_neg, add_comm,
        Polynomial.leadingCoeff_add_of_degree_lt (Polynomial.degree_lt_degree (by
          rw [Polynomial.natDegree_C, Polynomial.natDegree_C_mul_X _ (by positivity : (2 / (b - a) : ℝ) ≠ 0)]; omega)),
        Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_X, mul_one]
    have hT_deg : (Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).natDegree = k + 1 := by
      rw [Polynomial.Chebyshev.natDegree_T, Int.natAbs_natCast]
    have hT_lc : (Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).leadingCoeff = 2 ^ k := by
      rw [Polynomial.Chebyshev.leadingCoeff_T, Int.natAbs_natCast]; simp
    rw [Polynomial.Monic, chebMonic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
    have hcomp_lc : ((Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).comp
        (Polynomial.C (2 / (b - a)) * Polynomial.X - Polynomial.C ((a + b) / (b - a)))).leadingCoeff =
        (Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).leadingCoeff *
        (Polynomial.C (2 / (b - a)) * Polynomial.X - Polynomial.C ((a + b) / (b - a))).leadingCoeff ^
          (Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).natDegree := by
      rw [Polynomial.leadingCoeff_comp (by rw [hlin_deg]; omega)]
    rw [hcomp_lc, hT_lc, hT_deg, hlin_lc]
    rw [div_pow, div_pow]
    have h4 : (4 : ℝ) ^ (k + 1) = 2 ^ (k + 1) * 2 ^ (k + 1) := by rw [← mul_pow]; norm_num
    have h2 : (2 : ℝ) ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
    field_simp [hba_ne]
    rw [h4, h2]

lemma chebMonic_abs_le {a b : ℝ} (hab : a < b) (r : ℕ) {x : ℝ} (hx : x ∈ Icc a b) :
    |(chebMonic a b r).eval x| ≤ 2 * ((b - a) / 4) ^ r := by
  cases r with
  | zero => simp [chebMonic]
  | succ k =>
    have hba : 0 < b - a := sub_pos.mpr hab
    let t : ℝ := (x - (a + b) / 2) / ((b - a) / 2)
    have ht1 : -1 ≤ t := by
      unfold t; rw [le_div_iff₀ (half_pos hba)]; linarith [hx.1]
    have ht2 : t ≤ 1 := by
      unfold t; rw [div_le_iff₀ (half_pos hba)]; linarith [hx.2]
    let θ : ℝ := Real.arccos t
    have hx_eq : x = (a + b) / 2 + (b - a) / 2 * Real.cos θ := by
      rw [Real.cos_arccos ht1 ht2]; unfold t; field_simp [hba.ne']; ring
    rw [hx_eq, chebMonic_eval_cos hab (Nat.succ_pos k) θ, abs_mul,
      abs_of_pos (by positivity : 0 < 2 * ((b - a) / 4) ^ (k + 1))]
    calc 2 * ((b - a) / 4) ^ (k + 1) * |Real.cos (((k + 1 : ℕ) : ℝ) * θ)|
        ≤ 2 * ((b - a) / 4) ^ (k + 1) * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
      _ = 2 * ((b - a) / 4) ^ (k + 1) := mul_one _

private lemma abs_sin_nat_mul_le (m : ℕ) (θ : ℝ) : |Real.sin ((m : ℝ) * θ)| ≤ (m : ℝ) * |Real.sin θ| := by
  induction m with
  | zero => simp
  | succ k ih =>
    push_cast
    rw [add_mul, one_mul, Real.sin_add]
    calc |Real.sin ((k : ℝ) * θ) * Real.cos θ + Real.cos ((k : ℝ) * θ) * Real.sin θ|
        ≤ |Real.sin ((k : ℝ) * θ) * Real.cos θ| + |Real.cos ((k : ℝ) * θ) * Real.sin θ| := abs_add_le _ _
      _ = |Real.sin ((k : ℝ) * θ)| * |Real.cos θ| + |Real.cos ((k : ℝ) * θ)| * |Real.sin θ| := by
          rw [abs_mul, abs_mul]
      _ ≤ |Real.sin ((k : ℝ) * θ)| * 1 + 1 * |Real.sin θ| :=
          add_le_add (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _))
            (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _))
      _ ≤ (k : ℝ) * |Real.sin θ| + |Real.sin θ| := by linarith
      _ = ((k : ℝ) + 1) * |Real.sin θ| := by ring

private lemma abs_deriv_chebT_le (m : ℕ) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    |(Polynomial.Chebyshev.T ℝ (m : ℤ)).derivative.eval t| ≤ (m : ℝ) ^ 2 := by
  have hopen : ∀ u ∈ Ioo (-1 : ℝ) 1, |(Polynomial.Chebyshev.T ℝ (m : ℤ)).derivative.eval u| ≤ (m : ℝ) ^ 2 := by
    intro u hu
    let θ : ℝ := Real.arccos u
    have hθ_pos : 0 < θ := Real.arccos_pos.mpr hu.2
    have hθ_lt : θ < Real.pi := Real.arccos_lt_pi.mpr hu.1
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
    have hcos_eq : Real.cos θ = u := Real.cos_arccos hu.1.le hu.2.le
    have h1 : HasDerivAt (fun φ : ℝ => (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval (Real.cos φ))
        ((Polynomial.Chebyshev.T ℝ (m : ℤ)).derivative.eval (Real.cos θ) * (-Real.sin θ)) θ :=
      ((Polynomial.Chebyshev.T ℝ (m : ℤ)).hasDerivAt (Real.cos θ)).comp θ (Real.hasDerivAt_cos θ)
    have h2 : HasDerivAt (fun φ : ℝ => Real.cos ((m : ℝ) * φ))
        (-Real.sin ((m : ℝ) * θ) * (m : ℝ)) θ := by
      have hm : HasDerivAt (fun φ : ℝ => (m : ℝ) * φ) (m : ℝ) θ := by
        simpa using (hasDerivAt_id θ).const_mul (m : ℝ)
      exact (Real.hasDerivAt_cos ((m : ℝ) * θ)).comp θ hm
    have hfun : (fun φ : ℝ => (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval (Real.cos φ)) =
        (fun φ : ℝ => Real.cos ((m : ℝ) * φ)) := by
      funext φ; rw [Polynomial.Chebyshev.T_real_cos]; norm_cast
    rw [hfun] at h1
    have heq := h1.unique h2
    rw [hcos_eq] at heq
    have habs : |(Polynomial.Chebyshev.T ℝ (m : ℤ)).derivative.eval u| * |Real.sin θ| =
        (m : ℝ) * |Real.sin ((m : ℝ) * θ)| := by
      have h' := congrArg abs heq
      simpa [abs_mul, mul_comm] using h'
    have hbound := abs_sin_nat_mul_le m θ
    have hmul : |(Polynomial.Chebyshev.T ℝ (m : ℤ)).derivative.eval u| * |Real.sin θ| ≤
        (m : ℝ) ^ 2 * |Real.sin θ| := by
      rw [habs, sq, mul_assoc]
      exact mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg m)
    exact le_of_mul_le_mul_right hmul (abs_pos.mpr hsin_pos.ne')
  have hcont : Continuous (fun u : ℝ => |(Polynomial.Chebyshev.T ℝ (m : ℤ)).derivative.eval u|) :=
    (Polynomial.Chebyshev.T ℝ (m : ℤ)).derivative.continuous.abs
  have hcl : t ∈ closure (Ioo (-1 : ℝ) 1) := by
    rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]; exact ht
  exact isClosed_le hcont continuous_const |>.closure_subset_iff.mpr hopen hcl

lemma chebMonic_deriv_abs_le {a b : ℝ} (hab : a < b) {r : ℕ} (hr : 1 ≤ r) {x : ℝ} (hx : x ∈ Icc a b) :
    |(chebMonic a b r).derivative.eval x| ≤ (r : ℝ) ^ 2 * ((b - a) / 4) ^ (r - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have hba : 0 < b - a := sub_pos.mpr hab
  let lin : ℝ[X] := Polynomial.C (2 / (b - a)) * Polynomial.X - Polynomial.C ((a + b) / (b - a))
  have hlin_deriv : lin.derivative = Polynomial.C (2 / (b - a)) := by
    simp [lin]
  have hderiv : (chebMonic a b (k + 1)).derivative =
      Polynomial.C (2 * ((b - a) / 4) ^ (k + 1)) *
        (((Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).derivative.comp lin) * lin.derivative) := by
    simp only [chebMonic, Polynomial.derivative_C_mul, Polynomial.derivative_comp, lin]
    ring
  rw [hderiv, hlin_deriv]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp]
  have hlin_mem : lin.eval x ∈ Icc (-1 : ℝ) 1 := by
    simp only [lin, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mem_Icc]
    constructor
    · rw [le_sub_iff_add_le, show (-1 : ℝ) + (a + b) / (b - a) = 2 * a / (b - a) by field_simp [hba.ne']; ring]
      rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (by linarith [hx.1]) hba.le
    · rw [sub_le_iff_le_add, show (1 : ℝ) + (a + b) / (b - a) = 2 * b / (b - a) by field_simp [hba.ne']; ring]
      rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (by linarith [hx.2]) hba.le
  have hT := abs_deriv_chebT_le (k + 1) hlin_mem
  rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * ((b - a) / 4) ^ (k + 1)),
    abs_mul, abs_of_pos (by positivity : 0 < 2 / (b - a))]
  have hcoef : 2 * ((b - a) / 4) ^ (k + 1) * (2 / (b - a)) = ((b - a) / 4) ^ k := by
    rw [pow_succ]; field_simp [hba.ne']; ring
  calc 2 * ((b - a) / 4) ^ (k + 1) * (|(Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).derivative.eval (lin.eval x)| * (2 / (b - a)))
      = (2 * ((b - a) / 4) ^ (k + 1) * (2 / (b - a))) * |(Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).derivative.eval (lin.eval x)| := by ring
    _ = ((b - a) / 4) ^ k * |(Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).derivative.eval (lin.eval x)| := by rw [hcoef]
    _ ≤ ((b - a) / 4) ^ k * ((k + 1 : ℕ) : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hT (by positivity)
    _ = ((k + 1 : ℕ) : ℝ) ^ 2 * ((b - a) / 4) ^ ((k + 1) - 1) := by simp [mul_comm]

lemma chebRoot_strictMono {a b : ℝ} (hab : a < b) (m : ℕ) :
    StrictMono (chebRoot a b m) := by
  intro i j hij
  have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le i.val) (Nat.lt_trans hij j.isLt)
  have hba : 0 < (b - a) / 2 := half_pos (sub_pos.mpr hab)
  unfold chebRoot
  apply add_lt_add_of_le_of_lt le_rfl
  apply mul_lt_mul_of_pos_left _ hba
  apply Real.strictAntiOn_cos
  · constructor
    · positivity
    · rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (m : ℝ))]
      have hle : (2 * ((m - 1 - j.val : ℕ) : ℝ) + 1) ≤ 2 * (m : ℝ) := by
        have : 2 * (m - 1 - j.val) + 1 ≤ 2 * m := by omega
        exact_mod_cast this
      nlinarith [Real.pi_pos]
  · constructor
    · positivity
    · rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (m : ℝ))]
      have hle : (2 * ((m - 1 - i.val : ℕ) : ℝ) + 1) ≤ 2 * (m : ℝ) := by
        have : 2 * (m - 1 - i.val) + 1 ≤ 2 * m := by omega
        exact_mod_cast this
      nlinarith [Real.pi_pos]
  · apply div_lt_div_of_pos_right _ (by positivity : (0 : ℝ) < 2 * (m : ℝ))
    apply mul_lt_mul_of_pos_right _ Real.pi_pos
    have hlt : m - 1 - j.val < m - 1 - i.val := by omega
    have hcast : ((m - 1 - j.val : ℕ) : ℝ) < ((m - 1 - i.val : ℕ) : ℝ) := Nat.cast_lt.mpr hlt
    linarith

lemma chebRoot_mem_Ioo {a b : ℝ} (hab : a < b) {m : ℕ} (k : Fin m) :
    chebRoot a b m k ∈ Ioo a b := by
  have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le k.val) k.isLt
  have hba : 0 < (b - a) / 2 := half_pos (sub_pos.mpr hab)
  let φ : ℝ := (2 * ((m - 1 - k.val : ℕ) : ℝ) + 1) * Real.pi / (2 * (m : ℝ))
  have hφ_pos : 0 < φ := by unfold φ; positivity
  have hφ_lt : φ < Real.pi := by
    unfold φ
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (m : ℝ))]
    have hlt : 2 * (m - 1 - k.val) + 1 < 2 * m := by omega
    have hcast : (2 * ((m - 1 - k.val : ℕ) : ℝ) + 1) < 2 * (m : ℝ) := by exact_mod_cast hlt
    nlinarith [Real.pi_pos]
  have hcos_gt : -1 < Real.cos φ := by
    have := Real.strictAntiOn_cos ⟨hφ_pos.le, hφ_lt.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hφ_lt
    rwa [Real.cos_pi] at this
  have hcos_lt : Real.cos φ < 1 := by
    have := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hφ_pos.le, hφ_lt.le⟩ hφ_pos
    rwa [Real.cos_zero] at this
  exact ⟨by unfold chebRoot; nlinarith, by unfold chebRoot; nlinarith⟩

lemma chebMonic_eval_chebRoot {a b : ℝ} (hab : a < b) {m : ℕ} (k : Fin m) :
    (chebMonic a b m).eval (chebRoot a b m k) = 0 := by
  have hm : 1 ≤ m := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le k.val) k.isLt)
  unfold chebRoot
  rw [chebMonic_eval_cos hab hm]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have harg : (m : ℝ) * ((2 * ((m - 1 - k.val : ℕ) : ℝ) + 1) * Real.pi / (2 * (m : ℝ))) =
      ((m - 1 - k.val : ℕ) : ℝ) * Real.pi + Real.pi / 2 := by
    field_simp [hm_ne]
  rw [harg, Real.cos_add_pi_div_two, Real.sin_nat_mul_pi, neg_zero, mul_zero]

lemma chebMonic_eq_prod_roots {a b : ℝ} (hab : a < b) (m : ℕ) :
    chebMonic a b m = ∏ k : Fin m, (Polynomial.X - Polynomial.C (chebRoot a b m k)) := by
  let P := chebMonic a b m
  let Q := ∏ k : Fin m, (Polynomial.X - Polynomial.C (chebRoot a b m k))
  have hQ_monic : Q.Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
  have hP_monic : P.Monic := chebMonic_monic hab m
  have hQ_deg : Q.natDegree = m := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)]
    simp
  have hP_deg : P.natDegree = m := chebMonic_natDegree hab m
  have hdvd : Q ∣ P := by
    refine Finset.prod_dvd_of_coprime ?_ fun k _ => Polynomial.dvd_iff_isRoot.mpr (chebMonic_eval_chebRoot hab k)
    intro i _ j _ hij
    exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ((chebRoot_strictMono hab m).injective.ne hij)))
  rcases hdvd with ⟨R, hR⟩
  have hR_monic : R.Monic := by
    have h := congrArg Polynomial.leadingCoeff hR
    rw [Polynomial.leadingCoeff_mul, hP_monic.leadingCoeff, hQ_monic.leadingCoeff, one_mul] at h
    exact h.symm
  have hR_deg : R.natDegree = 0 := by
    have h := congrArg Polynomial.natDegree hR
    rw [Polynomial.natDegree_mul hQ_monic.ne_zero hR_monic.ne_zero, hP_deg, hQ_deg] at h
    omega
  have hR_one : R = 1 := Polynomial.eq_one_of_monic_natDegree_zero hR_monic hR_deg
  change P = Q
  rw [hR, hR_one, mul_one]

lemma chebPruned_props {a b : ℝ} (hab : a < b) {r : ℕ} (hr : 2 ≤ r) :
    (chebPruned a b r).Monic ∧
    (chebPruned a b r).natDegree = r ∧
    StrictMono (chebExt a b r) ∧
    (∀ j : Fin (r + 1), chebExt a b r j ∈ Ioo a b) ∧
    (∀ j : Fin r, chebExt a b r j.castSucc < chebRoot a b (r + 2) ⟨j.val + 1, by omega⟩ ∧
      chebRoot a b (r + 2) ⟨j.val + 1, by omega⟩ < chebExt a b r j.succ) ∧
    (∀ j : Fin (r + 1),
      (1 / 8 : ℝ) * ((b - a) / 4) ^ r ≤
        (-1 : ℝ) ^ (r - j.val) * (chebPruned a b r).eval (chebExt a b r j)) ∧
    (∀ x ∈ Icc a b, |(chebPruned a b r).eval x| ≤ ((r + 2 : ℕ) : ℝ) ^ 2 * ((b - a) / 4) ^ r) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hκ_pos : 0 < (b - a) / 4 := by positivity
  let u0 : ℝ := chebRoot a b (r + 2) ⟨0, by omega⟩
  let uL : ℝ := chebRoot a b (r + 2) ⟨r + 1, by omega⟩
  have hfactor : chebMonic a b (r + 2) =
      (Polynomial.X - Polynomial.C u0) * (Polynomial.X - Polynomial.C uL) * chebPruned a b r := by
    rw [chebMonic_eq_prod_roots hab (r + 2)]
    rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc]
    have h0 : (0 : Fin (r + 2)) = ⟨0, by omega⟩ := rfl
    have hL : (Fin.last r).succ = ⟨r + 1, by omega⟩ := Fin.ext (by simp)
    have hmid : ∀ i : Fin r, i.castSucc.succ = ⟨i.val + 1, by omega⟩ := fun i => Fin.ext (by simp)
    simp only [chebPruned, u0, uL, h0, hL, hmid]
    ring
  have hmon : (chebPruned a b r).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
  have hdeg : (chebPruned a b r).natDegree = r := by
    unfold chebPruned
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)]
    simp
  have hext_strict : StrictMono (chebExt a b r) := by
    intro i j hij
    unfold chebExt
    apply add_lt_add_of_le_of_lt le_rfl
    apply mul_lt_mul_of_pos_left _ (half_pos hba)
    apply Real.strictAntiOn_cos
    · refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < ((r + 2 : ℕ) : ℝ))]
      have : r + 1 - j.val ≤ r + 2 := by omega
      have hcast : ((r + 1 - j.val : ℕ) : ℝ) ≤ ((r + 2 : ℕ) : ℝ) := Nat.cast_le.mpr this
      nlinarith [Real.pi_pos]
    · refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < ((r + 2 : ℕ) : ℝ))]
      have : r + 1 - i.val ≤ r + 2 := by omega
      have hcast : ((r + 1 - i.val : ℕ) : ℝ) ≤ ((r + 2 : ℕ) : ℝ) := Nat.cast_le.mpr this
      nlinarith [Real.pi_pos]
    · apply div_lt_div_of_pos_right _ (by positivity : (0 : ℝ) < ((r + 2 : ℕ) : ℝ))
      apply mul_lt_mul_of_pos_right _ Real.pi_pos
      exact Nat.cast_lt.mpr (by omega)
  have hext_mem : ∀ j : Fin (r + 1), chebExt a b r j ∈ Ioo a b := by
    intro j
    let φ : ℝ := ((r + 1 - j.val : ℕ) : ℝ) * Real.pi / ((r + 2 : ℕ) : ℝ)
    have hφ_pos : 0 < φ := by
      unfold φ
      have : 0 < r + 1 - j.val := by omega
      have : (0 : ℝ) < ((r + 1 - j.val : ℕ) : ℝ) := Nat.cast_pos.mpr this
      positivity
    have hφ_lt : φ < Real.pi := by
      unfold φ
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < ((r + 2 : ℕ) : ℝ))]
      have : ((r + 1 - j.val : ℕ) : ℝ) < ((r + 2 : ℕ) : ℝ) := Nat.cast_lt.mpr (by omega)
      nlinarith [Real.pi_pos]
    have hcos_gt : -1 < Real.cos φ := by
      have := Real.strictAntiOn_cos ⟨hφ_pos.le, hφ_lt.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hφ_lt
      rwa [Real.cos_pi] at this
    have hcos_lt : Real.cos φ < 1 := by
      have := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hφ_pos.le, hφ_lt.le⟩ hφ_pos
      rwa [Real.cos_zero] at this
    exact ⟨by unfold chebExt; nlinarith, by unfold chebExt; nlinarith⟩
  have hinter : ∀ j : Fin r,
      chebExt a b r j.castSucc < chebRoot a b (r + 2) ⟨j.val + 1, by omega⟩ ∧
      chebRoot a b (r + 2) ⟨j.val + 1, by omega⟩ < chebExt a b r j.succ := by
    intro j
    unfold chebExt chebRoot
    constructor <;> (
      apply add_lt_add_of_le_of_lt le_rfl
      apply mul_lt_mul_of_pos_left _ (half_pos hba)
      apply Real.strictAntiOn_cos
      · refine ⟨by positivity, ?_⟩
        rw [div_le_iff₀ (by positivity)]
        simp only [Fin.val_succ]
        have : 2 * (r + 2 - 1 - (j.val + 1)) + 1 ≤ 2 * (r + 2) ∧ r + 1 - (j.val + 1) ≤ r + 2 := by omega
        have h1 : (2 * ((r + 2 - 1 - (j.val + 1) : ℕ) : ℝ) + 1) ≤ 2 * ((r + 2 : ℕ) : ℝ) := by exact_mod_cast this.1
        have h2 : ((r + 1 - (j.val + 1) : ℕ) : ℝ) ≤ ((r + 2 : ℕ) : ℝ) := by exact_mod_cast this.2
        nlinarith [Real.pi_pos]
      · refine ⟨by positivity, ?_⟩
        rw [div_le_iff₀ (by positivity)]
        simp only [Fin.val_castSucc]
        have : 2 * (r + 2 - 1 - (j.val + 1)) + 1 ≤ 2 * (r + 2) ∧ r + 1 - j.val ≤ r + 2 := by omega
        have h1 : (2 * ((r + 2 - 1 - (j.val + 1) : ℕ) : ℝ) + 1) ≤ 2 * ((r + 2 : ℕ) : ℝ) := by exact_mod_cast this.1
        have h2 : ((r + 1 - j.val : ℕ) : ℝ) ≤ ((r + 2 : ℕ) : ℝ) := by exact_mod_cast this.2
        nlinarith [Real.pi_pos]
      · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        have hnat1 : (2 * (r + 2 - 1 - (j.val + 1)) + 1) < 2 * (r + 1 - j.val) := by omega
        have hnat2 : 2 * (r + 1 - (j.val + 1)) < 2 * (r + 2 - 1 - (j.val + 1)) + 1 := by omega
        have h1 : (2 * ((r + 2 - 1 - (j.val + 1) : ℕ) : ℝ) + 1) < 2 * ((r + 1 - j.val : ℕ) : ℝ) := by exact_mod_cast hnat1
        have h2 : 2 * ((r + 1 - (j.val + 1) : ℕ) : ℝ) < 2 * ((r + 2 - 1 - (j.val + 1) : ℕ) : ℝ) + 1 := by exact_mod_cast hnat2
        simp only [Fin.val_castSucc, Fin.val_succ]
        have hpr : 0 < Real.pi * ((r + 2 : ℕ) : ℝ) := by positivity
        nlinarith [hpr])
  have hsign_lb : ∀ j : Fin (r + 1),
      (1 / 8 : ℝ) * ((b - a) / 4) ^ r ≤
        (-1 : ℝ) ^ (r - j.val) * (chebPruned a b r).eval (chebExt a b r j) := by
    intro j
    have hmon_val : |(chebMonic a b (r + 2)).eval (chebExt a b r j)| = 2 * ((b - a) / 4) ^ (r + 2) := by
      unfold chebExt
      rw [chebMonic_eval_cos hab (by omega)]
      have hne : ((r + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      have harg : ((r + 2 : ℕ) : ℝ) * (((r + 1 - j.val : ℕ) : ℝ) * Real.pi / ((r + 2 : ℕ) : ℝ)) =
          ((r + 1 - j.val : ℕ) : ℝ) * Real.pi := by field_simp [hne]
      rw [harg, Real.cos_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
        abs_of_pos (by positivity)]
    have hev_fac : (chebMonic a b (r + 2)).eval (chebExt a b r j) =
        (chebExt a b r j - u0) * (chebExt a b r j - uL) * (chebPruned a b r).eval (chebExt a b r j) := by
      rw [hfactor]; simp [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    have hu0_mem : u0 ∈ Ioo a b := chebRoot_mem_Ioo hab _
    have huL_mem : uL ∈ Ioo a b := chebRoot_mem_Ioo hab _
    have hy_mem : chebExt a b r j ∈ Ioo a b := hext_mem j
    have hd1 : |chebExt a b r j - u0| ≤ b - a := abs_le.mpr ⟨by linarith [hy_mem.1, hu0_mem.2], by linarith [hy_mem.2, hu0_mem.1]⟩
    have hd2 : |chebExt a b r j - uL| ≤ b - a := abs_le.mpr ⟨by linarith [hy_mem.1, huL_mem.2], by linarith [hy_mem.2, huL_mem.1]⟩
    have habs_ge : (1 / 8 : ℝ) * ((b - a) / 4) ^ r ≤ |(chebPruned a b r).eval (chebExt a b r j)| := by
      have hprod := congrArg abs hev_fac
      rw [hmon_val, abs_mul, abs_mul] at hprod
      have hle : 2 * ((b - a) / 4) ^ (r + 2) ≤ (b - a) * (b - a) * |(chebPruned a b r).eval (chebExt a b r j)| := by
        rw [hprod]
        exact mul_le_mul_of_nonneg_right (mul_le_mul hd1 hd2 (abs_nonneg _) hba.le) (abs_nonneg _)
      have hpow : 2 * ((b - a) / 4) ^ (r + 2) = (b - a) * (b - a) * ((1 / 8 : ℝ) * ((b - a) / 4) ^ r) := by
        rw [pow_add, pow_two]; ring
      rw [hpow] at hle
      exact le_of_mul_le_mul_left hle (mul_pos hba hba)
    have hsign_eq : (-1 : ℝ) ^ (r - j.val) * (chebPruned a b r).eval (chebExt a b r j) =
        |(chebPruned a b r).eval (chebExt a b r j)| := by
      have hsplit : (chebPruned a b r).eval (chebExt a b r j) =
          ∏ k : Fin r, (chebExt a b r j - chebRoot a b (r + 2) ⟨k.val + 1, by omega⟩) := by
        simp [chebPruned, Polynomial.eval_prod]
      have hfac_sign : ∀ k : Fin r,
          (chebExt a b r j - chebRoot a b (r + 2) ⟨k.val + 1, by omega⟩) =
            (if j.val ≤ k.val then (-1 : ℝ) else 1) * |chebExt a b r j - chebRoot a b (r + 2) ⟨k.val + 1, by omega⟩| := by
        intro k
        by_cases hjk : j.val ≤ k.val
        · simp only [hjk, ite_true]
          have hlt : chebExt a b r j < chebRoot a b (r + 2) ⟨k.val + 1, by omega⟩ := by
            have h1 : chebExt a b r j ≤ chebExt a b r k.castSucc :=
              hext_strict.monotone (Fin.mk_le_mk.mpr hjk)
            exact h1.trans_lt (hinter k).1
          rw [abs_of_neg (sub_neg.mpr hlt)]; ring
        · simp only [hjk, ite_false]
          have hlt : chebRoot a b (r + 2) ⟨k.val + 1, by omega⟩ < chebExt a b r j := by
            have h1 : chebExt a b r k.succ ≤ chebExt a b r j :=
              hext_strict.monotone (Fin.mk_le_mk.mpr (by omega))
            exact (hinter k).2.trans_le h1
          rw [abs_of_pos (sub_pos.mpr hlt), one_mul]
      rw [hsplit]
      conv_lhs =>
        arg 2
        rw [Finset.prod_congr rfl fun k _ => hfac_sign k]
      rw [Finset.prod_mul_distrib, ← Finset.abs_prod]
      have hneg_cnt : (∏ k : Fin r, if j.val ≤ k.val then (-1 : ℝ) else 1) = (-1 : ℝ) ^ (r - j.val) := by
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
        congr 1
        have hcard : (Finset.univ.filter fun k : Fin r => j.val ≤ k.val).card = r - j.val := by
          have hbij : Finset.card (Finset.univ.filter fun k : Fin r => j.val ≤ k.val) =
              Finset.card (Finset.Ico j.val r) := by
            refine Finset.card_bij (fun k _ => k.val) ?_ ?_ ?_
            · intro k hk; exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hk).2, k.isLt⟩
            · intro k1 _ k2 _ h; exact Fin.ext h
            · intro t ht; exact ⟨⟨t, (Finset.mem_Ico.mp ht).2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp ht).1⟩, rfl⟩
          rw [hbij, Nat.card_Ico]
        exact hcard
      rw [hneg_cnt, ← mul_assoc]
      have hsq : (-1 : ℝ) ^ (r - j.val) * (-1 : ℝ) ^ (r - j.val) = 1 := by
        rw [← mul_pow]; norm_num
      rw [hsq, one_mul]
    linarith
  have hsup : ∀ x ∈ Icc a b, |(chebPruned a b r).eval x| ≤ ((r + 2 : ℕ) : ℝ) ^ 2 * ((b - a) / 4) ^ r := by
    intro x hx
    have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos (Real.pi / (2 * ((r + 2 : ℕ) : ℝ))) := by
      rw [← Real.cos_pi_div_three]
      apply Real.strictAntiOn_cos.antitoneOn
      · exact ⟨by positivity, by
          rw [div_le_iff₀ (by positivity)]; have : (3 : ℝ) ≤ 2 * ((r + 2 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ 2 * (r + 2) by omega)
          nlinarith [Real.pi_pos]⟩
      · exact ⟨by positivity, by linarith [Real.pi_pos]⟩
      · apply div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num)
        exact_mod_cast (show 3 ≤ 2 * (r + 2) by omega)
    have huL_ge : (a + b) / 2 + (b - a) / 4 ≤ uL := by
      have harg : (2 * (((r + 2) - 1 - (r + 1) : ℕ) : ℝ) + 1) * Real.pi / (2 * ((r + 2 : ℕ) : ℝ)) =
          Real.pi / (2 * ((r + 2 : ℕ) : ℝ)) := by simp
      simp only [uL, chebRoot, harg]
      nlinarith [hcos_ge, hba]
    have hu0_le : u0 ≤ (a + b) / 2 - (b - a) / 4 := by
      have harg : (2 * (((r + 2) - 1 - 0 : ℕ) : ℝ) + 1) * Real.pi / (2 * ((r + 2 : ℕ) : ℝ)) =
          Real.pi - Real.pi / (2 * ((r + 2 : ℕ) : ℝ)) := by
        have hcast : ((r + 2 - 1 - 0 : ℕ) : ℝ) = ((r + 1 : ℕ) : ℝ) := by congr 1
        rw [hcast]
        have hne : ((r + 2 : ℕ) : ℝ) ≠ 0 := by positivity
        push_cast; field_simp [hne]; ring
      simp only [u0, chebRoot, harg, Real.cos_pi_sub]
      nlinarith [hcos_ge, hba]
    have hmvt : ∀ u ∈ Icc a b, (chebMonic a b (r + 2)).eval u = 0 →
        |(chebMonic a b (r + 2)).eval x| ≤ ((r + 2 : ℕ) : ℝ) ^ 2 * ((b - a) / 4) ^ (r + 1) * |x - u| := by
      intro u hu hroot
      have hdiff := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun t : ℝ => (chebMonic a b (r + 2)).eval t)
        (f' := fun t : ℝ => (chebMonic a b (r + 2)).derivative.eval t)
        (s := Icc a b) (C := ((r + 2 : ℕ) : ℝ) ^ 2 * ((b - a) / 4) ^ (r + 1))
        (fun t _ => ((chebMonic a b (r + 2)).hasDerivAt t).hasDerivWithinAt)
        (fun t ht => by
          rw [Real.norm_eq_abs]
          simpa using chebMonic_deriv_abs_le hab (by omega : 1 ≤ r + 2) ht)
        (convex_Icc a b) hu hx
      rw [hroot, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hdiff
      exact hdiff
    have hev_fac : |(chebMonic a b (r + 2)).eval x| =
        |x - u0| * |x - uL| * |(chebPruned a b r).eval x| := by
      rw [hfactor]; simp [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, abs_mul]
    by_cases hmid : x ≤ (a + b) / 2
    · have hxL : (b - a) / 4 ≤ |x - uL| := by
        rw [abs_of_neg (by linarith)]; linarith
      by_cases hxu0 : x = u0
      ·
        have hderiv_u0 : (chebMonic a b (r + 2)).derivative.eval u0 =
            (u0 - uL) * (chebPruned a b r).eval u0 := by
          rw [hfactor]
          simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
            Polynomial.derivative_C, sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
            Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero]
        have hdu := chebMonic_deriv_abs_le hab (by omega : 1 ≤ r + 2)
          (Ioo_subset_Icc_self (chebRoot_mem_Ioo hab (⟨0, by omega⟩ : Fin (r + 2))))
        rw [hderiv_u0, abs_mul] at hdu
        have hmul : (b - a) / 4 * |(chebPruned a b r).eval u0| ≤ ((r + 2 : ℕ) : ℝ) ^ 2 * ((b - a) / 4) ^ (r + 1) := by
          have : (b - a) / 4 ≤ |u0 - uL| := by rw [abs_of_neg (by linarith)]; linarith
          exact (mul_le_mul_of_nonneg_right this (abs_nonneg _)).trans (by simpa using hdu)
        rw [hxu0]
        rw [pow_succ' ((b - a) / 4) r, mul_left_comm] at hmul
        exact le_of_mul_le_mul_left hmul hκ_pos
      · have hpos0 : 0 < |x - u0| := abs_pos.mpr (sub_ne_zero.mpr hxu0)
        have hm := hmvt u0 (Ioo_subset_Icc_self (chebRoot_mem_Ioo hab (⟨0, by omega⟩ : Fin (r + 2)))) (chebMonic_eval_chebRoot hab _)
        rw [hev_fac] at hm
        have h1 : |x - uL| * |(chebPruned a b r).eval x| ≤ ((r + 2 : ℕ) : ℝ) ^ 2 * ((b - a) / 4) ^ (r + 1) := by
          have : |x - u0| * (|x - uL| * |(chebPruned a b r).eval x|) ≤
              |x - u0| * (((r + 2 : ℕ) : ℝ) ^ 2 * ((b - a) / 4) ^ (r + 1)) := by linarith
          exact le_of_mul_le_mul_left this hpos0
        have h2 : (b - a) / 4 * |(chebPruned a b r).eval x| ≤ ((r + 2 : ℕ) : ℝ) ^ 2 * ((b - a) / 4) ^ (r + 1) :=
          (mul_le_mul_of_nonneg_right hxL (abs_nonneg _)).trans h1
        rw [pow_succ' ((b - a) / 4) r, mul_left_comm] at h2
        exact le_of_mul_le_mul_left h2 hκ_pos
    · push Not at hmid
      have hx0 : (b - a) / 4 ≤ |x - u0| := by
        rw [abs_of_pos (by linarith)]; linarith
      by_cases hxuL : x = uL
      · have hderiv_uL : (chebMonic a b (r + 2)).derivative.eval uL =
            (uL - u0) * (chebPruned a b r).eval uL := by
          rw [hfactor]
          simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
            Polynomial.derivative_C, sub_zero, one_mul, mul_one, Polynomial.eval_add, Polynomial.eval_mul,
            Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, mul_zero, add_zero, zero_add]
        have hdu := chebMonic_deriv_abs_le hab (by omega : 1 ≤ r + 2)
          (Ioo_subset_Icc_self (chebRoot_mem_Ioo hab (⟨r + 1, by omega⟩ : Fin (r + 2))))
        rw [hderiv_uL, abs_mul] at hdu
        have hmul : (b - a) / 4 * |(chebPruned a b r).eval uL| ≤ ((r + 2 : ℕ) : ℝ) ^ 2 * ((b - a) / 4) ^ (r + 1) := by
          have : (b - a) / 4 ≤ |uL - u0| := by rw [abs_of_pos (by linarith)]; linarith
          exact (mul_le_mul_of_nonneg_right this (abs_nonneg _)).trans (by simpa using hdu)
        rw [hxuL]
        rw [pow_succ' ((b - a) / 4) r, mul_left_comm] at hmul
        exact le_of_mul_le_mul_left hmul hκ_pos
      · have hposL : 0 < |x - uL| := abs_pos.mpr (sub_ne_zero.mpr hxuL)
        have hm := hmvt uL (Ioo_subset_Icc_self (chebRoot_mem_Ioo hab (⟨r + 1, by omega⟩ : Fin (r + 2)))) (chebMonic_eval_chebRoot hab _)
        rw [hev_fac] at hm
        have h1 : |x - u0| * |(chebPruned a b r).eval x| ≤ ((r + 2 : ℕ) : ℝ) ^ 2 * ((b - a) / 4) ^ (r + 1) := by
          have : |x - uL| * (|x - u0| * |(chebPruned a b r).eval x|) ≤
              |x - uL| * (((r + 2 : ℕ) : ℝ) ^ 2 * ((b - a) / 4) ^ (r + 1)) := by linarith
          exact le_of_mul_le_mul_left this hposL
        have h2 : (b - a) / 4 * |(chebPruned a b r).eval x| ≤ ((r + 2 : ℕ) : ℝ) ^ 2 * ((b - a) / 4) ^ (r + 1) :=
          (mul_le_mul_of_nonneg_right hx0 (abs_nonneg _)).trans h1
        rw [pow_succ' ((b - a) / 4) r, mul_left_comm] at h2
        exact le_of_mul_le_mul_left h2 hκ_pos
  exact ⟨hmon, hdeg, hext_strict, hext_mem, hinter, hsign_lb, hsup⟩


private lemma coeff_pow_add_mul_step {T G P : ℝ[X]} {r m n D : ℕ}
    (hT_mon : T.Monic) (hT_deg : T.natDegree = r)
    (hG_mon : G.Monic) (hG_deg : G.natDegree = m)
    (hP_mon : P.Monic) (hP_deg : P.natDegree = n)
    (hmr : m < r) (hD : 1 ≤ D) (lam : ℝ) :
    let d : ℕ := (D - 1) * r + m + n
    (T + Polynomial.C lam * G).Monic ∧
    (T + Polynomial.C lam * G).natDegree = r ∧
    (∀ k, d < k → (((T + Polynomial.C lam * G) ^ D * P).coeff k = (T ^ D * P).coeff k)) ∧
    (((T + Polynomial.C lam * G) ^ D * P).coeff d = (T ^ D * P).coeff d + (D : ℝ) * lam) := by
  intro d
  have hCG_lt : (Polynomial.C lam * G).natDegree < T.natDegree := by
    calc (Polynomial.C lam * G).natDegree ≤ G.natDegree := Polynomial.natDegree_C_mul_le _ _
      _ = m := hG_deg
      _ < r := hmr
      _ = T.natDegree := hT_deg.symm
  have hnew_deg : (T + Polynomial.C lam * G).natDegree = r := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hCG_lt, hT_deg]
  have hnew_mon : (T + Polynomial.C lam * G).Monic := by
    rw [Polynomial.Monic, add_comm, Polynomial.leadingCoeff_add_of_degree_lt
      (Polynomial.degree_lt_degree hCG_lt)]
    exact hT_mon
  have hexp : (T + Polynomial.C lam * G) ^ D * P =
      T ^ D * P +
      Polynomial.C ((D : ℝ) * lam) * (T ^ (D - 1) * G * P) +
      ∑ j ∈ Finset.Icc 2 D, Polynomial.C ((D.choose j : ℝ) * lam ^ j) * (T ^ (D - j) * G ^ j * P) := by
    rw [add_comm T (Polynomial.C lam * G), add_pow, Finset.sum_mul]
    have hsplit : Finset.range (D + 1) = insert 0 (insert 1 (Finset.Icc 2 D)) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp), ← add_assoc]
    have h0 : (Polynomial.C lam * G) ^ 0 * T ^ (D - 0) * ↑(D.choose 0) * P = T ^ D * P := by simp
    have h1 : (Polynomial.C lam * G) ^ 1 * T ^ (D - 1) * ↑(D.choose 1) * P =
        Polynomial.C ((D : ℝ) * lam) * (T ^ (D - 1) * G * P) := by
      rw [pow_one, Nat.choose_one_right, map_mul, Polynomial.C_eq_natCast]; ring
    rw [h0, h1]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow, ← Polynomial.C_pow, map_mul, Polynomial.C_eq_natCast]; ring
  have hmid_mon : (T ^ (D - 1) * G * P).Monic := (hT_mon.pow (D - 1)).mul hG_mon |>.mul hP_mon
  have hmid_deg : (T ^ (D - 1) * G * P).natDegree = d := by
    rw [Polynomial.natDegree_mul ((hT_mon.pow (D - 1)).mul hG_mon).ne_zero hP_mon.ne_zero,
      Polynomial.natDegree_mul (hT_mon.pow (D - 1)).ne_zero hG_mon.ne_zero,
      hT_mon.natDegree_pow, hT_deg, hG_deg, hP_deg]
  have htail_deg : ∀ j ∈ Finset.Icc 2 D,
      (Polynomial.C ((D.choose j : ℝ) * lam ^ j) * (T ^ (D - j) * G ^ j * P)).natDegree < d := by
    intro j hj
    have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjD : j ≤ D := (Finset.mem_Icc.mp hj).2
    have hle : (T ^ (D - j) * G ^ j * P).natDegree ≤ (D - j) * r + j * m + n := by
      calc (T ^ (D - j) * G ^ j * P).natDegree
          ≤ (T ^ (D - j) * G ^ j).natDegree + P.natDegree := Polynomial.natDegree_mul_le
        _ ≤ (T ^ (D - j)).natDegree + (G ^ j).natDegree + P.natDegree :=
            Nat.add_le_add_right Polynomial.natDegree_mul_le _
        _ = (D - j) * r + j * m + n := by
            rw [hT_mon.natDegree_pow, hG_mon.natDegree_pow, hT_deg, hG_deg, hP_deg]
    have hlt : (D - j) * r + j * m + n < (D - 1) * r + m + n := by
      have : (D - 1) * r = (D - j) * r + (j - 1) * r := by
        rw [← Nat.add_mul]; congr 1; omega
      have hjm : j * m = (j - 1) * m + m := by
        have : j = (j - 1) + 1 := by omega
        conv_lhs => rw [this, Nat.add_mul, one_mul]
      have hstrict : (j - 1) * m < (j - 1) * r := Nat.mul_lt_mul_of_pos_left hmr (by omega)
      omega
    exact (Polynomial.natDegree_C_mul_le _ _).trans_lt (hle.trans_lt hlt)
  refine ⟨hnew_mon, hnew_deg, ?_, ?_⟩
  · intro k hk
    rw [hexp, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.finsetSum_coeff]
    have hmid0 : (Polynomial.C ((D : ℝ) * lam) * (T ^ (D - 1) * G * P)).coeff k = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt
        ((Polynomial.natDegree_C_mul_le _ _).trans_lt (hmid_deg.symm ▸ hk))
    have htail0 : ∑ j ∈ Finset.Icc 2 D,
        (Polynomial.C ((D.choose j : ℝ) * lam ^ j) * (T ^ (D - j) * G ^ j * P)).coeff k = 0 :=
      Finset.sum_eq_zero fun j hj =>
        Polynomial.coeff_eq_zero_of_natDegree_lt ((htail_deg j hj).trans hk)
    rw [hmid0, htail0, add_zero, add_zero]
  · rw [hexp, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.finsetSum_coeff,
      Polynomial.coeff_C_mul]
    have hmid_lc : (T ^ (D - 1) * G * P).coeff d = 1 := by
      rw [← hmid_deg]; exact hmid_mon.leadingCoeff
    have htail0 : ∑ j ∈ Finset.Icc 2 D,
        (Polynomial.C ((D.choose j : ℝ) * lam ^ j) * (T ^ (D - j) * G ^ j * P)).coeff d = 0 :=
      Finset.sum_eq_zero fun j hj => Polynomial.coeff_eq_zero_of_natDegree_lt (htail_deg j hj)
    rw [hmid_lc, mul_one, htail0, add_zero]

lemma exists_even_high_coeffs_pow {a b : ℝ} (hcap : 4 < b - a) {r n D : ℕ}
    (hr : 2 ≤ r) (hD_pos : 1 ≤ D) (hD_ge : 64 / ((b - a) / 4 - 1) ≤ (D : ℝ))
    (P : ℝ[X]) (hP_mon : P.Monic) (hP_deg : P.natDegree = n) :
    ∃ T : ℝ[X],
      T.Monic ∧
      T.natDegree = r ∧
      (∀ k, (D - 1) * r + n ≤ k → k < D * r + n → ∃ z : ℤ, (T ^ D * P).coeff k = 2 * (z : ℝ)) ∧
      (∀ j : Fin (r + 1),
        (1 / 16 : ℝ) * ((b - a) / 4) ^ r ≤ (-1 : ℝ) ^ (r - j.val) * T.eval (chebExt a b r j)) ∧
      (∀ x ∈ Icc a b, |T.eval x| ≤ (((r + 2 : ℕ) : ℝ) ^ 2 + 1) * ((b - a) / 4) ^ r) := by
  have hab : a < b := by linarith
  let κ : ℝ := (b - a) / 4
  have hκ_gt1 : 1 < κ := by unfold κ; linarith
  have hκ_pos : 0 < κ := by linarith
  have hD_real : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD_pos
  obtain ⟨hcp_mon, hcp_deg, _, _, _, hcp_sign, hcp_sup⟩ := chebPruned_props hab hr
  have hstep_ind : ∀ s : ℕ, s ≤ r →
      ∃ lam : ℕ → ℝ,
        (∀ m, m < r - s → lam m = 0) ∧
        (∀ m, 0 ≤ lam m ∧ lam m ≤ 2 / (D : ℝ)) ∧
        let T := chebPruned a b r + ∑ m ∈ Finset.Ico (r - s) r, Polynomial.C (lam m) * chebMonic a b m
        T.Monic ∧ T.natDegree = r ∧
        (∀ k, D * r + n - s ≤ k → k < D * r + n → ∃ z : ℤ, (T ^ D * P).coeff k = 2 * (z : ℝ)) := by
    intro s
    induction s with
    | zero =>
      intro _
      refine ⟨fun _ => 0, fun _ _ => rfl, fun _ => ⟨le_rfl, by positivity⟩, ?_⟩
      simp only [Nat.sub_zero, Finset.Ico_self, Finset.sum_empty, add_zero]
      exact ⟨hcp_mon, hcp_deg, fun k hk1 hk2 => by omega⟩
    | succ s ih =>
      intro hs
      obtain ⟨lam, hlam_zero, hlam_bd, hT_mon, hT_deg, hT_even⟩ := ih (by omega)
      let Tcur : ℝ[X] := chebPruned a b r + ∑ m ∈ Finset.Ico (r - s) r, Polynomial.C (lam m) * chebMonic a b m
      let m0 : ℕ := r - (s + 1)
      have hm0_lt : m0 < r := by omega
      have hd_eq : (D - 1) * r + m0 + n = D * r + n - (s + 1) := by
        have : D * r = (D - 1) * r + r := by
          have h1 : D = (D - 1) + 1 := by omega
          conv_lhs => rw [h1, Nat.add_mul, one_mul]
        omega
      let c0 : ℝ := (Tcur ^ D * P).coeff ((D - 1) * r + m0 + n)
      let z0 : ℤ := ⌈c0 / 2⌉
      let lam0 : ℝ := (2 * (z0 : ℝ) - c0) / (D : ℝ)
      have hlam0_nn : 0 ≤ lam0 := by
        unfold lam0
        have h1 : c0 / 2 ≤ (z0 : ℝ) := Int.le_ceil (c0 / 2)
        exact div_nonneg (by linarith) hD_real.le
      have hlam0_le : lam0 ≤ 2 / (D : ℝ) := by
        unfold lam0
        have h1 : (z0 : ℝ) < c0 / 2 + 1 := Int.ceil_lt_add_one (c0 / 2)
        exact div_le_div_of_nonneg_right (by linarith) hD_real.le
      let lam' : ℕ → ℝ := fun m => if m = m0 then lam0 else lam m
      have hsum_eq : chebPruned a b r + ∑ m ∈ Finset.Ico (r - (s + 1)) r, Polynomial.C (lam' m) * chebMonic a b m =
          Tcur + Polynomial.C lam0 * chebMonic a b m0 := by
        have hIco : Finset.Ico (r - (s + 1)) r = insert m0 (Finset.Ico (r - s) r) := by
          ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; unfold m0; omega
        have hm0_not : m0 ∉ Finset.Ico (r - s) r := by
          simp only [Finset.mem_Ico]; unfold m0; omega
        rw [hIco, Finset.sum_insert hm0_not]
        have hcongr : ∑ m ∈ Finset.Ico (r - s) r, Polynomial.C (lam' m) * chebMonic a b m =
            ∑ m ∈ Finset.Ico (r - s) r, Polynomial.C (lam m) * chebMonic a b m := by
          refine Finset.sum_congr rfl fun m hm => ?_
          have hne : m ≠ m0 := by
            simp only [Finset.mem_Ico] at hm; unfold m0; omega
          simp only [lam', hne, ite_false]
        simp only [lam', ite_true, hcongr, Tcur]
        ring
      have hstep := coeff_pow_add_mul_step hT_mon hT_deg (chebMonic_monic hab m0) (chebMonic_natDegree hab m0)
        hP_mon hP_deg hm0_lt hD_pos lam0
      refine ⟨lam', ?_, ?_, ?_⟩
      · intro m hm
        have hne : m ≠ m0 := by unfold m0; omega
        simp only [lam', hne, ite_false]
        exact hlam_zero m (by omega)
      · intro m
        by_cases h : m = m0
        · simp only [lam', h, ite_true]; exact ⟨hlam0_nn, hlam0_le⟩
        · simp only [lam', h, ite_false]; exact hlam_bd m
      · rw [hsum_eq]
        refine ⟨hstep.1, hstep.2.1, fun k hk1 hk2 => ?_⟩
        by_cases hkeq : k = (D - 1) * r + m0 + n
        · rw [hkeq, hstep.2.2.2]
          refine ⟨z0, ?_⟩
          dsimp only [lam0, c0, Tcur]
          field_simp [hD_real.ne']; ring
        · have hkgt : (D - 1) * r + m0 + n < k := by omega
          rw [hstep.2.2.1 k hkgt]
          exact hT_even k (by omega) hk2
  obtain ⟨lam, _, hlam_bd, hT_mon, hT_deg, hT_even⟩ := hstep_ind r le_rfl
  let T : ℝ[X] := chebPruned a b r + ∑ m ∈ Finset.Ico (r - r) r, Polynomial.C (lam m) * chebMonic a b m
  have hpert : ∀ x ∈ Icc a b,
      |(∑ m ∈ Finset.Ico (r - r) r, Polynomial.C (lam m) * chebMonic a b m).eval x| ≤ (1 / 16 : ℝ) * κ ^ r := by
    intro x hx
    rw [Nat.sub_self, Nat.Ico_zero_eq_range, Polynomial.eval_finsetSum]
    calc |∑ m ∈ Finset.range r, (Polynomial.C (lam m) * chebMonic a b m).eval x|
        ≤ ∑ m ∈ Finset.range r, |(Polynomial.C (lam m) * chebMonic a b m).eval x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Finset.range r, (4 / (D : ℝ)) * κ ^ m := by
          refine Finset.sum_le_sum fun m _ => ?_
          rw [Polynomial.eval_mul, Polynomial.eval_C, abs_mul, abs_of_nonneg (hlam_bd m).1]
          have h1 := chebMonic_abs_le hab m hx
          calc lam m * |(chebMonic a b m).eval x|
              ≤ (2 / (D : ℝ)) * (2 * κ ^ m) := mul_le_mul (hlam_bd m).2 h1 (abs_nonneg _) (by positivity)
            _ = (4 / (D : ℝ)) * κ ^ m := by ring
      _ = (4 / (D : ℝ)) * ∑ m ∈ Finset.range r, κ ^ m := (Finset.mul_sum _ _ _).symm
      _ = (4 / (D : ℝ)) * ((κ ^ r - 1) / (κ - 1)) := by
          rw [geom_sum_eq hκ_gt1.ne']
      _ ≤ (4 / (D : ℝ)) * (κ ^ r / (κ - 1)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact div_le_div_of_nonneg_right (by linarith) (by linarith)
      _ = (4 / ((D : ℝ) * (κ - 1))) * κ ^ r := by field_simp [hD_real.ne', (show κ - 1 ≠ 0 by linarith)]
      _ ≤ (1 / 16 : ℝ) * κ ^ r := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have hDmul : 64 ≤ (D : ℝ) * (κ - 1) := by
            have := (div_le_iff₀ (show 0 < κ - 1 by linarith)).mp hD_ge
            linarith
          linarith
  refine ⟨T, hT_mon, hT_deg, ?_, ?_, ?_⟩
  · intro k hk1 hk2
    have hlo : D * r + n - r ≤ k := by
      have : D * r = (D - 1) * r + r := by
        have h1 : D = (D - 1) + 1 := by omega
        conv_lhs => rw [h1, Nat.add_mul, one_mul]
      omega
    exact hT_even k hlo hk2
  · intro j
    have hy : chebExt a b r j ∈ Icc a b := Ioo_subset_Icc_self ((chebPruned_props hab hr).2.2.2.1 j)
    have hcp_j := hcp_sign j
    have hpt_j := hpert (chebExt a b r j) hy
    have hdiff : (-1 : ℝ) ^ (r - j.val) * T.eval (chebExt a b r j) =
        (-1 : ℝ) ^ (r - j.val) * (chebPruned a b r).eval (chebExt a b r j) +
        (-1 : ℝ) ^ (r - j.val) * (∑ m ∈ Finset.Ico (r - r) r, Polynomial.C (lam m) * chebMonic a b m).eval (chebExt a b r j) := by
      simp only [T, Polynomial.eval_add]; ring
    have hterm_ge : -(1 / 16 : ℝ) * κ ^ r ≤
        (-1 : ℝ) ^ (r - j.val) * (∑ m ∈ Finset.Ico (r - r) r, Polynomial.C (lam m) * chebMonic a b m).eval (chebExt a b r j) := by
      have habs : |(-1 : ℝ) ^ (r - j.val) * (∑ m ∈ Finset.Ico (r - r) r, Polynomial.C (lam m) * chebMonic a b m).eval (chebExt a b r j)| ≤
          (1 / 16 : ℝ) * κ ^ r := by
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; exact hpt_j
      linarith [(abs_le.mp habs).1]
    linarith
  · intro x hx
    simp only [T, Polynomial.eval_add]
    have h1 := hcp_sup x hx
    have h2 := hpert x hx
    have htri := abs_add_le ((chebPruned a b r).eval x)
      ((∑ m ∈ Finset.Ico (r - r) r, Polynomial.C (lam m) * chebMonic a b m).eval x)
    linarith [pow_nonneg hκ_pos.le r]

private lemma exists_even_coeffs_linear {a b : ℝ} (hab : a < b) {d n : ℕ}
    (Q0 P : ℝ[X]) (hQ0_mon : Q0.Monic) (hd_lt : d < Q0.natDegree)
    (hP_mon : P.Monic) (hP_deg : P.natDegree = n) :
    ∃ eps : ℕ → ℝ,
      (∀ j, 0 ≤ eps j ∧ eps j ≤ 2) ∧
      let Q1 := Q0 + ∑ j ∈ Finset.Icc 1 d, Polynomial.C (eps j) * chebMonic a b j
      Q1.Monic ∧ Q1.natDegree = Q0.natDegree ∧
      (∀ k, n + d < k → (Q1 * P).coeff k = (Q0 * P).coeff k) ∧
      (∀ k, n + 1 ≤ k → k ≤ n + d → ∃ z : ℤ, (Q1 * P).coeff k = 2 * (z : ℝ)) := by
  have hstep_ind : ∀ s : ℕ, s ≤ d →
      ∃ eps : ℕ → ℝ,
        (∀ j, 0 ≤ eps j ∧ eps j ≤ 2) ∧
        let Qcur := Q0 + ∑ j ∈ Finset.Icc (d + 1 - s) d, Polynomial.C (eps j) * chebMonic a b j
        Qcur.Monic ∧ Qcur.natDegree = Q0.natDegree ∧
        (∀ k, n + d < k → (Qcur * P).coeff k = (Q0 * P).coeff k) ∧
        (∀ k, n + d + 1 - s ≤ k → k ≤ n + d → ∃ z : ℤ, (Qcur * P).coeff k = 2 * (z : ℝ)) := by
    intro s
    induction s with
    | zero =>
      intro _
      refine ⟨fun _ => 0, fun _ => ⟨le_rfl, by norm_num⟩, ?_⟩
      have hemp : Finset.Icc (d + 1 - 0) d = ∅ := by
        ext j; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
      have hQ0 : Q0 + ∑ j ∈ Finset.Icc (d + 1 - 0) d, Polynomial.C ((fun _ : ℕ => (0 : ℝ)) j) * chebMonic a b j = Q0 := by
        rw [hemp, Finset.sum_empty, add_zero]
      show (Q0 + ∑ j ∈ Finset.Icc (d + 1 - 0) d, Polynomial.C ((fun _ : ℕ => (0 : ℝ)) j) * chebMonic a b j).Monic ∧ _
      rw [hQ0]
      exact ⟨hQ0_mon, rfl, fun _ _ => rfl, fun k hk1 hk2 => by omega⟩
    | succ s ih =>
      intro hs
      obtain ⟨eps, heps_bd, hQc_mon, hQc_deg, hQc_hi, hQc_even⟩ := ih (by omega)
      let Qcur : ℝ[X] := Q0 + ∑ j ∈ Finset.Icc (d + 1 - s) d, Polynomial.C (eps j) * chebMonic a b j
      let j0 : ℕ := d - s
      have hj0_pos : 1 ≤ j0 := by omega
      have hj0_lt : j0 < Q0.natDegree := by omega
      let c0 : ℝ := (Qcur * P).coeff (n + j0)
      let z0 : ℤ := ⌈c0 / 2⌉
      let eps0 : ℝ := 2 * (z0 : ℝ) - c0
      have heps0_nn : 0 ≤ eps0 := by
        unfold eps0; have := Int.le_ceil (c0 / 2); linarith
      have heps0_le : eps0 ≤ 2 := by
        unfold eps0; have := Int.ceil_lt_add_one (c0 / 2); linarith
      let eps' : ℕ → ℝ := fun j => if j = j0 then eps0 else eps j
      have hQeq : Q0 + ∑ j ∈ Finset.Icc (d + 1 - (s + 1)) d, Polynomial.C (eps' j) * chebMonic a b j =
          Qcur + Polynomial.C eps0 * chebMonic a b j0 := by
        have hIcc : Finset.Icc (d + 1 - (s + 1)) d = insert j0 (Finset.Icc (d + 1 - s) d) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; unfold j0; omega
        have hj0_not : j0 ∉ Finset.Icc (d + 1 - s) d := by
          simp only [Finset.mem_Icc]; unfold j0; omega
        rw [hIcc, Finset.sum_insert hj0_not]
        have hcongr : ∑ j ∈ Finset.Icc (d + 1 - s) d, Polynomial.C (eps' j) * chebMonic a b j =
            ∑ j ∈ Finset.Icc (d + 1 - s) d, Polynomial.C (eps j) * chebMonic a b j := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hne : j ≠ j0 := by simp only [Finset.mem_Icc] at hj; unfold j0; omega
          simp only [eps', hne, ite_false]
        simp only [eps', ite_true, hcongr, Qcur]; ring
      have hT_deg_lt : (Polynomial.C eps0 * chebMonic a b j0).natDegree < Qcur.natDegree := by
        calc (Polynomial.C eps0 * chebMonic a b j0).natDegree
            ≤ (chebMonic a b j0).natDegree := Polynomial.natDegree_C_mul_le _ _
          _ = j0 := chebMonic_natDegree hab j0
          _ < Qcur.natDegree := hQc_deg.symm ▸ hj0_lt
      have hmul_mon : (chebMonic a b j0 * P).Monic := (chebMonic_monic hab j0).mul hP_mon
      have hmul_deg : (chebMonic a b j0 * P).natDegree = n + j0 := by
        rw [Polynomial.natDegree_mul (chebMonic_monic hab j0).ne_zero hP_mon.ne_zero,
          chebMonic_natDegree hab j0, hP_deg]; omega
      refine ⟨eps', fun j => ?_, ?_⟩
      · by_cases h : j = j0
        · simp only [eps', h, ite_true]; exact ⟨heps0_nn, heps0_le⟩
        · simp only [eps', h, ite_false]; exact heps_bd j
      · rw [hQeq]
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [Polynomial.Monic, add_comm, Polynomial.leadingCoeff_add_of_degree_lt (Polynomial.degree_lt_degree hT_deg_lt)]
          exact hQc_mon
        · rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hT_deg_lt, hQc_deg]
        · intro k hk
          rw [add_mul, Polynomial.coeff_add, mul_assoc, Polynomial.coeff_C_mul]
          have h0 : (chebMonic a b j0 * P).coeff k = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hmul_deg]; omega)
          rw [h0, mul_zero, add_zero]
          exact hQc_hi k hk
        · intro k hk1 hk2
          by_cases hkeq : k = n + j0
          · rw [hkeq, add_mul, Polynomial.coeff_add, mul_assoc, Polynomial.coeff_C_mul]
            have hlc : (chebMonic a b j0 * P).coeff (n + j0) = 1 := by
              rw [← hmul_deg]; exact hmul_mon.leadingCoeff
            rw [hlc, mul_one]
            exact ⟨z0, by dsimp only [eps0, c0]; ring⟩
          · have hkgt : n + j0 < k := by unfold j0; omega
            rw [add_mul, Polynomial.coeff_add, mul_assoc, Polynomial.coeff_C_mul]
            have h0 : (chebMonic a b j0 * P).coeff k = 0 :=
              Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hmul_deg]; omega)
            rw [h0, mul_zero, add_zero]
            exact hQc_even k (by unfold j0 at hkgt; omega) hk2
  obtain ⟨eps, heps_bd, hQ1_mon, hQ1_deg, hQ1_hi, hQ1_even⟩ := hstep_ind d le_rfl
  have hsub : d + 1 - d = 1 := by omega
  have hsub2 : n + d + 1 - d = n + 1 := by omega
  rw [hsub] at hQ1_mon hQ1_deg hQ1_hi hQ1_even
  rw [hsub2] at hQ1_even
  exact ⟨eps, heps_bd, hQ1_mon, hQ1_deg, hQ1_hi, hQ1_even⟩


private lemma prod_abs_sub_ge_min_on_Icc {ι : Type*} (S : Finset ι) (γ : ι → ℝ)
    {x y w : ℝ} (hxy : x < y) (hw : w ∈ Icc x y)
    (havoid : ∀ j ∈ S, γ j ∉ Icc x y) :
    min (∏ j ∈ S, |x - γ j|) (∏ j ∈ S, |y - γ j|) ≤ ∏ j ∈ S, |w - γ j| := by
  let t : ℝ := (w - x) / (y - x)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hw.1) (sub_pos.mpr hxy).le
  have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr hxy)).mpr (sub_le_sub_right hw.2 x)
  have h1mt : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hw_eq : w = (1 - t) * x + t * y := by
    unfold t; field_simp [(sub_pos.mpr hxy).ne']; ring
  have hfac : ∀ j ∈ S, |x - γ j| ^ (1 - t) * |y - γ j| ^ t ≤ |w - γ j| := by
    intro j hj
    have hlin : |w - γ j| = (1 - t) * |x - γ j| + t * |y - γ j| := by
      have hout : γ j < x ∨ y < γ j := by
        by_contra h; push Not at h; exact havoid j hj ⟨h.1, h.2⟩
      rcases hout with hlt | hgt
      · rw [abs_of_pos (by linarith [hw.1]), abs_of_pos (by linarith), abs_of_pos (by linarith), hw_eq]; ring
      · rw [abs_of_neg (by linarith [hw.2]), abs_of_neg (by linarith), abs_of_neg (by linarith), hw_eq]; ring
    rw [hlin]
    exact Real.geom_mean_le_arith_mean2_weighted h1mt ht0 (abs_nonneg _) (abs_nonneg _) (by ring)
  have hprod_rpow : ∀ (T : Finset ι) (f : ι → ℝ) (p : ℝ), (∀ j ∈ T, 0 ≤ f j) →
      (∏ j ∈ T, f j) ^ p = ∏ j ∈ T, (f j) ^ p := by
    intro T
    classical
    induction T using Finset.induction_on with
    | empty => intro _ _ _; simp
    | insert a s ha ih =>
      intro f p hf
      rw [Finset.prod_insert ha, Finset.prod_insert ha,
        Real.mul_rpow (hf a (Finset.mem_insert_self a s))
          (Finset.prod_nonneg fun j hj => hf j (Finset.mem_insert_of_mem hj)),
        ih f p (fun j hj => hf j (Finset.mem_insert_of_mem hj))]
  have hprod_le : (∏ j ∈ S, |x - γ j|) ^ (1 - t) * (∏ j ∈ S, |y - γ j|) ^ t ≤ ∏ j ∈ S, |w - γ j| := by
    rw [hprod_rpow S _ _ (fun j _ => abs_nonneg _),
      hprod_rpow S _ _ (fun j _ => abs_nonneg _), ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun j _ => by positivity) hfac
  let M : ℝ := min (∏ j ∈ S, |x - γ j|) (∏ j ∈ S, |y - γ j|)
  have hM_nn : 0 ≤ M := le_min (Finset.prod_nonneg fun _ _ => abs_nonneg _) (Finset.prod_nonneg fun _ _ => abs_nonneg _)
  have hM_eq : M = M ^ (1 - t) * M ^ t := by
    by_cases hM0 : M = 0
    · by_cases ht0' : t = 0
      · rw [ht0', sub_zero, Real.rpow_one, Real.rpow_zero, mul_one]
      · rw [hM0, Real.zero_rpow ht0', mul_zero]
    · rw [← Real.rpow_add (lt_of_le_of_ne hM_nn (Ne.symm hM0)), sub_add_cancel, Real.rpow_one]
  calc M = M ^ (1 - t) * M ^ t := hM_eq
    _ ≤ (∏ j ∈ S, |x - γ j|) ^ (1 - t) * (∏ j ∈ S, |y - γ j|) ^ t :=
        mul_le_mul (Real.rpow_le_rpow hM_nn (min_le_left _ _) h1mt)
          (Real.rpow_le_rpow hM_nn (min_le_right _ _) ht0) (by positivity) (by positivity)
    _ ≤ ∏ j ∈ S, |w - γ j| := hprod_le

private lemma prod_sub_C_sub_pow_natDegree_le {ι : Type*} (s : Finset ι) (T : ℝ[X]) (c : ι → ℝ) :
    ((∏ j ∈ s, (T - Polynomial.C (c j))) - T ^ s.card).natDegree ≤ (s.card - 1) * T.natDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    have hsplit : (T - Polynomial.C (c a)) * (∏ j ∈ s, (T - Polynomial.C (c j))) - T * T ^ s.card =
        T * ((∏ j ∈ s, (T - Polynomial.C (c j))) - T ^ s.card) -
        Polynomial.C (c a) * (∏ j ∈ s, (T - Polynomial.C (c j))) := by ring
    rw [hsplit]
    have hprod_deg : (∏ j ∈ s, (T - Polynomial.C (c j))).natDegree ≤ s.card * T.natDegree := by
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      calc ∑ j ∈ s, (T - Polynomial.C (c j)).natDegree
          ≤ ∑ _j ∈ s, T.natDegree := Finset.sum_le_sum fun j _ => by
              refine (Polynomial.natDegree_sub_le _ _).trans (max_le le_rfl (by simp))
        _ = s.card * T.natDegree := by simp
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · rcases Nat.eq_zero_or_pos s.card with hs0 | hspos
      · have hemp : s = ∅ := Finset.card_eq_zero.mp hs0
        subst hemp; simp
      · calc (T * ((∏ j ∈ s, (T - Polynomial.C (c j))) - T ^ s.card)).natDegree
            ≤ T.natDegree + ((∏ j ∈ s, (T - Polynomial.C (c j))) - T ^ s.card).natDegree :=
              Polynomial.natDegree_mul_le
          _ ≤ T.natDegree + (s.card - 1) * T.natDegree := Nat.add_le_add_left ih _
          _ = s.card * T.natDegree := by
              calc T.natDegree + (s.card - 1) * T.natDegree
                  = (1 + (s.card - 1)) * T.natDegree := by ring
                _ = s.card * T.natDegree := by rw [Nat.add_sub_cancel' hspos]
          _ = (s.card + 1 - 1) * T.natDegree := by simp
    · calc (Polynomial.C (c a) * (∏ j ∈ s, (T - Polynomial.C (c j)))).natDegree
          ≤ (∏ j ∈ s, (T - Polynomial.C (c j))).natDegree := Polynomial.natDegree_C_mul_le _ _
        _ ≤ s.card * T.natDegree := hprod_deg
        _ = (s.card + 1 - 1) * T.natDegree := by simp

private lemma monic_eq_prod_of_strictMono_roots {Q : ℝ[X]} {m : ℕ}
    (hQ_mon : Q.Monic) (hQ_deg : Q.natDegree = m)
    {β : Fin m → ℝ} (hβ_strict : StrictMono β) (hβ_root : ∀ k : Fin m, Q.eval (β k) = 0) :
    Q = ∏ k : Fin m, (Polynomial.X - Polynomial.C (β k)) := by
  let P : ℝ[X] := ∏ k : Fin m, (Polynomial.X - Polynomial.C (β k))
  have hP_mon : P.Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
  have hP_deg : P.natDegree = m := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)]
    simp
  have hdvd : P ∣ Q := by
    refine Finset.prod_dvd_of_coprime ?_ fun k _ => Polynomial.dvd_iff_isRoot.mpr (hβ_root k)
    intro i _ j _ hij
    exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (hβ_strict.injective.ne hij)))
  rcases hdvd with ⟨R, hR⟩
  have hR_mon : R.Monic := by
    have h := congrArg Polynomial.leadingCoeff hR
    rw [Polynomial.leadingCoeff_mul, hQ_mon.leadingCoeff, hP_mon.leadingCoeff, one_mul] at h
    exact h.symm
  have hR_deg : R.natDegree = 0 := by
    have h := congrArg Polynomial.natDegree hR
    rw [Polynomial.natDegree_mul hP_mon.ne_zero hR_mon.ne_zero, hQ_deg, hP_deg] at h
    omega
  rw [hR, Polynomial.eq_one_of_monic_natDegree_zero hR_mon hR_deg, mul_one]

private lemma prod_opposite_signs_of_brackets {m : ℕ} {β x y : Fin m → ℝ}
    (hmem : ∀ k, x k < β k ∧ β k < y k)
    (hord : ∀ i j : Fin m, i < j → y i ≤ x j) (k : Fin m) :
    (∏ j : Fin m, (x k - β j)) * (∏ j : Fin m, (y k - β j)) < 0 := by
  rw [← Finset.prod_mul_distrib, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
  have hneg : (x k - β k) * (y k - β k) < 0 :=
    mul_neg_of_neg_of_pos (sub_neg.mpr (hmem k).1) (sub_pos.mpr (hmem k).2)
  have hpos : 0 < ∏ j ∈ Finset.univ.erase k, (x k - β j) * (y k - β j) := by
    refine Finset.prod_pos fun j hj => ?_
    have hne : j ≠ k := Finset.ne_of_mem_erase hj
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : β j < x k := (hmem j).2.trans_le (hord j k hlt)
      have h2 : β j < y k := h1.trans ((hmem k).1.trans (hmem k).2)
      exact mul_pos (sub_pos.mpr h1) (sub_pos.mpr h2)
    · have h1 : y k < β j := (hord k j hgt).trans_lt (hmem j).1
      have h2 : x k < β j := ((hmem k).1.trans (hmem k).2).trans h1
      exact mul_pos_of_neg_of_neg (sub_neg.mpr h2) (sub_neg.mpr h1)
  exact mul_neg_of_neg_of_pos hneg hpos

namespace BoundedDensityProb

private lemma comp_poly_brackets_roots {a b : ℝ} (hab : a < b) (hcap : 4 < b - a)
    {D r : ℕ} (hD_pos : 1 ≤ D) (hr2 : 2 ≤ r) (T Q0 Q : ℝ[X])
    (hQ0_eq : Q0 = ∏ m : Fin D, (T - Polynomial.C (((2 * (m.val : ℝ) + 1) / (64 * (D : ℝ))) * ((b - a) / 4) ^ r)))
    (hQ0_mon : Q0.Monic) (hQ0_deg : Q0.natDegree = D * r)
    (hT_sign : ∀ i : Fin (r + 1), (1 / 16 : ℝ) * ((b - a) / 4) ^ r ≤ (-1 : ℝ) ^ (r - i.val) * T.eval (chebExt a b r i))
    (hQ_mon : Q.Monic) (hQ_deg : Q.natDegree = D * r)
    (hQ_diff : ∀ x ∈ Icc a b, |Q.eval x - Q0.eval x| ≤ 4 * (8 * (64 * (D : ℝ)) ^ D)⁻¹ * ((b - a) / 4) ^ (D * r)) :
    ∃ (xB yB β : Fin (D * r) → ℝ),
      (∀ k, xB k < yB k) ∧
      (∀ k1 k2 : Fin (D * r), k1 < k2 → yB k1 ≤ xB k2) ∧
      (∀ k : Fin (D * r), xB k ∈ Ioo a b ∧ yB k ∈ Ioo a b) ∧
      (∀ k : Fin (D * r),
        4 * (8 * (64 * (D : ℝ)) ^ D)⁻¹ * ((b - a) / 4) ^ (D * r) ≤ |Q.eval (xB k)| ∧
        4 * (8 * (64 * (D : ℝ)) ^ D)⁻¹ * ((b - a) / 4) ^ (D * r) ≤ |Q.eval (yB k)| ∧
        Q.eval (xB k) * Q.eval (yB k) < 0) ∧
      (∀ k, β k ∈ Ioo (xB k) (yB k)) ∧
      (∀ k, Q.eval (β k) = 0) ∧
      StrictMono β ∧ (∀ k, β k ∈ Ioo a b) ∧
      Q = ∏ k : Fin (D * r), (Polynomial.X - Polynomial.C (β k)) := by
  let κ : ℝ := (b - a) / 4
  have hκ_gt1 : 1 < κ := by unfold κ; linarith
  have hκ_pos : 0 < κ := by linarith
  have hD_real : (1 : ℝ) ≤ (D : ℝ) := Nat.one_le_cast.mpr hD_pos
  let C2 : ℝ := 8 * (64 * (D : ℝ)) ^ D
  have hC2_pos : 0 < C2 := by unfold C2; positivity
  let sft : Fin D → ℝ := fun m => ((2 * (m.val : ℝ) + 1) / (64 * (D : ℝ))) * κ ^ r
  obtain ⟨_, _, hext_strict, hext_mem, _, _, _⟩ := chebPruned_props hab hr2
  have hex_w : ∀ (i : Fin r) (j : Fin (D + 1)),
      ∃ w ∈ Ioo (chebExt a b r i.castSucc) (chebExt a b r i.succ),
        T.eval w = ((j.val : ℝ) / (32 * (D : ℝ))) * κ ^ r := by
    intro i j
    have hlt_xy : chebExt a b r i.castSucc < chebExt a b r i.succ := hext_strict i.castSucc_lt_succ
    let target : ℝ := ((j.val : ℝ) / (32 * (D : ℝ))) * κ ^ r
    have ht_nn : 0 ≤ target := by unfold target; positivity
    have ht_lt : target < (1 / 16 : ℝ) * κ ^ r := by
      unfold target
      have h1 : (j.val : ℝ) ≤ (D : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp j.isLt)
      have h2 : (j.val : ℝ) / (32 * (D : ℝ)) ≤ 1 / 32 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      nlinarith [pow_pos hκ_pos r]
    have hs1 := hT_sign i.castSucc
    have hs2 := hT_sign i.succ
    rcases Nat.even_or_odd (r - i.val) with hev | hodd
    · have h1_pos : (1 / 16 : ℝ) * κ ^ r ≤ T.eval (chebExt a b r i.castSucc) := by
        simp only [Fin.val_castSucc] at hs1
        rw [hev.neg_one_pow, one_mul] at hs1; exact hs1
      have h2_neg : T.eval (chebExt a b r i.succ) ≤ -(1 / 16 : ℝ) * κ ^ r := by
        have hodd2 : Odd (r - i.succ.val) := by
          have : r - i.val = (r - i.succ.val) + 1 := by simp; omega
          rcases hev with ⟨t, ht⟩; exact ⟨t - 1, by omega⟩
        rw [hodd2.neg_one_pow] at hs2; linarith
      have hmem : target ∈ Icc (T.eval (chebExt a b r i.succ)) (T.eval (chebExt a b r i.castSucc)) :=
        ⟨by linarith [pow_pos hκ_pos r], by linarith⟩
      obtain ⟨w, hw_Icc, hw_eq⟩ := intermediate_value_Icc' hlt_xy.le T.continuous.continuousOn hmem
      refine ⟨w, ⟨lt_of_le_of_ne hw_Icc.1 ?_, lt_of_le_of_ne hw_Icc.2 ?_⟩, hw_eq⟩
      · intro heq; rw [← heq] at hw_eq; linarith
      · intro heq; rw [heq] at hw_eq; linarith [pow_pos hκ_pos r]
    · have h1_neg : T.eval (chebExt a b r i.castSucc) ≤ -(1 / 16 : ℝ) * κ ^ r := by
        simp only [Fin.val_castSucc] at hs1
        rw [hodd.neg_one_pow] at hs1; linarith
      have h2_pos : (1 / 16 : ℝ) * κ ^ r ≤ T.eval (chebExt a b r i.succ) := by
        have hev2 : Even (r - i.succ.val) := by
          have : r - i.val = (r - i.succ.val) + 1 := by simp; omega
          rcases hodd with ⟨t, ht⟩; exact ⟨t, by omega⟩
        rw [hev2.neg_one_pow, one_mul] at hs2; exact hs2
      have hmem : target ∈ Icc (T.eval (chebExt a b r i.castSucc)) (T.eval (chebExt a b r i.succ)) :=
        ⟨by linarith [pow_pos hκ_pos r], by linarith⟩
      obtain ⟨w, hw_Icc, hw_eq⟩ := intermediate_value_Icc hlt_xy.le T.continuous.continuousOn hmem
      refine ⟨w, ⟨lt_of_le_of_ne hw_Icc.1 ?_, lt_of_le_of_ne hw_Icc.2 ?_⟩, hw_eq⟩
      · intro heq; rw [← heq] at hw_eq; linarith [pow_pos hκ_pos r]
      · intro heq; rw [heq] at hw_eq; linarith
  choose w hw_mem hw_eval using hex_w
  let σ : Fin r → Equiv.Perm (Fin (D + 1)) := fun i => Tuple.sort (w i)
  let v : Fin r → Fin (D + 1) → ℝ := fun i j => w i (σ i j)
  have hv_strict : ∀ i : Fin r, StrictMono (v i) := by
    intro i j1 j2 hlt
    have hle : v i j1 ≤ v i j2 := Tuple.monotone_sort (w i) hlt.le
    refine lt_of_le_of_ne hle fun heq => ?_
    have hev := congrArg (Polynomial.eval · T) heq
    simp only [v, hw_eval] at hev
    have hκr_ne : κ ^ r ≠ 0 := (pow_pos hκ_pos r).ne'
    have hdiv_eq : ((σ i j1).val : ℝ) / (32 * (D : ℝ)) = ((σ i j2).val : ℝ) / (32 * (D : ℝ)) :=
      mul_right_cancel₀ hκr_ne hev
    have hval_eq : (σ i j1).val = (σ i j2).val := by
      have : ((σ i j1).val : ℝ) = ((σ i j2).val : ℝ) := by
        have h32 : (32 * (D : ℝ)) ≠ 0 := by positivity
        exact (div_left_inj₀ h32).mp hdiv_eq
      exact_mod_cast this
    exact hlt.ne ((σ i).injective (Fin.ext hval_eq))
  have hv_mem : ∀ i j, v i j ∈ Ioo (chebExt a b r i.castSucc) (chebExt a b r i.succ) := fun i j =>
    hw_mem i (σ i j)
  have hQ0_at_v : ∀ i j, 8 * C2⁻¹ * κ ^ (D * r) ≤ |Q0.eval (v i j)| := by
    intro i j
    have hev : Q0.eval (v i j) = ∏ m : Fin D, (T.eval (v i j) - sft m) := by
      rw [hQ0_eq]; simp [Polynomial.eval_prod, sft, κ]
    rw [hev, Finset.abs_prod]
    have heach : ∀ m : Fin D, (1 / (64 * (D : ℝ))) * κ ^ r ≤ |T.eval (v i j) - sft m| := by
      intro m
      simp only [v, hw_eval, sft]
      have hfactor : ((σ i j).val : ℝ) / (32 * (D : ℝ)) * κ ^ r - (2 * (m.val : ℝ) + 1) / (64 * (D : ℝ)) * κ ^ r =
          ((2 * ((σ i j).val : ℝ) - (2 * (m.val : ℝ) + 1)) / (64 * (D : ℝ))) * κ ^ r := by ring
      rw [hfactor, abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 64 * (D : ℝ)),
        abs_of_pos (pow_pos hκ_pos r)]
      have hodd_ge1 : (1 : ℝ) ≤ |2 * ((σ i j).val : ℝ) - (2 * (m.val : ℝ) + 1)| := by
        have h1 : (2 * ((σ i j).val : ℤ) - (2 * (m.val : ℤ) + 1)) ≠ 0 := by omega
        have habs : (1 : ℤ) ≤ |2 * ((σ i j).val : ℤ) - (2 * (m.val : ℤ) + 1)| :=
          Int.one_le_abs h1
        exact_mod_cast habs
      have hdiv_ge : 1 / (64 * (D : ℝ)) ≤ |2 * ((σ i j).val : ℝ) - (2 * (m.val : ℝ) + 1)| / (64 * (D : ℝ)) :=
        div_le_div_of_nonneg_right hodd_ge1 (by positivity)
      exact mul_le_mul_of_nonneg_right hdiv_ge (pow_pos hκ_pos r).le
    calc 8 * C2⁻¹ * κ ^ (D * r)
        = ∏ _m : Fin D, ((1 / (64 * (D : ℝ))) * κ ^ r) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, one_div, inv_pow, ← pow_mul]
            unfold C2; field_simp [hD_real]; ring
      _ ≤ ∏ m : Fin D, |T.eval (v i j) - sft m| := Finset.prod_le_prod₀ (fun _ _ => by positivity) fun m _ => heach m
  have hex_β0 : ∀ (i : Fin r) (j : Fin D), ∃ z ∈ Ioo (v i j.castSucc) (v i j.succ), Q0.eval z = 0 := by
    intro i j
    have hlt_v : v i j.castSucc < v i j.succ := hv_strict i j.castSucc_lt_succ
    let p : ℕ := (σ i j.castSucc).val
    let q : ℕ := (σ i j.succ).val
    have hpq_ne : p ≠ q := fun h => j.castSucc_lt_succ.ne ((σ i).injective (Fin.ext h))
    let m0 : Fin D := ⟨min p q, by
      have hp := (σ i j.castSucc).isLt; have hq := (σ i j.succ).isLt; omega⟩
    have hm0_between : sft m0 ∈ Ioo (min (T.eval (v i j.castSucc)) (T.eval (v i j.succ)))
        (max (T.eval (v i j.castSucc)) (T.eval (v i j.succ))) := by
      simp only [v, hw_eval, sft, m0]
      rcases lt_or_gt_of_ne hpq_ne with hlt | hgt
      · have hmin : min p q = p := Nat.min_eq_left hlt.le
        have hlt_r : (p : ℝ) / (32 * (D : ℝ)) * κ ^ r < (q : ℝ) / (32 * (D : ℝ)) * κ ^ r := by
          apply mul_lt_mul_of_pos_right _ (pow_pos hκ_pos r)
          exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hlt) (by positivity)
        rw [min_eq_left hlt_r.le, max_eq_right hlt_r.le, hmin]
        refine ⟨?_, ?_⟩
        · apply mul_lt_mul_of_pos_right _ (pow_pos hκ_pos r)
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]
          have h32D : 0 < 32 * (D : ℝ) := by positivity
          linarith
        · apply mul_lt_mul_of_pos_right _ (pow_pos hκ_pos r)
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]
          have hpq_r : (p : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hlt
          have hmul64 := mul_le_mul_of_nonneg_right hpq_r (by positivity : (0 : ℝ) ≤ 64 * (D : ℝ))
          have h32D : 0 < 32 * (D : ℝ) := by positivity
          linarith
      · have hmin : min p q = q := Nat.min_eq_right hgt.le
        have hlt_r : (q : ℝ) / (32 * (D : ℝ)) * κ ^ r < (p : ℝ) / (32 * (D : ℝ)) * κ ^ r := by
          apply mul_lt_mul_of_pos_right _ (pow_pos hκ_pos r)
          exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hgt) (by positivity)
        rw [min_eq_right hlt_r.le, max_eq_left hlt_r.le, hmin]
        refine ⟨?_, ?_⟩
        · apply mul_lt_mul_of_pos_right _ (pow_pos hκ_pos r)
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]
          have h32D : 0 < 32 * (D : ℝ) := by positivity
          linarith
        · apply mul_lt_mul_of_pos_right _ (pow_pos hκ_pos r)
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]
          have hpq_r : (q : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hgt
          have hmul64 := mul_le_mul_of_nonneg_right hpq_r (by positivity : (0 : ℝ) ≤ 64 * (D : ℝ))
          have h32D : 0 < 32 * (D : ℝ) := by positivity
          linarith
    have hex_z : ∃ z ∈ Ioo (v i j.castSucc) (v i j.succ), T.eval z = sft m0 := by
      rcases le_total (T.eval (v i j.castSucc)) (T.eval (v i j.succ)) with hle | hle
      · rw [min_eq_left hle, max_eq_right hle] at hm0_between
        obtain ⟨z, hz_Icc, hz_eq⟩ := intermediate_value_Icc hlt_v.le T.continuous.continuousOn
          ⟨hm0_between.1.le, hm0_between.2.le⟩
        refine ⟨z, ⟨lt_of_le_of_ne hz_Icc.1 (fun h => by rw [← h] at hz_eq; linarith [hm0_between.1]),
          lt_of_le_of_ne hz_Icc.2 (fun h => by rw [h] at hz_eq; linarith [hm0_between.2])⟩, hz_eq⟩
      · rw [min_eq_right hle, max_eq_left hle] at hm0_between
        obtain ⟨z, hz_Icc, hz_eq⟩ := intermediate_value_Icc' hlt_v.le T.continuous.continuousOn
          ⟨hm0_between.1.le, hm0_between.2.le⟩
        refine ⟨z, ⟨lt_of_le_of_ne hz_Icc.1 (fun h => by rw [← h] at hz_eq; linarith [hm0_between.2]),
          lt_of_le_of_ne hz_Icc.2 (fun h => by rw [h] at hz_eq; linarith [hm0_between.1])⟩, hz_eq⟩
    obtain ⟨z, hz_mem, hz_eq⟩ := hex_z
    refine ⟨z, hz_mem, ?_⟩
    rw [hQ0_eq]; simp only [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ m0) (by simp [hz_eq, sft, κ])
  choose β0 hβ0_mem hβ0_root using hex_β0
  let idxI : Fin (D * r) → Fin r := fun k => ⟨k.val / D, Nat.div_lt_of_lt_mul k.isLt⟩
  let idxJ : Fin (D * r) → Fin D := fun k => ⟨k.val % D, Nat.mod_lt _ hD_pos⟩
  let xB : Fin (D * r) → ℝ := fun k => v (idxI k) (idxJ k).castSucc
  let yB : Fin (D * r) → ℝ := fun k => v (idxI k) (idxJ k).succ
  let β0f : Fin (D * r) → ℝ := fun k => β0 (idxI k) (idxJ k)
  have hB_ord : ∀ k1 k2 : Fin (D * r), k1 < k2 → yB k1 ≤ xB k2 := by
    intro k1 k2 hlt
    have hdiv_le : k1.val / D ≤ k2.val / D := Nat.div_le_div_right hlt.le
    rcases lt_or_eq_of_le hdiv_le with hdiv_lt | hdiv_eq
    · have h1 : yB k1 < chebExt a b r (idxI k1).succ := (hv_mem _ _).2
      have h2 : chebExt a b r (idxI k1).succ ≤ chebExt a b r (idxI k2).castSucc :=
        hext_strict.monotone (Fin.mk_le_mk.mpr (by simp [idxI]; omega))
      have h3 : chebExt a b r (idxI k2).castSucc < xB k2 := (hv_mem _ _).1
      linarith
    · have hIeq : idxI k1 = idxI k2 := Fin.ext hdiv_eq
      have hmod_lt : k1.val % D < k2.val % D := by
        have h1 := Nat.div_add_mod k1.val D
        have h2 := Nat.div_add_mod k2.val D
        rw [hdiv_eq] at h1
        omega
      have hJle : (idxJ k1).succ ≤ (idxJ k2).castSucc := Fin.mk_le_mk.mpr (by simp [idxJ]; omega)
      simp only [yB, xB, hIeq]
      exact (hv_strict (idxI k2)).monotone hJle
  have hβ0f_strict : StrictMono β0f := fun k1 k2 hlt =>
    ((hβ0_mem _ _).2.trans_le (hB_ord k1 k2 hlt)).trans (hβ0_mem _ _).1
  have hQ0_prod : Q0 = ∏ k : Fin (D * r), (Polynomial.X - Polynomial.C (β0f k)) :=
    monic_eq_prod_of_strictMono_roots hQ0_mon hQ0_deg hβ0f_strict (fun k => hβ0_root _ _)
  have hB_in_Ioo : ∀ k : Fin (D * r), xB k ∈ Ioo a b ∧ yB k ∈ Ioo a b := fun k => by
    have h1 := hv_mem (idxI k) (idxJ k).castSucc
    have h2 := hv_mem (idxI k) (idxJ k).succ
    have he1 := hext_mem (idxI k).castSucc
    have he2 := hext_mem (idxI k).succ
    exact ⟨⟨he1.1.trans h1.1, h1.2.trans he2.2⟩, ⟨he1.1.trans h2.1, h2.2.trans he2.2⟩⟩
  have hQ_at_B : ∀ k : Fin (D * r),
      4 * C2⁻¹ * κ ^ (D * r) ≤ |Q.eval (xB k)| ∧
      4 * C2⁻¹ * κ ^ (D * r) ≤ |Q.eval (yB k)| ∧
      Q.eval (xB k) * Q.eval (yB k) < 0 := by
    intro k
    have hx0 := hQ0_at_v (idxI k) (idxJ k).castSucc
    have hy0 := hQ0_at_v (idxI k) (idxJ k).succ
    have hdx := hQ_diff (xB k) (Ioo_subset_Icc_self (hB_in_Ioo k).1)
    have hdy := hQ_diff (yB k) (Ioo_subset_Icc_self (hB_in_Ioo k).2)
    have hqx : 4 * C2⁻¹ * κ ^ (D * r) ≤ |Q.eval (xB k)| := by
      have htri := abs_sub_abs_le_abs_sub (Q0.eval (xB k)) (Q.eval (xB k))
      rw [abs_sub_comm] at htri; linarith
    have hqy : 4 * C2⁻¹ * κ ^ (D * r) ≤ |Q.eval (yB k)| := by
      have htri := abs_sub_abs_le_abs_sub (Q0.eval (yB k)) (Q.eval (yB k))
      rw [abs_sub_comm] at htri; linarith
    have hopp0 : Q0.eval (xB k) * Q0.eval (yB k) < 0 := by
      rw [hQ0_prod]; simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact prod_opposite_signs_of_brackets (fun j => hβ0_mem (idxI j) (idxJ j)) hB_ord k
    have hsame_sign : ∀ u, |Q.eval u - Q0.eval u| < |Q0.eval u| → 0 < Q.eval u * Q0.eval u := by
      intro u hu
      rcases lt_or_gt_of_ne (abs_pos.mp (lt_of_le_of_lt (abs_nonneg _) hu)) with hneg | hpos
      · rw [abs_of_neg hneg] at hu
        have hqneg : Q.eval u < 0 := by linarith [(abs_lt.mp hu).2]
        exact mul_pos_of_neg_of_neg hqneg hneg
      · rw [abs_of_pos hpos] at hu
        have hqpos : 0 < Q.eval u := by linarith [(abs_lt.mp hu).1]
        exact mul_pos hqpos hpos
    have hpos4 : 0 < 4 * C2⁻¹ * κ ^ (D * r) := by positivity
    have hsx : 0 < Q.eval (xB k) * Q0.eval (xB k) := hsame_sign (xB k) (by linarith)
    have hsy : 0 < Q.eval (yB k) * Q0.eval (yB k) := hsame_sign (yB k) (by linarith)
    have hopp : Q.eval (xB k) * Q.eval (yB k) < 0 := by
      have hprod_neg : (Q.eval (xB k) * Q.eval (yB k)) * (Q0.eval (xB k) * Q0.eval (yB k)) > 0 := by
        have : (Q.eval (xB k) * Q.eval (yB k)) * (Q0.eval (xB k) * Q0.eval (yB k)) =
            (Q.eval (xB k) * Q0.eval (xB k)) * (Q.eval (yB k) * Q0.eval (yB k)) := by ring
        rw [this]; exact mul_pos hsx hsy
      nlinarith
    exact ⟨hqx, hqy, hopp⟩
  have hex_β : ∀ k : Fin (D * r), ∃ z ∈ Ioo (xB k) (yB k), Q.eval z = 0 := by
    intro k
    have hlt_xy : xB k < yB k := hv_strict (idxI k) (idxJ k).castSucc_lt_succ
    obtain ⟨_, _, hopp⟩ := hQ_at_B k
    rcases lt_or_gt_of_ne (left_ne_zero_of_mul hopp.ne) with hxneg | hxpos
    · have hypos : 0 < Q.eval (yB k) := by nlinarith
      obtain ⟨z, hz_Icc, hz_eq⟩ := intermediate_value_Icc hlt_xy.le Q.continuous.continuousOn ⟨hxneg.le, hypos.le⟩
      exact ⟨z, ⟨lt_of_le_of_ne hz_Icc.1 (fun h => by rw [← h] at hz_eq; linarith),
        lt_of_le_of_ne hz_Icc.2 (fun h => by rw [h] at hz_eq; linarith)⟩, hz_eq⟩
    · have hyneg : Q.eval (yB k) < 0 := by nlinarith
      obtain ⟨z, hz_Icc, hz_eq⟩ := intermediate_value_Icc' hlt_xy.le Q.continuous.continuousOn ⟨hyneg.le, hxpos.le⟩
      exact ⟨z, ⟨lt_of_le_of_ne hz_Icc.1 (fun h => by rw [← h] at hz_eq; linarith),
        lt_of_le_of_ne hz_Icc.2 (fun h => by rw [h] at hz_eq; linarith)⟩, hz_eq⟩
  choose β hβ_mem hβ_root using hex_β
  have hβ_strict : StrictMono β := fun k1 k2 hlt =>
    ((hβ_mem k1).2.trans_le (hB_ord k1 k2 hlt)).trans (hβ_mem k2).1
  have hβ_Ioo : ∀ k, β k ∈ Ioo a b := fun k =>
    ⟨(hB_in_Ioo k).1.1.trans (hβ_mem k).1, (hβ_mem k).2.trans (hB_in_Ioo k).2.2⟩
  have hQ_prod : Q = ∏ k : Fin (D * r), (Polynomial.X - Polynomial.C (β k)) :=
    monic_eq_prod_of_strictMono_roots hQ_mon hQ_deg hβ_strict hβ_root
  exact ⟨xB, yB, β, fun k => hv_strict (idxI k) (idxJ k).castSucc_lt_succ, hB_ord, hB_in_Ioo, hQ_at_B, hβ_mem, hβ_root, hβ_strict, hβ_Ioo, hQ_prod⟩

private lemma comp_poly_sup_deriv {a b : ℝ} (bd : BoundedDensityProb a b) (hcap : 4 < b - a)
    {Cmk : ℝ} (hCmk_ge1 : 1 ≤ Cmk)
    (hmark : ∀ (n m : ℕ) (P : ℂ[X]) (α : ℂ), 0 < m → P.natDegree ≤ m → P.eval α = 0 →
      smithNormC bd.meas a b n (P /ₘ (Polynomial.X - Polynomial.C α)) ≤
        Cmk * (2 * (max n m : ℝ)) ^ 4 * smithNormC bd.meas a b n P)
    {D r : ℕ} (hD_pos : 1 ≤ D) (hr2 : 2 ≤ r) (T Q0 Q : ℝ[X]) (β : Fin (D * r) → ℝ)
    (hQ0_eq : Q0 = ∏ m : Fin D, (T - Polynomial.C (((2 * (m.val : ℝ) + 1) / (64 * (D : ℝ))) * ((b - a) / 4) ^ r)))
    (hT_sup : ∀ x ∈ Icc a b, |T.eval x| ≤ (((r + 2 : ℕ) : ℝ) ^ 2 + 1) * ((b - a) / 4) ^ r)
    (hQ_diff : ∀ x ∈ Icc a b, |Q.eval x - Q0.eval x| ≤ 4 * (8 * (64 * (D : ℝ)) ^ D)⁻¹ * ((b - a) / 4) ^ (D * r))
    (hQ_deg : Q.natDegree = D * r) (hβ_root : ∀ k, Q.eval (β k) = 0)
    (hQ_prod : Q = ∏ k : Fin (D * r), (Polynomial.X - Polynomial.C (β k))) :
    (∀ x ∈ Icc a b, |Q.eval x| ≤ ((5 : ℝ) ^ D + 4 * (8 * (64 * (D : ℝ)) ^ D)⁻¹) * (r : ℝ) ^ (2 * D) * ((b - a) / 4) ^ (D * r)) ∧
    (∀ x ∈ Icc a b, |Q.derivative.eval x| ≤ ((D : ℝ) * Cmk * (2 * (D : ℝ)) ^ 4 * ((5 : ℝ) ^ D + 4 * (8 * (64 * (D : ℝ)) ^ D)⁻¹)) * (r : ℝ) ^ (2 * D + 5) * ((b - a) / 4) ^ (D * r)) := by
  let κ : ℝ := (b - a) / 4
  have hκ_gt1 : 1 < κ := by unfold κ; linarith
  have hκ_pos : 0 < κ := by linarith
  have hD_real : (1 : ℝ) ≤ (D : ℝ) := Nat.one_le_cast.mpr hD_pos
  have hr_ge2 : (2 : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hr2
  let C2 : ℝ := 8 * (64 * (D : ℝ)) ^ D
  have hC2_pos : 0 < C2 := by unfold C2; positivity
  let M_Q : ℝ := (5 : ℝ) ^ D + 4 * C2⁻¹
  let M_Qp : ℝ := (D : ℝ) * Cmk * (2 * (D : ℝ)) ^ 4 * M_Q
  let sft : Fin D → ℝ := fun m => ((2 * (m.val : ℝ) + 1) / (64 * (D : ℝ))) * κ ^ r
  have hQ_sup : ∀ x ∈ Icc a b, |Q.eval x| ≤ M_Q * (r : ℝ) ^ (2 * D) * κ ^ (D * r) := by
    intro x hx
    have hQ0_le : |Q0.eval x| ≤ (5 : ℝ) ^ D * (r : ℝ) ^ (2 * D) * κ ^ (D * r) := by
      rw [hQ0_eq]; simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_C, Finset.abs_prod]
      have heach : ∀ m : Fin D, |T.eval x - sft m| ≤ 5 * (r : ℝ) ^ 2 * κ ^ r := by
        intro m
        have hT1 := hT_sup x hx
        have hsft_le : |sft m| ≤ κ ^ r := by
          unfold sft
          have h1 : 0 ≤ (2 * (m.val : ℝ) + 1) / (64 * (D : ℝ)) := by positivity
          have h2 : (2 * (m.val : ℝ) + 1) / (64 * (D : ℝ)) ≤ 1 := by
            rw [div_le_one (by positivity)]
            have : (m.val : ℝ) < (D : ℝ) := Nat.cast_lt.mpr m.isLt
            linarith
          rw [abs_mul, abs_of_nonneg h1, abs_of_pos (pow_pos hκ_pos r)]
          nlinarith [pow_pos hκ_pos r]
        have hr_sq : (((r + 2 : ℕ) : ℝ) ^ 2 + 1) + 1 ≤ 5 * (r : ℝ) ^ 2 := by
          push_cast; nlinarith [hr_ge2]
        calc |T.eval x - sft m| ≤ |T.eval x| + |sft m| := abs_sub _ _
          _ ≤ (((r + 2 : ℕ) : ℝ) ^ 2 + 1) * κ ^ r + κ ^ r := add_le_add hT1 hsft_le
          _ = ((((r + 2 : ℕ) : ℝ) ^ 2 + 1) + 1) * κ ^ r := by ring
          _ ≤ 5 * (r : ℝ) ^ 2 * κ ^ r := mul_le_mul_of_nonneg_right hr_sq (pow_pos hκ_pos r).le
      calc ∏ m : Fin D, |T.eval x - sft m|
          ≤ ∏ _m : Fin D, (5 * (r : ℝ) ^ 2 * κ ^ r) :=
            Finset.prod_le_prod₀ (fun m _ => abs_nonneg _) fun m _ => heach m
        _ = (5 * (r : ℝ) ^ 2 * κ ^ r) ^ D := by simp
        _ = (5 : ℝ) ^ D * (r : ℝ) ^ (2 * D) * κ ^ (D * r) := by
            rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm r D]
    have hdiff := hQ_diff x hx
    have h1 : (1 : ℝ) ≤ (r : ℝ) ^ (2 * D) := one_le_pow₀ (by linarith)
    calc |Q.eval x| = |Q0.eval x + (Q.eval x - Q0.eval x)| := by ring_nf
      _ ≤ |Q0.eval x| + |Q.eval x - Q0.eval x| := abs_add_le _ _
      _ ≤ (5 : ℝ) ^ D * (r : ℝ) ^ (2 * D) * κ ^ (D * r) + 4 * C2⁻¹ * κ ^ (D * r) := add_le_add hQ0_le hdiff
      _ ≤ (5 : ℝ) ^ D * (r : ℝ) ^ (2 * D) * κ ^ (D * r) + 4 * C2⁻¹ * (r : ℝ) ^ (2 * D) * κ ^ (D * r) := by
          have : 4 * C2⁻¹ * κ ^ (D * r) ≤ 4 * C2⁻¹ * (r : ℝ) ^ (2 * D) * κ ^ (D * r) := by
            have hnn : 0 ≤ 4 * C2⁻¹ * κ ^ (D * r) := by positivity
            nlinarith
          linarith
      _ = M_Q * (r : ℝ) ^ (2 * D) * κ ^ (D * r) := by unfold M_Q; ring
  have hQp_sup : ∀ x ∈ Icc a b, |Q.derivative.eval x| ≤ M_Qp * (r : ℝ) ^ (2 * D + 5) * κ ^ (D * r) := by
    intro x hx
    have hQ_s0 : smithNormC bd.meas a b 0 (Q.map Complex.ofRealHom) ≤ M_Q * (r : ℝ) ^ (2 * D) * κ ^ (D * r) := by
      refine bd.smithNormC_le 0 _ fun t ht => ?_
      rw [pow_zero, one_mul, show (t : ℂ) = Complex.ofRealHom t from rfl, Polynomial.eval_map_apply,
        Complex.ofRealHom_eq_coe]
      simpa [Complex.norm_real, Real.norm_eq_abs] using hQ_sup t ht
    have hderiv_prod_lin : ∀ s : Finset (Fin (D * r)),
        (∏ j ∈ s, (Polynomial.X - Polynomial.C (β j))).derivative =
          ∑ k ∈ s, ∏ j ∈ s.erase k, (Polynomial.X - Polynomial.C (β j)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Polynomial.derivative_mul, Polynomial.derivative_sub,
          Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, one_mul, ih,
          Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k hk => ?_
        have hka : k ≠ a := fun h => ha (h ▸ hk)
        rw [Finset.erase_insert_of_ne hka.symm, Finset.prod_insert (by simp [ha])]
    have hderiv_eq : Q.derivative = ∑ k : Fin (D * r), (Q /ₘ (Polynomial.X - Polynomial.C (β k))) := by
      rw [hQ_prod, hderiv_prod_lin]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hfac : (∏ j : Fin (D * r), (Polynomial.X - Polynomial.C (β j))) =
          (Polynomial.X - Polynomial.C (β k)) * (∏ j ∈ Finset.univ.erase k, (Polynomial.X - Polynomial.C (β j))) :=
        (Finset.mul_prod_erase _ _ (Finset.mem_univ k)).symm
      rw [hfac, Polynomial.mul_divByMonic_cancel_left _ (Polynomial.monic_X_sub_C _)]
    rw [hderiv_eq, Polynomial.eval_finsetSum]
    calc |∑ k : Fin (D * r), (Q /ₘ (Polynomial.X - Polynomial.C (β k))).eval x|
        ≤ ∑ k : Fin (D * r), |(Q /ₘ (Polynomial.X - Polynomial.C (β k))).eval x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin (D * r), Cmk * (2 * ((D * r : ℕ) : ℝ)) ^ 4 * (M_Q * (r : ℝ) ^ (2 * D) * κ ^ (D * r)) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hm := hmark 0 (D * r) (Q.map Complex.ofRealHom) (β k : ℂ) (Nat.mul_pos hD_pos (by omega))
            (by rw [Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective, hQ_deg])
            (by rw [show (β k : ℂ) = Complex.ofRealHom (β k) from rfl, Polynomial.eval_map_apply]; simp [hβ_root k])
          have hfac_k : Q = (Polynomial.X - Polynomial.C (β k)) *
              (∏ j ∈ Finset.univ.erase k, (Polynomial.X - Polynomial.C (β j))) := by
            rw [hQ_prod]; exact (Finset.mul_prod_erase _ _ (Finset.mem_univ k)).symm
          have hdiv_R : Q /ₘ (Polynomial.X - Polynomial.C (β k)) =
              ∏ j ∈ Finset.univ.erase k, (Polynomial.X - Polynomial.C (β j)) := by
            conv_lhs => rw [hfac_k]
            exact Polynomial.mul_divByMonic_cancel_left _ (Polynomial.monic_X_sub_C _)
          have hdiv_map : (Q.map Complex.ofRealHom) /ₘ (Polynomial.X - Polynomial.C (β k : ℂ)) =
              (Q /ₘ (Polynomial.X - Polynomial.C (β k))).map Complex.ofRealHom := by
            rw [hdiv_R]
            conv_lhs => rw [hfac_k, Polynomial.map_mul]
            simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Complex.ofRealHom_eq_coe]
            exact Polynomial.mul_divByMonic_cancel_left _ (Polynomial.monic_X_sub_C _)
          have hpt := bd.le_smithNormC 0 ((Q.map Complex.ofRealHom) /ₘ (Polynomial.X - Polynomial.C (β k : ℂ))) hx
          rw [pow_zero, one_mul, hdiv_map, show (x : ℂ) = Complex.ofRealHom x from rfl,
            Polynomial.eval_map_apply, Complex.ofRealHom_eq_coe] at hpt
          simp only [Complex.norm_real, Real.norm_eq_abs] at hpt
          simp only [Nat.cast_zero, max_eq_right (Nat.cast_nonneg (D * r))] at hm
          rw [hdiv_map] at hm
          exact (hpt.trans hm).trans (mul_le_mul_of_nonneg_left hQ_s0 (by positivity))
      _ = ((D * r : ℕ) : ℝ) * (Cmk * (2 * ((D * r : ℕ) : ℝ)) ^ 4 * (M_Q * (r : ℝ) ^ (2 * D) * κ ^ (D * r))) := by
          simp
      _ = M_Qp * (r : ℝ) ^ (2 * D + 5) * κ ^ (D * r) := by
          unfold M_Qp; push_cast; ring
  exact ⟨hQ_sup, hQp_sup⟩

private lemma comp_poly_bracket_lb {a b : ℝ} (hab : a < b) (hcap : 4 < b - a)
    {D r C K_Q K_br : ℕ} (hD_pos : 1 ≤ D) (hr2 : 2 ≤ r)
    (hK_br : (8 * (64 * (D : ℝ)) ^ D) / 4 + (b - a) * (8 * (64 * (D : ℝ)) ^ D) / 4 + 1 < (K_br : ℝ))
    (hC_ge1 : K_Q + 2 * D + 5 + K_br ≤ C) (hC_ge2 : K_br ≤ C)
    (Q : ℝ[X]) (xB yB β : Fin (D * r) → ℝ)
    (hB_lt : ∀ k, xB k < yB k)
    (hB_ord : ∀ k1 k2 : Fin (D * r), k1 < k2 → yB k1 ≤ xB k2)
    (hB_in_Ioo : ∀ k : Fin (D * r), xB k ∈ Ioo a b ∧ yB k ∈ Ioo a b)
    (hQ_at_B : ∀ k : Fin (D * r),
      4 * (8 * (64 * (D : ℝ)) ^ D)⁻¹ * ((b - a) / 4) ^ (D * r) ≤ |Q.eval (xB k)| ∧
      4 * (8 * (64 * (D : ℝ)) ^ D)⁻¹ * ((b - a) / 4) ^ (D * r) ≤ |Q.eval (yB k)| ∧
      Q.eval (xB k) * Q.eval (yB k) < 0)
    (hβ_mem : ∀ k, β k ∈ Ioo (xB k) (yB k)) (hβ_root : ∀ k, Q.eval (β k) = 0)
    (hβ_Ioo : ∀ k, β k ∈ Ioo a b)
    (hQ_prod : Q = ∏ k : Fin (D * r), (Polynomial.X - Polynomial.C (β k)))
    (hQp_rC : ∀ x ∈ Icc a b, |Q.derivative.eval x| ≤ (r : ℝ) ^ (K_Q + 2 * D + 5) * ((b - a) / 4) ^ (D * r)) :
    ∀ k : Fin (D * r),
      Icc (β k - ((r : ℝ) ^ C)⁻¹) (β k + ((r : ℝ) ^ C)⁻¹) ⊆ Icc a b ∧
      (∀ j : Fin (D * r), j ≠ k → β j ∉ Icc (β k - ((r : ℝ) ^ C)⁻¹) (β k + ((r : ℝ) ^ C)⁻¹)) ∧
      (∀ w ∈ Icc (β k - ((r : ℝ) ^ C)⁻¹) (β k + ((r : ℝ) ^ C)⁻¹),
        ((C : ℝ)⁻¹ * ((b - a) / 4) ^ (D * r)) * |w - β k| ≤ |Q.eval w|) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  let κ : ℝ := (b - a) / 4
  have hκ_gt1 : 1 < κ := by unfold κ; linarith
  have hκ_pos : 0 < κ := by linarith
  have hr_ge2 : (2 : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hr2
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  let C2 : ℝ := 8 * (64 * (D : ℝ)) ^ D
  have hC2_pos : 0 < C2 := by unfold C2; positivity
  have hC_pos : 0 < C := by omega
  intro k
  have hsub_B : Icc (β k - ((r : ℝ) ^ C)⁻¹) (β k + ((r : ℝ) ^ C)⁻¹) ⊆ Icc (xB k) (yB k) := by
    have hmvt : ∀ u ∈ Icc a b, |Q.eval u| ≤ (r : ℝ) ^ (K_Q + 2 * D + 5) * κ ^ (D * r) * |u - β k| := by
      intro u hu
      have hdiff := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun t : ℝ => Q.eval t) (f' := fun t : ℝ => Q.derivative.eval t)
        (s := Icc a b) (C := (r : ℝ) ^ (K_Q + 2 * D + 5) * κ ^ (D * r))
        (fun t _ => (Q.hasDerivAt t).hasDerivWithinAt)
        (fun t ht => by rw [Real.norm_eq_abs]; exact hQp_rC t ht)
        (convex_Icc a b) (Ioo_subset_Icc_self (hβ_Ioo k)) hu
      rw [hβ_root k, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hdiff
      exact hdiff
    have hdist_le : ((r : ℝ) ^ C)⁻¹ ≤ 4 * C2⁻¹ / (r : ℝ) ^ (K_Q + 2 * D + 5) := by
      have hKbr : C2 / 4 ≤ (r : ℝ) ^ K_br := by
        have hpos_ba : 0 < (b - a) * C2 / 4 := by positivity
        have h1 : C2 / 4 ≤ (K_br : ℝ) := by linarith
        have h2 : (K_br : ℝ) ≤ (r : ℝ) ^ K_br := by exact_mod_cast (Nat.lt_pow_self (by omega : 1 < r) (n := K_br)).le
        exact h1.trans h2
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hC_ge : K_Q + 2 * D + 5 + K_br ≤ C := hC_ge1
      have h1 : (r : ℝ) ^ (K_Q + 2 * D + 5) * (C2 / 4) ≤ (r : ℝ) ^ C := by
        calc (r : ℝ) ^ (K_Q + 2 * D + 5) * (C2 / 4)
            ≤ (r : ℝ) ^ (K_Q + 2 * D + 5) * (r : ℝ) ^ K_br := mul_le_mul_of_nonneg_left hKbr (by positivity)
          _ = (r : ℝ) ^ (K_Q + 2 * D + 5 + K_br) := (pow_add _ _ _).symm
          _ ≤ (r : ℝ) ^ C := pow_le_pow_right₀ (by linarith) hC_ge
      have h2 : 4 * C2⁻¹ * (r : ℝ) ^ C = (r : ℝ) ^ C / (C2 / 4) := by field_simp [hC2_pos.ne']
      rw [one_mul, h2, le_div_iff₀ (by positivity)]
      exact h1
    have hx_dist : ((r : ℝ) ^ C)⁻¹ ≤ β k - xB k := by
      have h1 := (hQ_at_B k).1
      have h2 := hmvt (xB k) (Ioo_subset_Icc_self (hB_in_Ioo k).1)
      rw [abs_of_neg (sub_neg.mpr (hβ_mem k).1), neg_sub] at h2
      have h3 : 4 * C2⁻¹ / (r : ℝ) ^ (K_Q + 2 * D + 5) ≤ β k - xB k := by
        rw [div_le_iff₀ (by positivity)]
        have hmul : (4 * C2⁻¹) * κ ^ (D * r) ≤ (β k - xB k) * (r : ℝ) ^ (K_Q + 2 * D + 5) * κ ^ (D * r) := by linarith
        exact le_of_mul_le_mul_right (by linarith) (pow_pos hκ_pos (D * r))
      exact hdist_le.trans h3
    have hy_dist : ((r : ℝ) ^ C)⁻¹ ≤ yB k - β k := by
      have h1 := (hQ_at_B k).2.1
      have h2 := hmvt (yB k) (Ioo_subset_Icc_self (hB_in_Ioo k).2)
      rw [abs_of_pos (sub_pos.mpr (hβ_mem k).2)] at h2
      have h3 : 4 * C2⁻¹ / (r : ℝ) ^ (K_Q + 2 * D + 5) ≤ yB k - β k := by
        rw [div_le_iff₀ (by positivity)]
        have hmul : (4 * C2⁻¹) * κ ^ (D * r) ≤ (yB k - β k) * (r : ℝ) ^ (K_Q + 2 * D + 5) * κ ^ (D * r) := by linarith
        exact le_of_mul_le_mul_right (by linarith) (pow_pos hκ_pos (D * r))
      exact hdist_le.trans h3
    intro w hw
    exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
  refine ⟨hsub_B.trans (fun w hw => ⟨(hB_in_Ioo k).1.1.le.trans hw.1, hw.2.trans (hB_in_Ioo k).2.2.le⟩), ?_, ?_⟩
  · intro j hj hmem
    have hB := hsub_B hmem
    rcases lt_or_gt_of_ne hj with hlt | hgt
    · have := (hβ_mem j).2.trans_le (hB_ord j k hlt); linarith [hB.1]
    · have := (hB_ord k j hgt).trans_lt (hβ_mem j).1; linarith [hB.2]
  · intro w hw
    have hwB := hsub_B hw
    have hQ_fac : ∀ t : ℝ, |Q.eval t| = |t - β k| * ∏ j ∈ Finset.univ.erase k, |t - β j| := fun t => by
      rw [hQ_prod, Polynomial.eval_prod, Finset.abs_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
      simp
    have havoid : ∀ j ∈ Finset.univ.erase k, β j ∉ Icc (xB k) (yB k) := by
      intro j hj hmem
      have hne := Finset.ne_of_mem_erase hj
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := (hβ_mem j).2.trans_le (hB_ord j k hlt); linarith [hmem.1]
      · have := (hB_ord k j hgt).trans_lt (hβ_mem j).1; linarith [hmem.2]
    have hmin := prod_abs_sub_ge_min_on_Icc (Finset.univ.erase k) β (hB_lt k) hwB havoid
    have hqx_β : 4 * C2⁻¹ / (b - a) * κ ^ (D * r) ≤ ∏ j ∈ Finset.univ.erase k, |xB k - β j| := by
      have h1 := (hQ_at_B k).1
      rw [hQ_fac (xB k)] at h1
      have hd : |xB k - β k| ≤ b - a := by
        rw [abs_of_neg (sub_neg.mpr (hβ_mem k).1)]
        linarith [(hB_in_Ioo k).1.1, (hβ_Ioo k).2]
      have h2 : 4 * C2⁻¹ * κ ^ (D * r) ≤ (b - a) * ∏ j ∈ Finset.univ.erase k, |xB k - β j| :=
        h1.trans (mul_le_mul_of_nonneg_right hd (Finset.prod_nonneg fun _ _ => abs_nonneg _))
      rw [div_mul_eq_mul_div, div_le_iff₀ hba]; linarith
    have hqy_β : 4 * C2⁻¹ / (b - a) * κ ^ (D * r) ≤ ∏ j ∈ Finset.univ.erase k, |yB k - β j| := by
      have h1 := (hQ_at_B k).2.1
      rw [hQ_fac (yB k)] at h1
      have hd : |yB k - β k| ≤ b - a := by
        rw [abs_of_pos (sub_pos.mpr (hβ_mem k).2)]
        linarith [(hB_in_Ioo k).2.2, (hβ_Ioo k).1]
      have h2 : 4 * C2⁻¹ * κ ^ (D * r) ≤ (b - a) * ∏ j ∈ Finset.univ.erase k, |yB k - β j| :=
        h1.trans (mul_le_mul_of_nonneg_right hd (Finset.prod_nonneg fun _ _ => abs_nonneg _))
      rw [div_mul_eq_mul_div, div_le_iff₀ hba]; linarith
    have hC_inv : ((C : ℝ)⁻¹) ≤ 4 * C2⁻¹ / (b - a) := by
      have h1 : (b - a) * C2 / 4 ≤ (C : ℝ) := by
        have hC_ge_Kbr : K_br ≤ C := hC_ge2
        have h2 : (b - a) * C2 / 4 ≤ (K_br : ℝ) := by linarith
        exact h2.trans (Nat.cast_le.mpr hC_ge_Kbr)
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hba]
      have h3 : (b - a) * C2 ≤ 4 * (C : ℝ) := by linarith
      have h4 : (b - a) ≤ (4 * C2⁻¹) * (C : ℝ) := by
        have := mul_le_mul_of_nonneg_right h3 (inv_pos.mpr hC2_pos).le
        field_simp [hC2_pos.ne'] at this ⊢; linarith
      linarith
    rw [hQ_fac w]
    have hQb_ge : (C : ℝ)⁻¹ * κ ^ (D * r) ≤ ∏ j ∈ Finset.univ.erase k, |w - β j| :=
      (mul_le_mul_of_nonneg_right hC_inv (by positivity)).trans ((le_min hqx_β hqy_β).trans hmin)
    calc ((C : ℝ)⁻¹ * κ ^ (D * r)) * |w - β k|
        = |w - β k| * ((C : ℝ)⁻¹ * κ ^ (D * r)) := by ring
      _ ≤ |w - β k| * ∏ j ∈ Finset.univ.erase k, |w - β j| :=
          mul_le_mul_of_nonneg_left hQb_ge (abs_nonneg _)

theorem exists_complementary_poly {a b : ℝ} (bd : BoundedDensityProb a b) (hcap : 4 < b - a) :
    let κ : ℝ := (b - a) / 4
    let D : ℕ := max 1 ⌈64 / (κ - 1)⌉₊
    let C2 : ℝ := 8 * (64 * (D : ℝ)) ^ D
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (r n : ℕ) (P : ℝ[X]),
      C ≤ r → 1 ≤ n → P.Monic → P.natDegree = n →
      ∃ (Q : ℝ[X]) (β : Fin (D * r) → ℝ),
        Q.Monic ∧
        Q.natDegree = D * r ∧
        StrictMono β ∧
        (∀ k, β k ∈ Ioo a b) ∧
        Q = ∏ k : Fin (D * r), (Polynomial.X - Polynomial.C (β k)) ∧
        (∀ k, n + 1 ≤ k → k < n + D * r → ∃ z : ℤ, (Q * P).coeff k = 2 * (z : ℝ)) ∧
        (∀ α : ℝ, P.eval α = 0 → (n : ℝ)⁻¹ * C2⁻¹ * κ ^ (D * r) ≤ |Q.eval α|) ∧
        (∀ x ∈ Icc a b, |Q.eval x| ≤ (r : ℝ) ^ C * κ ^ (D * r)) ∧
        (∀ x ∈ Icc a b, |Q.derivative.eval x| ≤ (r : ℝ) ^ C * κ ^ (D * r)) ∧
        (∀ k : Fin (D * r),
          Icc (β k - ((r : ℝ) ^ C)⁻¹) (β k + ((r : ℝ) ^ C)⁻¹) ⊆ Icc a b ∧
          (∀ j : Fin (D * r), j ≠ k → β j ∉ Icc (β k - ((r : ℝ) ^ C)⁻¹) (β k + ((r : ℝ) ^ C)⁻¹)) ∧
          (∀ w ∈ Icc (β k - ((r : ℝ) ^ C)⁻¹) (β k + ((r : ℝ) ^ C)⁻¹),
            ((C : ℝ)⁻¹ * κ ^ (D * r)) * |w - β k| ≤ |Q.eval w|)) := by
  intro κ D C2
  have hab : a < b := bd.hab
  have hba : 0 < b - a := sub_pos.mpr hab
  have hκ_gt1 : 1 < κ := by unfold κ; linarith
  have hκ_pos : 0 < κ := by linarith
  have hD_pos : 1 ≤ D := le_max_left 1 _
  have hD_real : (1 : ℝ) ≤ (D : ℝ) := Nat.one_le_cast.mpr hD_pos
  have hD_ge : 64 / (κ - 1) ≤ (D : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
  have hC2_pos : 0 < C2 := by unfold C2; positivity
  obtain ⟨Cmk, hCmk_ge1, hmark⟩ := bd.markov_div_root
  obtain ⟨r0, hr0⟩ : ∃ r0 : ℕ, 2 * C2 * κ / (κ - 1) < κ ^ r0 := by
    obtain ⟨r0, hr0⟩ := exists_nat_gt ((2 * C2 * κ / (κ - 1)) / (κ - 1))
    refine ⟨r0, ?_⟩
    have hbern : 1 + (r0 : ℝ) * (κ - 1) ≤ κ ^ r0 := by
      have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ κ - 1 by linarith) r0
      simpa [add_sub_cancel] using h
    have hmul : 2 * C2 * κ / (κ - 1) < (r0 : ℝ) * (κ - 1) :=
      (div_lt_iff₀ (show 0 < κ - 1 by linarith)).mp hr0
    linarith
  let M_Q : ℝ := (5 : ℝ) ^ D + 4 * C2⁻¹
  let M_Qp : ℝ := (D : ℝ) * Cmk * (2 * (D : ℝ)) ^ 4 * M_Q
  obtain ⟨K_Q, hK_Q⟩ := exists_nat_gt (max M_Q M_Qp + 1)
  obtain ⟨K_br, hK_br⟩ := exists_nat_gt (C2 / 4 + (b - a) * C2 / 4 + 1)
  let C : ℕ := max (max r0 2) (K_Q + 2 * D + 6 + K_br)
  have hC_ge2 : 2 ≤ C := (le_max_right r0 2).trans (le_max_left _ _)
  refine ⟨C, hC_ge2, fun r n P hr hn hP_mon hP_deg => ?_⟩
  have hr2 : 2 ≤ r := hC_ge2.trans hr
  have hr_r0 : r0 ≤ r := ((le_max_left r0 2).trans (le_max_left _ _)).trans hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_ge2 : (2 : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hr2
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨T, hT_mon, hT_deg, hT_even, hT_sign, hT_sup⟩ :=
    exists_even_high_coeffs_pow hcap hr2 hD_pos hD_ge P hP_mon hP_deg
  let sft : Fin D → ℝ := fun m => ((2 * (m.val : ℝ) + 1) / (64 * (D : ℝ))) * κ ^ r
  let Q0 : ℝ[X] := ∏ m : Fin D, (T - Polynomial.C (sft m))
  have hQ0_mon : Q0.Monic := Polynomial.monic_prod_of_monic _ _ fun m _ => by
    rw [Polynomial.Monic, sub_eq_add_neg, ← Polynomial.C_neg, add_comm,
      Polynomial.leadingCoeff_add_of_degree_lt]
    · exact hT_mon
    · exact (Polynomial.degree_C_le).trans_lt (by
        rw [Polynomial.degree_eq_natDegree hT_mon.ne_zero, hT_deg]; exact_mod_cast (by omega : 0 < r))
  have hQ0_deg : Q0.natDegree = D * r := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun m _ => by
      rw [Polynomial.Monic, sub_eq_add_neg, ← Polynomial.C_neg, add_comm,
        Polynomial.leadingCoeff_add_of_degree_lt]
      · exact hT_mon
      · exact (Polynomial.degree_C_le).trans_lt (by
          rw [Polynomial.degree_eq_natDegree hT_mon.ne_zero, hT_deg]; exact_mod_cast (by omega : 0 < r))]
    have heach : ∀ m : Fin D, (T - Polynomial.C (sft m)).natDegree = r := fun m => by
      rw [sub_eq_add_neg, ← Polynomial.C_neg, Polynomial.natDegree_add_eq_left_of_natDegree_lt, hT_deg]
      rw [Polynomial.natDegree_C, hT_deg]; omega
    simp [heach]
  let d : ℕ := (D - 1) * r
  have hd_lt : d < Q0.natDegree := by
    rw [hQ0_deg]; unfold d
    have h1 : D * r = (D - 1) * r + r := by
      have : D = (D - 1) + 1 := by omega
      conv_lhs => rw [this, Nat.add_mul, one_mul]
    omega
  have hQ0_hi_even : ∀ k, n + d < k → k < n + D * r → ∃ z : ℤ, (Q0 * P).coeff k = 2 * (z : ℝ) := by
    intro k hk1 hk2
    have hdiff_deg : ((Q0 - T ^ D) * P).natDegree ≤ n + d := by
      have h1 := prod_sub_C_sub_pow_natDegree_le (Finset.univ : Finset (Fin D)) T sft
      rw [Finset.card_univ, Fintype.card_fin, hT_deg] at h1
      calc ((Q0 - T ^ D) * P).natDegree ≤ (Q0 - T ^ D).natDegree + P.natDegree := Polynomial.natDegree_mul_le
        _ ≤ (D - 1) * r + n := Nat.add_le_add h1 hP_deg.le
        _ = n + d := by unfold d; omega
    have hcoeff_eq : (Q0 * P).coeff k = (T ^ D * P).coeff k := by
      have hsub : Q0 * P - T ^ D * P = (Q0 - T ^ D) * P := by ring
      have h0 : (Q0 * P - T ^ D * P).coeff k = 0 := by
        rw [hsub]; exact Polynomial.coeff_eq_zero_of_natDegree_lt (hdiff_deg.trans_lt hk1)
      rw [Polynomial.coeff_sub] at h0; linarith
    rw [hcoeff_eq]
    exact hT_even k (by unfold d at hk1; omega) (by omega)
  obtain ⟨eps, heps_bd, hQ1_mon, hQ1_deg, hQ1_hi, hQ1_lo_even⟩ :=
    exists_even_coeffs_linear hab Q0 P hQ0_mon hd_lt hP_mon hP_deg
  let Q1 : ℝ[X] := Q0 + ∑ j ∈ Finset.Icc 1 d, Polynomial.C (eps j) * chebMonic a b j
  have hQ1_diff : ∀ x ∈ Icc a b, |Q1.eval x - Q0.eval x| ≤ 2 * C2⁻¹ * κ ^ (D * r) := by
    intro x hx
    have hsub : Q1.eval x - Q0.eval x =
        ∑ j ∈ Finset.Icc 1 d, eps j * (chebMonic a b j).eval x := by
      simp only [Q1, Polynomial.eval_add, add_sub_cancel_left, Polynomial.eval_finsetSum,
        Polynomial.eval_mul, Polynomial.eval_C]
    rw [hsub]
    have hsum1 : |∑ j ∈ Finset.Icc 1 d, eps j * (chebMonic a b j).eval x| ≤
        4 * ((κ ^ (d + 1) - 1) / (κ - 1)) := by
      calc |∑ j ∈ Finset.Icc 1 d, eps j * (chebMonic a b j).eval x|
          ≤ ∑ j ∈ Finset.Icc 1 d, |eps j * (chebMonic a b j).eval x| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.Icc 1 d, 4 * κ ^ j := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul, abs_of_nonneg (heps_bd j).1]
            calc eps j * |(chebMonic a b j).eval x|
                ≤ 2 * (2 * κ ^ j) := mul_le_mul (heps_bd j).2 (chebMonic_abs_le hab j hx) (abs_nonneg _) (by norm_num)
              _ = 4 * κ ^ j := by ring
        _ ≤ ∑ j ∈ Finset.range (d + 1), 4 * κ ^ j := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
            intro j hj; simp only [Finset.mem_Icc] at hj; exact Finset.mem_range.mpr (by omega)
        _ = 4 * ∑ j ∈ Finset.range (d + 1), κ ^ j := (Finset.mul_sum _ _ _).symm
        _ = 4 * ((κ ^ (d + 1) - 1) / (κ - 1)) := by rw [geom_sum_eq hκ_gt1.ne']
    have hκ_pow : 2 * C2 * κ / (κ - 1) ≤ κ ^ r :=
      hr0.le.trans (pow_le_pow_right₀ hκ_gt1.le hr_r0)
    have hDR : d + r = D * r := by
      unfold d
      have : D = (D - 1) + 1 := by omega
      conv_rhs => rw [this, Nat.add_mul, one_mul]
    have hmain : 4 * (κ ^ (d + 1) / (κ - 1)) ≤ 2 * C2⁻¹ * κ ^ (D * r) := by
      rw [← hDR, pow_add κ d r, pow_succ κ d]
      have hmul : 2 * C2 * κ ≤ κ ^ r * (κ - 1) := (div_le_iff₀ (show 0 < κ - 1 by linarith)).mp hκ_pow
      rw [← mul_div_assoc, div_le_iff₀ (show 0 < κ - 1 by linarith)]
      have hC2_mul : 2 * C2⁻¹ * (κ ^ d * κ ^ r) * (κ - 1) * C2 = 2 * κ ^ d * (κ ^ r * (κ - 1)) := by
        field_simp [hC2_pos.ne']
      have h1 : 4 * (κ ^ d * κ) * C2 = 2 * κ ^ d * (2 * C2 * κ) := by ring
      have h2 : 2 * κ ^ d * (2 * C2 * κ) ≤ 2 * κ ^ d * (κ ^ r * (κ - 1)) :=
        mul_le_mul_of_nonneg_left hmul (by positivity)
      rw [← h1, ← hC2_mul] at h2
      exact le_of_mul_le_mul_right h2 hC2_pos
    have hle_num : 4 * ((κ ^ (d + 1) - 1) / (κ - 1)) ≤ 4 * (κ ^ (d + 1) / (κ - 1)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) (by linarith)) (by norm_num)
    exact (hsum1.trans hle_num).trans hmain
  let δN : ℝ := 2 * (n : ℝ)⁻¹ * C2⁻¹ * κ ^ (D * r)
  have hδN_pos : 0 < δN := by unfold δN; positivity
  let badIdx : ℝ → Finset (Fin (n + 1)) := fun α =>
    Finset.univ.filter fun k : Fin (n + 1) => |Q1.eval α + (k.val : ℝ) * δN| < (n : ℝ)⁻¹ * C2⁻¹ * κ ^ (D * r)
  have hbad_card1 : ∀ α : ℝ, (badIdx α).card ≤ 1 := by
    intro α
    rw [Finset.card_le_one]
    intro k1 hk1 k2 hk2
    have h1 := (Finset.mem_filter.mp hk1).2
    have h2 := (Finset.mem_filter.mp hk2).2
    by_contra hne
    have hdiff_ge : δN ≤ |(k1.val : ℝ) * δN - (k2.val : ℝ) * δN| := by
      have hnat : (1 : ℝ) ≤ |(k1.val : ℝ) - (k2.val : ℝ)| := by
        have hne_v : k1.val ≠ k2.val := fun h => hne (Fin.ext h)
        rcases lt_or_gt_of_ne hne_v with hlt | hgt
        · rw [abs_of_neg (sub_neg.mpr (Nat.cast_lt.mpr hlt))]
          have : (k1.val : ℝ) + 1 ≤ (k2.val : ℝ) := by exact_mod_cast hlt
          linarith
        · rw [abs_of_pos (sub_pos.mpr (Nat.cast_lt.mpr hgt))]
          have : (k2.val : ℝ) + 1 ≤ (k1.val : ℝ) := by exact_mod_cast hgt
          linarith
      rw [← sub_mul, abs_mul, abs_of_pos hδN_pos]
      nlinarith
    have htri : |(k1.val : ℝ) * δN - (k2.val : ℝ) * δN| ≤
        |Q1.eval α + (k1.val : ℝ) * δN| + |Q1.eval α + (k2.val : ℝ) * δN| := by
      have heq : (k1.val : ℝ) * δN - (k2.val : ℝ) * δN =
          (Q1.eval α + (k1.val : ℝ) * δN) - (Q1.eval α + (k2.val : ℝ) * δN) := by ring
      rw [heq]; exact abs_sub _ _
    have hδeq : δN = (n : ℝ)⁻¹ * C2⁻¹ * κ ^ (D * r) + (n : ℝ)⁻¹ * C2⁻¹ * κ ^ (D * r) := by
      unfold δN; ring
    linarith
  let allBad : Finset (Fin (n + 1)) := P.roots.toFinset.biUnion badIdx
  have hallBad_lt : allBad.card < (Finset.univ : Finset (Fin (n + 1))).card := by
    calc allBad.card ≤ ∑ α ∈ P.roots.toFinset, (badIdx α).card := Finset.card_biUnion_le
      _ ≤ ∑ _α ∈ P.roots.toFinset, 1 := Finset.sum_le_sum fun α _ => hbad_card1 α
      _ = P.roots.toFinset.card := by simp
      _ ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ = n := hP_deg
      _ < n + 1 := Nat.lt_succ_self n
      _ = (Finset.univ : Finset (Fin (n + 1))).card := by simp
  obtain ⟨kN, _, hkN_good⟩ := Finset.exists_mem_notMem_of_card_lt_card hallBad_lt
  let Nval : ℝ := (kN.val : ℝ) * δN
  have hN_nn : 0 ≤ Nval := by unfold Nval; positivity
  have hN_le : Nval ≤ 2 * C2⁻¹ * κ ^ (D * r) := by
    unfold Nval δN
    have hk_le : (kN.val : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp kN.isLt)
    calc (kN.val : ℝ) * (2 * (n : ℝ)⁻¹ * C2⁻¹ * κ ^ (D * r))
        ≤ (n : ℝ) * (2 * (n : ℝ)⁻¹ * C2⁻¹ * κ ^ (D * r)) := mul_le_mul_of_nonneg_right hk_le (by positivity)
      _ = 2 * C2⁻¹ * κ ^ (D * r) := by field_simp [hn_pos.ne']
  let Q : ℝ[X] := Q1 + Polynomial.C Nval
  have hQ_deg : Q.natDegree = D * r := by
    have hlt : (Polynomial.C Nval).natDegree < Q1.natDegree := by
      rw [Polynomial.natDegree_C, hQ1_deg, hQ0_deg]; exact Nat.mul_pos hD_pos (by omega)
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, hQ1_deg, hQ0_deg]
  have hQ_mon : Q.Monic := by
    have hlt : (Polynomial.C Nval).natDegree < Q1.natDegree := by
      rw [Polynomial.natDegree_C, hQ1_deg, hQ0_deg]; exact Nat.mul_pos hD_pos (by omega)
    unfold Q
    rw [Polynomial.Monic, add_comm, Polynomial.leadingCoeff_add_of_degree_lt (Polynomial.degree_lt_degree hlt)]
    exact hQ1_mon
  have hQ_diff : ∀ x ∈ Icc a b, |Q.eval x - Q0.eval x| ≤ 4 * C2⁻¹ * κ ^ (D * r) := by
    intro x hx
    have h1 : Q.eval x - Q0.eval x = (Q1.eval x - Q0.eval x) + Nval := by
      simp only [Q, Polynomial.eval_add, Polynomial.eval_C]; ring
    rw [h1]
    calc |(Q1.eval x - Q0.eval x) + Nval|
        ≤ |Q1.eval x - Q0.eval x| + |Nval| := abs_add_le _ _
      _ ≤ 2 * C2⁻¹ * κ ^ (D * r) + 2 * C2⁻¹ * κ ^ (D * r) :=
          add_le_add (hQ1_diff x hx) (by rw [abs_of_nonneg hN_nn]; exact hN_le)
      _ = 4 * C2⁻¹ * κ ^ (D * r) := by ring
  obtain ⟨xB, yB, β, hB_lt, hB_ord, hB_in_Ioo, hQ_at_B, hβ_mem, hβ_root, hβ_strict, hβ_Ioo, hQ_prod⟩ :=
    comp_poly_brackets_roots hab hcap hD_pos hr2 T Q0 Q rfl hQ0_mon hQ0_deg hT_sign hQ_mon hQ_deg hQ_diff
  obtain ⟨hQ_sup, hQp_sup⟩ :=
    bd.comp_poly_sup_deriv hcap hCmk_ge1 hmark hD_pos hr2 T Q0 Q β rfl hT_sup hQ_diff hQ_deg hβ_root hQ_prod
  have hQ_rC : ∀ x ∈ Icc a b, |Q.eval x| ≤ (r : ℝ) ^ C * κ ^ (D * r) := fun x hx => by
    have hMQ : M_Q ≤ (r : ℝ) ^ K_Q := by
      have h1 : M_Q ≤ (K_Q : ℝ) := (le_max_left M_Q M_Qp).trans (by linarith)
      have h2 : (K_Q : ℝ) ≤ (r : ℝ) ^ K_Q := by exact_mod_cast (Nat.lt_pow_self (by omega : 1 < r) (n := K_Q)).le
      exact h1.trans h2
    have hpow : (r : ℝ) ^ K_Q * (r : ℝ) ^ (2 * D) ≤ (r : ℝ) ^ C := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by linarith) (by unfold C; omega)
    calc |Q.eval x| ≤ M_Q * (r : ℝ) ^ (2 * D) * κ ^ (D * r) := hQ_sup x hx
      _ ≤ (r : ℝ) ^ K_Q * (r : ℝ) ^ (2 * D) * κ ^ (D * r) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMQ (by positivity)) (by positivity)
      _ ≤ (r : ℝ) ^ C * κ ^ (D * r) := mul_le_mul_of_nonneg_right hpow (by positivity)
  have hQp_rC : ∀ x ∈ Icc a b, |Q.derivative.eval x| ≤ (r : ℝ) ^ (K_Q + 2 * D + 5) * κ ^ (D * r) := fun x hx => by
    have hMQp : M_Qp ≤ (r : ℝ) ^ K_Q := by
      have h1 : M_Qp ≤ (K_Q : ℝ) := (le_max_right M_Q M_Qp).trans (by linarith)
      have h2 : (K_Q : ℝ) ≤ (r : ℝ) ^ K_Q := by exact_mod_cast (Nat.lt_pow_self (by omega : 1 < r) (n := K_Q)).le
      exact h1.trans h2
    calc |Q.derivative.eval x| ≤ M_Qp * (r : ℝ) ^ (2 * D + 5) * κ ^ (D * r) := hQp_sup x hx
      _ ≤ (r : ℝ) ^ K_Q * (r : ℝ) ^ (2 * D + 5) * κ ^ (D * r) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMQp (by positivity)) (by positivity)
      _ = (r : ℝ) ^ (K_Q + 2 * D + 5) * κ ^ (D * r) := by rw [← pow_add, add_assoc]
  refine ⟨Q, β, hQ_mon, hQ_deg, hβ_strict, hβ_Ioo, hQ_prod, ?_, ?_, hQ_rC, ?_, ?_⟩
  ·
    intro k hk1 hk2
    have hNP : (Polynomial.C Nval * P).coeff k = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt ((Polynomial.natDegree_C_mul_le _ _).trans_lt (by omega))
    have hQeq : (Q * P).coeff k = (Q1 * P).coeff k := by
      simp only [Q, add_mul, Polynomial.coeff_add, hNP, add_zero]
    rw [hQeq]
    by_cases hkd : k ≤ n + d
    · exact hQ1_lo_even k hk1 hkd
    · rw [hQ1_hi k (by omega)]
      exact hQ0_hi_even k (by omega) hk2
  ·
    intro α hα
    have hα_mem : α ∈ P.roots.toFinset :=
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP_mon.ne_zero).mpr hα)
    have hnot : kN ∉ badIdx α := fun hmem =>
      hkN_good (Finset.mem_biUnion.mpr ⟨α, hα_mem, hmem⟩)
    simp only [badIdx, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
    simpa [Q, Nval, Polynomial.eval_add, Polynomial.eval_C] using hnot
  · intro x hx
    exact (hQp_rC x hx).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by linarith) (by unfold C; omega)) (by positivity))
  · exact comp_poly_bracket_lb hab hcap hD_pos hr2 hK_br (by unfold C; omega) (by unfold C; omega) Q xB yB β hB_lt hB_ord hB_in_Ioo hQ_at_B hβ_mem hβ_root hβ_Ioo hQ_prod hQp_rC


private lemma lemma49_markov_upper {a b : ℝ} (bd : BoundedDensityProb a b) (d_max : ℕ)
    {C12 K_up C k d : ℕ} {Cmk W_max : ℝ} (hCmk_ge1 : 1 ≤ Cmk) (hW_max_pos : 0 < W_max)
    (hk : 2 ≤ k) (hd : d ≤ d_max) (hC_ge : K_up + (C12 + 8) ≤ C)
    (hK_up : Cmk ^ 2 * (2 * ((d_max + 3 : ℕ) : ℝ)) ^ 8 * W_max * (2 : ℝ) ^ C12 * max (b - a) 1 + 1 < (K_up : ℝ))
    (hmark : ∀ (n m : ℕ) (P : ℂ[X]) (α : ℂ), 0 < m → P.natDegree ≤ m → P.eval α = 0 →
      smithNormC bd.meas a b n (P /ₘ (Polynomial.X - Polynomial.C α)) ≤
        Cmk * (2 * (max n m : ℝ)) ^ 4 * smithNormC bd.meas a b n P)
    (hwt_shift : ∀ (k d : ℕ), d ≤ d_max → ∀ x ∈ Icc a b,
      (smithWeight bd.meas x) ^ (k + d) ≤ W_max * (smithWeight bd.meas x) ^ (k + 2))
    (αF : Fin (k + 2) → ℝ) (hαF_ab : ∀ i : Fin (k + 2), a < αF i ∧ αF i ≤ b)
    (hαF_pt : ∀ x ∈ Icc a b,
      (smithWeight bd.meas x) ^ (k + 2) * (∏ i : Fin (k + 2), |x - αF i|) ≤
        ((k + 2 : ℕ) : ℝ) ^ C12 * Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun i : Fin (k + 2) => |x - αF i|))
    (PFull Ptilde : ℝ[X]) (hPFull_eq : PFull = ∏ i : Fin (k + 2), (Polynomial.X - Polynomial.C (αF i)))
    (hP_mon : Ptilde.Monic) (hP_deg : Ptilde.natDegree = k)
    (hFull_fac : PFull = (Polynomial.X - Polynomial.C (αF ⟨0, by omega⟩)) *
      (Polynomial.X - Polynomial.C (αF ⟨k + 1, by omega⟩)) * Ptilde) :
    ∀ x ∈ Icc a b, (smithWeight bd.meas x) ^ (k + d) * |Ptilde.eval x| ≤ (k : ℝ) ^ C := by
  let L : ℝ := max (b - a) 1
  have hba_le_L : b - a ≤ L := le_max_left _ _
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let N : ℕ := k + 2
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
  have hN_le_2k : (N : ℝ) ≤ 2 * (k : ℝ) := by unfold N; push_cast; linarith
  intro x hx
  have hPFull_norm : smithNormC bd.meas a b (k + d) (PFull.map Complex.ofRealHom) ≤ W_max * (N : ℝ) ^ C12 * L := by
    refine bd.smithNormC_le (k + d) _ fun y hy => ?_
    rw [show (y : ℂ) = Complex.ofRealHom y from rfl, Polynomial.eval_map_apply,
      Complex.ofRealHom_eq_coe, Complex.norm_real, Real.norm_eq_abs]
    have hPFull_ev : |PFull.eval y| = ∏ i : Fin N, |y - αF i| := by
      rw [hPFull_eq]; simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Finset.abs_prod]; rfl
    have hρ_le_L : Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun i : Fin N => |y - αF i|) ≤ L := by
      have h1 := Finset.inf'_le (fun i : Fin N => |y - αF i|) (Finset.mem_univ ⟨0, by omega⟩)
      exact h1.trans ((abs_le.mpr ⟨by linarith [hy.1, (hαF_ab ⟨0, by omega⟩).2], by linarith [hy.2, (hαF_ab ⟨0, by omega⟩).1]⟩).trans hba_le_L)
    have hup := hαF_pt y hy
    rw [← hPFull_ev] at hup
    have hwt := hwt_shift k d hd y hy
    calc (smithWeight bd.meas y) ^ (k + d) * |PFull.eval y|
        ≤ (W_max * (smithWeight bd.meas y) ^ (k + 2)) * |PFull.eval y| := mul_le_mul_of_nonneg_right hwt (abs_nonneg _)
      _ = W_max * ((smithWeight bd.meas y) ^ N * |PFull.eval y|) := by unfold N; ring
      _ ≤ W_max * ((N : ℝ) ^ C12 * Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun i : Fin N => |y - αF i|)) :=
          mul_le_mul_of_nonneg_left hup hW_max_pos.le
      _ ≤ W_max * ((N : ℝ) ^ C12 * L) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hρ_le_L (by positivity)) hW_max_pos.le
      _ = W_max * (N : ℝ) ^ C12 * L := by ring
  let P1 : ℝ[X] := (Polynomial.X - Polynomial.C (αF ⟨k + 1, by omega⟩)) * Ptilde
  have hPFull_deg : (PFull.map Complex.ofRealHom).natDegree ≤ N := by
    rw [Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective]
    rw [hPFull_eq]
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)]
    simp [N]
  have hP1_deg : (P1.map Complex.ofRealHom).natDegree ≤ k + 1 := by
    rw [Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective]
    have h1 : P1.natDegree = 1 + k := by
      unfold P1; rw [Polynomial.natDegree_mul (Polynomial.monic_X_sub_C _).ne_zero hP_mon.ne_zero,
        Polynomial.natDegree_X_sub_C, hP_deg]
    omega
  have hdiv1 : (PFull.map Complex.ofRealHom) /ₘ (Polynomial.X - Polynomial.C (αF ⟨0, by omega⟩ : ℂ)) =
      P1.map Complex.ofRealHom := by
    have hmul : PFull.map Complex.ofRealHom = (Polynomial.X - Polynomial.C (αF ⟨0, by omega⟩ : ℂ)) * P1.map Complex.ofRealHom := by
      rw [hFull_fac, mul_assoc]; simp [P1]
    rw [hmul, Polynomial.mul_divByMonic_cancel_left _ (Polynomial.monic_X_sub_C _)]
  have hdiv2 : (P1.map Complex.ofRealHom) /ₘ (Polynomial.X - Polynomial.C (αF ⟨k + 1, by omega⟩ : ℂ)) =
      Ptilde.map Complex.ofRealHom := by
    have hmul : P1.map Complex.ofRealHom = (Polynomial.X - Polynomial.C (αF ⟨k + 1, by omega⟩ : ℂ)) * Ptilde.map Complex.ofRealHom := by
      simp [P1]
    rw [hmul, Polynomial.mul_divByMonic_cancel_left _ (Polynomial.monic_X_sub_C _)]
  have hm1 := hmark (k + d) N (PFull.map Complex.ofRealHom) (αF ⟨0, by omega⟩ : ℂ) (by omega) hPFull_deg
    (by rw [hFull_fac]; simp)
  rw [hdiv1] at hm1
  have hm2 := hmark (k + d) (k + 1) (P1.map Complex.ofRealHom) (αF ⟨k + 1, by omega⟩ : ℂ) (by omega) hP1_deg
    (by simp [P1])
  rw [hdiv2] at hm2
  have hmax1 : (max (k + d) N : ℝ) ≤ ((d_max + 3 : ℕ) : ℝ) * (k : ℝ) := by
    have : max (k + d) N ≤ (d_max + 3) * k := by
      apply max_le
      · have : d ≤ d_max * k := by nlinarith
        have : 1 * k + d_max * k ≤ (d_max + 3) * k := by nlinarith
        omega
      · unfold N; nlinarith
    exact_mod_cast this
  have hmax2 : (max (k + d) (k + 1) : ℝ) ≤ ((d_max + 3 : ℕ) : ℝ) * (k : ℝ) := by
    have : max (k + d) (k + 1) ≤ (d_max + 3) * k := by
      apply max_le <;> nlinarith
    exact_mod_cast this
  have hpt := bd.le_smithNormC (k + d) (Ptilde.map Complex.ofRealHom) hx
  rw [show (x : ℂ) = Complex.ofRealHom x from rfl, Polynomial.eval_map_apply,
    Complex.ofRealHom_eq_coe, Complex.norm_real, Real.norm_eq_abs] at hpt
  have hnorm_Ptilde : smithNormC bd.meas a b (k + d) (Ptilde.map Complex.ofRealHom) ≤
      (Cmk ^ 2 * (2 * ((d_max + 3 : ℕ) : ℝ)) ^ 8 * W_max * (2 : ℝ) ^ C12 * L) * (k : ℝ) ^ (C12 + 8) := by
    have hN_pow : (N : ℝ) ^ C12 ≤ (2 : ℝ) ^ C12 * (k : ℝ) ^ C12 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hN_pos.le hN_le_2k C12
    have hf1 : Cmk * (2 * (max (k + d) N : ℝ)) ^ 4 ≤ Cmk * (2 * ((d_max + 3 : ℕ) : ℝ)) ^ 4 * (k : ℝ) ^ 4 := by
      have h1 : (2 * (max (k + d) N : ℝ)) ^ 4 ≤ (2 * (((d_max + 3 : ℕ) : ℝ) * (k : ℝ))) ^ 4 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 4
      have h2 : (2 * (((d_max + 3 : ℕ) : ℝ) * (k : ℝ))) ^ 4 = (2 * ((d_max + 3 : ℕ) : ℝ)) ^ 4 * (k : ℝ) ^ 4 := by ring
      rw [h2] at h1
      have := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ Cmk)
      linarith
    have hf2 : Cmk * (2 * (max (k + d) (k + 1) : ℝ)) ^ 4 ≤ Cmk * (2 * ((d_max + 3 : ℕ) : ℝ)) ^ 4 * (k : ℝ) ^ 4 := by
      have h1 : (2 * (max (k + d) (k + 1) : ℝ)) ^ 4 ≤ (2 * (((d_max + 3 : ℕ) : ℝ) * (k : ℝ))) ^ 4 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 4
      have h2 : (2 * (((d_max + 3 : ℕ) : ℝ) * (k : ℝ))) ^ 4 = (2 * ((d_max + 3 : ℕ) : ℝ)) ^ 4 * (k : ℝ) ^ 4 := by ring
      rw [h2] at h1
      have := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ Cmk)
      linarith
    have hstep := hm2.trans (mul_le_mul_of_nonneg_left (hm1.trans (mul_le_mul_of_nonneg_left hPFull_norm (by positivity))) (by positivity))
    simp only [Nat.cast_add, Nat.cast_one] at hstep
    have hcomb : (Cmk * (2 * (max (k + d) (k + 1) : ℝ)) ^ 4) * ((Cmk * (2 * (max (k + d) N : ℝ)) ^ 4) * (W_max * (N : ℝ) ^ C12 * L)) ≤
        (Cmk * (2 * ((d_max + 3 : ℕ) : ℝ)) ^ 4 * (k : ℝ) ^ 4) *
          ((Cmk * (2 * ((d_max + 3 : ℕ) : ℝ)) ^ 4 * (k : ℝ) ^ 4) * (W_max * ((2 : ℝ) ^ C12 * (k : ℝ) ^ C12) * L)) := by
      refine mul_le_mul hf2 (mul_le_mul hf1 ?_ (by positivity) (by positivity)) (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN_pow hW_max_pos.le) (by positivity)
    calc smithNormC bd.meas a b (k + d) (Ptilde.map Complex.ofRealHom)
        ≤ (Cmk * (2 * (max (k + d) (k + 1) : ℝ)) ^ 4) * ((Cmk * (2 * (max (k + d) N : ℝ)) ^ 4) * (W_max * (N : ℝ) ^ C12 * L)) := hstep
      _ ≤ (Cmk * (2 * ((d_max + 3 : ℕ) : ℝ)) ^ 4 * (k : ℝ) ^ 4) *
            ((Cmk * (2 * ((d_max + 3 : ℕ) : ℝ)) ^ 4 * (k : ℝ) ^ 4) * (W_max * ((2 : ℝ) ^ C12 * (k : ℝ) ^ C12) * L)) := hcomb
      _ = (Cmk ^ 2 * (2 * ((d_max + 3 : ℕ) : ℝ)) ^ 8 * W_max * (2 : ℝ) ^ C12 * L) * (k : ℝ) ^ (C12 + 8) := by
          rw [pow_add]; ring
  have hK_bd : Cmk ^ 2 * (2 * ((d_max + 3 : ℕ) : ℝ)) ^ 8 * W_max * (2 : ℝ) ^ C12 * L ≤ (k : ℝ) ^ K_up := by
    have h1 : Cmk ^ 2 * (2 * ((d_max + 3 : ℕ) : ℝ)) ^ 8 * W_max * (2 : ℝ) ^ C12 * L ≤ (K_up : ℝ) := by linarith
    have h2 : (K_up : ℝ) ≤ (k : ℝ) ^ K_up := by exact_mod_cast (Nat.lt_pow_self (by omega : 1 < k) (n := K_up)).le
    exact h1.trans h2
  calc (smithWeight bd.meas x) ^ (k + d) * |Ptilde.eval x|
      ≤ (Cmk ^ 2 * (2 * ((d_max + 3 : ℕ) : ℝ)) ^ 8 * W_max * (2 : ℝ) ^ C12 * L) * (k : ℝ) ^ (C12 + 8) := hpt.trans hnorm_Ptilde
    _ ≤ (k : ℝ) ^ K_up * (k : ℝ) ^ (C12 + 8) := mul_le_mul_of_nonneg_right hK_bd (by positivity)
    _ = (k : ℝ) ^ (K_up + (C12 + 8)) := (pow_add _ _ _).symm
    _ ≤ (k : ℝ) ^ C := pow_le_pow_right₀ (by linarith) hC_ge

private lemma lemma49_trace_bound {a b : ℝ} (bd : BoundedDensityProb a b) (ha_pos : 0 < a)
    {k : ℕ} (hk : 2 ≤ k) (αF : Fin (k + 2) → ℝ)
    (hαF_ab : ∀ i : Fin (k + 2), a < αF i ∧ αF i ≤ b)
    (hαF_strict : StrictMono αF)
    (hαF_meas : ∀ i : Fin (k + 2), bd.meas (Icc a (αF i)) = ENNReal.ofReal (((i.val : ℝ) + 1) / ((k + 2 : ℕ) : ℝ))) :
    ∑ i : Fin k, αF ⟨i.val + 1, by omega⟩ ≤ ((k + 2 : ℕ) : ℝ) * ∫ x, x ∂bd.meas := by
  have := bd.isProbabilityMeasure
  let N : ℕ := k + 2
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let α : Fin k → ℝ := fun i => αF ⟨i.val + 1, by omega⟩
  change ∑ i : Fin k, α i ≤ (N : ℝ) * ∫ x, x ∂bd.meas
  let J : Fin k → Set ℝ := fun i => Ioc (αF ⟨i.val + 1, by omega⟩) (αF ⟨i.val + 2, by omega⟩)
  have hJ_meas : ∀ i : Fin k, MeasurableSet (J i) := fun _ => measurableSet_Ioc
  have hJ_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin k)) J := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hxi hxj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hle : αF ⟨i.val + 2, by omega⟩ ≤ αF ⟨j.val + 1, by omega⟩ :=
        hαF_strict.monotone (Fin.mk_le_mk.mpr (by omega))
      linarith [hxi.2, hxj.1]
    · have hle : αF ⟨j.val + 2, by omega⟩ ≤ αF ⟨i.val + 1, by omega⟩ :=
        hαF_strict.monotone (Fin.mk_le_mk.mpr (by omega))
      linarith [hxj.2, hxi.1]
  have hJ_vol : ∀ i : Fin k, bd.meas.real (J i) = 1 / (N : ℝ) := by
    intro i
    have hlt : αF ⟨i.val + 1, by omega⟩ < αF ⟨i.val + 2, by omega⟩ :=
      hαF_strict (Fin.mk_lt_mk.mpr (by omega))
    have ha1 : a ≤ αF ⟨i.val + 1, by omega⟩ := (hαF_ab _).1.le
    have hunion : Icc a (αF ⟨i.val + 1, by omega⟩) ∪ J i = Icc a (αF ⟨i.val + 2, by omega⟩) :=
      Set.Icc_union_Ioc_eq_Icc ha1 hlt.le
    have hdj : Disjoint (Icc a (αF ⟨i.val + 1, by omega⟩)) (J i) := by
      rw [Set.disjoint_left]; intro x h1 h2; linarith [h1.2, h2.1]
    have hadd := measure_union (μ := bd.meas) hdj measurableSet_Ioc
    rw [hunion, hαF_meas ⟨i.val + 1, by omega⟩, hαF_meas ⟨i.val + 2, by omega⟩] at hadd
    have hreal := congrArg ENNReal.toReal hadd
    rw [ENNReal.toReal_add (ENNReal.ofReal_ne_top) (measure_ne_top bd.meas _),
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at hreal
    rw [Measure.real_def]
    have hsub : (((i.val + 2 : ℕ) : ℝ) + 1) / (N : ℝ) - (((i.val + 1 : ℕ) : ℝ) + 1) / (N : ℝ) = 1 / (N : ℝ) := by
      push_cast; field_simp [hN_pos.ne']; ring
    linarith
  have hae_Icc : ∀ᵐ x ∂bd.meas, x ∈ Icc a b := by
    rw [ae_iff]; exact bd.supp_compl
  have hid_int : Integrable (fun x : ℝ => x) bd.meas := by
    exact Integrable.of_bound (continuous_id : Continuous (fun x : ℝ => x)).aestronglyMeasurable
      (max |a| |b|) (hae_Icc.mono fun x hx => by
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith [le_abs_self a, neg_le_abs a, le_abs_self b, neg_le_abs b,
          le_max_left |a| |b|, le_max_right |a| |b|, hx.1, hx.2])
  have heach : ∀ i : Fin k, (1 / (N : ℝ)) * α i ≤ ∫ x in J i, x ∂bd.meas := by
    intro i
    have hconst : (1 / (N : ℝ)) * α i = ∫ _x in J i, α i ∂bd.meas := by
      rw [setIntegral_const, smul_eq_mul, hJ_vol i]
    rw [hconst]
    exact setIntegral_mono_on (integrableOn_const (hs := measure_ne_top bd.meas _))
      hid_int.integrableOn (hJ_meas i) fun x hx => hx.1.le
  have hsum_le : (1 / (N : ℝ)) * ∑ i : Fin k, α i ≤ ∫ x in ⋃ i ∈ (Finset.univ : Finset (Fin k)), J i, x ∂bd.meas := by
    rw [Finset.mul_sum, integral_biUnion_finset Finset.univ (fun i _ => hJ_meas i) hJ_disj (fun i _ => hid_int.integrableOn)]
    exact Finset.sum_le_sum fun i _ => heach i
  have hfull_le : (∫ x in ⋃ i ∈ (Finset.univ : Finset (Fin k)), J i, x ∂bd.meas) ≤ ∫ x, x ∂bd.meas :=
    setIntegral_le_integral hid_int
      (hae_Icc.mono fun x hx => (ha_pos.trans_le hx.1).le)
  have hcomb := hsum_le.trans hfull_le
  rw [one_div, inv_mul_le_iff₀ hN_pos] at hcomb
  simpa [N, mul_comm] using hcomb

theorem lemma49_pruned_approx {a b : ℝ} (bd : BoundedDensityProb a b) (ha_pos : 0 < a) (d_max : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (k d : ℕ) (_hk : 2 ≤ k), d ≤ d_max →
      ∃ (Ptilde : ℝ[X]) (α : Fin k → ℝ),
        Ptilde.Monic ∧
        Ptilde.natDegree = k ∧
        StrictMono α ∧
        (∀ i, α i ∈ Ioo a b) ∧
        Ptilde = ∏ i : Fin k, (Polynomial.X - Polynomial.C (α i)) ∧
        (∀ i : Fin k,
          Icc (α i - ((k : ℝ) ^ C)⁻¹) (α i + ((k : ℝ) ^ C)⁻¹) ⊆ Icc a b ∧
          (∀ j : Fin k, j ≠ i → α j ∉ Icc (α i - ((k : ℝ) ^ C)⁻¹) (α i + ((k : ℝ) ^ C)⁻¹))) ∧
        (∀ x ∈ Icc a b,
          ((k : ℝ) ^ C)⁻¹ * (Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun i : Fin k => |x - α i|)) ≤
            (smithWeight bd.meas x) ^ (k + d) * |Ptilde.eval x|) ∧
        (∀ x ∈ Icc a b, (smithWeight bd.meas x) ^ (k + d) * |Ptilde.eval x| ≤ (k : ℝ) ^ C) ∧
        (∑ i : Fin k, α i ≤ ((k + 2 : ℕ) : ℝ) * ∫ x, x ∂bd.meas) := by
  have hab : a < b := bd.hab
  have hba : 0 < b - a := sub_pos.mpr hab
  have := bd.isProbabilityMeasure
  obtain ⟨C12, h12⟩ := bd.approx_poly_bounds
  obtain ⟨Cmk, hCmk_ge1, hmark⟩ := bd.markov_div_root
  obtain ⟨x_lo, hx_lo, hmin_w⟩ := isCompact_Icc.exists_isMinOn ⟨a, ⟨le_rfl, hab.le⟩⟩ bd.smithWeight_continuous.continuousOn
  obtain ⟨x_hi, hx_hi, hmax_w⟩ := isCompact_Icc.exists_isMaxOn ⟨a, ⟨le_rfl, hab.le⟩⟩ bd.smithWeight_continuous.continuousOn
  let w_lo : ℝ := smithWeight bd.meas x_lo
  let w_hi : ℝ := smithWeight bd.meas x_hi
  have hw_lo_pos : 0 < w_lo := bd.smithWeight_pos x_lo
  have hw_hi_pos : 0 < w_hi := bd.smithWeight_pos x_hi
  have hw_le_hi : ∀ x ∈ Icc a b, smithWeight bd.meas x ≤ w_hi := fun x hx => hmax_w hx
  have hw_ge_lo : ∀ x ∈ Icc a b, w_lo ≤ smithWeight bd.meas x := fun x hx => hmin_w hx
  let W_max : ℝ := max (w_hi ^ d_max) 1 * max (w_lo⁻¹ ^ 2) 1
  let W_min : ℝ := min (w_lo ^ d_max) 1 * min (w_hi⁻¹ ^ 2) 1
  have hW_max_pos : 0 < W_max := by unfold W_max; positivity
  have hW_min_pos : 0 < W_min := by unfold W_min; positivity
  have hwt_shift : ∀ (k d : ℕ), d ≤ d_max → ∀ x ∈ Icc a b,
      W_min * (smithWeight bd.meas x) ^ (k + 2) ≤ (smithWeight bd.meas x) ^ (k + d) ∧
      (smithWeight bd.meas x) ^ (k + d) ≤ W_max * (smithWeight bd.meas x) ^ (k + 2) := by
    intro k d hd x hx
    have hwx_pos : 0 < smithWeight bd.meas x := bd.smithWeight_pos x
    have hlo : w_lo ≤ smithWeight bd.meas x := hw_ge_lo x hx
    have hhi : smithWeight bd.meas x ≤ w_hi := hw_le_hi x hx
    have hd_hi : (smithWeight bd.meas x) ^ d ≤ max (w_hi ^ d_max) 1 := by
      rcases le_total 1 w_hi with h1 | h1
      · calc (smithWeight bd.meas x) ^ d ≤ w_hi ^ d := pow_le_pow_left₀ hwx_pos.le hhi d
          _ ≤ w_hi ^ d_max := pow_le_pow_right₀ h1 hd
          _ ≤ max (w_hi ^ d_max) 1 := le_max_left _ _
      · calc (smithWeight bd.meas x) ^ d ≤ 1 ^ d := pow_le_pow_left₀ hwx_pos.le (hhi.trans h1) d
          _ = 1 := one_pow d
          _ ≤ max (w_hi ^ d_max) 1 := le_max_right _ _
    have hd_lo : min (w_lo ^ d_max) 1 ≤ (smithWeight bd.meas x) ^ d := by
      rcases le_total 1 w_lo with h1 | h1
      · calc min (w_lo ^ d_max) 1 ≤ 1 := min_le_right _ _
          _ = 1 ^ d := (one_pow d).symm
          _ ≤ (smithWeight bd.meas x) ^ d := pow_le_pow_left₀ zero_le_one (h1.trans hlo) d
      · calc min (w_lo ^ d_max) 1 ≤ w_lo ^ d_max := min_le_left _ _
          _ ≤ w_lo ^ d := pow_le_pow_of_le_one hw_lo_pos.le h1 hd
          _ ≤ (smithWeight bd.meas x) ^ d := pow_le_pow_left₀ hw_lo_pos.le hlo d
    have h2_hi : ((smithWeight bd.meas x) ^ 2)⁻¹ ≤ max (w_lo⁻¹ ^ 2) 1 := by
      rw [← inv_pow]
      exact (pow_le_pow_left₀ (inv_pos.mpr hwx_pos).le (inv_anti₀ hw_lo_pos hlo) 2).trans (le_max_left _ _)
    have h2_lo : min (w_hi⁻¹ ^ 2) 1 ≤ ((smithWeight bd.meas x) ^ 2)⁻¹ := by
      rw [← inv_pow]
      exact (min_le_left _ _).trans (pow_le_pow_left₀ (inv_pos.mpr hw_hi_pos).le (inv_anti₀ hwx_pos hhi) 2)
    constructor
    · have hmul : W_min * (smithWeight bd.meas x) ^ 2 ≤ (smithWeight bd.meas x) ^ d := by
        unfold W_min
        have h1 := mul_le_mul hd_lo h2_lo (by positivity) (by positivity)
        have h2 := mul_le_mul_of_nonneg_right h1 (pow_pos hwx_pos 2).le
        rw [mul_assoc (smithWeight bd.meas x ^ d), inv_mul_cancel₀ (pow_pos hwx_pos 2).ne', mul_one] at h2
        exact h2
      rw [pow_add, pow_add]
      calc W_min * ((smithWeight bd.meas x) ^ k * (smithWeight bd.meas x) ^ 2)
          = (smithWeight bd.meas x) ^ k * (W_min * (smithWeight bd.meas x) ^ 2) := by ring
        _ ≤ (smithWeight bd.meas x) ^ k * (smithWeight bd.meas x) ^ d :=
            mul_le_mul_of_nonneg_left hmul (pow_pos hwx_pos k).le
    · have hmul : (smithWeight bd.meas x) ^ d ≤ W_max * (smithWeight bd.meas x) ^ 2 := by
        unfold W_max
        have h1 := mul_le_mul hd_hi h2_hi (by positivity) (by positivity)
        have h2 := mul_le_mul_of_nonneg_right h1 (pow_pos hwx_pos 2).le
        rw [mul_assoc (smithWeight bd.meas x ^ d), inv_mul_cancel₀ (pow_pos hwx_pos 2).ne', mul_one] at h2
        exact h2
      rw [pow_add, pow_add]
      calc (smithWeight bd.meas x) ^ k * (smithWeight bd.meas x) ^ d
          ≤ (smithWeight bd.meas x) ^ k * (W_max * (smithWeight bd.meas x) ^ 2) :=
            mul_le_mul_of_nonneg_left hmul (pow_pos hwx_pos k).le
        _ = W_max * ((smithWeight bd.meas x) ^ k * (smithWeight bd.meas x) ^ 2) := by ring
  let L : ℝ := max (b - a) 1
  have hL_ge1 : 1 ≤ L := le_max_right _ _
  have hba_le_L : b - a ≤ L := le_max_left _ _
  obtain ⟨K_sp, hK_sp⟩ := exists_nat_gt (4 * bd.M + 2)
  obtain ⟨K_up, hK_up⟩ := exists_nat_gt
    (Cmk ^ 2 * (2 * ((d_max + 3 : ℕ) : ℝ)) ^ 8 * W_max * (2 : ℝ) ^ C12 * L + 2)
  obtain ⟨K_lo, hK_lo⟩ := exists_nat_gt (W_min⁻¹ * (2 : ℝ) ^ C12 * L ^ 2 + 2)
  let C : ℕ := max 2 (max (K_sp + 2) (max (K_up + C12 + 8) (K_lo + C12 + 2)))
  have hC_ge2 : 2 ≤ C := le_max_left 2 _
  refine ⟨C, hC_ge2, fun k d hk hd => ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
  let N : ℕ := k + 2
  have hN_ge2 : 2 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_le_2k : (N : ℝ) ≤ 2 * (k : ℝ) := by unfold N; push_cast; linarith
  obtain ⟨αF, hαF_ab, hαF_step, hαF_first, hαF_meas, hαF_pt, _⟩ := h12 N hN_ge2
  have hαF_strict : StrictMono αF := by
    intro i j hij
    have haux : ∀ t : ℕ, ∀ s : ℕ, (hs : s + t < N) → 0 < t → αF ⟨s, by omega⟩ < αF ⟨s + t, hs⟩ := by
      intro t; induction t with
      | zero => intro _ _ h; omega
      | succ t ih =>
        intro s hs _
        have hstep := hαF_step ⟨s + t, by omega⟩ (by dsimp only; omega)
        dsimp only at hstep
        have hpos : (0 : ℝ) < 1 / (bd.M * N) := by have := bd.hM_pos; positivity
        have hstep' : αF ⟨s + t, by omega⟩ + 1 / (bd.M * N) ≤ αF ⟨s + (t + 1), hs⟩ := by
          have hidx : (⟨s + t + 1, by omega⟩ : Fin N) = ⟨s + (t + 1), hs⟩ := Fin.ext (by dsimp only; omega)
          rw [← hidx]; linarith
        rcases Nat.eq_zero_or_pos t with rfl | ht
        · have h0 : (⟨s + 0, by omega⟩ : Fin N) = ⟨s, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [h0] at hstep'
          linarith
        · exact (ih s (by omega) ht).trans (by linarith)
    have hij' : i.val < j.val := hij
    have h := haux (j.val - i.val) i.val (by omega) (by omega)
    convert h using 2; exact Fin.ext (by dsimp only; omega)
  let α : Fin k → ℝ := fun i => αF ⟨i.val + 1, by omega⟩
  let Ptilde : ℝ[X] := ∏ i : Fin k, (Polynomial.X - Polynomial.C (α i))
  let PFull : ℝ[X] := ∏ i : Fin N, (Polynomial.X - Polynomial.C (αF i))
  have hP_mon : Ptilde.Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
  have hP_deg : Ptilde.natDegree = k := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)]
    simp
  have hα_strict : StrictMono α := fun i j hij => hαF_strict (Fin.mk_lt_mk.mpr (by omega))
  have hsp_le : ((k : ℝ) ^ C)⁻¹ ≤ 1 / (bd.M * (N : ℝ)) := by
    have hK : 4 * bd.M ≤ (k : ℝ) ^ K_sp := by
      have h1 : 4 * bd.M ≤ (K_sp : ℝ) := by linarith
      have h2 : (K_sp : ℝ) ≤ (k : ℝ) ^ K_sp := by exact_mod_cast (Nat.lt_pow_self (by omega : 1 < k) (n := K_sp)).le
      exact h1.trans h2
    have hmul : bd.M * (N : ℝ) ≤ (k : ℝ) ^ C := by
      have h1 : bd.M * (N : ℝ) ≤ (4 * bd.M) * (k : ℝ) := by nlinarith [bd.hM_pos, hN_le_2k]
      have h2 : (4 * bd.M) * (k : ℝ) ≤ (k : ℝ) ^ K_sp * (k : ℝ) := mul_le_mul_of_nonneg_right hK hk_pos.le
      have h3 : (k : ℝ) ^ (K_sp + 1) ≤ (k : ℝ) ^ C := pow_le_pow_right₀ (by linarith) (by unfold C; omega)
      rw [← pow_succ] at h2
      exact (h1.trans h2).trans h3
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_left zero_le_one (mul_pos bd.hM_pos hN_pos) hmul
  have hα_Ioo : ∀ i : Fin k, α i ∈ Ioo a b := fun i => by
    have hpos : (0 : ℝ) < 1 / (bd.M * (N : ℝ)) := by have := bd.hM_pos; positivity
    have hgt : a < α i := (hαF_ab ⟨i.val + 1, by omega⟩).1
    have hlt : α i < b := by
      have h1 : α i < αF ⟨N - 1, by omega⟩ := hαF_strict (Fin.mk_lt_mk.mpr (by unfold N; omega))
      exact h1.trans_le (hαF_ab ⟨N - 1, by omega⟩).2
    exact ⟨hgt, hlt⟩
  have hFull_fac : PFull = (Polynomial.X - Polynomial.C (αF ⟨0, by omega⟩)) *
      (Polynomial.X - Polynomial.C (αF ⟨k + 1, by omega⟩)) * Ptilde := by
    unfold PFull Ptilde
    have h1 : ∏ i : Fin N, (Polynomial.X - Polynomial.C (αF i)) =
        ∏ i : Fin (k + 2), (Polynomial.X - Polynomial.C (αF i)) := rfl
    rw [h1, Fin.prod_univ_succ, Fin.prod_univ_castSucc]
    have h0 : (0 : Fin (k + 2)) = ⟨0, by omega⟩ := rfl
    have hL : (Fin.last k).succ = ⟨k + 1, by omega⟩ := Fin.ext (by simp)
    have hmid : ∀ i : Fin k, i.castSucc.succ = ⟨i.val + 1, by omega⟩ := fun i => Fin.ext (by simp)
    simp only [α, h0, hL, hmid]
    ring
  refine ⟨Ptilde, α, hP_mon, hP_deg, hα_strict, hα_Ioo, rfl, ?_, ?_, ?_, ?_⟩
  ·
    have hsp_strict : ((k : ℝ) ^ C)⁻¹ < 1 / (bd.M * (N : ℝ)) := by
      have hK : 4 * bd.M < (k : ℝ) ^ K_sp := by
        have h1' : 4 * bd.M < (K_sp : ℝ) := by linarith
        have h2' : (K_sp : ℝ) ≤ (k : ℝ) ^ K_sp := by
          exact_mod_cast (Nat.lt_pow_self (by omega : 1 < k) (n := K_sp)).le
        exact h1'.trans_le h2'
      have hmul : bd.M * (N : ℝ) < (k : ℝ) ^ C := by
        have h1' : bd.M * (N : ℝ) ≤ (2 * bd.M) * (k : ℝ) := by
          calc bd.M * (N : ℝ) ≤ bd.M * (2 * (k : ℝ)) := mul_le_mul_of_nonneg_left hN_le_2k bd.hM_pos.le
            _ = (2 * bd.M) * (k : ℝ) := by ring
        have h2' : (2 * bd.M) * (k : ℝ) < (4 * bd.M) * (k : ℝ) :=
          mul_lt_mul_of_pos_right (by linarith [bd.hM_pos]) hk_pos
        have h3' : (4 * bd.M) * (k : ℝ) < (k : ℝ) ^ K_sp * (k : ℝ) := mul_lt_mul_of_pos_right hK hk_pos
        have h4' : (k : ℝ) ^ (K_sp + 1) ≤ (k : ℝ) ^ C := pow_le_pow_right₀ (by linarith) (by unfold C; omega)
        rw [← pow_succ] at h3'
        exact ((h1'.trans_lt h2').trans h3').trans_le h4'
      rw [inv_eq_one_div]
      exact one_div_lt_one_div_of_lt (mul_pos bd.hM_pos hN_pos) hmul
    intro i
    have hgap_a : 1 / (bd.M * (N : ℝ)) ≤ α i - a := by
      have h0 : αF ⟨0, by omega⟩ ≤ α i := hαF_strict.monotone (Fin.mk_le_mk.mpr (by omega))
      linarith [hαF_first]
    have hgap_b : 1 / (bd.M * (N : ℝ)) ≤ b - α i := by
      have h1 : α i ≤ αF ⟨k, by omega⟩ := hαF_strict.monotone (Fin.mk_le_mk.mpr (by omega))
      have h2 := hαF_step ⟨k, by omega⟩ (by dsimp only; unfold N; omega)
      dsimp only at h2
      have h3 := (hαF_ab ⟨k + 1, by omega⟩).2
      linarith
    refine ⟨fun w hw => ⟨by linarith [hw.1], by linarith [hw.2]⟩, fun j hj hmem => ?_⟩
    rcases lt_or_gt_of_ne hj with hlt | hgt
    · have h1 : α j ≤ αF ⟨i.val, by omega⟩ := hαF_strict.monotone (Fin.mk_le_mk.mpr (by omega))
      have h2 := hαF_step ⟨i.val, by omega⟩ (by dsimp only; unfold N; omega)
      dsimp only at h2
      linarith [hmem.1]
    · have h1 : αF ⟨i.val + 2, by omega⟩ ≤ α j := hαF_strict.monotone (Fin.mk_le_mk.mpr (by omega))
      have h2 := hαF_step ⟨i.val + 1, by omega⟩ (by dsimp only; unfold N; omega)
      dsimp only at h2
      linarith [hmem.2]
  ·
    intro x hx
    have hpt_main : ∀ y ∈ Icc a b, y ≠ αF ⟨0, by omega⟩ → y ≠ αF ⟨k + 1, by omega⟩ →
        ((k : ℝ) ^ C)⁻¹ * (Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun i : Fin k => |y - α i|)) ≤
          (smithWeight bd.meas y) ^ (k + d) * |Ptilde.eval y| := by
      intro y hy hy0 hyL
      have hfull_lb := (hαF_pt y hy).1
      have hPFull_ev : |PFull.eval y| = ∏ i : Fin N, |y - αF i| := by
        simp [PFull, Polynomial.eval_prod, Finset.abs_prod]
      have hfac_ev : |PFull.eval y| = |y - αF ⟨0, by omega⟩| * |y - αF ⟨k + 1, by omega⟩| * |Ptilde.eval y| := by
        rw [hFull_fac]; simp [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, abs_mul]
      have hd0 : |y - αF ⟨0, by omega⟩| ≤ L :=
        (abs_le.mpr ⟨by linarith [hy.1, (hαF_ab ⟨0, by omega⟩).2], by linarith [hy.2, (hαF_ab ⟨0, by omega⟩).1]⟩).trans hba_le_L
      have hdL : |y - αF ⟨k + 1, by omega⟩| ≤ L :=
        (abs_le.mpr ⟨by linarith [hy.1, (hαF_ab ⟨k + 1, by omega⟩).2], by linarith [hy.2, (hαF_ab ⟨k + 1, by omega⟩).1]⟩).trans hba_le_L
      have hρ_le_L : Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun i : Fin k => |y - α i|) ≤ L := by
        have h1 : Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun i : Fin k => |y - α i|) ≤ |y - α ⟨0, by omega⟩| :=
          Finset.inf'_le _ (Finset.mem_univ _)
        exact h1.trans ((abs_le.mpr ⟨by linarith [hy.1, (hα_Ioo ⟨0, by omega⟩).2], by linarith [hy.2, (hα_Ioo ⟨0, by omega⟩).1]⟩).trans hba_le_L)
      obtain ⟨i0, _, hi0⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun i : Fin N => |y - αF i|)
      have hρF_eq : Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun i : Fin N => |y - αF i|) = |y - αF i0| := hi0
      have hcore : ((N : ℝ) ^ C12)⁻¹ / L ^ 2 *
          Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun i : Fin k => |y - α i|) ≤
          (smithWeight bd.meas y) ^ N * |Ptilde.eval y| := by
        rw [← hPFull_ev, hfac_ev, hρF_eq] at hfull_lb
        by_cases hi0_0 : i0.val = 0
        · have hi0_eq : i0 = ⟨0, by omega⟩ := Fin.ext hi0_0
          rw [hi0_eq] at hfull_lb
          have hpos0 : 0 < |y - αF ⟨0, by omega⟩| := abs_pos.mpr (sub_ne_zero.mpr hy0)
          have h1 : ((N : ℝ) ^ C12)⁻¹ ≤ (smithWeight bd.meas y) ^ N * (|y - αF ⟨k + 1, by omega⟩| * |Ptilde.eval y|) := by
            have : |y - αF ⟨0, by omega⟩| * ((N : ℝ) ^ C12)⁻¹ ≤
                |y - αF ⟨0, by omega⟩| * ((smithWeight bd.meas y) ^ N * (|y - αF ⟨k + 1, by omega⟩| * |Ptilde.eval y|)) := by linarith
            exact le_of_mul_le_mul_left this hpos0
          have h2 : ((N : ℝ) ^ C12)⁻¹ ≤ L * ((smithWeight bd.meas y) ^ N * |Ptilde.eval y|) := by
            have hmul : (smithWeight bd.meas y) ^ N * (|y - αF ⟨k + 1, by omega⟩| * |Ptilde.eval y|) ≤
                L * ((smithWeight bd.meas y) ^ N * |Ptilde.eval y|) := by
              have := mul_le_mul_of_nonneg_right hdL (mul_nonneg (pow_nonneg (bd.smithWeight_pos y).le N) (abs_nonneg (Ptilde.eval y)))
              linarith
            exact h1.trans hmul
          have h3 : ((N : ℝ) ^ C12)⁻¹ / L ≤ (smithWeight bd.meas y) ^ N * |Ptilde.eval y| :=
            (div_le_iff₀ (by positivity : 0 < L)).mpr (by linarith)
          calc ((N : ℝ) ^ C12)⁻¹ / L ^ 2 * Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun i : Fin k => |y - α i|)
              ≤ ((N : ℝ) ^ C12)⁻¹ / L ^ 2 * L := mul_le_mul_of_nonneg_left hρ_le_L (by positivity)
            _ = ((N : ℝ) ^ C12)⁻¹ / L := by field_simp [(by linarith : L ≠ 0)]
            _ ≤ (smithWeight bd.meas y) ^ N * |Ptilde.eval y| := h3
        · by_cases hi0_L : i0.val = k + 1
          · have hi0_eq : i0 = ⟨k + 1, by omega⟩ := Fin.ext hi0_L
            rw [hi0_eq] at hfull_lb
            have hposL : 0 < |y - αF ⟨k + 1, by omega⟩| := abs_pos.mpr (sub_ne_zero.mpr hyL)
            have h1 : ((N : ℝ) ^ C12)⁻¹ ≤ (smithWeight bd.meas y) ^ N * (|y - αF ⟨0, by omega⟩| * |Ptilde.eval y|) := by
              have : |y - αF ⟨k + 1, by omega⟩| * ((N : ℝ) ^ C12)⁻¹ ≤
                  |y - αF ⟨k + 1, by omega⟩| * ((smithWeight bd.meas y) ^ N * (|y - αF ⟨0, by omega⟩| * |Ptilde.eval y|)) := by linarith
              exact le_of_mul_le_mul_left this hposL
            have h2 : ((N : ℝ) ^ C12)⁻¹ ≤ L * ((smithWeight bd.meas y) ^ N * |Ptilde.eval y|) := by
              have hmul : (smithWeight bd.meas y) ^ N * (|y - αF ⟨0, by omega⟩| * |Ptilde.eval y|) ≤
                  L * ((smithWeight bd.meas y) ^ N * |Ptilde.eval y|) := by
                have := mul_le_mul_of_nonneg_right hd0 (mul_nonneg (pow_nonneg (bd.smithWeight_pos y).le N) (abs_nonneg (Ptilde.eval y)))
                linarith
              exact h1.trans hmul
            have h3 : ((N : ℝ) ^ C12)⁻¹ / L ≤ (smithWeight bd.meas y) ^ N * |Ptilde.eval y| :=
              (div_le_iff₀ (by positivity : 0 < L)).mpr (by linarith)
            calc ((N : ℝ) ^ C12)⁻¹ / L ^ 2 * Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun i : Fin k => |y - α i|)
                ≤ ((N : ℝ) ^ C12)⁻¹ / L ^ 2 * L := mul_le_mul_of_nonneg_left hρ_le_L (by positivity)
              _ = ((N : ℝ) ^ C12)⁻¹ / L := by field_simp [(by linarith : L ≠ 0)]
              _ ≤ (smithWeight bd.meas y) ^ N * |Ptilde.eval y| := h3
          · have hi0_in : ∃ j : Fin k, αF i0 = α j :=
              ⟨⟨i0.val - 1, by omega⟩, congrArg αF (Fin.ext (by simp; omega))⟩
            rcases hi0_in with ⟨j, hj⟩
            have hρ_le : Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun i : Fin k => |y - α i|) ≤ |y - αF i0| := by
              rw [hj]; exact Finset.inf'_le _ (Finset.mem_univ j)
            have hprod_le : |y - αF ⟨0, by omega⟩| * |y - αF ⟨k + 1, by omega⟩| ≤ L ^ 2 := by
              rw [sq]; exact mul_le_mul hd0 hdL (abs_nonneg _) (by positivity)
            have h1 : ((N : ℝ) ^ C12)⁻¹ * Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun i : Fin k => |y - α i|) ≤
                L ^ 2 * ((smithWeight bd.meas y) ^ N * |Ptilde.eval y|) := by
              have hle1 : ((N : ℝ) ^ C12)⁻¹ * Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun i : Fin k => |y - α i|) ≤
                  ((N : ℝ) ^ C12)⁻¹ * |y - αF i0| := mul_le_mul_of_nonneg_left hρ_le (by positivity)
              have hle2 : (smithWeight bd.meas y) ^ N * (|y - αF ⟨0, by omega⟩| * |y - αF ⟨k + 1, by omega⟩| * |Ptilde.eval y|) ≤
                  L ^ 2 * ((smithWeight bd.meas y) ^ N * |Ptilde.eval y|) := by
                have := mul_le_mul_of_nonneg_right hprod_le (mul_nonneg (pow_nonneg (bd.smithWeight_pos y).le N) (abs_nonneg (Ptilde.eval y)))
                linarith
              exact (hle1.trans hfull_lb).trans hle2
            rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < L ^ 2)]
            linarith
      have hwt := (hwt_shift k d hd y hy).1
      have hconst : ((k : ℝ) ^ C)⁻¹ ≤ W_min * (((N : ℝ) ^ C12)⁻¹ / L ^ 2) := by
        have hN_pow : (N : ℝ) ^ C12 ≤ (2 : ℝ) ^ C12 * (k : ℝ) ^ C12 := by
          rw [← mul_pow]; exact pow_le_pow_left₀ hN_pos.le hN_le_2k C12
        have hK : W_min⁻¹ * (2 : ℝ) ^ C12 * L ^ 2 ≤ (k : ℝ) ^ K_lo := by
          have h1 : W_min⁻¹ * (2 : ℝ) ^ C12 * L ^ 2 ≤ (K_lo : ℝ) := by linarith
          have h2 : (K_lo : ℝ) ≤ (k : ℝ) ^ K_lo := by exact_mod_cast (Nat.lt_pow_self (by omega : 1 < k) (n := K_lo)).le
          exact h1.trans h2
        have hprod : W_min⁻¹ * (N : ℝ) ^ C12 * L ^ 2 ≤ (k : ℝ) ^ C := by
          calc W_min⁻¹ * (N : ℝ) ^ C12 * L ^ 2
              ≤ W_min⁻¹ * ((2 : ℝ) ^ C12 * (k : ℝ) ^ C12) * L ^ 2 := by
                have := mul_le_mul_of_nonneg_left hN_pow (inv_pos.mpr hW_min_pos).le
                exact mul_le_mul_of_nonneg_right this (by positivity)
            _ = (W_min⁻¹ * (2 : ℝ) ^ C12 * L ^ 2) * (k : ℝ) ^ C12 := by ring
            _ ≤ (k : ℝ) ^ K_lo * (k : ℝ) ^ C12 := mul_le_mul_of_nonneg_right hK (by positivity)
            _ = (k : ℝ) ^ (K_lo + C12) := (pow_add _ _ _).symm
            _ ≤ (k : ℝ) ^ C := pow_le_pow_right₀ (by linarith) (by unfold C; omega)
        have hrew : W_min * (((N : ℝ) ^ C12)⁻¹ / L ^ 2) = (W_min⁻¹ * (N : ℝ) ^ C12 * L ^ 2)⁻¹ := by
          field_simp [hW_min_pos.ne', (by positivity : (N : ℝ) ^ C12 ≠ 0), (by positivity : L ^ 2 ≠ 0)]
        rw [hrew]
        exact inv_anti₀ (by positivity) hprod
      have hρ_nn : 0 ≤ Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun i : Fin k => |y - α i|) := by
        obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun i : Fin k => |y - α i|)
        rw [hi]; exact abs_nonneg _
      calc ((k : ℝ) ^ C)⁻¹ * Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun i : Fin k => |y - α i|)
          ≤ (W_min * (((N : ℝ) ^ C12)⁻¹ / L ^ 2)) * Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun i : Fin k => |y - α i|) :=
            mul_le_mul_of_nonneg_right hconst hρ_nn
        _ = W_min * (((N : ℝ) ^ C12)⁻¹ / L ^ 2 * Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun i : Fin k => |y - α i|)) := by ring
        _ ≤ W_min * ((smithWeight bd.meas y) ^ N * |Ptilde.eval y|) := mul_le_mul_of_nonneg_left hcore hW_min_pos.le
        _ = (W_min * (smithWeight bd.meas y) ^ (k + 2)) * |Ptilde.eval y| := by unfold N; ring
        _ ≤ (smithWeight bd.meas y) ^ (k + d) * |Ptilde.eval y| := mul_le_mul_of_nonneg_right hwt (abs_nonneg _)
    have hcont_lhs : Continuous (fun y : ℝ =>
        ((k : ℝ) ^ C)⁻¹ * Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun i : Fin k => |y - α i|)) := by
      apply continuous_const.mul
      have haux : ∀ (s : Finset (Fin k)) (hs : s.Nonempty), Continuous (fun y : ℝ => s.inf' hs (fun i => |y - α i|)) := by
        intro s; induction s using Finset.induction_on with
        | empty => intro hs; exact (Finset.not_nonempty_empty hs).elim
        | insert i s hi ih =>
          intro _
          by_cases hs : s.Nonempty
          · simp only [Finset.inf'_insert hs]; exact ((continuous_id.sub continuous_const).abs).min (ih hs)
          · have hse : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
            subst hse
            simpa using (continuous_id.sub continuous_const).abs
      exact haux Finset.univ ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hcont_rhs : Continuous (fun y : ℝ => (smithWeight bd.meas y) ^ (k + d) * |Ptilde.eval y|) :=
      (bd.smithWeight_continuous.pow (k + d)).mul Ptilde.continuous.abs
    have hx_cl : x ∈ closure (Icc a b \ ({αF ⟨0, by omega⟩, αF ⟨k + 1, by omega⟩} : Set ℝ)) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      let δs : ℝ := min (ε / 2) ((b - a) / 2)
      have hδs_pos : 0 < δs := lt_min (half_pos hε) (half_pos hba)
      let lo : ℝ := if x + δs ≤ b then x else x - δs
      have hlo_Icc : Icc lo (lo + δs) ⊆ Icc a b := by
        intro y hy; unfold lo at hy
        split_ifs at hy with h
        · exact ⟨hx.1.trans hy.1, hy.2.trans h⟩
        · have h1 : a ≤ x - δs := by unfold δs; linarith [hx.2, min_le_right (ε / 2) ((b - a) / 2)]
          exact ⟨h1.trans hy.1, hy.2.trans (by linarith [hx.2])⟩
      have hdist_all : ∀ y ∈ Icc lo (lo + δs), dist x y < ε := fun y hy => by
        rw [Real.dist_eq]; unfold lo at hy
        split_ifs at hy with h
        · rw [abs_of_nonpos (by linarith [hy.1])]; linarith [hy.2, min_le_left (ε / 2) ((b - a) / 2)]
        · rw [abs_of_nonneg (by linarith [hy.2])]; linarith [hy.1, min_le_left (ε / 2) ((b - a) / 2)]
      let p1 := lo + δs / 4; let p2 := lo + δs / 2; let p3 := lo + 3 * δs / 4
      have hp1 : p1 ∈ Icc lo (lo + δs) := ⟨by unfold p1; linarith, by unfold p1; linarith⟩
      have hp2 : p2 ∈ Icc lo (lo + δs) := ⟨by unfold p2; linarith, by unfold p2; linarith⟩
      have hp3 : p3 ∈ Icc lo (lo + δs) := ⟨by unfold p3; linarith, by unfold p3; linarith⟩
      by_cases h1 : p1 ∉ ({αF ⟨0, by omega⟩, αF ⟨k + 1, by omega⟩} : Set ℝ)
      · exact ⟨p1, ⟨hlo_Icc hp1, h1⟩, hdist_all p1 hp1⟩
      · by_cases h2 : p2 ∉ ({αF ⟨0, by omega⟩, αF ⟨k + 1, by omega⟩} : Set ℝ)
        · exact ⟨p2, ⟨hlo_Icc hp2, h2⟩, hdist_all p2 hp2⟩
        · by_cases h3 : p3 ∉ ({αF ⟨0, by omega⟩, αF ⟨k + 1, by omega⟩} : Set ℝ)
          · exact ⟨p3, ⟨hlo_Icc hp3, h3⟩, hdist_all p3 hp3⟩
          · exfalso
            push Not at h1 h2 h3
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2 h3
            rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
              (unfold p1 p2 p3 at *; linarith)
    have hsub_cl : Icc a b \ ({αF ⟨0, by omega⟩, αF ⟨k + 1, by omega⟩} : Set ℝ) ⊆
        {y | ((k : ℝ) ^ C)⁻¹ * Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun i : Fin k => |y - α i|) ≤
          (smithWeight bd.meas y) ^ (k + d) * |Ptilde.eval y|} :=
      fun y hy => hpt_main y hy.1 (fun h => hy.2 (Or.inl h)) (fun h => hy.2 (Or.inr h))
    exact (isClosed_le hcont_lhs hcont_rhs).closure_subset_iff.mpr hsub_cl hx_cl
  · exact bd.lemma49_markov_upper d_max hCmk_ge1 hW_max_pos hk hd ((by omega : K_up + (C12 + 8) ≤ K_up + C12 + 8).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))) (by linarith [hK_up]) hmark (fun k' d' hd' x hx => (hwt_shift k' d' hd' x hx).2) αF hαF_ab (fun x hx => (hαF_pt x hx).2) PFull Ptilde rfl hP_mon hP_deg hFull_fac
  · exact bd.lemma49_trace_bound ha_pos hk αF hαF_ab hαF_strict hαF_meas

private lemma smith_prop41_pt_lb {a b : ℝ} (bd : BoundedDensityProb a b) (hcap : 4 < b - a)
    {D r n m k d C_comp C49 C0 K_c1 C1 : ℕ}
    (hD_pos : 1 ≤ D) (hC_comp2 : 2 ≤ C_comp) (hC0_eq : C0 = max C_comp C49)
    (hC1_ge : K_c1 + (3 * C0 + 2) ≤ C1)
    (hK_c1 : 9 * (8 * (64 * (D : ℝ)) ^ D + 1) ^ 2 * (C0 + 1 : ℝ) + 4 < (K_c1 : ℝ))
    (hn_ge2 : (2 : ℝ) ≤ (n : ℝ)) (hn_pos : (0 : ℝ) < (n : ℝ)) (hn2 : 2 ≤ n)
    (hk_eq : k = n - D * r) (hDr_ge : m + 1 ≤ D * r) (hDr_le_n : D * r + 2 ≤ n)
    (hr_le_n : r ≤ n) (hr_pos : (0 : ℝ) < (r : ℝ)) (hk_pos : (0 : ℝ) < (k : ℝ))
    (hk_ge2 : 2 ≤ k) (hkd_eq : k + d = n - m)
    (Ptilde Q Pn : ℝ[X]) (hPn_eq : Pn = Ptilde * Q)
    (α : Fin k → ℝ) (β : Fin (D * r) → ℝ) (σ : Equiv.Perm (Fin n)) (γ : Fin n → ℝ)
    (hα_Ioo : ∀ i, α i ∈ Ioo a b) (hPt_prod : Ptilde = ∏ i : Fin k, (Polynomial.X - Polynomial.C (α i)))
    (hPt_lb : ∀ x ∈ Icc a b, ((k : ℝ) ^ C49)⁻¹ * Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun i : Fin k => |x - α i|) ≤ (smithWeight bd.meas x) ^ (k + d) * |Ptilde.eval x|)
    (hQ_avoid : ∀ z : ℝ, Ptilde.eval z = 0 → (k : ℝ)⁻¹ * (8 * (64 * (D : ℝ)) ^ D)⁻¹ * ((b - a) / 4) ^ (D * r) ≤ |Q.eval z|)
    (hQp_sup : ∀ x ∈ Icc a b, |Q.derivative.eval x| ≤ (r : ℝ) ^ C_comp * ((b - a) / 4) ^ (D * r))
    (hβ_iso : ∀ j : Fin (D * r),
      Icc (β j - ((r : ℝ) ^ C_comp)⁻¹) (β j + ((r : ℝ) ^ C_comp)⁻¹) ⊆ Icc a b ∧
      (∀ j' : Fin (D * r), j' ≠ j → β j' ∉ Icc (β j - ((r : ℝ) ^ C_comp)⁻¹) (β j + ((r : ℝ) ^ C_comp)⁻¹)) ∧
      (∀ w ∈ Icc (β j - ((r : ℝ) ^ C_comp)⁻¹) (β j + ((r : ℝ) ^ C_comp)⁻¹),
        ((C_comp : ℝ)⁻¹ * ((b - a) / 4) ^ (D * r)) * |w - β j| ≤ |Q.eval w|))
    (hγ_def : ∀ j : Fin n, γ j = if h : (σ j).val < k then α ⟨(σ j).val, h⟩ else β ⟨(σ j).val - k, by omega⟩)
    (hγ_sep : ∀ i j : Fin n, i ≠ j → 3 * min ((1 / 3 : ℝ) * ((n : ℝ) ^ C0)⁻¹) (min ((1 / 3 : ℝ) * ((n : ℝ) ^ (C0 + 1))⁻¹ * (8 * (64 * (D : ℝ)) ^ D)⁻¹) (1 / (n : ℝ))) ≤ |γ i - γ j|)
    (hγ_bracket_Icc : ∀ j : Fin n,
      γ j - min ((1 / 3 : ℝ) * ((n : ℝ) ^ C0)⁻¹) (min ((1 / 3 : ℝ) * ((n : ℝ) ^ (C0 + 1))⁻¹ * (8 * (64 * (D : ℝ)) ^ D)⁻¹) (1 / (n : ℝ))) ∈ Icc a b ∧
      γ j + min ((1 / 3 : ℝ) * ((n : ℝ) ^ C0)⁻¹) (min ((1 / 3 : ℝ) * ((n : ℝ) ^ (C0 + 1))⁻¹ * (8 * (64 * (D : ℝ)) ^ D)⁻¹) (1 / (n : ℝ))) ∈ Icc a b)
    (hδ_le_rC : 3 * min ((1 / 3 : ℝ) * ((n : ℝ) ^ C0)⁻¹) (min ((1 / 3 : ℝ) * ((n : ℝ) ^ (C0 + 1))⁻¹ * (8 * (64 * (D : ℝ)) ^ D)⁻¹) (1 / (n : ℝ))) ≤ ((r : ℝ) ^ C_comp)⁻¹) :
    let δ : ℝ := min ((1 / 3 : ℝ) * ((n : ℝ) ^ C0)⁻¹) (min ((1 / 3 : ℝ) * ((n : ℝ) ^ (C0 + 1))⁻¹ * (8 * (64 * (D : ℝ)) ^ D)⁻¹) (1 / (n : ℝ)))
    ∀ j : Fin n,
      ((n : ℝ) ^ C1)⁻¹ * ((b - a) / 4) ^ m ≤ (smithWeight bd.meas (γ j - δ)) ^ (n - m) * |Pn.eval (γ j - δ)| ∧
      ((n : ℝ) ^ C1)⁻¹ * ((b - a) / 4) ^ m ≤ (smithWeight bd.meas (γ j + δ)) ^ (n - m) * |Pn.eval (γ j + δ)| := by
  dsimp only
  let κ : ℝ := (b - a) / 4
  have hκ_gt1 : 1 < κ := by unfold κ; linarith
  have hκ_pos : 0 < κ := by linarith
  let C2 : ℝ := 8 * (64 * (D : ℝ)) ^ D
  have hC2_pos : 0 < C2 := by unfold C2; positivity
  have hC0_ge2 : 2 ≤ C0 := hC_comp2.trans (hC0_eq ▸ le_max_left _ _)
  let δ : ℝ := min ((1 / 3 : ℝ) * ((n : ℝ) ^ C0)⁻¹) (min ((1 / 3 : ℝ) * ((n : ℝ) ^ (C0 + 1))⁻¹ * C2⁻¹) (1 / (n : ℝ)))
  have hδ_pos : 0 < δ := by unfold δ; positivity
  have h3δ_le_C2 : 3 * δ ≤ ((n : ℝ) ^ (C0 + 1))⁻¹ * C2⁻¹ := by
    have h : δ ≤ (1 / 3 : ℝ) * ((n : ℝ) ^ (C0 + 1))⁻¹ * C2⁻¹ := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hpt_pm : ∀ (j : Fin n) (x : ℝ), x ∈ Icc a b → |x - γ j| = δ →
      ((n : ℝ) ^ C1)⁻¹ * κ ^ m ≤ (smithWeight bd.meas x) ^ (n - m) * |Pn.eval x| := by
    intro j x hx hx_dist
    have hdist_α : ∀ i : Fin k, δ ≤ |x - α i| := by
      intro i
      let idx : Fin n := ⟨i.val, by omega⟩
      let j' : Fin n := σ.symm idx
      have hγ_eq : γ j' = α i := by rw [hγ_def]; simp [j', idx, i.isLt]
      rw [← hγ_eq]
      by_cases hjj : j' = j
      · rw [hjj, hx_dist]
      · have hsep := hγ_sep j' j hjj
        have htri := abs_sub_abs_le_abs_sub (γ j' - γ j) (x - γ j)
        have hsub : (γ j' - γ j) - (x - γ j) = γ j' - x := by ring
        rw [hsub, abs_sub_comm (γ j') x, hx_dist] at htri
        linarith
    have hPt_x : ((n : ℝ) ^ C0)⁻¹ * δ ≤ (smithWeight bd.meas x) ^ (n - m) * |Ptilde.eval x| := by
      have h1 := hPt_lb x hx
      rw [hkd_eq] at h1
      have hinf_ge : δ ≤ Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun i : Fin k => |x - α i|) :=
        (Finset.le_inf'_iff _ _).mpr fun i _ => hdist_α i
      have hk_inv : ((n : ℝ) ^ C0)⁻¹ ≤ ((k : ℝ) ^ C49)⁻¹ :=
        inv_anti₀ (pow_pos hk_pos C49)
          ((pow_le_pow_left₀ hk_pos.le (Nat.cast_le.mpr (by omega)) C49).trans
            (pow_le_pow_right₀ (by linarith) (hC0_eq ▸ le_max_right _ _)))
      exact (mul_le_mul hk_inv hinf_ge hδ_pos.le (by positivity)).trans h1
    have hQ_x : (C0 : ℝ)⁻¹ * κ ^ (D * r) * δ ≤ |Q.eval x| := by
      rw [hγ_def] at hx_dist
      by_cases h : (σ j).val < k
      · simp only [h, dite_true] at hx_dist
        let i0 : Fin k := ⟨(σ j).val, h⟩
        have hQ_α : (n : ℝ)⁻¹ * C2⁻¹ * κ ^ (D * r) ≤ |Q.eval (α i0)| := by
          have h1 := hQ_avoid (α i0) (by rw [hPt_prod, Polynomial.eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i0) (by simp))
          exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (inv_anti₀ hk_pos (Nat.cast_le.mpr (by omega))) (by positivity)) (by positivity)).trans h1
        have hQp_n : ∀ t ∈ Icc a b, |Q.derivative.eval t| ≤ (n : ℝ) ^ C0 * κ ^ (D * r) := fun t ht =>
          (hQp_sup t ht).trans (mul_le_mul_of_nonneg_right
            ((pow_le_pow_left₀ hr_pos.le (Nat.cast_le.mpr hr_le_n) C_comp).trans
              (pow_le_pow_right₀ (by linarith) (hC0_eq ▸ le_max_left _ _))) (by positivity))
        have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := fun t : ℝ => Q.eval t) (f' := fun t : ℝ => Q.derivative.eval t)
          (s := Icc a b) (C := (n : ℝ) ^ C0 * κ ^ (D * r))
          (fun t _ => (Q.hasDerivAt t).hasDerivWithinAt)
          (fun t ht => by rw [Real.norm_eq_abs]; exact hQp_n t ht)
          (convex_Icc a b) (Ioo_subset_Icc_self (hα_Ioo i0)) hx
        rw [Real.norm_eq_abs, Real.norm_eq_abs, hx_dist] at hmvt
        have htri := abs_sub_abs_le_abs_sub (Q.eval (α i0)) (Q.eval x)
        rw [abs_sub_comm] at htri
        have hlow : (n : ℝ) ^ C0 * κ ^ (D * r) * (2 * δ) ≤ |Q.eval x| := by
          have h3 : (n : ℝ) ^ C0 * (3 * δ) ≤ (n : ℝ)⁻¹ * C2⁻¹ := by
            have h1 := mul_le_mul_of_nonneg_left h3δ_le_C2 (pow_pos hn_pos C0).le
            have hpow : (n : ℝ) ^ C0 * (((n : ℝ) ^ (C0 + 1))⁻¹ * C2⁻¹) = (n : ℝ)⁻¹ * C2⁻¹ := by
              rw [pow_succ, mul_inv]; field_simp [hn_pos.ne']
            linarith
          have h4 : (n : ℝ) ^ C0 * κ ^ (D * r) * (3 * δ) ≤ (n : ℝ)⁻¹ * C2⁻¹ * κ ^ (D * r) := by
            have := mul_le_mul_of_nonneg_right h3 (pow_pos hκ_pos (D * r)).le
            linarith
          linarith
        have hge : (C0 : ℝ)⁻¹ ≤ (n : ℝ) ^ C0 * 2 := by
          have h1 : (C0 : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ C0))
          have h2 : (1 : ℝ) ≤ (n : ℝ) ^ C0 := one_le_pow₀ (by linarith)
          linarith
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hge (pow_pos hκ_pos (D * r)).le) hδ_pos.le
        linarith
      · simp only [h, dite_false] at hx_dist
        let j0 : Fin (D * r) := ⟨(σ j).val - k, by omega⟩
        have hx_in : x ∈ Icc (β j0 - ((r : ℝ) ^ C_comp)⁻¹) (β j0 + ((r : ℝ) ^ C_comp)⁻¹) := by
          have h1 := abs_le.mp hx_dist.le
          exact ⟨by linarith [hδ_le_rC], by linarith [hδ_le_rC]⟩
        have hlb := (hβ_iso j0).2.2 x hx_in
        rw [hx_dist] at hlb
        have hinv : (C0 : ℝ)⁻¹ ≤ (C_comp : ℝ)⁻¹ :=
          inv_anti₀ (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr (hC0_eq ▸ le_max_left _ _))
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hinv (by positivity)) hδ_pos.le).trans hlb
    have hδ_lb : (3 * (C2 + 1) * (n : ℝ) ^ (C0 + 1))⁻¹ ≤ δ := by
      change _ ≤ min ((1 / 3 : ℝ) * ((n : ℝ) ^ C0)⁻¹) (min ((1 / 3 : ℝ) * ((n : ℝ) ^ (C0 + 1))⁻¹ * C2⁻¹) (1 / (n : ℝ)))
      refine le_min ?_ (le_min ?_ ?_)
      · rw [show (1 / 3 : ℝ) * ((n : ℝ) ^ C0)⁻¹ = (3 * (n : ℝ) ^ C0)⁻¹ by ring]
        apply inv_anti₀ (by positivity)
        have h1 : (n : ℝ) ^ C0 ≤ (n : ℝ) ^ (C0 + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ C0)
        have h2 : (3 : ℝ) ≤ 3 * (C2 + 1) := by linarith [hC2_pos]
        exact mul_le_mul h2 h1 (pow_pos hn_pos C0).le (by positivity)
      · rw [show (1 / 3 : ℝ) * ((n : ℝ) ^ (C0 + 1))⁻¹ * C2⁻¹ = (3 * C2 * (n : ℝ) ^ (C0 + 1))⁻¹ by
          field_simp [hC2_pos.ne', (pow_pos hn_pos (C0 + 1)).ne']]
        apply inv_anti₀ (by positivity)
        exact mul_le_mul_of_nonneg_right (by linarith) (pow_pos hn_pos (C0 + 1)).le
      · rw [one_div]
        apply inv_anti₀ hn_pos
        have h1 : (n : ℝ) ≤ (n : ℝ) ^ (C0 + 1) := le_self_pow₀ (by linarith) (by omega)
        nlinarith [hC2_pos]
    have hprod_lb : ((n : ℝ) ^ C0)⁻¹ * (C0 : ℝ)⁻¹ * (3 * (C2 + 1) * (n : ℝ) ^ (C0 + 1))⁻¹ ^ 2 * κ ^ (D * r) ≤
        (smithWeight bd.meas x) ^ (n - m) * |Pn.eval x| := by
      have hPn_ev : |Pn.eval x| = |Ptilde.eval x| * |Q.eval x| := by
        rw [hPn_eq, Polynomial.eval_mul, abs_mul]
      rw [hPn_ev, ← mul_assoc]
      have hmul := mul_le_mul hPt_x hQ_x (by positivity) (mul_nonneg (pow_nonneg (bd.smithWeight_pos x).le _) (abs_nonneg _))
      have hδ2 : (3 * (C2 + 1) * (n : ℝ) ^ (C0 + 1))⁻¹ ^ 2 ≤ δ ^ 2 :=
        pow_le_pow_left₀ (by positivity) hδ_lb 2
      have hstep1 : ((n : ℝ) ^ C0)⁻¹ * (C0 : ℝ)⁻¹ * (3 * (C2 + 1) * (n : ℝ) ^ (C0 + 1))⁻¹ ^ 2 * κ ^ (D * r) ≤
          ((n : ℝ) ^ C0)⁻¹ * δ * ((C0 : ℝ)⁻¹ * κ ^ (D * r) * δ) := by
        have : ((n : ℝ) ^ C0)⁻¹ * δ * ((C0 : ℝ)⁻¹ * κ ^ (D * r) * δ) =
            ((n : ℝ) ^ C0)⁻¹ * (C0 : ℝ)⁻¹ * δ ^ 2 * κ ^ (D * r) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ2 (by positivity)) (by positivity)
      exact hstep1.trans hmul
    have hconst : ((n : ℝ) ^ C1)⁻¹ ≤ ((n : ℝ) ^ C0)⁻¹ * (C0 : ℝ)⁻¹ * (3 * (C2 + 1) * (n : ℝ) ^ (C0 + 1))⁻¹ ^ 2 := by
      have hK : 9 * (C2 + 1) ^ 2 * (C0 : ℝ) ≤ (n : ℝ) ^ K_c1 := by
        have h1 : 9 * (C2 + 1) ^ 2 * (C0 : ℝ) ≤ (K_c1 : ℝ) := by nlinarith [hC2_pos]
        have h2 : (K_c1 : ℝ) ≤ (n : ℝ) ^ K_c1 := by exact_mod_cast (Nat.lt_pow_self (by omega : 1 < n) (n := K_c1)).le
        exact h1.trans h2
      have hrew : ((n : ℝ) ^ C0)⁻¹ * (C0 : ℝ)⁻¹ * (3 * (C2 + 1) * (n : ℝ) ^ (C0 + 1))⁻¹ ^ 2 =
          (9 * (C2 + 1) ^ 2 * (C0 : ℝ) * (n : ℝ) ^ (3 * C0 + 2))⁻¹ := by
        have hC0p : (0 : ℝ) < (C0 : ℝ) := Nat.cast_pos.mpr (by omega)
        have hpow : (n : ℝ) ^ C0 * ((n : ℝ) ^ (C0 + 1)) ^ 2 = (n : ℝ) ^ (3 * C0 + 2) := by
          rw [← pow_mul, ← pow_add]; congr 1; omega
        rw [← hpow]; field_simp [hC0p.ne', hn_pos.ne', (by linarith : C2 + 1 ≠ 0)]; ring
      rw [hrew]
      apply inv_anti₀ (by positivity)
      calc 9 * (C2 + 1) ^ 2 * (C0 : ℝ) * (n : ℝ) ^ (3 * C0 + 2)
          ≤ (n : ℝ) ^ K_c1 * (n : ℝ) ^ (3 * C0 + 2) := mul_le_mul_of_nonneg_right hK (by positivity)
        _ = (n : ℝ) ^ (K_c1 + (3 * C0 + 2)) := (pow_add _ _ _).symm
        _ ≤ (n : ℝ) ^ C1 := pow_le_pow_right₀ (by linarith) hC1_ge
    have hκ_mono : κ ^ m ≤ κ ^ (D * r) := pow_le_pow_right₀ hκ_gt1.le (by omega)
    exact (mul_le_mul hconst hκ_mono (by positivity) (by positivity)).trans hprod_lb
  intro j
  exact ⟨hpt_pm j (γ j - δ) (hγ_bracket_Icc j).1 (by simp [abs_of_pos hδ_pos]),
         hpt_pm j (γ j + δ) (hγ_bracket_Icc j).2 (by simp [abs_of_pos hδ_pos])⟩

private lemma smith_prop41_trace {a b : ℝ} (bd : BoundedDensityProb a b) (ha_pos : 0 < a)
    {D r n k : ℕ} (hk_eq : k = n - D * r) (hDr_le_n : D * r + 2 ≤ n)
    (α : Fin k → ℝ) (β : Fin (D * r) → ℝ) (σ : Equiv.Perm (Fin n)) (γ : Fin n → ℝ)
    (hα_trace : ∑ i : Fin k, α i ≤ ((k + 2 : ℕ) : ℝ) * ∫ x, x ∂bd.meas)
    (hβ_Ioo : ∀ j, β j ∈ Ioo a b)
    (hγ_eq : ∀ j : Fin n, γ j = if h : (σ j).val < k then α ⟨(σ j).val, h⟩ else β ⟨(σ j).val - k, by omega⟩) :
    ∑ j : Fin n, γ j ≤ (n : ℝ) * ∫ x, x ∂bd.meas + ((D * r + 2 : ℕ) : ℝ) * b := by
  let comb : Fin n → ℝ := fun idx => if h : idx.val < k then α ⟨idx.val, h⟩ else β ⟨idx.val - k, by omega⟩
  have hγ_comb : γ = fun j => comb (σ j) := funext hγ_eq
  have hsum_perm : ∑ j : Fin n, γ j = ∑ j : Fin n, comb j := by
    rw [hγ_comb]; exact Equiv.sum_comp σ comb
  have hsum_split : ∑ j : Fin n, comb j = (∑ i : Fin k, α i) + (∑ j : Fin (D * r), β j) := by
    let e : Fin k ⊕ Fin (D * r) ≃ Fin n :=
      (finSumFinEquiv).trans (finCongr (by omega))
    rw [← e.sum_comp, Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp [e, comb, i.isLt]
    · refine Finset.sum_congr rfl fun j _ => ?_
      have hnot : ¬ (k + j.val < k) := by omega
      simp only [e, comb, Equiv.trans_apply, finSumFinEquiv_apply_right, finCongr_apply,
        Fin.val_cast, Fin.val_natAdd, hnot, dite_false]
      congr 1; exact Fin.ext (by simp)
  have hβ_sum : ∑ j : Fin (D * r), β j ≤ ((D * r : ℕ) : ℝ) * b := by
    calc ∑ j : Fin (D * r), β j ≤ ∑ _j : Fin (D * r), b := Finset.sum_le_sum fun j _ => (hβ_Ioo j).2.le
      _ = ((D * r : ℕ) : ℝ) * b := by simp
  have hint_le_b : ∫ x, x ∂bd.meas ≤ b := by
    have := bd.isProbabilityMeasure
    have hid_int : Integrable (fun x : ℝ => x) bd.meas := by
      refine Integrable.of_bound (continuous_id : Continuous (fun x : ℝ => x)).aestronglyMeasurable
        (max |a| |b|) ?_
      filter_upwards [mem_ae_iff.mpr bd.supp_compl] with x hx
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [le_abs_self a, neg_le_abs a, le_abs_self b, neg_le_abs b,
        le_max_left |a| |b|, le_max_right |a| |b|, hx.1, hx.2]
    calc ∫ x, x ∂bd.meas ≤ ∫ _x, b ∂bd.meas := by
          refine integral_mono_ae hid_int (integrable_const b) ?_
          filter_upwards [mem_ae_iff.mpr bd.supp_compl] with x hx
          exact hx.2
      _ = b := by rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
  have hint_nn : 0 ≤ ∫ x, x ∂bd.meas := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [mem_ae_iff.mpr bd.supp_compl] with x hx
    exact (ha_pos.trans_le hx.1).le
  rw [hsum_perm, hsum_split]
  have hk_le : ((k + 2 : ℕ) : ℝ) * ∫ x, x ∂bd.meas ≤ (n : ℝ) * ∫ x, x ∂bd.meas + 2 * b := by
    have hk_r : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega)
    push_cast; nlinarith
  have hDr2 : ((D * r + 2 : ℕ) : ℝ) * b = ((D * r : ℕ) : ℝ) * b + 2 * b := by push_cast; ring
  linarith

theorem smith_prop41 {a b : ℝ} (bd : BoundedDensityProb a b) (ha_pos : 0 < a) (hcap : 4 < b - a)
    {B : ℝ} (hB_pos : 0 < B) :
    let κ : ℝ := (b - a) / 4
    let D : ℕ := max 1 ⌈64 / (κ - 1)⌉₊
    ∃ (C1 N0 : ℕ), 3 ≤ C1 ∧ ∀ n : ℕ, N0 ≤ n →
      let m : ℕ := ⌊B * Real.sqrt (n : ℝ) * Real.log (n : ℝ)⌋₊
      let r : ℕ := ⌈((m + 1 : ℕ) : ℝ) / (D : ℝ)⌉₊
      2 ≤ n - m ∧ m + 1 ≤ D * r ∧ D * r + 2 ≤ n ∧
      ∃ (Pn : ℝ[X]) (γ : Fin n → ℝ) (δ : ℝ),
        Pn.Monic ∧
        Pn.natDegree = n ∧
        StrictMono γ ∧
        (∀ j, γ j ∈ Ioo a b) ∧
        Pn = ∏ j : Fin n, (Polynomial.X - Polynomial.C (γ j)) ∧
        0 < δ ∧ δ ≤ 1 / (n : ℝ) ∧
        (∀ j, γ j - δ ∈ Icc a b ∧ γ j + δ ∈ Icc a b) ∧
        (∀ i j : Fin n, i < j → γ i + δ ≤ γ j - δ) ∧
        (∀ k, n - m ≤ k → k < n → ∃ z : ℤ, Pn.coeff k = 2 * (z : ℝ)) ∧
        (∀ j : Fin n,
          ((n : ℝ) ^ C1)⁻¹ * κ ^ m ≤ (smithWeight bd.meas (γ j - δ)) ^ (n - m) * |Pn.eval (γ j - δ)| ∧
          ((n : ℝ) ^ C1)⁻¹ * κ ^ m ≤ (smithWeight bd.meas (γ j + δ)) ^ (n - m) * |Pn.eval (γ j + δ)|) ∧
        (∑ j : Fin n, γ j ≤ (n : ℝ) * ∫ x, x ∂bd.meas + ((D * r + 2 : ℕ) : ℝ) * b) := by
  intro κ D
  have hab : a < b := bd.hab
  have hκ_gt1 : 1 < κ := by unfold κ; linarith
  have hκ_pos : 0 < κ := by linarith
  have hD_pos : 1 ≤ D := le_max_left 1 _
  have hD_real : (1 : ℝ) ≤ (D : ℝ) := Nat.one_le_cast.mpr hD_pos
  let C2 : ℝ := 8 * (64 * (D : ℝ)) ^ D
  have hC2_pos : 0 < C2 := by unfold C2; positivity
  obtain ⟨C_comp, hC_comp2, hcomp⟩ := bd.exists_complementary_poly hcap
  obtain ⟨C49, hC49_2, h49⟩ := bd.lemma49_pruned_approx ha_pos D
  let C0 : ℕ := max C_comp C49
  have hC0_ge2 : 2 ≤ C0 := hC_comp2.trans (le_max_left _ _)
  have hlog_le_4q : ∀ x : ℝ, 1 ≤ x → Real.log x ≤ 4 * Real.sqrt (Real.sqrt x) := by
    intro x hx
    have hq_pos : 0 < Real.sqrt (Real.sqrt x) := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by linarith))
    have hx_eq : x = (Real.sqrt (Real.sqrt x)) ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg x),
        Real.sq_sqrt (by linarith)]
    conv_lhs => rw [hx_eq, Real.log_pow]
    have h1 := Real.log_le_sub_one_of_pos hq_pos
    push_cast; linarith
  obtain ⟨K_a, hK_a⟩ := exists_nat_gt (((D * C_comp + 4 : ℕ) : ℝ) / B + 2)
  obtain ⟨K_b, hK_b⟩ := exists_nat_gt (8 * B * (D : ℝ) + 4 * (D : ℝ) + 8)
  let N0 : ℕ := max (max 16 (K_a ^ 2)) (K_b ^ 4)
  obtain ⟨K_c1, hK_c1⟩ := exists_nat_gt (9 * (C2 + 1) ^ 2 * (C0 + 1 : ℝ) + 4)
  let C1 : ℕ := max 3 (4 * C0 + 4 + K_c1)
  refine ⟨C1, N0, le_max_left 3 _, fun n hn => ?_⟩
  intro m r
  have hn_ge16 : 16 ≤ n := ((le_max_left 16 _).trans (le_max_left _ _)).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
  have hlogn_ge1 : 1 ≤ Real.log (n : ℝ) := by
    have h1 : Real.exp 1 ≤ (n : ℝ) :=
      Real.exp_one_lt_d9.le.trans (by linarith [show (16 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn_ge16])
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 1) h1
  have hm_ge : D * C_comp + 2 ≤ m := by
    have hsq : (K_a : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [Real.le_sqrt (Nat.cast_nonneg _) hn_pos.le]
      have : K_a ^ 2 ≤ n := ((le_max_right 16 _).trans (le_max_left _ _)).trans hn
      exact_mod_cast this
    have hBmul : ((D * C_comp + 4 : ℕ) : ℝ) ≤ B * Real.sqrt (n : ℝ) * Real.log (n : ℝ) := by
      have h1 : ((D * C_comp + 4 : ℕ) : ℝ) / B < (K_a : ℝ) := by linarith
      have h2 : ((D * C_comp + 4 : ℕ) : ℝ) < (K_a : ℝ) * B := (div_lt_iff₀ hB_pos).mp h1
      have h3 : B * (K_a : ℝ) ≤ B * Real.sqrt (n : ℝ) := mul_le_mul_of_nonneg_left hsq hB_pos.le
      have h4 : B * Real.sqrt (n : ℝ) ≤ B * Real.sqrt (n : ℝ) * Real.log (n : ℝ) :=
        le_mul_of_one_le_right (by positivity) hlogn_ge1
      linarith
    have hfl := Nat.le_floor hBmul
    omega
  have hr_ge_Ccomp : C_comp ≤ r := by
    have h1 : (C_comp : ℝ) ≤ ((m + 1 : ℕ) : ℝ) / (D : ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      have : C_comp * D ≤ m + 1 := by rw [mul_comm]; omega
      exact_mod_cast this
    exact Nat.le_ceil _ |>.trans' (Nat.cast_le.mp (by
      have : (C_comp : ℝ) ≤ (r : ℝ) := h1.trans (Nat.le_ceil _)
      exact this))
  have hm_le_4 : (m : ℝ) ≤ 4 * B * Real.sqrt (n : ℝ) * Real.sqrt (Real.sqrt (n : ℝ)) := by
    have hfl : (m : ℝ) ≤ B * Real.sqrt (n : ℝ) * Real.log (n : ℝ) :=
      Nat.floor_le (by positivity)
    have hl := hlog_le_4q (n : ℝ) (by linarith)
    have hmul := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ B * Real.sqrt (n : ℝ))
    linarith
  have hDr_ge : m + 1 ≤ D * r := by
    have h1 : ((m + 1 : ℕ) : ℝ) / (D : ℝ) ≤ (r : ℝ) := Nat.le_ceil _
    have h2 : ((m + 1 : ℕ) : ℝ) ≤ (D : ℝ) * (r : ℝ) := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < (D : ℝ))).mp h1; linarith
    exact_mod_cast h2
  have hDr_le : D * r ≤ m + D := by
    have h1 : (r : ℝ) < ((m + 1 : ℕ) : ℝ) / (D : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (D : ℝ) * (r : ℝ) < ((m + 1 : ℕ) : ℝ) + (D : ℝ) := by
      have := mul_lt_mul_of_pos_left h1 (by positivity : (0 : ℝ) < (D : ℝ))
      rw [mul_add, mul_div_cancel₀ _ (by positivity : (D : ℝ) ≠ 0), mul_one] at this
      exact this
    have hnat : D * r < m + 1 + D := by exact_mod_cast h2
    omega
  have hDr_half : 2 * (D * r + 2) ≤ n := by
    let q : ℝ := Real.sqrt (Real.sqrt (n : ℝ))
    have hq_pos : 0 < q := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hn_pos)
    have hq_ge : (K_b : ℝ) ≤ q := by
      have h1 : (K_b : ℝ) ^ 4 ≤ (n : ℝ) := by exact_mod_cast ((le_max_right _ _).trans hn)
      have h2 : (K_b : ℝ) ^ 2 ≤ Real.sqrt (n : ℝ) := by
        rw [Real.le_sqrt (by positivity) hn_pos.le]
        calc ((K_b : ℝ) ^ 2) ^ 2 = (K_b : ℝ) ^ 4 := by ring
          _ ≤ (n : ℝ) := h1
      rw [Real.le_sqrt (Nat.cast_nonneg _) (Real.sqrt_nonneg _)]
      exact h2
    have hq4 : q ^ 4 = (n : ℝ) := by
      unfold q; rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hn_pos.le]
    have hsq_eq : Real.sqrt (n : ℝ) = q ^ 2 := by
      unfold q; exact (Real.sq_sqrt (Real.sqrt_nonneg _)).symm
    have hq_ge1 : 1 ≤ q := by
      have hpos : 0 < 8 * B * (D : ℝ) + 4 * (D : ℝ) := by positivity
      have : (2 : ℝ) ≤ (K_b : ℝ) := by linarith
      linarith
    have hDr_r : 2 * ((D * r + 2 : ℕ) : ℝ) ≤ (n : ℝ) := by
      have h1 : ((D * r + 2 : ℕ) : ℝ) ≤ (m : ℝ) + (D : ℝ) + 2 := by exact_mod_cast (show D * r + 2 ≤ m + D + 2 by omega)
      have h2 : 2 * ((D * r + 2 : ℕ) : ℝ) ≤ (8 * B + 2 * (D : ℝ) + 4) * q ^ 3 := by
        have hm' : (m : ℝ) ≤ 4 * B * q ^ 3 := by
          calc (m : ℝ) ≤ 4 * B * Real.sqrt (n : ℝ) * q := hm_le_4
            _ = 4 * B * q ^ 2 * q := by rw [hsq_eq]
            _ = 4 * B * q ^ 3 := by ring
        have hq3 : 1 ≤ q ^ 3 := one_le_pow₀ hq_ge1
        have hD2 : (2 * (D : ℝ) + 4) ≤ (2 * (D : ℝ) + 4) * q ^ 3 :=
          le_mul_of_one_le_right (by positivity) hq3
        calc 2 * ((D * r + 2 : ℕ) : ℝ) ≤ 2 * (m : ℝ) + (2 * (D : ℝ) + 4) := by linarith
          _ ≤ 2 * (4 * B * q ^ 3) + (2 * (D : ℝ) + 4) * q ^ 3 := add_le_add (by linarith) hD2
          _ = (8 * B + 2 * (D : ℝ) + 4) * q ^ 3 := by ring
      have h3 : (8 * B + 2 * (D : ℝ) + 4) ≤ q := by
        have h8B : 8 * B ≤ 8 * B * (D : ℝ) := le_mul_of_one_le_right (by positivity) hD_real
        have hKb_ge : 8 * B + 2 * (D : ℝ) + 4 ≤ (K_b : ℝ) := by linarith
        exact hKb_ge.trans hq_ge
      calc 2 * ((D * r + 2 : ℕ) : ℝ) ≤ (8 * B + 2 * (D : ℝ) + 4) * q ^ 3 := h2
        _ ≤ q * q ^ 3 := mul_le_mul_of_nonneg_right h3 (by positivity)
        _ = q ^ 4 := by ring
        _ = (n : ℝ) := hq4
    exact_mod_cast hDr_r
  have hk_ge2 : 2 ≤ n - D * r := by omega
  have hnm_ge2 : 2 ≤ n - m := by omega
  refine ⟨hnm_ge2, hDr_ge, by omega, ?_⟩
  let k : ℕ := n - D * r
  let d : ℕ := D * r - m
  have hd_le : d ≤ D := by unfold d; omega
  have hkd_eq : k + d = n - m := by unfold k d; omega
  have hk_ge_half : n / 2 ≤ k := by unfold k; omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hDr_le_n : D * r + 2 ≤ n := by omega
  have hr_le_n : r ≤ n := by
    calc r = 1 * r := (one_mul r).symm
      _ ≤ D * r := Nat.mul_le_mul_right r hD_pos
      _ ≤ n := by omega
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨Ptilde, α, hPt_mon, hPt_deg, hα_strict, hα_Ioo, hPt_prod, hα_iso, hPt_lb, _, hα_trace⟩ :=
    h49 k d hk_ge2 hd_le
  obtain ⟨Q, (β : Fin (D * r) → ℝ), hQ_mon, (hQ_deg : Q.natDegree = D * r), hβ_strict, hβ_Ioo,
    hQ_prod, hQP_even, hQ_avoid, _, hQp_sup, hβ_iso⟩ :=
    hcomp r k Ptilde hr_ge_Ccomp (by omega) hPt_mon hPt_deg
  change Q = ∏ j : Fin (D * r), (Polynomial.X - Polynomial.C (β j)) at hQ_prod
  change ∀ j : Fin (D * r),
    Icc (β j - ((r : ℝ) ^ C_comp)⁻¹) (β j + ((r : ℝ) ^ C_comp)⁻¹) ⊆ Icc a b ∧
    (∀ j' : Fin (D * r), j' ≠ j → β j' ∉ Icc (β j - ((r : ℝ) ^ C_comp)⁻¹) (β j + ((r : ℝ) ^ C_comp)⁻¹)) ∧
    (∀ w ∈ Icc (β j - ((r : ℝ) ^ C_comp)⁻¹) (β j + ((r : ℝ) ^ C_comp)⁻¹),
      ((C_comp : ℝ)⁻¹ * κ ^ (D * r)) * |w - β j| ≤ |Q.eval w|) at hβ_iso
  have hQP_even' : ∀ idx, k + 1 ≤ idx → idx < k + D * r → ∃ z : ℤ, (Q * Ptilde).coeff idx = 2 * (z : ℝ) := hQP_even
  let Pn : ℝ[X] := Ptilde * Q
  have hPn_mon : Pn.Monic := hPt_mon.mul hQ_mon
  have hPn_deg : Pn.natDegree = n := by
    rw [Polynomial.natDegree_mul hPt_mon.ne_zero hQ_mon.ne_zero, hPt_deg, hQ_deg]; unfold k; omega
  let δ : ℝ := min ((1 / 3 : ℝ) * ((n : ℝ) ^ C0)⁻¹) (min ((1 / 3 : ℝ) * ((n : ℝ) ^ (C0 + 1))⁻¹ * C2⁻¹) (1 / (n : ℝ)))
  have hδ_pos : 0 < δ := by unfold δ; positivity
  have hδ_le_n : δ ≤ 1 / (n : ℝ) := (min_le_right _ _).trans (min_le_right _ _)
  have h3δ_le_nC0 : 3 * δ ≤ ((n : ℝ) ^ C0)⁻¹ := by
    have : δ ≤ (1 / 3 : ℝ) * ((n : ℝ) ^ C0)⁻¹ := min_le_left _ _
    linarith
  have h3δ_le_C2 : 3 * δ ≤ ((n : ℝ) ^ (C0 + 1))⁻¹ * C2⁻¹ := by
    have : δ ≤ (1 / 3 : ℝ) * ((n : ℝ) ^ (C0 + 1))⁻¹ * C2⁻¹ := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hαβ_sep : ∀ (i : Fin k) (j : Fin (D * r)), 3 * δ ≤ |α i - β j| := by
    intro i j
    have hQ_α : (k : ℝ)⁻¹ * C2⁻¹ * κ ^ (D * r) ≤ |Q.eval (α i)| :=
      hQ_avoid (α i) (by rw [hPt_prod, Polynomial.eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp))
    have hk_le_n : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by unfold k; omega)
    have hQ_α' : (n : ℝ)⁻¹ * C2⁻¹ * κ ^ (D * r) ≤ |Q.eval (α i)| :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (inv_anti₀ hk_pos hk_le_n) (inv_pos.mpr hC2_pos).le)
        (by positivity)).trans hQ_α
    have hQp_n : ∀ x ∈ Icc a b, |Q.derivative.eval x| ≤ (n : ℝ) ^ C0 * κ ^ (D * r) := fun x hx => by
      have h1 := hQp_sup x hx
      have h2 : (r : ℝ) ^ C_comp ≤ (n : ℝ) ^ C0 :=
        (pow_le_pow_left₀ hr_pos.le (Nat.cast_le.mpr hr_le_n) C_comp).trans
          (pow_le_pow_right₀ (by linarith) (le_max_left _ _))
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t : ℝ => Q.eval t) (f' := fun t : ℝ => Q.derivative.eval t)
      (s := Icc a b) (C := (n : ℝ) ^ C0 * κ ^ (D * r))
      (fun t _ => (Q.hasDerivAt t).hasDerivWithinAt)
      (fun t ht => by rw [Real.norm_eq_abs]; exact hQp_n t ht)
      (convex_Icc a b) (Ioo_subset_Icc_self (hβ_Ioo j)) (Ioo_subset_Icc_self (hα_Ioo i))
    have hQ_β0 : Q.eval (β j) = 0 := by
      rw [hQ_prod, Polynomial.eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
    rw [hQ_β0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    have hmul_le : (n : ℝ)⁻¹ * C2⁻¹ * κ ^ (D * r) ≤ (n : ℝ) ^ C0 * κ ^ (D * r) * |α i - β j| := hQ_α'.trans hmvt
    have hdiv : ((n : ℝ) ^ (C0 + 1))⁻¹ * C2⁻¹ ≤ |α i - β j| := by
      have hκ_dr : 0 < κ ^ (D * r) := pow_pos hκ_pos (D * r)
      have h1 : (n : ℝ)⁻¹ * C2⁻¹ ≤ (n : ℝ) ^ C0 * |α i - β j| :=
        le_of_mul_le_mul_right (by linarith) hκ_dr
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr (pow_pos hn_pos C0)).le
      rw [← mul_assoc ((n : ℝ) ^ C0)⁻¹ ((n : ℝ) ^ C0), inv_mul_cancel₀ (pow_pos hn_pos C0).ne', one_mul] at h2
      have hpow : ((n : ℝ) ^ C0)⁻¹ * (n : ℝ)⁻¹ = ((n : ℝ) ^ (C0 + 1))⁻¹ := by
        rw [pow_succ, mul_inv]
      rw [← mul_assoc, hpow] at h2
      exact h2
    exact h3δ_le_C2.trans hdiv
  let comb : Fin n → ℝ := fun idx =>
    if h : idx.val < k then α ⟨idx.val, h⟩ else β ⟨idx.val - k, by unfold k at *; omega⟩
  have hcomb_inj : Function.Injective comb := by
    intro i j hij
    unfold comb at hij
    by_cases hi : i.val < k <;> by_cases hj : j.val < k
    · simp only [hi, hj, dite_true] at hij
      have := hα_strict.injective hij
      exact Fin.ext (by simpa using congrArg Fin.val this)
    · simp only [hi, hj, dite_true, dite_false] at hij
      have hsep := hαβ_sep ⟨i.val, hi⟩ ⟨j.val - k, by unfold k at *; omega⟩
      rw [hij, sub_self, abs_zero] at hsep; linarith
    · simp only [hi, hj, dite_true, dite_false] at hij
      have hsep := hαβ_sep ⟨j.val, hj⟩ ⟨i.val - k, by unfold k at *; omega⟩
      rw [hij, sub_self, abs_zero] at hsep; linarith
    · simp only [hi, hj, dite_false] at hij
      have := hβ_strict.injective hij
      have hval := congrArg Fin.val this
      simp only at hval
      exact Fin.ext (by omega)
  let σ : Equiv.Perm (Fin n) := Tuple.sort comb
  let γ : Fin n → ℝ := fun j => comb (σ j)
  have hγ_strict : StrictMono γ := fun i j hij =>
    lt_of_le_of_ne (Tuple.monotone_sort comb hij.le) (fun h => hij.ne (σ.injective (hcomb_inj h)))
  have hγ_Ioo : ∀ j : Fin n, γ j ∈ Ioo a b := fun j => by
    unfold γ comb; split_ifs with h
    · exact hα_Ioo _
    · exact hβ_Ioo _
  have hQ_ev_all : ∀ i : Fin (D * r), Q.eval (β i) = 0 := fun i => by
    rw [hQ_prod, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hPn_prod : Pn = ∏ j : Fin n, (Polynomial.X - Polynomial.C (γ j)) := by
    refine monic_eq_prod_of_strictMono_roots hPn_mon hPn_deg hγ_strict fun j => ?_
    unfold Pn γ comb; rw [Polynomial.eval_mul]
    split_ifs with h
    · rw [hPt_prod, Polynomial.eval_prod,
        Finset.prod_eq_zero (Finset.mem_univ (⟨(σ j).val, h⟩ : Fin k)) (by simp), zero_mul]
    · rw [hQ_ev_all ⟨(σ j).val - k, by unfold k at *; omega⟩, mul_zero]
  have hδ_le_kC : 3 * δ ≤ ((k : ℝ) ^ C49)⁻¹ := by
    have hk_le : (k : ℝ) ^ C49 ≤ (n : ℝ) ^ C0 :=
      (pow_le_pow_left₀ hk_pos.le (Nat.cast_le.mpr (by unfold k; omega)) C49).trans
        (pow_le_pow_right₀ (by linarith) (le_max_right _ _))
    exact h3δ_le_nC0.trans (inv_anti₀ (pow_pos hk_pos C49) hk_le)
  have hδ_le_rC : 3 * δ ≤ ((r : ℝ) ^ C_comp)⁻¹ := by
    have hr_le : (r : ℝ) ^ C_comp ≤ (n : ℝ) ^ C0 :=
      (pow_le_pow_left₀ hr_pos.le (Nat.cast_le.mpr hr_le_n) C_comp).trans
        (pow_le_pow_right₀ (by linarith) (le_max_left _ _))
    exact h3δ_le_nC0.trans (inv_anti₀ (pow_pos hr_pos C_comp) hr_le)
  have hγ_sep : ∀ i j : Fin n, i ≠ j → 3 * δ ≤ |γ i - γ j| := by
    intro i j hij
    have hne : σ i ≠ σ j := σ.injective.ne hij
    unfold γ comb
    by_cases hi : (σ i).val < k <;> by_cases hj : (σ j).val < k
    · simp only [hi, hj, dite_true]
      have hne_α : (⟨(σ i).val, hi⟩ : Fin k) ≠ ⟨(σ j).val, hj⟩ :=
        fun h => hne (Fin.ext (by simpa using congrArg Fin.val h))
      have hnot := (hα_iso ⟨(σ i).val, hi⟩).2 ⟨(σ j).val, hj⟩ hne_α.symm
      have hgt : ((k : ℝ) ^ C49)⁻¹ < |α ⟨(σ i).val, hi⟩ - α ⟨(σ j).val, hj⟩| := by
        by_contra hle; push Not at hle; rw [abs_le] at hle
        exact hnot ⟨by linarith, by linarith⟩
      exact hδ_le_kC.trans hgt.le
    · simp only [hi, hj, dite_true, dite_false]
      exact hαβ_sep _ _
    · simp only [hi, hj, dite_true, dite_false]
      rw [abs_sub_comm]; exact hαβ_sep _ _
    · simp only [hi, hj, dite_false]
      have hne_β : (⟨(σ i).val - k, by unfold k at *; omega⟩ : Fin (D * r)) ≠ ⟨(σ j).val - k, by unfold k at *; omega⟩ :=
        fun h => hne (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
      have hnot := (hβ_iso ⟨(σ i).val - k, by unfold k at *; omega⟩).2.1 ⟨(σ j).val - k, by unfold k at *; omega⟩ hne_β.symm
      have hgt : ((r : ℝ) ^ C_comp)⁻¹ < |β ⟨(σ i).val - k, by unfold k at *; omega⟩ - β ⟨(σ j).val - k, by unfold k at *; omega⟩| := by
        by_contra hle; push Not at hle; rw [abs_le] at hle
        exact hnot ⟨by linarith, by linarith⟩
      exact hδ_le_rC.trans hgt.le
  have hγ_bracket_Icc : ∀ j : Fin n, γ j - δ ∈ Icc a b ∧ γ j + δ ∈ Icc a b := fun j => by
    unfold γ comb
    split_ifs with h
    · have hsub := (hα_iso ⟨(σ j).val, h⟩).1
      exact ⟨hsub ⟨by linarith, by linarith⟩, hsub ⟨by linarith, by linarith⟩⟩
    · have hsub := (hβ_iso ⟨(σ j).val - k, by unfold k at *; omega⟩).1
      exact ⟨hsub ⟨by linarith, by linarith⟩, hsub ⟨by linarith, by linarith⟩⟩
  refine ⟨Pn, γ, δ, hPn_mon, hPn_deg, hγ_strict, hγ_Ioo, hPn_prod, hδ_pos, hδ_le_n, hγ_bracket_Icc, ?_, ?_, ?_, ?_⟩
  ·
    intro i j hij
    have hsep := hγ_sep i j hij.ne
    have hlt := hγ_strict hij
    rw [abs_of_neg (sub_neg.mpr hlt), neg_sub] at hsep
    linarith
  ·
    intro idx h1 h2
    have hcomm : Pn = Q * Ptilde := mul_comm Ptilde Q
    rw [hcomm]
    exact hQP_even' idx (by unfold k; omega) (by unfold k; omega)
  · exact bd.smith_prop41_pt_lb hcap hD_pos hC_comp2 rfl (by unfold C1; omega) hK_c1 hn_ge2 hn_pos (by omega) rfl hDr_ge hDr_le_n hr_le_n hr_pos hk_pos hk_ge2 hkd_eq Ptilde Q Pn rfl α β σ γ hα_Ioo hPt_prod hPt_lb hQ_avoid hQp_sup hβ_iso (fun _ => rfl) hγ_sep hγ_bracket_Icc hδ_le_rC
  · exact bd.smith_prop41_trace ha_pos rfl hDr_le_n α β σ γ hα_trace hβ_Ioo (fun _ => rfl)


private lemma smith_ub_beat {κ : ℝ} (hκ_gt1 : 1 < κ)
    {C0 C1 n : ℕ} (hC0_pos : 1 ≤ C0) (hn_ge2 : (2 : ℝ) ≤ (n : ℝ)) (hn_pos : (0 : ℝ) < (n : ℝ))
    (hlogn_ge1 : 1 ≤ Real.log (n : ℝ))
    (hKdom_sq : (2 * C0 + C1 + 10 + ⌈Real.log κ⌉₊) ^ 2 ≤ n) :
    let B : ℝ := 4 * (C0 : ℝ) / Real.log κ
    let m : ℕ := ⌊B * Real.sqrt (n : ℝ) * Real.log (n : ℝ)⌋₊
    4 * (n : ℝ) ^ (C0 + C0 * (Nat.sqrt n + 1)) < ((n : ℝ) ^ C1)⁻¹ * κ ^ m := by
  dsimp only
  have hlogκ_pos : 0 < Real.log κ := Real.log_pos hκ_gt1
  let B : ℝ := 4 * (C0 : ℝ) / Real.log κ
  have hB_pos : 0 < B := by unfold B; positivity
  let K_dom : ℕ := 2 * C0 + C1 + 10 + ⌈Real.log κ⌉₊
  let m : ℕ := ⌊B * Real.sqrt (n : ℝ) * Real.log (n : ℝ)⌋₊
  refine lt_of_mul_lt_mul_left ?_ (pow_pos hn_pos C1).le
  rw [← mul_assoc ((n : ℝ) ^ C1) ((n : ℝ) ^ C1)⁻¹, mul_inv_cancel₀ (pow_pos hn_pos C1).ne', one_mul]
  have h4_le : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith [hn_ge2]
  have hsq_nat : (Nat.sqrt n : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) hn_pos.le, sq]
    exact_mod_cast Nat.sqrt_le n
  have hKdom_le : (K_dom : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) hn_pos.le]
    have : K_dom ^ 2 ≤ n := hKdom_sq
    exact_mod_cast this
  have hm_lb : B * Real.sqrt (n : ℝ) * Real.log (n : ℝ) - 1 < (m : ℝ) := by
    have := Nat.lt_floor_add_one (B * Real.sqrt (n : ℝ) * Real.log (n : ℝ)); linarith
  have hlhs_log : Real.log ((n : ℝ) ^ C1 * (4 * (n : ℝ) ^ (C0 + C0 * (Nat.sqrt n + 1)))) ≤
      ((K_dom : ℝ) + (C0 : ℝ) * Real.sqrt (n : ℝ)) * Real.log (n : ℝ) := by
    have h1 : (n : ℝ) ^ C1 * (4 * (n : ℝ) ^ (C0 + C0 * (Nat.sqrt n + 1))) ≤
        (n : ℝ) ^ (C1 + 2 + C0 + C0 * (Nat.sqrt n + 1)) := by
      have : (n : ℝ) ^ (C1 + 2 + C0 + C0 * (Nat.sqrt n + 1)) =
          (n : ℝ) ^ C1 * ((n : ℝ) ^ 2 * (n : ℝ) ^ (C0 + C0 * (Nat.sqrt n + 1))) := by
        simp only [← pow_add]; congr 1; omega
      rw [this]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4_le (by positivity)) (by positivity)
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2
    have hexp : ((C1 + 2 + C0 + C0 * (Nat.sqrt n + 1) : ℕ) : ℝ) ≤ (K_dom : ℝ) + (C0 : ℝ) * Real.sqrt (n : ℝ) := by
      unfold K_dom; push_cast; nlinarith [hsq_nat]
    exact h2.trans (mul_le_mul_of_nonneg_right hexp (by linarith))
  have hrhs_log : ((K_dom : ℝ) + (C0 : ℝ) * Real.sqrt (n : ℝ)) * Real.log (n : ℝ) < Real.log (κ ^ m) := by
    rw [Real.log_pow]
    have hBm : (B * Real.sqrt (n : ℝ) * Real.log (n : ℝ) - 1) * Real.log κ =
        4 * (C0 : ℝ) * Real.sqrt (n : ℝ) * Real.log (n : ℝ) - Real.log κ := by
      unfold B; field_simp [hlogκ_pos.ne']
    have hstep1 : ((K_dom : ℝ) + (C0 : ℝ) * Real.sqrt (n : ℝ)) * Real.log (n : ℝ) ≤
        2 * (C0 : ℝ) * Real.sqrt (n : ℝ) * Real.log (n : ℝ) := by
      have hC0_ge1 : (1 : ℝ) ≤ (C0 : ℝ) := Nat.one_le_cast.mpr hC0_pos
      have h1 : (K_dom : ℝ) ≤ (C0 : ℝ) * Real.sqrt (n : ℝ) :=
        hKdom_le.trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) hC0_ge1)
      have h2 : (K_dom : ℝ) + (C0 : ℝ) * Real.sqrt (n : ℝ) ≤ 2 * (C0 : ℝ) * Real.sqrt (n : ℝ) := by linarith
      exact mul_le_mul_of_nonneg_right h2 (by linarith)
    have hlogκ_lt : Real.log κ < (C0 : ℝ) * Real.sqrt (n : ℝ) * Real.log (n : ℝ) := by
      have h1 : Real.log κ ≤ (⌈Real.log κ⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈Real.log κ⌉₊ : ℝ) < (K_dom : ℝ) := by unfold K_dom; push_cast; linarith
      have hC0_ge1 : (1 : ℝ) ≤ (C0 : ℝ) := Nat.one_le_cast.mpr hC0_pos
      nlinarith [hKdom_le, hlogn_ge1]
    nlinarith [mul_lt_mul_of_pos_right hm_lb hlogκ_pos, hBm]
  exact (Real.log_lt_log_iff (by positivity) (by positivity)).mp (hlhs_log.trans_lt hrhs_log)

private lemma smith_ub_roots_and_trace {a b U : ℝ} (bd : BoundedDensityProb a b)
    (ha_pos : 0 < a) (htrace : ∫ x, x ∂bd.meas < U)
    {D C0 C1 K_tr n r m : ℕ} {B δ : ℝ} (hD_pos : 1 ≤ D) (hB_pos : 0 < B)
    (hn_pos : (0 : ℝ) < (n : ℝ)) (hn_ge2 : (2 : ℝ) ≤ (n : ℝ))
    (hm_def : m = ⌊B * Real.sqrt (n : ℝ) * Real.log (n : ℝ)⌋₊)
    (hr_def : r = ⌈((m + 1 : ℕ) : ℝ) / (D : ℝ)⌉₊)
    (hK_tr : ((4 * B + (D : ℝ) + 4) * b + 2) / (U - ∫ x, x ∂bd.meas) + 2 < (K_tr : ℝ))
    (hKtr_pow4 : K_tr ^ 4 ≤ n)
    (hlog_le_4q : ∀ x : ℝ, 1 ≤ x → Real.log x ≤ 4 * Real.sqrt (Real.sqrt x))
    (Pn : ℝ[X]) (Rn : ℤ[X]) (γ : Fin n → ℝ)
    (hRn_mon : Rn.Monic) (hRn_deg : Rn.natDegree = n)
    (hPn_prod : Pn = ∏ j : Fin n, (Polynomial.X - Polynomial.C (γ j)))
    (hδ_pos : 0 < δ) (hδ_le_n : δ ≤ 1 / (n : ℝ))
    (hγ_Icc : ∀ j : Fin n, γ j - δ ∈ Icc a b ∧ γ j + δ ∈ Icc a b)
    (hγ_disj : ∀ i j : Fin n, i < j → γ i + δ ≤ γ j - δ)
    (hPn_lb : ∀ j : Fin n,
      ((n : ℝ) ^ C1)⁻¹ * ((b - a) / 4) ^ m ≤ (smithWeight bd.meas (γ j - δ)) ^ (n - m) * |Pn.eval (γ j - δ)| ∧
      ((n : ℝ) ^ C1)⁻¹ * ((b - a) / 4) ^ m ≤ (smithWeight bd.meas (γ j + δ)) ^ (n - m) * |Pn.eval (γ j + δ)|)
    (hγ_trace : ∑ j : Fin n, γ j ≤ (n : ℝ) * ∫ x, x ∂bd.meas + ((D * r + 2 : ℕ) : ℝ) * b)
    (hdiff_norm : ∀ x ∈ Icc a b, (smithWeight bd.meas x) ^ (n - m) * |evalR Rn x - Pn.eval x| ≤ 4 * (n : ℝ) ^ (C0 + C0 * (Nat.sqrt n + 1)))
    (hbeat : 4 * (n : ℝ) ^ (C0 + C0 * (Nat.sqrt n + 1)) < ((n : ℝ) ^ C1)⁻¹ * ((b - a) / 4) ^ m) :
    AllRootsPos Rn ∧ traceP Rn ≤ U * (n : ℝ) := by
  have hab : a < b := bd.hab
  let κ : ℝ := (b - a) / 4
  let gap : ℝ := U - ∫ x, x ∂bd.meas
  have hgap_pos : 0 < gap := sub_pos.mpr htrace
  have hex_ρ : ∀ j : Fin n, ∃ ρ ∈ Ioo (γ j - δ) (γ j + δ), evalR Rn ρ = 0 := by
    intro j
    have hPn_opp : Pn.eval (γ j - δ) * Pn.eval (γ j + δ) < 0 := by
      rw [hPn_prod]; simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact prod_opposite_signs_of_brackets (fun i => ⟨by linarith, by linarith⟩) hγ_disj j
    have hsame : ∀ x ∈ Icc a b,
        ((n : ℝ) ^ C1)⁻¹ * κ ^ m ≤ (smithWeight bd.meas x) ^ (n - m) * |Pn.eval x| →
        0 < evalR Rn x * Pn.eval x := by
      intro x hx hlb
      have hdiff := (hdiff_norm x hx).trans_lt (hbeat.trans_le hlb)
      have hlt : |evalR Rn x - Pn.eval x| < |Pn.eval x| :=
        lt_of_mul_lt_mul_left hdiff (pow_pos (bd.smithWeight_pos x) (n - m)).le
      rcases lt_or_gt_of_ne (abs_pos.mp (lt_of_le_of_lt (abs_nonneg _) hlt)) with hneg | hpos
      · rw [abs_of_neg hneg] at hlt
        have : evalR Rn x < 0 := by linarith [(abs_lt.mp hlt).2]
        exact mul_pos_of_neg_of_neg this hneg
      · rw [abs_of_pos hpos] at hlt
        have : 0 < evalR Rn x := by linarith [(abs_lt.mp hlt).1]
        exact mul_pos this hpos
    have hs1 := hsame (γ j - δ) (hγ_Icc j).1 (hPn_lb j).1
    have hs2 := hsame (γ j + δ) (hγ_Icc j).2 (hPn_lb j).2
    have hRn_opp : evalR Rn (γ j - δ) * evalR Rn (γ j + δ) < 0 := by
      have hpos : 0 < (evalR Rn (γ j - δ) * evalR Rn (γ j + δ)) * (Pn.eval (γ j - δ) * Pn.eval (γ j + δ)) := by
        have : (evalR Rn (γ j - δ) * evalR Rn (γ j + δ)) * (Pn.eval (γ j - δ) * Pn.eval (γ j + δ)) =
            (evalR Rn (γ j - δ) * Pn.eval (γ j - δ)) * (evalR Rn (γ j + δ) * Pn.eval (γ j + δ)) := by ring
        rw [this]; exact mul_pos hs1 hs2
      by_contra hge
      push Not at hge
      have hle : (evalR Rn (γ j - δ) * evalR Rn (γ j + δ)) * (Pn.eval (γ j - δ) * Pn.eval (γ j + δ)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hge hPn_opp.le
      linarith
    have hcont_Rn : Continuous (evalR Rn) := (Rn.map (Int.castRingHom ℝ)).continuous
    rcases lt_or_gt_of_ne (left_ne_zero_of_mul hRn_opp.ne) with hxneg | hxpos
    · have hypos : 0 < evalR Rn (γ j + δ) :=
        pos_of_mul_neg_right hRn_opp hxneg.le
      obtain ⟨ρ, hρ_Icc, hρ_eq⟩ := intermediate_value_Icc (by linarith : γ j - δ ≤ γ j + δ)
        hcont_Rn.continuousOn ⟨hxneg.le, hypos.le⟩
      exact ⟨ρ, ⟨lt_of_le_of_ne hρ_Icc.1 (fun h => by rw [← h] at hρ_eq; linarith),
        lt_of_le_of_ne hρ_Icc.2 (fun h => by rw [h] at hρ_eq; linarith)⟩, hρ_eq⟩
    · have hyneg : evalR Rn (γ j + δ) < 0 :=
        neg_of_mul_neg_right hRn_opp hxpos.le
      obtain ⟨ρ, hρ_Icc, hρ_eq⟩ := intermediate_value_Icc' (by linarith : γ j - δ ≤ γ j + δ)
        hcont_Rn.continuousOn ⟨hyneg.le, hxpos.le⟩
      exact ⟨ρ, ⟨lt_of_le_of_ne hρ_Icc.1 (fun h => by rw [← h] at hρ_eq; linarith),
        lt_of_le_of_ne hρ_Icc.2 (fun h => by rw [h] at hρ_eq; linarith)⟩, hρ_eq⟩
  choose ρ hρ_mem hρ_root using hex_ρ
  have hρ_strict : StrictMono ρ := fun i j hij =>
    ((hρ_mem i).2.trans_le (hγ_disj i j hij)).trans (hρ_mem j).1
  have hinj_ρ : Function.Injective (fun j : Fin n => (ρ j : ℂ)) :=
    Complex.ofReal_injective.comp hρ_strict.injective
  let S : Finset ℂ := Finset.univ.image (fun j : Fin n => (ρ j : ℂ))
  have hS_card : S.card = n := by
    unfold S
    rw [Finset.card_image_of_injective _ hinj_ρ, Finset.card_univ, Fintype.card_fin]
  have hS_le : S.val ≤ (toC Rn).roots := by
    rw [Multiset.le_iff_count]
    intro z
    by_cases hz : z ∈ S
    · rw [Multiset.count_eq_one_of_mem S.nodup hz]
      rcases Finset.mem_image.mp hz with ⟨j, _, rfl⟩
      have hevC : (toC Rn).eval (ρ j : ℂ) = 0 := by
        unfold AuxCommon.toC
        have hcomp : Int.castRingHom ℂ = Complex.ofRealHom.comp (Int.castRingHom ℝ) := by ext; simp
        rw [hcomp, ← Polynomial.map_map, show (ρ j : ℂ) = Complex.ofRealHom (ρ j) from rfl,
          Polynomial.eval_map_apply]
        simpa [evalR] using congrArg (Complex.ofReal : ℝ → ℂ) (hρ_root j)
      exact Multiset.one_le_count_iff_mem.mpr ((Polynomial.mem_roots (AuxCommon.toC_ne_zero hRn_mon.ne_zero)).mpr hevC)
    · rw [Multiset.count_eq_zero_of_notMem hz]; exact Nat.zero_le _
  have hroots_eq : (toC Rn).roots = S.val := by
    refine (Multiset.eq_of_le_of_card_le hS_le ?_).symm
    calc (toC Rn).roots.card ≤ (toC Rn).natDegree := Polynomial.card_roots' _
      _ = Rn.natDegree := AuxCommon.natDegree_toC Rn
      _ = n := hRn_deg
      _ = S.val.card := hS_card.symm
  have hall_pos : AllRootsPos Rn := by
    intro z hz
    rw [hroots_eq] at hz
    rcases Finset.mem_image.mp (Finset.mem_def.mpr hz) with ⟨j, _, rfl⟩
    exact ⟨ha_pos.trans_le ((hγ_Icc j).1.1.trans (hρ_mem j).1.le), Complex.ofReal_im _⟩
  have htrace_eq : traceP Rn = ∑ j : Fin n, ρ j := by
    unfold traceP
    rw [hroots_eq]
    have hsumS : S.val.sum = ∑ z ∈ S, z := by rw [← Multiset.map_id' S.val]; rfl
    rw [hsumS]
    unfold S
    rw [Finset.sum_image (fun a _ b _ h => hinj_ρ h), Complex.re_sum]
    simp
  have htrace_le : traceP Rn ≤ U * (n : ℝ) := by
    rw [htrace_eq]
    have h1 : ∑ j : Fin n, ρ j ≤ (∑ j : Fin n, γ j) + 1 := by
      calc ∑ j : Fin n, ρ j ≤ ∑ j : Fin n, (γ j + δ) := Finset.sum_le_sum fun j _ => (hρ_mem j).2.le
        _ = (∑ j : Fin n, γ j) + (n : ℝ) * δ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ (∑ j : Fin n, γ j) + 1 := by
            have := mul_le_mul_of_nonneg_left hδ_le_n hn_pos.le
            rw [mul_one_div_cancel hn_pos.ne'] at this; linarith
    have h2 : ((D * r + 2 : ℕ) : ℝ) * b + 1 ≤ (n : ℝ) * gap := by
      let q : ℝ := Real.sqrt (Real.sqrt (n : ℝ))
      have hq_pos : 0 < q := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hn_pos)
      have hq_ge : (K_tr : ℝ) ≤ q := by
        have h1' : (K_tr : ℝ) ^ 4 ≤ (n : ℝ) := by exact_mod_cast hKtr_pow4
        have h2' : (K_tr : ℝ) ^ 2 ≤ Real.sqrt (n : ℝ) := by
          rw [Real.le_sqrt (by positivity) hn_pos.le]
          calc ((K_tr : ℝ) ^ 2) ^ 2 = (K_tr : ℝ) ^ 4 := by ring
            _ ≤ (n : ℝ) := h1'
        rw [Real.le_sqrt (Nat.cast_nonneg _) (Real.sqrt_nonneg _)]
        exact h2'
      have hq4 : q ^ 4 = (n : ℝ) := by
        unfold q; rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hn_pos.le]
      have hsq_eq : Real.sqrt (n : ℝ) = q ^ 2 := by
        unfold q; exact (Real.sq_sqrt (Real.sqrt_nonneg _)).symm
      have hq_ge1 : 1 ≤ q := by
        have hb_pos : 0 < b := ha_pos.trans hab
        have hnum_pos : 0 < ((4 * B + (D : ℝ) + 4) * b + 2) / gap := by positivity
        linarith
      have hm_le : (m : ℝ) ≤ 4 * B * q ^ 3 := by
        have hfl : (m : ℝ) ≤ B * Real.sqrt (n : ℝ) * Real.log (n : ℝ) := hm_def ▸ Nat.floor_le (by positivity)
        have hl := hlog_le_4q (n : ℝ) (by linarith)
        rw [hsq_eq] at hfl
        have hmul := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ B * q ^ 2)
        calc (m : ℝ) ≤ B * q ^ 2 * Real.log (n : ℝ) := hfl
          _ ≤ B * q ^ 2 * (4 * q) := hmul
          _ = 4 * B * q ^ 3 := by ring
      have hDr_le_m : ((D * r + 2 : ℕ) : ℝ) ≤ (m : ℝ) + (D : ℝ) + 3 := by
        have h1' : (r : ℝ) < ((m + 1 : ℕ) : ℝ) / (D : ℝ) + 1 := hr_def ▸ Nat.ceil_lt_add_one (by positivity)
        have h2' : (D : ℝ) * (r : ℝ) < ((m + 1 : ℕ) : ℝ) + (D : ℝ) := by
          have := mul_lt_mul_of_pos_left h1' (by positivity : (0 : ℝ) < (D : ℝ))
          rw [mul_add, mul_div_cancel₀ _ (by positivity : (D : ℝ) ≠ 0), mul_one] at this; exact this
        push_cast at h2' ⊢; linarith
      have hq3 : 1 ≤ q ^ 3 := one_le_pow₀ hq_ge1
      have hbd1 : ((D * r + 2 : ℕ) : ℝ) * b + 1 ≤ ((4 * B + (D : ℝ) + 4) * b + 2) * q ^ 3 := by
        have hb_pos : 0 < b := ha_pos.trans hab
        have hA : ((D * r + 2 : ℕ) : ℝ) ≤ (4 * B + (D : ℝ) + 4) * q ^ 3 := by
          have hD3 : (D : ℝ) + 3 ≤ ((D : ℝ) + 4) * q ^ 3 := by
            calc (D : ℝ) + 3 ≤ ((D : ℝ) + 4) * 1 := by linarith
              _ ≤ ((D : ℝ) + 4) * q ^ 3 := mul_le_mul_of_nonneg_left hq3 (by positivity)
          calc ((D * r + 2 : ℕ) : ℝ) ≤ (m : ℝ) + ((D : ℝ) + 3) := by linarith [hDr_le_m]
            _ ≤ 4 * B * q ^ 3 + ((D : ℝ) + 4) * q ^ 3 := add_le_add hm_le hD3
            _ = (4 * B + (D : ℝ) + 4) * q ^ 3 := by ring
        have hAb := mul_le_mul_of_nonneg_right hA hb_pos.le
        have h1q : (1 : ℝ) ≤ 2 * q ^ 3 := by linarith
        linarith
      have hbd2 : ((4 * B + (D : ℝ) + 4) * b + 2) ≤ q * gap := by
        have h1' : ((4 * B + (D : ℝ) + 4) * b + 2) / gap ≤ (K_tr : ℝ) := by linarith
        have h2' := (div_le_iff₀ hgap_pos).mp (h1'.trans hq_ge)
        exact h2'
      calc ((D * r + 2 : ℕ) : ℝ) * b + 1 ≤ ((4 * B + (D : ℝ) + 4) * b + 2) * q ^ 3 := hbd1
        _ ≤ (q * gap) * q ^ 3 := mul_le_mul_of_nonneg_right hbd2 (by positivity)
        _ = q ^ 4 * gap := by ring
        _ = (n : ℝ) * gap := by rw [hq4]
    unfold gap at h2
    linarith
  exact ⟨hall_pos, htrace_le⟩

theorem smith_upper_bound_of_boundedDensity {a b : ℝ} (bd : BoundedDensityProb a b)
    (ha_pos : 0 < a) (hcap : 4 < b - a)
    (harith : ∀ P : ℤ[X], P ≠ 0 → 0 ≤ ∫ x, Real.log |evalR P x| ∂bd.meas)
    {U : ℝ} (htrace : ∫ x, x ∂bd.meas < U) :
    (Trace86.TPTraceLe U).Infinite := by
  have hab : a < b := bd.hab
  let κ : ℝ := (b - a) / 4
  have hκ_gt1 : 1 < κ := by unfold κ; linarith
  have hlogκ_pos : 0 < Real.log κ := Real.log_pos hκ_gt1
  let D : ℕ := max 1 ⌈64 / (κ - 1)⌉₊
  have hD_pos : 1 ≤ D := le_max_left 1 _
  obtain ⟨C31, h31⟩ := bd.smith_thm31 harith
  obtain ⟨C33, h33⟩ := bd.smith_cor33
  let C0 : ℕ := max C31 C33 + 1
  have hC0_pos : 1 ≤ C0 := by unfold C0; omega
  let B : ℝ := 4 * (C0 : ℝ) / Real.log κ
  have hB_pos : 0 < B := by unfold B; positivity
  obtain ⟨C1, N0, _, h41⟩ := bd.smith_prop41 ha_pos hcap hB_pos
  let gap : ℝ := U - ∫ x, x ∂bd.meas
  have hgap_pos : 0 < gap := sub_pos.mpr htrace
  have hlog_le_4q : ∀ x : ℝ, 1 ≤ x → Real.log x ≤ 4 * Real.sqrt (Real.sqrt x) := by
    intro x hx
    have hq_pos : 0 < Real.sqrt (Real.sqrt x) := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by linarith))
    have hx_eq : x = (Real.sqrt (Real.sqrt x)) ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg x), Real.sq_sqrt (by linarith)]
    conv_lhs => rw [hx_eq, Real.log_pow]
    have h1 := Real.log_le_sub_one_of_pos hq_pos
    push_cast; linarith
  let K_dom : ℕ := 2 * C0 + C1 + 10 + ⌈Real.log κ⌉₊
  obtain ⟨K_tr, hK_tr⟩ := exists_nat_gt (((4 * B + (D : ℝ) + 4) * b + 2) / gap + 2)
  let N_final : ℕ := max (max N0 16) (max (K_dom ^ 2) (K_tr ^ 4))
  have hex_poly : ∀ n : ℕ, N_final ≤ n →
      ∃ Rn : ℤ[X], Rn.Monic ∧ Irreducible Rn ∧ Rn.natDegree = n ∧ AllRootsPos Rn ∧ traceP Rn ≤ U * (n : ℝ) := by
    intro n hn
    have hn_N0 : N0 ≤ n := ((le_max_left N0 16).trans (le_max_left _ _)).trans hn
    have hn_ge16 : 16 ≤ n := ((le_max_right N0 16).trans (le_max_left _ _)).trans hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
    have hlogn_ge1 : 1 ≤ Real.log (n : ℝ) := by
      have h1 : Real.exp 1 ≤ (n : ℝ) :=
        Real.exp_one_lt_d9.le.trans (by linarith [show (16 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn_ge16])
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 1) h1
    obtain ⟨hnm_ge2, hDr_ge, hDr_lt, Pn, γ, δ, hPn_mon, hPn_deg, hγ_strict, hγ_Ioo, hPn_prod,
      hδ_pos, hδ_le_n, hγ_Icc, hγ_disj, hPn_even, hPn_lb, hγ_trace⟩ := h41 n hn_N0
    let m : ℕ := ⌊B * Real.sqrt (n : ℝ) * Real.log (n : ℝ)⌋₊
    let r : ℕ := ⌈((m + 1 : ℕ) : ℝ) / (D : ℝ)⌉₊
    let coeffZ : ℕ → ℤ := fun k =>
      if h : n - m ≤ k ∧ k < n then Classical.choose (hPn_even k h.1 h.2) else 0
    have hcoeffZ : ∀ k, n - m ≤ k → k < n → Pn.coeff k = 2 * (coeffZ k : ℝ) := fun k hk1 hk2 => by
      simp only [coeffZ, hk1, hk2, and_self, dite_true]
      exact Classical.choose_spec (hPn_even k hk1 hk2)
    let PhighZ : ℤ[X] := Polynomial.X ^ n + ∑ k ∈ Finset.Ico (n - m) n, Polynomial.C (2 * coeffZ k) * Polynomial.X ^ k
    let Plow : ℝ[X] := Pn - PhighZ.map (Int.castRingHom ℝ)
    have hPlow_deg : Plow.natDegree < n - m ∨ Plow = 0 := by
      by_cases h0 : Plow = 0
      · exact Or.inr h0
      · left
        rw [Polynomial.natDegree_lt_iff_degree_lt h0, Polynomial.degree_lt_iff_coeff_zero]
        intro k hk
        simp only [Plow, PhighZ, Polynomial.coeff_sub, Polynomial.map_add, Polynomial.map_pow,
          Polynomial.map_X, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
          Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff,
          Polynomial.coeff_C_mul, Int.coe_castRingHom, Int.cast_mul, Int.cast_ofNat]
        by_cases hkn : k = n
        · subst k
          have hlc : Pn.coeff n = 1 := by rw [← hPn_deg]; exact hPn_mon.leadingCoeff
          have hsum0 : ∑ x ∈ Finset.Ico (n - m) n, (2 * (coeffZ x : ℝ)) * (if n = x then (1 : ℝ) else 0) = 0 :=
            Finset.sum_eq_zero fun x hx => by
              have hne : n ≠ x := by simp only [Finset.mem_Ico] at hx; omega
              simp [hne]
          simp only [hlc, ite_true, hsum0, add_zero, sub_self]
        · by_cases hlt : k < n
          · have hmem : k ∈ Finset.Ico (n - m) n := Finset.mem_Ico.mpr ⟨hk, hlt⟩
            have hsum : ∑ x ∈ Finset.Ico (n - m) n, (2 * (coeffZ x : ℝ)) * (if k = x then (1 : ℝ) else 0) =
                2 * (coeffZ k : ℝ) := by
              rw [Finset.sum_eq_single k (fun x _ hxk => by simp [Ne.symm hxk]) (fun h => (h hmem).elim)]
              simp
            simp only [hkn, ite_false, zero_add, hsum, hcoeffZ k hk hlt, sub_self]
          · have hgt : n < k := by omega
            have h0_Pn : Pn.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hPn_deg]; exact hgt)
            have hsum0 : ∑ x ∈ Finset.Ico (n - m) n, (2 * (coeffZ x : ℝ)) * (if k = x then (1 : ℝ) else 0) = 0 :=
              Finset.sum_eq_zero fun x hx => by
                have hne : k ≠ x := by simp only [Finset.mem_Ico] at hx; omega
                simp [hne]
            simp only [h0_Pn, hkn, ite_false, hsum0, add_zero, sub_self]
    obtain ⟨Qint, hQint_deg, hQint_sf, hQint_norm⟩ := h31 (n - m) hnm_ge2
    let Ptarget : ℝ[X] := Polynomial.C (1 / 4 : ℝ) * Plow + Polynomial.C (1 / 2 : ℝ)
    have hPt_deg : Ptarget.natDegree < n - m ∨ Ptarget = 0 := by
      by_cases h0 : Ptarget = 0
      · exact Or.inr h0
      · left
        have h1 : (Polynomial.C (1 / 4 : ℝ) * Plow).natDegree < n - m := by
          rcases hPlow_deg with hlt | hpl0
          · exact (Polynomial.natDegree_C_mul_le _ _).trans_lt hlt
          · rw [hpl0, mul_zero, natDegree_zero]; omega
        have h2 : (Polynomial.C (1 / 2 : ℝ)).natDegree < n - m := by rw [Polynomial.natDegree_C]; omega
        exact (Polynomial.natDegree_add_le _ _).trans_lt (max_lt h1 h2)
    obtain ⟨Rint, hRint_deg, hRint_norm⟩ := h33 (n - m) Ptarget Qint hnm_ge2 hPt_deg hQint_sf hQint_deg
    let Rn : ℤ[X] := PhighZ + Polynomial.C 4 * Rint - Polynomial.C 2
    have hRn_coeff : ∀ k : ℕ,
        Rn.coeff k = (if k = n then 1 else 0) +
          (if n - m ≤ k ∧ k < n then 2 * coeffZ k else 0) +
          4 * Rint.coeff k - (if k = 0 then 2 else 0) := by
      intro k
      simp only [Rn, PhighZ, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_X_pow,
        Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_C]
      have hsum : (∑ x ∈ Finset.Ico (n - m) n, 2 * coeffZ x * if k = x then (1 : ℤ) else 0) =
          if n - m ≤ k ∧ k < n then 2 * coeffZ k else 0 := by
        by_cases hk : n - m ≤ k ∧ k < n
        · have hmem : k ∈ Finset.Ico (n - m) n := Finset.mem_Ico.mpr hk
          rw [Finset.sum_eq_single k (fun x _ hxk => by simp [Ne.symm hxk]) (fun h => (h hmem).elim)]
          simp [hk]
        · rw [Finset.sum_eq_zero (fun x hx => by
            have hne : k ≠ x := fun h => hk (Finset.mem_Ico.mp (h ▸ hx))
            simp [hne])]
          simp only [hk, ite_false]
      rw [hsum]
    have hRint_coeff_hi : ∀ k, n - m ≤ k → Rint.coeff k = 0 := fun k hk => by
      rcases hRint_deg with hlt | h0
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (hlt.trans_le hk)
      · rw [h0, Polynomial.coeff_zero]
    have hRn_deg : Rn.natDegree = n := by
      apply le_antisymm
      · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro k hk
        rw [hRn_coeff k]
        have h1 : k ≠ n := by omega
        have h2 : ¬ (n - m ≤ k ∧ k < n) := by omega
        have h3 : Rint.coeff k = 0 := hRint_coeff_hi k (by omega)
        have h4 : k ≠ 0 := by omega
        simp only [h1, h2, h3, h4, ite_false, mul_zero, add_zero, sub_zero]
      · refine Polynomial.le_natDegree_of_ne_zero ?_
        rw [hRn_coeff n]
        have h1 : ¬ (n - m ≤ n ∧ n < n) := by omega
        have h2 : Rint.coeff n = 0 := hRint_coeff_hi n (by omega)
        have h3 : n ≠ 0 := by omega
        simp only [h1, h2, h3, ite_true, ite_false, mul_zero, add_zero, sub_zero]
        norm_num
    have hRn_mon : Rn.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hRn_deg, hRn_coeff n]
      have h1 : ¬ (n - m ≤ n ∧ n < n) := by omega
      have h2 : Rint.coeff n = 0 := hRint_coeff_hi n (by omega)
      have h3 : n ≠ 0 := by omega
      simp only [h1, h2, h3, ite_true, ite_false, mul_zero, add_zero, sub_zero]
    have hRn_irr : Irreducible Rn := by
      let P2 : Ideal ℤ := Ideal.span {(2 : ℤ)}
      have hP2_prime : P2.IsPrime := (Ideal.span_singleton_prime (by norm_num : (2 : ℤ) ≠ 0)).mpr Int.prime_two
      refine Polynomial.irreducible_of_eisenstein_criterion hP2_prime ?_ ?_ ?_ ?_ hRn_mon.isPrimitive
      · rw [hRn_mon.leadingCoeff, Ideal.mem_span_singleton]; norm_num
      · intro k hk
        have hkn : k < n := by
          rw [Polynomial.degree_eq_natDegree hRn_mon.ne_zero, hRn_deg] at hk
          exact_mod_cast hk
        rw [Ideal.mem_span_singleton, hRn_coeff k]
        have hne : k ≠ n := by omega
        simp only [hne, ite_false, zero_add]
        split_ifs <;> omega
      · rw [Polynomial.degree_eq_natDegree hRn_mon.ne_zero, hRn_deg]
        exact_mod_cast (by omega : 0 < n)
      · have hP2_sq : P2 ^ 2 = Ideal.span {(4 : ℤ)} := by
          unfold P2; rw [Ideal.span_singleton_pow]; norm_num
        rw [hP2_sq, Ideal.mem_span_singleton, hRn_coeff 0]
        have h1 : (0 : ℕ) ≠ n := by omega
        have h2 : ¬ (n - m ≤ 0 ∧ 0 < n) := by omega
        simp only [h1, h2, ite_false, ite_true, zero_add]
        omega
    have hdiff_norm : ∀ x ∈ Icc a b,
        (smithWeight bd.meas x) ^ (n - m) * |evalR Rn x - Pn.eval x| ≤
          4 * (n : ℝ) ^ (C0 + C0 * (Nat.sqrt n + 1)) := by
      intro x hx
      have hpoly_eq : toC Rn - Pn.map Complex.ofRealHom =
          Polynomial.C (4 : ℂ) * (toC Rint - Ptarget.map Complex.ofRealHom) := by
        have hsub : Pn = PhighZ.map (Int.castRingHom ℝ) + Plow := by simp [Plow]
        have hmap_Phigh : (PhighZ.map (Int.castRingHom ℝ)).map Complex.ofRealHom = toC PhighZ := by
          ext j; simp [AuxCommon.toC]
        rw [hsub, Polynomial.map_add, hmap_Phigh]
        unfold Rn Ptarget AuxCommon.toC
        simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
          Int.coe_castRingHom, Complex.ofRealHom_eq_coe, Int.cast_ofNat, Complex.ofReal_div,
          Complex.ofReal_one, Complex.ofReal_ofNat]
        rw [mul_sub, mul_add, ← mul_assoc, ← map_mul, ← map_mul]
        norm_num
        ring
      have h4_norm : smithNormC bd.meas a b (n - m) (toC Rn - Pn.map Complex.ofRealHom) ≤
          4 * (n : ℝ) ^ (C0 + C0 * (Nat.sqrt n + 1)) := by
        rw [hpoly_eq, bd.smithNormC_C_mul]
        have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
        rw [h4]
        have hneg_eq : smithNormC bd.meas a b (n - m) (toC Rint - Ptarget.map Complex.ofRealHom) =
            smithNormC bd.meas a b (n - m) (Ptarget.map Complex.ofRealHom - toC Rint) := by
          have h1 : toC Rint - Ptarget.map Complex.ofRealHom = Polynomial.C (-1 : ℂ) * (Ptarget.map Complex.ofRealHom - toC Rint) := by
            simp
          rw [h1, bd.smithNormC_C_mul]; simp
        rw [hneg_eq]
        have h1 : smithNormC bd.meas a b (n - m) (Ptarget.map Complex.ofRealHom - toC Rint) ≤
            ((n - m : ℕ) : ℝ) ^ C33 * ((n - m : ℕ) : ℝ) ^ (C31 * (Nat.sqrt (n - m) + 1)) :=
          hRint_norm.trans (mul_le_mul_of_nonneg_left hQint_norm (by positivity))
        have h2 : ((n - m : ℕ) : ℝ) ^ C33 ≤ (n : ℝ) ^ C0 :=
          (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (Nat.sub_le n m)) C33).trans
            (pow_le_pow_right₀ (by linarith) (by unfold C0; omega))
        have h3 : ((n - m : ℕ) : ℝ) ^ (C31 * (Nat.sqrt (n - m) + 1)) ≤ (n : ℝ) ^ (C0 * (Nat.sqrt n + 1)) := by
          have hsq_le : Nat.sqrt (n - m) ≤ Nat.sqrt n := Nat.sqrt_le_sqrt (Nat.sub_le n m)
          have hexp : C31 * (Nat.sqrt (n - m) + 1) ≤ C0 * (Nat.sqrt n + 1) := by
            have : C31 ≤ C0 := by unfold C0; omega
            nlinarith
          exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (Nat.sub_le n m)) _).trans
            (pow_le_pow_right₀ (by linarith) hexp)
        have h4' : smithNormC bd.meas a b (n - m) (Ptarget.map Complex.ofRealHom - toC Rint) ≤
            (n : ℝ) ^ (C0 + C0 * (Nat.sqrt n + 1)) := by
          rw [pow_add]; exact h1.trans (mul_le_mul h2 h3 (by positivity) (by positivity))
        linarith
      have hpt := (bd.le_smithNormC (n - m) (toC Rn - Pn.map Complex.ofRealHom) hx).trans h4_norm
      have hev : ‖(toC Rn - Pn.map Complex.ofRealHom).eval (x : ℂ)‖ = |evalR Rn x - Pn.eval x| := by
        rw [Polynomial.eval_sub, show (x : ℂ) = Complex.ofRealHom x from rfl, Polynomial.eval_map_apply,
          Complex.ofRealHom_eq_coe]
        have hR : (toC Rn).eval (x : ℂ) = ((evalR Rn x : ℝ) : ℂ) := by
          unfold evalR AuxCommon.toC
          have hcomp : Int.castRingHom ℂ = Complex.ofRealHom.comp (Int.castRingHom ℝ) := by ext; simp
          rw [hcomp, ← Polynomial.map_map, show (x : ℂ) = Complex.ofRealHom x from rfl, Polynomial.eval_map_apply]
          rfl
        rw [hR, Complex.ofRealHom_eq_coe, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      rwa [hev] at hpt
    have hbeat : 4 * (n : ℝ) ^ (C0 + C0 * (Nat.sqrt n + 1)) < ((n : ℝ) ^ C1)⁻¹ * κ ^ m :=
      smith_ub_beat hκ_gt1 hC0_pos hn_ge2 hn_pos hlogn_ge1 (((le_max_left _ _).trans (le_max_right _ _)).trans hn)
    obtain ⟨hall_pos, htrace_le⟩ :=
      bd.smith_ub_roots_and_trace ha_pos htrace hD_pos hB_pos hn_pos hn_ge2 rfl rfl hK_tr (((le_max_right _ _).trans (le_max_right _ _)).trans hn) hlog_le_4q Pn Rn γ hRn_mon hRn_deg hPn_prod hδ_pos hδ_le_n hγ_Icc hγ_disj hPn_lb hγ_trace hdiff_norm hbeat
    exact ⟨Rn, hRn_mon, hRn_irr, hRn_deg, hall_pos, htrace_le⟩
  have hex_α : ∀ t : ℕ, ∃ α : ℂ, α ∈ Trace86.TPTraceLe U ∧
      ∃ Rn : ℤ[X], Rn.Monic ∧ Irreducible Rn ∧ Rn.natDegree = t + N_final ∧ aeval α Rn = 0 := by
    intro t
    obtain ⟨Rn, hRn_mon, hRn_irr, hRn_deg, hRn_pos, hRn_tr⟩ := hex_poly (t + N_final) (by omega)
    have hdeg_pos : 0 < (toC Rn).natDegree := by rw [AuxCommon.natDegree_toC, hRn_deg]; omega
    have hdeg_ne0 : (toC Rn).degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree (AuxCommon.toC_ne_zero hRn_mon.ne_zero)]
      intro h; have : (toC Rn).natDegree = 0 := by exact_mod_cast h
      omega
    obtain ⟨α, hα_root⟩ := IsAlgClosed.exists_root (toC Rn) hdeg_ne0
    have hα_aeval : aeval α Rn = 0 := by
      simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, AuxCommon.toC] using hα_root
    have hα_int : IsIntegral ℤ α := ⟨Rn, hRn_mon, hα_aeval⟩
    exact ⟨α, ⟨hα_int, Rn, ⟨hRn_irr, by omega, hα_aeval⟩, hRn_pos, by rw [hRn_deg]; exact hRn_tr⟩,
      Rn, hRn_mon, hRn_irr, hRn_deg, hα_aeval⟩
  choose f hf_mem Rf hRf_mon hRf_irr hRf_deg hRf_root using hex_α
  have hf_inj : Function.Injective f := by
    intro t1 t2 heq
    have hQ_irr : ∀ t, Irreducible ((Rf t).map (algebraMap ℤ ℚ)) := fun t =>
      (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map (hRf_mon t).isPrimitive).mp (hRf_irr t)
    have hQ_mon : ∀ t, ((Rf t).map (algebraMap ℤ ℚ)).Monic := fun t => (hRf_mon t).map _
    have hQ_root : ∀ t, aeval (f t) ((Rf t).map (algebraMap ℤ ℚ)) = 0 := fun t => by
      rw [Polynomial.aeval_map_algebraMap]; exact hRf_root t
    have hmin1 : minpoly ℚ (f t1) = (Rf t1).map (algebraMap ℤ ℚ) :=
      (minpoly.eq_of_irreducible_of_monic (hQ_irr t1) (hQ_root t1) (hQ_mon t1)).symm
    have hmin2 : minpoly ℚ (f t2) = (Rf t2).map (algebraMap ℤ ℚ) :=
      (minpoly.eq_of_irreducible_of_monic (hQ_irr t2) (hQ_root t2) (hQ_mon t2)).symm
    have hpoly_eq : (Rf t1).map (algebraMap ℤ ℚ) = (Rf t2).map (algebraMap ℤ ℚ) := by
      rw [← hmin1, ← hmin2, heq]
    have hdeg_eq := congrArg Polynomial.natDegree hpoly_eq
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective,
      Polynomial.natDegree_map_eq_of_injective Int.cast_injective,
      hRf_deg t1, hRf_deg t2] at hdeg_eq
    omega
  exact Set.infinite_of_injective_forall_mem hf_inj hf_mem

end BoundedDensityProb

end Trace86

module

public import Mathlib
public import AuxCommon.Resultant

@[expose] public section


open Polynomial Matrix BigOperators AuxCommon

namespace Trace86


private lemma tsum_gaussian_1d_phase (r : ℝ) (hr : 0 < r) (u θ : ℝ) :
    (∑' k : ℤ, Complex.exp (-(Real.pi : ℂ) * ((r : ℂ) * (k : ℂ) - (u : ℂ)) ^ 2 +
        2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) * (k : ℂ))) =
      ((1 / r : ℝ) : ℂ) *
        ∑' m : ℤ, Complex.exp (-(Real.pi : ℂ) * (((m : ℂ) - (θ : ℂ)) / (r : ℂ)) ^ 2 -
          2 * (Real.pi : ℂ) * Complex.I * (((m : ℂ) - (θ : ℂ)) / (r : ℂ)) * (u : ℂ)) := by
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  let a : ℂ := ((r ^ 2 : ℝ) : ℂ)
  have ha_re : 0 < a.re := by simp only [a, Complex.ofReal_re]; exact pow_pos hr 2
  let z : ℂ := ((r * u : ℝ) : ℂ) + Complex.I * (θ : ℂ)
  let pre : ℂ := Complex.exp (-(Real.pi : ℂ) * (u : ℂ) ^ 2)
  have hlhs : ∀ k : ℤ,
      Complex.exp (-(Real.pi : ℂ) * ((r : ℂ) * (k : ℂ) - (u : ℂ)) ^ 2 +
          2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) * (k : ℂ)) =
        pre * Complex.exp (-(Real.pi : ℂ) * a * (k : ℂ) ^ 2 + 2 * (Real.pi : ℂ) * z * (k : ℂ)) := by
    intro k
    rw [← Complex.exp_add]
    congr 1
    simp only [a, z, Complex.ofReal_pow, Complex.ofReal_mul]
    ring
  have hrhs : ∀ m : ℤ,
      pre * Complex.exp (-(Real.pi : ℂ) / a * ((m : ℂ) + Complex.I * z) ^ 2) =
        Complex.exp (-(Real.pi : ℂ) * (((m : ℂ) - (θ : ℂ)) / (r : ℂ)) ^ 2 -
          2 * (Real.pi : ℂ) * Complex.I * (((m : ℂ) - (θ : ℂ)) / (r : ℂ)) * (u : ℂ)) := by
    intro m
    rw [← Complex.exp_add]
    congr 1
    simp only [a, z, Complex.ofReal_pow, Complex.ofReal_mul]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, hI2]; ring
    have hI4 : Complex.I ^ 4 = 1 := by rw [pow_succ, hI3, neg_mul, ← pow_two, hI2]; ring
    field_simp [hr_ne]
    ring_nf
    simp only [hI2, hI3, hI4]
    ring
  have hpois := Complex.tsum_exp_neg_quadratic ha_re z
  have hsqrt : (1 / a ^ ((1 : ℂ) / 2)) = ((1 / r : ℝ) : ℂ) := by
    have h1 : a ^ ((1 : ℂ) / 2) = (r : ℂ) := by
      have hexp : ((1 : ℂ) / 2) = (((1 : ℝ) / 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [hexp, ← Complex.ofReal_cpow (sq_nonneg r)]
      have hreal : (r ^ 2) ^ ((1 : ℝ) / 2) = r := by
        rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hr.le]
      rw [hreal]
    rw [h1]; push_cast; rfl
  simp_rw [hlhs, tsum_mul_left, hpois, hsqrt]
  rw [← mul_assoc, mul_comm pre ((1 / r : ℝ) : ℂ), mul_assoc, ← tsum_mul_left]
  congr 1; exact tsum_congr hrhs

private lemma summable_exp_neg_mul_sq_int {c : ℝ} (hc : 0 < c) :
    Summable (fun m : ℤ => Real.exp (-c * (m : ℝ) ^ 2)) := by
  have hnat : Summable (fun n : ℕ => Real.exp (-c * (n : ℝ) ^ 2)) := by
    have hgeo : Summable (fun n : ℕ => (Real.exp (-c)) ^ n) :=
      summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc))
    refine hgeo.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) fun n => ?_
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hle : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : n ≤ n * n := Nat.le_mul_self n
      have hcast : (n : ℝ) ≤ ((n * n : ℕ) : ℝ) := Nat.cast_le.mpr this
      simpa [sq] using hcast
    nlinarith
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨hnat, ?_⟩
  simpa [neg_sq] using hnat

private lemma summable_fin_prod_nonneg : ∀ {n : ℕ} (f : Fin n → ℤ → ℝ),
    (∀ i m, 0 ≤ f i m) → (∀ i, Summable (f i)) →
    Summable (fun k : Fin n → ℤ => ∏ i : Fin n, f i (k i)) := by
  intro n
  induction n with
  | zero =>
    intro f _ _
    exact (hasSum_fintype _).summable
  | succ n ih =>
    intro f hnn hsum
    let e : (Fin n → ℤ) × ℤ ≃ (Fin (n + 1) → ℤ) :=
      { toFun := fun p => Fin.snoc p.1 p.2
        invFun := fun k => (fun i => k i.castSucc, k (Fin.last n))
        left_inv := fun ⟨k0, ks⟩ => Prod.ext (funext fun i => by simp) (by simp)
        right_inv := fun k => by ext i; refine Fin.lastCases (by simp) (fun j => by simp) i }
    rw [← e.summable_iff]
    have hhead := ih (fun i => f i.castSucc) (fun i => hnn i.castSucc) (fun i => hsum i.castSucc)
    have htail := hsum (Fin.last n)
    have hmul := hhead.mul_of_nonneg htail
      (fun k0 => Finset.prod_nonneg fun i _ => hnn i.castSucc (k0 i))
      (fun ks => hnn (Fin.last n) ks)
    convert hmul using 1
    ext ⟨k0, ks⟩
    simp only [Function.comp_def, e, Equiv.coe_fn_mk, Fin.prod_univ_castSucc, Fin.snoc_castSucc,
      Fin.snoc_last]


def normSq {n : ℕ} (x : Fin n → ℝ) : ℝ := ∑ i : Fin n, (x i) ^ 2

def dotR {n : ℕ} (x y : Fin n → ℝ) : ℝ := ∑ i : Fin n, x i * y i

lemma normSq_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ normSq x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma summable_gaussian_lattice {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : IsUnit A.det) (c : ℝ) (hc : 0 < c) (u : Fin n → ℝ) :
    Summable (fun k : Fin n → ℤ =>
      Real.exp (-Real.pi * c * normSq (A.mulVec (fun i => (k i : ℝ)) - u))) := by
  let Ainv : Matrix (Fin n) (Fin n) ℝ := A⁻¹
  have hmul : Ainv * A = 1 := Matrix.nonsing_inv_mul A hA
  let B : ℝ := (∑ i : Fin n, ∑ j : Fin n, (Ainv i j) ^ 2) + 1
  have hB_ge : (∑ i : Fin n, ∑ j : Fin n, (Ainv i j) ^ 2) ≤ B := le_add_of_nonneg_right zero_le_one
  have hB : 0 < B := add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) zero_lt_one
  let v : Fin n → ℝ := Ainv.mulVec u
  have hlower : ∀ k : Fin n → ℤ,
      normSq (fun i => (k i : ℝ) - v i) ≤ B * normSq (A.mulVec (fun i => (k i : ℝ)) - u) := by
    intro k
    let w : Fin n → ℝ := A.mulVec (fun i => (k i : ℝ)) - u
    have hdiff : (fun i => (k i : ℝ) - v i) = Ainv.mulVec w := by
      have h1 : Ainv.mulVec w = Ainv.mulVec (A.mulVec (fun j => (k j : ℝ))) - Ainv.mulVec u :=
        Matrix.mulVec_sub Ainv (A.mulVec (fun j => (k j : ℝ))) u
      rw [h1, Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
      rfl
    rw [hdiff]
    unfold normSq
    have hcs : ∀ i : Fin n, (Ainv.mulVec w i) ^ 2 ≤
        (∑ j : Fin n, (Ainv i j) ^ 2) * (∑ j : Fin n, (w j) ^ 2) := fun i =>
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => Ainv i j) w
    calc ∑ i : Fin n, (Ainv.mulVec w i) ^ 2
        ≤ ∑ i : Fin n, (∑ j : Fin n, (Ainv i j) ^ 2) * (∑ j : Fin n, (w j) ^ 2) :=
          Finset.sum_le_sum fun i _ => hcs i
      _ = (∑ i : Fin n, ∑ j : Fin n, (Ainv i j) ^ 2) * (∑ j : Fin n, (w j) ^ 2) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ B * (∑ j : Fin n, (w j) ^ 2) :=
          mul_le_mul_of_nonneg_right hB_ge (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  let α : ℝ := Real.pi * c / B
  have hα : 0 < α := div_pos (mul_pos Real.pi_pos hc) hB
  have hαB : α * B = Real.pi * c := div_mul_cancel₀ _ hB.ne'
  have h1d : ∀ i : Fin n, Summable (fun m : ℤ => Real.exp (-α * ((m : ℝ) - v i) ^ 2)) := by
    intro i
    have hbase : Summable (fun m : ℤ => Real.exp (-(α / 2) * (m : ℝ) ^ 2)) :=
      summable_exp_neg_mul_sq_int (half_pos hα)
    refine (hbase.mul_left (Real.exp (α * (v i) ^ 2))).of_nonneg_of_le
      (fun _ => (Real.exp_pos _).le) fun m => ?_
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hdiff : (α * (v i) ^ 2 + -(α / 2) * (m : ℝ) ^ 2) - (-α * ((m : ℝ) - v i) ^ 2) =
        (α / 2) * ((m : ℝ) - 2 * v i) ^ 2 := by ring
    exact sub_nonneg.mp (hdiff.symm ▸ mul_nonneg (half_pos hα).le (sq_nonneg _))
  have hprod : Summable (fun k : Fin n → ℤ => ∏ i : Fin n, Real.exp (-α * ((k i : ℝ) - v i) ^ 2)) :=
    summable_fin_prod_nonneg (fun i m => Real.exp (-α * ((m : ℝ) - v i) ^ 2))
      (fun _ _ => (Real.exp_pos _).le) h1d
  refine hprod.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) fun k => ?_
  rw [← Real.exp_sum]
  apply Real.exp_le_exp.mpr
  have hsum : ∑ i : Fin n, -α * ((k i : ℝ) - v i) ^ 2 = -α * normSq (fun i => (k i : ℝ) - v i) := by
    unfold normSq; rw [Finset.mul_sum]
  rw [hsum]
  have hmul_le := mul_le_mul_of_nonneg_left (hlower k) hα.le
  rw [← mul_assoc, hαB] at hmul_le
  have hneg := neg_le_neg hmul_le
  rwa [← neg_mul, ← neg_mul, ← neg_mul] at hneg

private lemma gaussian_poisson_upperTriangular : ∀ (n : ℕ) (R : Matrix (Fin n) (Fin n) ℝ),
    (∀ i j : Fin n, j < i → R i j = 0) → (∀ i : Fin n, 0 < R i i) →
    ∀ u : Fin n → ℝ,
      (∑' k : Fin n → ℤ,
        Complex.exp (-(Real.pi : ℂ) * (normSq (R.mulVec (fun i => (k i : ℝ)) - u) : ℂ))) =
      ((1 / |R.det| : ℝ) : ℂ) *
        ∑' m : Fin n → ℤ,
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
              (dotR ((Rᵀ)⁻¹.mulVec (fun i => (m i : ℝ))) u : ℂ) -
            (Real.pi : ℂ) * (normSq ((Rᵀ)⁻¹.mulVec (fun i => (m i : ℝ))) : ℂ)) := by
  intro n
  induction n with
  | zero =>
    intro R _ _ u
    simp [normSq, dotR]
  | succ n ih =>
    intro R hupper hdiag u
    let R0 : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => R i.castSucc j.castSucc
    let v : Fin n → ℝ := fun i => R i.castSucc (Fin.last n)
    let r : ℝ := R (Fin.last n) (Fin.last n)
    have hr : 0 < r := hdiag (Fin.last n)
    have hR0_upper : ∀ i j : Fin n, j < i → R0 i j = 0 := fun i j hij =>
      hupper i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hij)
    have hR0_diag : ∀ i : Fin n, 0 < R0 i i := fun i => hdiag i.castSucc
    have hR_det : R.det = R0.det * r := by
      have htri : R.IsUpperTriangular := fun i j hij => hupper i j hij
      have htri0 : R0.IsUpperTriangular := fun i j hij => hR0_upper i j hij
      rw [Matrix.det_of_isUpperTriangular htri, Matrix.det_of_isUpperTriangular htri0,
        Fin.prod_univ_castSucc]
      rfl
    have hR0_det_pos : 0 < R0.det := by
      have htri0 : R0.IsUpperTriangular := fun i j hij => hR0_upper i j hij
      rw [Matrix.det_of_isUpperTriangular htri0]
      exact Finset.prod_pos fun i _ => hR0_diag i
    have hR_det_pos : 0 < R.det := by rw [hR_det]; exact mul_pos hR0_det_pos hr
    have hR_unit : IsUnit R.det := isUnit_iff_ne_zero.mpr hR_det_pos.ne'
    have hR0_unit : IsUnit R0.det := isUnit_iff_ne_zero.mpr hR0_det_pos.ne'
    have hR_abs_det : |R.det| = |R0.det| * r := by
      rw [abs_of_pos hR_det_pos, abs_of_pos hR0_det_pos, hR_det]
    have hRT_inv_cast : ∀ (m0 : Fin n → ℝ) (ms : ℝ),
        let y := (Rᵀ)⁻¹.mulVec (Fin.snoc m0 ms)
        (∀ i : Fin n, y i.castSucc = ((R0ᵀ)⁻¹.mulVec m0) i) ∧
        y (Fin.last n) = (ms - dotR ((R0ᵀ)⁻¹.mulVec m0) v) / r := by
      intro m0 ms
      let w0 : Fin n → ℝ := (R0ᵀ)⁻¹.mulVec m0
      let ws : ℝ := (ms - dotR w0 v) / r
      let w : Fin (n + 1) → ℝ := Fin.snoc w0 ws
      have hRw : Rᵀ.mulVec w = Fin.snoc m0 ms := by
        ext i
        refine Fin.lastCases ?_ ?_ i
        · simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_castSucc,
            Fin.snoc_last, Fin.snoc_castSucc, w, ws]
          have hdot : ∑ j : Fin n, R j.castSucc (Fin.last n) * w0 j = dotR w0 v := by
            unfold dotR; refine Finset.sum_congr rfl fun j _ => mul_comm _ _
          rw [hdot]
          change dotR w0 v + r * ((ms - dotR w0 v) / r) = ms
          field_simp [hr.ne']; ring
        · intro i0
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_castSucc,
            Fin.snoc_castSucc, Fin.snoc_last, w]
          have hzero : R (Fin.last n) i0.castSucc = 0 :=
            hupper (Fin.last n) i0.castSucc i0.is_lt
          rw [hzero, zero_mul, add_zero]
          have h0 : R0ᵀ.mulVec w0 = m0 := by
            simp only [w0, Matrix.mulVec_mulVec]
            rw [Matrix.mul_nonsing_inv R0ᵀ (by rwa [Matrix.det_transpose]), Matrix.one_mulVec]
          exact congrFun h0 i0
      have hy_eq : (Rᵀ)⁻¹.mulVec (Fin.snoc m0 ms) = w := by
        rw [← hRw, Matrix.mulVec_mulVec,
          Matrix.nonsing_inv_mul Rᵀ (by rwa [Matrix.det_transpose]), Matrix.one_mulVec]
      rw [hy_eq]
      exact ⟨fun i => by simp [w, w0], by simp [w, ws, w0]⟩
    let e : (Fin n → ℤ) × ℤ ≃ (Fin (n + 1) → ℤ) :=
      { toFun := fun p => Fin.snoc p.1 p.2
        invFun := fun k => (fun i => k i.castSucc, k (Fin.last n))
        left_inv := fun ⟨k0, ks⟩ => Prod.ext (funext fun i => by simp) (by simp)
        right_inv := fun k => by ext i; refine Fin.lastCases (by simp) (fun j => by simp) i }
    let u0 : Fin n → ℝ := fun i => u i.castSucc
    let us : ℝ := u (Fin.last n)
    have hnorm_split : ∀ (k0 : Fin n → ℤ) (ks : ℤ),
        normSq (R.mulVec (fun i => (e (k0, ks) i : ℝ)) - u) =
          normSq (R0.mulVec (fun i => (k0 i : ℝ)) - (fun i => u0 i - (ks : ℝ) * v i)) +
            (r * (ks : ℝ) - us) ^ 2 := by
      intro k0 ks
      unfold normSq
      rw [Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, e,
          Equiv.coe_fn_mk, Fin.snoc_castSucc, Fin.snoc_last, R0, Matrix.of_apply, v, u0]
        ring
      · congr 1
        simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, e,
          Equiv.coe_fn_mk, Fin.snoc_castSucc, Fin.snoc_last, us]
        have hzero : ∑ j : Fin n, R (Fin.last n) j.castSucc * (k0 j : ℝ) = 0 :=
          Finset.sum_eq_zero fun j _ => by rw [hupper (Fin.last n) j.castSucc j.is_lt, zero_mul]
        rw [hzero, zero_add]
    have hsum_lhs_real : Summable (fun k : Fin (n + 1) → ℤ =>
        Real.exp (-Real.pi * 1 * normSq (R.mulVec (fun i => (k i : ℝ)) - u))) :=
      summable_gaussian_lattice R hR_unit 1 zero_lt_one u
    have hsum_lhs : Summable (fun p : (Fin n → ℤ) × ℤ =>
        Complex.exp (-(Real.pi : ℂ) * (normSq (R.mulVec (fun i => (e p i : ℝ)) - u) : ℂ))) := by
      refine Summable.of_norm ?_
      have h1 := hsum_lhs_real.comp_injective e.injective
      convert h1 using 1; ext p
      rw [Complex.norm_exp]; simp
    rw [← e.tsum_eq, Summable.tsum_prod' hsum_lhs (fun k0 => hsum_lhs.comp_injective (Prod.mk_right_injective k0))]
    rw [← Summable.tsum_comm' (f := fun k0 ks =>
        Complex.exp (-(Real.pi : ℂ) * (normSq (R.mulVec (fun i => (e (k0, ks) i : ℝ)) - u) : ℂ)))
      hsum_lhs
      (fun k0 => hsum_lhs.comp_injective (Prod.mk_right_injective k0))
      (fun ks => hsum_lhs.comp_injective (Prod.mk_left_injective ks))]
    have hstep1 : ∀ ks : ℤ,
        (∑' k0 : Fin n → ℤ,
          Complex.exp (-(Real.pi : ℂ) * (normSq (R.mulVec (fun i => (e (k0, ks) i : ℝ)) - u) : ℂ))) =
        ((1 / |R0.det| : ℝ) : ℂ) *
          ∑' m0 : Fin n → ℤ,
            Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (dotR ((R0ᵀ)⁻¹.mulVec (fun i => (m0 i : ℝ))) u0 : ℂ) -
                (Real.pi : ℂ) * (normSq ((R0ᵀ)⁻¹.mulVec (fun i => (m0 i : ℝ))) : ℂ)) *
              Complex.exp (-(Real.pi : ℂ) * ((r : ℂ) * (ks : ℂ) - (us : ℂ)) ^ 2 +
                2 * (Real.pi : ℂ) * Complex.I * (dotR ((R0ᵀ)⁻¹.mulVec (fun i => (m0 i : ℝ))) v : ℂ) * (ks : ℂ)) := by
      intro ks
      have hfac : ∀ k0 : Fin n → ℤ,
          Complex.exp (-(Real.pi : ℂ) * (normSq (R.mulVec (fun i => (e (k0, ks) i : ℝ)) - u) : ℂ)) =
            Complex.exp (-(Real.pi : ℂ) * ((r : ℂ) * (ks : ℂ) - (us : ℂ)) ^ 2) *
              Complex.exp (-(Real.pi : ℂ) *
                (normSq (R0.mulVec (fun i => (k0 i : ℝ)) - (fun i => u0 i - (ks : ℝ) * v i)) : ℂ)) := by
        intro k0
        rw [hnorm_split, ← Complex.exp_add]
        congr 1; push_cast; ring
      simp_rw [hfac, tsum_mul_left, ih R0 hR0_upper hR0_diag (fun i => u0 i - (ks : ℝ) * v i)]
      rw [← mul_assoc, mul_comm (Complex.exp _) ((1 / |R0.det| : ℝ) : ℂ), mul_assoc, ← tsum_mul_left]
      congr 1; refine tsum_congr fun m0 => ?_
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      have hdot_sub : dotR ((R0ᵀ)⁻¹.mulVec (fun i => (m0 i : ℝ))) (fun i => u0 i - (ks : ℝ) * v i) =
          dotR ((R0ᵀ)⁻¹.mulVec (fun i => (m0 i : ℝ))) u0 -
            (ks : ℝ) * dotR ((R0ᵀ)⁻¹.mulVec (fun i => (m0 i : ℝ))) v := by
        unfold dotR
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← mul_assoc, mul_comm _ (ks : ℝ), mul_assoc,
          ← Finset.mul_sum]
      rw [hdot_sub]; push_cast; ring
    simp_rw [hstep1, tsum_mul_left]
    have hsum_m0 : Summable (fun m0 : Fin n → ℤ =>
        Real.exp (-Real.pi * 1 * normSq ((R0ᵀ)⁻¹.mulVec (fun i => (m0 i : ℝ)) - 0))) :=
      summable_gaussian_lattice (R0ᵀ)⁻¹ (by rw [Matrix.det_nonsing_inv, Matrix.det_transpose]; exact hR0_unit.ringInverse) 1 zero_lt_one 0
    have hsum_ks : Summable (fun ks : ℤ => Real.exp (-Real.pi * (r * (ks : ℝ) - us) ^ 2)) := by
      have h1 : Summable (fun ks : ℤ => Real.exp (-(Real.pi * r ^ 2 / 2) * (ks : ℝ) ^ 2)) :=
        summable_exp_neg_mul_sq_int (by positivity)
      refine (h1.mul_left (Real.exp (Real.pi * us ^ 2))).of_nonneg_of_le
        (fun _ => (Real.exp_pos _).le) fun ks => ?_
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
      have hsq : 0 ≤ (r * (ks : ℝ) - 2 * us) ^ 2 := sq_nonneg _
      nlinarith [Real.pi_pos]
    obtain ⟨g, hg_def⟩ : ∃ g : ℤ → (Fin n → ℤ) → ℂ, g = fun (ks : ℤ) (m0 : Fin n → ℤ) =>
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (dotR ((R0ᵀ)⁻¹.mulVec (fun i => (m0 i : ℝ))) u0 : ℂ) -
            (Real.pi : ℂ) * (normSq ((R0ᵀ)⁻¹.mulVec (fun i => (m0 i : ℝ))) : ℂ)) *
          Complex.exp (-(Real.pi : ℂ) * ((r : ℂ) * (ks : ℂ) - (us : ℂ)) ^ 2 +
            2 * (Real.pi : ℂ) * Complex.I * (dotR ((R0ᵀ)⁻¹.mulVec (fun i => (m0 i : ℝ))) v : ℂ) * (ks : ℂ)) :=
      ⟨_, rfl⟩
    have hsum_mid : Summable (Function.uncurry g) := by
      refine Summable.of_norm ?_
      have hprod := hsum_ks.mul_of_nonneg hsum_m0 (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
      convert hprod using 1; ext ⟨ks, m0⟩
      simp only [Function.uncurry_apply_pair, hg_def]
      rw [norm_mul, Complex.norm_exp, Complex.norm_exp, mul_comm (Real.exp _)]
      have hre1 : (-2 * (Real.pi : ℂ) * Complex.I * (dotR ((R0ᵀ)⁻¹.mulVec (fun i => (m0 i : ℝ))) u0 : ℂ) -
          (Real.pi : ℂ) * (normSq ((R0ᵀ)⁻¹.mulVec (fun i => (m0 i : ℝ))) : ℂ)).re =
          -Real.pi * 1 * normSq ((R0ᵀ)⁻¹.mulVec (fun i => (m0 i : ℝ)) - 0) := by
        simp [sub_zero]
      have hre2 : (-(Real.pi : ℂ) * ((r : ℂ) * (ks : ℂ) - (us : ℂ)) ^ 2 +
          2 * (Real.pi : ℂ) * Complex.I * (dotR ((R0ᵀ)⁻¹.mulVec (fun i => (m0 i : ℝ))) v : ℂ) * (ks : ℂ)).re =
          -Real.pi * (r * (ks : ℝ) - us) ^ 2 := by
        have hsq : -(Real.pi : ℂ) * ((r : ℂ) * (ks : ℂ) - (us : ℂ)) ^ 2 =
            ((-Real.pi * (r * (ks : ℝ) - us) ^ 2 : ℝ) : ℂ) := by
          push_cast; ring
        rw [hsq, Complex.add_re, Complex.ofReal_re]
        simp
      rw [hre1, hre2]
    have hcomm : (∑' ks : ℤ, ∑' m0 : Fin n → ℤ, g ks m0) = ∑' m0 : Fin n → ℤ, ∑' ks : ℤ, g ks m0 :=
      (Summable.tsum_comm' (f := g) hsum_mid
        (fun ks => hsum_mid.comp_injective (Prod.mk_right_injective ks))
        (fun m0 => hsum_mid.comp_injective (Prod.mk_left_injective m0))).symm
    rw [hg_def] at hcomm
    rw [hcomm]
    have hstep2 : ∀ m0 : Fin n → ℤ,
        (∑' ks : ℤ,
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (dotR ((R0ᵀ)⁻¹.mulVec (fun i => (m0 i : ℝ))) u0 : ℂ) -
              (Real.pi : ℂ) * (normSq ((R0ᵀ)⁻¹.mulVec (fun i => (m0 i : ℝ))) : ℂ)) *
            Complex.exp (-(Real.pi : ℂ) * ((r : ℂ) * (ks : ℂ) - (us : ℂ)) ^ 2 +
              2 * (Real.pi : ℂ) * Complex.I * (dotR ((R0ᵀ)⁻¹.mulVec (fun i => (m0 i : ℝ))) v : ℂ) * (ks : ℂ))) =
        ((1 / r : ℝ) : ℂ) *
          ∑' ms : ℤ,
            Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
                (dotR ((Rᵀ)⁻¹.mulVec (fun i => (e (m0, ms) i : ℝ))) u : ℂ) -
              (Real.pi : ℂ) * (normSq ((Rᵀ)⁻¹.mulVec (fun i => (e (m0, ms) i : ℝ))) : ℂ)) := by
      intro m0
      rw [tsum_mul_left, tsum_gaussian_1d_phase r hr us (dotR ((R0ᵀ)⁻¹.mulVec (fun i => (m0 i : ℝ))) v)]
      rw [← mul_assoc, mul_comm (Complex.exp _) ((1 / r : ℝ) : ℂ), mul_assoc, ← tsum_mul_left]
      congr 1; refine tsum_congr fun ms => ?_
      rw [← Complex.exp_add]
      congr 1
      have hsnoc : (fun i : Fin (n + 1) => (e (m0, ms) i : ℝ)) = Fin.snoc (fun i => (m0 i : ℝ)) (ms : ℝ) := by
        ext i; refine Fin.lastCases (by simp [e]) (fun j => by simp [e]) i
      rw [hsnoc]
      obtain ⟨hcast, hlast⟩ := hRT_inv_cast (fun i => (m0 i : ℝ)) (ms : ℝ)
      have hdot_full : dotR ((Rᵀ)⁻¹.mulVec (Fin.snoc (fun i => (m0 i : ℝ)) (ms : ℝ))) u =
          dotR ((R0ᵀ)⁻¹.mulVec (fun i => (m0 i : ℝ))) u0 +
            (((ms : ℝ) - dotR ((R0ᵀ)⁻¹.mulVec (fun i => (m0 i : ℝ))) v) / r) * us := by
        unfold dotR
        rw [Fin.sum_univ_castSucc, hlast]
        congr 1
        refine Finset.sum_congr rfl fun j _ => by rw [hcast j]
      have hnsq_full : normSq ((Rᵀ)⁻¹.mulVec (Fin.snoc (fun i => (m0 i : ℝ)) (ms : ℝ))) =
          normSq ((R0ᵀ)⁻¹.mulVec (fun i => (m0 i : ℝ))) +
            (((ms : ℝ) - dotR ((R0ᵀ)⁻¹.mulVec (fun i => (m0 i : ℝ))) v) / r) ^ 2 := by
        unfold normSq
        rw [Fin.sum_univ_castSucc, hlast]
        congr 1
        refine Finset.sum_congr rfl fun j _ => by rw [hcast j]
      rw [hdot_full, hnsq_full]
      push_cast; ring
    simp_rw [hstep2, tsum_mul_left]
    rw [← mul_assoc]
    have hdet_inv : ((1 / |R0.det| : ℝ) : ℂ) * ((1 / r : ℝ) : ℂ) = ((1 / |R.det| : ℝ) : ℂ) := by
      rw [hR_abs_det]; push_cast; ring
    rw [hdet_inv]
    congr 1
    have hsum_rhs_real : Summable (fun m : Fin (n + 1) → ℤ =>
        Real.exp (-Real.pi * 1 * normSq ((Rᵀ)⁻¹.mulVec (fun i => (m i : ℝ)) - 0))) :=
      summable_gaussian_lattice (Rᵀ)⁻¹ (by rw [Matrix.det_nonsing_inv, Matrix.det_transpose]; exact hR_unit.ringInverse) 1 zero_lt_one 0
    have hsum_rhs : Summable (fun p : (Fin n → ℤ) × ℤ =>
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (dotR ((Rᵀ)⁻¹.mulVec (fun i => (e p i : ℝ))) u : ℂ) -
          (Real.pi : ℂ) * (normSq ((Rᵀ)⁻¹.mulVec (fun i => (e p i : ℝ))) : ℂ))) := by
      refine Summable.of_norm ?_
      have h1 := hsum_rhs_real.comp_injective e.injective
      convert h1 using 1; ext p
      rw [Complex.norm_exp]; simp [sub_zero]
    rw [← Summable.tsum_prod' hsum_rhs (fun m0 => hsum_rhs.comp_injective (Prod.mk_right_injective m0))]
    exact e.tsum_eq (fun m : Fin (n + 1) → ℤ =>
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (dotR ((Rᵀ)⁻¹.mulVec (fun i => (m i : ℝ))) u : ℂ) -
        (Real.pi : ℂ) * (normSq ((Rᵀ)⁻¹.mulVec (fun i => (m i : ℝ))) : ℂ)))

private lemma exists_qr_decomp {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsUnit A.det) :
    ∃ (Q R : Matrix (Fin n) (Fin n) ℝ),
      Qᵀ * Q = 1 ∧ (∀ i j : Fin n, j < i → R i j = 0) ∧ (∀ i : Fin n, 0 < R i i) ∧ A = Q * R := by
  let col : Fin n → EuclideanSpace ℝ (Fin n) := fun j => WithLp.toLp 2 (fun i => A i j)
  have hli : LinearIndependent ℝ col := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hmv : A.mulVec c = 0 := by
      ext i
      have hi := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v.ofLp i) hc
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        WithLp.ofLp_sum, WithLp.ofLp_smul, WithLp.ofLp_zero, col] at hi
      simpa [Matrix.mulVec, dotProduct, mul_comm] using hi
    have h0 := congrArg (Matrix.mulVec A⁻¹) hmv
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hA, Matrix.one_mulVec, Matrix.mulVec_zero] at h0
    exact congrFun h0
  have hfinrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Fintype.card (Fin n) := by
    simp
  let q : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
    InnerProductSpace.gramSchmidtOrthonormalBasis hfinrank col
  let Q : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => (q j).ofLp i
  let R : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => @inner ℝ _ _ (q i) (col j)
  refine ⟨Q, R, ?_, ?_, ?_, ?_⟩
  · ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Q, Matrix.of_apply, Matrix.one_apply]
    have hinner : @inner ℝ _ _ (q i) (q j) = ∑ k : Fin n, (q i).ofLp k * (q j).ofLp k := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    rw [← hinner, orthonormal_iff_ite.mp q.orthonormal i j]
  · intro i j hij
    simp only [R, Matrix.of_apply]
    exact InnerProductSpace.gramSchmidtOrthonormalBasis_inv_triangular hfinrank col hij
  · intro i
    simp only [R, Matrix.of_apply]
    have hgs_ne : InnerProductSpace.gramSchmidt ℝ col i ≠ 0 :=
      InnerProductSpace.gramSchmidt_ne_zero i hli
    have hnorm_ne : InnerProductSpace.gramSchmidtNormed ℝ col i ≠ 0 := by
      simp [InnerProductSpace.gramSchmidtNormed, hgs_ne]
    rw [InnerProductSpace.gramSchmidtOrthonormalBasis_apply hfinrank hnorm_ne]
    simp only [InnerProductSpace.gramSchmidtNormed, inner_smul_left, RCLike.conj_to_real]
    have hself : @inner ℝ _ _ (InnerProductSpace.gramSchmidt ℝ col i) (col i) =
        ‖InnerProductSpace.gramSchmidt ℝ col i‖ ^ 2 := by
      have hdecomp : col i = InnerProductSpace.gramSchmidt ℝ col i +
          ∑ j ∈ Finset.Iio i, (ℝ ∙ InnerProductSpace.gramSchmidt ℝ col j).starProjection (col i) := by
        rw [InnerProductSpace.gramSchmidt_def]; abel
      have horth : @inner ℝ _ _ (InnerProductSpace.gramSchmidt ℝ col i)
          (∑ j ∈ Finset.Iio i, (ℝ ∙ InnerProductSpace.gramSchmidt ℝ col j).starProjection (col i)) = 0 := by
        rw [inner_sum]
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjlt : j < i := Finset.mem_Iio.mp hj
        have hmem := Submodule.starProjection_apply_mem (ℝ ∙ InnerProductSpace.gramSchmidt ℝ col j) (col i)
        rw [Submodule.mem_span_singleton] at hmem
        obtain ⟨c, hc⟩ := hmem
        rw [← hc, inner_smul_right, InnerProductSpace.gramSchmidt_orthogonal ℝ col hjlt.ne', mul_zero]
      rw [hdecomp, inner_add_right, horth, add_zero, real_inner_self_eq_norm_sq]
    rw [hself]
    have hpos : 0 < ‖InnerProductSpace.gramSchmidt ℝ col i‖ := norm_pos_iff.mpr hgs_ne
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    exact mul_pos (inv_pos.mpr hpos) (sq_pos_of_pos hpos)
  · ext i j
    simp only [Matrix.mul_apply, Q, R, Matrix.of_apply]
    have hexp := q.sum_repr' (col j)
    have hi := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v.ofLp i) hexp
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, col] at hi
    simpa [mul_comm] using hi.symm

theorem gaussian_poisson_matrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsUnit A.det)
    (s : ℝ) (hs : 0 < s) (u : Fin n → ℝ) :
    (∑' k : Fin n → ℤ,
      Complex.exp (-(Real.pi : ℂ) * (normSq (fun i => (A.mulVec (fun j => (k j : ℝ)) i - u i) / s) : ℂ))) =
    ((s ^ n / |A.det| : ℝ) : ℂ) *
      ∑' m : Fin n → ℤ,
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
            (dotR ((Aᵀ)⁻¹.mulVec (fun j => (m j : ℝ))) u : ℂ) -
          (Real.pi : ℂ) * (s : ℂ) ^ 2 * (normSq ((Aᵀ)⁻¹.mulVec (fun j => (m j : ℝ))) : ℂ)) := by
  let As : Matrix (Fin n) (Fin n) ℝ := s⁻¹ • A
  let us : Fin n → ℝ := s⁻¹ • u
  have hAs_det : As.det = s⁻¹ ^ n * A.det := by
    simp [As, Fintype.card_fin]
  have hAs_unit : IsUnit As.det := by
    rw [hAs_det]; exact (IsUnit.pow n (isUnit_iff_ne_zero.mpr (inv_ne_zero hs.ne'))).mul hA
  obtain ⟨Q, R, hQ_orth, hR_upper, hR_diag, hQR⟩ := exists_qr_decomp As hAs_unit
  have hQ_det : |Q.det| = 1 := by
    have h1 : Q.det ^ 2 = 1 := by
      have := congrArg Matrix.det hQ_orth
      rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
      linarith [sq Q.det]
    have h2 : |Q.det| ^ 2 = 1 := by rw [sq_abs]; exact h1
    nlinarith [abs_nonneg Q.det]
  have hQ_unit : IsUnit Q.det := isUnit_iff_ne_zero.mpr (abs_pos.mp (by linarith))
  have hQ_inv : Q⁻¹ = Qᵀ := (Matrix.inv_eq_left_inv hQ_orth)
  have hQ_normSq : ∀ x : Fin n → ℝ, normSq (Q.mulVec x) = normSq x := by
    intro x
    have h1 : normSq (Q.mulVec x) = dotProduct (Q.mulVec x) (Q.mulVec x) := by
      unfold normSq dotProduct; refine Finset.sum_congr rfl fun _ _ => sq _
    have h2 : normSq x = dotProduct x x := by
      unfold normSq dotProduct; refine Finset.sum_congr rfl fun _ _ => sq _
    rw [h1, h2, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
      hQ_orth, Matrix.one_mulVec]
  have hQ_dot : ∀ x y : Fin n → ℝ, dotR (Q.mulVec x) (Q.mulVec y) = dotR x y := by
    intro x y
    change dotProduct (Q.mulVec x) (Q.mulVec y) = dotProduct x y
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
      hQ_orth, Matrix.one_mulVec]
  have hAs_invT : (Asᵀ)⁻¹ = Q * (Rᵀ)⁻¹ := by
    have hR_unit : IsUnit R.det := by
      rw [hQR, Matrix.det_mul] at hAs_unit
      exact isUnit_of_mul_isUnit_right hAs_unit
    have h1 : Asᵀ * (Q * (Rᵀ)⁻¹) = 1 := by
      rw [hQR, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ Q,
        hQ_orth, Matrix.one_mul, Matrix.mul_nonsing_inv Rᵀ (by rwa [Matrix.det_transpose])]
    exact Matrix.inv_eq_right_inv h1
  have hR_det_eq : |R.det| = |As.det| := by
    rw [hQR, Matrix.det_mul, abs_mul, hQ_det, one_mul]
  have hpois := gaussian_poisson_upperTriangular n R hR_upper hR_diag (Qᵀ.mulVec us)
  have hlhs_eq : ∀ k : Fin n → ℤ,
      normSq (fun i => (A.mulVec (fun j => (k j : ℝ)) i - u i) / s) =
        normSq (R.mulVec (fun i => (k i : ℝ)) - Qᵀ.mulVec us) := by
    intro k
    have hv : (fun i => (A.mulVec (fun j => (k j : ℝ)) i - u i) / s) =
        Q.mulVec (R.mulVec (fun i => (k i : ℝ)) - Qᵀ.mulVec us) := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, ← hQR, Matrix.mulVec_mulVec]
      have hQQT : Q * Qᵀ = 1 := by
        rw [← hQ_inv]; exact Matrix.mul_nonsing_inv Q hQ_unit
      rw [hQQT, Matrix.one_mulVec]
      ext i
      simp [As, us, Matrix.smul_mulVec, div_eq_inv_mul, mul_sub]
    rw [hv, hQ_normSq]
  have hAs_invT_scale : (Asᵀ)⁻¹ = s • (Aᵀ)⁻¹ := by
    have h1 : Asᵀ * (s • (Aᵀ)⁻¹) = 1 := by
      simp only [As, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rw [mul_inv_cancel₀ hs.ne', one_smul]
      exact Matrix.mul_nonsing_inv Aᵀ (by rwa [Matrix.det_transpose])
    exact Matrix.inv_eq_right_inv h1
  have hrhs_dot : ∀ m : Fin n → ℤ,
      dotR ((Rᵀ)⁻¹.mulVec (fun i => (m i : ℝ))) (Qᵀ.mulVec us) =
        dotR ((Aᵀ)⁻¹.mulVec (fun i => (m i : ℝ))) u := by
    intro m
    have h1 : dotR ((Rᵀ)⁻¹.mulVec (fun i => (m i : ℝ))) (Qᵀ.mulVec us) =
        dotR (Q.mulVec ((Rᵀ)⁻¹.mulVec (fun i => (m i : ℝ)))) (Q.mulVec (Qᵀ.mulVec us)) :=
      (hQ_dot _ _).symm
    have hQQT : Q * Qᵀ = 1 := by rw [← hQ_inv]; exact Matrix.mul_nonsing_inv Q hQ_unit
    rw [h1, Matrix.mulVec_mulVec, ← hAs_invT, Matrix.mulVec_mulVec, hQQT, Matrix.one_mulVec,
      hAs_invT_scale]
    unfold dotR
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [us, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
    field_simp [hs.ne']
  have hrhs_nsq : ∀ m : Fin n → ℤ,
      normSq ((Rᵀ)⁻¹.mulVec (fun i => (m i : ℝ))) =
        s ^ 2 * normSq ((Aᵀ)⁻¹.mulVec (fun i => (m i : ℝ))) := by
    intro m
    have h1 : normSq ((Rᵀ)⁻¹.mulVec (fun i => (m i : ℝ))) =
        normSq (Q.mulVec ((Rᵀ)⁻¹.mulVec (fun i => (m i : ℝ)))) := (hQ_normSq _).symm
    rw [h1, Matrix.mulVec_mulVec, ← hAs_invT, hAs_invT_scale]
    unfold normSq
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Matrix.smul_mulVec, mul_pow]
  have hdet_eq : 1 / |R.det| = s ^ n / |A.det| := by
    rw [hR_det_eq, hAs_det, abs_mul, abs_pow, abs_inv, abs_of_pos hs, inv_pow]
    field_simp [pow_ne_zero n hs.ne']
  simp_rw [hlhs_eq]
  rw [hpois, hdet_eq]
  congr 1; refine tsum_congr fun m => ?_
  rw [hrhs_dot, hrhs_nsq]
  congr 1; push_cast; ring


private lemma banaszczyk_const_lt : Real.exp (-(Real.pi - 1 / 2)) * Real.sqrt (2 * Real.pi) < 1 / 5 := by
  have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_hi : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have hsq_lt : Real.sqrt (2 * Real.pi) < 2.52 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith
  have hexp_gt : (13 : ℝ) < Real.exp (Real.pi - 1 / 2) := by
    have h1 : (2.64 : ℝ) < Real.pi - 1 / 2 := by linarith
    have h2 : Real.exp (2.64 : ℝ) < Real.exp (Real.pi - 1 / 2) := Real.exp_lt_exp.mpr h1
    have h3 := Real.sum_le_exp_of_nonneg (x := (2.64 : ℝ)) (by norm_num) 6
    simp [Finset.sum_range_succ, Nat.factorial] at h3
    linarith
  rw [Real.exp_neg]
  have hexp_pos : 0 < Real.exp (Real.pi - 1 / 2) := Real.exp_pos _
  rw [inv_mul_lt_iff₀ hexp_pos]
  nlinarith [Real.sqrt_nonneg (2 * Real.pi)]

private lemma banaszczyk_tail_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsUnit A.det)
    (u : Fin n → ℝ) :
    (∑' k : Fin n → ℤ,
      if (n : ℝ) < normSq (A.mulVec (fun i => (k i : ℝ)) - u)
      then Real.exp (-Real.pi * normSq (A.mulVec (fun i => (k i : ℝ)) - u))
      else 0) ≤
    ((1 / 5 : ℝ) ^ n) *
      ∑' k : Fin n → ℤ, Real.exp (-Real.pi * normSq (A.mulVec (fun i => (k i : ℝ)))) := by
  let α : ℝ := 1 - 1 / (2 * Real.pi)
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hα_pos : 0 < α := by
    have : 1 / (2 * Real.pi) < 1 := by rw [div_lt_one (by positivity)]; linarith
    linarith
  have h1mα : 1 - α = 1 / (2 * Real.pi) := by ring
  have h1mα_pos : 0 < 1 - α := by rw [h1mα]; positivity
  let s : ℝ := Real.sqrt (2 * Real.pi)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
  have hinv_s2 : 1 / s ^ 2 = 1 - α := by rw [hs_sq, h1mα]
  have hpt : ∀ k : Fin n → ℤ,
      (if (n : ℝ) < normSq (A.mulVec (fun i => (k i : ℝ)) - u)
       then Real.exp (-Real.pi * normSq (A.mulVec (fun i => (k i : ℝ)) - u))
       else 0) ≤
      Real.exp (-Real.pi * α * (n : ℝ)) *
        Real.exp (-Real.pi * (1 - α) * normSq (A.mulVec (fun i => (k i : ℝ)) - u)) := by
    intro k
    split_ifs with hlt
    · rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hpa : 0 < Real.pi * α := mul_pos Real.pi_pos hα_pos
      nlinarith
    · positivity
  have hsum_big : Summable (fun k : Fin n → ℤ =>
      Real.exp (-Real.pi * (1 - α) * normSq (A.mulVec (fun i => (k i : ℝ)) - u))) :=
    summable_gaussian_lattice A hA (1 - α) h1mα_pos u
  have hsum_tail : Summable (fun k : Fin n → ℤ =>
      if (n : ℝ) < normSq (A.mulVec (fun i => (k i : ℝ)) - u)
      then Real.exp (-Real.pi * normSq (A.mulVec (fun i => (k i : ℝ)) - u))
      else 0) :=
    (hsum_big.mul_left _).of_nonneg_of_le (fun k => by split_ifs <;> positivity) hpt
  have hle1 : (∑' k : Fin n → ℤ,
      if (n : ℝ) < normSq (A.mulVec (fun i => (k i : ℝ)) - u)
      then Real.exp (-Real.pi * normSq (A.mulVec (fun i => (k i : ℝ)) - u))
      else 0) ≤
      Real.exp (-Real.pi * α * (n : ℝ)) *
        ∑' k : Fin n → ℤ, Real.exp (-Real.pi * (1 - α) * normSq (A.mulVec (fun i => (k i : ℝ)) - u)) := by
    rw [← tsum_mul_left]
    exact hsum_tail.tsum_le_tsum hpt (hsum_big.mul_left _)
  have hpois_s := gaussian_poisson_matrix A hA s hs_pos u
  have hpois_1 := gaussian_poisson_matrix A hA 1 zero_lt_one 0
  have hscale_nsq : ∀ k : Fin n → ℤ,
      normSq (fun i => (A.mulVec (fun j => (k j : ℝ)) i - u i) / s) =
        (1 - α) * normSq (A.mulVec (fun j => (k j : ℝ)) - u) := by
    intro k
    unfold normSq
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [div_pow, ← hinv_s2]; simp [div_eq_inv_mul, mul_comm]
  have hre_s : (∑' k : Fin n → ℤ,
      Real.exp (-Real.pi * (1 - α) * normSq (A.mulVec (fun i => (k i : ℝ)) - u))) ≤
      (s ^ n / |A.det|) *
        ∑' m : Fin n → ℤ, Real.exp (-Real.pi * normSq ((Aᵀ)⁻¹.mulVec (fun j => (m j : ℝ)))) := by
    have hlhs_re : (∑' k : Fin n → ℤ,
        Complex.exp (-(Real.pi : ℂ) * (normSq (fun i => (A.mulVec (fun j => (k j : ℝ)) i - u i) / s) : ℂ))) =
        ((∑' k : Fin n → ℤ, Real.exp (-Real.pi * (1 - α) * normSq (A.mulVec (fun i => (k i : ℝ)) - u)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]
      refine tsum_congr fun k => ?_
      rw [hscale_nsq, Complex.ofReal_exp]
      congr 1; push_cast; ring
    have hnonneg_lhs : 0 ≤ ∑' k : Fin n → ℤ,
        Real.exp (-Real.pi * (1 - α) * normSq (A.mulVec (fun i => (k i : ℝ)) - u)) :=
      tsum_nonneg fun _ => (Real.exp_pos _).le
    have hnorm := congrArg norm hpois_s
    rw [hlhs_re, Complex.norm_real, Real.norm_of_nonneg hnonneg_lhs, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hnorm
    rw [hnorm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hsum_dual_1 : Summable (fun m : Fin n → ℤ =>
        Real.exp (-Real.pi * normSq ((Aᵀ)⁻¹.mulVec (fun j => (m j : ℝ))))) := by
      simpa [mul_one, sub_zero] using summable_gaussian_lattice (Aᵀ)⁻¹
        (by rw [Matrix.det_nonsing_inv, Matrix.det_transpose]; exact hA.ringInverse) 1 zero_lt_one 0
    have hsum_dual_s : Summable (fun m : Fin n → ℤ =>
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
            (dotR ((Aᵀ)⁻¹.mulVec (fun j => (m j : ℝ))) u : ℂ) -
          (Real.pi : ℂ) * (s : ℂ) ^ 2 * (normSq ((Aᵀ)⁻¹.mulVec (fun j => (m j : ℝ))) : ℂ))) := by
      refine Summable.of_norm ?_
      refine hsum_dual_1.of_nonneg_of_le (fun _ => norm_nonneg _) fun m => ?_
      rw [Complex.norm_exp]
      have hre_eq : (-2 * (Real.pi : ℂ) * Complex.I *
            (dotR ((Aᵀ)⁻¹.mulVec (fun j => (m j : ℝ))) u : ℂ) -
          (Real.pi : ℂ) * (s : ℂ) ^ 2 * (normSq ((Aᵀ)⁻¹.mulVec (fun j => (m j : ℝ))) : ℂ)).re =
          -Real.pi * s ^ 2 * normSq ((Aᵀ)⁻¹.mulVec (fun j => (m j : ℝ))) := by
        simp [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, pow_two]
      rw [hre_eq]
      apply Real.exp_le_exp.mpr
      have hs2_ge1 : 1 ≤ s ^ 2 := by rw [hs_sq]; linarith
      have hnsq_nn := normSq_nonneg ((Aᵀ)⁻¹.mulVec (fun j => (m j : ℝ)))
      nlinarith [Real.pi_pos, mul_nonneg (show 0 ≤ s ^ 2 - 1 by linarith) hnsq_nn]
    calc ‖∑' m : Fin n → ℤ,
            Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
                (dotR ((Aᵀ)⁻¹.mulVec (fun j => (m j : ℝ))) u : ℂ) -
              (Real.pi : ℂ) * (s : ℂ) ^ 2 * (normSq ((Aᵀ)⁻¹.mulVec (fun j => (m j : ℝ))) : ℂ))‖
        ≤ ∑' m : Fin n → ℤ,
            ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I *
                (dotR ((Aᵀ)⁻¹.mulVec (fun j => (m j : ℝ))) u : ℂ) -
              (Real.pi : ℂ) * (s : ℂ) ^ 2 * (normSq ((Aᵀ)⁻¹.mulVec (fun j => (m j : ℝ))) : ℂ))‖ :=
          norm_tsum_le_tsum_norm hsum_dual_s.norm
      _ ≤ ∑' m : Fin n → ℤ, Real.exp (-Real.pi * normSq ((Aᵀ)⁻¹.mulVec (fun j => (m j : ℝ)))) := by
          refine hsum_dual_s.norm.tsum_le_tsum (fun m => ?_) hsum_dual_1
          rw [Complex.norm_exp]
          have hre_eq : (-2 * (Real.pi : ℂ) * Complex.I *
                (dotR ((Aᵀ)⁻¹.mulVec (fun j => (m j : ℝ))) u : ℂ) -
              (Real.pi : ℂ) * (s : ℂ) ^ 2 * (normSq ((Aᵀ)⁻¹.mulVec (fun j => (m j : ℝ))) : ℂ)).re =
              -Real.pi * s ^ 2 * normSq ((Aᵀ)⁻¹.mulVec (fun j => (m j : ℝ))) := by
            simp [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
              Complex.I_re, Complex.I_im, pow_two]
          rw [hre_eq]
          apply Real.exp_le_exp.mpr
          have hs2_ge1 : 1 ≤ s ^ 2 := by rw [hs_sq]; linarith
          have hnsq_nn := normSq_nonneg ((Aᵀ)⁻¹.mulVec (fun j => (m j : ℝ)))
          nlinarith [Real.pi_pos, mul_nonneg (show 0 ≤ s ^ 2 - 1 by linarith) hnsq_nn]
  have hzero_eq : (1 / |A.det|) *
      ∑' m : Fin n → ℤ, Real.exp (-Real.pi * normSq ((Aᵀ)⁻¹.mulVec (fun j => (m j : ℝ)))) =
      ∑' k : Fin n → ℤ, Real.exp (-Real.pi * normSq (A.mulVec (fun i => (k i : ℝ)))) := by
    have hre := congrArg Complex.re hpois_1
    have hlhs : (∑' k : Fin n → ℤ,
        Complex.exp (-(Real.pi : ℂ) * (normSq (fun i => (A.mulVec (fun j => (k j : ℝ)) i - (0 : Fin n → ℝ) i) / 1) : ℂ))) =
        ((∑' k : Fin n → ℤ, Real.exp (-Real.pi * normSq (A.mulVec (fun j => (k j : ℝ)))) : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]; refine tsum_congr fun k => ?_
      rw [Complex.ofReal_exp]; congr 1; simp
    have hrhs : (∑' m : Fin n → ℤ,
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (dotR ((Aᵀ)⁻¹.mulVec (fun j => (m j : ℝ))) 0 : ℂ) -
          (Real.pi : ℂ) * ((1 : ℝ) : ℂ) ^ 2 * (normSq ((Aᵀ)⁻¹.mulVec (fun j => (m j : ℝ))) : ℂ))) =
        ((∑' m : Fin n → ℤ, Real.exp (-Real.pi * normSq ((Aᵀ)⁻¹.mulVec (fun j => (m j : ℝ)))) : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]; refine tsum_congr fun m => ?_
      rw [Complex.ofReal_exp]; congr 1; simp [dotR]
    rw [hlhs, hrhs] at hre
    simp only [one_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
    exact hre.symm
  have hconst_pow : Real.exp (-Real.pi * α * (n : ℝ)) * s ^ n ≤ (1 / 5 : ℝ) ^ n := by
    have h1 : Real.exp (-Real.pi * α * (n : ℝ)) = (Real.exp (-(Real.pi - 1 / 2))) ^ n := by
      rw [← Real.exp_nat_mul]
      congr 1; unfold α; field_simp [Real.pi_pos.ne']
    rw [h1, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) banaszczyk_const_lt.le n
  have hsum_nn : 0 ≤ ∑' k : Fin n → ℤ, Real.exp (-Real.pi * normSq (A.mulVec (fun i => (k i : ℝ)))) :=
    tsum_nonneg fun _ => (Real.exp_pos _).le
  calc (∑' k : Fin n → ℤ,
          if (n : ℝ) < normSq (A.mulVec (fun i => (k i : ℝ)) - u)
          then Real.exp (-Real.pi * normSq (A.mulVec (fun i => (k i : ℝ)) - u))
          else 0)
      ≤ Real.exp (-Real.pi * α * (n : ℝ)) *
          ((s ^ n / |A.det|) * ∑' m : Fin n → ℤ, Real.exp (-Real.pi * normSq ((Aᵀ)⁻¹.mulVec (fun j => (m j : ℝ))))) :=
        hle1.trans (mul_le_mul_of_nonneg_left hre_s (Real.exp_pos _).le)
    _ = (Real.exp (-Real.pi * α * (n : ℝ)) * s ^ n) *
          ((1 / |A.det|) * ∑' m : Fin n → ℤ, Real.exp (-Real.pi * normSq ((Aᵀ)⁻¹.mulVec (fun j => (m j : ℝ))))) := by
        ring
    _ = (Real.exp (-Real.pi * α * (n : ℝ)) * s ^ n) *
          ∑' k : Fin n → ℤ, Real.exp (-Real.pi * normSq (A.mulVec (fun i => (k i : ℝ)))) := by
        rw [hzero_eq]
    _ ≤ ((1 / 5 : ℝ) ^ n) *
          ∑' k : Fin n → ℤ, Real.exp (-Real.pi * normSq (A.mulVec (fun i => (k i : ℝ)))) :=
        mul_le_mul_of_nonneg_right hconst_pow hsum_nn

theorem banaszczyk_euclidean_transference {n : ℕ} (hn : 1 ≤ n)
    (B : Matrix (Fin n) (Fin n) ℝ) (hB : IsUnit B.det)
    (hmin : ∀ d : Fin n → ℤ, d ≠ 0 → 1 ≤ normSq (B.mulVec (fun i => (d i : ℝ))))
    (u : Fin n → ℝ) :
    ∃ k : Fin n → ℤ, normSq ((Bᵀ)⁻¹.mulVec (fun i => (k i : ℝ)) - u) ≤ 4 * (n : ℝ) ^ 2 := by
  let t : ℝ := 2 * Real.sqrt (n : ℝ)
  have ht : 0 < t := by positivity
  let Bnew : Matrix (Fin n) (Fin n) ℝ := t • B
  let A : Matrix (Fin n) (Fin n) ℝ := (Bnewᵀ)⁻¹
  have hBnew_unit : IsUnit Bnew.det := by
    rw [Matrix.det_smul, Fintype.card_fin]
    exact (IsUnit.pow n (isUnit_iff_ne_zero.mpr ht.ne')).mul hB
  have hA_unit : IsUnit A.det := by
    rw [Matrix.det_nonsing_inv, Matrix.det_transpose]; exact hBnew_unit.ringInverse
  have hAT_inv : (Aᵀ)⁻¹ = Bnew := by
    simp only [A, Matrix.transpose_nonsing_inv, Matrix.transpose_transpose]
    exact Matrix.nonsing_inv_nonsing_inv Bnew hBnew_unit
  have hdual_gt : ∀ d : Fin n → ℤ, d ≠ 0 → (n : ℝ) < normSq (Bnew.mulVec (fun i => (d i : ℝ))) := by
    intro d hd
    have h1 := hmin d hd
    have hsc : normSq (Bnew.mulVec (fun i => (d i : ℝ))) = t ^ 2 * normSq (B.mulVec (fun i => (d i : ℝ))) := by
      unfold normSq; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      simp [Bnew, Matrix.smul_mulVec, mul_pow]
    have ht2 : t ^ 2 = 4 * (n : ℝ) := by
      simp only [t, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring
    rw [hsc, ht2]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    nlinarith
  let Sdual : ℝ := ∑' d : Fin n → ℤ, Real.exp (-Real.pi * normSq (Bnew.mulVec (fun i => (d i : ℝ))))
  let Sdual_nz : ℝ := ∑' d : Fin n → ℤ,
    if d ≠ 0 then Real.exp (-Real.pi * normSq (Bnew.mulVec (fun i => (d i : ℝ)))) else 0
  have hsum_Bnew : Summable (fun d : Fin n → ℤ =>
      Real.exp (-Real.pi * normSq (Bnew.mulVec (fun i => (d i : ℝ))))) := by
    simpa [mul_one, sub_zero] using summable_gaussian_lattice Bnew hBnew_unit 1 zero_lt_one 0
  have hSdual_split : Sdual = 1 + Sdual_nz := by
    have hnsq0 : normSq (Bnew.mulVec (fun i => ((0 : Fin n → ℤ) i : ℝ))) = 0 := by
      have hz : (fun i : Fin n => ((0 : Fin n → ℤ) i : ℝ)) = 0 := by ext i; simp
      rw [hz, Matrix.mulVec_zero]; simp [normSq]
    have h0 : Real.exp (-Real.pi * normSq (Bnew.mulVec (fun i => ((0 : Fin n → ℤ) i : ℝ)))) = 1 := by
      rw [hnsq0]; simp
    have hpart : ∀ d : Fin n → ℤ,
        Real.exp (-Real.pi * normSq (Bnew.mulVec (fun i => (d i : ℝ)))) =
          (if d = 0 then 1 else 0) +
            (if d ≠ 0 then Real.exp (-Real.pi * normSq (Bnew.mulVec (fun i => (d i : ℝ)))) else 0) := by
      intro d; by_cases hd : d = 0
      · subst hd
        simp only [↓reduceIte, ne_eq, not_true_eq_false, add_zero]
        exact h0
      · simp [hd]
    have hsum_nz : Summable (fun d : Fin n → ℤ =>
        if d ≠ 0 then Real.exp (-Real.pi * normSq (Bnew.mulVec (fun i => (d i : ℝ)))) else 0) :=
      hsum_Bnew.of_nonneg_of_le (fun d => by split_ifs <;> positivity)
        (fun d => by split_ifs; exact le_rfl; exact (Real.exp_pos _).le)
    have hsum_0 : Summable (fun d : Fin n → ℤ => if d = (0 : Fin n → ℤ) then (1 : ℝ) else 0) :=
      summable_of_ne_finset_zero (s := {0}) fun d hd => by simp [Finset.notMem_singleton.mp hd]
    calc Sdual = ∑' d : Fin n → ℤ, ((if d = 0 then (1 : ℝ) else 0) +
            (if d ≠ 0 then Real.exp (-Real.pi * normSq (Bnew.mulVec (fun i => (d i : ℝ)))) else 0)) :=
          tsum_congr hpart
      _ = (∑' d : Fin n → ℤ, if d = 0 then (1 : ℝ) else 0) + Sdual_nz := hsum_0.tsum_add hsum_nz
      _ = 1 + Sdual_nz := by rw [tsum_ite_eq]
  have hnz_eq_tail : Sdual_nz = ∑' d : Fin n → ℤ,
      if (n : ℝ) < normSq (Bnew.mulVec (fun i => (d i : ℝ)) - 0)
      then Real.exp (-Real.pi * normSq (Bnew.mulVec (fun i => (d i : ℝ)) - 0))
      else 0 := by
    refine tsum_congr fun d => ?_
    simp only [sub_zero]
    by_cases hd : d = 0
    · subst hd
      have h0 : normSq (Bnew.mulVec (fun i => ((0 : Fin n → ℤ) i : ℝ))) = 0 := by
        have hz : (fun i : Fin n => ((0 : Fin n → ℤ) i : ℝ)) = 0 := by ext i; simp
        rw [hz, Matrix.mulVec_zero]; simp [normSq]
      have hnot : ¬ (n : ℝ) < 0 := not_lt.mpr (Nat.cast_nonneg n)
      rw [h0]; simp [hnot]
    · simp [hd, hdual_gt d hd]
  have htail_dual := banaszczyk_tail_bound Bnew hBnew_unit 0
  rw [← hnz_eq_tail] at htail_dual
  have h15_pow : (1 / 5 : ℝ) ^ n ≤ 1 / 5 := by
    have : (1 / 5 : ℝ) ^ n ≤ (1 / 5 : ℝ) ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
    simpa using this
  have hSdual_nn : 0 ≤ Sdual := tsum_nonneg fun _ => (Real.exp_pos _).le
  have hSdual_nz_le : Sdual_nz ≤ (1 / 5) * Sdual :=
    htail_dual.trans (mul_le_mul_of_nonneg_right h15_pow hSdual_nn)
  have hSdual_le : Sdual ≤ 5 / 4 := by linarith [hSdual_split]
  have hSdual_nz_quarter : Sdual_nz ≤ 1 / 4 := by linarith
  let us : Fin n → ℝ := t⁻¹ • u
  have hpois := gaussian_poisson_matrix A hA_unit 1 zero_lt_one us
  have hA_det_pos : 0 < |A.det| := abs_pos.mpr (isUnit_iff_ne_zero.mp hA_unit)
  have hcoset_ge : (3 / 4 : ℝ) / |A.det| ≤
      ∑' k : Fin n → ℤ, Real.exp (-Real.pi * normSq (A.mulVec (fun i => (k i : ℝ)) - us)) := by
    have hre := congrArg Complex.re hpois
    have hlhs : (∑' k : Fin n → ℤ,
        Complex.exp (-(Real.pi : ℂ) * (normSq (fun i => (A.mulVec (fun j => (k j : ℝ)) i - us i) / 1) : ℂ))) =
        ((∑' k : Fin n → ℤ, Real.exp (-Real.pi * normSq (A.mulVec (fun i => (k i : ℝ)) - us)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]; refine tsum_congr fun k => ?_
      have harg : (fun i => (A.mulVec (fun j => (k j : ℝ)) i - us i) / 1) = A.mulVec (fun i => (k i : ℝ)) - us := by
        ext i; simp
      rw [harg, Complex.ofReal_exp]; congr 1; push_cast; ring
    rw [hlhs, Complex.ofReal_re] at hre
    rw [hre]
    simp only [one_pow, hAT_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [show (3 / 4 : ℝ) / |A.det| = (1 / |A.det|) * (3 / 4) by ring]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    let g : (Fin n → ℤ) → ℂ := fun d =>
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (dotR (Bnew.mulVec (fun j => (d j : ℝ))) us : ℂ) -
        (Real.pi : ℂ) * ((1 : ℝ) : ℂ) ^ 2 * (normSq (Bnew.mulVec (fun j => (d j : ℝ))) : ℂ))
    have hg_sum : Summable g := by
      refine Summable.of_norm ?_
      convert hsum_Bnew using 1; ext d; rw [Complex.norm_exp]; simp
    rw [Complex.re_tsum hg_sum]
    have hg0 : (g 0).re = 1 := by
      have hz : Bnew.mulVec (fun j => ((0 : Fin n → ℤ) j : ℝ)) = 0 := by
        have h0 : (fun j : Fin n => ((0 : Fin n → ℤ) j : ℝ)) = 0 := by ext i; simp
        rw [h0, Matrix.mulVec_zero]
      dsimp only [g]
      rw [hz]
      simp [normSq, dotR]
    have hre_ge : ∀ d : Fin n → ℤ,
        (if d = 0 then (1 : ℝ) else 0) -
          (if d ≠ 0 then Real.exp (-Real.pi * normSq (Bnew.mulVec (fun i => (d i : ℝ)))) else 0) ≤ (g d).re := by
      intro d
      by_cases hd : d = 0
      · subst hd; simp [hg0]
      · simp only [hd, ite_false, ite_true, ne_eq, not_false_eq_true, zero_sub]
        have h1 : -(g d).re ≤ ‖g d‖ := (neg_le_abs _).trans (Complex.abs_re_le_norm (g d))
        have h2 : ‖g d‖ = Real.exp (-Real.pi * normSq (Bnew.mulVec (fun i => (d i : ℝ)))) := by
          rw [Complex.norm_exp]; simp
        linarith
    have hsum_nz : Summable (fun d : Fin n → ℤ =>
        if d ≠ 0 then Real.exp (-Real.pi * normSq (Bnew.mulVec (fun i => (d i : ℝ)))) else 0) :=
      hsum_Bnew.of_nonneg_of_le (fun d => by split_ifs <;> positivity)
        (fun d => by split_ifs; exact le_rfl; exact (Real.exp_pos _).le)
    have hsum_0 : Summable (fun d : Fin n → ℤ => if d = (0 : Fin n → ℤ) then (1 : ℝ) else 0) :=
      summable_of_ne_finset_zero (s := {0}) fun d hd => by simp [Finset.notMem_singleton.mp hd]
    have htsum_le := (hsum_0.sub hsum_nz).tsum_le_tsum hre_ge (Complex.reCLM.summable hg_sum)
    rw [hsum_0.tsum_sub hsum_nz, tsum_ite_eq] at htsum_le
    linarith
  have hzero_A : ∑' k : Fin n → ℤ, Real.exp (-Real.pi * normSq (A.mulVec (fun i => (k i : ℝ)))) =
      (1 / |A.det|) * Sdual := by
    have hre := congrArg Complex.re (gaussian_poisson_matrix A hA_unit 1 zero_lt_one 0)
    have hlhs : (∑' k : Fin n → ℤ,
        Complex.exp (-(Real.pi : ℂ) * (normSq (fun i => (A.mulVec (fun j => (k j : ℝ)) i - (0 : Fin n → ℝ) i) / 1) : ℂ))) =
        ((∑' k : Fin n → ℤ, Real.exp (-Real.pi * normSq (A.mulVec (fun i => (k i : ℝ)))) : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]; refine tsum_congr fun k => ?_
      rw [Complex.ofReal_exp]; congr 1; simp
    have hrhs : (∑' d : Fin n → ℤ,
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (dotR (Bnew.mulVec (fun j => (d j : ℝ))) 0 : ℂ) -
          (Real.pi : ℂ) * ((1 : ℝ) : ℂ) ^ 2 * (normSq (Bnew.mulVec (fun j => (d j : ℝ))) : ℂ))) =
        (Sdual : ℂ) := by
      rw [Complex.ofReal_tsum]; refine tsum_congr fun d => ?_
      rw [Complex.ofReal_exp]; congr 1; simp [dotR]
    rw [hAT_inv, hlhs, hrhs] at hre
    simp only [one_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
    exact hre
  have htail_A := banaszczyk_tail_bound A hA_unit us
  rw [hzero_A] at htail_A
  have htail_lt : (∑' k : Fin n → ℤ,
      if (n : ℝ) < normSq (A.mulVec (fun i => (k i : ℝ)) - us)
      then Real.exp (-Real.pi * normSq (A.mulVec (fun i => (k i : ℝ)) - us))
      else 0) <
      ∑' k : Fin n → ℤ, Real.exp (-Real.pi * normSq (A.mulVec (fun i => (k i : ℝ)) - us)) := by
    have h1 : (1 / 5 : ℝ) ^ n * ((1 / |A.det|) * Sdual) ≤ (1 / 4) / |A.det| := by
      have : (1 / 5 : ℝ) ^ n * Sdual ≤ 1 / 4 := by
        have := mul_le_mul h15_pow hSdual_le hSdual_nn (by norm_num)
        linarith
      calc (1 / 5 : ℝ) ^ n * ((1 / |A.det|) * Sdual)
          = ((1 / 5 : ℝ) ^ n * Sdual) / |A.det| := by ring
        _ ≤ (1 / 4) / |A.det| := div_le_div_of_nonneg_right this hA_det_pos.le
    have hstrict : (1 / 4 : ℝ) / |A.det| < (3 / 4 : ℝ) / |A.det| :=
      div_lt_div_of_pos_right (by norm_num) hA_det_pos
    linarith
  have hex : ∃ k : Fin n → ℤ, normSq (A.mulVec (fun i => (k i : ℝ)) - us) ≤ (n : ℝ) := by
    by_contra hno
    push Not at hno
    have heq : (∑' k : Fin n → ℤ,
        if (n : ℝ) < normSq (A.mulVec (fun i => (k i : ℝ)) - us)
        then Real.exp (-Real.pi * normSq (A.mulVec (fun i => (k i : ℝ)) - us))
        else 0) =
        ∑' k : Fin n → ℤ, Real.exp (-Real.pi * normSq (A.mulVec (fun i => (k i : ℝ)) - us)) := by
      exact tsum_congr fun k => by simp [hno k]
    linarith
  obtain ⟨k, hk⟩ := hex
  refine ⟨k, ?_⟩
  have hA_eq : A = t⁻¹ • (Bᵀ)⁻¹ := by
    have h1 : Bnewᵀ * (t⁻¹ • (Bᵀ)⁻¹) = 1 := by
      simp only [Bnew, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rw [inv_mul_cancel₀ ht.ne', one_smul]
      exact Matrix.mul_nonsing_inv Bᵀ (by rwa [Matrix.det_transpose])
    exact Matrix.inv_eq_right_inv h1
  have hsc : normSq (A.mulVec (fun i => (k i : ℝ)) - us) =
      t⁻¹ ^ 2 * normSq ((Bᵀ)⁻¹.mulVec (fun i => (k i : ℝ)) - u) := by
    unfold normSq; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    simp [hA_eq, us, Matrix.smul_mulVec, ← mul_sub, mul_pow]
  rw [hsc] at hk
  have ht2 : t ^ 2 = 4 * (n : ℝ) := by
    simp only [t, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring
  have hmul := mul_le_mul_of_nonneg_left hk (sq_nonneg t)
  rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ ht.ne', one_pow, one_mul, ht2] at hmul
  linarith


theorem isIntegral_coeff_div_X_sub_C {Q : ℤ[X]} {α : ℂ} (hroot : (toC Q).eval α = 0) (j : ℕ) :
    IsIntegral ℤ (((toC Q) /ₘ (Polynomial.X - Polynomial.C α)).coeff j) := by
  by_cases hQ0 : Q = 0
  · subst hQ0; rw [AuxCommon.toC, Polynomial.map_zero, Polynomial.zero_divByMonic, coeff_zero]
    exact isIntegral_zero
  let n := Q.natDegree
  let q := (toC Q) /ₘ (Polynomial.X - Polynomial.C α)
  have hmon : (Polynomial.X - Polynomial.C α).Monic := Polynomial.monic_X_sub_C α
  have hdiv : toC Q = (Polynomial.X - Polynomial.C α) * q := by
    have hrem : (toC Q) %ₘ (Polynomial.X - Polynomial.C α) = 0 := by
      rw [Polynomial.modByMonic_X_sub_C_eq_C_eval, hroot, map_zero]
    have h1 := (Polynomial.modByMonic_add_div (toC Q) (Polynomial.X - Polynomial.C α)).symm
    rw [hrem, zero_add] at h1
    exact h1
  have hcoeff_zero : ∀ k ≥ n, q.coeff k = 0 := by
    intro k hk
    by_cases hq0 : q = 0
    · rw [hq0, coeff_zero]
    · apply Polynomial.coeff_eq_zero_of_natDegree_lt
      have hdeg := congrArg Polynomial.natDegree hdiv
      rw [AuxCommon.natDegree_toC, Polynomial.natDegree_mul hmon.ne_zero hq0,
        Polynomial.natDegree_X_sub_C] at hdeg
      omega
  by_cases hjn : n ≤ j
  · rw [hcoeff_zero j hjn]; exact isIntegral_zero
  have hrec0 : -(α * q.coeff 0) = (Q.coeff 0 : ℂ) := by
    have h := congrArg (fun p : ℂ[X] => p.coeff 0) hdiv
    simp only [AuxCommon.toC, Polynomial.coeff_map, Int.coe_castRingHom,
      sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul_zero,
      Polynomial.coeff_C_mul, zero_sub] at h
    exact h.symm
  have hrec : ∀ k : ℕ, q.coeff k - α * q.coeff (k + 1) = (Q.coeff (k + 1) : ℂ) := by
    intro k
    have h := congrArg (fun p : ℂ[X] => p.coeff (k + 1)) hdiv
    simp only [AuxCommon.toC, Polynomial.coeff_map, Int.coe_castRingHom,
      sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul,
      Polynomial.coeff_C_mul] at h
    exact h.symm
  let S : Finset ℂ := insert (1 : ℂ) ((Finset.range n).image (fun r => q.coeff r))
  let M : Submodule ℤ ℂ := Submodule.span ℤ (S : Set ℂ)
  have hM_fg : M.FG := ⟨S, rfl⟩
  have h1_mem : (1 : ℂ) ∈ M := Submodule.subset_span (Finset.mem_insert_self 1 _)
  have hq_mem : ∀ r : ℕ, q.coeff r ∈ M := by
    intro r
    by_cases hr : r < n
    · exact Submodule.subset_span (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr hr, rfl⟩))
    · rw [hcoeff_zero r (not_lt.mp hr)]; exact M.zero_mem
  have hprod_mem : ∀ d : ℕ, ∀ r : ℕ, q.coeff (n - d) * q.coeff r ∈ M := by
    intro d
    induction d with
    | zero =>
      intro r
      rw [Nat.sub_zero, hcoeff_zero n le_rfl, zero_mul]
      exact M.zero_mem
    | succ d ih =>
      intro r
      by_cases hd : n ≤ d
      · have hsub : n - (d + 1) = 0 := by omega
        have hsub0 : n - d = 0 := by omega
        rw [hsub]; rw [hsub0] at ih
        exact ih r
      · have hsucc : n - (d + 1) + 1 = n - d := by omega
        have hstep : q.coeff (n - (d + 1)) = (Q.coeff (n - d) : ℂ) + α * q.coeff (n - d) := by
          have := hrec (n - (d + 1)); rw [hsucc] at this; linear_combination this
        rw [hstep, add_mul]
        refine M.add_mem ?_ ?_
        · simpa [zsmul_eq_mul] using M.smul_mem (Q.coeff (n - d)) (hq_mem r)
        · cases r with
          | zero =>
            have heq : α * q.coeff (n - d) * q.coeff 0 = -(Q.coeff 0 : ℂ) * q.coeff (n - d) := by
              linear_combination -q.coeff (n - d) * hrec0
            rw [heq]
            simpa [zsmul_eq_mul] using M.smul_mem (-Q.coeff 0) (hq_mem (n - d))
          | succ r' =>
            have heq : α * q.coeff (n - d) * q.coeff (r' + 1) =
                q.coeff (n - d) * q.coeff r' - (Q.coeff (r' + 1) : ℂ) * q.coeff (n - d) := by
              linear_combination -q.coeff (n - d) * hrec r'
            rw [heq]
            exact M.sub_mem (ih r') (by simpa [zsmul_eq_mul] using M.smul_mem (Q.coeff (r' + 1)) (hq_mem (n - d)))
  have hmul_closed : ∀ x ∈ M, q.coeff j * x ∈ M := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · intro y hy
      rw [Finset.mem_coe, Finset.mem_insert] at hy
      rcases hy with rfl | hy'
      · rw [mul_one]; exact hq_mem j
      · rw [Finset.mem_image] at hy'
        obtain ⟨r, _, rfl⟩ := hy'
        have hj_eq : j = n - (n - j) := by omega
        rw [hj_eq]; exact hprod_mem (n - j) r
    · rw [mul_zero]; exact M.zero_mem
    · intro x y _ _ hx hy; rw [mul_add]; exact M.add_mem hx hy
    · intro c x _ hx; simp only [zsmul_eq_mul]; rw [mul_left_comm]
      simpa [zsmul_eq_mul] using M.smul_mem c hx
  let f : M →ₗ[ℤ] M :=
    { toFun := fun x => ⟨q.coeff j * x.1, hmul_closed x.1 x.2⟩
      map_add' := fun x y => Subtype.ext (mul_add _ _ _)
      map_smul' := fun c x => Subtype.ext (by simp [zsmul_eq_mul, mul_left_comm]) }
  have hch := LinearMap.aeval_self_charpoly f
  have hev : ∀ (p : ℤ[X]) (x : M), (Polynomial.aeval f p x).1 = Polynomial.aeval (q.coeff j) p * x.1 := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p1 p2 ih1 ih2 =>
      intro x; simp only [map_add, LinearMap.add_apply, Submodule.coe_add, ih1, ih2, add_mul]
    | monomial k c =>
      intro x
      have hpow : ∀ m : ℕ, ((f ^ m) x).1 = (q.coeff j) ^ m * x.1 := by
        intro m; induction m with
        | zero => simp
        | succ m ihm =>
          rw [pow_succ', mul_apply_eq_comp]
          change q.coeff j * ((f ^ m) x).1 = (q.coeff j) ^ (m + 1) * x.1
          rw [ihm, pow_succ', mul_assoc]
      rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, algebraMap_int_eq, algebraMap_int_eq, mul_apply_eq_comp]
      have hcast : ∀ y : M, ((Int.castRingHom (Module.End ℤ M) c) y).1 = (c : ℂ) * y.1 := by
        intro y
        have : Int.castRingHom (Module.End ℤ M) c = c • (1 : Module.End ℤ M) := by
          simp [zsmul_eq_mul]
        rw [this, LinearMap.smul_apply, one_apply_eq_self, SetLike.val_smul, zsmul_eq_mul]
      rw [hcast, hpow, mul_assoc]
      rfl
  refine ⟨f.charpoly, f.charpoly_monic, ?_⟩
  have h0 := congrArg (fun (g : M →ₗ[ℤ] M) => (g ⟨1, h1_mem⟩).1) hch
  rw [hev, mul_one] at h0
  rw [Polynomial.aeval_def] at h0
  simpa using h0

private noncomputable def hornerPoly (Q : ℤ[X]) (j : ℕ) : ℤ[X] :=
  ∑ k ∈ Finset.Ico (j + 1) (Q.natDegree + 1), Polynomial.C (Q.coeff k) * Polynomial.X ^ (k - 1 - j)

private lemma coeff_div_X_sub_C_eq_eval_horner {Q : ℤ[X]} {α : ℂ} (hroot : (toC Q).eval α = 0)
    (j : ℕ) :
    ((toC Q) /ₘ (Polynomial.X - Polynomial.C α)).coeff j = (toC (hornerPoly Q j)).eval α := by
  by_cases hQ0 : Q = 0
  · subst hQ0; simp [hornerPoly, AuxCommon.toC]
  let n := Q.natDegree
  let q := (toC Q) /ₘ (Polynomial.X - Polynomial.C α)
  have hmon : (Polynomial.X - Polynomial.C α).Monic := Polynomial.monic_X_sub_C α
  have hdiv : toC Q = (Polynomial.X - Polynomial.C α) * q := by
    have hrem : (toC Q) %ₘ (Polynomial.X - Polynomial.C α) = 0 := by
      rw [Polynomial.modByMonic_X_sub_C_eq_C_eval, hroot, map_zero]
    have h1 := (Polynomial.modByMonic_add_div (toC Q) (Polynomial.X - Polynomial.C α)).symm
    rw [hrem, zero_add] at h1
    exact h1
  have hrec : ∀ k : ℕ, q.coeff k = (Q.coeff (k + 1) : ℂ) + α * q.coeff (k + 1) := by
    intro k
    have h := congrArg (fun p : ℂ[X] => p.coeff (k + 1)) hdiv
    simp only [AuxCommon.toC, Polynomial.coeff_map, Int.coe_castRingHom,
      sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul,
      Polynomial.coeff_C_mul] at h
    linear_combination -h
  have hzero : ∀ k ≥ n, q.coeff k = 0 := by
    intro k hk
    by_cases hq0 : q = 0
    · rw [hq0, coeff_zero]
    · apply Polynomial.coeff_eq_zero_of_natDegree_lt
      have hdeg := congrArg Polynomial.natDegree hdiv
      rw [AuxCommon.natDegree_toC, Polynomial.natDegree_mul hmon.ne_zero hq0,
        Polynomial.natDegree_X_sub_C] at hdeg
      omega
  have haux : ∀ d : ℕ, q.coeff (n - d) = (toC (hornerPoly Q (n - d))).eval α := by
    intro d
    induction d with
    | zero =>
      rw [Nat.sub_zero, hzero n le_rfl]
      have hempty : Finset.Ico (n + 1) (Q.natDegree + 1) = ∅ := Finset.Ico_eq_empty_of_le le_rfl
      simp [hornerPoly, hempty, AuxCommon.toC]
    | succ d ih =>
      by_cases hd : n ≤ d
      · have h1 : n - (d + 1) = 0 := by omega
        have h2 : n - d = 0 := by omega
        rw [h1]; rw [h2] at ih; exact ih
      · have hsucc : n - (d + 1) + 1 = n - d := by omega
        rw [hrec (n - (d + 1)), hsucc, ih]
        unfold hornerPoly AuxCommon.toC
        simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
          Polynomial.map_X, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, Int.coe_castRingHom]
        have hIco : Finset.Ico (n - (d + 1) + 1) (Q.natDegree + 1) =
            insert (n - d) (Finset.Ico (n - d + 1) (Q.natDegree + 1)) := by
          ext k; simp only [Finset.mem_insert, Finset.mem_Ico]; omega
        rw [hIco, Finset.sum_insert (by simp)]
        have hexp0 : n - d - 1 - (n - (d + 1)) = 0 := by omega
        rw [hexp0, pow_zero, mul_one, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk_gt : n - d + 1 ≤ k := (Finset.mem_Ico.mp hk).1
        have hexp : k - 1 - (n - (d + 1)) = (k - 1 - (n - d)) + 1 := by omega
        rw [hexp, pow_succ']; ring
  by_cases hjn : n ≤ j
  · rw [hzero j hjn]
    have hempty : Finset.Ico (j + 1) (Q.natDegree + 1) = ∅ := Finset.Ico_eq_empty_of_le (by omega)
    simp [hornerPoly, hempty, AuxCommon.toC]
  · have hj_eq : j = n - (n - j) := by omega
    rw [hj_eq]; exact haux (n - j)


theorem smith_thm32 {Q : ℤ[X]} (hQ_sf : Squarefree (Q.map (Int.castRingHom ℚ))) (hQ_deg : 1 ≤ Q.natDegree)
    {α : Fin Q.natDegree → ℂ} (hα_inj : Function.Injective α)
    (hα_root : ∀ i, (toC Q).eval (α i) = 0)
    (P : ℝ[X]) (hP_deg : P.natDegree < Q.natDegree ∨ P = 0) :
    ∃ (β : Fin Q.natDegree → ℂ) (R : ℤ[X]),
      (R.natDegree < Q.natDegree ∨ R = 0) ∧
      (∑ i, ‖β i‖ ≤ 2 * (Q.natDegree : ℝ) * Real.sqrt (Q.natDegree : ℝ)) ∧
      P.map (Complex.ofRealHom) - ∑ i, Polynomial.C (β i) * ((toC Q) /ₘ (Polynomial.X - Polynomial.C (α i))) =
        toC R := by
  classical
  let n := Q.natDegree
  have hQ0 : Q ≠ 0 := by intro h; rw [h, natDegree_zero] at hQ_deg; omega
  have hQ_roots_card : (toC Q).roots.toFinset.card = n := by
    have hsep : (toC Q).Separable := by
      rw [AuxCommon.toC_eq_map_rat]
      exact (PerfectField.separable_iff_squarefree.mpr hQ_sf).map
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep), AuxCommon.card_roots_toC]
  have hα_surj : ∀ z ∈ (toC Q).roots, ∃ i : Fin n, α i = z := by
    have hsub : Finset.univ.image α ⊆ (toC Q).roots.toFinset := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨i, _, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots (AuxCommon.toC_ne_zero hQ0), IsRoot.def]
      exact hα_root i
    have hcard_eq : (Finset.univ.image α).card = (toC Q).roots.toFinset.card := by
      rw [Finset.card_image_of_injective _ hα_inj, Finset.card_fin, hQ_roots_card]
    have heq := Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
    intro z hz
    have : z ∈ Finset.univ.image α := heq.symm ▸ Multiset.mem_toFinset.mpr hz
    rcases Finset.mem_image.mp this with ⟨i, _, hi⟩
    exact ⟨i, hi⟩
  have hconj_root : ∀ i : Fin n, (toC Q).eval (starRingEnd ℂ (α i)) = 0 := by
    intro i
    have h1 := congrArg (starRingEnd ℂ) (hα_root i)
    rw [map_zero] at h1
    have hmap : (toC Q).map (starRingEnd ℂ) = toC Q := by
      unfold AuxCommon.toC
      rw [Polynomial.map_map]
      congr 1; ext m; simp
    rw [← Polynomial.eval_map_apply, hmap] at h1
    exact h1
  choose conjIdx hconjIdx using fun i : Fin n =>
    hα_surj (starRingEnd ℂ (α i)) ((Polynomial.mem_roots (AuxCommon.toC_ne_zero hQ0)).mpr (hconj_root i))
  have hconj_invol : ∀ i : Fin n, conjIdx (conjIdx i) = i := fun i =>
    hα_inj (by rw [hconjIdx, hconjIdx, starRingEnd_self_apply])
  let Qi : Fin n → ℂ[X] := fun i => (toC Q) /ₘ (Polynomial.X - Polynomial.C (α i))
  have hQi_conj : ∀ i : Fin n, ∀ j : ℕ, starRingEnd ℂ ((Qi i).coeff j) = (Qi (conjIdx i)).coeff j := by
    intro i j
    rw [coeff_div_X_sub_C_eq_eval_horner (hα_root i), coeff_div_X_sub_C_eq_eval_horner (hα_root (conjIdx i)),
      hconjIdx i]
    have hmap : (toC (hornerPoly Q j)).map (starRingEnd ℂ) = toC (hornerPoly Q j) := by
      unfold AuxCommon.toC; rw [Polynomial.map_map]; congr 1; ext m; simp
    rw [← Polynomial.eval_map_apply, hmap]
  let B : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
    if (α i).im = 0 then ((Qi i).coeff j.val).re
    else if 0 < (α i).im then Real.sqrt 2 * ((Qi i).coeff j.val).re
    else -Real.sqrt 2 * ((Qi (conjIdx i)).coeff j.val).im
  have hB_normSq : ∀ d : Fin n → ℝ,
      normSq (B.mulVec d) = ∑ i : Fin n, ‖∑ j : Fin n, (d j : ℂ) * (Qi i).coeff j.val‖ ^ 2 := by
    intro d
    let s : Fin n → ℂ := fun i => ∑ j : Fin n, (d j : ℂ) * (Qi i).coeff j.val
    have hs_conj : ∀ i : Fin n, s (conjIdx i) = starRingEnd ℂ (s i) := by
      intro i; simp only [s, map_sum, map_mul, Complex.conj_ofReal, hQi_conj]
    have hreal_im0 : ∀ i : Fin n, (α i).im = 0 → (s i).im = 0 := by
      intro i him
      have hfix : conjIdx i = i := hα_inj (by rw [hconjIdx]; exact Complex.ext rfl (by simp [him]))
      have h := hs_conj i; rw [hfix] at h
      have him_eq := congrArg Complex.im h; simp at him_eq; linarith
    have hmv : ∀ i : Fin n, B.mulVec d i =
        if (α i).im = 0 then (s i).re
        else if 0 < (α i).im then Real.sqrt 2 * (s i).re
        else -Real.sqrt 2 * (s (conjIdx i)).im := by
      intro i
      simp only [Matrix.mulVec, dotProduct, B, Matrix.of_apply, s, Complex.re_sum, Complex.im_sum,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        add_zero, mul_comm (d _)]
      split_ifs <;> simp [Finset.mul_sum, mul_comm, mul_left_comm]
    unfold normSq
    simp_rw [hmv]
    have hpair : ∀ i : Fin n,
        (if (α i).im = 0 then (s i).re
         else if 0 < (α i).im then Real.sqrt 2 * (s i).re
         else -Real.sqrt 2 * (s (conjIdx i)).im) ^ 2 +
        (if (α (conjIdx i)).im = 0 then (s (conjIdx i)).re
         else if 0 < (α (conjIdx i)).im then Real.sqrt 2 * (s (conjIdx i)).re
         else -Real.sqrt 2 * (s (conjIdx (conjIdx i))).im) ^ 2 =
        ‖s i‖ ^ 2 + ‖s (conjIdx i)‖ ^ 2 := by
      intro i
      have hcim : (α (conjIdx i)).im = -(α i).im := by
        rw [hconjIdx]; simp
      rw [hconj_invol, hs_conj, Complex.norm_conj]
      have hnorm_sq : ‖s i‖ ^ 2 = (s i).re ^ 2 + (s i).im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      rcases lt_trichotomy (α i).im 0 with hlt | heq | hgt
      · have hgt' : 0 < (α (conjIdx i)).im := by linarith
        have hne1 : (α i).im ≠ 0 := hlt.ne
        have hne2 : (α (conjIdx i)).im ≠ 0 := hgt'.ne'
        have hnot1 : ¬ 0 < (α i).im := not_lt.mpr hlt.le
        simp only [hne1, hne2, hnot1, hgt', ite_false, ite_true, Complex.conj_re, Complex.conj_im]
        rw [hnorm_sq, mul_pow, mul_pow, neg_sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
      · have heq' : (α (conjIdx i)).im = 0 := by linarith
        simp only [heq, heq', ite_true, Complex.conj_re]
        rw [hnorm_sq, hreal_im0 i heq]; ring
      · have hlt' : (α (conjIdx i)).im < 0 := by linarith
        have hne1 : (α i).im ≠ 0 := hgt.ne'
        have hne2 : (α (conjIdx i)).im ≠ 0 := hlt'.ne
        have hnot2 : ¬ 0 < (α (conjIdx i)).im := not_lt.mpr hlt'.le
        simp only [hne1, hne2, hgt, hnot2, ite_false, ite_true]
        rw [hnorm_sq, mul_pow, mul_pow, neg_sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
    have hbij : Function.Bijective conjIdx :=
      Function.Involutive.bijective hconj_invol
    have hsum_conj : ∀ f : Fin n → ℝ, ∑ i : Fin n, f (conjIdx i) = ∑ i : Fin n, f i := fun f =>
      Fintype.sum_bijective conjIdx hbij _ _ (fun _ => rfl)
    have htot := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl (fun i _ => hpair i)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
      hsum_conj (fun i => (if (α i).im = 0 then (s i).re else if 0 < (α i).im then Real.sqrt 2 * (s i).re else -Real.sqrt 2 * (s (conjIdx i)).im) ^ 2),
      hsum_conj (fun i => ‖s i‖ ^ 2)] at htot
    linarith
  have hB_min : ∀ d : Fin n → ℤ, d ≠ 0 → 1 ≤ normSq (B.mulVec (fun j => (d j : ℝ))) := by
    intro d hd
    rw [hB_normSq]
    let H : ℤ[X] := ∑ j : Fin n, Polynomial.C (d j) * hornerPoly Q j.val
    have hs_eq : ∀ i : Fin n,
        (∑ j : Fin n, ((d j : ℝ) : ℂ) * (Qi i).coeff j.val) = (toC H).eval (α i) := by
      intro i
      unfold H AuxCommon.toC
      simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_finsetSum,
        Polynomial.eval_mul, Polynomial.eval_C, Int.coe_castRingHom, Complex.ofReal_intCast]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [coeff_div_X_sub_C_eq_eval_horner (hα_root i) j.val]
    have hex_nz : ∃ i0 : Fin n, (toC H).eval (α i0) ≠ 0 := by
      by_contra hall0
      push Not at hall0
      have hQi_basis : ∀ i : Fin n, (Qi i).eval (α i) ≠ 0 ∧ ∀ k : Fin n, k ≠ i → (Qi i).eval (α k) = 0 := by
        intro i
        have hmon := Polynomial.monic_X_sub_C (α i)
        have hdiv : toC Q = (Polynomial.X - Polynomial.C (α i)) * Qi i := by
          have hrem : (toC Q) %ₘ (Polynomial.X - Polynomial.C (α i)) = 0 := by
            rw [Polynomial.modByMonic_X_sub_C_eq_C_eval, hα_root i, map_zero]
          have h1 := (Polynomial.modByMonic_add_div (toC Q) (Polynomial.X - Polynomial.C (α i))).symm
          rw [hrem, zero_add] at h1; exact h1
        constructor
        · intro h0
          have hderiv := congrArg Polynomial.derivative hdiv
          rw [Polynomial.derivative_mul, Polynomial.derivative_X_sub_C, one_mul] at hderiv
          have hev := congrArg (Polynomial.eval (α i)) hderiv
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
            Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero, h0] at hev
          have hsep : (toC Q).Separable := by
            rw [AuxCommon.toC_eq_map_rat]
            exact (PerfectField.separable_iff_squarefree.mpr hQ_sf).map
          obtain ⟨u, v, huv⟩ := hsep
          have hu := congrArg (Polynomial.eval (α i)) huv
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, hα_root i, hev,
            mul_zero, add_zero] at hu
          exact zero_ne_one hu
        · intro k hki
          have hev := congrArg (Polynomial.eval (α k)) hdiv
          simp only [hα_root k, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
            Polynomial.eval_C] at hev
          exact (mul_eq_zero.mp hev.symm).resolve_left (sub_ne_zero.mpr (fun h => hki (hα_inj h)))
      let M : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => (Qi i).coeff j.val
      let V : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun j k => (α k) ^ j.val
      have hMV : ∀ i k : Fin n, (M * V) i k = (Qi i).eval (α k) := by
        intro i k
        simp only [Matrix.mul_apply, M, V, Matrix.of_apply]
        have hdeg_Qi : (Qi i).natDegree < n ∨ Qi i = 0 := by
          by_cases h0 : Qi i = 0
          · exact Or.inr h0
          · left
            have hmon := Polynomial.monic_X_sub_C (α i)
            have hdiv : toC Q = (Polynomial.X - Polynomial.C (α i)) * Qi i := by
              have hrem : (toC Q) %ₘ (Polynomial.X - Polynomial.C (α i)) = 0 := by
                rw [Polynomial.modByMonic_X_sub_C_eq_C_eval, hα_root i, map_zero]
              have h1 := (Polynomial.modByMonic_add_div (toC Q) (Polynomial.X - Polynomial.C (α i))).symm
              rw [hrem, zero_add] at h1; exact h1
            have hd := congrArg Polynomial.natDegree hdiv
            rw [AuxCommon.natDegree_toC, Polynomial.natDegree_mul hmon.ne_zero h0,
              Polynomial.natDegree_X_sub_C] at hd
            omega
        rw [Polynomial.eval_eq_sum_range' (n := n) (hdeg_Qi.elim id fun h0 => by rw [h0, Polynomial.natDegree_zero]; omega),
          ← Fin.sum_univ_eq_sum_range]
      have hM_det : M.det ≠ 0 := by
        intro hdet0
        have hprod0 : (M * V).det = 0 := by rw [Matrix.det_mul, hdet0, zero_mul]
        have hdiag : (M * V) = Matrix.diagonal (fun i => (Qi i).eval (α i)) := by
          ext i k; rw [hMV]
          by_cases hik : i = k
          · subst hik; simp
          · simp [hik, (hQi_basis i).2 k (Ne.symm hik)]
        rw [hdiag, Matrix.det_diagonal] at hprod0
        exact Finset.prod_ne_zero_iff.mpr (fun i _ => (hQi_basis i).1) hprod0
      have hMd : M.mulVec (fun j => (d j : ℂ)) = 0 := by
        ext i
        have h := hall0 i
        rw [← hs_eq i] at h
        simpa [Matrix.mulVec, dotProduct, M, mul_comm] using h
      have h0 := congrArg (Matrix.mulVec M⁻¹) hMd
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hM_det),
        Matrix.one_mulVec, Matrix.mulVec_zero] at h0
      apply hd; ext j
      exact Int.cast_injective (α := ℂ) (by simpa using congrFun h0 j)
    obtain ⟨i0, hi0_ne⟩ := hex_nz
    obtain ⟨P0, hP0_irr, hP0_dvd, hP0_root⟩ :
        ∃ P0 : ℤ[X], Irreducible P0 ∧ P0 ∣ Q ∧ (toC P0).eval (α i0) = 0 := by
      have haux : ∀ F : ℤ[X], F ≠ 0 → (toC F).eval (α i0) = 0 →
          ∃ P0 : ℤ[X], Irreducible P0 ∧ P0 ∣ F ∧ (toC P0).eval (α i0) = 0 := by
        intro F
        refine WfDvdMonoid.induction_on_irreducible F (by intro h; exact (h rfl).elim) ?_ ?_
        · intro u hu _ hrt
          obtain ⟨c, hcu, rfl⟩ := Polynomial.isUnit_iff.mp hu
          rcases Int.isUnit_iff.mp hcu with rfl | rfl <;> simp [AuxCommon.toC] at hrt
        · intro B A hB0 hAirr ih _ hrt
          have hmul : (toC A).eval (α i0) * (toC B).eval (α i0) = 0 := by
            simpa [AuxCommon.toC, Polynomial.map_mul, Polynomial.eval_mul] using hrt
          rcases mul_eq_zero.mp hmul with hA | hB
          · exact ⟨A, hAirr, dvd_mul_right A B, hA⟩
          · obtain ⟨P0, h1, h2, h3⟩ := ih hB0 hB
            exact ⟨P0, h1, dvd_mul_of_dvd_right h2 A, h3⟩
      exact haux Q hQ0 (hα_root i0)
    have hP0_deg : 0 < P0.natDegree := by
      by_contra h0
      have h0' : P0.natDegree = 0 := by omega
      obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp h0'
      have hc0 : c ≠ 0 := fun hc => hP0_irr.ne_zero (by rw [hc, map_zero])
      simp [AuxCommon.toC] at hP0_root
      exact hc0 hP0_root
    have hminP0 : AuxCommon.IsMinpolyZ P0 (α i0) :=
      ⟨hP0_irr, hP0_deg, by rwa [← AuxCommon.eval_toC]⟩
    have hP0_roots_sub : ∀ β ∈ (toC P0).roots, ∃ i : Fin n, α i = β := by
      intro β hβ
      rcases hP0_dvd with ⟨S, rfl⟩
      have hβ0 : (toC P0).eval β = 0 := (Polynomial.mem_roots (AuxCommon.toC_ne_zero hP0_irr.ne_zero)).mp hβ
      have hQβ : (toC (P0 * S)).eval β = 0 := by
        simp [AuxCommon.toC, Polynomial.map_mul, Polynomial.eval_mul, hβ0]
      exact hα_surj β ((Polynomial.mem_roots (AuxCommon.toC_ne_zero hQ0)).mpr hQβ)
    have hH_ne : ∀ β ∈ (toC P0).roots, (toC H).eval β ≠ 0 := fun β hβ =>
      hminP0.eval_ne_zero_of_mem_roots (by rwa [← AuxCommon.eval_toC]) hβ
    let prodVal : ℂ := ((toC P0).roots.map (fun β => (toC H).eval β)).prod
    have hprod_ne : prodVal ≠ 0 := by
      apply Multiset.prod_ne_zero
      rw [Multiset.mem_map]
      rintro ⟨β, hβ, h0⟩
      exact hH_ne β hβ h0
    have hprod_int : IsIntegral ℤ prodVal := by
      apply IsIntegral.multiset_prod
      intro x hx
      rw [Multiset.mem_map] at hx
      obtain ⟨β, hβ, rfl⟩ := hx
      obtain ⟨i, rfl⟩ := hP0_roots_sub β hβ
      rw [← hs_eq i]
      apply IsIntegral.sum
      intro j _
      exact (isIntegral_intCast (d j)).mul (isIntegral_coeff_div_X_sub_C (hα_root i) j.val)
    have hprod_rat : ∃ q : ℚ, (q : ℂ) = prodVal := by
      have hres := AuxCommon.intCast_resultant P0 H H.natDegree le_rfl
      have hlc_ne : (P0.leadingCoeff : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP0_irr.ne_zero)
      refine ⟨(P0.resultant H P0.natDegree H.natDegree : ℚ) / (P0.leadingCoeff : ℚ) ^ H.natDegree, ?_⟩
      have hlcC : (P0.leadingCoeff : ℂ) ^ H.natDegree ≠ 0 :=
        pow_ne_zero _ (Int.cast_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP0_irr.ne_zero))
      push_cast
      rw [div_eq_iff hlcC, mul_comm]
      exact hres
    obtain ⟨q, hq⟩ := hprod_rat
    have hq_int : IsIntegral ℤ q := by
      rw [← hq] at hprod_int
      exact isIntegral_algebraMap_iff.mp hprod_int
    obtain ⟨mZ, hmZ⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq_int
    have hmZ_ne : mZ ≠ 0 := by
      intro h0; apply hprod_ne
      rw [← hq, ← hmZ, h0, map_zero, Rat.cast_zero]
    have hprod_ge1 : (1 : ℝ) ≤ ‖prodVal‖ := by
      rw [← hq, ← hmZ, algebraMap_int_eq, Int.coe_castRingHom, Rat.cast_intCast, Complex.norm_intCast]
      exact_mod_cast Int.one_le_abs hmZ_ne
    have hex_ge1 : ∃ i : Fin n, 1 ≤ ‖(toC H).eval (α i)‖ := by
      by_contra hlt1
      push Not at hlt1
      have hprod_lt1 : ‖prodVal‖ < 1 := by
        rw [Multiset.norm_prod, Multiset.map_map]
        have hne_roots : (toC P0).roots ≠ 0 := by
          intro h0
          have hc := AuxCommon.card_roots_toC P0
          rw [h0, Multiset.card_zero] at hc; omega
        have haux : ∀ s : Multiset ℝ, s ≠ 0 → (∀ x ∈ s, 0 ≤ x ∧ x < 1) → s.prod < 1 := by
          intro s
          induction s using Multiset.induction_on with
          | empty => intro h; exact (h rfl).elim
          | cons a t ih =>
            intro _ hall
            rw [Multiset.prod_cons]
            have ha := hall a (Multiset.mem_cons_self a t)
            by_cases ht : t = 0
            · subst ht; simpa using ha.2
            · have ht_lt := ih ht (fun x hx => hall x (Multiset.mem_cons_of_mem hx))
              have ht_nn : 0 ≤ t.prod := Multiset.prod_nonneg fun x hx => (hall x (Multiset.mem_cons_of_mem hx)).1
              nlinarith
        refine haux _ (by simp [hne_roots]) fun x hx => ?_
        rw [Multiset.mem_map] at hx
        obtain ⟨β, hβ, rfl⟩ := hx
        obtain ⟨i, rfl⟩ := hP0_roots_sub β hβ
        exact ⟨norm_nonneg _, hlt1 i⟩
      linarith
    obtain ⟨i1, hi1⟩ := hex_ge1
    have hsq1 : (1 : ℝ) ≤ ‖(toC H).eval (α i1)‖ ^ 2 := by nlinarith [norm_nonneg ((toC H).eval (α i1))]
    rw [← hs_eq i1] at hsq1
    exact hsq1.trans (Finset.single_le_sum (f := fun i : Fin n => ‖∑ j : Fin n, ((d j : ℝ) : ℂ) * (Qi i).coeff j.val‖ ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ i1))
  have hB_unit : IsUnit B.det := by
    rw [isUnit_iff_ne_zero]
    intro hdet0
    obtain ⟨d, hd_ne, hBd⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hnsq0 : normSq (B.mulVec d) = 0 := by rw [hBd]; simp [normSq]
    rw [hB_normSq] at hnsq0
    have hall0 : ∀ i : Fin n, ∑ j : Fin n, (d j : ℂ) * (Qi i).coeff j.val = 0 := by
      intro i
      have hle := Finset.single_le_sum (f := fun k : Fin n => ‖∑ j : Fin n, (d j : ℂ) * (Qi k).coeff j.val‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      have hsq0 : ‖∑ j : Fin n, (d j : ℂ) * (Qi i).coeff j.val‖ ^ 2 = 0 := le_antisymm (hle.trans hnsq0.le) (sq_nonneg _)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    let M : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => (Qi i).coeff j.val
    let V : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun j k => (α k) ^ j.val
    have hM_det : M.det ≠ 0 := by
      intro hM0
      have hprod0 : (M * V).det = 0 := by rw [Matrix.det_mul, hM0, zero_mul]
      have hQi_basis : ∀ i : Fin n, (Qi i).eval (α i) ≠ 0 ∧ ∀ k : Fin n, k ≠ i → (Qi i).eval (α k) = 0 := by
        intro i
        have hmon := Polynomial.monic_X_sub_C (α i)
        have hdiv : toC Q = (Polynomial.X - Polynomial.C (α i)) * Qi i := by
          have hrem : (toC Q) %ₘ (Polynomial.X - Polynomial.C (α i)) = 0 := by
            rw [Polynomial.modByMonic_X_sub_C_eq_C_eval, hα_root i, map_zero]
          have h1 := (Polynomial.modByMonic_add_div (toC Q) (Polynomial.X - Polynomial.C (α i))).symm
          rw [hrem, zero_add] at h1; exact h1
        constructor
        · intro h0
          have hderiv := congrArg Polynomial.derivative hdiv
          rw [Polynomial.derivative_mul, Polynomial.derivative_X_sub_C, one_mul] at hderiv
          have hev := congrArg (Polynomial.eval (α i)) hderiv
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
            Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero, h0] at hev
          have hsep : (toC Q).Separable := by
            rw [AuxCommon.toC_eq_map_rat]
            exact (PerfectField.separable_iff_squarefree.mpr hQ_sf).map
          obtain ⟨u, v, huv⟩ := hsep
          have hu := congrArg (Polynomial.eval (α i)) huv
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, hα_root i, hev,
            mul_zero, add_zero] at hu
          exact zero_ne_one hu
        · intro k hki
          have hev := congrArg (Polynomial.eval (α k)) hdiv
          simp only [hα_root k, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
            Polynomial.eval_C] at hev
          exact (mul_eq_zero.mp hev.symm).resolve_left (sub_ne_zero.mpr (fun h => hki (hα_inj h)))
      have hdiag : (M * V) = Matrix.diagonal (fun i => (Qi i).eval (α i)) := by
        ext i k
        simp only [Matrix.mul_apply, M, V, Matrix.of_apply]
        have hdeg_Qi : (Qi i).natDegree < n ∨ Qi i = 0 := by
          by_cases h0 : Qi i = 0
          · exact Or.inr h0
          · left
            have hmon := Polynomial.monic_X_sub_C (α i)
            have hdiv : toC Q = (Polynomial.X - Polynomial.C (α i)) * Qi i := by
              have hrem : (toC Q) %ₘ (Polynomial.X - Polynomial.C (α i)) = 0 := by
                rw [Polynomial.modByMonic_X_sub_C_eq_C_eval, hα_root i, map_zero]
              have h1 := (Polynomial.modByMonic_add_div (toC Q) (Polynomial.X - Polynomial.C (α i))).symm
              rw [hrem, zero_add] at h1; exact h1
            have hd := congrArg Polynomial.natDegree hdiv
            rw [AuxCommon.natDegree_toC, Polynomial.natDegree_mul hmon.ne_zero h0,
              Polynomial.natDegree_X_sub_C] at hd; omega
        rw [Fin.sum_univ_eq_sum_range (fun r => (Qi i).coeff r * (α k) ^ r),
          ← Polynomial.eval_eq_sum_range' (n := n) (hdeg_Qi.elim id fun h0 => by rw [h0, Polynomial.natDegree_zero]; omega)]
        by_cases hik : i = k
        · subst hik; simp
        · simp [hik, (hQi_basis i).2 k (Ne.symm hik)]
      rw [hdiag, Matrix.det_diagonal] at hprod0
      exact Finset.prod_ne_zero_iff.mpr (fun i _ => (hQi_basis i).1) hprod0
    have hMd : M.mulVec (fun j => (d j : ℂ)) = 0 := by
      ext i; simpa [Matrix.mulVec, dotProduct, M, mul_comm] using hall0 i
    have h0 := congrArg (Matrix.mulVec M⁻¹) hMd
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hM_det),
      Matrix.one_mulVec, Matrix.mulVec_zero] at h0
    apply hd_ne; ext j
    exact Complex.ofReal_injective (by simpa using congrFun h0 j)
  let pVec : Fin n → ℝ := fun j => P.coeff j.val
  let u : Fin n → ℝ := (Bᵀ)⁻¹.mulVec pVec
  obtain ⟨rVec, hrVec⟩ := banaszczyk_euclidean_transference hQ_deg B hB_unit hB_min u
  let γ : Fin n → ℝ := u - (Bᵀ)⁻¹.mulVec (fun j => (rVec j : ℝ))
  have hγ_nsq : normSq γ ≤ 4 * (n : ℝ) ^ 2 := by
    have hneg : normSq γ = normSq ((Bᵀ)⁻¹.mulVec (fun j => (rVec j : ℝ)) - u) := by
      unfold normSq; refine Finset.sum_congr rfl fun i _ => by simp only [γ, Pi.sub_apply]; ring
    rw [hneg]; exact hrVec
  have hBT_γ : Bᵀ.mulVec γ = pVec - (fun j => (rVec j : ℝ)) := by
    have hBT_unit : IsUnit Bᵀ.det := by rwa [Matrix.det_transpose]
    simp only [γ, u, Matrix.mulVec_sub]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Bᵀ hBT_unit, Matrix.one_mulVec, Matrix.one_mulVec]
  let β : Fin n → ℂ := fun i =>
    if (α i).im = 0 then (γ i : ℂ)
    else if 0 < (α i).im then (((γ i : ℝ) : ℂ) + Complex.I * ((γ (conjIdx i) : ℝ) : ℂ)) / Real.sqrt 2
    else (((γ (conjIdx i) : ℝ) : ℂ) - Complex.I * ((γ i : ℝ) : ℂ)) / Real.sqrt 2
  let R : ℤ[X] := ∑ j : Fin n, Polynomial.C (rVec j) * Polynomial.X ^ j.val
  refine ⟨β, R, ?_, ?_, ?_⟩
  · by_cases hR0 : R = 0
    · exact Or.inr hR0
    · left
      refine (Polynomial.natDegree_sum_le Finset.univ _).trans_lt ?_
      rw [Finset.fold_max_lt]
      refine ⟨by omega, fun j _ => ?_⟩
      exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans_lt j.is_lt
  ·
    have hβ_nsq : ∑ i : Fin n, ‖β i‖ ^ 2 = normSq γ := by
      have hpair : ∀ i : Fin n, ‖β i‖ ^ 2 + ‖β (conjIdx i)‖ ^ 2 = (γ i) ^ 2 + (γ (conjIdx i)) ^ 2 := by
        intro i
        have hcim : (α (conjIdx i)).im = -(α i).im := by rw [hconjIdx]; simp
        have hsq2 : (Real.sqrt 2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hpos2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
        rcases lt_trichotomy (α i).im 0 with hlt | heq | hgt
        · have hgt' : 0 < (α (conjIdx i)).im := by linarith
          simp only [β, hlt.ne, hgt'.ne', not_lt.mpr hlt.le, hgt', ite_false, ite_true, hconj_invol,
            norm_div, Complex.norm_real, Real.norm_of_nonneg hpos2.le, div_pow, hsq2]
          have hn1 : ‖((γ (conjIdx i) : ℝ) : ℂ) - Complex.I * ((γ i : ℝ) : ℂ)‖ ^ 2 = (γ (conjIdx i)) ^ 2 + (γ i) ^ 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
          have hn2 : ‖((γ (conjIdx i) : ℝ) : ℂ) + Complex.I * ((γ i : ℝ) : ℂ)‖ ^ 2 = (γ (conjIdx i)) ^ 2 + (γ i) ^ 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
          rw [hn1, hn2]; ring
        · have heq' : (α (conjIdx i)).im = 0 := by linarith
          simp only [β, heq, heq', ite_true, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        · have hlt' : (α (conjIdx i)).im < 0 := by linarith
          simp only [β, hgt.ne', hlt'.ne, hgt, not_lt.mpr hlt'.le, ite_false, ite_true, hconj_invol,
            norm_div, Complex.norm_real, Real.norm_of_nonneg hpos2.le, div_pow, hsq2]
          have hn1 : ‖((γ i : ℝ) : ℂ) + Complex.I * ((γ (conjIdx i) : ℝ) : ℂ)‖ ^ 2 = (γ i) ^ 2 + (γ (conjIdx i)) ^ 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
          have hn2 : ‖((γ i : ℝ) : ℂ) - Complex.I * ((γ (conjIdx i) : ℝ) : ℂ)‖ ^ 2 = (γ i) ^ 2 + (γ (conjIdx i)) ^ 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
          rw [hn1, hn2]; ring
      have hbij := Function.Involutive.bijective hconj_invol
      have htot := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl (fun i _ => hpair i)
      have hc1 : ∑ i : Fin n, ‖β (conjIdx i)‖ ^ 2 = ∑ i : Fin n, ‖β i‖ ^ 2 :=
        Fintype.sum_bijective conjIdx hbij _ _ (fun _ => rfl)
      have hc2 : ∑ i : Fin n, (γ (conjIdx i)) ^ 2 = ∑ i : Fin n, (γ i) ^ 2 :=
        Fintype.sum_bijective conjIdx hbij _ _ (fun _ => rfl)
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hc1, hc2] at htot
      unfold normSq; linarith
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n => (1 : ℝ)) (fun i => ‖β i‖)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, hβ_nsq] at hcs
    have hsq_le : (∑ i : Fin n, ‖β i‖) ^ 2 ≤ (2 * (n : ℝ) * Real.sqrt (n : ℝ)) ^ 2 := by
      calc (∑ i : Fin n, ‖β i‖) ^ 2 ≤ (n : ℝ) * normSq γ := hcs
        _ ≤ (n : ℝ) * (4 * (n : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hγ_nsq (Nat.cast_nonneg n)
        _ = (2 * (n : ℝ) * Real.sqrt (n : ℝ)) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring
    exact le_of_sq_le_sq hsq_le (by positivity)
  ·
    ext k
    rw [Polynomial.coeff_sub, Polynomial.coeff_map, Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_C_mul]
    by_cases hkn : k < n
    · let j : Fin n := ⟨k, hkn⟩
      have hR_coeff : (toC R).coeff k = (rVec j : ℂ) := by
        unfold R AuxCommon.toC
        rw [Polynomial.map_sum, Polynomial.finsetSum_coeff]
        have : ∑ i : Fin n, ((Polynomial.C (rVec i) * Polynomial.X ^ i.val).map (Int.castRingHom ℂ)).coeff k = (rVec j : ℂ) := by
          rw [Finset.sum_eq_single j]
          · simp [j]
          · intro i _ hij
            simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
              Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
            rw [ite_eq_right_iff.mpr (fun heq => (hij (Fin.ext heq.symm)).elim), mul_zero]
          · intro h; exact (h (Finset.mem_univ j)).elim
        exact this
      have hsum_eq : (∑ i : Fin n, β i * (Qi i).coeff k) = ((Bᵀ.mulVec γ j : ℝ) : ℂ) := by
        have hpair : ∀ i : Fin n,
            β i * (Qi i).coeff k + β (conjIdx i) * (Qi (conjIdx i)).coeff k =
              ((B i j * γ i + B (conjIdx i) j * γ (conjIdx i) : ℝ) : ℂ) := by
          intro i
          have hcim : (α (conjIdx i)).im = -(α i).im := by rw [hconjIdx]; simp
          have hqconj : (Qi (conjIdx i)).coeff k = starRingEnd ℂ ((Qi i).coeff k) := (hQi_conj i k).symm
          rcases lt_trichotomy (α i).im 0 with hlt | heq | hgt
          · have hgt' : 0 < (α (conjIdx i)).im := by linarith
            simp only [β, B, Matrix.of_apply, j, hlt.ne, hgt'.ne', not_lt.mpr hlt.le, hgt',
              ite_false, ite_true, hconj_invol]
            set z := (Qi (conjIdx i)).coeff k
            have hz_conj : (Qi i).coeff k = starRingEnd ℂ z := by
              have h := hQi_conj (conjIdx i) k; rw [hconj_invol] at h; exact h.symm
            rw [hz_conj]
            apply Complex.ext <;> simp [div_eq_mul_inv, Complex.mul_re, Complex.mul_im] <;>
              field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)] <;> ring
          · have heq' : (α (conjIdx i)).im = 0 := by linarith
            have hfix : conjIdx i = i := hα_inj (by rw [hconjIdx]; exact Complex.ext rfl (by simp [heq]))
            have him0 : ((Qi i).coeff k).im = 0 := by
              have h := hQi_conj i k; rw [hfix] at h
              have := congrArg Complex.im h; simp at this; linarith
            simp only [β, B, Matrix.of_apply, j, heq, ite_true, hfix]
            apply Complex.ext
            · simp [him0]; ring
            · simp [him0]
          · have hlt' : (α (conjIdx i)).im < 0 := by linarith
            simp only [β, B, Matrix.of_apply, j, hgt.ne', hlt'.ne, hgt, not_lt.mpr hlt'.le,
              ite_false, ite_true, hconj_invol]
            set z := (Qi i).coeff k
            rw [hqconj]
            apply Complex.ext <;> simp [div_eq_mul_inv, Complex.mul_re, Complex.mul_im] <;>
              field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)] <;> ring
        have hbij := Function.Involutive.bijective hconj_invol
        have htot := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl (fun i _ => hpair i)
        have hsum_c : ∑ i : Fin n, β (conjIdx i) * (Qi (conjIdx i)).coeff k =
            ∑ i : Fin n, β i * (Qi i).coeff k :=
          Fintype.sum_bijective conjIdx hbij _ _ (fun _ => rfl)
        rw [Finset.sum_add_distrib, hsum_c] at htot
        have hrhs : ∑ i : Fin n, ((B i j * γ i + B (conjIdx i) j * γ (conjIdx i) : ℝ) : ℂ) =
            2 * ((Bᵀ.mulVec γ j : ℝ) : ℂ) := by
          have hc3 : ∑ i : Fin n, ((B (conjIdx i) j * γ (conjIdx i) : ℝ) : ℂ) =
              ∑ i : Fin n, ((B i j * γ i : ℝ) : ℂ) :=
            Fintype.sum_bijective conjIdx hbij _ _ (fun _ => rfl)
          simp only [Complex.ofReal_add, Finset.sum_add_distrib, hc3, two_mul]
          congr 1 <;> simp [Matrix.mulVec, dotProduct]
        rw [hrhs] at htot
        have h2 : (2 : ℂ) * ∑ i : Fin n, β i * (Qi i).coeff k = 2 * ((Bᵀ.mulVec γ j : ℝ) : ℂ) := by
          linear_combination htot
        exact mul_left_cancel₀ two_ne_zero h2
      rw [hR_coeff, hsum_eq, hBT_γ]
      simp [pVec, j]
    ·
      have hP0 : P.coeff k = 0 := by
        rcases hP_deg with hd | rfl
        · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        · simp
      have hQi0 : ∀ i : Fin n, (Qi i).coeff k = 0 := by
        intro i
        by_cases h0 : Qi i = 0
        · rw [h0, coeff_zero]
        · apply Polynomial.coeff_eq_zero_of_natDegree_lt
          have hmon := Polynomial.monic_X_sub_C (α i)
          have hdiv : toC Q = (Polynomial.X - Polynomial.C (α i)) * Qi i := by
            have hrem : (toC Q) %ₘ (Polynomial.X - Polynomial.C (α i)) = 0 := by
              rw [Polynomial.modByMonic_X_sub_C_eq_C_eval, hα_root i, map_zero]
            have h1 := (Polynomial.modByMonic_add_div (toC Q) (Polynomial.X - Polynomial.C (α i))).symm
            rw [hrem, zero_add] at h1; exact h1
          have hd := congrArg Polynomial.natDegree hdiv
          rw [AuxCommon.natDegree_toC, Polynomial.natDegree_mul hmon.ne_zero h0,
            Polynomial.natDegree_X_sub_C] at hd; omega
      have hR0 : (toC R).coeff k = 0 := by
        unfold R AuxCommon.toC
        rw [Polynomial.map_sum, Polynomial.finsetSum_coeff]
        refine Finset.sum_eq_zero fun j _ => ?_
        simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
          Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        rw [ite_eq_right_iff.mpr (by omega), mul_zero]
      have hQi0' : ∀ i : Fin n, ((toC Q) /ₘ (Polynomial.X - Polynomial.C (α i))).coeff k = 0 := hQi0
      rw [hP0, map_zero, hR0]
      simp [hQi0']

end Trace86

module

public import Trace86.Cert.DataCheck
public import Trace86.FmmPanelSound6
import Trace86.FmmPureNatSound2


@[expose] public section

open Real Polynomial AuxCore Trace86 Trace86.Fmm

namespace Trace86.Cert

def POLY_W_DEN : Nat := 10000000000000000

def certWNum (j : Fin 17) : Nat :=
  match j.val with
  | 0  => 5034292003574657
  | 1  => 4379932687909462
  | 2  => 423873682889759
  | 3  => 1563516392648373
  | 4  => 581542838846011
  | 5  => 172970923455868
  | 6  => 176048513095253
  | 7  => 23197336019875
  | 8  => 6607559491934
  | 9  => 3887298724319
  | 10 => 25851412731559
  | 11 => 4134552048292
  | 12 => 3956917275051
  | 13 => 3926378655304
  | 14 => 1000000
  | 15 => 1
  | _  => 1

noncomputable def certW (j : Fin 17) : ℝ :=
  (certWNum j : ℝ) / (POLY_W_DEN : ℝ)

noncomputable def certWList : List ℝ :=
  (List.finRange 17).map certW

noncomputable def polyFromHighToLow : List Int → ℤ[X]
  | [] => 0
  | c :: cs => cs.foldl (fun p ci => p * Polynomial.X + Polynomial.C ci) (Polynomial.C c)

noncomputable def certQ (j : Fin 17) : ℤ[X] :=
  polyFromHighToLow (certPolys.getD j.val ([], ivZero)).1

theorem certPolys_length : certPolys.length = 17 := rfl

theorem certWList_length : certWList.length = 17 := by simp [certWList]

theorem certWList_getD (j : Fin 17) : certWList.getD j.val 0 = certW j := by
  simp only [certWList, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem (by simp : j.val < (List.finRange 17).length),
    List.getElem_finRange, Option.map_some, Option.getD_some]
  congr 1

theorem certW_nonneg (j : Fin 17) : 0 ≤ certW j := by
  unfold certW POLY_W_DEN; positivity

theorem certW_inIv_check :
    (List.finRange 17).all (fun j =>
      let wIv := (certPolys.getD j.val ([], ivZero)).2
      decide (wIv.1 * (POLY_W_DEN : Int) ≤ ((certWNum j * S : Nat) : Int)) &&
      decide (((certWNum j * S : Nat) : Int) ≤ wIv.2 * (POLY_W_DEN : Int))) = true := by
  decide

theorem certW_inIv (j : Fin 17) : InIv (certW j) (certPolys.getD j.val ([], ivZero)).2 := by
  have h := List.all_eq_true.mp certW_inIv_check j (List.mem_finRange j)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hden : (0 : ℝ) < (POLY_W_DEN : ℝ) := by unfold POLY_W_DEN; positivity
  have h1 : (((certPolys.getD j.val ([], ivZero)).2.1 : Int) : ℝ) * (POLY_W_DEN : ℝ) ≤
      (S : ℝ) * (certWNum j : ℝ) := by
    have := (show (((certPolys.getD j.val ([], ivZero)).2.1 * (POLY_W_DEN : Int) : Int) : ℝ) ≤
      (((certWNum j * S : Nat) : Int) : ℝ) by exact_mod_cast h.1)
    push_cast at this ⊢; linarith
  have h2 : (S : ℝ) * (certWNum j : ℝ) ≤
      (((certPolys.getD j.val ([], ivZero)).2.2 : Int) : ℝ) * (POLY_W_DEN : ℝ) := by
    have := (show (((certWNum j * S : Nat) : Int) : ℝ) ≤
      (((certPolys.getD j.val ([], ivZero)).2.2 * (POLY_W_DEN : Int) : Int) : ℝ) by exact_mod_cast h.2)
    push_cast at this ⊢; linarith
  unfold InIv certW
  rw [mul_div_assoc']
  exact ⟨(le_div_iff₀ hden).mpr h1, (div_le_iff₀ hden).mpr h2⟩

theorem evalR_foldl_horner : ∀ (cs : List Int) (p : ℤ[X]) (x : ℝ),
    evalR (cs.foldl (fun q (ci : Int) => q * Polynomial.X + Polynomial.C ci) p) x =
      cs.foldl (fun a (ci : Int) => a * x + (ci : ℝ)) (evalR p x) := by
  intro cs
  induction cs with
  | nil => intro p x; rfl
  | cons ci cs ih =>
    intro p x
    simp only [List.foldl_cons]
    rw [ih]
    have hstep : evalR (p * Polynomial.X + Polynomial.C ci) x = evalR p x * x + (ci : ℝ) := by
      unfold evalR
      simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X]
    rw [hstep]

theorem evalR_polyFromHighToLow (coeff : List Int) (x : ℝ) :
    evalR (polyFromHighToLow coeff) x = evalHighToLow coeff x := by
  cases coeff with
  | nil => simp [polyFromHighToLow, evalHighToLow, evalR]
  | cons c cs =>
    simp only [polyFromHighToLow, evalHighToLow, evalR_foldl_horner]
    have hc : evalR (Polynomial.C c) x = (c : ℝ) := by unfold evalR; simp
    rw [hc]
    have hfold : ∀ (l : List Int) (a : ℝ),
        l.foldl (fun acc (ci : Int) => acc * x + (ci : ℝ)) a =
          (do let y ← l; pure (y : ℝ)).foldl (fun acc ci => acc * x + ci) a := by
      intro l; induction l with
      | nil => intro a; rfl
      | cons y ys ih => intro a; exact ih (a * x + (y : ℝ))
    exact hfold cs (c : ℝ)

theorem eval_toC_ofReal (P : ℤ[X]) (x : ℝ) :
    (AuxCommon.toC P).eval (x : ℂ) = ((evalR P x : ℝ) : ℂ) := by
  unfold AuxCommon.toC evalR
  have hcomp : Complex.ofRealHom.comp (Int.castRingHom ℝ) = Int.castRingHom ℂ := RingHom.ext_int _ _
  rw [← hcomp, ← Polynomial.map_map]
  exact Polynomial.eval_map_apply (p := P.map (Int.castRingHom ℝ)) (f := Complex.ofRealHom) (x := x)

theorem norm_eval_toC_ofReal (P : ℤ[X]) (x : ℝ) :
    ‖(AuxCommon.toC P).eval (x : ℂ)‖ = |evalR P x| := by
  rw [eval_toC_ofReal, Complex.norm_real, Real.norm_eq_abs]

theorem foldl_horner_deg_lc : ∀ (cs : List Int) (p : ℤ[X]),
    p ≠ 0 →
    (cs.foldl (fun q ci => q * Polynomial.X + Polynomial.C ci) p) ≠ 0 ∧
    (cs.foldl (fun q ci => q * Polynomial.X + Polynomial.C ci) p).natDegree = p.natDegree + cs.length ∧
    (cs.foldl (fun q ci => q * Polynomial.X + Polynomial.C ci) p).leadingCoeff = p.leadingCoeff := by
  intro cs
  induction cs with
  | nil => intro p hp; exact ⟨hp, by simp, rfl⟩
  | cons ci cs ih =>
    intro p hp
    simp only [List.foldl_cons, List.length_cons]
    have hpx_ne : p * Polynomial.X ≠ 0 := mul_ne_zero hp Polynomial.X_ne_zero
    have hpx_deg : (p * Polynomial.X).natDegree = p.natDegree + 1 := Polynomial.natDegree_mul_X hp
    have hpx_lc : (p * Polynomial.X).leadingCoeff = p.leadingCoeff := by
      rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X, mul_one]
    have hlt : (Polynomial.C ci).natDegree < (p * Polynomial.X).natDegree := by
      rw [Polynomial.natDegree_C, hpx_deg]; omega
    have hstep_deg : (p * Polynomial.X + Polynomial.C ci).natDegree = p.natDegree + 1 := by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, hpx_deg]
    have hstep_lc : (p * Polynomial.X + Polynomial.C ci).leadingCoeff = p.leadingCoeff := by
      rw [add_comm, Polynomial.leadingCoeff_add_of_degree_lt (Polynomial.degree_lt_degree hlt), hpx_lc]
    have hstep_ne : p * Polynomial.X + Polynomial.C ci ≠ 0 := by
      intro h0
      have : (p * Polynomial.X + Polynomial.C ci).leadingCoeff = 0 := by rw [h0]; simp
      rw [hstep_lc] at this
      exact hp (Polynomial.leadingCoeff_eq_zero.mp this)
    obtain ⟨hne, hdeg, hlc⟩ := ih (p * Polynomial.X + Polynomial.C ci) hstep_ne
    refine ⟨hne, ?_, ?_⟩
    · rw [hdeg, hstep_deg]; omega
    · rw [hlc, hstep_lc]

theorem certPolys_head_pos_check :
    (List.finRange 17).all (fun j =>
      let cs := (certPolys.getD j.val ([], ivZero)).1
      decide (0 < cs.length) && decide (0 < cs.headD 0) &&
      decide (cs.length ≤ 11) && cs.all (fun c => decide (c.natAbs ≤ 2000))) = true := by
  decide

theorem certQ_props (j : Fin 17) :
    let cs := (certPolys.getD j.val ([], ivZero)).1
    certQ j ≠ 0 ∧ (certQ j).natDegree = cs.length - 1 ∧ (certQ j).leadingCoeff = cs.headD 0 ∧ 0 < cs.headD 0 := by
  have h := List.all_eq_true.mp certPolys_head_pos_check j (List.mem_finRange j)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hlen, hhd⟩, _⟩, _⟩ := h
  unfold certQ
  cases hcs : (certPolys.getD j.val ([], ivZero)).1 with
  | nil => rw [hcs] at hlen; simp at hlen
  | cons c0 rest =>
    rw [hcs] at hhd
    simp only [List.headD_cons] at hhd
    have hc0_ne : Polynomial.C c0 ≠ (0 : ℤ[X]) := by simp [ne_of_gt hhd]
    obtain ⟨hne, hdeg, hlc⟩ := foldl_horner_deg_lc rest (Polynomial.C c0) hc0_ne
    simp only [polyFromHighToLow, List.length_cons, Nat.add_sub_cancel, List.headD_cons]
    refine ⟨hne, ?_, ?_, hhd⟩
    · rw [hdeg, Polynomial.natDegree_C, Nat.zero_add]
    · rw [hlc, Polynomial.leadingCoeff_C]


def sumIvAbs (l : List Iv) : Nat :=
  l.foldl (fun a x => a + (ivAbsHi x).natAbs) 0

private theorem sumIvAbs_foldl_shift : ∀ (l : List Iv) (a : Nat),
    l.foldl (fun acc x => acc + (ivAbsHi x).natAbs) a = a + sumIvAbs l := by
  intro l
  induction l with
  | nil => intro a; simp [sumIvAbs]
  | cons x xs ih =>
    intro a
    unfold sumIvAbs
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih, ih ((ivAbsHi x).natAbs)]
    omega

theorem sumIvAbs_cons (x : Iv) (xs : List Iv) :
    sumIvAbs (x :: xs) = (ivAbsHi x).natAbs + sumIvAbs xs := by
  unfold sumIvAbs; simp only [List.foldl_cons, Nat.zero_add]; exact sumIvAbs_foldl_shift xs _

private theorem ivAbsHi_eq (x : Iv) : ivAbsHi x = max (-x.1) x.2 := rfl
private theorem ivAdd_eq (x y : Iv) : ivAdd x y = (x.1 + y.1, x.2 + y.2) := rfl

private theorem ivAbsHi_pt (a : Int) : (ivAbsHi (a, a)).natAbs = a.natAbs := by
  rw [ivAbsHi_eq]; dsimp only
  rcases le_total 0 a with h | h
  · rw [max_eq_right (by omega)]
  · rw [max_eq_left (by omega), Int.natAbs_neg]

private theorem ivAbsHi_ivAdd {x y : Iv} (hx : x.1 ≤ x.2) (hy : y.1 ≤ y.2) :
    (ivAbsHi (ivAdd x y)).natAbs ≤ (ivAbsHi x).natAbs + (ivAbsHi y).natAbs := by
  rw [ivAdd_eq, ivAbsHi_eq, ivAbsHi_eq, ivAbsHi_eq]; dsimp only; simp only [max_def]; split_ifs <;> omega

private theorem ivMul_pt_valid (x : Iv) (hx : x.1 ≤ x.2) (c : Int) :
    (ivMul x (c, c)).1 ≤ (ivMul x (c, c)).2 := by
  rw [ivMul_eq_corners hx le_rfl]
  unfold min4 max4; dsimp only
  have hmn_mx : min (min (x.1 * c) (x.1 * c)) (min (x.2 * c) (x.2 * c)) ≤
      max (max (x.1 * c) (x.1 * c)) (max (x.2 * c) (x.2 * c)) :=
    le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  have hf1 := fshrS_le (min (min (x.1 * c) (x.1 * c)) (min (x.2 * c) (x.2 * c)))
  have hc1 := le_cshrS (max (max (x.1 * c) (x.1 * c)) (max (x.2 * c) (x.2 * c)))
  have hR : (fshrS (min (min (x.1 * c) (x.1 * c)) (min (x.2 * c) (x.2 * c))) : ℝ) ≤
      (cshrS (max (max (x.1 * c) (x.1 * c)) (max (x.2 * c) (x.2 * c))) : ℝ) := by
    have hmnR : ((min (min (x.1 * c) (x.1 * c)) (min (x.2 * c) (x.2 * c)) : Int) : ℝ) / S ≤
        ((max (max (x.1 * c) (x.1 * c)) (max (x.2 * c) (x.2 * c)) : Int) : ℝ) / S :=
      div_le_div_of_nonneg_right (by exact_mod_cast hmn_mx) Sr_pos.le
    linarith
  exact_mod_cast hR

private theorem ivAbsHi_ivMul_pt {x : Iv} {c : Int} {K : Nat} (hx : x.1 ≤ x.2) (hc : c.natAbs ≤ K * S) :
    (ivAbsHi (ivMul x (c, c))).natAbs ≤ K * (ivAbsHi x).natAbs + 1 := by
  have hS : (0 : Int) < SI := by decide
  have hSI : SI = (S : Int) := rfl
  have hcI : -((K : Int) * SI) ≤ c ∧ c ≤ (K : Int) * SI := by
    have hcZ : (c.natAbs : Int) ≤ ((K * S : Nat) : Int) := Nat.cast_le.mpr hc
    push_cast at hcZ; rw [← hSI] at hcZ
    exact abs_le.mp hcZ
  have hx1 : -((ivAbsHi x : Int)) ≤ x.1 ∧ x.1 ≤ ivAbsHi x := by
    rw [ivAbsHi_eq]; simp only [max_def]; split_ifs <;> omega
  have hx2 : -((ivAbsHi x : Int)) ≤ x.2 ∧ x.2 ≤ ivAbsHi x := by
    rw [ivAbsHi_eq]; simp only [max_def]; split_ifs <;> omega
  have hmul_bnd : ∀ a : Int, -((ivAbsHi x : Int)) ≤ a → a ≤ ivAbsHi x →
      -((K : Int) * (ivAbsHi x) * SI) ≤ a * c ∧ a * c ≤ (K : Int) * (ivAbsHi x) * SI := by
    intro a ha1 ha2
    have hK0 : (0 : Int) ≤ (K : Int) * SI := by positivity
    have habs : a * c ≤ (ivAbsHi x) * ((K : Int) * SI) ∧ -((ivAbsHi x) * ((K : Int) * SI)) ≤ a * c := by
      constructor <;> nlinarith
    constructor <;> linarith
  have h1 := hmul_bnd x.1 hx1.1 hx1.2
  have h2 := hmul_bnd x.2 hx2.1 hx2.2
  have hmin : -((K : Int) * (ivAbsHi x) * SI) ≤ min (min (x.1 * c) (x.1 * c)) (min (x.2 * c) (x.2 * c)) := by
    simp only [le_min_iff]; exact ⟨⟨h1.1, h1.1⟩, ⟨h2.1, h2.1⟩⟩
  have hmax : max (max (x.1 * c) (x.1 * c)) (max (x.2 * c) (x.2 * c)) ≤ (K : Int) * (ivAbsHi x) * SI := by
    simp only [max_le_iff]; exact ⟨⟨h1.2, h1.2⟩, ⟨h2.2, h2.2⟩⟩
  have hf_ge : -((K : Int) * (ivAbsHi x)) - 1 ≤ fshrS (min (min (x.1 * c) (x.1 * c)) (min (x.2 * c) (x.2 * c))) := by
    rw [fshrS_eq_ediv]
    have hdiv := Int.le_ediv_of_mul_le hS (by nlinarith : (-((K : Int) * (ivAbsHi x)) - 1) * SI ≤ min (min (x.1 * c) (x.1 * c)) (min (x.2 * c) (x.2 * c)))
    change (-((K : Int) * (ivAbsHi x)) - 1) ≤ Int.ediv _ SI at hdiv
    linarith
  have hc_le : cshrS (max (max (x.1 * c) (x.1 * c)) (max (x.2 * c) (x.2 * c))) ≤ (K : Int) * (ivAbsHi x) + 1 := by
    rw [cshrS_eq_neg_ediv]
    have hdiv := Int.le_ediv_of_mul_le hS (by nlinarith : (-((K : Int) * (ivAbsHi x)) - 1) * SI ≤ -max (max (x.1 * c) (x.1 * c)) (max (x.2 * c) (x.2 * c)))
    change (-((K : Int) * (ivAbsHi x)) - 1) ≤ Int.ediv _ SI at hdiv
    linarith
  have hlo_le_hi : fshrS (min (min (x.1 * c) (x.1 * c)) (min (x.2 * c) (x.2 * c))) ≤
      cshrS (max (max (x.1 * c) (x.1 * c)) (max (x.2 * c) (x.2 * c))) := by
    have hv := ivMul_pt_valid x hx c
    rwa [ivMul_eq_corners hx le_rfl, min4, max4] at hv
  have habs_nonneg : 0 ≤ ivAbsHi x := by
    rw [ivAbsHi_eq]; simp only [max_def]; split_ifs <;> omega
  have hnat_x : ((ivAbsHi x).natAbs : Int) = ivAbsHi x := Int.natAbs_of_nonneg habs_nonneg
  rw [ivMul_eq_corners hx le_rfl]
  rw [ivAbsHi_eq]; unfold min4 max4; dsimp only
  set lo := fshrS (min (min (x.1 * c) (x.1 * c)) (min (x.2 * c) (x.2 * c)))
  set hi := cshrS (max (max (x.1 * c) (x.1 * c)) (max (x.2 * c) (x.2 * c)))
  have hmax_le : max (-lo) hi ≤ (K : Int) * (ivAbsHi x) + 1 := max_le (by linarith) hc_le
  have hmax_0 : 0 ≤ max (-lo) hi := by
    rcases le_total 0 hi with h0 | h0
    · exact h0.trans (le_max_right _ _)
    · exact (show 0 ≤ -lo by linarith).trans (le_max_left _ _)
  have hnat_m : ((max (-lo) hi).natAbs : Int) = max (-lo) hi := Int.natAbs_of_nonneg hmax_0
  have hZ : ((max (-lo) hi).natAbs : Int) ≤ ((K * (ivAbsHi x).natAbs + 1 : Nat) : Int) := by
    rw [hnat_m, Nat.cast_add, Nat.cast_mul, Nat.cast_one, hnat_x]; exact hmax_le
  exact Nat.cast_le.mp hZ

private theorem listIvAdd_valid : ∀ (xs ys : List Iv),
    (∀ x ∈ xs, x.1 ≤ x.2) → (∀ y ∈ ys, y.1 ≤ y.2) →
    ∀ z ∈ listIvAdd xs ys, z.1 ≤ z.2 := by
  intro xs; induction xs with
  | nil => intro ys _ hy z hz; exact hy z hz
  | cons x xs ih =>
    intro ys hx hy z hz
    cases ys with
    | nil => exact hx z hz
    | cons y ys =>
      simp only [listIvAdd, List.mem_cons] at hz
      rcases hz with rfl | hz
      · have h1 := hx x (by simp); have h2 := hy y (by simp); rw [ivAdd_eq]; dsimp only; omega
      · exact ih ys (fun a ha => hx a (by simp [ha])) (fun b hb => hy b (by simp [hb])) z hz

private theorem polyShiftStep_valid (mP hP ci : Int) (b : List Iv) (hb : ∀ x ∈ b, x.1 ≤ x.2) :
    ∀ z ∈ polyShiftStep mP hP ci b, z.1 ≤ z.2 := by
  have hM : ∀ x ∈ b.map (fun br => ivMul br (mP, mP)), x.1 ≤ x.2 := by
    intro x hx; rcases List.mem_map.mp hx with ⟨br, hbr, rfl⟩; exact ivMul_pt_valid br (hb br hbr) mP
  have hH : ∀ x ∈ ivZero :: b.map (fun br => ivMul br (hP, hP)), x.1 ≤ x.2 := by
    intro x hx; simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact le_rfl
    · rcases List.mem_map.mp hx with ⟨br, hbr, rfl⟩; exact ivMul_pt_valid br (hb br hbr) hP
  have hS := listIvAdd_valid _ _ hM hH
  unfold polyShiftStep; dsimp only
  cases h : listIvAdd (b.map fun br => ivMul br (mP, mP)) (ivZero :: b.map fun br => ivMul br (hP, hP)) with
  | nil => intro z hz; simp only [List.mem_singleton] at hz; subst hz; exact le_rfl
  | cons s0 rest =>
    rw [h] at hS
    intro z hz; simp only [List.mem_cons] at hz
    rcases hz with rfl | hz
    · have hs0 := hS s0 (by simp); rw [ivAdd_eq]; dsimp only; omega
    · exact hS z (by simp [hz])

private theorem sumIvAbs_listIvAdd : ∀ (xs ys : List Iv),
    (∀ x ∈ xs, x.1 ≤ x.2) → (∀ y ∈ ys, y.1 ≤ y.2) →
    sumIvAbs (listIvAdd xs ys) ≤ sumIvAbs xs + sumIvAbs ys := by
  intro xs
  induction xs with
  | nil => intro ys _ _; simp [listIvAdd, sumIvAbs]
  | cons x xs ih =>
    intro ys hx hy
    cases ys with
    | nil => simp [listIvAdd, sumIvAbs]
    | cons y ys =>
      simp only [listIvAdd, sumIvAbs_cons]
      have h1 := ivAbsHi_ivAdd (hx x (by simp)) (hy y (by simp))
      have h2 := ih ys (fun a ha => hx a (by simp [ha])) (fun b hb => hy b (by simp [hb]))
      omega

private theorem sumIvAbs_map_mul {c : Int} {K : Nat} (hc : c.natAbs ≤ K * S) :
    ∀ (xs : List Iv), (∀ x ∈ xs, x.1 ≤ x.2) →
    sumIvAbs (xs.map fun x => ivMul x (c, c)) ≤ K * sumIvAbs xs + xs.length := by
  intro xs
  induction xs with
  | nil => intro _; simp [sumIvAbs]
  | cons x xs ih =>
    intro hx
    simp only [List.map_cons, List.length_cons, sumIvAbs_cons]
    have h1 := ivAbsHi_ivMul_pt (hx x (by simp)) hc
    have h2 := ih (fun a ha => hx a (by simp [ha]))
    rw [Nat.mul_add]; omega

private theorem sumIvAbs_polyShiftStep {mP hP : Int} (hm : mP.natAbs ≤ 8 * S) (hh : hP.natAbs ≤ 4 * S)
    (ci : Int) (b : List Iv) (hb : ∀ x ∈ b, x.1 ≤ x.2) :
    sumIvAbs (polyShiftStep mP hP ci b) ≤ 12 * sumIvAbs b + 2 * b.length + ci.natAbs * S := by
  have hM : ∀ x ∈ b.map (fun br => ivMul br (mP, mP)), x.1 ≤ x.2 := by
    intro x hx; rcases List.mem_map.mp hx with ⟨br, hbr, rfl⟩; exact ivMul_pt_valid br (hb br hbr) mP
  have hH : ∀ x ∈ ivZero :: b.map (fun br => ivMul br (hP, hP)), x.1 ≤ x.2 := by
    intro x hx; simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact le_rfl
    · rcases List.mem_map.mp hx with ⟨br, hbr, rfl⟩; exact ivMul_pt_valid br (hb br hbr) hP
  have h1 := sumIvAbs_listIvAdd _ _ hM hH
  have h2 := sumIvAbs_map_mul hm b hb
  have h3 := sumIvAbs_map_mul hh b hb
  have hz : sumIvAbs (ivZero :: b.map fun x => ivMul x (hP, hP)) = sumIvAbs (b.map fun x => ivMul x (hP, hP)) := by
    rw [sumIvAbs_cons, ivAbsHi_eq]; simp [ivZero]
  rw [hz] at h1
  have hc_eq : (ivAbsHi (ci * SI, ci * SI)).natAbs = ci.natAbs * S := by
    rw [ivAbsHi_pt, Int.natAbs_mul]; rfl
  have hS := listIvAdd_valid _ _ hM hH
  unfold polyShiftStep; dsimp only
  cases h : listIvAdd (b.map fun x => ivMul x (mP, mP)) (ivZero :: b.map fun x => ivMul x (hP, hP)) with
  | nil =>
    rw [sumIvAbs_cons, hc_eq]; simp [sumIvAbs]
  | cons s0 rest =>
    rw [h] at hS
    rw [h, sumIvAbs_cons] at h1
    rw [sumIvAbs_cons]
    have ha := ivAbsHi_ivAdd (x := s0) (y := (ci * SI, ci * SI)) (hS s0 (by simp)) le_rfl
    omega

private def shiftBound : Nat → Nat
  | 0 => 2000 * S
  | k + 1 => 12 * shiftBound k + 2 * (k + 1) + 2000 * S

private theorem shiftBound_mono : ∀ {a b : Nat}, a ≤ b → shiftBound a ≤ shiftBound b := by
  intro a b hab
  induction hab with
  | refl => exact le_rfl
  | @step m _ ih =>
    change shiftBound a ≤ 12 * shiftBound m + 2 * (m + 1) + 2000 * S
    omega

private theorem shiftBound_le : ∀ k, k ≤ 10 → shiftBound k ≤ 16 ^ (k + 4) * S := by
  intro k
  induction k with
  | zero =>
    intro _
    unfold shiftBound
    exact Nat.mul_le_mul_right S (by decide : 2000 ≤ 16 ^ 4)
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    have h2k : 2 * (k + 1) ≤ S :=
      le_trans (by omega : 2 * (k + 1) ≤ 2 ^ 5)
        (show 2 ^ 5 ≤ 2 ^ 100 from Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 5 ≤ 100))
    have h2001 : 2001 ≤ 4 * 16 ^ (k + 4) :=
      le_trans (by decide : 2001 ≤ 4 * 16 ^ 4)
        (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by decide : 0 < 16) (by omega : 4 ≤ k + 4)))
    have htail : 2 * (k + 1) + 2000 * S ≤ 4 * 16 ^ (k + 4) * S := by
      calc 2 * (k + 1) + 2000 * S
          ≤ S + 2000 * S := Nat.add_le_add_right h2k _
        _ = 2001 * S := by ring
        _ ≤ 4 * 16 ^ (k + 4) * S := Nat.mul_le_mul_right S h2001
    change 12 * shiftBound k + 2 * (k + 1) + 2000 * S ≤ 16 ^ (k + 5) * S
    calc 12 * shiftBound k + 2 * (k + 1) + 2000 * S
        ≤ 12 * (16 ^ (k + 4) * S) + 4 * 16 ^ (k + 4) * S := by omega
      _ = 16 ^ (k + 5) * S := by rw [show k + 5 = (k + 4) + 1 by omega, Nat.pow_succ]; ring

private theorem shiftBound_10_lt : shiftBound 10 + 1 < S * 2 ^ 128 := by
  have h10 := shiftBound_le 10 le_rfl
  have h56 : 16 ^ 14 = 2 ^ 56 := by rw [show (16 : Nat) = 2 ^ 4 by decide, ← Nat.pow_mul]
  have hpow : 2 ^ 56 + 1 < 2 ^ 128 := by
    have hpos : 1 ≤ 2 ^ 56 := Nat.one_le_pow 56 2 (by decide : 0 < 2)
    have hlt : 2 ^ 56 + 1 ≤ 2 ^ 57 := by rw [show (57 : Nat) = 56 + 1 by rfl, Nat.pow_succ]; omega
    exact lt_of_le_of_lt hlt (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 57 < 128))
  have hSpos : 1 ≤ S := Nat.succ_le_of_lt S_pos
  calc shiftBound 10 + 1
      ≤ 16 ^ 14 * S + 1 := Nat.add_le_add_right h10 1
    _ ≤ 2 ^ 56 * S + S := by rw [h56]; exact Nat.add_le_add_left hSpos _
    _ = (2 ^ 56 + 1) * S := by ring
    _ < 2 ^ 128 * S := Nat.mul_lt_mul_of_pos_right hpow S_pos
    _ = S * 2 ^ 128 := Nat.mul_comm _ _

private theorem polyShiftStep_len (mP hP ci : Int) (b : List Iv) :
    (polyShiftStep mP hP ci b).length = b.length + 1 := by
  have hlistAdd_len : ∀ (xs ys : List Iv), ys.length = xs.length + 1 → (listIvAdd xs ys).length = xs.length + 1 := by
    intro xs; induction xs with
    | nil => intro ys hy; simp [listIvAdd, hy]
    | cons x xs ih =>
      intro ys hy; cases ys with
      | nil => simp at hy
      | cons y ys => simp [listIvAdd, ih ys (Nat.succ.inj hy)]
  have hsum : (listIvAdd (b.map fun x => ivMul x (mP, mP))
      (ivZero :: b.map fun x => ivMul x (hP, hP))).length = b.length + 1 := by
    simpa using hlistAdd_len (b.map fun x => ivMul x (mP, mP)) (ivZero :: b.map fun x => ivMul x (hP, hP)) (by simp)
  unfold polyShiftStep; dsimp only
  cases h : listIvAdd (b.map fun x => ivMul x (mP, mP)) (ivZero :: b.map fun x => ivMul x (hP, hP)) with
  | nil => rw [h] at hsum; simp at hsum
  | cons s0 rest => rw [h] at hsum; simpa using hsum

theorem certPolys_hlogAll :
    ∀ m h : Int, m.natAbs ≤ 8 * S → 0 < h → h ≤ 4 * SI →
      ∀ i < certPolys.length,
        (polyShift (certPolys.getD i ([], ivZero)).1 m h).foldl (fun a x => a + (ivAbsHi x).natAbs) 0 + 1 < S * 2 ^ 128 := by
  intro m h hm hhPos hhLe i hi
  have hhNat : h.natAbs ≤ 4 * S := by
    have hSI : SI = (S : Int) := rfl
    have hnat : (h.natAbs : Int) = h := Int.natAbs_of_nonneg hhPos.le
    exact Nat.cast_le (α := Int).mp (by rw [hnat, Nat.cast_mul, Nat.cast_ofNat, ← hSI]; exact hhLe)
  have hchk := List.all_eq_true.mp certPolys_head_pos_check ⟨i, hi⟩ (List.mem_finRange ⟨i, hi⟩)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨hlenPos, _⟩, hlenLe⟩, hall⟩ := hchk
  change sumIvAbs (polyShift (certPolys.getD i ([], ivZero)).1 m h) + 1 < S * 2 ^ 128
  cases hcs : (certPolys.getD i ([], ivZero)).1 with
  | nil => rw [hcs] at hlenPos; simp at hlenPos
  | cons c0 rest =>
    rw [hcs] at hlenLe hall
    simp only [List.length_cons] at hlenLe
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
    have hfold : ∀ (cs : List Int) (b : List Iv) (k : Nat),
        b.length = k + 1 → (∀ x ∈ b, x.1 ≤ x.2) → sumIvAbs b ≤ shiftBound k →
        cs.all (fun c => decide (c.natAbs ≤ 2000)) = true →
        sumIvAbs (cs.foldl (fun a ci => polyShiftStep m h ci a) b) ≤ shiftBound (k + cs.length) := by
      intro cs
      induction cs with
      | nil => intro b k _ _ hb _; simpa using hb
      | cons ci cs ih =>
        intro b k hbl hbv hb hca
        simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hca
        have hstep := sumIvAbs_polyShiftStep hm hhNat ci b hbv
        have hciS : ci.natAbs * S ≤ 2000 * S := Nat.mul_le_mul_right S hca.1
        have hsb : sumIvAbs (polyShiftStep m h ci b) ≤ shiftBound (k + 1) := by
          unfold shiftBound; omega
        have hrec := ih (polyShiftStep m h ci b) (k + 1) (by rw [polyShiftStep_len, hbl])
          (polyShiftStep_valid m h ci b hbv) hsb hca.2
        simpa [List.length_cons, show k + 1 + cs.length = k + (cs.length + 1) by omega] using hrec
    have hb0 : sumIvAbs [(c0 * SI, c0 * SI)] ≤ shiftBound 0 := by
      rw [sumIvAbs_cons, ivAbsHi_pt, Int.natAbs_mul]
      change c0.natAbs * S + 0 ≤ 2000 * S
      rw [Nat.add_zero]; exact Nat.mul_le_mul_right S hall.1
    have hbv0 : ∀ x ∈ [(c0 * SI, c0 * SI)], x.1 ≤ x.2 := by
      intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact le_rfl
    have hres := hfold rest [(c0 * SI, c0 * SI)] 0 rfl hbv0 hb0 hall.2
    have hle10 := hres.trans (shiftBound_mono (by omega : 0 + rest.length ≤ 10))
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_right hle10 1) shiftBound_10_lt

end Trace86.Cert

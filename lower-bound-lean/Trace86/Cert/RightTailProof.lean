module

public import Trace86.RightTail
public import Trace86.Cert.Polys
import Trace86.FmmPanelDeg4Sound1


@[expose] public section

open MeasureTheory Set Real Polynomial AuxCore Trace86 Trace86.Fmm

namespace Trace86.Cert

def evalAsc : List Int → ℝ → ℝ
  | [], _ => 0
  | a :: as, t => (a : ℝ) + t * evalAsc as t

def addAsc : List Int → List Int → List Int
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: addAsc xs ys

def mulLinear8Asc (p : List Int) : List Int :=
  addAsc (p.map (fun a => 8 * a)) (0 :: p)

def shiftPoly8 : List Int → List Int
  | [] => []
  | c :: cs => cs.foldl (fun p ci => addAsc (mulLinear8Asc p) [ci]) [c]

def powLinear8Asc : Nat → List Int
  | 0 => [1]
  | d + 1 => mulLinear8Asc (powLinear8Asc d)

def subAsc : List Int → List Int → List Int
  | [], ys => ys.map (fun y => -y)
  | xs, [] => xs
  | x :: xs, y :: ys => (x - y) :: subAsc xs ys

def compPoly8 (coeff : List Int) : List Int :=
  match coeff with
  | [] => []
  | lc :: cs => subAsc ((powLinear8Asc cs.length).map (fun a => lc * a)) (shiftPoly8 (lc :: cs))

theorem evalAsc_addAsc : ∀ (xs ys : List Int) (t : ℝ),
    evalAsc (addAsc xs ys) t = evalAsc xs t + evalAsc ys t := by
  intro xs
  induction xs with
  | nil => intro ys t; simp [addAsc, evalAsc]
  | cons x xs ih =>
    intro ys t
    cases ys with
    | nil => simp [addAsc, evalAsc]
    | cons y ys => simp only [addAsc, evalAsc, ih]; push_cast; ring

theorem evalAsc_subAsc : ∀ (xs ys : List Int) (t : ℝ),
    evalAsc (subAsc xs ys) t = evalAsc xs t - evalAsc ys t := by
  intro xs
  induction xs with
  | nil =>
    intro ys t
    induction ys with
    | nil => simp [subAsc, evalAsc]
    | cons y ys ih => simp only [subAsc, List.map_cons, evalAsc] at ih ⊢; push_cast; rw [ih]; ring
  | cons x xs ih =>
    intro ys t
    cases ys with
    | nil => simp [subAsc, evalAsc]
    | cons y ys => simp only [subAsc, evalAsc, ih]; push_cast; ring

theorem evalAsc_map_mul (c : Int) : ∀ (xs : List Int) (t : ℝ),
    evalAsc (xs.map (fun a => c * a)) t = (c : ℝ) * evalAsc xs t := by
  intro xs
  induction xs with
  | nil => intro t; simp [evalAsc]
  | cons x xs ih => intro t; simp only [List.map_cons, evalAsc, ih]; push_cast; ring

theorem evalAsc_mulLinear8Asc (p : List Int) (t : ℝ) :
    evalAsc (mulLinear8Asc p) t = evalAsc p t * (8 + t) := by
  unfold mulLinear8Asc
  rw [evalAsc_addAsc, evalAsc_map_mul]
  simp only [evalAsc, Int.cast_zero, zero_add]
  push_cast; ring

theorem evalAsc_powLinear8Asc (d : Nat) (t : ℝ) :
    evalAsc (powLinear8Asc d) t = (8 + t) ^ d := by
  induction d with
  | zero => simp [powLinear8Asc, evalAsc]
  | succ d ih => rw [powLinear8Asc, evalAsc_mulLinear8Asc, ih, pow_succ]

theorem evalAsc_shiftPoly8 (coeff : List Int) (t : ℝ) :
    evalAsc (shiftPoly8 coeff) t = evalHighToLow coeff (8 + t) := by
  cases coeff with
  | nil => simp [shiftPoly8, evalAsc, evalHighToLow]
  | cons c cs =>
    suffices ∀ (ds p : List Int),
        evalAsc (ds.foldl (fun q ci => addAsc (mulLinear8Asc q) [ci]) p) t =
          ds.foldl (fun a ci => a * (8 + t) + (ci : ℝ)) (evalAsc p t) by
      simpa [shiftPoly8, evalHighToLow, evalAsc] using this cs [c]
    intro ds
    induction ds with
    | nil => intro p; rfl
    | cons ci ds ih =>
      intro p
      simp only [List.foldl_cons]
      rw [ih, evalAsc_addAsc, evalAsc_mulLinear8Asc]
      simp [evalAsc]

theorem evalAsc_compPoly8 (c0 : Int) (cs : List Int) (t : ℝ) :
    evalAsc (compPoly8 (c0 :: cs)) t = (c0 : ℝ) * (8 + t) ^ cs.length - evalHighToLow (c0 :: cs) (8 + t) := by
  unfold compPoly8
  rw [evalAsc_subAsc, evalAsc_map_mul, evalAsc_powLinear8Asc, evalAsc_shiftPoly8]

theorem evalAsc_nonneg {p : List Int} {t : ℝ} (ht : 0 ≤ t)
    (hall : p.all (fun a => decide (0 ≤ a)) = true) : 0 ≤ evalAsc p t := by
  induction p with
  | nil => simp [evalAsc]
  | cons a as ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
    simp only [evalAsc]
    have ha : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast hall.1
    have hrest := ih hall.2
    nlinarith

theorem evalAsc_pos {p : List Int} {t : ℝ} (ht : 0 ≤ t)
    (hhd : 0 < p.headD 0) (hall : p.all (fun a => decide (0 ≤ a)) = true) : 0 < evalAsc p t := by
  cases p with
  | nil => simp at hhd
  | cons a as =>
    simp only [List.headD_cons] at hhd
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
    simp only [evalAsc]
    have ha : (0 : ℝ) < (a : ℝ) := by exact_mod_cast hhd
    have hrest := evalAsc_nonneg ht hall.2
    nlinarith

theorem rightTail_polys_check :
    (List.finRange 17).all (fun j =>
      let cs := (certPolys.getD j.val ([], ivZero)).1
      let sh := shiftPoly8 cs
      let cp := compPoly8 cs
      decide (0 < sh.headD 0) && sh.all (fun a => decide (0 ≤ a)) &&
      cp.all (fun a => decide (0 ≤ a))) = true := by
  decide

def betaNum : Nat :=
  (List.finRange 17).foldl (fun acc j =>
    acc + certWNum j * ((certPolys.getD j.val ([], ivZero)).1.length - 1)) 0 + 20 * S_NUM

theorem beta_le_eight_ok : betaNum ≤ 8 * POLY_W_DEN := by decide

def log8Hi : Int := (ivLogRat 8 1).2
def log5Hi : Int := (ivLogRat 5 1).2
def log357Hi : Int := (ivLogRat 357 1).2

theorem rightTail_margin8_ok :
    let lhs : Int :=
      ((8 * TARGET_DEN - TARGET_NUM : Nat) : Int) * ((POLY_W_DEN * S : Nat) : Int) +
      ((E_LO_NUM * TARGET_DEN * S : Nat) : Int)
    let rhs : Int :=
      ((TARGET_DEN : Int) * (
        ((certWNum ⟨14, by decide⟩ : Int) * log357Hi) +
        ((certWNum ⟨15, by decide⟩ : Int) * log5Hi) +
        ((betaNum : Int) * log8Hi)))
    rhs ≤ lhs := by
  decide

theorem cert_aux_nonneg_on_ge_8 {x : ℝ} (hx : 8 ≤ x) :
    0 ≤ (eLoCert - targetCert) + x -
      2 * (∫ y, Real.log |x - y| * Trace86.pwLin N_SEGS eCert GCert y) -
      ∑ j : Fin 17, certW j * Real.log |evalR (certQ j) x| := by
  have hD := certDataValid
  have he0 : 0 ≤ eCert 0 := by unfold eCert D_GRID; positivity
  have heN : eCert N_SEGS ≤ 8 := by
    have hle := (checkKnotsAndHeights_extract (N_SEGS + 1) 0 knotsAndHeights_ok N_SEGS (Nat.zero_le _) (by omega)).2.1
    unfold eCert; rw [div_le_iff₀ D_GRID_pos]
    have : ((knotInt N_SEGS : Nat) : ℝ) ≤ ((8 * D_GRID : Nat) : ℝ) := by exact_mod_cast hle
    push_cast at this; linarith
  have hs_int : ∫ y, Trace86.pwLin N_SEGS eCert GCert y = sCert := by
    rw [Trace86.integral_pwLin hD.1, cert_total_mass]
  let lc : Fin 17 → ℝ := fun j => ((certPolys.getD j.val ([], ivZero)).1.headD 0 : ℝ)
  have hlc_pos : ∀ j : Fin 17, 0 < lc j := fun j => by
    dsimp [lc]; exact_mod_cast (certQ_props j).2.2.2
  have hQbound : ∀ j : Fin 17, ∀ y : ℝ, 8 ≤ y →
      0 < evalR (certQ j) y ∧ evalR (certQ j) y ≤ lc j * y ^ (certQ j).natDegree := by
    intro j y hy
    have hchk := List.all_eq_true.mp rightTail_polys_check j (List.mem_finRange j)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨hhd, hsh⟩, hcp⟩ := hchk
    obtain ⟨_, hdeg, _, _⟩ := certQ_props j
    set t := y - 8
    have ht : 0 ≤ t := by linarith
    have hy_eq : y = 8 + t := by dsimp [t]; ring
    rw [hy_eq]
    unfold certQ
    rw [evalR_polyFromHighToLow, ← evalAsc_shiftPoly8]
    refine ⟨evalAsc_pos ht hhd hsh, ?_⟩
    cases hcs : (certPolys.getD j.val ([], ivZero)).1 with
    | nil =>
      rw [hcs] at hhd; simp [shiftPoly8] at hhd
    | cons c0 rest =>
      rw [certQ, hcs] at hdeg
      have hdeg' : (polyFromHighToLow (c0 :: rest)).natDegree = rest.length := by simpa using hdeg
      have hlc' : lc j = (c0 : ℝ) := by dsimp [lc]; rw [hcs]; rfl
      rw [hdeg', hlc']
      rw [hcs] at hcp
      have hcomp := evalAsc_nonneg ht hcp
      rw [evalAsc_compPoly8] at hcomp
      rw [evalAsc_shiftPoly8]; linarith
  have hbeta_eq : (∑ j : Fin 17, certW j * ((certQ j).natDegree : ℝ)) + 2 * sCert =
      (betaNum : ℝ) / (POLY_W_DEN : ℝ) := by
    have hdeg_sum : ∑ j : Fin 17, certW j * ((certQ j).natDegree : ℝ) =
        ((List.finRange 17).foldl (fun acc j =>
          acc + certWNum j * ((certPolys.getD j.val ([], ivZero)).1.length - 1)) 0 : Nat) / (POLY_W_DEN : ℝ) := by
      have hterm : ∀ j : Fin 17, certW j * ((certQ j).natDegree : ℝ) =
          ((certWNum j * ((certPolys.getD j.val ([], ivZero)).1.length - 1) : Nat) : ℝ) / (POLY_W_DEN : ℝ) := by
        intro j; rw [(certQ_props j).2.1]; unfold certW; push_cast; ring
      rw [Finset.sum_congr rfl (fun j _ => hterm j), ← Finset.sum_div]
      congr 1
      have hfold : ∀ (l : List (Fin 17)) (a : Nat),
          l.foldl (fun acc j => acc + certWNum j * ((certPolys.getD j.val ([], ivZero)).1.length - 1)) a =
          a + (l.map fun j => certWNum j * ((certPolys.getD j.val ([], ivZero)).1.length - 1)).sum := by
        intro l; induction l with
        | nil => intro a; simp
        | cons x xs ih => intro a; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; omega
      rw [hfold, Nat.zero_add]
      have hsum_nat : (∑ j : Fin 17, (certWNum j * ((certPolys.getD j.val ([], ivZero)).1.length - 1) : Nat)) =
          ((List.finRange 17).map fun j => certWNum j * ((certPolys.getD j.val ([], ivZero)).1.length - 1)).sum := by
        rw [← Fin.sum_univ_def]
      exact_mod_cast hsum_nat
    rw [hdeg_sum]
    have hs2 : 2 * sCert = ((20 * S_NUM : Nat) : ℝ) / (POLY_W_DEN : ℝ) := by
      unfold sCert MASS_DEN POLY_W_DEN; push_cast; ring
    rw [hs2, ← add_div]
    unfold betaNum; push_cast; rfl
  have hPD : (0 : ℝ) < (POLY_W_DEN : ℝ) := by unfold POLY_W_DEN; positivity
  have hbeta : (∑ j : Fin 17, certW j * ((certQ j).natDegree : ℝ)) + 2 * sCert ≤ 8 := by
    rw [hbeta_eq, div_le_iff₀ hPD]
    have : (betaNum : ℝ) ≤ ((8 * POLY_W_DEN : Nat) : ℝ) := by exact_mod_cast beta_le_eight_ok
    push_cast at this; linarith
  have hlog8 : Real.log 8 ≤ (log8Hi : ℝ) / S := by
    have h1 := InIv_logRat (a := 8) (b := 1) (by decide) (by decide) (by decide) (by decide)
    rw [Nat.cast_ofNat, Nat.cast_one, div_one] at h1
    exact (le_div_iff₀' Sr_pos).mpr h1.2
  have hlog5 : Real.log 5 ≤ (log5Hi : ℝ) / S := by
    have h1 := InIv_logRat (a := 5) (b := 1) (by decide) (by decide) (by decide) (by decide)
    rw [Nat.cast_ofNat, Nat.cast_one, div_one] at h1
    exact (le_div_iff₀' Sr_pos).mpr h1.2
  have hlog357 : Real.log 357 ≤ (log357Hi : ℝ) / S := by
    have h1 := InIv_logRat (a := 357) (b := 1) (by decide) (by decide) (by decide) (by decide)
    rw [Nat.cast_ofNat, Nat.cast_one, div_one] at h1
    exact (le_div_iff₀' Sr_pos).mpr h1.2
  have hlead_sum : ∑ j : Fin 17, certW j * Real.log (lc j) =
      certW 14 * Real.log 357 + certW 15 * Real.log 5 := by
    have hfr : List.finRange 17 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] := by decide
    rw [Fin.sum_univ_def, hfr]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have hlc_vals :
        lc 0 = 1 ∧ lc 1 = 1 ∧ lc 2 = 1 ∧ lc 3 = 1 ∧ lc 4 = 1 ∧ lc 5 = 1 ∧ lc 6 = 1 ∧
        lc 7 = 1 ∧ lc 8 = 1 ∧ lc 9 = 1 ∧ lc 10 = 1 ∧ lc 11 = 1 ∧ lc 12 = 1 ∧ lc 13 = 1 ∧
        lc 14 = 357 ∧ lc 15 = 5 ∧ lc 16 = 1 := by
      refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
        (dsimp [lc, certPolys]; norm_num)
    simp only [hlc_vals, Real.log_one, mul_zero, zero_add, add_zero]
  have hmargin8 : 0 ≤ 8 - targetCert + eLoCert - (∑ j : Fin 17, certW j * Real.log (lc j)) -
      ((∑ j : Fin 17, certW j * ((certQ j).natDegree : ℝ)) + 2 * sCert) * Real.log 8 := by
    rw [hlead_sum, hbeta_eq]
    have hTD : (0 : ℝ) < (TARGET_DEN : ℝ) := by unfold TARGET_DEN; positivity
    have hED : (E_LO_DEN : ℝ) = (POLY_W_DEN : ℝ) := by unfold E_LO_DEN POLY_W_DEN; rfl
    have hokR : (((TARGET_DEN : Int) * (
          ((certWNum 14 : Int) * log357Hi) +
          ((certWNum 15 : Int) * log5Hi) +
          ((betaNum : Int) * log8Hi)) : Int) : ℝ) ≤
        ((((8 * TARGET_DEN - TARGET_NUM : Nat) : Int) * ((POLY_W_DEN * S : Nat) : Int) +
          ((E_LO_NUM * TARGET_DEN * S : Nat) : Int) : Int) : ℝ) := by
      exact_mod_cast rightTail_margin8_ok
    have h8sub : ((8 * TARGET_DEN - TARGET_NUM : Nat) : ℝ) = 8 * (TARGET_DEN : ℝ) - (TARGET_NUM : ℝ) := by
      have hle : TARGET_NUM ≤ 8 * TARGET_DEN := by unfold TARGET_NUM TARGET_DEN; decide
      rw [Nat.cast_sub hle]; push_cast; rfl
    push_cast at hokR; rw [h8sub] at hokR
    have hcomb : certW 14 * Real.log 357 + certW 15 * Real.log 5 +
        (betaNum : ℝ) / (POLY_W_DEN : ℝ) * Real.log 8 ≤
        ((certWNum 14 : ℝ) * (log357Hi : ℝ) +
         (certWNum 15 : ℝ) * (log5Hi : ℝ) +
         (betaNum : ℝ) * (log8Hi : ℝ)) / ((POLY_W_DEN : ℝ) * (S : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left hlog357 (certW_nonneg 14)
      have h2 := mul_le_mul_of_nonneg_left hlog5 (certW_nonneg 15)
      have h3 := mul_le_mul_of_nonneg_left hlog8 (div_nonneg (Nat.cast_nonneg betaNum) hPD.le)
      unfold certW at h1 h2 ⊢
      have heq : (certWNum 14 : ℝ) / POLY_W_DEN * ((log357Hi : ℝ) / S) +
          (certWNum 15 : ℝ) / POLY_W_DEN * ((log5Hi : ℝ) / S) +
          (betaNum : ℝ) / POLY_W_DEN * ((log8Hi : ℝ) / S) =
          ((certWNum 14 : ℝ) * (log357Hi : ℝ) +
           (certWNum 15 : ℝ) * (log5Hi : ℝ) +
           (betaNum : ℝ) * (log8Hi : ℝ)) / ((POLY_W_DEN : ℝ) * (S : ℝ)) := by
        field_simp [hPD.ne', Sr_pos.ne']
      linarith
    have hdiv_le : ((certWNum 14 : ℝ) * (log357Hi : ℝ) +
         (certWNum 15 : ℝ) * (log5Hi : ℝ) +
         (betaNum : ℝ) * (log8Hi : ℝ)) / ((POLY_W_DEN : ℝ) * (S : ℝ)) ≤
        8 - targetCert + eLoCert := by
      unfold targetCert eLoCert; rw [hED]
      rw [div_le_iff₀ (mul_pos hPD Sr_pos)]
      have hscale : (8 - (TARGET_NUM : ℝ) / TARGET_DEN + (E_LO_NUM : ℝ) / POLY_W_DEN) * ((POLY_W_DEN : ℝ) * (S : ℝ)) =
          ((8 * (TARGET_DEN : ℝ) - TARGET_NUM) * (POLY_W_DEN : ℝ) * (S : ℝ) +
            (E_LO_NUM : ℝ) * TARGET_DEN * (S : ℝ)) / TARGET_DEN := by
        field_simp [hTD.ne', hPD.ne']
      rw [hscale, le_div_iff₀ hTD]
      ring_nf at hokR ⊢; linarith
    linarith
  have hmain := aux_nonneg_of_ge_eight hD.1 hD.2.1 he0 heN hs_int certW_nonneg hlc_pos hQbound hbeta hmargin8 hx
  linarith

end Trace86.Cert

module

public import Trace86.FmmPolyAbsorbSound
public import Trace86.FmmPolyNatFastSound
import Trace86.FmmNatFastSound6

@[expose] public section

open Real AuxCore

namespace Trace86.Fmm

private theorem padIv_spec : ∀ (n : ℕ) (xs : List Iv),
    (padIv n xs).length = n ∧
    ∀ i < n, (padIv n xs).getD i ivZero = if i < xs.length then xs.getD i ivZero else ivZero
  | 0, _ => ⟨rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | n + 1, [] => by
    obtain ⟨hl, hg⟩ := padIv_spec n []
    refine ⟨by simp [padIv, hl], fun i hi => ?_⟩
    cases i with
    | zero => simp [padIv]
    | succ i' => simpa [padIv] using hg i' (Nat.lt_of_succ_lt_succ hi)
  | n + 1, x :: xs => by
    obtain ⟨hl, hg⟩ := padIv_spec n xs
    refine ⟨by simp [padIv, hl], fun i hi => ?_⟩
    cases i with
    | zero => simp [padIv]
    | succ i' =>
      simp only [padIv, List.getD_cons_succ, List.length_cons, Nat.succ_lt_succ_iff]
      exact hg i' (Nat.lt_of_succ_lt_succ hi)

private theorem divB0List_spec (posSign : Bool) (b0Pos : Iv) (fb0 : ℝ)
    (hdiv : ∀ (x : ℝ) (xiv : Iv), InIv x xiv → InIv (x / fb0) (ivDivPos (if posSign then xiv else ivNeg xiv) b0Pos)) :
    ∀ (xs : List Iv) (fx : ℕ → ℝ),
      (∀ i < xs.length, InIv (fx i) (xs.getD i ivZero)) →
      (divB0List posSign b0Pos xs).length = xs.length ∧
      ∀ i < xs.length, InIv (fx i / fb0) ((divB0List posSign b0Pos xs).getD i ivZero)
  | [], _, _ => ⟨rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | x :: xs, fx, hfx => by
    obtain ⟨hl, hg⟩ := divB0List_spec posSign b0Pos fb0 hdiv xs (fun i => fx (i + 1))
      (fun i hi => by simpa using hfx (i + 1) (Nat.succ_lt_succ hi))
    refine ⟨by simp [divB0List, hl], fun i hi => ?_⟩
    cases i with
    | zero =>
      simp only [divB0List, List.getD_cons_zero]
      exact hdiv (fx 0) x (by simpa using hfx 0 (Nat.succ_pos _))
    | succ i' =>
      simp only [divB0List, List.getD_cons_succ]
      exact hg i' (Nat.lt_of_succ_lt_succ hi)

private theorem kronPolyMul15Fast_spec {a b lo : List Iv} {hiErr : ℤ} {fa fb : ℕ → ℝ}
    (haLen : a.length = 15) (hbLen : b.length = 15)
    (hfa : ∀ i < 15, InIv (fa i) (a.getD i ivZero))
    (hfb : ∀ j < 15, InIv (fb j) (b.getD j ivZero))
    (hres : kronPolyMul15Fast a b = some (lo, hiErr)) :
    lo.length = 15 ∧ 0 ≤ hiErr ∧
    (∀ k < 15, InIv (∑ i ∈ Finset.range (k + 1), fa i * fb (k - i)) (lo.getD k ivZero)) ∧
    ∀ u : ℝ, |u| ≤ 1 →
      |(∑ i ∈ Finset.range 15, fa i * u ^ i) * (∑ j ∈ Finset.range 15, fb j * u ^ j) -
        ∑ k ∈ Finset.range 15, (∑ i ∈ Finset.range (k + 1), fa i * fb (k - i)) * u ^ k| ≤
        (hiErr : ℝ) / (S : ℝ) := by
  unfold kronPolyMul15Fast at hres
  cases hn : kronPolyMul15NatOpt a b with
  | some p =>
    rw [hn] at hres; cases hres
    exact kronPolyMul15NatOpt_spec haLen hbLen hfa hfb hn
  | none =>
    rw [hn] at hres
    exact kronPolyMul15Opt_spec haLen hbLen hfa hfb hres

private lemma ivDivPosNat_eq {x : Iv} {m : ℕ} :
    ivDivPosNat x m = ivScalePos x 1 m := by
  rcases x with ⟨x1, x2⟩
  unfold ivDivPosNat ivScalePos fdiv cdiv; dsimp only
  rw [show Int.mul x1 (Int.ofNat 1) = x1 from Int.mul_one x1,
      show Int.mul x2 (Int.ofNat 1) = x2 from Int.mul_one x2]
  rfl

private theorem polyPowLogLoop_spec {A : List Iv} {fA : ℕ → ℝ} {rhoHi : ℤ} {ρ : ℝ}
    (hALen : A.length = 15) (hfA : ∀ j < 15, InIv (fA j) (A.getD j ivZero))
    (hρ0 : 0 ≤ ρ) (hρ : (S : ℝ) * ρ ≤ (rhoHi : ℝ))
    (hAu : ∀ u : ℝ, |u| ≤ 1 → |∑ j ∈ Finset.range 15, fA j * u ^ j| ≤ ρ) :
    ∀ (rem m : ℕ) (sgn : ℤ) (pCur : List Iv) (fp : ℕ → ℝ) (em : ℤ)
      (acc : List Iv) (facc : ℕ → ℝ) (totErr : ℤ) (sPoly : List Iv) (totErrOut : ℤ),
      1 ≤ m →
      (sgn = 1 ∧ m % 2 = 1 ∨ sgn = -1 ∧ m % 2 = 0) →
      pCur.length = 15 → (∀ j < 15, InIv (fp j) (pCur.getD j ivZero)) →
      0 ≤ em →
      (∀ u : ℝ, |u| ≤ 1 → |(∑ j ∈ Finset.range 15, fA j * u ^ j) ^ m - ∑ j ∈ Finset.range 15, fp j * u ^ j| ≤ (em : ℝ) / (S : ℝ)) →
      acc.length = 15 → (∀ j < 15, InIv (facc j) (acc.getD j ivZero)) →
      polyPowLogLoop A rhoHi rem m sgn pCur em acc totErr = some (sPoly, totErrOut) →
      sPoly.length = 15 ∧
      ∃ cs : ℕ → ℝ, (∀ j < 15, InIv (cs j) (sPoly.getD j ivZero)) ∧
      ∀ u : ℝ, |u| ≤ 1 →
        |(∑ j ∈ Finset.range 15, facc j * u ^ j) +
          (∑ r ∈ Finset.range rem, (-1 : ℝ) ^ (m + r - 1) / ((m + r : ℕ) : ℝ) * (∑ j ∈ Finset.range 15, fA j * u ^ j) ^ (m + r)) -
          (∑ j ∈ Finset.range 15, cs j * u ^ j)| ≤ ((totErrOut - totErr : ℤ) : ℝ) / (S : ℝ) := by
  intro rem
  induction rem with
  | zero =>
    intro m sgn pCur fp em acc facc totErr sPoly totErrOut _ _ _ _ _ _ haccLen hfacc hres
    simp only [polyPowLogLoop, Option.some.injEq, Prod.mk.injEq] at hres
    obtain ⟨rfl, rfl⟩ := hres
    refine ⟨haccLen, facc, hfacc, fun u _ => ?_⟩
    simp
  | succ n ih =>
    intro m sgn pCur fp em acc facc totErr sPoly totErrOut hm1 hsgn hpLen hfp hem0 hperr haccLen hfacc hres
    set sgnR : ℝ := (-1 : ℝ) ^ (m - 1)
    have hsgnEq : (sgn = 1 ∧ sgnR = 1) ∨ (sgn = -1 ∧ sgnR = -1) := by
      rcases hsgn with ⟨rfl, hodd⟩ | ⟨rfl, heven⟩
      · left; refine ⟨rfl, ?_⟩
        obtain ⟨t, ht⟩ : ∃ t, m - 1 = 2 * t := ⟨(m - 1) / 2, by omega⟩
        dsimp [sgnR]; rw [ht, pow_mul]; norm_num
      · right; refine ⟨rfl, ?_⟩
        obtain ⟨t, ht⟩ : ∃ t, m - 1 = 2 * t + 1 := ⟨(m - 1) / 2, by omega⟩
        dsimp [sgnR]; rw [ht, pow_succ, pow_mul]; norm_num
    set term := pCur.map fun c => let sc := ivDivPosNat c m; if sgn < 0 then ivNeg sc else sc
    have htermLen : term.length = 15 := by simp [term, hpLen]
    have htermIv : ∀ j < 15, InIv (sgnR / (m : ℝ) * fp j) (term.getD j ivZero) := fun j hj => by
      have hget : term.getD j ivZero = (let sc := ivDivPosNat (pCur.getD j ivZero) m; if sgn < 0 then ivNeg sc else sc) := by
        simp only [term, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem (by omega : j < pCur.length), Option.map_some, Option.getD_some]
      rw [hget]
      have hsc : InIv (fp j * (1 : ℕ) / (m : ℕ)) (ivDivPosNat (pCur.getD j ivZero) m) := by
        rw [ivDivPosNat_eq]; exact InIv_scalePos (num := 1) (den := m) (by omega) (hfp j hj)
      rcases hsgnEq with ⟨hs1, hsr1⟩ | ⟨hs1, hsr1⟩
      · rw [hs1, hsr1]; simp only [show ¬((1 : ℤ) < 0) by decide, ↓reduceIte]; convert hsc using 1; simp; ring
      · rw [hs1, hsr1]; simp only [show ((-1 : ℤ) < 0) by decide, ↓reduceIte]; convert InIv_neg hsc using 1; simp; ring
    set acc' := listIvAdd acc term
    have hacc'Len : acc'.length = 15 := by rw [listIvAdd_length (by omega), haccLen]
    have hfacc' : ∀ j < 15, InIv (facc j + sgnR / (m : ℝ) * fp j) (acc'.getD j ivZero) := fun j hj => by
      rw [listIvAdd_getD (by omega) (by omega)]
      exact InIv_add (hfacc j hj) (htermIv j hj)
    have hcdiv_em : ((em : ℝ) / (S : ℝ)) / (m : ℝ) ≤ (cdiv em m : ℝ) / (S : ℝ) := by
      have h1 := le_cdiv (a := em) (b := m) (by omega)
      rw [div_right_comm]
      exact div_le_div_of_nonneg_right h1 Sr_pos.le
    have hstep_err : ∀ u : ℝ, |u| ≤ 1 →
        |(sgnR / (m : ℝ) * (∑ j ∈ Finset.range 15, fA j * u ^ j) ^ m) -
          (∑ j ∈ Finset.range 15, (sgnR / (m : ℝ) * fp j) * u ^ j)| ≤ (cdiv em m : ℝ) / (S : ℝ) := by
      intro u hu
      have hmul : ∑ j ∈ Finset.range 15, (sgnR / (m : ℝ) * fp j) * u ^ j =
          sgnR / (m : ℝ) * ∑ j ∈ Finset.range 15, fp j * u ^ j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hmul, ← mul_sub, abs_mul, abs_div]
      have habsSgn : |sgnR| = 1 := by rcases hsgnEq with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]
      have hmPos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
      rw [habsSgn, abs_of_pos hmPos, one_div_mul_eq_div]
      exact (div_le_div_of_nonneg_right (hperr u hu) hmPos.le).trans hcdiv_em
    unfold polyPowLogLoop at hres
    dsimp only at hres
    cases n with
    | zero =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hres
      obtain ⟨rfl, rfl⟩ := hres
      refine ⟨hacc'Len, fun j => facc j + sgnR / (m : ℝ) * fp j, hfacc', fun u hu => ?_⟩
      rw [Nat.zero_add, Finset.sum_range_one]
      simp only [Nat.add_zero]
      have hsumSplit : ∑ j ∈ Finset.range 15, (facc j + sgnR / (m : ℝ) * fp j) * u ^ j =
          (∑ j ∈ Finset.range 15, facc j * u ^ j) + ∑ j ∈ Finset.range 15, (sgnR / (m : ℝ) * fp j) * u ^ j := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hsumSplit]
      have hsub : ((∑ j ∈ Finset.range 15, facc j * u ^ j) + (-1 : ℝ) ^ (m - 1) / (m : ℝ) * (∑ j ∈ Finset.range 15, fA j * u ^ j) ^ m) -
          ((∑ j ∈ Finset.range 15, facc j * u ^ j) + ∑ j ∈ Finset.range 15, (sgnR / (m : ℝ) * fp j) * u ^ j) =
          (sgnR / (m : ℝ) * (∑ j ∈ Finset.range 15, fA j * u ^ j) ^ m) -
          (∑ j ∈ Finset.range 15, (sgnR / (m : ℝ) * fp j) * u ^ j) := by dsimp [sgnR]; ring
      rw [hsub]
      have hdiff : ((Int.add totErr (cdiv em m) - totErr : ℤ) : ℝ) = (cdiv em m : ℝ) := by
        change (((totErr + cdiv em m) - totErr : ℤ) : ℝ) = _; push_cast; ring
      rw [hdiff]
      exact hstep_err u hu
    | succ n' =>
      cases hkm : kronPolyMul15Fast pCur A with
      | none => rw [hkm] at hres; simp at hres
      | some p =>
        rcases p with ⟨pNext, trErr⟩
        rw [hkm] at hres
        obtain ⟨hpNLen, htr0, hpNIv, hpNerr⟩ := kronPolyMul15Fast_spec hpLen hALen hfp hfA hkm
        set em' : ℤ := Int.add trErr (cshrS (Int.mul em rhoHi))
        have hcshr_ge : (em : ℝ) * ρ ≤ (cshrS (Int.mul em rhoHi) : ℝ) := by
          refine le_trans ?_ (le_cshrS (Int.mul em rhoHi))
          rw [le_div_iff₀ Sr_pos]
          have hemR : (0 : ℝ) ≤ (em : ℝ) := by exact_mod_cast hem0
          have hmul : (em : ℝ) * ((S : ℝ) * ρ) ≤ (em : ℝ) * (rhoHi : ℝ) := mul_le_mul_of_nonneg_left hρ hemR
          change (em : ℝ) * ρ * (S : ℝ) ≤ ((em * rhoHi : ℤ) : ℝ)
          push_cast; linarith
        have hem'0 : 0 ≤ em' := by
          have hemR : (0 : ℝ) ≤ (em : ℝ) := by exact_mod_cast hem0
          have htrR : (0 : ℝ) ≤ (trErr : ℝ) := by exact_mod_cast htr0
          have hR : (0 : ℝ) ≤ (em' : ℝ) := by
            change (0 : ℝ) ≤ ((trErr + cshrS (Int.mul em rhoHi) : ℤ) : ℝ)
            push_cast; nlinarith
          exact_mod_cast hR
        have hpNerr' : ∀ u : ℝ, |u| ≤ 1 →
            |(∑ j ∈ Finset.range 15, fA j * u ^ j) ^ (m + 1) -
              ∑ k ∈ Finset.range 15, (∑ i ∈ Finset.range (k + 1), fp i * fA (k - i)) * u ^ k| ≤ (em' : ℝ) / (S : ℝ) := by
          intro u hu
          set Au := ∑ j ∈ Finset.range 15, fA j * u ^ j
          set Pu := ∑ j ∈ Finset.range 15, fp j * u ^ j
          set Qu := ∑ k ∈ Finset.range 15, (∑ i ∈ Finset.range (k + 1), fp i * fA (k - i)) * u ^ k
          have hdecomp : Au ^ (m + 1) - Qu = (Au ^ m - Pu) * Au + (Pu * Au - Qu) := by rw [pow_succ]; ring
          rw [hdecomp]
          have h1 : |(Au ^ m - Pu) * Au| ≤ ((em : ℝ) / (S : ℝ)) * ρ := by
            rw [abs_mul]; exact mul_le_mul (hperr u hu) (hAu u hu) (abs_nonneg _) (div_nonneg (by exact_mod_cast hem0) Sr_pos.le)
          have h2 : |Pu * Au - Qu| ≤ (trErr : ℝ) / (S : ℝ) := hpNerr u hu
          have hem'R : (em' : ℝ) = (trErr : ℝ) + (cshrS (Int.mul em rhoHi) : ℝ) := by
            change ((trErr + cshrS (Int.mul em rhoHi) : ℤ) : ℝ) = _; push_cast; rfl
          rw [hem'R, add_div]
          have h3 : ((em : ℝ) / (S : ℝ)) * ρ ≤ (cshrS (Int.mul em rhoHi) : ℝ) / (S : ℝ) := by
            rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hcshr_ge Sr_pos.le
          exact (abs_add_le _ _).trans (by linarith)
        have hsgn' : Int.neg sgn = 1 ∧ (Nat.add m 1) % 2 = 1 ∨ Int.neg sgn = -1 ∧ (Nat.add m 1) % 2 = 0 := by
          rcases hsgn with ⟨rfl, hodd⟩ | ⟨rfl, heven⟩
          · right; exact ⟨rfl, by change (m + 1) % 2 = 0; omega⟩
          · left; exact ⟨rfl, by change (m + 1) % 2 = 1; omega⟩
        obtain ⟨hsLen, cs, hcs, hrec⟩ := ih (Nat.add m 1) (Int.neg sgn) pNext (fun k => ∑ i ∈ Finset.range (k + 1), fp i * fA (k - i))
          em' acc' (fun j => facc j + sgnR / (m : ℝ) * fp j) (Int.add totErr (cdiv em m)) sPoly totErrOut
          (by change 1 ≤ m + 1; omega) hsgn' hpNLen hpNIv hem'0 hpNerr' hacc'Len hfacc' hres
        refine ⟨hsLen, cs, hcs, fun u hu => ?_⟩
        have hr := hrec u hu
        have hsumSplit : ∑ j ∈ Finset.range 15, (facc j + sgnR / (m : ℝ) * fp j) * u ^ j =
            (∑ j ∈ Finset.range 15, facc j * u ^ j) + ∑ j ∈ Finset.range 15, (sgnR / (m : ℝ) * fp j) * u ^ j := by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => by ring
        rw [hsumSplit] at hr
        have hsplitR : ∑ r ∈ Finset.range (n' + 1 + 1), (-1 : ℝ) ^ (m + r - 1) / ((m + r : ℕ) : ℝ) * (∑ j ∈ Finset.range 15, fA j * u ^ j) ^ (m + r) =
            (∑ r ∈ Finset.range (n' + 1), (-1 : ℝ) ^ (Nat.add m 1 + r - 1) / ((Nat.add m 1 + r : ℕ) : ℝ) * (∑ j ∈ Finset.range 15, fA j * u ^ j) ^ (Nat.add m 1 + r)) +
              (-1 : ℝ) ^ (m - 1) / (m : ℝ) * (∑ j ∈ Finset.range 15, fA j * u ^ j) ^ m := by
          rw [Finset.sum_range_succ']
          simp only [Nat.add_zero]
          congr 1
          exact Finset.sum_congr rfl fun r _ => by simp only [show m + (r + 1) = Nat.add m 1 + r by change m + (r + 1) = m + 1 + r; omega]
        rw [hsplitR]
        have htri := abs_add_le
          ((sgnR / (m : ℝ) * (∑ j ∈ Finset.range 15, fA j * u ^ j) ^ m) - ∑ j ∈ Finset.range 15, (sgnR / (m : ℝ) * fp j) * u ^ j)
          (((∑ j ∈ Finset.range 15, facc j * u ^ j) + ∑ j ∈ Finset.range 15, (sgnR / (m : ℝ) * fp j) * u ^ j) +
            (∑ r ∈ Finset.range (n' + 1), (-1 : ℝ) ^ (Nat.add m 1 + r - 1) / ((Nat.add m 1 + r : ℕ) : ℝ) * (∑ j ∈ Finset.range 15, fA j * u ^ j) ^ (Nat.add m 1 + r)) -
            ∑ j ∈ Finset.range 15, cs j * u ^ j)
        have hEqGoal : (∑ j ∈ Finset.range 15, facc j * u ^ j) +
            ((∑ r ∈ Finset.range (n' + 1), (-1 : ℝ) ^ (Nat.add m 1 + r - 1) / ((Nat.add m 1 + r : ℕ) : ℝ) * (∑ j ∈ Finset.range 15, fA j * u ^ j) ^ (Nat.add m 1 + r)) +
              (-1 : ℝ) ^ (m - 1) / (m : ℝ) * (∑ j ∈ Finset.range 15, fA j * u ^ j) ^ m) -
            ∑ j ∈ Finset.range 15, cs j * u ^ j =
            ((sgnR / (m : ℝ) * (∑ j ∈ Finset.range 15, fA j * u ^ j) ^ m) - ∑ j ∈ Finset.range 15, (sgnR / (m : ℝ) * fp j) * u ^ j) +
            (((∑ j ∈ Finset.range 15, facc j * u ^ j) + ∑ j ∈ Finset.range 15, (sgnR / (m : ℝ) * fp j) * u ^ j) +
              (∑ r ∈ Finset.range (n' + 1), (-1 : ℝ) ^ (Nat.add m 1 + r - 1) / ((Nat.add m 1 + r : ℕ) : ℝ) * (∑ j ∈ Finset.range 15, fA j * u ^ j) ^ (Nat.add m 1 + r)) -
              ∑ j ∈ Finset.range 15, cs j * u ^ j) := by dsimp [sgnR]; ring
        rw [hEqGoal]
        have hdiffR : ((totErrOut - totErr : ℤ) : ℝ) / (S : ℝ) =
            (cdiv em m : ℝ) / (S : ℝ) + ((totErrOut - Int.add totErr (cdiv em m) : ℤ) : ℝ) / (S : ℝ) := by
          rw [← add_div]; congr 1
          change ((totErrOut - totErr : ℤ) : ℝ) = (cdiv em m : ℝ) + ((totErrOut - (totErr + cdiv em m) : ℤ) : ℝ)
          push_cast; ring
        rw [hdiffR]
        exact htri.trans (add_le_add (hstep_err u hu) hr)

theorem tryAbsorbPoly_sound {coeff : List ℤ} {w : ℝ} {wIv : Iv} {mP hP : ℤ} {deltaL : LocalPoly}
    (hw : InIv w wIv)
    (hLogOk : (polyShift coeff mP hP).foldl (fun a x => a + (ivAbsHi x).natAbs) 0 + 1 < S * 2 ^ 128)
    (hres : tryAbsorbPoly coeff wIv mP hP = some deltaL) :
    LocalPolyEncl (fun x => -(w * Real.log |evalHighToLow coeff x|))
      ((mP : ℝ) / S) ((hP : ℝ) / S) deltaL := by
  unfold tryAbsorbPoly at hres; dsimp only at hres
  set b := polyShift coeff mP hP
  cases hlen : Nat.ble 16 b.length <;> rw [hlen] at hres
  · simp only [Bool.false_eq_true, ↓reduceIte] at hres
    have hbLenLe : b.length ≤ 15 := by
      by_contra hgt; exact Bool.false_ne_true (hlen.symm.trans (Nat.ble_eq.mpr (by omega)))
    set b0 := b.headD ivZero
    set tailP := sumAbsHi b.tail
    set b0LoAbs : ℤ := if 0 < b0.1 then b0.1 else if b0.2 < 0 then Int.neg b0.2 else 0
    cases h1 : (!(0 < b0LoAbs) || !(tailP < b0LoAbs)) <;> rw [h1] at hres
    · simp only [Bool.false_eq_true, ↓reduceIte] at hres
      have hb0LoPos : 0 < b0LoAbs := by by_contra hc; simp [hc] at h1
      set rhoQuick := cdiv (Int.mul tailP SI) b0LoAbs.natAbs
      cases h2 : (!(rhoQuick < SI)) <;> rw [h2] at hres
      · simp only [Bool.false_eq_true, ↓reduceIte] at hres
        set tQuick := cdiv (Int.mul (powCeilS rhoQuick 13 SI) SI) (Nat.mul 13 (Int.sub SI rhoQuick).natAbs)
        cases h3 : (!(cshrS (Int.mul wIv.2 tQuick) ≤ polyAbsorbEps)) <;> rw [h3] at hres
        · simp only [Bool.false_eq_true, ↓reduceIte] at hres
          set posSign := decide (0 < b0.1)
          set b0Pos := if posSign then b0 else ivNeg b0
          set A := ivZero :: padIv 14 (divB0List posSign b0Pos b.tail)
          set rhoHi := sumAbsHi A
          cases h4 : (!(rhoHi < SI)) <;> rw [h4] at hres
          · simp only [Bool.false_eq_true, ↓reduceIte] at hres
            have hrhoHiLt : rhoHi < SI := by by_contra hc; simp [hc] at h4
            set d1m := (Int.sub SI rhoHi).natAbs
            set tLog4 := cdiv (Int.mul (powCeilS rhoHi 5 SI) SI) (Nat.mul 5 d1m)
            set ntPair : ℕ × ℤ :=
              if cshrS (Int.mul wIv.2 tLog4) ≤ polyAbsorbFastEps then (4, tLog4) else
              let tLog6 := cdiv (Int.mul (powCeilS rhoHi 7 SI) SI) (Nat.mul 7 d1m)
              if cshrS (Int.mul wIv.2 tLog6) ≤ polyAbsorbFastEps then (6, tLog6) else
              let tLog8 := cdiv (Int.mul (powCeilS rhoHi 9 SI) SI) (Nat.mul 9 d1m)
              if cshrS (Int.mul wIv.2 tLog8) ≤ polyAbsorbFastEps then (8, tLog8) else
              (12, cdiv (Int.mul (powCeilS rhoHi 13 SI) SI) (Nat.mul 13 d1m))
            cases hnt : ntPair with
            | mk nLog tLog =>
            rw [hnt] at hres; dsimp only at hres
            have hnLog_spec : 0 < nLog ∧ tLog = cdiv (Int.mul (powCeilS rhoHi (nLog + 1) SI) SI) (Nat.mul (nLog + 1) d1m) := by
              dsimp only [ntPair] at hnt
              split_ifs at hnt <;> cases hnt <;> exact ⟨by decide, rfl⟩
            cases h5 : (!(cshrS (Int.mul wIv.2 tLog) ≤ polyAbsorbEps)) <;> rw [h5] at hres
            · simp only [Bool.false_eq_true, ↓reduceIte] at hres
              cases hloop : polyPowLogLoop A rhoHi nLog 1 1 A 0 localPolyZero 0 with
              | none => rw [hloop] at hres; simp at hres
              | some pair =>
                rcases pair with ⟨sPoly, totErr⟩
                rw [hloop] at hres; dsimp only at hres
                set finalErr := Int.add totErr tLog
                cases h6 : (!(cshrS (Int.mul wIv.2 finalErr) ≤ polyAbsorbEps)) <;> rw [h6] at hres
                · simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hres
                  have hALen : A.length = 15 := by simp [A, (padIv_spec 14 _).1]
                  have hb0Pos1 : 0 < b0Pos.1 := by
                    dsimp [b0Pos, posSign]
                    by_cases hpos : 0 < b0.1
                    · simp [hpos]
                    · have hneg : b0.2 < 0 := by by_contra hc; dsimp [b0LoAbs] at hb0LoPos; simp [hpos, hc] at hb0LoPos
                      simp [hpos, ivNeg]; change 0 < -b0.2; omega
                  have hS128 : S ≤ 2 ^ 128 := by decide
                  have hbLenPos : 0 < b.length := by
                    cases coeff with
                    | nil => simp [b, polyShift]
                    | cons c0 rest =>
                      have hgo : ∀ (cs : List ℤ) (l : List Iv), 0 < l.length →
                          0 < (cs.foldl (fun a ci => polyShiftStep mP hP ci a) l).length := by
                        intro cs; induction cs with
                        | nil => intro l hl; exact hl
                        | cons ci cs ih => intro l _; apply ih; unfold polyShiftStep; dsimp only; split <;> simp
                      exact hgo rest [(c0 * SI, c0 * SI)] (by simp)
                  have hfoldB0 : (ivAbsHi b0).natAbs ≤ b.foldl (fun a x => a + (ivAbsHi x).natAbs) 0 := by
                    cases hb : b with
                    | nil => rw [hb] at hbLenPos; simp at hbLenPos
                    | cons x0 xs =>
                      have hmono : ∀ (l : List Iv) (acc : ℕ), acc ≤ l.foldl (fun a x => a + (ivAbsHi x).natAbs) acc := by
                        intro l; induction l with
                        | nil => intro acc; exact le_rfl
                        | cons y ys ih => intro acc; simp only [List.foldl_cons]; exact le_trans (Nat.le_add_right _ _) (ih _)
                      simpa [b0, hb] using hmono xs (ivAbsHi x0).natAbs
                  have hb0_get : b.getD 0 ivZero = b0 := by
                    cases hb : b with
                    | nil => rw [hb] at hbLenPos; simp at hbLenPos
                    | cons _ _ => simp [b0, hb]
                  have hb12 : b0.1 ≤ b0.2 := by
                    obtain ⟨fb, hfb, _⟩ := polyShift_sound (coeff := coeff) (mP := mP) (hP := hP) (u := 0)
                    change ∀ r < b.length, InIv (fb r) (b.getD r ivZero) at hfb
                    have h0 := hfb 0 hbLenPos
                    rw [hb0_get] at h0
                    exact_mod_cast h0.1.trans h0.2
                  have hb0Pos_iv_bnd : b0Pos.1.natAbs ≤ (ivAbsHi b0).natAbs ∧ b0Pos.2.natAbs ≤ (ivAbsHi b0).natAbs := by
                    dsimp [b0Pos, posSign]
                    by_cases hpos : 0 < b0.1
                    · simp only [hpos, decide_true, ↓reduceIte]
                      change b0.1.natAbs ≤ (max (-b0.1) b0.2).natAbs ∧ b0.2.natAbs ≤ (max (-b0.1) b0.2).natAbs
                      simp only [max_def]; split_ifs <;> omega
                    · simp only [hpos, decide_false]
                      have hneg : b0.2 < 0 := by by_contra hc; dsimp [b0LoAbs] at hb0LoPos; simp [hpos, hc] at hb0LoPos
                      change (-b0.2).natAbs ≤ (max (-b0.1) b0.2).natAbs ∧ (-b0.1).natAbs ≤ (max (-b0.1) b0.2).natAbs
                      simp only [max_def]; split_ifs <;> omega
                  have hb0Pos2_pos : 0 < b0Pos.2 := by
                    dsimp [b0Pos] at hb0Pos1 ⊢
                    split_ifs at hb0Pos1 ⊢
                    · omega
                    · change 0 < -b0.1; change 0 < -b0.2 at hb0Pos1; omega
                  have hlg1 := InIv_logRat (show 0 < b0Pos.1.natAbs by omega) S_pos (by omega)
                    (by nlinarith [hS128, show 1 ≤ b0Pos.1.natAbs by omega])
                  have hlg2 := InIv_logRat (show 0 < b0Pos.2.natAbs by omega) S_pos (by omega)
                    (by nlinarith [hS128, show 1 ≤ b0Pos.2.natAbs by omega])
                  have hsLen0 : sPoly.length = 15 := by
                    obtain ⟨fb, hfb, _⟩ := polyShift_sound (coeff := coeff) (mP := mP) (hP := hP) (u := 0)
                    change ∀ r < b.length, InIv (fb r) (b.getD r ivZero) at hfb
                    have hb0_iv : InIv (fb 0) b0 := by rw [← hb0_get]; exact hfb 0 hbLenPos
                    set sgnR : ℝ := if posSign then 1 else -1
                    have hb0Pos_iv : InIv (sgnR * fb 0) b0Pos := by dsimp [sgnR, b0Pos]; split_ifs <;> [simpa using hb0_iv; simpa using InIv_neg hb0_iv]
                    have hb0_pos_r : 0 < sgnR * fb 0 := pos_of_mul_pos_right (lt_of_lt_of_le (by exact_mod_cast hb0Pos1) hb0Pos_iv.1) Sr_pos.le
                    have hdivB0 : ∀ (x : ℝ) (xiv : Iv), InIv x xiv → InIv (x / fb 0) (ivDivPos (if posSign then xiv else ivNeg xiv) b0Pos) := fun x xiv hx => by
                      have heq : x / fb 0 = (sgnR * x) / (sgnR * fb 0) := by dsimp [sgnR]; split_ifs <;> field_simp [hb0_pos_r.ne']
                      rw [heq]; refine InIv_divPos hb0Pos1 ?_ hb0Pos_iv; dsimp [sgnR]; split_ifs <;> [simpa using hx; simpa using InIv_neg hx]
                    have hdivL := divB0List_spec posSign b0Pos (fb 0) hdivB0 b.tail (fun i => fb (i + 1)) (fun i hi => by
                      cases hb : b with
                      | nil => rw [hb] at hbLenPos; simp at hbLenPos
                      | cons _ bt =>
                        rw [hb] at hi hfb
                        simpa using hfb (i + 1) (Nat.succ_lt_succ hi))
                    let fA : ℕ → ℝ := fun j => if j = 0 then 0 else if j < b.length then fb j / fb 0 else 0
                    have hfA : ∀ j < 15, InIv (fA j) (A.getD j ivZero) := fun j hj => by
                      cases j with
                      | zero => simp [A, fA, InIv_zero]
                      | succ j' =>
                        simp only [A, List.getD_cons_succ, (padIv_spec 14 _).2 j' (by omega), hdivL.1]
                        dsimp [fA]
                        have hlt_eq : (j' < b.tail.length) ↔ (j' + 1 < b.length) := by cases hb : b with | nil => rw [hb] at hbLenPos; simp at hbLenPos | cons _ _ => simp
                        by_cases hlt : j' < b.tail.length
                        · rw [ite_eq_left hlt, ite_eq_left (hlt_eq.mp hlt)]; exact hdivL.2 j' hlt
                        · rw [ite_eq_right hlt, ite_eq_right (fun h => hlt (hlt_eq.mpr h))]; exact InIv_zero
                    set ρ : ℝ := ∑ j ∈ Finset.range 15, |fA j|
                    have hρ_le : (S : ℝ) * ρ ≤ (rhoHi : ℝ) := by simpa [rhoHi, hALen] using sumAbsHi_bound A fA (fun j hj => hfA j (by omega))
                    have hAu : ∀ u : ℝ, |u| ≤ 1 → |∑ j ∈ Finset.range 15, fA j * u ^ j| ≤ ρ := fun u hu =>
                      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => by
                        rw [abs_mul, abs_pow]; exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg u) hu))
                    exact (polyPowLogLoop_spec hALen hfA (Finset.sum_nonneg fun _ _ => abs_nonneg _) hρ_le hAu nLog 1 1 A fA 0 localPolyZero (fun _ => 0) 0 sPoly totErr
                      le_rfl (Or.inl ⟨rfl, rfl⟩) hALen hfA le_rfl (fun _ _ => by simp) rfl (fun j _ => by simp [localPolyZero, List.getD_eq_getElem?_getD, InIv_zero]) hloop).1
                  rw [← hres]
                  have hadd0Len : (addConstErr0 (ivLogRat b0Pos.1.natAbs S).1 (ivLogRat b0Pos.2.natAbs S).2 finalErr sPoly).length = 15 := by
                    cases hs : sPoly with
                    | nil => rw [hs] at hsLen0; simp at hsLen0
                    | cons _ _ => simp only [addConstErr0, List.length_cons]; rw [hs, List.length_cons] at hsLen0; exact hsLen0
                  refine ⟨by rw [List.length_map, hadd0Len]; rfl, fun u hu => ?_⟩
                  obtain ⟨fb, hfb, hQeq⟩ := polyShift_sound (coeff := coeff) (mP := mP) (hP := hP) (u := u)
                  change ∀ r < b.length, InIv (fb r) (b.getD r ivZero) at hfb
                  have hb0_iv : InIv (fb 0) b0 := by rw [← hb0_get]; exact hfb 0 hbLenPos
                  set sgnR : ℝ := if posSign then 1 else -1
                  have hb0Pos_iv : InIv (sgnR * fb 0) b0Pos := by dsimp [sgnR, b0Pos]; split_ifs <;> [simpa using hb0_iv; simpa using InIv_neg hb0_iv]
                  have hb0_pos_r : 0 < sgnR * fb 0 := pos_of_mul_pos_right (lt_of_lt_of_le (by exact_mod_cast hb0Pos1) hb0Pos_iv.1) Sr_pos.le
                  have hfb0_ne : fb 0 ≠ 0 := by intro h0; rw [h0, mul_zero] at hb0_pos_r; exact lt_irrefl 0 hb0_pos_r
                  have habs_b0 : |fb 0| = sgnR * fb 0 := by
                    have h1 : |sgnR * fb 0| = |fb 0| := by dsimp [sgnR]; split_ifs <;> simp
                    rw [← h1, abs_of_pos hb0_pos_r]
                  have hdivB0 : ∀ (x : ℝ) (xiv : Iv), InIv x xiv → InIv (x / fb 0) (ivDivPos (if posSign then xiv else ivNeg xiv) b0Pos) := fun x xiv hx => by
                    have heq : x / fb 0 = (sgnR * x) / (sgnR * fb 0) := by dsimp [sgnR]; split_ifs <;> field_simp [hb0_pos_r.ne']
                    rw [heq]; refine InIv_divPos hb0Pos1 ?_ hb0Pos_iv; dsimp [sgnR]; split_ifs <;> [simpa using hx; simpa using InIv_neg hx]
                  have hdivL := divB0List_spec posSign b0Pos (fb 0) hdivB0 b.tail (fun i => fb (i + 1)) (fun i hi => by
                    cases hb : b with
                    | nil => rw [hb] at hbLenPos; simp at hbLenPos
                    | cons _ bt =>
                      rw [hb] at hi hfb
                      simpa using hfb (i + 1) (Nat.succ_lt_succ hi))
                  let fA : ℕ → ℝ := fun j => if j = 0 then 0 else if j < b.length then fb j / fb 0 else 0
                  have hfA : ∀ j < 15, InIv (fA j) (A.getD j ivZero) := fun j hj => by
                    cases j with
                    | zero => simp [A, fA, InIv_zero]
                    | succ j' =>
                      simp only [A, List.getD_cons_succ, (padIv_spec 14 _).2 j' (by omega), hdivL.1]
                      dsimp [fA]
                      have hlt_eq : (j' < b.tail.length) ↔ (j' + 1 < b.length) := by cases hb : b with | nil => rw [hb] at hbLenPos; simp at hbLenPos | cons _ _ => simp
                      by_cases hlt : j' < b.tail.length
                      · rw [ite_eq_left hlt, ite_eq_left (hlt_eq.mp hlt)]; exact hdivL.2 j' hlt
                      · rw [ite_eq_right hlt, ite_eq_right (fun h => hlt (hlt_eq.mpr h))]; exact InIv_zero
                  set ρ : ℝ := ∑ j ∈ Finset.range 15, |fA j|
                  have hρ0 : 0 ≤ ρ := Finset.sum_nonneg fun _ _ => abs_nonneg _
                  have hρ_le : (S : ℝ) * ρ ≤ (rhoHi : ℝ) := by simpa [rhoHi, hALen] using sumAbsHi_bound A fA (fun j hj => hfA j (by omega))
                  have hρ1 : ρ < 1 := by
                    have hlt : (rhoHi : ℝ) < (S : ℝ) := by exact_mod_cast (show rhoHi < SI from hrhoHiLt)
                    nlinarith [Sr_pos]
                  have hAu : ∀ v : ℝ, |v| ≤ 1 → |∑ j ∈ Finset.range 15, fA j * v ^ j| ≤ ρ := fun v hv =>
                    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => by
                      rw [abs_mul, abs_pow]; exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg v) hv))
                  obtain ⟨_, cs, hcs, herrLoop⟩ := polyPowLogLoop_spec hALen hfA hρ0 hρ_le hAu nLog 1 1 A fA 0 localPolyZero (fun _ => 0) 0 sPoly totErr
                    le_rfl (Or.inl ⟨rfl, rfl⟩) hALen hfA le_rfl (fun _ _ => by simp) rfl (fun j _ => by simp [localPolyZero, List.getD_eq_getElem?_getD, InIv_zero]) hloop
                  set Au := ∑ j ∈ Finset.range 15, fA j * u ^ j
                  have hQ_fac : evalHighToLow coeff ((mP : ℝ) / S + (hP : ℝ) / S * u) = fb 0 * (1 + Au) := by
                    rw [hQeq]
                    have hsp : ∑ j ∈ Finset.range 15, fA j * u ^ j = (∑ r ∈ Finset.range b.length, fb r * u ^ r) / fb 0 - 1 := by
                      have hsub : Finset.range b.length ⊆ Finset.range 15 := Finset.range_mono hbLenLe
                      rw [← Finset.sum_subset hsub]
                      · cases hb : b with
                        | nil => rw [hb] at hbLenPos; simp at hbLenPos
                        | cons _ bt =>
                          rw [List.length_cons, Finset.sum_range_succ', Finset.sum_range_succ']
                          have hrest : ∑ r ∈ Finset.range bt.length, fA (r + 1) * u ^ (r + 1) =
                              (∑ r ∈ Finset.range bt.length, fb (r + 1) * u ^ (r + 1)) / fb 0 := by
                            rw [Finset.sum_div]; refine Finset.sum_congr rfl fun r hr => ?_
                            have hlt := Finset.mem_range.mp hr
                            dsimp [fA]; rw [ite_eq_left (by rw [hb, List.length_cons]; omega)]; ring
                          rw [hrest]; simp only [fA, ↓reduceIte, pow_zero, mul_one]; field_simp [hfb0_ne]; ring
                      · intro j hj hnot
                        have hge : ¬(j < b.length) := fun h => hnot (Finset.mem_range.mpr h)
                        dsimp [fA]; by_cases hj0 : j = 0
                        · rw [ite_eq_left hj0, zero_mul]
                        · rw [ite_eq_right hj0, ite_eq_right hge, zero_mul]
                    dsimp [Au]; rw [hsp]; field_simp [hfb0_ne]; ring
                  have h1Au_pos : 0 < 1 + Au := by linarith [(abs_le.mp (hAu u hu)).1]
                  have hlogQ : Real.log |evalHighToLow coeff ((mP : ℝ) / S + (hP : ℝ) / S * u)| =
                      Real.log |fb 0| + Real.log (1 + Au) := by
                    rw [hQ_fac, abs_mul, Real.log_mul (abs_pos.mpr hfb0_ne).ne' (abs_pos.mpr h1Au_pos.ne').ne', abs_of_pos h1Au_pos]
                  have hTay := log_one_add_taylor_bound hρ0 hρ1 (hAu u hu) nLog
                  have hLoopU := herrLoop u hu
                  simp only [zero_mul, Finset.sum_const_zero, zero_add, sub_zero, Nat.add_sub_cancel_left] at hLoopU
                  have hsumTay : ∑ r ∈ Finset.range nLog, (-1 : ℝ) ^ r / ((1 + r : ℕ) : ℝ) * Au ^ (1 + r) =
                      ∑ k ∈ Finset.range nLog, (-1 : ℝ) ^ k * Au ^ (k + 1) / ((k + 1 : ℕ) : ℝ) :=
                    Finset.sum_congr rfl fun k _ => by rw [Nat.add_comm 1 k]; ring
                  rw [hsumTay] at hLoopU
                  have htLog_ge : (S : ℝ) * (ρ ^ (nLog + 1) / (((nLog + 1 : ℕ) : ℝ) * (1 - ρ))) ≤ (tLog : ℝ) := by
                    rw [hnLog_spec.2]
                    have hrpw := powCeilS_spec hρ0 hρ_le (nLog + 1) 1 SI zero_le_one (by simp [SI_cast])
                    simp only [one_mul] at hrpw
                    have h1m_pos : 0 < d1m := by dsimp [d1m]; change 0 < (SI - rhoHi).natAbs; omega
                    have h1m_cast : (d1m : ℝ) = (S : ℝ) - (rhoHi : ℝ) := by
                      dsimp [d1m]
                      have hZ : ((SI - rhoHi).natAbs : ℤ) = SI - rhoHi := by omega
                      have hR := congrArg (Int.cast (R := ℝ)) hZ; rwa [Int.cast_natCast, Int.cast_sub, SI_cast] at hR
                    have h1m_rpos : 0 < (S : ℝ) - (rhoHi : ℝ) := by rw [← h1m_cast]; exact_mod_cast h1m_pos
                    refine le_trans ?_ (le_cdiv (show 0 < Nat.mul (nLog + 1) d1m by change 0 < (nLog + 1) * d1m; positivity))
                    change (S : ℝ) * (ρ ^ (nLog + 1) / (((nLog + 1 : ℕ) : ℝ) * (1 - ρ))) ≤
                      ((powCeilS rhoHi (nLog + 1) SI * SI : ℤ) : ℝ) / (((nLog + 1) * d1m : ℕ) : ℝ)
                    push_cast; rw [h1m_cast, SI_cast]
                    have h1m_le : (S : ℝ) - (rhoHi : ℝ) ≤ (S : ℝ) * (1 - ρ) := by linarith
                    have hnPosR : (0 : ℝ) < ((nLog : ℝ) + 1) := by positivity
                    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
                    have hstep1 : (S : ℝ) * ρ ^ (nLog + 1) * (((nLog : ℝ) + 1) * ((S : ℝ) - (rhoHi : ℝ))) ≤
                        (S : ℝ) * ρ ^ (nLog + 1) * (((nLog : ℝ) + 1) * ((S : ℝ) * (1 - ρ))) :=
                      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1m_le hnPosR.le) (by positivity)
                    have hstep2 : (S : ℝ) * ρ ^ (nLog + 1) * (((nLog : ℝ) + 1) * ((S : ℝ) * (1 - ρ))) ≤
                        (powCeilS rhoHi (nLog + 1) SI : ℝ) * (S : ℝ) * (((nLog : ℝ) + 1) * (1 - ρ)) := by
                      have hfac : 0 ≤ (S : ℝ) * (((nLog : ℝ) + 1) * (1 - ρ)) := by
                        have h1r : 0 < 1 - ρ := by linarith
                        positivity
                      have : (S : ℝ) * ρ ^ (nLog + 1) * (((nLog : ℝ) + 1) * ((S : ℝ) * (1 - ρ))) =
                          ((S : ℝ) * ρ ^ (nLog + 1)) * ((S : ℝ) * (((nLog : ℝ) + 1) * (1 - ρ))) := by ring
                      rw [this]; nlinarith [hrpw, hfac]
                    linarith
                  set errU : ℝ := Real.log (1 + Au) - ∑ j ∈ Finset.range 15, cs j * u ^ j
                  have herrU : |errU| ≤ (finalErr : ℝ) / (S : ℝ) := by
                    have hdecomp : errU = (Real.log (1 + Au) - ∑ k ∈ Finset.range nLog, (-1 : ℝ) ^ k * Au ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) +
                        ((∑ k ∈ Finset.range nLog, (-1 : ℝ) ^ k * Au ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) - ∑ j ∈ Finset.range 15, cs j * u ^ j) := by dsimp [errU]; ring
                    rw [hdecomp]
                    have hfeR : (finalErr : ℝ) = (totErr : ℝ) + (tLog : ℝ) := by change ((totErr + tLog : ℤ) : ℝ) = _; push_cast; rfl
                    rw [hfeR, add_div]
                    have htLog' : ρ ^ (nLog + 1) / (((nLog + 1 : ℕ) : ℝ) * (1 - ρ)) ≤ (tLog : ℝ) / (S : ℝ) := by
                      rw [le_div_iff₀ Sr_pos, mul_comm]; exact htLog_ge
                    exact (abs_add_le _ _).trans (by linarith [hTay, hLoopU, htLog'])
                  have hlg0 : InIv (Real.log |fb 0|) ((ivLogRat b0Pos.1.natAbs S).1, (ivLogRat b0Pos.2.natAbs S).2) := by
                    have hnat1 : (b0Pos.1.natAbs : ℝ) = (b0Pos.1 : ℝ) := by
                      have hZ : (b0Pos.1.natAbs : ℤ) = b0Pos.1 := by omega
                      have hR := congrArg (Int.cast (R := ℝ)) hZ; rwa [Int.cast_natCast] at hR
                    have hnat2 : (b0Pos.2.natAbs : ℝ) = (b0Pos.2 : ℝ) := by
                      have hZ : (b0Pos.2.natAbs : ℤ) = b0Pos.2 := by omega
                      have hR := congrArg (Int.cast (R := ℝ)) hZ; rwa [Int.cast_natCast] at hR
                    have hle1 : (b0Pos.1.natAbs : ℝ) / S ≤ |fb 0| := by
                      rw [div_le_iff₀ Sr_pos, hnat1, habs_b0, mul_comm]; exact hb0Pos_iv.1
                    have hle2 : |fb 0| ≤ (b0Pos.2.natAbs : ℝ) / S := by
                      rw [le_div_iff₀ Sr_pos, hnat2, habs_b0, mul_comm]; exact hb0Pos_iv.2
                    have hpos1 : (0 : ℝ) < (b0Pos.1.natAbs : ℝ) / S := div_pos (by exact_mod_cast (show 0 < b0Pos.1.natAbs by omega)) Sr_pos
                    have hpos2 : (0 : ℝ) < |fb 0| := abs_pos.mpr hfb0_ne
                    exact ⟨hlg1.1.trans (mul_le_mul_of_nonneg_left (Real.log_le_log hpos1 hle1) Sr_pos.le),
                      (mul_le_mul_of_nonneg_left (Real.log_le_log hpos2 hle2) Sr_pos.le).trans hlg2.2⟩
                  let dFull : ℕ → ℝ := fun j => if j = 0 then cs 0 + Real.log |fb 0| + errU else cs j
                  have hdFull_iv : ∀ j < 15, InIv (dFull j) ((addConstErr0 (ivLogRat b0Pos.1.natAbs S).1 (ivLogRat b0Pos.2.natAbs S).2 finalErr sPoly).getD j ivZero) := by
                    intro j hj
                    cases hs : sPoly with
                    | nil => rw [hs] at hsLen0; simp at hsLen0
                    | cons c0 rest =>
                      cases j with
                      | zero =>
                        simp only [addConstErr0, List.getD_cons_zero, dFull, ↓reduceIte]
                        have hc0 := hcs 0 (by omega); rw [hs] at hc0; simp only [List.getD_cons_zero] at hc0
                        have herrS : -(finalErr : ℝ) ≤ (S : ℝ) * errU ∧ (S : ℝ) * errU ≤ (finalErr : ℝ) := by
                          have h1 := abs_le.mp herrU
                          constructor <;> [nlinarith [mul_le_mul_of_nonneg_left h1.1 Sr_pos.le, mul_div_cancel₀ (finalErr : ℝ) Sr_pos.ne'];
                                           nlinarith [mul_le_mul_of_nonneg_left h1.2 Sr_pos.le, mul_div_cancel₀ (finalErr : ℝ) Sr_pos.ne']]
                        constructor
                        · change (((c0.1 + (ivLogRat b0Pos.1.natAbs S).1) - finalErr : ℤ) : ℝ) ≤ _
                          push_cast; linarith [hc0.1, hlg0.1, herrS.1]
                        · change _ ≤ (((c0.2 + (ivLogRat b0Pos.2.natAbs S).2) + finalErr : ℤ) : ℝ)
                          push_cast; linarith [hc0.2, hlg0.2, herrS.2]
                      | succ j' =>
                        simp only [addConstErr0, List.getD_cons_succ, dFull, Nat.succ_ne_zero, ↓reduceIte]
                        have hcj := hcs (j' + 1) hj; rw [hs] at hcj; simpa using hcj
                  refine ⟨fun j => (-w) * dFull j, fun j hj => ?_, ?_⟩
                  · have hj15 : j < 15 := by change j ≤ 14 at hj; omega
                    have hget : ((addConstErr0 (ivLogRat b0Pos.1.natAbs S).1 (ivLogRat b0Pos.2.natAbs S).2 finalErr sPoly).map fun c => ivMul (ivNeg wIv) c).getD j ivZero =
                        ivMul (ivNeg wIv) ((addConstErr0 (ivLogRat b0Pos.1.natAbs S).1 (ivLogRat b0Pos.2.natAbs S).2 finalErr sPoly).getD j ivZero) := by
                      simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
                        List.getElem?_eq_getElem (by rw [hadd0Len]; exact hj15), Option.map_some, Option.getD_some]
                    rw [hget]
                    exact InIv_mul (InIv_neg hw) (hdFull_iv j hj15)
                  · dsimp only
                    rw [hlogQ]
                    have hsumD : ∑ j ∈ Finset.range 15, dFull j * u ^ j = Real.log |fb 0| + Real.log (1 + Au) := by
                      rw [Finset.sum_range_succ']
                      have htail : ∑ j ∈ Finset.range 14, dFull (j + 1) * u ^ (j + 1) = ∑ j ∈ Finset.range 14, cs (j + 1) * u ^ (j + 1) :=
                        Finset.sum_congr rfl fun j _ => by simp [dFull]
                      rw [htail]; simp only [dFull, ↓reduceIte, pow_zero, mul_one]
                      have hcs15 : ∑ j ∈ Finset.range 15, cs j * u ^ j =
                          (∑ j ∈ Finset.range 14, cs (j + 1) * u ^ (j + 1)) + cs 0 := by
                        rw [Finset.sum_range_succ']; simp
                      dsimp [errU]; rw [hcs15]; ring
                    have hmulW : ∑ j ∈ Finset.range (P_ORD + 1), (-w) * dFull j * u ^ j = (-w) * ∑ j ∈ Finset.range 15, dFull j * u ^ j := by
                      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
                    rw [hmulW, hsumD]; ring
                · simp at hres
            · simp at hres
          · simp at hres
        · simp at hres
      · simp at hres
    · simp at hres
  · simp at hres

theorem absorbPolysLoop_sound {mP hP : ℤ} :
    ∀ (polys : List (List ℤ × Iv)) (ws : List ℝ) (fL : ℝ → ℝ) (L : LocalPoly)
      (remRev : List (List ℤ × Iv)) (remWsRev : List ℝ),
      polys.length = ws.length → remRev.length = remWsRev.length →
      (∀ i < polys.length, 0 ≤ ws.getD i 0 ∧ InIv (ws.getD i 0) (polys.getD i ([], ivZero)).2) →
      (∀ i < polys.length, (polyShift (polys.getD i ([], ivZero)).1 mP hP).foldl (fun a x => a + (ivAbsHi x).natAbs) 0 + 1 < S * 2 ^ 128) →
      (∀ i < remRev.length, 0 ≤ remWsRev.getD i 0 ∧ InIv (remWsRev.getD i 0) (remRev.getD i ([], ivZero)).2) →
      LocalPolyEncl fL ((mP : ℝ) / S) ((hP : ℝ) / S) L →
      let res := absorbPolysLoop mP hP polys L remRev
      ∃ (fL' : ℝ → ℝ) (remWs : List ℝ),
        res.2.length = remWs.length ∧
        (∀ i < res.2.length, 0 ≤ remWs.getD i 0 ∧ InIv (remWs.getD i 0) (res.2.getD i ([], ivZero)).2) ∧
        (∀ p ∈ res.2, p ∈ remRev.reverse ++ polys) ∧
        LocalPolyEncl fL' ((mP : ℝ) / S) ((hP : ℝ) / S) res.1 ∧
        ∀ x : ℝ, fL' x - (∑ i ∈ Finset.range res.2.length, remWs.getD i 0 * Real.log |evalHighToLow (res.2.getD i ([], ivZero)).1 x|) =
          fL x - (∑ i ∈ Finset.range remRev.length, remWsRev.getD i 0 * Real.log |evalHighToLow (remRev.getD i ([], ivZero)).1 x|) -
            (∑ i ∈ Finset.range polys.length, ws.getD i 0 * Real.log |evalHighToLow (polys.getD i ([], ivZero)).1 x|) := by
  intro polys
  induction polys with
  | nil =>
    intro ws fL L remRev remWsRev hlen hremLen _ _ hremWs hL
    cases ws with
    | cons _ _ => simp at hlen
    | nil =>
      refine ⟨fL, remWsRev.reverse, by simp [absorbPolysLoop, hremLen], fun i hi => ?_, fun p hp => by simpa [absorbPolysLoop] using hp, hL, fun x => ?_⟩
      · have hi' : i < remRev.length := by simpa [absorbPolysLoop] using hi
        have h1 : remWsRev.reverse.getD i 0 = remWsRev.getD (remRev.length - 1 - i) 0 := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_reverse (by rw [← hremLen]; exact hi'), hremLen]
        have h2 : remRev.reverse.getD i ([], ivZero) = remRev.getD (remRev.length - 1 - i) ([], ivZero) := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_reverse hi']
        dsimp only [absorbPolysLoop]; rw [h1, h2]
        exact hremWs (remRev.length - 1 - i) (by omega)
      · simp only [absorbPolysLoop, List.length_reverse, List.length_nil, Finset.range_zero, Finset.sum_empty, sub_zero]
        congr 1
        refine Finset.sum_bij (fun i _ => remRev.length - 1 - i) ?_ ?_ ?_ ?_
        · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
        · intro i1 h1 i2 h2 heq; rw [Finset.mem_range] at h1 h2; omega
        · intro j hj; rw [Finset.mem_range] at hj; exact ⟨remRev.length - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
        · intro i hi
          have hi' := Finset.mem_range.mp hi
          have h1 : remWsRev.reverse.getD i 0 = remWsRev.getD (remRev.length - 1 - i) 0 := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_reverse (by rw [← hremLen]; exact hi'), hremLen]
          have h2 : remRev.reverse.getD i ([], ivZero) = remRev.getD (remRev.length - 1 - i) ([], ivZero) := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_reverse hi']
          rw [h1, h2]
  | cons p ps ih =>
    intro ws fL L remRev remWsRev hlen hremLen hws hlog hremWs hL
    cases ws with
    | nil => simp at hlen
    | cons w0 wrest =>
      unfold absorbPolysLoop; dsimp only
      have hw0 := hws 0 (Nat.succ_pos _); simp only [List.getD_cons_zero] at hw0
      have hlog0 := hlog 0 (Nat.succ_pos _); simp only [List.getD_cons_zero] at hlog0
      cases htry : tryAbsorbPoly p.1 p.2 mP hP with
      | some deltaL =>
        have hdel := tryAbsorbPoly_sound hw0.2 hlog0 htry
        obtain ⟨fL', remWs, hRLen, hRWs, hRMem, hRL, hREq⟩ :=
          ih wrest (fun x => fL x + -(w0 * Real.log |evalHighToLow p.1 x|)) (listIvAdd L deltaL) remRev remWsRev
            (Nat.succ.inj hlen) hremLen
            (fun i hi => by simpa using hws (i + 1) (Nat.succ_lt_succ hi))
            (fun i hi => by simpa using hlog (i + 1) (Nat.succ_lt_succ hi))
            hremWs (LocalPolyEncl_add hL hdel)
        refine ⟨fL', remWs, hRLen, hRWs, fun q hq => ?_, hRL, fun x => ?_⟩
        · have hm := hRMem q hq; simp only [List.mem_append] at hm
          simp only [List.mem_append, List.mem_cons]
          rcases hm with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (Or.inr h2)
        · rw [hREq x]; simp only [List.length_cons, Finset.sum_range_succ', List.getD_cons_zero, List.getD_cons_succ]; ring
      | none =>
        obtain ⟨fL', remWs, hRLen, hRWs, hRMem, hRL, hREq⟩ :=
          ih wrest fL L (p :: remRev) (w0 :: remWsRev)
            (Nat.succ.inj hlen) (by simp [hremLen])
            (fun i hi => by simpa using hws (i + 1) (Nat.succ_lt_succ hi))
            (fun i hi => by simpa using hlog (i + 1) (Nat.succ_lt_succ hi))
            (fun i hi => by cases i with | zero => simpa using hw0 | succ i' => simpa using hremWs i' (Nat.lt_of_succ_lt_succ hi))
            hL
        refine ⟨fL', remWs, hRLen, hRWs, fun q hq => ?_, hRL, fun x => ?_⟩
        · have hm := hRMem q hq; simp only [List.reverse_cons, List.mem_append, List.mem_singleton] at hm
          simp only [List.mem_append, List.mem_cons]
          rcases hm with (h1 | rfl) | h2
          · exact Or.inl h1
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr h2)
        · rw [hREq x]; simp only [List.length_cons, Finset.sum_range_succ', List.getD_cons_zero, List.getD_cons_succ]; ring

theorem absorbPolysMasked_sound {mP hP : ℤ} :
    ∀ (polys : List (List ℤ × Iv)) (mask : ℕ) (ws : List ℝ) (fL : ℝ → ℝ) (L : LocalPoly)
      (remRev : List (List ℤ × Iv)) (remWsRev : List ℝ),
      polys.length = ws.length → remRev.length = remWsRev.length →
      (∀ i < polys.length, 0 ≤ ws.getD i 0 ∧ InIv (ws.getD i 0) (polys.getD i ([], ivZero)).2) →
      (∀ i < polys.length, (polyShift (polys.getD i ([], ivZero)).1 mP hP).foldl (fun a x => a + (ivAbsHi x).natAbs) 0 + 1 < S * 2 ^ 128) →
      (∀ i < remRev.length, 0 ≤ remWsRev.getD i 0 ∧ InIv (remWsRev.getD i 0) (remRev.getD i ([], ivZero)).2) →
      LocalPolyEncl fL ((mP : ℝ) / S) ((hP : ℝ) / S) L →
      let res := absorbPolysMasked mP hP polys mask L remRev
      ∃ (fL' : ℝ → ℝ) (remWs : List ℝ),
        res.2.length = remWs.length ∧
        (∀ i < res.2.length, 0 ≤ remWs.getD i 0 ∧ InIv (remWs.getD i 0) (res.2.getD i ([], ivZero)).2) ∧
        (∀ p ∈ res.2, p ∈ remRev.reverse ++ polys) ∧
        LocalPolyEncl fL' ((mP : ℝ) / S) ((hP : ℝ) / S) res.1 ∧
        ∀ x : ℝ, fL' x - (∑ i ∈ Finset.range res.2.length, remWs.getD i 0 * Real.log |evalHighToLow (res.2.getD i ([], ivZero)).1 x|) =
          fL x - (∑ i ∈ Finset.range remRev.length, remWsRev.getD i 0 * Real.log |evalHighToLow (remRev.getD i ([], ivZero)).1 x|) -
            (∑ i ∈ Finset.range polys.length, ws.getD i 0 * Real.log |evalHighToLow (polys.getD i ([], ivZero)).1 x|) := by
  intro polys
  induction polys with
  | nil =>
    intro mask ws fL L remRev remWsRev hlen hremLen _ _ hremWs hL
    cases ws with
    | cons _ _ => simp at hlen
    | nil =>
      refine ⟨fL, remWsRev.reverse, by simp [absorbPolysMasked, hremLen], fun i hi => ?_, fun p hp => by simpa [absorbPolysMasked] using hp, hL, fun x => ?_⟩
      · have hi' : i < remRev.length := by simpa [absorbPolysMasked] using hi
        have h1 : remWsRev.reverse.getD i 0 = remWsRev.getD (remRev.length - 1 - i) 0 := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_reverse (by rw [← hremLen]; exact hi'), hremLen]
        have h2 : remRev.reverse.getD i ([], ivZero) = remRev.getD (remRev.length - 1 - i) ([], ivZero) := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_reverse hi']
        dsimp only [absorbPolysMasked]; rw [h1, h2]
        exact hremWs (remRev.length - 1 - i) (by omega)
      · simp only [absorbPolysMasked, List.length_reverse, List.length_nil, Finset.range_zero, Finset.sum_empty, sub_zero]
        congr 1
        refine Finset.sum_bij (fun i _ => remRev.length - 1 - i) ?_ ?_ ?_ ?_
        · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
        · intro i1 h1 i2 h2 heq; rw [Finset.mem_range] at h1 h2; omega
        · intro j hj; rw [Finset.mem_range] at hj; exact ⟨remRev.length - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
        · intro i hi
          have hi' := Finset.mem_range.mp hi
          have h1 : remWsRev.reverse.getD i 0 = remWsRev.getD (remRev.length - 1 - i) 0 := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_reverse (by rw [← hremLen]; exact hi'), hremLen]
          have h2 : remRev.reverse.getD i ([], ivZero) = remRev.getD (remRev.length - 1 - i) ([], ivZero) := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_reverse hi']
          rw [h1, h2]
  | cons p ps ih =>
    intro mask ws fL L remRev remWsRev hlen hremLen hws hlog hremWs hL
    cases ws with
    | nil => simp at hlen
    | cons w0 wrest =>
      unfold absorbPolysMasked; dsimp only
      cases hzero : Nat.beq mask 0 with
      | true =>
        dsimp only
        refine ⟨fL, remWsRev.reverse ++ w0 :: wrest, by simp [hremLen, hlen], fun i hi => ?_, fun _ hq => hq, hL, fun x => ?_⟩
        · have hi' : i < remRev.length + (p :: ps).length := by simpa using hi
          by_cases hlt : i < remRev.length
          · have h1 : (remWsRev.reverse ++ w0 :: wrest).getD i 0 = remWsRev.getD (remRev.length - 1 - i) 0 := by
              simp only [List.getD_eq_getElem?_getD,
                List.getElem?_append_left (by rw [List.length_reverse, ← hremLen]; exact hlt),
                List.getElem?_reverse (by rw [← hremLen]; exact hlt), hremLen]
            have h2 : (remRev.reverse ++ p :: ps).getD i ([], ivZero) = remRev.getD (remRev.length - 1 - i) ([], ivZero) := by
              simp only [List.getD_eq_getElem?_getD,
                List.getElem?_append_left (by rw [List.length_reverse]; exact hlt),
                List.getElem?_reverse hlt]
            rw [h1, h2]; exact hremWs (remRev.length - 1 - i) (by omega)
          · have h1 : (remWsRev.reverse ++ w0 :: wrest).getD i 0 = (w0 :: wrest).getD (i - remRev.length) 0 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_append, ite_eq_right (by rw [List.length_reverse, ← hremLen]; omega),
                List.length_reverse, ← hremLen, List.getD_eq_getElem?_getD]
            have h2 : (remRev.reverse ++ p :: ps).getD i ([], ivZero) = (p :: ps).getD (i - remRev.length) ([], ivZero) := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_append, ite_eq_right (by rw [List.length_reverse]; omega),
                List.length_reverse, List.getD_eq_getElem?_getD]
            rw [h1, h2]; exact hws (i - remRev.length) (by omega)
        · simp only [List.length_append, List.length_reverse]
          rw [Finset.sum_range_add]
          have hs1 : ∑ i ∈ Finset.range remRev.length,
              (remWsRev.reverse ++ w0 :: wrest).getD i 0 * Real.log |evalHighToLow ((remRev.reverse ++ p :: ps).getD i ([], ivZero)).1 x| =
              ∑ i ∈ Finset.range remRev.length, remWsRev.getD i 0 * Real.log |evalHighToLow (remRev.getD i ([], ivZero)).1 x| := by
            refine Finset.sum_bij (fun i _ => remRev.length - 1 - i) ?_ ?_ ?_ ?_
            · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
            · intro i1 h1 i2 h2 heq; rw [Finset.mem_range] at h1 h2; omega
            · intro j hj; rw [Finset.mem_range] at hj; exact ⟨remRev.length - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
            · intro i hi
              have hi' := Finset.mem_range.mp hi
              have h1 : (remWsRev.reverse ++ w0 :: wrest).getD i 0 = remWsRev.getD (remRev.length - 1 - i) 0 := by
                simp only [List.getD_eq_getElem?_getD,
                  List.getElem?_append_left (by rw [List.length_reverse, ← hremLen]; exact hi'),
                  List.getElem?_reverse (by rw [← hremLen]; exact hi'), hremLen]
              have h2 : (remRev.reverse ++ p :: ps).getD i ([], ivZero) = remRev.getD (remRev.length - 1 - i) ([], ivZero) := by
                simp only [List.getD_eq_getElem?_getD,
                  List.getElem?_append_left (by rw [List.length_reverse]; exact hi'),
                  List.getElem?_reverse hi']
              rw [h1, h2]
          have hs2 : ∑ i ∈ Finset.range (p :: ps).length,
              (remWsRev.reverse ++ w0 :: wrest).getD (remRev.length + i) 0 * Real.log |evalHighToLow ((remRev.reverse ++ p :: ps).getD (remRev.length + i) ([], ivZero)).1 x| =
              ∑ i ∈ Finset.range (p :: ps).length, (w0 :: wrest).getD i 0 * Real.log |evalHighToLow ((p :: ps).getD i ([], ivZero)).1 x| := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have h1 : (remWsRev.reverse ++ w0 :: wrest).getD (remRev.length + i) 0 = (w0 :: wrest).getD i 0 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_append, ite_eq_right (by rw [List.length_reverse, ← hremLen]; omega),
                List.length_reverse, ← hremLen, Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD]
            have h2 : (remRev.reverse ++ p :: ps).getD (remRev.length + i) ([], ivZero) = (p :: ps).getD i ([], ivZero) := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_append, ite_eq_right (by rw [List.length_reverse]; omega),
                List.length_reverse, Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD]
            rw [h1, h2]
          rw [hs1, hs2]; ring
      | false =>
        dsimp only
        have hw0 := hws 0 (Nat.succ_pos _); simp only [List.getD_cons_zero] at hw0
        have hlog0 := hlog 0 (Nat.succ_pos _); simp only [List.getD_cons_zero] at hlog0
        cases hbit : Nat.beq (Nat.mod mask 2) 1 with
        | true =>
          dsimp only
          cases htry : tryAbsorbPoly p.1 p.2 mP hP with
          | some deltaL =>
            have hdel := tryAbsorbPoly_sound hw0.2 hlog0 htry
            obtain ⟨fL', remWs, hRLen, hRWs, hRMem, hRL, hREq⟩ :=
              ih (Nat.div mask 2) wrest (fun x => fL x + -(w0 * Real.log |evalHighToLow p.1 x|)) (listIvAdd L deltaL) remRev remWsRev
                (Nat.succ.inj hlen) hremLen
                (fun i hi => by simpa using hws (i + 1) (Nat.succ_lt_succ hi))
                (fun i hi => by simpa using hlog (i + 1) (Nat.succ_lt_succ hi))
                hremWs (LocalPolyEncl_add hL hdel)
            refine ⟨fL', remWs, hRLen, hRWs, fun q hq => ?_, hRL, fun x => ?_⟩
            · have hm := hRMem q hq; simp only [List.mem_append] at hm
              simp only [List.mem_append, List.mem_cons]
              rcases hm with h1 | h2
              · exact Or.inl h1
              · exact Or.inr (Or.inr h2)
            · rw [hREq x]; simp only [List.length_cons, Finset.sum_range_succ', List.getD_cons_zero, List.getD_cons_succ]; ring
          | none =>
            obtain ⟨fL', remWs, hRLen, hRWs, hRMem, hRL, hREq⟩ :=
              ih (Nat.div mask 2) wrest fL L (p :: remRev) (w0 :: remWsRev)
                (Nat.succ.inj hlen) (by simp [hremLen])
                (fun i hi => by simpa using hws (i + 1) (Nat.succ_lt_succ hi))
                (fun i hi => by simpa using hlog (i + 1) (Nat.succ_lt_succ hi))
                (fun i hi => by cases i with | zero => simpa using hw0 | succ i' => simpa using hremWs i' (Nat.lt_of_succ_lt_succ hi))
                hL
            refine ⟨fL', remWs, hRLen, hRWs, fun q hq => ?_, hRL, fun x => ?_⟩
            · have hm := hRMem q hq; simp only [List.reverse_cons, List.mem_append, List.mem_singleton] at hm
              simp only [List.mem_append, List.mem_cons]
              rcases hm with (h1 | rfl) | h2
              · exact Or.inl h1
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr h2)
            · rw [hREq x]; simp only [List.length_cons, Finset.sum_range_succ', List.getD_cons_zero, List.getD_cons_succ]; ring
        | false =>
          dsimp only
          obtain ⟨fL', remWs, hRLen, hRWs, hRMem, hRL, hREq⟩ :=
            ih (Nat.div mask 2) wrest fL L (p :: remRev) (w0 :: remWsRev)
              (Nat.succ.inj hlen) (by simp [hremLen])
              (fun i hi => by simpa using hws (i + 1) (Nat.succ_lt_succ hi))
              (fun i hi => by simpa using hlog (i + 1) (Nat.succ_lt_succ hi))
              (fun i hi => by cases i with | zero => simpa using hw0 | succ i' => simpa using hremWs i' (Nat.lt_of_succ_lt_succ hi))
              hL
          refine ⟨fL', remWs, hRLen, hRWs, fun q hq => ?_, hRL, fun x => ?_⟩
          · have hm := hRMem q hq; simp only [List.reverse_cons, List.mem_append, List.mem_singleton] at hm
            simp only [List.mem_append, List.mem_cons]
            rcases hm with (h1 | rfl) | h2
            · exact Or.inl h1
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr h2)
          · rw [hREq x]; simp only [List.length_cons, Finset.sum_range_succ', List.getD_cons_zero, List.getD_cons_succ]; ring

end Trace86.Fmm

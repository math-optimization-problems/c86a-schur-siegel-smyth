module

public import Trace86.FmmPanelSound


@[expose] public section

open MeasureTheory Set Real Polynomial AuxCore

namespace Trace86.Fmm

theorem hkDeg3OnPanel_sound {eS mP hP : Int}
    (hh : 0 < hP) (hhHalf : 2 * hP ≤ SI)
    (hbnd : (eS - mP).natAbs < S * 2 ^ 128) :
    Poly3Encl (fun x => Trace86.Hk ((eS : ℝ) / S - x)) ((mP : ℝ) / S) ((hP : ℝ) / S)
      (hkDeg3OnPanel eS mP hP) := by
  intro u hu
  set t0 : ℝ := ((eS - mP : Int) : ℝ) / S
  set h : ℝ := (hP : ℝ) / S
  have hh0 : 0 < h := div_pos (by exact_mod_cast hh) Sr_pos
  have ht0_abs : |t0| = ((eS - mP).natAbs : ℝ) / S := by
    dsimp [t0]; rw [abs_div, abs_of_pos Sr_pos]; simp
  have hsub_eq : (eS : ℝ) / S - ((mP : ℝ) / S + h * u) = t0 - h * u := by
    dsimp [t0, h]; push_cast; ring
  unfold hkDeg3OnPanel
  dsimp only
  by_cases hfar : 2 * ((eS - mP).natAbs : Int) > 3 * hP
  · rw [ite_eq_left hfar]
    have hatPos : 0 < (eS - mP).natAbs := by omega
    have hP_nat : (hP.natAbs : ℝ) = (hP : ℝ) := by
      have hZ : (hP.natAbs : Int) = hP := by omega
      have hR := congrArg (Int.cast (R := ℝ)) hZ; rwa [Int.cast_natCast] at hR
    have ht_gt : h < |t0| := by
      rw [ht0_abs]; dsimp [h]
      have hZ : hP < ((eS - mP).natAbs : Int) := by omega
      have hR : (hP : ℝ) < (((eS - mP).natAbs : Int) : ℝ) := Int.cast_lt.mpr hZ
      rw [Int.cast_natCast] at hR
      exact div_lt_div_of_pos_right hR Sr_pos
    have htay := Hk_deg3_taylor_bound hh0.le ht_gt hu
    set err : ℝ := Trace86.Hk (t0 - h * u) -
      (Trace86.Hk t0 - h * Trace86.Hd t0 * u + h ^ 2 / 2 * Real.log |t0| * u ^ 2 - h ^ 3 / (6 * t0) * u ^ 3)
    have hS128 : S ≤ 2 ^ 128 := by decide
    have hlg : InIv (Real.log |t0|) (ivLogRat (eS - mP).natAbs S) := by
      rw [ht0_abs]; exact InIv_logRat hatPos S_pos hbnd (by nlinarith)
    have hr : InIv (h / t0) (if 0 < eS - mP then (fdiv (hP * SI) (eS - mP).natAbs, cdiv (hP * SI) (eS - mP).natAbs)
        else (fdiv ((-hP) * SI) (eS - mP).natAbs, cdiv ((-hP) * SI) (eS - mP).natAbs)) := by
      split_ifs with hp
      · have hnat : ((eS - mP).natAbs : ℝ) = ((eS - mP : Int) : ℝ) := by
          have hZ : ((eS - mP).natAbs : Int) = eS - mP := by omega
          have hR := congrArg (Int.cast (R := ℝ)) hZ; rwa [Int.cast_natCast] at hR
        have heq : (S : ℝ) * (h / t0) = ((hP * SI : Int) : ℝ) / ((eS - mP).natAbs : ℝ) := by
          dsimp [h, t0]; rw [hnat]; push_cast; rw [SI_cast]; field_simp [Sr_pos.ne']
        exact ⟨by rw [heq]; exact fdiv_le hatPos, by rw [heq]; exact le_cdiv hatPos⟩
      · have hneg : eS - mP < 0 := by omega
        have hnat : ((eS - mP).natAbs : ℝ) = -((eS - mP : Int) : ℝ) := by
          have hZ : ((eS - mP).natAbs : Int) = -(eS - mP) := by omega
          have hR := congrArg (Int.cast (R := ℝ)) hZ; rwa [Int.cast_natCast, Int.cast_neg] at hR
        have heq : (S : ℝ) * (h / t0) = (((-hP) * SI : Int) : ℝ) / ((eS - mP).natAbs : ℝ) := by
          dsimp [h, t0]; rw [hnat]; push_cast; rw [SI_cast]; field_simp [Sr_pos.ne']
        exact ⟨by rw [heq]; exact fdiv_le hatPos, by rw [heq]; exact le_cdiv hatPos⟩
    have hh2_iv : InIv (h ^ 2) (ivMul (hP, hP) (hP, hP)) := by
      have hm := InIv_mul (InIv_pt hP) (InIv_pt hP)
      dsimp [ivPt] at hm
      simpa [sq, h] using hm
    refine ⟨Trace86.Hk t0 + err, -(h * Trace86.Hd t0), h ^ 2 / 2 * Real.log |t0|, -(h ^ 3 / (6 * t0)), ?_, ?_, ?_, ?_, ?_⟩
    ·
      have hat_pt : InIv |t0| (((eS - mP).natAbs : Int), ((eS - mP).natAbs : Int)) := by
        have hp := InIv_pt ((eS - mP).natAbs : Int)
        dsimp [ivPt] at hp
        rw [ht0_abs]; simpa using hp
      have hc0 : InIv (Trace86.Hk t0)
          (ivMul (ivMul (((eS - mP).natAbs : Int), ((eS - mP).natAbs : Int))
                        (((eS - mP).natAbs : Int), ((eS - mP).natAbs : Int)))
                 (ivSub (ivScalePos (ivLogRat (eS - mP).natAbs S) 1 2) c34Iv)) := by
        have h1 := InIv_mul (InIv_mul hat_pt hat_pt)
          (InIv_sub (InIv_scalePos (num := 1) (den := 2) (by decide) hlg) InIv_c34)
        convert h1 using 1; unfold Trace86.Hk; rw [← sq, sq_abs]; ring
      have hdenPos : 0 < (((eS - mP).natAbs : Int) - hP).natAbs := by omega
      have hden_eq : ((((eS - mP).natAbs : Int) - hP).natAbs : ℝ) = ((eS - mP).natAbs : ℝ) - (hP : ℝ) := by
        have hZ : ((((eS - mP).natAbs : Int) - hP).natAbs : Int) = ((eS - mP).natAbs : Int) - hP := by omega
        have hR := congrArg (Int.cast (R := ℝ)) hZ
        rwa [Int.cast_natCast, Int.cast_sub, Int.cast_natCast] at hR
      set q : ℝ := h / (|t0| - h)
      have hq0 : 0 ≤ q := div_nonneg hh0.le (by linarith)
      set qHi := cdiv (hP * SI) (((eS - mP).natAbs : Int) - hP).natAbs
      have hqHi : (S : ℝ) * q ≤ (qHi : ℝ) := by
        have heq : (S : ℝ) * q = ((hP * SI : Int) : ℝ) / ((((eS - mP).natAbs : Int) - hP).natAbs : ℝ) := by
          dsimp [q, h]; rw [ht0_abs, hden_eq, ← sub_div, div_div_div_cancel_right₀ Sr_pos.ne']
          push_cast; rw [SI_cast]; ring
        rw [heq]; exact le_cdiv hdenPos
      have hq2 : (S : ℝ) * (q ^ 2) ≤ (cshrS (qHi * qHi) : ℝ) := by
        refine le_trans ?_ (le_cshrS _)
        rw [le_div_iff₀ Sr_pos, Int.cast_mul]
        have : (S : ℝ) * (q ^ 2) * (S : ℝ) = ((S : ℝ) * q) * ((S : ℝ) * q) := by ring
        rw [this]; exact mul_le_mul hqHi hqHi (mul_nonneg Sr_pos.le hq0) (le_trans (mul_nonneg Sr_pos.le hq0) hqHi)
      have hh2q2 : (S : ℝ) * (h ^ 2 * q ^ 2) ≤ (cshrS ((ivMul (hP, hP) (hP, hP)).2 * cshrS (qHi * qHi)) : ℝ) := by
        refine le_trans ?_ (le_cshrS _)
        rw [le_div_iff₀ Sr_pos, Int.cast_mul]
        have : (S : ℝ) * (h ^ 2 * q ^ 2) * (S : ℝ) = ((S : ℝ) * h ^ 2) * ((S : ℝ) * q ^ 2) := by ring
        rw [this]
        exact mul_le_mul hh2_iv.2 hq2 (mul_nonneg Sr_pos.le (sq_nonneg q))
          (le_trans (mul_nonneg Sr_pos.le (sq_nonneg h)) hh2_iv.2)
      have htail_le : (S : ℝ) * (h ^ 4 / (24 * (|t0| - h) ^ 2)) ≤
          (cdiv (cshrS ((ivMul (hP, hP) (hP, hP)).2 * cshrS (qHi * qHi))) 24 : ℝ) := by
        have heq : (S : ℝ) * (h ^ 4 / (24 * (|t0| - h) ^ 2)) = ((S : ℝ) * (h ^ 2 * q ^ 2)) / 24 := by
          have hgen : ∀ a b : ℝ, (S : ℝ) * (a ^ 4 / (24 * b ^ 2)) = ((S : ℝ) * (a ^ 2 * (a / b) ^ 2)) / 24 := fun a b => by
            rw [div_pow, mul_comm 24 (b ^ 2), ← div_div]; ring
          exact hgen h (|t0| - h)
        rw [heq]
        exact (div_le_div_of_nonneg_right hh2q2 (by norm_num)).trans (le_cdiv (by decide))
      have herrS : |(S : ℝ) * err| ≤ (cdiv (cshrS ((ivMul (hP, hP) (hP, hP)).2 * cshrS (qHi * qHi))) 24 : ℝ) := by
        rw [abs_mul, abs_of_pos Sr_pos]
        exact (mul_le_mul_of_nonneg_left htay Sr_pos.le).trans htail_le
      have habs := abs_le.mp herrS
      rcases hc0 with ⟨hc0a, hc0b⟩
      refine ⟨?_, ?_⟩
      · rw [Int.cast_sub]; linarith
      · rw [Int.cast_add]; linarith
    ·
      have hHd : InIv (Trace86.Hd t0) (ivMul (eS - mP, eS - mP) (ivSub (ivLogRat (eS - mP).natAbs S) ivOne)) := by
        have h1 := InIv_mul (InIv_pt (eS - mP)) (InIv_sub hlg InIv_one)
        dsimp [ivPt] at h1
        convert h1 using 1; unfold Trace86.Hd; rw [Real.log_abs]; dsimp [t0]; ring
      exact InIv_neg (InIv_mul (InIv_pt hP) hHd)
    ·
      have hres := InIv_scalePos (num := 1) (den := 2) (by decide) (InIv_mul hh2_iv hlg)
      convert hres using 1; ring
    ·
      have hres := InIv_neg (InIv_scalePos (num := 1) (den := 6) (by decide) (InIv_mul hh2_iv hr))
      convert hres using 1; ring
    · rw [hsub_eq]; dsimp [err]; ring
  · rw [ite_eq_right hfar]
    set rMax : Int := ((eS - mP).natAbs : Int) + hP
    set rMin : Int := if hP < ((eS - mP).natAbs : Int) then ((eS - mP).natAbs : Int) - hP else 0
    have hrMin_nonneg : 0 ≤ (rMin : ℝ) / S := by
      dsimp [rMin]; split_ifs with h1
      · exact div_nonneg (by exact_mod_cast (by omega : (0 : Int) ≤ ((eS - mP).natAbs : Int) - hP)) Sr_pos.le
      · exact div_nonneg (by norm_num) Sr_pos.le
    have hrMax_le_2 : (rMax : ℝ) / S ≤ 2 := by
      rw [div_le_iff₀ Sr_pos]
      have h1 : 2 * rMax ≤ 5 * hP := by dsimp [rMax]; omega
      have h2 : rMax ≤ 2 * SI := by omega
      have h2R : (rMax : ℝ) ≤ (2 * SI : Int) := by exact_mod_cast h2
      push_cast at h2R; rw [SI_cast] at h2R; linarith
    have habs_lo : (rMin : ℝ) / S ≤ |t0 - h * u| := by
      have hhu : |h * u| ≤ h := by rw [abs_mul, abs_of_pos hh0]; nlinarith
      have htri : |t0| - |h * u| ≤ |t0 - h * u| := by
        have := abs_sub_abs_le_abs_sub t0 (h * u); linarith
      dsimp [rMin]; split_ifs with h1
      · rw [ht0_abs] at htri; dsimp [h] at htri ⊢
        rw [Int.cast_sub, Int.cast_natCast, sub_div]; linarith
      · simp only [Int.cast_zero, zero_div]; exact abs_nonneg _
    have habs_hi : |t0 - h * u| ≤ (rMax : ℝ) / S := by
      have hhu : |h * u| ≤ h := by rw [abs_mul, abs_of_pos hh0]; nlinarith
      have htri : |t0 - h * u| ≤ |t0| + |h * u| := abs_sub t0 (h * u)
      rw [ht0_abs] at htri; dsimp [rMax, h] at htri ⊢
      rw [Int.cast_add, Int.cast_natCast, add_div]; linarith
    have hmon := Hk_bounds_of_abs_mem hrMin_nonneg habs_lo habs_hi hrMax_le_2
    have hS128 : S ≤ 2 ^ 128 := by decide
    have hrMax_bnd : rMax.natAbs < S * 2 ^ 128 := by
      have h1 : rMax ≤ 2 * SI := by dsimp [rMax]; omega
      have h2 : rMax.natAbs ≤ 2 * S := by
        have hZ : (rMax.natAbs : Int) ≤ 2 * SI := by dsimp [rMax]; omega
        exact Int.ofNat_le.mp (show (rMax.natAbs : Int) ≤ ((2 * S : Nat) : Int) by
          change (rMax.natAbs : Int) ≤ 2 * SI; exact hZ)
      have hS := S_pos
      have : 2 < 2 ^ 128 := by decide
      nlinarith
    have hrMin_bnd : rMin.natAbs < S * 2 ^ 128 := by
      have h1 : rMin ≤ rMax := by dsimp [rMin, rMax]; split_ifs <;> omega
      have h2 : rMin.natAbs ≤ rMax.natAbs := by dsimp [rMin, rMax]; split_ifs <;> omega
      omega
    have hloIv := InIv_Hk (tS := rMax) hrMax_bnd (fun hne => by have := Int.natAbs_pos.mpr hne; nlinarith)
    have hhiIv := InIv_Hk (tS := rMin) hrMin_bnd (fun hne => by have := Int.natAbs_pos.mpr hne; nlinarith)
    refine ⟨Trace86.Hk (t0 - h * u), 0, 0, 0, ?_, InIv_zero, InIv_zero, InIv_zero, ?_⟩
    · refine ⟨hloIv.1.trans (mul_le_mul_of_nonneg_left hmon.1 Sr_pos.le),
              (mul_le_mul_of_nonneg_left hmon.2 Sr_pos.le).trans hhiIv.2⟩
    · rw [hsub_eq]; ring

def evalHighToLow : List Int → ℝ → ℝ
  | [], _ => 0
  | c0 :: rest, x => rest.foldl (fun acc ci => acc * x + (ci : ℝ)) (c0 : ℝ)

theorem evalPolyList_shiftStep {m h u : ℝ} {mP hP : Int} (hm : m = (mP : ℝ) / S) (hh : h = (hP : ℝ) / S)
    {b : List Iv} {fb : ℕ → ℝ} (hfb : ∀ r < b.length, InIv (fb r) (b.getD r ivZero)) (ci : Int) :
    let nb := polyShiftStep mP hP ci b
    ∃ fn : ℕ → ℝ,
      nb.length = b.length + 1 ∧
      (∀ r < nb.length, InIv (fn r) (nb.getD r ivZero)) ∧
      ∑ r ∈ Finset.range nb.length, fn r * u ^ r =
        (∑ r ∈ Finset.range b.length, fb r * u ^ r) * (m + h * u) + (ci : ℝ) := by
  intro nb
  let fn : ℕ → ℝ := fun r =>
    (if r = 0 then (ci : ℝ) else 0) +
    (if r < b.length then fb r * m else 0) +
    (if 0 < r ∧ r ≤ b.length then fb (r - 1) * h else 0)
  have hmulM_len : (b.map fun br => ivMul br (mP, mP)).length = b.length := List.length_map _
  have hmulH_len : (ivZero :: b.map fun br => ivMul br (hP, hP)).length = b.length + 1 := by simp
  have hlistAdd_len : ∀ (xs ys : List Iv), ys.length = xs.length + 1 → (listIvAdd xs ys).length = xs.length + 1 := by
    intro xs
    induction xs with
    | nil => intro ys hy; simp [listIvAdd, hy]
    | cons x xs ih =>
      intro ys hy
      cases ys with
      | nil => simp at hy
      | cons y ys => simp [listIvAdd, ih ys (Nat.succ.inj hy)]
  have hsum_len : (listIvAdd (b.map fun br => ivMul br (mP, mP))
      (ivZero :: b.map fun br => ivMul br (hP, hP))).length = b.length + 1 := by
    have := hlistAdd_len (b.map fun br => ivMul br (mP, mP)) (ivZero :: b.map fun br => ivMul br (hP, hP)) (by simp)
    simpa using this
  have hnb_len : nb.length = b.length + 1 := by
    dsimp [nb]; unfold polyShiftStep; dsimp only
    cases h : listIvAdd (b.map fun br => ivMul br (mP, mP)) (ivZero :: b.map fun br => ivMul br (hP, hP)) with
    | nil => rw [h] at hsum_len; simp at hsum_len
    | cons s0 rest => rw [h] at hsum_len; simpa using hsum_len
  have hlistAdd_get : ∀ (xs ys : List Iv) (r : ℕ), ys.length = xs.length + 1 → r < xs.length + 1 →
      (listIvAdd xs ys).getD r ivZero =
        if r < xs.length then ivAdd (xs.getD r ivZero) (ys.getD r ivZero) else ys.getD r ivZero := by
    intro xs
    induction xs with
    | nil => intro ys r _ _; simp [listIvAdd]
    | cons x xs ih =>
      intro ys r hy hr
      cases ys with
      | nil => simp at hy
      | cons y ys =>
        cases r with
        | zero => simp [listIvAdd]
        | succ r' =>
          simp only [listIvAdd, List.getD_cons_succ, List.length_cons, Nat.succ_lt_succ_iff]
          exact ih ys r' (Nat.succ.inj hy) (Nat.lt_of_succ_lt_succ hr)
  refine ⟨fn, hnb_len, ?_, ?_⟩
  · intro r hr
    have hr' : r < b.length + 1 := by omega
    have hptM : InIv m (mP, mP) := by rw [hm]; exact InIv_pt mP
    have hptH : InIv h (hP, hP) := by rw [hh]; exact InIv_pt hP
    have hptC : InIv (ci : ℝ) (ci * SI, ci * SI) := by
      have : (ci : ℝ) = ((ci * SI : Int) : ℝ) / (S : ℝ) := by
        push_cast; rw [SI_cast]; field_simp [Sr_pos.ne']
      rw [this]; exact InIv_pt (ci * SI)
    have hget_sum : (listIvAdd (b.map fun br => ivMul br (mP, mP))
        (ivZero :: b.map fun br => ivMul br (hP, hP))).getD r ivZero =
        if r < b.length then
          ivAdd ((b.map fun br => ivMul br (mP, mP)).getD r ivZero)
                ((ivZero :: b.map fun br => ivMul br (hP, hP)).getD r ivZero)
        else (ivZero :: b.map fun br => ivMul br (hP, hP)).getD r ivZero := by
      have h1 := hlistAdd_get (b.map fun br => ivMul br (mP, mP))
        (ivZero :: b.map fun br => ivMul br (hP, hP)) r (by simp) (by simpa using hr')
      simpa using h1
    have hget_map : ∀ (f : Iv → Iv) (k : ℕ), k < b.length →
        (b.map f).getD k ivZero = f (b.getD k ivZero) := by
      intro f k hk
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk, Option.map_some, Option.getD_some]
    dsimp [nb]; unfold polyShiftStep; dsimp only
    cases h : listIvAdd (b.map fun br => ivMul br (mP, mP)) (ivZero :: b.map fun br => ivMul br (hP, hP)) with
    | nil => rw [h] at hsum_len; simp at hsum_len
    | cons s0 rest =>
      cases r with
      | zero =>
        simp only [List.getD_cons_zero]
        have hs0 : s0 = (listIvAdd (b.map fun br => ivMul br (mP, mP))
            (ivZero :: b.map fun br => ivMul br (hP, hP))).getD 0 ivZero := by rw [h]; rfl
        rw [hs0, hget_sum]
        by_cases hb0 : 0 < b.length
        · rw [ite_eq_left hb0, hget_map _ 0 hb0]
          simp only [List.getD_cons_zero]
          have := InIv_add (InIv_add (InIv_mul (hfb 0 hb0) hptM) InIv_zero) hptC
          convert this using 1; dsimp [fn]; simp [hb0]; ring
        · rw [ite_eq_right hb0]
          simp only [List.getD_cons_zero]
          have := InIv_add InIv_zero hptC
          convert this using 1; dsimp [fn]; simp [hb0]
      | succ r' =>
        simp only [List.getD_cons_succ]
        have hsr : rest.getD r' ivZero = (listIvAdd (b.map fun br => ivMul br (mP, mP))
            (ivZero :: b.map fun br => ivMul br (hP, hP))).getD (r' + 1) ivZero := by rw [h]; rfl
        rw [hsr, hget_sum]
        have hr'lt : r' < b.length := by omega
        by_cases hlt : r' + 1 < b.length
        · rw [ite_eq_left hlt, hget_map _ (r' + 1) hlt]
          simp only [List.getD_cons_succ, hget_map _ r' hr'lt]
          have := InIv_add (InIv_mul (hfb (r' + 1) hlt) hptM) (InIv_mul (hfb r' hr'lt) hptH)
          convert this using 1; dsimp [fn]; simp [hlt, show r' + 1 ≤ b.length by omega]
        · rw [ite_eq_right hlt]
          simp only [List.getD_cons_succ, hget_map _ r' hr'lt]
          have := InIv_mul (hfb r' hr'lt) hptH
          convert this using 1; dsimp [fn]; simp [hlt, show r' + 1 ≤ b.length by omega]
  · rw [hnb_len]
    dsimp [fn]
    simp only [add_mul, Finset.sum_add_distrib]
    have h1 : ∑ r ∈ Finset.range (b.length + 1), (if r = 0 then (ci : ℝ) else 0) * u ^ r = (ci : ℝ) := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro r _ hr0; simp [hr0]
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0
    have h2 : ∑ r ∈ Finset.range (b.length + 1), (if r < b.length then fb r * m else 0) * u ^ r =
        (∑ r ∈ Finset.range b.length, fb r * u ^ r) * m := by
      rw [Finset.sum_range_succ, ite_eq_right (lt_irrefl _), zero_mul, add_zero, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r hr => by
        rw [ite_eq_left (Finset.mem_range.mp hr)]; ring
    have h3 : ∑ r ∈ Finset.range (b.length + 1), (if 0 < r ∧ r ≤ b.length then fb (r - 1) * h else 0) * u ^ r =
        (∑ r ∈ Finset.range b.length, fb r * u ^ r) * (h * u) := by
      rw [Finset.sum_range_succ', ite_eq_right (by omega), zero_mul, add_zero, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r hr => by
        have hrlt := Finset.mem_range.mp hr
        rw [ite_eq_left ⟨Nat.succ_pos r, hrlt⟩, Nat.add_sub_cancel, pow_succ]; ring
    rw [h1, h2, h3]; ring

theorem polyShift_sound {coeff : List Int} {mP hP : Int} {u : ℝ} :
    let b := polyShift coeff mP hP
    ∃ fb : ℕ → ℝ,
      (∀ r < b.length, InIv (fb r) (b.getD r ivZero)) ∧
      evalHighToLow coeff ((mP : ℝ) / S + (hP : ℝ) / S * u) =
        ∑ r ∈ Finset.range b.length, fb r * u ^ r := by
  cases coeff with
  | nil =>
    refine ⟨fun _ => 0, fun r hr => ?_, by simp [polyShift, evalHighToLow]⟩
    simp only [polyShift, List.length_singleton, Nat.lt_one_iff] at hr
    subst hr; exact InIv_zero
  | cons c0 rest =>
    suffices ∀ (cs : List Int) (b : List Iv) (fb : ℕ → ℝ) (acc : ℝ),
        (∀ r < b.length, InIv (fb r) (b.getD r ivZero)) →
        acc = ∑ r ∈ Finset.range b.length, fb r * u ^ r →
        let b' := cs.foldl (fun a ci => polyShiftStep mP hP ci a) b
        ∃ fn : ℕ → ℝ,
          (∀ r < b'.length, InIv (fn r) (b'.getD r ivZero)) ∧
          cs.foldl (fun a ci => a * ((mP : ℝ) / S + (hP : ℝ) / S * u) + (ci : ℝ)) acc =
            ∑ r ∈ Finset.range b'.length, fn r * u ^ r by
      have h0 : InIv (c0 : ℝ) (c0 * SI, c0 * SI) := by
        have : (c0 : ℝ) = ((c0 * SI : Int) : ℝ) / (S : ℝ) := by
          push_cast; rw [SI_cast]; field_simp [Sr_pos.ne']
        rw [this]; exact InIv_pt (c0 * SI)
      exact this rest [(c0 * SI, c0 * SI)] (fun _ => (c0 : ℝ)) (c0 : ℝ)
        (fun r hr => by
          have : r = 0 := by simp at hr; omega
          subst this; simpa using h0)
        (by simp)
    intro cs
    induction cs with
    | nil => intro b fb acc hfb hacc; exact ⟨fb, hfb, hacc⟩
    | cons ci cs ih =>
      intro b fb acc hfb hacc
      obtain ⟨fn, _, hfn, hsum⟩ := evalPolyList_shiftStep (m := (mP : ℝ) / S) (h := (hP : ℝ) / S) (u := u) rfl rfl hfb ci
      exact ih (polyShiftStep mP hP ci b) fn (acc * ((mP : ℝ) / S + (hP : ℝ) / S * u) + (ci : ℝ)) hfn (by rw [hacc, ← hsum])

end Trace86.Fmm

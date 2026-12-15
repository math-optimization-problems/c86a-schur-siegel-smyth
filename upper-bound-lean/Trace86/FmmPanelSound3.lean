module

public import Trace86.FmmPanelSound2


@[expose] public section

open MeasureTheory Set Real AuxCore

namespace Trace86.Fmm

theorem sumAbsHi_bound : ∀ (xs : List Iv) (f : ℕ → ℝ),
    (∀ i < xs.length, InIv (f i) (xs.getD i ivZero)) →
    (S : ℝ) * (∑ i ∈ Finset.range xs.length, |f i|) ≤ (sumAbsHi xs : ℝ) := by
  intro xs
  induction xs with
  | nil => intro f _; simp [sumAbsHi]
  | cons x xs ih =>
    intro f hf
    have h0 : (S : ℝ) * |f 0| ≤ (ivAbsHi x : ℝ) := InIv_abs_le (by simpa using hf 0 (Nat.succ_pos _))
    have htail := ih (fun i => f (i + 1)) (fun i hi => by simpa using hf (i + 1) (Nat.succ_lt_succ hi))
    simp only [List.length_cons, Finset.sum_range_succ', sumAbsHi, Int.cast_add, mul_add]
    linarith

theorem sumRem4_bound {b0Lo : ℕ} (hb0 : 0 < b0Lo) : ∀ (xs : List Iv) (f : ℕ → ℝ),
    (∀ i < xs.length, InIv (f i) (xs.getD i ivZero)) →
    (S : ℝ) * (∑ i ∈ Finset.range xs.length, (S : ℝ) * |f i| / (b0Lo : ℝ)) ≤ (sumRem4 b0Lo xs : ℝ) := by
  intro xs
  induction xs with
  | nil => intro f _; simp [sumRem4]
  | cons x xs ih =>
    intro f hf
    have h0 : (S : ℝ) * |f 0| ≤ (ivAbsHi x : ℝ) := InIv_abs_le (by simpa using hf 0 (Nat.succ_pos _))
    have hhead : (S : ℝ) * ((S : ℝ) * |f 0| / (b0Lo : ℝ)) ≤ (cdiv (ivAbsHi x * SI) b0Lo : ℝ) := by
      refine le_trans ?_ (le_cdiv hb0)
      push_cast; rw [SI_cast]
      have : (S : ℝ) * ((S : ℝ) * |f 0| / (b0Lo : ℝ)) = ((S : ℝ) * |f 0| * (S : ℝ)) / (b0Lo : ℝ) := by ring
      rw [this]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h0 Sr_pos.le) (Nat.cast_nonneg _)
    have htail := ih (fun i => f (i + 1)) (fun i hi => by simpa using hf (i + 1) (Nat.succ_lt_succ hi))
    simp only [List.length_cons, Finset.sum_range_succ', sumRem4, Int.cast_add, mul_add]
    linarith

theorem polyDeg3Lower_sound {coeff : List Int} {w : ℝ} {wIv : Iv} {mP hP : Int}
    (hw0 : 0 ≤ w) (hw : InIv w wIv)
    (_hbnd : ∀ (x : Nat), x < S * 2 ^ 128 → x ≤ S * 2 ^ 128)
    (hLogOk : (polyShift coeff mP hP).foldl (fun a x => a + (ivAbsHi x).natAbs) 0 + 1 < S * 2 ^ 128) :
    Poly3LowerOn (fun x => evalHighToLow coeff x ≠ 0)
      (fun x => -(w * Real.log |evalHighToLow coeff x|))
      ((mP : ℝ) / S) ((hP : ℝ) / S)
      (polyDeg3Lower coeff wIv mP hP) := by
  intro u hu hne
  obtain ⟨fb, hfb, hQeq⟩ := polyShift_sound (coeff := coeff) (mP := mP) (hP := hP) (u := u)
  set b := polyShift coeff mP hP
  have hQne : evalHighToLow coeff ((mP : ℝ) / S + (hP : ℝ) / S * u) ≠ 0 := hne
  have hS128 : S ≤ 2 ^ 128 := by decide
  have hSumAbs_b : (sumAbsHi b).natAbs ≤ b.foldl (fun a x => a + (ivAbsHi x).natAbs) 0 := by
    have hgen : ∀ (l : List Iv) (acc : Nat),
        (sumAbsHi l).natAbs + acc ≤ l.foldl (fun a x => a + (ivAbsHi x).natAbs) acc := by
      intro l
      induction l with
      | nil => intro acc; simp [sumAbsHi]
      | cons x xs ih =>
        intro acc
        simp only [List.foldl_cons, sumAbsHi]
        have h1 := ih (acc + (ivAbsHi x).natAbs)
        have htri : (ivAbsHi x + sumAbsHi xs).natAbs ≤ (ivAbsHi x).natAbs + (sumAbsHi xs).natAbs :=
          Int.natAbs_add_le _ _
        omega
    simpa using hgen b 0
  have hbLen_pos : 0 < b.length := by
    cases coeff with
    | nil => simp [b, polyShift]
    | cons c0 rest =>
      have hlen : ∀ (cs : List Int) (l : List Iv), 0 < l.length →
          0 < (cs.foldl (fun a ci => polyShiftStep mP hP ci a) l).length := by
        intro cs
        induction cs with
        | nil => intro l hl; exact hl
        | cons ci cs ih =>
          intro l _
          apply ih
          unfold polyShiftStep
          dsimp only
          split <;> simp
      exact hlen rest [(c0 * SI, c0 * SI)] (by simp)
  have htail_bound : (S : ℝ) * (∑ r ∈ Finset.range b.tail.length, |fb (r + 1) * u ^ (r + 1)|) ≤ (sumAbsHi b.tail : ℝ) := by
    have h1 := sumAbsHi_bound b.tail (fun i => fb (i + 1)) (fun i hi => by
      cases hb : b with
      | nil => rw [hb] at hbLen_pos; simp at hbLen_pos
      | cons b0 bt =>
        rw [hb] at hi; simp only [List.tail_cons] at hi ⊢
        have hget : InIv (fb (i + 1)) (b.getD (i + 1) ivZero) := hfb (i + 1) (by rw [hb]; simp; omega)
        simpa [hb] using hget)
    refine (mul_le_mul_of_nonneg_left ?_ Sr_pos.le).trans h1
    refine Finset.sum_le_sum fun i _ => ?_
    rw [abs_mul, abs_pow]
    have hup : |u| ^ (i + 1) ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg u) hu (i + 1)
    exact mul_le_of_le_one_right (abs_nonneg _) hup
  have hQ_split : evalHighToLow coeff ((mP : ℝ) / S + (hP : ℝ) / S * u) =
      fb 0 + ∑ r ∈ Finset.range b.tail.length, fb (r + 1) * u ^ (r + 1) := by
    rw [hQeq]
    cases hb : b with
    | nil => rw [hb] at hbLen_pos; simp at hbLen_pos
    | cons b0 bt => simp only [List.length_cons, List.tail_cons, Finset.sum_range_succ', pow_zero, mul_one]; ring
  have hb0_iv : InIv (fb 0) (b.headD ivZero) := by
    have h : InIv (fb 0) (b.getD 0 ivZero) := hfb 0 hbLen_pos
    cases hb : b with
    | nil => rw [hb] at hbLen_pos; simp at hbLen_pos
    | cons b0 bt => simpa [hb] using h
  have hFallback : Poly3LowerOn (fun x => evalHighToLow coeff x ≠ 0)
      (fun x => -(w * Real.log |evalHighToLow coeff x|)) ((mP : ℝ) / S) ((hP : ℝ) / S)
      (let ub := ivAbsHi (b.headD ivZero) + sumAbsHi b.tail
       let ubNat := if 0 < ub then ub.natAbs else 1
       let lubHi := (ivLogRat ubNat S).2
       (ivMul (ivNeg wIv) (lubHi, lubHi), ivZero, ivZero, ivZero)) := by
    intro u' hu' hne'
    obtain ⟨fb', hfb', hQeq'⟩ := polyShift_sound (coeff := coeff) (mP := mP) (hP := hP) (u := u')
    have hb0' : InIv (fb' 0) (b.headD ivZero) := by
      have h : InIv (fb' 0) (b.getD 0 ivZero) := hfb' 0 hbLen_pos
      cases hb : b with
      | nil => rw [hb] at hbLen_pos; simp at hbLen_pos
      | cons b0 bt => simpa [hb] using h
    have htail' : (S : ℝ) * (∑ r ∈ Finset.range b.tail.length, |fb' (r + 1) * u' ^ (r + 1)|) ≤ (sumAbsHi b.tail : ℝ) := by
      have h1 := sumAbsHi_bound b.tail (fun i => fb' (i + 1)) (fun i hi => by
        cases hb : b with
        | nil => rw [hb] at hbLen_pos; simp at hbLen_pos
        | cons b0 bt =>
          rw [hb] at hi; simp only [List.tail_cons] at hi ⊢
          have hget : InIv (fb' (i + 1)) (b.getD (i + 1) ivZero) := hfb' (i + 1) (by change i + 1 < b.length; rw [hb]; simp; omega)
          simpa [hb] using hget)
      refine (mul_le_mul_of_nonneg_left ?_ Sr_pos.le).trans h1
      refine Finset.sum_le_sum fun i _ => ?_
      rw [abs_mul, abs_pow]
      exact mul_le_of_le_one_right (abs_nonneg _) (by simpa using pow_le_pow_left₀ (abs_nonneg u') hu' (i + 1))
    have hQle : (S : ℝ) * |evalHighToLow coeff ((mP : ℝ) / S + (hP : ℝ) / S * u')| ≤
        ((ivAbsHi (b.headD ivZero) + sumAbsHi b.tail : Int) : ℝ) := by
      have hsp : evalHighToLow coeff ((mP : ℝ) / S + (hP : ℝ) / S * u') =
          fb' 0 + ∑ r ∈ Finset.range b.tail.length, fb' (r + 1) * u' ^ (r + 1) := by
        rw [hQeq']
        change ∑ r ∈ Finset.range b.length, fb' r * u' ^ r = _
        cases hb : b with
        | nil => rw [hb] at hbLen_pos; simp at hbLen_pos
        | cons b0 bt => simp only [List.length_cons, List.tail_cons, Finset.sum_range_succ', pow_zero, mul_one]; ring
      rw [hsp]
      have htri : |fb' 0 + ∑ r ∈ Finset.range b.tail.length, fb' (r + 1) * u' ^ (r + 1)| ≤
          |fb' 0| + ∑ r ∈ Finset.range b.tail.length, |fb' (r + 1) * u' ^ (r + 1)| :=
        (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
      have h0 := InIv_abs_le hb0'
      push_cast; nlinarith [mul_le_mul_of_nonneg_left htri Sr_pos.le]
    set ub := ivAbsHi (b.headD ivZero) + sumAbsHi b.tail
    set ubNat := if 0 < ub then ub.natAbs else 1
    have hub_pos : 0 < ub := by
      have hpos : 0 < (S : ℝ) * |evalHighToLow coeff ((mP : ℝ) / S + (hP : ℝ) / S * u')| :=
        mul_pos Sr_pos (abs_pos.mpr hne')
      exact_mod_cast lt_of_lt_of_le hpos hQle
    have hubNat_pos : 0 < ubNat := by dsimp [ubNat]; rw [ite_eq_left hub_pos]; omega
    have hubNat_eq : (ubNat : ℝ) = (ub : ℝ) := by
      dsimp [ubNat]; rw [ite_eq_left hub_pos]
      have hZ : (ub.natAbs : Int) = ub := by omega
      have hR := congrArg (Int.cast (R := ℝ)) hZ; rwa [Int.cast_natCast] at hR
    have hub_eq_sum : ub = sumAbsHi b := by
      dsimp only [ub]
      cases hb : b with
      | nil => rw [hb] at hbLen_pos; simp at hbLen_pos
      | cons b0 bt => simp [sumAbsHi]
    have hub_lt : ubNat < S * 2 ^ 128 := by
      dsimp [ubNat]; rw [ite_eq_left hub_pos, hub_eq_sum]; omega
    have hlog := InIv_logRat hubNat_pos S_pos hub_lt (by nlinarith)
    have hQle_ub : |evalHighToLow coeff ((mP : ℝ) / S + (hP : ℝ) / S * u')| ≤ (ubNat : ℝ) / (S : ℝ) := by
      rw [le_div_iff₀ Sr_pos, mul_comm, hubNat_eq]; exact hQle
    have hge := neg_mul_log_abs_ge_of_abs_le hw0 hne' hQle_ub
    set lubHi := (ivLogRat ubNat S).2
    have hlog_le : Real.log ((ubNat : ℝ) / S) ≤ (lubHi : ℝ) / S := by
      rw [le_div_iff₀ Sr_pos, mul_comm]; exact hlog.2
    have hfinal : -(w * ((lubHi : ℝ) / S)) ≤ -(w * Real.log |evalHighToLow coeff ((mP : ℝ) / S + (hP : ℝ) / S * u')|) := by
      have := mul_le_mul_of_nonneg_left hlog_le hw0; linarith
    refine ⟨-(w * ((lubHi : ℝ) / S)), 0, 0, 0, ?_, InIv_zero, InIv_zero, InIv_zero, by linarith⟩
    have h1 := InIv_mul (InIv_neg hw) (InIv_pt lubHi)
    dsimp [ivPt] at h1
    rwa [neg_mul] at h1
  unfold polyDeg3Lower
  dsimp only
  set b0 := b.headD ivZero
  set tailP := sumAbsHi b.tail
  set b0LoAbs : Int := if 0 < b0.1 then b0.1 else if b0.2 < 0 then -b0.2 else 0
  by_cases hmain : (decide (0 < b0LoAbs) && decide (2 * b0LoAbs > 5 * tailP)) = true
  · rw [ite_eq_left hmain]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hmain
    obtain ⟨hb0LoPos, hdom⟩ := hmain
    set posSign := decide (0 < b0.1)
    set b0Pos := if posSign then b0 else ivNeg b0
    have hb0Pos1 : 0 < b0Pos.1 := by
      dsimp [b0Pos, posSign]
      by_cases h1 : 0 < b0.1
      · simp [h1]
      · have h2 : b0.2 < 0 := by
          by_contra hc; dsimp [b0LoAbs] at hb0LoPos; simp [h1, hc] at hb0LoPos
        simp [h1, ivNeg]; change 0 < -b0.2; omega
    set sgnR : ℝ := if posSign then 1 else -1
    have hsgn_abs : ∀ z : ℝ, |sgnR * z| = |z| := fun z => by
      dsimp [sgnR]; split_ifs <;> simp
    have hb0Pos_iv : InIv (sgnR * fb 0) b0Pos := by
      dsimp [sgnR, b0Pos]; split_ifs
      · simpa using hb0_iv
      · simpa using InIv_neg hb0_iv
    have hb0_pos_r : 0 < sgnR * fb 0 := by
      have h1 : (0 : ℝ) < (b0Pos.1 : ℝ) := by exact_mod_cast hb0Pos1
      exact pos_of_mul_pos_right (lt_of_lt_of_le h1 hb0Pos_iv.1) Sr_pos.le
    have hdivB0 : ∀ (x : ℝ) (xiv : Iv), InIv x xiv →
        InIv (x / fb 0) (ivDivPos (if posSign then xiv else ivNeg xiv) b0Pos) := by
      intro x xiv hx
      have heq : x / fb 0 = (sgnR * x) / (sgnR * fb 0) := by
        dsimp [sgnR]; split_ifs <;> field_simp [hb0_pos_r.ne']
      rw [heq]
      refine InIv_divPos hb0Pos1 ?_ hb0Pos_iv
      dsimp [sgnR]; split_ifs
      · simpa using hx
      · simpa using InIv_neg hx
    let fbp : ℕ → ℝ := fun r => if r < b.length then fb r else 0
    have hfbp_iv : ∀ r, InIv (fbp r) (b.getD r ivZero) := fun r => by
      dsimp [fbp]; split_ifs with hr
      · exact hfb r hr
      · have hnil : b.getD r ivZero = ivZero := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hr), Option.getD_none]
        rw [hnil]; exact InIv_zero
    set a1R := fbp 1 / fb 0; set a2R := fbp 2 / fb 0; set a3R := fbp 3 / fb 0
    have ha1 := hdivB0 (fbp 1) (b.getD 1 ivZero) (hfbp_iv 1)
    have ha2 := hdivB0 (fbp 2) (b.getD 2 ivZero) (hfbp_iv 2)
    have ha3 := hdivB0 (fbp 3) (b.getD 3 ivZero) (hfbp_iv 3)
    set U3 : ℝ := a1R * u + a2R * u ^ 2 + a3R * u ^ 3
    set R4 : ℝ := (∑ r ∈ Finset.range (b.drop 4).length, fb (r + 4) * u ^ (r + 4)) / fb 0
    set U : ℝ := U3 + R4
    have hQ_fac : evalHighToLow coeff ((mP : ℝ) / S + (hP : ℝ) / S * u) = fb 0 * (1 + U) := by
      have hfb0_ne : fb 0 ≠ 0 := by intro h0; rw [h0, mul_zero] at hb0_pos_r; exact lt_irrefl 0 hb0_pos_r
      rw [hQeq]
      have hsplit4 : ∑ r ∈ Finset.range b.length, fb r * u ^ r =
          fb 0 + fbp 1 * u + fbp 2 * u ^ 2 + fbp 3 * u ^ 3 +
            ∑ r ∈ Finset.range (b.drop 4).length, fb (r + 4) * u ^ (r + 4) := by
        have hlen4 : (b.drop 4).length = b.length - 4 := List.length_drop
        rw [hlen4]
        by_cases h4 : 4 ≤ b.length
        · have hsum := Finset.sum_range_add (fun r => fb r * u ^ r) 4 (b.length - 4)
          rw [Nat.add_sub_cancel' h4] at hsum
          rw [hsum]
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, fbp,
            show 1 < b.length by omega, show 2 < b.length by omega, show 3 < b.length by omega, ↓reduceIte]
          have hsh : ∑ x ∈ Finset.range (b.length - 4), fb (4 + x) * u ^ (4 + x) =
              ∑ x ∈ Finset.range (b.length - 4), fb (x + 4) * u ^ (x + 4) :=
            Finset.sum_congr rfl fun x _ => by rw [Nat.add_comm]
          rw [hsh]; ring
        · have hsub0 : b.length - 4 = 0 := by omega
          rw [hsub0, Finset.range_zero, Finset.sum_empty, add_zero]
          have hcases : b.length = 1 ∨ b.length = 2 ∨ b.length = 3 := by omega
          rcases hcases with h1 | h2 | h3
          · simp [fbp, h1]
          · simp [fbp, h2, Finset.sum_range_succ]
          · simp [fbp, h3, Finset.sum_range_succ]
      rw [hsplit4]
      dsimp [U, U3, R4, a1R, a2R, a3R]
      field_simp [hfb0_ne]
      ring
    set a1 := ivDivPos (if posSign then b.getD 1 ivZero else ivNeg (b.getD 1 ivZero)) b0Pos
    set a2 := ivDivPos (if posSign then b.getD 2 ivZero else ivNeg (b.getD 2 ivZero)) b0Pos
    set a3 := ivDivPos (if posSign then b.getD 3 ivZero else ivNeg (b.getD 3 ivZero)) b0Pos
    set rem4Hi := sumRem4 b0Pos.1.natAbs (b.drop 4)
    set rho3Hi := ivAbsHi a1 + ivAbsHi a2 + ivAbsHi a3
    set rhoHi := rho3Hi + rem4Hi
    by_cases hrho : rhoHi < SI
    · rw [ite_eq_left hrho]
      have hU3_le : |U3| ≤ (rho3Hi : ℝ) / S := by
        have hu1 : |u| ≤ 1 := hu
        have hu2 : |u ^ 2| ≤ 1 := by rw [abs_pow]; simpa using pow_le_pow_left₀ (abs_nonneg u) hu 2
        have hu3 : |u ^ 3| ≤ 1 := by rw [abs_pow]; simpa using pow_le_pow_left₀ (abs_nonneg u) hu 3
        have htri : |U3| ≤ |a1R| + |a2R| + |a3R| := by
          calc |a1R * u + a2R * u ^ 2 + a3R * u ^ 3|
              ≤ |a1R * u + a2R * u ^ 2| + |a3R * u ^ 3| := abs_add_le _ _
            _ ≤ |a1R * u| + |a2R * u ^ 2| + |a3R * u ^ 3| := add_le_add (abs_add_le _ _) le_rfl
            _ = |a1R| * |u| + |a2R| * |u ^ 2| + |a3R| * |u ^ 3| := by rw [abs_mul, abs_mul, abs_mul]
            _ ≤ |a1R| + |a2R| + |a3R| := by
                linarith [mul_le_of_le_one_right (abs_nonneg a1R) hu1,
                          mul_le_of_le_one_right (abs_nonneg a2R) hu2,
                          mul_le_of_le_one_right (abs_nonneg a3R) hu3]
        rw [le_div_iff₀ Sr_pos, mul_comm]
        have h1 := InIv_abs_le ha1; have h2 := InIv_abs_le ha2; have h3 := InIv_abs_le ha3
        dsimp [rho3Hi]; push_cast; linarith [mul_le_mul_of_nonneg_left htri Sr_pos.le]
      have hR4_le : |R4| ≤ (rem4Hi : ℝ) / S := by
        have hb0Nat_pos : 0 < b0Pos.1.natAbs := by omega
        have hb0Nat_eq : (b0Pos.1.natAbs : ℝ) = (b0Pos.1 : ℝ) := by
          have hZ : (b0Pos.1.natAbs : Int) = b0Pos.1 := by omega
          have hR := congrArg (Int.cast (R := ℝ)) hZ; rwa [Int.cast_natCast] at hR
        have hfb0_abs : (b0Pos.1.natAbs : ℝ) ≤ (S : ℝ) * |fb 0| := by
          rw [hb0Nat_eq, ← hsgn_abs (fb 0), abs_of_pos hb0_pos_r]; exact hb0Pos_iv.1
        have hsum_le : |R4| ≤ ∑ r ∈ Finset.range (b.drop 4).length, (S : ℝ) * |fb (r + 4)| / (b0Pos.1.natAbs : ℝ) := by
          dsimp [R4]
          rw [abs_div]
          refine (div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)).trans ?_
          rw [Finset.sum_div]
          refine Finset.sum_le_sum fun r _ => ?_
          rw [abs_mul, abs_pow]
          have hup : |u| ^ (r + 4) ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg u) hu (r + 4)
          have hnum : |fb (r + 4)| * |u| ^ (r + 4) ≤ |fb (r + 4)| := mul_le_of_le_one_right (abs_nonneg _) hup
          have hfb0_pos : 0 < |fb 0| := by rw [← hsgn_abs (fb 0), abs_of_pos hb0_pos_r]; exact hb0_pos_r
          have h1 : |fb (r + 4)| / |fb 0| = ((S : ℝ) * |fb (r + 4)|) / ((S : ℝ) * |fb 0|) := by
            field_simp [Sr_pos.ne', hfb0_pos.ne']
          exact (div_le_div_of_nonneg_right hnum hfb0_pos.le).trans
            (by rw [h1]; exact div_le_div_of_nonneg_left (mul_nonneg Sr_pos.le (abs_nonneg _)) (by exact_mod_cast hb0Nat_pos) hfb0_abs)
        have hbd := sumRem4_bound hb0Nat_pos (b.drop 4) (fun r => fb (r + 4)) (fun r hr => by
          rw [List.length_drop] at hr
          have hget : (b.drop 4).getD r ivZero = b.getD (r + 4) ivZero := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_comm 4 r]
          rw [hget]; exact hfb (r + 4) (by omega))
        rw [le_div_iff₀ Sr_pos, mul_comm]
        exact (mul_le_mul_of_nonneg_left hsum_le Sr_pos.le).trans hbd
      have hrem4_0 : 0 ≤ (rem4Hi : ℝ) / S := le_trans (abs_nonneg R4) hR4_le
      have hrho3_0 : 0 ≤ (rho3Hi : ℝ) / S := le_trans (abs_nonneg U3) hU3_le
      have hrho_lt1 : (rhoHi : ℝ) / S < 1 := by
        rw [div_lt_one Sr_pos]
        have : (rhoHi : ℝ) < (SI : ℝ) := by exact_mod_cast hrho
        rwa [SI_cast] at this
      have hrho3_lt1 : (rho3Hi : ℝ) / S < 1 := by
        have : (rhoHi : ℝ) / S = (rho3Hi : ℝ) / S + (rem4Hi : ℝ) / S := by dsimp [rhoHi]; push_cast; ring
        linarith
      have h1U3 : 0 < 1 + U3 := by linarith [(abs_lt.mp (lt_of_le_of_lt hU3_le hrho3_lt1)).1]
      have h1U : 0 < 1 + U := by
        have : |U| ≤ (rhoHi : ℝ) / S := by
          have hsum : (rhoHi : ℝ) / S = (rho3Hi : ℝ) / S + (rem4Hi : ℝ) / S := by dsimp [rhoHi]; push_cast; ring
          exact (abs_add_le U3 R4).trans (by linarith)
        linarith [(abs_lt.mp (lt_of_le_of_lt this hrho_lt1)).1]
      have hlog_shift : Real.log (1 + U) - Real.log (1 + U3) ≤ ((rem4Hi : ℝ) / S) / (1 - (rhoHi : ℝ) / S) := by
        have hratio : (1 + U) / (1 + U3) = 1 + R4 / (1 + U3) := by field_simp [h1U3.ne']; dsimp [U]; ring
        rw [← Real.log_div h1U.ne' h1U3.ne', hratio]
        have hle_lin := Real.log_le_sub_one_of_pos (show 0 < 1 + R4 / (1 + U3) by rw [← hratio]; exact div_pos h1U h1U3)
        have h1U3_lo : 1 - (rhoHi : ℝ) / S ≤ 1 + U3 := by
          have : (rhoHi : ℝ) / S = (rho3Hi : ℝ) / S + (rem4Hi : ℝ) / S := by dsimp [rhoHi]; push_cast; ring
          linarith [(abs_le.mp hU3_le).1]
        have h1mr : 0 < 1 - (rhoHi : ℝ) / S := by linarith
        have hr4_div : R4 / (1 + U3) ≤ ((rem4Hi : ℝ) / S) / (1 - (rhoHi : ℝ) / S) := by
          calc R4 / (1 + U3) ≤ |R4| / (1 + U3) := div_le_div_of_nonneg_right (le_abs_self R4) h1U3.le
            _ ≤ ((rem4Hi : ℝ) / S) / (1 + U3) := div_le_div_of_nonneg_right hR4_le h1U3.le
            _ ≤ ((rem4Hi : ℝ) / S) / (1 - (rhoHi : ℝ) / S) := div_le_div_of_nonneg_left hrem4_0 h1mr h1U3_lo
        linarith
      have hlog3 := log_one_add_deg3_upper hrho3_0 hrho3_lt1 hU3_le
      set p1R := a1R
      set p2R := a2R - a1R ^ 2 / 2
      set p3R := a3R - a1R * a2R + a1R ^ 3 / 3
      have hU3_exp : U3 - U3 ^ 2 / 2 + U3 ^ 3 / 3 - (p1R * u + p2R * u ^ 2 + p3R * u ^ 3) =
          -(2 * a1R * a3R * u ^ 4 + a2R ^ 2 * u ^ 4 + 2 * a2R * a3R * u ^ 5 + a3R ^ 2 * u ^ 6) / 2 +
          (U3 ^ 3 - (a1R * u) ^ 3) / 3 := by
        dsimp [U3, p1R, p2R, p3R]; ring
      have hu_p : ∀ k : ℕ, |u ^ k| ≤ 1 := fun k => by rw [abs_pow]; simpa using pow_le_pow_left₀ (abs_nonneg u) hu k
      have ha1h := InIv_abs_le ha1; have ha2h := InIv_abs_le ha2; have ha3h := InIv_abs_le ha3
      have hu2_le : |-(2 * a1R * a3R * u ^ 4 + a2R ^ 2 * u ^ 4 + 2 * a2R * a3R * u ^ 5 + a3R ^ 2 * u ^ 6) / 2| ≤
          (cdiv (2 * cshrS (ivAbsHi a1 * ivAbsHi a3) + cshrS (ivAbsHi a2 * ivAbsHi a2) +
                 2 * cshrS (ivAbsHi a2 * ivAbsHi a3) + cshrS (ivAbsHi a3 * ivAbsHi a3)) 2 : ℝ) / S := by
        have hmul_le : ∀ (x y : ℝ) (xh yh : Int), (S : ℝ) * |x| ≤ (xh : ℝ) → (S : ℝ) * |y| ≤ (yh : ℝ) →
            (S : ℝ) * (|x| * |y|) ≤ (cshrS (xh * yh) : ℝ) := by
          intro x y xh yh hx hy
          refine le_trans ?_ (le_cshrS _)
          rw [le_div_iff₀ Sr_pos, Int.cast_mul]
          have : (S : ℝ) * (|x| * |y|) * (S : ℝ) = ((S : ℝ) * |x|) * ((S : ℝ) * |y|) := by ring
          rw [this]; exact mul_le_mul hx hy (mul_nonneg Sr_pos.le (abs_nonneg y)) (le_trans (mul_nonneg Sr_pos.le (abs_nonneg x)) hx)
        have h13 := hmul_le a1R a3R (ivAbsHi a1) (ivAbsHi a3) ha1h ha3h
        have h22 := hmul_le a2R a2R (ivAbsHi a2) (ivAbsHi a2) ha2h ha2h
        have h23 := hmul_le a2R a3R (ivAbsHi a2) (ivAbsHi a3) ha2h ha3h
        have h33 := hmul_le a3R a3R (ivAbsHi a3) (ivAbsHi a3) ha3h ha3h
        have htri : |2 * a1R * a3R * u ^ 4 + a2R ^ 2 * u ^ 4 + 2 * a2R * a3R * u ^ 5 + a3R ^ 2 * u ^ 6| ≤
            2 * (|a1R| * |a3R|) + |a2R| * |a2R| + 2 * (|a2R| * |a3R|) + |a3R| * |a3R| := by
          have ht1 : |2 * a1R * a3R * u ^ 4| ≤ 2 * (|a1R| * |a3R|) := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_assoc 2, mul_assoc 2]
            exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (mul_nonneg (abs_nonneg a1R) (abs_nonneg a3R)) (hu_p 4)) (by norm_num)
          have ht2 : |a2R ^ 2 * u ^ 4| ≤ |a2R| * |a2R| := by
            rw [abs_mul, abs_pow, sq]; exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg a2R) (abs_nonneg a2R)) (hu_p 4)
          have ht3 : |2 * a2R * a3R * u ^ 5| ≤ 2 * (|a2R| * |a3R|) := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_assoc 2, mul_assoc 2]
            exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (mul_nonneg (abs_nonneg a2R) (abs_nonneg a3R)) (hu_p 5)) (by norm_num)
          have ht4 : |a3R ^ 2 * u ^ 6| ≤ |a3R| * |a3R| := by
            rw [abs_mul, abs_pow, sq]; exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg a3R) (abs_nonneg a3R)) (hu_p 6)
          have ha1 := abs_add_le (2 * a1R * a3R * u ^ 4 + a2R ^ 2 * u ^ 4 + 2 * a2R * a3R * u ^ 5) (a3R ^ 2 * u ^ 6)
          have ha2 := abs_add_le (2 * a1R * a3R * u ^ 4 + a2R ^ 2 * u ^ 4) (2 * a2R * a3R * u ^ 5)
          have ha3 := abs_add_le (2 * a1R * a3R * u ^ 4) (a2R ^ 2 * u ^ 4)
          linarith
        rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), le_div_iff₀ Sr_pos, mul_comm, mul_div_assoc']
        refine (div_le_div_of_nonneg_right ?_ (by norm_num)).trans (le_cdiv (by decide))
        push_cast; linarith [mul_le_mul_of_nonneg_left htri Sr_pos.le]
      have hmul_cshr : ∀ (x y : ℝ) (xh yh : Int), 0 ≤ x → 0 ≤ y → (S : ℝ) * x ≤ (xh : ℝ) → (S : ℝ) * y ≤ (yh : ℝ) →
          (S : ℝ) * (x * y) ≤ (cshrS (xh * yh) : ℝ) := by
        intro x y xh yh hx0 hy0 hx hy
        refine le_trans ?_ (le_cshrS _)
        rw [le_div_iff₀ Sr_pos, Int.cast_mul]
        have : (S : ℝ) * (x * y) * (S : ℝ) = ((S : ℝ) * x) * ((S : ℝ) * y) := by ring
        rw [this]; exact mul_le_mul hx hy (mul_nonneg Sr_pos.le hy0) (le_trans (mul_nonneg Sr_pos.le hx0) hx)
      set d23 := ivAbsHi a2 + ivAbsHi a3
      set r3_2 := cshrS (rho3Hi * rho3Hi)
      set u3Rem := cdiv (cshrS (d23 * (r3_2 + cshrS (rho3Hi * ivAbsHi a1) + cshrS (ivAbsHi a1 * ivAbsHi a1)))) 3
      have hu3_le : |(U3 ^ 3 - (a1R * u) ^ 3) / 3| ≤ (u3Rem : ℝ) / S := by
        have hdiff : |U3 - a1R * u| ≤ (d23 : ℝ) / S := by
          have h1 : U3 - a1R * u = a2R * u ^ 2 + a3R * u ^ 3 := by dsimp [U3]; ring
          rw [h1, le_div_iff₀ Sr_pos, mul_comm]
          have htri : |a2R * u ^ 2 + a3R * u ^ 3| ≤ |a2R| + |a3R| := by
            calc |a2R * u ^ 2 + a3R * u ^ 3| ≤ |a2R * u ^ 2| + |a3R * u ^ 3| := abs_add_le _ _
              _ = |a2R| * |u ^ 2| + |a3R| * |u ^ 3| := by rw [abs_mul, abs_mul]
              _ ≤ |a2R| + |a3R| := by
                  linarith [mul_le_of_le_one_right (abs_nonneg a2R) (hu_p 2),
                            mul_le_of_le_one_right (abs_nonneg a3R) (hu_p 3)]
          dsimp [d23]; push_cast; linarith [mul_le_mul_of_nonneg_left htri Sr_pos.le]
        have ha1u_le : |a1R * u| ≤ (ivAbsHi a1 : ℝ) / S := by
          rw [abs_mul, le_div_iff₀ Sr_pos, mul_comm]
          exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg a1R) hu) Sr_pos.le).trans ha1h
        have hfac : U3 ^ 3 - (a1R * u) ^ 3 = (U3 - a1R * u) * (U3 ^ 2 + U3 * (a1R * u) + (a1R * u) ^ 2) := by ring
        have hquad : |U3 ^ 2 + U3 * (a1R * u) + (a1R * u) ^ 2| ≤
            ((rho3Hi : ℝ) / S) * ((rho3Hi : ℝ) / S) + ((rho3Hi : ℝ) / S) * ((ivAbsHi a1 : ℝ) / S) +
            ((ivAbsHi a1 : ℝ) / S) * ((ivAbsHi a1 : ℝ) / S) := by
          have ht1 : |U3 ^ 2| ≤ ((rho3Hi : ℝ) / S) * ((rho3Hi : ℝ) / S) := by
            rw [abs_pow, sq]; exact mul_le_mul hU3_le hU3_le (abs_nonneg U3) hrho3_0
          have ht2 : |U3 * (a1R * u)| ≤ ((rho3Hi : ℝ) / S) * ((ivAbsHi a1 : ℝ) / S) := by
            rw [abs_mul]; exact mul_le_mul hU3_le ha1u_le (abs_nonneg _) hrho3_0
          have ht3 : |(a1R * u) ^ 2| ≤ ((ivAbsHi a1 : ℝ) / S) * ((ivAbsHi a1 : ℝ) / S) := by
            rw [abs_pow, sq]; exact mul_le_mul ha1u_le ha1u_le (abs_nonneg _) (le_trans (abs_nonneg _) ha1u_le)
          have ha1 := abs_add_le (U3 ^ 2 + U3 * (a1R * u)) ((a1R * u) ^ 2)
          have ha2 := abs_add_le (U3 ^ 2) (U3 * (a1R * u))
          linarith
        have hquadS : (S : ℝ) * |U3 ^ 2 + U3 * (a1R * u) + (a1R * u) ^ 2| ≤
            ((r3_2 + cshrS (rho3Hi * ivAbsHi a1) + cshrS (ivAbsHi a1 * ivAbsHi a1) : Int) : ℝ) := by
          have ha1_0 : 0 ≤ (ivAbsHi a1 : ℝ) / S := le_trans (abs_nonneg _) ha1u_le
          have hs1 := hmul_cshr ((rho3Hi : ℝ) / S) ((rho3Hi : ℝ) / S) rho3Hi rho3Hi hrho3_0 hrho3_0
            (by rw [mul_div_cancel₀ _ Sr_pos.ne']) (by rw [mul_div_cancel₀ _ Sr_pos.ne'])
          have hs2 := hmul_cshr ((rho3Hi : ℝ) / S) ((ivAbsHi a1 : ℝ) / S) rho3Hi (ivAbsHi a1) hrho3_0 ha1_0
            (by rw [mul_div_cancel₀ _ Sr_pos.ne']) (by rw [mul_div_cancel₀ _ Sr_pos.ne'])
          have hs3 := hmul_cshr ((ivAbsHi a1 : ℝ) / S) ((ivAbsHi a1 : ℝ) / S) (ivAbsHi a1) (ivAbsHi a1) ha1_0 ha1_0
            (by rw [mul_div_cancel₀ _ Sr_pos.ne']) (by rw [mul_div_cancel₀ _ Sr_pos.ne'])
          push_cast; linarith [mul_le_mul_of_nonneg_left hquad Sr_pos.le]
        have hprodS : (S : ℝ) * |U3 ^ 3 - (a1R * u) ^ 3| ≤
            (cshrS (d23 * (r3_2 + cshrS (rho3Hi * ivAbsHi a1) + cshrS (ivAbsHi a1 * ivAbsHi a1))) : ℝ) := by
          rw [hfac, abs_mul]
          exact hmul_cshr |U3 - a1R * u| |U3 ^ 2 + U3 * (a1R * u) + (a1R * u) ^ 2|
            d23 (r3_2 + cshrS (rho3Hi * ivAbsHi a1) + cshrS (ivAbsHi a1 * ivAbsHi a1))
            (abs_nonneg _) (abs_nonneg _) (by rw [le_div_iff₀ Sr_pos, mul_comm] at hdiff; exact hdiff) hquadS
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3), le_div_iff₀ Sr_pos, mul_comm, mul_div_assoc']
        exact (div_le_div_of_nonneg_right hprodS (by norm_num)).trans (le_cdiv (by decide))
      set r3_3 := cshrS (r3_2 * rho3Hi)
      set r3_4 := cshrS (r3_3 * rho3Hi)
      set tLog3 := cdiv (r3_4 * SI) (4 * (SI - rho3Hi).natAbs)
      set tRem4 := if 0 < rem4Hi then cdiv (rem4Hi * SI) (SI - rhoHi).natAbs else 0
      have htLog3_le : ((rho3Hi : ℝ) / S) ^ 4 / (4 * (1 - (rho3Hi : ℝ) / S)) ≤ (tLog3 : ℝ) / S := by
        have h1m_pos : 0 < (SI - rho3Hi).natAbs := by
          have h1 : (rho3Hi : ℝ) < (SI : ℝ) := by rw [SI_cast]; exact (div_lt_one Sr_pos).mp hrho3_lt1
          have h2 : rho3Hi < SI := by exact_mod_cast h1
          omega
        have h1m_eq : ((SI - rho3Hi).natAbs : ℝ) = (S : ℝ) * (1 - (rho3Hi : ℝ) / S) := by
          have h1 : (rho3Hi : ℝ) < (SI : ℝ) := by rw [SI_cast]; exact (div_lt_one Sr_pos).mp hrho3_lt1
          have h2 : rho3Hi < SI := by exact_mod_cast h1
          have hZ : ((SI - rho3Hi).natAbs : Int) = SI - rho3Hi := by omega
          have hR := congrArg (Int.cast (R := ℝ)) hZ
          rw [Int.cast_natCast, Int.cast_sub, SI_cast] at hR; field_simp [Sr_pos.ne']; linarith
        have hr2 := hmul_cshr ((rho3Hi : ℝ) / S) ((rho3Hi : ℝ) / S) rho3Hi rho3Hi hrho3_0 hrho3_0
          (by rw [mul_div_cancel₀ _ Sr_pos.ne']) (by rw [mul_div_cancel₀ _ Sr_pos.ne'])
        have hr3 := hmul_cshr (((rho3Hi : ℝ) / S) * ((rho3Hi : ℝ) / S)) ((rho3Hi : ℝ) / S) r3_2 rho3Hi
          (mul_nonneg hrho3_0 hrho3_0) hrho3_0 hr2 (by rw [mul_div_cancel₀ _ Sr_pos.ne'])
        have hr4 := hmul_cshr (((rho3Hi : ℝ) / S) * ((rho3Hi : ℝ) / S) * ((rho3Hi : ℝ) / S)) ((rho3Hi : ℝ) / S) r3_3 rho3Hi
          (by positivity) hrho3_0 hr3 (by rw [mul_div_cancel₀ _ Sr_pos.ne'])
        rw [le_div_iff₀ Sr_pos, mul_comm]
        refine le_trans ?_ (le_cdiv (Nat.mul_pos (by decide : 0 < 4) h1m_pos))
        push_cast; rw [SI_cast, h1m_eq]
        have hlhs : (S : ℝ) * (((rho3Hi : ℝ) / S) ^ 4 / (4 * (1 - (rho3Hi : ℝ) / S))) =
            ((S : ℝ) * (((rho3Hi : ℝ) / S) * ((rho3Hi : ℝ) / S) * ((rho3Hi : ℝ) / S) * ((rho3Hi : ℝ) / S)) * (S : ℝ)) /
            (4 * ((S : ℝ) * (1 - (rho3Hi : ℝ) / S))) := by
          field_simp [Sr_pos.ne', (show (1 : ℝ) - (rho3Hi : ℝ) / S ≠ 0 by linarith)]
        rw [hlhs]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hr4 Sr_pos.le) (mul_nonneg (by norm_num) (mul_nonneg Sr_pos.le (by linarith)))
      have htRem4_le : ((rem4Hi : ℝ) / S) / (1 - (rhoHi : ℝ) / S) ≤ (tRem4 : ℝ) / S := by
        dsimp [tRem4]; split_ifs with hrem_pos
        · have h1m_pos : 0 < (SI - rhoHi).natAbs := by omega
          have h1m_eq : ((SI - rhoHi).natAbs : ℝ) = (S : ℝ) * (1 - (rhoHi : ℝ) / S) := by
            have hZ : ((SI - rhoHi).natAbs : Int) = SI - rhoHi := by omega
            have hR := congrArg (Int.cast (R := ℝ)) hZ
            rw [Int.cast_natCast, Int.cast_sub, SI_cast] at hR; field_simp [Sr_pos.ne']; linarith
          rw [le_div_iff₀ Sr_pos, mul_comm]
          refine le_trans ?_ (le_cdiv h1m_pos)
          push_cast; rw [SI_cast, h1m_eq]
          field_simp [Sr_pos.ne', (show (1 : ℝ) - (rhoHi : ℝ) / S ≠ 0 by linarith)]; exact le_rfl
        · have hrem0 : rem4Hi = 0 := by
            have : (0 : ℝ) ≤ (rem4Hi : ℝ) := by exact (div_nonneg_iff.mp hrem4_0).elim (fun h => h.1) (fun h => by linarith [Sr_pos])
            have : (0 : Int) ≤ rem4Hi := by exact_mod_cast this
            omega
          simp [hrem0]
      have hb0Pos2_pos : 0 < b0Pos.2.natAbs := by
        have hle : b0Pos.1 ≤ b0Pos.2 := by
          have : (b0Pos.1 : ℝ) ≤ (b0Pos.2 : ℝ) := hb0Pos_iv.1.trans hb0Pos_iv.2
          exact_mod_cast this
        omega
      have hb0Pos2_bnd : b0Pos.2.natAbs < S * 2 ^ 128 := by
        have h1 : b0Pos.2 ≤ ivAbsHi b0 := by
          dsimp [b0Pos, ivAbsHi, ivNeg]; split_ifs
          · exact le_max_right _ _
          · exact le_max_left _ _
        have h2 : b0Pos.2.natAbs ≤ (ivAbsHi b0).natAbs := by
          have hle : b0Pos.1 ≤ b0Pos.2 := by exact_mod_cast (hb0Pos_iv.1.trans hb0Pos_iv.2)
          omega
        have h3 : (ivAbsHi b0).natAbs ≤ b.foldl (fun a x => a + (ivAbsHi x).natAbs) 0 := by
          cases hb : b with
          | nil => rw [hb] at hbLen_pos; simp at hbLen_pos
          | cons x xs =>
            have hgen : ∀ (l : List Iv) (acc : Nat), acc ≤ l.foldl (fun a y => a + (ivAbsHi y).natAbs) acc := by
              intro l; induction l with
              | nil => intro acc; exact le_rfl
              | cons y ys ih => intro acc; exact (Nat.le_add_right _ _).trans (ih _)
            simpa [b0, hb] using hgen xs (ivAbsHi x).natAbs
        omega
      have hlogb0 := InIv_logRat hb0Pos2_pos S_pos hb0Pos2_bnd (hS128.trans (Nat.le_mul_of_pos_left _ hb0Pos2_pos))
      have hfb0_le_b02 : |fb 0| ≤ (b0Pos.2.natAbs : ℝ) / S := by
        rw [← hsgn_abs (fb 0), abs_of_pos hb0_pos_r, le_div_iff₀ Sr_pos, mul_comm]
        have hle : b0Pos.1 ≤ b0Pos.2 := by exact_mod_cast (hb0Pos_iv.1.trans hb0Pos_iv.2)
        have hnat : (b0Pos.2.natAbs : ℝ) = (b0Pos.2 : ℝ) := by
          have hZ : (b0Pos.2.natAbs : Int) = b0Pos.2 := by omega
          have hR := congrArg (Int.cast (R := ℝ)) hZ; rwa [Int.cast_natCast] at hR
        rw [hnat]; exact hb0Pos_iv.2
      have hlog_fb0_le : Real.log |fb 0| ≤ ((ivLogRat b0Pos.2.natAbs S).2 : ℝ) / S := by
        have hfb0_pos : 0 < |fb 0| := by rw [← hsgn_abs (fb 0), abs_of_pos hb0_pos_r]; exact hb0_pos_r
        have h1 : Real.log |fb 0| ≤ Real.log ((b0Pos.2.natAbs : ℝ) / S) := Real.log_le_log hfb0_pos hfb0_le_b02
        have h2 : Real.log ((b0Pos.2.natAbs : ℝ) / S) ≤ ((ivLogRat b0Pos.2.natAbs S).2 : ℝ) / S := by
          rw [le_div_iff₀ Sr_pos, mul_comm]; exact hlogb0.2
        exact h1.trans h2
      set u2Rem := cdiv (2 * cshrS (ivAbsHi a1 * ivAbsHi a3) + cshrS (ivAbsHi a2 * ivAbsHi a2) +
                         2 * cshrS (ivAbsHi a2 * ivAbsHi a3) + cshrS (ivAbsHi a3 * ivAbsHi a3)) 2
      set p0Hi := (ivLogRat b0Pos.2.natAbs S).2 + u2Rem + u3Rem + tLog3 + tRem4
      have hlogQ_le : Real.log |evalHighToLow coeff ((mP : ℝ) / S + (hP : ℝ) / S * u)| ≤
          (p0Hi : ℝ) / S + p1R * u + p2R * u ^ 2 + p3R * u ^ 3 := by
        have hfb0_ne : fb 0 ≠ 0 := by intro h0; rw [h0, mul_zero] at hb0_pos_r; exact lt_irrefl 0 hb0_pos_r
        rw [hQ_fac, abs_mul, abs_of_pos h1U, Real.log_mul (abs_ne_zero.mpr hfb0_ne) h1U.ne']
        have hu2_r := (abs_le.mp hu2_le).2
        have hu3_r := (abs_le.mp hu3_le).2
        dsimp [p0Hi]; push_cast
        have hsum_div : ((ivLogRat b0Pos.2.natAbs S).2 + u2Rem + u3Rem + tLog3 + tRem4 : ℝ) / S =
            ((ivLogRat b0Pos.2.natAbs S).2 : ℝ) / S + (u2Rem : ℝ) / S + (u3Rem : ℝ) / S + (tLog3 : ℝ) / S + (tRem4 : ℝ) / S := by ring
        rw [hsum_div]; linarith
      have hp1_iv : InIv p1R a1 := ha1
      have hp2_iv : InIv p2R (ivSub a2 (ivScalePos (ivMul a1 a1) 1 2)) := by
        have h := InIv_sub ha2 (InIv_scalePos (num := 1) (den := 2) (by decide) (InIv_mul ha1 ha1))
        convert h using 1; dsimp [p2R]; ring
      have hp3_iv : InIv p3R (ivAdd (ivSub a3 (ivMul a1 a2)) (ivScalePos (ivMul (ivMul a1 a1) a1) 1 3)) := by
        have h := InIv_add (InIv_sub ha3 (InIv_mul ha1 ha2))
          (InIv_scalePos (num := 1) (den := 3) (by decide) (InIv_mul (InIv_mul ha1 ha1) ha1))
        convert h using 1; dsimp [p3R]; ring
      have hp0_iv := InIv_mul (InIv_neg hw) (InIv_pt p0Hi)
      dsimp [ivPt] at hp0_iv
      refine ⟨(-w) * ((p0Hi : ℝ) / S), (-w) * p1R, (-w) * p2R, (-w) * p3R,
        hp0_iv, InIv_mul (InIv_neg hw) hp1_iv,
        InIv_mul (InIv_neg hw) hp2_iv, InIv_mul (InIv_neg hw) hp3_iv, ?_⟩
      have hmul := mul_le_mul_of_nonneg_left hlogQ_le hw0
      linarith
    · rw [ite_eq_right hrho]
      exact hFallback u hu hne
  · rw [ite_eq_right hmain]
    exact hFallback u hu hne

end Trace86.Fmm

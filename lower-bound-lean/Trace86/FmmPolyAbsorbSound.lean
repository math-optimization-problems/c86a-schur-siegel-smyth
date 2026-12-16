module

public import Trace86.FmmPolyAbsorb
public import Trace86.FmmKronSound2
public import Trace86.FmmPanelSound4
import Trace86.FmmPanelSound5

@[expose] public section

open Real AuxCore

namespace Trace86.Fmm

private theorem suffixSums_spec {xs : List ℤ} (hLen : xs.length = 15) :
    (suffixSums xs).length = 14 ∧
    ∀ j < 14, (suffixSums xs).getD j 0 = ∑ i ∈ Finset.Ico (j + 1) 15, xs.getD i 0 := by
  cases xs with
  | nil => simp at hLen
  | cons x0 rest =>
    have hrest : rest.length = 14 := by simp at hLen; omega
    unfold suffixSums; dsimp only
    have hp := prefixSums_spec rest.reverse
    have hrl : rest.reverse.length = 14 := by simp [hrest]
    refine ⟨by rw [List.length_reverse, hp.1, hrl], fun j hj => ?_⟩
    have hrevGet : (prefixSums rest.reverse).reverse.getD j 0 = (prefixSums rest.reverse).getD (13 - j) 0 := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_reverse (by rw [hp.1, hrl]; exact hj), hp.1, hrl]
    rw [hrevGet, hp.2 (13 - j) (by omega)]
    refine Finset.sum_bij (fun t _ => 14 - t) ?_ ?_ ?_ ?_
    · intro t ht; rw [Finset.mem_range] at ht; rw [Finset.mem_Ico]; omega
    · intro t1 ht1 t2 ht2 heq; rw [Finset.mem_range] at ht1 ht2; omega
    · intro i hi; rw [Finset.mem_Ico] at hi; exact ⟨14 - i, Finset.mem_range.mpr (by omega), by omega⟩
    · intro t ht
      rw [Finset.mem_range] at ht
      have hr : rest.reverse.getD t 0 = rest.getD (13 - t) 0 := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_reverse (by rw [hrest]; omega : t < rest.length), hrest]
      rw [hr]
      have hsub : 14 - t = (13 - t) + 1 := by omega
      rw [hsub]; simp

private theorem biased_conv_unbias_suffix {j : ℕ} (hj : j < 14) {M : ℕ}
    {as bs : List ℤ} (ha : as.length = 15) (hb : bs.length = 15)
    (haB : ∀ i < 15, 0 ≤ as.getD i 0 + (M : ℤ))
    (hbB : ∀ i < 15, 0 ≤ bs.getD i 0 + (M : ℤ)) :
    (natConvCoeff (as.map fun x => (x + (M : ℤ)).toNat) (bs.map fun x => (x + (M : ℤ)).toNat) (15 + j) : ℤ)
      - (M : ℤ) * (∑ i ∈ Finset.Ico (j + 1) 15, as.getD i 0)
      - (M : ℤ) * (∑ i ∈ Finset.Ico (j + 1) 15, bs.getD i 0)
      - (((14 - j) * (M * M) : ℕ) : ℤ) =
    ∑ i ∈ Finset.Ico (j + 1) 15, as.getD i 0 * bs.getD (15 + j - i) 0 := by
  have hma : (as.map fun x => (x + (M : ℤ)).toNat).length = 15 := by simp [ha]
  have hmb : (bs.map fun x => (x + (M : ℤ)).toNat).length = 15 := by simp [hb]
  rw [natConvCoeff_suffix hma hmb (by omega) (by omega), show 15 + j + 1 - 15 = j + 1 by omega, Nat.cast_sum]
  have hterm : ∀ i ∈ Finset.Ico (j + 1) 15,
      (((as.map fun x => (x + (M : ℤ)).toNat).getD i 0 *
        (bs.map fun x => (x + (M : ℤ)).toNat).getD (15 + j - i) 0 : ℕ) : ℤ) =
      as.getD i 0 * bs.getD (15 + j - i) 0 + (M : ℤ) * as.getD i 0 +
        (M : ℤ) * bs.getD (15 + j - i) 0 + (M : ℤ) * (M : ℤ) := by
    intro i hi
    have hi' := Finset.mem_Ico.mp hi
    have hga : ((as.map fun x => (x + (M : ℤ)).toNat).getD i 0 : ℤ) = as.getD i 0 + (M : ℤ) := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem (by omega : i < as.length), Option.map_some, Option.getD_some]
      have h0 := haB i hi'.2
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < as.length), Option.getD_some] at h0
      exact Int.toNat_of_nonneg h0
    have hgb : ((bs.map fun x => (x + (M : ℤ)).toNat).getD (15 + j - i) 0 : ℤ) = bs.getD (15 + j - i) 0 + (M : ℤ) := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem (by omega : 15 + j - i < bs.length), Option.map_some, Option.getD_some]
      have h0 := hbB (15 + j - i) (by omega)
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : 15 + j - i < bs.length), Option.getD_some] at h0
      exact Int.toNat_of_nonneg h0
    rw [Nat.cast_mul, hga, hgb]; ring
  rw [Finset.sum_congr rfl hterm]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  have hrevB : ∑ i ∈ Finset.Ico (j + 1) 15, bs.getD (15 + j - i) 0 = ∑ i ∈ Finset.Ico (j + 1) 15, bs.getD i 0 := by
    refine Finset.sum_bij (fun i _ => 15 + j - i) ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_Ico] at hi ⊢; omega
    · intro i1 h1 i2 h2 heq; rw [Finset.mem_Ico] at h1 h2; omega
    · intro i hi; rw [Finset.mem_Ico] at hi; exact ⟨15 + j - i, Finset.mem_Ico.mpr (by omega), by omega⟩
    · intro _ _; rfl
  rw [hrevB, show 15 - (j + 1) = 14 - j by omega]; push_cast; ring

private theorem conv_err_bound_suffix {j : ℕ} (_hj : j < 14) {fx fy : ℕ → ℝ} {mA mB : ℕ → ℤ} {rA rB : ℕ → ℕ}
    (hA : ∀ i < 15, |fx i - (mA i : ℝ)| ≤ (rA i : ℝ))
    (hB : ∀ i < 15, |fy i - (mB i : ℝ)| ≤ (rB i : ℝ)) :
    |(∑ i ∈ Finset.Ico (j + 1) 15, fx i * fy (15 + j - i)) -
      (∑ i ∈ Finset.Ico (j + 1) 15, (mA i : ℝ) * (mB (15 + j - i) : ℝ))| ≤
    (∑ i ∈ Finset.Ico (j + 1) 15, (rA i : ℝ) * (((mB (15 + j - i)).natAbs + rB (15 + j - i) : ℕ) : ℝ)) +
    (∑ i ∈ Finset.Ico (j + 1) 15, ((mA i).natAbs : ℝ) * (rB (15 + j - i) : ℝ)) := by
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  have hi' := Finset.mem_Ico.mp hi
  have h1 := hA i hi'.2
  have h2 := hB (15 + j - i) (by omega)
  have hfy : |fy (15 + j - i)| ≤ ((mB (15 + j - i)).natAbs : ℝ) + (rB (15 + j - i) : ℝ) := by
    have htri := abs_sub_abs_le_abs_sub (fy (15 + j - i)) (mB (15 + j - i) : ℝ)
    have hab : |(mB (15 + j - i) : ℝ)| = ((mB (15 + j - i)).natAbs : ℝ) := by rw [← Int.cast_abs, ← Int.natCast_natAbs]; rfl
    linarith
  have hma : |(mA i : ℝ)| = ((mA i).natAbs : ℝ) := by rw [← Int.cast_abs, ← Int.natCast_natAbs]; rfl
  have hdecomp : fx i * fy (15 + j - i) - (mA i : ℝ) * (mB (15 + j - i) : ℝ) =
      (fx i - (mA i : ℝ)) * fy (15 + j - i) + (mA i : ℝ) * (fy (15 + j - i) - (mB (15 + j - i) : ℝ)) := by ring
  rw [hdecomp]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, hma, Nat.cast_add]
  have hmul1 : |fx i - (mA i : ℝ)| * |fy (15 + j - i)| ≤ (rA i : ℝ) * (((mB (15 + j - i)).natAbs : ℝ) + (rB (15 + j - i) : ℝ)) :=
    mul_le_mul h1 hfy (abs_nonneg _) (Nat.cast_nonneg _)
  have hmul2 : ((mA i).natAbs : ℝ) * |fy (15 + j - i) - (mB (15 + j - i) : ℝ)| ≤ ((mA i).natAbs : ℝ) * (rB (15 + j - i) : ℝ) :=
    mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
  linarith

private theorem unbiasPolyLo_spec :
    ∀ (k0 : ℕ) (ls : List ℕ) (pAs pBs : List ℤ) (rads : List ℕ),
      pAs.length = ls.length → pBs.length = ls.length → rads.length = ls.length →
      (unbiasPolyLo k0 ls pAs pBs rads).length = ls.length ∧
      ∀ i < ls.length,
        let mid : ℤ := (ls.getD i 0 : ℤ) - MI_POLY * pAs.getD i 0 - MI_POLY * pBs.getD i 0 - (((k0 + i + 1) * MM_POLY : ℕ) : ℤ)
        let r : ℤ := (rads.getD i 0 : ℤ)
        (unbiasPolyLo k0 ls pAs pBs rads).getD i ivZero = (fshrS (mid - r), cshrS (mid + r))
  | _, [], [], [], [], _, _, _ => ⟨rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | k0, l :: ls, pA :: pAs, pB :: pBs, rad :: rads, h1, h2, h3 => by
    obtain ⟨hl, hg⟩ := unbiasPolyLo_spec (Nat.add k0 1) ls pAs pBs rads (Nat.succ.inj h1) (Nat.succ.inj h2) (Nat.succ.inj h3)
    refine ⟨by simp [unbiasPolyLo, hl], fun i hi => ?_⟩
    cases i with
    | zero => simp only [unbiasPolyLo, List.getD_cons_zero, Nat.add_zero]; rfl
    | succ i' =>
      simp only [unbiasPolyLo, List.getD_cons_succ]
      have heq : Nat.add k0 1 + i' = k0 + (i' + 1) := by change k0 + 1 + i' = _; omega
      simpa [heq] using hg i' (Nat.lt_of_succ_lt_succ hi)
  | _, [], _ :: _, _, _, h1, _, _ => by simp at h1
  | _, _ :: _, [], _, _, h1, _, _ => by simp at h1
  | _, _ :: _, _ :: _, [], _, _, h2, _ => by simp at h2
  | _, _ :: _, _ :: _, _ :: _, [], _, _, h3 => by simp at h3

private theorem unbiasPolyHiSum_spec :
    ∀ (cnt : ℕ) (acc : ℤ) (ls : List ℕ) (sAs sBs : List ℤ) (rads : List ℕ) (fd : ℕ → ℝ),
      ls.length = cnt → sAs.length = cnt → sBs.length = cnt → rads.length = cnt →
      (∀ i < cnt,
        let mid : ℤ := (ls.getD i 0 : ℤ) - MI_POLY * sAs.getD i 0 - MI_POLY * sBs.getD i 0 - (((cnt - i) * MM_POLY : ℕ) : ℤ)
        let r : ℤ := (rads.getD i 0 : ℤ)
        InIv (fd i) (fshrS (mid - r), cshrS (mid + r))) →
      (acc : ℝ) + (S : ℝ) * ∑ i ∈ Finset.range cnt, |fd i| ≤
        (unbiasPolyHiSum cnt acc ls sAs sBs rads : ℝ)
  | 0, acc, [], [], [], [], _, _, _, _, _, _ => by simp [unbiasPolyHiSum]
  | cnt + 1, acc, l :: ls, sA :: sAs, sB :: sBs, rad :: rads, fd, h1, h2, h3, h4, hfd => by
    have hhead := InIv_abs_le (hfd 0 (Nat.succ_pos _))
    simp only [List.getD_cons_zero, Nat.sub_zero] at hhead
    set headIv : Iv :=
      (fshrS (Int.sub (Int.sub (Int.sub (Int.sub (Int.ofNat l) (Int.mul MI_POLY sA)) (Int.mul MI_POLY sB)) (Int.ofNat (Nat.mul (cnt + 1) MM_POLY))) (Int.ofNat rad)),
       cshrS (Int.add (Int.sub (Int.sub (Int.sub (Int.ofNat l) (Int.mul MI_POLY sA)) (Int.mul MI_POLY sB)) (Int.ofNat (Nat.mul (cnt + 1) MM_POLY))) (Int.ofNat rad)))
    change (S : ℝ) * |fd 0| ≤ (ivAbsHi headIv : ℝ) at hhead
    have htail := unbiasPolyHiSum_spec cnt (Int.add acc (ivAbsHi headIv))
      ls sAs sBs rads (fun i => fd (i + 1)) (Nat.succ.inj h1) (Nat.succ.inj h2) (Nat.succ.inj h3) (Nat.succ.inj h4)
      (fun i hi => by
        have h := hfd (i + 1) (Nat.succ_lt_succ hi)
        simpa [show cnt + 1 - (i + 1) = cnt - i by omega] using h)
    unfold unbiasPolyHiSum; dsimp only
    rw [Finset.sum_range_succ', mul_add]
    have haccR : ((Int.add acc (ivAbsHi headIv) : ℤ) : ℝ) = (acc : ℝ) + (ivAbsHi headIv : ℝ) := by
      change ((acc + ivAbsHi headIv : ℤ) : ℝ) = _; push_cast; rfl
    rw [haccR] at htail
    change _ ≤ (unbiasPolyHiSum cnt (Int.add acc (ivAbsHi headIv)) ls sAs sBs rads : ℝ)
    linarith
  | 0, _, _ :: _, _, _, _, _, h1, _, _, _, _ => by simp at h1
  | _ + 1, _, [], _, _, _, _, h1, _, _, _, _ => by simp at h1
  | _ + 1, _, _ :: _, [], _, _, _, _, h2, _, _, _ => by simp at h2
  | _ + 1, _, _ :: _, _ :: _, [], _, _, _, _, h3, _, _ => by simp at h3
  | _ + 1, _, _ :: _, _ :: _, _ :: _, [], _, _, _, _, h4, _ => by simp at h4

private theorem poly_bounds_ok :
    0 < B_POLY ∧ 15 * (M2_POLY * M2_POLY) < B_POLY ∧ 15 * (M_POLY * M2_POLY) < B_POLY ∧
    15 * (M_POLY * M_POLY) < B_POLY := by
  decide

private theorem natConvCoeff_le_mul_poly {as bs : List ℕ} {MA MB k : ℕ}
    (ha : as.length = 15) (hb : bs.length = 15)
    (haM : ∀ i < 15, as.getD i 0 ≤ MA) (hbM : ∀ j < 15, bs.getD j 0 ≤ MB) :
    natConvCoeff as bs k ≤ 15 * (MA * MB) := by
  unfold natConvCoeff; rw [ha, hb]
  have h1 : ∀ i ∈ Finset.range 15,
      (∑ j ∈ Finset.range 15, if i + j = k then as.getD i 0 * bs.getD j 0 else 0) ≤ MA * MB := by
    intro i hi; have hin := Finset.mem_range.mp hi
    by_cases h : i ≤ k ∧ k - i < 15
    · rw [Finset.sum_eq_single (k - i)]
      · rw [ite_eq_left (by omega)]; exact Nat.mul_le_mul (haM i hin) (hbM (k - i) h.2)
      · intro j _ hne; rw [ite_eq_right (by omega)]
      · intro hnot; exfalso; apply hnot; exact Finset.mem_range.mpr h.2
    · rw [Finset.sum_eq_zero]; · exact Nat.zero_le _
      · intro j hj; have hjn := Finset.mem_range.mp hj; rw [ite_eq_right (by omega)]
  exact (Finset.sum_le_sum h1).trans (by simp [Finset.sum_const])

private theorem inIv_fshrS_cshrS {val : ℝ} {mid : ℤ} {rad : ℕ}
    (h : |(S : ℝ) * ((S : ℝ) * val) - (mid : ℝ)| ≤ (rad : ℝ)) :
    InIv val (fshrS (mid - (rad : ℤ)), cshrS (mid + (rad : ℤ))) := by
  rw [abs_le] at h
  constructor
  · refine (fshrS_le _).trans ?_; rw [div_le_iff₀ Sr_pos]; push_cast; linarith [h.1]
  · refine le_trans ?_ (le_cshrS _); rw [le_div_iff₀ Sr_pos]; push_cast; linarith [h.2]

private theorem poly15_prod_split (fa fb : ℕ → ℝ) (u : ℝ) :
    (∑ i ∈ Finset.range 15, fa i * u ^ i) * (∑ j ∈ Finset.range 15, fb j * u ^ j) =
      (∑ k ∈ Finset.range 15, (∑ i ∈ Finset.range (k + 1), fa i * fb (k - i)) * u ^ k) +
      (∑ j ∈ Finset.range 14, (∑ i ∈ Finset.Ico (j + 1) 15, fa i * fb (15 + j - i)) * u ^ (15 + j)) := by
  rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
  have hterm : ∀ i ∈ Finset.range 15, ∀ j ∈ Finset.range 15,
      fa i * u ^ i * (fb j * u ^ j) =
        ∑ k ∈ Finset.range 29, (if i + j = k then fa i * fb j else 0) * u ^ k := by
    intro i hi j hj
    have hij : i + j ∈ Finset.range 29 := by rw [Finset.mem_range] at hi hj ⊢; omega
    rw [Finset.sum_eq_single (i + j)]
    · rw [ite_eq_left rfl, pow_add]; ring
    · intro k _ hne; simp [Ne.symm hne]
    · intro hnot; exact absurd hij hnot
  calc ∑ i ∈ Finset.range 15, ∑ j ∈ Finset.range 15, fa i * u ^ i * (fb j * u ^ j)
      = ∑ i ∈ Finset.range 15, ∑ j ∈ Finset.range 15, ∑ k ∈ Finset.range 29, (if i + j = k then fa i * fb j else 0) * u ^ k :=
        Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hterm i hi j hj
    _ = ∑ k ∈ Finset.range 29, (∑ i ∈ Finset.range 15, ∑ j ∈ Finset.range 15, if i + j = k then fa i * fb j else 0) * u ^ k := by
        simp_rw [Finset.sum_mul]
        trans ∑ i ∈ Finset.range 15, ∑ k ∈ Finset.range 29, ∑ j ∈ Finset.range 15, (if i + j = k then fa i * fb j else 0) * u ^ k
        · exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
        · exact Finset.sum_comm
    _ = (∑ k ∈ Finset.range 15, (∑ i ∈ Finset.range 15, ∑ j ∈ Finset.range 15, if i + j = k then fa i * fb j else 0) * u ^ k) +
        (∑ j ∈ Finset.range 14, (∑ i ∈ Finset.range 15, ∑ l ∈ Finset.range 15, if i + l = 15 + j then fa i * fb l else 0) * u ^ (15 + j)) := by
        rw [show (29 : ℕ) = 15 + 14 by rfl, Finset.sum_range_add]
    _ = _ := by
        congr 1
        · refine Finset.sum_congr rfl fun k hk => ?_; congr 1
          have hk15 := Finset.mem_range.mp hk
          have hi' : ∀ i ∈ Finset.range 15, (∑ j ∈ Finset.range 15, if i + j = k then fa i * fb j else 0) =
              if i ≤ k then fa i * fb (k - i) else 0 := fun i _ => by
            by_cases h : i ≤ k
            · rw [ite_eq_left h, Finset.sum_eq_single (k - i)]
              · rw [ite_eq_left (by omega)]
              · intro j _ hne; rw [ite_eq_right (by omega)]
              · intro hnot; exfalso; apply hnot; exact Finset.mem_range.mpr (by omega)
            · rw [ite_eq_right h]; apply Finset.sum_eq_zero; intro j _; rw [ite_eq_right (by omega)]
          rw [Finset.sum_congr rfl hi', ← Finset.sum_subset (Finset.range_mono (by omega : k + 1 ≤ 15))]
          · refine Finset.sum_congr rfl fun i hi => by rw [ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
          · intro i _ hnot; rw [ite_eq_right (by rw [Finset.mem_range] at hnot; omega)]
        · refine Finset.sum_congr rfl fun j hj => ?_; congr 1
          have hj14 := Finset.mem_range.mp hj
          have hi' : ∀ i ∈ Finset.range 15, (∑ l ∈ Finset.range 15, if i + l = 15 + j then fa i * fb l else 0) =
              if j + 1 ≤ i then fa i * fb (15 + j - i) else 0 := fun i hi => by
            have hin := Finset.mem_range.mp hi
            by_cases h : j + 1 ≤ i
            · rw [ite_eq_left h, Finset.sum_eq_single (15 + j - i)]
              · rw [ite_eq_left (by omega)]
              · intro l _ hne; rw [ite_eq_right (by omega)]
              · intro hnot; exfalso; apply hnot; exact Finset.mem_range.mpr (by omega)
            · rw [ite_eq_right h]; apply Finset.sum_eq_zero; intro l hl; have := Finset.mem_range.mp hl; rw [ite_eq_right (by omega)]
          rw [Finset.sum_congr rfl hi', ← Finset.sum_subset (fun i hi => Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2)]
          · refine Finset.sum_congr rfl fun i hi => by rw [ite_eq_left (Finset.mem_Ico.mp hi).1]
          · intro i hi hnot; have hin := Finset.mem_range.mp hi
            rw [ite_eq_right (by intro hle; exact hnot (Finset.mem_Ico.mpr ⟨hle, hin⟩))]

theorem kronPolyMul15Opt_spec {a b lo : List Iv} {hiErr : ℤ} {fa fb : ℕ → ℝ}
    (haLen : a.length = 15) (hbLen : b.length = 15)
    (hfa : ∀ i < 15, InIv (fa i) (a.getD i ivZero))
    (hfb : ∀ j < 15, InIv (fb j) (b.getD j ivZero))
    (hres : kronPolyMul15Opt a b = some (lo, hiErr)) :
    lo.length = 15 ∧ 0 ≤ hiErr ∧
    (∀ k < 15, InIv (∑ i ∈ Finset.range (k + 1), fa i * fb (k - i)) (lo.getD k ivZero)) ∧
    ∀ u : ℝ, |u| ≤ 1 →
      |(∑ i ∈ Finset.range 15, fa i * u ^ i) * (∑ j ∈ Finset.range 15, fb j * u ^ j) -
        ∑ k ∈ Finset.range 15, (∑ i ∈ Finset.range (k + 1), fa i * fb (k - i)) * u ^ k| ≤
        (hiErr : ℝ) / (S : ℝ) := by
  obtain ⟨hBpos, hB1, hB2, hB3⟩ := poly_bounds_ok
  unfold kronPolyMul15Opt at hres; dsimp only at hres
  set sa := splitMidRad a; set sb := splitMidRad b
  have hsaLen := splitMidRad_len a; have hsbLen := splitMidRad_len b
  rcases hpaE : packBiasedChk B_POLY M2_POLY MI_POLY sa.1 with ⟨okA, paV⟩
  cases okA; · rw [hpaE] at hres; simp at hres
  rw [hpaE] at hres; dsimp only at hres
  rcases hpbE : packBiasedChk B_POLY M2_POLY MI_POLY sb.1 with ⟨okB, pbV⟩
  cases okB; · rw [hpbE] at hres; simp at hres
  rw [hpbE] at hres; dsimp only at hres
  rcases hpraE : packNatChk B_POLY M_POLY sa.2.1 with ⟨okRA, praV⟩
  cases okRA; · rw [hpraE] at hres; simp at hres
  rw [hpraE] at hres; dsimp only at hres
  rcases hprbE : packNatChk B_POLY M_POLY sb.2.1 with ⟨okRB, prbV⟩
  cases okRB; · rw [hprbE] at hres; simp at hres
  rw [hprbE] at hres; dsimp only at hres
  rcases hpmaE : packNatChk B_POLY M_POLY sa.2.2.1 with ⟨okMA, pmaV⟩
  cases okMA; · rw [hpmaE] at hres; simp at hres
  rw [hpmaE] at hres; dsimp only at hres
  rcases hphbE : packNatChk B_POLY M2_POLY sb.2.2.2 with ⟨okHB, phbV⟩
  cases okHB; · rw [hphbE] at hres; simp at hres
  rw [hphbE] at hres; simp only [Option.some.injEq, Prod.mk.injEq] at hres
  have hpa : (packBiasedChk B_POLY M2_POLY MI_POLY sa.1).1 = true := by rw [hpaE]
  have hpb : (packBiasedChk B_POLY M2_POLY MI_POLY sb.1).1 = true := by rw [hpbE]
  have hpra : (packNatChk B_POLY M_POLY sa.2.1).1 = true := by rw [hpraE]
  have hprb : (packNatChk B_POLY M_POLY sb.2.1).1 = true := by rw [hprbE]
  have hpma : (packNatChk B_POLY M_POLY sa.2.2.1).1 = true := by rw [hpmaE]
  have hphb : (packNatChk B_POLY M2_POLY sb.2.2.2).1 = true := by rw [hphbE]
  have hpa2 : paV = (packBiasedChk B_POLY M2_POLY MI_POLY sa.1).2 := by rw [hpaE]
  have hpb2 : pbV = (packBiasedChk B_POLY M2_POLY MI_POLY sb.1).2 := by rw [hpbE]
  have hpra2 : praV = (packNatChk B_POLY M_POLY sa.2.1).2 := by rw [hpraE]
  have hprb2 : prbV = (packNatChk B_POLY M_POLY sb.2.1).2 := by rw [hprbE]
  have hpma2 : pmaV = (packNatChk B_POLY M_POLY sa.2.2.1).2 := by rw [hpmaE]
  have hphb2 : phbV = (packNatChk B_POLY M2_POLY sb.2.2.2).2 := by rw [hphbE]
  rw [hpa2, hpb2, hpra2, hprb2, hpma2, hphb2] at hres
  obtain ⟨hloEq, hhiEq⟩ := hres
  obtain ⟨haB, haPk⟩ := packBiasedChk_spec B_POLY M2_POLY MI_POLY sa.1 hpa
  obtain ⟨hbB, hbPk⟩ := packBiasedChk_spec B_POLY M2_POLY MI_POLY sb.1 hpb
  obtain ⟨hraB, hraPk⟩ := packNatChk_spec B_POLY M_POLY sa.2.1 hpra
  obtain ⟨hrbB, hrbPk⟩ := packNatChk_spec B_POLY M_POLY sb.2.1 hprb
  obtain ⟨hmaB, hmaPk⟩ := packNatChk_spec B_POLY M_POLY sa.2.2.1 hpma
  obtain ⟨hhbB, hhbPk⟩ := packNatChk_spec B_POLY M2_POLY sb.2.2.2 hphb
  have h15a : sa.1.length = 15 := by rw [hsaLen.1, haLen]
  have h15b : sb.1.length = 15 := by rw [hsbLen.1, hbLen]
  have h15ra : sa.2.1.length = 15 := by rw [hsaLen.2.1, haLen]
  have h15rb : sb.2.1.length = 15 := by rw [hsbLen.2.1, hbLen]
  have h15ma : sa.2.2.1.length = 15 := by rw [hsaLen.2.2.1, haLen]
  have h15hb : sb.2.2.2.length = 15 := by rw [hsbLen.2.2.2, hbLen]
  set asN := sa.1.map fun x => (x + MI_POLY).toNat
  set bsN := sb.1.map fun x => (x + MI_POLY).toNat
  have hasNLen : asN.length = 15 := by simp [asN, h15a]
  have hbsNLen : bsN.length = 15 := by simp [bsN, h15b]
  have hasNM : ∀ i < 15, asN.getD i 0 ≤ M2_POLY := fun i hi => by
    simpa [asN, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by omega : i < sa.1.length)] using (haB i (by omega)).2
  have hbsNM : ∀ j < 15, bsN.getD j 0 ≤ M2_POLY := fun j hj => by
    simpa [bsN, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by omega : j < sb.1.length)] using (hbB j (by omega)).2
  set ls := unpackBase B_POLY 29 (Nat.mul (packBiasedChk B_POLY M2_POLY MI_POLY sa.1).2 (packBiasedChk B_POLY M2_POLY MI_POLY sb.1).2)
  set r1 := unpackBase B_POLY 29 (Nat.mul (packNatChk B_POLY M_POLY sa.2.1).2 (packNatChk B_POLY M2_POLY sb.2.2.2).2)
  set r2 := unpackBase B_POLY 29 (Nat.mul (packNatChk B_POLY M_POLY sa.2.2.1).2 (packNatChk B_POLY M_POLY sb.2.1).2)
  set rads := listNatAdd r1 r2
  have hlsLen : ls.length = 29 := unpackBase_len B_POLY 29 _
  have hrads := listNatAdd_spec r1 r2 (by simp [r1, r2, unpackBase_len])
  have hlsGet : ∀ k < 29, ls.getD k 0 = natConvCoeff asN bsN k := fun k hk => by
    dsimp [ls]; rw [haPk, hbPk]
    exact unpackBase_mul_getD hBpos (fun m _ => lt_of_le_of_lt (natConvCoeff_le_mul_poly hasNLen hbsNLen hasNM hbsNM) hB1) hk (by omega)
  have hradsGet : ∀ k < 29, rads.getD k 0 = natConvCoeff sa.2.1 sb.2.2.2 k + natConvCoeff sa.2.2.1 sb.2.1 k := fun k hk => by
    rw [hrads.2 k (by simp [r1, unpackBase_len, hk])]
    have e1 : r1.getD k 0 = natConvCoeff sa.2.1 sb.2.2.2 k := by
      dsimp [r1]; rw [hraPk, hhbPk]
      exact unpackBase_mul_getD hBpos (fun m _ => lt_of_le_of_lt (natConvCoeff_le_mul_poly h15ra h15hb (fun i hi => hraB i (by omega)) (fun j hj => hhbB j (by omega))) hB2) hk (by omega)
    have e2 : r2.getD k 0 = natConvCoeff sa.2.2.1 sb.2.1 k := by
      dsimp [r2]; rw [hmaPk, hrbPk]
      exact unpackBase_mul_getD hBpos (fun m _ => lt_of_le_of_lt (natConvCoeff_le_mul_poly h15ma h15rb (fun i hi => hmaB i (by omega)) (fun j hj => hrbB j (by omega))) hB3) hk (by omega)
    rw [e1, e2]
  have hpAs := prefixSums_spec sa.1; have hpBs := prefixSums_spec sb.1
  have hsAs := suffixSums_spec h15a; have hsBs := suffixSums_spec h15b
  have hAerr : ∀ i < 15, |(S : ℝ) * fa i - (sa.1.getD i 0 : ℝ)| ≤ (sa.2.1.getD i 0 : ℝ) := fun i hi => by
    have hgd := splitMidRad_getD a i (by omega); rw [hgd.1, hgd.2.1]; exact ivToMidRad_spec (hfa i hi)
  have hBerr : ∀ j < 15, |(S : ℝ) * fb j - (sb.1.getD j 0 : ℝ)| ≤ (sb.2.1.getD j 0 : ℝ) := fun j hj => by
    have hgd := splitMidRad_getD b j (by omega); rw [hgd.1, hgd.2.1]; exact ivToMidRad_spec (hfb j hj)
  have hradsLen : rads.length = 29 := by rw [hrads.1]; exact unpackBase_len B_POLY 29 _
  have hunbLo := unbiasPolyLo_spec 0 (ls.take 15) (prefixSums sa.1) (prefixSums sb.1) (rads.take 15)
    (by simp [hpAs.1, h15a, hlsLen]) (by simp [hpBs.1, h15b, hlsLen]) (by simp [hradsLen, hlsLen])
  have hloEncl : ∀ k < 15, InIv (∑ i ∈ Finset.range (k + 1), fa i * fb (k - i)) (lo.getD k ivZero) := by
    intro k hk
    rw [← hloEq, hunbLo.2 k (by simp [hlsLen, hk])]
    have htkL : (ls.take 15).getD k 0 = ls.getD k 0 := by simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hk]
    have htkR : (rads.take 15).getD k 0 = rads.getD k 0 := by simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hk]
    rw [htkL, htkR, hlsGet k (by omega), hradsGet k (by omega), hpAs.2 k (by omega), hpBs.2 k (by omega)]
    have hMM : MM_POLY = M_POLY * M_POLY := rfl
    have hmid : (natConvCoeff asN bsN k : ℤ) - MI_POLY * ∑ i ∈ Finset.range (k + 1), sa.1.getD i 0 -
        MI_POLY * ∑ j ∈ Finset.range (k + 1), sb.1.getD j 0 - (((0 + k + 1) * MM_POLY : ℕ) : ℤ) =
        ∑ i ∈ Finset.range (k + 1), sa.1.getD i 0 * sb.1.getD (k - i) 0 := by
      simpa [asN, bsN, MI_POLY, hMM, Nat.zero_add] using
        biased_conv_unbias hk h15a h15b (fun i hi => (haB i (by omega)).1) (fun j hj => (hbB j (by omega)).1)
    rw [hmid, natConvCoeff_prefix h15ra h15hb hk, natConvCoeff_prefix h15ma h15rb hk]
    have herr := conv_err_bound (k := k) (fun i hi => hAerr i (by omega)) (fun j hj => hBerr j (by omega))
    have hr1R : (∑ i ∈ Finset.range (k + 1), (sa.2.1.getD i 0 : ℝ) * (((sb.1.getD (k - i) 0).natAbs + sb.2.1.getD (k - i) 0 : ℕ) : ℝ)) =
        ((∑ i ∈ Finset.range (k + 1), sa.2.1.getD i 0 * sb.2.2.2.getD (k - i) 0 : ℕ) : ℝ) := by
      rw [Nat.cast_sum]; refine Finset.sum_congr rfl fun i hi => ?_
      have hgd := splitMidRad_getD b (k - i) (by have := Finset.mem_range.mp hi; omega)
      rw [hgd.1, hgd.2.1, hgd.2.2.2]; push_cast; rfl
    have hr2R : (∑ i ∈ Finset.range (k + 1), ((sa.1.getD i 0).natAbs : ℝ) * (sb.2.1.getD (k - i) 0 : ℝ)) =
        ((∑ i ∈ Finset.range (k + 1), sa.2.2.1.getD i 0 * sb.2.1.getD (k - i) 0 : ℕ) : ℝ) := by
      rw [Nat.cast_sum]; refine Finset.sum_congr rfl fun i hi => ?_
      have hgd := splitMidRad_getD a i (by have := Finset.mem_range.mp hi; omega)
      rw [hgd.1, hgd.2.2.1]; push_cast; rfl
    have hmulS : ∑ i ∈ Finset.range (k + 1), ((S : ℝ) * fa i) * ((S : ℝ) * fb (k - i)) =
        (S : ℝ) * ((S : ℝ) * ∑ i ∈ Finset.range (k + 1), fa i * fb (k - i)) := by
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hmulS, hr1R, hr2R] at herr
    refine inIv_fshrS_cshrS ?_
    simpa [Int.cast_sum, Int.cast_mul, Nat.cast_add] using herr
  have hhiEncl : ((0 : ℤ) : ℝ) + (S : ℝ) * ∑ j ∈ Finset.range 14, |∑ i ∈ Finset.Ico (j + 1) 15, fa i * fb (15 + j - i)| ≤ (hiErr : ℝ) := by
    rw [← hhiEq]
    refine unbiasPolyHiSum_spec 14 0 (ls.drop 15) (suffixSums sa.1) (suffixSums sb.1) (rads.drop 15)
      (fun j => ∑ i ∈ Finset.Ico (j + 1) 15, fa i * fb (15 + j - i))
      (by simp [hlsLen]) hsAs.1 hsBs.1 (by simp [hradsLen]) fun j hj => ?_
    dsimp only
    have hdrL : (ls.drop 15).getD j 0 = ls.getD (15 + j) 0 := by simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
    have hdrR : (rads.drop 15).getD j 0 = rads.getD (15 + j) 0 := by simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
    rw [hdrL, hdrR, hlsGet (15 + j) (by omega), hradsGet (15 + j) (by omega), hsAs.2 j hj, hsBs.2 j hj]
    have hMM : MM_POLY = M_POLY * M_POLY := rfl
    have hmid : (natConvCoeff asN bsN (15 + j) : ℤ) - MI_POLY * ∑ i ∈ Finset.Ico (j + 1) 15, sa.1.getD i 0 -
        MI_POLY * ∑ i ∈ Finset.Ico (j + 1) 15, sb.1.getD i 0 - (((14 - j) * MM_POLY : ℕ) : ℤ) =
        ∑ i ∈ Finset.Ico (j + 1) 15, sa.1.getD i 0 * sb.1.getD (15 + j - i) 0 := by
      simpa [asN, bsN, MI_POLY, hMM] using
        biased_conv_unbias_suffix hj h15a h15b (fun i hi => (haB i (by omega)).1) (fun i hi => (hbB i (by omega)).1)
    rw [hmid, natConvCoeff_suffix h15ra h15hb (by omega) (by omega), natConvCoeff_suffix h15ma h15rb (by omega) (by omega),
        show 15 + j + 1 - 15 = j + 1 by omega]
    have herr := conv_err_bound_suffix hj hAerr hBerr
    have hr1R : (∑ i ∈ Finset.Ico (j + 1) 15, (sa.2.1.getD i 0 : ℝ) * (((sb.1.getD (15 + j - i) 0).natAbs + sb.2.1.getD (15 + j - i) 0 : ℕ) : ℝ)) =
        ((∑ i ∈ Finset.Ico (j + 1) 15, sa.2.1.getD i 0 * sb.2.2.2.getD (15 + j - i) 0 : ℕ) : ℝ) := by
      rw [Nat.cast_sum]; refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_Ico.mp hi
      have hgd := splitMidRad_getD b (15 + j - i) (by omega)
      rw [hgd.1, hgd.2.1, hgd.2.2.2]; push_cast; rfl
    have hr2R : (∑ i ∈ Finset.Ico (j + 1) 15, ((sa.1.getD i 0).natAbs : ℝ) * (sb.2.1.getD (15 + j - i) 0 : ℝ)) =
        ((∑ i ∈ Finset.Ico (j + 1) 15, sa.2.2.1.getD i 0 * sb.2.1.getD (15 + j - i) 0 : ℕ) : ℝ) := by
      rw [Nat.cast_sum]; refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_Ico.mp hi
      have hgd := splitMidRad_getD a i (by omega)
      rw [hgd.1, hgd.2.2.1]; push_cast; rfl
    have hmulS : ∑ i ∈ Finset.Ico (j + 1) 15, ((S : ℝ) * fa i) * ((S : ℝ) * fb (15 + j - i)) =
        (S : ℝ) * ((S : ℝ) * ∑ i ∈ Finset.Ico (j + 1) 15, fa i * fb (15 + j - i)) := by
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hmulS, hr1R, hr2R] at herr
    refine inIv_fshrS_cshrS ?_
    simpa [Int.cast_sum, Int.cast_mul, Nat.cast_add] using herr
  have hhi0 : 0 ≤ hiErr := by
    have hsum0 : (0 : ℝ) ≤ ∑ j ∈ Finset.range 14, |∑ i ∈ Finset.Ico (j + 1) 15, fa i * fb (15 + j - i)| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hR : (0 : ℝ) ≤ (hiErr : ℝ) := (mul_nonneg Sr_pos.le hsum0).trans (by simpa using hhiEncl)
    exact_mod_cast hR
  refine ⟨by rw [← hloEq, hunbLo.1]; simp [hlsLen], hhi0, hloEncl, fun u hu => ?_⟩
  rw [poly15_prod_split fa fb u, add_sub_cancel_left]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hle : ∑ j ∈ Finset.range 14, |(∑ i ∈ Finset.Ico (j + 1) 15, fa i * fb (15 + j - i)) * u ^ (15 + j)| ≤
      ∑ j ∈ Finset.range 14, |∑ i ∈ Finset.Ico (j + 1) 15, fa i * fb (15 + j - i)| := by
    refine Finset.sum_le_sum fun j _ => ?_
    rw [abs_mul, abs_pow]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg u) hu)
  rw [le_div_iff₀ Sr_pos, mul_comm]
  exact (mul_le_mul_of_nonneg_left hle Sr_pos.le).trans (by simpa using hhiEncl)

end Trace86.Fmm

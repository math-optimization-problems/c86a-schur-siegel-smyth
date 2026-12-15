module

public import Trace86.FmmEnergySound
public import Trace86.FmmKronSound2


@[expose] public section

open MeasureTheory Set Real AuxCore

namespace Trace86.Fmm

theorem binomRow_spec {k r : ℕ} (hk : k ≤ P_ORD) (hr : r ≤ k) :
    (binomRow k).getD r 0 = Nat.choose k r := by
  have hchk : (List.range (P_ORD + 1)).all (fun k' =>
      (List.range (k' + 1)).all (fun r' => (binomRow k').getD r' 0 == Nat.choose k' r')) = true := by
    decide
  have h1 := List.all_eq_true.mp hchk k (List.mem_range.mpr (by omega))
  have h2 := List.all_eq_true.mp h1 r (List.mem_range.mpr (by omega))
  exact beq_iff_eq.mp h2

theorem pow2Small_spec {k : ℕ} (hk : k ≤ P_ORD) : pow2Small k = 2 ^ k := by
  have hchk : (List.range (P_ORD + 1)).all (fun k' => pow2Small k' == 2 ^ k') = true := by decide
  exact beq_iff_eq.mp (List.all_eq_true.mp hchk k (List.mem_range.mpr (by omega)))

theorem listIvContains_getD {os is : List Iv} (h : listIvContains os is = true) :
    os.length = is.length ∧ ∀ r < os.length, ivContains (os.getD r ivZero) (is.getD r ivZero) = true := by
  induction os generalizing is with
  | nil =>
    cases is with
    | nil => simp
    | cons _ _ => simp [listIvContains] at h
  | cons o os ih =>
    cases is with
    | nil => simp [listIvContains] at h
    | cons i is =>
      simp only [listIvContains, Bool.and_eq_true] at h
      obtain ⟨hlen, hget⟩ := ih h.2
      refine ⟨by simp [hlen], fun r hr => ?_⟩
      cases r with
      | zero => simpa using h.1
      | succ r' => exact hget r' (Nat.lt_of_succ_lt_succ hr)

theorem listIvAdd_getD {xs ys : List Iv} (hlen : xs.length = ys.length) {r : ℕ} (hr : r < xs.length) :
    (listIvAdd xs ys).getD r ivZero = ivAdd (xs.getD r ivZero) (ys.getD r ivZero) := by
  induction xs generalizing ys r with
  | nil => simp at hr
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      cases r with
      | zero => simp [listIvAdd]
      | succ r' =>
        simp only [listIvAdd, List.getD_cons_succ]
        exact ih (Nat.succ.inj hlen) (Nat.lt_of_succ_lt_succ hr)

theorem listIvAdd_length {xs ys : List Iv} (hlen : xs.length = ys.length) :
    (listIvAdd xs ys).length = xs.length := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [listIvAdd] at hlen ⊢
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys => simp [listIvAdd, ih (Nat.succ.inj hlen)]

theorem ivPowListGo_spec {x : ℝ} {xiv : Iv} (hx : InIv x xiv) :
    ∀ (n : ℕ) (y : ℝ) (yiv : Iv), InIv y yiv →
      (ivPowListGo xiv yiv n).length = n + 1 ∧
      ∀ k ≤ n, InIv (y * x ^ k) ((ivPowListGo xiv yiv n).getD k ivZero) := by
  intro n
  induction n with
  | zero =>
    intro y yiv hy
    refine ⟨rfl, fun k hk => ?_⟩
    obtain rfl : k = 0 := by omega
    simpa [ivPowListGo] using hy
  | succ n ih =>
    intro y yiv hy
    obtain ⟨hlen, hget⟩ := ih (y * x) (ivMul yiv xiv) (InIv_mul hy hx)
    refine ⟨by simp [ivPowListGo, hlen], fun k hk => ?_⟩
    cases k with
    | zero => simpa [ivPowListGo] using hy
    | succ k' =>
      have hk' : k' ≤ n := by omega
      have h := hget k' hk'
      simpa [ivPowListGo, pow_succ, mul_assoc, mul_comm, mul_left_comm] using h

theorem ivPowList_spec {x : ℝ} {xiv : Iv} (hx : InIv x xiv) (n : ℕ) :
    (ivPowList xiv n).length = n + 1 ∧
    ∀ k ≤ n, InIv (x ^ k) ((ivPowList xiv n).getD k ivZero) := by
  obtain ⟨hlen, hget⟩ := ivPowListGo_spec hx n 1 ivOne InIv_one
  exact ⟨hlen, fun k hk => by simpa [ivPowList] using hget k hk⟩

theorem ivZipMul_spec {xs ys : List Iv} {fx fy : ℕ → ℝ} {n : ℕ}
    (hxlen : xs.length = n) (hylen : ys.length = n)
    (hx : ∀ k < n, InIv (fx k) (xs.getD k ivZero))
    (hy : ∀ k < n, InIv (fy k) (ys.getD k ivZero)) :
    (ivZipMul xs ys).length = n ∧
    ∀ k < n, InIv (fx k * fy k) ((ivZipMul xs ys).getD k ivZero) := by
  induction n generalizing xs ys fx fy with
  | zero =>
    cases xs <;> cases ys <;> simp at hxlen hylen ⊢
    simp [ivZipMul]
  | succ n ih =>
    cases xs with
    | nil => simp at hxlen
    | cons x xs =>
      cases ys with
      | nil => simp at hylen
      | cons y ys =>
        obtain ⟨hlen, hget⟩ := ih (fx := fun k => fx (k + 1)) (fy := fun k => fy (k + 1))
          (Nat.succ.inj hxlen) (Nat.succ.inj hylen)
          (fun k hk => by simpa using hx (k + 1) (Nat.succ_lt_succ hk))
          (fun k hk => by simpa using hy (k + 1) (Nat.succ_lt_succ hk))
        refine ⟨by simp [ivZipMul, hlen], fun k hk => ?_⟩
        cases k with
        | zero => simpa [ivZipMul] using InIv_mul (hx 0 (Nat.succ_pos n)) (hy 0 (Nat.succ_pos n))
        | succ k' => simpa [ivZipMul] using hget k' (Nat.lt_of_succ_lt_succ hk)

theorem dotBinomIv_spec : ∀ (cs : List Nat) (as bs : List Iv) (fa fb : ℕ → ℝ),
    as.length = cs.length → bs.length = cs.length →
    (∀ i < cs.length, InIv (fa i) (as.getD i ivZero)) →
    (∀ i < cs.length, InIv (fb i) (bs.getD i ivZero)) →
    InIv (∑ i ∈ Finset.range cs.length, ((cs.getD i 0 : ℕ) : ℝ) * (fa i * fb i))
      (dotBinomIv cs as bs) := by
  intro cs
  induction cs with
  | nil =>
    intro as bs fa fb ha hb _ _
    cases as <;> cases bs <;> simp at ha hb ⊢
    exact InIv_zero
  | cons c cs ih =>
    intro as bs fa fb ha hb hfa hfb
    cases as with
    | nil => simp at ha
    | cons a as =>
      cases bs with
      | nil => simp at hb
      | cons b bs =>
        have htail := ih as bs (fun i => fa (i + 1)) (fun i => fb (i + 1))
          (Nat.succ.inj ha) (Nat.succ.inj hb)
          (fun i hi => by simpa using hfa (i + 1) (Nat.succ_lt_succ hi))
          (fun i hi => by simpa using hfb (i + 1) (Nat.succ_lt_succ hi))
        have hhead := InIv_scaleInt (c : Int) (InIv_mul (hfa 0 (Nat.succ_pos _)) (hfb 0 (Nat.succ_pos _)))
        have hsum := InIv_add hhead htail
        simp only [List.length_cons, Finset.sum_range_succ', dotBinomIv, List.getD_cons_zero,
          List.getD_cons_succ, Int.cast_natCast] at hsum ⊢
        simpa [add_comm] using hsum

theorem convTerm_spec {k : ℕ} (hk : k ≤ P_ORD) {aM bM : List Iv} {fa fb : ℕ → ℝ}
    (haLen : P_ORD + 1 ≤ aM.length) (hbLen : P_ORD + 1 ≤ bM.length)
    (hfa : ∀ r ≤ P_ORD, InIv (fa r) (aM.getD r ivZero))
    (hfb : ∀ r ≤ P_ORD, InIv (fb r) (bM.getD r ivZero)) :
    InIv (∑ r ∈ Finset.range (k + 1), ((Nat.choose k r : ℕ) : ℝ) * (fa r * fb (k - r)))
      (convTerm k aM bM) := by
  unfold convTerm
  have hblen : (binomRow k).length = k + 1 := by
    have hchk : (List.range (P_ORD + 1)).all (fun k' => (binomRow k').length == k' + 1) = true := by decide
    exact beq_iff_eq.mp (List.all_eq_true.mp hchk k (List.mem_range.mpr (by omega)))
  have h1 : (aM.take (k + 1)).length = (binomRow k).length := by rw [List.length_take, hblen]; omega
  have h2 : (bM.take (k + 1)).reverse.length = (binomRow k).length := by
    rw [List.length_reverse, List.length_take, hblen]; omega
  have hdot := dotBinomIv_spec (binomRow k) (aM.take (k + 1)) (bM.take (k + 1)).reverse fa (fun r => fb (k - r)) h1 h2
    (fun i hi => by
      have hi' : i < k + 1 := by omega
      have hget : (aM.take (k + 1)).getD i ivZero = aM.getD i ivZero := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi']
      rw [hget]; exact hfa i (by omega))
    (fun i hi => by
      have hi' : i < k + 1 := by omega
      have hlen_t : (bM.take (k + 1)).length = k + 1 := by rw [List.length_take]; omega
      have hrev : (bM.take (k + 1)).reverse.getD i ivZero = bM.getD (k - i) ivZero := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_reverse (by omega : i < (bM.take (k + 1)).length),
          hlen_t, show k + 1 - 1 - i = k - i by omega, List.getElem?_take_of_lt (by omega : k - i < k + 1)]
      rw [hrev]; exact hfb (k - i) (by omega))
  rw [hblen] at hdot
  have hcongr : ∑ i ∈ Finset.range (k + 1), (((binomRow k).getD i 0 : ℕ) : ℝ) * (fa i * fb (k - i)) =
      ∑ r ∈ Finset.range (k + 1), ((Nat.choose k r : ℕ) : ℝ) * (fa r * fb (k - r)) :=
    Finset.sum_congr rfl fun r hr => by rw [binomRow_spec hk (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))]
  rwa [← hcongr]

theorem powCeilS_spec {ρ : ℝ} {rhoHi : Int} (hρ0 : 0 ≤ ρ) (hρ : (S : ℝ) * ρ ≤ (rhoHi : ℝ)) :
    ∀ (n : ℕ) (x : ℝ) (acc : Int), 0 ≤ x → (S : ℝ) * x ≤ (acc : ℝ) →
      (S : ℝ) * (x * ρ ^ n) ≤ (powCeilS rhoHi n acc : ℝ) := by
  intro n
  induction n with
  | zero => intro x acc _ hx; simpa [powCeilS] using hx
  | succ n ih =>
    intro x acc hx0 hx
    have hmul : (S : ℝ) * (x * ρ) ≤ (cshrS (acc * rhoHi) : ℝ) := by
      refine le_trans ?_ (le_cshrS (acc * rhoHi))
      rw [le_div_iff₀ Sr_pos]
      have h1 : (S : ℝ) * (x * ρ) * (S : ℝ) = ((S : ℝ) * x) * ((S : ℝ) * ρ) := by ring
      rw [h1, Int.cast_mul]
      exact mul_le_mul hx hρ (mul_nonneg Sr_pos.le hρ0) (le_trans (mul_nonneg Sr_pos.le hx0) hx)
    have hrec := ih (x * ρ) (cshrS (acc * rhoHi)) (mul_nonneg hx0 hρ0) hmul
    simpa [powCeilS, pow_succ, mul_assoc, mul_comm, mul_left_comm] using hrec

theorem evalM2LSeries_spec {aM bM : List Iv} {fa fb : ℕ → ℝ}
    (haLen : P_ORD + 1 ≤ aM.length) (hbLen : P_ORD + 1 ≤ bM.length)
    (hfa : ∀ r ≤ P_ORD, InIv (fa r) (aM.getD r ivZero))
    (hfb : ∀ r ≤ P_ORD, InIv (fb r) (bM.getD r ivZero)) :
    ∀ (n k : ℕ) (sgn : Int) (base : ℝ) (acc : Iv),
      1 ≤ k → k + n ≤ P_ORD + 1 →
      (sgn = 1 ∧ k % 2 = 1 ∨ sgn = -1 ∧ k % 2 = 0) →
      InIv base acc →
      InIv (base + ∑ j ∈ Finset.range n,
          (-1 : ℝ) ^ (k + j - 1) / ((k + j : ℕ) : ℝ) *
            ∑ r ∈ Finset.range (k + j + 1), ((Nat.choose (k + j) r : ℕ) : ℝ) * (fa r * fb (k + j - r)))
        (evalM2LSeries aM bM n k sgn acc) := by
  intro n
  induction n with
  | zero => intro k sgn base acc _ _ _ hacc; simpa [evalM2LSeries] using hacc
  | succ n ih =>
    intro k sgn base acc hk1 hkn hsgn hacc
    have hkP : k ≤ P_ORD := by omega
    have hconv := convTerm_spec hkP haLen hbLen hfa hfb
    have hsc := InIv_scalePos (num := 1) (den := k) (by omega) hconv
    have hterm : InIv ((-1 : ℝ) ^ (k - 1) / (k : ℝ) *
        ∑ r ∈ Finset.range (k + 1), ((Nat.choose k r : ℕ) : ℝ) * (fa r * fb (k - r)))
        (if sgn < 0 then ivNeg (ivScalePos (convTerm k aM bM) 1 k) else ivScalePos (convTerm k aM bM) 1 k) := by
      rcases hsgn with ⟨rfl, hodd⟩ | ⟨rfl, heven⟩
      · have hpow : (-1 : ℝ) ^ (k - 1) = 1 := by
          obtain ⟨t, ht⟩ : ∃ t, k - 1 = 2 * t := ⟨(k - 1) / 2, by omega⟩
          rw [ht, pow_mul]; norm_num
        simp only [show ¬((1 : Int) < 0) by decide, ↓reduceIte, hpow]
        convert hsc using 1; ring
      · have hpow : (-1 : ℝ) ^ (k - 1) = -1 := by
          obtain ⟨t, ht⟩ : ∃ t, k - 1 = 2 * t + 1 := ⟨(k - 1) / 2, by omega⟩
          rw [ht, pow_succ, pow_mul]; norm_num
        simp only [show ((-1 : Int) < 0) by decide, ↓reduceIte, hpow]
        convert InIv_neg hsc using 1; ring
    have hsgn' : -sgn = 1 ∧ (k + 1) % 2 = 1 ∨ -sgn = -1 ∧ (k + 1) % 2 = 0 := by
      rcases hsgn with ⟨rfl, hodd⟩ | ⟨rfl, heven⟩
      · exact Or.inr ⟨rfl, by omega⟩
      · exact Or.inl ⟨rfl, by omega⟩
    have hrec := ih (k + 1) (-sgn) _ (ivAdd acc _) (by omega) (by omega) hsgn' (InIv_add hacc hterm)
    unfold evalM2LSeries
    dsimp only
    convert hrec using 1
    rw [Finset.sum_range_succ']
    have hcongr : ∑ j ∈ Finset.range n,
        (-1 : ℝ) ^ (k + 1 + j - 1) / ((k + 1 + j : ℕ) : ℝ) *
          ∑ r ∈ Finset.range (k + 1 + j + 1), ((Nat.choose (k + 1 + j) r : ℕ) : ℝ) * (fa r * fb (k + 1 + j - r)) =
        ∑ j ∈ Finset.range n,
          (-1 : ℝ) ^ (k + (j + 1) - 1) / ((k + (j + 1) : ℕ) : ℝ) *
            ∑ r ∈ Finset.range (k + (j + 1) + 1), ((Nat.choose (k + (j + 1)) r : ℕ) : ℝ) * (fa r * fb (k + (j + 1) - r)) :=
      Finset.sum_congr rfl fun j _ => by simp only [show k + 1 + j = k + (j + 1) by omega]
    rw [hcongr]
    simp only [Nat.add_zero]
    ring

private theorem sumM2LConvList_spec :
    ∀ (cs : List Iv) (k : ℕ) (sgn : Int) (base : ℝ) (acc : Iv) (fc : ℕ → ℝ),
      1 ≤ k →
      (sgn = 1 ∧ k % 2 = 1 ∨ sgn = -1 ∧ k % 2 = 0) →
      InIv base acc →
      (∀ i < cs.length, InIv (fc (k + i)) (cs.getD i ivZero)) →
      InIv (base + ∑ j ∈ Finset.range cs.length, (-1 : ℝ) ^ (k + j - 1) / ((k + j : ℕ) : ℝ) * fc (k + j))
        (sumM2LConvList cs k sgn acc)
  | [], _, _, _, _, _, _, _, hacc, _ => by simpa [sumM2LConvList] using hacc
  | mk :: rest, k, sgn, base, acc, fc, hk1, hsgn, hacc, hfc => by
    have hmk : InIv (fc k) mk := by simpa using hfc 0 (Nat.succ_pos _)
    have hsc := InIv_scalePos (num := 1) (den := k) (by omega) hmk
    have hterm : InIv ((-1 : ℝ) ^ (k - 1) / (k : ℝ) * fc k)
        (if sgn < 0 then ivNeg (ivScalePos mk 1 k) else ivScalePos mk 1 k) := by
      rcases hsgn with ⟨rfl, hodd⟩ | ⟨rfl, heven⟩
      · have hpow : (-1 : ℝ) ^ (k - 1) = 1 := by
          obtain ⟨t, ht⟩ : ∃ t, k - 1 = 2 * t := ⟨(k - 1) / 2, by omega⟩
          rw [ht, pow_mul]; norm_num
        simp only [show ¬((1 : Int) < 0) by decide, ↓reduceIte, hpow]
        convert hsc using 1; ring
      · have hpow : (-1 : ℝ) ^ (k - 1) = -1 := by
          obtain ⟨t, ht⟩ : ∃ t, k - 1 = 2 * t + 1 := ⟨(k - 1) / 2, by omega⟩
          rw [ht, pow_succ, pow_mul]; norm_num
        simp only [show ((-1 : Int) < 0) by decide, ↓reduceIte, hpow]
        convert InIv_neg hsc using 1; ring
    have hsgn' : -sgn = 1 ∧ (k + 1) % 2 = 1 ∨ -sgn = -1 ∧ (k + 1) % 2 = 0 := by
      rcases hsgn with ⟨rfl, hodd⟩ | ⟨rfl, heven⟩
      · exact Or.inr ⟨rfl, by omega⟩
      · exact Or.inl ⟨rfl, by omega⟩
    have hrec := sumM2LConvList_spec rest (k + 1) (-sgn) _ (ivAdd acc _) fc (by omega) hsgn' (InIv_add hacc hterm)
      (fun i hi => by
        have h := hfc (i + 1) (Nat.succ_lt_succ hi)
        simpa [show k + (i + 1) = k + 1 + i by omega] using h)
    unfold sumM2LConvList; dsimp only
    convert hrec using 1
    rw [List.length_cons, Finset.sum_range_succ']
    have hcongr : ∑ j ∈ Finset.range rest.length, (-1 : ℝ) ^ (k + 1 + j - 1) / ((k + 1 + j : ℕ) : ℝ) * fc (k + 1 + j) =
        ∑ j ∈ Finset.range rest.length, (-1 : ℝ) ^ (k + (j + 1) - 1) / ((k + (j + 1) : ℕ) : ℝ) * fc (k + (j + 1)) :=
      Finset.sum_congr rfl fun j _ => by simp only [show k + 1 + j = k + (j + 1) by omega]
    rw [hcongr]; simp only [Nat.add_zero]; ring

theorem evalM2LEnergy_analytic_err_gen (P : ℕ) {N : ℕ} {e G : ℕ → ℝ} {getKnot : Nat → Int}
    {getHeight getSlope : Nat → Iv}
    (hD : DataValid N e G getKnot getHeight getSlope)
    {A B : NodeData} (hA : NodeValid N e G A) (hB : NodeValid N e G B)
    (hsep : (A.2.2.2.1 + B.2.2.2.1).natAbs < (A.2.2.1 - B.2.2.1).natAbs) :
    let mA : ℝ := (A.2.2.1 : ℝ) / (S : ℝ)
    let hA_r : ℝ := (A.2.2.2.1 : ℝ) / (S : ℝ)
    let mB : ℝ := (B.2.2.1 : ℝ) / (S : ℝ)
    let hB_r : ℝ := (B.2.2.2.1 : ℝ) / (S : ℝ)
    let d : ℝ := mA - mB
    let α : ℝ := hA_r / d
    let β : ℝ := -hB_r / d
    let ρ : ℝ := (hA_r + hB_r) / |d|
    let T : ℝ := blockNormMoment e G A.1 A.2.1 mA hA_r 0 * blockNormMoment e G B.1 B.2.1 mB hB_r 0 * Real.log |d| +
        ∑ k ∈ Finset.range P, (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) *
          ∑ r ∈ Finset.range (k + 2), ((Nat.choose (k + 1) r : ℕ) : ℝ) *
            ((α ^ r * blockNormMoment e G A.1 A.2.1 mA hA_r r) *
             (β ^ (k + 1 - r) * blockNormMoment e G B.1 B.2.1 mB hB_r (k + 1 - r)))
    |blockEnergy e G A.1 A.2.1 B.1 B.2.1 - T| ≤
      ((A.2.2.2.2.1 : ℝ) / (S : ℝ)) * ((B.2.2.2.2.1 : ℝ) / (S : ℝ)) *
        (ρ ^ (P + 1) / (((P + 1 : ℕ) : ℝ) * (1 - ρ))) := by
  intro mA hA_r mB hB_r d α β ρ T
  obtain ⟨he, hG, _, _, _, _, _, _⟩ := hD
  obtain ⟨hAlo, hAhi, hAhPos, hAmL, hAmR, hAMlen, hAM, hAw, hAw0⟩ := hA
  obtain ⟨hBlo, hBhi, hBhPos, hBmL, hBmR, hBMlen, hBM, hBw, hBw0⟩ := hB
  have hadPos : 0 < (A.2.2.1 - B.2.2.1).natAbs := by omega
  have hhA_pos : 0 < hA_r := div_pos (by exact_mod_cast hAhPos) Sr_pos
  have hhB_pos : 0 < hB_r := div_pos (by exact_mod_cast hBhPos) Sr_pos
  have hd_eq : d = ((A.2.2.1 - B.2.2.1 : Int) : ℝ) / (S : ℝ) := by dsimp [d, mA, mB]; push_cast; ring
  have hd_abs : |d| = ((A.2.2.1 - B.2.2.1).natAbs : ℝ) / (S : ℝ) := by
    rw [hd_eq, abs_div, abs_of_pos Sr_pos]; simp
  have hd_ne : d ≠ 0 := by
    intro h0; have : |d| = 0 := by rw [h0, abs_zero]
    rw [hd_abs] at this
    have : (0 : ℝ) < ((A.2.2.1 - B.2.2.1).natAbs : ℝ) / (S : ℝ) := div_pos (by exact_mod_cast hadPos) Sr_pos
    linarith
  have hρ1 : ρ < 1 := by
    have hsum_pos : 0 < A.2.2.2.1 + B.2.2.2.1 := by omega
    have hnat_sum : ((A.2.2.2.1 + B.2.2.2.1).natAbs : Int) = A.2.2.2.1 + B.2.2.2.1 := by omega
    have hgtR : (A.2.2.2.1 : ℝ) + B.2.2.2.1 < ((A.2.2.1 - B.2.2.1).natAbs : ℝ) := by
      have hZ : ((A.2.2.2.1 + B.2.2.2.1).natAbs : Int) < ((A.2.2.1 - B.2.2.1).natAbs : Int) := by exact_mod_cast hsep
      rw [hnat_sum] at hZ
      have hR : ((A.2.2.2.1 + B.2.2.2.1 : Int) : ℝ) < (((A.2.2.1 - B.2.2.1).natAbs : Int) : ℝ) := Int.cast_lt.mpr hZ
      rwa [Int.cast_natCast, Int.cast_add] at hR
    dsimp [ρ, hA_r, hB_r]
    rw [hd_abs, ← add_div, div_div_div_cancel_right₀ Sr_pos.ne', div_lt_one (by exact_mod_cast hadPos : (0 : ℝ) < _)]
    exact hgtR
  have hρ0 : 0 ≤ ρ := div_nonneg (by linarith) (abs_nonneg d)
  by_cases hTriv : False
  · exact False.elim hTriv
  ·
    set R : ℝ := ρ ^ (P + 1) / (((P + 1 : ℕ) : ℝ) * (1 - ρ))
    have hR0 : 0 ≤ R := div_nonneg (pow_nonneg hρ0 _) (mul_nonneg (by positivity) (by linarith))
    set Ptay : ℝ → ℝ → ℝ := fun x y => Real.log |d| +
      ∑ k ∈ Finset.range P, (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) *
        ∑ r ∈ Finset.range (k + 2), ((Nat.choose (k + 1) r : ℕ) : ℝ) *
          (α * ((x - mA) / hA_r)) ^ r * (β * ((y - mB) / hB_r)) ^ (k + 1 - r)
    have hPtay_eq : ∀ k1 ∈ Finset.Ico A.1 A.2.1, ∀ k2 ∈ Finset.Ico B.1 B.2.1,
        |(∫ x, (∫ y, Real.log |x - y| * pwPiece e G k2 y) * pwPiece e G k1 x) -
          (∫ x, (∫ y, Ptay x y * pwPiece e G k2 y) * pwPiece e G k1 x)| ≤
          R * (∫ x, pwPiece e G k1 x) * (∫ y, pwPiece e G k2 y) := by
      intro k1 hk1 k2 hk2
      have hk1' := Finset.mem_Ico.mp hk1
      have hk2' := Finset.mem_Ico.mp hk2
      have hk1N : k1 < N := lt_of_lt_of_le hk1'.2 hAhi
      have hk2N : k2 < N := lt_of_lt_of_le hk2'.2 hBhi
      have hpw1 : ∀ x, 0 ≤ pwPiece e G k1 x := fun x => pwPiece_nonneg (hG k1 hk1N.le) (hG (k1 + 1) hk1N) x
      have hpw2 : ∀ y, 0 ≤ pwPiece e G k2 y := fun y => pwPiece_nonneg (hG k2 hk2N.le) (hG (k2 + 1) hk2N) y
      have hsupp1 : ∀ x, pwPiece e G k1 x ≠ 0 → |(x - mA) / hA_r| ≤ 1 := by
        intro x hx
        have hmem : e k1 ≤ x ∧ x < e (k1 + 1) := by
          by_contra hc; apply hx; unfold pwPiece; rw [ite_eq_right hc]
        have hlo_e := nodes_mono he hk1'.1 (hk1N.le)
        have hhi_e := nodes_mono he hk1'.2 hAhi
        rw [abs_div, abs_of_pos hhA_pos, div_le_one hhA_pos, abs_le]
        exact ⟨by linarith, by linarith⟩
      have hsupp2 : ∀ y, pwPiece e G k2 y ≠ 0 → |(y - mB) / hB_r| ≤ 1 := by
        intro y hy
        have hmem : e k2 ≤ y ∧ y < e (k2 + 1) := by
          by_contra hc; apply hy; unfold pwPiece; rw [ite_eq_right hc]
        have hlo_e := nodes_mono he hk2'.1 (hk2N.le)
        have hhi_e := nodes_mono he hk2'.2 hBhi
        rw [abs_div, abs_of_pos hhB_pos, div_le_one hhB_pos, abs_le]
        exact ⟨by linarith, by linarith⟩
      have hpoint : ∀ x y, pwPiece e G k1 x ≠ 0 → pwPiece e G k2 y ≠ 0 →
          |Real.log |x - y| - Ptay x y| ≤ R := by
        intro x y hx hy
        have hu := hsupp1 x hx
        have hv := hsupp2 y hy
        have h1 := log_abs_sub_norm_taylor hhA_pos.le hhB_pos.le hu hv hd_ne hρ1 P
        have hx_eq : mA + hA_r * ((x - mA) / hA_r) = x := by field_simp [hhA_pos.ne']; ring
        have hy_eq : mB + hB_r * ((y - mB) / hB_r) = y := by field_simp [hhB_pos.ne']; ring
        rw [hx_eq, hy_eq] at h1
        exact h1
      have hint_inner_log : ∀ x, Integrable (fun y => Real.log |x - y| * pwPiece e G k2 y) := fun x => by
        have hfun : (fun y => Real.log |x - y| * pwPiece e G k2 y) = fun y => Real.log (y - x) * pwPiece e G k2 y := by
          funext y; rw [Real.log_abs, ← Real.log_neg_eq_log, neg_sub]
        rw [hfun, mul_pwPiece_eq_indicator]
        exact (integrable_indicator_iff measurableSet_Ico).mpr
          ((intervalIntegrable_iff_integrableOn_Ico_of_le (he k2 hk2N).le).mp
            ((intervalIntegrable_log_sub x _ _).mul_continuousOn (continuous_pwAff e G k2).continuousOn))
      have mul_pw : ∀ (f : ℝ → ℝ) (k : ℕ),
          (fun y => f y * pwPiece e G k y) = Set.indicator (Set.Ico (e k) (e (k + 1))) (fun y => f y * pwAff e G k y) := by
        intro f k; funext y; unfold pwPiece pwAff
        by_cases hy : e k ≤ y ∧ y < e (k + 1)
        · rw [ite_eq_left hy, Set.indicator_of_mem (Set.mem_Ico.mpr hy)]
        · rw [ite_eq_right hy, Set.indicator_of_notMem (fun h' => hy (Set.mem_Ico.mp h')), mul_zero]
      have hcont_Ptay_y : ∀ x, Continuous (fun y => Ptay x y) := fun x => by
        dsimp [Ptay]; fun_prop
      have hint_inner_P : ∀ x, Integrable (fun y => Ptay x y * pwPiece e G k2 y) := fun x => by
        rw [mul_pw]
        exact (integrable_indicator_iff measurableSet_Ico).mpr
          (((hcont_Ptay_y x).mul (continuous_pwAff e G k2)).integrableOn_Icc.mono_set Ico_subset_Icc_self)
      have hinner_diff : ∀ x, pwPiece e G k1 x ≠ 0 →
          |(∫ y, Real.log |x - y| * pwPiece e G k2 y) - (∫ y, Ptay x y * pwPiece e G k2 y)| ≤
            R * ∫ y, pwPiece e G k2 y := by
        intro x hx
        rw [← integral_sub (hint_inner_log x) (hint_inner_P x), ← integral_const_mul, ← Real.norm_eq_abs]
        refine (norm_integral_le_integral_norm _).trans ?_
        refine integral_mono ((hint_inner_log x).sub (hint_inner_P x)).norm ((integrable_pwPiece e G k2).const_mul R) fun y => ?_
        rw [Real.norm_eq_abs, ← sub_mul, abs_mul, abs_of_nonneg (hpw2 y)]
        by_cases hy : pwPiece e G k2 y = 0
        · rw [hy, mul_zero, mul_zero]
        · exact mul_le_mul_of_nonneg_right (hpoint x y hx hy) (hpw2 y)
      have hint_outer_log : Integrable (fun x => (∫ y, Real.log |x - y| * pwPiece e G k2 y) * pwPiece e G k1 x) := by
        have hfun : (fun x => (∫ y, Real.log |x - y| * pwPiece e G k2 y) * pwPiece e G k1 x) =
            fun x => G k2 * (Hd (x - e k2) * pwPiece e G k1 x) -
              G (k2 + 1) * (Hd (x - e (k2 + 1)) * pwPiece e G k1 x) +
              slope e G k2 * (Hk (x - e k2) * pwPiece e G k1 x - Hk (x - e (k2 + 1)) * pwPiece e G k1 x) := by
          funext x; rw [integral_log_mul_pwPiece (he k2 hk2N) x]; ring
        rw [hfun]
        have hHd : ∀ c, Integrable (fun x => Hd (x - c) * pwPiece e G k1 x) := fun c => by
          rw [mul_pwPiece_eq_indicator]
          exact (integrable_indicator_iff measurableSet_Ico).mpr
            (((continuous_Hd.comp (continuous_id.sub continuous_const)).mul (continuous_pwAff e G k1)).integrableOn_Icc.mono_set Ico_subset_Icc_self)
        have hHk : ∀ c, Integrable (fun x => Hk (x - c) * pwPiece e G k1 x) := fun c => by
          rw [mul_pwPiece_eq_indicator]
          exact (integrable_indicator_iff measurableSet_Ico).mpr
            (((continuous_Hk.comp (continuous_id.sub continuous_const)).mul (continuous_pwAff e G k1)).integrableOn_Icc.mono_set Ico_subset_Icc_self)
        exact (((hHd _).const_mul _).sub ((hHd _).const_mul _)).add (((hHk _).sub (hHk _)).const_mul _)
      have hint_outer_P : Integrable (fun x => (∫ y, Ptay x y * pwPiece e G k2 y) * pwPiece e G k1 x) := by
        have hcont : Continuous (fun x => ∫ y, Ptay x y * pwPiece e G k2 y) := by
          have hexp : (fun x => ∫ y, Ptay x y * pwPiece e G k2 y) =
              fun x => Real.log |d| * (∫ y, pwPiece e G k2 y) +
                ∑ k ∈ Finset.range P, (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) *
                  ∑ r ∈ Finset.range (k + 2), ((Nat.choose (k + 1) r : ℕ) : ℝ) *
                    (α * ((x - mA) / hA_r)) ^ r * (β ^ (k + 1 - r) * ∫ y, ((y - mB) / hB_r) ^ (k + 1 - r) * pwPiece e G k2 y) := by
            funext x
            have hpoly_int : ∀ n : ℕ, Integrable (fun y => ((y - mB) / hB_r) ^ n * pwPiece e G k2 y) := fun n => by
              rw [mul_pw]
              exact (integrable_indicator_iff measurableSet_Ico).mpr
                ((((continuous_id.sub continuous_const).div_const hB_r).pow n |>.mul (continuous_pwAff e G k2)).integrableOn_Icc.mono_set Ico_subset_Icc_self)
            have hrewrite : (fun y => Ptay x y * pwPiece e G k2 y) =
                fun y => Real.log |d| * pwPiece e G k2 y +
                  ∑ k ∈ Finset.range P, ∑ r ∈ Finset.range (k + 2),
                    ((-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) * ((Nat.choose (k + 1) r : ℕ) : ℝ) *
                      (α * ((x - mA) / hA_r)) ^ r * β ^ (k + 1 - r)) *
                      (((y - mB) / hB_r) ^ (k + 1 - r) * pwPiece e G k2 y) := by
              funext y; dsimp [Ptay]
              rw [add_mul, Finset.sum_mul]
              congr 1
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ => by rw [mul_pow, mul_pow]; ring
            rw [hrewrite, integral_add ((integrable_pwPiece e G k2).const_mul _)
                (integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun r _ => (hpoly_int _).const_mul _),
              integral_const_mul, integral_finsetSum _ fun k _ => integrable_finsetSum _ fun r _ => (hpoly_int _).const_mul _]
            congr 1
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [integral_finsetSum _ fun r _ => (hpoly_int _).const_mul _, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => by rw [integral_const_mul]; ring
          rw [hexp]; fun_prop
        rw [mul_pw]
        exact (integrable_indicator_iff measurableSet_Ico).mpr
          ((hcont.mul (continuous_pwAff e G k1)).integrableOn_Icc.mono_set Ico_subset_Icc_self)
      rw [← integral_sub hint_outer_log hint_outer_P, ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hmul_const : R * (∫ x, pwPiece e G k1 x) * (∫ y, pwPiece e G k2 y) =
          ∫ x, (R * ∫ y, pwPiece e G k2 y) * pwPiece e G k1 x := by
        rw [integral_const_mul]; ring
      rw [hmul_const]
      refine integral_mono (hint_outer_log.sub hint_outer_P).norm ((integrable_pwPiece e G k1).const_mul _) fun x => ?_
      rw [Real.norm_eq_abs, ← sub_mul, abs_mul, abs_of_nonneg (hpw1 x)]
      by_cases hx : pwPiece e G k1 x = 0
      · rw [hx, mul_zero, mul_zero]
      · exact mul_le_mul_of_nonneg_right (hinner_diff x hx) (hpw1 x)
    have hT_eq : T = ∑ k1 ∈ Finset.Ico A.1 A.2.1, ∑ k2 ∈ Finset.Ico B.1 B.2.1,
        ∫ x, (∫ y, Ptay x y * pwPiece e G k2 y) * pwPiece e G k1 x := by
      have hpair : ∀ k1 k2, ∫ x, (∫ y, Ptay x y * pwPiece e G k2 y) * pwPiece e G k1 x =
          (∫ x, pwPiece e G k1 x) * (∫ y, pwPiece e G k2 y) * Real.log |d| +
          ∑ k ∈ Finset.range P, (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) *
            ∑ r ∈ Finset.range (k + 2), ((Nat.choose (k + 1) r : ℕ) : ℝ) *
              ((α ^ r * ∫ x, ((x - mA) / hA_r) ^ r * pwPiece e G k1 x) *
               (β ^ (k + 1 - r) * ∫ y, ((y - mB) / hB_r) ^ (k + 1 - r) * pwPiece e G k2 y)) := by
        intro k1 k2
        have mul_pw2 : ∀ (f : ℝ → ℝ) (k : ℕ),
            (fun y => f y * pwPiece e G k y) = Set.indicator (Set.Ico (e k) (e (k + 1))) (fun y => f y * pwAff e G k y) := by
          intro f k; funext y; unfold pwPiece pwAff
          by_cases hy : e k ≤ y ∧ y < e (k + 1)
          · rw [ite_eq_left hy, Set.indicator_of_mem (Set.mem_Ico.mpr hy)]
          · rw [ite_eq_right hy, Set.indicator_of_notMem (fun h' => hy (Set.mem_Ico.mp h')), mul_zero]
        have hpi1 : ∀ n : ℕ, Integrable (fun x => ((x - mA) / hA_r) ^ n * pwPiece e G k1 x) := fun n => by
          rw [mul_pw2]
          exact (integrable_indicator_iff measurableSet_Ico).mpr
            ((((continuous_id.sub continuous_const).div_const hA_r).pow n |>.mul (continuous_pwAff e G k1)).integrableOn_Icc.mono_set Ico_subset_Icc_self)
        have hpi2 : ∀ n : ℕ, Integrable (fun y => ((y - mB) / hB_r) ^ n * pwPiece e G k2 y) := fun n => by
          rw [mul_pw2]
          exact (integrable_indicator_iff measurableSet_Ico).mpr
            ((((continuous_id.sub continuous_const).div_const hB_r).pow n |>.mul (continuous_pwAff e G k2)).integrableOn_Icc.mono_set Ico_subset_Icc_self)
        have hinner : ∀ x, ∫ y, Ptay x y * pwPiece e G k2 y =
            Real.log |d| * (∫ y, pwPiece e G k2 y) +
            ∑ k ∈ Finset.range P, ∑ r ∈ Finset.range (k + 2),
              ((-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) * ((Nat.choose (k + 1) r : ℕ) : ℝ) *
                α ^ r * β ^ (k + 1 - r) * ∫ y, ((y - mB) / hB_r) ^ (k + 1 - r) * pwPiece e G k2 y) *
                ((x - mA) / hA_r) ^ r := by
          intro x
          have hrw : (fun y => Ptay x y * pwPiece e G k2 y) =
              fun y => Real.log |d| * pwPiece e G k2 y +
                ∑ k ∈ Finset.range P, ∑ r ∈ Finset.range (k + 2),
                  ((-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) * ((Nat.choose (k + 1) r : ℕ) : ℝ) *
                    α ^ r * β ^ (k + 1 - r) * ((x - mA) / hA_r) ^ r) *
                    (((y - mB) / hB_r) ^ (k + 1 - r) * pwPiece e G k2 y) := by
            funext y; dsimp [Ptay]; rw [add_mul, Finset.sum_mul]; congr 1
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => by rw [mul_pow, mul_pow]; ring
          rw [hrw, integral_add ((integrable_pwPiece e G k2).const_mul _)
              (integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun r _ => (hpi2 _).const_mul _),
            integral_const_mul, integral_finsetSum _ fun k _ => integrable_finsetSum _ fun r _ => (hpi2 _).const_mul _]
          congr 1
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [integral_finsetSum _ fun r _ => (hpi2 _).const_mul _]
          refine Finset.sum_congr rfl fun r _ => by rw [integral_const_mul]; ring
        have houter : (fun x => (∫ y, Ptay x y * pwPiece e G k2 y) * pwPiece e G k1 x) =
            fun x => (Real.log |d| * ∫ y, pwPiece e G k2 y) * pwPiece e G k1 x +
              ∑ k ∈ Finset.range P, ∑ r ∈ Finset.range (k + 2),
                ((-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) * ((Nat.choose (k + 1) r : ℕ) : ℝ) *
                  α ^ r * β ^ (k + 1 - r) * ∫ y, ((y - mB) / hB_r) ^ (k + 1 - r) * pwPiece e G k2 y) *
                  (((x - mA) / hA_r) ^ r * pwPiece e G k1 x) := by
          funext x; rw [hinner x, add_mul, Finset.sum_mul]; congr 1
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ => by ring
        rw [houter, integral_add ((integrable_pwPiece e G k1).const_mul _)
            (integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun r _ => (hpi1 _).const_mul _),
          integral_const_mul, integral_finsetSum _ fun k _ => integrable_finsetSum _ fun r _ => (hpi1 _).const_mul _]
        congr 1
        · ring
        · refine Finset.sum_congr rfl fun k _ => ?_
          rw [integral_finsetSum _ fun r _ => (hpi1 _).const_mul _, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => by rw [integral_const_mul]; ring
      simp_rw [hpair]
      simp only [Finset.sum_add_distrib]
      dsimp only [T]
      congr 1
      · unfold blockNormMoment
        simp only [pow_zero, one_mul]
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k1 _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
      · trans ∑ k ∈ Finset.range P, ∑ k1 ∈ Finset.Ico A.1 A.2.1, ∑ k2 ∈ Finset.Ico B.1 B.2.1,
            (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) *
              ∑ r ∈ Finset.range (k + 2), ((Nat.choose (k + 1) r : ℕ) : ℝ) *
                ((α ^ r * ∫ x, ((x - mA) / hA_r) ^ r * pwPiece e G k1 x) *
                 (β ^ (k + 1 - r) * ∫ y, ((y - mB) / hB_r) ^ (k + 1 - r) * pwPiece e G k2 y))
        · refine Finset.sum_congr rfl fun k _ => ?_
          have hmid : ∑ k1 ∈ Finset.Ico A.1 A.2.1, ∑ k2 ∈ Finset.Ico B.1 B.2.1,
              (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) *
                ∑ r ∈ Finset.range (k + 2), ((Nat.choose (k + 1) r : ℕ) : ℝ) *
                  ((α ^ r * ∫ x, ((x - mA) / hA_r) ^ r * pwPiece e G k1 x) *
                   (β ^ (k + 1 - r) * ∫ y, ((y - mB) / hB_r) ^ (k + 1 - r) * pwPiece e G k2 y)) =
              (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) *
                ∑ k1 ∈ Finset.Ico A.1 A.2.1, ∑ k2 ∈ Finset.Ico B.1 B.2.1,
                  ∑ r ∈ Finset.range (k + 2), ((Nat.choose (k + 1) r : ℕ) : ℝ) *
                    ((α ^ r * ∫ x, ((x - mA) / hA_r) ^ r * pwPiece e G k1 x) *
                     (β ^ (k + 1 - r) * ∫ y, ((y - mB) / hB_r) ^ (k + 1 - r) * pwPiece e G k2 y)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k1 _ => by rw [Finset.mul_sum]
          rw [hmid]; congr 1
          trans ∑ r ∈ Finset.range (k + 2), ∑ k1 ∈ Finset.Ico A.1 A.2.1, ∑ k2 ∈ Finset.Ico B.1 B.2.1,
              ((Nat.choose (k + 1) r : ℕ) : ℝ) *
                ((α ^ r * ∫ x, ((x - mA) / hA_r) ^ r * pwPiece e G k1 x) *
                 (β ^ (k + 1 - r) * ∫ y, ((y - mB) / hB_r) ^ (k + 1 - r) * pwPiece e G k2 y))
          · refine Finset.sum_congr rfl fun r _ => ?_
            unfold blockNormMoment
            rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k1 _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k1 _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k1 _ => Finset.sum_comm
    rw [hT_eq]
    unfold blockEnergy
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hsum_le : ∑ k1 ∈ Finset.Ico A.1 A.2.1,
        |(∑ k2 ∈ Finset.Ico B.1 B.2.1, ∫ x, (∫ y, Real.log |x - y| * pwPiece e G k2 y) * pwPiece e G k1 x) -
         (∑ k2 ∈ Finset.Ico B.1 B.2.1, ∫ x, (∫ y, Ptay x y * pwPiece e G k2 y) * pwPiece e G k1 x)| ≤
        R * (∑ k1 ∈ Finset.Ico A.1 A.2.1, ∫ x, pwPiece e G k1 x) *
            (∑ k2 ∈ Finset.Ico B.1 B.2.1, ∫ y, pwPiece e G k2 y) := by
      calc _ ≤ ∑ k1 ∈ Finset.Ico A.1 A.2.1, ∑ k2 ∈ Finset.Ico B.1 B.2.1,
              R * (∫ x, pwPiece e G k1 x) * (∫ y, pwPiece e G k2 y) := by
            refine Finset.sum_le_sum fun k1 hk1 => ?_
            rw [← Finset.sum_sub_distrib]
            exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k2 hk2 => hPtay_eq k1 hk1 k2 hk2)
        _ = _ := by
            symm
            rw [show R * (∑ k1 ∈ Finset.Ico A.1 A.2.1, ∫ x, pwPiece e G k1 x) =
                ∑ k1 ∈ Finset.Ico A.1 A.2.1, R * ∫ x, pwPiece e G k1 x from Finset.mul_sum _ _ _,
              Finset.sum_mul]
            refine Finset.sum_congr rfl fun k1 _ => Finset.mul_sum _ _ _
    refine hsum_le.trans ?_
    have hI1_0 : 0 ≤ ∑ k1 ∈ Finset.Ico A.1 A.2.1, ∫ x, pwPiece e G k1 x :=
      Finset.sum_nonneg fun k1 hk1 => integral_nonneg fun x =>
        pwPiece_nonneg (hG k1 (lt_of_lt_of_le (Finset.mem_Ico.mp hk1).2 hAhi).le)
          (hG (k1 + 1) (lt_of_lt_of_le (Finset.mem_Ico.mp hk1).2 hAhi)) x
    have hI2_0 : 0 ≤ ∑ k2 ∈ Finset.Ico B.1 B.2.1, ∫ y, pwPiece e G k2 y :=
      Finset.sum_nonneg fun k2 hk2 => integral_nonneg fun y =>
        pwPiece_nonneg (hG k2 (lt_of_lt_of_le (Finset.mem_Ico.mp hk2).2 hBhi).le)
          (hG (k2 + 1) (lt_of_lt_of_le (Finset.mem_Ico.mp hk2).2 hBhi)) y
    have hwA_le : ∑ k1 ∈ Finset.Ico A.1 A.2.1, ∫ x, pwPiece e G k1 x ≤ (A.2.2.2.2.1 : ℝ) / (S : ℝ) := by
      rw [le_div_iff₀ Sr_pos, mul_comm]; exact hAw
    have hwB_le : ∑ k2 ∈ Finset.Ico B.1 B.2.1, ∫ y, pwPiece e G k2 y ≤ (B.2.2.2.2.1 : ℝ) / (S : ℝ) := by
      rw [le_div_iff₀ Sr_pos, mul_comm]; exact hBw
    have hprod := mul_le_mul hwA_le hwB_le hI2_0 (div_nonneg (by exact_mod_cast hAw0) Sr_pos.le)
    have hmulR := mul_le_mul_of_nonneg_left hprod hR0
    linarith

private theorem evalM2LEnergy_analytic_err {N : ℕ} {e G : ℕ → ℝ} {getKnot : Nat → Int}
    {getHeight getSlope : Nat → Iv}
    (hD : DataValid N e G getKnot getHeight getSlope)
    {A B : NodeData} (hA : NodeValid N e G A) (hB : NodeValid N e G B)
    (hsep : isWellSep A.2.2.1 A.2.2.2.1 B.2.2.1 B.2.2.2.1 = true) :
    let mA : ℝ := (A.2.2.1 : ℝ) / (S : ℝ)
    let hA_r : ℝ := (A.2.2.2.1 : ℝ) / (S : ℝ)
    let mB : ℝ := (B.2.2.1 : ℝ) / (S : ℝ)
    let hB_r : ℝ := (B.2.2.2.1 : ℝ) / (S : ℝ)
    let d : ℝ := mA - mB
    let α : ℝ := hA_r / d
    let β : ℝ := -hB_r / d
    let ρ : ℝ := (hA_r + hB_r) / |d|
    let T : ℝ := blockNormMoment e G A.1 A.2.1 mA hA_r 0 * blockNormMoment e G B.1 B.2.1 mB hB_r 0 * Real.log |d| +
        ∑ k ∈ Finset.range P_ORD, (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) *
          ∑ r ∈ Finset.range (k + 2), ((Nat.choose (k + 1) r : ℕ) : ℝ) *
            ((α ^ r * blockNormMoment e G A.1 A.2.1 mA hA_r r) *
             (β ^ (k + 1 - r) * blockNormMoment e G B.1 B.2.1 mB hB_r (k + 1 - r)))
    |blockEnergy e G A.1 A.2.1 B.1 B.2.1 - T| ≤
      ((A.2.2.2.2.1 : ℝ) / (S : ℝ)) * ((B.2.2.2.2.1 : ℝ) / (S : ℝ)) *
        (ρ ^ (P_ORD + 1) / (((P_ORD + 1 : ℕ) : ℝ) * (1 - ρ))) := by
  simp only [isWellSep, Bool.and_eq_true, decide_eq_true_eq] at hsep
  exact evalM2LEnergy_analytic_err_gen P_ORD hD hA hB (by omega)

theorem evalM2LEnergy_sound {N : ℕ} {e G : ℕ → ℝ} {getKnot : Nat → Int} {getHeight getSlope : Nat → Iv}
    (hD : DataValid N e G getKnot getHeight getSlope)
    {A B : NodeData} (hA : NodeValid N e G A) (hB : NodeValid N e G B)
    (hsep : isWellSep A.2.2.1 A.2.2.2.1 B.2.2.1 B.2.2.2.1 = true)
    (hAdBnd : (A.2.2.1 - B.2.2.1).natAbs < S * 2 ^ 128) :
    InIv (blockEnergy e G A.1 A.2.1 B.1 B.2.1) (evalM2LEnergy A B) := by
  have hAnalytic := evalM2LEnergy_analytic_err hD hA hB hsep
  obtain ⟨_, _, hAhPos, _, _, hAMlen, hAM, _, hAw0⟩ := hA
  obtain ⟨_, _, hBhPos, _, _, hBMlen, hBM, _, hBw0⟩ := hB
  simp only [isWellSep, Bool.and_eq_true, decide_eq_true_eq] at hsep
  obtain ⟨hadPos, hadGt⟩ := hsep
  set mA : ℝ := (A.2.2.1 : ℝ) / (S : ℝ)
  set hA_r : ℝ := (A.2.2.2.1 : ℝ) / (S : ℝ)
  set mB : ℝ := (B.2.2.1 : ℝ) / (S : ℝ)
  set hB_r : ℝ := (B.2.2.2.1 : ℝ) / (S : ℝ)
  set d : ℝ := mA - mB
  have hhA_pos : 0 < hA_r := div_pos (by exact_mod_cast hAhPos) Sr_pos
  have hhB_pos : 0 < hB_r := div_pos (by exact_mod_cast hBhPos) Sr_pos
  have hd_eq : d = ((A.2.2.1 - B.2.2.1 : Int) : ℝ) / (S : ℝ) := by dsimp [d, mA, mB]; push_cast; ring
  have hd_abs : |d| = ((A.2.2.1 - B.2.2.1).natAbs : ℝ) / (S : ℝ) := by
    rw [hd_eq, abs_div, abs_of_pos Sr_pos]; simp
  set α : ℝ := hA_r / d
  set β : ℝ := -hB_r / d
  set ρ : ℝ := (hA_r + hB_r) / |d|
  have hρ_lt_quarter : ρ < 1 / 4 := by
    have hsum_pos : 0 < A.2.2.2.1 + B.2.2.2.1 := by omega
    have hnat_sum : ((A.2.2.2.1 + B.2.2.2.1).natAbs : Int) = A.2.2.2.1 + B.2.2.2.1 := by omega
    have hgtR : (4 : ℝ) * ((A.2.2.2.1 : ℝ) + B.2.2.2.1) < ((A.2.2.1 - B.2.2.1).natAbs : ℝ) := by
      have hZ : (4 * (A.2.2.2.1 + B.2.2.2.1).natAbs : Int) < ((A.2.2.1 - B.2.2.1).natAbs : Int) := by exact_mod_cast hadGt
      rw [hnat_sum] at hZ
      have hR : ((4 * (A.2.2.2.1 + B.2.2.2.1) : Int) : ℝ) < (((A.2.2.1 - B.2.2.1).natAbs : Int) : ℝ) := Int.cast_lt.mpr hZ
      rwa [Int.cast_natCast, Int.cast_mul, Int.cast_add, Int.cast_ofNat] at hR
    dsimp [ρ, hA_r, hB_r]
    rw [hd_abs, ← add_div, div_div_div_cancel_right₀ Sr_pos.ne', div_lt_iff₀ (by exact_mod_cast hadPos : (0 : ℝ) < _)]
    linarith
  have hρ1 : ρ < 1 := by linarith
  have hρ0 : 0 ≤ ρ := div_nonneg (by linarith) (abs_nonneg d)
  set T : ℝ := blockNormMoment e G A.1 A.2.1 mA hA_r 0 * blockNormMoment e G B.1 B.2.1 mB hB_r 0 * Real.log |d| +
      ∑ k ∈ Finset.range P_ORD, (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) *
        ∑ r ∈ Finset.range (k + 2), ((Nat.choose (k + 1) r : ℕ) : ℝ) *
          ((α ^ r * blockNormMoment e G A.1 A.2.1 mA hA_r r) *
           (β ^ (k + 1 - r) * blockNormMoment e G B.1 B.2.1 mB hB_r (k + 1 - r)))
  dsimp only at hAnalytic
  unfold evalM2LEnergy
  dsimp only
  have hlogd : InIv (Real.log |d|) (ivLogRat (A.2.2.1 - B.2.2.1).natAbs S) := by
    rw [hd_abs]
    have hS128 : S ≤ 2 ^ 128 := by decide
    exact InIv_logRat hadPos S_pos hAdBnd (by nlinarith)
  have hα_iv : InIv α (if 0 < A.2.2.1 - B.2.2.1 then
      (fdiv (A.2.2.2.1 * SI) (A.2.2.1 - B.2.2.1).natAbs, cdiv (A.2.2.2.1 * SI) (A.2.2.1 - B.2.2.1).natAbs)
    else (fdiv ((-A.2.2.2.1) * SI) (A.2.2.1 - B.2.2.1).natAbs, cdiv ((-A.2.2.2.1) * SI) (A.2.2.1 - B.2.2.1).natAbs)) := by
    split_ifs with hdpos
    · have hnat : ((A.2.2.1 - B.2.2.1).natAbs : ℝ) = ((A.2.2.1 - B.2.2.1 : Int) : ℝ) := by
        have hZ : ((A.2.2.1 - B.2.2.1).natAbs : Int) = A.2.2.1 - B.2.2.1 := by omega
        have hR := congrArg (Int.cast (R := ℝ)) hZ; rwa [Int.cast_natCast] at hR
      have heq : (S : ℝ) * α = ((A.2.2.2.1 * SI : Int) : ℝ) / ((A.2.2.1 - B.2.2.1).natAbs : ℝ) := by
        dsimp [α, hA_r]; rw [hd_eq, hnat]; push_cast; rw [SI_cast]; field_simp [Sr_pos.ne']
      exact ⟨by rw [heq]; exact fdiv_le hadPos, by rw [heq]; exact le_cdiv hadPos⟩
    · have hdneg : A.2.2.1 - B.2.2.1 < 0 := by omega
      have hnat : ((A.2.2.1 - B.2.2.1).natAbs : ℝ) = -((A.2.2.1 - B.2.2.1 : Int) : ℝ) := by
        have hZ : ((A.2.2.1 - B.2.2.1).natAbs : Int) = -(A.2.2.1 - B.2.2.1) := by omega
        have hR := congrArg (Int.cast (R := ℝ)) hZ; rwa [Int.cast_natCast, Int.cast_neg] at hR
      have heq : (S : ℝ) * α = (((-A.2.2.2.1) * SI : Int) : ℝ) / ((A.2.2.1 - B.2.2.1).natAbs : ℝ) := by
        dsimp [α, hA_r]; rw [hd_eq, hnat]; push_cast; rw [SI_cast]; field_simp [Sr_pos.ne']
      exact ⟨by rw [heq]; exact fdiv_le hadPos, by rw [heq]; exact le_cdiv hadPos⟩
  have hβ_iv : InIv β (if 0 < A.2.2.1 - B.2.2.1 then
      (fdiv ((-B.2.2.2.1) * SI) (A.2.2.1 - B.2.2.1).natAbs, cdiv ((-B.2.2.2.1) * SI) (A.2.2.1 - B.2.2.1).natAbs)
    else (fdiv (B.2.2.2.1 * SI) (A.2.2.1 - B.2.2.1).natAbs, cdiv (B.2.2.2.1 * SI) (A.2.2.1 - B.2.2.1).natAbs)) := by
    split_ifs with hdpos
    · have hnat : ((A.2.2.1 - B.2.2.1).natAbs : ℝ) = ((A.2.2.1 - B.2.2.1 : Int) : ℝ) := by
        have hZ : ((A.2.2.1 - B.2.2.1).natAbs : Int) = A.2.2.1 - B.2.2.1 := by omega
        have hR := congrArg (Int.cast (R := ℝ)) hZ; rwa [Int.cast_natCast] at hR
      have heq : (S : ℝ) * β = (((-B.2.2.2.1) * SI : Int) : ℝ) / ((A.2.2.1 - B.2.2.1).natAbs : ℝ) := by
        dsimp [β, hB_r]; rw [hd_eq, hnat]; push_cast; rw [SI_cast]; field_simp [Sr_pos.ne']
      exact ⟨by rw [heq]; exact fdiv_le hadPos, by rw [heq]; exact le_cdiv hadPos⟩
    · have hdneg : A.2.2.1 - B.2.2.1 < 0 := by omega
      have hnat : ((A.2.2.1 - B.2.2.1).natAbs : ℝ) = -((A.2.2.1 - B.2.2.1 : Int) : ℝ) := by
        have hZ : ((A.2.2.1 - B.2.2.1).natAbs : Int) = -(A.2.2.1 - B.2.2.1) := by omega
        have hR := congrArg (Int.cast (R := ℝ)) hZ; rwa [Int.cast_natCast, Int.cast_neg] at hR
      have heq : (S : ℝ) * β = ((B.2.2.2.1 * SI : Int) : ℝ) / ((A.2.2.1 - B.2.2.1).natAbs : ℝ) := by
        dsimp [β, hB_r]; rw [hd_eq, hnat]; push_cast; rw [SI_cast]; field_simp [Sr_pos.ne']
      exact ⟨by rw [heq]; exact fdiv_le hadPos, by rw [heq]; exact le_cdiv hadPos⟩
  obtain ⟨hapw_len, hapw⟩ := ivPowList_spec hα_iv P_ORD
  obtain ⟨hbpw_len, hbpw⟩ := ivPowList_spec hβ_iv P_ORD
  obtain ⟨haM_len, haM⟩ := ivZipMul_spec hapw_len hAMlen (fun k hk => hapw k (by omega)) (fun k hk => hAM k (by omega))
  obtain ⟨hbM_len, hbM⟩ := ivZipMul_spec hbpw_len hBMlen (fun k hk => hbpw k (by omega)) (fun k hk => hBM k (by omega))
  have hm0A : InIv (blockNormMoment e G A.1 A.2.1 mA hA_r 0) (A.2.2.2.2.2.headD ivZero) := by
    have := hAM 0 (Nat.zero_le _); cases h : A.2.2.2.2.2 <;> simp_all
  have hm0B : InIv (blockNormMoment e G B.1 B.2.1 mB hB_r 0) (B.2.2.2.2.2.headD ivZero) := by
    have := hBM 0 (Nat.zero_le _); cases h : B.2.2.2.2.2 <;> simp_all
  have hacc0 : InIv (Real.log |d| * (blockNormMoment e G A.1 A.2.1 mA hA_r 0 * blockNormMoment e G B.1 B.2.1 mB hB_r 0))
      (ivMul (ivLogRat (A.2.2.1 - B.2.2.1).natAbs S) (ivMul (A.2.2.2.2.2.headD ivZero) (B.2.2.2.2.2.headD ivZero))) :=
    InIv_mul hlogd (InIv_mul hm0A hm0B)
  have hser := evalM2LSeries_spec (le_of_eq haM_len.symm) (le_of_eq hbM_len.symm)
    (fun r hr => haM r (by omega)) (fun r hr => hbM r (by omega))
    P_ORD 1 1 _ _ le_rfl le_rfl (Or.inl ⟨rfl, rfl⟩) hacc0
  have hT_iv : InIv T (evalM2LAcc
      (ivZipMul (ivPowList (if 0 < A.2.2.1 - B.2.2.1 then
          (fdiv (A.2.2.2.1 * SI) (A.2.2.1 - B.2.2.1).natAbs, cdiv (A.2.2.2.1 * SI) (A.2.2.1 - B.2.2.1).natAbs)
        else (fdiv ((-A.2.2.2.1) * SI) (A.2.2.1 - B.2.2.1).natAbs, cdiv ((-A.2.2.2.1) * SI) (A.2.2.1 - B.2.2.1).natAbs)) P_ORD) A.2.2.2.2.2)
      (ivZipMul (ivPowList (if 0 < A.2.2.1 - B.2.2.1 then
          (fdiv ((-B.2.2.2.1) * SI) (A.2.2.1 - B.2.2.1).natAbs, cdiv ((-B.2.2.2.1) * SI) (A.2.2.1 - B.2.2.1).natAbs)
        else (fdiv (B.2.2.2.1 * SI) (A.2.2.1 - B.2.2.1).natAbs, cdiv (B.2.2.2.1 * SI) (A.2.2.1 - B.2.2.1).natAbs)) P_ORD) B.2.2.2.2.2)
      (ivMul (ivLogRat (A.2.2.1 - B.2.2.1).natAbs S) (ivMul (A.2.2.2.2.2.headD ivZero) (B.2.2.2.2.2.headD ivZero)))) := by
    unfold evalM2LAcc
    cases hkr : kronConvBinomOpt _ _ with
    | none =>
      have hEq : Real.log |d| * (blockNormMoment e G A.1 A.2.1 mA hA_r 0 * blockNormMoment e G B.1 B.2.1 mB hB_r 0) +
          ∑ j ∈ Finset.range P_ORD, (-1 : ℝ) ^ (1 + j - 1) / ((1 + j : ℕ) : ℝ) *
            ∑ r ∈ Finset.range (1 + j + 1), ((Nat.choose (1 + j) r : ℕ) : ℝ) *
              ((α ^ r * blockNormMoment e G A.1 A.2.1 mA hA_r r) *
               (β ^ (1 + j - r) * blockNormMoment e G B.1 B.2.1 mB hB_r (1 + j - r))) = T := by
        refine congrArg₂ (· + ·) (mul_comm _ _) ?_
        refine Finset.sum_congr rfl fun j _ => ?_
        have h1 : 1 + j - 1 = j := Nat.add_sub_cancel_left 1 j
        have h2 : 1 + j = j + 1 := Nat.add_comm 1 j
        rw [h1, h2]
      rwa [hEq] at hser
    | some cs =>
      have hP14 : P_ORD = 14 := rfl
      obtain ⟨hcsLen, hcs⟩ := kronConvBinomOpt_spec haM_len hbM_len
        (fun r hr => haM r (by omega)) (fun r hr => hbM r (by omega)) hkr
      have htailLen : cs.tail.length = P_ORD := by
        cases hcs' : cs with
        | nil => rw [hcs'] at hcsLen; simp at hcsLen
        | cons _ _ => rw [hcs'] at hcsLen; simp at hcsLen ⊢; omega
      have hsum := sumM2LConvList_spec cs.tail 1 1 _ _
        (fun k => ∑ r ∈ Finset.range (k + 1), ((Nat.choose k r : ℕ) : ℝ) *
          ((α ^ r * blockNormMoment e G A.1 A.2.1 mA hA_r r) * (β ^ (k - r) * blockNormMoment e G B.1 B.2.1 mB hB_r (k - r))))
        le_rfl (Or.inl ⟨rfl, rfl⟩) hacc0 (fun i hi => by
          cases hcs' : cs with
          | nil => rw [hcs'] at hcsLen; simp at hcsLen
          | cons _ _ =>
            have h1 := hcs (1 + i) (by rw [htailLen] at hi; omega)
            rw [hcs'] at h1; simpa [Nat.add_comm 1 i] using h1)
      have hEq : Real.log |d| * (blockNormMoment e G A.1 A.2.1 mA hA_r 0 * blockNormMoment e G B.1 B.2.1 mB hB_r 0) +
          ∑ j ∈ Finset.range cs.tail.length, (-1 : ℝ) ^ (1 + j - 1) / ((1 + j : ℕ) : ℝ) *
            ∑ r ∈ Finset.range (1 + j + 1), ((Nat.choose (1 + j) r : ℕ) : ℝ) *
              ((α ^ r * blockNormMoment e G A.1 A.2.1 mA hA_r r) *
               (β ^ (1 + j - r) * blockNormMoment e G B.1 B.2.1 mB hB_r (1 + j - r))) = T := by
        rw [htailLen]
        refine congrArg₂ (· + ·) (mul_comm _ _) ?_
        refine Finset.sum_congr rfl fun j _ => ?_
        have h1 : 1 + j - 1 = j := Nat.add_sub_cancel_left 1 j
        have h2 : 1 + j = j + 1 := Nat.add_comm 1 j
        rw [h1, h2]
      rwa [hEq] at hsum
  set rhoHi := cdiv ((A.2.2.2.1 + B.2.2.2.1) * SI) (A.2.2.1 - B.2.2.1).natAbs
  have hrhoHi : (S : ℝ) * ρ ≤ (rhoHi : ℝ) := by
    have heq : (S : ℝ) * ρ = (((A.2.2.2.1 + B.2.2.2.1) * SI : Int) : ℝ) / ((A.2.2.1 - B.2.2.1).natAbs : ℝ) := by
      dsimp [ρ, hA_r, hB_r]; rw [hd_abs]; push_cast; rw [SI_cast]; field_simp [Sr_pos.ne']
    rw [heq]; exact le_cdiv hadPos
  have hrhoHi_lt_SI : rhoHi < SI := by
    have h4 : 4 * (A.2.2.2.1 + B.2.2.2.1) < ((A.2.2.1 - B.2.2.1).natAbs : Int) := by
      have hpos : 0 < A.2.2.2.1 + B.2.2.2.1 := by omega
      have : ((A.2.2.2.1 + B.2.2.2.1).natAbs : Int) = A.2.2.2.1 + B.2.2.2.1 := by omega
      omega
    have hcd : (rhoHi : ℝ) < (S : ℝ) := by
      unfold rhoHi
      rw [cdiv_eq_neg_ediv hadPos]
      have h1 : (A.2.2.2.1 + B.2.2.2.1) * SI < (SI - 1) * ((A.2.2.1 - B.2.2.1).natAbs : Int) := by
        have hS4 : (4 : Int) ≤ SI := by decide
        nlinarith
      have hdiv : -Int.ediv (-((A.2.2.2.1 + B.2.2.2.1) * SI)) ((A.2.2.1 - B.2.2.1).natAbs : Int) ≤ SI - 1 := by
        have hpos : (0 : Int) < ((A.2.2.1 - B.2.2.1).natAbs : Int) := by exact_mod_cast hadPos
        have h3 := Int.le_ediv_of_mul_le hpos (by linarith : (-(SI - 1)) * ((A.2.2.1 - B.2.2.1).natAbs : Int) ≤ -((A.2.2.2.1 + B.2.2.2.1) * SI))
        change -((-((A.2.2.2.1 + B.2.2.2.1) * SI)) / ((A.2.2.1 - B.2.2.1).natAbs : Int)) ≤ SI - 1
        linarith
      have hcast : ((-Int.ediv (-((A.2.2.2.1 + B.2.2.2.1) * SI)) ((A.2.2.1 - B.2.2.1).natAbs : Int) : Int) : ℝ) ≤ ((SI - 1 : Int) : ℝ) :=
        Int.cast_le.mpr hdiv
      rw [Int.cast_sub, Int.cast_one, SI_cast] at hcast
      linarith
    have : (rhoHi : ℝ) < (SI : ℝ) := by rwa [SI_cast]
    exact_mod_cast this
  have hrpw := powCeilS_spec hρ0 hrhoHi (P_ORD + 1) 1 SI zero_le_one (by simp [SI_cast])
  simp only [one_mul] at hrpw
  have htail_le : (S : ℝ) * (((A.2.2.2.2.1 : ℝ) / (S : ℝ)) * ((B.2.2.2.2.1 : ℝ) / (S : ℝ)) *
      (ρ ^ (P_ORD + 1) / (((P_ORD + 1 : ℕ) : ℝ) * (1 - ρ)))) ≤
      (cdiv (cshrS (cshrS (A.2.2.2.2.1 * B.2.2.2.2.1) * powCeilS rhoHi (P_ORD + 1) SI) * SI)
        ((P_ORD + 1) * (SI - rhoHi).natAbs) : ℝ) := by
    have h1m_pos : 0 < (SI - rhoHi).natAbs := by omega
    have h1m_cast : ((SI - rhoHi).natAbs : ℝ) = (S : ℝ) - (rhoHi : ℝ) := by
      have hZ : ((SI - rhoHi).natAbs : Int) = SI - rhoHi := by omega
      have hR := congrArg (Int.cast (R := ℝ)) hZ
      rwa [Int.cast_natCast, Int.cast_sub, SI_cast] at hR
    have h1m_le : (S : ℝ) - (rhoHi : ℝ) ≤ (S : ℝ) * (1 - ρ) := by linarith
    have h1m_rpos : 0 < (S : ℝ) - (rhoHi : ℝ) := by rw [← h1m_cast]; exact_mod_cast h1m_pos
    have hww : ((A.2.2.2.2.1 : ℝ) * (B.2.2.2.2.1 : ℝ)) / (S : ℝ) ≤ (cshrS (A.2.2.2.2.1 * B.2.2.2.2.1) : ℝ) := by
      simpa [Int.cast_mul] using le_cshrS (A.2.2.2.2.1 * B.2.2.2.2.1)
    have hww0 : 0 ≤ ((A.2.2.2.2.1 : ℝ) * (B.2.2.2.2.1 : ℝ)) / (S : ℝ) :=
      div_nonneg (mul_nonneg (by exact_mod_cast hAw0) (by exact_mod_cast hBw0)) Sr_pos.le
    have hnum_le : ((A.2.2.2.2.1 : ℝ) * (B.2.2.2.2.1 : ℝ)) / (S : ℝ) * ((S : ℝ) * ρ ^ (P_ORD + 1)) / (S : ℝ) ≤
        (cshrS (cshrS (A.2.2.2.2.1 * B.2.2.2.2.1) * powCeilS rhoHi (P_ORD + 1) SI) : ℝ) := by
      refine le_trans ?_ (le_cshrS _)
      apply div_le_div_of_nonneg_right _ Sr_pos.le
      rw [Int.cast_mul]
      exact mul_le_mul hww hrpw (mul_nonneg Sr_pos.le (pow_nonneg hρ0 _)) (hww0.trans hww)
    have hden_pos : 0 < (P_ORD + 1) * (SI - rhoHi).natAbs := Nat.mul_pos (Nat.succ_pos _) h1m_pos
    refine le_trans ?_ (le_cdiv hden_pos)
    rw [Int.cast_mul, SI_cast, Nat.cast_mul, h1m_cast]
    have hPpos : (0 : ℝ) < ((P_ORD + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    have h1rpos : 0 < 1 - ρ := by linarith
    have hlhs : (S : ℝ) * ((A.2.2.2.2.1 : ℝ) / (S : ℝ) * ((B.2.2.2.2.1 : ℝ) / (S : ℝ)) *
        (ρ ^ (P_ORD + 1) / (((P_ORD + 1 : ℕ) : ℝ) * (1 - ρ)))) =
        (((A.2.2.2.2.1 : ℝ) * (B.2.2.2.2.1 : ℝ)) / (S : ℝ) * ((S : ℝ) * ρ ^ (P_ORD + 1)) / (S : ℝ)) * (S : ℝ) /
          (((P_ORD + 1 : ℕ) : ℝ) * ((S : ℝ) * (1 - ρ))) := by
      field_simp [Sr_pos.ne', hPpos.ne', h1rpos.ne']
    rw [hlhs]
    have hnum0 : 0 ≤ (cshrS (cshrS (A.2.2.2.2.1 * B.2.2.2.2.1) * powCeilS rhoHi (P_ORD + 1) SI) : ℝ) :=
      le_trans (div_nonneg (mul_nonneg hww0 (mul_nonneg Sr_pos.le (pow_nonneg hρ0 _))) Sr_pos.le) hnum_le
    exact div_le_div₀ (mul_nonneg hnum0 Sr_pos.le)
      (mul_le_mul_of_nonneg_right hnum_le Sr_pos.le)
      (mul_pos hPpos h1m_rpos)
      (mul_le_mul_of_nonneg_left h1m_le hPpos.le)
  have hErrS := mul_le_mul_of_nonneg_left hAnalytic Sr_pos.le
  conv_lhs at hErrS => rw [← abs_of_pos Sr_pos, ← abs_mul, mul_sub]
  have hAbs := abs_le.mp (hErrS.trans htail_le)
  rcases hT_iv with ⟨hT1, hT2⟩
  refine ⟨?_, ?_⟩ <;> (push_cast; linarith)

end Trace86.Fmm

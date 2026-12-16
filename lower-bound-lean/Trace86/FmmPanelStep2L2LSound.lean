module

public import Trace86.FmmPanelStep2
public import Trace86.FmmNatFastSound4
public import Trace86.FmmNatFastSound5
public import Trace86.FmmNatFastSound6
public import Trace86.FmmPanelSound6
public import Trace86.FmmPureNatSound2
import Trace86.Cert.Polys

@[expose] public section

open Real AuxCore

namespace Trace86.Fmm

private lemma int_add_eq (a b : Int) : Int.add a b = a + b := rfl
private lemma int_sub_eq (a b : Int) : Int.sub a b = a - b := rfl
private lemma int_mul_eq (a b : Int) : Int.mul a b = a * b := rfl

private lemma list_eq_9_s2 {α : Type*} {l : List α} (h : l.length = 9) :
    ∃ x0 x1 x2 x3 x4 x5 x6 x7 x8, l = [x0, x1, x2, x3, x4, x5, x6, x7, x8] := by
  cases l with | nil => simp at h | cons x0 l =>
  cases l with | nil => simp at h | cons x1 l =>
  cases l with | nil => simp at h | cons x2 l =>
  cases l with | nil => simp at h | cons x3 l =>
  cases l with | nil => simp at h | cons x4 l =>
  cases l with | nil => simp at h | cons x5 l =>
  cases l with | nil => simp at h | cons x6 l =>
  cases l with | nil => simp at h | cons x7 l =>
  cases l with | nil => simp at h | cons x8 l =>
  cases l with | cons _ _ => simp at h | nil =>
  exact ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, rfl⟩

def LocalPolyEnclVar (f : ℝ → ℝ) (m h : ℝ) (L : LocalPoly) : Prop :=
  ∀ u : ℝ, |u| ≤ 1 →
    ∃ c : ℕ → ℝ,
      (∀ j < L.length, InIv (c j) (L.getD j ivZero)) ∧
      f (m + h * u) = ∑ j ∈ Finset.range L.length, c j * u ^ j

theorem LocalPolyEncl.toVar {f : ℝ → ℝ} {m h : ℝ} {L : LocalPoly}
    (hL : LocalPolyEncl f m h L) : LocalPolyEnclVar f m h L := by
  obtain ⟨hlen, hpt⟩ := hL
  intro u hu
  obtain ⟨c, hc, heq⟩ := hpt u hu
  refine ⟨c, fun j hj => hc j (by omega), by rw [hlen]; exact heq⟩

theorem LocalPolyEnclVar.toLocalPolyEncl {f : ℝ → ℝ} {m h : ℝ} {L : LocalPoly}
    (hlen : L.length = 15) (hL : LocalPolyEnclVar f m h L) : LocalPolyEncl f m h L := by
  refine ⟨hlen, fun u hu => ?_⟩
  obtain ⟨c, hc, heq⟩ := hL u hu
  exact ⟨c, fun j hj => hc j (by dsimp [P_ORD] at hj; omega), by dsimp [P_ORD]; rw [← hlen]; exact heq⟩

theorem LocalPolyEnclVar_pad6 {f : ℝ → ℝ} {m h : ℝ} {L : LocalPoly}
    (hlen : L.length = 9) (hL : LocalPolyEnclVar f m h L) :
    LocalPolyEncl f m h (L ++ [ivZero, ivZero, ivZero, ivZero, ivZero, ivZero]) := by
  have hlen15 : (L ++ [ivZero, ivZero, ivZero, ivZero, ivZero, ivZero]).length = P_ORD + 1 := by
    simp [hlen, P_ORD]
  refine ⟨hlen15, fun u hu => ?_⟩
  obtain ⟨c, hc, heq⟩ := hL u hu
  refine ⟨fun j => if j < 9 then c j else 0, fun j hj => ?_, ?_⟩
  · by_cases hj9 : j < 9
    · simp only [hj9, ↓reduceIte]
      have hget : (L ++ [ivZero, ivZero, ivZero, ivZero, ivZero, ivZero]).getD j ivZero = L.getD j ivZero := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : j < L.length)]
      rw [hget]; exact hc j (by omega)
    · simp only [hj9, ↓reduceIte]
      have hget : (L ++ [ivZero, ivZero, ivZero, ivZero, ivZero, ivZero]).getD j ivZero = ivZero := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : L.length ≤ j)]
        have hidx : j - L.length < 6 := by dsimp [P_ORD] at hj; omega
        interval_cases (j - L.length) <;> rfl
      rw [hget]; exact InIv_zero
  · rw [heq, hlen]
    have hsplit : ∑ j ∈ Finset.range (P_ORD + 1), (if j < 9 then c j else 0) * u ^ j =
        ∑ j ∈ Finset.range 9, c j * u ^ j := by
      have h15 : P_ORD + 1 = 9 + 6 := rfl
      rw [h15, Finset.sum_range_add]
      have h1 : ∑ x ∈ Finset.range 9, (if x < 9 then c x else 0) * u ^ x = ∑ x ∈ Finset.range 9, c x * u ^ x :=
        Finset.sum_congr rfl fun x hx => by simp [Finset.mem_range.mp hx]
      have h2 : ∑ x ∈ Finset.range 6, (if 9 + x < 9 then c (9 + x) else 0) * u ^ (9 + x) = 0 :=
        Finset.sum_eq_zero fun x _ => by simp
      rw [h1, h2, add_zero]
    exact hsplit.symm

theorem LocalPolyEnclVar_add_15 {f g : ℝ → ℝ} {m h : ℝ} {L D : LocalPoly}
    (hLlen : L.length = 9 ∨ L.length = 15) (hL : LocalPolyEnclVar f m h L)
    (hD : LocalPolyEncl g m h D) :
    (listIvAdd L D).length = 15 ∧ LocalPolyEnclVar (fun x => f x + g x) m h (listIvAdd L D) := by
  obtain ⟨hDlen, hDpt⟩ := hD
  have hD15 : D.length = 15 := hDlen
  rcases hLlen with h9 | h15
  · have hpad : listIvAdd L D = listIvAdd (L ++ [ivZero, ivZero, ivZero, ivZero, ivZero, ivZero]) D := by
      have hgo : ∀ (xs ys : List Iv), xs.length ≤ ys.length →
          listIvAdd xs ys = listIvAdd (xs ++ List.replicate (ys.length - xs.length) ivZero) ys := by
        intro xs
        induction xs with
        | nil =>
          intro ys _
          have hrep : ∀ zs : List Iv, listIvAdd (List.replicate zs.length ivZero) zs = zs := by
            intro zs; induction zs with
            | nil => rfl
            | cons z zs ih =>
              simp only [List.length_cons, List.replicate_succ, listIvAdd]
              have hz : ivAdd ivZero z = z := by
                rcases z with ⟨z1, z2⟩; exact Prod.ext (Int.zero_add z1) (Int.zero_add z2)
              rw [hz, ih]
          simpa [listIvAdd] using (hrep ys).symm
        | cons x xs ih =>
          intro ys hle
          cases ys with
          | nil => simp at hle
          | cons y ys =>
            simp only [List.length_cons] at hle ⊢
            have hsub : ys.length + 1 - (xs.length + 1) = ys.length - xs.length := by omega
            rw [hsub]; simp only [listIvAdd, List.cons_append]; rw [ih ys (by omega)]
      have h := hgo L D (by omega)
      have hsub : D.length - L.length = 6 := by omega
      rw [hsub] at h; exact h
    rw [hpad]
    have hadd := LocalPolyEncl_add (LocalPolyEnclVar_pad6 h9 hL) ⟨hDlen, hDpt⟩
    exact ⟨hadd.1, hadd.toVar⟩
  · have hadd := LocalPolyEncl_add (hL.toLocalPolyEncl h15) ⟨hDlen, hDpt⟩
    exact ⟨hadd.1, hadd.toVar⟩

theorem LocalPolyEnclVar_toPoly3 {fL : ℝ → ℝ} {cBaseR : ℝ} {cBase : Iv} {mP hP : Int} {Lcur : LocalPoly}
    (hcBase : InIv cBaseR cBase) (hL : LocalPolyEnclVar fL ((mP : ℝ) / S) ((hP : ℝ) / S) Lcur) :
    let l0 := Lcur.getD 0 ivZero; let l1 := Lcur.getD 1 ivZero
    let l2 := Lcur.getD 2 ivZero; let l3 := Lcur.getD 3 ivZero
    let lTail := sumAbsHi (Lcur.drop 4)
    let c0a := ivAdd (ivAdd cBase (mP, mP)) l0
    Poly3Encl (fun x => cBaseR + x + fL x) ((mP : ℝ) / S) ((hP : ℝ) / S)
      ((Int.sub c0a.1 lTail, Int.add c0a.2 lTail), ivAdd (hP, hP) l1, l2, l3) := by
  dsimp only
  intro u hu
  obtain ⟨c, hc, hfeq⟩ := hL u hu
  have hc_pad : ∀ j, InIv (if j < Lcur.length then c j else 0) (Lcur.getD j ivZero) := fun j => by
    by_cases hj : j < Lcur.length
    · simpa [hj] using hc j hj
    · simp only [hj, ↓reduceIte]
      have hnone : Lcur.getD j ivZero = ivZero := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hj), Option.getD_none]
      rw [hnone]; exact InIv_zero
  let cp : ℕ → ℝ := fun j => if j < Lcur.length then c j else 0
  let tailVal : ℝ := ∑ j ∈ Finset.range (Lcur.drop 4).length, cp (j + 4) * u ^ (j + 4)
  have htailBnd : (S : ℝ) * |tailVal| ≤ (sumAbsHi (Lcur.drop 4) : ℝ) := by
    have hdrop : ∀ i < (Lcur.drop 4).length, InIv (cp (i + 4)) ((Lcur.drop 4).getD i ivZero) := fun i hi => by
      have hget : (Lcur.drop 4).getD i ivZero = Lcur.getD (i + 4) ivZero := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_comm]
      rw [hget]; exact hc_pad (i + 4)
    have hs := sumAbsHi_bound (Lcur.drop 4) (fun i => cp (i + 4)) hdrop
    have habs : |tailVal| ≤ ∑ j ∈ Finset.range (Lcur.drop 4).length, |cp (j + 4)| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul, abs_pow]
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg u) hu)
    exact (mul_le_mul_of_nonneg_left habs Sr_pos.le).trans hs
  have hmP_iv : InIv ((mP : ℝ) / S) (mP, mP) := by
    dsimp [InIv]; rw [mul_div_cancel₀ _ Sr_pos.ne']; exact ⟨le_rfl, le_rfl⟩
  have hhP_iv : InIv ((hP : ℝ) / S) (hP, hP) := by
    dsimp [InIv]; rw [mul_div_cancel₀ _ Sr_pos.ne']; exact ⟨le_rfl, le_rfl⟩
  have hc0a : InIv (cBaseR + (mP : ℝ) / S + cp 0) (ivAdd (ivAdd cBase (mP, mP)) (Lcur.getD 0 ivZero)) :=
    InIv_add (InIv_add hcBase hmP_iv) (hc_pad 0)
  have hc0_tot : InIv (cBaseR + (mP : ℝ) / S + cp 0 + tailVal)
      (Int.sub (ivAdd (ivAdd cBase (mP, mP)) (Lcur.getD 0 ivZero)).1 (sumAbsHi (Lcur.drop 4)),
       Int.add (ivAdd (ivAdd cBase (mP, mP)) (Lcur.getD 0 ivZero)).2 (sumAbsHi (Lcur.drop 4))) := by
    rcases hc0a with ⟨h1, h2⟩
    have hta := abs_le.mp (by rwa [← abs_of_pos Sr_pos, ← abs_mul] at htailBnd)
    refine ⟨?_, ?_⟩
    · change (((ivAdd (ivAdd cBase (mP, mP)) (Lcur.getD 0 ivZero)).1 - sumAbsHi (Lcur.drop 4) : ℤ) : ℝ) ≤ _
      push_cast; linarith
    · change _ ≤ (((ivAdd (ivAdd cBase (mP, mP)) (Lcur.getD 0 ivZero)).2 + sumAbsHi (Lcur.drop 4) : ℤ) : ℝ)
      push_cast; linarith
  refine ⟨cBaseR + (mP : ℝ) / S + cp 0 + tailVal, (hP : ℝ) / S + cp 1, cp 2, cp 3,
    hc0_tot, InIv_add hhP_iv (hc_pad 1), hc_pad 2, hc_pad 3, ?_⟩
  have hsum_eq : fL ((mP : ℝ) / S + (hP : ℝ) / S * u) = cp 0 + cp 1 * u + cp 2 * u ^ 2 + cp 3 * u ^ 3 + tailVal := by
    rw [hfeq]
    have hcp : ∑ j ∈ Finset.range Lcur.length, c j * u ^ j = ∑ j ∈ Finset.range Lcur.length, cp j * u ^ j :=
      Finset.sum_congr rfl fun j hj => by simp [cp, Finset.mem_range.mp hj]
    rw [hcp]
    by_cases h4 : Lcur.length ≤ 4
    · have hdrop0 : (Lcur.drop 4).length = 0 := by simp; omega
      have htv0 : tailVal = 0 := by simp [tailVal, hdrop0]
      rw [htv0, add_zero]
      have hpad4 : ∑ j ∈ Finset.range Lcur.length, cp j * u ^ j = ∑ j ∈ Finset.range 4, cp j * u ^ j := by
        have hk : 4 = Lcur.length + (4 - Lcur.length) := by omega
        conv_rhs => rw [hk, Finset.sum_range_add]
        have hz : ∑ x ∈ Finset.range (4 - Lcur.length), cp (Lcur.length + x) * u ^ (Lcur.length + x) = 0 :=
          Finset.sum_eq_zero fun x _ => by simp [cp]
        rw [hz, add_zero]
      rw [hpad4, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      ring
    · have hk : Lcur.length = 4 + (Lcur.drop 4).length := by simp; omega
      rw [hk, Finset.sum_range_add, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      have ht : ∑ x ∈ Finset.range (Lcur.drop 4).length, cp (4 + x) * u ^ (4 + x) = tailVal :=
        Finset.sum_congr rfl fun x _ => by simp only [Nat.add_comm 4 x]
      rw [ht]; ring
  dsimp only; rw [hsum_eq]; ring

theorem intDiv256_err (x : Int) :
    0 ≤ (x : ℝ) / 256 - (intDiv256 x : ℝ) ∧ (x : ℝ) / 256 - (intDiv256 x : ℝ) ≤ 1 := by
  unfold intDiv256
  cases x with
  | ofNat n =>
    change 0 ≤ (n : ℝ) / 256 - ((n / 256 : ℕ) : ℝ) ∧ (n : ℝ) / 256 - ((n / 256 : ℕ) : ℝ) ≤ 1
    have hdm := Nat.div_add_mod n 256
    have hlt := Nat.mod_lt n (by decide : 0 < 256)
    have hR : (n : ℝ) = 256 * ((n / 256 : ℕ) : ℝ) + ((n % 256 : ℕ) : ℝ) := by exact_mod_cast hdm.symm
    have hltR : ((n % 256 : ℕ) : ℝ) ≤ 256 := by exact_mod_cast hlt.le
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (n % 256)]
  | negSucc n =>
    simp only [Int.cast_negSucc, Nat.cast_add, Nat.cast_one]
    change 0 ≤ -((n : ℝ) + 1) / 256 - -(((n / 256 : ℕ) : ℝ) + 1) ∧
      -((n : ℝ) + 1) / 256 - -(((n / 256 : ℕ) : ℝ) + 1) ≤ 1
    have hdm := Nat.div_add_mod n 256
    have hlt := Nat.mod_lt n (by decide : 0 < 256)
    have hR : (n : ℝ) = 256 * ((n / 256 : ℕ) : ℝ) + ((n % 256 : ℕ) : ℝ) := by exact_mod_cast hdm.symm
    have hltR : ((n % 256 : ℕ) : ℝ) ≤ 255 := by exact_mod_cast (show n % 256 ≤ 255 by omega)
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (n % 256)]

theorem intDivPos_err (x : Int) {d : ℕ} (hd : 0 < d) :
    |(x : ℝ) / (d : ℝ) - (intDivPos x d : ℝ)| ≤ 1 := by
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  unfold intDivPos
  cases x with
  | ofNat n =>
    change |(n : ℝ) / (d : ℝ) - ((n / d : ℕ) : ℝ)| ≤ 1
    have hdm := Nat.div_add_mod n d
    have hlt := Nat.mod_lt n hd
    have hR : (n : ℝ) = (d : ℝ) * ((n / d : ℕ) : ℝ) + ((n % d : ℕ) : ℝ) := by exact_mod_cast hdm.symm
    have hltR : ((n % d : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast hlt.le
    have hdiff : (n : ℝ) / (d : ℝ) - ((n / d : ℕ) : ℝ) = ((n % d : ℕ) : ℝ) / (d : ℝ) := by
      rw [hR]; field_simp [hdR.ne']; ring
    rw [hdiff, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hdR.le), div_le_one hdR]; exact hltR
  | negSucc n =>
    have hnegC : ∀ m : ℕ, ((Int.negOfNat m : ℤ) : ℝ) = -(m : ℝ) := fun m => by cases m <;> simp [Int.negOfNat]
    rw [Int.cast_negSucc, hnegC]
    change |-((n + 1 : ℕ) : ℝ) / (d : ℝ) - -(((n + 1) / d : ℕ) : ℝ)| ≤ 1
    have hdm := Nat.div_add_mod (n + 1) d
    have hlt := Nat.mod_lt (n + 1) hd
    have hR : ((n + 1 : ℕ) : ℝ) = (d : ℝ) * (((n + 1) / d : ℕ) : ℝ) + (((n + 1) % d : ℕ) : ℝ) := by
      exact_mod_cast hdm.symm
    have hltR : (((n + 1) % d : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast hlt.le
    have hdiff : -((n + 1 : ℕ) : ℝ) / (d : ℝ) - -(((n + 1) / d : ℕ) : ℝ) =
        -(((n + 1) % d : ℕ) : ℝ) / (d : ℝ) := by
      rw [hR]; field_simp [hdR.ne']; ring
    rw [hdiff, neg_div, abs_neg, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hdR.le), div_le_one hdR]
    exact hltR

private lemma intPosNeg_eq (x : Int) : (intPosPart x : Int) - (intNegPart x : Int) = x := by
  cases x with
  | ofNat n => simp [intPosPart, intNegPart]
  | negSucc n => simp [intPosPart, intNegPart]; omega

private lemma div256Diff_eq (p n : Nat) : div256Diff p n = intDiv256 ((p : Int) - (n : Int)) := by
  unfold div256Diff
  cases h : Nat.ble n p with
  | true =>
    have hle : n ≤ p := Nat.ble_eq.mp h
    rw [show (p : Int) - (n : Int) = Int.ofNat (p - n) by rw [Int.ofNat_eq_natCast]; omega]; rfl
  | false =>
    have hlt : p < n := by
      by_contra hc; have := Nat.ble_eq.mpr (Nat.le_of_not_lt hc); rw [this] at h; cases h
    rw [show (p : Int) - (n : Int) = Int.negSucc (n - p - 1) by omega]; rfl

private lemma div256_congr {p n : Nat} {z : Int} (h : (p : Int) - (n : Int) = z) :
    div256Diff p n = intDiv256 z := by rw [div256Diff_eq, h]

private lemma natAbsDiff_eq (p n : Nat) : natAbsDiff p n = ((p : Int) - (n : Int)).natAbs := by
  unfold natAbsDiff
  cases h : Nat.ble n p with
  | true =>
    have hle : n ≤ p := Nat.ble_eq.mp h
    change p - n = ((p : Int) - (n : Int)).natAbs; omega
  | false =>
    have hlt : p < n := by
      by_contra hc; have := Nat.ble_eq.mpr (Nat.le_of_not_lt hc); rw [this] at h; cases h
    change n - p = ((p : Int) - (n : Int)).natAbs; omega

private lemma ivWidthNatS2_eq {a b : Int} (h : a ≤ b) : (ivWidthNatS2 (a, b) : Int) = Int.sub b a := by
  cases a with
  | ofNat a =>
    cases b with
    | ofNat b =>
      have hab : a ≤ b := Int.ofNat_le.mp h
      unfold ivWidthNatS2; change ((b - a : ℕ) : ℤ) = (b : ℤ) - (a : ℤ); omega
    | negSucc b =>
      exfalso; have : (a : ℤ) ≤ -((b : ℤ) + 1) := by simpa [Int.negSucc_eq] using h
      omega
  | negSucc a =>
    cases b with
    | ofNat b => unfold ivWidthNatS2; change (((a + 1) + b : ℕ) : ℤ) = (b : ℤ) - Int.negSucc a; omega
    | negSucc b =>
      have hba : b ≤ a := by
        have : -((a : ℤ) + 1) ≤ -((b : ℤ) + 1) := by simpa [Int.negSucc_eq] using h
        omega
      unfold ivWidthNatS2; change ((a - b : ℕ) : ℤ) = Int.negSucc b - Int.negSucc a; omega

private lemma ivAbsHiNatS2_ge_abs {c : ℝ} {x : Iv} (h : InIv c x) :
    (S : ℝ) * |c| ≤ (ivAbsHiNatS2 x : ℝ) := by
  rcases h with ⟨h1, h2⟩
  have h1a : -(x.1.natAbs : ℝ) ≤ (x.1 : ℝ) := by
    have := neg_abs_le (x.1 : ℝ); rwa [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at this
  have h2a : (x.2 : ℝ) ≤ (x.2.natAbs : ℝ) := by
    have := le_abs_self (x.2 : ℝ); rwa [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at this
  have hSc : |(S : ℝ) * c| ≤ max (x.1.natAbs : ℝ) (x.2.natAbs : ℝ) :=
    abs_le.mpr ⟨by linarith [le_max_left (x.1.natAbs : ℝ) (x.2.natAbs : ℝ)],
                by linarith [le_max_right (x.1.natAbs : ℝ) (x.2.natAbs : ℝ)]⟩
  rw [abs_mul, abs_of_pos Sr_pos] at hSc
  refine hSc.trans ?_
  unfold ivAbsHiNatS2; dsimp only
  cases hle : Nat.ble x.1.natAbs x.2.natAbs with
  | true =>
    have : (x.1.natAbs : ℝ) ≤ (x.2.natAbs : ℝ) := Nat.cast_le.mpr (Nat.ble_eq.mp hle)
    exact max_le this le_rfl
  | false =>
    have : (x.2.natAbs : ℝ) ≤ (x.1.natAbs : ℝ) := by
      have hgt : x.2.natAbs < x.1.natAbs := by
        by_contra hc; have := Nat.ble_eq.mpr (Nat.le_of_not_lt hc); rw [this] at hle; cases hle
      exact Nat.cast_le.mpr hgt.le
    exact max_le le_rfl this

theorem shrinkLocalTo9Thr_sound (thr : Nat) {f : ℝ → ℝ} {m h : ℝ} {L : LocalPoly}
    (hL : LocalPolyEnclVar f m h L) :
    (L.length = 9 ∨ L.length = 15 → (shrinkLocalTo9Thr thr L).length = 9 ∨ (shrinkLocalTo9Thr thr L).length = 15) ∧
    LocalPolyEnclVar f m h (shrinkLocalTo9Thr thr L) := by
  unfold shrinkLocalTo9Thr
  match L with
  | [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14] =>
    dsimp only
    cases hle : Nat.ble (Nat.add (ivAbsHiNatS2 x9) (Nat.add (ivAbsHiNatS2 x10) (Nat.add (ivAbsHiNatS2 x11)
        (Nat.add (ivAbsHiNatS2 x12) (Nat.add (ivAbsHiNatS2 x13) (ivAbsHiNatS2 x14)))))) thr with
    | false => exact ⟨fun _ => Or.inr rfl, hL⟩
    | true =>
      refine ⟨fun _ => Or.inl rfl, fun u hu => ?_⟩
      obtain ⟨c, hc, hfeq⟩ := hL u hu
      set tN := Nat.add (ivAbsHiNatS2 x9) (Nat.add (ivAbsHiNatS2 x10) (Nat.add (ivAbsHiNatS2 x11)
        (Nat.add (ivAbsHiNatS2 x12) (Nat.add (ivAbsHiNatS2 x13) (ivAbsHiNatS2 x14)))))
      set t := Int.ofNat tN
      set rem : ℝ := c 9 * u ^ 9 + c 10 * u ^ 10 + c 11 * u ^ 11 + c 12 * u ^ 12 + c 13 * u ^ 13 + c 14 * u ^ 14
      have hterm : ∀ k, (S : ℝ) * |c k * u ^ k| ≤ (S : ℝ) * |c k| := fun k => by
        rw [abs_mul, abs_pow]
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg u) hu)) Sr_pos.le
      have h9 := (hterm 9).trans (ivAbsHiNatS2_ge_abs (by simpa using hc 9 (by simp)))
      have h10 := (hterm 10).trans (ivAbsHiNatS2_ge_abs (by simpa using hc 10 (by simp)))
      have h11 := (hterm 11).trans (ivAbsHiNatS2_ge_abs (by simpa using hc 11 (by simp)))
      have h12 := (hterm 12).trans (ivAbsHiNatS2_ge_abs (by simpa using hc 12 (by simp)))
      have h13 := (hterm 13).trans (ivAbsHiNatS2_ge_abs (by simpa using hc 13 (by simp)))
      have h14 := (hterm 14).trans (ivAbsHiNatS2_ge_abs (by simpa using hc 14 (by simp)))
      have hremBnd : |(S : ℝ) * rem| ≤ (t : ℝ) := by
        rw [abs_mul, abs_of_pos Sr_pos]
        have habs : |rem| ≤ |c 9 * u ^ 9| + |c 10 * u ^ 10| + |c 11 * u ^ 11| + |c 12 * u ^ 12| + |c 13 * u ^ 13| + |c 14 * u ^ 14| := by
          dsimp [rem]
          have := abs_add_le (c 9 * u ^ 9 + c 10 * u ^ 10 + c 11 * u ^ 11 + c 12 * u ^ 12 + c 13 * u ^ 13) (c 14 * u ^ 14)
          have := abs_add_le (c 9 * u ^ 9 + c 10 * u ^ 10 + c 11 * u ^ 11 + c 12 * u ^ 12) (c 13 * u ^ 13)
          have := abs_add_le (c 9 * u ^ 9 + c 10 * u ^ 10 + c 11 * u ^ 11) (c 12 * u ^ 12)
          have := abs_add_le (c 9 * u ^ 9 + c 10 * u ^ 10) (c 11 * u ^ 11)
          have := abs_add_le (c 9 * u ^ 9) (c 10 * u ^ 10)
          linarith
        have hSabs := mul_le_mul_of_nonneg_left habs Sr_pos.le
        have htC : (t : ℝ) = (ivAbsHiNatS2 x9 : ℝ) + (ivAbsHiNatS2 x10 : ℝ) + (ivAbsHiNatS2 x11 : ℝ) +
            (ivAbsHiNatS2 x12 : ℝ) + (ivAbsHiNatS2 x13 : ℝ) + (ivAbsHiNatS2 x14 : ℝ) := by
          dsimp [t, tN]; push_cast; ring
        rw [htC]; linarith
      have h0 : InIv (c 0 + rem) (Int.sub x0.1 t, Int.add x0.2 t) := by
        have hc0 : InIv (c 0) x0 := by simpa using hc 0 (by simp)
        rcases hc0 with ⟨hl, hh⟩; have hr := abs_le.mp hremBnd
        refine ⟨by change ((x0.1 - t : ℤ) : ℝ) ≤ _; push_cast; linarith,
                by change _ ≤ ((x0.2 + t : ℤ) : ℝ); push_cast; linarith⟩
      refine ⟨fun j => if j = 0 then c 0 + rem else c j, fun j hj => ?_, ?_⟩
      · simp only [List.length_cons, List.length_nil] at hj
        match j with
        | 0 => simpa using h0
        | 1 => simpa using hc 1 (by simp)
        | 2 => simpa using hc 2 (by simp)
        | 3 => simpa using hc 3 (by simp)
        | 4 => simpa using hc 4 (by simp)
        | 5 => simpa using hc 5 (by simp)
        | 6 => simpa using hc 6 (by simp)
        | 7 => simpa using hc 7 (by simp)
        | 8 => simpa using hc 8 (by simp)
        | _ + 9 => omega
      · simp only [List.length_cons, List.length_nil] at hfeq ⊢
        rw [hfeq]; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, ↓reduceIte, Nat.succ_ne_zero]
        dsimp [rem]; ring
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _]
  | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _]
  | [_, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _]
  | [_, _, _, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _, _, _]
  | [_, _, _, _, _, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _, _, _, _, _]
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    exact ⟨fun h => h, hL⟩

theorem shrinkLocalTo9_sound {f : ℝ → ℝ} {m h : ℝ} {L : LocalPoly}
    (hL : LocalPolyEnclVar f m h L) :
    (L.length = 9 ∨ L.length = 15 → (shrinkLocalTo9 L).length = 9 ∨ (shrinkLocalTo9 L).length = 15) ∧
    LocalPolyEnclVar f m h (shrinkLocalTo9 L) :=
  shrinkLocalTo9Thr_sound 5000000000000000000 hL

private lemma poly9_shift_identity (a1 a2 a3 a4 a5 a6 a7 a8 s v : ℝ) (hs : s ^ 2 = 1) :
    let s1 := 128 * a1; let s2 := 64 * a2; let s3 := 32 * a3; let s4 := 16 * a4
    let s5 := 8 * a5; let s6 := 4 * a6; let s7 := 2 * a7; let s8 := a8
    let e0 := s2 + s4 + s6 + s8; let o0 := s1 + s3 + s5 + s7
    let e1 := s1 + 3 * s3 + 5 * s5 + 7 * s7; let o1 := 2 * s2 + 4 * s4 + 6 * s6 + 8 * s8
    let e2 := s2 + 6 * s4 + 15 * s6 + 28 * s8; let o2 := 3 * s3 + 10 * s5 + 21 * s7
    let e3 := s3 + 10 * s5 + 35 * s7; let o3 := 4 * s4 + 20 * s6 + 56 * s8
    let e4 := s4 + 15 * s6 + 70 * s8; let o4 := 5 * s5 + 35 * s7
    let e5 := s5 + 21 * s7; let o5 := 6 * s6 + 56 * s8
    let e6 := s6 + 28 * s8; let o6 := 7 * s7
    let o7 := 8 * s8
    256 * (a1 * ((s + v) / 2) + a2 * ((s + v) / 2) ^ 2 + a3 * ((s + v) / 2) ^ 3 + a4 * ((s + v) / 2) ^ 4 +
      a5 * ((s + v) / 2) ^ 5 + a6 * ((s + v) / 2) ^ 6 + a7 * ((s + v) / 2) ^ 7 + a8 * ((s + v) / 2) ^ 8) =
    (e0 + s * o0) + (e1 + s * o1) * v + (e2 + s * o2) * v ^ 2 + (e3 + s * o3) * v ^ 3 +
      (e4 + s * o4) * v ^ 4 + (e5 + s * o5) * v ^ 5 + (e6 + s * o6) * v ^ 6 + (s7 + s * o7) * v ^ 7 + s8 * v ^ 8 := by
  dsimp only
  rcases sq_eq_one_iff.mp hs with rfl | rfl <;> ring

private lemma l2lDeg8Both9_side {f : ℝ → ℝ} {m h : ℝ} {a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 a8 b8 : Int}
    (hL : LocalPolyEnclVar f m h [(a0, b0), (a1, b1), (a2, b2), (a3, b3), (a4, b4), (a5, b5), (a6, b6), (a7, b7), (a8, b8)])
    (isRight : Bool) :
    let wTail := Int.add (Int.sub b1 a1) (Int.add (Int.sub b2 a2) (Int.add (Int.sub b3 a3)
      (Int.add (Int.sub b4 a4) (Int.add (Int.sub b5 a5) (Int.add (Int.sub b6 a6)
      (Int.add (Int.sub b7 a7) (Int.sub b8 a8)))))))
    let err0 := Int.add wTail 9
    let s1 := Int.mul 128 a1; let s2 := Int.mul 64 a2; let s3 := Int.mul 32 a3
    let s4 := Int.mul 16 a4; let s5 := Int.mul 8 a5; let s6 := Int.mul 4 a6
    let s7 := Int.mul 2 a7; let s8 := a8
    let e0 := Int.add s2 (Int.add s4 (Int.add s6 s8)); let o0 := Int.add s1 (Int.add s3 (Int.add s5 s7))
    let e1 := Int.add s1 (Int.add (Int.mul 3 s3) (Int.add (Int.mul 5 s5) (Int.mul 7 s7)))
    let o1 := Int.add (Int.mul 2 s2) (Int.add (Int.mul 4 s4) (Int.add (Int.mul 6 s6) (Int.mul 8 s8)))
    let e2 := Int.add s2 (Int.add (Int.mul 6 s4) (Int.add (Int.mul 15 s6) (Int.mul 28 s8)))
    let o2 := Int.add (Int.mul 3 s3) (Int.add (Int.mul 10 s5) (Int.mul 21 s7))
    let e3 := Int.add s3 (Int.add (Int.mul 10 s5) (Int.mul 35 s7))
    let o3 := Int.add (Int.mul 4 s4) (Int.add (Int.mul 20 s6) (Int.mul 56 s8))
    let e4 := Int.add s4 (Int.add (Int.mul 15 s6) (Int.mul 70 s8))
    let o4 := Int.add (Int.mul 5 s5) (Int.mul 35 s7)
    let e5 := Int.add s5 (Int.mul 21 s7); let o5 := Int.add (Int.mul 6 s6) (Int.mul 56 s8)
    let e6 := Int.add s6 (Int.mul 28 s8); let o6 := Int.mul 7 s7; let o7 := Int.mul 8 s8
    let comb : Int → Int → Int := fun e o => if isRight then Int.add e o else Int.sub e o
    let q0 := intDiv256 (comb e0 o0); let q1 := intDiv256 (comb e1 o1)
    let q2 := intDiv256 (comb e2 o2); let q3 := intDiv256 (comb e3 o3)
    let q4 := intDiv256 (comb e4 o4); let q5 := intDiv256 (comb e5 o5)
    let q6 := intDiv256 (comb e6 o6); let q7 := intDiv256 (comb s7 o7); let q8 := intDiv256 s8
    let d0 := (Int.sub (Int.add a0 q0) err0, Int.add (Int.add b0 q0) err0)
    LocalPolyEnclVar f (m + (if isRight then 1 else -1) * (h / 2)) (h / 2)
      [d0, (q1, q1), (q2, q2), (q3, q3), (q4, q4), (q5, q5), (q6, q6), (q7, q7), (q8, q8)] := by
  dsimp only
  intro v hv
  set s : ℝ := if isRight then 1 else -1
  have hs2 : s ^ 2 = 1 := by cases isRight <;> simp [s]
  set u : ℝ := (s + v) / 2
  have hu : |u| ≤ 1 := by
    have hs1 : |s| = 1 := by cases isRight <;> simp [s]
    have h1 := abs_add_le s v
    dsimp [u]; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_le_one (by norm_num)]; linarith
  have harg : m + s * (h / 2) + h / 2 * v = m + h * u := by dsimp [u]; ring
  obtain ⟨c, hc, hfeq⟩ := hL u hu
  have hci : ∀ k < 9, InIv (c k) ([(a0, b0), (a1, b1), (a2, b2), (a3, b3), (a4, b4), (a5, b5), (a6, b6), (a7, b7), (a8, b8)].getD k ivZero) := hc
  have hwStep : ∀ (ck : ℝ) (ak bk : Int) (k : ℕ), InIv ck (ak, bk) →
      |(S : ℝ) * ((ck - (ak : ℝ) / S) * u ^ k)| ≤ (bk : ℝ) - (ak : ℝ) := fun ck ak bk k hck => by
    rcases hck with ⟨h1, h2⟩
    have hnn : 0 ≤ (S : ℝ) * ck - (ak : ℝ) := by linarith
    have hle : (S : ℝ) * ck - (ak : ℝ) ≤ (bk : ℝ) - (ak : ℝ) := by linarith
    have hrew : (S : ℝ) * ((ck - (ak : ℝ) / S) * u ^ k) = ((S : ℝ) * ck - (ak : ℝ)) * u ^ k := by
      field_simp [Sr_pos.ne']
    rw [hrew, abs_mul, abs_of_nonneg hnn, abs_pow]
    exact (mul_le_of_le_one_right hnn (pow_le_one₀ (abs_nonneg u) hu)).trans hle
  have h1 := hwStep (c 1) a1 b1 1 (by simpa using hci 1 (by omega))
  have h2 := hwStep (c 2) a2 b2 2 (by simpa using hci 2 (by omega))
  have h3 := hwStep (c 3) a3 b3 3 (by simpa using hci 3 (by omega))
  have h4 := hwStep (c 4) a4 b4 4 (by simpa using hci 4 (by omega))
  have h5 := hwStep (c 5) a5 b5 5 (by simpa using hci 5 (by omega))
  have h6 := hwStep (c 6) a6 b6 6 (by simpa using hci 6 (by omega))
  have h7 := hwStep (c 7) a7 b7 7 (by simpa using hci 7 (by omega))
  have h8 := hwStep (c 8) a8 b8 8 (by simpa using hci 8 (by omega))
  let comb : Int → Int → Int := fun e o => if isRight then Int.add e o else Int.sub e o
  have hcombR : ∀ e o : Int, (comb e o : ℝ) = (e : ℝ) + s * (o : ℝ) := fun e o => by
    cases isRight with
    | false => simp [comb, s, int_sub_eq]; ring
    | true => simp [comb, s]
  set s1 := Int.mul 128 a1; set s2 := Int.mul 64 a2; set s3 := Int.mul 32 a3
  set s4 := Int.mul 16 a4; set s5 := Int.mul 8 a5; set s6 := Int.mul 4 a6
  set s7 := Int.mul 2 a7; set s8 := a8
  set e0 := Int.add s2 (Int.add s4 (Int.add s6 s8)); set o0 := Int.add s1 (Int.add s3 (Int.add s5 s7))
  set e1 := Int.add s1 (Int.add (Int.mul 3 s3) (Int.add (Int.mul 5 s5) (Int.mul 7 s7)))
  set o1 := Int.add (Int.mul 2 s2) (Int.add (Int.mul 4 s4) (Int.add (Int.mul 6 s6) (Int.mul 8 s8)))
  set e2 := Int.add s2 (Int.add (Int.mul 6 s4) (Int.add (Int.mul 15 s6) (Int.mul 28 s8)))
  set o2 := Int.add (Int.mul 3 s3) (Int.add (Int.mul 10 s5) (Int.mul 21 s7))
  set e3 := Int.add s3 (Int.add (Int.mul 10 s5) (Int.mul 35 s7))
  set o3 := Int.add (Int.mul 4 s4) (Int.add (Int.mul 20 s6) (Int.mul 56 s8))
  set e4 := Int.add s4 (Int.add (Int.mul 15 s6) (Int.mul 70 s8))
  set o4 := Int.add (Int.mul 5 s5) (Int.mul 35 s7)
  set e5 := Int.add s5 (Int.mul 21 s7); set o5 := Int.add (Int.mul 6 s6) (Int.mul 56 s8)
  set e6 := Int.add s6 (Int.mul 28 s8); set o6 := Int.mul 7 s7; set o7 := Int.mul 8 s8
  set q0 := intDiv256 (comb e0 o0); set q1 := intDiv256 (comb e1 o1)
  set q2 := intDiv256 (comb e2 o2); set q3 := intDiv256 (comb e3 o3)
  set q4 := intDiv256 (comb e4 o4); set q5 := intDiv256 (comb e5 o5)
  set q6 := intDiv256 (comb e6 o6); set q7 := intDiv256 (comb s7 o7); set q8 := intDiv256 s8
  have hqErr : ∀ (x : Int) (k : ℕ), |((x : ℝ) / 256 - (intDiv256 x : ℝ)) * v ^ k| ≤ 1 := fun x k => by
    have he := intDiv256_err x
    rw [abs_mul, abs_of_nonneg he.1, abs_pow]
    exact (mul_le_of_le_one_right he.1 (pow_le_one₀ (abs_nonneg v) hv)).trans he.2
  have hr0 := hqErr (comb e0 o0) 0; have hr1 := hqErr (comb e1 o1) 1
  have hr2 := hqErr (comb e2 o2) 2; have hr3 := hqErr (comb e3 o3) 3
  have hr4 := hqErr (comb e4 o4) 4; have hr5 := hqErr (comb e5 o5) 5
  have hr6 := hqErr (comb e6 o6) 6; have hr7 := hqErr (comb s7 o7) 7
  have hr8 := hqErr s8 8
  set dW : ℝ := (c 1 - (a1 : ℝ) / S) * u ^ 1 + (c 2 - (a2 : ℝ) / S) * u ^ 2 + (c 3 - (a3 : ℝ) / S) * u ^ 3 +
    (c 4 - (a4 : ℝ) / S) * u ^ 4 + (c 5 - (a5 : ℝ) / S) * u ^ 5 + (c 6 - (a6 : ℝ) / S) * u ^ 6 +
    (c 7 - (a7 : ℝ) / S) * u ^ 7 + (c 8 - (a8 : ℝ) / S) * u ^ 8
  set dQ : ℝ := ((comb e0 o0 : ℝ) / 256 - (q0 : ℝ)) * v ^ 0 + ((comb e1 o1 : ℝ) / 256 - (q1 : ℝ)) * v ^ 1 +
    ((comb e2 o2 : ℝ) / 256 - (q2 : ℝ)) * v ^ 2 + ((comb e3 o3 : ℝ) / 256 - (q3 : ℝ)) * v ^ 3 +
    ((comb e4 o4 : ℝ) / 256 - (q4 : ℝ)) * v ^ 4 + ((comb e5 o5 : ℝ) / 256 - (q5 : ℝ)) * v ^ 5 +
    ((comb e6 o6 : ℝ) / 256 - (q6 : ℝ)) * v ^ 6 + ((comb s7 o7 : ℝ) / 256 - (q7 : ℝ)) * v ^ 7 +
    ((s8 : ℝ) / 256 - (q8 : ℝ)) * v ^ 8
  have hId := poly9_shift_identity (a1 : ℝ) (a2 : ℝ) (a3 : ℝ) (a4 : ℝ) (a5 : ℝ) (a6 : ℝ) (a7 : ℝ) (a8 : ℝ) s v hs2
  have hcast : ∀ (x y : Int), Int.add x y = x + y ∧ Int.sub x y = x - y ∧ Int.mul x y = x * y := fun _ _ => ⟨rfl, rfl, rfl⟩
  have hPtEq : (a1 : ℝ) * u + (a2 : ℝ) * u ^ 2 + (a3 : ℝ) * u ^ 3 + (a4 : ℝ) * u ^ 4 +
      (a5 : ℝ) * u ^ 5 + (a6 : ℝ) * u ^ 6 + (a7 : ℝ) * u ^ 7 + (a8 : ℝ) * u ^ 8 =
      ((q0 : ℝ) + dQ) + (q1 : ℝ) * v + (q2 : ℝ) * v ^ 2 + (q3 : ℝ) * v ^ 3 + (q4 : ℝ) * v ^ 4 +
      (q5 : ℝ) * v ^ 5 + (q6 : ℝ) * v ^ 6 + (q7 : ℝ) * v ^ 7 + (q8 : ℝ) * v ^ 8 := by
    have h1' : (comb e0 o0 : ℝ) + (comb e1 o1 : ℝ) * v + (comb e2 o2 : ℝ) * v ^ 2 + (comb e3 o3 : ℝ) * v ^ 3 +
        (comb e4 o4 : ℝ) * v ^ 4 + (comb e5 o5 : ℝ) * v ^ 5 + (comb e6 o6 : ℝ) * v ^ 6 +
        (comb s7 o7 : ℝ) * v ^ 7 + (s8 : ℝ) * v ^ 8 =
        256 * ((a1 : ℝ) * u + (a2 : ℝ) * u ^ 2 + (a3 : ℝ) * u ^ 3 + (a4 : ℝ) * u ^ 4 +
          (a5 : ℝ) * u ^ 5 + (a6 : ℝ) * u ^ 6 + (a7 : ℝ) * u ^ 7 + (a8 : ℝ) * u ^ 8) := by
      rw [hcombR, hcombR, hcombR, hcombR, hcombR, hcombR, hcombR, hcombR]
      dsimp only [e0, o0, e1, o1, e2, o2, e3, o3, e4, o4, e5, o5, e6, o6, o7, s1, s2, s3, s4, s5, s6, s7, s8]
      simp only [int_add_eq, int_mul_eq, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
      dsimp only [u]; linarith [hId]
    dsimp only [dQ]; linarith
  have hInPt : ∀ z : Int, InIv ((z : ℝ) / S) (z, z) := fun z => by
    dsimp [InIv]; rw [mul_div_cancel₀ _ Sr_pos.ne']; exact ⟨le_rfl, le_rfl⟩
  have hc0Ok : InIv (c 0 + ((q0 : ℝ) + dQ) / S + dW)
      (Int.sub (Int.add a0 q0) (Int.add (Int.add (Int.sub b1 a1) (Int.add (Int.sub b2 a2) (Int.add (Int.sub b3 a3)
        (Int.add (Int.sub b4 a4) (Int.add (Int.sub b5 a5) (Int.add (Int.sub b6 a6)
        (Int.add (Int.sub b7 a7) (Int.sub b8 a8)))))))) 9),
       Int.add (Int.add b0 q0) (Int.add (Int.add (Int.sub b1 a1) (Int.add (Int.sub b2 a2) (Int.add (Int.sub b3 a3)
        (Int.add (Int.sub b4 a4) (Int.add (Int.sub b5 a5) (Int.add (Int.sub b6 a6)
        (Int.add (Int.sub b7 a7) (Int.sub b8 a8)))))))) 9)) := by
    have hc0 : InIv (c 0) (a0, b0) := by simpa using hci 0 (by omega)
    rcases hc0 with ⟨h0l, h0h⟩
    have hdWBnd : |(S : ℝ) * dW| ≤ ((b1 : ℝ) - (a1 : ℝ)) + ((b2 : ℝ) - (a2 : ℝ)) + ((b3 : ℝ) - (a3 : ℝ)) +
        ((b4 : ℝ) - (a4 : ℝ)) + ((b5 : ℝ) - (a5 : ℝ)) + ((b6 : ℝ) - (a6 : ℝ)) + ((b7 : ℝ) - (a7 : ℝ)) + ((b8 : ℝ) - (a8 : ℝ)) := by
      have hmul : (S : ℝ) * dW = (S : ℝ) * ((c 1 - (a1 : ℝ) / S) * u ^ 1) + (S : ℝ) * ((c 2 - (a2 : ℝ) / S) * u ^ 2) +
          (S : ℝ) * ((c 3 - (a3 : ℝ) / S) * u ^ 3) + (S : ℝ) * ((c 4 - (a4 : ℝ) / S) * u ^ 4) +
          (S : ℝ) * ((c 5 - (a5 : ℝ) / S) * u ^ 5) + (S : ℝ) * ((c 6 - (a6 : ℝ) / S) * u ^ 6) +
          (S : ℝ) * ((c 7 - (a7 : ℝ) / S) * u ^ 7) + (S : ℝ) * ((c 8 - (a8 : ℝ) / S) * u ^ 8) := by dsimp [dW]; ring
      rw [hmul]
      have t1 := abs_add_le ((S : ℝ) * ((c 1 - (a1 : ℝ) / S) * u ^ 1) + (S : ℝ) * ((c 2 - (a2 : ℝ) / S) * u ^ 2) +
        (S : ℝ) * ((c 3 - (a3 : ℝ) / S) * u ^ 3) + (S : ℝ) * ((c 4 - (a4 : ℝ) / S) * u ^ 4) +
        (S : ℝ) * ((c 5 - (a5 : ℝ) / S) * u ^ 5) + (S : ℝ) * ((c 6 - (a6 : ℝ) / S) * u ^ 6) +
        (S : ℝ) * ((c 7 - (a7 : ℝ) / S) * u ^ 7)) ((S : ℝ) * ((c 8 - (a8 : ℝ) / S) * u ^ 8))
      have t2 := abs_add_le ((S : ℝ) * ((c 1 - (a1 : ℝ) / S) * u ^ 1) + (S : ℝ) * ((c 2 - (a2 : ℝ) / S) * u ^ 2) +
        (S : ℝ) * ((c 3 - (a3 : ℝ) / S) * u ^ 3) + (S : ℝ) * ((c 4 - (a4 : ℝ) / S) * u ^ 4) +
        (S : ℝ) * ((c 5 - (a5 : ℝ) / S) * u ^ 5) + (S : ℝ) * ((c 6 - (a6 : ℝ) / S) * u ^ 6)) ((S : ℝ) * ((c 7 - (a7 : ℝ) / S) * u ^ 7))
      have t3 := abs_add_le ((S : ℝ) * ((c 1 - (a1 : ℝ) / S) * u ^ 1) + (S : ℝ) * ((c 2 - (a2 : ℝ) / S) * u ^ 2) +
        (S : ℝ) * ((c 3 - (a3 : ℝ) / S) * u ^ 3) + (S : ℝ) * ((c 4 - (a4 : ℝ) / S) * u ^ 4) +
        (S : ℝ) * ((c 5 - (a5 : ℝ) / S) * u ^ 5)) ((S : ℝ) * ((c 6 - (a6 : ℝ) / S) * u ^ 6))
      have t4 := abs_add_le ((S : ℝ) * ((c 1 - (a1 : ℝ) / S) * u ^ 1) + (S : ℝ) * ((c 2 - (a2 : ℝ) / S) * u ^ 2) +
        (S : ℝ) * ((c 3 - (a3 : ℝ) / S) * u ^ 3) + (S : ℝ) * ((c 4 - (a4 : ℝ) / S) * u ^ 4)) ((S : ℝ) * ((c 5 - (a5 : ℝ) / S) * u ^ 5))
      have t5 := abs_add_le ((S : ℝ) * ((c 1 - (a1 : ℝ) / S) * u ^ 1) + (S : ℝ) * ((c 2 - (a2 : ℝ) / S) * u ^ 2) +
        (S : ℝ) * ((c 3 - (a3 : ℝ) / S) * u ^ 3)) ((S : ℝ) * ((c 4 - (a4 : ℝ) / S) * u ^ 4))
      have t6 := abs_add_le ((S : ℝ) * ((c 1 - (a1 : ℝ) / S) * u ^ 1) + (S : ℝ) * ((c 2 - (a2 : ℝ) / S) * u ^ 2)) ((S : ℝ) * ((c 3 - (a3 : ℝ) / S) * u ^ 3))
      have t7 := abs_add_le ((S : ℝ) * ((c 1 - (a1 : ℝ) / S) * u ^ 1)) ((S : ℝ) * ((c 2 - (a2 : ℝ) / S) * u ^ 2))
      linarith only [t1, t2, t3, t4, t5, t6, t7, h1, h2, h3, h4, h5, h6, h7, h8]
    have hdQBnd : |dQ| ≤ 9 := by
      dsimp [dQ]
      have t1 := abs_add_le (((comb e0 o0 : ℝ) / 256 - (q0 : ℝ)) * v ^ 0 + ((comb e1 o1 : ℝ) / 256 - (q1 : ℝ)) * v ^ 1 +
        ((comb e2 o2 : ℝ) / 256 - (q2 : ℝ)) * v ^ 2 + ((comb e3 o3 : ℝ) / 256 - (q3 : ℝ)) * v ^ 3 +
        ((comb e4 o4 : ℝ) / 256 - (q4 : ℝ)) * v ^ 4 + ((comb e5 o5 : ℝ) / 256 - (q5 : ℝ)) * v ^ 5 +
        ((comb e6 o6 : ℝ) / 256 - (q6 : ℝ)) * v ^ 6 + ((comb s7 o7 : ℝ) / 256 - (q7 : ℝ)) * v ^ 7) (((s8 : ℝ) / 256 - (q8 : ℝ)) * v ^ 8)
      have t2 := abs_add_le (((comb e0 o0 : ℝ) / 256 - (q0 : ℝ)) * v ^ 0 + ((comb e1 o1 : ℝ) / 256 - (q1 : ℝ)) * v ^ 1 +
        ((comb e2 o2 : ℝ) / 256 - (q2 : ℝ)) * v ^ 2 + ((comb e3 o3 : ℝ) / 256 - (q3 : ℝ)) * v ^ 3 +
        ((comb e4 o4 : ℝ) / 256 - (q4 : ℝ)) * v ^ 4 + ((comb e5 o5 : ℝ) / 256 - (q5 : ℝ)) * v ^ 5 +
        ((comb e6 o6 : ℝ) / 256 - (q6 : ℝ)) * v ^ 6) (((comb s7 o7 : ℝ) / 256 - (q7 : ℝ)) * v ^ 7)
      have t3 := abs_add_le (((comb e0 o0 : ℝ) / 256 - (q0 : ℝ)) * v ^ 0 + ((comb e1 o1 : ℝ) / 256 - (q1 : ℝ)) * v ^ 1 +
        ((comb e2 o2 : ℝ) / 256 - (q2 : ℝ)) * v ^ 2 + ((comb e3 o3 : ℝ) / 256 - (q3 : ℝ)) * v ^ 3 +
        ((comb e4 o4 : ℝ) / 256 - (q4 : ℝ)) * v ^ 4 + ((comb e5 o5 : ℝ) / 256 - (q5 : ℝ)) * v ^ 5) (((comb e6 o6 : ℝ) / 256 - (q6 : ℝ)) * v ^ 6)
      have t4 := abs_add_le (((comb e0 o0 : ℝ) / 256 - (q0 : ℝ)) * v ^ 0 + ((comb e1 o1 : ℝ) / 256 - (q1 : ℝ)) * v ^ 1 +
        ((comb e2 o2 : ℝ) / 256 - (q2 : ℝ)) * v ^ 2 + ((comb e3 o3 : ℝ) / 256 - (q3 : ℝ)) * v ^ 3 +
        ((comb e4 o4 : ℝ) / 256 - (q4 : ℝ)) * v ^ 4) (((comb e5 o5 : ℝ) / 256 - (q5 : ℝ)) * v ^ 5)
      have t5 := abs_add_le (((comb e0 o0 : ℝ) / 256 - (q0 : ℝ)) * v ^ 0 + ((comb e1 o1 : ℝ) / 256 - (q1 : ℝ)) * v ^ 1 +
        ((comb e2 o2 : ℝ) / 256 - (q2 : ℝ)) * v ^ 2 + ((comb e3 o3 : ℝ) / 256 - (q3 : ℝ)) * v ^ 3) (((comb e4 o4 : ℝ) / 256 - (q4 : ℝ)) * v ^ 4)
      have t6 := abs_add_le (((comb e0 o0 : ℝ) / 256 - (q0 : ℝ)) * v ^ 0 + ((comb e1 o1 : ℝ) / 256 - (q1 : ℝ)) * v ^ 1 +
        ((comb e2 o2 : ℝ) / 256 - (q2 : ℝ)) * v ^ 2) (((comb e3 o3 : ℝ) / 256 - (q3 : ℝ)) * v ^ 3)
      have t7 := abs_add_le (((comb e0 o0 : ℝ) / 256 - (q0 : ℝ)) * v ^ 0 + ((comb e1 o1 : ℝ) / 256 - (q1 : ℝ)) * v ^ 1) (((comb e2 o2 : ℝ) / 256 - (q2 : ℝ)) * v ^ 2)
      have t8 := abs_add_le (((comb e0 o0 : ℝ) / 256 - (q0 : ℝ)) * v ^ 0) (((comb e1 o1 : ℝ) / 256 - (q1 : ℝ)) * v ^ 1)
      linarith only [t1, t2, t3, t4, t5, t6, t7, t8, hr0, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8]
    have hS : (S : ℝ) * (c 0 + ((q0 : ℝ) + dQ) / S + dW) = (S : ℝ) * c 0 + (q0 : ℝ) + dQ + (S : ℝ) * dW := by
      field_simp [Sr_pos.ne']; ring
    have hwa := abs_le.mp hdWBnd; have hqa := abs_le.mp hdQBnd
    dsimp [InIv]; rw [hS]
    simp only [int_sub_eq, Int.cast_add, Int.cast_sub, Int.cast_ofNat]
    exact ⟨by linarith only [h0l, hwa.1, hqa.1], by linarith only [h0h, hwa.2, hqa.2]⟩
  refine ⟨fun j => match j with
    | 0 => c 0 + ((q0 : ℝ) + dQ) / S + dW
    | 1 => (q1 : ℝ) / S | 2 => (q2 : ℝ) / S | 3 => (q3 : ℝ) / S | 4 => (q4 : ℝ) / S
    | 5 => (q5 : ℝ) / S | 6 => (q6 : ℝ) / S | 7 => (q7 : ℝ) / S | 8 => (q8 : ℝ) / S | _ => 0,
    fun j hj => ?_, ?_⟩
  · simp only [List.length_cons, List.length_nil] at hj
    interval_cases j <;> simp only [List.getD_cons_zero, List.getD_cons_succ]
    · exact hc0Ok
    all_goals exact hInPt _
  · rw [harg, hfeq]
    simp only [List.length_cons, List.length_nil, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    have hSr : (S : ℝ) ≠ 0 := Sr_pos.ne'
    have hgoal : (S : ℝ) * (c 0 * u ^ 0 + c 1 * u ^ 1 + c 2 * u ^ 2 + c 3 * u ^ 3 + c 4 * u ^ 4 +
          c 5 * u ^ 5 + c 6 * u ^ 6 + c 7 * u ^ 7 + c 8 * u ^ 8) =
        (S : ℝ) * ((c 0 + ((q0 : ℝ) + dQ) / S + dW) * v ^ 0 + (q1 : ℝ) / S * v ^ 1 + (q2 : ℝ) / S * v ^ 2 +
          (q3 : ℝ) / S * v ^ 3 + (q4 : ℝ) / S * v ^ 4 + (q5 : ℝ) / S * v ^ 5 + (q6 : ℝ) / S * v ^ 6 +
          (q7 : ℝ) / S * v ^ 7 + (q8 : ℝ) / S * v ^ 8) := by
      dsimp only [dW]; field_simp [hSr]; linarith only [hPtEq]
    exact mul_left_cancel₀ hSr hgoal

private lemma l2lShiftHalfFallback_sound {f : ℝ → ℝ} {m h : ℝ} {L : LocalPoly}
    (h15 : L.length = 15) (hL : LocalPolyEnclVar f m h L) :
    let lr := match l2lShiftHalfBothNatOpt L with | some r => r | none => (l2lShiftHalf L (-1), l2lShiftHalf L 1)
    lr.1.length = 15 ∧ lr.2.length = 15 ∧
    LocalPolyEnclVar f (m + (-1 : ℝ) * (h / 2)) (h / 2) lr.1 ∧
    LocalPolyEnclVar f (m + (1 : ℝ) * (h / 2)) (h / 2) lr.2 := by
  have hL15 := hL.toLocalPolyEncl h15
  have hOne : ∀ (sign : ℤ), sign = 1 ∨ sign = -1 →
      LocalPolyEncl f (m + (sign : ℝ) * (h / 2)) (h / 2)
        (match l2lShiftHalfNatOpt L sign with | some r => r | none => l2lShiftHalf L sign) := fun sign hsign => by
    cases hopt : l2lShiftHalfNatOpt L sign with
    | none => exact l2lShiftHalf_sound hsign hL15
    | some res =>
      have hP14 : P_ORD = 14 := rfl
      obtain ⟨hLlen, hLpt⟩ := hL15
      refine ⟨?_, fun v hv => ?_⟩
      · obtain ⟨c0, hc0, _⟩ := hLpt 0 (by norm_num)
        exact (l2lShiftHalfNatOpt_spec hLlen hsign (fun k hk => hc0 k (by omega)) hopt).1
      · set u := ((sign : ℝ) + v) / 2
        have hu' : |u| ≤ 1 := by
          have hs : |(sign : ℝ)| = 1 := by rcases hsign with rfl | rfl <;> simp
          dsimp [u]; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          have htri : |(sign : ℝ) + v| ≤ 2 := (abs_add_le _ _).trans (by linarith)
          linarith
        obtain ⟨c, hc_iv, hc_eq⟩ := hLpt u hu'
        obtain ⟨_, hres_iv⟩ := l2lShiftHalfNatOpt_spec hLlen hsign (fun k hk => hc_iv k (by omega)) hopt
        refine ⟨fun j => ∑ k ∈ Finset.Ico j (P_ORD + 1), ((Nat.choose k j : ℕ) : ℝ) * (sign : ℝ) ^ (k - j) * (c k / (2 : ℝ) ^ k),
                fun j hj => hres_iv j (by omega), ?_⟩
        have harg : m + (sign : ℝ) * (h / 2) + (h / 2) * v = m + h * u := by dsimp [u]; ring
        rw [harg, hc_eq]
        exact l2l_shift_half_eq P_ORD c (sign : ℝ) v
  have hEq : (match l2lShiftHalfBothNatOpt L with | some r => r | none => (l2lShiftHalf L (-1), l2lShiftHalf L 1)) =
      (match l2lShiftHalfNatOpt L (-1) with | some r => r | none => l2lShiftHalf L (-1),
       match l2lShiftHalfNatOpt L 1 with | some r => r | none => l2lShiftHalf L 1) := by
    unfold l2lShiftHalfBothNatOpt l2lShiftHalfNatOpt
    generalize pack15L2L L = pk
    rcases pk with ⟨bad, pv, prv, sAs⟩
    dsimp only
    cases hb : Nat.beq bad 0 with
    | false => dsimp only
    | true =>
      match sAs with
      | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _] => rfl
      | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _]
      | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _]
      | [_, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _]
      | [_, _, _, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _, _, _]
      | [_, _, _, _, _, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _, _, _, _, _]
      | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => rfl
  dsimp only; rw [hEq]
  have hLL := hOne (-1) (Or.inr rfl)
  have hLR := hOne 1 (Or.inl rfl)
  exact ⟨hLL.1, hLR.1, by simpa using hLL.toVar, by simpa using hLR.toVar⟩

private lemma l2lDeg8Both9_of_len15 {L : LocalPoly} (h15 : L.length = 15) :
    l2lDeg8Both9 L = match l2lShiftHalfBothNatOpt L with | some r => r | none => (l2lShiftHalf L (-1), l2lShiftHalf L 1) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := list_eq_15 h15; rfl

private lemma l2lDeg8Both9_nat_eq {a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 a8 b8 : Int}
    (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) (h3 : a3 ≤ b3) (h4 : a4 ≤ b4)
    (h5 : a5 ≤ b5) (h6 : a6 ≤ b6) (h7 : a7 ≤ b7) (h8 : a8 ≤ b8) :
    let wTail := Int.add (Int.sub b1 a1) (Int.add (Int.sub b2 a2) (Int.add (Int.sub b3 a3)
      (Int.add (Int.sub b4 a4) (Int.add (Int.sub b5 a5) (Int.add (Int.sub b6 a6)
      (Int.add (Int.sub b7 a7) (Int.sub b8 a8)))))))
    let err0 := Int.add wTail 9
    let s1 := Int.mul 128 a1; let s2 := Int.mul 64 a2; let s3 := Int.mul 32 a3
    let s4 := Int.mul 16 a4; let s5 := Int.mul 8 a5; let s6 := Int.mul 4 a6
    let s7 := Int.mul 2 a7; let s8 := a8
    let e0 := Int.add s2 (Int.add s4 (Int.add s6 s8)); let o0 := Int.add s1 (Int.add s3 (Int.add s5 s7))
    let e1 := Int.add s1 (Int.add (Int.mul 3 s3) (Int.add (Int.mul 5 s5) (Int.mul 7 s7)))
    let o1 := Int.add (Int.mul 2 s2) (Int.add (Int.mul 4 s4) (Int.add (Int.mul 6 s6) (Int.mul 8 s8)))
    let e2 := Int.add s2 (Int.add (Int.mul 6 s4) (Int.add (Int.mul 15 s6) (Int.mul 28 s8)))
    let o2 := Int.add (Int.mul 3 s3) (Int.add (Int.mul 10 s5) (Int.mul 21 s7))
    let e3 := Int.add s3 (Int.add (Int.mul 10 s5) (Int.mul 35 s7))
    let o3 := Int.add (Int.mul 4 s4) (Int.add (Int.mul 20 s6) (Int.mul 56 s8))
    let e4 := Int.add s4 (Int.add (Int.mul 15 s6) (Int.mul 70 s8))
    let o4 := Int.add (Int.mul 5 s5) (Int.mul 35 s7)
    let e5 := Int.add s5 (Int.mul 21 s7); let o5 := Int.add (Int.mul 6 s6) (Int.mul 56 s8)
    let e6 := Int.add s6 (Int.mul 28 s8); let o6 := Int.mul 7 s7; let o7 := Int.mul 8 s8
    let q0L := intDiv256 (Int.sub e0 o0); let q0R := intDiv256 (Int.add e0 o0)
    let q1L := intDiv256 (Int.sub e1 o1); let q1R := intDiv256 (Int.add e1 o1)
    let q2L := intDiv256 (Int.sub e2 o2); let q2R := intDiv256 (Int.add e2 o2)
    let q3L := intDiv256 (Int.sub e3 o3); let q3R := intDiv256 (Int.add e3 o3)
    let q4L := intDiv256 (Int.sub e4 o4); let q4R := intDiv256 (Int.add e4 o4)
    let q5L := intDiv256 (Int.sub e5 o5); let q5R := intDiv256 (Int.add e5 o5)
    let q6L := intDiv256 (Int.sub e6 o6); let q6R := intDiv256 (Int.add e6 o6)
    let q7L := intDiv256 (Int.sub s7 o7); let q7R := intDiv256 (Int.add s7 o7)
    let q8 := intDiv256 s8
    let d0L := (Int.sub (Int.add a0 q0L) err0, Int.add (Int.add b0 q0L) err0)
    let d0R := (Int.sub (Int.add a0 q0R) err0, Int.add (Int.add b0 q0R) err0)
    l2lDeg8Both9 [(a0, b0), (a1, b1), (a2, b2), (a3, b3), (a4, b4), (a5, b5), (a6, b6), (a7, b7), (a8, b8)] =
      ([d0L, (q1L, q1L), (q2L, q2L), (q3L, q3L), (q4L, q4L), (q5L, q5L), (q6L, q6L), (q7L, q7L), (q8, q8)],
       [d0R, (q1R, q1R), (q2R, q2R), (q3R, q3R), (q4R, q4R), (q5R, q5R), (q6R, q6R), (q7R, q7R), (q8, q8)]) := by
  dsimp only [l2lDeg8Both9]
  have hw : Int.ofNat (Nat.add (Nat.add (ivWidthNatS2 (a1, b1)) (Nat.add (ivWidthNatS2 (a2, b2))
      (Nat.add (ivWidthNatS2 (a3, b3)) (Nat.add (ivWidthNatS2 (a4, b4))
      (Nat.add (ivWidthNatS2 (a5, b5)) (Nat.add (ivWidthNatS2 (a6, b6))
      (Nat.add (ivWidthNatS2 (a7, b7)) (ivWidthNatS2 (a8, b8))))))))) 9) =
      Int.add (Int.add (Int.sub b1 a1) (Int.add (Int.sub b2 a2) (Int.add (Int.sub b3 a3)
        (Int.add (Int.sub b4 a4) (Int.add (Int.sub b5 a5) (Int.add (Int.sub b6 a6)
        (Int.add (Int.sub b7 a7) (Int.sub b8 a8)))))))) 9 := by
    simp only [Int.ofNat_eq_natCast, Nat.add_eq, Nat.cast_add, Nat.cast_ofNat,
      ivWidthNatS2_eq h1, ivWidthNatS2_eq h2, ivWidthNatS2_eq h3, ivWidthNatS2_eq h4,
      ivWidthNatS2_eq h5, ivWidthNatS2_eq h6, ivWidthNatS2_eq h7, ivWidthNatS2_eq h8,
      int_add_eq, int_sub_eq]
  have hp1 := intPosNeg_eq a1; have hp2 := intPosNeg_eq a2; have hp3 := intPosNeg_eq a3; have hp4 := intPosNeg_eq a4
  have hp5 := intPosNeg_eq a5; have hp6 := intPosNeg_eq a6; have hp7 := intPosNeg_eq a7; have hp8 := intPosNeg_eq a8
  have hm : ∀ (c x : ℕ), ((Nat.mul c x : ℕ) : ℤ) = (c : ℤ) * (x : ℤ) := fun c x => by simp
  have ha : ∀ (x y : ℕ), ((Nat.add x y : ℕ) : ℤ) = (x : ℤ) + (y : ℤ) := fun x y => by simp
  rw [hw]
  have hq0L : div256Diff (Nat.add (Nat.add (Nat.mul 64 (intPosPart a2)) (Nat.add (Nat.mul 16 (intPosPart a4)) (Nat.add (Nat.mul 4 (intPosPart a6)) (intPosPart a8))))
      (Nat.add (Nat.mul 128 (intNegPart a1)) (Nat.add (Nat.mul 32 (intNegPart a3)) (Nat.add (Nat.mul 8 (intNegPart a5)) (Nat.mul 2 (intNegPart a7))))))
      (Nat.add (Nat.add (Nat.mul 64 (intNegPart a2)) (Nat.add (Nat.mul 16 (intNegPart a4)) (Nat.add (Nat.mul 4 (intNegPart a6)) (intNegPart a8))))
      (Nat.add (Nat.mul 128 (intPosPart a1)) (Nat.add (Nat.mul 32 (intPosPart a3)) (Nat.add (Nat.mul 8 (intPosPart a5)) (Nat.mul 2 (intPosPart a7)))))) =
      intDiv256 (Int.sub (Int.add (Int.mul 64 a2) (Int.add (Int.mul 16 a4) (Int.add (Int.mul 4 a6) a8)))
        (Int.add (Int.mul 128 a1) (Int.add (Int.mul 32 a3) (Int.add (Int.mul 8 a5) (Int.mul 2 a7))))) :=
    div256_congr (by simp only [ha, hm, Nat.cast_ofNat, int_sub_eq, int_add_eq, int_mul_eq]; linarith only [hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8])
  have hq0R : div256Diff (Nat.add (Nat.add (Nat.mul 64 (intPosPart a2)) (Nat.add (Nat.mul 16 (intPosPart a4)) (Nat.add (Nat.mul 4 (intPosPart a6)) (intPosPart a8))))
      (Nat.add (Nat.mul 128 (intPosPart a1)) (Nat.add (Nat.mul 32 (intPosPart a3)) (Nat.add (Nat.mul 8 (intPosPart a5)) (Nat.mul 2 (intPosPart a7))))))
      (Nat.add (Nat.add (Nat.mul 64 (intNegPart a2)) (Nat.add (Nat.mul 16 (intNegPart a4)) (Nat.add (Nat.mul 4 (intNegPart a6)) (intNegPart a8))))
      (Nat.add (Nat.mul 128 (intNegPart a1)) (Nat.add (Nat.mul 32 (intNegPart a3)) (Nat.add (Nat.mul 8 (intNegPart a5)) (Nat.mul 2 (intNegPart a7)))))) =
      intDiv256 (Int.add (Int.add (Int.mul 64 a2) (Int.add (Int.mul 16 a4) (Int.add (Int.mul 4 a6) a8)))
        (Int.add (Int.mul 128 a1) (Int.add (Int.mul 32 a3) (Int.add (Int.mul 8 a5) (Int.mul 2 a7))))) :=
    div256_congr (by simp only [ha, hm, Nat.cast_ofNat, int_add_eq, int_mul_eq]; linarith only [hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8])
  have hq1L : div256Diff (Nat.add (Nat.add (Nat.mul 128 (intPosPart a1)) (Nat.add (Nat.mul 3 (Nat.mul 32 (intPosPart a3))) (Nat.add (Nat.mul 5 (Nat.mul 8 (intPosPart a5))) (Nat.mul 7 (Nat.mul 2 (intPosPart a7))))))
      (Nat.add (Nat.mul 2 (Nat.mul 64 (intNegPart a2))) (Nat.add (Nat.mul 4 (Nat.mul 16 (intNegPart a4))) (Nat.add (Nat.mul 6 (Nat.mul 4 (intNegPart a6))) (Nat.mul 8 (intNegPart a8))))))
      (Nat.add (Nat.add (Nat.mul 128 (intNegPart a1)) (Nat.add (Nat.mul 3 (Nat.mul 32 (intNegPart a3))) (Nat.add (Nat.mul 5 (Nat.mul 8 (intNegPart a5))) (Nat.mul 7 (Nat.mul 2 (intNegPart a7))))))
      (Nat.add (Nat.mul 2 (Nat.mul 64 (intPosPart a2))) (Nat.add (Nat.mul 4 (Nat.mul 16 (intPosPart a4))) (Nat.add (Nat.mul 6 (Nat.mul 4 (intPosPart a6))) (Nat.mul 8 (intPosPart a8)))))) =
      intDiv256 (Int.sub (Int.add (Int.mul 128 a1) (Int.add (Int.mul 3 (Int.mul 32 a3)) (Int.add (Int.mul 5 (Int.mul 8 a5)) (Int.mul 7 (Int.mul 2 a7)))))
        (Int.add (Int.mul 2 (Int.mul 64 a2)) (Int.add (Int.mul 4 (Int.mul 16 a4)) (Int.add (Int.mul 6 (Int.mul 4 a6)) (Int.mul 8 a8))))) :=
    div256_congr (by simp only [ha, hm, Nat.cast_ofNat, int_sub_eq, int_add_eq, int_mul_eq]; linarith only [hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8])
  have hq1R : div256Diff (Nat.add (Nat.add (Nat.mul 128 (intPosPart a1)) (Nat.add (Nat.mul 3 (Nat.mul 32 (intPosPart a3))) (Nat.add (Nat.mul 5 (Nat.mul 8 (intPosPart a5))) (Nat.mul 7 (Nat.mul 2 (intPosPart a7))))))
      (Nat.add (Nat.mul 2 (Nat.mul 64 (intPosPart a2))) (Nat.add (Nat.mul 4 (Nat.mul 16 (intPosPart a4))) (Nat.add (Nat.mul 6 (Nat.mul 4 (intPosPart a6))) (Nat.mul 8 (intPosPart a8))))))
      (Nat.add (Nat.add (Nat.mul 128 (intNegPart a1)) (Nat.add (Nat.mul 3 (Nat.mul 32 (intNegPart a3))) (Nat.add (Nat.mul 5 (Nat.mul 8 (intNegPart a5))) (Nat.mul 7 (Nat.mul 2 (intNegPart a7))))))
      (Nat.add (Nat.mul 2 (Nat.mul 64 (intNegPart a2))) (Nat.add (Nat.mul 4 (Nat.mul 16 (intNegPart a4))) (Nat.add (Nat.mul 6 (Nat.mul 4 (intNegPart a6))) (Nat.mul 8 (intNegPart a8)))))) =
      intDiv256 (Int.add (Int.add (Int.mul 128 a1) (Int.add (Int.mul 3 (Int.mul 32 a3)) (Int.add (Int.mul 5 (Int.mul 8 a5)) (Int.mul 7 (Int.mul 2 a7)))))
        (Int.add (Int.mul 2 (Int.mul 64 a2)) (Int.add (Int.mul 4 (Int.mul 16 a4)) (Int.add (Int.mul 6 (Int.mul 4 a6)) (Int.mul 8 a8))))) :=
    div256_congr (by simp only [ha, hm, Nat.cast_ofNat, int_add_eq, int_mul_eq]; linarith only [hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8])
  have hq2L : div256Diff (Nat.add (Nat.add (Nat.mul 64 (intPosPart a2)) (Nat.add (Nat.mul 6 (Nat.mul 16 (intPosPart a4))) (Nat.add (Nat.mul 15 (Nat.mul 4 (intPosPart a6))) (Nat.mul 28 (intPosPart a8)))))
      (Nat.add (Nat.mul 3 (Nat.mul 32 (intNegPart a3))) (Nat.add (Nat.mul 10 (Nat.mul 8 (intNegPart a5))) (Nat.mul 21 (Nat.mul 2 (intNegPart a7))))))
      (Nat.add (Nat.add (Nat.mul 64 (intNegPart a2)) (Nat.add (Nat.mul 6 (Nat.mul 16 (intNegPart a4))) (Nat.add (Nat.mul 15 (Nat.mul 4 (intNegPart a6))) (Nat.mul 28 (intNegPart a8)))))
      (Nat.add (Nat.mul 3 (Nat.mul 32 (intPosPart a3))) (Nat.add (Nat.mul 10 (Nat.mul 8 (intPosPart a5))) (Nat.mul 21 (Nat.mul 2 (intPosPart a7)))))) =
      intDiv256 (Int.sub (Int.add (Int.mul 64 a2) (Int.add (Int.mul 6 (Int.mul 16 a4)) (Int.add (Int.mul 15 (Int.mul 4 a6)) (Int.mul 28 a8))))
        (Int.add (Int.mul 3 (Int.mul 32 a3)) (Int.add (Int.mul 10 (Int.mul 8 a5)) (Int.mul 21 (Int.mul 2 a7))))) :=
    div256_congr (by simp only [ha, hm, Nat.cast_ofNat, int_sub_eq, int_add_eq, int_mul_eq]; linarith only [hp2, hp3, hp4, hp5, hp6, hp7, hp8])
  have hq2R : div256Diff (Nat.add (Nat.add (Nat.mul 64 (intPosPart a2)) (Nat.add (Nat.mul 6 (Nat.mul 16 (intPosPart a4))) (Nat.add (Nat.mul 15 (Nat.mul 4 (intPosPart a6))) (Nat.mul 28 (intPosPart a8)))))
      (Nat.add (Nat.mul 3 (Nat.mul 32 (intPosPart a3))) (Nat.add (Nat.mul 10 (Nat.mul 8 (intPosPart a5))) (Nat.mul 21 (Nat.mul 2 (intPosPart a7))))))
      (Nat.add (Nat.add (Nat.mul 64 (intNegPart a2)) (Nat.add (Nat.mul 6 (Nat.mul 16 (intNegPart a4))) (Nat.add (Nat.mul 15 (Nat.mul 4 (intNegPart a6))) (Nat.mul 28 (intNegPart a8)))))
      (Nat.add (Nat.mul 3 (Nat.mul 32 (intNegPart a3))) (Nat.add (Nat.mul 10 (Nat.mul 8 (intNegPart a5))) (Nat.mul 21 (Nat.mul 2 (intNegPart a7)))))) =
      intDiv256 (Int.add (Int.add (Int.mul 64 a2) (Int.add (Int.mul 6 (Int.mul 16 a4)) (Int.add (Int.mul 15 (Int.mul 4 a6)) (Int.mul 28 a8))))
        (Int.add (Int.mul 3 (Int.mul 32 a3)) (Int.add (Int.mul 10 (Int.mul 8 a5)) (Int.mul 21 (Int.mul 2 a7))))) :=
    div256_congr (by simp only [ha, hm, Nat.cast_ofNat, int_add_eq, int_mul_eq]; linarith only [hp2, hp3, hp4, hp5, hp6, hp7, hp8])
  have hq3L : div256Diff (Nat.add (Nat.add (Nat.mul 32 (intPosPart a3)) (Nat.add (Nat.mul 10 (Nat.mul 8 (intPosPart a5))) (Nat.mul 35 (Nat.mul 2 (intPosPart a7)))))
      (Nat.add (Nat.mul 4 (Nat.mul 16 (intNegPart a4))) (Nat.add (Nat.mul 20 (Nat.mul 4 (intNegPart a6))) (Nat.mul 56 (intNegPart a8)))))
      (Nat.add (Nat.add (Nat.mul 32 (intNegPart a3)) (Nat.add (Nat.mul 10 (Nat.mul 8 (intNegPart a5))) (Nat.mul 35 (Nat.mul 2 (intNegPart a7)))))
      (Nat.add (Nat.mul 4 (Nat.mul 16 (intPosPart a4))) (Nat.add (Nat.mul 20 (Nat.mul 4 (intPosPart a6))) (Nat.mul 56 (intPosPart a8))))) =
      intDiv256 (Int.sub (Int.add (Int.mul 32 a3) (Int.add (Int.mul 10 (Int.mul 8 a5)) (Int.mul 35 (Int.mul 2 a7))))
        (Int.add (Int.mul 4 (Int.mul 16 a4)) (Int.add (Int.mul 20 (Int.mul 4 a6)) (Int.mul 56 a8)))) :=
    div256_congr (by simp only [ha, hm, Nat.cast_ofNat, int_sub_eq, int_add_eq, int_mul_eq]; linarith only [hp3, hp4, hp5, hp6, hp7, hp8])
  have hq3R : div256Diff (Nat.add (Nat.add (Nat.mul 32 (intPosPart a3)) (Nat.add (Nat.mul 10 (Nat.mul 8 (intPosPart a5))) (Nat.mul 35 (Nat.mul 2 (intPosPart a7)))))
      (Nat.add (Nat.mul 4 (Nat.mul 16 (intPosPart a4))) (Nat.add (Nat.mul 20 (Nat.mul 4 (intPosPart a6))) (Nat.mul 56 (intPosPart a8)))))
      (Nat.add (Nat.add (Nat.mul 32 (intNegPart a3)) (Nat.add (Nat.mul 10 (Nat.mul 8 (intNegPart a5))) (Nat.mul 35 (Nat.mul 2 (intNegPart a7)))))
      (Nat.add (Nat.mul 4 (Nat.mul 16 (intNegPart a4))) (Nat.add (Nat.mul 20 (Nat.mul 4 (intNegPart a6))) (Nat.mul 56 (intNegPart a8))))) =
      intDiv256 (Int.add (Int.add (Int.mul 32 a3) (Int.add (Int.mul 10 (Int.mul 8 a5)) (Int.mul 35 (Int.mul 2 a7))))
        (Int.add (Int.mul 4 (Int.mul 16 a4)) (Int.add (Int.mul 20 (Int.mul 4 a6)) (Int.mul 56 a8)))) :=
    div256_congr (by simp only [ha, hm, Nat.cast_ofNat, int_add_eq, int_mul_eq]; linarith only [hp3, hp4, hp5, hp6, hp7, hp8])
  have hq4L : div256Diff (Nat.add (Nat.add (Nat.mul 16 (intPosPart a4)) (Nat.add (Nat.mul 15 (Nat.mul 4 (intPosPart a6))) (Nat.mul 70 (intPosPart a8))))
      (Nat.add (Nat.mul 5 (Nat.mul 8 (intNegPart a5))) (Nat.mul 35 (Nat.mul 2 (intNegPart a7)))))
      (Nat.add (Nat.add (Nat.mul 16 (intNegPart a4)) (Nat.add (Nat.mul 15 (Nat.mul 4 (intNegPart a6))) (Nat.mul 70 (intNegPart a8))))
      (Nat.add (Nat.mul 5 (Nat.mul 8 (intPosPart a5))) (Nat.mul 35 (Nat.mul 2 (intPosPart a7))))) =
      intDiv256 (Int.sub (Int.add (Int.mul 16 a4) (Int.add (Int.mul 15 (Int.mul 4 a6)) (Int.mul 70 a8)))
        (Int.add (Int.mul 5 (Int.mul 8 a5)) (Int.mul 35 (Int.mul 2 a7)))) :=
    div256_congr (by simp only [ha, hm, Nat.cast_ofNat, int_sub_eq, int_add_eq, int_mul_eq]; linarith only [hp4, hp5, hp6, hp7, hp8])
  have hq4R : div256Diff (Nat.add (Nat.add (Nat.mul 16 (intPosPart a4)) (Nat.add (Nat.mul 15 (Nat.mul 4 (intPosPart a6))) (Nat.mul 70 (intPosPart a8))))
      (Nat.add (Nat.mul 5 (Nat.mul 8 (intPosPart a5))) (Nat.mul 35 (Nat.mul 2 (intPosPart a7)))))
      (Nat.add (Nat.add (Nat.mul 16 (intNegPart a4)) (Nat.add (Nat.mul 15 (Nat.mul 4 (intNegPart a6))) (Nat.mul 70 (intNegPart a8))))
      (Nat.add (Nat.mul 5 (Nat.mul 8 (intNegPart a5))) (Nat.mul 35 (Nat.mul 2 (intNegPart a7))))) =
      intDiv256 (Int.add (Int.add (Int.mul 16 a4) (Int.add (Int.mul 15 (Int.mul 4 a6)) (Int.mul 70 a8)))
        (Int.add (Int.mul 5 (Int.mul 8 a5)) (Int.mul 35 (Int.mul 2 a7)))) :=
    div256_congr (by simp only [ha, hm, Nat.cast_ofNat, int_add_eq, int_mul_eq]; linarith only [hp4, hp5, hp6, hp7, hp8])
  have hq5L : div256Diff (Nat.add (Nat.add (Nat.mul 8 (intPosPart a5)) (Nat.mul 21 (Nat.mul 2 (intPosPart a7))))
      (Nat.add (Nat.mul 6 (Nat.mul 4 (intNegPart a6))) (Nat.mul 56 (intNegPart a8))))
      (Nat.add (Nat.add (Nat.mul 8 (intNegPart a5)) (Nat.mul 21 (Nat.mul 2 (intNegPart a7))))
      (Nat.add (Nat.mul 6 (Nat.mul 4 (intPosPart a6))) (Nat.mul 56 (intPosPart a8)))) =
      intDiv256 (Int.sub (Int.add (Int.mul 8 a5) (Int.mul 21 (Int.mul 2 a7)))
        (Int.add (Int.mul 6 (Int.mul 4 a6)) (Int.mul 56 a8))) :=
    div256_congr (by simp only [ha, hm, Nat.cast_ofNat, int_sub_eq, int_add_eq, int_mul_eq]; linarith only [hp5, hp6, hp7, hp8])
  have hq5R : div256Diff (Nat.add (Nat.add (Nat.mul 8 (intPosPart a5)) (Nat.mul 21 (Nat.mul 2 (intPosPart a7))))
      (Nat.add (Nat.mul 6 (Nat.mul 4 (intPosPart a6))) (Nat.mul 56 (intPosPart a8))))
      (Nat.add (Nat.add (Nat.mul 8 (intNegPart a5)) (Nat.mul 21 (Nat.mul 2 (intNegPart a7))))
      (Nat.add (Nat.mul 6 (Nat.mul 4 (intNegPart a6))) (Nat.mul 56 (intNegPart a8)))) =
      intDiv256 (Int.add (Int.add (Int.mul 8 a5) (Int.mul 21 (Int.mul 2 a7)))
        (Int.add (Int.mul 6 (Int.mul 4 a6)) (Int.mul 56 a8))) :=
    div256_congr (by simp only [ha, hm, Nat.cast_ofNat, int_add_eq, int_mul_eq]; linarith only [hp5, hp6, hp7, hp8])
  have hq6L : div256Diff (Nat.add (Nat.add (Nat.mul 4 (intPosPart a6)) (Nat.mul 28 (intPosPart a8)))
      (Nat.mul 7 (Nat.mul 2 (intNegPart a7))))
      (Nat.add (Nat.add (Nat.mul 4 (intNegPart a6)) (Nat.mul 28 (intNegPart a8)))
      (Nat.mul 7 (Nat.mul 2 (intPosPart a7)))) =
      intDiv256 (Int.sub (Int.add (Int.mul 4 a6) (Int.mul 28 a8)) (Int.mul 7 (Int.mul 2 a7))) :=
    div256_congr (by simp only [ha, hm, Nat.cast_ofNat, int_sub_eq, int_add_eq, int_mul_eq]; linarith only [hp6, hp7, hp8])
  have hq6R : div256Diff (Nat.add (Nat.add (Nat.mul 4 (intPosPart a6)) (Nat.mul 28 (intPosPart a8)))
      (Nat.mul 7 (Nat.mul 2 (intPosPart a7))))
      (Nat.add (Nat.add (Nat.mul 4 (intNegPart a6)) (Nat.mul 28 (intNegPart a8)))
      (Nat.mul 7 (Nat.mul 2 (intNegPart a7)))) =
      intDiv256 (Int.add (Int.add (Int.mul 4 a6) (Int.mul 28 a8)) (Int.mul 7 (Int.mul 2 a7))) :=
    div256_congr (by simp only [ha, hm, Nat.cast_ofNat, int_add_eq, int_mul_eq]; linarith only [hp6, hp7, hp8])
  have hq7L : div256Diff (Nat.add (Nat.mul 2 (intPosPart a7)) (Nat.mul 8 (intNegPart a8)))
      (Nat.add (Nat.mul 2 (intNegPart a7)) (Nat.mul 8 (intPosPart a8))) =
      intDiv256 (Int.sub (Int.mul 2 a7) (Int.mul 8 a8)) :=
    div256_congr (by simp only [ha, hm, Nat.cast_ofNat, int_sub_eq, int_mul_eq]; linarith only [hp7, hp8])
  have hq7R : div256Diff (Nat.add (Nat.mul 2 (intPosPart a7)) (Nat.mul 8 (intPosPart a8)))
      (Nat.add (Nat.mul 2 (intNegPart a7)) (Nat.mul 8 (intNegPart a8))) =
      intDiv256 (Int.add (Int.mul 2 a7) (Int.mul 8 a8)) :=
    div256_congr (by simp only [ha, hm, Nat.cast_ofNat, int_add_eq, int_mul_eq]; linarith only [hp7, hp8])
  rw [hq0L, hq0R, hq1L, hq1R, hq2L, hq2R, hq3L, hq3R, hq4L, hq4R, hq5L, hq5R, hq6L, hq6R, hq7L, hq7R]

theorem l2lDeg8Both9_sound {f : ℝ → ℝ} {m h : ℝ} {L : LocalPoly}
    (hlen : L.length = 9 ∨ L.length = 15) (hL : LocalPolyEnclVar f m h L) :
    ((l2lDeg8Both9 L).1.length = 9 ∨ (l2lDeg8Both9 L).1.length = 15) ∧
    ((l2lDeg8Both9 L).2.length = 9 ∨ (l2lDeg8Both9 L).2.length = 15) ∧
    LocalPolyEnclVar f (m + (-1 : ℝ) * (h / 2)) (h / 2) (l2lDeg8Both9 L).1 ∧
    LocalPolyEnclVar f (m + (1 : ℝ) * (h / 2)) (h / 2) (l2lDeg8Both9 L).2 := by
  rcases hlen with h9 | h15
  · obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, rfl⟩ := list_eq_9_s2 h9
    rcases x0 with ⟨a0, b0⟩; rcases x1 with ⟨a1, b1⟩; rcases x2 with ⟨a2, b2⟩
    rcases x3 with ⟨a3, b3⟩; rcases x4 with ⟨a4, b4⟩; rcases x5 with ⟨a5, b5⟩
    rcases x6 with ⟨a6, b6⟩; rcases x7 with ⟨a7, b7⟩; rcases x8 with ⟨a8, b8⟩
    obtain ⟨c0, hc0, _⟩ := hL 0 (by norm_num)
    have hle : ∀ {u v : Int} {r : ℝ}, InIv r (u, v) → u ≤ v := fun {u v _} h => by
      have : (u : ℝ) ≤ (v : ℝ) := h.1.trans h.2; exact_mod_cast this
    have heq := l2lDeg8Both9_nat_eq (a0 := a0) (b0 := b0)
      (hle (by simpa using hc0 1 (by simp))) (hle (by simpa using hc0 2 (by simp)))
      (hle (by simpa using hc0 3 (by simp))) (hle (by simpa using hc0 4 (by simp)))
      (hle (by simpa using hc0 5 (by simp))) (hle (by simpa using hc0 6 (by simp)))
      (hle (by simpa using hc0 7 (by simp))) (hle (by simpa using hc0 8 (by simp)))
    rw [heq]
    exact ⟨Or.inl rfl, Or.inl rfl, l2lDeg8Both9_side hL false, l2lDeg8Both9_side hL true⟩
  · rw [l2lDeg8Both9_of_len15 h15]
    obtain ⟨h1, h2, h3, h4⟩ := l2lShiftHalfFallback_sound h15 hL
    exact ⟨Or.inr h1, Or.inr h2, h3, h4⟩

private lemma l2lDeg3Both9_side {f : ℝ → ℝ} {m h : ℝ} {a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 a8 b8 : Int}
    (hL : LocalPolyEnclVar f m h [(a0, b0), (a1, b1), (a2, b2), (a3, b3), (a4, b4), (a5, b5), (a6, b6), (a7, b7), (a8, b8)])
    (isRight : Bool) :
    let wTail := Int.add (Int.sub b1 a1) (Int.add (Int.sub b2 a2) (Int.add (Int.sub b3 a3)
      (Int.add (Int.sub b4 a4) (Int.add (Int.sub b5 a5) (Int.add (Int.sub b6 a6)
      (Int.add (Int.sub b7 a7) (Int.sub b8 a8)))))))
    let s1 := Int.mul 128 a1; let s2 := Int.mul 64 a2; let s3 := Int.mul 32 a3
    let s4 := Int.mul 16 a4; let s5 := Int.mul 8 a5; let s6 := Int.mul 4 a6
    let s7 := Int.mul 2 a7; let s8 := a8
    let e0 := Int.add s2 (Int.add s4 (Int.add s6 s8)); let o0 := Int.add s1 (Int.add s3 (Int.add s5 s7))
    let e1 := Int.add s1 (Int.add (Int.mul 3 s3) (Int.add (Int.mul 5 s5) (Int.mul 7 s7)))
    let o1 := Int.add (Int.mul 2 s2) (Int.add (Int.mul 4 s4) (Int.add (Int.mul 6 s6) (Int.mul 8 s8)))
    let e2 := Int.add s2 (Int.add (Int.mul 6 s4) (Int.add (Int.mul 15 s6) (Int.mul 28 s8)))
    let o2 := Int.add (Int.mul 3 s3) (Int.add (Int.mul 10 s5) (Int.mul 21 s7))
    let e3 := Int.add s3 (Int.add (Int.mul 10 s5) (Int.mul 35 s7))
    let o3 := Int.add (Int.mul 4 s4) (Int.add (Int.mul 20 s6) (Int.mul 56 s8))
    let e4 := Int.add s4 (Int.add (Int.mul 15 s6) (Int.mul 70 s8))
    let o4 := Int.add (Int.mul 5 s5) (Int.mul 35 s7)
    let e5 := Int.add s5 (Int.mul 21 s7); let o5 := Int.add (Int.mul 6 s6) (Int.mul 56 s8)
    let e6 := Int.add s6 (Int.mul 28 s8); let o6 := Int.mul 7 s7; let o7 := Int.mul 8 s8
    let comb : Int → Int → Int := fun e o => if isRight then Int.add e o else Int.sub e o
    let t := Nat.div (Nat.add (Nat.add (comb e4 o4).natAbs (Nat.add (comb e5 o5).natAbs
      (Nat.add (comb e6 o6).natAbs (Nat.add (comb s7 o7).natAbs s8.natAbs)))) 255) 256
    let err := Int.add (Int.add wTail 4) (Int.ofNat t)
    let q0 := intDiv256 (comb e0 o0); let q1 := intDiv256 (comb e1 o1)
    let q2 := intDiv256 (comb e2 o2); let q3 := intDiv256 (comb e3 o3)
    let d0 := (Int.sub (Int.add a0 q0) err, Int.add (Int.add b0 q0) err)
    LocalPolyEnclVar f (m + (if isRight then 1 else -1) * (h / 2)) (h / 2)
      [d0, (q1, q1), (q2, q2), (q3, q3)] := by
  dsimp only
  intro v hv
  set s : ℝ := if isRight then 1 else -1
  have hs2 : s ^ 2 = 1 := by cases isRight <;> simp [s]
  set u : ℝ := (s + v) / 2
  have hu : |u| ≤ 1 := by
    have hs1 : |s| = 1 := by cases isRight <;> simp [s]
    have h1 := abs_add_le s v
    dsimp [u]; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_le_one (by norm_num)]; linarith
  have harg : m + s * (h / 2) + h / 2 * v = m + h * u := by dsimp [u]; ring
  obtain ⟨c, hc, hfeq⟩ := hL u hu
  have hci : ∀ k < 9, InIv (c k) ([(a0, b0), (a1, b1), (a2, b2), (a3, b3), (a4, b4), (a5, b5), (a6, b6), (a7, b7), (a8, b8)].getD k ivZero) := hc
  have hwStep : ∀ (ck : ℝ) (ak bk : Int) (k : ℕ), InIv ck (ak, bk) →
      |(S : ℝ) * ((ck - (ak : ℝ) / S) * u ^ k)| ≤ (bk : ℝ) - (ak : ℝ) := fun ck ak bk k hck => by
    rcases hck with ⟨h1, h2⟩
    have hnn : 0 ≤ (S : ℝ) * ck - (ak : ℝ) := by linarith
    have hle : (S : ℝ) * ck - (ak : ℝ) ≤ (bk : ℝ) - (ak : ℝ) := by linarith
    have hrew : (S : ℝ) * ((ck - (ak : ℝ) / S) * u ^ k) = ((S : ℝ) * ck - (ak : ℝ)) * u ^ k := by
      field_simp [Sr_pos.ne']
    rw [hrew, abs_mul, abs_of_nonneg hnn, abs_pow]
    exact (mul_le_of_le_one_right hnn (pow_le_one₀ (abs_nonneg u) hu)).trans hle
  have h1 := hwStep (c 1) a1 b1 1 (by simpa using hci 1 (by omega))
  have h2 := hwStep (c 2) a2 b2 2 (by simpa using hci 2 (by omega))
  have h3 := hwStep (c 3) a3 b3 3 (by simpa using hci 3 (by omega))
  have h4 := hwStep (c 4) a4 b4 4 (by simpa using hci 4 (by omega))
  have h5 := hwStep (c 5) a5 b5 5 (by simpa using hci 5 (by omega))
  have h6 := hwStep (c 6) a6 b6 6 (by simpa using hci 6 (by omega))
  have h7 := hwStep (c 7) a7 b7 7 (by simpa using hci 7 (by omega))
  have h8 := hwStep (c 8) a8 b8 8 (by simpa using hci 8 (by omega))
  let comb : Int → Int → Int := fun e o => if isRight then Int.add e o else Int.sub e o
  have hcombR : ∀ e o : Int, (comb e o : ℝ) = (e : ℝ) + s * (o : ℝ) := fun e o => by
    cases isRight with
    | false => simp [comb, s, int_sub_eq]; ring
    | true => simp [comb, s]
  set s1 := Int.mul 128 a1; set s2 := Int.mul 64 a2; set s3 := Int.mul 32 a3
  set s4 := Int.mul 16 a4; set s5 := Int.mul 8 a5; set s6 := Int.mul 4 a6
  set s7 := Int.mul 2 a7; set s8 := a8
  set e0 := Int.add s2 (Int.add s4 (Int.add s6 s8)); set o0 := Int.add s1 (Int.add s3 (Int.add s5 s7))
  set e1 := Int.add s1 (Int.add (Int.mul 3 s3) (Int.add (Int.mul 5 s5) (Int.mul 7 s7)))
  set o1 := Int.add (Int.mul 2 s2) (Int.add (Int.mul 4 s4) (Int.add (Int.mul 6 s6) (Int.mul 8 s8)))
  set e2 := Int.add s2 (Int.add (Int.mul 6 s4) (Int.add (Int.mul 15 s6) (Int.mul 28 s8)))
  set o2 := Int.add (Int.mul 3 s3) (Int.add (Int.mul 10 s5) (Int.mul 21 s7))
  set e3 := Int.add s3 (Int.add (Int.mul 10 s5) (Int.mul 35 s7))
  set o3 := Int.add (Int.mul 4 s4) (Int.add (Int.mul 20 s6) (Int.mul 56 s8))
  set e4 := Int.add s4 (Int.add (Int.mul 15 s6) (Int.mul 70 s8))
  set o4 := Int.add (Int.mul 5 s5) (Int.mul 35 s7)
  set e5 := Int.add s5 (Int.mul 21 s7); set o5 := Int.add (Int.mul 6 s6) (Int.mul 56 s8)
  set e6 := Int.add s6 (Int.mul 28 s8); set o6 := Int.mul 7 s7; set o7 := Int.mul 8 s8
  set q0 := intDiv256 (comb e0 o0); set q1 := intDiv256 (comb e1 o1)
  set q2 := intDiv256 (comb e2 o2); set q3 := intDiv256 (comb e3 o3)
  have hqErr : ∀ (x : Int) (k : ℕ), |((x : ℝ) / 256 - (intDiv256 x : ℝ)) * v ^ k| ≤ 1 := fun x k => by
    have he := intDiv256_err x
    rw [abs_mul, abs_of_nonneg he.1, abs_pow]
    exact (mul_le_of_le_one_right he.1 (pow_le_one₀ (abs_nonneg v) hv)).trans he.2
  have hr0 := hqErr (comb e0 o0) 0; have hr1 := hqErr (comb e1 o1) 1
  have hr2 := hqErr (comb e2 o2) 2; have hr3 := hqErr (comb e3 o3) 3
  set dW : ℝ := (c 1 - (a1 : ℝ) / S) * u ^ 1 + (c 2 - (a2 : ℝ) / S) * u ^ 2 + (c 3 - (a3 : ℝ) / S) * u ^ 3 +
    (c 4 - (a4 : ℝ) / S) * u ^ 4 + (c 5 - (a5 : ℝ) / S) * u ^ 5 + (c 6 - (a6 : ℝ) / S) * u ^ 6 +
    (c 7 - (a7 : ℝ) / S) * u ^ 7 + (c 8 - (a8 : ℝ) / S) * u ^ 8
  set dQ : ℝ := ((comb e0 o0 : ℝ) / 256 - (q0 : ℝ)) * v ^ 0 + ((comb e1 o1 : ℝ) / 256 - (q1 : ℝ)) * v ^ 1 +
    ((comb e2 o2 : ℝ) / 256 - (q2 : ℝ)) * v ^ 2 + ((comb e3 o3 : ℝ) / 256 - (q3 : ℝ)) * v ^ 3
  set dT : ℝ := ((comb e4 o4 : ℝ) * v ^ 4 + (comb e5 o5 : ℝ) * v ^ 5 + (comb e6 o6 : ℝ) * v ^ 6 +
    (comb s7 o7 : ℝ) * v ^ 7 + (s8 : ℝ) * v ^ 8) / 256
  have hId := poly9_shift_identity (a1 : ℝ) (a2 : ℝ) (a3 : ℝ) (a4 : ℝ) (a5 : ℝ) (a6 : ℝ) (a7 : ℝ) (a8 : ℝ) s v hs2
  have hPtEq : (a1 : ℝ) * u + (a2 : ℝ) * u ^ 2 + (a3 : ℝ) * u ^ 3 + (a4 : ℝ) * u ^ 4 +
      (a5 : ℝ) * u ^ 5 + (a6 : ℝ) * u ^ 6 + (a7 : ℝ) * u ^ 7 + (a8 : ℝ) * u ^ 8 =
      ((q0 : ℝ) + dQ + dT) + (q1 : ℝ) * v + (q2 : ℝ) * v ^ 2 + (q3 : ℝ) * v ^ 3 := by
    have h1' : (comb e0 o0 : ℝ) + (comb e1 o1 : ℝ) * v + (comb e2 o2 : ℝ) * v ^ 2 + (comb e3 o3 : ℝ) * v ^ 3 +
        (comb e4 o4 : ℝ) * v ^ 4 + (comb e5 o5 : ℝ) * v ^ 5 + (comb e6 o6 : ℝ) * v ^ 6 +
        (comb s7 o7 : ℝ) * v ^ 7 + (s8 : ℝ) * v ^ 8 =
        256 * ((a1 : ℝ) * u + (a2 : ℝ) * u ^ 2 + (a3 : ℝ) * u ^ 3 + (a4 : ℝ) * u ^ 4 +
          (a5 : ℝ) * u ^ 5 + (a6 : ℝ) * u ^ 6 + (a7 : ℝ) * u ^ 7 + (a8 : ℝ) * u ^ 8) := by
      rw [hcombR, hcombR, hcombR, hcombR, hcombR, hcombR, hcombR, hcombR]
      dsimp only [e0, o0, e1, o1, e2, o2, e3, o3, e4, o4, e5, o5, e6, o6, o7, s1, s2, s3, s4, s5, s6, s7, s8]
      simp only [int_add_eq, int_mul_eq, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
      dsimp only [u]; linarith [hId]
    dsimp only [dQ, dT]; linarith
  have hInPt : ∀ z : Int, InIv ((z : ℝ) / S) (z, z) := fun z => by
    dsimp [InIv]; rw [mul_div_cancel₀ _ Sr_pos.ne']; exact ⟨le_rfl, le_rfl⟩
  set tN : ℕ := Nat.div (Nat.add (Nat.add (comb e4 o4).natAbs (Nat.add (comb e5 o5).natAbs
    (Nat.add (comb e6 o6).natAbs (Nat.add (comb s7 o7).natAbs s8.natAbs)))) 255) 256
  have hdTBnd : |dT| ≤ (tN : ℝ) := by
    have hna : ∀ (z : Int) (k : ℕ), |(z : ℝ) * v ^ k| ≤ (z.natAbs : ℝ) := fun z k => by
      rw [abs_mul, abs_pow, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) (pow_le_one₀ (abs_nonneg v) hv)
    have htSum : |(comb e4 o4 : ℝ) * v ^ 4 + (comb e5 o5 : ℝ) * v ^ 5 + (comb e6 o6 : ℝ) * v ^ 6 +
        (comb s7 o7 : ℝ) * v ^ 7 + (s8 : ℝ) * v ^ 8| ≤
        ((comb e4 o4).natAbs : ℝ) + ((comb e5 o5).natAbs : ℝ) + ((comb e6 o6).natAbs : ℝ) +
        ((comb s7 o7).natAbs : ℝ) + (s8.natAbs : ℝ) := by
      have a1 := abs_add_le ((comb e4 o4 : ℝ) * v ^ 4 + (comb e5 o5 : ℝ) * v ^ 5 + (comb e6 o6 : ℝ) * v ^ 6 + (comb s7 o7 : ℝ) * v ^ 7) ((s8 : ℝ) * v ^ 8)
      have a2 := abs_add_le ((comb e4 o4 : ℝ) * v ^ 4 + (comb e5 o5 : ℝ) * v ^ 5 + (comb e6 o6 : ℝ) * v ^ 6) ((comb s7 o7 : ℝ) * v ^ 7)
      have a3 := abs_add_le ((comb e4 o4 : ℝ) * v ^ 4 + (comb e5 o5 : ℝ) * v ^ 5) ((comb e6 o6 : ℝ) * v ^ 6)
      have a4 := abs_add_le ((comb e4 o4 : ℝ) * v ^ 4) ((comb e5 o5 : ℝ) * v ^ 5)
      linarith only [a1, a2, a3, a4, hna (comb e4 o4) 4, hna (comb e5 o5) 5, hna (comb e6 o6) 6, hna (comb s7 o7) 7, hna s8 8]
    have hceil : (comb e4 o4).natAbs + ((comb e5 o5).natAbs + ((comb e6 o6).natAbs + ((comb s7 o7).natAbs + s8.natAbs))) ≤ 256 * tN := by
      set n := (comb e4 o4).natAbs + ((comb e5 o5).natAbs + ((comb e6 o6).natAbs + ((comb s7 o7).natAbs + s8.natAbs)))
      change n ≤ 256 * ((n + 255) / 256)
      have hdm := Nat.div_add_mod (n + 255) 256
      have hlt := Nat.mod_lt (n + 255) (by decide : 0 < 256)
      omega
    have hceilR : (((comb e4 o4).natAbs : ℝ) + ((comb e5 o5).natAbs : ℝ) + ((comb e6 o6).natAbs : ℝ) +
        ((comb s7 o7).natAbs : ℝ) + (s8.natAbs : ℝ)) ≤ 256 * (tN : ℝ) := by
      have := Nat.cast_le (α := ℝ).mpr hceil; push_cast at this; linarith
    dsimp [dT]; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 256), div_le_iff₀ (by norm_num : (0 : ℝ) < 256)]
    linarith only [htSum, hceilR]
  have hc0Ok : InIv (c 0 + ((q0 : ℝ) + dQ + dT) / S + dW)
      (Int.sub (Int.add a0 q0) (Int.add (Int.add (Int.add (Int.sub b1 a1) (Int.add (Int.sub b2 a2) (Int.add (Int.sub b3 a3)
        (Int.add (Int.sub b4 a4) (Int.add (Int.sub b5 a5) (Int.add (Int.sub b6 a6)
        (Int.add (Int.sub b7 a7) (Int.sub b8 a8)))))))) 4) (Int.ofNat tN)),
       Int.add (Int.add b0 q0) (Int.add (Int.add (Int.add (Int.sub b1 a1) (Int.add (Int.sub b2 a2) (Int.add (Int.sub b3 a3)
        (Int.add (Int.sub b4 a4) (Int.add (Int.sub b5 a5) (Int.add (Int.sub b6 a6)
        (Int.add (Int.sub b7 a7) (Int.sub b8 a8)))))))) 4) (Int.ofNat tN))) := by
    have hc0 : InIv (c 0) (a0, b0) := by simpa using hci 0 (by omega)
    rcases hc0 with ⟨h0l, h0h⟩
    have hdWBnd : |(S : ℝ) * dW| ≤ ((b1 : ℝ) - (a1 : ℝ)) + ((b2 : ℝ) - (a2 : ℝ)) + ((b3 : ℝ) - (a3 : ℝ)) +
        ((b4 : ℝ) - (a4 : ℝ)) + ((b5 : ℝ) - (a5 : ℝ)) + ((b6 : ℝ) - (a6 : ℝ)) + ((b7 : ℝ) - (a7 : ℝ)) + ((b8 : ℝ) - (a8 : ℝ)) := by
      have hmul : (S : ℝ) * dW = (S : ℝ) * ((c 1 - (a1 : ℝ) / S) * u ^ 1) + (S : ℝ) * ((c 2 - (a2 : ℝ) / S) * u ^ 2) +
          (S : ℝ) * ((c 3 - (a3 : ℝ) / S) * u ^ 3) + (S : ℝ) * ((c 4 - (a4 : ℝ) / S) * u ^ 4) +
          (S : ℝ) * ((c 5 - (a5 : ℝ) / S) * u ^ 5) + (S : ℝ) * ((c 6 - (a6 : ℝ) / S) * u ^ 6) +
          (S : ℝ) * ((c 7 - (a7 : ℝ) / S) * u ^ 7) + (S : ℝ) * ((c 8 - (a8 : ℝ) / S) * u ^ 8) := by dsimp [dW]; ring
      rw [hmul]
      have t1 := abs_add_le ((S : ℝ) * ((c 1 - (a1 : ℝ) / S) * u ^ 1) + (S : ℝ) * ((c 2 - (a2 : ℝ) / S) * u ^ 2) +
        (S : ℝ) * ((c 3 - (a3 : ℝ) / S) * u ^ 3) + (S : ℝ) * ((c 4 - (a4 : ℝ) / S) * u ^ 4) +
        (S : ℝ) * ((c 5 - (a5 : ℝ) / S) * u ^ 5) + (S : ℝ) * ((c 6 - (a6 : ℝ) / S) * u ^ 6) +
        (S : ℝ) * ((c 7 - (a7 : ℝ) / S) * u ^ 7)) ((S : ℝ) * ((c 8 - (a8 : ℝ) / S) * u ^ 8))
      have t2 := abs_add_le ((S : ℝ) * ((c 1 - (a1 : ℝ) / S) * u ^ 1) + (S : ℝ) * ((c 2 - (a2 : ℝ) / S) * u ^ 2) +
        (S : ℝ) * ((c 3 - (a3 : ℝ) / S) * u ^ 3) + (S : ℝ) * ((c 4 - (a4 : ℝ) / S) * u ^ 4) +
        (S : ℝ) * ((c 5 - (a5 : ℝ) / S) * u ^ 5) + (S : ℝ) * ((c 6 - (a6 : ℝ) / S) * u ^ 6)) ((S : ℝ) * ((c 7 - (a7 : ℝ) / S) * u ^ 7))
      have t3 := abs_add_le ((S : ℝ) * ((c 1 - (a1 : ℝ) / S) * u ^ 1) + (S : ℝ) * ((c 2 - (a2 : ℝ) / S) * u ^ 2) +
        (S : ℝ) * ((c 3 - (a3 : ℝ) / S) * u ^ 3) + (S : ℝ) * ((c 4 - (a4 : ℝ) / S) * u ^ 4) +
        (S : ℝ) * ((c 5 - (a5 : ℝ) / S) * u ^ 5)) ((S : ℝ) * ((c 6 - (a6 : ℝ) / S) * u ^ 6))
      have t4 := abs_add_le ((S : ℝ) * ((c 1 - (a1 : ℝ) / S) * u ^ 1) + (S : ℝ) * ((c 2 - (a2 : ℝ) / S) * u ^ 2) +
        (S : ℝ) * ((c 3 - (a3 : ℝ) / S) * u ^ 3) + (S : ℝ) * ((c 4 - (a4 : ℝ) / S) * u ^ 4)) ((S : ℝ) * ((c 5 - (a5 : ℝ) / S) * u ^ 5))
      have t5 := abs_add_le ((S : ℝ) * ((c 1 - (a1 : ℝ) / S) * u ^ 1) + (S : ℝ) * ((c 2 - (a2 : ℝ) / S) * u ^ 2) +
        (S : ℝ) * ((c 3 - (a3 : ℝ) / S) * u ^ 3)) ((S : ℝ) * ((c 4 - (a4 : ℝ) / S) * u ^ 4))
      have t6 := abs_add_le ((S : ℝ) * ((c 1 - (a1 : ℝ) / S) * u ^ 1) + (S : ℝ) * ((c 2 - (a2 : ℝ) / S) * u ^ 2)) ((S : ℝ) * ((c 3 - (a3 : ℝ) / S) * u ^ 3))
      have t7 := abs_add_le ((S : ℝ) * ((c 1 - (a1 : ℝ) / S) * u ^ 1)) ((S : ℝ) * ((c 2 - (a2 : ℝ) / S) * u ^ 2))
      linarith only [t1, t2, t3, t4, t5, t6, t7, h1, h2, h3, h4, h5, h6, h7, h8]
    have hdQBnd : |dQ| ≤ 4 := by
      dsimp [dQ]
      have t1 := abs_add_le (((comb e0 o0 : ℝ) / 256 - (q0 : ℝ)) * v ^ 0 + ((comb e1 o1 : ℝ) / 256 - (q1 : ℝ)) * v ^ 1 +
        ((comb e2 o2 : ℝ) / 256 - (q2 : ℝ)) * v ^ 2) (((comb e3 o3 : ℝ) / 256 - (q3 : ℝ)) * v ^ 3)
      have t2 := abs_add_le (((comb e0 o0 : ℝ) / 256 - (q0 : ℝ)) * v ^ 0 + ((comb e1 o1 : ℝ) / 256 - (q1 : ℝ)) * v ^ 1) (((comb e2 o2 : ℝ) / 256 - (q2 : ℝ)) * v ^ 2)
      have t3 := abs_add_le (((comb e0 o0 : ℝ) / 256 - (q0 : ℝ)) * v ^ 0) (((comb e1 o1 : ℝ) / 256 - (q1 : ℝ)) * v ^ 1)
      linarith only [t1, t2, t3, hr0, hr1, hr2, hr3]
    have hS : (S : ℝ) * (c 0 + ((q0 : ℝ) + dQ + dT) / S + dW) = (S : ℝ) * c 0 + (q0 : ℝ) + dQ + dT + (S : ℝ) * dW := by
      field_simp [Sr_pos.ne']; ring
    have hwa := abs_le.mp hdWBnd; have hqa := abs_le.mp hdQBnd; have hta := abs_le.mp hdTBnd
    dsimp [InIv]; rw [hS]
    simp only [int_sub_eq, Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat]
    exact ⟨by linarith only [h0l, hwa.1, hqa.1, hta.1], by linarith only [h0h, hwa.2, hqa.2, hta.2]⟩
  refine ⟨fun j => match j with
    | 0 => c 0 + ((q0 : ℝ) + dQ + dT) / S + dW
    | 1 => (q1 : ℝ) / S | 2 => (q2 : ℝ) / S | 3 => (q3 : ℝ) / S | _ => 0,
    fun j hj => ?_, ?_⟩
  · simp only [List.length_cons, List.length_nil] at hj
    interval_cases j <;> simp only [List.getD_cons_zero, List.getD_cons_succ]
    · exact hc0Ok
    all_goals exact hInPt _
  · rw [harg, hfeq]
    simp only [List.length_cons, List.length_nil, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    have hSr : (S : ℝ) ≠ 0 := Sr_pos.ne'
    have hgoal : (S : ℝ) * (c 0 * u ^ 0 + c 1 * u ^ 1 + c 2 * u ^ 2 + c 3 * u ^ 3 + c 4 * u ^ 4 +
          c 5 * u ^ 5 + c 6 * u ^ 6 + c 7 * u ^ 7 + c 8 * u ^ 8) =
        (S : ℝ) * ((c 0 + ((q0 : ℝ) + dQ + dT) / S + dW) * v ^ 0 + (q1 : ℝ) / S * v ^ 1 +
          (q2 : ℝ) / S * v ^ 2 + (q3 : ℝ) / S * v ^ 3) := by
      dsimp only [dW]; field_simp [hSr]; linarith only [hPtEq]
    exact mul_left_cancel₀ hSr hgoal

private lemma l2lDeg3Both9_of_len15 {L : LocalPoly} (h15 : L.length = 15) :
    l2lDeg3Both9 L = match l2lShiftHalfBothNatOpt L with | some r => r | none => (l2lShiftHalf L (-1), l2lShiftHalf L 1) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := list_eq_15 h15; rfl

private lemma l2lDeg3Both9_nat_eq {a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 a8 b8 : Int}
    (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) (h3 : a3 ≤ b3) (h4 : a4 ≤ b4)
    (h5 : a5 ≤ b5) (h6 : a6 ≤ b6) (h7 : a7 ≤ b7) (h8 : a8 ≤ b8) :
    let wTail := Int.add (Int.sub b1 a1) (Int.add (Int.sub b2 a2) (Int.add (Int.sub b3 a3)
      (Int.add (Int.sub b4 a4) (Int.add (Int.sub b5 a5) (Int.add (Int.sub b6 a6)
      (Int.add (Int.sub b7 a7) (Int.sub b8 a8)))))))
    let s1 := Int.mul 128 a1; let s2 := Int.mul 64 a2; let s3 := Int.mul 32 a3
    let s4 := Int.mul 16 a4; let s5 := Int.mul 8 a5; let s6 := Int.mul 4 a6
    let s7 := Int.mul 2 a7; let s8 := a8
    let e0 := Int.add s2 (Int.add s4 (Int.add s6 s8)); let o0 := Int.add s1 (Int.add s3 (Int.add s5 s7))
    let e1 := Int.add s1 (Int.add (Int.mul 3 s3) (Int.add (Int.mul 5 s5) (Int.mul 7 s7)))
    let o1 := Int.add (Int.mul 2 s2) (Int.add (Int.mul 4 s4) (Int.add (Int.mul 6 s6) (Int.mul 8 s8)))
    let e2 := Int.add s2 (Int.add (Int.mul 6 s4) (Int.add (Int.mul 15 s6) (Int.mul 28 s8)))
    let o2 := Int.add (Int.mul 3 s3) (Int.add (Int.mul 10 s5) (Int.mul 21 s7))
    let e3 := Int.add s3 (Int.add (Int.mul 10 s5) (Int.mul 35 s7))
    let o3 := Int.add (Int.mul 4 s4) (Int.add (Int.mul 20 s6) (Int.mul 56 s8))
    let e4 := Int.add s4 (Int.add (Int.mul 15 s6) (Int.mul 70 s8))
    let o4 := Int.add (Int.mul 5 s5) (Int.mul 35 s7)
    let e5 := Int.add s5 (Int.mul 21 s7); let o5 := Int.add (Int.mul 6 s6) (Int.mul 56 s8)
    let e6 := Int.add s6 (Int.mul 28 s8); let o6 := Int.mul 7 s7; let o7 := Int.mul 8 s8
    let tL := Nat.div (Nat.add (Nat.add (Int.sub e4 o4).natAbs (Nat.add (Int.sub e5 o5).natAbs
      (Nat.add (Int.sub e6 o6).natAbs (Nat.add (Int.sub s7 o7).natAbs s8.natAbs)))) 255) 256
    let tR := Nat.div (Nat.add (Nat.add (Int.add e4 o4).natAbs (Nat.add (Int.add e5 o5).natAbs
      (Nat.add (Int.add e6 o6).natAbs (Nat.add (Int.add s7 o7).natAbs s8.natAbs)))) 255) 256
    let errL := Int.add (Int.add wTail 4) (Int.ofNat tL)
    let errR := Int.add (Int.add wTail 4) (Int.ofNat tR)
    let q0L := intDiv256 (Int.sub e0 o0); let q0R := intDiv256 (Int.add e0 o0)
    let q1L := intDiv256 (Int.sub e1 o1); let q1R := intDiv256 (Int.add e1 o1)
    let q2L := intDiv256 (Int.sub e2 o2); let q2R := intDiv256 (Int.add e2 o2)
    let q3L := intDiv256 (Int.sub e3 o3); let q3R := intDiv256 (Int.add e3 o3)
    let d0L := (Int.sub (Int.add a0 q0L) errL, Int.add (Int.add b0 q0L) errL)
    let d0R := (Int.sub (Int.add a0 q0R) errR, Int.add (Int.add b0 q0R) errR)
    l2lDeg3Both9 [(a0, b0), (a1, b1), (a2, b2), (a3, b3), (a4, b4), (a5, b5), (a6, b6), (a7, b7), (a8, b8)] =
      ([d0L, (q1L, q1L), (q2L, q2L), (q3L, q3L)],
       [d0R, (q1R, q1R), (q2R, q2R), (q3R, q3R)]) := by
  dsimp only [l2lDeg3Both9]
  simp only [div256Diff_eq, natAbsDiff_eq]
  have hp1 := intPosNeg_eq a1; have hp2 := intPosNeg_eq a2; have hp3 := intPosNeg_eq a3; have hp4 := intPosNeg_eq a4
  have hp5 := intPosNeg_eq a5; have hp6 := intPosNeg_eq a6; have hp7 := intPosNeg_eq a7; have hp8 := intPosNeg_eq a8
  have hm : ∀ (c x : ℕ), ((Nat.mul c x : ℕ) : ℤ) = (c : ℤ) * (x : ℤ) := fun c x => by simp
  have ha : ∀ (x y : ℕ), ((Nat.add x y : ℕ) : ℤ) = (x : ℤ) + (y : ℤ) := fun x y => by simp
  have hwN : ∀ t : ℕ, Int.ofNat (Nat.add (Nat.add (Nat.add (ivWidthNatS2 (a1, b1)) (Nat.add (ivWidthNatS2 (a2, b2))
      (Nat.add (ivWidthNatS2 (a3, b3)) (Nat.add (ivWidthNatS2 (a4, b4))
      (Nat.add (ivWidthNatS2 (a5, b5)) (Nat.add (ivWidthNatS2 (a6, b6))
      (Nat.add (ivWidthNatS2 (a7, b7)) (ivWidthNatS2 (a8, b8))))))))) 4) t) =
      Int.add (Int.add (Int.add (Int.sub b1 a1) (Int.add (Int.sub b2 a2) (Int.add (Int.sub b3 a3)
        (Int.add (Int.sub b4 a4) (Int.add (Int.sub b5 a5) (Int.add (Int.sub b6 a6)
        (Int.add (Int.sub b7 a7) (Int.sub b8 a8)))))))) 4) (Int.ofNat t) := fun t => by
    simp only [Int.ofNat_eq_natCast, Nat.add_eq, Nat.cast_add, Nat.cast_ofNat,
      ivWidthNatS2_eq h1, ivWidthNatS2_eq h2, ivWidthNatS2_eq h3, ivWidthNatS2_eq h4,
      ivWidthNatS2_eq h5, ivWidthNatS2_eq h6, ivWidthNatS2_eq h7, ivWidthNatS2_eq h8,
      int_add_eq, int_sub_eq]
  have h4L : ((Nat.add (Nat.add (Nat.mul 16 (intPosPart a4)) (Nat.add (Nat.mul 15 (Nat.mul 4 (intPosPart a6))) (Nat.mul 70 (intPosPart a8))))
      (Nat.add (Nat.mul 5 (Nat.mul 8 (intNegPart a5))) (Nat.mul 35 (Nat.mul 2 (intNegPart a7)))) : ℕ) : ℤ) -
      ((Nat.add (Nat.add (Nat.mul 16 (intNegPart a4)) (Nat.add (Nat.mul 15 (Nat.mul 4 (intNegPart a6))) (Nat.mul 70 (intNegPart a8))))
      (Nat.add (Nat.mul 5 (Nat.mul 8 (intPosPart a5))) (Nat.mul 35 (Nat.mul 2 (intPosPart a7)))) : ℕ) : ℤ) =
      Int.sub (Int.add (Int.mul 16 a4) (Int.add (Int.mul 15 (Int.mul 4 a6)) (Int.mul 70 a8)))
        (Int.add (Int.mul 5 (Int.mul 8 a5)) (Int.mul 35 (Int.mul 2 a7))) := by
    simp only [ha, hm, Nat.cast_ofNat, int_sub_eq, int_add_eq, int_mul_eq]; linarith only [hp4, hp5, hp6, hp7, hp8]
  have h4R : ((Nat.add (Nat.add (Nat.mul 16 (intPosPart a4)) (Nat.add (Nat.mul 15 (Nat.mul 4 (intPosPart a6))) (Nat.mul 70 (intPosPart a8))))
      (Nat.add (Nat.mul 5 (Nat.mul 8 (intPosPart a5))) (Nat.mul 35 (Nat.mul 2 (intPosPart a7)))) : ℕ) : ℤ) -
      ((Nat.add (Nat.add (Nat.mul 16 (intNegPart a4)) (Nat.add (Nat.mul 15 (Nat.mul 4 (intNegPart a6))) (Nat.mul 70 (intNegPart a8))))
      (Nat.add (Nat.mul 5 (Nat.mul 8 (intNegPart a5))) (Nat.mul 35 (Nat.mul 2 (intNegPart a7)))) : ℕ) : ℤ) =
      Int.add (Int.add (Int.mul 16 a4) (Int.add (Int.mul 15 (Int.mul 4 a6)) (Int.mul 70 a8)))
        (Int.add (Int.mul 5 (Int.mul 8 a5)) (Int.mul 35 (Int.mul 2 a7))) := by
    simp only [ha, hm, Nat.cast_ofNat, int_add_eq, int_mul_eq]; linarith only [hp4, hp5, hp6, hp7, hp8]
  have h5L : ((Nat.add (Nat.add (Nat.mul 8 (intPosPart a5)) (Nat.mul 21 (Nat.mul 2 (intPosPart a7))))
      (Nat.add (Nat.mul 6 (Nat.mul 4 (intNegPart a6))) (Nat.mul 56 (intNegPart a8))) : ℕ) : ℤ) -
      ((Nat.add (Nat.add (Nat.mul 8 (intNegPart a5)) (Nat.mul 21 (Nat.mul 2 (intNegPart a7))))
      (Nat.add (Nat.mul 6 (Nat.mul 4 (intPosPart a6))) (Nat.mul 56 (intPosPart a8))) : ℕ) : ℤ) =
      Int.sub (Int.add (Int.mul 8 a5) (Int.mul 21 (Int.mul 2 a7)))
        (Int.add (Int.mul 6 (Int.mul 4 a6)) (Int.mul 56 a8)) := by
    simp only [ha, hm, Nat.cast_ofNat, int_sub_eq, int_add_eq, int_mul_eq]; linarith only [hp5, hp6, hp7, hp8]
  have h5R : ((Nat.add (Nat.add (Nat.mul 8 (intPosPart a5)) (Nat.mul 21 (Nat.mul 2 (intPosPart a7))))
      (Nat.add (Nat.mul 6 (Nat.mul 4 (intPosPart a6))) (Nat.mul 56 (intPosPart a8))) : ℕ) : ℤ) -
      ((Nat.add (Nat.add (Nat.mul 8 (intNegPart a5)) (Nat.mul 21 (Nat.mul 2 (intNegPart a7))))
      (Nat.add (Nat.mul 6 (Nat.mul 4 (intNegPart a6))) (Nat.mul 56 (intNegPart a8))) : ℕ) : ℤ) =
      Int.add (Int.add (Int.mul 8 a5) (Int.mul 21 (Int.mul 2 a7)))
        (Int.add (Int.mul 6 (Int.mul 4 a6)) (Int.mul 56 a8)) := by
    simp only [ha, hm, Nat.cast_ofNat, int_add_eq, int_mul_eq]; linarith only [hp5, hp6, hp7, hp8]
  have h6L : ((Nat.add (Nat.add (Nat.mul 4 (intPosPart a6)) (Nat.mul 28 (intPosPart a8)))
      (Nat.mul 7 (Nat.mul 2 (intNegPart a7))) : ℕ) : ℤ) -
      ((Nat.add (Nat.add (Nat.mul 4 (intNegPart a6)) (Nat.mul 28 (intNegPart a8)))
      (Nat.mul 7 (Nat.mul 2 (intPosPart a7))) : ℕ) : ℤ) =
      Int.sub (Int.add (Int.mul 4 a6) (Int.mul 28 a8)) (Int.mul 7 (Int.mul 2 a7)) := by
    simp only [ha, hm, Nat.cast_ofNat, int_sub_eq, int_add_eq, int_mul_eq]; linarith only [hp6, hp7, hp8]
  have h6R : ((Nat.add (Nat.add (Nat.mul 4 (intPosPart a6)) (Nat.mul 28 (intPosPart a8)))
      (Nat.mul 7 (Nat.mul 2 (intPosPart a7))) : ℕ) : ℤ) -
      ((Nat.add (Nat.add (Nat.mul 4 (intNegPart a6)) (Nat.mul 28 (intNegPart a8)))
      (Nat.mul 7 (Nat.mul 2 (intNegPart a7))) : ℕ) : ℤ) =
      Int.add (Int.add (Int.mul 4 a6) (Int.mul 28 a8)) (Int.mul 7 (Int.mul 2 a7)) := by
    simp only [ha, hm, Nat.cast_ofNat, int_add_eq, int_mul_eq]; linarith only [hp6, hp7, hp8]
  have h7L : ((Nat.add (Nat.mul 2 (intPosPart a7)) (Nat.mul 8 (intNegPart a8)) : ℕ) : ℤ) -
      ((Nat.add (Nat.mul 2 (intNegPart a7)) (Nat.mul 8 (intPosPart a8)) : ℕ) : ℤ) =
      Int.sub (Int.mul 2 a7) (Int.mul 8 a8) := by
    simp only [ha, hm, Nat.cast_ofNat, int_sub_eq, int_mul_eq]; linarith only [hp7, hp8]
  have h7R : ((Nat.add (Nat.mul 2 (intPosPart a7)) (Nat.mul 8 (intPosPart a8)) : ℕ) : ℤ) -
      ((Nat.add (Nat.mul 2 (intNegPart a7)) (Nat.mul 8 (intNegPart a8)) : ℕ) : ℤ) =
      Int.add (Int.mul 2 a7) (Int.mul 8 a8) := by
    simp only [ha, hm, Nat.cast_ofNat, int_add_eq, int_mul_eq]; linarith only [hp7, hp8]
  have hq0L : ((Nat.add (Nat.add (Nat.mul 64 (intPosPart a2)) (Nat.add (Nat.mul 16 (intPosPart a4)) (Nat.add (Nat.mul 4 (intPosPart a6)) (intPosPart a8))))
      (Nat.add (Nat.mul 128 (intNegPart a1)) (Nat.add (Nat.mul 32 (intNegPart a3)) (Nat.add (Nat.mul 8 (intNegPart a5)) (Nat.mul 2 (intNegPart a7))))) : ℕ) : ℤ) -
      ((Nat.add (Nat.add (Nat.mul 64 (intNegPart a2)) (Nat.add (Nat.mul 16 (intNegPart a4)) (Nat.add (Nat.mul 4 (intNegPart a6)) (intNegPart a8))))
      (Nat.add (Nat.mul 128 (intPosPart a1)) (Nat.add (Nat.mul 32 (intPosPart a3)) (Nat.add (Nat.mul 8 (intPosPart a5)) (Nat.mul 2 (intPosPart a7))))) : ℕ) : ℤ) =
      Int.sub (Int.add (Int.mul 64 a2) (Int.add (Int.mul 16 a4) (Int.add (Int.mul 4 a6) a8)))
        (Int.add (Int.mul 128 a1) (Int.add (Int.mul 32 a3) (Int.add (Int.mul 8 a5) (Int.mul 2 a7)))) := by
    simp only [ha, hm, Nat.cast_ofNat, int_sub_eq, int_add_eq, int_mul_eq]; linarith only [hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8]
  have hq0R : ((Nat.add (Nat.add (Nat.mul 64 (intPosPart a2)) (Nat.add (Nat.mul 16 (intPosPart a4)) (Nat.add (Nat.mul 4 (intPosPart a6)) (intPosPart a8))))
      (Nat.add (Nat.mul 128 (intPosPart a1)) (Nat.add (Nat.mul 32 (intPosPart a3)) (Nat.add (Nat.mul 8 (intPosPart a5)) (Nat.mul 2 (intPosPart a7))))) : ℕ) : ℤ) -
      ((Nat.add (Nat.add (Nat.mul 64 (intNegPart a2)) (Nat.add (Nat.mul 16 (intNegPart a4)) (Nat.add (Nat.mul 4 (intNegPart a6)) (intNegPart a8))))
      (Nat.add (Nat.mul 128 (intNegPart a1)) (Nat.add (Nat.mul 32 (intNegPart a3)) (Nat.add (Nat.mul 8 (intNegPart a5)) (Nat.mul 2 (intNegPart a7))))) : ℕ) : ℤ) =
      Int.add (Int.add (Int.mul 64 a2) (Int.add (Int.mul 16 a4) (Int.add (Int.mul 4 a6) a8)))
        (Int.add (Int.mul 128 a1) (Int.add (Int.mul 32 a3) (Int.add (Int.mul 8 a5) (Int.mul 2 a7)))) := by
    simp only [ha, hm, Nat.cast_ofNat, int_add_eq, int_mul_eq]; linarith only [hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8]
  have hq1L : ((Nat.add (Nat.add (Nat.mul 128 (intPosPart a1)) (Nat.add (Nat.mul 3 (Nat.mul 32 (intPosPart a3))) (Nat.add (Nat.mul 5 (Nat.mul 8 (intPosPart a5))) (Nat.mul 7 (Nat.mul 2 (intPosPart a7))))))
      (Nat.add (Nat.mul 2 (Nat.mul 64 (intNegPart a2))) (Nat.add (Nat.mul 4 (Nat.mul 16 (intNegPart a4))) (Nat.add (Nat.mul 6 (Nat.mul 4 (intNegPart a6))) (Nat.mul 8 (intNegPart a8))))) : ℕ) : ℤ) -
      ((Nat.add (Nat.add (Nat.mul 128 (intNegPart a1)) (Nat.add (Nat.mul 3 (Nat.mul 32 (intNegPart a3))) (Nat.add (Nat.mul 5 (Nat.mul 8 (intNegPart a5))) (Nat.mul 7 (Nat.mul 2 (intNegPart a7))))))
      (Nat.add (Nat.mul 2 (Nat.mul 64 (intPosPart a2))) (Nat.add (Nat.mul 4 (Nat.mul 16 (intPosPart a4))) (Nat.add (Nat.mul 6 (Nat.mul 4 (intPosPart a6))) (Nat.mul 8 (intPosPart a8))))) : ℕ) : ℤ) =
      Int.sub (Int.add (Int.mul 128 a1) (Int.add (Int.mul 3 (Int.mul 32 a3)) (Int.add (Int.mul 5 (Int.mul 8 a5)) (Int.mul 7 (Int.mul 2 a7)))))
        (Int.add (Int.mul 2 (Int.mul 64 a2)) (Int.add (Int.mul 4 (Int.mul 16 a4)) (Int.add (Int.mul 6 (Int.mul 4 a6)) (Int.mul 8 a8)))) := by
    simp only [ha, hm, Nat.cast_ofNat, int_sub_eq, int_add_eq, int_mul_eq]; linarith only [hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8]
  have hq1R : ((Nat.add (Nat.add (Nat.mul 128 (intPosPart a1)) (Nat.add (Nat.mul 3 (Nat.mul 32 (intPosPart a3))) (Nat.add (Nat.mul 5 (Nat.mul 8 (intPosPart a5))) (Nat.mul 7 (Nat.mul 2 (intPosPart a7))))))
      (Nat.add (Nat.mul 2 (Nat.mul 64 (intPosPart a2))) (Nat.add (Nat.mul 4 (Nat.mul 16 (intPosPart a4))) (Nat.add (Nat.mul 6 (Nat.mul 4 (intPosPart a6))) (Nat.mul 8 (intPosPart a8))))) : ℕ) : ℤ) -
      ((Nat.add (Nat.add (Nat.mul 128 (intNegPart a1)) (Nat.add (Nat.mul 3 (Nat.mul 32 (intNegPart a3))) (Nat.add (Nat.mul 5 (Nat.mul 8 (intNegPart a5))) (Nat.mul 7 (Nat.mul 2 (intNegPart a7))))))
      (Nat.add (Nat.mul 2 (Nat.mul 64 (intNegPart a2))) (Nat.add (Nat.mul 4 (Nat.mul 16 (intNegPart a4))) (Nat.add (Nat.mul 6 (Nat.mul 4 (intNegPart a6))) (Nat.mul 8 (intNegPart a8))))) : ℕ) : ℤ) =
      Int.add (Int.add (Int.mul 128 a1) (Int.add (Int.mul 3 (Int.mul 32 a3)) (Int.add (Int.mul 5 (Int.mul 8 a5)) (Int.mul 7 (Int.mul 2 a7)))))
        (Int.add (Int.mul 2 (Int.mul 64 a2)) (Int.add (Int.mul 4 (Int.mul 16 a4)) (Int.add (Int.mul 6 (Int.mul 4 a6)) (Int.mul 8 a8)))) := by
    simp only [ha, hm, Nat.cast_ofNat, int_add_eq, int_mul_eq]; linarith only [hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8]
  have hq2L : ((Nat.add (Nat.add (Nat.mul 64 (intPosPart a2)) (Nat.add (Nat.mul 6 (Nat.mul 16 (intPosPart a4))) (Nat.add (Nat.mul 15 (Nat.mul 4 (intPosPart a6))) (Nat.mul 28 (intPosPart a8)))))
      (Nat.add (Nat.mul 3 (Nat.mul 32 (intNegPart a3))) (Nat.add (Nat.mul 10 (Nat.mul 8 (intNegPart a5))) (Nat.mul 21 (Nat.mul 2 (intNegPart a7))))) : ℕ) : ℤ) -
      ((Nat.add (Nat.add (Nat.mul 64 (intNegPart a2)) (Nat.add (Nat.mul 6 (Nat.mul 16 (intNegPart a4))) (Nat.add (Nat.mul 15 (Nat.mul 4 (intNegPart a6))) (Nat.mul 28 (intNegPart a8)))))
      (Nat.add (Nat.mul 3 (Nat.mul 32 (intPosPart a3))) (Nat.add (Nat.mul 10 (Nat.mul 8 (intPosPart a5))) (Nat.mul 21 (Nat.mul 2 (intPosPart a7))))) : ℕ) : ℤ) =
      Int.sub (Int.add (Int.mul 64 a2) (Int.add (Int.mul 6 (Int.mul 16 a4)) (Int.add (Int.mul 15 (Int.mul 4 a6)) (Int.mul 28 a8))))
        (Int.add (Int.mul 3 (Int.mul 32 a3)) (Int.add (Int.mul 10 (Int.mul 8 a5)) (Int.mul 21 (Int.mul 2 a7)))) := by
    simp only [ha, hm, Nat.cast_ofNat, int_sub_eq, int_add_eq, int_mul_eq]; linarith only [hp2, hp3, hp4, hp5, hp6, hp7, hp8]
  have hq2R : ((Nat.add (Nat.add (Nat.mul 64 (intPosPart a2)) (Nat.add (Nat.mul 6 (Nat.mul 16 (intPosPart a4))) (Nat.add (Nat.mul 15 (Nat.mul 4 (intPosPart a6))) (Nat.mul 28 (intPosPart a8)))))
      (Nat.add (Nat.mul 3 (Nat.mul 32 (intPosPart a3))) (Nat.add (Nat.mul 10 (Nat.mul 8 (intPosPart a5))) (Nat.mul 21 (Nat.mul 2 (intPosPart a7))))) : ℕ) : ℤ) -
      ((Nat.add (Nat.add (Nat.mul 64 (intNegPart a2)) (Nat.add (Nat.mul 6 (Nat.mul 16 (intNegPart a4))) (Nat.add (Nat.mul 15 (Nat.mul 4 (intNegPart a6))) (Nat.mul 28 (intNegPart a8)))))
      (Nat.add (Nat.mul 3 (Nat.mul 32 (intNegPart a3))) (Nat.add (Nat.mul 10 (Nat.mul 8 (intNegPart a5))) (Nat.mul 21 (Nat.mul 2 (intNegPart a7))))) : ℕ) : ℤ) =
      Int.add (Int.add (Int.mul 64 a2) (Int.add (Int.mul 6 (Int.mul 16 a4)) (Int.add (Int.mul 15 (Int.mul 4 a6)) (Int.mul 28 a8))))
        (Int.add (Int.mul 3 (Int.mul 32 a3)) (Int.add (Int.mul 10 (Int.mul 8 a5)) (Int.mul 21 (Int.mul 2 a7)))) := by
    simp only [ha, hm, Nat.cast_ofNat, int_add_eq, int_mul_eq]; linarith only [hp2, hp3, hp4, hp5, hp6, hp7, hp8]
  have hq3L : ((Nat.add (Nat.add (Nat.mul 32 (intPosPart a3)) (Nat.add (Nat.mul 10 (Nat.mul 8 (intPosPart a5))) (Nat.mul 35 (Nat.mul 2 (intPosPart a7)))))
      (Nat.add (Nat.mul 4 (Nat.mul 16 (intNegPart a4))) (Nat.add (Nat.mul 20 (Nat.mul 4 (intNegPart a6))) (Nat.mul 56 (intNegPart a8)))) : ℕ) : ℤ) -
      ((Nat.add (Nat.add (Nat.mul 32 (intNegPart a3)) (Nat.add (Nat.mul 10 (Nat.mul 8 (intNegPart a5))) (Nat.mul 35 (Nat.mul 2 (intNegPart a7)))))
      (Nat.add (Nat.mul 4 (Nat.mul 16 (intPosPart a4))) (Nat.add (Nat.mul 20 (Nat.mul 4 (intPosPart a6))) (Nat.mul 56 (intPosPart a8)))) : ℕ) : ℤ) =
      Int.sub (Int.add (Int.mul 32 a3) (Int.add (Int.mul 10 (Int.mul 8 a5)) (Int.mul 35 (Int.mul 2 a7))))
        (Int.add (Int.mul 4 (Int.mul 16 a4)) (Int.add (Int.mul 20 (Int.mul 4 a6)) (Int.mul 56 a8))) := by
    simp only [ha, hm, Nat.cast_ofNat, int_sub_eq, int_add_eq, int_mul_eq]; linarith only [hp3, hp4, hp5, hp6, hp7, hp8]
  have hq3R : ((Nat.add (Nat.add (Nat.mul 32 (intPosPart a3)) (Nat.add (Nat.mul 10 (Nat.mul 8 (intPosPart a5))) (Nat.mul 35 (Nat.mul 2 (intPosPart a7)))))
      (Nat.add (Nat.mul 4 (Nat.mul 16 (intPosPart a4))) (Nat.add (Nat.mul 20 (Nat.mul 4 (intPosPart a6))) (Nat.mul 56 (intPosPart a8)))) : ℕ) : ℤ) -
      ((Nat.add (Nat.add (Nat.mul 32 (intNegPart a3)) (Nat.add (Nat.mul 10 (Nat.mul 8 (intNegPart a5))) (Nat.mul 35 (Nat.mul 2 (intNegPart a7)))))
      (Nat.add (Nat.mul 4 (Nat.mul 16 (intNegPart a4))) (Nat.add (Nat.mul 20 (Nat.mul 4 (intNegPart a6))) (Nat.mul 56 (intNegPart a8)))) : ℕ) : ℤ) =
      Int.add (Int.add (Int.mul 32 a3) (Int.add (Int.mul 10 (Int.mul 8 a5)) (Int.mul 35 (Int.mul 2 a7))))
        (Int.add (Int.mul 4 (Int.mul 16 a4)) (Int.add (Int.mul 20 (Int.mul 4 a6)) (Int.mul 56 a8))) := by
    simp only [ha, hm, Nat.cast_ofNat, int_add_eq, int_mul_eq]; linarith only [hp3, hp4, hp5, hp6, hp7, hp8]
  rw [h4L, h4R, h5L, h5R, h6L, h6R, h7L, h7R, hwN, hwN, hq0L, hq0R, hq1L, hq1R, hq2L, hq2R, hq3L, hq3R]

theorem l2lDeg3Both9_sound {f : ℝ → ℝ} {m h : ℝ} {L : LocalPoly}
    (hlen : L.length = 9 ∨ L.length = 15) (hL : LocalPolyEnclVar f m h L) :
    LocalPolyEnclVar f (m + (-1 : ℝ) * (h / 2)) (h / 2) (l2lDeg3Both9 L).1 ∧
    LocalPolyEnclVar f (m + (1 : ℝ) * (h / 2)) (h / 2) (l2lDeg3Both9 L).2 := by
  rcases hlen with h9 | h15
  · obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, rfl⟩ := list_eq_9_s2 h9
    rcases x0 with ⟨a0, b0⟩; rcases x1 with ⟨a1, b1⟩; rcases x2 with ⟨a2, b2⟩
    rcases x3 with ⟨a3, b3⟩; rcases x4 with ⟨a4, b4⟩; rcases x5 with ⟨a5, b5⟩
    rcases x6 with ⟨a6, b6⟩; rcases x7 with ⟨a7, b7⟩; rcases x8 with ⟨a8, b8⟩
    obtain ⟨c0, hc0, _⟩ := hL 0 (by norm_num)
    have hle : ∀ {u v : Int} {r : ℝ}, InIv r (u, v) → u ≤ v := fun {u v _} h => by
      have : (u : ℝ) ≤ (v : ℝ) := h.1.trans h.2; exact_mod_cast this
    have heq := l2lDeg3Both9_nat_eq (a0 := a0) (b0 := b0)
      (hle (by simpa using hc0 1 (by simp))) (hle (by simpa using hc0 2 (by simp)))
      (hle (by simpa using hc0 3 (by simp))) (hle (by simpa using hc0 4 (by simp)))
      (hle (by simpa using hc0 5 (by simp))) (hle (by simpa using hc0 6 (by simp)))
      (hle (by simpa using hc0 7 (by simp))) (hle (by simpa using hc0 8 (by simp)))
    rw [heq]
    exact ⟨l2lDeg3Both9_side hL false, l2lDeg3Both9_side hL true⟩
  · rw [l2lDeg3Both9_of_len15 h15]
    obtain ⟨_, _, h3, h4⟩ := l2lShiftHalfFallback_sound h15 hL
    exact ⟨h3, h4⟩

private lemma l2lDeg4Both9_side {f : ℝ → ℝ} {m h : ℝ} {a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 a8 b8 : Int}
    (hL : LocalPolyEnclVar f m h [(a0, b0), (a1, b1), (a2, b2), (a3, b3), (a4, b4), (a5, b5), (a6, b6), (a7, b7), (a8, b8)])
    (isRight : Bool) :
    let wTail := Int.add (Int.sub b1 a1) (Int.add (Int.sub b2 a2) (Int.add (Int.sub b3 a3)
      (Int.add (Int.sub b4 a4) (Int.add (Int.sub b5 a5) (Int.add (Int.sub b6 a6)
      (Int.add (Int.sub b7 a7) (Int.sub b8 a8)))))))
    let s1 := Int.mul 128 a1; let s2 := Int.mul 64 a2; let s3 := Int.mul 32 a3
    let s4 := Int.mul 16 a4; let s5 := Int.mul 8 a5; let s6 := Int.mul 4 a6
    let s7 := Int.mul 2 a7; let s8 := a8
    let e0 := Int.add s2 (Int.add s4 (Int.add s6 s8)); let o0 := Int.add s1 (Int.add s3 (Int.add s5 s7))
    let e1 := Int.add s1 (Int.add (Int.mul 3 s3) (Int.add (Int.mul 5 s5) (Int.mul 7 s7)))
    let o1 := Int.add (Int.mul 2 s2) (Int.add (Int.mul 4 s4) (Int.add (Int.mul 6 s6) (Int.mul 8 s8)))
    let e2 := Int.add s2 (Int.add (Int.mul 6 s4) (Int.add (Int.mul 15 s6) (Int.mul 28 s8)))
    let o2 := Int.add (Int.mul 3 s3) (Int.add (Int.mul 10 s5) (Int.mul 21 s7))
    let e3 := Int.add s3 (Int.add (Int.mul 10 s5) (Int.mul 35 s7))
    let o3 := Int.add (Int.mul 4 s4) (Int.add (Int.mul 20 s6) (Int.mul 56 s8))
    let e4 := Int.add s4 (Int.add (Int.mul 15 s6) (Int.mul 70 s8))
    let o4 := Int.add (Int.mul 5 s5) (Int.mul 35 s7)
    let e5 := Int.add s5 (Int.mul 21 s7); let o5 := Int.add (Int.mul 6 s6) (Int.mul 56 s8)
    let e6 := Int.add s6 (Int.mul 28 s8); let o6 := Int.mul 7 s7; let o7 := Int.mul 8 s8
    let comb : Int → Int → Int := fun e o => if isRight then Int.add e o else Int.sub e o
    let t := Nat.div (Nat.add (Nat.add (comb e5 o5).natAbs
      (Nat.add (comb e6 o6).natAbs (Nat.add (comb s7 o7).natAbs s8.natAbs))) 255) 256
    let err := Int.add (Int.add wTail 5) (Int.ofNat t)
    let q0 := intDiv256 (comb e0 o0); let q1 := intDiv256 (comb e1 o1)
    let q2 := intDiv256 (comb e2 o2); let q3 := intDiv256 (comb e3 o3); let q4 := intDiv256 (comb e4 o4)
    let d0 := (Int.sub (Int.add a0 q0) err, Int.add (Int.add b0 q0) err)
    LocalPolyEnclVar f (m + (if isRight then 1 else -1) * (h / 2)) (h / 2)
      [d0, (q1, q1), (q2, q2), (q3, q3), (q4, q4)] := by
  dsimp only
  intro v hv
  set s : ℝ := if isRight then 1 else -1
  have hs2 : s ^ 2 = 1 := by cases isRight <;> simp [s]
  set u : ℝ := (s + v) / 2
  have hu : |u| ≤ 1 := by
    have hs1 : |s| = 1 := by cases isRight <;> simp [s]
    have h1 := abs_add_le s v
    dsimp [u]; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_le_one (by norm_num)]; linarith
  have harg : m + s * (h / 2) + h / 2 * v = m + h * u := by dsimp [u]; ring
  obtain ⟨c, hc, hfeq⟩ := hL u hu
  have hci : ∀ k < 9, InIv (c k) ([(a0, b0), (a1, b1), (a2, b2), (a3, b3), (a4, b4), (a5, b5), (a6, b6), (a7, b7), (a8, b8)].getD k ivZero) := hc
  have hwStep : ∀ (ck : ℝ) (ak bk : Int) (k : ℕ), InIv ck (ak, bk) →
      |(S : ℝ) * ((ck - (ak : ℝ) / S) * u ^ k)| ≤ (bk : ℝ) - (ak : ℝ) := fun ck ak bk k hck => by
    rcases hck with ⟨h1, h2⟩
    have hnn : 0 ≤ (S : ℝ) * ck - (ak : ℝ) := by linarith
    have hle : (S : ℝ) * ck - (ak : ℝ) ≤ (bk : ℝ) - (ak : ℝ) := by linarith
    have hrew : (S : ℝ) * ((ck - (ak : ℝ) / S) * u ^ k) = ((S : ℝ) * ck - (ak : ℝ)) * u ^ k := by
      field_simp [Sr_pos.ne']
    rw [hrew, abs_mul, abs_of_nonneg hnn, abs_pow]
    exact (mul_le_of_le_one_right hnn (pow_le_one₀ (abs_nonneg u) hu)).trans hle
  have h1 := hwStep (c 1) a1 b1 1 (by simpa using hci 1 (by omega))
  have h2 := hwStep (c 2) a2 b2 2 (by simpa using hci 2 (by omega))
  have h3 := hwStep (c 3) a3 b3 3 (by simpa using hci 3 (by omega))
  have h4 := hwStep (c 4) a4 b4 4 (by simpa using hci 4 (by omega))
  have h5 := hwStep (c 5) a5 b5 5 (by simpa using hci 5 (by omega))
  have h6 := hwStep (c 6) a6 b6 6 (by simpa using hci 6 (by omega))
  have h7 := hwStep (c 7) a7 b7 7 (by simpa using hci 7 (by omega))
  have h8 := hwStep (c 8) a8 b8 8 (by simpa using hci 8 (by omega))
  let comb : Int → Int → Int := fun e o => if isRight then Int.add e o else Int.sub e o
  have hcombR : ∀ e o : Int, (comb e o : ℝ) = (e : ℝ) + s * (o : ℝ) := fun e o => by
    cases isRight with
    | false => simp [comb, s, int_sub_eq]; ring
    | true => simp [comb, s]
  set s1 := Int.mul 128 a1; set s2 := Int.mul 64 a2; set s3 := Int.mul 32 a3
  set s4 := Int.mul 16 a4; set s5 := Int.mul 8 a5; set s6 := Int.mul 4 a6
  set s7 := Int.mul 2 a7; set s8 := a8
  set e0 := Int.add s2 (Int.add s4 (Int.add s6 s8)); set o0 := Int.add s1 (Int.add s3 (Int.add s5 s7))
  set e1 := Int.add s1 (Int.add (Int.mul 3 s3) (Int.add (Int.mul 5 s5) (Int.mul 7 s7)))
  set o1 := Int.add (Int.mul 2 s2) (Int.add (Int.mul 4 s4) (Int.add (Int.mul 6 s6) (Int.mul 8 s8)))
  set e2 := Int.add s2 (Int.add (Int.mul 6 s4) (Int.add (Int.mul 15 s6) (Int.mul 28 s8)))
  set o2 := Int.add (Int.mul 3 s3) (Int.add (Int.mul 10 s5) (Int.mul 21 s7))
  set e3 := Int.add s3 (Int.add (Int.mul 10 s5) (Int.mul 35 s7))
  set o3 := Int.add (Int.mul 4 s4) (Int.add (Int.mul 20 s6) (Int.mul 56 s8))
  set e4 := Int.add s4 (Int.add (Int.mul 15 s6) (Int.mul 70 s8))
  set o4 := Int.add (Int.mul 5 s5) (Int.mul 35 s7)
  set e5 := Int.add s5 (Int.mul 21 s7); set o5 := Int.add (Int.mul 6 s6) (Int.mul 56 s8)
  set e6 := Int.add s6 (Int.mul 28 s8); set o6 := Int.mul 7 s7; set o7 := Int.mul 8 s8
  set q0 := intDiv256 (comb e0 o0); set q1 := intDiv256 (comb e1 o1)
  set q2 := intDiv256 (comb e2 o2); set q3 := intDiv256 (comb e3 o3); set q4 := intDiv256 (comb e4 o4)
  have hqErr : ∀ (x : Int) (k : ℕ), |((x : ℝ) / 256 - (intDiv256 x : ℝ)) * v ^ k| ≤ 1 := fun x k => by
    have he := intDiv256_err x
    rw [abs_mul, abs_of_nonneg he.1, abs_pow]
    exact (mul_le_of_le_one_right he.1 (pow_le_one₀ (abs_nonneg v) hv)).trans he.2
  have hr0 := hqErr (comb e0 o0) 0; have hr1 := hqErr (comb e1 o1) 1
  have hr2 := hqErr (comb e2 o2) 2; have hr3 := hqErr (comb e3 o3) 3; have hr4 := hqErr (comb e4 o4) 4
  set dW : ℝ := (c 1 - (a1 : ℝ) / S) * u ^ 1 + (c 2 - (a2 : ℝ) / S) * u ^ 2 + (c 3 - (a3 : ℝ) / S) * u ^ 3 +
    (c 4 - (a4 : ℝ) / S) * u ^ 4 + (c 5 - (a5 : ℝ) / S) * u ^ 5 + (c 6 - (a6 : ℝ) / S) * u ^ 6 +
    (c 7 - (a7 : ℝ) / S) * u ^ 7 + (c 8 - (a8 : ℝ) / S) * u ^ 8
  set dQ : ℝ := ((comb e0 o0 : ℝ) / 256 - (q0 : ℝ)) * v ^ 0 + ((comb e1 o1 : ℝ) / 256 - (q1 : ℝ)) * v ^ 1 +
    ((comb e2 o2 : ℝ) / 256 - (q2 : ℝ)) * v ^ 2 + ((comb e3 o3 : ℝ) / 256 - (q3 : ℝ)) * v ^ 3 +
    ((comb e4 o4 : ℝ) / 256 - (q4 : ℝ)) * v ^ 4
  set dT : ℝ := ((comb e5 o5 : ℝ) * v ^ 5 + (comb e6 o6 : ℝ) * v ^ 6 +
    (comb s7 o7 : ℝ) * v ^ 7 + (s8 : ℝ) * v ^ 8) / 256
  have hId := poly9_shift_identity (a1 : ℝ) (a2 : ℝ) (a3 : ℝ) (a4 : ℝ) (a5 : ℝ) (a6 : ℝ) (a7 : ℝ) (a8 : ℝ) s v hs2
  have hPtEq : (a1 : ℝ) * u + (a2 : ℝ) * u ^ 2 + (a3 : ℝ) * u ^ 3 + (a4 : ℝ) * u ^ 4 +
      (a5 : ℝ) * u ^ 5 + (a6 : ℝ) * u ^ 6 + (a7 : ℝ) * u ^ 7 + (a8 : ℝ) * u ^ 8 =
      ((q0 : ℝ) + dQ + dT) + (q1 : ℝ) * v + (q2 : ℝ) * v ^ 2 + (q3 : ℝ) * v ^ 3 + (q4 : ℝ) * v ^ 4 := by
    have h1' : (comb e0 o0 : ℝ) + (comb e1 o1 : ℝ) * v + (comb e2 o2 : ℝ) * v ^ 2 + (comb e3 o3 : ℝ) * v ^ 3 +
        (comb e4 o4 : ℝ) * v ^ 4 + (comb e5 o5 : ℝ) * v ^ 5 + (comb e6 o6 : ℝ) * v ^ 6 +
        (comb s7 o7 : ℝ) * v ^ 7 + (s8 : ℝ) * v ^ 8 =
        256 * ((a1 : ℝ) * u + (a2 : ℝ) * u ^ 2 + (a3 : ℝ) * u ^ 3 + (a4 : ℝ) * u ^ 4 +
          (a5 : ℝ) * u ^ 5 + (a6 : ℝ) * u ^ 6 + (a7 : ℝ) * u ^ 7 + (a8 : ℝ) * u ^ 8) := by
      rw [hcombR, hcombR, hcombR, hcombR, hcombR, hcombR, hcombR, hcombR]
      dsimp only [e0, o0, e1, o1, e2, o2, e3, o3, e4, o4, e5, o5, e6, o6, o7, s1, s2, s3, s4, s5, s6, s7, s8]
      simp only [int_add_eq, int_mul_eq, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
      dsimp only [u]; linarith [hId]
    dsimp only [dQ, dT]; linarith
  have hInPt : ∀ z : Int, InIv ((z : ℝ) / S) (z, z) := fun z => by
    dsimp [InIv]; rw [mul_div_cancel₀ _ Sr_pos.ne']; exact ⟨le_rfl, le_rfl⟩
  set tN : ℕ := Nat.div (Nat.add (Nat.add (comb e5 o5).natAbs
    (Nat.add (comb e6 o6).natAbs (Nat.add (comb s7 o7).natAbs s8.natAbs))) 255) 256
  have hdTBnd : |dT| ≤ (tN : ℝ) := by
    have hna : ∀ (z : Int) (k : ℕ), |(z : ℝ) * v ^ k| ≤ (z.natAbs : ℝ) := fun z k => by
      rw [abs_mul, abs_pow, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) (pow_le_one₀ (abs_nonneg v) hv)
    have htSum : |(comb e5 o5 : ℝ) * v ^ 5 + (comb e6 o6 : ℝ) * v ^ 6 +
        (comb s7 o7 : ℝ) * v ^ 7 + (s8 : ℝ) * v ^ 8| ≤
        ((comb e5 o5).natAbs : ℝ) + ((comb e6 o6).natAbs : ℝ) +
        ((comb s7 o7).natAbs : ℝ) + (s8.natAbs : ℝ) := by
      have a1 := abs_add_le ((comb e5 o5 : ℝ) * v ^ 5 + (comb e6 o6 : ℝ) * v ^ 6 + (comb s7 o7 : ℝ) * v ^ 7) ((s8 : ℝ) * v ^ 8)
      have a2 := abs_add_le ((comb e5 o5 : ℝ) * v ^ 5 + (comb e6 o6 : ℝ) * v ^ 6) ((comb s7 o7 : ℝ) * v ^ 7)
      have a3 := abs_add_le ((comb e5 o5 : ℝ) * v ^ 5) ((comb e6 o6 : ℝ) * v ^ 6)
      linarith only [a1, a2, a3, hna (comb e5 o5) 5, hna (comb e6 o6) 6, hna (comb s7 o7) 7, hna s8 8]
    have hceil : (comb e5 o5).natAbs + ((comb e6 o6).natAbs + ((comb s7 o7).natAbs + s8.natAbs)) ≤ 256 * tN := by
      set n := (comb e5 o5).natAbs + ((comb e6 o6).natAbs + ((comb s7 o7).natAbs + s8.natAbs))
      change n ≤ 256 * ((n + 255) / 256)
      have hdm := Nat.div_add_mod (n + 255) 256
      have hlt := Nat.mod_lt (n + 255) (by decide : 0 < 256)
      omega
    have hceilR : (((comb e5 o5).natAbs : ℝ) + ((comb e6 o6).natAbs : ℝ) +
        ((comb s7 o7).natAbs : ℝ) + (s8.natAbs : ℝ)) ≤ 256 * (tN : ℝ) := by
      have := Nat.cast_le (α := ℝ).mpr hceil; push_cast at this; linarith
    dsimp [dT]; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 256), div_le_iff₀ (by norm_num : (0 : ℝ) < 256)]
    linarith only [htSum, hceilR]
  have hc0Ok : InIv (c 0 + ((q0 : ℝ) + dQ + dT) / S + dW)
      (Int.sub (Int.add a0 q0) (Int.add (Int.add (Int.add (Int.sub b1 a1) (Int.add (Int.sub b2 a2) (Int.add (Int.sub b3 a3)
        (Int.add (Int.sub b4 a4) (Int.add (Int.sub b5 a5) (Int.add (Int.sub b6 a6)
        (Int.add (Int.sub b7 a7) (Int.sub b8 a8)))))))) 5) (Int.ofNat tN)),
       Int.add (Int.add b0 q0) (Int.add (Int.add (Int.add (Int.sub b1 a1) (Int.add (Int.sub b2 a2) (Int.add (Int.sub b3 a3)
        (Int.add (Int.sub b4 a4) (Int.add (Int.sub b5 a5) (Int.add (Int.sub b6 a6)
        (Int.add (Int.sub b7 a7) (Int.sub b8 a8)))))))) 5) (Int.ofNat tN))) := by
    have hc0 : InIv (c 0) (a0, b0) := by simpa using hci 0 (by omega)
    rcases hc0 with ⟨h0l, h0h⟩
    have hdWBnd : |(S : ℝ) * dW| ≤ ((b1 : ℝ) - (a1 : ℝ)) + ((b2 : ℝ) - (a2 : ℝ)) + ((b3 : ℝ) - (a3 : ℝ)) +
        ((b4 : ℝ) - (a4 : ℝ)) + ((b5 : ℝ) - (a5 : ℝ)) + ((b6 : ℝ) - (a6 : ℝ)) + ((b7 : ℝ) - (a7 : ℝ)) + ((b8 : ℝ) - (a8 : ℝ)) := by
      have hmul : (S : ℝ) * dW = (S : ℝ) * ((c 1 - (a1 : ℝ) / S) * u ^ 1) + (S : ℝ) * ((c 2 - (a2 : ℝ) / S) * u ^ 2) +
          (S : ℝ) * ((c 3 - (a3 : ℝ) / S) * u ^ 3) + (S : ℝ) * ((c 4 - (a4 : ℝ) / S) * u ^ 4) +
          (S : ℝ) * ((c 5 - (a5 : ℝ) / S) * u ^ 5) + (S : ℝ) * ((c 6 - (a6 : ℝ) / S) * u ^ 6) +
          (S : ℝ) * ((c 7 - (a7 : ℝ) / S) * u ^ 7) + (S : ℝ) * ((c 8 - (a8 : ℝ) / S) * u ^ 8) := by dsimp [dW]; ring
      rw [hmul]
      have t1 := abs_add_le ((S : ℝ) * ((c 1 - (a1 : ℝ) / S) * u ^ 1) + (S : ℝ) * ((c 2 - (a2 : ℝ) / S) * u ^ 2) +
        (S : ℝ) * ((c 3 - (a3 : ℝ) / S) * u ^ 3) + (S : ℝ) * ((c 4 - (a4 : ℝ) / S) * u ^ 4) +
        (S : ℝ) * ((c 5 - (a5 : ℝ) / S) * u ^ 5) + (S : ℝ) * ((c 6 - (a6 : ℝ) / S) * u ^ 6) +
        (S : ℝ) * ((c 7 - (a7 : ℝ) / S) * u ^ 7)) ((S : ℝ) * ((c 8 - (a8 : ℝ) / S) * u ^ 8))
      have t2 := abs_add_le ((S : ℝ) * ((c 1 - (a1 : ℝ) / S) * u ^ 1) + (S : ℝ) * ((c 2 - (a2 : ℝ) / S) * u ^ 2) +
        (S : ℝ) * ((c 3 - (a3 : ℝ) / S) * u ^ 3) + (S : ℝ) * ((c 4 - (a4 : ℝ) / S) * u ^ 4) +
        (S : ℝ) * ((c 5 - (a5 : ℝ) / S) * u ^ 5) + (S : ℝ) * ((c 6 - (a6 : ℝ) / S) * u ^ 6)) ((S : ℝ) * ((c 7 - (a7 : ℝ) / S) * u ^ 7))
      have t3 := abs_add_le ((S : ℝ) * ((c 1 - (a1 : ℝ) / S) * u ^ 1) + (S : ℝ) * ((c 2 - (a2 : ℝ) / S) * u ^ 2) +
        (S : ℝ) * ((c 3 - (a3 : ℝ) / S) * u ^ 3) + (S : ℝ) * ((c 4 - (a4 : ℝ) / S) * u ^ 4) +
        (S : ℝ) * ((c 5 - (a5 : ℝ) / S) * u ^ 5)) ((S : ℝ) * ((c 6 - (a6 : ℝ) / S) * u ^ 6))
      have t4 := abs_add_le ((S : ℝ) * ((c 1 - (a1 : ℝ) / S) * u ^ 1) + (S : ℝ) * ((c 2 - (a2 : ℝ) / S) * u ^ 2) +
        (S : ℝ) * ((c 3 - (a3 : ℝ) / S) * u ^ 3) + (S : ℝ) * ((c 4 - (a4 : ℝ) / S) * u ^ 4)) ((S : ℝ) * ((c 5 - (a5 : ℝ) / S) * u ^ 5))
      have t5 := abs_add_le ((S : ℝ) * ((c 1 - (a1 : ℝ) / S) * u ^ 1) + (S : ℝ) * ((c 2 - (a2 : ℝ) / S) * u ^ 2) +
        (S : ℝ) * ((c 3 - (a3 : ℝ) / S) * u ^ 3)) ((S : ℝ) * ((c 4 - (a4 : ℝ) / S) * u ^ 4))
      have t6 := abs_add_le ((S : ℝ) * ((c 1 - (a1 : ℝ) / S) * u ^ 1) + (S : ℝ) * ((c 2 - (a2 : ℝ) / S) * u ^ 2)) ((S : ℝ) * ((c 3 - (a3 : ℝ) / S) * u ^ 3))
      have t7 := abs_add_le ((S : ℝ) * ((c 1 - (a1 : ℝ) / S) * u ^ 1)) ((S : ℝ) * ((c 2 - (a2 : ℝ) / S) * u ^ 2))
      linarith only [t1, t2, t3, t4, t5, t6, t7, h1, h2, h3, h4, h5, h6, h7, h8]
    have hdQBnd : |dQ| ≤ 5 := by
      dsimp [dQ]
      have t0 := abs_add_le (((comb e0 o0 : ℝ) / 256 - (q0 : ℝ)) * v ^ 0 + ((comb e1 o1 : ℝ) / 256 - (q1 : ℝ)) * v ^ 1 +
        ((comb e2 o2 : ℝ) / 256 - (q2 : ℝ)) * v ^ 2 + ((comb e3 o3 : ℝ) / 256 - (q3 : ℝ)) * v ^ 3)
        (((comb e4 o4 : ℝ) / 256 - (q4 : ℝ)) * v ^ 4)
      have t1 := abs_add_le (((comb e0 o0 : ℝ) / 256 - (q0 : ℝ)) * v ^ 0 + ((comb e1 o1 : ℝ) / 256 - (q1 : ℝ)) * v ^ 1 +
        ((comb e2 o2 : ℝ) / 256 - (q2 : ℝ)) * v ^ 2) (((comb e3 o3 : ℝ) / 256 - (q3 : ℝ)) * v ^ 3)
      have t2 := abs_add_le (((comb e0 o0 : ℝ) / 256 - (q0 : ℝ)) * v ^ 0 + ((comb e1 o1 : ℝ) / 256 - (q1 : ℝ)) * v ^ 1) (((comb e2 o2 : ℝ) / 256 - (q2 : ℝ)) * v ^ 2)
      have t3 := abs_add_le (((comb e0 o0 : ℝ) / 256 - (q0 : ℝ)) * v ^ 0) (((comb e1 o1 : ℝ) / 256 - (q1 : ℝ)) * v ^ 1)
      linarith only [t0, t1, t2, t3, hr0, hr1, hr2, hr3, hr4]
    have hS : (S : ℝ) * (c 0 + ((q0 : ℝ) + dQ + dT) / S + dW) = (S : ℝ) * c 0 + (q0 : ℝ) + dQ + dT + (S : ℝ) * dW := by
      field_simp [Sr_pos.ne']; ring
    have hwa := abs_le.mp hdWBnd; have hqa := abs_le.mp hdQBnd; have hta := abs_le.mp hdTBnd
    dsimp [InIv]; rw [hS]
    simp only [int_sub_eq, Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat]
    exact ⟨by linarith only [h0l, hwa.1, hqa.1, hta.1], by linarith only [h0h, hwa.2, hqa.2, hta.2]⟩
  refine ⟨fun j => match j with
    | 0 => c 0 + ((q0 : ℝ) + dQ + dT) / S + dW
    | 1 => (q1 : ℝ) / S | 2 => (q2 : ℝ) / S | 3 => (q3 : ℝ) / S | 4 => (q4 : ℝ) / S | _ => 0,
    fun j hj => ?_, ?_⟩
  · simp only [List.length_cons, List.length_nil] at hj
    interval_cases j <;> simp only [List.getD_cons_zero, List.getD_cons_succ]
    · exact hc0Ok
    all_goals exact hInPt _
  · rw [harg, hfeq]
    simp only [List.length_cons, List.length_nil, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    have hSr : (S : ℝ) ≠ 0 := Sr_pos.ne'
    have hgoal : (S : ℝ) * (c 0 * u ^ 0 + c 1 * u ^ 1 + c 2 * u ^ 2 + c 3 * u ^ 3 + c 4 * u ^ 4 +
          c 5 * u ^ 5 + c 6 * u ^ 6 + c 7 * u ^ 7 + c 8 * u ^ 8) =
        (S : ℝ) * ((c 0 + ((q0 : ℝ) + dQ + dT) / S + dW) * v ^ 0 + (q1 : ℝ) / S * v ^ 1 +
          (q2 : ℝ) / S * v ^ 2 + (q3 : ℝ) / S * v ^ 3 + (q4 : ℝ) / S * v ^ 4) := by
      dsimp only [dW]; field_simp [hSr]; linarith only [hPtEq]
    exact mul_left_cancel₀ hSr hgoal

private lemma l2lDeg4Both9_of_len15 {L : LocalPoly} (h15 : L.length = 15) :
    l2lDeg4Both9 L = match l2lShiftHalfBothNatOpt L with | some r => r | none => (l2lShiftHalf L (-1), l2lShiftHalf L 1) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := list_eq_15 h15; rfl

private lemma l2lDeg4Both9_nat_eq {a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 a8 b8 : Int}
    (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) (h3 : a3 ≤ b3) (h4 : a4 ≤ b4)
    (h5 : a5 ≤ b5) (h6 : a6 ≤ b6) (h7 : a7 ≤ b7) (h8 : a8 ≤ b8) :
    let wTail := Int.add (Int.sub b1 a1) (Int.add (Int.sub b2 a2) (Int.add (Int.sub b3 a3)
      (Int.add (Int.sub b4 a4) (Int.add (Int.sub b5 a5) (Int.add (Int.sub b6 a6)
      (Int.add (Int.sub b7 a7) (Int.sub b8 a8)))))))
    let s1 := Int.mul 128 a1; let s2 := Int.mul 64 a2; let s3 := Int.mul 32 a3
    let s4 := Int.mul 16 a4; let s5 := Int.mul 8 a5; let s6 := Int.mul 4 a6
    let s7 := Int.mul 2 a7; let s8 := a8
    let e0 := Int.add s2 (Int.add s4 (Int.add s6 s8)); let o0 := Int.add s1 (Int.add s3 (Int.add s5 s7))
    let e1 := Int.add s1 (Int.add (Int.mul 3 s3) (Int.add (Int.mul 5 s5) (Int.mul 7 s7)))
    let o1 := Int.add (Int.mul 2 s2) (Int.add (Int.mul 4 s4) (Int.add (Int.mul 6 s6) (Int.mul 8 s8)))
    let e2 := Int.add s2 (Int.add (Int.mul 6 s4) (Int.add (Int.mul 15 s6) (Int.mul 28 s8)))
    let o2 := Int.add (Int.mul 3 s3) (Int.add (Int.mul 10 s5) (Int.mul 21 s7))
    let e3 := Int.add s3 (Int.add (Int.mul 10 s5) (Int.mul 35 s7))
    let o3 := Int.add (Int.mul 4 s4) (Int.add (Int.mul 20 s6) (Int.mul 56 s8))
    let e4 := Int.add s4 (Int.add (Int.mul 15 s6) (Int.mul 70 s8))
    let o4 := Int.add (Int.mul 5 s5) (Int.mul 35 s7)
    let e5 := Int.add s5 (Int.mul 21 s7); let o5 := Int.add (Int.mul 6 s6) (Int.mul 56 s8)
    let e6 := Int.add s6 (Int.mul 28 s8); let o6 := Int.mul 7 s7; let o7 := Int.mul 8 s8
    let tL := Nat.div (Nat.add (Nat.add (Int.sub e5 o5).natAbs
      (Nat.add (Int.sub e6 o6).natAbs (Nat.add (Int.sub s7 o7).natAbs s8.natAbs))) 255) 256
    let tR := Nat.div (Nat.add (Nat.add (Int.add e5 o5).natAbs
      (Nat.add (Int.add e6 o6).natAbs (Nat.add (Int.add s7 o7).natAbs s8.natAbs))) 255) 256
    let errL := Int.add (Int.add wTail 5) (Int.ofNat tL)
    let errR := Int.add (Int.add wTail 5) (Int.ofNat tR)
    let q0L := intDiv256 (Int.sub e0 o0); let q0R := intDiv256 (Int.add e0 o0)
    let q1L := intDiv256 (Int.sub e1 o1); let q1R := intDiv256 (Int.add e1 o1)
    let q2L := intDiv256 (Int.sub e2 o2); let q2R := intDiv256 (Int.add e2 o2)
    let q3L := intDiv256 (Int.sub e3 o3); let q3R := intDiv256 (Int.add e3 o3)
    let q4L := intDiv256 (Int.sub e4 o4); let q4R := intDiv256 (Int.add e4 o4)
    let d0L := (Int.sub (Int.add a0 q0L) errL, Int.add (Int.add b0 q0L) errL)
    let d0R := (Int.sub (Int.add a0 q0R) errR, Int.add (Int.add b0 q0R) errR)
    l2lDeg4Both9 [(a0, b0), (a1, b1), (a2, b2), (a3, b3), (a4, b4), (a5, b5), (a6, b6), (a7, b7), (a8, b8)] =
      ([d0L, (q1L, q1L), (q2L, q2L), (q3L, q3L), (q4L, q4L)],
       [d0R, (q1R, q1R), (q2R, q2R), (q3R, q3R), (q4R, q4R)]) := by
  dsimp only [l2lDeg4Both9]
  simp only [div256Diff_eq, natAbsDiff_eq]
  have hp1 := intPosNeg_eq a1; have hp2 := intPosNeg_eq a2; have hp3 := intPosNeg_eq a3; have hp4 := intPosNeg_eq a4
  have hp5 := intPosNeg_eq a5; have hp6 := intPosNeg_eq a6; have hp7 := intPosNeg_eq a7; have hp8 := intPosNeg_eq a8
  have hm : ∀ (c x : ℕ), ((Nat.mul c x : ℕ) : ℤ) = (c : ℤ) * (x : ℤ) := fun c x => by simp
  have ha : ∀ (x y : ℕ), ((Nat.add x y : ℕ) : ℤ) = (x : ℤ) + (y : ℤ) := fun x y => by simp
  have hwN : ∀ t : ℕ, Int.ofNat (Nat.add (Nat.add (Nat.add (ivWidthNatS2 (a1, b1)) (Nat.add (ivWidthNatS2 (a2, b2))
      (Nat.add (ivWidthNatS2 (a3, b3)) (Nat.add (ivWidthNatS2 (a4, b4))
      (Nat.add (ivWidthNatS2 (a5, b5)) (Nat.add (ivWidthNatS2 (a6, b6))
      (Nat.add (ivWidthNatS2 (a7, b7)) (ivWidthNatS2 (a8, b8))))))))) 5) t) =
      Int.add (Int.add (Int.add (Int.sub b1 a1) (Int.add (Int.sub b2 a2) (Int.add (Int.sub b3 a3)
        (Int.add (Int.sub b4 a4) (Int.add (Int.sub b5 a5) (Int.add (Int.sub b6 a6)
        (Int.add (Int.sub b7 a7) (Int.sub b8 a8)))))))) 5) (Int.ofNat t) := fun t => by
    simp only [Int.ofNat_eq_natCast, Nat.add_eq, Nat.cast_add, Nat.cast_ofNat,
      ivWidthNatS2_eq h1, ivWidthNatS2_eq h2, ivWidthNatS2_eq h3, ivWidthNatS2_eq h4,
      ivWidthNatS2_eq h5, ivWidthNatS2_eq h6, ivWidthNatS2_eq h7, ivWidthNatS2_eq h8,
      int_add_eq, int_sub_eq]
  have h5L : ((Nat.add (Nat.add (Nat.mul 8 (intPosPart a5)) (Nat.mul 21 (Nat.mul 2 (intPosPart a7))))
      (Nat.add (Nat.mul 6 (Nat.mul 4 (intNegPart a6))) (Nat.mul 56 (intNegPart a8))) : ℕ) : ℤ) -
      ((Nat.add (Nat.add (Nat.mul 8 (intNegPart a5)) (Nat.mul 21 (Nat.mul 2 (intNegPart a7))))
      (Nat.add (Nat.mul 6 (Nat.mul 4 (intPosPart a6))) (Nat.mul 56 (intPosPart a8))) : ℕ) : ℤ) =
      Int.sub (Int.add (Int.mul 8 a5) (Int.mul 21 (Int.mul 2 a7)))
        (Int.add (Int.mul 6 (Int.mul 4 a6)) (Int.mul 56 a8)) := by
    simp only [ha, hm, Nat.cast_ofNat, int_sub_eq, int_add_eq, int_mul_eq]; linarith only [hp5, hp6, hp7, hp8]
  have h5R : ((Nat.add (Nat.add (Nat.mul 8 (intPosPart a5)) (Nat.mul 21 (Nat.mul 2 (intPosPart a7))))
      (Nat.add (Nat.mul 6 (Nat.mul 4 (intPosPart a6))) (Nat.mul 56 (intPosPart a8))) : ℕ) : ℤ) -
      ((Nat.add (Nat.add (Nat.mul 8 (intNegPart a5)) (Nat.mul 21 (Nat.mul 2 (intNegPart a7))))
      (Nat.add (Nat.mul 6 (Nat.mul 4 (intNegPart a6))) (Nat.mul 56 (intNegPart a8))) : ℕ) : ℤ) =
      Int.add (Int.add (Int.mul 8 a5) (Int.mul 21 (Int.mul 2 a7)))
        (Int.add (Int.mul 6 (Int.mul 4 a6)) (Int.mul 56 a8)) := by
    simp only [ha, hm, Nat.cast_ofNat, int_add_eq, int_mul_eq]; linarith only [hp5, hp6, hp7, hp8]
  have h6L : ((Nat.add (Nat.add (Nat.mul 4 (intPosPart a6)) (Nat.mul 28 (intPosPart a8)))
      (Nat.mul 7 (Nat.mul 2 (intNegPart a7))) : ℕ) : ℤ) -
      ((Nat.add (Nat.add (Nat.mul 4 (intNegPart a6)) (Nat.mul 28 (intNegPart a8)))
      (Nat.mul 7 (Nat.mul 2 (intPosPart a7))) : ℕ) : ℤ) =
      Int.sub (Int.add (Int.mul 4 a6) (Int.mul 28 a8)) (Int.mul 7 (Int.mul 2 a7)) := by
    simp only [ha, hm, Nat.cast_ofNat, int_sub_eq, int_add_eq, int_mul_eq]; linarith only [hp6, hp7, hp8]
  have h6R : ((Nat.add (Nat.add (Nat.mul 4 (intPosPart a6)) (Nat.mul 28 (intPosPart a8)))
      (Nat.mul 7 (Nat.mul 2 (intPosPart a7))) : ℕ) : ℤ) -
      ((Nat.add (Nat.add (Nat.mul 4 (intNegPart a6)) (Nat.mul 28 (intNegPart a8)))
      (Nat.mul 7 (Nat.mul 2 (intNegPart a7))) : ℕ) : ℤ) =
      Int.add (Int.add (Int.mul 4 a6) (Int.mul 28 a8)) (Int.mul 7 (Int.mul 2 a7)) := by
    simp only [ha, hm, Nat.cast_ofNat, int_add_eq, int_mul_eq]; linarith only [hp6, hp7, hp8]
  have h7L : ((Nat.add (Nat.mul 2 (intPosPart a7)) (Nat.mul 8 (intNegPart a8)) : ℕ) : ℤ) -
      ((Nat.add (Nat.mul 2 (intNegPart a7)) (Nat.mul 8 (intPosPart a8)) : ℕ) : ℤ) =
      Int.sub (Int.mul 2 a7) (Int.mul 8 a8) := by
    simp only [ha, hm, Nat.cast_ofNat, int_sub_eq, int_mul_eq]; linarith only [hp7, hp8]
  have h7R : ((Nat.add (Nat.mul 2 (intPosPart a7)) (Nat.mul 8 (intPosPart a8)) : ℕ) : ℤ) -
      ((Nat.add (Nat.mul 2 (intNegPart a7)) (Nat.mul 8 (intNegPart a8)) : ℕ) : ℤ) =
      Int.add (Int.mul 2 a7) (Int.mul 8 a8) := by
    simp only [ha, hm, Nat.cast_ofNat, int_add_eq, int_mul_eq]; linarith only [hp7, hp8]
  have hq0L : ((Nat.add (Nat.add (Nat.mul 64 (intPosPart a2)) (Nat.add (Nat.mul 16 (intPosPart a4)) (Nat.add (Nat.mul 4 (intPosPart a6)) (intPosPart a8))))
      (Nat.add (Nat.mul 128 (intNegPart a1)) (Nat.add (Nat.mul 32 (intNegPart a3)) (Nat.add (Nat.mul 8 (intNegPart a5)) (Nat.mul 2 (intNegPart a7))))) : ℕ) : ℤ) -
      ((Nat.add (Nat.add (Nat.mul 64 (intNegPart a2)) (Nat.add (Nat.mul 16 (intNegPart a4)) (Nat.add (Nat.mul 4 (intNegPart a6)) (intNegPart a8))))
      (Nat.add (Nat.mul 128 (intPosPart a1)) (Nat.add (Nat.mul 32 (intPosPart a3)) (Nat.add (Nat.mul 8 (intPosPart a5)) (Nat.mul 2 (intPosPart a7))))) : ℕ) : ℤ) =
      Int.sub (Int.add (Int.mul 64 a2) (Int.add (Int.mul 16 a4) (Int.add (Int.mul 4 a6) a8)))
        (Int.add (Int.mul 128 a1) (Int.add (Int.mul 32 a3) (Int.add (Int.mul 8 a5) (Int.mul 2 a7)))) := by
    simp only [ha, hm, Nat.cast_ofNat, int_sub_eq, int_add_eq, int_mul_eq]; linarith only [hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8]
  have hq0R : ((Nat.add (Nat.add (Nat.mul 64 (intPosPart a2)) (Nat.add (Nat.mul 16 (intPosPart a4)) (Nat.add (Nat.mul 4 (intPosPart a6)) (intPosPart a8))))
      (Nat.add (Nat.mul 128 (intPosPart a1)) (Nat.add (Nat.mul 32 (intPosPart a3)) (Nat.add (Nat.mul 8 (intPosPart a5)) (Nat.mul 2 (intPosPart a7))))) : ℕ) : ℤ) -
      ((Nat.add (Nat.add (Nat.mul 64 (intNegPart a2)) (Nat.add (Nat.mul 16 (intNegPart a4)) (Nat.add (Nat.mul 4 (intNegPart a6)) (intNegPart a8))))
      (Nat.add (Nat.mul 128 (intNegPart a1)) (Nat.add (Nat.mul 32 (intNegPart a3)) (Nat.add (Nat.mul 8 (intNegPart a5)) (Nat.mul 2 (intNegPart a7))))) : ℕ) : ℤ) =
      Int.add (Int.add (Int.mul 64 a2) (Int.add (Int.mul 16 a4) (Int.add (Int.mul 4 a6) a8)))
        (Int.add (Int.mul 128 a1) (Int.add (Int.mul 32 a3) (Int.add (Int.mul 8 a5) (Int.mul 2 a7)))) := by
    simp only [ha, hm, Nat.cast_ofNat, int_add_eq, int_mul_eq]; linarith only [hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8]
  have hq1L : ((Nat.add (Nat.add (Nat.mul 128 (intPosPart a1)) (Nat.add (Nat.mul 3 (Nat.mul 32 (intPosPart a3))) (Nat.add (Nat.mul 5 (Nat.mul 8 (intPosPart a5))) (Nat.mul 7 (Nat.mul 2 (intPosPart a7))))))
      (Nat.add (Nat.mul 2 (Nat.mul 64 (intNegPart a2))) (Nat.add (Nat.mul 4 (Nat.mul 16 (intNegPart a4))) (Nat.add (Nat.mul 6 (Nat.mul 4 (intNegPart a6))) (Nat.mul 8 (intNegPart a8))))) : ℕ) : ℤ) -
      ((Nat.add (Nat.add (Nat.mul 128 (intNegPart a1)) (Nat.add (Nat.mul 3 (Nat.mul 32 (intNegPart a3))) (Nat.add (Nat.mul 5 (Nat.mul 8 (intNegPart a5))) (Nat.mul 7 (Nat.mul 2 (intNegPart a7))))))
      (Nat.add (Nat.mul 2 (Nat.mul 64 (intPosPart a2))) (Nat.add (Nat.mul 4 (Nat.mul 16 (intPosPart a4))) (Nat.add (Nat.mul 6 (Nat.mul 4 (intPosPart a6))) (Nat.mul 8 (intPosPart a8))))) : ℕ) : ℤ) =
      Int.sub (Int.add (Int.mul 128 a1) (Int.add (Int.mul 3 (Int.mul 32 a3)) (Int.add (Int.mul 5 (Int.mul 8 a5)) (Int.mul 7 (Int.mul 2 a7)))))
        (Int.add (Int.mul 2 (Int.mul 64 a2)) (Int.add (Int.mul 4 (Int.mul 16 a4)) (Int.add (Int.mul 6 (Int.mul 4 a6)) (Int.mul 8 a8)))) := by
    simp only [ha, hm, Nat.cast_ofNat, int_sub_eq, int_add_eq, int_mul_eq]; linarith only [hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8]
  have hq1R : ((Nat.add (Nat.add (Nat.mul 128 (intPosPart a1)) (Nat.add (Nat.mul 3 (Nat.mul 32 (intPosPart a3))) (Nat.add (Nat.mul 5 (Nat.mul 8 (intPosPart a5))) (Nat.mul 7 (Nat.mul 2 (intPosPart a7))))))
      (Nat.add (Nat.mul 2 (Nat.mul 64 (intPosPart a2))) (Nat.add (Nat.mul 4 (Nat.mul 16 (intPosPart a4))) (Nat.add (Nat.mul 6 (Nat.mul 4 (intPosPart a6))) (Nat.mul 8 (intPosPart a8))))) : ℕ) : ℤ) -
      ((Nat.add (Nat.add (Nat.mul 128 (intNegPart a1)) (Nat.add (Nat.mul 3 (Nat.mul 32 (intNegPart a3))) (Nat.add (Nat.mul 5 (Nat.mul 8 (intNegPart a5))) (Nat.mul 7 (Nat.mul 2 (intNegPart a7))))))
      (Nat.add (Nat.mul 2 (Nat.mul 64 (intNegPart a2))) (Nat.add (Nat.mul 4 (Nat.mul 16 (intNegPart a4))) (Nat.add (Nat.mul 6 (Nat.mul 4 (intNegPart a6))) (Nat.mul 8 (intNegPart a8))))) : ℕ) : ℤ) =
      Int.add (Int.add (Int.mul 128 a1) (Int.add (Int.mul 3 (Int.mul 32 a3)) (Int.add (Int.mul 5 (Int.mul 8 a5)) (Int.mul 7 (Int.mul 2 a7)))))
        (Int.add (Int.mul 2 (Int.mul 64 a2)) (Int.add (Int.mul 4 (Int.mul 16 a4)) (Int.add (Int.mul 6 (Int.mul 4 a6)) (Int.mul 8 a8)))) := by
    simp only [ha, hm, Nat.cast_ofNat, int_add_eq, int_mul_eq]; linarith only [hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8]
  have hq2L : ((Nat.add (Nat.add (Nat.mul 64 (intPosPart a2)) (Nat.add (Nat.mul 6 (Nat.mul 16 (intPosPart a4))) (Nat.add (Nat.mul 15 (Nat.mul 4 (intPosPart a6))) (Nat.mul 28 (intPosPart a8)))))
      (Nat.add (Nat.mul 3 (Nat.mul 32 (intNegPart a3))) (Nat.add (Nat.mul 10 (Nat.mul 8 (intNegPart a5))) (Nat.mul 21 (Nat.mul 2 (intNegPart a7))))) : ℕ) : ℤ) -
      ((Nat.add (Nat.add (Nat.mul 64 (intNegPart a2)) (Nat.add (Nat.mul 6 (Nat.mul 16 (intNegPart a4))) (Nat.add (Nat.mul 15 (Nat.mul 4 (intNegPart a6))) (Nat.mul 28 (intNegPart a8)))))
      (Nat.add (Nat.mul 3 (Nat.mul 32 (intPosPart a3))) (Nat.add (Nat.mul 10 (Nat.mul 8 (intPosPart a5))) (Nat.mul 21 (Nat.mul 2 (intPosPart a7))))) : ℕ) : ℤ) =
      Int.sub (Int.add (Int.mul 64 a2) (Int.add (Int.mul 6 (Int.mul 16 a4)) (Int.add (Int.mul 15 (Int.mul 4 a6)) (Int.mul 28 a8))))
        (Int.add (Int.mul 3 (Int.mul 32 a3)) (Int.add (Int.mul 10 (Int.mul 8 a5)) (Int.mul 21 (Int.mul 2 a7)))) := by
    simp only [ha, hm, Nat.cast_ofNat, int_sub_eq, int_add_eq, int_mul_eq]; linarith only [hp2, hp3, hp4, hp5, hp6, hp7, hp8]
  have hq2R : ((Nat.add (Nat.add (Nat.mul 64 (intPosPart a2)) (Nat.add (Nat.mul 6 (Nat.mul 16 (intPosPart a4))) (Nat.add (Nat.mul 15 (Nat.mul 4 (intPosPart a6))) (Nat.mul 28 (intPosPart a8)))))
      (Nat.add (Nat.mul 3 (Nat.mul 32 (intPosPart a3))) (Nat.add (Nat.mul 10 (Nat.mul 8 (intPosPart a5))) (Nat.mul 21 (Nat.mul 2 (intPosPart a7))))) : ℕ) : ℤ) -
      ((Nat.add (Nat.add (Nat.mul 64 (intNegPart a2)) (Nat.add (Nat.mul 6 (Nat.mul 16 (intNegPart a4))) (Nat.add (Nat.mul 15 (Nat.mul 4 (intNegPart a6))) (Nat.mul 28 (intNegPart a8)))))
      (Nat.add (Nat.mul 3 (Nat.mul 32 (intNegPart a3))) (Nat.add (Nat.mul 10 (Nat.mul 8 (intNegPart a5))) (Nat.mul 21 (Nat.mul 2 (intNegPart a7))))) : ℕ) : ℤ) =
      Int.add (Int.add (Int.mul 64 a2) (Int.add (Int.mul 6 (Int.mul 16 a4)) (Int.add (Int.mul 15 (Int.mul 4 a6)) (Int.mul 28 a8))))
        (Int.add (Int.mul 3 (Int.mul 32 a3)) (Int.add (Int.mul 10 (Int.mul 8 a5)) (Int.mul 21 (Int.mul 2 a7)))) := by
    simp only [ha, hm, Nat.cast_ofNat, int_add_eq, int_mul_eq]; linarith only [hp2, hp3, hp4, hp5, hp6, hp7, hp8]
  have hq3L : ((Nat.add (Nat.add (Nat.mul 32 (intPosPart a3)) (Nat.add (Nat.mul 10 (Nat.mul 8 (intPosPart a5))) (Nat.mul 35 (Nat.mul 2 (intPosPart a7)))))
      (Nat.add (Nat.mul 4 (Nat.mul 16 (intNegPart a4))) (Nat.add (Nat.mul 20 (Nat.mul 4 (intNegPart a6))) (Nat.mul 56 (intNegPart a8)))) : ℕ) : ℤ) -
      ((Nat.add (Nat.add (Nat.mul 32 (intNegPart a3)) (Nat.add (Nat.mul 10 (Nat.mul 8 (intNegPart a5))) (Nat.mul 35 (Nat.mul 2 (intNegPart a7)))))
      (Nat.add (Nat.mul 4 (Nat.mul 16 (intPosPart a4))) (Nat.add (Nat.mul 20 (Nat.mul 4 (intPosPart a6))) (Nat.mul 56 (intPosPart a8)))) : ℕ) : ℤ) =
      Int.sub (Int.add (Int.mul 32 a3) (Int.add (Int.mul 10 (Int.mul 8 a5)) (Int.mul 35 (Int.mul 2 a7))))
        (Int.add (Int.mul 4 (Int.mul 16 a4)) (Int.add (Int.mul 20 (Int.mul 4 a6)) (Int.mul 56 a8))) := by
    simp only [ha, hm, Nat.cast_ofNat, int_sub_eq, int_add_eq, int_mul_eq]; linarith only [hp3, hp4, hp5, hp6, hp7, hp8]
  have hq3R : ((Nat.add (Nat.add (Nat.mul 32 (intPosPart a3)) (Nat.add (Nat.mul 10 (Nat.mul 8 (intPosPart a5))) (Nat.mul 35 (Nat.mul 2 (intPosPart a7)))))
      (Nat.add (Nat.mul 4 (Nat.mul 16 (intPosPart a4))) (Nat.add (Nat.mul 20 (Nat.mul 4 (intPosPart a6))) (Nat.mul 56 (intPosPart a8)))) : ℕ) : ℤ) -
      ((Nat.add (Nat.add (Nat.mul 32 (intNegPart a3)) (Nat.add (Nat.mul 10 (Nat.mul 8 (intNegPart a5))) (Nat.mul 35 (Nat.mul 2 (intNegPart a7)))))
      (Nat.add (Nat.mul 4 (Nat.mul 16 (intNegPart a4))) (Nat.add (Nat.mul 20 (Nat.mul 4 (intNegPart a6))) (Nat.mul 56 (intNegPart a8)))) : ℕ) : ℤ) =
      Int.add (Int.add (Int.mul 32 a3) (Int.add (Int.mul 10 (Int.mul 8 a5)) (Int.mul 35 (Int.mul 2 a7))))
        (Int.add (Int.mul 4 (Int.mul 16 a4)) (Int.add (Int.mul 20 (Int.mul 4 a6)) (Int.mul 56 a8))) := by
    simp only [ha, hm, Nat.cast_ofNat, int_add_eq, int_mul_eq]; linarith only [hp3, hp4, hp5, hp6, hp7, hp8]
  have hq4L : ((Nat.add (Nat.add (Nat.mul 16 (intPosPart a4)) (Nat.add (Nat.mul 15 (Nat.mul 4 (intPosPart a6))) (Nat.mul 70 (intPosPart a8))))
      (Nat.add (Nat.mul 5 (Nat.mul 8 (intNegPart a5))) (Nat.mul 35 (Nat.mul 2 (intNegPart a7)))) : ℕ) : ℤ) -
      ((Nat.add (Nat.add (Nat.mul 16 (intNegPart a4)) (Nat.add (Nat.mul 15 (Nat.mul 4 (intNegPart a6))) (Nat.mul 70 (intNegPart a8))))
      (Nat.add (Nat.mul 5 (Nat.mul 8 (intPosPart a5))) (Nat.mul 35 (Nat.mul 2 (intPosPart a7)))) : ℕ) : ℤ) =
      Int.sub (Int.add (Int.mul 16 a4) (Int.add (Int.mul 15 (Int.mul 4 a6)) (Int.mul 70 a8)))
        (Int.add (Int.mul 5 (Int.mul 8 a5)) (Int.mul 35 (Int.mul 2 a7))) := by
    simp only [ha, hm, Nat.cast_ofNat, int_sub_eq, int_add_eq, int_mul_eq]; linarith only [hp4, hp5, hp6, hp7, hp8]
  have hq4R : ((Nat.add (Nat.add (Nat.mul 16 (intPosPart a4)) (Nat.add (Nat.mul 15 (Nat.mul 4 (intPosPart a6))) (Nat.mul 70 (intPosPart a8))))
      (Nat.add (Nat.mul 5 (Nat.mul 8 (intPosPart a5))) (Nat.mul 35 (Nat.mul 2 (intPosPart a7)))) : ℕ) : ℤ) -
      ((Nat.add (Nat.add (Nat.mul 16 (intNegPart a4)) (Nat.add (Nat.mul 15 (Nat.mul 4 (intNegPart a6))) (Nat.mul 70 (intNegPart a8))))
      (Nat.add (Nat.mul 5 (Nat.mul 8 (intNegPart a5))) (Nat.mul 35 (Nat.mul 2 (intNegPart a7)))) : ℕ) : ℤ) =
      Int.add (Int.add (Int.mul 16 a4) (Int.add (Int.mul 15 (Int.mul 4 a6)) (Int.mul 70 a8)))
        (Int.add (Int.mul 5 (Int.mul 8 a5)) (Int.mul 35 (Int.mul 2 a7))) := by
    simp only [ha, hm, Nat.cast_ofNat, int_add_eq, int_mul_eq]; linarith only [hp4, hp5, hp6, hp7, hp8]
  rw [h5L, h5R, h6L, h6R, h7L, h7R, hwN, hwN, hq0L, hq0R, hq1L, hq1R, hq2L, hq2R, hq3L, hq3R, hq4L, hq4R]

theorem l2lDeg4Both9_sound {f : ℝ → ℝ} {m h : ℝ} {L : LocalPoly}
    (hlen : L.length = 9 ∨ L.length = 15) (hL : LocalPolyEnclVar f m h L) :
    LocalPolyEnclVar f (m + (-1 : ℝ) * (h / 2)) (h / 2) (l2lDeg4Both9 L).1 ∧
    LocalPolyEnclVar f (m + (1 : ℝ) * (h / 2)) (h / 2) (l2lDeg4Both9 L).2 := by
  rcases hlen with h9 | h15
  · obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, rfl⟩ := list_eq_9_s2 h9
    rcases x0 with ⟨a0, b0⟩; rcases x1 with ⟨a1, b1⟩; rcases x2 with ⟨a2, b2⟩
    rcases x3 with ⟨a3, b3⟩; rcases x4 with ⟨a4, b4⟩; rcases x5 with ⟨a5, b5⟩
    rcases x6 with ⟨a6, b6⟩; rcases x7 with ⟨a7, b7⟩; rcases x8 with ⟨a8, b8⟩
    obtain ⟨c0, hc0, _⟩ := hL 0 (by norm_num)
    have hle : ∀ {u v : Int} {r : ℝ}, InIv r (u, v) → u ≤ v := fun {u v _} h => by
      have : (u : ℝ) ≤ (v : ℝ) := h.1.trans h.2; exact_mod_cast this
    have heq := l2lDeg4Both9_nat_eq (a0 := a0) (b0 := b0)
      (hle (by simpa using hc0 1 (by simp))) (hle (by simpa using hc0 2 (by simp)))
      (hle (by simpa using hc0 3 (by simp))) (hle (by simpa using hc0 4 (by simp)))
      (hle (by simpa using hc0 5 (by simp))) (hle (by simpa using hc0 6 (by simp)))
      (hle (by simpa using hc0 7 (by simp))) (hle (by simpa using hc0 8 (by simp)))
    rw [heq]
    exact ⟨l2lDeg4Both9_side hL false, l2lDeg4Both9_side hL true⟩
  · rw [l2lDeg4Both9_of_len15 h15]
    obtain ⟨_, _, h3, h4⟩ := l2lShiftHalfFallback_sound h15 hL
    exact ⟨h3, h4⟩

end Trace86.Fmm

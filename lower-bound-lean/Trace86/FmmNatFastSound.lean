module

public import Trace86.FmmNatFast
public import Trace86.FmmKronSound2
import Trace86.RightTail

@[expose] public section

open Real AuxCore

namespace Trace86.Fmm

private lemma nat_add_eq_zero_right {a b : ℕ} (h : Nat.add a b = 0) : b = 0 := by
  change a + b = 0 at h; omega

private lemma nat_add_eq_zero_left {a b : ℕ} (h : Nat.add a b = 0) : a = 0 := by
  change a + b = 0 at h; omega

private lemma nat_ceil_div_mul (n d : ℕ) (hd : 0 < d) : n ≤ ((n + (d - 1)) / d) * d := by
  have hdm := Nat.div_add_mod (n + (d - 1)) d
  have hlt := Nat.mod_lt (n + (d - 1)) hd
  rw [Nat.mul_comm] at hdm; omega

private lemma nat_div_succ_mul (n d : ℕ) (hd : 0 < d) : n + 1 ≤ (n / d + 1) * d := by
  have hdm := Nat.div_add_mod n d
  have hlt := Nat.mod_lt n hd
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (n / d)]; omega

private lemma int_cast_negSucc_eq (a : ℕ) : ((Int.negSucc a : ℤ) : ℝ) = -((Nat.add a 1 : ℕ) : ℝ) := by
  change ((Int.negSucc a : ℤ) : ℝ) = -((a + 1 : ℕ) : ℝ)
  simp [Int.cast_negSucc]

private lemma int_cast_ofNat_eq (a : ℕ) : ((Int.ofNat a : ℤ) : ℝ) = (a : ℝ) := rfl

private lemma int_cast_negOfNat (n : ℕ) : ((Int.negOfNat n : ℤ) : ℝ) = -(n : ℝ) := by
  cases n with | zero => simp [Int.negOfNat] | succ n => simp [Int.negOfNat]

private lemma nat_mul_one_cast (n : ℕ) : ((Nat.mul n 1 : ℕ) : ℝ) = (n : ℝ) := by
  change ((n * 1 : ℕ) : ℝ) = _; simp

private lemma nat_mul_two_cast (n : ℕ) : ((Nat.mul 2 n : ℕ) : ℝ) = 2 * (n : ℝ) := by
  change ((2 * n : ℕ) : ℝ) = _; push_cast; ring

private lemma natUnbiasIv_eq_fdiv_cdiv (MA MB MAMB k1 d l pA pB rad : ℕ) :
    let mid : ℤ := (l : ℤ) + (((k1 * MAMB : ℕ) : ℤ)) - (MB : ℤ) * (pA : ℤ) - (MA : ℤ) * (pB : ℤ)
    natUnbiasIv MA MB MAMB k1 d l pA pB rad = (fdiv (mid - (rad : ℤ)) d, cdiv (mid + (rad : ℤ)) d) := by
  intro mid
  unfold natUnbiasIv
  dsimp only
  set pos := Nat.add l (Nat.mul k1 MAMB)
  set neg := Nat.add (Nat.mul MB pA) (Nat.mul MA pB)
  have hpos : (pos : ℤ) = (l : ℤ) + ((k1 * MAMB : ℕ) : ℤ) := by
    change ((l + k1 * MAMB : ℕ) : ℤ) = _; push_cast; ring
  have hneg : (neg : ℤ) = (MB : ℤ) * (pA : ℤ) + (MA : ℤ) * (pB : ℤ) := by
    change ((MB * pA + MA * pB : ℕ) : ℤ) = _; push_cast; ring
  have hmid : mid = (pos : ℤ) - (neg : ℤ) := by
    change (l : ℤ) + ((k1 * MAMB : ℕ) : ℤ) - (MB : ℤ) * (pA : ℤ) - (MA : ℤ) * (pB : ℤ) = _
    linarith
  refine Prod.ext ?_ ?_
  · cases hle : Nat.ble (Nat.add neg rad) pos with
    | true =>
      have h1 : neg + rad ≤ pos := Nat.ble_eq.mp hle
      have hsub : mid - (rad : ℤ) = Int.ofNat (Nat.sub pos (Nat.add neg rad)) := by
        change mid - (rad : ℤ) = ((pos - (neg + rad) : ℕ) : ℤ); omega
      rw [hsub]; rfl
    | false =>
      have h1 : ¬ (neg + rad ≤ pos) := by
        intro hc
        have htr : (neg + rad).ble pos = true := Nat.ble_eq.mpr hc
        change (neg + rad).ble pos = false at hle; rw [hle] at htr; cases htr
      have hsub : mid - (rad : ℤ) = Int.negSucc (Nat.sub (Nat.sub (Nat.add neg rad) pos) 1) := by
        have : Int.negSucc (Nat.sub (Nat.sub (Nat.add neg rad) pos) 1) =
            -(((neg + rad - pos - 1 : ℕ) : ℤ) + 1) := rfl
        rw [this]; omega
      rw [hsub]; rfl
  · cases hle : Nat.ble neg (Nat.add pos rad) with
    | true =>
      have h1 : neg ≤ pos + rad := Nat.ble_eq.mp hle
      have hsub : mid + (rad : ℤ) = Int.ofNat (Nat.sub (Nat.add pos rad) neg) := by
        change mid + (rad : ℤ) = ((pos + rad - neg : ℕ) : ℤ); omega
      rw [hsub]; rfl
    | false =>
      have h1 : ¬ (neg ≤ pos + rad) := by
        intro hc
        have htr : neg.ble (pos + rad) = true := Nat.ble_eq.mpr hc
        change neg.ble (pos + rad) = false at hle; rw [hle] at htr; cases htr
      have hsub : mid + (rad : ℤ) = Int.negSucc (Nat.sub (Nat.sub neg (Nat.add pos rad)) 1) := by
        have : Int.negSucc (Nat.sub (Nat.sub neg (Nat.add pos rad)) 1) =
            -(((neg - (pos + rad) - 1 : ℕ) : ℤ) + 1) := rfl
        rw [this]; omega
      rw [hsub]
      have hne : Nat.add (Nat.sub (Nat.sub neg (Nat.add pos rad)) 1) 1 = Nat.sub neg (Nat.add pos rad) := by
        change (neg - (pos + rad) - 1) + 1 = neg - (pos + rad); omega
      simp only [cdiv, hne]

theorem natUnbiasIv_spec {MA MB MAMB k1 d l pA pB rad : ℕ} (hd : 0 < d) {x : ℝ}
    (hmid : |x * (S : ℝ) * (d : ℝ) -
      (((l : ℤ) + ((k1 * MAMB : ℕ) : ℤ) - (MB : ℤ) * (pA : ℤ) - (MA : ℤ) * (pB : ℤ) : ℤ) : ℝ)| ≤ (rad : ℝ)) :
    InIv x (natUnbiasIv MA MB MAMB k1 d l pA pB rad) := by
  rw [natUnbiasIv_eq_fdiv_cdiv MA MB MAMB k1 d l pA pB rad]
  set mid : ℤ := (l : ℤ) + ((k1 * MAMB : ℕ) : ℤ) - (MB : ℤ) * (pA : ℤ) - (MA : ℤ) * (pB : ℤ)
  have h1 := abs_le.mp hmid
  have hlo : ((mid - (rad : ℤ) : ℤ) : ℝ) / (d : ℝ) ≤ (S : ℝ) * x := by
    rw [div_le_iff₀ (by exact_mod_cast hd : (0 : ℝ) < d)]; push_cast; linarith
  have hhi : (S : ℝ) * x ≤ ((mid + (rad : ℤ) : ℤ) : ℝ) / (d : ℝ) := by
    rw [le_div_iff₀ (by exact_mod_cast hd : (0 : ℝ) < d)]; push_cast; linarith
  exact ⟨(fdiv_le hd).trans hlo, hhi.trans (le_cdiv hd)⟩

theorem nat_biased_conv_unbias {n k : ℕ} (hk : k < n) {MA MB : ℕ}
    {mA mB : List ℕ} (ha : mA.length = n) (hb : mB.length = n) :
    ((natConvCoeff mA mB k : ℤ) + (((k + 1) * (MA * MB) : ℕ) : ℤ)
      - (MB : ℤ) * ((∑ i ∈ Finset.range (k + 1), mA.getD i 0 : ℕ) : ℤ)
      - (MA : ℤ) * ((∑ j ∈ Finset.range (k + 1), mB.getD j 0 : ℕ) : ℤ)) =
    ∑ i ∈ Finset.range (k + 1), ((mA.getD i 0 : ℤ) - (MA : ℤ)) * ((mB.getD (k - i) 0 : ℤ) - (MB : ℤ)) := by
  rw [natConvCoeff_prefix ha hb hk]
  have hrevB : ∑ i ∈ Finset.range (k + 1), (mB.getD (k - i) 0 : ℤ) =
      ∑ j ∈ Finset.range (k + 1), (mB.getD j 0 : ℤ) := by
    simpa using Finset.sum_range_reflect (fun j => (mB.getD j 0 : ℤ)) (k + 1)
  have hexp : ∑ i ∈ Finset.range (k + 1), ((mA.getD i 0 : ℤ) - (MA : ℤ)) * ((mB.getD (k - i) 0 : ℤ) - (MB : ℤ)) =
      ∑ i ∈ Finset.range (k + 1), ((mA.getD i 0 : ℤ) * (mB.getD (k - i) 0 : ℤ) - (MB : ℤ) * (mA.getD i 0 : ℤ) -
        (MA : ℤ) * (mB.getD (k - i) 0 : ℤ) + (MA : ℤ) * (MB : ℤ)) :=
    Finset.sum_congr rfl fun _ _ => by ring
  rw [hexp]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, hrevB]
  push_cast; ring

theorem nat_div_lo_shift {pos negR d Q : ℕ} (hd : 0 < d) (hge : negR ≤ pos + Q * d) :
    ((((pos + Q * d - negR) / d : ℕ) : ℝ) - (Q : ℝ)) ≤ (((pos : ℤ) - (negR : ℤ) : ℤ) : ℝ) / (d : ℝ) := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [le_div_iff₀ hdR]
  have h2 : (((pos + Q * d - negR) / d : ℕ) : ℝ) * (d : ℝ) ≤ ((pos + Q * d - negR : ℕ) : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self (pos + Q * d - negR) d
  have h3 : ((pos + Q * d - negR : ℕ) : ℝ) = (pos : ℝ) + (Q : ℝ) * (d : ℝ) - (negR : ℝ) := by
    rw [Nat.cast_sub hge]; push_cast; ring
  push_cast; linarith

theorem nat_div_hi_shift {posR neg d Q : ℕ} (hd : 0 < d) (hge : neg ≤ posR + Q * d) :
    (((posR : ℤ) - (neg : ℤ) : ℤ) : ℝ) / (d : ℝ) ≤
      ((((posR + Q * d - neg + (d - 1)) / d : ℕ) : ℝ) - (Q : ℝ)) := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [div_le_iff₀ hdR]
  have h2 : ((posR + Q * d - neg : ℕ) : ℝ) ≤ (((posR + Q * d - neg + (d - 1)) / d : ℕ) : ℝ) * (d : ℝ) := by
    exact_mod_cast nat_ceil_div_mul (posR + Q * d - neg) d hd
  have h3 : ((posR + Q * d - neg : ℕ) : ℝ) = (posR : ℝ) + (Q : ℝ) * (d : ℝ) - (neg : ℝ) := by
    rw [Nat.cast_sub hge]; push_cast; ring
  push_cast; linarith

theorem nat_pow_mul_lo {x p : ℝ} {aLo pLo : ℕ}
    (hx : (aLo : ℝ) / (S : ℝ) ≤ x) (hp : (pLo : ℝ) / (S : ℝ) ≤ p) :
    ((Nat.div (Nat.mul aLo pLo) S : ℕ) : ℝ) / (S : ℝ) ≤ x * p := by
  have ha0 : (0 : ℝ) ≤ (aLo : ℝ) / (S : ℝ) := by positivity
  have hp0 : (0 : ℝ) ≤ (pLo : ℝ) / (S : ℝ) := by positivity
  have h1 : ((Nat.div (Nat.mul aLo pLo) S : ℕ) : ℝ) ≤ ((aLo * pLo : ℕ) : ℝ) / (S : ℝ) := by
    change (((aLo * pLo) / S : ℕ) : ℝ) ≤ _; exact Nat.cast_div_le
  have h2 : ((Nat.div (Nat.mul aLo pLo) S : ℕ) : ℝ) / (S : ℝ) ≤ ((aLo : ℝ) / (S : ℝ)) * ((pLo : ℝ) / (S : ℝ)) := by
    rw [div_le_iff₀ Sr_pos]
    calc ((Nat.div (Nat.mul aLo pLo) S : ℕ) : ℝ) ≤ ((aLo * pLo : ℕ) : ℝ) / (S : ℝ) := h1
      _ = ((aLo : ℝ) / (S : ℝ)) * ((pLo : ℝ) / (S : ℝ)) * (S : ℝ) := by
          push_cast; field_simp [Sr_pos.ne']
  exact h2.trans (mul_le_mul hx hp hp0 (ha0.trans hx))

private lemma Sm1_eq_S_sub_one : Sm1 = S - 1 := by decide

theorem nat_pow_mul_hi {x p : ℝ} {aHi pHi : ℕ}
    (hx0 : 0 ≤ x) (hp0 : 0 ≤ p)
    (hx : x ≤ (aHi : ℝ) / (S : ℝ)) (hp : p ≤ (pHi : ℝ) / (S : ℝ)) :
    x * p ≤ ((Nat.div (Nat.add (Nat.mul aHi pHi) Sm1) S : ℕ) : ℝ) / (S : ℝ) := by
  have h1 : ((aHi * pHi : ℕ) : ℝ) ≤ (((aHi * pHi + (S - 1)) / S : ℕ) : ℝ) * (S : ℝ) := by
    exact_mod_cast nat_ceil_div_mul (aHi * pHi) S S_pos
  have h2 : ((aHi : ℝ) / (S : ℝ)) * ((pHi : ℝ) / (S : ℝ)) ≤
      ((Nat.div (Nat.add (Nat.mul aHi pHi) Sm1) S : ℕ) : ℝ) / (S : ℝ) := by
    change _ ≤ (((aHi * pHi + Sm1) / S : ℕ) : ℝ) / (S : ℝ)
    rw [Sm1_eq_S_sub_one, le_div_iff₀ Sr_pos]
    calc ((aHi : ℝ) / (S : ℝ)) * ((pHi : ℝ) / (S : ℝ)) * (S : ℝ) = ((aHi * pHi : ℕ) : ℝ) / (S : ℝ) := by
          push_cast; field_simp [Sr_pos.ne']
      _ ≤ (((aHi * pHi + (S - 1)) / S : ℕ) : ℝ) := by rw [div_le_iff₀ Sr_pos]; exact h1
  exact (mul_le_mul hx hp hp0 (hx0.trans hx)).trans h2

theorem mrPos_spec {yLo yHi M : ℕ} {v : ℝ}
    (hv1 : (yLo : ℝ) ≤ v) (hv2 : v ≤ (yHi : ℝ))
    (hbad : (mrPos M yLo yHi).1 = 0) :
    let r := mrPos M yLo yHi
    r.2.1 ≤ 2 * M ∧ r.2.2.1 ≤ M ∧ ((r.2.1 : ℤ) - (M : ℤ)).natAbs = r.2.2.2 ∧
    |v - (((r.2.1 : ℤ) - (M : ℤ) : ℤ) : ℝ)| ≤ (r.2.2.1 : ℝ) := by
  delta mrPos at hbad ⊢; dsimp only at hbad ⊢
  set mid := Nat.div (Nat.add yLo yHi) 2
  set rad := Nat.sub yHi mid
  have hle : yLo ≤ yHi := by exact_mod_cast (hv1.trans hv2)
  have hm_le : mid ≤ M := by have := nat_add_eq_zero_left hbad; change mid - M = 0 at this; omega
  have hr_le : rad ≤ M := by have := nat_add_eq_zero_right hbad; change rad - M = 0 at this; omega
  have hmid_eq : ((Nat.add M mid : ℕ) : ℤ) - (M : ℤ) = (mid : ℤ) := by change ((M + mid : ℕ) : ℤ) - _ = _; omega
  have hmid_def : mid = (yLo + yHi) / 2 := rfl
  have hrad_def : rad = yHi - mid := rfl
  refine ⟨by change M + mid ≤ 2 * M; omega, hr_le, by rw [hmid_eq]; rfl, ?_⟩
  rw [hmid_eq, abs_le]
  have h1 : (mid : ℝ) + (rad : ℝ) = (yHi : ℝ) := by exact_mod_cast (show mid + rad = yHi by omega)
  have h2 : (mid : ℝ) ≤ (yLo : ℝ) + (rad : ℝ) := by exact_mod_cast (show mid ≤ yLo + rad by omega)
  push_cast; constructor <;> linarith

theorem mrNeg_spec {yLo yHi M : ℕ} {v : ℝ}
    (hv1 : -(yHi : ℝ) ≤ v) (hv2 : v ≤ -(yLo : ℝ))
    (hbad : (mrNeg M yLo yHi).1 = 0) :
    let r := mrNeg M yLo yHi
    r.2.1 ≤ 2 * M ∧ r.2.2.1 ≤ M ∧ ((r.2.1 : ℤ) - (M : ℤ)).natAbs = r.2.2.2 ∧
    |v - (((r.2.1 : ℤ) - (M : ℤ) : ℤ) : ℝ)| ≤ (r.2.2.1 : ℝ) := by
  delta mrNeg at hbad ⊢; dsimp only at hbad ⊢
  set magMid := Nat.div (Nat.add (Nat.add yLo yHi) 1) 2
  set rad := Nat.sub magMid yLo
  have hle : yLo ≤ yHi := by
    have : (yLo : ℝ) ≤ (yHi : ℝ) := by linarith
    exact_mod_cast this
  have hm_le : magMid ≤ M := by have := nat_add_eq_zero_left hbad; change magMid - M = 0 at this; omega
  have hr_le : rad ≤ M := by have := nat_add_eq_zero_right hbad; change rad - M = 0 at this; omega
  have hmid_eq : ((Nat.sub M magMid : ℕ) : ℤ) - (M : ℤ) = -(magMid : ℤ) := by change ((M - magMid : ℕ) : ℤ) - _ = _; omega
  have hmid_def : magMid = (yLo + yHi + 1) / 2 := rfl
  have hrad_def : rad = magMid - yLo := rfl
  refine ⟨by change M - magMid ≤ 2 * M; omega, hr_le, by rw [hmid_eq, Int.natAbs_neg]; rfl, ?_⟩
  rw [hmid_eq, abs_le]
  have h1 : (yLo : ℝ) + (rad : ℝ) = (magMid : ℝ) := by exact_mod_cast (show yLo + rad = magMid by omega)
  have h2 : (yHi : ℝ) ≤ (magMid : ℝ) + (rad : ℝ) := by exact_mod_cast (show yHi ≤ magMid + rad by omega)
  push_cast; constructor <;> linarith

theorem mrStraddle_spec {nH pH M : ℕ} {v : ℝ}
    (hv1 : -(nH : ℝ) ≤ v) (hv2 : v ≤ (pH : ℝ))
    (hbad : (mrStraddle M nH pH).1 = 0) :
    let r := mrStraddle M nH pH
    r.2.1 ≤ 2 * M ∧ r.2.2.1 ≤ M ∧ ((r.2.1 : ℤ) - (M : ℤ)).natAbs = r.2.2.2 ∧
    |v - (((r.2.1 : ℤ) - (M : ℤ) : ℤ) : ℝ)| ≤ (r.2.2.1 : ℝ) := by
  delta mrStraddle at hbad ⊢
  cases hle : Nat.ble nH pH with
  | true =>
    rw [hle] at hbad; dsimp only at hbad ⊢
    have hnp : nH ≤ pH := Nat.ble_eq.mp hle
    set mid := Nat.div (Nat.sub pH nH) 2
    set rad := Nat.sub pH mid
    have hm_le : mid ≤ M := by have := nat_add_eq_zero_left hbad; change mid - M = 0 at this; omega
    have hr_le : rad ≤ M := by have := nat_add_eq_zero_right hbad; change rad - M = 0 at this; omega
    have hmeq : ((Nat.add M mid : ℕ) : ℤ) - (M : ℤ) = (mid : ℤ) := by change ((M + mid : ℕ) : ℤ) - _ = _; omega
    have hmid_d : mid = (pH - nH) / 2 := rfl
    have hrad_d : rad = pH - mid := rfl
    refine ⟨by change M + mid ≤ 2 * M; omega, hr_le, by rw [hmeq]; rfl, ?_⟩
    rw [hmeq, abs_le]
    have h1 : (mid : ℝ) + (rad : ℝ) = (pH : ℝ) := by exact_mod_cast (show mid + rad = pH by omega)
    have h2 : (nH : ℝ) + (mid : ℝ) ≤ (rad : ℝ) := by exact_mod_cast (show nH + mid ≤ rad by omega)
    push_cast; constructor <;> linarith
  | false =>
    rw [hle] at hbad; dsimp only at hbad ⊢
    have hpn : pH < nH := by
      by_contra hc; have := Nat.ble_eq.mpr (Nat.le_of_not_lt hc); rw [hle] at this; cases this
    set magMid := Nat.div (Nat.add (Nat.sub nH pH) 1) 2
    set rad := Nat.add pH magMid
    have hm_le : magMid ≤ M := by have := nat_add_eq_zero_left hbad; change magMid - M = 0 at this; omega
    have hr_le : rad ≤ M := by have := nat_add_eq_zero_right hbad; change rad - M = 0 at this; omega
    have hmeq : ((Nat.sub M magMid : ℕ) : ℤ) - (M : ℤ) = -(magMid : ℤ) := by change ((M - magMid : ℕ) : ℤ) - _ = _; omega
    have hmid_d : magMid = (nH - pH + 1) / 2 := rfl
    have hrad_d : rad = pH + magMid := rfl
    refine ⟨by change M - magMid ≤ 2 * M; omega, hr_le, by rw [hmeq, Int.natAbs_neg]; rfl, ?_⟩
    rw [hmeq, abs_le]
    have h1 : (pH : ℝ) + (magMid : ℝ) = (rad : ℝ) := by exact_mod_cast (show pH + magMid = rad by rfl)
    have h2 : (nH : ℝ) ≤ (magMid : ℝ) + (rad : ℝ) := by exact_mod_cast (show nH ≤ magMid + rad by omega)
    push_cast; constructor <;> linarith

private lemma iv_mul_nat_bounds_ofNat {a b pLo pHi c : ℕ} {vx p : ℝ}
    (hx1 : ((Int.ofNat a : ℤ) : ℝ) ≤ (S : ℝ) * vx) (hx2 : (S : ℝ) * vx ≤ ((Int.ofNat b : ℤ) : ℝ))
    (hp0 : 0 ≤ p) (hpLo : (pLo : ℝ) / (S : ℝ) ≤ p) (hpHi : p ≤ (pHi : ℝ) / (S : ℝ)) :
    ((Nat.mul (Nat.div (Nat.mul a pLo) S) c : ℕ) : ℝ) ≤ vx * p * (c : ℝ) * (S : ℝ) ∧
    vx * p * (c : ℝ) * (S : ℝ) ≤ ((Nat.mul (Nat.div (Nat.add (Nat.mul b pHi) Sm1) S) c : ℕ) : ℝ) := by
  have haR : (a : ℝ) ≤ (S : ℝ) * vx := hx1
  have hbR : (S : ℝ) * vx ≤ (b : ℝ) := hx2
  have h0 : 0 ≤ vx := by
    have : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
    nlinarith [Sr_pos]
  have h1 := nat_pow_mul_lo (by rw [div_le_iff₀ Sr_pos, mul_comm]; exact haR) hpLo
  have h2 := nat_pow_mul_hi h0 hp0 (by rw [le_div_iff₀ Sr_pos, mul_comm]; exact hbR) hpHi
  have hc0 : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
  have hrew : vx * p * (S : ℝ) * (c : ℝ) = vx * p * (c : ℝ) * (S : ℝ) := by ring
  constructor
  · have h1' : ((Nat.div (Nat.mul a pLo) S : ℕ) : ℝ) ≤ vx * p * (S : ℝ) := (div_le_iff₀ Sr_pos).mp h1
    have hmul := mul_le_mul_of_nonneg_right h1' hc0
    change (((Nat.div (Nat.mul a pLo) S) * c : ℕ) : ℝ) ≤ _; push_cast; linarith
  · have h2' : vx * p * (S : ℝ) ≤ ((Nat.div (Nat.add (Nat.mul b pHi) Sm1) S : ℕ) : ℝ) := (le_div_iff₀ Sr_pos).mp h2
    have hmul := mul_le_mul_of_nonneg_right h2' hc0
    change _ ≤ (((Nat.div (Nat.add (Nat.mul b pHi) Sm1) S) * c : ℕ) : ℝ); push_cast; linarith

private lemma iv_mul_nat_bounds_negSucc {a b pLo pHi c : ℕ} {vx p : ℝ}
    (hx1 : ((Int.negSucc a : ℤ) : ℝ) ≤ (S : ℝ) * vx) (hx2 : (S : ℝ) * vx ≤ ((Int.negSucc b : ℤ) : ℝ))
    (hp0 : 0 ≤ p) (hpLo : (pLo : ℝ) / (S : ℝ) ≤ p) (hpHi : p ≤ (pHi : ℝ) / (S : ℝ)) :
    ((Nat.mul (Nat.div (Nat.mul (Nat.add b 1) pLo) S) c : ℕ) : ℝ) ≤ (-vx) * p * (c : ℝ) * (S : ℝ) ∧
    (-vx) * p * (c : ℝ) * (S : ℝ) ≤ ((Nat.mul (Nat.div (Nat.add (Nat.mul (Nat.add a 1) pHi) Sm1) S) c : ℕ) : ℝ) := by
  have haR : -((Nat.add a 1 : ℕ) : ℝ) ≤ (S : ℝ) * vx := by rw [← int_cast_negSucc_eq]; exact hx1
  have hbR : (S : ℝ) * vx ≤ -((Nat.add b 1 : ℕ) : ℝ) := by rw [← int_cast_negSucc_eq]; exact hx2
  exact iv_mul_nat_bounds_ofNat (a := Nat.add b 1) (b := Nat.add a 1) (vx := -vx)
    (by rw [int_cast_ofNat_eq]; linarith)
    (by rw [int_cast_ofNat_eq]; linarith) hp0 hpLo hpHi

private lemma iv_mul_nat_bounds_straddle {a b pHi c : ℕ} {vx p : ℝ}
    (hx1 : ((Int.negSucc a : ℤ) : ℝ) ≤ (S : ℝ) * vx) (hx2 : (S : ℝ) * vx ≤ ((Int.ofNat b : ℤ) : ℝ))
    (hp0 : 0 ≤ p) (hpHi : p ≤ (pHi : ℝ) / (S : ℝ)) :
    -((Nat.mul (Nat.div (Nat.add (Nat.mul (Nat.add a 1) pHi) Sm1) S) c : ℕ) : ℝ) ≤ vx * p * (c : ℝ) * (S : ℝ) ∧
    vx * p * (c : ℝ) * (S : ℝ) ≤ ((Nat.mul (Nat.div (Nat.add (Nat.mul b pHi) Sm1) S) c : ℕ) : ℝ) := by
  have haR : -((Nat.add a 1 : ℕ) : ℝ) ≤ (S : ℝ) * vx := by rw [← int_cast_negSucc_eq]; exact hx1
  have hbR : (S : ℝ) * vx ≤ (b : ℝ) := hx2
  have hc0 : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
  constructor
  · rcases le_or_gt 0 vx with h0 | h0
    · have : (0 : ℝ) ≤ vx * p * (c : ℝ) * (S : ℝ) := by positivity
      have : (0 : ℝ) ≤ ((Nat.mul (Nat.div (Nat.add (Nat.mul (Nat.add a 1) pHi) Sm1) S) c : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    · have hnegx : -vx ≤ ((Nat.add a 1 : ℕ) : ℝ) / (S : ℝ) := by
        rw [le_div_iff₀ Sr_pos]
        have hring : (-vx) * (S : ℝ) = -((S : ℝ) * vx) := by ring
        linarith
      have h2 := nat_pow_mul_hi (by linarith : 0 ≤ -vx) hp0 hnegx hpHi
      have h2' : (-vx) * p * (S : ℝ) ≤ ((Nat.div (Nat.add (Nat.mul (Nat.add a 1) pHi) Sm1) S : ℕ) : ℝ) := (le_div_iff₀ Sr_pos).mp h2
      have hmul := mul_le_mul_of_nonneg_right h2' hc0
      have hrew : (-vx) * p * (S : ℝ) * (c : ℝ) = -(vx * p * (c : ℝ) * (S : ℝ)) := by ring
      change -((((Nat.div (Nat.add (Nat.mul (Nat.add a 1) pHi) Sm1) S) * c : ℕ) : ℝ)) ≤ _; push_cast; linarith
  · rcases le_or_gt 0 vx with h0 | h0
    · have h2 := nat_pow_mul_hi h0 hp0 (by rw [le_div_iff₀ Sr_pos, mul_comm]; exact hbR) hpHi
      have h2' : vx * p * (S : ℝ) ≤ ((Nat.div (Nat.add (Nat.mul b pHi) Sm1) S : ℕ) : ℝ) := (le_div_iff₀ Sr_pos).mp h2
      have hmul := mul_le_mul_of_nonneg_right h2' hc0
      have hrew : vx * p * (S : ℝ) * (c : ℝ) = vx * p * (c : ℝ) * (S : ℝ) := by ring
      change _ ≤ ((((Nat.div (Nat.add (Nat.mul b pHi) Sm1) S) * c : ℕ) : ℝ)); push_cast; linarith
    · have hvp : vx * p ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h0.le hp0
      have hvpc : vx * p * (c : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hvp hc0
      have hvpcs : vx * p * (c : ℝ) * (S : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hvpc Sr_pos.le
      have : (0 : ℝ) ≤ ((Nat.mul (Nat.div (Nat.add (Nat.mul b pHi) Sm1) S) c : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith

theorem ivMulNatPosMR_spec {M c pLo pHi : ℕ} {x : Iv} {vx p : ℝ}
    (hvx : InIv vx x) (hp0 : 0 ≤ p)
    (hpLo : (pLo : ℝ) / (S : ℝ) ≤ p) (hpHi : p ≤ (pHi : ℝ) / (S : ℝ))
    (hbad : (ivMulNatPosMR M c pLo pHi x).1 = 0) :
    let r := ivMulNatPosMR M c pLo pHi x
    r.2.1 ≤ 2 * M ∧ r.2.2.1 ≤ M ∧ ((r.2.1 : ℤ) - (M : ℤ)).natAbs = r.2.2.2 ∧
    |vx * p * (c : ℝ) * (S : ℝ) - (((r.2.1 : ℤ) - (M : ℤ) : ℤ) : ℝ)| ≤ (r.2.2.1 : ℝ) := by
  rcases x with ⟨x1, x2⟩; obtain ⟨hx1, hx2⟩ := hvx; dsimp only at hx1 hx2
  cases x1 with
  | ofNat a =>
    cases x2 with
    | ofNat b =>
      obtain ⟨hv1, hv2⟩ := iv_mul_nat_bounds_ofNat hx1 hx2 hp0 hpLo hpHi
      exact mrPos_spec hv1 hv2 (nat_add_eq_zero_right hbad)
    | negSucc b => exact absurd hbad Nat.one_ne_zero
  | negSucc a =>
    cases x2 with
    | negSucc b =>
      obtain ⟨hv1, hv2⟩ := iv_mul_nat_bounds_negSucc hx1 hx2 hp0 hpLo hpHi
      have hrew : (-vx) * p * (c : ℝ) * (S : ℝ) = -(vx * p * (c : ℝ) * (S : ℝ)) := by ring
      rw [hrew] at hv1 hv2
      exact mrNeg_spec (neg_le.mp hv2) (le_neg.mp hv1) (nat_add_eq_zero_right hbad)
    | ofNat b =>
      obtain ⟨hv1, hv2⟩ := iv_mul_nat_bounds_straddle hx1 hx2 hp0 hpHi
      exact mrStraddle_spec hv1 hv2 hbad

theorem ivMulNatNegMR_spec {M c pLo pHi : ℕ} {x : Iv} {vx p : ℝ}
    (hvx : InIv vx x) (hp0 : 0 ≤ p)
    (hpLo : (pLo : ℝ) / (S : ℝ) ≤ p) (hpHi : p ≤ (pHi : ℝ) / (S : ℝ))
    (hbad : (ivMulNatNegMR M c pLo pHi x).1 = 0) :
    let r := ivMulNatNegMR M c pLo pHi x
    r.2.1 ≤ 2 * M ∧ r.2.2.1 ≤ M ∧ ((r.2.1 : ℤ) - (M : ℤ)).natAbs = r.2.2.2 ∧
    |vx * (-p) * (c : ℝ) * (S : ℝ) - (((r.2.1 : ℤ) - (M : ℤ) : ℤ) : ℝ)| ≤ (r.2.2.1 : ℝ) := by
  rcases x with ⟨x1, x2⟩; obtain ⟨hx1, hx2⟩ := hvx; dsimp only at hx1 hx2
  have hneg1 : vx * (-p) * (c : ℝ) * (S : ℝ) = -(vx * p * (c : ℝ) * (S : ℝ)) := by ring
  have hneg2 : vx * (-p) * (c : ℝ) * (S : ℝ) = (-vx) * p * (c : ℝ) * (S : ℝ) := by ring
  cases x1 with
  | ofNat a =>
    cases x2 with
    | ofNat b =>
      obtain ⟨hv1, hv2⟩ := iv_mul_nat_bounds_ofNat hx1 hx2 hp0 hpLo hpHi
      rw [hneg1]
      exact mrNeg_spec (neg_le_neg hv2) (neg_le_neg hv1) (nat_add_eq_zero_right hbad)
    | negSucc b => exact absurd hbad Nat.one_ne_zero
  | negSucc a =>
    cases x2 with
    | negSucc b =>
      obtain ⟨hv1, hv2⟩ := iv_mul_nat_bounds_negSucc hx1 hx2 hp0 hpLo hpHi
      rw [hneg2]
      exact mrPos_spec hv1 hv2 (nat_add_eq_zero_right hbad)
    | ofNat b =>
      obtain ⟨hv1, hv2⟩ := iv_mul_nat_bounds_straddle hx1 hx2 hp0 hpHi
      rw [hneg1]
      exact mrStraddle_spec (neg_le_neg hv2) (neg_le.mp hv1) hbad

theorem ivMulNatMR_spec {M c pLo pHi : ℕ} {neg : Bool} {x : Iv} {vx p : ℝ}
    (hvx : InIv vx x) (hp0 : 0 ≤ p)
    (hpLo : (pLo : ℝ) / (S : ℝ) ≤ p) (hpHi : p ≤ (pHi : ℝ) / (S : ℝ))
    (hbad : (ivMulNatMR M c pLo pHi neg x).1 = 0) :
    let r := ivMulNatMR M c pLo pHi neg x
    let ps : ℝ := if neg then -p else p
    r.2.1 ≤ 2 * M ∧ r.2.2.1 ≤ M ∧ ((r.2.1 : ℤ) - (M : ℤ)).natAbs = r.2.2.2 ∧
    |vx * ps * (c : ℝ) * (S : ℝ) - (((r.2.1 : ℤ) - (M : ℤ) : ℤ) : ℝ)| ≤ (r.2.2.1 : ℝ) := by
  cases neg with
  | false => exact ivMulNatPosMR_spec hvx hp0 hpLo hpHi hbad
  | true => exact ivMulNatNegMR_spec hvx hp0 hpLo hpHi hbad

theorem natIvPosMR_spec {M c pLo pHi : ℕ} {p : ℝ}
    (hpLo : (pLo : ℝ) / (S : ℝ) ≤ p) (hpHi : p ≤ (pHi : ℝ) / (S : ℝ))
    (hbad : (natIvPosMR M c pLo pHi).1 = 0) :
    let r := natIvPosMR M c pLo pHi
    r.2.1 ≤ 2 * M ∧ r.2.2.1 ≤ M ∧ ((r.2.1 : ℤ) - (M : ℤ)).natAbs = r.2.2.2 ∧
    |p * (c : ℝ) * (S : ℝ) - (((r.2.1 : ℤ) - (M : ℤ) : ℤ) : ℝ)| ≤ (r.2.2.1 : ℝ) := by
  have hc0 : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
  have hrew : p * (S : ℝ) * (c : ℝ) = p * (c : ℝ) * (S : ℝ) := by ring
  have hv1 : ((Nat.mul pLo c : ℕ) : ℝ) ≤ p * (c : ℝ) * (S : ℝ) := by
    have := mul_le_mul_of_nonneg_right ((div_le_iff₀ Sr_pos).mp hpLo) hc0
    change ((pLo * c : ℕ) : ℝ) ≤ _; push_cast; linarith
  have hv2 : p * (c : ℝ) * (S : ℝ) ≤ ((Nat.mul pHi c : ℕ) : ℝ) := by
    have := mul_le_mul_of_nonneg_right ((le_div_iff₀ Sr_pos).mp hpHi) hc0
    change _ ≤ ((pHi * c : ℕ) : ℝ); push_cast; linarith
  exact mrPos_spec hv1 hv2 (nat_add_eq_zero_right hbad)

theorem natIvNegMR_spec {M c pLo pHi : ℕ} {p : ℝ}
    (hpLo : (pLo : ℝ) / (S : ℝ) ≤ p) (hpHi : p ≤ (pHi : ℝ) / (S : ℝ))
    (hbad : (natIvNegMR M c pLo pHi).1 = 0) :
    let r := natIvNegMR M c pLo pHi
    r.2.1 ≤ 2 * M ∧ r.2.2.1 ≤ M ∧ ((r.2.1 : ℤ) - (M : ℤ)).natAbs = r.2.2.2 ∧
    |(-p) * (c : ℝ) * (S : ℝ) - (((r.2.1 : ℤ) - (M : ℤ) : ℤ) : ℝ)| ≤ (r.2.2.1 : ℝ) := by
  have hc0 : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
  have hrew : p * (S : ℝ) * (c : ℝ) = -((-p) * (c : ℝ) * (S : ℝ)) := by ring
  have hv1 : ((Nat.mul pLo c : ℕ) : ℝ) ≤ p * (S : ℝ) * (c : ℝ) := by
    have := mul_le_mul_of_nonneg_right ((div_le_iff₀ Sr_pos).mp hpLo) hc0
    change ((pLo * c : ℕ) : ℝ) ≤ _; push_cast; linarith
  have hv2 : p * (S : ℝ) * (c : ℝ) ≤ ((Nat.mul pHi c : ℕ) : ℝ) := by
    have := mul_le_mul_of_nonneg_right ((le_div_iff₀ Sr_pos).mp hpHi) hc0
    change _ ≤ ((pHi * c : ℕ) : ℝ); push_cast; linarith
  rw [hrew] at hv1 hv2
  exact mrNeg_spec (neg_le.mp hv2) (le_neg.mp hv1) (nat_add_eq_zero_right hbad)

theorem natIvMR_spec {M c pLo pHi : ℕ} {neg : Bool} {p : ℝ}
    (hpLo : (pLo : ℝ) / (S : ℝ) ≤ p) (hpHi : p ≤ (pHi : ℝ) / (S : ℝ))
    (hbad : (natIvMR M c pLo pHi neg).1 = 0) :
    let r := natIvMR M c pLo pHi neg
    let ps : ℝ := if neg then -p else p
    r.2.1 ≤ 2 * M ∧ r.2.2.1 ≤ M ∧ ((r.2.1 : ℤ) - (M : ℤ)).natAbs = r.2.2.2 ∧
    |ps * (c : ℝ) * (S : ℝ) - (((r.2.1 : ℤ) - (M : ℤ) : ℤ) : ℝ)| ≤ (r.2.2.1 : ℝ) := by
  cases neg with
  | false => exact natIvPosMR_spec hpLo hpHi hbad
  | true => exact natIvNegMR_spec hpLo hpHi hbad

theorem ivDivPowMulMR_spec {M divPow2 c : ℕ} (hd : 0 < divPow2) {x : Iv} {vx : ℝ}
    (hvx : InIv vx x) (hbad : (ivDivPowMulMR M divPow2 c x).1 = 0) :
    let r := ivDivPowMulMR M divPow2 c x
    r.2.1 ≤ 2 * M ∧ r.2.2 ≤ M ∧
    |vx / (divPow2 : ℝ) * (c : ℝ) * (S : ℝ) - (((r.2.1 : ℤ) - (M : ℤ) : ℤ) : ℝ)| ≤ (r.2.2 : ℝ) := by
  have hdR : (0 : ℝ) < (divPow2 : ℝ) := by exact_mod_cast hd
  have hc0 : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
  have hdiv_lo : ∀ n : ℕ, ((n / divPow2 : ℕ) : ℝ) ≤ (n : ℝ) / (divPow2 : ℝ) := fun _ => Nat.cast_div_le
  have hdiv_hi : ∀ n : ℕ, (n : ℝ) / (divPow2 : ℝ) ≤ (((n + (divPow2 - 1)) / divPow2 : ℕ) : ℝ) := fun n => by
    rw [div_le_iff₀ hdR]; exact_mod_cast nat_ceil_div_mul n divPow2 hd
  have hdiv_neg_lo : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) / (divPow2 : ℝ) ≤ (((n / divPow2 + 1 : ℕ) : ℝ)) := fun n => by
    rw [div_le_iff₀ hdR]; exact_mod_cast nat_div_succ_mul n divPow2 hd
  rcases x with ⟨x1, x2⟩; obtain ⟨hx1, hx2⟩ := hvx; dsimp only at hx1 hx2
  have hrew : vx / (divPow2 : ℝ) * (c : ℝ) * (S : ℝ) = ((S : ℝ) * vx / (divPow2 : ℝ)) * (c : ℝ) := by ring
  rw [hrew]
  cases x1 with
  | ofNat a =>
    cases x2 with
    | ofNat b =>
      have hv1 : ((Nat.mul (Nat.div a divPow2) c : ℕ) : ℝ) ≤ ((S : ℝ) * vx / (divPow2 : ℝ)) * (c : ℝ) := by
        have h1 : ((a / divPow2 : ℕ) : ℝ) ≤ (S : ℝ) * vx / (divPow2 : ℝ) :=
          (hdiv_lo a).trans (div_le_div_of_nonneg_right hx1 hdR.le)
        change (((a / divPow2) * c : ℕ) : ℝ) ≤ _; push_cast; exact mul_le_mul_of_nonneg_right h1 hc0
      have hv2 : ((S : ℝ) * vx / (divPow2 : ℝ)) * (c : ℝ) ≤ ((Nat.mul (Nat.div (Nat.add b (Nat.sub divPow2 1)) divPow2) c : ℕ) : ℝ) := by
        have h2 : (S : ℝ) * vx / (divPow2 : ℝ) ≤ (((b + (divPow2 - 1)) / divPow2 : ℕ) : ℝ) :=
          (div_le_div_of_nonneg_right hx2 hdR.le).trans (hdiv_hi b)
        change _ ≤ ((((b + (divPow2 - 1)) / divPow2) * c : ℕ) : ℝ); push_cast; exact mul_le_mul_of_nonneg_right h2 hc0
      obtain ⟨h1, h2, _, h4⟩ := mrPos_spec hv1 hv2 (nat_add_eq_zero_right hbad)
      exact ⟨h1, h2, h4⟩
    | negSucc b => exact absurd hbad Nat.one_ne_zero
  | negSucc a =>
    cases x2 with
    | negSucc b =>
      have haR : -((a + 1 : ℕ) : ℝ) ≤ (S : ℝ) * vx := by rw [← int_cast_negSucc_eq]; exact hx1
      have hbR : (S : ℝ) * vx ≤ -((b + 1 : ℕ) : ℝ) := by rw [← int_cast_negSucc_eq]; exact hx2
      have hv1 : -((Nat.mul (Nat.add (Nat.div a divPow2) 1) c : ℕ) : ℝ) ≤ ((S : ℝ) * vx / (divPow2 : ℝ)) * (c : ℝ) := by
        have h1 : -(((a / divPow2 + 1 : ℕ) : ℝ)) ≤ (S : ℝ) * vx / (divPow2 : ℝ) := by
          have := hdiv_neg_lo a; have hdiv := div_le_div_of_nonneg_right haR hdR.le
          rw [neg_div] at hdiv; linarith
        have hmul := mul_le_mul_of_nonneg_right h1 hc0
        have : -(((a / divPow2 + 1 : ℕ) : ℝ)) * (c : ℝ) = -((((a / divPow2 + 1) * c : ℕ) : ℝ)) := by push_cast; ring
        change -((((a / divPow2 + 1) * c : ℕ) : ℝ)) ≤ _; linarith
      have hv2 : ((S : ℝ) * vx / (divPow2 : ℝ)) * (c : ℝ) ≤ -((Nat.mul (Nat.div (Nat.add b 1) divPow2) c : ℕ) : ℝ) := by
        have h2 : (S : ℝ) * vx / (divPow2 : ℝ) ≤ -((((b + 1) / divPow2 : ℕ) : ℝ)) := by
          have := hdiv_lo (b + 1); have hdiv := div_le_div_of_nonneg_right hbR hdR.le
          rw [neg_div] at hdiv; linarith
        have hmul := mul_le_mul_of_nonneg_right h2 hc0
        have : -((((b + 1) / divPow2 : ℕ) : ℝ)) * (c : ℝ) = -(((((b + 1) / divPow2) * c : ℕ) : ℝ)) := by push_cast; ring
        change _ ≤ -(((((b + 1) / divPow2) * c : ℕ) : ℝ)); linarith
      obtain ⟨h1, h2, _, h4⟩ := mrNeg_spec hv1 hv2 (nat_add_eq_zero_right hbad)
      exact ⟨h1, h2, h4⟩
    | ofNat b =>
      have haR : -((a + 1 : ℕ) : ℝ) ≤ (S : ℝ) * vx := by rw [← int_cast_negSucc_eq]; exact hx1
      have hv1 : -((Nat.mul (Nat.add (Nat.div a divPow2) 1) c : ℕ) : ℝ) ≤ ((S : ℝ) * vx / (divPow2 : ℝ)) * (c : ℝ) := by
        have h1 : -(((a / divPow2 + 1 : ℕ) : ℝ)) ≤ (S : ℝ) * vx / (divPow2 : ℝ) := by
          have := hdiv_neg_lo a; have hdiv := div_le_div_of_nonneg_right haR hdR.le
          rw [neg_div] at hdiv; linarith
        have hmul := mul_le_mul_of_nonneg_right h1 hc0
        have : -(((a / divPow2 + 1 : ℕ) : ℝ)) * (c : ℝ) = -((((a / divPow2 + 1) * c : ℕ) : ℝ)) := by push_cast; ring
        change -((((a / divPow2 + 1) * c : ℕ) : ℝ)) ≤ _; linarith
      have hv2 : ((S : ℝ) * vx / (divPow2 : ℝ)) * (c : ℝ) ≤ ((Nat.mul (Nat.div (Nat.add b (Nat.sub divPow2 1)) divPow2) c : ℕ) : ℝ) := by
        have h2 : (S : ℝ) * vx / (divPow2 : ℝ) ≤ (((b + (divPow2 - 1)) / divPow2 : ℕ) : ℝ) :=
          (div_le_div_of_nonneg_right hx2 hdR.le).trans (hdiv_hi b)
        change _ ≤ ((((b + (divPow2 - 1)) / divPow2) * c : ℕ) : ℝ); push_cast; exact mul_le_mul_of_nonneg_right h2 hc0
      obtain ⟨h1, h2, _, h4⟩ := mrStraddle_spec hv1 hv2 hbad
      exact ⟨h1, h2, h4⟩

theorem ivMulSignedNat1_spec {pLo pHi : ℕ} {neg : Bool} {x : Iv} {vx p : ℝ}
    (hvx : InIv vx x) (hp0 : 0 ≤ p)
    (hpLo : (pLo : ℝ) / (S : ℝ) ≤ p) (hpHi : p ≤ (pHi : ℝ) / (S : ℝ)) :
    InIv ((if neg then -p else p) * vx) (ivMulSignedNat1 pLo pHi neg x) := by
  rcases x with ⟨x1, x2⟩; obtain ⟨hx1, hx2⟩ := hvx; dsimp only at hx1 hx2
  have hrP : (S : ℝ) * (p * vx) = vx * p * (1 : ℕ) * (S : ℝ) := by push_cast; ring
  have hrN : (S : ℝ) * (-p * vx) = -(vx * p * (1 : ℕ) * (S : ℝ)) := by push_cast; ring
  have hrNP : (S : ℝ) * (-p * vx) = (-vx) * p * (1 : ℕ) * (S : ℝ) := by push_cast; ring
  have hrPN : (S : ℝ) * (p * vx) = -((-vx) * p * (1 : ℕ) * (S : ℝ)) := by push_cast; ring
  cases x1 with
  | ofNat a =>
    cases x2 with
    | ofNat b =>
      delta ivMulSignedNat1; dsimp only
      obtain ⟨hv1, hv2⟩ := iv_mul_nat_bounds_ofNat (c := 1) hx1 hx2 hp0 hpLo hpHi
      rw [nat_mul_one_cast] at hv1 hv2
      cases neg with
      | false =>
        dsimp only [InIv]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [int_cast_ofNat_eq, int_cast_ofNat_eq]; constructor <;> linarith
      | true =>
        dsimp only [InIv]; simp only [↓reduceIte]
        rw [int_cast_negOfNat, int_cast_negOfNat]; constructor <;> linarith
    | negSucc b =>
      rw [int_cast_ofNat_eq] at hx1; rw [int_cast_negSucc_eq] at hx2
      have : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
      have : (0 : ℝ) < ((Nat.add b 1 : ℕ) : ℝ) := by change (0 : ℝ) < ((b + 1 : ℕ) : ℝ); positivity
      linarith
  | negSucc a =>
    cases x2 with
    | negSucc b =>
      delta ivMulSignedNat1; dsimp only
      obtain ⟨hv1, hv2⟩ := iv_mul_nat_bounds_negSucc (c := 1) hx1 hx2 hp0 hpLo hpHi
      rw [nat_mul_one_cast] at hv1 hv2
      cases neg with
      | false =>
        dsimp only [InIv]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [int_cast_negOfNat, int_cast_negOfNat]; constructor <;> linarith
      | true =>
        dsimp only [InIv]; simp only [↓reduceIte]
        rw [int_cast_ofNat_eq, int_cast_ofNat_eq]; constructor <;> linarith
    | ofNat b =>
      delta ivMulSignedNat1; dsimp only
      obtain ⟨hv1, hv2⟩ := iv_mul_nat_bounds_straddle (c := 1) hx1 hx2 hp0 hpHi
      rw [nat_mul_one_cast] at hv1 hv2
      cases neg with
      | false =>
        dsimp only [InIv]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [int_cast_negOfNat, int_cast_ofNat_eq]; constructor <;> linarith
      | true =>
        dsimp only [InIv]; simp only [↓reduceIte]
        rw [int_cast_negOfNat, int_cast_ofNat_eq]; constructor <;> linarith

theorem ivMulSignedNat2_spec {pLo pHi : ℕ} {neg : Bool} {x : Iv} {vx p : ℝ}
    (hvx : InIv vx x) (hp0 : 0 ≤ p)
    (hpLo : (pLo : ℝ) / (S : ℝ) ≤ p) (hpHi : p ≤ (pHi : ℝ) / (S : ℝ)) :
    InIv (2 * (if neg then -p else p) * vx) (ivMulSignedNat2 pLo pHi neg x) := by
  rcases x with ⟨x1, x2⟩; obtain ⟨hx1, hx2⟩ := hvx; dsimp only at hx1 hx2
  have hrP : (S : ℝ) * (2 * p * vx) = 2 * (vx * p * (1 : ℕ) * (S : ℝ)) := by push_cast; ring
  have hrN : (S : ℝ) * (2 * -p * vx) = -(2 * (vx * p * (1 : ℕ) * (S : ℝ))) := by push_cast; ring
  have hrNP : (S : ℝ) * (2 * -p * vx) = 2 * ((-vx) * p * (1 : ℕ) * (S : ℝ)) := by push_cast; ring
  have hrPN : (S : ℝ) * (2 * p * vx) = -(2 * ((-vx) * p * (1 : ℕ) * (S : ℝ))) := by push_cast; ring
  cases x1 with
  | ofNat a =>
    cases x2 with
    | ofNat b =>
      delta ivMulSignedNat2; dsimp only
      obtain ⟨hv1, hv2⟩ := iv_mul_nat_bounds_ofNat (c := 1) hx1 hx2 hp0 hpLo hpHi
      rw [nat_mul_one_cast] at hv1 hv2
      cases neg with
      | false =>
        dsimp only [InIv]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [int_cast_ofNat_eq, int_cast_ofNat_eq, nat_mul_two_cast, nat_mul_two_cast]
        constructor <;> linarith
      | true =>
        dsimp only [InIv]; simp only [↓reduceIte]
        rw [int_cast_negOfNat, int_cast_negOfNat, nat_mul_two_cast, nat_mul_two_cast]
        constructor <;> linarith
    | negSucc b =>
      rw [int_cast_ofNat_eq] at hx1; rw [int_cast_negSucc_eq] at hx2
      have : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
      have : (0 : ℝ) < ((Nat.add b 1 : ℕ) : ℝ) := by change (0 : ℝ) < ((b + 1 : ℕ) : ℝ); positivity
      linarith
  | negSucc a =>
    cases x2 with
    | negSucc b =>
      delta ivMulSignedNat2; dsimp only
      obtain ⟨hv1, hv2⟩ := iv_mul_nat_bounds_negSucc (c := 1) hx1 hx2 hp0 hpLo hpHi
      rw [nat_mul_one_cast] at hv1 hv2
      cases neg with
      | false =>
        dsimp only [InIv]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [int_cast_negOfNat, int_cast_negOfNat, nat_mul_two_cast, nat_mul_two_cast]
        constructor <;> linarith
      | true =>
        dsimp only [InIv]; simp only [↓reduceIte]
        rw [int_cast_ofNat_eq, int_cast_ofNat_eq, nat_mul_two_cast, nat_mul_two_cast]
        constructor <;> linarith
    | ofNat b =>
      delta ivMulSignedNat2; dsimp only
      obtain ⟨hv1, hv2⟩ := iv_mul_nat_bounds_straddle (c := 1) hx1 hx2 hp0 hpHi
      rw [nat_mul_one_cast] at hv1 hv2
      cases neg with
      | false =>
        dsimp only [InIv]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [int_cast_negOfNat, int_cast_ofNat_eq, nat_mul_two_cast, nat_mul_two_cast]
        constructor <;> linarith
      | true =>
        dsimp only [InIv]; simp only [↓reduceIte]
        rw [int_cast_negOfNat, int_cast_ofNat_eq, nat_mul_two_cast, nat_mul_two_cast]
        constructor <;> linarith

end Trace86.Fmm

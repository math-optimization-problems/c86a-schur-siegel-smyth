module

public import Mathlib
public import AuxCore.LogDiv


@[expose] public section

namespace AuxCommon

open AuxCore Real

noncomputable def atermDiv (z : ℝ) (k : ℕ) : ℝ := z ^ (2 * k + 1) / (2 * (k : ℝ) + 1)

theorem atermDiv_nonneg {z : ℝ} (hz : 0 ≤ z) (k : ℕ) : 0 ≤ atermDiv z k := by
  unfold atermDiv; positivity

theorem hasSum_atermDiv {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    HasSum (atermDiv z) (log ((1 + z) / (1 - z)) / 2) := by
  have h := hasSum_log_sub_log_of_abs_lt_one (x := z) (by rw [abs_of_nonneg hz0]; exact hz1)
  rw [log_div (by linarith) (by linarith)]
  convert h.div_const 2 using 1
  funext k
  unfold atermDiv
  field_simp

theorem atermDiv_shift_le {z : ℝ} (hz0 : 0 ≤ z) (j k : ℕ) :
    atermDiv z (k + j) ≤ atermDiv z j * (z ^ 2) ^ k := by
  unfold atermDiv
  have hpow : z ^ (2 * (k + j) + 1) = z ^ (2 * j + 1) * (z ^ 2) ^ k := by
    rw [← pow_mul, ← pow_add]; ring_nf
  rw [hpow, div_mul_eq_mul_div]
  have h1 : (0 : ℝ) < 2 * (j : ℝ) + 1 := by positivity
  have h2 : 2 * (j : ℝ) + 1 ≤ 2 * ((k + j : ℕ) : ℝ) + 1 := by
    push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  exact div_le_div_of_nonneg_left (by positivity) h1 h2

theorem tsum_atermDiv_tail_le {z : ℝ} (hz0 : 0 ≤ z) (hz : z ≤ 1 / 3) (j : ℕ) :
    ∑' k : ℕ, atermDiv z (k + j) ≤ 9 / 8 * atermDiv z j := by
  have hz2 : z ^ 2 < 1 := by nlinarith
  have hz2' : 0 ≤ z ^ 2 := by positivity
  have hgeo : HasSum (fun k : ℕ => atermDiv z j * (z ^ 2) ^ k) (atermDiv z j * (1 - z ^ 2)⁻¹) :=
    (hasSum_geometric_of_lt_one hz2' hz2).mul_left _
  have hsum : Summable (fun k : ℕ => atermDiv z (k + j)) :=
    Summable.of_nonneg_of_le (fun k => atermDiv_nonneg hz0 _) (atermDiv_shift_le hz0 j) hgeo.summable
  calc ∑' k : ℕ, atermDiv z (k + j) ≤ atermDiv z j * (1 - z ^ 2)⁻¹ :=
        hasSum_le (atermDiv_shift_le hz0 j) hsum.hasSum hgeo
    _ ≤ atermDiv z j * (9 / 8) := by
        apply mul_le_mul_of_nonneg_left _ (atermDiv_nonneg hz0 j)
        rw [inv_le_comm₀ (by linarith) (by norm_num)]
        nlinarith
    _ = 9 / 8 * atermDiv z j := by ring

theorem le_natCast_ceil_div_aux (m d : ℕ) (hd : 0 < d) :
    (m : ℝ) / d ≤ (((m + (d - 1)) / d : ℕ) : ℝ) := by
  have key : m ≤ (m + (d - 1)) / d * d := by
    have h1 := Nat.div_add_mod (m + (d - 1)) d
    have h2 := Nat.mod_lt (m + (d - 1)) hd
    rw [Nat.mul_comm]
    omega
  rw [div_le_iff₀ (by exact_mod_cast hd)]
  exact_mod_cast key

theorem atanhDiv_arg {A B : ℕ} (hB : 0 < B) :
    (1 + ((A : ℝ) - B) / (A + B)) / (1 - ((A : ℝ) - B) / (A + B)) = (A : ℝ) / B := by
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have hAB : (0 : ℝ) < (A : ℝ) + B := by positivity
  rw [div_eq_div_iff (by field_simp; ring_nf; positivity) hB'.ne']
  field_simp
  ring

theorem atanhDivGo_fst_le {S z2 : ℕ} (hS : 0 < S) {z : ℝ} (hz0 : 0 ≤ z)
    (hz2 : (z2 : ℝ) ≤ (S : ℝ) * z ^ 2) :
    ∀ (n j pw acc : ℕ), (pw : ℝ) ≤ (S : ℝ) * z ^ (2 * j + 1) →
      ((atanhDivGo S z2 n j pw acc).1 : ℝ) ≤
        (acc : ℝ) + (S : ℝ) * ∑ i ∈ Finset.range n, atermDiv z (i + j) := by
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS
  intro n
  induction n with
  | zero => intro j pw acc _; simp [atanhDivGo]
  | succ n ih =>
    intro j pw acc hpw
    have hnext : (((pw * z2) / S : ℕ) : ℝ) ≤ (S : ℝ) * z ^ (2 * (j + 1) + 1) := by
      refine (Nat.cast_div_le (m := pw * z2) (n := S)).trans ?_
      rw [div_le_iff₀ hSr]
      push_cast
      calc (pw : ℝ) * z2 ≤ ((S : ℝ) * z ^ (2 * j + 1)) * ((S : ℝ) * z ^ 2) :=
            mul_le_mul hpw hz2 (Nat.cast_nonneg _) (by positivity)
        _ = (S : ℝ) * z ^ (2 * (j + 1) + 1) * S := by ring
    have hrec := ih (j + 1) _ (acc + pw / (2 * j + 1)) hnext
    have hterm : ((pw / (2 * j + 1) : ℕ) : ℝ) ≤ (S : ℝ) * atermDiv z j := by
      refine (Nat.cast_div_le (m := pw) (n := 2 * j + 1)).trans ?_
      unfold atermDiv
      push_cast
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right hpw (by positivity)
    have hsum : ∑ i ∈ Finset.range (n + 1), atermDiv z (i + j) =
        atermDiv z j + ∑ i ∈ Finset.range n, atermDiv z (i + (j + 1)) := by
      rw [Finset.sum_range_succ', add_comm]
      congr 1
      · simp
      · apply Finset.sum_congr rfl; intro i _; congr 1; omega
    rw [atanhDivGo]
    rw [hsum, mul_add]
    push_cast at hrec ⊢
    linarith

theorem pow_step_div_lower {S z2 pw j : ℕ} (hS : 0 < S) {z : ℝ} (hz0 : 0 ≤ z) (hz13 : z ≤ 1 / 3)
    (hz2lo : (S : ℝ) * z ^ 2 - 3 ≤ (z2 : ℝ)) (hpw : (S : ℝ) * z ^ (2 * j + 1) - 6 ≤ (pw : ℝ)) :
    (S : ℝ) * z ^ (2 * (j + 1) + 1) - 6 ≤ (((pw * z2) / S : ℕ) : ℝ) := by
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS
  have hfl : (pw : ℝ) * z2 / S - 1 ≤ (((pw * z2) / S : ℕ) : ℝ) := by
    have h1 := Nat.lt_div_mul_add (a := pw * z2) hS
    have h2 : ((pw * z2 : ℕ) : ℝ) < (((pw * z2) / S : ℕ) : ℝ) * S + S := by exact_mod_cast h1
    push_cast at h2
    rw [sub_le_iff_le_add, div_le_iff₀ hSr]
    linarith
  have hzpow : z ^ (2 * j + 1) ≤ 1 / 3 := by
    calc z ^ (2 * j + 1) ≤ z ^ 1 := pow_le_pow_of_le_one hz0 (by linarith) (by omega)
      _ = z := pow_one z
      _ ≤ 1 / 3 := hz13
  have hzz : z ^ (2 * (j + 1) + 1) = z ^ (2 * j + 1) * z ^ 2 := by ring
  by_cases hA : 6 ≤ (S : ℝ) * z ^ (2 * j + 1)
  · by_cases hB : 3 ≤ (S : ℝ) * z ^ 2
    · have hprod : ((S : ℝ) * z ^ (2 * j + 1) - 6) * ((S : ℝ) * z ^ 2 - 3) ≤ (pw : ℝ) * z2 :=
        mul_le_mul hpw hz2lo (by linarith) (Nat.cast_nonneg _)
      have hkey : (S : ℝ) * z ^ (2 * (j + 1) + 1) - 6 ≤ (pw : ℝ) * z2 / S - 1 := by
        rw [le_sub_iff_add_le, le_div_iff₀ hSr]
        have hz2sq : z ^ 2 ≤ 1 / 9 := by nlinarith
        set a := (S : ℝ) * z ^ (2 * j + 1) with ha
        set b := (S : ℝ) * z ^ 2 with hb
        have hab : ((S : ℝ) * z ^ (2 * (j + 1) + 1)) * S = a * b := by rw [ha, hb, hzz]; ring
        have ha3 : a ≤ S / 3 := by rw [ha]; have := mul_le_mul_of_nonneg_left hzpow hSr.le; linarith
        have hb9 : b ≤ S / 9 := by rw [hb]; have := mul_le_mul_of_nonneg_left hz2sq hSr.le; linarith
        have hexp : (a - 6) * (b - 3) = a * b - 3 * a - 6 * b + 18 := by ring
        rw [hexp] at hprod
        nlinarith [hab]
      linarith
    · have : (S : ℝ) * z ^ (2 * (j + 1) + 1) - 6 < 0 := by
        rw [hzz]
        have h1 : (S : ℝ) * (z ^ (2 * j + 1) * z ^ 2) = z ^ (2 * j + 1) * ((S : ℝ) * z ^ 2) := by ring
        rw [h1]
        have : z ^ (2 * j + 1) * ((S : ℝ) * z ^ 2) ≤ 1 / 3 * 3 :=
          mul_le_mul hzpow (by linarith) (by positivity) (by norm_num)
        linarith
      linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ (((pw * z2) / S : ℕ) : ℝ))]
  · have : (S : ℝ) * z ^ (2 * (j + 1) + 1) - 6 < 0 := by
      rw [hzz]
      have h1 : (S : ℝ) * (z ^ (2 * j + 1) * z ^ 2) = ((S : ℝ) * z ^ (2 * j + 1)) * z ^ 2 := by ring
      rw [h1]
      have : ((S : ℝ) * z ^ (2 * j + 1)) * z ^ 2 ≤ (S : ℝ) * z ^ (2 * j + 1) :=
        mul_le_of_le_one_right (by positivity) (by nlinarith)
      linarith
    linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ (((pw * z2) / S : ℕ) : ℝ))]

theorem atanhDivGo_pow_lower {S z2 : ℕ} (hS : 0 < S) {z : ℝ} (hz0 : 0 ≤ z) (hz13 : z ≤ 1 / 3)
    (hz2lo : (S : ℝ) * z ^ 2 - 3 ≤ (z2 : ℝ)) :
    ∀ (n j pw acc : ℕ), (S : ℝ) * z ^ (2 * j + 1) - 6 ≤ (pw : ℝ) →
      (S : ℝ) * z ^ (2 * (j + n) + 1) - 6 ≤ ((atanhDivGo S z2 n j pw acc).2 : ℝ) := by
  intro n
  induction n with
  | zero => intro j pw acc h; simpa [atanhDivGo] using h
  | succ n ih =>
    intro j pw acc h
    rw [atanhDivGo]
    have := ih (j + 1) _ (acc + pw / (2 * j + 1)) (pow_step_div_lower hS hz0 hz13 hz2lo h)
    rwa [show j + 1 + n = j + (n + 1) by omega] at this

theorem atanhDivGo_fst_lower {S z2 : ℕ} (hS : 0 < S) {z : ℝ} (hz0 : 0 ≤ z) (hz13 : z ≤ 1 / 3)
    (hz2lo : (S : ℝ) * z ^ 2 - 3 ≤ (z2 : ℝ)) :
    ∀ (n j pw acc : ℕ), (S : ℝ) * z ^ (2 * j + 1) - 6 ≤ (pw : ℝ) →
      (acc : ℝ) + (S : ℝ) * ∑ i ∈ Finset.range n, atermDiv z (i + j) - 7 * n ≤
        ((atanhDivGo S z2 n j pw acc).1 : ℝ) := by
  intro n
  induction n with
  | zero => intro j pw acc _; simp [atanhDivGo]
  | succ n ih =>
    intro j pw acc h
    rw [atanhDivGo]
    have hrec := ih (j + 1) _ (acc + pw / (2 * j + 1)) (pow_step_div_lower hS hz0 hz13 hz2lo h)
    have hterm : (S : ℝ) * atermDiv z j - 7 ≤ ((pw / (2 * j + 1) : ℕ) : ℝ) := by
      have h1 := Nat.lt_div_mul_add (a := pw) (show 0 < 2 * j + 1 by omega)
      have h2 : (pw : ℝ) < ((pw / (2 * j + 1) : ℕ) : ℝ) * (2 * j + 1) + (2 * j + 1) := by exact_mod_cast h1
      have hd : (1 : ℝ) ≤ 2 * j + 1 := by have := (Nat.cast_nonneg j : (0 : ℝ) ≤ j); linarith
      unfold atermDiv
      have hq : (pw : ℝ) / (2 * j + 1) - 1 ≤ ((pw / (2 * j + 1) : ℕ) : ℝ) := by
        rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]; linarith
      have h3 : (S : ℝ) * (z ^ (2 * j + 1) / (2 * j + 1)) - 6 / (2 * j + 1) ≤ (pw : ℝ) / (2 * j + 1) := by
        rw [mul_div_assoc', ← sub_div]
        exact div_le_div_of_nonneg_right h (by linarith)
      have h4 : 6 / (2 * (j : ℝ) + 1) ≤ 6 := by rw [div_le_iff₀ (by linarith)]; nlinarith
      linarith
    have hsum : ∑ i ∈ Finset.range (n + 1), atermDiv z (i + j) =
        atermDiv z j + ∑ i ∈ Finset.range n, atermDiv z (i + (j + 1)) := by
      rw [Finset.sum_range_succ', add_comm]
      congr 1
      · simp
      · apply Finset.sum_congr rfl; intro i _; congr 1; omega
    rw [hsum]
    push_cast at hrec ⊢
    nlinarith [hrec, hterm]

theorem logRatDiv_sound {S J A B : ℕ} (hS : 0 < S) (hB : 0 < B) (hBA : B ≤ A) (hA2 : A ≤ 2 * B) :
    ((logRatDiv S J A B).1 : ℝ) ≤ (S : ℝ) * Real.log ((A : ℝ) / B) ∧
      (S : ℝ) * Real.log ((A : ℝ) / B) ≤ ((logRatDiv S J A B).2 : ℝ) := by
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS
  have hS1 : (1 : ℝ) ≤ S := by exact_mod_cast hS
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have hAB : (0 : ℝ) < (A : ℝ) + B := by positivity
  have hBA' : (B : ℝ) ≤ A := by exact_mod_cast hBA
  have hA2' : (A : ℝ) ≤ 2 * B := by exact_mod_cast hA2
  have hz0 : 0 ≤ ((A : ℝ) - B) / (A + B) := div_nonneg (by linarith) hAB.le
  have hz13 : ((A : ℝ) - B) / (A + B) ≤ 1 / 3 := by rw [div_le_iff₀ hAB]; linarith
  have hz1 : ((A : ℝ) - B) / (A + B) < 1 := by linarith
  have harg : (1 + ((A : ℝ) - B) / (A + B)) / (1 - ((A : ℝ) - B) / (A + B)) = (A : ℝ) / B := atanhDiv_arg hB
  generalize hz : ((A : ℝ) - B) / (A + B) = z at hz0 hz13 hz1 harg
  set zl := ((A - B) * S) / (A + B) with hzl_def
  have hzl_le : (zl : ℝ) ≤ (S : ℝ) * z := by
    rw [hzl_def]
    refine (Nat.cast_div_le (m := (A - B) * S) (n := A + B)).trans (le_of_eq ?_)
    rw [← hz, Nat.cast_mul, Nat.cast_sub hBA]; push_cast; ring
  have hzl_ge : (S : ℝ) * z - 1 ≤ (zl : ℝ) := by
    have h1 := Nat.lt_div_mul_add (a := (A - B) * S) (show 0 < A + B by omega)
    have h2 : (((A - B) * S : ℕ) : ℝ) < (zl : ℝ) * ((A + B : ℕ) : ℝ) + ((A + B : ℕ) : ℝ) := by
      exact_mod_cast h1
    rw [Nat.cast_mul, Nat.cast_sub hBA] at h2
    push_cast at h2
    rw [← hz, sub_le_iff_le_add, mul_div_assoc', div_le_iff₀ hAB]
    nlinarith
  set z2 := (zl * zl) / S with hz2_def
  have hz2_le : (z2 : ℝ) ≤ (S : ℝ) * z ^ 2 := by
    rw [hz2_def]
    refine (Nat.cast_div_le (m := zl * zl) (n := S)).trans ?_
    rw [div_le_iff₀ hSr]
    push_cast
    calc (zl : ℝ) * zl ≤ ((S : ℝ) * z) * ((S : ℝ) * z) := mul_le_mul hzl_le hzl_le (Nat.cast_nonneg _) (by positivity)
      _ = (S : ℝ) * z ^ 2 * S := by ring
  have hz2_ge : (S : ℝ) * z ^ 2 - 3 ≤ (z2 : ℝ) := by
    have h1 := Nat.lt_div_mul_add (a := zl * zl) hS
    have h2 : ((zl * zl : ℕ) : ℝ) < (z2 : ℝ) * S + S := by exact_mod_cast h1
    push_cast at h2
    by_cases hc : 0 ≤ (S : ℝ) * z - 1
    · have hsq : ((S : ℝ) * z - 1) * ((S : ℝ) * z - 1) ≤ (zl : ℝ) * zl :=
        mul_le_mul hzl_ge hzl_ge hc (Nat.cast_nonneg _)
      have hpz : (S : ℝ) * z ≤ S := by nlinarith
      rw [sub_le_iff_le_add]
      have : (S : ℝ) * z ^ 2 * S ≤ ((z2 : ℝ) + 3) * S := by nlinarith
      exact le_of_mul_le_mul_right this hSr
    · have : (S : ℝ) * z ^ 2 ≤ 1 := by
        have : (S : ℝ) * z ^ 2 = ((S : ℝ) * z) * z := by ring
        rw [this]; nlinarith
      linarith [(Nat.cast_nonneg z2 : (0 : ℝ) ≤ z2)]
  have hsum := hasSum_atermDiv hz0 hz1
  rw [harg] at hsum
  have hval : logRatDiv S J A B =
      (2 * (atanhDivGo S z2 J 0 zl 0).1,
        2 * ((atanhDivGo S z2 J 0 zl 0).1 + 7 * J +
          (9 * ((atanhDivGo S z2 J 0 zl 0).2 + 6) + (8 * (2 * J + 1) - 1)) / (8 * (2 * J + 1)))) := rfl
  rw [hval]
  constructor
  · have h1 := atanhDivGo_fst_le hS hz0 hz2_le J 0 zl 0 (by simpa using hzl_le)
    have h2 : ∑ i ∈ Finset.range J, atermDiv z (i + 0) ≤ Real.log ((A : ℝ) / B) / 2 := by
      simpa using sum_le_hasSum (Finset.range J) (fun i _ => atermDiv_nonneg hz0 i) hsum
    simp only [Nat.cast_zero, zero_add] at h1 ⊢
    push_cast
    nlinarith
  · have hpw : (S : ℝ) * z ^ (2 * 0 + 1) - 6 ≤ (zl : ℝ) := by simp; linarith
    have hlow := atanhDivGo_fst_lower hS hz0 hz13 hz2_ge J 0 zl 0 hpw
    have hpowJ := atanhDivGo_pow_lower hS hz0 hz13 hz2_ge J 0 zl 0 hpw
    simp only [zero_add, Nat.cast_zero] at hpowJ hlow
    have hsplit : Real.log ((A : ℝ) / B) / 2 =
        ∑ i ∈ Finset.range J, atermDiv z i + ∑' i : ℕ, atermDiv z (i + J) := by
      rw [← hsum.tsum_eq]
      exact (hsum.summable.sum_add_tsum_nat_add J).symm
    have htail := tsum_atermDiv_tail_le hz0 hz13 J
    set acc := (atanhDivGo S z2 J 0 zl 0).1
    set pwJ := (atanhDivGo S z2 J 0 zl 0).2
    have hceil := le_natCast_ceil_div_aux (9 * (pwJ + 6)) (8 * (2 * J + 1)) (by omega)
    have hatJ : (S : ℝ) * atermDiv z J ≤ ((pwJ : ℝ) + 6) / (2 * J + 1) := by
      unfold atermDiv
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hsum0 : ∑ i ∈ Finset.range J, atermDiv z (i + 0) = ∑ i ∈ Finset.range J, atermDiv z i :=
      Finset.sum_congr rfl (fun i _ => by simp)
    rw [hsum0] at hlow
    have e2 : (S : ℝ) * ∑' i : ℕ, atermDiv z (i + J) ≤ 9 * ((pwJ : ℝ) + 6) / (8 * (2 * J + 1)) := by
      calc (S : ℝ) * ∑' i : ℕ, atermDiv z (i + J) ≤ (S : ℝ) * (9 / 8 * atermDiv z J) :=
            mul_le_mul_of_nonneg_left htail hSr.le
        _ = 9 / 8 * ((S : ℝ) * atermDiv z J) := by ring
        _ ≤ 9 / 8 * (((pwJ : ℝ) + 6) / (2 * J + 1)) :=
            mul_le_mul_of_nonneg_left hatJ (by norm_num)
        _ = 9 * ((pwJ : ℝ) + 6) / (8 * (2 * J + 1)) := by field_simp
    have hfin : (S : ℝ) * Real.log ((A : ℝ) / B) / 2 ≤
        (acc : ℝ) + 7 * J + 9 * ((pwJ : ℝ) + 6) / (8 * (2 * J + 1)) := by
      have e1 : (S : ℝ) * Real.log ((A : ℝ) / B) / 2 =
          (S : ℝ) * ∑ i ∈ Finset.range J, atermDiv z i + (S : ℝ) * ∑' i : ℕ, atermDiv z (i + J) := by
        rw [mul_div_assoc, hsplit, mul_add]
      rw [e1]; linarith
    have hc' : 9 * ((pwJ : ℝ) + 6) / (8 * (2 * J + 1)) ≤
        (((9 * (pwJ + 6) + (8 * (2 * J + 1) - 1)) / (8 * (2 * J + 1)) : ℕ) : ℝ) := by
      push_cast at hceil ⊢; exact hceil
    push_cast
    nlinarith


theorem logS_pos : 0 < logS := by decide

theorem log2Pair_sound :
    (log2Pair.1 : ℝ) ≤ (logS : ℝ) * Real.log 2 ∧ (logS : ℝ) * Real.log 2 ≤ (log2Pair.2 : ℝ) := by
  have hchk : log2Check = true := by decide +kernel
  simp only [log2Check, beq_iff_eq] at hchk
  rw [hchk]
  simpa using logRatDiv_sound (S := logS) (J := 55) (A := 2) (B := 1) logS_pos (by decide) (by decide) (by decide)

theorem logTab64_sound {i : ℕ} (hi : i < 64) :
    ((logTab64 i).1 : ℝ) ≤ (logS : ℝ) * Real.log (((64 + i : ℕ) : ℝ) / 64) ∧
      (logS : ℝ) * Real.log (((64 + i : ℕ) : ℝ) / 64) ≤ ((logTab64 i).2 : ℝ) := by
  have hchk : logTab64Check = true := by decide +kernel
  have hi' : i ∈ List.range 64 := List.mem_range.mpr hi
  have heq := List.all_eq_true.mp hchk i hi'
  simp only [beq_iff_eq] at heq
  rw [heq]
  have hs := logRatDiv_sound (S := logS) (J := 45) (A := 64 + i) (B := 64) logS_pos (by decide) (by omega) (by omega)
  simpa using hs


theorem logRatDiv4_eq (A B : ℕ) : logRatDiv4 A B = logRatDiv logS 4 A B := by
  unfold logRatDiv4 logRatDiv atanhDivGo atanhDivGo atanhDivGo atanhDivGo atanhDivGo
  dsimp only
  have h0 : 0 + (A - B) * logS / (A + B) / 1 = (A - B) * logS / (A + B) := by simp
  rw [h0]
  rfl

private theorem expPosStep_spec {a b s pw k : ℕ} (hk : k = 2 * s) (hpw : pw = 2 ^ s) (p : ℕ × ℕ)
    (h : p.2 = b * 2 ^ p.1 ∧ p.2 ≤ a ∧ a < p.2 * 2 ^ k) :
    (expPosStep a s pw p).2 = b * 2 ^ (expPosStep a s pw p).1 ∧
    (expPosStep a s pw p).2 ≤ a ∧ a < (expPosStep a s pw p).2 * 2 ^ s := by
  delta expPosStep; dsimp only
  subst hpw
  cases hc : Nat.ble (Nat.mul p.2 (2 ^ s)) a with
  | true =>
    dsimp only
    have hle : p.2 * 2 ^ s ≤ a := Nat.ble_eq.mp hc
    change p.2 * 2 ^ s = b * 2 ^ (p.1 + s) ∧ p.2 * 2 ^ s ≤ a ∧ a < (p.2 * 2 ^ s) * 2 ^ s
    refine ⟨by rw [h.1, pow_add, Nat.mul_assoc], hle, ?_⟩
    rw [Nat.mul_assoc, ← pow_add, show s + s = k by omega]; exact h.2.2
  | false =>
    dsimp only
    have hlt : a < p.2 * 2 ^ s := Nat.lt_of_not_ge (fun hle => by
      have h1 : (p.2 * 2 ^ s).ble a = true := Nat.ble_eq.mpr hle
      change (p.2 * 2 ^ s).ble a = false at hc; rw [hc] at h1; cases h1)
    exact ⟨h.1, h.2.1, hlt⟩

private theorem expNegStep_spec {a b s pw k : ℕ} (hk : k = 2 * s) (hpw : pw = 2 ^ s) (p : ℕ × ℕ)
    (h : p.2 = a * 2 ^ p.1 ∧ p.2 < b ∧ b ≤ p.2 * 2 ^ k) :
    (expNegStep b s pw p).2 = a * 2 ^ (expNegStep b s pw p).1 ∧
    (expNegStep b s pw p).2 < b ∧ b ≤ (expNegStep b s pw p).2 * 2 ^ s := by
  delta expNegStep; dsimp only
  subst hpw
  cases hc : Nat.ble (Nat.add (Nat.mul p.2 (2 ^ s)) 1) b with
  | true =>
    dsimp only
    have hlt : p.2 * 2 ^ s < b := by
      have h1 : p.2 * 2 ^ s + 1 ≤ b := Nat.ble_eq.mp hc
      omega
    change p.2 * 2 ^ s = a * 2 ^ (p.1 + s) ∧ p.2 * 2 ^ s < b ∧ b ≤ (p.2 * 2 ^ s) * 2 ^ s
    refine ⟨by rw [h.1, pow_add, Nat.mul_assoc], hlt, ?_⟩
    rw [Nat.mul_assoc, ← pow_add, show s + s = k by omega]; exact h.2.2
  | false =>
    dsimp only
    have hle : b ≤ p.2 * 2 ^ s := by
      by_contra hgt
      have h1 : (p.2 * 2 ^ s + 1).ble b = true := Nat.ble_eq.mpr (by omega)
      change (p.2 * 2 ^ s + 1).ble b = false at hc; rw [hc] at h1; cases h1
    exact ⟨h.1, h.2.1, hle⟩

private theorem findExpPosHi_true {a b : ℕ} (h : Nat.ble (Nat.mul b 16) a = true) :
    findExpPosHi a b =
      expPosStep a 4 16 (expPosStep a 8 256 (expPosStep a 16 65536
        (expPosStep a 32 4294967296 (expPosStep a 64 18446744073709551616 (0, b))))) := by
  unfold findExpPosHi; rw [h]

private theorem findExpPosHi_false {a b : ℕ} (h : Nat.ble (Nat.mul b 16) a = false) :
    findExpPosHi a b = (0, b) := by
  unfold findExpPosHi; rw [h]

private theorem findExpPosHi_spec {a b : ℕ} (hba : b ≤ a) (hlt : a < b * 2 ^ 128) :
    (findExpPosHi a b).2 = b * 2 ^ (findExpPosHi a b).1 ∧
    (findExpPosHi a b).2 ≤ a ∧ a < (findExpPosHi a b).2 * 2 ^ 4 := by
  cases h16 : Nat.ble (Nat.mul b 16) a with
  | true =>
    rw [findExpPosHi_true h16]
    have h0 : (0, b).2 = b * 2 ^ (0, b).1 ∧ (0, b).2 ≤ a ∧ a < (0, b).2 * 2 ^ 128 := ⟨by simp, hba, hlt⟩
    have h64 := expPosStep_spec (s := 64) (pw := 18446744073709551616) (k := 128) (by norm_num) (by norm_num) (0, b) h0
    have h32 := expPosStep_spec (s := 32) (pw := 4294967296) (k := 64) (by norm_num) (by norm_num) _ h64
    have h16' := expPosStep_spec (s := 16) (pw := 65536) (k := 32) (by norm_num) (by norm_num) _ h32
    have h8 := expPosStep_spec (s := 8) (pw := 256) (k := 16) (by norm_num) (by norm_num) _ h16'
    exact expPosStep_spec (s := 4) (pw := 16) (k := 8) (by norm_num) (by norm_num) _ h8
  | false =>
    rw [findExpPosHi_false h16]
    have hlt16 : a < b * 16 := Nat.lt_of_not_ge (fun hle => by
      have ht : Nat.ble (Nat.mul b 16) a = true := Nat.ble_eq.mpr hle
      rw [ht] at h16; cases h16)
    exact ⟨by simp, hba, hlt16⟩

theorem findExpPos_spec {a b : ℕ} (hba : b ≤ a) (hlt : a < b * 2 ^ 128) :
    (findExpPos a b).2.2 = b * 2 ^ (findExpPos a b).1 ∧
      (findExpPos a b).2.1 = a ∧
      (findExpPos a b).2.2 ≤ a ∧ a < 2 * (findExpPos a b).2.2 := by
  have hs4 := findExpPosHi_spec hba hlt
  have hs2 := expPosStep_spec (s := 2) (pw := 4) (k := 4) (by norm_num) (by norm_num) _ hs4
  have hs1 := expPosStep_spec (s := 1) (pw := 2) (k := 2) (by norm_num) (by norm_num) _ hs2
  unfold findExpPos; dsimp only
  refine ⟨hs1.1, rfl, hs1.2.1, ?_⟩
  have hlt1 := hs1.2.2
  rw [pow_one, Nat.mul_comm] at hlt1
  exact hlt1

private theorem findExpNegHi_true {a b : ℕ} (h : Nat.ble b (Nat.mul a 65536) = true) :
    findExpNegHi a b = (0, a) := by
  unfold findExpNegHi; rw [h]

private theorem findExpNegHi_false {a b : ℕ} (h : Nat.ble b (Nat.mul a 65536) = false) :
    findExpNegHi a b =
      expNegStep b 16 65536 (expNegStep b 32 4294967296 (expNegStep b 64 18446744073709551616 (0, a))) := by
  unfold findExpNegHi; rw [h]

private theorem findExpNegHi_spec {a b : ℕ} (hab : a < b) (hle : b ≤ a * 2 ^ 128) :
    (findExpNegHi a b).2 = a * 2 ^ (findExpNegHi a b).1 ∧
    (findExpNegHi a b).2 < b ∧ b ≤ (findExpNegHi a b).2 * 2 ^ 16 := by
  cases h16 : Nat.ble b (Nat.mul a 65536) with
  | true =>
    rw [findExpNegHi_true h16]
    exact ⟨by simp, hab, Nat.ble_eq.mp h16⟩
  | false =>
    rw [findExpNegHi_false h16]
    have h0 : (0, a).2 = a * 2 ^ (0, a).1 ∧ (0, a).2 < b ∧ b ≤ (0, a).2 * 2 ^ 128 := ⟨by simp, hab, hle⟩
    have h64 := expNegStep_spec (s := 64) (pw := 18446744073709551616) (k := 128) (by norm_num) (by norm_num) (0, a) h0
    have h32 := expNegStep_spec (s := 32) (pw := 4294967296) (k := 64) (by norm_num) (by norm_num) _ h64
    exact expNegStep_spec (s := 16) (pw := 65536) (k := 32) (by norm_num) (by norm_num) _ h32

theorem findExpNegCore_spec {a b : ℕ} (hab : a < b) (hle : b ≤ a * 2 ^ 128) :
    (findExpNegCore a b).2 = a * 2 ^ (findExpNegCore a b).1 ∧
      (findExpNegCore a b).2 < b ∧ b ≤ 2 * (findExpNegCore a b).2 := by
  have hs16 := findExpNegHi_spec hab hle
  have hs8 := expNegStep_spec (s := 8) (pw := 256) (k := 16) (by norm_num) (by norm_num) _ hs16
  have hs4 := expNegStep_spec (s := 4) (pw := 16) (k := 8) (by norm_num) (by norm_num) _ hs8
  have hs2 := expNegStep_spec (s := 2) (pw := 4) (k := 4) (by norm_num) (by norm_num) _ hs4
  have hs1 := expNegStep_spec (s := 1) (pw := 2) (k := 2) (by norm_num) (by norm_num) _ hs2
  unfold findExpNegCore
  refine ⟨hs1.1, hs1.2.1, ?_⟩
  have hle1 := hs1.2.2
  rw [pow_one, Nat.mul_comm] at hle1
  exact hle1

theorem findExpNeg_spec {a b : ℕ} (hab : a < b) (hle : b ≤ a * 2 ^ 128) :
    (findExpNeg a b).2.1 = a * 2 ^ (findExpNeg a b).1 ∧
      (findExpNeg a b).2.2 = b ∧
      b ≤ (findExpNeg a b).2.1 ∧ (findExpNeg a b).2.1 < 2 * b := by
  have h := findExpNegCore_spec hab hle
  unfold findExpNeg
  change (findExpNegCore a b).2 * 2 = a * 2 ^ ((findExpNegCore a b).1 + 1) ∧
    b = b ∧ b ≤ (findExpNegCore a b).2 * 2 ∧ (findExpNegCore a b).2 * 2 < 2 * b
  refine ⟨?_, rfl, by omega, by omega⟩
  rw [h.1, pow_succ, Nat.mul_assoc]

theorem findExpAB_spec {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hlt1 : a < b * 2 ^ 128) (hlt2 : b ≤ a * 2 ^ 128) :
    0 < (findExpAB a b).2.2 ∧
      (findExpAB a b).2.2 ≤ (findExpAB a b).2.1 ∧
      (findExpAB a b).2.1 < 2 * (findExpAB a b).2.2 ∧
      (a : ℝ) / b = (2 : ℝ) ^ (findExpAB a b).1 * (((findExpAB a b).2.1 : ℝ) / (findExpAB a b).2.2) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  unfold findExpAB
  cases hba : Nat.ble b a with
  | true =>
    dsimp only
    have hba' : b ≤ a := Nat.ble_eq.mp hba
    obtain ⟨hB, hA, hle, hlt⟩ := findExpPos_spec hba' hlt1
    have hBpos : 0 < (findExpPos a b).2.2 := by rw [hB]; positivity
    refine ⟨hBpos, by rw [hA]; exact hle, by rw [hA]; exact hlt, ?_⟩
    change (a : ℝ) / b = (2 : ℝ) ^ ((findExpPos a b).1 : ℤ) * (((findExpPos a b).2.1 : ℝ) / (findExpPos a b).2.2)
    rw [hA, hB, zpow_natCast]
    push_cast
    have h2 : (2 : ℝ) ^ (findExpPos a b).1 ≠ 0 := by positivity
    field_simp [hb'.ne', h2]
  | false =>
    dsimp only
    have hab : a < b := Nat.lt_of_not_ge (fun hle => by
      have ht : Nat.ble b a = true := Nat.ble_eq.mpr hle
      rw [ht] at hba; cases hba)
    obtain ⟨hA, hltb, hleb⟩ := findExpNegCore_spec hab hlt2
    change 0 < b ∧ b ≤ (findExpNegCore a b).2 * 2 ∧ (findExpNegCore a b).2 * 2 < 2 * b ∧
      (a : ℝ) / b = (2 : ℝ) ^ (Int.negSucc (findExpNegCore a b).1) * ((((findExpNegCore a b).2 * 2 : ℕ) : ℝ) / b)
    refine ⟨hb, by omega, by omega, ?_⟩
    rw [Int.negSucc_eq, zpow_neg,
      show (((findExpNegCore a b).1 : ℤ) + 1) = (((findExpNegCore a b).1 + 1 : ℕ) : ℤ) by push_cast; rfl,
      zpow_natCast]
    have hA2 : (((findExpNegCore a b).2 * 2 : ℕ) : ℝ) = ((a * 2 ^ ((findExpNegCore a b).1 + 1) : ℕ) : ℝ) := by
      congr 1; rw [hA, pow_succ, Nat.mul_assoc]
    rw [hA2]
    push_cast
    have h2 : (2 : ℝ) ^ ((findExpNegCore a b).1 + 1) ≠ 0 := by positivity
    field_simp [hb'.ne', h2]

theorem logDiv_sound {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hlt1 : a < b * 2 ^ 128) (hlt2 : b ≤ a * 2 ^ 128) :
    ((logDiv a b).1 : ℝ) ≤ (logS : ℝ) * Real.log ((a : ℝ) / b) ∧
      (logS : ℝ) * Real.log ((a : ℝ) / b) ≤ ((logDiv a b).2 : ℝ) := by
  obtain ⟨hB, hBA, hA2, heq⟩ := findExpAB_spec ha hb hlt1 hlt2
  unfold logDiv
  generalize findExpAB a b = red at hB hBA hA2 heq
  rcases red with ⟨e, A, B⟩
  dsimp only at hB hBA hA2 heq ⊢
  set iRaw := Nat.div (Nat.mul 64 (Nat.sub A B)) B
  set i := match Nat.ble 64 iRaw with | true => 63 | false => iRaw
  have hi64 : i < 64 := by
    show (match Nat.ble 64 iRaw with | true => 63 | false => iRaw) < 64
    cases h : Nat.ble 64 iRaw with
    | true => dsimp only; omega
    | false =>
      dsimp only
      exact Nat.lt_of_not_ge (fun hle => by
        have ht : Nat.ble 64 iRaw = true := Nat.ble_eq.mpr hle
        rw [ht] at h; cases h)
  have hiRaw_lt : iRaw < 64 := by
    show (64 * (A - B)) / B < 64
    rw [Nat.div_lt_iff_lt_mul hB]
    omega
  have hi_eq : i = iRaw := by
    show (match Nat.ble 64 iRaw with | true => 63 | false => iRaw) = iRaw
    cases hb0 : Nat.ble 64 iRaw with
    | false => rfl
    | true => exfalso; have := Nat.ble_eq.mp hb0; omega
  have hiB : i * B ≤ 64 * (A - B) := by rw [hi_eq]; exact Nat.div_mul_le_self _ _
  have h1 : (64 + i) * B ≤ 64 * A := by
    have : 64 * (A - B) + 64 * B = 64 * A := by rw [← Nat.mul_add, Nat.sub_add_cancel hBA]
    nlinarith
  have h2 : 64 * A ≤ 2 * ((64 + i) * B) := by nlinarith
  have hB2 : 0 < (64 + i) * B := by positivity
  have hr := logRatDiv_sound (S := logS) (J := 4) logS_pos hB2 h1 h2
  rw [← logRatDiv4_eq] at hr
  have ht := logTab64_sound hi64
  have hl2 := log2Pair_sound
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have hA' : (0 : ℝ) < A := by have : 0 < A := lt_of_lt_of_le hB hBA; exact_mod_cast this
  have hi' : (0 : ℝ) < 64 + (i : ℝ) := by positivity
  have hlogAB : Real.log ((A : ℝ) / B) = Real.log (((64 + i : ℕ) : ℝ) / 64) +
      Real.log (((64 * A : ℕ) : ℝ) / ((64 + i) * B : ℕ)) := by
    have hpos1 : (0 : ℝ) < ((64 + i : ℕ) : ℝ) / 64 := by positivity
    have hpos2 : (0 : ℝ) < ((64 * A : ℕ) : ℝ) / ((64 + i) * B : ℕ) :=
      div_pos (by exact_mod_cast (show 0 < 64 * A by omega)) (by exact_mod_cast hB2)
    rw [← Real.log_mul hpos1.ne' hpos2.ne']
    congr 1
    push_cast
    field_simp [hi'.ne', hB'.ne']
  have hlog : Real.log ((a : ℝ) / b) = e * Real.log 2 + Real.log ((A : ℝ) / B) := by
    rw [heq, Real.log_mul (by positivity) (by positivity), Real.log_zpow]
  rw [hlog, hlogAB]
  have hhr1 : ((logRatDiv4 (64 * A) ((64 + i) * B)).1 : ℝ) ≤ (logS : ℝ) * Real.log (((64 * A : ℕ) : ℝ) / ((64 + i) * B : ℕ)) := hr.1
  have hhr2 : (logS : ℝ) * Real.log (((64 * A : ℕ) : ℝ) / ((64 + i) * B : ℕ)) ≤ ((logRatDiv4 (64 * A) ((64 + i) * B)).2 : ℝ) := hr.2
  cases e with
  | ofNat en =>
    dsimp only
    have he' : (0 : ℝ) ≤ (en : ℝ) := Nat.cast_nonneg en
    have m1 : (en : ℝ) * (log2Pair.1 : ℝ) ≤ (logS : ℝ) * ((en : ℝ) * Real.log 2) := by
      have h := mul_le_mul_of_nonneg_left hl2.1 he'; linarith [show (en : ℝ) * ((logS : ℝ) * Real.log 2) = (logS : ℝ) * ((en : ℝ) * Real.log 2) by ring]
    have m2 : (logS : ℝ) * ((en : ℝ) * Real.log 2) ≤ (en : ℝ) * (log2Pair.2 : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hl2.2 he'; linarith [show (en : ℝ) * ((logS : ℝ) * Real.log 2) = (logS : ℝ) * ((en : ℝ) * Real.log 2) by ring]
    have haddR : ∀ (x y : ℕ), ((Int.add (Int.ofNat x) (Int.ofNat y) : ℤ) : ℝ) = (x : ℝ) + (y : ℝ) := by
      intro x y; change (((x : ℤ) + (y : ℤ) : ℤ) : ℝ) = _; push_cast; rfl
    rw [haddR, haddR]
    change (((logRatDiv4 (64 * A) ((64 + i) * B)).1 + (logTab64 i).1 : ℕ) : ℝ) + ((en * log2Pair.1 : ℕ) : ℝ) ≤ _ ∧
      _ ≤ (((logRatDiv4 (64 * A) ((64 + i) * B)).2 + (logTab64 i).2 : ℕ) : ℝ) + ((en * log2Pair.2 : ℕ) : ℝ)
    have hcastE : ((Int.ofNat en : ℤ) : ℝ) = (en : ℝ) := by simp
    rw [hcastE, mul_add, mul_add]
    simp only [Nat.cast_add, Nat.cast_mul] at hhr1 hhr2 ht ⊢
    constructor <;> linarith [hhr1, hhr2, ht.1, ht.2, m1, m2]
  | negSucc en =>
    dsimp only
    have he' : (0 : ℝ) ≤ ((en + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have m1 : ((en + 1 : ℕ) : ℝ) * (log2Pair.1 : ℝ) ≤ (logS : ℝ) * (((en + 1 : ℕ) : ℝ) * Real.log 2) := by
      have h := mul_le_mul_of_nonneg_left hl2.1 he'; linarith [show ((en + 1 : ℕ) : ℝ) * ((logS : ℝ) * Real.log 2) = (logS : ℝ) * (((en + 1 : ℕ) : ℝ) * Real.log 2) by ring]
    have m2 : (logS : ℝ) * (((en + 1 : ℕ) : ℝ) * Real.log 2) ≤ ((en + 1 : ℕ) : ℝ) * (log2Pair.2 : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hl2.2 he'; linarith [show ((en + 1 : ℕ) : ℝ) * ((logS : ℝ) * Real.log 2) = (logS : ℝ) * (((en + 1 : ℕ) : ℝ) * Real.log 2) by ring]
    have hsubR : ∀ (x y : ℕ), ((Int.sub (Int.ofNat x) (Int.ofNat y) : ℤ) : ℝ) = (x : ℝ) - (y : ℝ) := by
      intro x y; change (((x : ℤ) - (y : ℤ) : ℤ) : ℝ) = _; push_cast; rfl
    rw [hsubR, hsubR]
    change (((logRatDiv4 (64 * A) ((64 + i) * B)).1 + (logTab64 i).1 : ℕ) : ℝ) - (((en + 1) * log2Pair.2 : ℕ) : ℝ) ≤ _ ∧
      _ ≤ (((logRatDiv4 (64 * A) ((64 + i) * B)).2 + (logTab64 i).2 : ℕ) : ℝ) - (((en + 1) * log2Pair.1 : ℕ) : ℝ)
    have hcastE : ((Int.negSucc en : ℤ) : ℝ) = -((en + 1 : ℕ) : ℝ) := by rw [Int.negSucc_eq]; push_cast; ring
    rw [hcastE, mul_add, mul_add, neg_mul, mul_neg]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one] at hhr1 hhr2 ht m1 m2 ⊢
    constructor <;> linarith [hhr1, hhr2, ht.1, ht.2, m1, m2]

theorem logRatDiv2_eq (A B : ℕ) : logRatDiv2 A B = logRatDiv logS 2 A B := by
  unfold logRatDiv2 logRatDiv atanhDivGo atanhDivGo atanhDivGo
  dsimp only
  have hsr : ∀ x, Nat.shiftRight x 100 = Nat.div x logS := fun x => by
    change x >>> 100 = x / logS
    rw [Nat.shiftRight_eq_div_pow]
    rfl
  simp only [hsr]
  have h0 : 0 + (A - B) * logS / (A + B) / 1 = (A - B) * logS / (A + B) := by simp
  rw [h0]
  rfl

private theorem logTab512_chk0 : logTab512CheckRange 0 = true := by decide +kernel
private theorem logTab512_chk1 : logTab512CheckRange 1 = true := by decide +kernel
private theorem logTab512_chk2 : logTab512CheckRange 2 = true := by decide +kernel
private theorem logTab512_chk3 : logTab512CheckRange 3 = true := by decide +kernel
private theorem logTab512_chk4 : logTab512CheckRange 4 = true := by decide +kernel
private theorem logTab512_chk5 : logTab512CheckRange 5 = true := by decide +kernel
private theorem logTab512_chk6 : logTab512CheckRange 6 = true := by decide +kernel
private theorem logTab512_chk7 : logTab512CheckRange 7 = true := by decide +kernel

private theorem logTab512_eq_range {c j : ℕ} (hchk : logTab512CheckRange c = true) (hj : j < 64) :
    logTab512 (64 * c + j) = logRatDiv logS 36 (512 + (64 * c + j)) 512 := by
  have hj' : j ∈ List.range 64 := List.mem_range.mpr hj
  have heq := List.all_eq_true.mp hchk j hj'
  simpa [beq_iff_eq] using heq

theorem logTab512_sound {i : ℕ} (hi : i < 512) :
    ((logTab512 i).1 : ℝ) ≤ (logS : ℝ) * Real.log (((512 + i : ℕ) : ℝ) / 512) ∧
      (logS : ℝ) * Real.log (((512 + i : ℕ) : ℝ) / 512) ≤ ((logTab512 i).2 : ℝ) := by
  have heq : logTab512 i = logRatDiv logS 36 (512 + i) 512 := by
    have hdiv : 64 * (i / 64) + i % 64 = i := by omega
    have hmod : i % 64 < 64 := by omega
    have hc : i / 64 < 8 := by omega
    rw [← hdiv]
    match hq : i / 64 with
    | 0 => exact logTab512_eq_range logTab512_chk0 hmod
    | 1 => exact logTab512_eq_range logTab512_chk1 hmod
    | 2 => exact logTab512_eq_range logTab512_chk2 hmod
    | 3 => exact logTab512_eq_range logTab512_chk3 hmod
    | 4 => exact logTab512_eq_range logTab512_chk4 hmod
    | 5 => exact logTab512_eq_range logTab512_chk5 hmod
    | 6 => exact logTab512_eq_range logTab512_chk6 hmod
    | 7 => exact logTab512_eq_range logTab512_chk7 hmod
    | n + 8 => omega
  rw [heq]
  simpa using logRatDiv_sound (S := logS) (J := 36) (A := 512 + i) (B := 512) logS_pos (by decide) (by omega) (by omega)

theorem logDivBiased_sound {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hlt1 : a < b * 2 ^ 128) (hlt2 : b ≤ a * 2 ^ 128) :
    ((logDivBiased a b).1 : ℝ) - (LOG_BIAS : ℝ) ≤ (logS : ℝ) * Real.log ((a : ℝ) / b) ∧
      (logS : ℝ) * Real.log ((a : ℝ) / b) ≤ ((logDivBiased a b).2 : ℝ) - (LOG_BIAS : ℝ) := by
  have hl2 := log2Pair_sound
  have hB_le_step : ∀ (A B : ℕ), 0 < B → B ≤ A → A < 2 * B →
      ((Nat.add (logRatDiv2 (Nat.mul 512 A) (Nat.mul (Nat.add 512 (Nat.div (Nat.mul 512 (Nat.sub A B)) B)) B)).1 (logTab512 (Nat.div (Nat.mul 512 (Nat.sub A B)) B)).1 : ℕ) : ℝ) ≤
        (logS : ℝ) * Real.log ((A : ℝ) / B) ∧
      (logS : ℝ) * Real.log ((A : ℝ) / B) ≤
        ((Nat.add (logRatDiv2 (Nat.mul 512 A) (Nat.mul (Nat.add 512 (Nat.div (Nat.mul 512 (Nat.sub A B)) B)) B)).2 (logTab512 (Nat.div (Nat.mul 512 (Nat.sub A B)) B)).2 : ℕ) : ℝ) := by
    intro A B hB hBA hA2
    set i := Nat.div (Nat.mul 512 (Nat.sub A B)) B
    have hi_eq : i = (512 * (A - B)) / B := rfl
    have hi512 : i < 512 := by rw [hi_eq, Nat.div_lt_iff_lt_mul hB]; omega
    have hiB : i * B ≤ 512 * (A - B) := by rw [hi_eq]; exact Nat.div_mul_le_self _ _
    have h1 : (512 + i) * B ≤ 512 * A := by
      have : 512 * (A - B) + 512 * B = 512 * A := by rw [← Nat.mul_add, Nat.sub_add_cancel hBA]
      nlinarith
    have h2 : 512 * A ≤ 2 * ((512 + i) * B) := by nlinarith
    have hB2 : 0 < (512 + i) * B := by positivity
    have hr := logRatDiv_sound (S := logS) (J := 2) logS_pos hB2 h1 h2
    rw [← logRatDiv2_eq] at hr
    have ht := logTab512_sound hi512
    have hB' : (0 : ℝ) < B := by exact_mod_cast hB
    have hA' : (0 : ℝ) < A := by have : 0 < A := lt_of_lt_of_le hB hBA; exact_mod_cast this
    have hi' : (0 : ℝ) < 512 + (i : ℝ) := by positivity
    have hlogAB : Real.log ((A : ℝ) / B) = Real.log (((512 + i : ℕ) : ℝ) / 512) +
        Real.log (((512 * A : ℕ) : ℝ) / ((512 + i) * B : ℕ)) := by
      have hpos1 : (0 : ℝ) < ((512 + i : ℕ) : ℝ) / 512 := by positivity
      have hpos2 : (0 : ℝ) < ((512 * A : ℕ) : ℝ) / ((512 + i) * B : ℕ) :=
        div_pos (by exact_mod_cast (show 0 < 512 * A by omega)) (by exact_mod_cast hB2)
      rw [← Real.log_mul hpos1.ne' hpos2.ne']; congr 1; push_cast; field_simp [hi'.ne', hB'.ne']
    rw [hlogAB, mul_add]
    have haddC : ∀ (x y : ℕ), ((Nat.add x y : ℕ) : ℝ) = (x : ℝ) + (y : ℝ) := fun x y => by
      change ((x + y : ℕ) : ℝ) = _; push_cast; rfl
    have hr' : ((logRatDiv2 (Nat.mul 512 A) (Nat.mul (Nat.add 512 i) B)).1 : ℝ) ≤
        (logS : ℝ) * Real.log (((512 * A : ℕ) : ℝ) / ((512 + i) * B : ℕ)) ∧
        (logS : ℝ) * Real.log (((512 * A : ℕ) : ℝ) / ((512 + i) * B : ℕ)) ≤
        ((logRatDiv2 (Nat.mul 512 A) (Nat.mul (Nat.add 512 i) B)).2 : ℝ) := hr
    rw [haddC, haddC]
    exact ⟨by linarith [hr'.1, ht.1], by linarith [hr'.2, ht.2]⟩
  have haddC : ∀ (x y : ℕ), ((Nat.add x y : ℕ) : ℝ) = (x : ℝ) + (y : ℝ) := fun x y => by
    change ((x + y : ℕ) : ℝ) = _; push_cast; rfl
  have hmulC : ∀ (x y : ℕ), ((Nat.mul x y : ℕ) : ℝ) = (x : ℝ) * (y : ℝ) := fun x y => by
    change ((x * y : ℕ) : ℝ) = _; push_cast; rfl
  have hsubC : ∀ (x y : ℕ), y ≤ x → ((Nat.sub x y : ℕ) : ℝ) = (x : ℝ) - (y : ℝ) := fun x y h => by
    change ((x - y : ℕ) : ℝ) = _; exact Nat.cast_sub h
  unfold logDivBiased
  cases hba : Nat.ble b a with
  | true =>
    dsimp only
    have hba' : b ≤ a := Nat.ble_eq.mp hba
    have hfp := findExpPos_spec hba' hlt1
    have hfp_eq : findExpPos a b = ((expPosStep a 1 2 (expPosStep a 2 4 (findExpPosHi a b))).1, a, (expPosStep a 1 2 (expPosStep a 2 4 (findExpPosHi a b))).2) := rfl
    rw [hfp_eq] at hfp
    dsimp only at hfp
    obtain ⟨hB, _, hle, hlt⟩ := hfp
    set s := expPosStep a 1 2 (expPosStep a 2 4 (findExpPosHi a b))
    have hBpos : 0 < s.2 := by rw [hB]; positivity
    have hble_f : Nat.ble 512 (Nat.div (Nat.mul 512 (Nat.sub a s.2)) s.2) = false := by
      have hlt512 : (512 * (a - s.2)) / s.2 < 512 := by rw [Nat.div_lt_iff_lt_mul hBpos]; omega
      cases hb0 : Nat.ble 512 (Nat.div (Nat.mul 512 (Nat.sub a s.2)) s.2) with
      | false => rfl
      | true => exfalso; have hge : 512 ≤ (512 * (a - s.2)) / s.2 := Nat.ble_eq.mp hb0; omega
    rcases hsEq : s with ⟨en, B⟩
    rw [hsEq] at hble_f hB hle hlt hBpos
    dsimp only at hble_f hB hle hlt hBpos ⊢
    rw [hble_f]; dsimp only
    have hstep := hB_le_step a B hBpos hle hlt
    rcases hrEq : logRatDiv2 (Nat.mul 512 a) (Nat.mul (Nat.add 512 (Nat.div (Nat.mul 512 (Nat.sub a B)) B)) B) with ⟨r1, r2⟩
    rcases htEq : logTab512 (Nat.div (Nat.mul 512 (Nat.sub a B)) B) with ⟨t1, t2⟩
    rw [hrEq, htEq] at hstep; dsimp only at hstep ⊢
    have hlog : Real.log ((a : ℝ) / b) = (en : ℝ) * Real.log 2 + Real.log ((a : ℝ) / B) := by
      have hratio : (a : ℝ) / b = (2 : ℝ) ^ en * ((a : ℝ) / B) := by
        rw [hB]; push_cast; have h2 : (2 : ℝ) ^ en ≠ 0 := by positivity
        have hb' : (0 : ℝ) < b := by exact_mod_cast hb
        field_simp [hb'.ne', h2]
      rw [hratio, Real.log_mul (by positivity) (div_pos (by exact_mod_cast ha) (by exact_mod_cast hBpos)).ne', Real.log_pow]
    have he' : (0 : ℝ) ≤ (en : ℝ) := Nat.cast_nonneg _
    have m1 : (en : ℝ) * (log2Pair.1 : ℝ) ≤ (logS : ℝ) * ((en : ℝ) * Real.log 2) := by
      have h := mul_le_mul_of_nonneg_left hl2.1 he'; linarith
    have m2 : (logS : ℝ) * ((en : ℝ) * Real.log 2) ≤ (en : ℝ) * (log2Pair.2 : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hl2.2 he'; linarith
    rw [hlog, mul_add]
    simp only [haddC, hmulC] at hstep ⊢
    exact ⟨by linarith [hstep.1, m1], by linarith [hstep.2, m2]⟩
  | false =>
    dsimp only
    have hab : a < b := Nat.lt_of_not_ge (fun hle => by
      have ht : Nat.ble b a = true := Nat.ble_eq.mpr hle
      rw [ht] at hba; cases hba)
    obtain ⟨hA, hltb, hleb⟩ := findExpNegCore_spec hab hlt2
    set s := findExpNegCore a b
    have hle_b : b ≤ Nat.mul s.2 2 := by change b ≤ s.2 * 2; omega
    have hlt_2b : Nat.mul s.2 2 < 2 * b := by change s.2 * 2 < 2 * b; omega
    have hble_f : Nat.ble 512 (Nat.div (Nat.mul 512 (Nat.sub (Nat.mul s.2 2) b)) b) = false := by
      have hlt512 : (512 * (Nat.mul s.2 2 - b)) / b < 512 := by rw [Nat.div_lt_iff_lt_mul hb]; omega
      cases hb0 : Nat.ble 512 (Nat.div (Nat.mul 512 (Nat.sub (Nat.mul s.2 2) b)) b) with
      | false => rfl
      | true => exfalso; have hge : 512 ≤ (512 * (Nat.mul s.2 2 - b)) / b := Nat.ble_eq.mp hb0; omega
    rcases hsEq : s with ⟨s1, s2⟩
    rw [hsEq] at hble_f hA hltb hleb hle_b hlt_2b
    dsimp only at hble_f hA hltb hleb hle_b hlt_2b ⊢
    rw [hble_f]; dsimp only
    have hstep := hB_le_step (Nat.mul s2 2) b hb hle_b hlt_2b
    set i := Nat.div (Nat.mul 512 (Nat.sub (Nat.mul s2 2) b)) b
    rcases hrEq : logRatDiv2 (Nat.mul 512 (Nat.mul s2 2)) (Nat.mul (Nat.add 512 i) b) with ⟨r1, r2⟩
    rcases htEq : logTab512 i with ⟨t1, t2⟩
    rw [hrEq, htEq] at hstep; dsimp only at hstep ⊢
    have hlog : Real.log ((a : ℝ) / b) = -(((s1 + 1 : ℕ) : ℝ) * Real.log 2) + Real.log (((Nat.mul s2 2 : ℕ) : ℝ) / b) := by
      have hratio : (a : ℝ) / b = ((2 : ℝ) ^ (s1 + 1))⁻¹ * (((Nat.mul s2 2 : ℕ) : ℝ) / b) := by
        have hA2 : Nat.mul s2 2 = a * 2 ^ (s1 + 1) := by change s2 * 2 = _; rw [hA, pow_succ, Nat.mul_assoc]
        rw [hA2]; push_cast; have h2 : (2 : ℝ) ^ (s1 + 1) ≠ 0 := by positivity
        have hb' : (0 : ℝ) < b := by exact_mod_cast hb
        field_simp [hb'.ne', h2]
      have hApos : 0 < Nat.mul s2 2 := by change 0 < s2 * 2; omega
      rw [hratio, Real.log_mul (by positivity) (div_pos (by exact_mod_cast hApos) (by exact_mod_cast hb)).ne', Real.log_inv, Real.log_pow]
    have hs1_le : s1 + 1 ≤ 129 := by
      by_contra hgt
      have hge129 : 129 ≤ s1 := by omega
      have hpow : 2 ^ 129 ≤ 2 ^ s1 := Nat.pow_le_pow_right (by decide) hge129
      have : a * 2 ^ 128 < a * 2 ^ 129 := by
        have : 2 ^ 128 < 2 ^ 129 := by decide
        exact Nat.mul_lt_mul_of_pos_left this ha
      have : a * 2 ^ 129 ≤ s2 := by rw [hA]; exact Nat.mul_le_mul_left a hpow
      omega
    have hsub_ok : (s1 + 1) * log2Pair.2 ≤ LOG_BIAS := by
      have h129 : 129 * log2Pair.2 ≤ LOG_BIAS := by decide
      have hmul : (s1 + 1) * log2Pair.2 ≤ 129 * log2Pair.2 := Nat.mul_le_mul_right _ hs1_le
      exact hmul.trans h129
    have hl2_le : log2Pair.1 ≤ log2Pair.2 := by decide
    have hsub_ok1 : (s1 + 1) * log2Pair.1 ≤ LOG_BIAS := (Nat.mul_le_mul_left _ hl2_le).trans hsub_ok
    have he' : (0 : ℝ) ≤ ((s1 + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have m1 : ((s1 + 1 : ℕ) : ℝ) * (log2Pair.1 : ℝ) ≤ (logS : ℝ) * (((s1 + 1 : ℕ) : ℝ) * Real.log 2) := by
      have h := mul_le_mul_of_nonneg_left hl2.1 he'; linarith
    have m2 : (logS : ℝ) * (((s1 + 1 : ℕ) : ℝ) * Real.log 2) ≤ ((s1 + 1 : ℕ) : ℝ) * (log2Pair.2 : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hl2.2 he'; linarith
    rw [hlog, mul_add, mul_neg]
    have hleL : Nat.mul (Nat.add s1 1) log2Pair.2 ≤ Nat.add LOG_BIAS (Nat.add r1 t1) :=
      hsub_ok.trans (Nat.le_add_right _ _)
    have hleR : Nat.mul (Nat.add s1 1) log2Pair.1 ≤ Nat.add LOG_BIAS (Nat.add r2 t2) :=
      hsub_ok1.trans (Nat.le_add_right _ _)
    rw [hsubC _ _ hleL, hsubC _ _ hleR]
    simp only [haddC, hmulC, Nat.cast_add, Nat.cast_one] at hstep m1 m2 ⊢
    exact ⟨by linarith [hstep.1, m2], by linarith [hstep.2, m1]⟩

end AuxCommon

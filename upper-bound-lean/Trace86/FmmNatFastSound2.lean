module

public import Trace86.FmmNatFastSound

@[expose] public section

open Real AuxCore

namespace Trace86.Fmm

lemma nat_pow_step_lo {p : ℝ} {pLo pl : ℕ} {r : ℕ}
    (hpLo : (pLo : ℝ) / S ≤ p) (hpl : (pl : ℝ) / S ≤ p ^ r) :
    ((Nat.div (Nat.mul pl pLo) S : ℕ) : ℝ) / S ≤ p ^ (r + 1) := by
  rw [pow_succ]; exact nat_pow_mul_lo hpl hpLo

lemma nat_pow_step_hi {p : ℝ} {pHi ph : ℕ} {r : ℕ}
    (hp0 : 0 ≤ p) (hpHi : p ≤ (pHi : ℝ) / S) (hph : p ^ r ≤ (ph : ℝ) / S) :
    p ^ (r + 1) ≤ ((Nat.div (Nat.add (Nat.mul ph pHi) Sm1) S : ℕ) : ℝ) / S := by
  rw [pow_succ]; exact nat_pow_mul_hi (pow_nonneg hp0 r) hp0 hph hpHi

lemma nat_pow_0_lo (p : ℝ) : ((S : ℕ) : ℝ) / (S : ℝ) ≤ p ^ 0 := by
  rw [pow_zero, div_self Sr_pos.ne']

lemma nat_pow_0_hi (p : ℝ) : p ^ 0 ≤ ((S : ℕ) : ℝ) / (S : ℝ) := by
  rw [pow_zero, div_self Sr_pos.ne']

lemma signed_pow_even (neg : Bool) (p : ℝ) (k : ℕ) :
    (if neg then -p else p) ^ (2 * k) = p ^ (2 * k) := by
  cases neg <;> simp [pow_mul]

lemma signed_pow_odd (neg : Bool) (p : ℝ) (k : ℕ) :
    (if neg then -p else p) ^ (2 * k + 1) = if neg then -(p ^ (2 * k + 1)) else p ^ (2 * k + 1) := by
  cases neg
  · simp
  · simp [pow_succ, pow_mul]

private lemma nat_add_eq_zero_iff {a b : ℕ} (h : Nat.add a b = 0) : a = 0 ∧ b = 0 := by
  change a + b = 0 at h; omega

private lemma natConvCoeff_le_mul' {as bs : List ℕ} {n MA MB k : ℕ}
    (ha : as.length = n) (hb : bs.length = n)
    (haM : ∀ i < n, as.getD i 0 ≤ MA) (hbM : ∀ j < n, bs.getD j 0 ≤ MB) :
    natConvCoeff as bs k ≤ n * (MA * MB) := by
  unfold natConvCoeff; rw [ha, hb]
  have h1 : ∀ i ∈ Finset.range n,
      (∑ j ∈ Finset.range n, if i + j = k then as.getD i 0 * bs.getD j 0 else 0) ≤ MA * MB := by
    intro i hi; have hin : i < n := Finset.mem_range.mp hi
    by_cases h : i ≤ k ∧ k - i < n
    · rw [Finset.sum_eq_single (k - i)]
      · rw [ite_eq_left (by omega)]; exact Nat.mul_le_mul (haM i hin) (hbM (k - i) h.2)
      · intro j _ hne; rw [ite_eq_right (by omega)]
      · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr h.2)
    · rw [Finset.sum_eq_zero]
      · exact Nat.zero_le _
      · intro j hj; have hjn := Finset.mem_range.mp hj; rw [ite_eq_right (by omega)]
  exact (Finset.sum_le_sum h1).trans (by simp [Finset.sum_const])

private lemma packBase_mul_extract {B n MA MB : ℕ} {as bs : List ℕ}
    (hB : 0 < B) (hBound : n * (MA * MB) < B)
    (ha : as.length = n) (hb : bs.length = n)
    (haM : ∀ i < n, as.getD i 0 ≤ MA) (hbM : ∀ j < n, bs.getD j 0 ≤ MB)
    {k : ℕ} (hk : k < n) :
    ((Nat.mul (packBase B as) (packBase B bs)) / B ^ k) % B = natConvCoeff as bs k := by
  change ((packBase B as * packBase B bs) / B ^ k) % B = _
  rw [packBase_mul_eq]
  exact radix_extract hB
    (fun m _ => lt_of_le_of_lt (natConvCoeff_le_mul' ha hb haM hbM) hBound)
    (by omega)

private lemma binom_meta_fast :
    0 < B_BIN ∧ 15 * ((2 * M_BIN) * (2 * M_BIN)) < B_BIN ∧
    15 * (M_BIN * (2 * M_BIN)) < B_BIN ∧ 15 * (M_BIN * M_BIN) < B_BIN ∧
    MM_BIN = M_BIN * M_BIN ∧
    (List.range 15).all (fun k =>
      (List.range (k + 1)).all (fun i =>
        f14List.getD i 0 * f14List.getD (k - i) 0 == Nat.choose k i * (fact14 * f14List.getD k 0))) = true ∧
    (List.range 15).all (fun k =>
      binomDens14.getD k 0 == S * (fact14 * f14List.getD k 0) && decide (0 < binomDens14.getD k 0)) = true := by
  decide

lemma nat_add_eq (a b : ℕ) : Nat.add a b = a + b := rfl
lemma nat_mul_eq (a b : ℕ) : Nat.mul a b = a * b := rfl
lemma nat_div_eq (a b : ℕ) : Nat.div a b = a / b := rfl
lemma nat_mod_eq (a b : ℕ) : Nat.mod a b = a % b := rfl
lemma nat_add_mul_zero (a B : ℕ) : Nat.add a (Nat.mul B 0) = a := by
  change a + B * 0 = a; omega

theorem list_eq_15 {α : Type*} {l : List α} (h : l.length = 15) :
    ∃ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14,
      l = [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14] := by
  cases l with | nil => simp at h | cons x0 l =>
  cases l with | nil => simp at h | cons x1 l =>
  cases l with | nil => simp at h | cons x2 l =>
  cases l with | nil => simp at h | cons x3 l =>
  cases l with | nil => simp at h | cons x4 l =>
  cases l with | nil => simp at h | cons x5 l =>
  cases l with | nil => simp at h | cons x6 l =>
  cases l with | nil => simp at h | cons x7 l =>
  cases l with | nil => simp at h | cons x8 l =>
  cases l with | nil => simp at h | cons x9 l =>
  cases l with | nil => simp at h | cons x10 l =>
  cases l with | nil => simp at h | cons x11 l =>
  cases l with | nil => simp at h | cons x12 l =>
  cases l with | nil => simp at h | cons x13 l =>
  cases l with | nil => simp at h | cons x14 l =>
  cases l with | cons _ _ => simp at h | nil =>
  exact ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, rfl⟩

theorem list_ge_7 {α : Type*} {l : List α} (h : 7 ≤ l.length) :
    ∃ x0 x1 x2 x3 x4 x5 x6 tl, l = x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: tl := by
  cases l with | nil => simp at h | cons x0 l =>
  cases l with | nil => simp at h | cons x1 l =>
  cases l with | nil => simp at h | cons x2 l =>
  cases l with | nil => simp at h | cons x3 l =>
  cases l with | nil => simp at h | cons x4 l =>
  cases l with | nil => simp at h | cons x5 l =>
  cases l with | nil => simp at h | cons x6 tl =>
  exact ⟨x0, x1, x2, x3, x4, x5, x6, tl, rfl⟩

theorem packBase_horner15 (B a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : ℕ) :
    Nat.add a0 (Nat.mul B (Nat.add a1 (Nat.mul B (Nat.add a2 (Nat.mul B (Nat.add a3
      (Nat.mul B (Nat.add a4 (Nat.mul B (Nat.add a5 (Nat.mul B (Nat.add a6 (Nat.mul B
        (Nat.add a7 (Nat.mul B (Nat.add a8 (Nat.mul B (Nat.add a9 (Nat.mul B (Nat.add a10
          (Nat.mul B (Nat.add a11 (Nat.mul B (Nat.add a12 (Nat.mul B (Nat.add a13
            (Nat.mul B a14))))))))))))))))))))))))))) =
    packBase B [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14] := by
  simp only [packBase, nat_add_mul_zero]

theorem packBase_horner14 (B a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : ℕ) :
    Nat.add a0 (Nat.mul B (Nat.add a1 (Nat.mul B (Nat.add a2 (Nat.mul B (Nat.add a3
      (Nat.mul B (Nat.add a4 (Nat.mul B (Nat.add a5 (Nat.mul B (Nat.add a6 (Nat.mul B
        (Nat.add a7 (Nat.mul B (Nat.add a8 (Nat.mul B (Nat.add a9 (Nat.mul B (Nat.add a10
          (Nat.mul B (Nat.add a11 (Nat.mul B (Nat.add a12 (Nat.mul B a13))))))))))))))))))))))))) =
    packBase B [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13] := by
  simp only [packBase, nat_add_mul_zero]

theorem packBase_horner7 (B a0 a1 a2 a3 a4 a5 a6 : ℕ) :
    Nat.add a0 (Nat.mul B (Nat.add a1 (Nat.mul B (Nat.add a2 (Nat.mul B (Nat.add a3
      (Nat.mul B (Nat.add a4 (Nat.mul B (Nat.add a5 (Nat.mul B a6))))))))))) =
    packBase B [a0, a1, a2, a3, a4, a5, a6] := by
  simp only [packBase, nat_add_mul_zero]

private lemma mr_wrap_even (q : ℕ × ℕ × ℕ × ℕ) {M c i k : ℕ} {neg : Bool} {p fx : ℝ}
    (hc : f14List.getD i 0 = c) (hi : i = 2 * k)
    (h : q.2.1 ≤ 2 * M ∧ q.2.2.1 ≤ M ∧ ((q.2.1 : ℤ) - (M : ℤ)).natAbs = q.2.2.2 ∧
      |fx * p ^ i * (c : ℝ) * (S : ℝ) - (((q.2.1 : ℤ) - (M : ℤ) : ℤ) : ℝ)| ≤ (q.2.2.1 : ℝ)) :
    q.2.1 ≤ 2 * M ∧ q.2.2.1 ≤ M ∧ ((q.2.1 : ℤ) - (M : ℤ)).natAbs = q.2.2.2 ∧
    q.2.2.2 ≤ M ∧ Nat.add q.2.2.2 q.2.2.1 = q.2.2.2 + q.2.2.1 ∧ Nat.add q.2.2.2 q.2.2.1 ≤ 2 * M ∧
    |(S : ℝ) * ((f14List.getD i 0 : ℝ) * ((if neg then -p else p) ^ i * fx)) -
      (((q.2.1 : ℤ) - (M : ℤ) : ℤ) : ℝ)| ≤ (q.2.2.1 : ℝ) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, h3, by omega, rfl, by change q.2.2.2 + q.2.2.1 ≤ 2 * M; omega, ?_⟩
  rw [hc, hi, signed_pow_even, ← hi]
  convert h4 using 2; ring

private lemma mr_wrap_odd (q : ℕ × ℕ × ℕ × ℕ) {M c i k : ℕ} {neg : Bool} {p fx : ℝ}
    (hc : f14List.getD i 0 = c) (hi : i = 2 * k + 1)
    (h : q.2.1 ≤ 2 * M ∧ q.2.2.1 ≤ M ∧ ((q.2.1 : ℤ) - (M : ℤ)).natAbs = q.2.2.2 ∧
      |fx * (if neg then -(p ^ i) else p ^ i) * (c : ℝ) * (S : ℝ) - (((q.2.1 : ℤ) - (M : ℤ) : ℤ) : ℝ)| ≤ (q.2.2.1 : ℝ)) :
    q.2.1 ≤ 2 * M ∧ q.2.2.1 ≤ M ∧ ((q.2.1 : ℤ) - (M : ℤ)).natAbs = q.2.2.2 ∧
    q.2.2.2 ≤ M ∧ Nat.add q.2.2.2 q.2.2.1 = q.2.2.2 + q.2.2.1 ∧ Nat.add q.2.2.2 q.2.2.1 ≤ 2 * M ∧
    |(S : ℝ) * ((f14List.getD i 0 : ℝ) * ((if neg then -p else p) ^ i * fx)) -
      (((q.2.1 : ℤ) - (M : ℤ) : ℤ) : ℝ)| ≤ (q.2.2.1 : ℝ) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, h3, by omega, rfl, by change q.2.2.2 + q.2.2.1 ≤ 2 * M; omega, ?_⟩
  rw [hc, hi, signed_pow_odd, ← hi]
  convert h4 using 2; ring

private lemma mr_wrap3_even (q : ℕ × ℕ × ℕ × ℕ) {M c i k : ℕ} {neg : Bool} {p : ℝ}
    (hc : f14List.getD i 0 = c) (hi : i = 2 * k)
    (h : q.2.1 ≤ 2 * M ∧ q.2.2.1 ≤ M ∧ ((q.2.1 : ℤ) - (M : ℤ)).natAbs = q.2.2.2 ∧
      |p ^ i * (c : ℝ) * (S : ℝ) - (((q.2.1 : ℤ) - (M : ℤ) : ℤ) : ℝ)| ≤ (q.2.2.1 : ℝ)) :
    q.2.1 ≤ 2 * M ∧ q.2.2.1 ≤ M ∧ ((q.2.1 : ℤ) - (M : ℤ)).natAbs = q.2.2.2 ∧ q.2.2.2 ≤ M ∧
    |(S : ℝ) * ((f14List.getD i 0 : ℝ) * (if neg then -p else p) ^ i) -
      (((q.2.1 : ℤ) - (M : ℤ) : ℤ) : ℝ)| ≤ (q.2.2.1 : ℝ) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, h3, by omega, ?_⟩
  rw [hc, hi, signed_pow_even, ← hi]
  convert h4 using 2; ring

private lemma mr_wrap3_odd (q : ℕ × ℕ × ℕ × ℕ) {M c i k : ℕ} {neg : Bool} {p : ℝ}
    (hc : f14List.getD i 0 = c) (hi : i = 2 * k + 1)
    (h : q.2.1 ≤ 2 * M ∧ q.2.2.1 ≤ M ∧ ((q.2.1 : ℤ) - (M : ℤ)).natAbs = q.2.2.2 ∧
      |(if neg then -(p ^ i) else p ^ i) * (c : ℝ) * (S : ℝ) - (((q.2.1 : ℤ) - (M : ℤ) : ℤ) : ℝ)| ≤ (q.2.2.1 : ℝ)) :
    q.2.1 ≤ 2 * M ∧ q.2.2.1 ≤ M ∧ ((q.2.1 : ℤ) - (M : ℤ)).natAbs = q.2.2.2 ∧ q.2.2.2 ≤ M ∧
    |(S : ℝ) * ((f14List.getD i 0 : ℝ) * (if neg then -p else p) ^ i) -
      (((q.2.1 : ℤ) - (M : ℤ) : ℤ) : ℝ)| ≤ (q.2.2.1 : ℝ) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, h3, by omega, ?_⟩
  rw [hc, hi, signed_pow_odd, ← hi]
  convert h4 using 2; ring

theorem pack15IvPowBin_spec {pLo pHi : ℕ} {neg : Bool} {xs : List Iv} {p : ℝ} {fx : ℕ → ℝ}
    {pa pra pma phb : ℕ} {sAs : List ℕ}
    (hxLen : xs.length = 15) (hfx : ∀ i < 15, InIv (fx i) (xs.getD i ivZero))
    (hp0 : 0 ≤ p) (hpLo : (pLo : ℝ) / S ≤ p) (hpHi : p ≤ (pHi : ℝ) / S)
    (heq : pack15IvPowBin pLo pHi neg xs = (0, pa, pra, pma, phb, sAs)) :
    let ps : ℝ := if neg then -p else p
    ∃ (mA rA aA hA : List ℕ),
      mA.length = 15 ∧ rA.length = 15 ∧ aA.length = 15 ∧ hA.length = 15 ∧
      pa = packBase B_BIN mA ∧ pra = packBase B_BIN rA ∧
      pma = packBase B_BIN aA ∧ phb = packBase B_BIN hA ∧
      sAs.length = 15 ∧
      (∀ k < 15, sAs.getD k 0 = ∑ i ∈ Finset.range (k + 1), mA.getD i 0) ∧
      (∀ i < 15, mA.getD i 0 ≤ 2 * M_BIN ∧ rA.getD i 0 ≤ M_BIN ∧
        ((mA.getD i 0 : ℤ) - (M_BIN : ℤ)).natAbs = aA.getD i 0 ∧
        aA.getD i 0 ≤ M_BIN ∧ hA.getD i 0 = aA.getD i 0 + rA.getD i 0 ∧ hA.getD i 0 ≤ 2 * M_BIN ∧
        |(S : ℝ) * ((f14List.getD i 0 : ℝ) * (ps ^ i * fx i)) -
          (((mA.getD i 0 : ℤ) - (M_BIN : ℤ) : ℤ) : ℝ)| ≤ (rA.getD i 0 : ℝ)) := by
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, rfl⟩ := list_eq_15 hxLen
  delta pack15IvPowBin at heq
  dsimp (config := { zeta := false }) only at heq
  extract_lets pl0 pl1 ph1 pl2 ph2 pl3 ph3 pl4 ph4 pl5 ph5 pl6 ph6 pl7 ph7 pl8 ph8 pl9 ph9
    pl10 ph10 pl11 ph11 pl12 ph12 pl13 ph13 pl14 ph14
    q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14
    bad pa' pra' pma' phb' s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 at heq
  injection heq with hbad hrest; injection hrest with hpa hrest; injection hrest with hpra hrest
  injection hrest with hpma hrest; injection hrest with hphb hsAs
  subst hpa hpra hpma hphb hsAs
  have hl0 : (pl0 : ℝ) / S ≤ p ^ 0 := nat_pow_0_lo p; have hh0 : p ^ 0 ≤ (pl0 : ℝ) / S := nat_pow_0_hi p
  clear_value pl0
  have hl1 : (pl1 : ℝ) / S ≤ p ^ 1 := nat_pow_step_lo hpLo hl0; have hh1 : p ^ 1 ≤ (ph1 : ℝ) / S := nat_pow_step_hi hp0 hpHi hh0
  have hl2 : (pl2 : ℝ) / S ≤ p ^ 2 := nat_pow_step_lo hpLo hl1; have hh2 : p ^ 2 ≤ (ph2 : ℝ) / S := nat_pow_step_hi hp0 hpHi hh1
  have hl3 : (pl3 : ℝ) / S ≤ p ^ 3 := nat_pow_step_lo hpLo hl2; have hh3 : p ^ 3 ≤ (ph3 : ℝ) / S := nat_pow_step_hi hp0 hpHi hh2
  have hl4 : (pl4 : ℝ) / S ≤ p ^ 4 := nat_pow_step_lo hpLo hl3; have hh4 : p ^ 4 ≤ (ph4 : ℝ) / S := nat_pow_step_hi hp0 hpHi hh3
  have hl5 : (pl5 : ℝ) / S ≤ p ^ 5 := nat_pow_step_lo hpLo hl4; have hh5 : p ^ 5 ≤ (ph5 : ℝ) / S := nat_pow_step_hi hp0 hpHi hh4
  have hl6 : (pl6 : ℝ) / S ≤ p ^ 6 := nat_pow_step_lo hpLo hl5; have hh6 : p ^ 6 ≤ (ph6 : ℝ) / S := nat_pow_step_hi hp0 hpHi hh5
  have hl7 : (pl7 : ℝ) / S ≤ p ^ 7 := nat_pow_step_lo hpLo hl6; have hh7 : p ^ 7 ≤ (ph7 : ℝ) / S := nat_pow_step_hi hp0 hpHi hh6
  have hl8 : (pl8 : ℝ) / S ≤ p ^ 8 := nat_pow_step_lo hpLo hl7; have hh8 : p ^ 8 ≤ (ph8 : ℝ) / S := nat_pow_step_hi hp0 hpHi hh7
  have hl9 : (pl9 : ℝ) / S ≤ p ^ 9 := nat_pow_step_lo hpLo hl8; have hh9 : p ^ 9 ≤ (ph9 : ℝ) / S := nat_pow_step_hi hp0 hpHi hh8
  have hl10 : (pl10 : ℝ) / S ≤ p ^ 10 := nat_pow_step_lo hpLo hl9; have hh10 : p ^ 10 ≤ (ph10 : ℝ) / S := nat_pow_step_hi hp0 hpHi hh9
  have hl11 : (pl11 : ℝ) / S ≤ p ^ 11 := nat_pow_step_lo hpLo hl10; have hh11 : p ^ 11 ≤ (ph11 : ℝ) / S := nat_pow_step_hi hp0 hpHi hh10
  have hl12 : (pl12 : ℝ) / S ≤ p ^ 12 := nat_pow_step_lo hpLo hl11; have hh12 : p ^ 12 ≤ (ph12 : ℝ) / S := nat_pow_step_hi hp0 hpHi hh11
  have hl13 : (pl13 : ℝ) / S ≤ p ^ 13 := nat_pow_step_lo hpLo hl12; have hh13 : p ^ 13 ≤ (ph13 : ℝ) / S := nat_pow_step_hi hp0 hpHi hh12
  have hl14 : (pl14 : ℝ) / S ≤ p ^ 14 := nat_pow_step_lo hpLo hl13; have hh14 : p ^ 14 ≤ (ph14 : ℝ) / S := nat_pow_step_hi hp0 hpHi hh13
  have hb0 : q0.1 = 0 := (nat_add_eq_zero_iff hbad).1; have hbad := (nat_add_eq_zero_iff hbad).2
  have hb1 : q1.1 = 0 := (nat_add_eq_zero_iff hbad).1; have hbad := (nat_add_eq_zero_iff hbad).2
  have hb2 : q2.1 = 0 := (nat_add_eq_zero_iff hbad).1; have hbad := (nat_add_eq_zero_iff hbad).2
  have hb3 : q3.1 = 0 := (nat_add_eq_zero_iff hbad).1; have hbad := (nat_add_eq_zero_iff hbad).2
  have hb4 : q4.1 = 0 := (nat_add_eq_zero_iff hbad).1; have hbad := (nat_add_eq_zero_iff hbad).2
  have hb5 : q5.1 = 0 := (nat_add_eq_zero_iff hbad).1; have hbad := (nat_add_eq_zero_iff hbad).2
  have hb6 : q6.1 = 0 := (nat_add_eq_zero_iff hbad).1; have hbad := (nat_add_eq_zero_iff hbad).2
  have hb7 : q7.1 = 0 := (nat_add_eq_zero_iff hbad).1; have hbad := (nat_add_eq_zero_iff hbad).2
  have hb8 : q8.1 = 0 := (nat_add_eq_zero_iff hbad).1; have hbad := (nat_add_eq_zero_iff hbad).2
  have hb9 : q9.1 = 0 := (nat_add_eq_zero_iff hbad).1; have hbad := (nat_add_eq_zero_iff hbad).2
  have hb10 : q10.1 = 0 := (nat_add_eq_zero_iff hbad).1; have hbad := (nat_add_eq_zero_iff hbad).2
  have hb11 : q11.1 = 0 := (nat_add_eq_zero_iff hbad).1; have hbad := (nat_add_eq_zero_iff hbad).2
  have hb12 : q12.1 = 0 := (nat_add_eq_zero_iff hbad).1; have hbad := (nat_add_eq_zero_iff hbad).2
  have hb13 : q13.1 = 0 := (nat_add_eq_zero_iff hbad).1; have hb14 : q14.1 = 0 := (nat_add_eq_zero_iff hbad).2
  have hq0 := mr_wrap_even q0 (i := 0) (k := 0) (neg := neg) rfl rfl (ivMulNatPosMR_spec (hfx 0 (by omega)) (pow_nonneg hp0 0) hl0 hh0 hb0)
  have hq1 := mr_wrap_odd q1 (i := 1) (k := 0) (neg := neg) rfl rfl (ivMulNatMR_spec (hfx 1 (by omega)) (pow_nonneg hp0 1) hl1 hh1 hb1)
  have hq2 := mr_wrap_even q2 (i := 2) (k := 1) (neg := neg) rfl rfl (ivMulNatPosMR_spec (hfx 2 (by omega)) (pow_nonneg hp0 2) hl2 hh2 hb2)
  have hq3 := mr_wrap_odd q3 (i := 3) (k := 1) (neg := neg) rfl rfl (ivMulNatMR_spec (hfx 3 (by omega)) (pow_nonneg hp0 3) hl3 hh3 hb3)
  have hq4 := mr_wrap_even q4 (i := 4) (k := 2) (neg := neg) rfl rfl (ivMulNatPosMR_spec (hfx 4 (by omega)) (pow_nonneg hp0 4) hl4 hh4 hb4)
  have hq5 := mr_wrap_odd q5 (i := 5) (k := 2) (neg := neg) rfl rfl (ivMulNatMR_spec (hfx 5 (by omega)) (pow_nonneg hp0 5) hl5 hh5 hb5)
  have hq6 := mr_wrap_even q6 (i := 6) (k := 3) (neg := neg) rfl rfl (ivMulNatPosMR_spec (hfx 6 (by omega)) (pow_nonneg hp0 6) hl6 hh6 hb6)
  have hq7 := mr_wrap_odd q7 (i := 7) (k := 3) (neg := neg) rfl rfl (ivMulNatMR_spec (hfx 7 (by omega)) (pow_nonneg hp0 7) hl7 hh7 hb7)
  have hq8 := mr_wrap_even q8 (i := 8) (k := 4) (neg := neg) rfl rfl (ivMulNatPosMR_spec (hfx 8 (by omega)) (pow_nonneg hp0 8) hl8 hh8 hb8)
  have hq9 := mr_wrap_odd q9 (i := 9) (k := 4) (neg := neg) rfl rfl (ivMulNatMR_spec (hfx 9 (by omega)) (pow_nonneg hp0 9) hl9 hh9 hb9)
  have hq10 := mr_wrap_even q10 (i := 10) (k := 5) (neg := neg) rfl rfl (ivMulNatPosMR_spec (hfx 10 (by omega)) (pow_nonneg hp0 10) hl10 hh10 hb10)
  have hq11 := mr_wrap_odd q11 (i := 11) (k := 5) (neg := neg) rfl rfl (ivMulNatMR_spec (hfx 11 (by omega)) (pow_nonneg hp0 11) hl11 hh11 hb11)
  have hq12 := mr_wrap_even q12 (i := 12) (k := 6) (neg := neg) rfl rfl (ivMulNatPosMR_spec (hfx 12 (by omega)) (pow_nonneg hp0 12) hl12 hh12 hb12)
  have hq13 := mr_wrap_odd q13 (i := 13) (k := 6) (neg := neg) rfl rfl (ivMulNatMR_spec (hfx 13 (by omega)) (pow_nonneg hp0 13) hl13 hh13 hb13)
  have hq14 := mr_wrap_even q14 (i := 14) (k := 7) (neg := neg) rfl rfl (ivMulNatPosMR_spec (hfx 14 (by omega)) (pow_nonneg hp0 14) hl14 hh14 hb14)
  clear_value pl1 ph1 pl2 ph2 pl3 ph3 pl4 ph4 pl5 ph5 pl6 ph6 pl7 ph7 pl8 ph8 pl9 ph9
    pl10 ph10 pl11 ph11 pl12 ph12 pl13 ph13 pl14 ph14
    q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14
  refine ⟨[q0.2.1, q1.2.1, q2.2.1, q3.2.1, q4.2.1, q5.2.1, q6.2.1, q7.2.1, q8.2.1, q9.2.1, q10.2.1, q11.2.1, q12.2.1, q13.2.1, q14.2.1],
          [q0.2.2.1, q1.2.2.1, q2.2.2.1, q3.2.2.1, q4.2.2.1, q5.2.2.1, q6.2.2.1, q7.2.2.1, q8.2.2.1, q9.2.2.1, q10.2.2.1, q11.2.2.1, q12.2.2.1, q13.2.2.1, q14.2.2.1],
          [q0.2.2.2, q1.2.2.2, q2.2.2.2, q3.2.2.2, q4.2.2.2, q5.2.2.2, q6.2.2.2, q7.2.2.2, q8.2.2.2, q9.2.2.2, q10.2.2.2, q11.2.2.2, q12.2.2.2, q13.2.2.2, q14.2.2.2],
          [Nat.add q0.2.2.2 q0.2.2.1, Nat.add q1.2.2.2 q1.2.2.1, Nat.add q2.2.2.2 q2.2.2.1, Nat.add q3.2.2.2 q3.2.2.1,
           Nat.add q4.2.2.2 q4.2.2.1, Nat.add q5.2.2.2 q5.2.2.1, Nat.add q6.2.2.2 q6.2.2.1, Nat.add q7.2.2.2 q7.2.2.1,
           Nat.add q8.2.2.2 q8.2.2.1, Nat.add q9.2.2.2 q9.2.2.1, Nat.add q10.2.2.2 q10.2.2.1, Nat.add q11.2.2.2 q11.2.2.1,
           Nat.add q12.2.2.2 q12.2.2.1, Nat.add q13.2.2.2 q13.2.2.1, Nat.add q14.2.2.2 q14.2.2.1],
          rfl, rfl, rfl, rfl,
          packBase_horner15 .., packBase_horner15 .., packBase_horner15 .., packBase_horner15 ..,
          rfl, ?_, ?_⟩
  · intro k hk
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 =>
      simp only [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14,
        Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        List.getD_cons_zero, List.getD_cons_succ, nat_add_eq]
    | n + 15 => omega
  · intro i hi
    match i with
    | 0 => exact hq0 | 1 => exact hq1 | 2 => exact hq2 | 3 => exact hq3 | 4 => exact hq4
    | 5 => exact hq5 | 6 => exact hq6 | 7 => exact hq7 | 8 => exact hq8 | 9 => exact hq9
    | 10 => exact hq10 | 11 => exact hq11 | 12 => exact hq12 | 13 => exact hq13 | 14 => exact hq14
    | n + 15 => omega

private lemma pack15_pure_core {p : ℝ} {neg : Bool} {pa pra pma : ℕ} {sAs : List ℕ}
    (q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 : ℕ × ℕ × ℕ × ℕ)
    (heq :
      (Nat.add q0.1 (Nat.add q1.1 (Nat.add q2.1 (Nat.add q3.1 (Nat.add q4.1 (Nat.add q5.1 (Nat.add q6.1 (Nat.add q7.1 (Nat.add q8.1 (Nat.add q9.1 (Nat.add q10.1 (Nat.add q11.1 (Nat.add q12.1 (Nat.add q13.1 q14.1))))))))))))),
       Nat.add q0.2.1 (Nat.mul B_BIN (Nat.add q1.2.1 (Nat.mul B_BIN (Nat.add q2.2.1 (Nat.mul B_BIN (Nat.add q3.2.1 (Nat.mul B_BIN (Nat.add q4.2.1 (Nat.mul B_BIN (Nat.add q5.2.1 (Nat.mul B_BIN (Nat.add q6.2.1 (Nat.mul B_BIN (Nat.add q7.2.1 (Nat.mul B_BIN (Nat.add q8.2.1 (Nat.mul B_BIN (Nat.add q9.2.1 (Nat.mul B_BIN (Nat.add q10.2.1 (Nat.mul B_BIN (Nat.add q11.2.1 (Nat.mul B_BIN (Nat.add q12.2.1 (Nat.mul B_BIN (Nat.add q13.2.1 (Nat.mul B_BIN q14.2.1))))))))))))))))))))))))))),
       Nat.add q0.2.2.1 (Nat.mul B_BIN (Nat.add q1.2.2.1 (Nat.mul B_BIN (Nat.add q2.2.2.1 (Nat.mul B_BIN (Nat.add q3.2.2.1 (Nat.mul B_BIN (Nat.add q4.2.2.1 (Nat.mul B_BIN (Nat.add q5.2.2.1 (Nat.mul B_BIN (Nat.add q6.2.2.1 (Nat.mul B_BIN (Nat.add q7.2.2.1 (Nat.mul B_BIN (Nat.add q8.2.2.1 (Nat.mul B_BIN (Nat.add q9.2.2.1 (Nat.mul B_BIN (Nat.add q10.2.2.1 (Nat.mul B_BIN (Nat.add q11.2.2.1 (Nat.mul B_BIN (Nat.add q12.2.2.1 (Nat.mul B_BIN (Nat.add q13.2.2.1 (Nat.mul B_BIN q14.2.2.1))))))))))))))))))))))))))),
       Nat.add q0.2.2.2 (Nat.mul B_BIN (Nat.add q1.2.2.2 (Nat.mul B_BIN (Nat.add q2.2.2.2 (Nat.mul B_BIN (Nat.add q3.2.2.2 (Nat.mul B_BIN (Nat.add q4.2.2.2 (Nat.mul B_BIN (Nat.add q5.2.2.2 (Nat.mul B_BIN (Nat.add q6.2.2.2 (Nat.mul B_BIN (Nat.add q7.2.2.2 (Nat.mul B_BIN (Nat.add q8.2.2.2 (Nat.mul B_BIN (Nat.add q9.2.2.2 (Nat.mul B_BIN (Nat.add q10.2.2.2 (Nat.mul B_BIN (Nat.add q11.2.2.2 (Nat.mul B_BIN (Nat.add q12.2.2.2 (Nat.mul B_BIN (Nat.add q13.2.2.2 (Nat.mul B_BIN q14.2.2.2))))))))))))))))))))))))))),
       let s0 := q0.2.1; let s1 := Nat.add s0 q1.2.1; let s2 := Nat.add s1 q2.2.1; let s3 := Nat.add s2 q3.2.1
       let s4 := Nat.add s3 q4.2.1; let s5 := Nat.add s4 q5.2.1; let s6 := Nat.add s5 q6.2.1; let s7 := Nat.add s6 q7.2.1
       let s8 := Nat.add s7 q8.2.1; let s9 := Nat.add s8 q9.2.1; let s10 := Nat.add s9 q10.2.1; let s11 := Nat.add s10 q11.2.1
       let s12 := Nat.add s11 q12.2.1; let s13 := Nat.add s12 q13.2.1; let s14 := Nat.add s13 q14.2.1
       [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14]) = (0, pa, pra, pma, sAs))
    (h0 : q0.1 = 0 → q0.2.1 ≤ 2 * M_BIN ∧ q0.2.2.1 ≤ M_BIN ∧ ((q0.2.1 : ℤ) - (M_BIN : ℤ)).natAbs = q0.2.2.2 ∧ q0.2.2.2 ≤ M_BIN ∧ |(S : ℝ) * ((f14List.getD 0 0 : ℝ) * (if neg then -p else p) ^ 0) - (((q0.2.1 : ℤ) - (M_BIN : ℤ) : ℤ) : ℝ)| ≤ (q0.2.2.1 : ℝ))
    (h1 : q1.1 = 0 → q1.2.1 ≤ 2 * M_BIN ∧ q1.2.2.1 ≤ M_BIN ∧ ((q1.2.1 : ℤ) - (M_BIN : ℤ)).natAbs = q1.2.2.2 ∧ q1.2.2.2 ≤ M_BIN ∧ |(S : ℝ) * ((f14List.getD 1 0 : ℝ) * (if neg then -p else p) ^ 1) - (((q1.2.1 : ℤ) - (M_BIN : ℤ) : ℤ) : ℝ)| ≤ (q1.2.2.1 : ℝ))
    (h2 : q2.1 = 0 → q2.2.1 ≤ 2 * M_BIN ∧ q2.2.2.1 ≤ M_BIN ∧ ((q2.2.1 : ℤ) - (M_BIN : ℤ)).natAbs = q2.2.2.2 ∧ q2.2.2.2 ≤ M_BIN ∧ |(S : ℝ) * ((f14List.getD 2 0 : ℝ) * (if neg then -p else p) ^ 2) - (((q2.2.1 : ℤ) - (M_BIN : ℤ) : ℤ) : ℝ)| ≤ (q2.2.2.1 : ℝ))
    (h3 : q3.1 = 0 → q3.2.1 ≤ 2 * M_BIN ∧ q3.2.2.1 ≤ M_BIN ∧ ((q3.2.1 : ℤ) - (M_BIN : ℤ)).natAbs = q3.2.2.2 ∧ q3.2.2.2 ≤ M_BIN ∧ |(S : ℝ) * ((f14List.getD 3 0 : ℝ) * (if neg then -p else p) ^ 3) - (((q3.2.1 : ℤ) - (M_BIN : ℤ) : ℤ) : ℝ)| ≤ (q3.2.2.1 : ℝ))
    (h4 : q4.1 = 0 → q4.2.1 ≤ 2 * M_BIN ∧ q4.2.2.1 ≤ M_BIN ∧ ((q4.2.1 : ℤ) - (M_BIN : ℤ)).natAbs = q4.2.2.2 ∧ q4.2.2.2 ≤ M_BIN ∧ |(S : ℝ) * ((f14List.getD 4 0 : ℝ) * (if neg then -p else p) ^ 4) - (((q4.2.1 : ℤ) - (M_BIN : ℤ) : ℤ) : ℝ)| ≤ (q4.2.2.1 : ℝ))
    (h5 : q5.1 = 0 → q5.2.1 ≤ 2 * M_BIN ∧ q5.2.2.1 ≤ M_BIN ∧ ((q5.2.1 : ℤ) - (M_BIN : ℤ)).natAbs = q5.2.2.2 ∧ q5.2.2.2 ≤ M_BIN ∧ |(S : ℝ) * ((f14List.getD 5 0 : ℝ) * (if neg then -p else p) ^ 5) - (((q5.2.1 : ℤ) - (M_BIN : ℤ) : ℤ) : ℝ)| ≤ (q5.2.2.1 : ℝ))
    (h6 : q6.1 = 0 → q6.2.1 ≤ 2 * M_BIN ∧ q6.2.2.1 ≤ M_BIN ∧ ((q6.2.1 : ℤ) - (M_BIN : ℤ)).natAbs = q6.2.2.2 ∧ q6.2.2.2 ≤ M_BIN ∧ |(S : ℝ) * ((f14List.getD 6 0 : ℝ) * (if neg then -p else p) ^ 6) - (((q6.2.1 : ℤ) - (M_BIN : ℤ) : ℤ) : ℝ)| ≤ (q6.2.2.1 : ℝ))
    (h7 : q7.1 = 0 → q7.2.1 ≤ 2 * M_BIN ∧ q7.2.2.1 ≤ M_BIN ∧ ((q7.2.1 : ℤ) - (M_BIN : ℤ)).natAbs = q7.2.2.2 ∧ q7.2.2.2 ≤ M_BIN ∧ |(S : ℝ) * ((f14List.getD 7 0 : ℝ) * (if neg then -p else p) ^ 7) - (((q7.2.1 : ℤ) - (M_BIN : ℤ) : ℤ) : ℝ)| ≤ (q7.2.2.1 : ℝ))
    (h8 : q8.1 = 0 → q8.2.1 ≤ 2 * M_BIN ∧ q8.2.2.1 ≤ M_BIN ∧ ((q8.2.1 : ℤ) - (M_BIN : ℤ)).natAbs = q8.2.2.2 ∧ q8.2.2.2 ≤ M_BIN ∧ |(S : ℝ) * ((f14List.getD 8 0 : ℝ) * (if neg then -p else p) ^ 8) - (((q8.2.1 : ℤ) - (M_BIN : ℤ) : ℤ) : ℝ)| ≤ (q8.2.2.1 : ℝ))
    (h9 : q9.1 = 0 → q9.2.1 ≤ 2 * M_BIN ∧ q9.2.2.1 ≤ M_BIN ∧ ((q9.2.1 : ℤ) - (M_BIN : ℤ)).natAbs = q9.2.2.2 ∧ q9.2.2.2 ≤ M_BIN ∧ |(S : ℝ) * ((f14List.getD 9 0 : ℝ) * (if neg then -p else p) ^ 9) - (((q9.2.1 : ℤ) - (M_BIN : ℤ) : ℤ) : ℝ)| ≤ (q9.2.2.1 : ℝ))
    (h10 : q10.1 = 0 → q10.2.1 ≤ 2 * M_BIN ∧ q10.2.2.1 ≤ M_BIN ∧ ((q10.2.1 : ℤ) - (M_BIN : ℤ)).natAbs = q10.2.2.2 ∧ q10.2.2.2 ≤ M_BIN ∧ |(S : ℝ) * ((f14List.getD 10 0 : ℝ) * (if neg then -p else p) ^ 10) - (((q10.2.1 : ℤ) - (M_BIN : ℤ) : ℤ) : ℝ)| ≤ (q10.2.2.1 : ℝ))
    (h11 : q11.1 = 0 → q11.2.1 ≤ 2 * M_BIN ∧ q11.2.2.1 ≤ M_BIN ∧ ((q11.2.1 : ℤ) - (M_BIN : ℤ)).natAbs = q11.2.2.2 ∧ q11.2.2.2 ≤ M_BIN ∧ |(S : ℝ) * ((f14List.getD 11 0 : ℝ) * (if neg then -p else p) ^ 11) - (((q11.2.1 : ℤ) - (M_BIN : ℤ) : ℤ) : ℝ)| ≤ (q11.2.2.1 : ℝ))
    (h12 : q12.1 = 0 → q12.2.1 ≤ 2 * M_BIN ∧ q12.2.2.1 ≤ M_BIN ∧ ((q12.2.1 : ℤ) - (M_BIN : ℤ)).natAbs = q12.2.2.2 ∧ q12.2.2.2 ≤ M_BIN ∧ |(S : ℝ) * ((f14List.getD 12 0 : ℝ) * (if neg then -p else p) ^ 12) - (((q12.2.1 : ℤ) - (M_BIN : ℤ) : ℤ) : ℝ)| ≤ (q12.2.2.1 : ℝ))
    (h13 : q13.1 = 0 → q13.2.1 ≤ 2 * M_BIN ∧ q13.2.2.1 ≤ M_BIN ∧ ((q13.2.1 : ℤ) - (M_BIN : ℤ)).natAbs = q13.2.2.2 ∧ q13.2.2.2 ≤ M_BIN ∧ |(S : ℝ) * ((f14List.getD 13 0 : ℝ) * (if neg then -p else p) ^ 13) - (((q13.2.1 : ℤ) - (M_BIN : ℤ) : ℤ) : ℝ)| ≤ (q13.2.2.1 : ℝ))
    (h14 : q14.1 = 0 → q14.2.1 ≤ 2 * M_BIN ∧ q14.2.2.1 ≤ M_BIN ∧ ((q14.2.1 : ℤ) - (M_BIN : ℤ)).natAbs = q14.2.2.2 ∧ q14.2.2.2 ≤ M_BIN ∧ |(S : ℝ) * ((f14List.getD 14 0 : ℝ) * (if neg then -p else p) ^ 14) - (((q14.2.1 : ℤ) - (M_BIN : ℤ) : ℤ) : ℝ)| ≤ (q14.2.2.1 : ℝ)) :
    let ps : ℝ := if neg then -p else p
    ∃ (mA rA aA : List ℕ),
      mA.length = 15 ∧ rA.length = 15 ∧ aA.length = 15 ∧
      pa = packBase B_BIN mA ∧ pra = packBase B_BIN rA ∧ pma = packBase B_BIN aA ∧
      sAs.length = 15 ∧
      (∀ k < 15, sAs.getD k 0 = ∑ i ∈ Finset.range (k + 1), mA.getD i 0) ∧
      (∀ i < 15, mA.getD i 0 ≤ 2 * M_BIN ∧ rA.getD i 0 ≤ M_BIN ∧
        ((mA.getD i 0 : ℤ) - (M_BIN : ℤ)).natAbs = aA.getD i 0 ∧ aA.getD i 0 ≤ M_BIN ∧
        |(S : ℝ) * ((f14List.getD i 0 : ℝ) * ps ^ i) -
          (((mA.getD i 0 : ℤ) - (M_BIN : ℤ) : ℤ) : ℝ)| ≤ (rA.getD i 0 : ℝ)) := by
  injection heq with hbad hrest; injection hrest with hpa hrest; injection hrest with hpra hrest
  injection hrest with hpma hsAs
  subst hpa hpra hpma hsAs
  have hb0 : q0.1 = 0 := (nat_add_eq_zero_iff hbad).1; have hbad := (nat_add_eq_zero_iff hbad).2
  have hb1 : q1.1 = 0 := (nat_add_eq_zero_iff hbad).1; have hbad := (nat_add_eq_zero_iff hbad).2
  have hb2 : q2.1 = 0 := (nat_add_eq_zero_iff hbad).1; have hbad := (nat_add_eq_zero_iff hbad).2
  have hb3 : q3.1 = 0 := (nat_add_eq_zero_iff hbad).1; have hbad := (nat_add_eq_zero_iff hbad).2
  have hb4 : q4.1 = 0 := (nat_add_eq_zero_iff hbad).1; have hbad := (nat_add_eq_zero_iff hbad).2
  have hb5 : q5.1 = 0 := (nat_add_eq_zero_iff hbad).1; have hbad := (nat_add_eq_zero_iff hbad).2
  have hb6 : q6.1 = 0 := (nat_add_eq_zero_iff hbad).1; have hbad := (nat_add_eq_zero_iff hbad).2
  have hb7 : q7.1 = 0 := (nat_add_eq_zero_iff hbad).1; have hbad := (nat_add_eq_zero_iff hbad).2
  have hb8 : q8.1 = 0 := (nat_add_eq_zero_iff hbad).1; have hbad := (nat_add_eq_zero_iff hbad).2
  have hb9 : q9.1 = 0 := (nat_add_eq_zero_iff hbad).1; have hbad := (nat_add_eq_zero_iff hbad).2
  have hb10 : q10.1 = 0 := (nat_add_eq_zero_iff hbad).1; have hbad := (nat_add_eq_zero_iff hbad).2
  have hb11 : q11.1 = 0 := (nat_add_eq_zero_iff hbad).1; have hbad := (nat_add_eq_zero_iff hbad).2
  have hb12 : q12.1 = 0 := (nat_add_eq_zero_iff hbad).1; have hbad := (nat_add_eq_zero_iff hbad).2
  have hb13 : q13.1 = 0 := (nat_add_eq_zero_iff hbad).1; have hb14 : q14.1 = 0 := (nat_add_eq_zero_iff hbad).2
  refine ⟨[q0.2.1, q1.2.1, q2.2.1, q3.2.1, q4.2.1, q5.2.1, q6.2.1, q7.2.1, q8.2.1, q9.2.1, q10.2.1, q11.2.1, q12.2.1, q13.2.1, q14.2.1],
          [q0.2.2.1, q1.2.2.1, q2.2.2.1, q3.2.2.1, q4.2.2.1, q5.2.2.1, q6.2.2.1, q7.2.2.1, q8.2.2.1, q9.2.2.1, q10.2.2.1, q11.2.2.1, q12.2.2.1, q13.2.2.1, q14.2.2.1],
          [q0.2.2.2, q1.2.2.2, q2.2.2.2, q3.2.2.2, q4.2.2.2, q5.2.2.2, q6.2.2.2, q7.2.2.2, q8.2.2.2, q9.2.2.2, q10.2.2.2, q11.2.2.2, q12.2.2.2, q13.2.2.2, q14.2.2.2],
          rfl, rfl, rfl, packBase_horner15 .., packBase_horner15 .., packBase_horner15 .., rfl, ?_, ?_⟩
  · intro k hk
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 =>
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        List.getD_cons_zero, List.getD_cons_succ, nat_add_eq]
    | n + 15 => omega
  · intro i hi
    match i with
    | 0 => exact h0 hb0 | 1 => exact h1 hb1 | 2 => exact h2 hb2 | 3 => exact h3 hb3 | 4 => exact h4 hb4
    | 5 => exact h5 hb5 | 6 => exact h6 hb6 | 7 => exact h7 hb7 | 8 => exact h8 hb8 | 9 => exact h9 hb9
    | 10 => exact h10 hb10 | 11 => exact h11 hb11 | 12 => exact h12 hb12 | 13 => exact h13 hb13 | 14 => exact h14 hb14
    | n + 15 => omega

theorem pack15PurePowBin_spec {pLo pHi : ℕ} {neg : Bool} {p : ℝ}
    {pa pra pma : ℕ} {sAs : List ℕ}
    (hp0 : 0 ≤ p) (hpLo : (pLo : ℝ) / S ≤ p) (hpHi : p ≤ (pHi : ℝ) / S)
    (heq : pack15PurePowBin pLo pHi neg = (0, pa, pra, pma, sAs)) :
    let ps : ℝ := if neg then -p else p
    ∃ (mA rA aA : List ℕ),
      mA.length = 15 ∧ rA.length = 15 ∧ aA.length = 15 ∧
      pa = packBase B_BIN mA ∧ pra = packBase B_BIN rA ∧ pma = packBase B_BIN aA ∧
      sAs.length = 15 ∧
      (∀ k < 15, sAs.getD k 0 = ∑ i ∈ Finset.range (k + 1), mA.getD i 0) ∧
      (∀ i < 15, mA.getD i 0 ≤ 2 * M_BIN ∧ rA.getD i 0 ≤ M_BIN ∧
        ((mA.getD i 0 : ℤ) - (M_BIN : ℤ)).natAbs = aA.getD i 0 ∧ aA.getD i 0 ≤ M_BIN ∧
        |(S : ℝ) * ((f14List.getD i 0 : ℝ) * ps ^ i) -
          (((mA.getD i 0 : ℤ) - (M_BIN : ℤ) : ℤ) : ℝ)| ≤ (rA.getD i 0 : ℝ)) := by
  have hble : Nat.ble pLo pHi = true :=
    Nat.ble_eq.mpr (by exact_mod_cast (div_le_div_iff_of_pos_right Sr_pos).mp (hpLo.trans hpHi))
  delta pack15PurePowBin at heq
  rw [hble] at heq
  dsimp (config := { zeta := false }) only at heq
  let pl0 := S; let ph0 := S
  let pl1 := Nat.div (Nat.mul pl0 pLo) S; let ph1 := Nat.div (Nat.add (Nat.mul ph0 pHi) Sm1) S
  let pl2 := Nat.div (Nat.mul pl1 pLo) S; let ph2 := Nat.div (Nat.add (Nat.mul ph1 pHi) Sm1) S
  let pl3 := Nat.div (Nat.mul pl2 pLo) S; let ph3 := Nat.div (Nat.add (Nat.mul ph2 pHi) Sm1) S
  let pl4 := Nat.div (Nat.mul pl3 pLo) S; let ph4 := Nat.div (Nat.add (Nat.mul ph3 pHi) Sm1) S
  let pl5 := Nat.div (Nat.mul pl4 pLo) S; let ph5 := Nat.div (Nat.add (Nat.mul ph4 pHi) Sm1) S
  let pl6 := Nat.div (Nat.mul pl5 pLo) S; let ph6 := Nat.div (Nat.add (Nat.mul ph5 pHi) Sm1) S
  let pl7 := Nat.div (Nat.mul pl6 pLo) S; let ph7 := Nat.div (Nat.add (Nat.mul ph6 pHi) Sm1) S
  let pl8 := Nat.div (Nat.mul pl7 pLo) S; let ph8 := Nat.div (Nat.add (Nat.mul ph7 pHi) Sm1) S
  let pl9 := Nat.div (Nat.mul pl8 pLo) S; let ph9 := Nat.div (Nat.add (Nat.mul ph8 pHi) Sm1) S
  let pl10 := Nat.div (Nat.mul pl9 pLo) S; let ph10 := Nat.div (Nat.add (Nat.mul ph9 pHi) Sm1) S
  let pl11 := Nat.div (Nat.mul pl10 pLo) S; let ph11 := Nat.div (Nat.add (Nat.mul ph10 pHi) Sm1) S
  let pl12 := Nat.div (Nat.mul pl11 pLo) S; let ph12 := Nat.div (Nat.add (Nat.mul ph11 pHi) Sm1) S
  let pl13 := Nat.div (Nat.mul pl12 pLo) S; let ph13 := Nat.div (Nat.add (Nat.mul ph12 pHi) Sm1) S
  let pl14 := Nat.div (Nat.mul pl13 pLo) S; let ph14 := Nat.div (Nat.add (Nat.mul ph13 pHi) Sm1) S
  have hl0 : (pl0 : ℝ) / S ≤ p ^ 0 := nat_pow_0_lo p; have hh0 : p ^ 0 ≤ (ph0 : ℝ) / S := nat_pow_0_hi p
  have hl1 : (pl1 : ℝ) / S ≤ p ^ 1 := nat_pow_step_lo hpLo hl0; have hh1 : p ^ 1 ≤ (ph1 : ℝ) / S := nat_pow_step_hi hp0 hpHi hh0
  have hl2 : (pl2 : ℝ) / S ≤ p ^ 2 := nat_pow_step_lo hpLo hl1; have hh2 : p ^ 2 ≤ (ph2 : ℝ) / S := nat_pow_step_hi hp0 hpHi hh1
  have hl3 : (pl3 : ℝ) / S ≤ p ^ 3 := nat_pow_step_lo hpLo hl2; have hh3 : p ^ 3 ≤ (ph3 : ℝ) / S := nat_pow_step_hi hp0 hpHi hh2
  have hl4 : (pl4 : ℝ) / S ≤ p ^ 4 := nat_pow_step_lo hpLo hl3; have hh4 : p ^ 4 ≤ (ph4 : ℝ) / S := nat_pow_step_hi hp0 hpHi hh3
  have hl5 : (pl5 : ℝ) / S ≤ p ^ 5 := nat_pow_step_lo hpLo hl4; have hh5 : p ^ 5 ≤ (ph5 : ℝ) / S := nat_pow_step_hi hp0 hpHi hh4
  have hl6 : (pl6 : ℝ) / S ≤ p ^ 6 := nat_pow_step_lo hpLo hl5; have hh6 : p ^ 6 ≤ (ph6 : ℝ) / S := nat_pow_step_hi hp0 hpHi hh5
  have hl7 : (pl7 : ℝ) / S ≤ p ^ 7 := nat_pow_step_lo hpLo hl6; have hh7 : p ^ 7 ≤ (ph7 : ℝ) / S := nat_pow_step_hi hp0 hpHi hh6
  have hl8 : (pl8 : ℝ) / S ≤ p ^ 8 := nat_pow_step_lo hpLo hl7; have hh8 : p ^ 8 ≤ (ph8 : ℝ) / S := nat_pow_step_hi hp0 hpHi hh7
  have hl9 : (pl9 : ℝ) / S ≤ p ^ 9 := nat_pow_step_lo hpLo hl8; have hh9 : p ^ 9 ≤ (ph9 : ℝ) / S := nat_pow_step_hi hp0 hpHi hh8
  have hl10 : (pl10 : ℝ) / S ≤ p ^ 10 := nat_pow_step_lo hpLo hl9; have hh10 : p ^ 10 ≤ (ph10 : ℝ) / S := nat_pow_step_hi hp0 hpHi hh9
  have hl11 : (pl11 : ℝ) / S ≤ p ^ 11 := nat_pow_step_lo hpLo hl10; have hh11 : p ^ 11 ≤ (ph11 : ℝ) / S := nat_pow_step_hi hp0 hpHi hh10
  have hl12 : (pl12 : ℝ) / S ≤ p ^ 12 := nat_pow_step_lo hpLo hl11; have hh12 : p ^ 12 ≤ (ph12 : ℝ) / S := nat_pow_step_hi hp0 hpHi hh11
  have hl13 : (pl13 : ℝ) / S ≤ p ^ 13 := nat_pow_step_lo hpLo hl12; have hh13 : p ^ 13 ≤ (ph13 : ℝ) / S := nat_pow_step_hi hp0 hpHi hh12
  have hl14 : (pl14 : ℝ) / S ≤ p ^ 14 := nat_pow_step_lo hpLo hl13; have hh14 : p ^ 14 ≤ (ph14 : ℝ) / S := nat_pow_step_hi hp0 hpHi hh13
  let q0 := natIvPosMR M_BIN 87178291200 pl0 ph0
  let q1 := natIvMR M_BIN 87178291200 pl1 ph1 neg
  let q2 := natIvPosMR M_BIN 43589145600 pl2 ph2
  let q3 := natIvMR M_BIN 14529715200 pl3 ph3 neg
  let q4 := natIvPosMR M_BIN 3632428800 pl4 ph4
  let q5 := natIvMR M_BIN 726485760 pl5 ph5 neg
  let q6 := natIvPosMR M_BIN 121080960 pl6 ph6
  let q7 := natIvMR M_BIN 17297280 pl7 ph7 neg
  let q8 := natIvPosMR M_BIN 2162160 pl8 ph8
  let q9 := natIvMR M_BIN 240240 pl9 ph9 neg
  let q10 := natIvPosMR M_BIN 24024 pl10 ph10
  let q11 := natIvMR M_BIN 2184 pl11 ph11 neg
  let q12 := natIvPosMR M_BIN 182 pl12 ph12
  let q13 := natIvMR M_BIN 14 pl13 ph13 neg
  let q14 := natIvPosMR M_BIN 1 pl14 ph14
  exact pack15_pure_core q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 heq
    (fun hb => mr_wrap3_even q0 (i := 0) (k := 0) (neg := neg) rfl rfl (natIvPosMR_spec hl0 hh0 hb))
    (fun hb => mr_wrap3_odd q1 (i := 1) (k := 0) (neg := neg) rfl rfl (natIvMR_spec hl1 hh1 hb))
    (fun hb => mr_wrap3_even q2 (i := 2) (k := 1) (neg := neg) rfl rfl (natIvPosMR_spec hl2 hh2 hb))
    (fun hb => mr_wrap3_odd q3 (i := 3) (k := 1) (neg := neg) rfl rfl (natIvMR_spec hl3 hh3 hb))
    (fun hb => mr_wrap3_even q4 (i := 4) (k := 2) (neg := neg) rfl rfl (natIvPosMR_spec hl4 hh4 hb))
    (fun hb => mr_wrap3_odd q5 (i := 5) (k := 2) (neg := neg) rfl rfl (natIvMR_spec hl5 hh5 hb))
    (fun hb => mr_wrap3_even q6 (i := 6) (k := 3) (neg := neg) rfl rfl (natIvPosMR_spec hl6 hh6 hb))
    (fun hb => mr_wrap3_odd q7 (i := 7) (k := 3) (neg := neg) rfl rfl (natIvMR_spec hl7 hh7 hb))
    (fun hb => mr_wrap3_even q8 (i := 8) (k := 4) (neg := neg) rfl rfl (natIvPosMR_spec hl8 hh8 hb))
    (fun hb => mr_wrap3_odd q9 (i := 9) (k := 4) (neg := neg) rfl rfl (natIvMR_spec hl9 hh9 hb))
    (fun hb => mr_wrap3_even q10 (i := 10) (k := 5) (neg := neg) rfl rfl (natIvPosMR_spec hl10 hh10 hb))
    (fun hb => mr_wrap3_odd q11 (i := 11) (k := 5) (neg := neg) rfl rfl (natIvMR_spec hl11 hh11 hb))
    (fun hb => mr_wrap3_even q12 (i := 12) (k := 6) (neg := neg) rfl rfl (natIvPosMR_spec hl12 hh12 hb))
    (fun hb => mr_wrap3_odd q13 (i := 13) (k := 6) (neg := neg) rfl rfl (natIvMR_spec hl13 hh13 hb))
    (fun hb => mr_wrap3_even q14 (i := 14) (k := 7) (neg := neg) rfl rfl (natIvPosMR_spec hl14 hh14 hb))

theorem pack7IvPowBin_spec {pLo pHi : ℕ} {neg : Bool} {xs : List Iv} {p : ℝ} {fx : ℕ → ℝ}
    {pa pra pma phb : ℕ} {sAs : List ℕ}
    (hxLen : 7 ≤ xs.length) (hfx : ∀ i < 7, InIv (fx i) (xs.getD i ivZero))
    (hp0 : 0 ≤ p) (hpLo : (pLo : ℝ) / S ≤ p) (hpHi : p ≤ (pHi : ℝ) / S)
    (heq : pack7IvPowBin pLo pHi neg xs = (0, pa, pra, pma, phb, sAs)) :
    let ps : ℝ := if neg then -p else p
    ∃ (mA rA aA hA : List ℕ),
      mA.length = 7 ∧ rA.length = 7 ∧ aA.length = 7 ∧ hA.length = 7 ∧
      pa = packBase B_BIN mA ∧ pra = packBase B_BIN rA ∧
      pma = packBase B_BIN aA ∧ phb = packBase B_BIN hA ∧
      sAs.length = 7 ∧
      (∀ k < 7, sAs.getD k 0 = ∑ i ∈ Finset.range (k + 1), mA.getD i 0) ∧
      (∀ i < 7, mA.getD i 0 ≤ 2 * M_BIN ∧ rA.getD i 0 ≤ M_BIN ∧
        ((mA.getD i 0 : ℤ) - (M_BIN : ℤ)).natAbs = aA.getD i 0 ∧
        aA.getD i 0 ≤ M_BIN ∧ hA.getD i 0 = aA.getD i 0 + rA.getD i 0 ∧ hA.getD i 0 ≤ 2 * M_BIN ∧
        |(S : ℝ) * ((f14List.getD i 0 : ℝ) * (ps ^ i * fx i)) -
          (((mA.getD i 0 : ℤ) - (M_BIN : ℤ) : ℤ) : ℝ)| ≤ (rA.getD i 0 : ℝ)) := by
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, tl, rfl⟩ := list_ge_7 hxLen
  delta pack7IvPowBin at heq
  dsimp (config := { zeta := false }) only at heq
  extract_lets pl0 pl1 ph1 pl2 ph2 pl3 ph3 pl4 ph4 pl5 ph5 pl6 ph6
    q0 q1 q2 q3 q4 q5 q6 bad pa' pra' pma' phb' s0 s1 s2 s3 s4 s5 s6 at heq
  injection heq with hbad hrest; injection hrest with hpa hrest; injection hrest with hpra hrest
  injection hrest with hpma hrest; injection hrest with hphb hsAs
  subst hpa hpra hpma hphb hsAs
  have hl0 : (pl0 : ℝ) / S ≤ p ^ 0 := nat_pow_0_lo p; have hh0 : p ^ 0 ≤ (pl0 : ℝ) / S := nat_pow_0_hi p
  clear_value pl0
  have hl1 : (pl1 : ℝ) / S ≤ p ^ 1 := nat_pow_step_lo hpLo hl0; have hh1 : p ^ 1 ≤ (ph1 : ℝ) / S := nat_pow_step_hi hp0 hpHi hh0
  have hl2 : (pl2 : ℝ) / S ≤ p ^ 2 := nat_pow_step_lo hpLo hl1; have hh2 : p ^ 2 ≤ (ph2 : ℝ) / S := nat_pow_step_hi hp0 hpHi hh1
  have hl3 : (pl3 : ℝ) / S ≤ p ^ 3 := nat_pow_step_lo hpLo hl2; have hh3 : p ^ 3 ≤ (ph3 : ℝ) / S := nat_pow_step_hi hp0 hpHi hh2
  have hl4 : (pl4 : ℝ) / S ≤ p ^ 4 := nat_pow_step_lo hpLo hl3; have hh4 : p ^ 4 ≤ (ph4 : ℝ) / S := nat_pow_step_hi hp0 hpHi hh3
  have hl5 : (pl5 : ℝ) / S ≤ p ^ 5 := nat_pow_step_lo hpLo hl4; have hh5 : p ^ 5 ≤ (ph5 : ℝ) / S := nat_pow_step_hi hp0 hpHi hh4
  have hl6 : (pl6 : ℝ) / S ≤ p ^ 6 := nat_pow_step_lo hpLo hl5; have hh6 : p ^ 6 ≤ (ph6 : ℝ) / S := nat_pow_step_hi hp0 hpHi hh5
  have hb0 : q0.1 = 0 := (nat_add_eq_zero_iff hbad).1; have hbad := (nat_add_eq_zero_iff hbad).2
  have hb1 : q1.1 = 0 := (nat_add_eq_zero_iff hbad).1; have hbad := (nat_add_eq_zero_iff hbad).2
  have hb2 : q2.1 = 0 := (nat_add_eq_zero_iff hbad).1; have hbad := (nat_add_eq_zero_iff hbad).2
  have hb3 : q3.1 = 0 := (nat_add_eq_zero_iff hbad).1; have hbad := (nat_add_eq_zero_iff hbad).2
  have hb4 : q4.1 = 0 := (nat_add_eq_zero_iff hbad).1; have hbad := (nat_add_eq_zero_iff hbad).2
  have hb5 : q5.1 = 0 := (nat_add_eq_zero_iff hbad).1; have hb6 : q6.1 = 0 := (nat_add_eq_zero_iff hbad).2
  have hq0 := mr_wrap_even q0 (i := 0) (k := 0) (neg := neg) rfl rfl (ivMulNatPosMR_spec (hfx 0 (by omega)) (pow_nonneg hp0 0) hl0 hh0 hb0)
  have hq1 := mr_wrap_odd q1 (i := 1) (k := 0) (neg := neg) rfl rfl (ivMulNatMR_spec (hfx 1 (by omega)) (pow_nonneg hp0 1) hl1 hh1 hb1)
  have hq2 := mr_wrap_even q2 (i := 2) (k := 1) (neg := neg) rfl rfl (ivMulNatPosMR_spec (hfx 2 (by omega)) (pow_nonneg hp0 2) hl2 hh2 hb2)
  have hq3 := mr_wrap_odd q3 (i := 3) (k := 1) (neg := neg) rfl rfl (ivMulNatMR_spec (hfx 3 (by omega)) (pow_nonneg hp0 3) hl3 hh3 hb3)
  have hq4 := mr_wrap_even q4 (i := 4) (k := 2) (neg := neg) rfl rfl (ivMulNatPosMR_spec (hfx 4 (by omega)) (pow_nonneg hp0 4) hl4 hh4 hb4)
  have hq5 := mr_wrap_odd q5 (i := 5) (k := 2) (neg := neg) rfl rfl (ivMulNatMR_spec (hfx 5 (by omega)) (pow_nonneg hp0 5) hl5 hh5 hb5)
  have hq6 := mr_wrap_even q6 (i := 6) (k := 3) (neg := neg) rfl rfl (ivMulNatPosMR_spec (hfx 6 (by omega)) (pow_nonneg hp0 6) hl6 hh6 hb6)
  clear_value pl1 ph1 pl2 ph2 pl3 ph3 pl4 ph4 pl5 ph5 pl6 ph6 q0 q1 q2 q3 q4 q5 q6
  refine ⟨[q0.2.1, q1.2.1, q2.2.1, q3.2.1, q4.2.1, q5.2.1, q6.2.1],
          [q0.2.2.1, q1.2.2.1, q2.2.2.1, q3.2.2.1, q4.2.2.1, q5.2.2.1, q6.2.2.1],
          [q0.2.2.2, q1.2.2.2, q2.2.2.2, q3.2.2.2, q4.2.2.2, q5.2.2.2, q6.2.2.2],
          [Nat.add q0.2.2.2 q0.2.2.1, Nat.add q1.2.2.2 q1.2.2.1, Nat.add q2.2.2.2 q2.2.2.1,
           Nat.add q3.2.2.2 q3.2.2.1, Nat.add q4.2.2.2 q4.2.2.1, Nat.add q5.2.2.2 q5.2.2.1,
           Nat.add q6.2.2.2 q6.2.2.1],
          rfl, rfl, rfl, rfl,
          packBase_horner7 .., packBase_horner7 .., packBase_horner7 .., packBase_horner7 ..,
          rfl, ?_, ?_⟩
  · intro k hk
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [s0, s1, s2, s3, s4, s5, s6,
        Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        List.getD_cons_zero, List.getD_cons_succ, nat_add_eq]
    | n + 7 => omega
  · intro i hi
    match i with
    | 0 => exact hq0 | 1 => exact hq1 | 2 => exact hq2 | 3 => exact hq3
    | 4 => exact hq4 | 5 => exact hq5 | 6 => exact hq6
    | n + 7 => omega

theorem binom_conv_abs_err {n k : ℕ} (hn : n ≤ 15) (hk : k < n)
    {mA rA aA mB rB hBL : List ℕ} {fa fb : ℕ → ℝ}
    (hmA : mA.length = n) (hrA : rA.length = n) (haA : aA.length = n)
    (hmB : mB.length = n) (hrB : rB.length = n) (hhB : hBL.length = n)
    (hA : ∀ i < n, mA.getD i 0 ≤ 2 * M_BIN ∧ rA.getD i 0 ≤ M_BIN ∧
      ((mA.getD i 0 : ℤ) - (M_BIN : ℤ)).natAbs = aA.getD i 0 ∧ aA.getD i 0 ≤ M_BIN ∧
      |(S : ℝ) * ((f14List.getD i 0 : ℝ) * fa i) - (((mA.getD i 0 : ℤ) - (M_BIN : ℤ) : ℤ) : ℝ)| ≤ (rA.getD i 0 : ℝ))
    (hB : ∀ j < n, mB.getD j 0 ≤ 2 * M_BIN ∧ rB.getD j 0 ≤ M_BIN ∧
      hBL.getD j 0 = ((mB.getD j 0 : ℤ) - (M_BIN : ℤ)).natAbs + rB.getD j 0 ∧ hBL.getD j 0 ≤ 2 * M_BIN ∧
      |(S : ℝ) * ((f14List.getD j 0 : ℝ) * fb j) - (((mB.getD j 0 : ℤ) - (M_BIN : ℤ) : ℤ) : ℝ)| ≤ (rB.getD j 0 : ℝ)) :
    let l := ((Nat.mul (packBase B_BIN mA) (packBase B_BIN mB)) / B_BIN ^ k) % B_BIN
    let r1 := ((Nat.mul (packBase B_BIN rA) (packBase B_BIN hBL)) / B_BIN ^ k) % B_BIN
    let r2 := ((Nat.mul (packBase B_BIN aA) (packBase B_BIN rB)) / B_BIN ^ k) % B_BIN
    let sA := ∑ i ∈ Finset.range (k + 1), mA.getD i 0
    let sB := ∑ j ∈ Finset.range (k + 1), mB.getD j 0
    |(∑ r ∈ Finset.range (k + 1), ((Nat.choose k r : ℕ) : ℝ) * (fa r * fb (k - r))) * (S : ℝ) * (binomDens14.getD k 0 : ℝ) -
      (((l : ℤ) + (((k + 1) * MM_BIN : ℕ) : ℤ) - (M_BIN : ℤ) * (sA : ℤ) - (M_BIN : ℤ) * (sB : ℤ) : ℤ) : ℝ)| ≤
      ((Nat.add r1 r2 : ℕ) : ℝ) := by
  obtain ⟨hBpos, hB1, hB2, hB3, hMM, hf14id, hdenEqAll⟩ := binom_meta_fast
  have hB1' : n * ((2 * M_BIN) * (2 * M_BIN)) < B_BIN := lt_of_le_of_lt (Nat.mul_le_mul_right _ hn) hB1
  have hB2' : n * (M_BIN * (2 * M_BIN)) < B_BIN := lt_of_le_of_lt (Nat.mul_le_mul_right _ hn) hB2
  have hB3' : n * (M_BIN * M_BIN) < B_BIN := lt_of_le_of_lt (Nat.mul_le_mul_right _ hn) hB3
  dsimp only
  rw [packBase_mul_extract hBpos hB1' hmA hmB (fun i hi => (hA i hi).1) (fun j hj => (hB j hj).1) hk,
      packBase_mul_extract hBpos hB2' hrA hhB (fun i hi => (hA i hi).2.1) (fun j hj => (hB j hj).2.2.2.1) hk,
      packBase_mul_extract hBpos hB3' haA hrB (fun i hi => (hA i hi).2.2.2.1) (fun j hj => (hB j hj).2.1) hk]
  rw [hMM, nat_biased_conv_unbias hk hmA hmB, natConvCoeff_prefix hrA hhB hk, natConvCoeff_prefix haA hrB hk]
  have herr := conv_err_bound (k := k)
    (fx := fun i => (S : ℝ) * ((f14List.getD i 0 : ℝ) * fa i))
    (fy := fun j => (S : ℝ) * ((f14List.getD j 0 : ℝ) * fb j))
    (mA := fun i => (mA.getD i 0 : ℤ) - (M_BIN : ℤ))
    (mB := fun j => (mB.getD j 0 : ℤ) - (M_BIN : ℤ))
    (rA := fun i => rA.getD i 0) (rB := fun j => rB.getD j 0)
    (fun i hi => (hA i (by omega)).2.2.2.2) (fun j hj => (hB j (by omega)).2.2.2.2)
  have hden := List.all_eq_true.mp hdenEqAll k (List.mem_range.mpr (by omega))
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hden
  have hsum_eq : ∑ i ∈ Finset.range (k + 1),
      ((S : ℝ) * ((f14List.getD i 0 : ℝ) * fa i)) * ((S : ℝ) * ((f14List.getD (k - i) 0 : ℝ) * fb (k - i))) =
      (∑ r ∈ Finset.range (k + 1), ((Nat.choose k r : ℕ) : ℝ) * (fa r * fb (k - r))) * (S : ℝ) * (binomDens14.getD k 0 : ℝ) := by
    rw [hden.1, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hfi := beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp hf14id k (List.mem_range.mpr (by omega))) i (List.mem_range.mpr (by omega)))
    have hfiR : (f14List.getD i 0 : ℝ) * (f14List.getD (k - i) 0 : ℝ) =
        ((Nat.choose k i : ℕ) : ℝ) * ((fact14 : ℝ) * (f14List.getD k 0 : ℝ)) := by exact_mod_cast hfi
    push_cast; linear_combination (S : ℝ) ^ 2 * fa i * fb (k - i) * hfiR
  have hrad_eq : (∑ i ∈ Finset.range (k + 1), (rA.getD i 0 : ℝ) * ((((mB.getD (k - i) 0 : ℤ) - (M_BIN : ℤ)).natAbs + rB.getD (k - i) 0 : ℕ) : ℝ)) +
      (∑ i ∈ Finset.range (k + 1), (((mA.getD i 0 : ℤ) - (M_BIN : ℤ)).natAbs : ℝ) * (rB.getD (k - i) 0 : ℝ)) =
      ((Nat.add (∑ i ∈ Finset.range (k + 1), rA.getD i 0 * hBL.getD (k - i) 0)
        (∑ i ∈ Finset.range (k + 1), aA.getD i 0 * rB.getD (k - i) 0) : ℕ) : ℝ) := by
    change _ = ((_ + _ : ℕ) : ℝ); rw [Nat.cast_add, Nat.cast_sum, Nat.cast_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun i hi => ?_
    · have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [← (hB (k - i) (by omega)).2.2.1]; push_cast; rfl
    · have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [(hA i (by omega)).2.2.1]; push_cast; rfl
  rw [hsum_eq, hrad_eq] at herr
  simpa only [Int.cast_sum, Int.cast_mul, Int.cast_sub, Int.cast_natCast] using herr

end Trace86.Fmm

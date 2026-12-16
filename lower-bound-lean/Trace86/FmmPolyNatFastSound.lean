module

public import Trace86.FmmPolyNatFast
public import Trace86.FmmNatFastSound2
import Trace86.FmmEnergySound2

@[expose] public section

open Real AuxCore

namespace Trace86.Fmm

private lemma poly_meta_fast :
    0 < B_POLY ∧ 15 * ((2 * M_POLY) * (2 * M_POLY)) < B_POLY ∧
    15 * (M_POLY * (2 * M_POLY)) < B_POLY ∧ 15 * (M_POLY * M_POLY) < B_POLY ∧
    MM_POLY = M_POLY * M_POLY := by
  decide

private lemma nat_add_eq_zero_p {a b : ℕ} (h : Nat.add a b = 0) : a = 0 ∧ b = 0 := by
  change a + b = 0 at h; omega

private lemma natConvCoeff_le_mul_p {as bs : List ℕ} {n MA MB k : ℕ}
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

private lemma packBase_mul_extract_29 {B MA MB : ℕ} {as bs : List ℕ}
    (hB : 0 < B) (hBound : 15 * (MA * MB) < B)
    (ha : as.length = 15) (hb : bs.length = 15)
    (haM : ∀ i < 15, as.getD i 0 ≤ MA) (hbM : ∀ j < 15, bs.getD j 0 ≤ MB)
    {k : ℕ} (hk : k < 29) :
    ((Nat.mul (packBase B as) (packBase B bs)) / B ^ k) % B = natConvCoeff as bs k := by
  change ((packBase B as * packBase B bs) / B ^ k) % B = _
  rw [packBase_mul_eq]
  exact radix_extract hB
    (fun m _ => lt_of_le_of_lt (natConvCoeff_le_mul_p ha hb haM hbM) hBound)
    (by omega)

private lemma ivToPolyMR_spec {x : Iv} {v : ℝ}
    (hx : InIv v x) (hbad : (ivToPolyMR x).1 = 0) :
    let r := ivToPolyMR x
    r.2.1 ≤ 2 * M_POLY ∧ r.2.2.1 ≤ M_POLY ∧ ((r.2.1 : ℤ) - (M_POLY : ℤ)).natAbs = r.2.2.2 ∧
    |(S : ℝ) * v - (((r.2.1 : ℤ) - (M_POLY : ℤ) : ℤ) : ℝ)| ≤ (r.2.2.1 : ℝ) := by
  rcases x with ⟨x1, x2⟩
  cases x1 with
  | ofNat a =>
    cases x2 with
    | ofNat b =>
      unfold ivToPolyMR at hbad ⊢; dsimp only at hbad ⊢
      have hrb : (mrPos M_POLY a b).1 = 0 := (nat_add_eq_zero_p hbad).2
      exact mrPos_spec (by simpa [InIv] using hx.1) (by simpa [InIv] using hx.2) hrb
    | negSucc _ => simp [ivToPolyMR] at hbad
  | negSucc a =>
    cases x2 with
    | negSucc b =>
      unfold ivToPolyMR at hbad ⊢; dsimp only at hbad ⊢
      have hrb : (mrNeg M_POLY (Nat.add b 1) (Nat.add a 1)).1 = 0 := (nat_add_eq_zero_p hbad).2
      have hv1 : -((Nat.add a 1 : ℕ) : ℝ) ≤ (S : ℝ) * v := by
        have h1 := hx.1; simp only [Int.cast_negSucc] at h1; change -((a + 1 : ℕ) : ℝ) ≤ _; push_cast at h1 ⊢; linarith
      have hv2 : (S : ℝ) * v ≤ -((Nat.add b 1 : ℕ) : ℝ) := by
        have h2 := hx.2; simp only [Int.cast_negSucc] at h2; change _ ≤ -((b + 1 : ℕ) : ℝ); push_cast at h2 ⊢; linarith
      exact mrNeg_spec hv1 hv2 hrb
    | ofNat b =>
      unfold ivToPolyMR at hbad ⊢; dsimp only at hbad ⊢
      have hv1 : -((Nat.add a 1 : ℕ) : ℝ) ≤ (S : ℝ) * v := by
        have h1 := hx.1; simp only [Int.cast_negSucc] at h1; change -((a + 1 : ℕ) : ℝ) ≤ _; push_cast at h1 ⊢; linarith
      have hv2 : (S : ℝ) * v ≤ (b : ℝ) := by simpa [InIv] using hx.2
      exact mrStraddle_spec hv1 hv2 hbad

private lemma pack15PolyNat_spec {xs : List Iv} {fx : ℕ → ℝ}
    {pa pra pma phb : ℕ} {sAs tAs : List ℕ}
    (hLen : xs.length = 15) (hfx : ∀ i < 15, InIv (fx i) (xs.getD i ivZero))
    (heq : pack15PolyNat xs = (0, pa, pra, pma, phb, sAs, tAs)) :
    ∃ (mA rA maA hbA : List ℕ),
      mA.length = 15 ∧ rA.length = 15 ∧ maA.length = 15 ∧ hbA.length = 15 ∧
      pa = packBase B_POLY mA ∧ pra = packBase B_POLY rA ∧
      pma = packBase B_POLY maA ∧ phb = packBase B_POLY hbA ∧
      sAs.length = 15 ∧
      (∀ k < 15, sAs.getD k 0 = ∑ i ∈ Finset.range (k + 1), mA.getD i 0) ∧
      tAs.length = 14 ∧
      (∀ m < 14, tAs.getD m 0 = ∑ i ∈ Finset.Ico (m + 1) 15, mA.getD i 0) ∧
      (∀ i < 15, mA.getD i 0 ≤ 2 * M_POLY ∧ rA.getD i 0 ≤ M_POLY ∧ maA.getD i 0 ≤ M_POLY ∧
        hbA.getD i 0 ≤ 2 * M_POLY ∧
        ((mA.getD i 0 : ℤ) - (M_POLY : ℤ)).natAbs = maA.getD i 0 ∧
        hbA.getD i 0 = maA.getD i 0 + rA.getD i 0 ∧
        |(S : ℝ) * fx i - (((mA.getD i 0 : ℤ) - (M_POLY : ℤ) : ℤ) : ℝ)| ≤ (rA.getD i 0 : ℝ)) := by
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, rfl⟩ := list_eq_15 hLen
  delta pack15PolyNat at heq
  dsimp (config := { zeta := false }) only at heq
  extract_lets q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 bad
    pa' pra' pma' phb' s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14
    t14 t13 t12 t11 t10 t9 t8 t7 t6 t5 t4 t3 t2 t1 at heq
  have hq0_raw := fun h => ivToPolyMR_spec (by simpa using hfx 0 (by decide)) h
  have hq1_raw := fun h => ivToPolyMR_spec (by simpa using hfx 1 (by decide)) h
  have hq2_raw := fun h => ivToPolyMR_spec (by simpa using hfx 2 (by decide)) h
  have hq3_raw := fun h => ivToPolyMR_spec (by simpa using hfx 3 (by decide)) h
  have hq4_raw := fun h => ivToPolyMR_spec (by simpa using hfx 4 (by decide)) h
  have hq5_raw := fun h => ivToPolyMR_spec (by simpa using hfx 5 (by decide)) h
  have hq6_raw := fun h => ivToPolyMR_spec (by simpa using hfx 6 (by decide)) h
  have hq7_raw := fun h => ivToPolyMR_spec (by simpa using hfx 7 (by decide)) h
  have hq8_raw := fun h => ivToPolyMR_spec (by simpa using hfx 8 (by decide)) h
  have hq9_raw := fun h => ivToPolyMR_spec (by simpa using hfx 9 (by decide)) h
  have hq10_raw := fun h => ivToPolyMR_spec (by simpa using hfx 10 (by decide)) h
  have hq11_raw := fun h => ivToPolyMR_spec (by simpa using hfx 11 (by decide)) h
  have hq12_raw := fun h => ivToPolyMR_spec (by simpa using hfx 12 (by decide)) h
  have hq13_raw := fun h => ivToPolyMR_spec (by simpa using hfx 13 (by decide)) h
  have hq14_raw := fun h => ivToPolyMR_spec (by simpa using hfx 14 (by decide)) h
  dsimp only [pa', pra', pma', phb', s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14,
    t14, t13, t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1] at heq
  injection heq with hbad hrest; injection hrest with hpa hrest; injection hrest with hpra hrest
  injection hrest with hpma hrest; injection hrest with hphb hrest
  injection hrest with hsAs htAs
  subst hpa hpra hpma hphb hsAs htAs
  have hb0 := (nat_add_eq_zero_p hbad).1; have hbad := (nat_add_eq_zero_p hbad).2
  have hb1 := (nat_add_eq_zero_p hbad).1; have hbad := (nat_add_eq_zero_p hbad).2
  have hb2 := (nat_add_eq_zero_p hbad).1; have hbad := (nat_add_eq_zero_p hbad).2
  have hb3 := (nat_add_eq_zero_p hbad).1; have hbad := (nat_add_eq_zero_p hbad).2
  have hb4 := (nat_add_eq_zero_p hbad).1; have hbad := (nat_add_eq_zero_p hbad).2
  have hb5 := (nat_add_eq_zero_p hbad).1; have hbad := (nat_add_eq_zero_p hbad).2
  have hb6 := (nat_add_eq_zero_p hbad).1; have hbad := (nat_add_eq_zero_p hbad).2
  have hb7 := (nat_add_eq_zero_p hbad).1; have hbad := (nat_add_eq_zero_p hbad).2
  have hb8 := (nat_add_eq_zero_p hbad).1; have hbad := (nat_add_eq_zero_p hbad).2
  have hb9 := (nat_add_eq_zero_p hbad).1; have hbad := (nat_add_eq_zero_p hbad).2
  have hb10 := (nat_add_eq_zero_p hbad).1; have hbad := (nat_add_eq_zero_p hbad).2
  have hb11 := (nat_add_eq_zero_p hbad).1; have hbad := (nat_add_eq_zero_p hbad).2
  have hb12 := (nat_add_eq_zero_p hbad).1; have hbad := (nat_add_eq_zero_p hbad).2
  have hb13 := (nat_add_eq_zero_p hbad).1; have hb14 := (nat_add_eq_zero_p hbad).2
  have hq0 : q0.2.1 ≤ 2 * M_POLY ∧ q0.2.2.1 ≤ M_POLY ∧ ((q0.2.1 : ℤ) - (M_POLY : ℤ)).natAbs = q0.2.2.2 ∧
      |(S : ℝ) * fx 0 - (((q0.2.1 : ℤ) - (M_POLY : ℤ) : ℤ) : ℝ)| ≤ (q0.2.2.1 : ℝ) := hq0_raw hb0
  have hq1 : q1.2.1 ≤ 2 * M_POLY ∧ q1.2.2.1 ≤ M_POLY ∧ ((q1.2.1 : ℤ) - (M_POLY : ℤ)).natAbs = q1.2.2.2 ∧
      |(S : ℝ) * fx 1 - (((q1.2.1 : ℤ) - (M_POLY : ℤ) : ℤ) : ℝ)| ≤ (q1.2.2.1 : ℝ) := hq1_raw hb1
  have hq2 : q2.2.1 ≤ 2 * M_POLY ∧ q2.2.2.1 ≤ M_POLY ∧ ((q2.2.1 : ℤ) - (M_POLY : ℤ)).natAbs = q2.2.2.2 ∧
      |(S : ℝ) * fx 2 - (((q2.2.1 : ℤ) - (M_POLY : ℤ) : ℤ) : ℝ)| ≤ (q2.2.2.1 : ℝ) := hq2_raw hb2
  have hq3 : q3.2.1 ≤ 2 * M_POLY ∧ q3.2.2.1 ≤ M_POLY ∧ ((q3.2.1 : ℤ) - (M_POLY : ℤ)).natAbs = q3.2.2.2 ∧
      |(S : ℝ) * fx 3 - (((q3.2.1 : ℤ) - (M_POLY : ℤ) : ℤ) : ℝ)| ≤ (q3.2.2.1 : ℝ) := hq3_raw hb3
  have hq4 : q4.2.1 ≤ 2 * M_POLY ∧ q4.2.2.1 ≤ M_POLY ∧ ((q4.2.1 : ℤ) - (M_POLY : ℤ)).natAbs = q4.2.2.2 ∧
      |(S : ℝ) * fx 4 - (((q4.2.1 : ℤ) - (M_POLY : ℤ) : ℤ) : ℝ)| ≤ (q4.2.2.1 : ℝ) := hq4_raw hb4
  have hq5 : q5.2.1 ≤ 2 * M_POLY ∧ q5.2.2.1 ≤ M_POLY ∧ ((q5.2.1 : ℤ) - (M_POLY : ℤ)).natAbs = q5.2.2.2 ∧
      |(S : ℝ) * fx 5 - (((q5.2.1 : ℤ) - (M_POLY : ℤ) : ℤ) : ℝ)| ≤ (q5.2.2.1 : ℝ) := hq5_raw hb5
  have hq6 : q6.2.1 ≤ 2 * M_POLY ∧ q6.2.2.1 ≤ M_POLY ∧ ((q6.2.1 : ℤ) - (M_POLY : ℤ)).natAbs = q6.2.2.2 ∧
      |(S : ℝ) * fx 6 - (((q6.2.1 : ℤ) - (M_POLY : ℤ) : ℤ) : ℝ)| ≤ (q6.2.2.1 : ℝ) := hq6_raw hb6
  have hq7 : q7.2.1 ≤ 2 * M_POLY ∧ q7.2.2.1 ≤ M_POLY ∧ ((q7.2.1 : ℤ) - (M_POLY : ℤ)).natAbs = q7.2.2.2 ∧
      |(S : ℝ) * fx 7 - (((q7.2.1 : ℤ) - (M_POLY : ℤ) : ℤ) : ℝ)| ≤ (q7.2.2.1 : ℝ) := hq7_raw hb7
  have hq8 : q8.2.1 ≤ 2 * M_POLY ∧ q8.2.2.1 ≤ M_POLY ∧ ((q8.2.1 : ℤ) - (M_POLY : ℤ)).natAbs = q8.2.2.2 ∧
      |(S : ℝ) * fx 8 - (((q8.2.1 : ℤ) - (M_POLY : ℤ) : ℤ) : ℝ)| ≤ (q8.2.2.1 : ℝ) := hq8_raw hb8
  have hq9 : q9.2.1 ≤ 2 * M_POLY ∧ q9.2.2.1 ≤ M_POLY ∧ ((q9.2.1 : ℤ) - (M_POLY : ℤ)).natAbs = q9.2.2.2 ∧
      |(S : ℝ) * fx 9 - (((q9.2.1 : ℤ) - (M_POLY : ℤ) : ℤ) : ℝ)| ≤ (q9.2.2.1 : ℝ) := hq9_raw hb9
  have hq10 : q10.2.1 ≤ 2 * M_POLY ∧ q10.2.2.1 ≤ M_POLY ∧ ((q10.2.1 : ℤ) - (M_POLY : ℤ)).natAbs = q10.2.2.2 ∧
      |(S : ℝ) * fx 10 - (((q10.2.1 : ℤ) - (M_POLY : ℤ) : ℤ) : ℝ)| ≤ (q10.2.2.1 : ℝ) := hq10_raw hb10
  have hq11 : q11.2.1 ≤ 2 * M_POLY ∧ q11.2.2.1 ≤ M_POLY ∧ ((q11.2.1 : ℤ) - (M_POLY : ℤ)).natAbs = q11.2.2.2 ∧
      |(S : ℝ) * fx 11 - (((q11.2.1 : ℤ) - (M_POLY : ℤ) : ℤ) : ℝ)| ≤ (q11.2.2.1 : ℝ) := hq11_raw hb11
  have hq12 : q12.2.1 ≤ 2 * M_POLY ∧ q12.2.2.1 ≤ M_POLY ∧ ((q12.2.1 : ℤ) - (M_POLY : ℤ)).natAbs = q12.2.2.2 ∧
      |(S : ℝ) * fx 12 - (((q12.2.1 : ℤ) - (M_POLY : ℤ) : ℤ) : ℝ)| ≤ (q12.2.2.1 : ℝ) := hq12_raw hb12
  have hq13 : q13.2.1 ≤ 2 * M_POLY ∧ q13.2.2.1 ≤ M_POLY ∧ ((q13.2.1 : ℤ) - (M_POLY : ℤ)).natAbs = q13.2.2.2 ∧
      |(S : ℝ) * fx 13 - (((q13.2.1 : ℤ) - (M_POLY : ℤ) : ℤ) : ℝ)| ≤ (q13.2.2.1 : ℝ) := hq13_raw hb13
  have hq14 : q14.2.1 ≤ 2 * M_POLY ∧ q14.2.2.1 ≤ M_POLY ∧ ((q14.2.1 : ℤ) - (M_POLY : ℤ)).natAbs = q14.2.2.2 ∧
      |(S : ℝ) * fx 14 - (((q14.2.1 : ℤ) - (M_POLY : ℤ) : ℤ) : ℝ)| ≤ (q14.2.2.1 : ℝ) := hq14_raw hb14
  clear_value q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 bad
  have nat_mul_eq : ∀ a b : ℕ, Nat.mul a b = a * b := fun _ _ => rfl
  refine ⟨[q0.2.1, q1.2.1, q2.2.1, q3.2.1, q4.2.1, q5.2.1, q6.2.1, q7.2.1, q8.2.1, q9.2.1, q10.2.1, q11.2.1, q12.2.1, q13.2.1, q14.2.1],
          [q0.2.2.1, q1.2.2.1, q2.2.2.1, q3.2.2.1, q4.2.2.1, q5.2.2.1, q6.2.2.1, q7.2.2.1, q8.2.2.1, q9.2.2.1, q10.2.2.1, q11.2.2.1, q12.2.2.1, q13.2.2.1, q14.2.2.1],
          [q0.2.2.2, q1.2.2.2, q2.2.2.2, q3.2.2.2, q4.2.2.2, q5.2.2.2, q6.2.2.2, q7.2.2.2, q8.2.2.2, q9.2.2.2, q10.2.2.2, q11.2.2.2, q12.2.2.2, q13.2.2.2, q14.2.2.2],
          [Nat.add q0.2.2.2 q0.2.2.1, Nat.add q1.2.2.2 q1.2.2.1, Nat.add q2.2.2.2 q2.2.2.1, Nat.add q3.2.2.2 q3.2.2.1, Nat.add q4.2.2.2 q4.2.2.1, Nat.add q5.2.2.2 q5.2.2.1, Nat.add q6.2.2.2 q6.2.2.1, Nat.add q7.2.2.2 q7.2.2.1, Nat.add q8.2.2.2 q8.2.2.1, Nat.add q9.2.2.2 q9.2.2.1, Nat.add q10.2.2.2 q10.2.2.1, Nat.add q11.2.2.2 q11.2.2.1, Nat.add q12.2.2.2 q12.2.2.1, Nat.add q13.2.2.2 q13.2.2.1, Nat.add q14.2.2.2 q14.2.2.1],
          rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, rfl, ?_, rfl, ?_, ?_⟩
  · simp only [packBase, nat_add_eq, nat_mul_eq, Nat.mul_zero, Nat.add_zero]
  · simp only [packBase, nat_add_eq, nat_mul_eq, Nat.mul_zero, Nat.add_zero]
  · simp only [packBase, nat_add_eq, nat_mul_eq, Nat.mul_zero, Nat.add_zero]
  · simp only [packBase, nat_add_eq, nat_mul_eq, Nat.mul_zero, Nat.add_zero]
  · intro k hk
    interval_cases k <;> simp only [Finset.sum_range_succ, Finset.sum_range_zero, List.getD_cons_zero, List.getD_cons_succ, nat_add_eq] <;> ring
  · intro m hm
    set f : ℕ → ℕ := fun i => [q0.2.1, q1.2.1, q2.2.1, q3.2.1, q4.2.1, q5.2.1, q6.2.1, q7.2.1, q8.2.1, q9.2.1, q10.2.1, q11.2.1, q12.2.1, q13.2.1, q14.2.1].getD i 0
    have h14 : ∑ i ∈ Finset.Ico 14 15, f i = f 14 := by simp
    have h13 : ∑ i ∈ Finset.Ico 13 15, f i = f 13 + f 14 := by rw [Finset.sum_eq_sum_Ico_succ_bot (by decide), h14]
    have h12 : ∑ i ∈ Finset.Ico 12 15, f i = f 12 + (f 13 + f 14) := by rw [Finset.sum_eq_sum_Ico_succ_bot (by decide), h13]
    have h11 : ∑ i ∈ Finset.Ico 11 15, f i = f 11 + (f 12 + (f 13 + f 14)) := by rw [Finset.sum_eq_sum_Ico_succ_bot (by decide), h12]
    have h10 : ∑ i ∈ Finset.Ico 10 15, f i = f 10 + (f 11 + (f 12 + (f 13 + f 14))) := by rw [Finset.sum_eq_sum_Ico_succ_bot (by decide), h11]
    have h9 : ∑ i ∈ Finset.Ico 9 15, f i = f 9 + (f 10 + (f 11 + (f 12 + (f 13 + f 14)))) := by rw [Finset.sum_eq_sum_Ico_succ_bot (by decide), h10]
    have h8 : ∑ i ∈ Finset.Ico 8 15, f i = f 8 + (f 9 + (f 10 + (f 11 + (f 12 + (f 13 + f 14))))) := by rw [Finset.sum_eq_sum_Ico_succ_bot (by decide), h9]
    have h7 : ∑ i ∈ Finset.Ico 7 15, f i = f 7 + (f 8 + (f 9 + (f 10 + (f 11 + (f 12 + (f 13 + f 14)))))) := by rw [Finset.sum_eq_sum_Ico_succ_bot (by decide), h8]
    have h6 : ∑ i ∈ Finset.Ico 6 15, f i = f 6 + (f 7 + (f 8 + (f 9 + (f 10 + (f 11 + (f 12 + (f 13 + f 14))))))) := by rw [Finset.sum_eq_sum_Ico_succ_bot (by decide), h7]
    have h5 : ∑ i ∈ Finset.Ico 5 15, f i = f 5 + (f 6 + (f 7 + (f 8 + (f 9 + (f 10 + (f 11 + (f 12 + (f 13 + f 14)))))))) := by rw [Finset.sum_eq_sum_Ico_succ_bot (by decide), h6]
    have h4 : ∑ i ∈ Finset.Ico 4 15, f i = f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 + (f 10 + (f 11 + (f 12 + (f 13 + f 14))))))))) := by rw [Finset.sum_eq_sum_Ico_succ_bot (by decide), h5]
    have h3 : ∑ i ∈ Finset.Ico 3 15, f i = f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 + (f 10 + (f 11 + (f 12 + (f 13 + f 14)))))))))) := by rw [Finset.sum_eq_sum_Ico_succ_bot (by decide), h4]
    have h2 : ∑ i ∈ Finset.Ico 2 15, f i = f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 + (f 10 + (f 11 + (f 12 + (f 13 + f 14))))))))))) := by rw [Finset.sum_eq_sum_Ico_succ_bot (by decide), h3]
    have h1 : ∑ i ∈ Finset.Ico 1 15, f i = f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 + (f 10 + (f 11 + (f 12 + (f 13 + f 14)))))))))))) := by rw [Finset.sum_eq_sum_Ico_succ_bot (by decide), h2]
    interval_cases m <;>
      simp only [Nat.reduceAdd, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
        f, List.getD_cons_zero, List.getD_cons_succ, nat_add_eq] <;> ring
  · intro i hi
    have hwrap : ∀ {q : ℕ × ℕ × ℕ × ℕ} {v : ℝ},
        (q.2.1 ≤ 2 * M_POLY ∧ q.2.2.1 ≤ M_POLY ∧ ((q.2.1 : ℤ) - (M_POLY : ℤ)).natAbs = q.2.2.2 ∧
         |(S : ℝ) * v - (((q.2.1 : ℤ) - (M_POLY : ℤ) : ℤ) : ℝ)| ≤ (q.2.2.1 : ℝ)) →
        q.2.1 ≤ 2 * M_POLY ∧ q.2.2.1 ≤ M_POLY ∧ q.2.2.2 ≤ M_POLY ∧ Nat.add q.2.2.2 q.2.2.1 ≤ 2 * M_POLY ∧
        ((q.2.1 : ℤ) - (M_POLY : ℤ)).natAbs = q.2.2.2 ∧ Nat.add q.2.2.2 q.2.2.1 = q.2.2.2 + q.2.2.1 ∧
        |(S : ℝ) * v - (((q.2.1 : ℤ) - (M_POLY : ℤ) : ℤ) : ℝ)| ≤ (q.2.2.1 : ℝ) := by
      intro q v ⟨h1, h2, h3, h4⟩
      have hma : q.2.2.2 ≤ M_POLY := by omega
      exact ⟨h1, h2, hma, by change q.2.2.2 + q.2.2.1 ≤ 2 * M_POLY; omega, h3, rfl, h4⟩
    interval_cases i <;> simp only [List.getD_cons_zero, List.getD_cons_succ] <;> first
      | exact hwrap hq0 | exact hwrap hq1 | exact hwrap hq2 | exact hwrap hq3 | exact hwrap hq4
      | exact hwrap hq5 | exact hwrap hq6 | exact hwrap hq7 | exact hwrap hq8 | exact hwrap hq9
      | exact hwrap hq10 | exact hwrap hq11 | exact hwrap hq12 | exact hwrap hq13 | exact hwrap hq14

private lemma nat_biased_conv_unbias_suffix {m : ℕ} (hm : m < 14) {M : ℕ}
    {mA mB : List ℕ} (ha : mA.length = 15) (hb : mB.length = 15) :
    ((natConvCoeff mA mB (15 + m) : ℤ) + (((14 - m) * (M * M) : ℕ) : ℤ)
      - (M : ℤ) * ((∑ i ∈ Finset.Ico (m + 1) 15, mA.getD i 0 : ℕ) : ℤ)
      - (M : ℤ) * ((∑ j ∈ Finset.Ico (m + 1) 15, mB.getD j 0 : ℕ) : ℤ)) =
    ∑ i ∈ Finset.Ico (m + 1) 15, ((mA.getD i 0 : ℤ) - (M : ℤ)) * ((mB.getD (15 + m - i) 0 : ℤ) - (M : ℤ)) := by
  rw [natConvCoeff_suffix ha hb (by omega) (by omega), show 15 + m + 1 - 15 = m + 1 by omega]
  have hrevB : ∑ i ∈ Finset.Ico (m + 1) 15, (mB.getD (15 + m - i) 0 : ℤ) =
      ∑ j ∈ Finset.Ico (m + 1) 15, (mB.getD j 0 : ℤ) := by
    refine Finset.sum_bij (fun i _ => 15 + m - i) ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_Ico] at hi ⊢; omega
    · intro i1 h1 i2 h2 heq; rw [Finset.mem_Ico] at h1 h2; omega
    · intro j hj; rw [Finset.mem_Ico] at hj; exact ⟨15 + m - j, Finset.mem_Ico.mpr (by omega), by omega⟩
    · intro _ _; rfl
  have hexp : ∑ i ∈ Finset.Ico (m + 1) 15, ((mA.getD i 0 : ℤ) - (M : ℤ)) * ((mB.getD (15 + m - i) 0 : ℤ) - (M : ℤ)) =
      ∑ i ∈ Finset.Ico (m + 1) 15, ((mA.getD i 0 : ℤ) * (mB.getD (15 + m - i) 0 : ℤ) - (M : ℤ) * (mA.getD i 0 : ℤ) -
        (M : ℤ) * (mB.getD (15 + m - i) 0 : ℤ) + (M : ℤ) * (M : ℤ)) :=
    Finset.sum_congr rfl fun _ _ => by ring
  rw [hexp]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, hrevB, show 15 - (m + 1) = 14 - m by omega]
  push_cast; ring

private lemma polyHiTermNat_spec {cnt l tA tB rad : ℕ} {x : ℝ}
    (hmid : |x * (S : ℝ) * (S : ℝ) -
      (((l : ℤ) + ((cnt * MM_POLY : ℕ) : ℤ) - (M_POLY : ℤ) * ((tA : ℕ) : ℤ) - (M_POLY : ℤ) * ((tB : ℕ) : ℤ) : ℤ) : ℝ)| ≤ (rad : ℝ)) :
    (S : ℝ) * |x| ≤ (polyHiTermNat cnt l tA tB rad : ℝ) := by
  unfold polyHiTermNat; dsimp only
  set pos := Nat.add l (Nat.mul cnt MM_POLY)
  set neg := Nat.mul M_POLY (Nat.add tA tB)
  have hposR : (pos : ℝ) = (l : ℝ) + ((cnt * MM_POLY : ℕ) : ℝ) := by
    change ((l + cnt * MM_POLY : ℕ) : ℝ) = _; push_cast; ring
  have hnegR : (neg : ℝ) = (M_POLY : ℝ) * (tA : ℝ) + (M_POLY : ℝ) * (tB : ℝ) := by
    change ((M_POLY * (tA + tB) : ℕ) : ℝ) = _; push_cast; ring
  have hdiffR : ((match Nat.ble neg pos with | true => Nat.sub pos neg | false => Nat.sub neg pos : ℕ) : ℝ) =
      |(pos : ℝ) - (neg : ℝ)| := by
    cases hle : Nat.ble neg pos with
    | true =>
      have h1 : neg ≤ pos := Nat.ble_eq.mp hle
      change ((pos - neg : ℕ) : ℝ) = _
      rw [Nat.cast_sub h1, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h1))]
    | false =>
      have h1 : pos ≤ neg := by
        by_contra hc; have ht : neg.ble pos = true := Nat.ble_eq.mpr (by omega)
        change neg.ble pos = false at hle; rw [hle] at ht; cases ht
      change ((neg - pos : ℕ) : ℝ) = _
      rw [Nat.cast_sub h1, abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h1)), neg_sub]
  set diff := match Nat.ble neg pos with | true => Nat.sub pos neg | false => Nat.sub neg pos
  have htri : |x * (S : ℝ) * (S : ℝ)| ≤ (diff : ℝ) + (rad : ℝ) := by
    have hsub := abs_sub_abs_le_abs_sub (x * (S : ℝ) * (S : ℝ)) ((pos : ℝ) - (neg : ℝ))
    have hmid' : |x * (S : ℝ) * (S : ℝ) - ((pos : ℝ) - (neg : ℝ))| ≤ (rad : ℝ) := by
      convert hmid using 2; rw [hposR, hnegR]; push_cast; ring
    linarith [hdiffR]
  have hS2 : |x * (S : ℝ) * (S : ℝ)| = (S : ℝ) * |x| * (S : ℝ) := by
    rw [abs_mul, abs_mul, abs_of_pos Sr_pos]; ring
  have hceil : ((diff + rad : ℕ) : ℝ) ≤ (((diff + rad + (S - 1)) / S : ℕ) : ℝ) * (S : ℝ) := by
    have hdm := Nat.div_add_mod (diff + rad + (S - 1)) S
    have hlt := Nat.mod_lt (diff + rad + (S - 1)) S_pos
    exact_mod_cast (show diff + rad ≤ ((diff + rad + (S - 1)) / S) * S by rw [Nat.mul_comm] at hdm; omega)
  have hSm1 : Sm1 = S - 1 := rfl
  change (S : ℝ) * |x| ≤ (((diff + rad + Sm1) / S : ℕ) : ℝ)
  rw [hSm1]
  have h1 : (S : ℝ) * |x| * (S : ℝ) ≤ (((diff + rad + (S - 1)) / S : ℕ) : ℝ) * (S : ℝ) := by
    rw [← hS2]; push_cast at hceil; linarith
  nlinarith [Sr_pos]

private lemma conv_err_suffix_nat {m : ℕ} (_hm : m < 14) {fx fy : ℕ → ℝ} {mA mB : ℕ → ℤ} {rA rB : ℕ → ℕ}
    (hA : ∀ i < 15, |fx i - (mA i : ℝ)| ≤ (rA i : ℝ))
    (hB : ∀ i < 15, |fy i - (mB i : ℝ)| ≤ (rB i : ℝ)) :
    |(∑ i ∈ Finset.Ico (m + 1) 15, fx i * fy (15 + m - i)) -
      (∑ i ∈ Finset.Ico (m + 1) 15, (mA i : ℝ) * (mB (15 + m - i) : ℝ))| ≤
    (∑ i ∈ Finset.Ico (m + 1) 15, (rA i : ℝ) * (((mB (15 + m - i)).natAbs + rB (15 + m - i) : ℕ) : ℝ)) +
    (∑ i ∈ Finset.Ico (m + 1) 15, ((mA i).natAbs : ℝ) * (rB (15 + m - i) : ℝ)) := by
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  have hi' := Finset.mem_Ico.mp hi
  have h1 := hA i hi'.2; have h2 := hB (15 + m - i) (by omega)
  have hfy : |fy (15 + m - i)| ≤ ((mB (15 + m - i)).natAbs : ℝ) + (rB (15 + m - i) : ℝ) := by
    have htri := abs_sub_abs_le_abs_sub (fy (15 + m - i)) (mB (15 + m - i) : ℝ)
    have hab : |(mB (15 + m - i) : ℝ)| = ((mB (15 + m - i)).natAbs : ℝ) := by rw [← Int.cast_abs, ← Int.natCast_natAbs]; rfl
    linarith
  have hma : |(mA i : ℝ)| = ((mA i).natAbs : ℝ) := by rw [← Int.cast_abs, ← Int.natCast_natAbs]; rfl
  have hdec : fx i * fy (15 + m - i) - (mA i : ℝ) * (mB (15 + m - i) : ℝ) =
      (fx i - (mA i : ℝ)) * fy (15 + m - i) + (mA i : ℝ) * (fy (15 + m - i) - (mB (15 + m - i) : ℝ)) := by ring
  rw [hdec]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, hma, Nat.cast_add]
  have hm1 := mul_le_mul h1 hfy (abs_nonneg _) (Nat.cast_nonneg _)
  have hm2 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg ((mA i).natAbs))
  linarith

private lemma poly_mul_split_nat (fa fb : ℕ → ℝ) (u : ℝ) :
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

theorem kronPolyMul15NatOpt_spec {a b lo : List Iv} {hiErr : ℤ} {fa fb : ℕ → ℝ}
    (haLen : a.length = 15) (hbLen : b.length = 15)
    (hfa : ∀ i < 15, InIv (fa i) (a.getD i ivZero))
    (hfb : ∀ j < 15, InIv (fb j) (b.getD j ivZero))
    (hres : kronPolyMul15NatOpt a b = some (lo, hiErr)) :
    lo.length = 15 ∧ 0 ≤ hiErr ∧
    (∀ k < 15, InIv (∑ i ∈ Finset.range (k + 1), fa i * fb (k - i)) (lo.getD k ivZero)) ∧
    ∀ u : ℝ, |u| ≤ 1 →
      |(∑ i ∈ Finset.range 15, fa i * u ^ i) * (∑ j ∈ Finset.range 15, fb j * u ^ j) -
        ∑ k ∈ Finset.range 15, (∑ i ∈ Finset.range (k + 1), fa i * fb (k - i)) * u ^ k| ≤
        (hiErr : ℝ) / (S : ℝ) := by
  obtain ⟨hBpos, hB1, hB2, hB3, hMM⟩ := poly_meta_fast
  delta kronPolyMul15NatOpt at hres; dsimp only at hres
  cases hpA : pack15PolyNat a with | mk bA rA =>
  rcases rA with ⟨pa, pra, pma, phA, sAs, tAs⟩
  cases hpB : pack15PolyNat b with | mk bB rB =>
  rcases rB with ⟨pb, prb, pmB, phb, sBs, tBs⟩
  rw [hpA, hpB] at hres; dsimp only at hres
  cases hbad : Nat.beq (Nat.add bA bB) 0 with
  | false => rw [hbad] at hres; cases hres
  | true =>
    rw [hbad] at hres; dsimp only at hres
    have hbad0 : Nat.add bA bB = 0 := by simpa [Nat.beq_eq] using hbad
    obtain ⟨hbA0, hbB0⟩ := nat_add_eq_zero_p hbad0
    subst hbA0 hbB0
    obtain ⟨mA, rA, maA, hbA, hmAL, hrAL, hmaAL, hhbAL, hpa, hpra, hpma, _, hsAL, hsAs, htAL, htAs, hAprop⟩ :=
      pack15PolyNat_spec haLen hfa hpA
    obtain ⟨mB, rB, maB, hbB, hmBL, hrBL, hmaBL, hhbBL, hpb, hprb, _, hphb, hsBL, hsBs, htBL, htBs, hBprop⟩ :=
      pack15PolyNat_spec hbLen hfb hpB
    set pL0 := Nat.mul pa pb; set pR10 := Nat.mul pra phb; set pR20 := Nat.mul pma prb
    have hLext : ∀ k < 29, (pL0 / B_POLY ^ k) % B_POLY = natConvCoeff mA mB k := fun k hk => by
      dsimp [pL0]; rw [hpa, hpb]
      exact packBase_mul_extract_29 hBpos hB1 hmAL hmBL (fun i hi => (hAprop i hi).1) (fun j hj => (hBprop j hj).1) hk
    have hR1ext : ∀ k < 29, (pR10 / B_POLY ^ k) % B_POLY = natConvCoeff rA hbB k := fun k hk => by
      dsimp [pR10]; rw [hpra, hphb]
      exact packBase_mul_extract_29 hBpos hB2 hrAL hhbBL (fun i hi => (hAprop i hi).2.1) (fun j hj => (hBprop j hj).2.2.2.1) hk
    have hR2ext : ∀ k < 29, (pR20 / B_POLY ^ k) % B_POLY = natConvCoeff maA rB k := fun k hk => by
      dsimp [pR20]; rw [hpma, hprb]
      exact packBase_mul_extract_29 hBpos hB3 hmaAL hrBL (fun i hi => (hAprop i hi).2.2.1) (fun j hj => (hBprop j hj).2.1) hk
    have hstepLo : ∀ k < 15, InIv (∑ i ∈ Finset.range (k + 1), fa i * fb (k - i))
        (natUnbiasIv M_POLY M_POLY MM_POLY (k + 1) S ((pL0 / B_POLY ^ k) % B_POLY)
          (sAs.getD k 0) (sBs.getD k 0) (Nat.add ((pR10 / B_POLY ^ k) % B_POLY) ((pR20 / B_POLY ^ k) % B_POLY))) := by
      intro k hk
      rw [hLext k (by omega), hR1ext k (by omega), hR2ext k (by omega), hsAs k hk, hsBs k hk]
      refine natUnbiasIv_spec S_pos ?_
      rw [hMM, nat_biased_conv_unbias hk hmAL hmBL]
      have herr := conv_err_bound (k := k)
        (fx := fun i => (S : ℝ) * fa i) (fy := fun j => (S : ℝ) * fb j)
        (mA := fun i => (mA.getD i 0 : ℤ) - (M_POLY : ℤ))
        (mB := fun j => (mB.getD j 0 : ℤ) - (M_POLY : ℤ))
        (rA := fun i => rA.getD i 0) (rB := fun j => rB.getD j 0)
        (fun i hi => (hAprop i (by omega)).2.2.2.2.2.2)
        (fun j hj => (hBprop j (by omega)).2.2.2.2.2.2)
      have hsumL : (∑ i ∈ Finset.range (k + 1), fa i * fb (k - i)) * (S : ℝ) * (S : ℝ) =
          ∑ i ∈ Finset.range (k + 1), ((S : ℝ) * fa i) * ((S : ℝ) * fb (k - i)) := by
        rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
      have hrad : ((Nat.add (natConvCoeff rA hbB k) (natConvCoeff maA rB k) : ℕ) : ℝ) =
          (∑ i ∈ Finset.range (k + 1), (rA.getD i 0 : ℝ) * ((((mB.getD (k - i) 0 : ℤ) - (M_POLY : ℤ)).natAbs + rB.getD (k - i) 0 : ℕ) : ℝ)) +
          (∑ i ∈ Finset.range (k + 1), (((mA.getD i 0 : ℤ) - (M_POLY : ℤ)).natAbs : ℝ) * (rB.getD (k - i) 0 : ℝ)) := by
        rw [nat_add_eq, natConvCoeff_prefix hrAL hhbBL hk, natConvCoeff_prefix hmaAL hrBL hk]
        push_cast; congr 1 <;> refine Finset.sum_congr rfl fun i hi => ?_
        · have hi' := Finset.mem_range.mp hi
          rw [(hBprop (k - i) (by omega)).2.2.2.2.2.1, (hBprop (k - i) (by omega)).2.2.2.2.1]; push_cast; ring
        · have hi' := Finset.mem_range.mp hi
          rw [(hAprop i (by omega)).2.2.2.2.1]
      rw [hsumL, hrad]; convert herr using 2; push_cast; rfl
    have hstepHi : ∀ m < 14, (S : ℝ) * |∑ i ∈ Finset.Ico (m + 1) 15, fa i * fb (15 + m - i)| ≤
        (polyHiTermNat (14 - m) ((pL0 / B_POLY ^ (15 + m)) % B_POLY) (tAs.getD m 0) (tBs.getD m 0)
          (Nat.add ((pR10 / B_POLY ^ (15 + m)) % B_POLY) ((pR20 / B_POLY ^ (15 + m)) % B_POLY)) : ℝ) := by
      intro m hm
      rw [hLext (15 + m) (by omega), hR1ext (15 + m) (by omega), hR2ext (15 + m) (by omega), htAs m hm, htBs m hm]
      refine polyHiTermNat_spec ?_
      rw [hMM, nat_biased_conv_unbias_suffix hm hmAL hmBL]
      have herr := conv_err_suffix_nat hm
        (fx := fun i => (S : ℝ) * fa i) (fy := fun j => (S : ℝ) * fb j)
        (mA := fun i => (mA.getD i 0 : ℤ) - (M_POLY : ℤ))
        (mB := fun j => (mB.getD j 0 : ℤ) - (M_POLY : ℤ))
        (rA := fun i => rA.getD i 0) (rB := fun j => rB.getD j 0)
        (fun i hi => (hAprop i hi).2.2.2.2.2.2)
        (fun j hj => (hBprop j hj).2.2.2.2.2.2)
      have hsumL : (∑ i ∈ Finset.Ico (m + 1) 15, fa i * fb (15 + m - i)) * (S : ℝ) * (S : ℝ) =
          ∑ i ∈ Finset.Ico (m + 1) 15, ((S : ℝ) * fa i) * ((S : ℝ) * fb (15 + m - i)) := by
        rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
      have hrad : ((Nat.add (natConvCoeff rA hbB (15 + m)) (natConvCoeff maA rB (15 + m)) : ℕ) : ℝ) =
          (∑ i ∈ Finset.Ico (m + 1) 15, (rA.getD i 0 : ℝ) * ((((mB.getD (15 + m - i) 0 : ℤ) - (M_POLY : ℤ)).natAbs + rB.getD (15 + m - i) 0 : ℕ) : ℝ)) +
          (∑ i ∈ Finset.Ico (m + 1) 15, (((mA.getD i 0 : ℤ) - (M_POLY : ℤ)).natAbs : ℝ) * (rB.getD (15 + m - i) 0 : ℝ)) := by
        rw [nat_add_eq, natConvCoeff_suffix hrAL hhbBL (by omega) (by omega), natConvCoeff_suffix hmaAL hrBL (by omega) (by omega),
            show 15 + m + 1 - 15 = m + 1 by omega]
        push_cast; congr 1 <;> refine Finset.sum_congr rfl fun i hi => ?_
        · have hi' := Finset.mem_Ico.mp hi
          rw [(hBprop (15 + m - i) (by omega)).2.2.2.2.2.1, (hBprop (15 + m - i) (by omega)).2.2.2.2.1]; push_cast; ring
        · have hi' := Finset.mem_Ico.mp hi
          rw [(hAprop i hi'.2).2.2.2.2.1]
      rw [hsumL, hrad]; convert herr using 2; push_cast; rfl
    obtain ⟨sA0, sA1, sA2, sA3, sA4, sA5, sA6, sA7, sA8, sA9, sA10, sA11, sA12, sA13, sA14, rfl⟩ := list_eq_15 hsAL
    obtain ⟨sB0, sB1, sB2, sB3, sB4, sB5, sB6, sB7, sB8, sB9, sB10, sB11, sB12, sB13, sB14, rfl⟩ := list_eq_15 hsBL
    have list_eq_14 : ∀ {l : List ℕ}, l.length = 14 → ∃ z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13,
        l = [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13] := by
      intro l h; cases l with | nil => simp at h | cons z0 l => cases l with | nil => simp at h | cons z1 l =>
      cases l with | nil => simp at h | cons z2 l => cases l with | nil => simp at h | cons z3 l =>
      cases l with | nil => simp at h | cons z4 l => cases l with | nil => simp at h | cons z5 l =>
      cases l with | nil => simp at h | cons z6 l => cases l with | nil => simp at h | cons z7 l =>
      cases l with | nil => simp at h | cons z8 l => cases l with | nil => simp at h | cons z9 l =>
      cases l with | nil => simp at h | cons z10 l => cases l with | nil => simp at h | cons z11 l =>
      cases l with | nil => simp at h | cons z12 l => cases l with | nil => simp at h | cons z13 l =>
      cases l with | cons _ _ => simp at h | nil => exact ⟨z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, rfl⟩
    obtain ⟨tA1, tA2, tA3, tA4, tA5, tA6, tA7, tA8, tA9, tA10, tA11, tA12, tA13, tA14, rfl⟩ := list_eq_14 htAL
    obtain ⟨tB1, tB2, tB3, tB4, tB5, tB6, tB7, tB8, tB9, tB10, tB11, tB12, tB13, tB14, rfl⟩ := list_eq_14 htBL
    unfold unpack15PolyLoNat unpack14PolyHiNat at hres
    simp only [Option.some.injEq, Prod.mk.injEq] at hres
    obtain ⟨rfl, rfl⟩ := hres
    have hdiv2 : ∀ x : ℕ, (x / B_POLY) / B_POLY = x / B_POLY ^ 2 := fun x => by
      rw [Nat.div_div_eq_div_mul, sq]
    have hdivS : ∀ (x k : ℕ), (x / B_POLY ^ k) / B_POLY = x / B_POLY ^ (k + 1) := fun x k => by
      rw [Nat.div_div_eq_div_mul, pow_succ]
    refine ⟨rfl, Int.natCast_nonneg _, fun k hk => ?_, fun u hu => ?_⟩
    · have hl0 := hstepLo 0 (by decide); have hl1 := hstepLo 1 (by decide); have hl2 := hstepLo 2 (by decide)
      have hl3 := hstepLo 3 (by decide); have hl4 := hstepLo 4 (by decide); have hl5 := hstepLo 5 (by decide)
      have hl6 := hstepLo 6 (by decide); have hl7 := hstepLo 7 (by decide); have hl8 := hstepLo 8 (by decide)
      have hl9 := hstepLo 9 (by decide); have hl10 := hstepLo 10 (by decide); have hl11 := hstepLo 11 (by decide)
      have hl12 := hstepLo 12 (by decide); have hl13 := hstepLo 13 (by decide); have hl14 := hstepLo 14 (by decide)
      simp only [List.getD_cons_zero, List.getD_cons_succ, pow_zero, Nat.div_one, pow_one] at hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9 hl10 hl11 hl12 hl13 hl14
      interval_cases k <;>
        simp only [List.getD_cons_zero, List.getD_cons_succ, nat_div_eq, nat_mod_eq, hdiv2, hdivS] <;>
        first
        | exact hl0 | exact hl1 | exact hl2 | exact hl3 | exact hl4
        | exact hl5 | exact hl6 | exact hl7 | exact hl8 | exact hl9
        | exact hl10 | exact hl11 | exact hl12 | exact hl13 | exact hl14
    · rw [poly_mul_split_nat fa fb u, add_sub_cancel_left]
      have hle_sum : |∑ j ∈ Finset.range 14, (∑ i ∈ Finset.Ico (j + 1) 15, fa i * fb (15 + j - i)) * u ^ (15 + j)| ≤
          ∑ j ∈ Finset.range 14, |∑ i ∈ Finset.Ico (j + 1) 15, fa i * fb (15 + j - i)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => by
          rw [abs_mul, abs_pow]
          exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg u) hu))
      rw [le_div_iff₀ Sr_pos, mul_comm]
      have hS_sum : (S : ℝ) * ∑ j ∈ Finset.range 14, |∑ i ∈ Finset.Ico (j + 1) 15, fa i * fb (15 + j - i)| =
          ∑ j ∈ Finset.range 14, (S : ℝ) * |∑ i ∈ Finset.Ico (j + 1) 15, fa i * fb (15 + j - i)| := Finset.mul_sum _ _ _
      refine (mul_le_mul_of_nonneg_left hle_sum Sr_pos.le).trans ?_
      rw [hS_sum]
      have h0 := hstepHi 0 (by decide); have h1 := hstepHi 1 (by decide); have h2 := hstepHi 2 (by decide)
      have h3 := hstepHi 3 (by decide); have h4 := hstepHi 4 (by decide); have h5 := hstepHi 5 (by decide)
      have h6 := hstepHi 6 (by decide); have h7 := hstepHi 7 (by decide); have h8 := hstepHi 8 (by decide)
      have h9 := hstepHi 9 (by decide); have h10 := hstepHi 10 (by decide); have h11 := hstepHi 11 (by decide)
      have h12 := hstepHi 12 (by decide); have h13 := hstepHi 13 (by decide)
      simp only [List.getD_cons_zero, List.getD_cons_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, nat_add_eq, Nat.reduceAdd, Nat.reduceSub] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 ⊢
      simp only [Int.ofNat_eq_natCast, nat_div_eq, nat_mod_eq, hdiv2, hdivS, Nat.cast_add, Int.cast_add, Int.cast_natCast, Nat.reduceAdd]
      linarith

end Trace86.Fmm

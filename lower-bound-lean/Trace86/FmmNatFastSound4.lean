module

public import Trace86.FmmNatFastSound2
import Trace86.FmmEnergySound

@[expose] public section

open Real AuxCore

namespace Trace86.Fmm

private lemma nat_add_eq_zero_iff4 {a b : ℕ} (h : Nat.add a b = 0) : a = 0 ∧ b = 0 := by
  change a + b = 0 at h; omega

private lemma natConvCoeff_le_mul4 {as bs : List ℕ} {n MA MB k : ℕ}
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

private lemma packBase_mul_extract4 {B n MA MB : ℕ} {as bs : List ℕ}
    (hB : 0 < B) (hBound : n * (MA * MB) < B)
    (ha : as.length = n) (hb : bs.length = n)
    (haM : ∀ i < n, as.getD i 0 ≤ MA) (hbM : ∀ j < n, bs.getD j 0 ≤ MB)
    {k : ℕ} (hk : k < n) :
    ((Nat.mul (packBase B as) (packBase B bs)) / B ^ k) % B = natConvCoeff as bs k := by
  change ((packBase B as * packBase B bs) / B ^ k) % B = _
  rw [packBase_mul_eq]
  exact radix_extract hB
    (fun m _ => lt_of_le_of_lt (natConvCoeff_le_mul4 ha hb haM hbM) hBound)
    (by omega)

private def l2lPosKNat : List ℕ := l2lPosK.map fun x => (x + MBI_L2L).toNat
private def l2lNegKNat : List ℕ := l2lNegK.map fun x => (x + MBI_L2L).toNat
private def l2lPosPBNat : List ℕ :=
  [362056198144, 724112396288, 1042579448832, 1331987070976, 1610497406720,
   1886101799424, 2161100787328, 2435995991552, 2710876060656, 2985754207840,
   3260632138808, 3535510047936, 3810387955062, 4085265862020, 4360143768965]
private def l2lNegPBNat : List ℕ :=
  [362056198144, 549755813888, 868222866432, 1128571058176, 1407081393920,
   1681232815104, 1956231803008, 2231092412672, 2505972481776, 2780850148480,
   3055728079448, 3330605984208, 3605483891334, 3880361798264, 4155239705209]

private lemma l2l_fast_const_ok :
    l2lPosPacked = packBase B_L2L l2lPosKNat ∧
    l2lNegPacked = packBase B_L2L l2lNegKNat ∧
    l2lAbsPacked = packBase B_L2L l2lAbsK ∧
    0 < B_L2L ∧ 15 * ((2 * MA_L2L) * (2 * MB_L2L)) < B_L2L ∧
    15 * (MA_L2L * MB_L2L) < B_L2L ∧ MAMB_L2L = MA_L2L * MB_L2L ∧
    l2lPosKNat.length = 15 ∧ l2lNegKNat.length = 15 ∧ l2lAbsK.length = 15 ∧ l2lDens.length = 15 ∧
    (List.range 15).all (fun t =>
      decide (l2lPosKNat.getD t 0 ≤ 2 * MB_L2L) &&
      decide (l2lNegKNat.getD t 0 ≤ 2 * MB_L2L) &&
      decide (l2lAbsK.getD t 0 ≤ MB_L2L) &&
      ((l2lPosKNat.getD t 0 : ℤ) - (MB_L2L : ℤ) == l2lPosK.getD t 0) &&
      ((l2lNegKNat.getD t 0 : ℤ) - (MB_L2L : ℤ) == l2lNegK.getD t 0) &&
      (l2lAbsK.getD t 0 == (l2lPosK.getD t 0).natAbs) &&
      (l2lAbsK.getD t 0 == (l2lNegK.getD t 0).natAbs)) = true ∧
    (List.range 15).all (fun m =>
      (l2lPosPBNat.getD m 0 == (List.range (m + 1)).foldl (fun a u => a + l2lPosKNat.getD u 0) 0) &&
      (l2lNegPBNat.getD m 0 == (List.range (m + 1)).foldl (fun a u => a + l2lNegKNat.getD u 0) 0) &&
      decide (0 < l2lDens.getD m 0) &&
      (List.range (m + 1)).all (fun u =>
        (fact15Rev.getD u 0 : ℤ) * l2lPosK.getD (m - u) 0 == ((Nat.choose (14 - u) (14 - m) * l2lDens.getD m 0 : ℕ) : ℤ) &&
        (fact15Rev.getD u 0 : ℤ) * l2lNegK.getD (m - u) 0 == (-1 : ℤ) ^ (m - u) * ((Nat.choose (14 - u) (14 - m) * l2lDens.getD m 0 : ℕ) : ℤ))) = true := by
  decide +kernel

private lemma foldl_range_add_eq_sum (f : ℕ → ℕ) :
    ∀ n a : ℕ, (List.range n).foldl (fun acc u => acc + f u) a = a + ∑ u ∈ Finset.range n, f u
  | 0, a => by simp
  | n + 1, a => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        foldl_range_add_eq_sum f n a, Finset.sum_range_succ]; omega

private lemma l2l_mr_wrap (q : ℕ × ℕ × ℕ) {M d c u e : ℕ} {v : ℝ}
    (hc : fact15Rev.getD u 0 = c) (hd : (d : ℝ) = (2 : ℝ) ^ e)
    (h : q.2.1 ≤ 2 * M ∧ q.2.2 ≤ M ∧ |v / (d : ℝ) * (c : ℝ) * (S : ℝ) - (((q.2.1 : ℤ) - (M : ℤ) : ℤ) : ℝ)| ≤ (q.2.2 : ℝ)) :
    q.2.1 ≤ 2 * M ∧ q.2.2 ≤ M ∧
    |(S : ℝ) * ((fact15Rev.getD u 0 : ℝ) * (v / (2 : ℝ) ^ e)) - (((q.2.1 : ℤ) - (M : ℤ) : ℤ) : ℝ)| ≤ (q.2.2 : ℝ) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2, ?_⟩
  rw [hc, ← hd]; convert h3 using 2; ring

theorem pack15L2L_spec {L : LocalPoly} {f : ℕ → ℝ} {pv prv : ℕ} {sAs : List ℕ}
    (hLen : L.length = 15) (hf : ∀ k < 15, InIv (f k) (L.getD k ivZero))
    (heq : pack15L2L L = (0, pv, prv, sAs)) :
    ∃ (mA rA : List ℕ),
      mA.length = 15 ∧ rA.length = 15 ∧
      pv = packBase B_L2L mA ∧ prv = packBase B_L2L rA ∧
      sAs.length = 15 ∧
      (∀ m < 15, sAs.getD m 0 = ∑ u ∈ Finset.range (m + 1), mA.getD u 0) ∧
      (∀ u < 15, mA.getD u 0 ≤ 2 * MA_L2L ∧ rA.getD u 0 ≤ MA_L2L ∧
        |(S : ℝ) * ((fact15Rev.getD u 0 : ℝ) * (f (14 - u) / (2 : ℝ) ^ (14 - u))) -
          (((mA.getD u 0 : ℤ) - (MA_L2L : ℤ) : ℤ) : ℝ)| ≤ (rA.getD u 0 : ℝ)) := by
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, rfl⟩ := list_eq_15 hLen
  delta pack15L2L at heq
  dsimp (config := { zeta := false }) only at heq
  extract_lets q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14
    bad pv' prv' s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 s14 at heq
  injection heq with hbad hrest; injection hrest with hpv hrest; injection hrest with hprv hsAs
  subst hpv hprv hsAs
  have hb0 : q0.1 = 0 := (nat_add_eq_zero_iff4 hbad).1; have hbad := (nat_add_eq_zero_iff4 hbad).2
  have hb1 : q1.1 = 0 := (nat_add_eq_zero_iff4 hbad).1; have hbad := (nat_add_eq_zero_iff4 hbad).2
  have hb2 : q2.1 = 0 := (nat_add_eq_zero_iff4 hbad).1; have hbad := (nat_add_eq_zero_iff4 hbad).2
  have hb3 : q3.1 = 0 := (nat_add_eq_zero_iff4 hbad).1; have hbad := (nat_add_eq_zero_iff4 hbad).2
  have hb4 : q4.1 = 0 := (nat_add_eq_zero_iff4 hbad).1; have hbad := (nat_add_eq_zero_iff4 hbad).2
  have hb5 : q5.1 = 0 := (nat_add_eq_zero_iff4 hbad).1; have hbad := (nat_add_eq_zero_iff4 hbad).2
  have hb6 : q6.1 = 0 := (nat_add_eq_zero_iff4 hbad).1; have hbad := (nat_add_eq_zero_iff4 hbad).2
  have hb7 : q7.1 = 0 := (nat_add_eq_zero_iff4 hbad).1; have hbad := (nat_add_eq_zero_iff4 hbad).2
  have hb8 : q8.1 = 0 := (nat_add_eq_zero_iff4 hbad).1; have hbad := (nat_add_eq_zero_iff4 hbad).2
  have hb9 : q9.1 = 0 := (nat_add_eq_zero_iff4 hbad).1; have hbad := (nat_add_eq_zero_iff4 hbad).2
  have hb10 : q10.1 = 0 := (nat_add_eq_zero_iff4 hbad).1; have hbad := (nat_add_eq_zero_iff4 hbad).2
  have hb11 : q11.1 = 0 := (nat_add_eq_zero_iff4 hbad).1; have hbad := (nat_add_eq_zero_iff4 hbad).2
  have hb12 : q12.1 = 0 := (nat_add_eq_zero_iff4 hbad).1; have hbad := (nat_add_eq_zero_iff4 hbad).2
  have hb13 : q13.1 = 0 := (nat_add_eq_zero_iff4 hbad).1; have hb14 : q14.1 = 0 := (nat_add_eq_zero_iff4 hbad).2
  have hq0 := l2l_mr_wrap q0 (u := 0) (e := 14) rfl (by norm_num) (ivDivPowMulMR_spec (by decide : 0 < 16384) (hf 14 (by omega)) hb0)
  have hq1 := l2l_mr_wrap q1 (u := 1) (e := 13) rfl (by norm_num) (ivDivPowMulMR_spec (by decide : 0 < 8192) (hf 13 (by omega)) hb1)
  have hq2 := l2l_mr_wrap q2 (u := 2) (e := 12) rfl (by norm_num) (ivDivPowMulMR_spec (by decide : 0 < 4096) (hf 12 (by omega)) hb2)
  have hq3 := l2l_mr_wrap q3 (u := 3) (e := 11) rfl (by norm_num) (ivDivPowMulMR_spec (by decide : 0 < 2048) (hf 11 (by omega)) hb3)
  have hq4 := l2l_mr_wrap q4 (u := 4) (e := 10) rfl (by norm_num) (ivDivPowMulMR_spec (by decide : 0 < 1024) (hf 10 (by omega)) hb4)
  have hq5 := l2l_mr_wrap q5 (u := 5) (e := 9) rfl (by norm_num) (ivDivPowMulMR_spec (by decide : 0 < 512) (hf 9 (by omega)) hb5)
  have hq6 := l2l_mr_wrap q6 (u := 6) (e := 8) rfl (by norm_num) (ivDivPowMulMR_spec (by decide : 0 < 256) (hf 8 (by omega)) hb6)
  have hq7 := l2l_mr_wrap q7 (u := 7) (e := 7) rfl (by norm_num) (ivDivPowMulMR_spec (by decide : 0 < 128) (hf 7 (by omega)) hb7)
  have hq8 := l2l_mr_wrap q8 (u := 8) (e := 6) rfl (by norm_num) (ivDivPowMulMR_spec (by decide : 0 < 64) (hf 6 (by omega)) hb8)
  have hq9 := l2l_mr_wrap q9 (u := 9) (e := 5) rfl (by norm_num) (ivDivPowMulMR_spec (by decide : 0 < 32) (hf 5 (by omega)) hb9)
  have hq10 := l2l_mr_wrap q10 (u := 10) (e := 4) rfl (by norm_num) (ivDivPowMulMR_spec (by decide : 0 < 16) (hf 4 (by omega)) hb10)
  have hq11 := l2l_mr_wrap q11 (u := 11) (e := 3) rfl (by norm_num) (ivDivPowMulMR_spec (by decide : 0 < 8) (hf 3 (by omega)) hb11)
  have hq12 := l2l_mr_wrap q12 (u := 12) (e := 2) rfl (by norm_num) (ivDivPowMulMR_spec (by decide : 0 < 4) (hf 2 (by omega)) hb12)
  have hq13 := l2l_mr_wrap q13 (u := 13) (e := 1) rfl (by norm_num) (ivDivPowMulMR_spec (by decide : 0 < 2) (hf 1 (by omega)) hb13)
  have hq14 := l2l_mr_wrap q14 (u := 14) (e := 0) rfl (by norm_num) (ivDivPowMulMR_spec (by decide : 0 < 1) (hf 0 (by omega)) hb14)
  clear_value q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14
  refine ⟨[q0.2.1, q1.2.1, q2.2.1, q3.2.1, q4.2.1, q5.2.1, q6.2.1, q7.2.1, q8.2.1, q9.2.1, q10.2.1, q11.2.1, q12.2.1, q13.2.1, q14.2.1],
          [q0.2.2, q1.2.2, q2.2.2, q3.2.2, q4.2.2, q5.2.2, q6.2.2, q7.2.2, q8.2.2, q9.2.2, q10.2.2, q11.2.2, q12.2.2, q13.2.2, q14.2.2],
          rfl, rfl, packBase_horner15 .., packBase_horner15 .., rfl, ?_, ?_⟩
  · intro m hm
    match m with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 =>
      simp only [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14,
        Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        List.getD_cons_zero, List.getD_cons_succ, nat_add_eq]
    | n + 15 => omega
  · intro u hu
    match u with
    | 0 => exact hq0 | 1 => exact hq1 | 2 => exact hq2 | 3 => exact hq3 | 4 => exact hq4
    | 5 => exact hq5 | 6 => exact hq6 | 7 => exact hq7 | 8 => exact hq8 | 9 => exact hq9
    | 10 => exact hq10 | 11 => exact hq11 | 12 => exact hq12 | 13 => exact hq13 | 14 => exact hq14
    | n + 15 => omega

private lemma tuple4_fst_zero {α β γ : Type} {t : ℕ × α × β × γ} (h : t.1 = 0) :
    t = (0, t.2.1, t.2.2.1, t.2.2.2) := by
  rcases t with ⟨b, a1, a2, a3⟩; dsimp only at h ⊢; subst h; rfl

theorem l2lShiftHalfNatOpt_spec {L res : LocalPoly} {f : ℕ → ℝ} {sign : ℤ}
    (hLen : L.length = 15) (hsign : sign = 1 ∨ sign = -1)
    (hf : ∀ k < 15, InIv (f k) (L.getD k ivZero))
    (hres : l2lShiftHalfNatOpt L sign = some res) :
    res.length = 15 ∧
    ∀ j < 15, InIv (∑ k ∈ Finset.Ico j 15, ((Nat.choose k j : ℕ) : ℝ) * (sign : ℝ) ^ (k - j) * (f k / (2 : ℝ) ^ k))
      (res.getD j ivZero) := by
  obtain ⟨hpPk, hnPk, haPk, hBpos, hB1, hB2, hMM, hkpL, hknL, hkaL, hdL, hKAll, hMAll⟩ := l2l_fast_const_ok
  delta l2lShiftHalfNatOpt at hres; dsimp only at hres
  set pk := pack15L2L L
  cases hbz : Nat.beq pk.1 0 with
  | false => rw [hbz] at hres; simp at hres
  | true =>
    rw [hbz] at hres
    have hbad0 : pk.1 = 0 := by simpa [Nat.beq_eq] using hbz
    have hpkEq : pack15L2L L = (0, pk.2.1, pk.2.2.1, pk.2.2.2) := tuple4_fst_zero hbad0
    obtain ⟨mA, rA, hmA, hrA, hpv, hprv, hsALen, hsA, hA⟩ := pack15L2L_spec hLen hf hpkEq
    obtain ⟨sA0, sA1, sA2, sA3, sA4, sA5, sA6, sA7, sA8, sA9, sA10, sA11, sA12, sA13, sA14, hsEq⟩ := list_eq_15 hsALen
    rw [hsEq] at hres hsA; dsimp only at hres
    have hstep : ∀ (isNeg : Bool), (isNeg = false ∧ sign = 1) ∨ (isNeg = true ∧ sign = -1) →
        ∀ (m : ℕ) (hm : m < 15),
        InIv (∑ k ∈ Finset.Ico (14 - m) 15, ((Nat.choose k (14 - m) : ℕ) : ℝ) * (sign : ℝ) ^ (k - (14 - m)) * (f k / (2 : ℝ) ^ k))
          (natUnbiasIv MA_L2L MB_L2L MAMB_L2L (m + 1) (l2lDens.getD m 0)
            ((Nat.mul pk.2.1 (if isNeg then l2lNegPacked else l2lPosPacked) / B_L2L ^ m) % B_L2L)
            ([sA0, sA1, sA2, sA3, sA4, sA5, sA6, sA7, sA8, sA9, sA10, sA11, sA12, sA13, sA14].getD m 0)
            ((if isNeg then l2lNegPBNat else l2lPosPBNat).getD m 0)
            ((Nat.mul pk.2.2.1 l2lAbsPacked / B_L2L ^ m) % B_L2L)) := by
      intro isNeg hisNeg m hm
      set kNat : List ℕ := if isNeg then l2lNegKNat else l2lPosKNat
      set kInt : List ℤ := if isNeg then l2lNegK else l2lPosK
      set kPB : List ℕ := if isNeg then l2lNegPBNat else l2lPosPBNat
      have hkLen : kNat.length = 15 := by rcases hisNeg with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [kNat, h, hkpL, hknL]
      have hkPk : (if isNeg then l2lNegPacked else l2lPosPacked) = packBase B_L2L kNat := by
        rcases hisNeg with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [kNat, h, hpPk, hnPk]
      have hmChk := List.all_eq_true.mp hMAll m (List.mem_range.mpr hm)
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hmChk
      obtain ⟨⟨⟨hPBp, hPBn⟩, hdenPos⟩, hidAll⟩ := hmChk
      have hkBnd : ∀ t < 15, kNat.getD t 0 ≤ 2 * MB_L2L ∧ (kNat.getD t 0 : ℤ) - (MB_L2L : ℤ) = kInt.getD t 0 ∧
          l2lAbsK.getD t 0 = (kInt.getD t 0).natAbs ∧ l2lAbsK.getD t 0 ≤ MB_L2L := by
        intro t ht
        have hkt := List.all_eq_true.mp hKAll t (List.mem_range.mpr ht)
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hkt
        obtain ⟨⟨⟨⟨⟨⟨hpLe, hnLe⟩, haLe⟩, hpSub⟩, hnSub⟩, haPos⟩, haNeg⟩ := hkt
        rcases hisNeg with ⟨h, _⟩ | ⟨h, _⟩
        · simp only [kNat, kInt, h, Bool.false_eq_true, ↓reduceIte]
          exact ⟨hpLe, hpSub, haPos, haLe⟩
        · simp only [kNat, kInt, h, ↓reduceIte]
          exact ⟨hnLe, hnSub, haNeg, haLe⟩
      have hkPB_eq : kPB.getD m 0 = ∑ u ∈ Finset.range (m + 1), kNat.getD u 0 := by
        rcases hisNeg with ⟨h, _⟩ | ⟨h, _⟩
        · simp only [kPB, kNat, h, Bool.false_eq_true, ↓reduceIte]; rw [hPBp, foldl_range_add_eq_sum]; simp
        · simp only [kPB, kNat, h, ↓reduceIte]; rw [hPBn, foldl_range_add_eq_sum]; simp
      rw [hpv, hprv, hkPk, haPk,
          packBase_mul_extract4 hBpos hB1 hmA hkLen (fun u hu => (hA u hu).1) (fun t ht => (hkBnd t ht).1) hm,
          packBase_mul_extract4 hBpos hB2 hrA hkaL (fun u hu => (hA u hu).2.1) (fun t ht => (hkBnd t ht).2.2.2) hm,
          hsA m hm, hkPB_eq]
      apply natUnbiasIv_spec hdenPos
      rw [hMM, nat_biased_conv_unbias hm hmA hkLen, natConvCoeff_prefix hrA hkaL hm]
      have herr := conv_err_bound (k := m)
        (fx := fun u => (S : ℝ) * ((fact15Rev.getD u 0 : ℝ) * (f (14 - u) / (2 : ℝ) ^ (14 - u))))
        (fy := fun t => (kInt.getD t 0 : ℝ))
        (mA := fun u => (mA.getD u 0 : ℤ) - (MA_L2L : ℤ))
        (mB := fun t => (kNat.getD t 0 : ℤ) - (MB_L2L : ℤ))
        (rA := fun u => rA.getD u 0) (rB := fun _ => 0)
        (fun u hu => (hA u (by omega)).2.2)
        (fun t ht => by rw [(hkBnd t (by omega)).2.1]; simp)
      have hrad_eq : (∑ u ∈ Finset.range (m + 1), (rA.getD u 0 : ℝ) * ((((kNat.getD (m - u) 0 : ℤ) - (MB_L2L : ℤ)).natAbs + 0 : ℕ) : ℝ)) +
          (∑ u ∈ Finset.range (m + 1), (((mA.getD u 0 : ℤ) - (MA_L2L : ℤ)).natAbs : ℝ) * ((0 : ℕ) : ℝ)) =
          ((∑ u ∈ Finset.range (m + 1), rA.getD u 0 * l2lAbsK.getD (m - u) 0 : ℕ) : ℝ) := by
        simp only [Nat.cast_zero, mul_zero, Finset.sum_const_zero, add_zero, Nat.cast_sum]
        refine Finset.sum_congr rfl fun u hu => ?_
        have hum : m - u < 15 := by have := Finset.mem_range.mp hu; omega
        rw [(hkBnd (m - u) hum).2.1, ← (hkBnd (m - u) hum).2.2.1]; push_cast; rfl
      have hsum_eq : ∑ u ∈ Finset.range (m + 1),
          ((S : ℝ) * ((fact15Rev.getD u 0 : ℝ) * (f (14 - u) / (2 : ℝ) ^ (14 - u)))) * (kInt.getD (m - u) 0 : ℝ) =
          (∑ k ∈ Finset.Ico (14 - m) 15, ((Nat.choose k (14 - m) : ℕ) : ℝ) * (sign : ℝ) ^ (k - (14 - m)) * (f k / (2 : ℝ) ^ k)) *
            (S : ℝ) * (l2lDens.getD m 0 : ℝ) := by
        have hIco : ∑ k ∈ Finset.Ico (14 - m) 15, ((Nat.choose k (14 - m) : ℕ) : ℝ) * (sign : ℝ) ^ (k - (14 - m)) * (f k / (2 : ℝ) ^ k) =
            ∑ u ∈ Finset.range (m + 1), ((Nat.choose (14 - u) (14 - m) : ℕ) : ℝ) * (sign : ℝ) ^ (m - u) * (f (14 - u) / (2 : ℝ) ^ (14 - u)) := by
          refine Finset.sum_bij (fun k _ => 14 - k) ?_ ?_ ?_ ?_
          · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega
          · intro k1 hk1 k2 hk2 heq; rw [Finset.mem_Ico] at hk1 hk2; omega
          · intro u hu; rw [Finset.mem_range] at hu; exact ⟨14 - u, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro k hk; rw [Finset.mem_Ico] at hk
            simp only [show 14 - (14 - k) = k by omega, show m - (14 - k) = k - (14 - m) by omega]
        rw [hIco, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u hu => ?_
        have hum : u ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
        have hid := List.all_eq_true.mp hidAll u (List.mem_range.mpr (by omega))
        simp only [Bool.and_eq_true, beq_iff_eq] at hid
        rcases hisNeg with ⟨hn, hs1⟩ | ⟨hn, hs1⟩
        · have hR : (fact15Rev.getD u 0 : ℝ) * (l2lPosK.getD (m - u) 0 : ℝ) =
              ((Nat.choose (14 - u) (14 - m) : ℕ) : ℝ) * (l2lDens.getD m 0 : ℝ) := by
            have := congrArg (Int.cast (R := ℝ)) hid.1; push_cast at this; exact this
          simp only [kInt, hn, hs1, Bool.false_eq_true, ↓reduceIte, Int.cast_one, one_pow, mul_one]
          linear_combination (S : ℝ) * (f (14 - u) / (2 : ℝ) ^ (14 - u)) * hR
        · have hR : (fact15Rev.getD u 0 : ℝ) * (l2lNegK.getD (m - u) 0 : ℝ) =
              (-1 : ℝ) ^ (m - u) * (((Nat.choose (14 - u) (14 - m) : ℕ) : ℝ) * (l2lDens.getD m 0 : ℝ)) := by
            have := congrArg (Int.cast (R := ℝ)) hid.2; push_cast at this; exact this
          simp only [kInt, hn, hs1, ↓reduceIte, Int.cast_neg, Int.cast_one]
          linear_combination (S : ℝ) * (f (14 - u) / (2 : ℝ) ^ (14 - u)) * hR
      rw [hsum_eq, hrad_eq] at herr
      simpa only [Int.cast_sum, Int.cast_mul, Int.cast_sub, Int.cast_natCast] using herr
    rcases hsign with rfl | rfl
    · dsimp only at hres
      rw [← Option.some.inj hres]
      have hs := hstep false (Or.inl ⟨rfl, rfl⟩)
      simp only [Bool.false_eq_true, ↓reduceIte] at hs
      refine ⟨rfl, fun j hj => ?_⟩
      match j with
      | 0 => simpa [l2lDens, l2lPosPBNat, nat_div_eq, nat_mod_eq, Nat.div_div_eq_div_mul, pow_succ] using hs 14 (by omega)
      | 1 => simpa [l2lDens, l2lPosPBNat, nat_div_eq, nat_mod_eq, Nat.div_div_eq_div_mul, pow_succ] using hs 13 (by omega)
      | 2 => simpa [l2lDens, l2lPosPBNat, nat_div_eq, nat_mod_eq, Nat.div_div_eq_div_mul, pow_succ] using hs 12 (by omega)
      | 3 => simpa [l2lDens, l2lPosPBNat, nat_div_eq, nat_mod_eq, Nat.div_div_eq_div_mul, pow_succ] using hs 11 (by omega)
      | 4 => simpa [l2lDens, l2lPosPBNat, nat_div_eq, nat_mod_eq, Nat.div_div_eq_div_mul, pow_succ] using hs 10 (by omega)
      | 5 => simpa [l2lDens, l2lPosPBNat, nat_div_eq, nat_mod_eq, Nat.div_div_eq_div_mul, pow_succ] using hs 9 (by omega)
      | 6 => simpa [l2lDens, l2lPosPBNat, nat_div_eq, nat_mod_eq, Nat.div_div_eq_div_mul, pow_succ] using hs 8 (by omega)
      | 7 => simpa [l2lDens, l2lPosPBNat, nat_div_eq, nat_mod_eq, Nat.div_div_eq_div_mul, pow_succ] using hs 7 (by omega)
      | 8 => simpa [l2lDens, l2lPosPBNat, nat_div_eq, nat_mod_eq, Nat.div_div_eq_div_mul, pow_succ] using hs 6 (by omega)
      | 9 => simpa [l2lDens, l2lPosPBNat, nat_div_eq, nat_mod_eq, Nat.div_div_eq_div_mul, pow_succ] using hs 5 (by omega)
      | 10 => simpa [l2lDens, l2lPosPBNat, nat_div_eq, nat_mod_eq, Nat.div_div_eq_div_mul, pow_succ] using hs 4 (by omega)
      | 11 => simpa [l2lDens, l2lPosPBNat, nat_div_eq, nat_mod_eq, Nat.div_div_eq_div_mul, pow_succ] using hs 3 (by omega)
      | 12 => simpa [l2lDens, l2lPosPBNat, nat_div_eq, nat_mod_eq, Nat.div_div_eq_div_mul, pow_succ] using hs 2 (by omega)
      | 13 => simpa [l2lDens, l2lPosPBNat, nat_div_eq, nat_mod_eq, Nat.div_div_eq_div_mul, pow_succ] using hs 1 (by omega)
      | 14 => simpa [l2lDens, l2lPosPBNat, nat_div_eq, nat_mod_eq] using hs 0 (by omega)
      | n + 15 => omega
    · have hneg1 : (-1 : ℤ) = Int.negSucc 0 := rfl
      rw [hneg1] at hres; dsimp only at hres
      rw [← Option.some.inj hres]
      have hs := hstep true (Or.inr ⟨rfl, rfl⟩)
      simp only [↓reduceIte] at hs
      refine ⟨rfl, fun j hj => ?_⟩
      match j with
      | 0 => simpa [l2lDens, l2lNegPBNat, nat_div_eq, nat_mod_eq, Nat.div_div_eq_div_mul, pow_succ] using hs 14 (by omega)
      | 1 => simpa [l2lDens, l2lNegPBNat, nat_div_eq, nat_mod_eq, Nat.div_div_eq_div_mul, pow_succ] using hs 13 (by omega)
      | 2 => simpa [l2lDens, l2lNegPBNat, nat_div_eq, nat_mod_eq, Nat.div_div_eq_div_mul, pow_succ] using hs 12 (by omega)
      | 3 => simpa [l2lDens, l2lNegPBNat, nat_div_eq, nat_mod_eq, Nat.div_div_eq_div_mul, pow_succ] using hs 11 (by omega)
      | 4 => simpa [l2lDens, l2lNegPBNat, nat_div_eq, nat_mod_eq, Nat.div_div_eq_div_mul, pow_succ] using hs 10 (by omega)
      | 5 => simpa [l2lDens, l2lNegPBNat, nat_div_eq, nat_mod_eq, Nat.div_div_eq_div_mul, pow_succ] using hs 9 (by omega)
      | 6 => simpa [l2lDens, l2lNegPBNat, nat_div_eq, nat_mod_eq, Nat.div_div_eq_div_mul, pow_succ] using hs 8 (by omega)
      | 7 => simpa [l2lDens, l2lNegPBNat, nat_div_eq, nat_mod_eq, Nat.div_div_eq_div_mul, pow_succ] using hs 7 (by omega)
      | 8 => simpa [l2lDens, l2lNegPBNat, nat_div_eq, nat_mod_eq, Nat.div_div_eq_div_mul, pow_succ] using hs 6 (by omega)
      | 9 => simpa [l2lDens, l2lNegPBNat, nat_div_eq, nat_mod_eq, Nat.div_div_eq_div_mul, pow_succ] using hs 5 (by omega)
      | 10 => simpa [l2lDens, l2lNegPBNat, nat_div_eq, nat_mod_eq, Nat.div_div_eq_div_mul, pow_succ] using hs 4 (by omega)
      | 11 => simpa [l2lDens, l2lNegPBNat, nat_div_eq, nat_mod_eq, Nat.div_div_eq_div_mul, pow_succ] using hs 3 (by omega)
      | 12 => simpa [l2lDens, l2lNegPBNat, nat_div_eq, nat_mod_eq, Nat.div_div_eq_div_mul, pow_succ] using hs 2 (by omega)
      | 13 => simpa [l2lDens, l2lNegPBNat, nat_div_eq, nat_mod_eq, Nat.div_div_eq_div_mul, pow_succ] using hs 1 (by omega)
      | 14 => simpa [l2lDens, l2lNegPBNat, nat_div_eq, nat_mod_eq] using hs 0 (by omega)
      | n + 15 => omega

end Trace86.Fmm

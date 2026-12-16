module

public import Trace86.FmmPoly1IntSound1
import Trace86.FmmPanelDeg4Sound3

@[expose] public section

open MeasureTheory Set Real AuxCore

namespace Trace86.Fmm

lemma ode_consts_ok :
    0 < B_ODE ∧ 15 * ((2 * M_ODE) * (2 * M_ODE)) < B_ODE ∧ MM_ODE = M_ODE * M_ODE ∧
    0 < B_ODE8 ∧ 9 * ((2 * M_ODE8) * (2 * M_ODE8)) < B_ODE8 ∧ MM_ODE8 = M_ODE8 * M_ODE8 ∧
    LOG_BIAS_I = Int.ofNat LOG_BIAS ∧ S_3 = 3 * S ∧
    S_LOG_MAX + 1 = S * 2 ^ 128 ∧ S ≤ 2 ^ 128 := by
  decide +kernel

private lemma nat_add_eq_zero_ode {a b : ℕ} (h : Nat.add a b = 0) : a = 0 ∧ b = 0 := by
  change a + b = 0 at h; omega

private lemma biasODEWith_spec {M : ℕ} {x : ℤ} (h : (biasODEWith M x).1 = 0) :
    (biasODEWith M x).2 ≤ 2 * M ∧ ((biasODEWith M x).2 : ℤ) - (M : ℤ) = x := by
  cases x with
  | ofNat n =>
    simp only [biasODEWith] at h ⊢
    change n - M = 0 at h
    exact ⟨by change M + n ≤ 2 * M; omega, by change ((M + n : ℕ) : ℤ) - (M : ℤ) = (n : ℤ); push_cast; ring⟩
  | negSucc n =>
    simp only [biasODEWith] at h ⊢
    change (n + 1) - M = 0 at h
    have hle : n + 1 ≤ M := by omega
    refine ⟨by change M - (n + 1) ≤ 2 * M; omega, ?_⟩
    change ((M - (n + 1) : ℕ) : ℤ) - (M : ℤ) = Int.negSucc n
    have hsub : ((M - (n + 1) : ℕ) : ℤ) = (M : ℤ) - ((n + 1 : ℕ) : ℤ) := Int.ofNat_sub hle
    rw [hsub]; change _ = -((n + 1 : ℕ) : ℤ); omega

private lemma natConvCoeff_le_mul_len {N MA MB : ℕ} {as bs : List ℕ}
    (ha : as.length = N) (hb : bs.length = N)
    (haM : ∀ i < N, as.getD i 0 ≤ MA) (hbM : ∀ j < N, bs.getD j 0 ≤ MB) (k : ℕ) :
    natConvCoeff as bs k ≤ N * (MA * MB) := by
  unfold natConvCoeff
  rw [ha, hb]
  have h1 : ∀ i ∈ Finset.range N,
      (∑ j ∈ Finset.range N, if i + j = k then as.getD i 0 * bs.getD j 0 else 0) ≤ MA * MB := by
    intro i hi
    have hiN : i < N := Finset.mem_range.mp hi
    by_cases hcond : i ≤ k ∧ k - i < N
    · rw [Finset.sum_eq_single (k - i)]
      · simp only [show i + (k - i) = k by omega, ↓reduceIte]
        exact Nat.mul_le_mul (haM i hiN) (hbM (k - i) hcond.2)
      · intro j _ hne; simp only [show i + j ≠ k by omega, ↓reduceIte]
      · intro hnot; exact absurd (Finset.mem_range.mpr hcond.2) hnot
    · rw [Finset.sum_eq_zero]
      · exact Nat.zero_le _
      · intro j hj; rw [Finset.mem_range] at hj; simp only [show i + j ≠ k by omega, ↓reduceIte]
  exact (Finset.sum_le_sum h1).trans (by simp)

private lemma packBase_mul_extract_len {N B MA MB : ℕ} {as bs : List ℕ}
    (hB : 0 < B) (hBound : N * (MA * MB) < B)
    (ha : as.length = N) (hb : bs.length = N)
    (haM : ∀ i < N, as.getD i 0 ≤ MA) (hbM : ∀ j < N, bs.getD j 0 ≤ MB)
    {k : ℕ} (hk : k < N + N) :
    ((Nat.mul (packBase B as) (packBase B bs)) / B ^ k) % B = natConvCoeff as bs k := by
  change ((packBase B as * packBase B bs) / B ^ k) % B = _
  rw [packBase_mul_eq]
  exact radix_extract hB
    (fun m _ => lt_of_le_of_lt (natConvCoeff_le_mul_len ha hb haM hbM m) hBound)
    (by omega)

private lemma nat_biased_conv_unbias_suffix_len {N m M : ℕ} (_hm : m < N - 1)
    {mA mB : List ℕ} (ha : mA.length = N) (hb : mB.length = N) :
    ((natConvCoeff mA mB (N + m) : ℤ) + (((N - 1 - m) * (M * M) : ℕ) : ℤ)
      - (M : ℤ) * ((∑ i ∈ Finset.Ico (m + 1) N, mA.getD i 0 : ℕ) : ℤ)
      - (M : ℤ) * ((∑ j ∈ Finset.Ico (m + 1) N, mB.getD j 0 : ℕ) : ℤ)) =
    ∑ i ∈ Finset.Ico (m + 1) N, ((mA.getD i 0 : ℤ) - (M : ℤ)) * ((mB.getD (N + m - i) 0 : ℤ) - (M : ℤ)) := by
  have hconv : natConvCoeff mA mB (N + m) =
      ∑ i ∈ Finset.Ico (m + 1) N, mA.getD i 0 * mB.getD (N + m - i) 0 := by
    unfold natConvCoeff
    rw [ha, hb]
    have hinner : ∀ i ∈ Finset.range N,
        (∑ j ∈ Finset.range N, if i + j = N + m then mA.getD i 0 * mB.getD j 0 else 0) =
        if m + 1 ≤ i then mA.getD i 0 * mB.getD (N + m - i) 0 else 0 := by
      intro i hi
      rw [Finset.mem_range] at hi
      by_cases hle : m + 1 ≤ i
      · simp only [hle, ↓reduceIte]
        rw [Finset.sum_eq_single (N + m - i)]
        · simp only [show i + (N + m - i) = N + m by omega, ↓reduceIte]
        · intro j _ hne; simp only [show i + j ≠ N + m by omega, ↓reduceIte]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · simp only [hle, ↓reduceIte]
        rw [Finset.sum_eq_zero]
        intro j hj; rw [Finset.mem_range] at hj; simp only [show i + j ≠ N + m by omega, ↓reduceIte]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
    congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [hconv]
  have hrevB : ∑ i ∈ Finset.Ico (m + 1) N, (mB.getD (N + m - i) 0 : ℤ) =
      ∑ j ∈ Finset.Ico (m + 1) N, (mB.getD j 0 : ℤ) := by
    refine Finset.sum_bij (fun i _ => N + m - i) ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_Ico] at hi ⊢; omega
    · intro i1 h1 i2 h2 heq; rw [Finset.mem_Ico] at h1 h2; omega
    · intro j hj; rw [Finset.mem_Ico] at hj; exact ⟨N + m - j, Finset.mem_Ico.mpr (by omega), by omega⟩
    · intro _ _; rfl
  have hexp : ∑ i ∈ Finset.Ico (m + 1) N, ((mA.getD i 0 : ℤ) - (M : ℤ)) * ((mB.getD (N + m - i) 0 : ℤ) - (M : ℤ)) =
      ∑ i ∈ Finset.Ico (m + 1) N, ((mA.getD i 0 : ℤ) * (mB.getD (N + m - i) 0 : ℤ) - (M : ℤ) * (mA.getD i 0 : ℤ) -
        (M : ℤ) * (mB.getD (N + m - i) 0 : ℤ) + (M : ℤ) * (M : ℤ)) :=
    Finset.sum_congr rfl fun _ _ => by ring
  rw [hexp]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, hrevB, show N - (m + 1) = N - 1 - m by omega]
  push_cast; ring

private lemma odeErrTerm_spec {M MM cnt r1 l sA sB : ℕ} {ap : ℤ} {conv : ℤ}
    (hr1 : 0 < r1) (_hMM : MM = M * M)
    (hconv : conv = (l : ℤ) + ((cnt * MM : ℕ) : ℤ) - (M : ℤ) * ((sA + sB : ℕ) : ℤ)) :
    |(conv : ℝ) / ((S : ℝ) * (S : ℝ)) - (ap : ℝ) / (S : ℝ)| / (r1 : ℝ) ≤
      (odeErrTerm M MM cnt r1 l sA sB ap : ℝ) / (S : ℝ) := by
  unfold odeErrTerm; dsimp only
  set pos := Nat.add l (Nat.mul cnt MM)
  set neg := Nat.mul M (Nat.add sA sB)
  have hprod : Int.sub (Int.ofNat pos) (Int.ofNat neg) = conv := by
    rw [hconv]
    change ((l + cnt * MM : ℕ) : ℤ) - ((M * (sA + sB) : ℕ) : ℤ) = _
    push_cast; ring
  rw [hprod]
  have hdenPos : 0 < Nat.mul S r1 := Nat.mul_pos S_pos hr1
  have hr1R : (0 : ℝ) < (r1 : ℝ) := by exact_mod_cast hr1
  have hSI : (SI : ℝ) = (S : ℝ) := SI_cast
  have hrew : |(conv : ℝ) / ((S : ℝ) * (S : ℝ)) - (ap : ℝ) / (S : ℝ)| / (r1 : ℝ) =
      (((Int.sub conv (Int.mul ap SI)).natAbs : ℕ) : ℝ) / ((Nat.mul S r1 : ℕ) : ℝ) / (S : ℝ) := by
    have habs : (((Int.sub conv (Int.mul ap SI)).natAbs : ℕ) : ℝ) = |(conv : ℝ) - (ap : ℝ) * (S : ℝ)| := by
      rw [int_natAbs_cast_eq]
      change |((conv - ap * SI : ℤ) : ℝ)| = _
      push_cast; rw [hSI]
    rw [habs, div_div]
    have hmul : ((Nat.mul S r1 : ℕ) : ℝ) * (S : ℝ) = (S : ℝ) * (S : ℝ) * (r1 : ℝ) := by
      change ((S * r1 : ℕ) : ℝ) * (S : ℝ) = _; push_cast; ring
    have hEq : (conv : ℝ) / ((S : ℝ) * (S : ℝ)) - (ap : ℝ) / (S : ℝ) =
        ((conv : ℝ) - (ap : ℝ) * (S : ℝ)) / ((S : ℝ) * (S : ℝ)) := by
      field_simp [Sr_pos.ne']
    rw [hmul, hEq, abs_div, abs_of_pos (mul_pos Sr_pos Sr_pos), div_div]
  rw [hrew]
  have hceil : (((Int.sub conv (Int.mul ap SI)).natAbs : ℕ) : ℝ) / ((Nat.mul S r1 : ℕ) : ℝ) ≤
      ((divCeilNat (Int.sub conv (Int.mul ap SI)).natAbs (Nat.mul S r1) : ℕ) : ℝ) :=
    divCeilNat_le hdenPos
  exact div_le_div_of_nonneg_right hceil Sr_pos.le

private lemma odeErrHiTerm_spec {M MM cnt r1 l tA tB : ℕ} {conv : ℤ}
    (hr1 : 0 < r1)
    (hconv : conv = (l : ℤ) + ((cnt * MM : ℕ) : ℤ) - (M : ℤ) * ((tA + tB : ℕ) : ℤ)) :
    |(conv : ℝ) / ((S : ℝ) * (S : ℝ))| / (r1 : ℝ) ≤
      (odeErrHiTerm M MM cnt r1 l tA tB : ℝ) / (S : ℝ) := by
  unfold odeErrHiTerm; dsimp only
  set pos := Nat.add l (Nat.mul cnt MM)
  set neg := Nat.mul M (Nat.add tA tB)
  have hdiffR : ((match Nat.ble neg pos with | true => Nat.sub pos neg | false => Nat.sub neg pos : ℕ) : ℝ) = |(conv : ℝ)| := by
    have hcv : (conv : ℝ) = (pos : ℝ) - (neg : ℝ) := by
      rw [hconv]
      change (((l : ℤ) + ((cnt * MM : ℕ) : ℤ) - (M : ℤ) * ((tA + tB : ℕ) : ℤ) : ℤ) : ℝ) =
        ((l + cnt * MM : ℕ) : ℝ) - ((M * (tA + tB) : ℕ) : ℝ)
      push_cast; ring
    rw [hcv]
    cases hle : Nat.ble neg pos with
    | true =>
      dsimp only
      have h1 : neg ≤ pos := Nat.ble_eq.mp hle
      have h1R : (neg : ℝ) ≤ (pos : ℝ) := by exact_mod_cast h1
      change ((pos - neg : ℕ) : ℝ) = _
      rw [Nat.cast_sub h1, abs_of_nonneg (by linarith)]
    | false =>
      dsimp only
      have h1 : pos ≤ neg := by
        have hnot : ¬neg ≤ pos := fun h => by rw [Nat.ble_eq.mpr h] at hle; cases hle
        omega
      have h1R : (pos : ℝ) ≤ (neg : ℝ) := by exact_mod_cast h1
      change ((neg - pos : ℕ) : ℝ) = _
      rw [Nat.cast_sub h1, abs_sub_comm, abs_of_nonneg (by linarith)]
  have hdenPos : 0 < Nat.mul S r1 := Nat.mul_pos S_pos hr1
  have hrew : |(conv : ℝ) / ((S : ℝ) * (S : ℝ))| / (r1 : ℝ) =
      |(conv : ℝ)| / ((Nat.mul S r1 : ℕ) : ℝ) / (S : ℝ) := by
    rw [abs_div, abs_of_pos (mul_pos Sr_pos Sr_pos), div_div, div_div]
    congr 1; change (S : ℝ) * (S : ℝ) * (r1 : ℝ) = ((S * r1 : ℕ) : ℝ) * (S : ℝ); push_cast; ring
  rw [hrew, ← hdiffR]
  exact div_le_div_of_nonneg_right (divCeilNat_le hdenPos) Sr_pos.le

private lemma mulByIdx_getD (k : ℕ) : ∀ (l : List ℤ) (i : ℕ),
    (mulByIdx k l).length = l.length ∧
    (i < l.length → (mulByIdx k l).getD i 0 = Int.mul (Int.ofNat (k + i)) (l.getD i 0)) := by
  intro l; induction l generalizing k with
  | nil => intro _; exact ⟨rfl, fun h => by simp at h⟩
  | cons x xs ih =>
    intro i
    refine ⟨by simp [mulByIdx, (ih (k + 1) 0).1], fun hi => ?_⟩
    cases i with
    | zero => simp [mulByIdx]
    | succ i =>
      simp only [mulByIdx, List.getD_cons_succ]
      have h := (ih (k + 1) i).2 (Nat.lt_of_succ_lt_succ hi)
      simpa [show k + 1 + i = k + (i + 1) by omega] using h

private lemma list_eq_9_o {α : Type*} {l : List α} (h : l.length = 9) :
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

private lemma list_eq_8_o {α : Type*} {l : List α} (h : l.length = 8) :
    ∃ x0 x1 x2 x3 x4 x5 x6 x7, l = [x0, x1, x2, x3, x4, x5, x6, x7] := by
  cases l with | nil => simp at h | cons x0 l =>
  cases l with | nil => simp at h | cons x1 l =>
  cases l with | nil => simp at h | cons x2 l =>
  cases l with | nil => simp at h | cons x3 l =>
  cases l with | nil => simp at h | cons x4 l =>
  cases l with | nil => simp at h | cons x5 l =>
  cases l with | nil => simp at h | cons x6 l =>
  cases l with | nil => simp at h | cons x7 l =>
  cases l with | cons _ _ => simp at h | nil =>
  exact ⟨x0, x1, x2, x3, x4, x5, x6, x7, rfl⟩

private lemma list_eq_14_o {α : Type*} {l : List α} (h : l.length = 14) :
    ∃ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13,
      l = [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13] := by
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
  cases l with | cons _ _ => simp at h | nil =>
  exact ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, rfl⟩

private lemma sum_Ico_unfold (a b : ℕ) (h : a < b) (f : ℕ → ℕ) :
    ∑ i ∈ Finset.Ico a b, f i = f a + ∑ i ∈ Finset.Ico (a + 1) b, f i :=
  Finset.sum_eq_sum_Ico_succ_bot h f

private lemma pack9ODE_spec {xs : List ℤ} {p : ℕ} {sAs tAs : List ℕ}
    (hlen : xs.length = 9) (heq : pack9ODE xs = (0, p, sAs, tAs)) :
    ∃ mA : List ℕ, mA.length = 9 ∧ p = packBase B_ODE8 mA ∧
      sAs.length = 9 ∧ (∀ k < 9, sAs.getD k 0 = ∑ i ∈ Finset.range (k + 1), mA.getD i 0) ∧
      tAs.length = 8 ∧ (∀ m < 8, tAs.getD m 0 = ∑ i ∈ Finset.Ico (m + 1) 9, mA.getD i 0) ∧
      (∀ i < 9, mA.getD i 0 ≤ 2 * M_ODE8 ∧ (mA.getD i 0 : ℤ) - (M_ODE8 : ℤ) = xs.getD i 0) := by
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, rfl⟩ := list_eq_9_o hlen
  unfold pack9ODE at heq; dsimp only at heq
  generalize hq0 : biasODEWith M_ODE8 x0 = q0 at heq
  generalize hq1 : biasODEWith M_ODE8 x1 = q1 at heq
  generalize hq2 : biasODEWith M_ODE8 x2 = q2 at heq
  generalize hq3 : biasODEWith M_ODE8 x3 = q3 at heq
  generalize hq4 : biasODEWith M_ODE8 x4 = q4 at heq
  generalize hq5 : biasODEWith M_ODE8 x5 = q5 at heq
  generalize hq6 : biasODEWith M_ODE8 x6 = q6 at heq
  generalize hq7 : biasODEWith M_ODE8 x7 = q7 at heq
  generalize hq8 : biasODEWith M_ODE8 x8 = q8 at heq
  injection heq with hbad hrest; injection hrest with hpv hrest; injection hrest with hsAs htAs
  have ⟨hb0, hb⟩ := nat_add_eq_zero_ode hbad; have ⟨hb1, hb⟩ := nat_add_eq_zero_ode hb
  have ⟨hb2, hb⟩ := nat_add_eq_zero_ode hb; have ⟨hb3, hb⟩ := nat_add_eq_zero_ode hb
  have ⟨hb4, hb⟩ := nat_add_eq_zero_ode hb; have ⟨hb5, hb⟩ := nat_add_eq_zero_ode hb
  have ⟨hb6, hb78⟩ := nat_add_eq_zero_ode hb; have ⟨hb7, hb8⟩ := nat_add_eq_zero_ode hb78
  refine ⟨[q0.2, q1.2, q2.2, q3.2, q4.2, q5.2, q6.2, q7.2, q8.2], rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hpv]; simp only [packBase, nat_add_eq, nat_mul_eq]; ring
  · rw [← hsAs]; rfl
  · intro k hk; clear hpv; rw [← hsAs]
    interval_cases k <;> simp only [List.getD_cons_zero, List.getD_cons_succ, Finset.sum_range_succ, Finset.sum_range_zero, nat_add_eq] <;> ring
  · rw [← htAs]; rfl
  · intro m hm; clear hpv; rw [← htAs]
    let mA := [q0.2, q1.2, q2.2, q3.2, q4.2, q5.2, q6.2, q7.2, q8.2]
    have h8 : ∑ i ∈ Finset.Ico 8 9, mA.getD i 0 = q8.2 := by rw [sum_Ico_unfold 8 9 (by decide)]; simp [mA]
    have h7 : ∑ i ∈ Finset.Ico 7 9, mA.getD i 0 = q7.2 + q8.2 := by rw [sum_Ico_unfold 7 9 (by decide), h8]; rfl
    have h6 : ∑ i ∈ Finset.Ico 6 9, mA.getD i 0 = q6.2 + (q7.2 + q8.2) := by rw [sum_Ico_unfold 6 9 (by decide), h7]; rfl
    have h5 : ∑ i ∈ Finset.Ico 5 9, mA.getD i 0 = q5.2 + (q6.2 + (q7.2 + q8.2)) := by rw [sum_Ico_unfold 5 9 (by decide), h6]; rfl
    have h4 : ∑ i ∈ Finset.Ico 4 9, mA.getD i 0 = q4.2 + (q5.2 + (q6.2 + (q7.2 + q8.2))) := by rw [sum_Ico_unfold 4 9 (by decide), h5]; rfl
    have h3 : ∑ i ∈ Finset.Ico 3 9, mA.getD i 0 = q3.2 + (q4.2 + (q5.2 + (q6.2 + (q7.2 + q8.2)))) := by rw [sum_Ico_unfold 3 9 (by decide), h4]; rfl
    have h2 : ∑ i ∈ Finset.Ico 2 9, mA.getD i 0 = q2.2 + (q3.2 + (q4.2 + (q5.2 + (q6.2 + (q7.2 + q8.2))))) := by rw [sum_Ico_unfold 2 9 (by decide), h3]; rfl
    have h1 : ∑ i ∈ Finset.Ico 1 9, mA.getD i 0 = q1.2 + (q2.2 + (q3.2 + (q4.2 + (q5.2 + (q6.2 + (q7.2 + q8.2)))))) := by rw [sum_Ico_unfold 1 9 (by decide), h2]; rfl
    change [_, _, _, _, _, _, _, _].getD m 0 = ∑ i ∈ Finset.Ico (m + 1) 9, mA.getD i 0
    interval_cases m
    · rw [h1]; simp only [List.getD_cons_zero, nat_add_eq]; ring
    · rw [h2]; simp only [List.getD_cons_succ, List.getD_cons_zero, nat_add_eq]; ring
    · rw [h3]; simp only [List.getD_cons_succ, List.getD_cons_zero, nat_add_eq]; ring
    · rw [h4]; simp only [List.getD_cons_succ, List.getD_cons_zero, nat_add_eq]; ring
    · rw [h5]; simp only [List.getD_cons_succ, List.getD_cons_zero, nat_add_eq]; ring
    · rw [h6]; simp only [List.getD_cons_succ, List.getD_cons_zero, nat_add_eq]; ring
    · rw [h7]; simp only [List.getD_cons_succ, List.getD_cons_zero, nat_add_eq]; ring
    · rw [h8]; simp only [List.getD_cons_succ, List.getD_cons_zero]
  · intro i hi
    interval_cases i <;> simp only [List.getD_cons_zero, List.getD_cons_succ]
    · rw [← hq0] at hb0 ⊢; exact biasODEWith_spec hb0
    · rw [← hq1] at hb1 ⊢; exact biasODEWith_spec hb1
    · rw [← hq2] at hb2 ⊢; exact biasODEWith_spec hb2
    · rw [← hq3] at hb3 ⊢; exact biasODEWith_spec hb3
    · rw [← hq4] at hb4 ⊢; exact biasODEWith_spec hb4
    · rw [← hq5] at hb5 ⊢; exact biasODEWith_spec hb5
    · rw [← hq6] at hb6 ⊢; exact biasODEWith_spec hb6
    · rw [← hq7] at hb7 ⊢; exact biasODEWith_spec hb7
    · rw [← hq8] at hb8 ⊢; exact biasODEWith_spec hb8

private lemma pack15ODE_spec {xs : List ℤ} {p : ℕ} {sAs tAs : List ℕ}
    (hlen : xs.length = 15) (heq : pack15ODE xs = (0, p, sAs, tAs)) :
    ∃ mA : List ℕ, mA.length = 15 ∧ p = packBase B_ODE mA ∧
      sAs.length = 15 ∧ (∀ k < 15, sAs.getD k 0 = ∑ i ∈ Finset.range (k + 1), mA.getD i 0) ∧
      tAs.length = 14 ∧ (∀ m < 14, tAs.getD m 0 = ∑ i ∈ Finset.Ico (m + 1) 15, mA.getD i 0) ∧
      (∀ i < 15, mA.getD i 0 ≤ 2 * M_ODE ∧ (mA.getD i 0 : ℤ) - (M_ODE : ℤ) = xs.getD i 0) := by
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, rfl⟩ := list_eq_15 hlen
  unfold pack15ODE at heq; dsimp only at heq
  generalize hq0 : biasODEWith M_ODE x0 = q0 at heq
  generalize hq1 : biasODEWith M_ODE x1 = q1 at heq
  generalize hq2 : biasODEWith M_ODE x2 = q2 at heq
  generalize hq3 : biasODEWith M_ODE x3 = q3 at heq
  generalize hq4 : biasODEWith M_ODE x4 = q4 at heq
  generalize hq5 : biasODEWith M_ODE x5 = q5 at heq
  generalize hq6 : biasODEWith M_ODE x6 = q6 at heq
  generalize hq7 : biasODEWith M_ODE x7 = q7 at heq
  generalize hq8 : biasODEWith M_ODE x8 = q8 at heq
  generalize hq9 : biasODEWith M_ODE x9 = q9 at heq
  generalize hq10 : biasODEWith M_ODE x10 = q10 at heq
  generalize hq11 : biasODEWith M_ODE x11 = q11 at heq
  generalize hq12 : biasODEWith M_ODE x12 = q12 at heq
  generalize hq13 : biasODEWith M_ODE x13 = q13 at heq
  generalize hq14 : biasODEWith M_ODE x14 = q14 at heq
  injection heq with hbad hrest; injection hrest with hpv hrest; injection hrest with hsAs htAs
  have ⟨hb0, hb⟩ := nat_add_eq_zero_ode hbad; have ⟨hb1, hb⟩ := nat_add_eq_zero_ode hb
  have ⟨hb2, hb⟩ := nat_add_eq_zero_ode hb; have ⟨hb3, hb⟩ := nat_add_eq_zero_ode hb
  have ⟨hb4, hb⟩ := nat_add_eq_zero_ode hb; have ⟨hb5, hb⟩ := nat_add_eq_zero_ode hb
  have ⟨hb6, hb⟩ := nat_add_eq_zero_ode hb; have ⟨hb7, hb⟩ := nat_add_eq_zero_ode hb
  have ⟨hb8, hb⟩ := nat_add_eq_zero_ode hb; have ⟨hb9, hb⟩ := nat_add_eq_zero_ode hb
  have ⟨hb10, hb⟩ := nat_add_eq_zero_ode hb; have ⟨hb11, hb⟩ := nat_add_eq_zero_ode hb
  have ⟨hb12, hb1314⟩ := nat_add_eq_zero_ode hb; have ⟨hb13, hb14⟩ := nat_add_eq_zero_ode hb1314
  refine ⟨[q0.2, q1.2, q2.2, q3.2, q4.2, q5.2, q6.2, q7.2, q8.2, q9.2, q10.2, q11.2, q12.2, q13.2, q14.2],
    rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hpv]; simp only [packBase, nat_add_eq, nat_mul_eq]; ring
  · rw [← hsAs]; rfl
  · intro k hk; rw [← hsAs]
    let mA := [q0.2, q1.2, q2.2, q3.2, q4.2, q5.2, q6.2, q7.2, q8.2, q9.2, q10.2, q11.2, q12.2, q13.2, q14.2]
    have r0 : ∑ i ∈ Finset.range 1, mA.getD i 0 = q0.2 := by simp [mA]
    have r1 : ∑ i ∈ Finset.range 2, mA.getD i 0 = q0.2 + q1.2 := by rw [Finset.sum_range_succ, r0]; rfl
    have r2 : ∑ i ∈ Finset.range 3, mA.getD i 0 = q0.2 + q1.2 + q2.2 := by rw [Finset.sum_range_succ, r1]; rfl
    have r3 : ∑ i ∈ Finset.range 4, mA.getD i 0 = q0.2 + q1.2 + q2.2 + q3.2 := by rw [Finset.sum_range_succ, r2]; rfl
    have r4 : ∑ i ∈ Finset.range 5, mA.getD i 0 = q0.2 + q1.2 + q2.2 + q3.2 + q4.2 := by rw [Finset.sum_range_succ, r3]; rfl
    have r5 : ∑ i ∈ Finset.range 6, mA.getD i 0 = q0.2 + q1.2 + q2.2 + q3.2 + q4.2 + q5.2 := by rw [Finset.sum_range_succ, r4]; rfl
    have r6 : ∑ i ∈ Finset.range 7, mA.getD i 0 = q0.2 + q1.2 + q2.2 + q3.2 + q4.2 + q5.2 + q6.2 := by rw [Finset.sum_range_succ, r5]; rfl
    have r7 : ∑ i ∈ Finset.range 8, mA.getD i 0 = q0.2 + q1.2 + q2.2 + q3.2 + q4.2 + q5.2 + q6.2 + q7.2 := by rw [Finset.sum_range_succ, r6]; rfl
    have r8 : ∑ i ∈ Finset.range 9, mA.getD i 0 = q0.2 + q1.2 + q2.2 + q3.2 + q4.2 + q5.2 + q6.2 + q7.2 + q8.2 := by rw [Finset.sum_range_succ, r7]; rfl
    have r9 : ∑ i ∈ Finset.range 10, mA.getD i 0 = q0.2 + q1.2 + q2.2 + q3.2 + q4.2 + q5.2 + q6.2 + q7.2 + q8.2 + q9.2 := by rw [Finset.sum_range_succ, r8]; rfl
    have r10 : ∑ i ∈ Finset.range 11, mA.getD i 0 = q0.2 + q1.2 + q2.2 + q3.2 + q4.2 + q5.2 + q6.2 + q7.2 + q8.2 + q9.2 + q10.2 := by rw [Finset.sum_range_succ, r9]; rfl
    have r11 : ∑ i ∈ Finset.range 12, mA.getD i 0 = q0.2 + q1.2 + q2.2 + q3.2 + q4.2 + q5.2 + q6.2 + q7.2 + q8.2 + q9.2 + q10.2 + q11.2 := by rw [Finset.sum_range_succ, r10]; rfl
    have r12 : ∑ i ∈ Finset.range 13, mA.getD i 0 = q0.2 + q1.2 + q2.2 + q3.2 + q4.2 + q5.2 + q6.2 + q7.2 + q8.2 + q9.2 + q10.2 + q11.2 + q12.2 := by rw [Finset.sum_range_succ, r11]; rfl
    have r13 : ∑ i ∈ Finset.range 14, mA.getD i 0 = q0.2 + q1.2 + q2.2 + q3.2 + q4.2 + q5.2 + q6.2 + q7.2 + q8.2 + q9.2 + q10.2 + q11.2 + q12.2 + q13.2 := by rw [Finset.sum_range_succ, r12]; rfl
    have r14 : ∑ i ∈ Finset.range 15, mA.getD i 0 = q0.2 + q1.2 + q2.2 + q3.2 + q4.2 + q5.2 + q6.2 + q7.2 + q8.2 + q9.2 + q10.2 + q11.2 + q12.2 + q13.2 + q14.2 := by rw [Finset.sum_range_succ, r13]; rfl
    change [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _].getD k 0 = ∑ i ∈ Finset.range (k + 1), mA.getD i 0
    interval_cases k
    · rw [r0]; rfl
    · rw [r1]; rfl
    · rw [r2]; rfl
    · rw [r3]; rfl
    · rw [r4]; rfl
    · rw [r5]; rfl
    · rw [r6]; rfl
    · rw [r7]; rfl
    · rw [r8]; rfl
    · rw [r9]; rfl
    · rw [r10]; rfl
    · rw [r11]; rfl
    · rw [r12]; rfl
    · rw [r13]; rfl
    · rw [r14]; rfl
  · rw [← htAs]; rfl
  · intro m hm; clear hpv; rw [← htAs]
    let mA := [q0.2, q1.2, q2.2, q3.2, q4.2, q5.2, q6.2, q7.2, q8.2, q9.2, q10.2, q11.2, q12.2, q13.2, q14.2]
    have h14 : ∑ i ∈ Finset.Ico 14 15, mA.getD i 0 = q14.2 := by rw [sum_Ico_unfold 14 15 (by decide)]; simp [mA]
    have h13 : ∑ i ∈ Finset.Ico 13 15, mA.getD i 0 = q13.2 + q14.2 := by rw [sum_Ico_unfold 13 15 (by decide), h14]; rfl
    have h12 : ∑ i ∈ Finset.Ico 12 15, mA.getD i 0 = q12.2 + (q13.2 + q14.2) := by rw [sum_Ico_unfold 12 15 (by decide), h13]; rfl
    have h11 : ∑ i ∈ Finset.Ico 11 15, mA.getD i 0 = q11.2 + (q12.2 + (q13.2 + q14.2)) := by rw [sum_Ico_unfold 11 15 (by decide), h12]; rfl
    have h10 : ∑ i ∈ Finset.Ico 10 15, mA.getD i 0 = q10.2 + (q11.2 + (q12.2 + (q13.2 + q14.2))) := by rw [sum_Ico_unfold 10 15 (by decide), h11]; rfl
    have h9 : ∑ i ∈ Finset.Ico 9 15, mA.getD i 0 = q9.2 + (q10.2 + (q11.2 + (q12.2 + (q13.2 + q14.2)))) := by rw [sum_Ico_unfold 9 15 (by decide), h10]; rfl
    have h8 : ∑ i ∈ Finset.Ico 8 15, mA.getD i 0 = q8.2 + (q9.2 + (q10.2 + (q11.2 + (q12.2 + (q13.2 + q14.2))))) := by rw [sum_Ico_unfold 8 15 (by decide), h9]; rfl
    have h7 : ∑ i ∈ Finset.Ico 7 15, mA.getD i 0 = q7.2 + (q8.2 + (q9.2 + (q10.2 + (q11.2 + (q12.2 + (q13.2 + q14.2)))))) := by rw [sum_Ico_unfold 7 15 (by decide), h8]; rfl
    have h6 : ∑ i ∈ Finset.Ico 6 15, mA.getD i 0 = q6.2 + (q7.2 + (q8.2 + (q9.2 + (q10.2 + (q11.2 + (q12.2 + (q13.2 + q14.2))))))) := by rw [sum_Ico_unfold 6 15 (by decide), h7]; rfl
    have h5 : ∑ i ∈ Finset.Ico 5 15, mA.getD i 0 = q5.2 + (q6.2 + (q7.2 + (q8.2 + (q9.2 + (q10.2 + (q11.2 + (q12.2 + (q13.2 + q14.2)))))))) := by rw [sum_Ico_unfold 5 15 (by decide), h6]; rfl
    have h4 : ∑ i ∈ Finset.Ico 4 15, mA.getD i 0 = q4.2 + (q5.2 + (q6.2 + (q7.2 + (q8.2 + (q9.2 + (q10.2 + (q11.2 + (q12.2 + (q13.2 + q14.2))))))))) := by rw [sum_Ico_unfold 4 15 (by decide), h5]; rfl
    have h3 : ∑ i ∈ Finset.Ico 3 15, mA.getD i 0 = q3.2 + (q4.2 + (q5.2 + (q6.2 + (q7.2 + (q8.2 + (q9.2 + (q10.2 + (q11.2 + (q12.2 + (q13.2 + q14.2)))))))))) := by rw [sum_Ico_unfold 3 15 (by decide), h4]; rfl
    have h2 : ∑ i ∈ Finset.Ico 2 15, mA.getD i 0 = q2.2 + (q3.2 + (q4.2 + (q5.2 + (q6.2 + (q7.2 + (q8.2 + (q9.2 + (q10.2 + (q11.2 + (q12.2 + (q13.2 + q14.2))))))))))) := by rw [sum_Ico_unfold 2 15 (by decide), h3]; rfl
    have h1 : ∑ i ∈ Finset.Ico 1 15, mA.getD i 0 = q1.2 + (q2.2 + (q3.2 + (q4.2 + (q5.2 + (q6.2 + (q7.2 + (q8.2 + (q9.2 + (q10.2 + (q11.2 + (q12.2 + (q13.2 + q14.2)))))))))))) := by rw [sum_Ico_unfold 1 15 (by decide), h2]; rfl
    change [_, _, _, _, _, _, _, _, _, _, _, _, _, _].getD m 0 = ∑ i ∈ Finset.Ico (m + 1) 15, mA.getD i 0
    interval_cases m
    · rw [h1]; simp only [List.getD_cons_zero, nat_add_eq]; ring
    · rw [h2]; simp only [List.getD_cons_succ, List.getD_cons_zero, nat_add_eq]; ring
    · rw [h3]; simp only [List.getD_cons_succ, List.getD_cons_zero, nat_add_eq]; ring
    · rw [h4]; simp only [List.getD_cons_succ, List.getD_cons_zero, nat_add_eq]; ring
    · rw [h5]; simp only [List.getD_cons_succ, List.getD_cons_zero, nat_add_eq]; ring
    · rw [h6]; simp only [List.getD_cons_succ, List.getD_cons_zero, nat_add_eq]; ring
    · rw [h7]; simp only [List.getD_cons_succ, List.getD_cons_zero, nat_add_eq]; ring
    · rw [h8]; simp only [List.getD_cons_succ, List.getD_cons_zero, nat_add_eq]; ring
    · rw [h9]; simp only [List.getD_cons_succ, List.getD_cons_zero, nat_add_eq]; ring
    · rw [h10]; simp only [List.getD_cons_succ, List.getD_cons_zero, nat_add_eq]; ring
    · rw [h11]; simp only [List.getD_cons_succ, List.getD_cons_zero, nat_add_eq]; ring
    · rw [h12]; simp only [List.getD_cons_succ, List.getD_cons_zero, nat_add_eq]; ring
    · rw [h13]; simp only [List.getD_cons_succ, List.getD_cons_zero, nat_add_eq]; ring
    · rw [h14]; simp only [List.getD_cons_succ, List.getD_cons_zero]
  · intro i hi
    interval_cases i <;> simp only [List.getD_cons_zero, List.getD_cons_succ]
    · rw [← hq0] at hb0 ⊢; exact biasODEWith_spec hb0
    · rw [← hq1] at hb1 ⊢; exact biasODEWith_spec hb1
    · rw [← hq2] at hb2 ⊢; exact biasODEWith_spec hb2
    · rw [← hq3] at hb3 ⊢; exact biasODEWith_spec hb3
    · rw [← hq4] at hb4 ⊢; exact biasODEWith_spec hb4
    · rw [← hq5] at hb5 ⊢; exact biasODEWith_spec hb5
    · rw [← hq6] at hb6 ⊢; exact biasODEWith_spec hb6
    · rw [← hq7] at hb7 ⊢; exact biasODEWith_spec hb7
    · rw [← hq8] at hb8 ⊢; exact biasODEWith_spec hb8
    · rw [← hq9] at hb9 ⊢; exact biasODEWith_spec hb9
    · rw [← hq10] at hb10 ⊢; exact biasODEWith_spec hb10
    · rw [← hq11] at hb11 ⊢; exact biasODEWith_spec hb11
    · rw [← hq12] at hb12 ⊢; exact biasODEWith_spec hb12
    · rw [← hq13] at hb13 ⊢; exact biasODEWith_spec hb13
    · rw [← hq14] at hb14 ⊢; exact biasODEWith_spec hb14

-- Generic bridge from sumODEErr limb check to ode_ftc_sound hypothesis.
private lemma conv_term_real_eq {D : ℕ} {Ltail aTail : List ℤ}
    (hLLen : Ltail.length = D) (hALen : aTail.length = D)
    {r : ℕ} (_hr : r < 2 * D + 1) :
    let lPrime := mulByIdx 1 Ltail ++ [0]
    let aFull := SI :: aTail
    let aR : ℕ → ℝ := fun k => (aTail.getD (k - 1) 0 : ℝ) / S
    let lR : ℕ → ℝ := fun k => (Ltail.getD (k - 1) 0 : ℝ) / S
    let convZ : ℤ :=
      if r ≤ D then ∑ j ∈ Finset.range (r + 1), lPrime.getD j 0 * aFull.getD (r - j) 0
      else ∑ j ∈ Finset.Ico (r - D) (D + 1), lPrime.getD j 0 * aFull.getD (r - j) 0
    (convZ : ℝ) / ((S : ℝ) * (S : ℝ)) =
      ∑ j ∈ Finset.range (r + 1),
        (if j < D then ((j + 1 : ℕ) : ℝ) * lR (j + 1) else 0) *
        (if r - j = 0 then (1 : ℝ) else if r - j ≤ D then aR (r - j) else 0) := by
  intro lPrime aFull aR lR convZ
  have hterm : ∀ j : ℕ,
      ((if j < D + 1 ∧ r - j < D + 1 then (lPrime.getD j 0 * aFull.getD (r - j) 0 : ℤ) else 0 : ℤ) : ℝ) / ((S : ℝ) * (S : ℝ)) =
      (if j < D then ((j + 1 : ℕ) : ℝ) * lR (j + 1) else 0) *
      (if r - j = 0 then (1 : ℝ) else if r - j ≤ D then aR (r - j) else 0) := by
    intro j
    have hLpLen : (mulByIdx 1 Ltail).length = D := by rw [(mulByIdx_getD 1 Ltail 0).1, hLLen]
    by_cases hjD : j < D
    · have hjD1 : j < D + 1 := by omega
      have hlp : lPrime.getD j 0 = Int.mul (Int.ofNat (1 + j)) (Ltail.getD j 0) := by
        dsimp only [lPrime]
        have : (mulByIdx 1 Ltail ++ [0]).getD j 0 = (mulByIdx 1 Ltail).getD j 0 := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : j < (mulByIdx 1 Ltail).length)]
        rw [this]; exact (mulByIdx_getD 1 Ltail j).2 (by omega)
      by_cases hrm0 : r - j = 0
      · simp only [hjD1, ↓reduceIte, hjD, hrm0, mul_one, hlp]
        dsimp only [aFull, lR]; simp only [List.getD_cons_zero, Nat.add_sub_cancel]
        change ((((1 + j : ℕ) : ℤ) * Ltail.getD j 0 * SI : ℤ) : ℝ) / ((S : ℝ) * (S : ℝ)) = _
        push_cast; rw [SI_cast]; field_simp [Sr_pos.ne']; ring
      · by_cases hrmD : r - j ≤ D
        · have hrmD1 : r - j < D + 1 := by omega
          have haf : aFull.getD (r - j) 0 = aTail.getD (r - j - 1) 0 := by
            cases hrm : r - j with
            | zero => exact absurd hrm hrm0
            | succ m => simp [aFull]
          simp only [hjD1, hrmD1, and_self, ↓reduceIte, hjD, hrm0, hrmD, hlp, haf]
          dsimp only [lR, aR]; simp only [Nat.add_sub_cancel]
          change ((((1 + j : ℕ) : ℤ) * Ltail.getD j 0 * aTail.getD (r - j - 1) 0 : ℤ) : ℝ) / ((S : ℝ) * (S : ℝ)) = _
          push_cast; field_simp [Sr_pos.ne']; ring
        · have hrmNot : ¬r - j < D + 1 := by omega
          simp only [hjD1, hrmNot, and_false, ↓reduceIte, hjD, hrm0, hrmD, mul_zero, Int.cast_zero, zero_div]
    · by_cases hjEq : j = D
      · rw [hjEq]
        have hlp0 : lPrime.getD D 0 = 0 := by
          dsimp only [lPrime]
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : (mulByIdx 1 Ltail).length ≤ D),
            hLpLen, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
        rw [hlp0]; simp
      · have hjNot : ¬j < D + 1 := by omega
        simp [hjNot, hjD]
  simp_rw [← hterm]
  rw [← Finset.sum_div]
  dsimp only [convZ]
  split_ifs with hle
  · push_cast; congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjr := Finset.mem_range.mp hj
    simp [show j < D + 1 by omega, show r - j < D + 1 by omega]
  · push_cast; congr 1
    rw [← Finset.sum_filter]
    have hflt : (Finset.range (r + 1)).filter (fun j => j < D + 1 ∧ r - j < D + 1) =
        Finset.Ico (r - D) (D + 1) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    rw [hflt]

private lemma sumODEErr9_sound {Ltail aTail : List ℤ} {pL pA eInt : ℕ} {sL tL sA tA : List ℕ}
    (hLLen : Ltail.length = 8) (hALen : aTail.length = 8)
    (hpkL : pack9ODE (mulByIdx 1 Ltail ++ [0]) = (0, pL, sL, tL))
    (hpkA : pack9ODE (SI :: aTail) = (0, pA, sA, tA))
    (hsum : sumODEErr9 (Nat.mul pL pA) sL sA tL tA (mulByIdx 1 aTail) = some eInt) :
    let aR : ℕ → ℝ := fun k => (aTail.getD (k - 1) 0 : ℝ) / S
    let lR : ℕ → ℝ := fun k => (Ltail.getD (k - 1) 0 : ℝ) / S
    ∑ r ∈ Finset.range 17,
      |(∑ j ∈ Finset.range (r + 1),
          (if j < 8 then ((j + 1 : ℕ) : ℝ) * lR (j + 1) else 0) *
          (if r - j = 0 then (1 : ℝ) else if r - j ≤ 8 then aR (r - j) else 0)) -
        (if r < 8 then ((r + 1 : ℕ) : ℝ) * aR (r + 1) else 0)| / ((r + 1 : ℕ) : ℝ) ≤ (eInt : ℝ) / (S : ℝ) := by
  intro aR lR
  obtain ⟨_, _, _, hB8pos, hB8bnd, hMM8, _, _, _, _⟩ := ode_consts_ok
  have hLpLen : (mulByIdx 1 Ltail ++ [0]).length = 9 := by simp [(mulByIdx_getD 1 Ltail 0).1, hLLen]
  have hAfLen : (SI :: aTail).length = 9 := by simp [hALen]
  obtain ⟨mL, hmLLen, hpL, hsLLen, hsL, htLLen, htL, hmL⟩ := pack9ODE_spec hLpLen hpkL
  obtain ⟨mA, hmALen, hpA, hsALen, hsA, htALen, htA, hmA⟩ := pack9ODE_spec hAfLen hpkA
  obtain ⟨sL0, sL1, sL2, sL3, sL4, sL5, sL6, sL7, sL8, rfl⟩ := list_eq_9_o hsLLen
  obtain ⟨sA0, sA1, sA2, sA3, sA4, sA5, sA6, sA7, sA8, rfl⟩ := list_eq_9_o hsALen
  obtain ⟨tL1, tL2, tL3, tL4, tL5, tL6, tL7, tL8, rfl⟩ := list_eq_8_o htLLen
  obtain ⟨tA1, tA2, tA3, tA4, tA5, tA6, tA7, tA8, rfl⟩ := list_eq_8_o htALen
  have hapLen : (mulByIdx 1 aTail).length = 8 := by rw [(mulByIdx_getD 1 aTail 0).1, hALen]
  obtain ⟨ap0, ap1, ap2, ap3, ap4, ap5, ap6, ap7, hapEq⟩ := list_eq_8_o hapLen
  rw [hapEq] at hsum
  delta sumODEErr9 at hsum; dsimp (config := { zeta := false }) only at hsum
  set prod := Nat.mul pL pA
  have hlo : ∀ r < 8,
      let limb := (prod / B_ODE8 ^ r) % B_ODE8
      let sLr := [sL0, sL1, sL2, sL3, sL4, sL5, sL6, sL7, sL8].getD r 0
      let sAr := [sA0, sA1, sA2, sA3, sA4, sA5, sA6, sA7, sA8].getD r 0
      let apr := [ap0, ap1, ap2, ap3, ap4, ap5, ap6, ap7].getD r 0
      |(∑ j ∈ Finset.range (r + 1),
          (if j < 8 then ((j + 1 : ℕ) : ℝ) * lR (j + 1) else 0) *
          (if r - j = 0 then (1 : ℝ) else if r - j ≤ 8 then aR (r - j) else 0)) -
        ((r + 1 : ℕ) : ℝ) * aR (r + 1)| / ((r + 1 : ℕ) : ℝ) ≤
      (odeErrTerm M_ODE8 MM_ODE8 (r + 1) (r + 1) limb sLr sAr apr : ℝ) / (S : ℝ) := by
    intro r hr limb sLr sAr apr
    have hcv := conv_term_real_eq hLLen hALen (r := r) (by omega)
    dsimp only at hcv; rw [ite_eq_left_iff.mpr fun h => absurd (by omega : r ≤ 8) h] at hcv
    rw [← hcv]
    have hap_eq : (apr : ℝ) / (S : ℝ) = ((r + 1 : ℕ) : ℝ) * aR (r + 1) := by
      have h1 : apr = (mulByIdx 1 aTail).getD r 0 := by rw [hapEq]
      rw [h1, (mulByIdx_getD 1 aTail r).2 (by omega)]
      dsimp only [aR]; simp only [Nat.add_sub_cancel]
      change ((((1 + r : ℕ) : ℤ) * aTail.getD r 0 : ℤ) : ℝ) / S = _
      push_cast; ring
    rw [← hap_eq]
    have hlimb : limb = natConvCoeff mL mA r := by
      dsimp only [limb, prod]; rw [hpL, hpA]
      exact packBase_mul_extract_len hB8pos hB8bnd hmLLen hmALen (fun i hi => (hmL i hi).1) (fun j hj => (hmA j hj).1) (by omega)
    have hunb : (∑ j ∈ Finset.range (r + 1), (mulByIdx 1 Ltail ++ [0]).getD j 0 * (SI :: aTail).getD (r - j) 0) =
        (limb : ℤ) + (((r + 1) * MM_ODE8 : ℕ) : ℤ) - (M_ODE8 : ℤ) * ((sLr + sAr : ℕ) : ℤ) := by
      dsimp only [sLr, sAr]
      rw [hlimb, hsL r (by omega), hsA r (by omega), hMM8]
      have hu := nat_biased_conv_unbias (mA := mL) (mB := mA) (MA := M_ODE8) (MB := M_ODE8) (by omega : r < 9) hmLLen hmALen
      have hcongr : ∑ j ∈ Finset.range (r + 1), (mulByIdx 1 Ltail ++ [0]).getD j 0 * (SI :: aTail).getD (r - j) 0 =
          ∑ j ∈ Finset.range (r + 1), ((mL.getD j 0 : ℤ) - (M_ODE8 : ℤ)) * ((mA.getD (r - j) 0 : ℤ) - (M_ODE8 : ℤ)) :=
        Finset.sum_congr rfl fun j hj => by
          have hjr := Finset.mem_range.mp hj
          rw [(hmL j (by omega)).2, (hmA (r - j) (by omega)).2]
      rw [hcongr, ← hu]; push_cast; ring
    exact odeErrTerm_spec (Nat.succ_pos r) hMM8 hunb
  have hmid :
      let limb := (prod / B_ODE8 ^ 8) % B_ODE8
      |(∑ j ∈ Finset.range 9,
          (if j < 8 then ((j + 1 : ℕ) : ℝ) * lR (j + 1) else 0) *
          (if 8 - j = 0 then (1 : ℝ) else if 8 - j ≤ 8 then aR (8 - j) else 0))| / ((9 : ℕ) : ℝ) ≤
      (odeErrHiTerm M_ODE8 MM_ODE8 9 9 limb sL8 sA8 : ℝ) / (S : ℝ) := by
    intro limb
    have hcv := conv_term_real_eq hLLen hALen (r := 8) (by omega)
    dsimp only at hcv; rw [ite_eq_left_iff.mpr fun h => absurd (le_refl 8) h] at hcv; rw [← hcv]
    have hlimb : limb = natConvCoeff mL mA 8 := by
      dsimp only [limb, prod]; rw [hpL, hpA]
      exact packBase_mul_extract_len hB8pos hB8bnd hmLLen hmALen (fun i hi => (hmL i hi).1) (fun j hj => (hmA j hj).1) (by omega)
    have hunb : (∑ j ∈ Finset.range 9, (mulByIdx 1 Ltail ++ [0]).getD j 0 * (SI :: aTail).getD (8 - j) 0) =
        (limb : ℤ) + ((9 * MM_ODE8 : ℕ) : ℤ) - (M_ODE8 : ℤ) * ((sL8 + sA8 : ℕ) : ℤ) := by
      have hsL8 : sL8 = ∑ i ∈ Finset.range 9, mL.getD i 0 := by simpa using hsL 8 (by omega)
      have hsA8 : sA8 = ∑ i ∈ Finset.range 9, mA.getD i 0 := by simpa using hsA 8 (by omega)
      rw [hlimb, hsL8, hsA8, hMM8]
      have hu := nat_biased_conv_unbias (mA := mL) (mB := mA) (MA := M_ODE8) (MB := M_ODE8) (by omega : 8 < 9) hmLLen hmALen
      have hcongr : ∑ j ∈ Finset.range 9, (mulByIdx 1 Ltail ++ [0]).getD j 0 * (SI :: aTail).getD (8 - j) 0 =
          ∑ j ∈ Finset.range 9, ((mL.getD j 0 : ℤ) - (M_ODE8 : ℤ)) * ((mA.getD (8 - j) 0 : ℤ) - (M_ODE8 : ℤ)) :=
        Finset.sum_congr rfl fun j hj => by
          have hjr := Finset.mem_range.mp hj
          rw [(hmL j (by omega)).2, (hmA (8 - j) (by omega)).2]
      rw [hcongr, ← hu]; push_cast; ring
    exact odeErrHiTerm_spec (by omega) hunb
  have hhi : ∀ m < 8,
      let r := 9 + m
      let limb := (prod / B_ODE8 ^ r) % B_ODE8
      let tLm := [tL1, tL2, tL3, tL4, tL5, tL6, tL7, tL8].getD m 0
      let tAm := [tA1, tA2, tA3, tA4, tA5, tA6, tA7, tA8].getD m 0
      |(∑ j ∈ Finset.range (r + 1),
          (if j < 8 then ((j + 1 : ℕ) : ℝ) * lR (j + 1) else 0) *
          (if r - j = 0 then (1 : ℝ) else if r - j ≤ 8 then aR (r - j) else 0))| / ((r + 1 : ℕ) : ℝ) ≤
      (odeErrHiTerm M_ODE8 MM_ODE8 (8 - m) (r + 1) limb tLm tAm : ℝ) / (S : ℝ) := by
    intro m hm r limb tLm tAm
    have hcv := conv_term_real_eq hLLen hALen (r := r) (by omega)
    dsimp only at hcv; rw [ite_eq_right_iff.mpr fun h => absurd h (by omega : ¬r ≤ 8)] at hcv; rw [← hcv]
    have hlimb : limb = natConvCoeff mL mA (9 + m) := by
      dsimp only [limb, prod, r]; rw [hpL, hpA]
      exact packBase_mul_extract_len hB8pos hB8bnd hmLLen hmALen (fun i hi => (hmL i hi).1) (fun j hj => (hmA j hj).1) (by omega)
    have hunb : (∑ j ∈ Finset.Ico (r - 8) 9, (mulByIdx 1 Ltail ++ [0]).getD j 0 * (SI :: aTail).getD (r - j) 0) =
        (limb : ℤ) + (((8 - m) * MM_ODE8 : ℕ) : ℤ) - (M_ODE8 : ℤ) * ((tLm + tAm : ℕ) : ℤ) := by
      dsimp only [tLm, tAm]
      rw [show r - 8 = m + 1 by omega, hlimb, htL m hm, htA m hm, hMM8]
      have hu := nat_biased_conv_unbias_suffix_len (N := 9) (M := M_ODE8) (by omega : m < 9 - 1) hmLLen hmALen
      have hcongr : ∑ j ∈ Finset.Ico (m + 1) 9, (mulByIdx 1 Ltail ++ [0]).getD j 0 * (SI :: aTail).getD (9 + m - j) 0 =
          ∑ j ∈ Finset.Ico (m + 1) 9, ((mL.getD j 0 : ℤ) - (M_ODE8 : ℤ)) * ((mA.getD (9 + m - j) 0 : ℤ) - (M_ODE8 : ℤ)) :=
        Finset.sum_congr rfl fun j hj => by
          have hj' := Finset.mem_Ico.mp hj
          rw [(hmL j (by omega)).2, (hmA (9 + m - j) (by omega)).2]
      rw [hcongr, ← hu]; push_cast; ring
    exact odeErrHiTerm_spec (by omega) hunb
  have heEq := Option.some.inj hsum
  rw [← heEq]
  have h17 : Finset.range 17 = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16} := by decide
  rw [h17]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceEqDiff, or_self, not_false_eq_true]
  have h0 := hlo 0 (by omega); have h1 := hlo 1 (by omega); have h2 := hlo 2 (by omega)
  have h3 := hlo 3 (by omega); have h4 := hlo 4 (by omega); have h5 := hlo 5 (by omega)
  have h6 := hlo 6 (by omega); have h7 := hlo 7 (by omega)
  have h9 := hhi 0 (by omega); have h10 := hhi 1 (by omega); have h11 := hhi 2 (by omega)
  have h12 := hhi 3 (by omega); have h13 := hhi 4 (by omega); have h14 := hhi 5 (by omega)
  have h15 := hhi 6 (by omega); have h16 := hhi 7 (by omega)
  have hmod_eq : ∀ x d : ℕ, Nat.mod x d = x % d := fun _ _ => rfl
  have hdiv_eq : ∀ x d : ℕ, Nat.div x d = x / d := fun _ _ => rfl
  have hd1 : ∀ x d : ℕ, (x / d) / d = x / d ^ 2 := fun x d => by rw [Nat.div_div_eq_div_mul, sq]
  have hdk : ∀ x d k : ℕ, (x / d ^ k) / d = x / d ^ (k + 1) := fun x d k => by rw [Nat.div_div_eq_div_mul, ← pow_succ]
  simp only [List.getD_cons_zero, List.getD_cons_succ, pow_zero, Nat.div_one, pow_one,
    Nat.reduceAdd, Nat.reduceSub] at h0 h1 h2 h3 h4 h5 h6 h7 hmid h9 h10 h11 h12 h13 h14 h15 h16
  simp only [Nat.lt_irrefl, show ¬(9 < 8) by omega, show ¬(10 < 8) by omega, show ¬(11 < 8) by omega,
    show ¬(12 < 8) by omega, show ¬(13 < 8) by omega, show ¬(14 < 8) by omega, show ¬(15 < 8) by omega,
    show ¬(16 < 8) by omega, show (0 < 8) by omega, show (1 < 8) by omega, show (2 < 8) by omega,
    show (3 < 8) by omega, show (4 < 8) by omega, show (5 < 8) by omega, show (6 < 8) by omega,
    show (7 < 8) by omega, ↓reduceIte, sub_zero]
  simp only [hmod_eq, hdiv_eq, nat_add_eq, hd1, hdk, Nat.reduceAdd]
  push_cast at h0 h1 h2 h3 h4 h5 h6 h7 hmid h9 h10 h11 h12 h13 h14 h15 h16 ⊢
  simp only [add_div]
  linarith

private lemma sumODEErr15_sound {Ltail aTail : List ℤ} {pL pA eInt : ℕ} {sL tL sA tA : List ℕ}
    (hLLen : Ltail.length = 14) (hALen : aTail.length = 14)
    (hpkL : pack15ODE (mulByIdx 1 Ltail ++ [0]) = (0, pL, sL, tL))
    (hpkA : pack15ODE (SI :: aTail) = (0, pA, sA, tA))
    (hsum : sumODEErr15 (Nat.mul pL pA) sL sA tL tA (mulByIdx 1 aTail) = some eInt) :
    let aR : ℕ → ℝ := fun k => (aTail.getD (k - 1) 0 : ℝ) / S
    let lR : ℕ → ℝ := fun k => (Ltail.getD (k - 1) 0 : ℝ) / S
    ∑ r ∈ Finset.range 29,
      |(∑ j ∈ Finset.range (r + 1),
          (if j < 14 then ((j + 1 : ℕ) : ℝ) * lR (j + 1) else 0) *
          (if r - j = 0 then (1 : ℝ) else if r - j ≤ 14 then aR (r - j) else 0)) -
        (if r < 14 then ((r + 1 : ℕ) : ℝ) * aR (r + 1) else 0)| / ((r + 1 : ℕ) : ℝ) ≤ (eInt : ℝ) / (S : ℝ) := by
  intro aR lR
  obtain ⟨hBpos, hBbnd, hMM, _, _, _, _, _, _, _⟩ := ode_consts_ok
  have hLpLen : (mulByIdx 1 Ltail ++ [0]).length = 15 := by simp [(mulByIdx_getD 1 Ltail 0).1, hLLen]
  have hAfLen : (SI :: aTail).length = 15 := by simp [hALen]
  obtain ⟨mL, hmLLen, hpL, hsLLen, hsL, htLLen, htL, hmL⟩ := pack15ODE_spec hLpLen hpkL
  obtain ⟨mA, hmALen, hpA, hsALen, hsA, htALen, htA, hmA⟩ := pack15ODE_spec hAfLen hpkA
  obtain ⟨sL0, sL1, sL2, sL3, sL4, sL5, sL6, sL7, sL8, sL9, sL10, sL11, sL12, sL13, sL14, rfl⟩ := list_eq_15 hsLLen
  obtain ⟨sA0, sA1, sA2, sA3, sA4, sA5, sA6, sA7, sA8, sA9, sA10, sA11, sA12, sA13, sA14, rfl⟩ := list_eq_15 hsALen
  obtain ⟨tL1, tL2, tL3, tL4, tL5, tL6, tL7, tL8, tL9, tL10, tL11, tL12, tL13, tL14, rfl⟩ := list_eq_14_o htLLen
  obtain ⟨tA1, tA2, tA3, tA4, tA5, tA6, tA7, tA8, tA9, tA10, tA11, tA12, tA13, tA14, rfl⟩ := list_eq_14_o htALen
  have hapLen : (mulByIdx 1 aTail).length = 14 := by rw [(mulByIdx_getD 1 aTail 0).1, hALen]
  obtain ⟨ap0, ap1, ap2, ap3, ap4, ap5, ap6, ap7, ap8, ap9, ap10, ap11, ap12, ap13, hapEq⟩ := list_eq_14_o hapLen
  rw [hapEq] at hsum
  delta sumODEErr15 at hsum; dsimp (config := { zeta := false }) only at hsum
  set prod := Nat.mul pL pA
  have hlo : ∀ r < 14,
      let limb := (prod / B_ODE ^ r) % B_ODE
      let sLr := [sL0, sL1, sL2, sL3, sL4, sL5, sL6, sL7, sL8, sL9, sL10, sL11, sL12, sL13, sL14].getD r 0
      let sAr := [sA0, sA1, sA2, sA3, sA4, sA5, sA6, sA7, sA8, sA9, sA10, sA11, sA12, sA13, sA14].getD r 0
      let apr := [ap0, ap1, ap2, ap3, ap4, ap5, ap6, ap7, ap8, ap9, ap10, ap11, ap12, ap13].getD r 0
      |(∑ j ∈ Finset.range (r + 1),
          (if j < 14 then ((j + 1 : ℕ) : ℝ) * lR (j + 1) else 0) *
          (if r - j = 0 then (1 : ℝ) else if r - j ≤ 14 then aR (r - j) else 0)) -
        ((r + 1 : ℕ) : ℝ) * aR (r + 1)| / ((r + 1 : ℕ) : ℝ) ≤
      (odeErrTerm M_ODE MM_ODE (r + 1) (r + 1) limb sLr sAr apr : ℝ) / (S : ℝ) := by
    intro r hr limb sLr sAr apr
    have hcv := conv_term_real_eq hLLen hALen (r := r) (by omega)
    dsimp only at hcv; rw [ite_eq_left_iff.mpr fun h => absurd (by omega : r ≤ 14) h] at hcv; rw [← hcv]
    have hap_eq : (apr : ℝ) / (S : ℝ) = ((r + 1 : ℕ) : ℝ) * aR (r + 1) := by
      have h1 : apr = (mulByIdx 1 aTail).getD r 0 := by rw [hapEq]
      rw [h1, (mulByIdx_getD 1 aTail r).2 (by omega)]
      dsimp only [aR]; simp only [Nat.add_sub_cancel]
      change ((((1 + r : ℕ) : ℤ) * aTail.getD r 0 : ℤ) : ℝ) / S = _
      push_cast; ring
    rw [← hap_eq]
    have hlimb : limb = natConvCoeff mL mA r := by
      dsimp only [limb, prod]; rw [hpL, hpA]
      exact packBase_mul_extract_len hBpos hBbnd hmLLen hmALen (fun i hi => (hmL i hi).1) (fun j hj => (hmA j hj).1) (by omega)
    have hunb : (∑ j ∈ Finset.range (r + 1), (mulByIdx 1 Ltail ++ [0]).getD j 0 * (SI :: aTail).getD (r - j) 0) =
        (limb : ℤ) + (((r + 1) * MM_ODE : ℕ) : ℤ) - (M_ODE : ℤ) * ((sLr + sAr : ℕ) : ℤ) := by
      dsimp only [sLr, sAr]
      rw [hlimb, hsL r (by omega), hsA r (by omega), hMM]
      have hu := nat_biased_conv_unbias (mA := mL) (mB := mA) (MA := M_ODE) (MB := M_ODE) (by omega : r < 15) hmLLen hmALen
      have hcongr : ∑ j ∈ Finset.range (r + 1), (mulByIdx 1 Ltail ++ [0]).getD j 0 * (SI :: aTail).getD (r - j) 0 =
          ∑ j ∈ Finset.range (r + 1), ((mL.getD j 0 : ℤ) - (M_ODE : ℤ)) * ((mA.getD (r - j) 0 : ℤ) - (M_ODE : ℤ)) :=
        Finset.sum_congr rfl fun j hj => by
          have hjr := Finset.mem_range.mp hj
          rw [(hmL j (by omega)).2, (hmA (r - j) (by omega)).2]
      rw [hcongr, ← hu]; push_cast; ring
    exact odeErrTerm_spec (Nat.succ_pos r) hMM hunb
  have hmid :
      let limb := (prod / B_ODE ^ 14) % B_ODE
      |(∑ j ∈ Finset.range 15,
          (if j < 14 then ((j + 1 : ℕ) : ℝ) * lR (j + 1) else 0) *
          (if 14 - j = 0 then (1 : ℝ) else if 14 - j ≤ 14 then aR (14 - j) else 0))| / ((15 : ℕ) : ℝ) ≤
      (odeErrHiTerm M_ODE MM_ODE 15 15 limb sL14 sA14 : ℝ) / (S : ℝ) := by
    intro limb
    have hcv := conv_term_real_eq hLLen hALen (r := 14) (by omega)
    dsimp only at hcv; rw [ite_eq_left_iff.mpr fun h => absurd (le_refl 14) h] at hcv; rw [← hcv]
    have hlimb : limb = natConvCoeff mL mA 14 := by
      dsimp only [limb, prod]; rw [hpL, hpA]
      exact packBase_mul_extract_len hBpos hBbnd hmLLen hmALen (fun i hi => (hmL i hi).1) (fun j hj => (hmA j hj).1) (by omega)
    have hunb : (∑ j ∈ Finset.range 15, (mulByIdx 1 Ltail ++ [0]).getD j 0 * (SI :: aTail).getD (14 - j) 0) =
        (limb : ℤ) + ((15 * MM_ODE : ℕ) : ℤ) - (M_ODE : ℤ) * ((sL14 + sA14 : ℕ) : ℤ) := by
      have hsL14 : sL14 = ∑ i ∈ Finset.range 15, mL.getD i 0 := by simpa using hsL 14 (by omega)
      have hsA14 : sA14 = ∑ i ∈ Finset.range 15, mA.getD i 0 := by simpa using hsA 14 (by omega)
      rw [hlimb, hsL14, hsA14, hMM]
      have hu := nat_biased_conv_unbias (mA := mL) (mB := mA) (MA := M_ODE) (MB := M_ODE) (by omega : 14 < 15) hmLLen hmALen
      have hcongr : ∑ j ∈ Finset.range 15, (mulByIdx 1 Ltail ++ [0]).getD j 0 * (SI :: aTail).getD (14 - j) 0 =
          ∑ j ∈ Finset.range 15, ((mL.getD j 0 : ℤ) - (M_ODE : ℤ)) * ((mA.getD (14 - j) 0 : ℤ) - (M_ODE : ℤ)) :=
        Finset.sum_congr rfl fun j hj => by
          have hjr := Finset.mem_range.mp hj
          rw [(hmL j (by omega)).2, (hmA (14 - j) (by omega)).2]
      rw [hcongr, ← hu]; push_cast; ring
    exact odeErrHiTerm_spec (by omega) hunb
  have hhi : ∀ m < 14,
      let r := 15 + m
      let limb := (prod / B_ODE ^ r) % B_ODE
      let tLm := [tL1, tL2, tL3, tL4, tL5, tL6, tL7, tL8, tL9, tL10, tL11, tL12, tL13, tL14].getD m 0
      let tAm := [tA1, tA2, tA3, tA4, tA5, tA6, tA7, tA8, tA9, tA10, tA11, tA12, tA13, tA14].getD m 0
      |(∑ j ∈ Finset.range (r + 1),
          (if j < 14 then ((j + 1 : ℕ) : ℝ) * lR (j + 1) else 0) *
          (if r - j = 0 then (1 : ℝ) else if r - j ≤ 14 then aR (r - j) else 0))| / ((r + 1 : ℕ) : ℝ) ≤
      (odeErrHiTerm M_ODE MM_ODE (14 - m) (r + 1) limb tLm tAm : ℝ) / (S : ℝ) := by
    intro m hm r limb tLm tAm
    have hcv := conv_term_real_eq hLLen hALen (r := r) (by omega)
    dsimp only at hcv; rw [ite_eq_right_iff.mpr fun h => absurd h (by omega : ¬r ≤ 14)] at hcv; rw [← hcv]
    have hlimb : limb = natConvCoeff mL mA (15 + m) := by
      dsimp only [limb, prod, r]; rw [hpL, hpA]
      exact packBase_mul_extract_len hBpos hBbnd hmLLen hmALen (fun i hi => (hmL i hi).1) (fun j hj => (hmA j hj).1) (by omega)
    have hunb : (∑ j ∈ Finset.Ico (r - 14) 15, (mulByIdx 1 Ltail ++ [0]).getD j 0 * (SI :: aTail).getD (r - j) 0) =
        (limb : ℤ) + (((14 - m) * MM_ODE : ℕ) : ℤ) - (M_ODE : ℤ) * ((tLm + tAm : ℕ) : ℤ) := by
      dsimp only [tLm, tAm]
      rw [show r - 14 = m + 1 by omega, hlimb, htL m hm, htA m hm, hMM]
      have hu := nat_biased_conv_unbias_suffix_len (N := 15) (M := M_ODE) (by omega : m < 15 - 1) hmLLen hmALen
      have hcongr : ∑ j ∈ Finset.Ico (m + 1) 15, (mulByIdx 1 Ltail ++ [0]).getD j 0 * (SI :: aTail).getD (15 + m - j) 0 =
          ∑ j ∈ Finset.Ico (m + 1) 15, ((mL.getD j 0 : ℤ) - (M_ODE : ℤ)) * ((mA.getD (15 + m - j) 0 : ℤ) - (M_ODE : ℤ)) :=
        Finset.sum_congr rfl fun j hj => by
          have hj' := Finset.mem_Ico.mp hj
          rw [(hmL j (by omega)).2, (hmA (15 + m - j) (by omega)).2]
      rw [hcongr, ← hu]; push_cast; ring
    exact odeErrHiTerm_spec (by omega) hunb
  have heEq := Option.some.inj hsum
  rw [← heEq]
  have h29 : Finset.range 29 = {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28} := by decide
  rw [h29]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceEqDiff, or_self, not_false_eq_true]
  have h0 := hlo 0 (by omega); have h1 := hlo 1 (by omega); have h2 := hlo 2 (by omega)
  have h3 := hlo 3 (by omega); have h4 := hlo 4 (by omega); have h5 := hlo 5 (by omega)
  have h6 := hlo 6 (by omega); have h7 := hlo 7 (by omega); have h8 := hlo 8 (by omega)
  have h9 := hlo 9 (by omega); have h10 := hlo 10 (by omega); have h11 := hlo 11 (by omega)
  have h12 := hlo 12 (by omega); have h13 := hlo 13 (by omega)
  have h15 := hhi 0 (by omega); have h16 := hhi 1 (by omega); have h17 := hhi 2 (by omega)
  have h18 := hhi 3 (by omega); have h19 := hhi 4 (by omega); have h20 := hhi 5 (by omega)
  have h21 := hhi 6 (by omega); have h22 := hhi 7 (by omega); have h23 := hhi 8 (by omega)
  have h24 := hhi 9 (by omega); have h25 := hhi 10 (by omega); have h26 := hhi 11 (by omega)
  have h27 := hhi 12 (by omega); have h28 := hhi 13 (by omega)
  have hmod_eq : ∀ x d : ℕ, Nat.mod x d = x % d := fun _ _ => rfl
  have hdiv_eq : ∀ x d : ℕ, Nat.div x d = x / d := fun _ _ => rfl
  have hd1 : ∀ x d : ℕ, (x / d) / d = x / d ^ 2 := fun x d => by rw [Nat.div_div_eq_div_mul, sq]
  have hdk : ∀ x d k : ℕ, (x / d ^ k) / d = x / d ^ (k + 1) := fun x d k => by rw [Nat.div_div_eq_div_mul, ← pow_succ]
  simp only [List.getD_cons_zero, List.getD_cons_succ, pow_zero, Nat.div_one, pow_one,
    Nat.reduceAdd, Nat.reduceSub] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 hmid h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28
  simp only [Nat.lt_irrefl, show ¬(15 < 14) by omega, show ¬(16 < 14) by omega, show ¬(17 < 14) by omega,
    show ¬(18 < 14) by omega, show ¬(19 < 14) by omega, show ¬(20 < 14) by omega, show ¬(21 < 14) by omega,
    show ¬(22 < 14) by omega, show ¬(23 < 14) by omega, show ¬(24 < 14) by omega, show ¬(25 < 14) by omega,
    show ¬(26 < 14) by omega, show ¬(27 < 14) by omega, show ¬(28 < 14) by omega,
    show (0 < 14) by omega, show (1 < 14) by omega, show (2 < 14) by omega, show (3 < 14) by omega,
    show (4 < 14) by omega, show (5 < 14) by omega, show (6 < 14) by omega, show (7 < 14) by omega,
    show (8 < 14) by omega, show (9 < 14) by omega, show (10 < 14) by omega, show (11 < 14) by omega,
    show (12 < 14) by omega, show (13 < 14) by omega, ↓reduceIte, sub_zero]
  simp only [hmod_eq, hdiv_eq, nat_add_eq, hd1, hdk, Nat.reduceAdd]
  push_cast at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 hmid h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 ⊢
  simp only [add_div]
  linarith

private lemma sumAbsNatList_eq (l : List ℤ) :
    (sumAbsNatList l : ℝ) = ∑ i ∈ Finset.range l.length, |(l.getD i 0 : ℝ)| := by
  induction l with
  | nil => simp [sumAbsNatList]
  | cons x xs ih =>
    simp only [sumAbsNatList, nat_add_eq, List.length_cons, Finset.sum_range_succ', List.getD_cons_zero,
      List.getD_cons_succ, Nat.cast_add, ih]
    have h1 : (x.natAbs : ℝ) = |(x : ℝ)| := int_natAbs_cast_eq x
    rw [h1]; ring

private lemma scaleNegPoly_spec (negWLo : ℤ) : ∀ (l : List ℤ),
    (scaleNegPoly negWLo l).length = l.length ∧
    ∀ i < l.length, (scaleNegPoly negWLo l).getD i ivZero =
      (intDivPos (Int.mul negWLo (l.getD i 0)) S, intDivPos (Int.mul negWLo (l.getD i 0)) S) := by
  intro l; induction l with
  | nil => exact ⟨rfl, fun _ h => by simp at h⟩
  | cons x xs ih =>
    refine ⟨by simp [scaleNegPoly, ih.1], fun i hi => ?_⟩
    cases i with
    | zero => simp [scaleNegPoly]
    | succ i => simp only [scaleNegPoly, List.getD_cons_succ]; exact ih.2 i (Nat.lt_of_succ_lt_succ hi)

private lemma finishPolyODELogThr_some {thr wLo wHi b0Abs b0Lo e0 finalErr len : ℕ} {Ltail : List ℤ} {deltaL : LocalPoly}
    (hres : finishPolyODELogThr thr wLo wHi b0Abs b0Lo e0 finalErr len Ltail = some deltaL) :
    ∃ lg : ℕ × ℕ, logDivBiased b0Abs S = lg ∧
      deltaL = finishPolyODEBuild wLo wHi b0Lo e0 finalErr len Ltail lg := by
  unfold finishPolyODELogThr at hres
  cases heps : Nat.ble (mulCeilSP wHi finalErr) thr with
  | false => rw [heps] at hres; cases hres
  | true => rw [heps] at hres; exact ⟨logDivBiased b0Abs S, rfl, (Option.some.inj hres).symm⟩

private lemma finishPolyODEThr_some {thr wLo wHi b0Abs b0Lo e0 rhoA eQ eInt len : ℕ} {Ltail : List ℤ} {deltaL : LocalPoly}
    (hres : finishPolyODEThr thr wLo wHi b0Abs b0Lo e0 rhoA eQ eInt len Ltail = some deltaL) :
    Nat.ble (Nat.add (Nat.add rhoA eQ) 1) S = true ∧
    ∃ lg : ℕ × ℕ, logDivBiased b0Abs S = lg ∧
      deltaL = finishPolyODEBuild wLo wHi b0Lo e0
        (Nat.add (divCeilNat (Nat.mul eInt S) (Nat.sub S rhoA))
          (divCeilNat (Nat.mul eQ S) (Nat.sub S (Nat.add rhoA eQ)))) len Ltail lg := by
  delta finishPolyODEThr at hres
  cases hrt : Nat.ble (Nat.add (Nat.add rhoA eQ) 1) S with
  | false =>
    change (match Nat.ble (Nat.add (Nat.add rhoA eQ) 1) S with | false => none | true => _) = some deltaL at hres
    rw [hrt] at hres; cases hres
  | true =>
    change (match Nat.ble (Nat.add (Nat.add rhoA eQ) 1) S with | false => none | true => _) = some deltaL at hres
    rw [hrt] at hres
    exact ⟨rfl, finishPolyODELogThr_some hres⟩

private lemma finishPolyODEThr_sound {D thr wLo wHi b0Abs b0Lo e0 rhoA eQ eInt : ℕ}
    {Ltail : List ℤ} {deltaL : LocalPoly} {w f0 : ℝ} {fPoly : ℝ → ℝ} {aR : ℕ → ℝ} {m h : ℝ}
    (hLLen : Ltail.length = D)
    (hwLo : (wLo : ℝ) / S ≤ w) (hwHi : w ≤ (wHi : ℝ) / S) (hwLe : wLo ≤ wHi)
    (hb0Lo : 0 < b0Lo) (hb0Abs : 0 < b0Abs) (hb0LoLe : b0Lo ≤ b0Abs) (hb0Max : b0Abs + e0 ≤ S_LOG_MAX)
    (hf0Lo : (b0Lo : ℝ) ≤ (S : ℝ) * |f0|) (hf0Err : |(S : ℝ) * |f0| - (b0Abs : ℝ)| ≤ (e0 : ℝ))
    (hAsum : ∑ k ∈ Finset.Icc 1 D, |aR k| ≤ (rhoA : ℝ) / S)
    (hPolyEq : ∀ u : ℝ, |u| ≤ 1 →
      |fPoly (m + h * u) / f0 - (1 + ∑ k ∈ Finset.Icc 1 D, aR k * u ^ k)| ≤ (eQ : ℝ) / S)
    (hODE : ∀ u : ℝ, |u| ≤ 1 → (rhoA : ℝ) / S < 1 →
      |(∑ k ∈ Finset.Icc 1 D, ((Ltail.getD (k - 1) 0 : ℝ) / S) * u ^ k) -
        Real.log (1 + ∑ k ∈ Finset.Icc 1 D, aR k * u ^ k)| ≤ ((eInt : ℝ) / S) / (1 - (rhoA : ℝ) / S))
    (hres : finishPolyODEThr thr wLo wHi b0Abs b0Lo e0 rhoA eQ eInt (D + 1) Ltail = some deltaL) :
    deltaL.length = D + 1 ∧
    LocalPolyEnclVar (fun x => -(w * Real.log |fPoly x|)) m h deltaL := by
  obtain ⟨_, _, _, _, _, _, hLBI, _, hSLog, hS128⟩ := ode_consts_ok
  obtain ⟨hrt, lg, hlgEq, hresEq⟩ := finishPolyODEThr_some hres
  have hrhoTotLt : rhoA + eQ < S := by have h := Nat.ble_eq.mp hrt; change (rhoA + eQ) + 1 ≤ S at h; omega
  have hrhoALt : rhoA < S := by omega
  have hd1mPos : 0 < Nat.sub S (Nat.add rhoA eQ) := by change 0 < S - (rhoA + eQ); omega
  have hd1mAPos : 0 < Nat.sub S rhoA := by change 0 < S - rhoA; omega
  let d1mA := Nat.sub S rhoA
  let eODE := divCeilNat (Nat.mul eInt S) d1mA
  let d1m := Nat.sub S (Nat.add rhoA eQ)
  let eMVT := divCeilNat (Nat.mul eQ S) d1m
  let finalErr := Nat.add eODE eMVT
  let eLog0 := Nat.add (divCeilNat (Nat.mul e0 S) b0Lo) (Nat.sub lg.2 lg.1)
  let errLog := Nat.add finalErr eLog0
  let lg0 := Int.sub (Int.ofNat lg.1) LOG_BIAS_I
  let dW := Nat.sub wHi wLo
  let sumS := Nat.add lg0.natAbs (sumAbsNatList Ltail)
  let errW := Nat.add (D + 1) (Nat.add (mulCeilSP dW sumS) (mulCeilSP wHi errLog))
  let negWLo := Int.neg (Int.ofNat wLo)
  let c0 := intDivPos (Int.mul negWLo lg0) S
  let eWI := Int.ofNat errW
  have hresEq' : deltaL = (Int.sub c0 eWI, Int.add c0 eWI) :: scaleNegPoly negWLo Ltail := by
    rw [hresEq]; rfl
  rw [hresEq']
  have hsc := scaleNegPoly_spec negWLo Ltail
  refine ⟨by simp only [List.length_cons, hsc.1, hLLen],
    fun u hu => by
      -- Log approximation error at u:
      have hrhoTotR : ((rhoA : ℝ) + (eQ : ℝ)) / S < 1 := by
        rw [div_lt_one Sr_pos]; exact_mod_cast hrhoTotLt
      have hrhoAR : (rhoA : ℝ) / S < 1 := by
        rw [div_lt_one Sr_pos]; exact_mod_cast hrhoALt
      set Au := ∑ k ∈ Finset.Icc 1 D, aR k * u ^ k
      set Lu := ∑ k ∈ Finset.Icc 1 D, ((Ltail.getD (k - 1) 0 : ℝ) / S) * u ^ k
      have hAuBnd : |Au| ≤ (rhoA : ℝ) / S := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ => ?_).trans hAsum)
        rw [abs_mul, abs_pow]; exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg u) hu)
      have h1Au : 1 - ((rhoA : ℝ) + (eQ : ℝ)) / S ≤ 1 + Au := by
        have := (abs_le.mp hAuBnd).1; have : (0 : ℝ) ≤ (eQ : ℝ) / S := by positivity
        rw [add_div]; linarith
      have hRatio : 1 - ((rhoA : ℝ) + (eQ : ℝ)) / S ≤ fPoly (m + h * u) / f0 := by
        have h1 := (abs_le.mp (hPolyEq u hu)).1
        have h2 := (abs_le.mp hAuBnd).1
        rw [add_div]; linarith
      have h1mPos : 0 < 1 - ((rhoA : ℝ) + (eQ : ℝ)) / S := by linarith
      have hf0Pos : 0 < |f0| := by
        have : (0 : ℝ) < (S : ℝ) * |f0| := lt_of_lt_of_le (by exact_mod_cast hb0Lo) hf0Lo
        nlinarith [Sr_pos]
      have hRatioPos : 0 < fPoly (m + h * u) / f0 := lt_of_lt_of_le h1mPos hRatio
      have hAbsPoly : |fPoly (m + h * u)| = |f0| * (fPoly (m + h * u) / f0) := by
        rw [← abs_of_pos hRatioPos, ← abs_mul, mul_div_cancel₀ _ (abs_pos.mp hf0Pos)]
      have hLogSplit : Real.log |fPoly (m + h * u)| = Real.log |f0| + Real.log (fPoly (m + h * u) / f0) := by
        rw [hAbsPoly, Real.log_mul hf0Pos.ne' hRatioPos.ne']
      -- Bound |Real.log (fPoly / f0) - Lu| <= finalErr / S
      have hMVT_err : |Real.log (fPoly (m + h * u) / f0) - Real.log (1 + Au)| ≤ (eMVT : ℝ) / S := by
        have h1 := abs_log_sub_log_le_div h1mPos hRatio h1Au
        have h2 := (div_le_div_of_nonneg_right (hPolyEq u hu) h1mPos.le)
        have h3 : ((eQ : ℝ) / S) / (1 - ((rhoA : ℝ) + (eQ : ℝ)) / S) =
            ((Nat.mul eQ S : ℕ) : ℝ) / ((Nat.sub S (Nat.add rhoA eQ) : ℕ) : ℝ) / (S : ℝ) := by
          have hsub : ((Nat.sub S (Nat.add rhoA eQ) : ℕ) : ℝ) = (S : ℝ) - ((rhoA : ℝ) + (eQ : ℝ)) := by
            change ((S - (rhoA + eQ) : ℕ) : ℝ) = _; rw [Nat.cast_sub hrhoTotLt.le]; push_cast; ring
          rw [hsub, nat_mul_eq]; push_cast; field_simp [Sr_pos.ne', h1mPos.ne']
        have hceil := divCeilNat_le (num := Nat.mul eQ S) hd1mPos
        have h4 : ((eQ : ℝ) / S) / (1 - ((rhoA : ℝ) + (eQ : ℝ)) / S) ≤ (eMVT : ℝ) / S := by
          rw [h3]; exact div_le_div_of_nonneg_right hceil Sr_pos.le
        linarith
      have hODE_err : |Lu - Real.log (1 + Au)| ≤ (eODE : ℝ) / S := by
        have h1 := hODE u hu hrhoAR
        have h1mA : 0 < 1 - (rhoA : ℝ) / S := by linarith
        have h2 : ((eInt : ℝ) / S) / (1 - (rhoA : ℝ) / S) =
            ((Nat.mul eInt S : ℕ) : ℝ) / ((Nat.sub S rhoA : ℕ) : ℝ) / (S : ℝ) := by
          have hsub : ((Nat.sub S rhoA : ℕ) : ℝ) = (S : ℝ) - (rhoA : ℝ) := by
            change ((S - rhoA : ℕ) : ℝ) = _; rw [Nat.cast_sub hrhoALt.le]
          rw [hsub, nat_mul_eq]; push_cast; field_simp [Sr_pos.ne', h1mA.ne']
        have hceil := divCeilNat_le (num := Nat.mul eInt S) hd1mAPos
        have h3 : ((eInt : ℝ) / S) / (1 - (rhoA : ℝ) / S) ≤ (eODE : ℝ) / S := by
          rw [h2]; exact div_le_div_of_nonneg_right hceil Sr_pos.le
        linarith
      -- Bound |Real.log |f0| - lg0 / S| <= eLog0 / S
      have hLog0_err : |Real.log |f0| - (lg0 : ℝ) / S| ≤ (eLog0 : ℝ) / S := by
        have hlogS : logS = S := rfl
        have hb0Lt : b0Abs < S * 2 ^ 128 :=
          Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) hb0Max) (by rw [← hSLog]; exact Nat.lt_succ_self _)
        have hlg := AuxCommon.logDivBiased_sound hb0Abs S_pos hb0Lt (hS128.trans (Nat.le_mul_of_pos_left _ hb0Abs))
        rw [hlogS, hlgEq] at hlg
        have hlg0R : (lg0 : ℝ) = (lg.1 : ℝ) - (LOG_BIAS : ℝ) := by
          dsimp only [lg0]; rw [hLBI]; change (((lg.1 : ℤ) - (LOG_BIAS : ℤ) : ℤ) : ℝ) = _; push_cast; ring
        have hlg_diff : |Real.log ((b0Abs : ℝ) / S) - (lg0 : ℝ) / S| ≤ ((Nat.sub lg.2 lg.1 : ℕ) : ℝ) / S := by
          have hle12 : lg.1 ≤ lg.2 := by
            have : (lg.1 : ℝ) ≤ (lg.2 : ℝ) := by linarith [hlg.1, hlg.2]
            exact_mod_cast this
          have hsub : ((Nat.sub lg.2 lg.1 : ℕ) : ℝ) = (lg.2 : ℝ) - (lg.1 : ℝ) := by
            change ((lg.2 - lg.1 : ℕ) : ℝ) = _; rw [Nat.cast_sub hle12]
          rw [hlg0R, hsub, abs_le]
          have h1 : (lg.1 : ℝ) - (LOG_BIAS : ℝ) ≤ (S : ℝ) * Real.log ((b0Abs : ℝ) / S) := hlg.1
          have h2 : (S : ℝ) * Real.log ((b0Abs : ℝ) / S) ≤ (lg.2 : ℝ) - (LOG_BIAS : ℝ) := hlg.2
          constructor
          · have : ((lg.1 : ℝ) - (LOG_BIAS : ℝ)) / S ≤ Real.log ((b0Abs : ℝ) / S) := (div_le_iff₀ Sr_pos).mpr (by linarith)
            have : 0 ≤ ((lg.2 : ℝ) - (lg.1 : ℝ)) / S := by apply div_nonneg _ Sr_pos.le; linarith
            linarith
          · have : Real.log ((b0Abs : ℝ) / S) ≤ ((lg.2 : ℝ) - (LOG_BIAS : ℝ)) / S := (le_div_iff₀ Sr_pos).mpr (by linarith)
            rw [sub_div] at this; rw [sub_div, sub_div]; linarith
        have hMVT0 : |Real.log |f0| - Real.log ((b0Abs : ℝ) / S)| ≤ (divCeilNat (Nat.mul e0 S) b0Lo : ℝ) / S := by
          have hb0LoDivPos : 0 < (b0Lo : ℝ) / S := div_pos (by exact_mod_cast hb0Lo) Sr_pos
          have hb0LoDiv : (b0Lo : ℝ) / S ≤ |f0| := (div_le_iff₀ Sr_pos).mpr (by linarith)
          have hb0LoDiv2 : (b0Lo : ℝ) / S ≤ (b0Abs : ℝ) / S :=
            div_le_div_of_nonneg_right (by exact_mod_cast hb0LoLe) Sr_pos.le
          have h1 := abs_log_sub_log_le_div hb0LoDivPos hb0LoDiv hb0LoDiv2
          have h2 : |(|f0| - (b0Abs : ℝ) / S)| ≤ (e0 : ℝ) / S := by
            have heq : |f0| - (b0Abs : ℝ) / S = ((S : ℝ) * |f0| - (b0Abs : ℝ)) / S := by
              field_simp [Sr_pos.ne']
            rw [heq, abs_div, abs_of_pos Sr_pos]
            exact div_le_div_of_nonneg_right hf0Err Sr_pos.le
          have h3 : ((e0 : ℝ) / S) / ((b0Lo : ℝ) / S) = ((Nat.mul e0 S : ℕ) : ℝ) / (b0Lo : ℝ) / S := by
            change ((e0 : ℝ) / S) / ((b0Lo : ℝ) / S) = ((e0 * S : ℕ) : ℝ) / (b0Lo : ℝ) / S
            have hb0Ne : (b0Lo : ℝ) ≠ 0 := by positivity
            push_cast; field_simp [Sr_pos.ne', hb0Ne]
          exact (h1.trans (div_le_div_of_nonneg_right h2 hb0LoDivPos.le)).trans
            (by rw [h3]; exact div_le_div_of_nonneg_right (divCeilNat_le hb0Lo) Sr_pos.le)
        have htri := abs_sub_le (Real.log |f0|) (Real.log ((b0Abs : ℝ) / S)) ((lg0 : ℝ) / S)
        have heLog0R : (eLog0 : ℝ) / S = (divCeilNat (Nat.mul e0 S) b0Lo : ℝ) / S + ((Nat.sub lg.2 lg.1 : ℕ) : ℝ) / S := by
          dsimp only [eLog0]
          change ((divCeilNat (Nat.mul e0 S) b0Lo + Nat.sub lg.2 lg.1 : ℕ) : ℝ) / S = _
          push_cast; rw [add_div]
        linarith
      -- Total log approximation error at u:
      set Su := (lg0 : ℝ) / S + Lu
      have hLogTotal : |Real.log |fPoly (m + h * u)| - Su| ≤ (errLog : ℝ) / S := by
        have hrew : Real.log |fPoly (m + h * u)| - Su =
            (Real.log |f0| - (lg0 : ℝ) / S) +
            ((Real.log (fPoly (m + h * u) / f0) - Real.log (1 + Au)) - (Lu - Real.log (1 + Au))) := by
          rw [hLogSplit]; dsimp only [Su]; ring
        rw [hrew]
        have ht1 := abs_add_le (Real.log |f0| - (lg0 : ℝ) / S)
          ((Real.log (fPoly (m + h * u) / f0) - Real.log (1 + Au)) - (Lu - Real.log (1 + Au)))
        have ht2 := abs_sub (Real.log (fPoly (m + h * u) / f0) - Real.log (1 + Au)) (Lu - Real.log (1 + Au))
        have herrLogR : (errLog : ℝ) / S = (eODE : ℝ) / S + (eMVT : ℝ) / S + (eLog0 : ℝ) / S := by
          dsimp only [errLog, finalErr]
          change ((((eODE + eMVT) + eLog0 : ℕ) : ℝ)) / S = _
          push_cast; ring
        linarith
      -- Bound |Su| <= sumS / S
      have hSuBnd : |Su| ≤ (sumS : ℝ) / S := by
        have hLuBnd : |Lu| ≤ (sumAbsNatList Ltail : ℝ) / S := by
          have hbij : Lu = ∑ j ∈ Finset.range D, ((Ltail.getD j 0 : ℝ) / S) * u ^ (j + 1) := by
            dsimp only [Lu]
            refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
            · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
            · intro k1 hk1 k2 hk2 hEq; rw [Finset.mem_Icc] at hk1 hk2; omega
            · intro j hj; rw [Finset.mem_range] at hj; exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro k hk; rw [Finset.mem_Icc] at hk; rw [show k - 1 + 1 = k by omega]
          rw [hbij, sumAbsNatList_eq Ltail, hLLen]
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          rw [Finset.sum_div]
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul, abs_div, abs_of_pos Sr_pos, abs_pow, ← int_natAbs_cast_eq (Ltail.getD j 0)]
          exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg u) hu)
        have hlg0Abs : |(lg0 : ℝ) / S| = (lg0.natAbs : ℝ) / S := by
          rw [abs_div, abs_of_pos Sr_pos, int_natAbs_cast_eq]
        have hsumSR : (sumS : ℝ) / S = (lg0.natAbs : ℝ) / S + (sumAbsNatList Ltail : ℝ) / S := by
          dsimp only [sumS]; change ((lg0.natAbs + sumAbsNatList Ltail : ℕ) : ℝ) / S = _
          push_cast; rw [add_div]
        have ht := abs_add_le ((lg0 : ℝ) / S) Lu
        linarith
      -- Construct exact polynomial witness cFn
      let cTail : ℕ → ℝ := fun j => (intDivPos (Int.mul negWLo (Ltail.getD j 0)) S : ℝ) / S
      let cFn : ℕ → ℝ := fun j =>
        if j = 0 then -(w * Real.log |fPoly (m + h * u)|) - ∑ k ∈ Finset.range D, cTail k * u ^ (k + 1)
        else cTail (j - 1)
      refine ⟨cFn, ?_, ?_⟩
      · intro j hj
        simp only [List.length_cons, hsc.1, hLLen] at hj
        cases j with
        | zero =>
          simp only [List.getD_cons_zero]
          have hLuRange : Lu = ∑ k ∈ Finset.range D, ((Ltail.getD k 0 : ℝ) / S) * u ^ (k + 1) := by
            dsimp only [Lu]
            refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
            · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
            · intro k1 hk1 k2 hk2 hEq; rw [Finset.mem_Icc] at hk1 hk2; omega
            · intro k hk; rw [Finset.mem_range] at hk; exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro k hk; rw [Finset.mem_Icc] at hk; rw [show k - 1 + 1 = k by omega]
          have hnegWLoR : (negWLo : ℝ) = -(wLo : ℝ) := by
            dsimp only [negWLo]; change ((-((wLo : ℤ)) : ℤ) : ℝ) = _; push_cast; ring
          have hdiff0 : cFn 0 - (c0 : ℝ) / S =
              (-w * (Real.log |fPoly (m + h * u)| - Su)) +
              (-(w - (wLo : ℝ) / S) * Su) +
              ((-(wLo : ℝ) / S) * ((lg0 : ℝ) / S) - (c0 : ℝ) / S) +
              ∑ k ∈ Finset.range D, ((-(wLo : ℝ) / S) * ((Ltail.getD k 0 : ℝ) / S) - cTail k) * u ^ (k + 1) := by
            dsimp only [cFn, Su]
            simp only [↓reduceIte]
            rw [hLuRange, mul_add]
            have hsumRew : ∑ k ∈ Finset.range D, ((-(wLo : ℝ) / S) * ((Ltail.getD k 0 : ℝ) / S) - cTail k) * u ^ (k + 1) =
                (-(wLo : ℝ) / S) * (∑ k ∈ Finset.range D, ((Ltail.getD k 0 : ℝ) / S) * u ^ (k + 1)) -
                ∑ k ∈ Finset.range D, cTail k * u ^ (k + 1) := by
              rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun k _ => by ring
            rw [hsumRew]; ring
          have hB1 : |-w * (Real.log |fPoly (m + h * u)| - Su)| ≤ (mulCeilSP wHi errLog : ℝ) / S := by
            have hwNonneg : 0 ≤ w := le_trans (by positivity) hwLo
            rw [abs_mul, abs_neg, abs_of_nonneg hwNonneg]
            have hm := mul_le_mul hwHi hLogTotal (abs_nonneg _) (by positivity)
            have hc := div_le_div_of_nonneg_right (mulCeilSP_le wHi errLog) Sr_pos.le
            have hrew : (wHi : ℝ) / S * ((errLog : ℝ) / S) = ((wHi : ℝ) * (errLog : ℝ)) / S / S := by ring
            linarith
          have hB2 : |-(w - (wLo : ℝ) / S) * Su| ≤ (mulCeilSP dW sumS : ℝ) / S := by
            have hdWR : (dW : ℝ) / S = (wHi : ℝ) / S - (wLo : ℝ) / S := by
              dsimp only [dW]; change ((wHi - wLo : ℕ) : ℝ) / S = _
              rw [Nat.cast_sub hwLe, sub_div]
            have hdwBnd : |w - (wLo : ℝ) / S| ≤ (dW : ℝ) / S := by
              rw [abs_of_nonneg (by linarith)]; linarith
            rw [abs_mul, abs_neg]
            have hm := mul_le_mul hdwBnd hSuBnd (abs_nonneg _) (by positivity)
            have hc := div_le_div_of_nonneg_right (mulCeilSP_le dW sumS) Sr_pos.le
            have hrew : (dW : ℝ) / S * ((sumS : ℝ) / S) = ((dW : ℝ) * (sumS : ℝ)) / S / S := by ring
            linarith
          have hB3 : |(-(wLo : ℝ) / S) * ((lg0 : ℝ) / S) - (c0 : ℝ) / S| ≤ 1 / S := by
            have hd := intDivPos_abs_err (Int.mul negWLo lg0) S_pos
            have hrew : (-(wLo : ℝ) / S) * ((lg0 : ℝ) / S) - (c0 : ℝ) / S =
                (((Int.mul negWLo lg0 : ℤ) : ℝ) / S - (c0 : ℝ)) / S := by
              change (-(wLo : ℝ) / S) * ((lg0 : ℝ) / S) - (c0 : ℝ) / S =
                (((negWLo * lg0 : ℤ) : ℝ) / S - (c0 : ℝ)) / S
              push_cast; rw [hnegWLoR]; field_simp [Sr_pos.ne']
            rw [hrew, abs_div, abs_of_pos Sr_pos]
            exact div_le_div_of_nonneg_right hd Sr_pos.le
          have hB4 : |∑ k ∈ Finset.range D, ((-(wLo : ℝ) / S) * ((Ltail.getD k 0 : ℝ) / S) - cTail k) * u ^ (k + 1)| ≤
              (D : ℝ) / S := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            have hsumC : (D : ℝ) / S = ∑ _k ∈ Finset.range D, ((1 : ℝ) / S) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
            rw [hsumC]
            refine Finset.sum_le_sum fun k _ => ?_
            rw [abs_mul, abs_pow]
            refine (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg u) hu)).trans ?_
            have hd := intDivPos_abs_err (Int.mul negWLo (Ltail.getD k 0)) S_pos
            have hrew : (-(wLo : ℝ) / S) * ((Ltail.getD k 0 : ℝ) / S) - cTail k =
                (((Int.mul negWLo (Ltail.getD k 0) : ℤ) : ℝ) / S - (intDivPos (Int.mul negWLo (Ltail.getD k 0)) S : ℝ)) / S := by
              dsimp only [cTail]
              change (-(wLo : ℝ) / S) * ((Ltail.getD k 0 : ℝ) / S) - _ =
                (((negWLo * Ltail.getD k 0 : ℤ) : ℝ) / S - _) / S
              push_cast; rw [hnegWLoR]; field_simp [Sr_pos.ne']
            rw [hrew, abs_div, abs_of_pos Sr_pos]
            exact div_le_div_of_nonneg_right hd Sr_pos.le
          have herrWR : (errW : ℝ) / S = (D : ℝ) / S + 1 / S + (mulCeilSP dW sumS : ℝ) / S + (mulCeilSP wHi errLog : ℝ) / S := by
            dsimp only [errW]
            change (((D + 1) + (mulCeilSP dW sumS + mulCeilSP wHi errLog) : ℕ) : ℝ) / S = _
            push_cast; ring
          have htot : |cFn 0 - (c0 : ℝ) / S| ≤ (errW : ℝ) / S := by
            rw [hdiff0]
            have ht1 := abs_add_le ((-w * (Real.log |fPoly (m + h * u)| - Su)) + (-(w - (wLo : ℝ) / S) * Su) +
              ((-(wLo : ℝ) / S) * ((lg0 : ℝ) / S) - (c0 : ℝ) / S))
              (∑ k ∈ Finset.range D, ((-(wLo : ℝ) / S) * ((Ltail.getD k 0 : ℝ) / S) - cTail k) * u ^ (k + 1))
            have ht2 := abs_add_le ((-w * (Real.log |fPoly (m + h * u)| - Su)) + (-(w - (wLo : ℝ) / S) * Su))
              ((-(wLo : ℝ) / S) * ((lg0 : ℝ) / S) - (c0 : ℝ) / S)
            have ht3 := abs_add_le (-w * (Real.log |fPoly (m + h * u)| - Su)) (-(w - (wLo : ℝ) / S) * Su)
            linarith
          have hSerr : |(S : ℝ) * cFn 0 - (c0 : ℝ)| ≤ (errW : ℝ) := by
            have h1 := mul_le_mul_of_nonneg_left htot Sr_pos.le
            have h2 : (S : ℝ) * |cFn 0 - (c0 : ℝ) / S| = |(S : ℝ) * cFn 0 - (c0 : ℝ)| := by
              rw [show (S : ℝ) * |cFn 0 - (c0 : ℝ) / S| = |(S : ℝ) * (cFn 0 - (c0 : ℝ) / S)| by rw [abs_mul, abs_of_pos Sr_pos],
                  mul_sub, mul_div_cancel₀ _ Sr_pos.ne']
            rw [h2, mul_div_cancel₀ _ Sr_pos.ne'] at h1; exact h1
          have hsubC : ((Int.sub c0 eWI : ℤ) : ℝ) = (c0 : ℝ) - (errW : ℝ) := by
            dsimp only [eWI]; change ((c0 - (errW : ℤ) : ℤ) : ℝ) = _; push_cast; rfl
          have haddC : ((Int.add c0 eWI : ℤ) : ℝ) = (c0 : ℝ) + (errW : ℝ) := by
            dsimp only [eWI]; change ((c0 + (errW : ℤ) : ℤ) : ℝ) = _; push_cast; rfl
          rw [InIv]; dsimp only; rw [hsubC, haddC]
          have := abs_le.mp hSerr
          exact ⟨by linarith, by linarith⟩
        | succ k =>
          simp only [List.getD_cons_succ]
          rw [hsc.2 k (by omega)]
          rw [InIv]; dsimp only [cFn, cTail]
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          rw [mul_div_cancel₀ _ Sr_pos.ne']
          exact ⟨le_rfl, le_rfl⟩
      · simp only [List.length_cons, hsc.1, hLLen, Finset.sum_range_succ']
        dsimp only [cFn]
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, pow_zero, mul_one]
        ring⟩

private lemma odeBuildDL_length (aTail : List ℤ) :
    ∀ (rem k : ℕ) (aRem dLRev : List ℤ),
      (odeBuildDL aTail rem k aRem dLRev).length = rem + dLRev.length
  | 0, _, _, dLRev => by simp [odeBuildDL]
  | rem + 1, k, aRem, dLRev => by
    simp only [odeBuildDL, odeBuildDL_length aTail rem (Nat.add k 1) aRem.tail _]
    simp; omega

private lemma divByIdx_length : ∀ (k : ℕ) (xs : List ℤ), (divByIdx k xs).length = xs.length
  | _, [] => rfl
  | k, _ :: xs => by simp [divByIdx, divByIdx_length (Nat.add k 1) xs]

private lemma b0_sign_and_abs {b0 : ℤ} {e0 : ℕ} {f0 : ℝ}
    (he0 : Nat.add e0 1 ≤ b0.natAbs)
    (herr : |(S : ℝ) * f0 - (b0 : ℝ)| ≤ (e0 : ℝ)) :
    let negB0 := match b0 with | Int.negSucc _ => true | Int.ofNat _ => false
    (if negB0 then (-1 : ℝ) else 1) * f0 = |f0| ∧
    ((Nat.sub b0.natAbs e0 : ℕ) : ℝ) ≤ (S : ℝ) * |f0| ∧
    |(S : ℝ) * |f0| - (b0.natAbs : ℝ)| ≤ (e0 : ℝ) := by
  have hlt : e0 < b0.natAbs := by change e0 + 1 ≤ b0.natAbs at he0; omega
  cases b0 with
  | ofNat n =>
    change e0 < n at hlt
    change |(S : ℝ) * f0 - (n : ℝ)| ≤ (e0 : ℝ) at herr
    have hSfPos : 0 < (S : ℝ) * f0 := by
      have h1 := (abs_le.mp herr).1
      have hne : (e0 : ℝ) < (n : ℝ) := by exact_mod_cast hlt
      linarith
    have hf0Pos : 0 < f0 := by nlinarith [Sr_pos]
    dsimp only
    rw [abs_of_pos hf0Pos]
    refine ⟨by simp, ?_, herr⟩
    change ((n - e0 : ℕ) : ℝ) ≤ _
    rw [Nat.cast_sub hlt.le]; linarith [(abs_le.mp herr).1]
  | negSucc n =>
    change e0 < n + 1 at hlt
    have hcast : ((Int.negSucc n : ℤ) : ℝ) = -((n + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hcast] at herr
    have hSfNeg : (S : ℝ) * f0 < 0 := by
      have h2 := (abs_le.mp herr).2
      have hne : (e0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hlt
      linarith
    have hf0Neg : f0 < 0 := by nlinarith [Sr_pos]
    dsimp only
    rw [abs_of_neg hf0Neg]
    refine ⟨by simp, ?_, ?_⟩
    · change ((n + 1 - e0 : ℕ) : ℝ) ≤ _
      rw [Nat.cast_sub hlt.le]; linarith [(abs_le.mp herr).2]
    · change |(S : ℝ) * -f0 - ((n + 1 : ℕ) : ℝ)| ≤ (e0 : ℝ)
      have hrew : (S : ℝ) * -f0 - ((n + 1 : ℕ) : ℝ) = -((S : ℝ) * f0 - -((n + 1 : ℕ) : ℝ)) := by ring
      rw [hrew, abs_neg]; exact herr

private lemma tryAbsorbPoly1IntDeg8Thr_sound {coeff : List ℤ} {w f0 : ℝ} {mP hP : ℤ}
    {thr wLo wHi e0 : ℕ} {b0 : ℤ} {negB0 : Bool} {bTail : List (ℤ × ℕ)} {f : ℕ → ℝ} {deltaL : LocalPoly}
    (hwLoR : (wLo : ℝ) / S ≤ w) (hwHiR : w ≤ (wHi : ℝ) / S) (hwLe : wLo ≤ wHi)
    (hb0LoPos : 0 < Nat.sub b0.natAbs e0) (hb0AbsPos : 0 < b0.natAbs) (hb0LoLe : Nat.sub b0.natAbs e0 ≤ b0.natAbs)
    (hb0MaxLe : b0.natAbs + e0 ≤ S_LOG_MAX)
    (hsgn : (if negB0 then (-1 : ℝ) else 1) * f0 = |f0|)
    (hf0Lo : ((Nat.sub b0.natAbs e0 : ℕ) : ℝ) ≤ (S : ℝ) * |f0|)
    (hf0AbsErr : |(S : ℝ) * |f0| - (b0.natAbs : ℝ)| ≤ (e0 : ℝ))
    (hTailErr : ∀ r < bTail.length, |(S : ℝ) * f (r + 1) - ((bTail.getD r (0, 0)).1 : ℝ)| ≤ ((bTail.getD r (0, 0)).2 : ℝ))
    (hfPolyDiv : ∀ u : ℝ, evalHighToLow coeff ((mP : ℝ) / S + (hP : ℝ) / S * u) / f0 =
      1 + ∑ r ∈ Finset.range bTail.length, (f (r + 1) / f0) * u ^ (r + 1))
    (hres : tryAbsorbPoly1IntDeg8Thr thr wLo wHi b0.natAbs (Nat.sub b0.natAbs e0) e0 negB0 bTail = some deltaL) :
    deltaL.length = 9 ∧
    LocalPolyEnclVar (fun x => -(w * Real.log |evalHighToLow coeff x|)) ((mP : ℝ) / S) ((hP : ℝ) / S) deltaL := by
  unfold tryAbsorbPoly1IntDeg8Thr at hres
  have hNorm := normPolyN_sound hb0LoPos hb0AbsPos hsgn hf0Lo hf0AbsErr 8 bTail (fun r => f (r + 1)) hTailErr
  generalize hNormEq : normPolyN negB0 b0.natAbs (Nat.sub b0.natAbs e0) e0 8 bTail = nr at hres hNorm
  rcases nr with ⟨aTail, rhoA, eQ⟩
  dsimp only at hres hNorm
  obtain ⟨haLen, haSum, haErr⟩ := hNorm
  generalize hdLEq : odeBuildDL aTail 8 1 aTail [] = dL at hres
  generalize hLtEq : divByIdx 1 dL = Ltail at hres
  generalize hpkL : pack9ODE (mulByIdx 1 Ltail ++ [0]) = pkL at hres
  generalize hpkA : pack9ODE (SI :: aTail) = pkA at hres
  have hLLen : Ltail.length = 8 := by rw [← hLtEq, ← hdLEq, divByIdx_length, odeBuildDL_length]; rfl
  cases hbad : Nat.beq (Nat.add pkL.1 pkA.1) 0 with
  | false => rw [hbad] at hres; cases hres
  | true =>
    rw [hbad] at hres; dsimp only at hres
    have hbad0 : pkL.1 + pkA.1 = 0 := by cases h1 : Nat.add pkL.1 pkA.1 <;> simp_all
    have hpkL0 : pkL.1 = 0 := by omega
    have hpkA0 : pkA.1 = 0 := by omega
    cases hsum : sumODEErr9 (Nat.mul pkL.2.1 pkA.2.1) pkL.2.2.1 pkA.2.2.1 pkL.2.2.2 pkA.2.2.2 (mulByIdx 1 aTail) with
    | none => rw [hsum] at hres; cases hres
    | some eInt =>
      rw [hsum] at hres; dsimp only at hres
      have hpkLEq : pack9ODE (mulByIdx 1 Ltail ++ [0]) = (0, pkL.2.1, pkL.2.2.1, pkL.2.2.2) := by
        rw [hpkL]; rcases pkL with ⟨b, p, s, t⟩; dsimp only at hpkL0 ⊢; rw [hpkL0]
      have hpkAEq : pack9ODE (SI :: aTail) = (0, pkA.2.1, pkA.2.2.1, pkA.2.2.2) := by
        rw [hpkA]; rcases pkA with ⟨b, p, s, t⟩; dsimp only at hpkA0 ⊢; rw [hpkA0]
      have hE := sumODEErr9_sound hLLen haLen hpkLEq hpkAEq hsum
      let aR : ℕ → ℝ := fun k => (aTail.getD (k - 1) 0 : ℝ) / S
      have hAsum : ∑ k ∈ Finset.Icc 1 8, |aR k| ≤ (rhoA : ℝ) / S := by
        have hbij : ∑ k ∈ Finset.Icc 1 8, |aR k| = (∑ k ∈ Finset.range 8, |(aTail.getD k 0 : ℝ)|) / S := by
          rw [Finset.sum_div]
          refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
          · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
          · intro k1 hk1 k2 hk2 h; rw [Finset.mem_Icc] at hk1 hk2; omega
          · intro j hj; rw [Finset.mem_range] at hj; exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro k hk; rw [Finset.mem_Icc] at hk; dsimp only [aR]; rw [abs_div, abs_of_pos Sr_pos]
        rw [hbij, haSum]
      have hPolyEq : ∀ u : ℝ, |u| ≤ 1 →
          |evalHighToLow coeff ((mP : ℝ) / S + (hP : ℝ) / S * u) / f0 -
            (1 + ∑ k ∈ Finset.Icc 1 8, aR k * u ^ k)| ≤ (eQ : ℝ) / S := by
        intro u hu
        rw [hfPolyDiv u]
        have hbij : ∑ k ∈ Finset.Icc 1 8, aR k * u ^ k =
            (∑ k ∈ Finset.range 8, (aTail.getD k 0 : ℝ) * u ^ (k + 1)) / S := by
          rw [Finset.sum_div]
          refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
          · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
          · intro k1 hk1 k2 hk2 h; rw [Finset.mem_Icc] at hk1 hk2; omega
          · intro j hj; rw [Finset.mem_range] at hj; exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro k hk; rw [Finset.mem_Icc] at hk; dsimp only [aR]; rw [show k - 1 + 1 = k by omega]; ring
        rw [hbij]
        have hrew : 1 + ∑ r ∈ Finset.range bTail.length, (f (r + 1) / f0) * u ^ (r + 1) -
            (1 + (∑ k ∈ Finset.range 8, (aTail.getD k 0 : ℝ) * u ^ (k + 1)) / S) =
            ((S : ℝ) * (∑ r ∈ Finset.range bTail.length, (f (r + 1) / f0) * u ^ (r + 1)) -
              ∑ k ∈ Finset.range 8, (aTail.getD k 0 : ℝ) * u ^ (k + 1)) / S := by
          field_simp [Sr_pos.ne']; ring
        rw [hrew, abs_div, abs_of_pos Sr_pos]
        exact div_le_div_of_nonneg_right (haErr u hu) Sr_pos.le
      have hODE : ∀ u : ℝ, |u| ≤ 1 → (rhoA : ℝ) / S < 1 →
          |(∑ k ∈ Finset.Icc 1 8, ((Ltail.getD (k - 1) 0 : ℝ) / S) * u ^ k) -
            Real.log (1 + ∑ k ∈ Finset.Icc 1 8, aR k * u ^ k)| ≤ ((eInt : ℝ) / S) / (1 - (rhoA : ℝ) / S) :=
        fun u hu hlt => ode_ftc_sound (D := 8) (a := aR) (L := fun k => (Ltail.getD (k - 1) 0 : ℝ) / S)
          (by positivity) hlt hAsum hE u hu
      exact finishPolyODEThr_sound hLLen hwLoR hwHiR hwLe hb0LoPos hb0AbsPos hb0LoLe hb0MaxLe
        hf0Lo hf0AbsErr hAsum hPolyEq hODE hres

private lemma tryAbsorbPoly1IntDeg14Thr_sound {coeff : List ℤ} {w f0 : ℝ} {mP hP : ℤ}
    {thr wLo wHi e0 : ℕ} {b0 : ℤ} {negB0 : Bool} {bTail : List (ℤ × ℕ)} {f : ℕ → ℝ} {deltaL : LocalPoly}
    (hwLoR : (wLo : ℝ) / S ≤ w) (hwHiR : w ≤ (wHi : ℝ) / S) (hwLe : wLo ≤ wHi)
    (hb0LoPos : 0 < Nat.sub b0.natAbs e0) (hb0AbsPos : 0 < b0.natAbs) (hb0LoLe : Nat.sub b0.natAbs e0 ≤ b0.natAbs)
    (hb0MaxLe : b0.natAbs + e0 ≤ S_LOG_MAX)
    (hsgn : (if negB0 then (-1 : ℝ) else 1) * f0 = |f0|)
    (hf0Lo : ((Nat.sub b0.natAbs e0 : ℕ) : ℝ) ≤ (S : ℝ) * |f0|)
    (hf0AbsErr : |(S : ℝ) * |f0| - (b0.natAbs : ℝ)| ≤ (e0 : ℝ))
    (hTailErr : ∀ r < bTail.length, |(S : ℝ) * f (r + 1) - ((bTail.getD r (0, 0)).1 : ℝ)| ≤ ((bTail.getD r (0, 0)).2 : ℝ))
    (hfPolyDiv : ∀ u : ℝ, evalHighToLow coeff ((mP : ℝ) / S + (hP : ℝ) / S * u) / f0 =
      1 + ∑ r ∈ Finset.range bTail.length, (f (r + 1) / f0) * u ^ (r + 1))
    (hres : tryAbsorbPoly1IntDeg14Thr thr wLo wHi b0.natAbs (Nat.sub b0.natAbs e0) e0 negB0 bTail = some deltaL) :
    deltaL.length = 15 ∧
    LocalPolyEnclVar (fun x => -(w * Real.log |evalHighToLow coeff x|)) ((mP : ℝ) / S) ((hP : ℝ) / S) deltaL := by
  unfold tryAbsorbPoly1IntDeg14Thr at hres
  have hNorm := normPolyN_sound hb0LoPos hb0AbsPos hsgn hf0Lo hf0AbsErr 14 bTail (fun r => f (r + 1)) hTailErr
  generalize hNormEq : normPolyN negB0 b0.natAbs (Nat.sub b0.natAbs e0) e0 14 bTail = nr at hres hNorm
  rcases nr with ⟨aTail, rhoA, eQ⟩
  dsimp only at hres hNorm
  obtain ⟨haLen, haSum, haErr⟩ := hNorm
  generalize hdLEq : odeBuildDL aTail 14 1 aTail [] = dL at hres
  generalize hLtEq : divByIdx 1 dL = Ltail at hres
  generalize hpkL : pack15ODE (mulByIdx 1 Ltail ++ [0]) = pkL at hres
  generalize hpkA : pack15ODE (SI :: aTail) = pkA at hres
  have hLLen : Ltail.length = 14 := by rw [← hLtEq, ← hdLEq, divByIdx_length, odeBuildDL_length]; rfl
  cases hbad : Nat.beq (Nat.add pkL.1 pkA.1) 0 with
  | false => rw [hbad] at hres; cases hres
  | true =>
    rw [hbad] at hres; dsimp only at hres
    have hbad0 : pkL.1 + pkA.1 = 0 := by cases h1 : Nat.add pkL.1 pkA.1 <;> simp_all
    have hpkL0 : pkL.1 = 0 := by omega
    have hpkA0 : pkA.1 = 0 := by omega
    cases hsum : sumODEErr15 (Nat.mul pkL.2.1 pkA.2.1) pkL.2.2.1 pkA.2.2.1 pkL.2.2.2 pkA.2.2.2 (mulByIdx 1 aTail) with
    | none => rw [hsum] at hres; cases hres
    | some eInt =>
      rw [hsum] at hres; dsimp only at hres
      have hpkLEq : pack15ODE (mulByIdx 1 Ltail ++ [0]) = (0, pkL.2.1, pkL.2.2.1, pkL.2.2.2) := by
        rw [hpkL]; rcases pkL with ⟨b, p, s, t⟩; dsimp only at hpkL0 ⊢; rw [hpkL0]
      have hpkAEq : pack15ODE (SI :: aTail) = (0, pkA.2.1, pkA.2.2.1, pkA.2.2.2) := by
        rw [hpkA]; rcases pkA with ⟨b, p, s, t⟩; dsimp only at hpkA0 ⊢; rw [hpkA0]
      have hE := sumODEErr15_sound hLLen haLen hpkLEq hpkAEq hsum
      let aR : ℕ → ℝ := fun k => (aTail.getD (k - 1) 0 : ℝ) / S
      have hAsum : ∑ k ∈ Finset.Icc 1 14, |aR k| ≤ (rhoA : ℝ) / S := by
        have hbij : ∑ k ∈ Finset.Icc 1 14, |aR k| = (∑ k ∈ Finset.range 14, |(aTail.getD k 0 : ℝ)|) / S := by
          rw [Finset.sum_div]
          refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
          · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
          · intro k1 hk1 k2 hk2 h; rw [Finset.mem_Icc] at hk1 hk2; omega
          · intro j hj; rw [Finset.mem_range] at hj; exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro k hk; rw [Finset.mem_Icc] at hk; dsimp only [aR]; rw [abs_div, abs_of_pos Sr_pos]
        rw [hbij, haSum]
      have hPolyEq : ∀ u : ℝ, |u| ≤ 1 →
          |evalHighToLow coeff ((mP : ℝ) / S + (hP : ℝ) / S * u) / f0 -
            (1 + ∑ k ∈ Finset.Icc 1 14, aR k * u ^ k)| ≤ (eQ : ℝ) / S := by
        intro u hu
        rw [hfPolyDiv u]
        have hbij : ∑ k ∈ Finset.Icc 1 14, aR k * u ^ k =
            (∑ k ∈ Finset.range 14, (aTail.getD k 0 : ℝ) * u ^ (k + 1)) / S := by
          rw [Finset.sum_div]
          refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
          · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
          · intro k1 hk1 k2 hk2 h; rw [Finset.mem_Icc] at hk1 hk2; omega
          · intro j hj; rw [Finset.mem_range] at hj; exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro k hk; rw [Finset.mem_Icc] at hk; dsimp only [aR]; rw [show k - 1 + 1 = k by omega]; ring
        rw [hbij]
        have hrew : 1 + ∑ r ∈ Finset.range bTail.length, (f (r + 1) / f0) * u ^ (r + 1) -
            (1 + (∑ k ∈ Finset.range 14, (aTail.getD k 0 : ℝ) * u ^ (k + 1)) / S) =
            ((S : ℝ) * (∑ r ∈ Finset.range bTail.length, (f (r + 1) / f0) * u ^ (r + 1)) -
              ∑ k ∈ Finset.range 14, (aTail.getD k 0 : ℝ) * u ^ (k + 1)) / S := by
          field_simp [Sr_pos.ne']; ring
        rw [hrew, abs_div, abs_of_pos Sr_pos]
        exact div_le_div_of_nonneg_right (haErr u hu) Sr_pos.le
      have hODE : ∀ u : ℝ, |u| ≤ 1 → (rhoA : ℝ) / S < 1 →
          |(∑ k ∈ Finset.Icc 1 14, ((Ltail.getD (k - 1) 0 : ℝ) / S) * u ^ k) -
            Real.log (1 + ∑ k ∈ Finset.Icc 1 14, aR k * u ^ k)| ≤ ((eInt : ℝ) / S) / (1 - (rhoA : ℝ) / S) :=
        fun u hu hlt => ode_ftc_sound (D := 14) (a := aR) (L := fun k => (Ltail.getD (k - 1) 0 : ℝ) / S)
          (by positivity) hlt hAsum hE u hu
      exact finishPolyODEThr_sound hLLen hwLoR hwHiR hwLe hb0LoPos hb0AbsPos hb0LoLe hb0MaxLe
        hf0Lo hf0AbsErr hAsum hPolyEq hODE hres

private lemma tryAbsorbPoly1IntDispatchThr_some {thr : ℕ} {useDeg8 : Bool} {wLo wHi b0Abs b0Lo e0 : ℕ} {negB0 : Bool}
    {bTail : List (ℤ × ℕ)} {deltaL : LocalPoly}
    (hres : tryAbsorbPoly1IntDispatchThr thr useDeg8 wLo wHi b0Abs b0Lo e0 negB0 bTail = some deltaL) :
    tryAbsorbPoly1IntDeg8Thr thr wLo wHi b0Abs b0Lo e0 negB0 bTail = some deltaL ∨
    tryAbsorbPoly1IntDeg14Thr thr wLo wHi b0Abs b0Lo e0 negB0 bTail = some deltaL := by
  cases useDeg8 with
  | true => exact Or.inl hres
  | false => exact Or.inr hres

private lemma tryAbsorbPoly1IntStep3Thr_some {thr wLo wHi b0Abs b0Lo e0 rhoQ : ℕ} {negB0 : Bool}
    {bTail : List (ℤ × ℕ)} {deltaL : LocalPoly}
    (hres : tryAbsorbPoly1IntStep3Thr thr wLo wHi b0Abs b0Lo e0 rhoQ negB0 bTail = some deltaL) :
    tryAbsorbPoly1IntDeg8Thr thr wLo wHi b0Abs b0Lo e0 negB0 bTail = some deltaL ∨
    tryAbsorbPoly1IntDeg14Thr thr wLo wHi b0Abs b0Lo e0 negB0 bTail = some deltaL := by
  unfold tryAbsorbPoly1IntStep3Thr at hres
  cases hrq : Nat.ble (Nat.add rhoQ 1) S with
  | false => rw [hrq] at hres; cases hres
  | true => rw [hrq] at hres; exact tryAbsorbPoly1IntDispatchThr_some hres

private lemma tryAbsorbPoly1IntStep2Thr_some {thr wLo wHi b0Abs b0Lo e0 : ℕ} {negB0 : Bool}
    {bTail : List (ℤ × ℕ)} {deltaL : LocalPoly}
    (hres : tryAbsorbPoly1IntStep2Thr thr wLo wHi b0Abs b0Lo e0 negB0 bTail = some deltaL) :
    tryAbsorbPoly1IntDeg8Thr thr wLo wHi b0Abs b0Lo e0 negB0 bTail = some deltaL ∨
    tryAbsorbPoly1IntDeg14Thr thr wLo wHi b0Abs b0Lo e0 negB0 bTail = some deltaL := by
  delta tryAbsorbPoly1IntStep2Thr at hres
  cases htp : Nat.ble (Nat.add (sumAbsErrList bTail) 1) b0Lo with
  | false =>
    change (match Nat.ble (Nat.add (sumAbsErrList bTail) 1) b0Lo with | false => none | true => _) = some deltaL at hres
    rw [htp] at hres; cases hres
  | true =>
    change (match Nat.ble (Nat.add (sumAbsErrList bTail) 1) b0Lo with | false => none | true => _) = some deltaL at hres
    rw [htp] at hres
    exact tryAbsorbPoly1IntStep3Thr_some hres

private lemma tryAbsorbPoly1IntCoreThr_some {thr : ℕ} {coeff : List ℤ} {wIv : Iv} {mP hP : ℤ} {deltaL : LocalPoly}
    (hres : tryAbsorbPoly1IntCoreThr thr coeff wIv mP hP = some deltaL) :
    ∃ (wLo wHi : ℕ) (b0 : ℤ) (e0 : ℕ) (bTail : List (ℤ × ℕ)),
      wIv.1 = Int.ofNat wLo ∧ wIv.2 = Int.ofNat wHi ∧
      wLo ≤ wHi ∧ hP.natAbs ≤ S ∧ coeff.length ≤ 15 ∧
      polyShiftHorner1Int coeff mP hP = (b0, e0) :: bTail ∧
      Nat.add e0 1 ≤ b0.natAbs ∧
      b0.natAbs + e0 ≤ S_LOG_MAX ∧
      ∃ negB0 : Bool,
        negB0 = (match b0 with | Int.negSucc _ => true | Int.ofNat _ => false) ∧
        (tryAbsorbPoly1IntDeg8Thr thr wLo wHi b0.natAbs (Nat.sub b0.natAbs e0) e0 negB0 bTail = some deltaL ∨
         tryAbsorbPoly1IntDeg14Thr thr wLo wHi b0.natAbs (Nat.sub b0.natAbs e0) e0 negB0 bTail = some deltaL) := by
  delta tryAbsorbPoly1IntCoreThr at hres
  cases hw1 : wIv.1 with
  | negSucc _ => rw [hw1] at hres; cases hres
  | ofNat wLo =>
    cases hw2 : wIv.2 with
    | negSucc _ => rw [hw1, hw2] at hres; cases hres
    | ofNat wHi =>
      rw [hw1, hw2] at hres; dsimp (config := { zeta := false, zetaHave := false }) only at hres
      cases hchk : (Nat.ble wLo wHi && Nat.ble hP.natAbs S && Nat.ble coeff.length 15) with
      | false => rw [hchk] at hres; cases hres
      | true =>
        rw [hchk] at hres; dsimp (config := { zeta := false, zetaHave := false }) only at hres
        simp only [Bool.and_eq_true, Nat.ble_eq] at hchk
        cases hsh : polyShiftHorner1Int coeff mP hP with
        | nil => rw [hsh] at hres; cases hres
        | cons be0 bTail =>
          rcases be0 with ⟨b0, e0⟩
          rw [hsh] at hres; dsimp (config := { zeta := false, zetaHave := false }) only at hres
          cases hb0Chk : Nat.ble (Nat.add e0 1) b0.natAbs with
          | false =>
            change (match Nat.ble (Nat.add e0 1) b0.natAbs with | false => none | true => _) = some deltaL at hres
            rw [hb0Chk] at hres; cases hres
          | true =>
            change (match Nat.ble (Nat.add e0 1) b0.natAbs with | false => none | true => _) = some deltaL at hres
            rw [hb0Chk] at hres; dsimp (config := { zeta := false, zetaHave := false }) only at hres
            cases hb0Max : Nat.ble (Nat.add b0.natAbs e0) S_LOG_MAX with
            | false =>
              change (match Nat.ble (Nat.add b0.natAbs e0) S_LOG_MAX with | false => none | true => _) = some deltaL at hres
              rw [hb0Max] at hres; cases hres
            | true =>
              change (match Nat.ble (Nat.add b0.natAbs e0) S_LOG_MAX with | false => none | true => _) = some deltaL at hres
              rw [hb0Max] at hres; dsimp (config := { zeta := false, zetaHave := false }) only at hres
              have hst := tryAbsorbPoly1IntStep2Thr_some hres
              refine ⟨wLo, wHi, b0, e0, bTail, rfl, rfl, hchk.1.1, hchk.1.2, hchk.2, rfl,
                Nat.ble_eq.mp hb0Chk, Nat.ble_eq.mp hb0Max, ?_⟩
              cases b0 with
              | ofNat _ => exact ⟨false, rfl, hst⟩
              | negSucc _ => exact ⟨true, rfl, hst⟩

theorem tryAbsorbPoly1IntCoreThr_sound {thr : ℕ} {coeff : List ℤ} {w : ℝ} {wIv : Iv} {mP hP : ℤ} {deltaL : LocalPoly}
    (hw : InIv w wIv)
    (hres : tryAbsorbPoly1IntCoreThr thr coeff wIv mP hP = some deltaL) :
    (deltaL.length = 9 ∨ deltaL.length = 15) ∧
    LocalPolyEnclVar (fun x => -(w * Real.log |evalHighToLow coeff x|)) ((mP : ℝ) / S) ((hP : ℝ) / S) deltaL := by
  obtain ⟨wLo, wHi, b0, e0, bTail, hw1, hw2, hwLe, hhPLe, _, hshEq, he0Le, hb0MaxLe, negB0, hnegEq, hdeg⟩ :=
    tryAbsorbPoly1IntCoreThr_some hres
  have hhBnd : |(hP : ℝ) / S| ≤ 1 := by
    rw [abs_div, abs_of_pos Sr_pos, ← int_natAbs_cast_eq hP, div_le_one Sr_pos]
    exact_mod_cast hhPLe
  have hwLoR : (wLo : ℝ) / S ≤ w := (div_le_iff₀ Sr_pos).mpr (by
    have h := hw.1; rw [hw1] at h; change (wLo : ℝ) ≤ (S : ℝ) * w at h; linarith)
  have hwHiR : w ≤ (wHi : ℝ) / S := (le_div_iff₀ Sr_pos).mpr (by
    have h := hw.2; rw [hw2] at h; change (S : ℝ) * w ≤ (wHi : ℝ) at h; linarith)
  have hsh := polyShiftHorner1Int_sound (coeff := coeff) (mP := mP) (hP := hP) hhBnd
  rw [hshEq] at hsh
  obtain ⟨f, hfErr, hfEq⟩ := hsh
  have hb0LoPos : 0 < Nat.sub b0.natAbs e0 := by change e0 + 1 ≤ b0.natAbs at he0Le; change 0 < b0.natAbs - e0; omega
  have hb0AbsPos : 0 < b0.natAbs := by change e0 + 1 ≤ b0.natAbs at he0Le; omega
  have hb0LoLe : Nat.sub b0.natAbs e0 ≤ b0.natAbs := Nat.sub_le _ _
  have hf0Err : |(S : ℝ) * f 0 - (b0 : ℝ)| ≤ (e0 : ℝ) := by
    simpa using hfErr 0 (Nat.succ_pos _)
  obtain ⟨hsgn, hf0Lo, hf0AbsErr⟩ := b0_sign_and_abs he0Le hf0Err
  have hsgn' : (if negB0 then (-1 : ℝ) else 1) * f 0 = |f 0| := by
    cases hb0 : b0 <;> rw [hb0] at hnegEq hsgn <;> rw [hnegEq] <;> exact hsgn
  have hf0Ne : f 0 ≠ 0 := by
    intro h0; rw [h0, abs_zero, mul_zero] at hf0Lo
    have : (0 : ℝ) < ((Nat.sub b0.natAbs e0 : ℕ) : ℝ) := by exact_mod_cast hb0LoPos
    linarith
  have hTailErr : ∀ r < bTail.length, |(S : ℝ) * f (r + 1) - ((bTail.getD r (0, 0)).1 : ℝ)| ≤ ((bTail.getD r (0, 0)).2 : ℝ) := by
    intro r hr; simpa using hfErr (r + 1) (Nat.succ_lt_succ hr)
  have hfPolyDiv : ∀ u : ℝ, evalHighToLow coeff ((mP : ℝ) / S + (hP : ℝ) / S * u) / f 0 =
      1 + ∑ r ∈ Finset.range bTail.length, (f (r + 1) / f 0) * u ^ (r + 1) := by
    intro u
    rw [hfEq u, List.length_cons, Finset.sum_range_succ', pow_zero, mul_one, add_comm, add_div, div_self hf0Ne, Finset.sum_div]
    congr 1; refine Finset.sum_congr rfl fun r _ => by ring
  rcases hdeg with h8 | h14
  · obtain ⟨hlen, hencl⟩ := tryAbsorbPoly1IntDeg8Thr_sound hwLoR hwHiR hwLe hb0LoPos hb0AbsPos hb0LoLe hb0MaxLe
      hsgn' hf0Lo hf0AbsErr hTailErr hfPolyDiv h8
    exact ⟨Or.inl hlen, hencl⟩
  · obtain ⟨hlen, hencl⟩ := tryAbsorbPoly1IntDeg14Thr_sound hwLoR hwHiR hwLe hb0LoPos hb0AbsPos hb0LoLe hb0MaxLe
      hsgn' hf0Lo hf0AbsErr hTailErr hfPolyDiv h14
    exact ⟨Or.inr hlen, hencl⟩

theorem tryAbsorbPoly1IntCore_sound {coeff : List ℤ} {w : ℝ} {wIv : Iv} {mP hP : ℤ} {deltaL : LocalPoly}
    (hw : InIv w wIv)
    (hres : tryAbsorbPoly1IntCore coeff wIv mP hP = some deltaL) :
    (deltaL.length = 9 ∨ deltaL.length = 15) ∧
    LocalPolyEnclVar (fun x => -(w * Real.log |evalHighToLow coeff x|)) ((mP : ℝ) / S) ((hP : ℝ) / S) deltaL :=
  tryAbsorbPoly1IntCoreThr_sound hw hres

theorem tryAbsorbPoly1IntThr_sound {thr : ℕ} {coeff : List ℤ} {w : ℝ} {wIv : Iv} {mP hP : ℤ} {deltaL : LocalPoly}
    (hw : InIv w wIv)
    (hLogOk : (polyShift coeff mP hP).foldl (fun a x => a + (ivAbsHi x).natAbs) 0 + 1 < S * 2 ^ 128)
    (hres : tryAbsorbPoly1IntThr thr coeff wIv mP hP = some deltaL) :
    (deltaL.length = 9 ∨ deltaL.length = 15) ∧
    LocalPolyEnclVar (fun x => -(w * Real.log |evalHighToLow coeff x|)) ((mP : ℝ) / S) ((hP : ℝ) / S) deltaL := by
  unfold tryAbsorbPoly1IntThr at hres
  cases hc : tryAbsorbPoly1IntCoreThr thr coeff wIv mP hP with
  | some r =>
    rw [hc] at hres; cases hres
    exact tryAbsorbPoly1IntCoreThr_sound hw hc
  | none =>
    rw [hc, tryAbsorbPolyFast_eq] at hres
    have h := tryAbsorbPoly_sound hw hLogOk hres
    exact ⟨Or.inr h.1, h.toVar⟩

theorem tryAbsorbPoly1Int_sound {coeff : List ℤ} {w : ℝ} {wIv : Iv} {mP hP : ℤ} {deltaL : LocalPoly}
    (hw : InIv w wIv)
    (hLogOk : (polyShift coeff mP hP).foldl (fun a x => a + (ivAbsHi x).natAbs) 0 + 1 < S * 2 ^ 128)
    (hres : tryAbsorbPoly1Int coeff wIv mP hP = some deltaL) :
    (deltaL.length = 9 ∨ deltaL.length = 15) ∧
    LocalPolyEnclVar (fun x => -(w * Real.log |evalHighToLow coeff x|)) ((mP : ℝ) / S) ((hP : ℝ) / S) deltaL :=
  tryAbsorbPoly1IntThr_sound hw hLogOk hres

private lemma listIvAdd_length_getD : ∀ (a b : List Iv),
    (listIvAdd a b).length = max a.length b.length ∧
    ∀ j < max a.length b.length,
      (listIvAdd a b).getD j ivZero =
        if j < a.length ∧ j < b.length then ivAdd (a.getD j ivZero) (b.getD j ivZero)
        else if j < a.length then a.getD j ivZero
        else b.getD j ivZero
  | [], b => ⟨by simp [listIvAdd], fun _ _ => by simp [listIvAdd]⟩
  | a :: as, [] => ⟨by simp [listIvAdd], fun j hj => by simp [listIvAdd] at hj ⊢; simp [hj]⟩
  | a :: as, b :: bs => by
    obtain ⟨hlen, hget⟩ := listIvAdd_length_getD as bs
    refine ⟨by simp [listIvAdd, hlen, Nat.succ_max_succ], fun j hj => ?_⟩
    cases j with
    | zero => simp [listIvAdd]
    | succ j =>
      simp only [listIvAdd, List.getD_cons_succ, List.length_cons, Nat.succ_lt_succ_iff]
      exact hget j (by simp only [List.length_cons, Nat.succ_max_succ] at hj; omega)

theorem LocalPolyEnclVar_listIvAdd {f g : ℝ → ℝ} {m h : ℝ} {L1 L2 : LocalPoly}
    (h1 : LocalPolyEnclVar f m h L1) (h2 : LocalPolyEnclVar g m h L2) :
    (listIvAdd L1 L2).length = max L1.length L2.length ∧
    LocalPolyEnclVar (fun x => f x + g x) m h (listIvAdd L1 L2) := by
  obtain ⟨hlen, hget⟩ := listIvAdd_length_getD L1 L2
  refine ⟨hlen, fun u hu => ?_⟩
  obtain ⟨c1, hc1, hf⟩ := h1 u hu
  obtain ⟨c2, hc2, hg⟩ := h2 u hu
  let c : ℕ → ℝ := fun j => (if j < L1.length then c1 j else 0) + (if j < L2.length then c2 j else 0)
  refine ⟨c, ?_, ?_⟩
  · intro j hj
    rw [hlen] at hj
    rw [hget j hj]
    dsimp only [c]
    by_cases h1j : j < L1.length
    · by_cases h2j : j < L2.length
      · simp only [h1j, h2j, and_self, ↓reduceIte]
        have ha := hc1 j h1j; have hb := hc2 j h2j
        refine ⟨?_, ?_⟩
        · change (((L1.getD j ivZero).1 + (L2.getD j ivZero).1 : ℤ) : ℝ) ≤ (S : ℝ) * (c1 j + c2 j)
          push_cast; linarith [ha.1, hb.1]
        · change (S : ℝ) * (c1 j + c2 j) ≤ (((L1.getD j ivZero).2 + (L2.getD j ivZero).2 : ℤ) : ℝ)
          push_cast; linarith [ha.2, hb.2]
      · simp only [h1j, h2j, and_false, ↓reduceIte, add_zero]
        exact hc1 j h1j
    · have h2j : j < L2.length := by omega
      simp only [h1j, h2j, false_and, ↓reduceIte, zero_add]
      exact hc2 j h2j
  · dsimp only; rw [hlen, hf, hg]
    have hs1 : ∑ j ∈ Finset.range L1.length, c1 j * u ^ j =
        ∑ j ∈ Finset.range (max L1.length L2.length), (if j < L1.length then c1 j else 0) * u ^ j := by
      have hsub := Finset.sum_subset (Finset.range_mono (Nat.le_max_left L1.length L2.length))
        (f := fun j => (if j < L1.length then c1 j else 0) * u ^ j) fun j _ hj => by
          rw [Finset.mem_range] at hj; simp [hj]
      rw [← hsub]
      exact Finset.sum_congr rfl fun j hj => by simp [Finset.mem_range.mp hj]
    have hs2 : ∑ j ∈ Finset.range L2.length, c2 j * u ^ j =
        ∑ j ∈ Finset.range (max L1.length L2.length), (if j < L2.length then c2 j else 0) * u ^ j := by
      have hsub := Finset.sum_subset (Finset.range_mono (Nat.le_max_right L1.length L2.length))
        (f := fun j => (if j < L2.length then c2 j else 0) * u ^ j) fun j _ hj => by
          rw [Finset.mem_range] at hj; simp [hj]
      rw [← hsub]
      exact Finset.sum_congr rfl fun j hj => by simp [Finset.mem_range.mp hj]
    rw [hs1, hs2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by dsimp only [c]; ring

private theorem absorbPolysMasked1IntThr_go_sound {thr : ℕ} {mP hP : ℤ} :
    ∀ (polys : List (List ℤ × Iv)) (mask : ℕ) (ws : List ℝ)
      (fL : ℝ → ℝ) (L : LocalPoly) (remRev : List (List ℤ × Iv)) (remRevWs : List ℝ),
      polys.length = ws.length →
      remRev.length = remRevWs.length →
      (∀ i < polys.length, 0 ≤ ws.getD i 0 ∧ InIv (ws.getD i 0) (polys.getD i ([], ivZero)).2) →
      (∀ i < polys.length, (polyShift (polys.getD i ([], ivZero)).1 mP hP).foldl (fun a x => a + (ivAbsHi x).natAbs) 0 + 1 < S * 2 ^ 128) →
      (∀ i < remRev.length, 0 ≤ remRevWs.getD i 0 ∧ InIv (remRevWs.getD i 0) (remRev.getD i ([], ivZero)).2) →
      (L.length = 9 ∨ L.length = 15) →
      LocalPolyEnclVar fL ((mP : ℝ) / S) ((hP : ℝ) / S) L →
      let res := absorbPolysMasked1IntThr thr mP hP polys mask L remRev
      ∃ (fL' : ℝ → ℝ) (remWs : List ℝ),
        res.2.length = remWs.length ∧
        (∀ i < res.2.length, 0 ≤ remWs.getD i 0 ∧ InIv (remWs.getD i 0) (res.2.getD i ([], ivZero)).2) ∧
        (∀ p ∈ res.2, p ∈ remRev ∨ p ∈ polys) ∧
        (res.1.length = 9 ∨ res.1.length = 15) ∧
        LocalPolyEnclVar fL' ((mP : ℝ) / S) ((hP : ℝ) / S) res.1 ∧
        ∀ x : ℝ, fL' x - ∑ i ∈ Finset.range res.2.length, remWs.getD i 0 * Real.log |evalHighToLow (res.2.getD i ([], ivZero)).1 x| =
          fL x - (∑ i ∈ Finset.range remRev.length, remRevWs.getD i 0 * Real.log |evalHighToLow (remRev.getD i ([], ivZero)).1 x| +
            ∑ i ∈ Finset.range polys.length, ws.getD i 0 * Real.log |evalHighToLow (polys.getD i ([], ivZero)).1 x|) := by
  intro polys
  induction polys with
  | nil =>
    intro mask ws fL L remRev remRevWs hlen hRlen _ _ hRws hLlen hL
    cases ws with
    | cons _ _ => simp at hlen
    | nil =>
      refine ⟨fL, remRevWs.reverse, by simp [absorbPolysMasked1IntThr, hRlen], ?_, ?_, hLlen, hL, ?_⟩
      · intro i hi
        simp only [absorbPolysMasked1IntThr, List.length_reverse] at hi ⊢
        have hi' : remRev.length - 1 - i < remRev.length := by omega
        have h1 : remRevWs.reverse.getD i 0 = remRevWs.getD (remRev.length - 1 - i) 0 := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_reverse (by omega : i < remRevWs.length), hRlen]
        have h2 : remRev.reverse.getD i ([], ivZero) = remRev.getD (remRev.length - 1 - i) ([], ivZero) := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_reverse hi]
        rw [h1, h2]; exact hRws _ hi'
      · intro p hp; simp only [absorbPolysMasked1IntThr, List.mem_reverse] at hp; exact Or.inl hp
      · intro x
        simp only [absorbPolysMasked1IntThr, List.length_reverse, List.length_nil, Finset.range_zero, Finset.sum_empty, add_zero]
        congr 1
        refine Finset.sum_bij (fun i _ => remRev.length - 1 - i) ?_ ?_ ?_ ?_
        · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
        · intro i1 hi1 i2 hi2 h; rw [Finset.mem_range] at hi1 hi2; omega
        · intro j hj; rw [Finset.mem_range] at hj; exact ⟨remRev.length - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
        · intro i hi
          rw [Finset.mem_range] at hi
          have h1 : remRevWs.reverse.getD i 0 = remRevWs.getD (remRev.length - 1 - i) 0 := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_reverse (by omega : i < remRevWs.length), hRlen]
          have h2 : remRev.reverse.getD i ([], ivZero) = remRev.getD (remRev.length - 1 - i) ([], ivZero) := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_reverse hi]
          rw [h1, h2]
  | cons p rest ih =>
    intro mask ws fL L remRev remRevWs hlen hRlen hws hlog hRws hLlen hL
    cases ws with
    | nil => simp at hlen
    | cons w0 wsRest =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      dsimp only [absorbPolysMasked1IntThr]
      have hws0 : 0 ≤ w0 ∧ InIv w0 p.2 := by simpa using hws 0 (Nat.succ_pos _)
      have hlog0 : (polyShift p.1 mP hP).foldl (fun a x => a + (ivAbsHi x).natAbs) 0 + 1 < S * 2 ^ 128 := by
        simpa using hlog 0 (Nat.succ_pos _)
      have hwsRest : ∀ i < rest.length, 0 ≤ wsRest.getD i 0 ∧ InIv (wsRest.getD i 0) (rest.getD i ([], ivZero)).2 :=
        fun i hi => by simpa using hws (i + 1) (Nat.succ_lt_succ hi)
      have hlogRest : ∀ i < rest.length, (polyShift (rest.getD i ([], ivZero)).1 mP hP).foldl (fun a x => a + (ivAbsHi x).natAbs) 0 + 1 < S * 2 ^ 128 :=
        fun i hi => by simpa using hlog (i + 1) (Nat.succ_lt_succ hi)
      have hKeep : ∀ (mN : ℕ),
          let res := absorbPolysMasked1IntThr thr mP hP rest mN L (p :: remRev)
          ∃ (fL' : ℝ → ℝ) (remWs : List ℝ),
            res.2.length = remWs.length ∧
            (∀ i < res.2.length, 0 ≤ remWs.getD i 0 ∧ InIv (remWs.getD i 0) (res.2.getD i ([], ivZero)).2) ∧
            (∀ q ∈ res.2, q ∈ remRev ∨ q ∈ p :: rest) ∧
            (res.1.length = 9 ∨ res.1.length = 15) ∧
            LocalPolyEnclVar fL' ((mP : ℝ) / S) ((hP : ℝ) / S) res.1 ∧
            ∀ x : ℝ, fL' x - ∑ i ∈ Finset.range res.2.length, remWs.getD i 0 * Real.log |evalHighToLow (res.2.getD i ([], ivZero)).1 x| =
              fL x - (∑ i ∈ Finset.range remRev.length, remRevWs.getD i 0 * Real.log |evalHighToLow (remRev.getD i ([], ivZero)).1 x| +
                ∑ i ∈ Finset.range (p :: rest).length, (w0 :: wsRest).getD i 0 * Real.log |evalHighToLow ((p :: rest).getD i ([], ivZero)).1 x|) := by
        intro mN
        have hRws' : ∀ i < (p :: remRev).length, 0 ≤ (w0 :: remRevWs).getD i 0 ∧ InIv ((w0 :: remRevWs).getD i 0) ((p :: remRev).getD i ([], ivZero)).2 := by
          intro i hi; cases i with
          | zero => simpa using hws0
          | succ i => simpa using hRws i (Nat.lt_of_succ_lt_succ hi)
        obtain ⟨fL', remWs, h1, h2, h3, h4, h5, h6⟩ :=
          ih mN wsRest fL L (p :: remRev) (w0 :: remRevWs) hlen (by simp [hRlen]) hwsRest hlogRest hRws' hLlen hL
        refine ⟨fL', remWs, h1, h2, fun q hq => ?_, h4, h5, fun x => ?_⟩
        · rcases h3 q hq with hq' | hq'
          · rcases List.mem_cons.mp hq' with rfl | hq''
            · exact Or.inr (List.mem_cons_self ..)
            · exact Or.inl hq''
          · exact Or.inr (List.mem_cons_of_mem _ hq')
        · rw [h6 x]; simp only [List.length_cons, Finset.sum_range_succ', List.getD_cons_zero, List.getD_cons_succ]; ring
      cases hm0 : Nat.beq mask 0 with
      | true =>
        refine ⟨fL, remRevWs.reverse ++ (w0 :: wsRest), by simp [hRlen, hlen], ?_, ?_, hLlen, hL, ?_⟩
        · intro i hi
          simp only [List.length_append, List.length_reverse] at hi ⊢
          by_cases hlt : i < remRev.length
          · have h1 : (remRevWs.reverse ++ w0 :: wsRest).getD i 0 = remRevWs.getD (remRev.length - 1 - i) 0 := by
              simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [List.length_reverse, ← hRlen]; exact hlt),
                List.getElem?_reverse (by omega : i < remRevWs.length), hRlen]
            have h2 : (remRev.reverse ++ p :: rest).getD i ([], ivZero) = remRev.getD (remRev.length - 1 - i) ([], ivZero) := by
              simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [List.length_reverse]; exact hlt),
                List.getElem?_reverse hlt]
            rw [h1, h2]; exact hRws _ (by omega)
          · have hge : remRev.length ≤ i := by omega
            have h1 : (remRevWs.reverse ++ w0 :: wsRest).getD i 0 = (w0 :: wsRest).getD (i - remRev.length) 0 := by
              rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                List.getElem?_append_right (by rw [List.length_reverse, ← hRlen]; exact hge),
                List.length_reverse, ← hRlen]
            have h2 : (remRev.reverse ++ p :: rest).getD i ([], ivZero) = (p :: rest).getD (i - remRev.length) ([], ivZero) := by
              rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                List.getElem?_append_right (by rw [List.length_reverse]; exact hge),
                List.length_reverse]
            rw [h1, h2]; exact hws (i - remRev.length) (by omega)
        · intro q hq
          rcases List.mem_append.mp hq with hq' | hq'
          · exact Or.inl (List.mem_reverse.mp hq')
          · exact Or.inr hq'
        · intro x
          simp only [List.length_append, List.length_reverse]
          rw [Finset.sum_range_add]
          congr 1; congr 1
          · refine Finset.sum_bij (fun i _ => remRev.length - 1 - i) ?_ ?_ ?_ ?_
            · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
            · intro i1 hi1 i2 hi2 h; rw [Finset.mem_range] at hi1 hi2; omega
            · intro j hj; rw [Finset.mem_range] at hj; exact ⟨remRev.length - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
            · intro i hi
              rw [Finset.mem_range] at hi
              have h1 : (remRevWs.reverse ++ w0 :: wsRest).getD i 0 = remRevWs.getD (remRev.length - 1 - i) 0 := by
                simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [List.length_reverse, ← hRlen]; exact hi),
                  List.getElem?_reverse (by omega : i < remRevWs.length), hRlen]
              have h2 : (remRev.reverse ++ p :: rest).getD i ([], ivZero) = remRev.getD (remRev.length - 1 - i) ([], ivZero) := by
                simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [List.length_reverse]; exact hi),
                  List.getElem?_reverse hi]
              rw [h1, h2]
          · refine Finset.sum_congr rfl fun j _ => ?_
            have h1 : (remRevWs.reverse ++ w0 :: wsRest).getD (remRev.length + j) 0 = (w0 :: wsRest).getD j 0 := by
              rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                List.getElem?_append_right (by rw [List.length_reverse, ← hRlen]; omega),
                List.length_reverse, ← hRlen, Nat.add_sub_cancel_left]
            have h2 : (remRev.reverse ++ p :: rest).getD (remRev.length + j) ([], ivZero) = (p :: rest).getD j ([], ivZero) := by
              rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                List.getElem?_append_right (by rw [List.length_reverse]; omega),
                List.length_reverse, Nat.add_sub_cancel_left]
            rw [h1, h2]
      | false =>
        dsimp only
        cases hbit : Nat.beq (Nat.mod mask 2) 1 with
        | false => exact hKeep (Nat.div mask 2)
        | true =>
          dsimp only
          cases htry : tryAbsorbPoly1IntThr thr p.1 p.2 mP hP with
          | none => exact hKeep (Nat.div mask 2)
          | some deltaL =>
            dsimp only
            obtain ⟨hdLen, hdEncl⟩ := tryAbsorbPoly1IntThr_sound hws0.2 hlog0 htry
            obtain ⟨haddLen, haddEncl⟩ := LocalPolyEnclVar_listIvAdd hL hdEncl
            have hNewLen : (listIvAdd L deltaL).length = 9 ∨ (listIvAdd L deltaL).length = 15 := by
              rw [haddLen]; rcases hLlen with h1 | h1 <;> rcases hdLen with h2 | h2 <;> simp [h1, h2]
            obtain ⟨fL', remWs, h1, h2, h3, h4, h5, h6⟩ :=
              ih (Nat.div mask 2) wsRest (fun x => fL x + -(w0 * Real.log |evalHighToLow p.1 x|))
                (listIvAdd L deltaL) remRev remRevWs hlen hRlen hwsRest hlogRest hRws hNewLen haddEncl
            refine ⟨fL', remWs, h1, h2, fun q hq => ?_, h4, h5, fun x => ?_⟩
            · rcases h3 q hq with hq' | hq'
              · exact Or.inl hq'
              · exact Or.inr (List.mem_cons_of_mem _ hq')
            · rw [h6 x]; simp only [List.length_cons, Finset.sum_range_succ', List.getD_cons_zero, List.getD_cons_succ]; ring

theorem absorbPolysMasked1IntThrVar_sound (thr : ℕ) {mP hP : ℤ}
    (polys : List (List ℤ × Iv)) (mask : ℕ) (ws : List ℝ)
    (fL : ℝ → ℝ) (L : LocalPoly)
    (hlen : polys.length = ws.length)
    (hws : ∀ i < polys.length, 0 ≤ ws.getD i 0 ∧ InIv (ws.getD i 0) (polys.getD i ([], ivZero)).2)
    (hlog : ∀ i < polys.length, (polyShift (polys.getD i ([], ivZero)).1 mP hP).foldl (fun a x => a + (ivAbsHi x).natAbs) 0 + 1 < S * 2 ^ 128)
    (hLlen : L.length = 9 ∨ L.length = 15)
    (hL : LocalPolyEnclVar fL ((mP : ℝ) / S) ((hP : ℝ) / S) L) :
    let res := absorbPolysMasked1IntThr thr mP hP polys mask L []
    ∃ (fL' : ℝ → ℝ) (remWs : List ℝ),
      res.2.length = remWs.length ∧
      (∀ i < res.2.length, 0 ≤ remWs.getD i 0 ∧ InIv (remWs.getD i 0) (res.2.getD i ([], ivZero)).2) ∧
      (∀ p ∈ res.2, p ∈ polys) ∧
      (res.1.length = 9 ∨ res.1.length = 15) ∧
      LocalPolyEnclVar fL' ((mP : ℝ) / S) ((hP : ℝ) / S) res.1 ∧
      ∀ x : ℝ, fL' x - ∑ i ∈ Finset.range res.2.length, remWs.getD i 0 * Real.log |evalHighToLow (res.2.getD i ([], ivZero)).1 x| =
        fL x - ∑ i ∈ Finset.range polys.length, ws.getD i 0 * Real.log |evalHighToLow (polys.getD i ([], ivZero)).1 x| := by
  obtain ⟨fL', remWs, h1, h2, h3, h4, h5, h6⟩ :=
    absorbPolysMasked1IntThr_go_sound (thr := thr) polys mask ws fL L [] [] hlen rfl hws hlog (fun _ h => absurd h (Nat.not_lt_zero _)) hLlen hL
  exact ⟨fL', remWs, h1, h2, fun p hp => by simpa using h3 p hp, h4, h5, fun x => by simpa using h6 x⟩

theorem absorbPolysMasked1IntVar_sound {mP hP : ℤ}
    (polys : List (List ℤ × Iv)) (mask : ℕ) (ws : List ℝ)
    (fL : ℝ → ℝ) (L : LocalPoly)
    (hlen : polys.length = ws.length)
    (hws : ∀ i < polys.length, 0 ≤ ws.getD i 0 ∧ InIv (ws.getD i 0) (polys.getD i ([], ivZero)).2)
    (hlog : ∀ i < polys.length, (polyShift (polys.getD i ([], ivZero)).1 mP hP).foldl (fun a x => a + (ivAbsHi x).natAbs) 0 + 1 < S * 2 ^ 128)
    (hLlen : L.length = 9 ∨ L.length = 15)
    (hL : LocalPolyEnclVar fL ((mP : ℝ) / S) ((hP : ℝ) / S) L) :
    let res := absorbPolysMasked1Int mP hP polys mask L []
    ∃ (fL' : ℝ → ℝ) (remWs : List ℝ),
      res.2.length = remWs.length ∧
      (∀ i < res.2.length, 0 ≤ remWs.getD i 0 ∧ InIv (remWs.getD i 0) (res.2.getD i ([], ivZero)).2) ∧
      (∀ p ∈ res.2, p ∈ polys) ∧
      (res.1.length = 9 ∨ res.1.length = 15) ∧
      LocalPolyEnclVar fL' ((mP : ℝ) / S) ((hP : ℝ) / S) res.1 ∧
      ∀ x : ℝ, fL' x - ∑ i ∈ Finset.range res.2.length, remWs.getD i 0 * Real.log |evalHighToLow (res.2.getD i ([], ivZero)).1 x| =
        fL x - ∑ i ∈ Finset.range polys.length, ws.getD i 0 * Real.log |evalHighToLow (polys.getD i ([], ivZero)).1 x| :=
  absorbPolysMasked1IntThrVar_sound POLY_EPS_NAT polys mask ws fL L hlen hws hlog hLlen hL

end Trace86.Fmm

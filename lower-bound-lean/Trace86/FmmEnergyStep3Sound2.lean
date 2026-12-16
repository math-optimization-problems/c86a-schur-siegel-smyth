module

public import Trace86.FmmEnergyStep3Sound1
import Trace86.FmmPanelStep2M2LSound3

@[expose] public section

open MeasureTheory Set Real AuxCore

namespace Trace86.Fmm

private def wE10 : List Nat := [3628800, 3628800, 1814400, 604800, 151200, 30240, 5040, 720, 90, 10, 1]
private def dE10 : List Nat :=
  [16692663247535031994686407343846394429440000,
   16692663247535031994686407343846394429440000,
   8346331623767515997343203671923197214720000,
   2782110541255838665781067890641065738240000,
   695527635313959666445266972660266434560000,
   139105527062791933289053394532053286912000,
   23184254510465322214842232422008881152000,
   3312036358637903173548890346001268736000,
   414004544829737896693611293250158592000,
   46000504981081988521512365916684288000]

private def wE14 : List Nat :=
  [87178291200, 87178291200, 43589145600, 14529715200, 3632428800, 726485760,
   121080960, 17297280, 2162160, 240240, 24024, 2184, 182, 14, 1]
private def dE14 : List Nat :=
  [9634213593615369365975678310686264293263346237440000,
   9634213593615369365975678310686264293263346237440000,
   4817106796807684682987839155343132146631673118720000,
   1605702265602561560995946385114377382210557706240000,
   401425566400640390248986596278594345552639426560000,
   80285113280128078049797319255718869110527885312000,
   13380852213354679674966219875953144851754647552000,
   1911550316193525667852317125136163550250663936000,
   238943789524190708481539640642020443781332992000,
   26549309947132300942393293404668938197925888000,
   2654930994713230094239329340466893819792588800,
   241357363155748190385393576406081256344780800,
   20113113596312349198782798033840104695398400,
   1547162584331719169137138310295392668876800]

private theorem step3_consts_ok :
    0 < B_E10 ∧ 11 * ((2 * M_E10) * (2 * M_E10)) < B_E10 ∧ M2_E10 = M_E10 * M_E10 ∧
    0 < B_E14 ∧ 15 * ((2 * M_E14) * (2 * M_E14)) < B_E14 ∧ M2_E14 = M_E14 * M_E14 ∧
    (List.range 10).all (fun i =>
      let k := i + 1; let dk := dE10.getD i 0
      decide (0 < dk) &&
      (List.range (k + 1)).all (fun r =>
        wE10.getD r 0 * wE10.getD (k - r) 0 * k * S == Nat.choose k r * dk)) = true ∧
    (List.range 14).all (fun i =>
      let k := i + 1; let dk := dE14.getD i 0
      decide (0 < dk) &&
      (List.range (k + 1)).all (fun r =>
        wE14.getD r 0 * wE14.getD (k - r) 0 * k * S == Nat.choose k r * dk)) = true := by
  decide +kernel

private theorem step3_CP_bound (P CP : Nat) (hP14 : P ≤ 14)
    (hNat : ∑ k ∈ Finset.Ico (1 : ℕ) (P + 1), 2 ^ k * (360360 / k) ≤ CP * 360360) :
    ∑ k ∈ Finset.Ico (1 : ℕ) (P + 1), (2 : ℝ) ^ k / (k : ℝ) ≤ (CP : ℝ) := by
  have hd : ∀ k ∈ Finset.Ico (1 : ℕ) (P + 1), ((360360 / k : ℕ) : ℝ) = (360360 : ℝ) / (k : ℝ) := fun k hk => by
    have hk' := Finset.mem_Ico.mp hk
    have hk1 : 1 ≤ k := hk'.1; have hk15 : k < 15 := by omega
    have hdiv : k * (360360 / k) = 360360 := by interval_cases k <;> decide
    have hkPos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    rw [eq_div_iff hkPos.ne', mul_comm]; exact_mod_cast hdiv
  have hR : (∑ k ∈ Finset.Ico (1 : ℕ) (P + 1), (2 : ℝ) ^ k * ((360360 / k : ℕ) : ℝ)) ≤ (CP : ℝ) * 360360 := by
    exact_mod_cast hNat
  have hrew : ∑ k ∈ Finset.Ico (1 : ℕ) (P + 1), (2 : ℝ) ^ k * ((360360 / k : ℕ) : ℝ) =
      360360 * ∑ k ∈ Finset.Ico (1 : ℕ) (P + 1), (2 : ℝ) ^ k / (k : ℝ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk => by rw [hd k hk]; ring
  rw [hrew] at hR; linarith

theorem step3_CP_all :
    (∑ k ∈ Finset.Ico (1 : ℕ) 3, (2 : ℝ) ^ k / (k : ℝ) ≤ (4 : ℕ)) ∧
    (∑ k ∈ Finset.Ico (1 : ℕ) 5, (2 : ℝ) ^ k / (k : ℝ) ≤ (11 : ℕ)) ∧
    (∑ k ∈ Finset.Ico (1 : ℕ) 7, (2 : ℝ) ^ k / (k : ℝ) ≤ (28 : ℕ)) ∧
    (∑ k ∈ Finset.Ico (1 : ℕ) 11, (2 : ℝ) ^ k / (k : ℝ) ≤ (238 : ℕ)) ∧
    (∑ k ∈ Finset.Ico (1 : ℕ) 15, (2 : ℝ) ^ k / (k : ℝ) ≤ (2566 : ℕ)) :=
  ⟨step3_CP_bound 2 4 (by omega) (by decide),
   step3_CP_bound 4 11 (by omega) (by decide),
   step3_CP_bound 6 28 (by omega) (by decide),
   step3_CP_bound 10 238 (by omega) (by decide),
   step3_CP_bound 14 2566 (by omega) (by decide)⟩

private lemma natConvCoeff_le_mul_s3 {as bs : List ℕ} {n MA MB k : ℕ}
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

private lemma natConvCoeff_eq_sum_s3 {as bs : List ℕ} {n k : ℕ}
    (ha : as.length = n) (hb : bs.length = n) (hk : k < n) :
    natConvCoeff as bs k = ∑ r ∈ Finset.range (k + 1), as.getD r 0 * bs.getD (k - r) 0 := by
  unfold natConvCoeff; rw [ha, hb]
  have hinner : ∀ i ∈ Finset.range n,
      (∑ j ∈ Finset.range n, if i + j = k then as.getD i 0 * bs.getD j 0 else 0) =
      if i < k + 1 then as.getD i 0 * bs.getD (k - i) 0 else 0 := by
    intro i hi; have hin := Finset.mem_range.mp hi
    by_cases hik : i < k + 1
    · rw [ite_eq_left hik, Finset.sum_eq_single (k - i)]
      · rw [ite_eq_left (by omega)]
      · intro j _ hne; rw [ite_eq_right (by omega)]
      · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (by omega))
    · rw [ite_eq_right hik, Finset.sum_eq_zero]
      intro j _ ; rw [ite_eq_right (by omega)]
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
  have hfilt : (Finset.range n).filter (fun i => i < k + 1) = Finset.range (k + 1) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hfilt]

private lemma packBase_horner10 (B a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : ℕ) :
    packBase B [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10] =
    Nat.add a0 (Nat.mul B (Nat.add a1 (Nat.mul B (Nat.add a2
      (Nat.mul B (Nat.add a3 (Nat.mul B (Nat.add a4 (Nat.mul B (Nat.add a5
      (Nat.mul B (Nat.add a6 (Nat.mul B (Nat.add a7 (Nat.mul B (Nat.add a8
      (Nat.mul B (Nat.add a9 (Nat.mul B a10))))))))))))))))))) := by
  simp only [packBase, Nat.add_eq, Nat.mul_eq]; ring

private lemma packBase_horner14_s3 (B a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : ℕ) :
    packBase B [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14] =
    Nat.add a0 (Nat.mul B (Nat.add a1 (Nat.mul B (Nat.add a2
      (Nat.mul B (Nat.add a3 (Nat.mul B (Nat.add a4 (Nat.mul B (Nat.add a5
      (Nat.mul B (Nat.add a6 (Nat.mul B (Nat.add a7 (Nat.mul B (Nat.add a8
      (Nat.mul B (Nat.add a9 (Nat.mul B (Nat.add a10 (Nat.mul B (Nat.add a11
      (Nat.mul B (Nat.add a12 (Nat.mul B (Nat.add a13 (Nat.mul B a14))))))))))))))))))))))))))) := by
  simp only [packBase, Nat.add_eq, Nat.mul_eq]; ring

private lemma div_pow_iter (p B : ℕ) : ∀ k : ℕ, Nat.div (p / B ^ k) B = p / B ^ (k + 1) := fun k => by
  change (p / B ^ k) / B = p / B ^ (k + 1); rw [Nat.div_div_eq_div_mul, pow_succ]

private theorem kron1Int_unbias_step {n M B k Dk sA sB : Nat} {as bs ws : List Nat} {cA cB : ℕ → Int}
    (hB : 0 < B) (hBound : n * ((2 * M) * (2 * M)) < B)
    (ha : as.length = n) (hb : bs.length = n) (hk : k < n) (hk1 : 1 ≤ k)
    (haBnd : ∀ i < n, as.getD i 0 ≤ 2 * M) (hbBnd : ∀ j < n, bs.getD j 0 ≤ 2 * M)
    (haVal : ∀ r ≤ k, (as.getD r 0 : Int) = (ws.getD r 0 : Int) * cA r + (M : Int))
    (hbVal : ∀ s ≤ k, (bs.getD s 0 : Int) = (ws.getD s 0 : Int) * cB s + (M : Int))
    (hsA : sA = ∑ r ∈ Finset.range (k + 1), as.getD r 0)
    (hsB : sB = ∑ s ∈ Finset.range (k + 1), bs.getD s 0)
    (hDkPos : 0 < Dk)
    (hDkEq : ∀ r ≤ k, ws.getD r 0 * ws.getD (k - r) 0 * k * S = Nat.choose k r * Dk) :
    |(S : ℝ) * ((1 / (k : ℝ)) * ∑ r ∈ Finset.range (k + 1), ((Nat.choose k r : ℕ) : ℝ) *
        (((cA r : ℝ) / S) * ((cB (k - r) : ℝ) / S))) -
      (e1IntStep M (Nat.mul (k + 1) (M * M)) Dk
        (Nat.mod (Nat.mul (packBase B as) (packBase B bs) / B ^ k) B) sA sB : ℝ)| ≤ 1 := by
  have hex : Nat.mod (Nat.mul (packBase B as) (packBase B bs) / B ^ k) B =
      ∑ r ∈ Finset.range (k + 1), as.getD r 0 * bs.getD (k - r) 0 := by
    change ((packBase B as * packBase B bs) / B ^ k) % B = _
    rw [packBase_mul_eq, radix_extract hB
      (fun m _ => lt_of_le_of_lt (natConvCoeff_le_mul_s3 ha hb haBnd hbBnd) hBound) (by omega)]
    exact natConvCoeff_eq_sum_s3 ha hb hk
  rw [hex]
  set val : Int := ∑ r ∈ Finset.range (k + 1), ((ws.getD r 0 : Int) * cA r) * ((ws.getD (k - r) 0 : Int) * cB (k - r))
  have hEq : ((∑ r ∈ Finset.range (k + 1), as.getD r 0 * bs.getD (k - r) 0 : ℕ) : Int) +
      ((Nat.mul (k + 1) (M * M) : ℕ) : Int) - (M : Int) * ((sA : Int) + (sB : Int)) = val := by
    have hsB_rev : sB = ∑ r ∈ Finset.range (k + 1), bs.getD (k - r) 0 := by
      rw [hsB]
      refine Finset.sum_bij (fun r _ => k - r) ?_ ?_ ?_ ?_
      · intro r hr; rw [Finset.mem_range] at hr ⊢; omega
      · intro r1 h1 r2 h2 heq; rw [Finset.mem_range] at h1 h2; omega
      · intro r hr; rw [Finset.mem_range] at hr; exact ⟨k - r, Finset.mem_range.mpr (by omega), by omega⟩
      · intro r hr; have := Finset.mem_range.mp hr; rw [show k - (k - r) = r by omega]
    rw [hsA, hsB_rev]; push_cast
    have hM2 : ((Nat.mul (k + 1) (M * M) : ℕ) : Int) = ∑ _r ∈ Finset.range (k + 1), (M : Int) * (M : Int) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; change (((k + 1) * (M * M) : ℕ) : Int) = _; push_cast; ring
    rw [hM2, mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [haVal r hrk, hbVal (k - r) (by omega)]; ring
  have hstep := e1IntStep_spec hDkPos hEq
  have hreal : (val : ℝ) / (Dk : ℝ) = (S : ℝ) * ((1 / (k : ℝ)) * ∑ r ∈ Finset.range (k + 1),
      ((Nat.choose k r : ℕ) : ℝ) * (((cA r : ℝ) / S) * ((cB (k - r) : ℝ) / S))) := by
    have hkPos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have hDkR : (0 : ℝ) < (Dk : ℝ) := Nat.cast_pos.mpr hDkPos
    dsimp [val]; push_cast
    rw [Finset.sum_div, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hD := hDkEq r hrk
    have hDR : ((ws.getD r 0 : ℕ) : ℝ) * ((ws.getD (k - r) 0 : ℕ) : ℝ) * (k : ℝ) * (S : ℝ) =
        ((Nat.choose k r : ℕ) : ℝ) * (Dk : ℝ) := by exact_mod_cast hD
    field_simp [Sr_pos.ne', hkPos.ne', hDkR.ne']
    calc (ws.getD r 0 : ℝ) * (cA r : ℝ) * (ws.getD (k - r) 0 : ℝ) * (cB (k - r) : ℝ) * (S : ℝ) * (k : ℝ)
        = ((ws.getD r 0 : ℝ) * (ws.getD (k - r) 0 : ℝ) * (k : ℝ) * (S : ℝ)) * (cA r : ℝ) * (cB (k - r) : ℝ) := by ring
      _ = _ := by rw [hDR]; ring
  rwa [hreal] at hstep

private lemma term_direct_err {k : Nat} (hk1 : 1 ≤ k) {t : Int} {cA cB : ℕ → Int}
    (ht : (t : ℝ) = ∑ r ∈ Finset.range (k + 1), ((Nat.choose k r : ℕ) : ℝ) * ((cA r : ℝ) * (cB (k - r) : ℝ))) :
    |(S : ℝ) * ((1 / (k : ℝ)) * ∑ r ∈ Finset.range (k + 1), ((Nat.choose k r : ℕ) : ℝ) *
        (((cA r : ℝ) / S) * ((cB (k - r) : ℝ) / S))) - (intDivPos t (Nat.mul k S) : ℝ)| ≤ 1 := by
  have hkS : 0 < Nat.mul k S := Nat.mul_pos hk1 S_pos
  have h1 := intDivPos_err t hkS
  have heq : (t : ℝ) / ((Nat.mul k S : ℕ) : ℝ) = (S : ℝ) * ((1 / (k : ℝ)) * ∑ r ∈ Finset.range (k + 1),
      ((Nat.choose k r : ℕ) : ℝ) * (((cA r : ℝ) / S) * ((cB (k - r) : ℝ) / S))) := by
    have hkPos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    rw [ht]; change _ / ((k * S : ℕ) : ℝ) = _; push_cast
    rw [Finset.sum_div, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => by field_simp [Sr_pos.ne', hkPos.ne']
  rwa [heq] at h1

theorem evalSeries1IntP2_err (cA cB : ℕ → Int) :
    |(S : ℝ) * (∑ k ∈ Finset.range 2, (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) *
        ∑ r ∈ Finset.range (k + 2), ((Nat.choose (k + 1) r : ℕ) : ℝ) *
          (((cA r : ℝ) / S) * ((cB (k + 1 - r) : ℝ) / S))) -
      (evalSeries1IntP2 (cA 0) (cA 1) (cA 2) (cB 0) (cB 1) (cB 2) : ℝ)| ≤ 2 := by
  have h1 := term_direct_err (k := 1) le_rfl (cA := cA) (cB := cB)
    (t := Int.add (Int.mul (cA 1) (cB 0)) (Int.mul (cA 0) (cB 1)))
    (by simp [Finset.sum_range_succ, Nat.choose]; ring)
  have h2 := term_direct_err (k := 2) (by omega) (cA := cA) (cB := cB)
    (t := Int.add (Int.mul (cA 2) (cB 0)) (Int.add (Int.mul 2 (Int.mul (cA 1) (cB 1))) (Int.mul (cA 0) (cB 2))))
    (by simp [Finset.sum_range_succ, Nat.choose]; ring)
  unfold evalSeries1IntP2; dsimp only
  have h1S : Nat.mul 1 S = S := Nat.one_mul S
  rw [h1S] at h1
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  have hrew : ∀ (s1 s2 : ℝ) (q1 q2 : Int),
      (S : ℝ) * ((-1 : ℝ) ^ 0 / ((0 + 1 : ℕ) : ℝ) * s1 + (-1 : ℝ) ^ 1 / ((1 + 1 : ℕ) : ℝ) * s2) -
      ((Int.sub q1 q2 : Int) : ℝ) =
      ((S : ℝ) * ((1 / ((1 : ℕ) : ℝ)) * s1) - (q1 : ℝ)) -
      ((S : ℝ) * ((1 / ((2 : ℕ) : ℝ)) * s2) - (q2 : ℝ)) := by
    intro s1 s2 q1 q2; change _ - ((q1 - q2 : Int) : ℝ) = _; push_cast; ring
  rw [hrew]
  exact (abs_sub _ _).trans (by linarith [h1, h2])

theorem evalSeries1IntP4_err (cA cB : ℕ → Int) :
    |(S : ℝ) * (∑ k ∈ Finset.range 4, (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) *
        ∑ r ∈ Finset.range (k + 2), ((Nat.choose (k + 1) r : ℕ) : ℝ) *
          (((cA r : ℝ) / S) * ((cB (k + 1 - r) : ℝ) / S))) -
      (evalSeries1IntP4 (cA 0) (cA 1) (cA 2) (cA 3) (cA 4) (cB 0) (cB 1) (cB 2) (cB 3) (cB 4) : ℝ)| ≤ 4 := by
  have h1 := term_direct_err (k := 1) le_rfl (cA := cA) (cB := cB)
    (t := Int.add (Int.mul (cA 1) (cB 0)) (Int.mul (cA 0) (cB 1)))
    (by simp [Finset.sum_range_succ, Nat.choose]; ring)
  have h2 := term_direct_err (k := 2) (by omega) (cA := cA) (cB := cB)
    (t := Int.add (Int.mul (cA 2) (cB 0)) (Int.add (Int.mul 2 (Int.mul (cA 1) (cB 1))) (Int.mul (cA 0) (cB 2))))
    (by simp [Finset.sum_range_succ, Nat.choose]; ring)
  have h3 := term_direct_err (k := 3) (by omega) (cA := cA) (cB := cB)
    (t := Int.add (Int.mul (cA 3) (cB 0)) (Int.add (Int.mul 3 (Int.mul (cA 2) (cB 1))) (Int.add (Int.mul 3 (Int.mul (cA 1) (cB 2))) (Int.mul (cA 0) (cB 3)))))
    (by simp [Finset.sum_range_succ, Nat.choose]; ring)
  have h4 := term_direct_err (k := 4) (by omega) (cA := cA) (cB := cB)
    (t := Int.add (Int.mul (cA 4) (cB 0)) (Int.add (Int.mul 4 (Int.mul (cA 3) (cB 1))) (Int.add (Int.mul 6 (Int.mul (cA 2) (cB 2))) (Int.add (Int.mul 4 (Int.mul (cA 1) (cB 3))) (Int.mul (cA 0) (cB 4))))))
    (by simp [Finset.sum_range_succ, Nat.choose]; ring)
  have h1S : Nat.mul 1 S = S := Nat.one_mul S
  rw [h1S] at h1
  unfold evalSeries1IntP4; dsimp only
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have hrew : ∀ (s1 s2 s3 s4 : ℝ) (q1 q2 q3 q4 : Int),
      (S : ℝ) * (((-1 : ℝ) ^ 0 / ((0 + 1 : ℕ) : ℝ) * s1 + (-1 : ℝ) ^ 1 / ((1 + 1 : ℕ) : ℝ) * s2) +
        (-1 : ℝ) ^ 2 / ((2 + 1 : ℕ) : ℝ) * s3 + (-1 : ℝ) ^ 3 / ((3 + 1 : ℕ) : ℝ) * s4) -
      ((Int.add (Int.sub q1 q2) (Int.sub q3 q4) : Int) : ℝ) =
      (((S : ℝ) * ((1 / ((1 : ℕ) : ℝ)) * s1) - (q1 : ℝ)) - ((S : ℝ) * ((1 / ((2 : ℕ) : ℝ)) * s2) - (q2 : ℝ))) +
      (((S : ℝ) * ((1 / ((3 : ℕ) : ℝ)) * s3) - (q3 : ℝ)) - ((S : ℝ) * ((1 / ((4 : ℕ) : ℝ)) * s4) - (q4 : ℝ))) := by
    intro s1 s2 s3 s4 q1 q2 q3 q4
    change _ - (((q1 - q2) + (q3 - q4) : Int) : ℝ) = _; push_cast; ring
  rw [hrew]
  have hcomb : ∀ (a1 a2 a3 a4 : ℝ), |a1| ≤ 1 → |a2| ≤ 1 → |a3| ≤ 1 → |a4| ≤ 1 → |(a1 - a2) + (a3 - a4)| ≤ 4 := by
    intro a1 a2 a3 a4 e1 e2 e3 e4
    have b1 := abs_le.mp e1; have b2 := abs_le.mp e2; have b3 := abs_le.mp e3; have b4 := abs_le.mp e4
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact hcomb _ _ _ _ h1 h2 h3 h4

theorem evalSeries1IntP6_err (cA cB : ℕ → Int) :
    |(S : ℝ) * (∑ k ∈ Finset.range 6, (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) *
        ∑ r ∈ Finset.range (k + 2), ((Nat.choose (k + 1) r : ℕ) : ℝ) *
          (((cA r : ℝ) / S) * ((cB (k + 1 - r) : ℝ) / S))) -
      (evalSeries1IntP6 (cA 0) (cA 1) (cA 2) (cA 3) (cA 4) (cA 5) (cA 6)
        (cB 0) (cB 1) (cB 2) (cB 3) (cB 4) (cB 5) (cB 6) : ℝ)| ≤ 6 := by
  have h14 := evalSeries1IntP4_err cA cB
  have h5 := term_direct_err (k := 5) (by omega) (cA := cA) (cB := cB)
    (t := Int.add (Int.mul (cA 5) (cB 0)) (Int.add (Int.mul 5 (Int.mul (cA 4) (cB 1)))
      (Int.add (Int.mul 10 (Int.mul (cA 3) (cB 2))) (Int.add (Int.mul 10 (Int.mul (cA 2) (cB 3)))
      (Int.add (Int.mul 5 (Int.mul (cA 1) (cB 4))) (Int.mul (cA 0) (cB 5)))))))
    (by simp [Finset.sum_range_succ, Nat.choose]; ring)
  have h6 := term_direct_err (k := 6) (by omega) (cA := cA) (cB := cB)
    (t := Int.add (Int.mul (cA 6) (cB 0)) (Int.add (Int.mul 6 (Int.mul (cA 5) (cB 1)))
      (Int.add (Int.mul 15 (Int.mul (cA 4) (cB 2))) (Int.add (Int.mul 20 (Int.mul (cA 3) (cB 3)))
      (Int.add (Int.mul 15 (Int.mul (cA 2) (cB 4))) (Int.add (Int.mul 6 (Int.mul (cA 1) (cB 5))) (Int.mul (cA 0) (cB 6))))))))
    (by simp [Finset.sum_range_succ, Nat.choose]; ring)
  unfold evalSeries1IntP6; dsimp only
  have hsplit : ∑ k ∈ Finset.range 6, (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) *
        ∑ r ∈ Finset.range (k + 2), ((Nat.choose (k + 1) r : ℕ) : ℝ) * (((cA r : ℝ) / S) * ((cB (k + 1 - r) : ℝ) / S)) =
      (∑ k ∈ Finset.range 4, (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) *
        ∑ r ∈ Finset.range (k + 2), ((Nat.choose (k + 1) r : ℕ) : ℝ) * (((cA r : ℝ) / S) * ((cB (k + 1 - r) : ℝ) / S))) +
      ((-1 : ℝ) ^ 4 / ((4 + 1 : ℕ) : ℝ) * ∑ r ∈ Finset.range 6, ((Nat.choose 5 r : ℕ) : ℝ) * (((cA r : ℝ) / S) * ((cB (5 - r) : ℝ) / S))) +
      ((-1 : ℝ) ^ 5 / ((5 + 1 : ℕ) : ℝ) * ∑ r ∈ Finset.range 7, ((Nat.choose 6 r : ℕ) : ℝ) * (((cA r : ℝ) / S) * ((cB (6 - r) : ℝ) / S))) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
  rw [hsplit]
  have hrew : ∀ (s14 s5 s6 : ℝ) (q14 q5 q6 : Int),
      (S : ℝ) * (s14 + (-1 : ℝ) ^ 4 / ((4 + 1 : ℕ) : ℝ) * s5 + (-1 : ℝ) ^ 5 / ((5 + 1 : ℕ) : ℝ) * s6) -
      ((Int.add q14 (Int.sub q5 q6) : Int) : ℝ) =
      ((S : ℝ) * s14 - (q14 : ℝ)) + (((S : ℝ) * ((1 / (5 : ℝ)) * s5) - (q5 : ℝ)) - ((S : ℝ) * ((1 / (6 : ℝ)) * s6) - (q6 : ℝ))) := by
    intro s14 s5 s6 q14 q5 q6
    change _ - ((q14 + (q5 - q6) : Int) : ℝ) = _; push_cast; ring
  rw [hrew]
  have hcomb : ∀ (a1 a2 a3 : ℝ), |a1| ≤ 4 → |a2| ≤ 1 → |a3| ≤ 1 → |a1 + (a2 - a3)| ≤ 6 := by
    intro a1 a2 a3 e1 e2 e3
    have b1 := abs_le.mp e1; have b2 := abs_le.mp e2; have b3 := abs_le.mp e3
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact hcomb _ _ _ h14 h5 h6

private lemma int_add_eq_s2 (a b : Int) : Int.add a b = a + b := rfl
private lemma int_mul_eq_s2 (a b : Int) : Int.mul a b = a * b := rfl

theorem evalSeriesNatP2_eq (a0 a1 a2 b0 b1 b2 : Bool × Nat) :
    evalSeriesNatP2 a0 a1 a2 b0 b1 b2 =
      evalSeries1IntP2 (snVal a0) (snVal a1) (snVal a2) (snVal b0) (snVal b1) (snVal b2) := by
  unfold evalSeriesNatP2 evalSeries1IntP2; dsimp only
  set t1 := divPosDiffPN (addSNProd (addSNProd (0, 0) a1 b0) a0 b1) S
  set t2 := divPosDiffPN (addSNProd (addSNProdC (addSNProd (0, 0) a2 b0) 2 a1 b1) a0 b2) (Nat.mul 2 S)
  have h1 : (t1.1 : Int) - (t1.2 : Int) = intDivPos (Int.add (Int.mul (snVal a1) (snVal b0)) (Int.mul (snVal a0) (snVal b1))) S := by
    dsimp only [t1]; rw [divPosDiffPN_val, addSNProd_val, addSNProd_val]
    congr 1; simp only [int_add_eq_s2, int_mul_eq_s2, Nat.cast_zero, sub_self, zero_add]
  have h2 : (t2.1 : Int) - (t2.2 : Int) = intDivPos (Int.add (Int.mul (snVal a2) (snVal b0)) (Int.add (Int.mul 2 (Int.mul (snVal a1) (snVal b1))) (Int.mul (snVal a0) (snVal b2)))) (Nat.mul 2 S) := by
    dsimp only [t2]; rw [divPosDiffPN_val, addSNProd_val, addSNProdC_val, addSNProd_val]
    congr 1; simp only [int_add_eq_s2, int_mul_eq_s2, Nat.cast_zero, sub_self, zero_add]; ring
  change ((t1.1 + t2.2 : ℕ) : Int) - ((t1.2 + t2.1 : ℕ) : Int) = _ - _
  push_cast; linarith

theorem evalSeriesNatP4_eq (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : Bool × Nat) :
    evalSeriesNatP4 a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 =
      evalSeries1IntP4 (snVal a0) (snVal a1) (snVal a2) (snVal a3) (snVal a4)
        (snVal b0) (snVal b1) (snVal b2) (snVal b3) (snVal b4) := by
  unfold evalSeriesNatP4 evalSeries1IntP4; dsimp only
  set t1 := divPosDiffPN (addSNProd (addSNProd (0, 0) a1 b0) a0 b1) S
  set t2 := divPosDiffPN (addSNProd (addSNProdC (addSNProd (0, 0) a2 b0) 2 a1 b1) a0 b2) (Nat.mul 2 S)
  set t3 := divPosDiffPN (addSNProd (addSNProdC (addSNProdC (addSNProd (0, 0) a3 b0) 3 a2 b1) 3 a1 b2) a0 b3) (Nat.mul 3 S)
  set t4 := divPosDiffPN (addSNProd (addSNProdC (addSNProdC (addSNProdC (addSNProd (0, 0) a4 b0) 4 a3 b1) 6 a2 b2) 4 a1 b3) a0 b4) (Nat.mul 4 S)
  have h1 : (t1.1 : Int) - (t1.2 : Int) = intDivPos (Int.add (Int.mul (snVal a1) (snVal b0)) (Int.mul (snVal a0) (snVal b1))) S := by
    dsimp only [t1]; rw [divPosDiffPN_val, addSNProd_val, addSNProd_val]
    congr 1; simp only [int_add_eq_s2, int_mul_eq_s2, Nat.cast_zero, sub_self, zero_add]
  have h2 : (t2.1 : Int) - (t2.2 : Int) = intDivPos (Int.add (Int.mul (snVal a2) (snVal b0)) (Int.add (Int.mul 2 (Int.mul (snVal a1) (snVal b1))) (Int.mul (snVal a0) (snVal b2)))) (Nat.mul 2 S) := by
    dsimp only [t2]; rw [divPosDiffPN_val, addSNProd_val, addSNProdC_val, addSNProd_val]
    congr 1; simp only [int_add_eq_s2, int_mul_eq_s2, Nat.cast_zero, sub_self, zero_add]; ring
  have h3 : (t3.1 : Int) - (t3.2 : Int) = intDivPos (Int.add (Int.mul (snVal a3) (snVal b0)) (Int.add (Int.mul 3 (Int.mul (snVal a2) (snVal b1)))
      (Int.add (Int.mul 3 (Int.mul (snVal a1) (snVal b2))) (Int.mul (snVal a0) (snVal b3))))) (Nat.mul 3 S) := by
    dsimp only [t3]; rw [divPosDiffPN_val, addSNProd_val, addSNProdC_val, addSNProdC_val, addSNProd_val]
    congr 1; simp only [int_add_eq_s2, int_mul_eq_s2, Nat.cast_zero, sub_self, zero_add]; ring
  have h4 : (t4.1 : Int) - (t4.2 : Int) = intDivPos (Int.add (Int.mul (snVal a4) (snVal b0)) (Int.add (Int.mul 4 (Int.mul (snVal a3) (snVal b1)))
      (Int.add (Int.mul 6 (Int.mul (snVal a2) (snVal b2))) (Int.add (Int.mul 4 (Int.mul (snVal a1) (snVal b3))) (Int.mul (snVal a0) (snVal b4)))))) (Nat.mul 4 S) := by
    dsimp only [t4]; rw [divPosDiffPN_val, addSNProd_val, addSNProdC_val, addSNProdC_val, addSNProdC_val, addSNProd_val]
    congr 1; simp only [int_add_eq_s2, int_mul_eq_s2, Nat.cast_zero, sub_self, zero_add]; ring
  change (((t1.1 + t3.1) + (t2.2 + t4.2) : ℕ) : Int) - (((t1.2 + t3.2) + (t2.1 + t4.1) : ℕ) : Int) = (_ - _) + (_ - _)
  push_cast; linarith

theorem evalSeriesNatP6_eq (a0 a1 a2 a3 a4 a5 a6 b0 b1 b2 b3 b4 b5 b6 : Bool × Nat) :
    evalSeriesNatP6 a0 a1 a2 a3 a4 a5 a6 b0 b1 b2 b3 b4 b5 b6 =
      evalSeries1IntP6 (snVal a0) (snVal a1) (snVal a2) (snVal a3) (snVal a4) (snVal a5) (snVal a6)
        (snVal b0) (snVal b1) (snVal b2) (snVal b3) (snVal b4) (snVal b5) (snVal b6) := by
  unfold evalSeriesNatP6 evalSeries1IntP6 evalSeries1IntP4; dsimp only
  set t1 := divPosDiffPN (addSNProd (addSNProd (0, 0) a1 b0) a0 b1) S
  set t2 := divPosDiffPN (addSNProd (addSNProdC (addSNProd (0, 0) a2 b0) 2 a1 b1) a0 b2) (Nat.mul 2 S)
  set t3 := divPosDiffPN (addSNProd (addSNProdC (addSNProdC (addSNProd (0, 0) a3 b0) 3 a2 b1) 3 a1 b2) a0 b3) (Nat.mul 3 S)
  set t4 := divPosDiffPN (addSNProd (addSNProdC (addSNProdC (addSNProdC (addSNProd (0, 0) a4 b0) 4 a3 b1) 6 a2 b2) 4 a1 b3) a0 b4) (Nat.mul 4 S)
  set t5 := divPosDiffPN (addSNProd (addSNProdC (addSNProdC (addSNProdC (addSNProdC (addSNProd (0, 0) a5 b0) 5 a4 b1) 10 a3 b2) 10 a2 b3) 5 a1 b4) a0 b5) (Nat.mul 5 S)
  set t6 := divPosDiffPN (addSNProd (addSNProdC (addSNProdC (addSNProdC (addSNProdC (addSNProdC (addSNProd (0, 0) a6 b0) 6 a5 b1) 15 a4 b2) 20 a3 b3) 15 a2 b4) 6 a1 b5) a0 b6) (Nat.mul 6 S)
  have h1 : (t1.1 : Int) - (t1.2 : Int) = intDivPos (Int.add (Int.mul (snVal a1) (snVal b0)) (Int.mul (snVal a0) (snVal b1))) S := by
    dsimp only [t1]; rw [divPosDiffPN_val, addSNProd_val, addSNProd_val]
    congr 1; simp only [int_add_eq_s2, int_mul_eq_s2, Nat.cast_zero, sub_self, zero_add]
  have h2 : (t2.1 : Int) - (t2.2 : Int) = intDivPos (Int.add (Int.mul (snVal a2) (snVal b0)) (Int.add (Int.mul 2 (Int.mul (snVal a1) (snVal b1))) (Int.mul (snVal a0) (snVal b2)))) (Nat.mul 2 S) := by
    dsimp only [t2]; rw [divPosDiffPN_val, addSNProd_val, addSNProdC_val, addSNProd_val]
    congr 1; simp only [int_add_eq_s2, int_mul_eq_s2, Nat.cast_zero, sub_self, zero_add]; ring
  have h3 : (t3.1 : Int) - (t3.2 : Int) = intDivPos (Int.add (Int.mul (snVal a3) (snVal b0)) (Int.add (Int.mul 3 (Int.mul (snVal a2) (snVal b1)))
      (Int.add (Int.mul 3 (Int.mul (snVal a1) (snVal b2))) (Int.mul (snVal a0) (snVal b3))))) (Nat.mul 3 S) := by
    dsimp only [t3]; rw [divPosDiffPN_val, addSNProd_val, addSNProdC_val, addSNProdC_val, addSNProd_val]
    congr 1; simp only [int_add_eq_s2, int_mul_eq_s2, Nat.cast_zero, sub_self, zero_add]; ring
  have h4 : (t4.1 : Int) - (t4.2 : Int) = intDivPos (Int.add (Int.mul (snVal a4) (snVal b0)) (Int.add (Int.mul 4 (Int.mul (snVal a3) (snVal b1)))
      (Int.add (Int.mul 6 (Int.mul (snVal a2) (snVal b2))) (Int.add (Int.mul 4 (Int.mul (snVal a1) (snVal b3))) (Int.mul (snVal a0) (snVal b4)))))) (Nat.mul 4 S) := by
    dsimp only [t4]; rw [divPosDiffPN_val, addSNProd_val, addSNProdC_val, addSNProdC_val, addSNProdC_val, addSNProd_val]
    congr 1; simp only [int_add_eq_s2, int_mul_eq_s2, Nat.cast_zero, sub_self, zero_add]; ring
  have h5 : (t5.1 : Int) - (t5.2 : Int) = intDivPos (Int.add (Int.mul (snVal a5) (snVal b0)) (Int.add (Int.mul 5 (Int.mul (snVal a4) (snVal b1)))
      (Int.add (Int.mul 10 (Int.mul (snVal a3) (snVal b2))) (Int.add (Int.mul 10 (Int.mul (snVal a2) (snVal b3)))
      (Int.add (Int.mul 5 (Int.mul (snVal a1) (snVal b4))) (Int.mul (snVal a0) (snVal b5))))))) (Nat.mul 5 S) := by
    dsimp only [t5]; rw [divPosDiffPN_val, addSNProd_val, addSNProdC_val, addSNProdC_val, addSNProdC_val, addSNProdC_val, addSNProd_val]
    congr 1; simp only [int_add_eq_s2, int_mul_eq_s2, Nat.cast_zero, sub_self, zero_add]; ring
  have h6 : (t6.1 : Int) - (t6.2 : Int) = intDivPos (Int.add (Int.mul (snVal a6) (snVal b0)) (Int.add (Int.mul 6 (Int.mul (snVal a5) (snVal b1)))
      (Int.add (Int.mul 15 (Int.mul (snVal a4) (snVal b2))) (Int.add (Int.mul 20 (Int.mul (snVal a3) (snVal b3)))
      (Int.add (Int.mul 15 (Int.mul (snVal a2) (snVal b4))) (Int.add (Int.mul 6 (Int.mul (snVal a1) (snVal b5))) (Int.mul (snVal a0) (snVal b6)))))))) (Nat.mul 6 S) := by
    dsimp only [t6]; rw [divPosDiffPN_val, addSNProd_val, addSNProdC_val, addSNProdC_val, addSNProdC_val, addSNProdC_val, addSNProdC_val, addSNProd_val]
    congr 1; simp only [int_add_eq_s2, int_mul_eq_s2, Nat.cast_zero, sub_self, zero_add]; ring
  change (((t1.1 + (t3.1 + t5.1)) + (t2.2 + (t4.2 + t6.2)) : ℕ) : Int) -
         (((t1.2 + (t3.2 + t5.2)) + (t2.1 + (t4.1 + t6.1)) : ℕ) : Int) = ((_ - _) + (_ - _)) + (_ - _)
  push_cast; linarith

private lemma nat_add_eq0 {a b : Nat} (h : Nat.add a b = 0) : a = 0 ∧ b = 0 := by
  change a + b = 0 at h; omega

theorem unpack1IntE10_err (a b : ℕ → Nat) (negA negB : Bool) (lA lB : ℕ → Int)
    (hbadA : (pack1NatE10 (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) (a 7) (a 8) (a 9) (a 10) negA
      (lA 0) (lA 1) (lA 2) (lA 3) (lA 4) (lA 5) (lA 6) (lA 7) (lA 8) (lA 9) (lA 10)).1 = 0)
    (hbadB : (pack1NatE10 (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7) (b 8) (b 9) (b 10) negB
      (lB 0) (lB 1) (lB 2) (lB 3) (lB 4) (lB 5) (lB 6) (lB 7) (lB 8) (lB 9) (lB 10)).1 = 0) :
    let cA : ℕ → Int := fun r => if r = 0 then lA 0 else mkScaled1Int (lA r) (a r) (if r % 2 = 0 then false else negA)
    let cB : ℕ → Int := fun s => if s = 0 then lB 0 else mkScaled1Int (lB s) (b s) (if s % 2 = 0 then false else negB)
    let pA := pack1NatE10 (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) (a 7) (a 8) (a 9) (a 10) negA
      (lA 0) (lA 1) (lA 2) (lA 3) (lA 4) (lA 5) (lA 6) (lA 7) (lA 8) (lA 9) (lA 10)
    let pB := pack1NatE10 (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7) (b 8) (b 9) (b 10) negB
      (lB 0) (lB 1) (lB 2) (lB 3) (lB 4) (lB 5) (lB 6) (lB 7) (lB 8) (lB 9) (lB 10)
    |(S : ℝ) * (∑ k ∈ Finset.range 10, (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) *
        ∑ r ∈ Finset.range (k + 2), ((Nat.choose (k + 1) r : ℕ) : ℝ) *
          (((cA r : ℝ) / S) * ((cB (k + 1 - r) : ℝ) / S))) -
      (unpack1IntE10 (Nat.mul pA.2.1 pB.2.1)
        pA.2.2.1 pA.2.2.2.1 pA.2.2.2.2.1 pA.2.2.2.2.2.1 pA.2.2.2.2.2.2.1
        pA.2.2.2.2.2.2.2.1 pA.2.2.2.2.2.2.2.2.1 pA.2.2.2.2.2.2.2.2.2.1
        pA.2.2.2.2.2.2.2.2.2.2.1 pA.2.2.2.2.2.2.2.2.2.2.2
        pB.2.2.1 pB.2.2.2.1 pB.2.2.2.2.1 pB.2.2.2.2.2.1 pB.2.2.2.2.2.2.1
        pB.2.2.2.2.2.2.2.1 pB.2.2.2.2.2.2.2.2.1 pB.2.2.2.2.2.2.2.2.2.1
        pB.2.2.2.2.2.2.2.2.2.2.1 pB.2.2.2.2.2.2.2.2.2.2.2 : ℝ)| ≤ 10 := by
  intro cA cB
  dsimp only
  have hC := step3_consts_ok
  have hB : 0 < B_E10 := hC.1
  have hBnd : 11 * ((2 * M_E10) * (2 * M_E10)) < B_E10 := hC.2.1
  have hM2 : M2_E10 = M_E10 * M_E10 := hC.2.2.1
  have hDall := List.all_eq_true.mp hC.2.2.2.2.2.2.1
  have hPackSpec : ∀ (p : ℕ → Nat) (ng : Bool) (l : ℕ → Int),
      (pack1NatE10 (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) (p 7) (p 8) (p 9) (p 10) ng
        (l 0) (l 1) (l 2) (l 3) (l 4) (l 5) (l 6) (l 7) (l 8) (l 9) (l 10)).1 = 0 →
      let pk := pack1NatE10 (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) (p 7) (p 8) (p 9) (p 10) ng
        (l 0) (l 1) (l 2) (l 3) (l 4) (l 5) (l 6) (l 7) (l 8) (l 9) (l 10)
      let cf : ℕ → Int := fun r => if r = 0 then l 0 else mkScaled1Int (l r) (p r) (if r % 2 = 0 then false else ng)
      ∃ xs : List Nat, xs.length = 11 ∧ pk.2.1 = packBase B_E10 xs ∧
        (∀ i < 11, xs.getD i 0 ≤ 2 * M_E10 ∧ (xs.getD i 0 : Int) = (wE10.getD i 0 : Int) * cf i + (M_E10 : Int)) ∧
        pk.2.2.1 = ∑ r ∈ Finset.range 2, xs.getD r 0 ∧
        pk.2.2.2.1 = ∑ r ∈ Finset.range 3, xs.getD r 0 ∧
        pk.2.2.2.2.1 = ∑ r ∈ Finset.range 4, xs.getD r 0 ∧
        pk.2.2.2.2.2.1 = ∑ r ∈ Finset.range 5, xs.getD r 0 ∧
        pk.2.2.2.2.2.2.1 = ∑ r ∈ Finset.range 6, xs.getD r 0 ∧
        pk.2.2.2.2.2.2.2.1 = ∑ r ∈ Finset.range 7, xs.getD r 0 ∧
        pk.2.2.2.2.2.2.2.2.1 = ∑ r ∈ Finset.range 8, xs.getD r 0 ∧
        pk.2.2.2.2.2.2.2.2.2.1 = ∑ r ∈ Finset.range 9, xs.getD r 0 ∧
        pk.2.2.2.2.2.2.2.2.2.2.1 = ∑ r ∈ Finset.range 10, xs.getD r 0 ∧
        pk.2.2.2.2.2.2.2.2.2.2.2 = ∑ r ∈ Finset.range 11, xs.getD r 0 := by
    intro p ng l hb
    unfold pack1NatE10 at hb ⊢; dsimp only at hb ⊢
    obtain ⟨h0, hb⟩ := nat_add_eq0 hb; obtain ⟨h1, hb⟩ := nat_add_eq0 hb
    obtain ⟨h2, hb⟩ := nat_add_eq0 hb; obtain ⟨h3, hb⟩ := nat_add_eq0 hb
    obtain ⟨h4, hb⟩ := nat_add_eq0 hb; obtain ⟨h5, hb⟩ := nat_add_eq0 hb
    obtain ⟨h6, hb⟩ := nat_add_eq0 hb; obtain ⟨h7, hb⟩ := nat_add_eq0 hb
    obtain ⟨h8, hb⟩ := nat_add_eq0 hb; obtain ⟨h9, h10⟩ := nat_add_eq0 hb
    refine ⟨[(bias0E1Nat M_E10 3628800 (l 0)).2, (biasScaledE1Nat M_E10 3628800 (p 1) ng (l 1)).2,
      (biasScaledE1Nat M_E10 1814400 (p 2) false (l 2)).2, (biasScaledE1Nat M_E10 604800 (p 3) ng (l 3)).2,
      (biasScaledE1Nat M_E10 151200 (p 4) false (l 4)).2, (biasScaledE1Nat M_E10 30240 (p 5) ng (l 5)).2,
      (biasScaledE1Nat M_E10 5040 (p 6) false (l 6)).2, (biasScaledE1Nat M_E10 720 (p 7) ng (l 7)).2,
      (biasScaledE1Nat M_E10 90 (p 8) false (l 8)).2, (biasScaledE1Nat M_E10 10 (p 9) ng (l 9)).2,
      (biasScaledE1Nat M_E10 1 (p 10) false (l 10)).2], rfl, (packBase_horner10 B_E10 ..).symm, ?_, ?_⟩
    · intro i hi
      interval_cases i <;> simp only [List.getD_cons_zero, List.getD_cons_succ, wE10]
      · exact ⟨(bias0E1Nat_spec h0).2, (bias0E1Nat_spec h0).1⟩
      · exact ⟨(biasScaledE1Nat_spec h1).2, (biasScaledE1Nat_spec h1).1⟩
      · exact ⟨(biasScaledE1Nat_spec h2).2, (biasScaledE1Nat_spec h2).1⟩
      · exact ⟨(biasScaledE1Nat_spec h3).2, (biasScaledE1Nat_spec h3).1⟩
      · exact ⟨(biasScaledE1Nat_spec h4).2, (biasScaledE1Nat_spec h4).1⟩
      · exact ⟨(biasScaledE1Nat_spec h5).2, (biasScaledE1Nat_spec h5).1⟩
      · exact ⟨(biasScaledE1Nat_spec h6).2, (biasScaledE1Nat_spec h6).1⟩
      · exact ⟨(biasScaledE1Nat_spec h7).2, (biasScaledE1Nat_spec h7).1⟩
      · exact ⟨(biasScaledE1Nat_spec h8).2, (biasScaledE1Nat_spec h8).1⟩
      · exact ⟨(biasScaledE1Nat_spec h9).2, (biasScaledE1Nat_spec h9).1⟩
      · exact ⟨(biasScaledE1Nat_spec h10).2, (biasScaledE1Nat_spec h10).1⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          List.getD_cons_zero, List.getD_cons_succ]; rfl)
  obtain ⟨as, hasLen, hpA, hasSpec, hsA1, hsA2, hsA3, hsA4, hsA5, hsA6, hsA7, hsA8, hsA9, hsA10⟩ := hPackSpec a negA lA hbadA
  obtain ⟨bs, hbsLen, hpB, hbsSpec, hsB1, hsB2, hsB3, hsB4, hsB5, hsB6, hsB7, hsB8, hsB9, hsB10⟩ := hPackSpec b negB lB hbadB
  have hstep : ∀ i < 10, ∀ sA sB,
      sA = ∑ r ∈ Finset.range (i + 2), as.getD r 0 → sB = ∑ s ∈ Finset.range (i + 2), bs.getD s 0 →
      |(S : ℝ) * ((1 / ((i + 1 : ℕ) : ℝ)) * ∑ r ∈ Finset.range (i + 2), ((Nat.choose (i + 1) r : ℕ) : ℝ) *
          (((cA r : ℝ) / S) * ((cB (i + 1 - r) : ℝ) / S))) -
        ((((e1NatStep M_E10 (Nat.mul (i + 2) M2_E10) (dE10.getD i 0)
          (Nat.mod (Nat.mul (packBase B_E10 as) (packBase B_E10 bs) / B_E10 ^ (i + 1)) B_E10) sA sB).1 : Int) -
          ((e1NatStep M_E10 (Nat.mul (i + 2) M2_E10) (dE10.getD i 0)
          (Nat.mod (Nat.mul (packBase B_E10 as) (packBase B_E10 bs) / B_E10 ^ (i + 1)) B_E10) sA sB).2 : Int) : Int) : ℝ)| ≤ 1 := by
    intro i hi sA sB hsA hsB
    rw [e1NatStep_eq]
    have hdi := Bool.and_eq_true _ _ |>.mp (hDall i (List.mem_range.mpr hi))
    rw [hM2]
    exact kron1Int_unbias_step hB hBnd hasLen hbsLen (by omega) (by omega)
      (fun r hr => (hasSpec r hr).1) (fun s hs => (hbsSpec s hs).1)
      (fun r hr => (hasSpec r (by omega)).2) (fun s hs => (hbsSpec s (by omega)).2)
      hsA hsB (of_decide_eq_true hdi.1)
      (fun r hr => beq_iff_eq.mp (List.all_eq_true.mp hdi.2 r (List.mem_range.mpr (by omega))))
  have ht1 := hstep 0 (by omega) _ _ hsA1 hsB1
  have ht2 := hstep 1 (by omega) _ _ hsA2 hsB2
  have ht3 := hstep 2 (by omega) _ _ hsA3 hsB3
  have ht4 := hstep 3 (by omega) _ _ hsA4 hsB4
  have ht5 := hstep 4 (by omega) _ _ hsA5 hsB5
  have ht6 := hstep 5 (by omega) _ _ hsA6 hsB6
  have ht7 := hstep 6 (by omega) _ _ hsA7 hsB7
  have ht8 := hstep 7 (by omega) _ _ hsA8 hsB8
  have ht9 := hstep 8 (by omega) _ _ hsA9 hsB9
  have ht10 := hstep 9 (by omega) _ _ hsA10 hsB10
  rw [hpA, hpB]
  unfold unpack1IntE10; dsimp only
  set p0 := Nat.mul (packBase B_E10 as) (packBase B_E10 bs)
  have hdp : Nat.div p0 B_E10 = p0 / B_E10 ^ 1 := by change p0 / B_E10 = p0 / B_E10 ^ 1; rw [pow_one]
  have hd1 := div_pow_iter p0 B_E10
  simp only [hdp, hd1]
  set f : ℕ → ℝ := fun k => (S : ℝ) * ((1 / ((k + 1 : ℕ) : ℝ)) *
    ∑ r ∈ Finset.range (k + 2), ((Nat.choose (k + 1) r : ℕ) : ℝ) * (((cA r : ℝ) / S) * ((cB (k + 1 - r) : ℝ) / S)))
  have hsum : (S : ℝ) * (∑ k ∈ Finset.range 10, (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) *
      ∑ r ∈ Finset.range (k + 2), ((Nat.choose (k + 1) r : ℕ) : ℝ) * (((cA r : ℝ) / S) * ((cB (k + 1 - r) : ℝ) / S))) =
      (f 0 + f 2 + f 4 + f 6 + f 8) - (f 1 + f 3 + f 5 + f 7 + f 9) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, f]; ring
  rw [hsum]
  have hcomb : ∀ (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : ℝ) (t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 : Nat × Nat),
      |a0 - (((t0.1 : Int) - (t0.2 : Int) : Int) : ℝ)| ≤ 1 → |a1 - (((t1.1 : Int) - (t1.2 : Int) : Int) : ℝ)| ≤ 1 →
      |a2 - (((t2.1 : Int) - (t2.2 : Int) : Int) : ℝ)| ≤ 1 → |a3 - (((t3.1 : Int) - (t3.2 : Int) : Int) : ℝ)| ≤ 1 →
      |a4 - (((t4.1 : Int) - (t4.2 : Int) : Int) : ℝ)| ≤ 1 → |a5 - (((t5.1 : Int) - (t5.2 : Int) : Int) : ℝ)| ≤ 1 →
      |a6 - (((t6.1 : Int) - (t6.2 : Int) : Int) : ℝ)| ≤ 1 → |a7 - (((t7.1 : Int) - (t7.2 : Int) : Int) : ℝ)| ≤ 1 →
      |a8 - (((t8.1 : Int) - (t8.2 : Int) : Int) : ℝ)| ≤ 1 → |a9 - (((t9.1 : Int) - (t9.2 : Int) : Int) : ℝ)| ≤ 1 →
      |((a0 + a2 + a4 + a6 + a8) - (a1 + a3 + a5 + a7 + a9)) -
        ((Int.sub (Int.ofNat (Nat.add (Nat.add t0.1 (Nat.add t2.1 (Nat.add t4.1 (Nat.add t6.1 t8.1))))
            (Nat.add t1.2 (Nat.add t3.2 (Nat.add t5.2 (Nat.add t7.2 t9.2))))))
          (Int.ofNat (Nat.add (Nat.add t0.2 (Nat.add t2.2 (Nat.add t4.2 (Nat.add t6.2 t8.2))))
            (Nat.add t1.1 (Nat.add t3.1 (Nat.add t5.1 (Nat.add t7.1 t9.1)))))) : Int) : ℝ)| ≤ 10 := by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9
    change |_ - ((((((t0.1 + (t2.1 + (t4.1 + (t6.1 + t8.1)))) + (t1.2 + (t3.2 + (t5.2 + (t7.2 + t9.2)))) : ℕ) : Int) -
      (((t0.2 + (t2.2 + (t4.2 + (t6.2 + t8.2)))) + (t1.1 + (t3.1 + (t5.1 + (t7.1 + t9.1)))) : ℕ) : Int) : Int) : ℝ))| ≤ 10
    push_cast at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 ⊢
    have h0 := abs_le.mp e0; have h1 := abs_le.mp e1; have h2 := abs_le.mp e2; have h3 := abs_le.mp e3; have h4 := abs_le.mp e4
    have h5 := abs_le.mp e5; have h6 := abs_le.mp e6; have h7 := abs_le.mp e7; have h8 := abs_le.mp e8; have h9 := abs_le.mp e9
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact hcomb (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) (f 8) (f 9) _ _ _ _ _ _ _ _ _ _
    ht1 ht2 ht3 ht4 ht5 ht6 ht7 ht8 ht9 ht10

theorem unpack1IntE14_err (a b : ℕ → Nat) (negA negB : Bool) (lA lB : ℕ → Int)
    (hbadA : (pack1NatE14 (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) (a 7) (a 8) (a 9) (a 10) (a 11) (a 12) (a 13) (a 14) negA
      (lA 0) (lA 1) (lA 2) (lA 3) (lA 4) (lA 5) (lA 6) (lA 7) (lA 8) (lA 9) (lA 10) (lA 11) (lA 12) (lA 13) (lA 14)).1 = 0)
    (hbadB : (pack1NatE14 (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7) (b 8) (b 9) (b 10) (b 11) (b 12) (b 13) (b 14) negB
      (lB 0) (lB 1) (lB 2) (lB 3) (lB 4) (lB 5) (lB 6) (lB 7) (lB 8) (lB 9) (lB 10) (lB 11) (lB 12) (lB 13) (lB 14)).1 = 0) :
    let cA : ℕ → Int := fun r => if r = 0 then lA 0 else mkScaled1Int (lA r) (a r) (if r % 2 = 0 then false else negA)
    let cB : ℕ → Int := fun s => if s = 0 then lB 0 else mkScaled1Int (lB s) (b s) (if s % 2 = 0 then false else negB)
    let pA := pack1NatE14 (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) (a 7) (a 8) (a 9) (a 10) (a 11) (a 12) (a 13) (a 14) negA
      (lA 0) (lA 1) (lA 2) (lA 3) (lA 4) (lA 5) (lA 6) (lA 7) (lA 8) (lA 9) (lA 10) (lA 11) (lA 12) (lA 13) (lA 14)
    let pB := pack1NatE14 (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7) (b 8) (b 9) (b 10) (b 11) (b 12) (b 13) (b 14) negB
      (lB 0) (lB 1) (lB 2) (lB 3) (lB 4) (lB 5) (lB 6) (lB 7) (lB 8) (lB 9) (lB 10) (lB 11) (lB 12) (lB 13) (lB 14)
    |(S : ℝ) * (∑ k ∈ Finset.range 14, (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) *
        ∑ r ∈ Finset.range (k + 2), ((Nat.choose (k + 1) r : ℕ) : ℝ) *
          (((cA r : ℝ) / S) * ((cB (k + 1 - r) : ℝ) / S))) -
      (unpack1IntE14 (Nat.mul pA.2.1 pB.2.1)
        pA.2.2.1 pA.2.2.2.1 pA.2.2.2.2.1 pA.2.2.2.2.2.1 pA.2.2.2.2.2.2.1
        pA.2.2.2.2.2.2.2.1 pA.2.2.2.2.2.2.2.2.1 pA.2.2.2.2.2.2.2.2.2.1
        pA.2.2.2.2.2.2.2.2.2.2.1 pA.2.2.2.2.2.2.2.2.2.2.2.1
        pA.2.2.2.2.2.2.2.2.2.2.2.2.1 pA.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        pA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 pA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        pB.2.2.1 pB.2.2.2.1 pB.2.2.2.2.1 pB.2.2.2.2.2.1 pB.2.2.2.2.2.2.1
        pB.2.2.2.2.2.2.2.1 pB.2.2.2.2.2.2.2.2.1 pB.2.2.2.2.2.2.2.2.2.1
        pB.2.2.2.2.2.2.2.2.2.2.1 pB.2.2.2.2.2.2.2.2.2.2.2.1
        pB.2.2.2.2.2.2.2.2.2.2.2.2.1 pB.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        pB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 pB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 : ℝ)| ≤ 14 := by
  intro cA cB
  dsimp only
  have hC := step3_consts_ok
  have hB : 0 < B_E14 := hC.2.2.2.1
  have hBnd : 15 * ((2 * M_E14) * (2 * M_E14)) < B_E14 := hC.2.2.2.2.1
  have hM2 : M2_E14 = M_E14 * M_E14 := hC.2.2.2.2.2.1
  have hDall := List.all_eq_true.mp hC.2.2.2.2.2.2.2
  have hPackSpec : ∀ (p : ℕ → Nat) (ng : Bool) (l : ℕ → Int),
      (pack1NatE14 (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) (p 7) (p 8) (p 9) (p 10) (p 11) (p 12) (p 13) (p 14) ng
        (l 0) (l 1) (l 2) (l 3) (l 4) (l 5) (l 6) (l 7) (l 8) (l 9) (l 10) (l 11) (l 12) (l 13) (l 14)).1 = 0 →
      let pk := pack1NatE14 (p 1) (p 2) (p 3) (p 4) (p 5) (p 6) (p 7) (p 8) (p 9) (p 10) (p 11) (p 12) (p 13) (p 14) ng
        (l 0) (l 1) (l 2) (l 3) (l 4) (l 5) (l 6) (l 7) (l 8) (l 9) (l 10) (l 11) (l 12) (l 13) (l 14)
      let cf : ℕ → Int := fun r => if r = 0 then l 0 else mkScaled1Int (l r) (p r) (if r % 2 = 0 then false else ng)
      ∃ xs : List Nat, xs.length = 15 ∧ pk.2.1 = packBase B_E14 xs ∧
        (∀ i < 15, xs.getD i 0 ≤ 2 * M_E14 ∧ (xs.getD i 0 : Int) = (wE14.getD i 0 : Int) * cf i + (M_E14 : Int)) ∧
        pk.2.2.1 = ∑ r ∈ Finset.range 2, xs.getD r 0 ∧
        pk.2.2.2.1 = ∑ r ∈ Finset.range 3, xs.getD r 0 ∧
        pk.2.2.2.2.1 = ∑ r ∈ Finset.range 4, xs.getD r 0 ∧
        pk.2.2.2.2.2.1 = ∑ r ∈ Finset.range 5, xs.getD r 0 ∧
        pk.2.2.2.2.2.2.1 = ∑ r ∈ Finset.range 6, xs.getD r 0 ∧
        pk.2.2.2.2.2.2.2.1 = ∑ r ∈ Finset.range 7, xs.getD r 0 ∧
        pk.2.2.2.2.2.2.2.2.1 = ∑ r ∈ Finset.range 8, xs.getD r 0 ∧
        pk.2.2.2.2.2.2.2.2.2.1 = ∑ r ∈ Finset.range 9, xs.getD r 0 ∧
        pk.2.2.2.2.2.2.2.2.2.2.1 = ∑ r ∈ Finset.range 10, xs.getD r 0 ∧
        pk.2.2.2.2.2.2.2.2.2.2.2.1 = ∑ r ∈ Finset.range 11, xs.getD r 0 ∧
        pk.2.2.2.2.2.2.2.2.2.2.2.2.1 = ∑ r ∈ Finset.range 12, xs.getD r 0 ∧
        pk.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = ∑ r ∈ Finset.range 13, xs.getD r 0 ∧
        pk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = ∑ r ∈ Finset.range 14, xs.getD r 0 ∧
        pk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 = ∑ r ∈ Finset.range 15, xs.getD r 0 := by
    intro p ng l hb
    unfold pack1NatE14 at hb ⊢; dsimp only at hb ⊢
    obtain ⟨h0, hb⟩ := nat_add_eq0 hb; obtain ⟨h1, hb⟩ := nat_add_eq0 hb
    obtain ⟨h2, hb⟩ := nat_add_eq0 hb; obtain ⟨h3, hb⟩ := nat_add_eq0 hb
    obtain ⟨h4, hb⟩ := nat_add_eq0 hb; obtain ⟨h5, hb⟩ := nat_add_eq0 hb
    obtain ⟨h6, hb⟩ := nat_add_eq0 hb; obtain ⟨h7, hb⟩ := nat_add_eq0 hb
    obtain ⟨h8, hb⟩ := nat_add_eq0 hb; obtain ⟨h9, hb⟩ := nat_add_eq0 hb
    obtain ⟨h10, hb⟩ := nat_add_eq0 hb; obtain ⟨h11, hb⟩ := nat_add_eq0 hb
    obtain ⟨h12, hb⟩ := nat_add_eq0 hb; obtain ⟨h13, h14⟩ := nat_add_eq0 hb
    refine ⟨[(bias0E1Nat M_E14 87178291200 (l 0)).2, (biasScaledE1Nat M_E14 87178291200 (p 1) ng (l 1)).2,
      (biasScaledE1Nat M_E14 43589145600 (p 2) false (l 2)).2, (biasScaledE1Nat M_E14 14529715200 (p 3) ng (l 3)).2,
      (biasScaledE1Nat M_E14 3632428800 (p 4) false (l 4)).2, (biasScaledE1Nat M_E14 726485760 (p 5) ng (l 5)).2,
      (biasScaledE1Nat M_E14 121080960 (p 6) false (l 6)).2, (biasScaledE1Nat M_E14 17297280 (p 7) ng (l 7)).2,
      (biasScaledE1Nat M_E14 2162160 (p 8) false (l 8)).2, (biasScaledE1Nat M_E14 240240 (p 9) ng (l 9)).2,
      (biasScaledE1Nat M_E14 24024 (p 10) false (l 10)).2, (biasScaledE1Nat M_E14 2184 (p 11) ng (l 11)).2,
      (biasScaledE1Nat M_E14 182 (p 12) false (l 12)).2, (biasScaledE1Nat M_E14 14 (p 13) ng (l 13)).2,
      (biasScaledE1Nat M_E14 1 (p 14) false (l 14)).2], rfl, (packBase_horner14_s3 B_E14 ..).symm, ?_, ?_⟩
    · intro i hi
      interval_cases i <;> simp only [List.getD_cons_zero, List.getD_cons_succ, wE14]
      · exact ⟨(bias0E1Nat_spec h0).2, (bias0E1Nat_spec h0).1⟩
      · exact ⟨(biasScaledE1Nat_spec h1).2, (biasScaledE1Nat_spec h1).1⟩
      · exact ⟨(biasScaledE1Nat_spec h2).2, (biasScaledE1Nat_spec h2).1⟩
      · exact ⟨(biasScaledE1Nat_spec h3).2, (biasScaledE1Nat_spec h3).1⟩
      · exact ⟨(biasScaledE1Nat_spec h4).2, (biasScaledE1Nat_spec h4).1⟩
      · exact ⟨(biasScaledE1Nat_spec h5).2, (biasScaledE1Nat_spec h5).1⟩
      · exact ⟨(biasScaledE1Nat_spec h6).2, (biasScaledE1Nat_spec h6).1⟩
      · exact ⟨(biasScaledE1Nat_spec h7).2, (biasScaledE1Nat_spec h7).1⟩
      · exact ⟨(biasScaledE1Nat_spec h8).2, (biasScaledE1Nat_spec h8).1⟩
      · exact ⟨(biasScaledE1Nat_spec h9).2, (biasScaledE1Nat_spec h9).1⟩
      · exact ⟨(biasScaledE1Nat_spec h10).2, (biasScaledE1Nat_spec h10).1⟩
      · exact ⟨(biasScaledE1Nat_spec h11).2, (biasScaledE1Nat_spec h11).1⟩
      · exact ⟨(biasScaledE1Nat_spec h12).2, (biasScaledE1Nat_spec h12).1⟩
      · exact ⟨(biasScaledE1Nat_spec h13).2, (biasScaledE1Nat_spec h13).1⟩
      · exact ⟨(biasScaledE1Nat_spec h14).2, (biasScaledE1Nat_spec h14).1⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          List.getD_cons_zero, List.getD_cons_succ]; rfl)
  obtain ⟨as, hasLen, hpA, hasSpec, hsA1, hsA2, hsA3, hsA4, hsA5, hsA6, hsA7, hsA8, hsA9, hsA10, hsA11, hsA12, hsA13, hsA14⟩ := hPackSpec a negA lA hbadA
  obtain ⟨bs, hbsLen, hpB, hbsSpec, hsB1, hsB2, hsB3, hsB4, hsB5, hsB6, hsB7, hsB8, hsB9, hsB10, hsB11, hsB12, hsB13, hsB14⟩ := hPackSpec b negB lB hbadB
  have hstep : ∀ i < 14, ∀ sA sB,
      sA = ∑ r ∈ Finset.range (i + 2), as.getD r 0 → sB = ∑ s ∈ Finset.range (i + 2), bs.getD s 0 →
      |(S : ℝ) * ((1 / ((i + 1 : ℕ) : ℝ)) * ∑ r ∈ Finset.range (i + 2), ((Nat.choose (i + 1) r : ℕ) : ℝ) *
          (((cA r : ℝ) / S) * ((cB (i + 1 - r) : ℝ) / S))) -
        ((((e1NatStep M_E14 (Nat.mul (i + 2) M2_E14) (dE14.getD i 0)
          (Nat.mod (Nat.mul (packBase B_E14 as) (packBase B_E14 bs) / B_E14 ^ (i + 1)) B_E14) sA sB).1 : Int) -
          ((e1NatStep M_E14 (Nat.mul (i + 2) M2_E14) (dE14.getD i 0)
          (Nat.mod (Nat.mul (packBase B_E14 as) (packBase B_E14 bs) / B_E14 ^ (i + 1)) B_E14) sA sB).2 : Int) : Int) : ℝ)| ≤ 1 := by
    intro i hi sA sB hsA hsB
    rw [e1NatStep_eq]
    have hdi := Bool.and_eq_true _ _ |>.mp (hDall i (List.mem_range.mpr hi))
    rw [hM2]
    exact kron1Int_unbias_step hB hBnd hasLen hbsLen (by omega) (by omega)
      (fun r hr => (hasSpec r hr).1) (fun s hs => (hbsSpec s hs).1)
      (fun r hr => (hasSpec r (by omega)).2) (fun s hs => (hbsSpec s (by omega)).2)
      hsA hsB (of_decide_eq_true hdi.1)
      (fun r hr => beq_iff_eq.mp (List.all_eq_true.mp hdi.2 r (List.mem_range.mpr (by omega))))
  have ht1 := hstep 0 (by omega) _ _ hsA1 hsB1; have ht2 := hstep 1 (by omega) _ _ hsA2 hsB2
  have ht3 := hstep 2 (by omega) _ _ hsA3 hsB3; have ht4 := hstep 3 (by omega) _ _ hsA4 hsB4
  have ht5 := hstep 4 (by omega) _ _ hsA5 hsB5; have ht6 := hstep 5 (by omega) _ _ hsA6 hsB6
  have ht7 := hstep 6 (by omega) _ _ hsA7 hsB7; have ht8 := hstep 7 (by omega) _ _ hsA8 hsB8
  have ht9 := hstep 8 (by omega) _ _ hsA9 hsB9; have ht10 := hstep 9 (by omega) _ _ hsA10 hsB10
  have ht11 := hstep 10 (by omega) _ _ hsA11 hsB11; have ht12 := hstep 11 (by omega) _ _ hsA12 hsB12
  have ht13 := hstep 12 (by omega) _ _ hsA13 hsB13; have ht14 := hstep 13 (by omega) _ _ hsA14 hsB14
  rw [hpA, hpB]
  unfold unpack1IntE14; dsimp only
  set p0 := Nat.mul (packBase B_E14 as) (packBase B_E14 bs)
  have hdp : Nat.div p0 B_E14 = p0 / B_E14 ^ 1 := by change p0 / B_E14 = p0 / B_E14 ^ 1; rw [pow_one]
  have hd1 := div_pow_iter p0 B_E14
  simp only [hdp, hd1]
  set f : ℕ → ℝ := fun k => (S : ℝ) * ((1 / ((k + 1 : ℕ) : ℝ)) *
    ∑ r ∈ Finset.range (k + 2), ((Nat.choose (k + 1) r : ℕ) : ℝ) * (((cA r : ℝ) / S) * ((cB (k + 1 - r) : ℝ) / S)))
  have hsum : (S : ℝ) * (∑ k ∈ Finset.range 14, (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) *
      ∑ r ∈ Finset.range (k + 2), ((Nat.choose (k + 1) r : ℕ) : ℝ) * (((cA r : ℝ) / S) * ((cB (k + 1 - r) : ℝ) / S))) =
      (f 0 + f 2 + f 4 + f 6 + f 8 + f 10 + f 12) - (f 1 + f 3 + f 5 + f 7 + f 9 + f 11 + f 13) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, f]; ring
  rw [hsum]
  have hcomb : ∀ (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : ℝ)
      (t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 : Nat × Nat),
      |a0 - (((t0.1 : Int) - (t0.2 : Int) : Int) : ℝ)| ≤ 1 → |a1 - (((t1.1 : Int) - (t1.2 : Int) : Int) : ℝ)| ≤ 1 →
      |a2 - (((t2.1 : Int) - (t2.2 : Int) : Int) : ℝ)| ≤ 1 → |a3 - (((t3.1 : Int) - (t3.2 : Int) : Int) : ℝ)| ≤ 1 →
      |a4 - (((t4.1 : Int) - (t4.2 : Int) : Int) : ℝ)| ≤ 1 → |a5 - (((t5.1 : Int) - (t5.2 : Int) : Int) : ℝ)| ≤ 1 →
      |a6 - (((t6.1 : Int) - (t6.2 : Int) : Int) : ℝ)| ≤ 1 → |a7 - (((t7.1 : Int) - (t7.2 : Int) : Int) : ℝ)| ≤ 1 →
      |a8 - (((t8.1 : Int) - (t8.2 : Int) : Int) : ℝ)| ≤ 1 → |a9 - (((t9.1 : Int) - (t9.2 : Int) : Int) : ℝ)| ≤ 1 →
      |a10 - (((t10.1 : Int) - (t10.2 : Int) : Int) : ℝ)| ≤ 1 → |a11 - (((t11.1 : Int) - (t11.2 : Int) : Int) : ℝ)| ≤ 1 →
      |a12 - (((t12.1 : Int) - (t12.2 : Int) : Int) : ℝ)| ≤ 1 → |a13 - (((t13.1 : Int) - (t13.2 : Int) : Int) : ℝ)| ≤ 1 →
      |((a0 + a2 + a4 + a6 + a8 + a10 + a12) - (a1 + a3 + a5 + a7 + a9 + a11 + a13)) -
        ((Int.sub (Int.ofNat (Nat.add (Nat.add t0.1 (Nat.add t2.1 (Nat.add t4.1 (Nat.add t6.1 (Nat.add t8.1 (Nat.add t10.1 t12.1))))))
            (Nat.add t1.2 (Nat.add t3.2 (Nat.add t5.2 (Nat.add t7.2 (Nat.add t9.2 (Nat.add t11.2 t13.2))))))))
          (Int.ofNat (Nat.add (Nat.add t0.2 (Nat.add t2.2 (Nat.add t4.2 (Nat.add t6.2 (Nat.add t8.2 (Nat.add t10.2 t12.2))))))
            (Nat.add t1.1 (Nat.add t3.1 (Nat.add t5.1 (Nat.add t7.1 (Nat.add t9.1 (Nat.add t11.1 t13.1)))))))) : Int) : ℝ)| ≤ 14 := by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13
      e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13
    change |_ - ((((((t0.1 + (t2.1 + (t4.1 + (t6.1 + (t8.1 + (t10.1 + t12.1)))))) +
      (t1.2 + (t3.2 + (t5.2 + (t7.2 + (t9.2 + (t11.2 + t13.2)))))) : ℕ) : Int) -
      (((t0.2 + (t2.2 + (t4.2 + (t6.2 + (t8.2 + (t10.2 + t12.2)))))) +
      (t1.1 + (t3.1 + (t5.1 + (t7.1 + (t9.1 + (t11.1 + t13.1)))))) : ℕ) : Int) : Int) : ℝ))| ≤ 14
    push_cast at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 ⊢
    have h0 := abs_le.mp e0; have h1 := abs_le.mp e1; have h2 := abs_le.mp e2; have h3 := abs_le.mp e3
    have h4 := abs_le.mp e4; have h5 := abs_le.mp e5; have h6 := abs_le.mp e6; have h7 := abs_le.mp e7
    have h8 := abs_le.mp e8; have h9 := abs_le.mp e9; have h10 := abs_le.mp e10; have h11 := abs_le.mp e11
    have h12 := abs_le.mp e12; have h13 := abs_le.mp e13
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact hcomb (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) (f 8) (f 9) (f 10) (f 11) (f 12) (f 13)
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ ht1 ht2 ht3 ht4 ht5 ht6 ht7 ht8 ht9 ht10 ht11 ht12 ht13 ht14

theorem signed_pow_eq {x : ℝ} {neg : Bool} (hx : x = (if neg then -1 else 1) * |x|) (r : ℕ) :
    x ^ r = (if (if r % 2 = 0 then false else neg) then -1 else 1) * |x| ^ r := by
  rw [hx, mul_pow]
  rcases Nat.even_or_odd r with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · have hm : (t + t) % 2 = 0 := by omega
    simp only [hm, ↓reduceIte, Bool.false_eq_true]
    cases neg <;> simp [show t + t = 2 * t by omega, pow_mul]
  · have hm : (2 * t + 1) % 2 ≠ 0 := by omega
    simp only [hm, ↓reduceIte]
    cases neg <;> simp [pow_succ, pow_mul]

theorem step3_assemble {ad P CP tail eA eB : Nat} {dR mA0R mB0R blkE : ℝ}
    {mA0 mB0 : Iv} {X Y : ℕ → ℝ} {cA cB : ℕ → Int} {ser : Int}
    (hadPos : 0 < ad) (hAdBnd : ad < S * 2 ^ 128) (hdAbs : |dR| = (ad : ℝ) / S)
    (hmA0 : InIv mA0R mA0) (hmB0 : InIv mB0R mB0)
    (hAnalytic : (S : ℝ) * |blkE - (mA0R * mB0R * Real.log |dR| +
        ∑ k ∈ Finset.range P, (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) *
          ∑ r ∈ Finset.range (k + 2), ((Nat.choose (k + 1) r : ℕ) : ℝ) * (X r * Y (k + 1 - r)))| ≤ (tail : ℝ))
    (hCP : ∑ k ∈ Finset.Ico (1 : ℕ) (P + 1), (2 : ℝ) ^ k / (k : ℝ) ≤ (CP : ℝ))
    (heAB : Nat.mul eA eB ≤ S)
    (hX1 : ∀ r ≤ P, |X r| ≤ 1) (hY1 : ∀ s ≤ P, |Y s| ≤ 1)
    (hXe : ∀ r ≤ P, |(S : ℝ) * X r - (cA r : ℝ)| ≤ (eA : ℝ))
    (hYe : ∀ s ≤ P, |(S : ℝ) * Y s - (cB s : ℝ)| ≤ (eB : ℝ))
    (hSer : |(S : ℝ) * (∑ k ∈ Finset.range P, (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) *
        ∑ r ∈ Finset.range (k + 2), ((Nat.choose (k + 1) r : ℕ) : ℝ) *
          (((cA r : ℝ) / S) * ((cB (k + 1 - r) : ℝ) / S))) - (ser : ℝ)| ≤ (P : ℝ)) :
    InIv blkE (finishEnergy1Int ad mA0 mB0 ser (Nat.add tail (Nat.add (Nat.mul CP (Nat.add (Nat.add eA eB) 1)) P))) := by
  have hPert := energy1Int_perturb_bound P CP hCP heAB hX1 hY1 hXe hYe
  refine finishEnergy1Int_spec hadPos hAdBnd hdAbs hmA0 hmB0 ?_
  set serT : ℝ := ∑ k ∈ Finset.range P, (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) *
      ∑ r ∈ Finset.range (k + 2), ((Nat.choose (k + 1) r : ℕ) : ℝ) * (X r * Y (k + 1 - r))
  set serC : ℝ := ∑ k ∈ Finset.range P, (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) *
      ∑ r ∈ Finset.range (k + 2), ((Nat.choose (k + 1) r : ℕ) : ℝ) * (((cA r : ℝ) / S) * ((cB (k + 1 - r) : ℝ) / S))
  have hAn' : |(S : ℝ) * (blkE - mA0R * mB0R * Real.log |dR|) - (S : ℝ) * serT| ≤ (tail : ℝ) := by
    have : (S : ℝ) * (blkE - mA0R * mB0R * Real.log |dR|) - (S : ℝ) * serT =
        (S : ℝ) * (blkE - (mA0R * mB0R * Real.log |dR| + serT)) := by ring
    rw [this, abs_mul, abs_of_pos Sr_pos]; exact hAnalytic
  have hsplit : (S : ℝ) * (blkE - mA0R * mB0R * Real.log |dR|) - (ser : ℝ) =
      ((S : ℝ) * (blkE - mA0R * mB0R * Real.log |dR|) - (S : ℝ) * serT) +
      (((S : ℝ) * serT - (S : ℝ) * serC) + ((S : ℝ) * serC - (ser : ℝ))) := by ring
  rw [hsplit]
  have t1 := abs_add_le ((S : ℝ) * (blkE - mA0R * mB0R * Real.log |dR|) - (S : ℝ) * serT)
    (((S : ℝ) * serT - (S : ℝ) * serC) + ((S : ℝ) * serC - (ser : ℝ)))
  have t2 := abs_add_le ((S : ℝ) * serT - (S : ℝ) * serC) ((S : ℝ) * serC - (ser : ℝ))
  have hcast : ((Nat.add tail (Nat.add (Nat.mul CP (Nat.add (Nat.add eA eB) 1)) P) : ℕ) : ℝ) =
      (tail : ℝ) + ((Nat.mul CP (Nat.add (Nat.add eA eB) 1) : ℕ) : ℝ) + (P : ℝ) := by
    change ((tail + (Nat.mul CP (Nat.add (Nat.add eA eB) 1) + P) : ℕ) : ℝ) = _; push_cast; ring
  rw [hcast]; linarith

end Trace86.Fmm

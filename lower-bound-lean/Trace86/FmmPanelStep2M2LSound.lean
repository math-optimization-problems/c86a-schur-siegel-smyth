module

public import Trace86.FmmPanelStep2L2LSound
import Trace86.Cert.RightTailProof

@[expose] public section

open MeasureTheory Set Real AuxCore

namespace Trace86.Fmm

def m2lKNat2 : List Nat :=
  [10952848384, 17658870784, 17139952384, 17183497984, 17179506304, 17179909504, 17179864144,
   17179869904, 17179869064, 17179869208, 17179869178, 17179869186, 17179869183, 17179869185]

def m2lPBNat2 : List Nat :=
  [10952848384, 28611719168, 45751671552, 62935169536, 80114675840, 97294585344, 114474449488,
   131654319392, 148834188456, 166014057664, 183193926842, 200373796028, 217553665211, 234733534396]

def cBiasList2 : List Nat :=
  [35550004276928081853261890976440683055016799955111116800,
   32815388563318229403010976285945245896938584573948723200,
   33043273206119050440531885843486532326778435855712256000,
   33022556420409884891666348610982779014974813011915571200,
   33024628098980801446552902334233154346155175296295239680,
   33024397912472921829343285253872001531579579486919720960,
   33024426685786406781494487388917145633401528963091660800,
   33024422575313051788330029941053553618855536180781383680,
   33024423260391944287190772849030818954613201644499763200,
   33024423123376165787418624267435365887461668551756087296,
   33024423157630110412361661412834229154249551824942006272,
   33024423146212128870713982364367941398653590733880033280,
   33024423151921119641537821888601085276451571279411019776,
   33024423146212128870713982364367941398653590733880033280]

def dHalfList2 : List Nat :=
  [4817106796807684682987839155343132146631673118720000,
   344079056914834620213417082524509439045119508480000,
   26467619762679586170262852501885341465009192960000,
   2205634980223298847521904375157111788750766080000,
   200512270929390804320173125014282889886433280000,
   20051227092939080432017312501428288988643328000,
   2227914121437675603557479166825365443182592000,
   278489265179709450444684895853170680397824000,
   39784180739958492920669270836167240056832000,
   6630696789993082153444878472694540009472000,
   1326139357998616430688975694538908001894400,
   331534839499654107672243923634727000473600,
   110511613166551369224081307878242333491200,
   55255806583275684612040653939121166745600]

theorem step2_consts_ok :
    S = 2 * S_HALF ∧ 0 < S_HALF ∧ B_M2L_6 = B_M2L ^ 6 ∧ S16 = 16 * S ∧
    33024423146212128870713982364367941398653590733880033280 = 5784634180 * MA_M2L ∧
    packBase B_M2L m2lKNat2 = m2lPacked ∧
    0 < B_M2L ∧ 14 * ((2 * MA_M2L) * (2 * MB_M2L)) < B_M2L ∧
    MAMB_M2L = MA_M2L * MB_M2L ∧ m2lKNat2.length = 14 ∧
    (List.range 14).all (fun u =>
      decide (m2lKNat2.getD u 0 ≤ 2 * MB_M2L) &&
      ((m2lKNat2.getD u 0 : ℤ) - (MB_M2L : ℤ) == m2lK.getD u 0)) = true ∧
    (List.range 14).all (fun m =>
      (m2lPBNat2.getD m 0 == (List.range (m + 1)).foldl (fun a u => a + m2lKNat2.getD u 0) 0) &&
      (cBiasList2.getD m 0 + MA_M2L * m2lPBNat2.getD m 0 == (m + 1) * MAMB_M2L) &&
      (dHalfList2.getD m 0 == S_HALF * m2lDens.getD m 0) &&
      decide (0 < m2lDens.getD m 0) &&
      (List.range (m + 1)).all (fun t =>
        let j := 14 - m; let k := j + t
        (f14List.getD t 0 : ℤ) * m2lK.getD (m - t) 0 ==
          (-1 : ℤ) ^ (k - 1) * ((Nat.choose k j * (m2lDens.getD m 0 / k) : ℕ) : ℤ) &&
        (k * (m2lDens.getD m 0 / k) == m2lDens.getD m 0))) = true := by
  decide +kernel

theorem step2_err_sums_ok :
    (∑ j ∈ Finset.Ico 1 15, ∑ k ∈ Finset.Ico j 15, ((Nat.choose k j : ℕ) : ℝ) / (k : ℝ)) ≤ 2563 ∧
    (∑ j ∈ Finset.Ico 1 15, ((2 * j - 1 : ℕ) : ℝ) * ∑ k ∈ Finset.Ico j 15, ((Nat.choose k j : ℕ) : ℝ) / (k : ℝ)) ≤ 30204 ∧
    (∑ k ∈ Finset.Ico (1 : ℕ) 15, (1 : ℝ) / (k : ℝ)) ≤ 4 := by
  have h1 : (∑ j ∈ Finset.Ico 1 15, ∑ k ∈ Finset.Ico j 15, Nat.choose k j * (360360 / k)) ≤ 2563 * 360360 := by decide
  have h2 : (∑ j ∈ Finset.Ico 1 15, (2 * j - 1) * ∑ k ∈ Finset.Ico j 15, Nat.choose k j * (360360 / k)) ≤ 30204 * 360360 := by decide
  have h3 : (∑ k ∈ Finset.Ico 1 15, 360360 / k) ≤ 4 * 360360 := by decide
  have hd : ∀ k ∈ Finset.Ico 1 15, ((360360 / k : ℕ) : ℝ) = (360360 : ℝ) / (k : ℝ) := fun k hk => by
    have hk' := Finset.mem_Ico.mp hk
    have hk1 : 1 ≤ k := hk'.1; have hk2 : k < 15 := hk'.2
    have hdiv : k * (360360 / k) = 360360 := by interval_cases k <;> decide
    have hkPos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    rw [eq_div_iff hkPos.ne', mul_comm]; exact_mod_cast hdiv
  refine ⟨?_, ?_, ?_⟩
  · have h1R : (∑ j ∈ Finset.Ico 1 15, ∑ k ∈ Finset.Ico j 15, ((Nat.choose k j : ℕ) : ℝ) * ((360360 / k : ℕ) : ℝ)) ≤ 2563 * 360360 := by
      exact_mod_cast h1
    have hrew : ∑ j ∈ Finset.Ico 1 15, ∑ k ∈ Finset.Ico j 15, ((Nat.choose k j : ℕ) : ℝ) * ((360360 / k : ℕ) : ℝ) =
        360360 * ∑ j ∈ Finset.Ico 1 15, ∑ k ∈ Finset.Ico j 15, ((Nat.choose k j : ℕ) : ℝ) / (k : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk => ?_
      have hj' := Finset.mem_Ico.mp hj; have hk' := Finset.mem_Ico.mp hk
      rw [hd k (Finset.mem_Ico.mpr ⟨by omega, hk'.2⟩)]; ring
    rw [hrew] at h1R; linarith
  · have h2R : (∑ j ∈ Finset.Ico 1 15, ((2 * j - 1 : ℕ) : ℝ) * ∑ k ∈ Finset.Ico j 15, ((Nat.choose k j : ℕ) : ℝ) * ((360360 / k : ℕ) : ℝ)) ≤ 30204 * 360360 := by
      exact_mod_cast h2
    have hrew : ∑ j ∈ Finset.Ico 1 15, ((2 * j - 1 : ℕ) : ℝ) * ∑ k ∈ Finset.Ico j 15, ((Nat.choose k j : ℕ) : ℝ) * ((360360 / k : ℕ) : ℝ) =
        360360 * ∑ j ∈ Finset.Ico 1 15, ((2 * j - 1 : ℕ) : ℝ) * ∑ k ∈ Finset.Ico j 15, ((Nat.choose k j : ℕ) : ℝ) / (k : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj => ?_
      rw [← mul_assoc, mul_comm (360360 : ℝ), mul_assoc]; congr 1
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk => ?_
      have hj' := Finset.mem_Ico.mp hj; have hk' := Finset.mem_Ico.mp hk
      rw [hd k (Finset.mem_Ico.mpr ⟨by omega, hk'.2⟩)]; ring
    rw [hrew] at h2R; linarith
  · have h3R : (∑ k ∈ Finset.Ico (1 : ℕ) 15, ((360360 / k : ℕ) : ℝ)) ≤ 4 * 360360 := by exact_mod_cast h3
    have hrew : ∑ k ∈ Finset.Ico (1 : ℕ) 15, ((360360 / k : ℕ) : ℝ) = 360360 * ∑ k ∈ Finset.Ico (1 : ℕ) 15, (1 : ℝ) / (k : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk => by rw [hd k hk]; ring
    rw [hrew] at h3R; linarith

theorem abs_blockNormMoment_le_wHi {N : ℕ} {e G : ℕ → ℝ} {getKnot : Nat → Int} {getHeight getSlope : Nat → Iv}
    (hD : DataValid N e G getKnot getHeight getSlope) {B : NodeData} (hB : NodeValid N e G B) (r : ℕ) :
    |blockNormMoment e G B.1 B.2.1 ((B.2.2.1 : ℝ) / S) ((B.2.2.2.1 : ℝ) / S) r| ≤ (B.2.2.2.2.1 : ℝ) / S := by
  obtain ⟨he, hG, _, _, _, _, _, _⟩ := hD
  obtain ⟨_, hBhi, hBhPos, hBmL, hBmR, _, _, hBw, _⟩ := hB
  set mB : ℝ := (B.2.2.1 : ℝ) / S; set hB_r : ℝ := (B.2.2.2.1 : ℝ) / S
  have hhB0 : 0 < hB_r := div_pos (by exact_mod_cast hBhPos) Sr_pos
  unfold blockNormMoment
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hseg : ∀ k ∈ Finset.Ico B.1 B.2.1,
      |∫ x, ((x - mB) / hB_r) ^ r * pwPiece e G k x| ≤ ∫ x, pwPiece e G k x := by
    intro k hk
    have hk' := Finset.mem_Ico.mp hk
    have hkN : k < N := lt_of_lt_of_le hk'.2 hBhi
    have hpw : ∀ x, 0 ≤ pwPiece e G k x := fun x => pwPiece_nonneg (hG k hkN.le) (hG (k + 1) hkN) x
    have hint : Integrable (fun x => ((x - mB) / hB_r) ^ r * pwPiece e G k x) := by
      have mul_pw : (fun x => ((x - mB) / hB_r) ^ r * pwPiece e G k x) =
          Set.indicator (Set.Ico (e k) (e (k + 1))) (fun x => ((x - mB) / hB_r) ^ r * pwAff e G k x) := by
        funext x; unfold pwPiece pwAff
        by_cases hx : e k ≤ x ∧ x < e (k + 1)
        · rw [ite_eq_left hx, Set.indicator_of_mem (Set.mem_Ico.mpr hx)]
        · rw [ite_eq_right hx, Set.indicator_of_notMem (fun h' => hx (Set.mem_Ico.mp h')), mul_zero]
      rw [mul_pw]
      exact (integrable_indicator_iff measurableSet_Ico).mpr
        ((((continuous_id.sub continuous_const).div_const hB_r).pow r |>.mul (continuous_pwAff e G k)).integrableOn_Icc.mono_set Ico_subset_Icc_self)
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans (integral_mono hint.norm (integrable_pwPiece e G k) fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (hpw x)]
    by_cases hx : pwPiece e G k x = 0
    · rw [hx, mul_zero]
    · have hmem : e k ≤ x ∧ x < e (k + 1) := by by_contra hc; apply hx; unfold pwPiece; rw [ite_eq_right hc]
      have hlo_e := nodes_mono he hk'.1 hkN.le
      have hhi_e := nodes_mono he hk'.2 hBhi
      have hv : |(x - mB) / hB_r| ≤ 1 := by
        rw [abs_div, abs_of_pos hhB0, div_le_one hhB0, abs_le]; exact ⟨by linarith, by linarith⟩
      exact mul_le_of_le_one_left (hpw x) (pow_le_one₀ (abs_nonneg _) hv)
  have hsum := Finset.sum_le_sum hseg
  have hwLe : ∑ k ∈ Finset.Ico B.1 B.2.1, ∫ x, pwPiece e G k x ≤ (B.2.2.2.2.1 : ℝ) / S := by
    rw [le_div_iff₀ Sr_pos, mul_comm]; exact hBw
  exact hsum.trans hwLe

theorem nat_pow_lo_step {r : ℝ} {b1 bk : ℕ} {k : ℕ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hb1Lo : (b1 : ℝ) / S ≤ r) (hb1Hi : r - (b1 : ℝ) / S ≤ 1 / (S : ℝ))
    (hbkLo : (bk : ℝ) / S ≤ r ^ k) (hbkHi : r ^ k - (bk : ℝ) / S ≤ ((2 * k - 1 : ℕ) : ℝ) / (S : ℝ)) (hk : 1 ≤ k) :
    let bn := Nat.div (Nat.mul bk b1) S
    (bn : ℝ) / S ≤ r ^ (k + 1) ∧ r ^ (k + 1) - (bn : ℝ) / S ≤ ((2 * (k + 1) - 1 : ℕ) : ℝ) / (S : ℝ) := by
  intro bn
  have hdm := Nat.div_add_mod (bk * b1) S
  have hlt := Nat.mod_lt (bk * b1) S_pos
  have hbn_le : (bn : ℝ) * (S : ℝ) ≤ (bk : ℝ) * (b1 : ℝ) := by
    have : bn * S ≤ bk * b1 := by change ((bk * b1) / S) * S ≤ bk * b1; rw [Nat.mul_comm] at hdm; omega
    exact_mod_cast this
  have hbn_ge : (bk : ℝ) * (b1 : ℝ) - (S : ℝ) ≤ (bn : ℝ) * (S : ℝ) := by
    have : bk * b1 ≤ bn * S + S := by change bk * b1 ≤ ((bk * b1) / S) * S + S; rw [Nat.mul_comm] at hdm; omega
    have hR : (bk : ℝ) * (b1 : ℝ) ≤ (bn : ℝ) * (S : ℝ) + (S : ℝ) := by exact_mod_cast this
    linarith
  have hdiv_le : (bn : ℝ) / S ≤ ((bk : ℝ) / S) * ((b1 : ℝ) / S) := by
    rw [div_mul_div_comm, div_le_div_iff₀ Sr_pos (mul_pos Sr_pos Sr_pos)]; nlinarith [Sr_pos]
  have hdiv_ge : ((bk : ℝ) / S) * ((b1 : ℝ) / S) - (bn : ℝ) / S ≤ 1 / (S : ℝ) := by
    have h1 : ((bk : ℝ) * (b1 : ℝ) - (bn : ℝ) * (S : ℝ)) / ((S : ℝ) * (S : ℝ)) ≤ (S : ℝ) / ((S : ℝ) * (S : ℝ)) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hlhs : ((bk : ℝ) * (b1 : ℝ) - (bn : ℝ) * (S : ℝ)) / ((S : ℝ) * (S : ℝ)) = ((bk : ℝ) / S) * ((b1 : ℝ) / S) - (bn : ℝ) / S := by
      field_simp [Sr_pos.ne']
    have hrhs : (S : ℝ) / ((S : ℝ) * (S : ℝ)) = 1 / (S : ℝ) := by field_simp [Sr_pos.ne']
    rw [hlhs, hrhs] at h1; exact h1
  have hbk1 : (bk : ℝ) / S ≤ 1 := hbkLo.trans (pow_le_one₀ hr0 hr1)
  constructor
  · rw [pow_succ]; exact hdiv_le.trans (mul_le_mul hbkLo hb1Lo (by positivity) (pow_nonneg hr0 k))
  · have hsplit : r ^ (k + 1) - (bn : ℝ) / S =
        r * (r ^ k - (bk : ℝ) / S) + ((bk : ℝ) / S) * (r - (b1 : ℝ) / S) + (((bk : ℝ) / S) * ((b1 : ℝ) / S) - (bn : ℝ) / S) := by
      rw [pow_succ]; ring
    rw [hsplit]
    have t1 : r * (r ^ k - (bk : ℝ) / S) ≤ ((2 * k - 1 : ℕ) : ℝ) / (S : ℝ) := by
      have hnn : 0 ≤ r ^ k - (bk : ℝ) / S := by linarith
      exact (mul_le_of_le_one_left hnn hr1).trans hbkHi
    have t2 : ((bk : ℝ) / S) * (r - (b1 : ℝ) / S) ≤ 1 / (S : ℝ) := by
      have hnn : 0 ≤ r - (b1 : ℝ) / S := by linarith
      exact (mul_le_of_le_one_left hnn hbk1).trans hb1Hi
    have hcast : ((2 * (k + 1) - 1 : ℕ) : ℝ) = ((2 * k - 1 : ℕ) : ℝ) + 1 + 1 := by
      have : 2 * (k + 1) - 1 = (2 * k - 1) + 2 := by omega
      rw [this]; push_cast; ring
    rw [hcast, add_div, add_div]; linarith

theorem nat_div_lo_err {num den : ℕ} (hden : 0 < den) :
    let q := Nat.div (Nat.mul S num) den
    (q : ℝ) / S ≤ (num : ℝ) / (den : ℝ) ∧ (num : ℝ) / (den : ℝ) - (q : ℝ) / S ≤ 1 / (S : ℝ) := by
  intro q
  have hdenR : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
  have hdm := Nat.div_add_mod (S * num) den
  have hlt := Nat.mod_lt (S * num) hden
  have hle : (q : ℝ) * (den : ℝ) ≤ (S : ℝ) * (num : ℝ) := by
    have : q * den ≤ S * num := by change ((S * num) / den) * den ≤ S * num; rw [Nat.mul_comm] at hdm; omega
    exact_mod_cast this
  have hge : (S : ℝ) * (num : ℝ) ≤ (q : ℝ) * (den : ℝ) + (den : ℝ) := by
    have : S * num ≤ q * den + den := by change S * num ≤ ((S * num) / den) * den + den; rw [Nat.mul_comm] at hdm; omega
    exact_mod_cast this
  constructor
  · rw [div_le_div_iff₀ Sr_pos hdenR]; linarith
  · rw [show (num : ℝ) / (den : ℝ) - (q : ℝ) / S = ((S : ℝ) * (num : ℝ) - (q : ℝ) * (den : ℝ)) / ((S : ℝ) * (den : ℝ)) by
      field_simp [Sr_pos.ne', hdenR.ne']]
    rw [div_le_div_iff₀ (mul_pos Sr_pos hdenR) Sr_pos]; nlinarith [Sr_pos]

private lemma biasScaled0Int_spec {f : ℕ} {lo : Int}
    (hbad : (biasScaled0Int f lo).1 = 0) :
    (biasScaled0Int f lo).2 ≤ 2 * MA_M2L ∧
    (((biasScaled0Int f lo).2 : ℤ) - (MA_M2L : ℤ) : ℝ) = (f : ℝ) * (lo : ℝ) := by
  unfold biasScaled0Int at hbad ⊢
  cases lo with
  | ofNat n =>
    dsimp only at hbad ⊢
    have hle : f * n ≤ MA_M2L := by change f * n - MA_M2L = 0 at hbad; omega
    refine ⟨by change MA_M2L + f * n ≤ 2 * MA_M2L; omega, ?_⟩
    change (((MA_M2L + f * n : ℕ) : ℤ) - (MA_M2L : ℤ) : ℝ) = (f : ℝ) * (n : ℝ)
    push_cast; ring
  | negSucc n =>
    dsimp only at hbad ⊢
    have hle : f * (n + 1) ≤ MA_M2L := by change f * (n + 1) - MA_M2L = 0 at hbad; omega
    refine ⟨by change MA_M2L - f * (n + 1) ≤ 2 * MA_M2L; omega, ?_⟩
    rw [Int.cast_negSucc, Nat.cast_add, Nat.cast_one]
    change (((MA_M2L - f * (n + 1) : ℕ) : ℤ) - (MA_M2L : ℤ) : ℝ) = (f : ℝ) * -((n : ℝ) + 1)
    rw [Int.natCast_sub hle]; push_cast; ring

private lemma biasScaled1Int_spec {f bPow : ℕ} {neg : Bool} {lo : Int}
    (hbad : (biasScaled1Int f bPow neg lo).1 = 0) :
    (biasScaled1Int f bPow neg lo).2 ≤ 2 * MA_M2L ∧
    |(if neg then (-1 : ℝ) else 1) * ((f : ℝ) * ((bPow : ℝ) / S) * (lo : ℝ)) -
      (((biasScaled1Int f bPow neg lo).2 : ℤ) - (MA_M2L : ℤ) : ℝ)| ≤ 1 := by
  unfold biasScaled1Int at hbad ⊢
  have hdiv : ∀ m : ℕ, |((m : ℝ) / S) - ((Nat.div m S : ℕ) : ℝ)| ≤ 1 := fun m => by
    have hdm := Nat.div_add_mod m S
    have hlt := Nat.mod_lt m S_pos
    have hR : (m : ℝ) = (S : ℝ) * ((m / S : ℕ) : ℝ) + ((m % S : ℕ) : ℝ) := by exact_mod_cast hdm.symm
    have hltR : ((m % S : ℕ) : ℝ) ≤ (S : ℝ) := by exact_mod_cast hlt.le
    have hdiff : (m : ℝ) / S - ((m / S : ℕ) : ℝ) = ((m % S : ℕ) : ℝ) / S := by rw [hR]; field_simp [Sr_pos.ne']; ring
    change |(m : ℝ) / S - ((m / S : ℕ) : ℝ)| ≤ 1
    rw [hdiff, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) Sr_pos.le), div_le_one Sr_pos]; exact hltR
  cases lo with
  | ofNat n =>
    dsimp only at hbad ⊢
    set mag := Nat.div (Nat.mul (Nat.mul f bPow) n) S
    have hmag_err := hdiv (Nat.mul (Nat.mul f bPow) n)
    have hmag_eq : ((Nat.mul (Nat.mul f bPow) n : ℕ) : ℝ) / S = (f : ℝ) * ((bPow : ℝ) / S) * (n : ℝ) := by
      change ((f * bPow * n : ℕ) : ℝ) / S = _; push_cast; ring
    rw [hmag_eq] at hmag_err
    cases neg with
    | false =>
      dsimp only at hbad ⊢
      have hle : mag ≤ MA_M2L := by change mag - MA_M2L = 0 at hbad; omega
      refine ⟨by change MA_M2L + mag ≤ 2 * MA_M2L; omega, ?_⟩
      change |(1 : ℝ) * ((f : ℝ) * ((bPow : ℝ) / S) * (n : ℝ)) - (((MA_M2L + mag : ℕ) : ℤ) - (MA_M2L : ℤ) : ℝ)| ≤ 1
      push_cast; simpa only [one_mul, add_sub_cancel_left] using hmag_err
    | true =>
      dsimp only at hbad ⊢
      have hle : mag ≤ MA_M2L := by change mag - MA_M2L = 0 at hbad; omega
      refine ⟨by change MA_M2L - mag ≤ 2 * MA_M2L; omega, ?_⟩
      change |(-1 : ℝ) * ((f : ℝ) * ((bPow : ℝ) / S) * (n : ℝ)) - (((MA_M2L - mag : ℕ) : ℤ) - (MA_M2L : ℤ) : ℝ)| ≤ 1
      rw [Int.natCast_sub hle]; push_cast
      rw [show (-1 : ℝ) * ((f : ℝ) * ((bPow : ℝ) / S) * (n : ℝ)) - ((MA_M2L : ℝ) - (mag : ℝ) - (MA_M2L : ℝ)) =
        -(((f : ℝ) * ((bPow : ℝ) / S) * (n : ℝ)) - (mag : ℝ)) by ring, abs_neg]
      exact hmag_err
  | negSucc n =>
    dsimp only at hbad ⊢
    set mag := Nat.div (Nat.mul (Nat.mul f bPow) (Nat.add n 1)) S
    have hmag_err := hdiv (Nat.mul (Nat.mul f bPow) (Nat.add n 1))
    have hmag_eq : ((Nat.mul (Nat.mul f bPow) (Nat.add n 1) : ℕ) : ℝ) / S = (f : ℝ) * ((bPow : ℝ) / S) * ((n : ℝ) + 1) := by
      change ((f * bPow * (n + 1) : ℕ) : ℝ) / S = _; push_cast; ring
    rw [hmag_eq] at hmag_err
    cases neg with
    | false =>
      dsimp only at hbad ⊢
      have hle : mag ≤ MA_M2L := by change mag - MA_M2L = 0 at hbad; omega
      refine ⟨by change MA_M2L - mag ≤ 2 * MA_M2L; omega, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_negSucc, Nat.cast_add, Nat.cast_one]
      change |(1 : ℝ) * ((f : ℝ) * ((bPow : ℝ) / S) * (-((n : ℝ) + 1))) - (((MA_M2L - mag : ℕ) : ℤ) - (MA_M2L : ℤ) : ℝ)| ≤ 1
      rw [Int.natCast_sub hle]; push_cast
      rw [show (1 : ℝ) * ((f : ℝ) * ((bPow : ℝ) / S) * (-((n : ℝ) + 1))) - ((MA_M2L : ℝ) - (mag : ℝ) - (MA_M2L : ℝ)) =
        -(((f : ℝ) * ((bPow : ℝ) / S) * ((n : ℝ) + 1)) - (mag : ℝ)) by ring, abs_neg]
      exact hmag_err
    | true =>
      dsimp only at hbad ⊢
      have hle : mag ≤ MA_M2L := by change mag - MA_M2L = 0 at hbad; omega
      refine ⟨by change MA_M2L + mag ≤ 2 * MA_M2L; omega, ?_⟩
      simp only [↓reduceIte, Int.cast_negSucc, Nat.cast_add, Nat.cast_one]
      change |(-1 : ℝ) * ((f : ℝ) * ((bPow : ℝ) / S) * (-((n : ℝ) + 1))) - (((MA_M2L + mag : ℕ) : ℤ) - (MA_M2L : ℤ) : ℝ)| ≤ 1
      push_cast
      rw [show (-1 : ℝ) * ((f : ℝ) * ((bPow : ℝ) / S) * (-((n : ℝ) + 1))) - ((MA_M2L : ℝ) + (mag : ℝ) - (MA_M2L : ℝ)) =
        ((f : ℝ) * ((bPow : ℝ) / S) * ((n : ℝ) + 1)) - (mag : ℝ) by ring]
      exact hmag_err

theorem m2lStep1Int_spec {limb sA cBias aPow den : ℕ} {negTerm : Bool} (hden : 0 < den) :
    |(if negTerm then (-1 : ℝ) else 1) * ((aPow : ℝ) * (((limb : ℝ) + (cBias : ℝ)) - (MB_M2L : ℝ) * (sA : ℝ)) / (den : ℝ)) -
      (m2lStep1Int limb sA cBias aPow den negTerm : ℝ)| ≤ 1 := by
  have hdenR : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
  have hnegC : ∀ m : ℕ, ((Int.negOfNat m : ℤ) : ℝ) = -(m : ℝ) := fun m => by cases m <;> simp [Int.negOfNat]
  have hdiv : ∀ m : ℕ, |(m : ℝ) / (den : ℝ) - ((Nat.div m den : ℕ) : ℝ)| ≤ 1 := fun m => by
    have hdm := Nat.div_add_mod m den; have hlt := Nat.mod_lt m hden
    have hR : (m : ℝ) = (den : ℝ) * ((m / den : ℕ) : ℝ) + ((m % den : ℕ) : ℝ) := by exact_mod_cast hdm.symm
    have hdiff : (m : ℝ) / (den : ℝ) - ((m / den : ℕ) : ℝ) = ((m % den : ℕ) : ℝ) / (den : ℝ) := by
      rw [hR]; field_simp [hdenR.ne']; ring
    change |(m : ℝ) / (den : ℝ) - ((m / den : ℕ) : ℝ)| ≤ 1
    rw [hdiff, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hdenR.le), div_le_one hdenR]; exact_mod_cast hlt.le
  unfold m2lStep1Int; dsimp only
  set pos := Nat.add limb cBias; set neg := Nat.mul MB_M2L sA
  have hposR : (pos : ℝ) = (limb : ℝ) + (cBias : ℝ) := by change ((limb + cBias : ℕ) : ℝ) = _; push_cast; rfl
  have hnegR : (neg : ℝ) = (MB_M2L : ℝ) * (sA : ℝ) := by change ((MB_M2L * sA : ℕ) : ℝ) = _; push_cast; rfl
  rw [← hposR, ← hnegR]
  cases hle : Nat.ble neg pos with
  | true =>
    have hleN : neg ≤ pos := Nat.le_of_ble_eq_true hle
    have hsubR : ((Nat.sub pos neg : ℕ) : ℝ) = (pos : ℝ) - (neg : ℝ) := by
      change ((pos - neg : ℕ) : ℝ) = _; exact Nat.cast_sub hleN
    have hd := hdiv (Nat.mul aPow (Nat.sub pos neg))
    have hnum : ((Nat.mul aPow (Nat.sub pos neg) : ℕ) : ℝ) = (aPow : ℝ) * ((pos : ℝ) - (neg : ℝ)) := by
      change ((aPow * Nat.sub pos neg : ℕ) : ℝ) = _; rw [Nat.cast_mul, hsubR]
    rw [hnum] at hd
    cases negTerm with
    | false => simpa only [Bool.false_eq_true, ↓reduceIte, one_mul, Int.ofNat_eq_natCast, Int.cast_natCast] using hd
    | true =>
      simp only [↓reduceIte]; rw [hnegC]
      rw [show (-1 : ℝ) * ((aPow : ℝ) * ((pos : ℝ) - (neg : ℝ)) / (den : ℝ)) - -((Nat.div (Nat.mul aPow (Nat.sub pos neg)) den : ℕ) : ℝ) =
        -((aPow : ℝ) * ((pos : ℝ) - (neg : ℝ)) / (den : ℝ) - ((Nat.div (Nat.mul aPow (Nat.sub pos neg)) den : ℕ) : ℝ)) by ring, abs_neg]
      exact hd
  | false =>
    have hltN : pos < neg := by
      by_contra hc; have ht := Nat.ble_eq.mpr (show neg ≤ pos by omega); rw [ht] at hle; cases hle
    have hsubR : ((Nat.sub neg pos : ℕ) : ℝ) = (neg : ℝ) - (pos : ℝ) := by
      change ((neg - pos : ℕ) : ℝ) = _; exact Nat.cast_sub hltN.le
    have hd := hdiv (Nat.mul aPow (Nat.sub neg pos))
    have hnum : ((Nat.mul aPow (Nat.sub neg pos) : ℕ) : ℝ) = (aPow : ℝ) * ((neg : ℝ) - (pos : ℝ)) := by
      change ((aPow * Nat.sub neg pos : ℕ) : ℝ) = _; rw [Nat.cast_mul, hsubR]
    rw [hnum] at hd
    cases negTerm with
    | true =>
      simp only [↓reduceIte, Int.ofNat_eq_natCast, Int.cast_natCast]
      rw [show (-1 : ℝ) * ((aPow : ℝ) * ((pos : ℝ) - (neg : ℝ)) / (den : ℝ)) = (aPow : ℝ) * ((neg : ℝ) - (pos : ℝ)) / (den : ℝ) by ring]
      exact hd
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]; rw [hnegC]
      rw [show (1 : ℝ) * ((aPow : ℝ) * ((pos : ℝ) - (neg : ℝ)) / (den : ℝ)) - -((Nat.div (Nat.mul aPow (Nat.sub neg pos)) den : ℕ) : ℝ) =
        -((aPow : ℝ) * ((neg : ℝ) - (pos : ℝ)) / (den : ℝ) - ((Nat.div (Nat.mul aPow (Nat.sub neg pos)) den : ℕ) : ℝ)) by ring, abs_neg]
      exact hd

theorem panelTail9Nat_bound {wBN rhoHi : ℕ} {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρHi : ρ ≤ (rhoHi : ℝ) / (S : ℝ)) (hrhoLt : rhoHi < S) :
    (S : ℝ) * (((wBN : ℝ) / S) * (ρ ^ 9 / (((9 : ℕ) : ℝ) * (1 - ρ)))) ≤
      (panelTail9Nat wBN rhoHi : ℝ) := by
  delta panelTail9Nat
  rw [Nat.ble_eq.mpr hrhoLt.le]; dsimp only
  let rp2 := Nat.div (Nat.add (Nat.mul rhoHi rhoHi) Sm1) S
  let rp3 := Nat.div (Nat.add (Nat.mul rp2 rhoHi) Sm1) S
  let rp6 := Nat.div (Nat.add (Nat.mul rp3 rp3) Sm1) S
  let rp9 := Nat.div (Nat.add (Nat.mul rp6 rp3) Sm1) S
  have hrp2 : ρ ^ 2 ≤ (rp2 : ℝ) / S := by rw [pow_two]; exact nat_pow_mul_hi hρ0 hρ0 hρHi hρHi
  have hrp3 : ρ ^ 3 ≤ (rp3 : ℝ) / S := by rw [pow_succ]; exact nat_pow_mul_hi (pow_nonneg hρ0 2) hρ0 hrp2 hρHi
  have hrp6 : ρ ^ 6 ≤ (rp6 : ℝ) / S := by rw [show (6 : ℕ) = 3 + 3 from rfl, pow_add]; exact nat_pow_mul_hi (pow_nonneg hρ0 3) (pow_nonneg hρ0 3) hrp3 hrp3
  have hrp9 : ρ ^ 9 ≤ (rp9 : ℝ) / S := by rw [show (9 : ℕ) = 6 + 3 from rfl, pow_add]; exact nat_pow_mul_hi (pow_nonneg hρ0 6) (pow_nonneg hρ0 3) hrp6 hrp3
  let wr := Nat.div (Nat.add (Nat.mul wBN rp9) Sm1) S
  let tDen := Nat.mul 9 (Nat.sub S rhoHi)
  let tail := Nat.div (Nat.add (Nat.mul wr S) (Nat.sub tDen 1)) tDen
  have hwr : ((wBN : ℝ) / S) * ρ ^ 9 ≤ (wr : ℝ) / S :=
    nat_pow_mul_hi (div_nonneg (Nat.cast_nonneg _) Sr_pos.le) (pow_nonneg hρ0 9) le_rfl hrp9
  have h1mPos : 0 < Nat.sub S rhoHi := by change 0 < S - rhoHi; omega
  have htDenPos : 0 < tDen := Nat.mul_pos (by omega) h1mPos
  have htDenR : (0 : ℝ) < (tDen : ℝ) := by exact_mod_cast htDenPos
  have h1mCast : ((Nat.sub S rhoHi : ℕ) : ℝ) = (S : ℝ) - (rhoHi : ℝ) := by
    change ((S - rhoHi : ℕ) : ℝ) = _; rw [Nat.cast_sub hrhoLt.le]
  have h1mLe : (S : ℝ) - (rhoHi : ℝ) ≤ (S : ℝ) * (1 - ρ) := by
    have := (le_div_iff₀ Sr_pos).mp hρHi; linarith
  have h1mRPos : (0 : ℝ) < (S : ℝ) - (rhoHi : ℝ) := by rw [← h1mCast]; exact_mod_cast h1mPos
  have htDenLe : (tDen : ℝ) ≤ (9 : ℝ) * ((S : ℝ) * (1 - ρ)) := by
    change ((9 * Nat.sub S rhoHi : ℕ) : ℝ) ≤ _; rw [Nat.cast_mul, h1mCast]
    exact mul_le_mul_of_nonneg_left h1mLe (by positivity)
  have hceil : ((wr * S : ℕ) : ℝ) ≤ (tail : ℝ) * (tDen : ℝ) := by
    exact_mod_cast (show wr * S ≤ tail * tDen by
      change wr * S ≤ ((wr * S + (tDen - 1)) / tDen) * tDen
      have hdm := Nat.div_add_mod (wr * S + (tDen - 1)) tDen
      have hlt := Nat.mod_lt (wr * S + (tDen - 1)) htDenPos
      rw [Nat.mul_comm] at hdm; omega)
  have h1mρPos : 0 < 1 - ρ := by
    have : (0 : ℝ) < (S : ℝ) * (1 - ρ) := lt_of_lt_of_le h1mRPos h1mLe; nlinarith [Sr_pos]
  have hStep1 : (S : ℝ) * (((wBN : ℝ) / S) * (ρ ^ 9 / (((9 : ℕ) : ℝ) * (1 - ρ)))) ≤
      ((wr : ℝ) * (S : ℝ)) / (tDen : ℝ) := by
    have hlhs : (S : ℝ) * (((wBN : ℝ) / S) * (ρ ^ 9 / (((9 : ℕ) : ℝ) * (1 - ρ)))) =
        (((wBN : ℝ) / S) * ρ ^ 9 * (S : ℝ)) * (S : ℝ) / ((9 : ℝ) * ((S : ℝ) * (1 - ρ))) := by
      push_cast; field_simp [Sr_pos.ne', h1mρPos.ne']
    rw [hlhs]
    have hnum : ((wBN : ℝ) / S) * ρ ^ 9 * (S : ℝ) ≤ (wr : ℝ) := (le_div_iff₀ Sr_pos).mp hwr
    exact div_le_div₀ (mul_nonneg (Nat.cast_nonneg wr) Sr_pos.le)
      (mul_le_mul_of_nonneg_right hnum Sr_pos.le) htDenR htDenLe
  exact hStep1.trans ((div_le_iff₀ htDenR).mpr (by push_cast at hceil; linarith))

theorem foldl_range_add_eq_sum2 (f : ℕ → ℕ) :
    ∀ n a : ℕ, (List.range n).foldl (fun acc u => acc + f u) a = a + ∑ u ∈ Finset.range n, f u
  | 0, a => by simp
  | n + 1, a => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        foldl_range_add_eq_sum2 f n a, Finset.sum_range_succ]; omega

private lemma natConvCoeff_le_mul2 {as bs : List ℕ} {n MA MB k : ℕ}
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

theorem packBase_mul_extract2 {B n MA MB : ℕ} {as bs : List ℕ}
    (hB : 0 < B) (hBound : n * (MA * MB) < B)
    (ha : as.length = n) (hb : bs.length = n)
    (haM : ∀ i < n, as.getD i 0 ≤ MA) (hbM : ∀ j < n, bs.getD j 0 ≤ MB)
    {k : ℕ} (hk : k < n) :
    ((Nat.mul (packBase B as) (packBase B bs)) / B ^ k) % B = natConvCoeff as bs k := by
  change ((packBase B as * packBase B bs) / B ^ k) % B = _
  rw [packBase_mul_eq]
  exact radix_extract hB (fun m _ => lt_of_le_of_lt (natConvCoeff_le_mul2 ha hb haM hbM) hBound) (by omega)

private lemma nat_add_zero2 {a b : ℕ} (h : Nat.add a b = 0) : a = 0 ∧ b = 0 := by
  change a + b = 0 at h; omega

private lemma moment_approx_err {k fk bPow wBN : ℕ} {β M : ℝ} {negB : Bool} {lo hi : Int}
    (hk : k ≤ 14) (hfk : 1 ≤ fk) (hM : InIv M (lo, hi)) (hMabs : |M| ≤ (wBN : ℝ) / S)
    (hβ0 : 0 ≤ |β|) (hβ1 : |β| ≤ 1)
    (hbSign : β = (if negB then -1 else 1) * |β|)
    (hbLo : (bPow : ℝ) / S ≤ |β| ^ k)
    (hbHi : |β| ^ k - (bPow : ℝ) / S ≤ ((2 * k : ℕ) : ℝ) / (S : ℝ))
    {q : ℕ} (hq : |(if (k % 2 == 1 && negB) then (-1 : ℝ) else 1) * ((fk : ℝ) * ((bPow : ℝ) / S) * (lo : ℝ)) - ((q : ℤ) - (MA_M2L : ℤ) : ℝ)| ≤ 1)
    {sumW : Int} (hsw : (hi : ℝ) - (lo : ℝ) ≤ (sumW : ℝ)) :
    let wBNc := Nat.div (Nat.add wBN Sm1) S
    let eM : ℝ := (sumW : ℝ) + 28 * (wBNc : ℝ) + 1
    |(S : ℝ) * ((fk : ℝ) * (β ^ k * M)) - ((q : ℤ) - (MA_M2L : ℤ) : ℝ)| ≤ (fk : ℝ) * eM := by
  intro wBNc eM
  have hS_pos := Sr_pos
  have hwBN_le : (wBN : ℝ) / S ≤ (wBNc : ℝ) := by
    have hdm := Nat.div_add_mod (wBN + Sm1) S
    have hlt := Nat.mod_lt (wBN + Sm1) S_pos
    have hSm1 : Sm1 + 1 = S := by decide
    have hle : wBN ≤ wBNc * S := by
      change wBN ≤ ((wBN + Sm1) / S) * S; rw [Nat.mul_comm] at hdm; omega
    rw [div_le_iff₀ hS_pos]; exact_mod_cast hle
  have hsgnPow : β ^ k = (if (k % 2 == 1 && negB) then (-1 : ℝ) else 1) * |β| ^ k := by
    rw [hbSign, mul_pow]
    cases negB with
    | false => simp
    | true =>
      by_cases hodd : k % 2 = 1
      · obtain ⟨t, ht⟩ : ∃ t, k = 2 * t + 1 := ⟨k / 2, by omega⟩
        simp only [ht, show (2 * t + 1) % 2 = 1 by omega, beq_self_eq_true, Bool.and_self, ↓reduceIte, pow_succ, pow_mul]; norm_num
      · obtain ⟨t, ht⟩ : ∃ t, k = 2 * t := ⟨k / 2, by omega⟩
        simp only [ht, show ((2 * t) % 2 == 1) = false by simp, Bool.false_and, Bool.false_eq_true, ↓reduceIte, pow_mul]; norm_num
  have hsign1 : |(if (k % 2 == 1 && negB) then (-1 : ℝ) else 1)| = 1 := by
    cases (k % 2 == 1 && negB) <;> simp
  have hSM_err : 0 ≤ (S : ℝ) * M - (lo : ℝ) ∧ (S : ℝ) * M - (lo : ℝ) ≤ (hi : ℝ) - (lo : ℝ) := by
    rcases hM with ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  have hbPow1 : (bPow : ℝ) / S ≤ 1 := hbLo.trans (pow_le_one₀ hβ0 hβ1)
  have hcore : |(S : ℝ) * (β ^ k * M) - (if (k % 2 == 1 && negB) then (-1 : ℝ) else 1) * ((bPow : ℝ) / S * (lo : ℝ))| ≤
      (sumW : ℝ) + 28 * (wBNc : ℝ) := by
    have hrew : (S : ℝ) * (β ^ k * M) - (if (k % 2 == 1 && negB) then (-1 : ℝ) else 1) * ((bPow : ℝ) / S * (lo : ℝ)) =
        (if (k % 2 == 1 && negB) then (-1 : ℝ) else 1) *
          ((|β| ^ k - (bPow : ℝ) / S) * ((S : ℝ) * M) + ((bPow : ℝ) / S) * ((S : ℝ) * M - (lo : ℝ))) := by
      rw [hsgnPow]; ring
    rw [hrew, abs_mul, hsign1, one_mul]
    have t1 : |(|β| ^ k - (bPow : ℝ) / S) * ((S : ℝ) * M)| ≤ 28 * (wBNc : ℝ) := by
      rw [abs_mul, abs_of_nonneg (by linarith), abs_mul, abs_of_pos hS_pos]
      have h1 : (|β| ^ k - (bPow : ℝ) / S) * ((S : ℝ) * |M|) ≤ (((2 * k : ℕ) : ℝ) / S) * ((S : ℝ) * ((wBN : ℝ) / S)) :=
        mul_le_mul hbHi (mul_le_mul_of_nonneg_left hMabs hS_pos.le) (by positivity) (by positivity)
      have h2 : (((2 * k : ℕ) : ℝ) / S) * ((S : ℝ) * ((wBN : ℝ) / S)) = ((2 * k : ℕ) : ℝ) * ((wBN : ℝ) / S) := by
        field_simp [hS_pos.ne']
      have h3 : ((2 * k : ℕ) : ℝ) ≤ 28 := by exact_mod_cast (show 2 * k ≤ 28 by omega)
      rw [h2] at h1
      exact h1.trans (mul_le_mul h3 hwBN_le (by positivity) (by norm_num))
    have t2 : |((bPow : ℝ) / S) * ((S : ℝ) * M - (lo : ℝ))| ≤ (sumW : ℝ) := by
      rw [abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg hSM_err.1]
      exact (mul_le_of_le_one_left hSM_err.1 hbPow1).trans (hSM_err.2.trans hsw)
    exact (abs_add_le _ _).trans (by linarith)
  have htri := abs_sub_le ((S : ℝ) * ((fk : ℝ) * (β ^ k * M)))
    ((if (k % 2 == 1 && negB) then (-1 : ℝ) else 1) * ((fk : ℝ) * ((bPow : ℝ) / S) * (lo : ℝ)))
    (((q : ℤ) - (MA_M2L : ℤ) : ℝ))
  have hfk_eq : (S : ℝ) * ((fk : ℝ) * (β ^ k * M)) -
      (if (k % 2 == 1 && negB) then (-1 : ℝ) else 1) * ((fk : ℝ) * ((bPow : ℝ) / S) * (lo : ℝ)) =
      (fk : ℝ) * ((S : ℝ) * (β ^ k * M) - (if (k % 2 == 1 && negB) then (-1 : ℝ) else 1) * ((bPow : ℝ) / S * (lo : ℝ))) := by ring
  have hfkAbs : |(fk : ℝ)| = (fk : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
  rw [hfk_eq, abs_mul, hfkAbs] at htri
  have h1le : (1 : ℝ) ≤ (fk : ℝ) := by exact_mod_cast hfk
  have hmul := mul_le_mul_of_nonneg_left hcore (Nat.cast_nonneg (α := ℝ) fk)
  dsimp only [eM]; linarith

private lemma abs_sum14_le (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : ℝ) :
    |x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9 + x10 + x11 + x12 + x13 + x14| ≤
    |x1| + |x2| + |x3| + |x4| + |x5| + |x6| + |x7| + |x8| + |x9| + |x10| + |x11| + |x12| + |x13| + |x14| := by
  have h1 := abs_add_le (x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9 + x10 + x11 + x12 + x13) x14
  have h2 := abs_add_le (x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9 + x10 + x11 + x12) x13
  have h3 := abs_add_le (x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9 + x10 + x11) x12
  have h4 := abs_add_le (x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9 + x10) x11
  have h5 := abs_add_le (x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9) x10
  have h6 := abs_add_le (x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8) x9
  have h7 := abs_add_le (x1 + x2 + x3 + x4 + x5 + x6 + x7) x8
  have h8 := abs_add_le (x1 + x2 + x3 + x4 + x5 + x6) x7
  have h9 := abs_add_le (x1 + x2 + x3 + x4 + x5) x6
  have h10 := abs_add_le (x1 + x2 + x3 + x4) x5
  have h11 := abs_add_le (x1 + x2 + x3) x4
  have h12 := abs_add_le (x1 + x2) x3
  have h13 := abs_add_le x1 x2
  linarith only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]

private lemma divSInt_err {pos neg den : ℕ} (hden : 0 < den) :
    |((pos : ℝ) - (neg : ℝ)) / (den : ℝ) - (divSInt pos neg den : ℝ)| ≤ 1 := by
  have hdenR : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
  have hnegC : ∀ m : ℕ, ((Int.negOfNat m : ℤ) : ℝ) = -(m : ℝ) := fun m => by cases m <;> simp [Int.negOfNat]
  have hdiv : ∀ m : ℕ, |(m : ℝ) / (den : ℝ) - ((Nat.div m den : ℕ) : ℝ)| ≤ 1 := fun m => by
    have hdm := Nat.div_add_mod m den; have hlt := Nat.mod_lt m hden
    have hR : (m : ℝ) = (den : ℝ) * ((m / den : ℕ) : ℝ) + ((m % den : ℕ) : ℝ) := by exact_mod_cast hdm.symm
    have hdiff : (m : ℝ) / (den : ℝ) - ((m / den : ℕ) : ℝ) = ((m % den : ℕ) : ℝ) / (den : ℝ) := by
      rw [hR]; field_simp [hdenR.ne']; ring
    change |(m : ℝ) / (den : ℝ) - ((m / den : ℕ) : ℝ)| ≤ 1
    rw [hdiff, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hdenR.le), div_le_one hdenR]; exact_mod_cast hlt.le
  unfold divSInt
  cases hle : Nat.ble neg pos with
  | true =>
    have hleN : neg ≤ pos := Nat.le_of_ble_eq_true hle
    have hs : ((Nat.sub pos neg : ℕ) : ℝ) = (pos : ℝ) - (neg : ℝ) := by
      change ((pos - neg : ℕ) : ℝ) = _; exact Nat.cast_sub hleN
    have hd := hdiv (Nat.sub pos neg); rw [hs] at hd
    simpa only [Int.ofNat_eq_natCast, Int.cast_natCast] using hd
  | false =>
    have hltN : pos < neg := by
      by_contra hc; have ht := Nat.ble_eq.mpr (show neg ≤ pos by omega); rw [ht] at hle; cases hle
    have hs : ((Nat.sub neg pos : ℕ) : ℝ) = (neg : ℝ) - (pos : ℝ) := by
      change ((neg - pos : ℕ) : ℝ) = _; exact Nat.cast_sub hltN.le
    have hd := hdiv (Nat.sub neg pos); rw [hs] at hd
    rw [hnegC]
    rw [show ((pos : ℝ) - (neg : ℝ)) / (den : ℝ) - -((Nat.div (Nat.sub neg pos) den : ℕ) : ℝ) =
      -(((neg : ℝ) - (pos : ℝ)) / (den : ℝ) - ((Nat.div (Nat.sub neg pos) den : ℕ) : ℝ)) by ring, abs_neg]
    exact hd

private lemma pack14_c0Ser_err {β eM : ℝ} {fM : ℕ → ℝ}
    {q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 : ℕ}
    (heM0 : 0 ≤ eM)
    (he1 : |(S : ℝ) * ((87178291200 : ℝ) * (β ^ 1 * fM 1)) - ((q1 : ℤ) - (MA_M2L : ℤ) : ℝ)| ≤ (87178291200 : ℝ) * eM)
    (he2 : |(S : ℝ) * ((43589145600 : ℝ) * (β ^ 2 * fM 2)) - ((q2 : ℤ) - (MA_M2L : ℤ) : ℝ)| ≤ (43589145600 : ℝ) * eM)
    (he3 : |(S : ℝ) * ((14529715200 : ℝ) * (β ^ 3 * fM 3)) - ((q3 : ℤ) - (MA_M2L : ℤ) : ℝ)| ≤ (14529715200 : ℝ) * eM)
    (he4 : |(S : ℝ) * ((3632428800 : ℝ) * (β ^ 4 * fM 4)) - ((q4 : ℤ) - (MA_M2L : ℤ) : ℝ)| ≤ (3632428800 : ℝ) * eM)
    (he5 : |(S : ℝ) * ((726485760 : ℝ) * (β ^ 5 * fM 5)) - ((q5 : ℤ) - (MA_M2L : ℤ) : ℝ)| ≤ (726485760 : ℝ) * eM)
    (he6 : |(S : ℝ) * ((121080960 : ℝ) * (β ^ 6 * fM 6)) - ((q6 : ℤ) - (MA_M2L : ℤ) : ℝ)| ≤ (121080960 : ℝ) * eM)
    (he7 : |(S : ℝ) * ((17297280 : ℝ) * (β ^ 7 * fM 7)) - ((q7 : ℤ) - (MA_M2L : ℤ) : ℝ)| ≤ (17297280 : ℝ) * eM)
    (he8 : |(S : ℝ) * ((2162160 : ℝ) * (β ^ 8 * fM 8)) - ((q8 : ℤ) - (MA_M2L : ℤ) : ℝ)| ≤ (2162160 : ℝ) * eM)
    (he9 : |(S : ℝ) * ((240240 : ℝ) * (β ^ 9 * fM 9)) - ((q9 : ℤ) - (MA_M2L : ℤ) : ℝ)| ≤ (240240 : ℝ) * eM)
    (he10 : |(S : ℝ) * ((24024 : ℝ) * (β ^ 10 * fM 10)) - ((q10 : ℤ) - (MA_M2L : ℤ) : ℝ)| ≤ (24024 : ℝ) * eM)
    (he11 : |(S : ℝ) * ((2184 : ℝ) * (β ^ 11 * fM 11)) - ((q11 : ℤ) - (MA_M2L : ℤ) : ℝ)| ≤ (2184 : ℝ) * eM)
    (he12 : |(S : ℝ) * ((182 : ℝ) * (β ^ 12 * fM 12)) - ((q12 : ℤ) - (MA_M2L : ℤ) : ℝ)| ≤ (182 : ℝ) * eM)
    (he13 : |(S : ℝ) * ((14 : ℝ) * (β ^ 13 * fM 13)) - ((q13 : ℤ) - (MA_M2L : ℤ) : ℝ)| ≤ (14 : ℝ) * eM)
    (he14 : |(S : ℝ) * ((1 : ℝ) * (β ^ 14 * fM 14)) - ((q14 : ℤ) - (MA_M2L : ℤ) : ℝ)| ≤ (1 : ℝ) * eM) :
    let c0Pos := Nat.add q1 (Nat.add (Nat.mul 2 q3) (Nat.add (Nat.mul 24 q5)
      (Nat.add (Nat.mul 720 q7) (Nat.add (Nat.mul 40320 q9)
      (Nat.add (Nat.mul 3628800 q11) (Nat.mul 479001600 q13))))))
    let c0Neg := Nat.add q2 (Nat.add (Nat.mul 6 q4) (Nat.add (Nat.mul 120 q6)
      (Nat.add (Nat.mul 5040 q8) (Nat.add (Nat.mul 362880 q10)
      (Nat.add (Nat.mul 39916800 q12) (Nat.mul 6227020800 q14))))))
    let neg2C0Ser := divSInt c0Neg (Nat.add c0Pos 33024423146212128870713982364367941398653590733880033280) 43589145600
    |(S : ℝ) * ((-2 : ℝ) * ∑ k ∈ Finset.range 14, (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) * (β ^ (k + 1) * fM (k + 1))) - (neg2C0Ser : ℝ)| ≤
      8 * eM + 1 := by
  intro c0Pos c0Neg neg2C0Ser
  dsimp only [neg2C0Ser, c0Neg, c0Pos]
  have hdiv := divSInt_err (pos := Nat.add q2 (Nat.add (Nat.mul 6 q4) (Nat.add (Nat.mul 120 q6)
    (Nat.add (Nat.mul 5040 q8) (Nat.add (Nat.mul 362880 q10) (Nat.add (Nat.mul 39916800 q12) (Nat.mul 6227020800 q14)))))))
    (neg := Nat.add (Nat.add q1 (Nat.add (Nat.mul 2 q3) (Nat.add (Nat.mul 24 q5)
    (Nat.add (Nat.mul 720 q7) (Nat.add (Nat.mul 40320 q9) (Nat.add (Nat.mul 3628800 q11) (Nat.mul 479001600 q13)))))))
    33024423146212128870713982364367941398653590733880033280) (den := 43589145600) (by decide)
  have hC13 : (33024423146212128870713982364367941398653590733880033280 : ℝ) = 5784634180 * (MA_M2L : ℝ) := by
    exact_mod_cast step2_consts_ok.2.2.2.2.1
  have hserDiff : (S : ℝ) * ((-2 : ℝ) * ∑ k ∈ Finset.range 14, (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) * (β ^ (k + 1) * fM (k + 1))) -
      (((Nat.add q2 (Nat.add (Nat.mul 6 q4) (Nat.add (Nat.mul 120 q6) (Nat.add (Nat.mul 5040 q8) (Nat.add (Nat.mul 362880 q10) (Nat.add (Nat.mul 39916800 q12) (Nat.mul 6227020800 q14)))))) : ℕ) : ℝ) -
       ((Nat.add (Nat.add q1 (Nat.add (Nat.mul 2 q3) (Nat.add (Nat.mul 24 q5) (Nat.add (Nat.mul 720 q7) (Nat.add (Nat.mul 40320 q9) (Nat.add (Nat.mul 3628800 q11) (Nat.mul 479001600 q13))))))) 33024423146212128870713982364367941398653590733880033280 : ℕ) : ℝ)) / (43589145600 : ℝ) =
      (-2 / (1 * 87178291200 : ℝ)) * ((S : ℝ) * ((87178291200 : ℝ) * (β ^ 1 * fM 1)) - ((q1 : ℝ) - (MA_M2L : ℝ))) +
      (2 / (2 * 43589145600 : ℝ)) * ((S : ℝ) * ((43589145600 : ℝ) * (β ^ 2 * fM 2)) - ((q2 : ℝ) - (MA_M2L : ℝ))) +
      (-2 / (3 * 14529715200 : ℝ)) * ((S : ℝ) * ((14529715200 : ℝ) * (β ^ 3 * fM 3)) - ((q3 : ℝ) - (MA_M2L : ℝ))) +
      (2 / (4 * 3632428800 : ℝ)) * ((S : ℝ) * ((3632428800 : ℝ) * (β ^ 4 * fM 4)) - ((q4 : ℝ) - (MA_M2L : ℝ))) +
      (-2 / (5 * 726485760 : ℝ)) * ((S : ℝ) * ((726485760 : ℝ) * (β ^ 5 * fM 5)) - ((q5 : ℝ) - (MA_M2L : ℝ))) +
      (2 / (6 * 121080960 : ℝ)) * ((S : ℝ) * ((121080960 : ℝ) * (β ^ 6 * fM 6)) - ((q6 : ℝ) - (MA_M2L : ℝ))) +
      (-2 / (7 * 17297280 : ℝ)) * ((S : ℝ) * ((17297280 : ℝ) * (β ^ 7 * fM 7)) - ((q7 : ℝ) - (MA_M2L : ℝ))) +
      (2 / (8 * 2162160 : ℝ)) * ((S : ℝ) * ((2162160 : ℝ) * (β ^ 8 * fM 8)) - ((q8 : ℝ) - (MA_M2L : ℝ))) +
      (-2 / (9 * 240240 : ℝ)) * ((S : ℝ) * ((240240 : ℝ) * (β ^ 9 * fM 9)) - ((q9 : ℝ) - (MA_M2L : ℝ))) +
      (2 / (10 * 24024 : ℝ)) * ((S : ℝ) * ((24024 : ℝ) * (β ^ 10 * fM 10)) - ((q10 : ℝ) - (MA_M2L : ℝ))) +
      (-2 / (11 * 2184 : ℝ)) * ((S : ℝ) * ((2184 : ℝ) * (β ^ 11 * fM 11)) - ((q11 : ℝ) - (MA_M2L : ℝ))) +
      (2 / (12 * 182 : ℝ)) * ((S : ℝ) * ((182 : ℝ) * (β ^ 12 * fM 12)) - ((q12 : ℝ) - (MA_M2L : ℝ))) +
      (-2 / (13 * 14 : ℝ)) * ((S : ℝ) * ((14 : ℝ) * (β ^ 13 * fM 13)) - ((q13 : ℝ) - (MA_M2L : ℝ))) +
      (2 / (14 * 1 : ℝ)) * ((S : ℝ) * ((1 : ℝ) * (β ^ 14 * fM 14)) - ((q14 : ℝ) - (MA_M2L : ℝ))) := by
    have hna : ∀ a b : ℕ, Nat.add a b = a + b := fun _ _ => rfl
    have hnm : ∀ a b : ℕ, Nat.mul a b = a * b := fun _ _ => rfl
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, hna, hnm, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    rw [hC13]; ring
  have htermBnd : ∀ (c k fk x : ℝ), |c| = 2 / (k * fk) → 0 < k → 0 < fk →
      |x| ≤ fk * eM → |c * x| ≤ 2 / k * eM := fun c k fk x hc hk hfk hx => by
    rw [abs_mul, hc]
    have h1 := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 2 / (k * fk))
    have h2 : 2 / (k * fk) * (fk * eM) = 2 / k * eM := by field_simp [hk.ne', hfk.ne']
    linarith
  have b1 := htermBnd (-2 / (1 * 87178291200 : ℝ)) 1 87178291200 _ (by norm_num) (by norm_num) (by norm_num) (by simpa only [Int.cast_sub, Int.cast_natCast] using he1)
  have b2 := htermBnd (2 / (2 * 43589145600 : ℝ)) 2 43589145600 _ (by norm_num) (by norm_num) (by norm_num) (by simpa only [Int.cast_sub, Int.cast_natCast] using he2)
  have b3 := htermBnd (-2 / (3 * 14529715200 : ℝ)) 3 14529715200 _ (by norm_num) (by norm_num) (by norm_num) (by simpa only [Int.cast_sub, Int.cast_natCast] using he3)
  have b4 := htermBnd (2 / (4 * 3632428800 : ℝ)) 4 3632428800 _ (by norm_num) (by norm_num) (by norm_num) (by simpa only [Int.cast_sub, Int.cast_natCast] using he4)
  have b5 := htermBnd (-2 / (5 * 726485760 : ℝ)) 5 726485760 _ (by norm_num) (by norm_num) (by norm_num) (by simpa only [Int.cast_sub, Int.cast_natCast] using he5)
  have b6 := htermBnd (2 / (6 * 121080960 : ℝ)) 6 121080960 _ (by norm_num) (by norm_num) (by norm_num) (by simpa only [Int.cast_sub, Int.cast_natCast] using he6)
  have b7 := htermBnd (-2 / (7 * 17297280 : ℝ)) 7 17297280 _ (by norm_num) (by norm_num) (by norm_num) (by simpa only [Int.cast_sub, Int.cast_natCast] using he7)
  have b8 := htermBnd (2 / (8 * 2162160 : ℝ)) 8 2162160 _ (by norm_num) (by norm_num) (by norm_num) (by simpa only [Int.cast_sub, Int.cast_natCast] using he8)
  have b9 := htermBnd (-2 / (9 * 240240 : ℝ)) 9 240240 _ (by norm_num) (by norm_num) (by norm_num) (by simpa only [Int.cast_sub, Int.cast_natCast] using he9)
  have b10 := htermBnd (2 / (10 * 24024 : ℝ)) 10 24024 _ (by norm_num) (by norm_num) (by norm_num) (by simpa only [Int.cast_sub, Int.cast_natCast] using he10)
  have b11 := htermBnd (-2 / (11 * 2184 : ℝ)) 11 2184 _ (by norm_num) (by norm_num) (by norm_num) (by simpa only [Int.cast_sub, Int.cast_natCast] using he11)
  have b12 := htermBnd (2 / (12 * 182 : ℝ)) 12 182 _ (by norm_num) (by norm_num) (by norm_num) (by simpa only [Int.cast_sub, Int.cast_natCast] using he12)
  have b13 := htermBnd (-2 / (13 * 14 : ℝ)) 13 14 _ (by norm_num) (by norm_num) (by norm_num) (by simpa only [Int.cast_sub, Int.cast_natCast] using he13)
  have b14 := htermBnd (2 / (14 * 1 : ℝ)) 14 1 _ (by norm_num) (by norm_num) (by norm_num) (by simpa only [Int.cast_sub, Int.cast_natCast] using he14)
  have htri := abs_sub_le ((S : ℝ) * ((-2 : ℝ) * ∑ k ∈ Finset.range 14, (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) * (β ^ (k + 1) * fM (k + 1))))
    ((((Nat.add q2 (Nat.add (Nat.mul 6 q4) (Nat.add (Nat.mul 120 q6) (Nat.add (Nat.mul 5040 q8) (Nat.add (Nat.mul 362880 q10) (Nat.add (Nat.mul 39916800 q12) (Nat.mul 6227020800 q14)))))) : ℕ) : ℝ) -
      ((Nat.add (Nat.add q1 (Nat.add (Nat.mul 2 q3) (Nat.add (Nat.mul 24 q5) (Nat.add (Nat.mul 720 q7) (Nat.add (Nat.mul 40320 q9) (Nat.add (Nat.mul 3628800 q11) (Nat.mul 479001600 q13))))))) 33024423146212128870713982364367941398653590733880033280 : ℕ) : ℝ)) / (43589145600 : ℝ))
    (divSInt (Nat.add q2 (Nat.add (Nat.mul 6 q4) (Nat.add (Nat.mul 120 q6) (Nat.add (Nat.mul 5040 q8) (Nat.add (Nat.mul 362880 q10) (Nat.add (Nat.mul 39916800 q12) (Nat.mul 6227020800 q14)))))))
      (Nat.add (Nat.add q1 (Nat.add (Nat.mul 2 q3) (Nat.add (Nat.mul 24 q5) (Nat.add (Nat.mul 720 q7) (Nat.add (Nat.mul 40320 q9) (Nat.add (Nat.mul 3628800 q11) (Nat.mul 479001600 q13)))))))
      33024423146212128870713982364367941398653590733880033280) 43589145600 : ℝ)
  have hH14 : (2 / 1 + 2 / 2 + 2 / 3 + 2 / 4 + 2 / 5 + 2 / 6 + 2 / 7 + 2 / 8 + 2 / 9 + 2 / 10 + 2 / 11 + 2 / 12 + 2 / 13 + 2 / 14 : ℝ) ≤ 8 := by norm_num
  have hsum14 : |(-2 / (1 * 87178291200 : ℝ)) * ((S : ℝ) * ((87178291200 : ℝ) * (β ^ 1 * fM 1)) - ((q1 : ℝ) - (MA_M2L : ℝ))) +
      (2 / (2 * 43589145600 : ℝ)) * ((S : ℝ) * ((43589145600 : ℝ) * (β ^ 2 * fM 2)) - ((q2 : ℝ) - (MA_M2L : ℝ))) +
      (-2 / (3 * 14529715200 : ℝ)) * ((S : ℝ) * ((14529715200 : ℝ) * (β ^ 3 * fM 3)) - ((q3 : ℝ) - (MA_M2L : ℝ))) +
      (2 / (4 * 3632428800 : ℝ)) * ((S : ℝ) * ((3632428800 : ℝ) * (β ^ 4 * fM 4)) - ((q4 : ℝ) - (MA_M2L : ℝ))) +
      (-2 / (5 * 726485760 : ℝ)) * ((S : ℝ) * ((726485760 : ℝ) * (β ^ 5 * fM 5)) - ((q5 : ℝ) - (MA_M2L : ℝ))) +
      (2 / (6 * 121080960 : ℝ)) * ((S : ℝ) * ((121080960 : ℝ) * (β ^ 6 * fM 6)) - ((q6 : ℝ) - (MA_M2L : ℝ))) +
      (-2 / (7 * 17297280 : ℝ)) * ((S : ℝ) * ((17297280 : ℝ) * (β ^ 7 * fM 7)) - ((q7 : ℝ) - (MA_M2L : ℝ))) +
      (2 / (8 * 2162160 : ℝ)) * ((S : ℝ) * ((2162160 : ℝ) * (β ^ 8 * fM 8)) - ((q8 : ℝ) - (MA_M2L : ℝ))) +
      (-2 / (9 * 240240 : ℝ)) * ((S : ℝ) * ((240240 : ℝ) * (β ^ 9 * fM 9)) - ((q9 : ℝ) - (MA_M2L : ℝ))) +
      (2 / (10 * 24024 : ℝ)) * ((S : ℝ) * ((24024 : ℝ) * (β ^ 10 * fM 10)) - ((q10 : ℝ) - (MA_M2L : ℝ))) +
      (-2 / (11 * 2184 : ℝ)) * ((S : ℝ) * ((2184 : ℝ) * (β ^ 11 * fM 11)) - ((q11 : ℝ) - (MA_M2L : ℝ))) +
      (2 / (12 * 182 : ℝ)) * ((S : ℝ) * ((182 : ℝ) * (β ^ 12 * fM 12)) - ((q12 : ℝ) - (MA_M2L : ℝ))) +
      (-2 / (13 * 14 : ℝ)) * ((S : ℝ) * ((14 : ℝ) * (β ^ 13 * fM 13)) - ((q13 : ℝ) - (MA_M2L : ℝ))) +
      (2 / (14 * 1 : ℝ)) * ((S : ℝ) * ((1 : ℝ) * (β ^ 14 * fM 14)) - ((q14 : ℝ) - (MA_M2L : ℝ)))| ≤ 8 * eM := by
    have hm := mul_le_mul_of_nonneg_right hH14 heM0
    have hs := abs_sum14_le
      ((-2 / (1 * 87178291200 : ℝ)) * ((S : ℝ) * ((87178291200 : ℝ) * (β ^ 1 * fM 1)) - ((q1 : ℝ) - (MA_M2L : ℝ))))
      ((2 / (2 * 43589145600 : ℝ)) * ((S : ℝ) * ((43589145600 : ℝ) * (β ^ 2 * fM 2)) - ((q2 : ℝ) - (MA_M2L : ℝ))))
      ((-2 / (3 * 14529715200 : ℝ)) * ((S : ℝ) * ((14529715200 : ℝ) * (β ^ 3 * fM 3)) - ((q3 : ℝ) - (MA_M2L : ℝ))))
      ((2 / (4 * 3632428800 : ℝ)) * ((S : ℝ) * ((3632428800 : ℝ) * (β ^ 4 * fM 4)) - ((q4 : ℝ) - (MA_M2L : ℝ))))
      ((-2 / (5 * 726485760 : ℝ)) * ((S : ℝ) * ((726485760 : ℝ) * (β ^ 5 * fM 5)) - ((q5 : ℝ) - (MA_M2L : ℝ))))
      ((2 / (6 * 121080960 : ℝ)) * ((S : ℝ) * ((121080960 : ℝ) * (β ^ 6 * fM 6)) - ((q6 : ℝ) - (MA_M2L : ℝ))))
      ((-2 / (7 * 17297280 : ℝ)) * ((S : ℝ) * ((17297280 : ℝ) * (β ^ 7 * fM 7)) - ((q7 : ℝ) - (MA_M2L : ℝ))))
      ((2 / (8 * 2162160 : ℝ)) * ((S : ℝ) * ((2162160 : ℝ) * (β ^ 8 * fM 8)) - ((q8 : ℝ) - (MA_M2L : ℝ))))
      ((-2 / (9 * 240240 : ℝ)) * ((S : ℝ) * ((240240 : ℝ) * (β ^ 9 * fM 9)) - ((q9 : ℝ) - (MA_M2L : ℝ))))
      ((2 / (10 * 24024 : ℝ)) * ((S : ℝ) * ((24024 : ℝ) * (β ^ 10 * fM 10)) - ((q10 : ℝ) - (MA_M2L : ℝ))))
      ((-2 / (11 * 2184 : ℝ)) * ((S : ℝ) * ((2184 : ℝ) * (β ^ 11 * fM 11)) - ((q11 : ℝ) - (MA_M2L : ℝ))))
      ((2 / (12 * 182 : ℝ)) * ((S : ℝ) * ((182 : ℝ) * (β ^ 12 * fM 12)) - ((q12 : ℝ) - (MA_M2L : ℝ))))
      ((-2 / (13 * 14 : ℝ)) * ((S : ℝ) * ((14 : ℝ) * (β ^ 13 * fM 13)) - ((q13 : ℝ) - (MA_M2L : ℝ))))
      ((2 / (14 * 1 : ℝ)) * ((S : ℝ) * ((1 : ℝ) * (β ^ 14 * fM 14)) - ((q14 : ℝ) - (MA_M2L : ℝ))))
    linarith only [hs, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, hm]
  rw [hserDiff] at htri; linarith only [htri, hdiv, hsum14]

theorem pack14Panel1Int_spec {b1 wBN : ℕ} {negB : Bool} {MB : List Iv}
    {pv : ℕ} {neg2C0Ser w0 sumW : Int} {sAs : List ℕ} {β : ℝ} {fM : ℕ → ℝ}
    (hMBlen : MB.length = 15)
    (hMiv : ∀ k ≤ 14, InIv (fM k) (MB.getD k ivZero))
    (hMabs : ∀ k ≤ 14, |fM k| ≤ (wBN : ℝ) / S)
    (hβ1 : |β| ≤ 1) (hbSign : β = (if negB then -1 else 1) * |β|)
    (hb1Lo : (b1 : ℝ) / S ≤ |β|) (hb1Hi : |β| - (b1 : ℝ) / S ≤ 1 / (S : ℝ))
    (hpk : pack14Panel1Int b1 negB MB = (0, pv, neg2C0Ser, w0, sumW, sAs)) :
    let wBNc := Nat.div (Nat.add wBN Sm1) S
    let eM : ℝ := (sumW : ℝ) + 28 * (wBNc : ℝ) + 1
    ∃ mA : List ℕ,
      mA.length = 14 ∧ pv = packBase B_M2L mA ∧ sAs.length = 14 ∧
      (∀ m < 14, sAs.getD m 0 = ∑ u ∈ Finset.range (m + 1), mA.getD u 0) ∧
      (∀ k < 14, mA.getD k 0 ≤ 2 * MA_M2L ∧
        |(S : ℝ) * ((f14List.getD k 0 : ℝ) * (β ^ k * fM k)) - (((mA.getD k 0 : ℤ) - (MA_M2L : ℤ) : ℤ) : ℝ)| ≤ (f14List.getD k 0 : ℝ) * eM) ∧
      0 ≤ (w0 : ℝ) ∧ (w0 : ℝ) = ((MB.headD ivZero).2 : ℝ) - ((MB.headD ivZero).1 : ℝ) ∧
      0 ≤ eM ∧
      |(S : ℝ) * ((-2 : ℝ) * ∑ k ∈ Finset.range 14, (-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) * (β ^ (k + 1) * fM (k + 1))) - (neg2C0Ser : ℝ)| ≤
        8 * eM + 1 := by
  intro wBNc eM
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, rfl⟩ :
      ∃ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14,
        MB = [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14] := by
    cases MB with | nil => simp at hMBlen | cons x0 l =>
    cases l with | nil => simp at hMBlen | cons x1 l =>
    cases l with | nil => simp at hMBlen | cons x2 l =>
    cases l with | nil => simp at hMBlen | cons x3 l =>
    cases l with | nil => simp at hMBlen | cons x4 l =>
    cases l with | nil => simp at hMBlen | cons x5 l =>
    cases l with | nil => simp at hMBlen | cons x6 l =>
    cases l with | nil => simp at hMBlen | cons x7 l =>
    cases l with | nil => simp at hMBlen | cons x8 l =>
    cases l with | nil => simp at hMBlen | cons x9 l =>
    cases l with | nil => simp at hMBlen | cons x10 l =>
    cases l with | nil => simp at hMBlen | cons x11 l =>
    cases l with | nil => simp at hMBlen | cons x12 l =>
    cases l with | nil => simp at hMBlen | cons x13 l =>
    cases l with | nil => simp at hMBlen | cons x14 l =>
    cases l with | cons _ _ => simp at hMBlen | nil =>
    exact ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, rfl⟩
  rcases x0 with ⟨l0, h0⟩; rcases x1 with ⟨l1, h1⟩; rcases x2 with ⟨l2, h2⟩
  rcases x3 with ⟨l3, h3⟩; rcases x4 with ⟨l4, h4⟩; rcases x5 with ⟨l5, h5⟩
  rcases x6 with ⟨l6, h6⟩; rcases x7 with ⟨l7, h7⟩; rcases x8 with ⟨l8, h8⟩
  rcases x9 with ⟨l9, h9⟩; rcases x10 with ⟨l10, h10⟩; rcases x11 with ⟨l11, h11⟩
  rcases x12 with ⟨l12, h12⟩; rcases x13 with ⟨l13, h13⟩; rcases x14 with ⟨l14, h14⟩
  delta pack14Panel1Int at hpk
  dsimp (config := { zeta := false }) only at hpk
  extract_lets w0_ sumWI b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14
    bad c0Pos c0Neg neg2C0Ser' pv' s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13 at hpk
  have hβ0 : 0 ≤ |β| := abs_nonneg β
  have hp1 : (b1 : ℝ) / S ≤ |β| ^ 1 ∧ |β| ^ 1 - (b1 : ℝ) / S ≤ ((2 * 1 - 1 : ℕ) : ℝ) / S :=
    ⟨by rw [pow_one]; exact hb1Lo, by rw [pow_one, show ((2 * 1 - 1 : ℕ) : ℝ) = 1 by norm_num]; exact hb1Hi⟩
  have hp2 : (b2 : ℝ) / S ≤ |β| ^ 2 ∧ |β| ^ 2 - (b2 : ℝ) / S ≤ ((2 * 2 - 1 : ℕ) : ℝ) / S := nat_pow_lo_step hβ0 hβ1 hb1Lo hb1Hi hp1.1 hp1.2 (by omega)
  have hp3 : (b3 : ℝ) / S ≤ |β| ^ 3 ∧ |β| ^ 3 - (b3 : ℝ) / S ≤ ((2 * 3 - 1 : ℕ) : ℝ) / S := nat_pow_lo_step hβ0 hβ1 hb1Lo hb1Hi hp2.1 hp2.2 (by omega)
  have hp4 : (b4 : ℝ) / S ≤ |β| ^ 4 ∧ |β| ^ 4 - (b4 : ℝ) / S ≤ ((2 * 4 - 1 : ℕ) : ℝ) / S := nat_pow_lo_step hβ0 hβ1 hb1Lo hb1Hi hp3.1 hp3.2 (by omega)
  have hp5 : (b5 : ℝ) / S ≤ |β| ^ 5 ∧ |β| ^ 5 - (b5 : ℝ) / S ≤ ((2 * 5 - 1 : ℕ) : ℝ) / S := nat_pow_lo_step hβ0 hβ1 hb1Lo hb1Hi hp4.1 hp4.2 (by omega)
  have hp6 : (b6 : ℝ) / S ≤ |β| ^ 6 ∧ |β| ^ 6 - (b6 : ℝ) / S ≤ ((2 * 6 - 1 : ℕ) : ℝ) / S := nat_pow_lo_step hβ0 hβ1 hb1Lo hb1Hi hp5.1 hp5.2 (by omega)
  have hp7 : (b7 : ℝ) / S ≤ |β| ^ 7 ∧ |β| ^ 7 - (b7 : ℝ) / S ≤ ((2 * 7 - 1 : ℕ) : ℝ) / S := nat_pow_lo_step hβ0 hβ1 hb1Lo hb1Hi hp6.1 hp6.2 (by omega)
  have hp8 : (b8 : ℝ) / S ≤ |β| ^ 8 ∧ |β| ^ 8 - (b8 : ℝ) / S ≤ ((2 * 8 - 1 : ℕ) : ℝ) / S := nat_pow_lo_step hβ0 hβ1 hb1Lo hb1Hi hp7.1 hp7.2 (by omega)
  have hp9 : (b9 : ℝ) / S ≤ |β| ^ 9 ∧ |β| ^ 9 - (b9 : ℝ) / S ≤ ((2 * 9 - 1 : ℕ) : ℝ) / S := nat_pow_lo_step hβ0 hβ1 hb1Lo hb1Hi hp8.1 hp8.2 (by omega)
  have hp10 : (b10 : ℝ) / S ≤ |β| ^ 10 ∧ |β| ^ 10 - (b10 : ℝ) / S ≤ ((2 * 10 - 1 : ℕ) : ℝ) / S := nat_pow_lo_step hβ0 hβ1 hb1Lo hb1Hi hp9.1 hp9.2 (by omega)
  have hp11 : (b11 : ℝ) / S ≤ |β| ^ 11 ∧ |β| ^ 11 - (b11 : ℝ) / S ≤ ((2 * 11 - 1 : ℕ) : ℝ) / S := nat_pow_lo_step hβ0 hβ1 hb1Lo hb1Hi hp10.1 hp10.2 (by omega)
  have hp12 : (b12 : ℝ) / S ≤ |β| ^ 12 ∧ |β| ^ 12 - (b12 : ℝ) / S ≤ ((2 * 12 - 1 : ℕ) : ℝ) / S := nat_pow_lo_step hβ0 hβ1 hb1Lo hb1Hi hp11.1 hp11.2 (by omega)
  have hp13 : (b13 : ℝ) / S ≤ |β| ^ 13 ∧ |β| ^ 13 - (b13 : ℝ) / S ≤ ((2 * 13 - 1 : ℕ) : ℝ) / S := nat_pow_lo_step hβ0 hβ1 hb1Lo hb1Hi hp12.1 hp12.2 (by omega)
  have hp14 : (b14 : ℝ) / S ≤ |β| ^ 14 ∧ |β| ^ 14 - (b14 : ℝ) / S ≤ ((2 * 14 - 1 : ℕ) : ℝ) / S := nat_pow_lo_step hβ0 hβ1 hb1Lo hb1Hi hp13.1 hp13.2 (by omega)
  clear_value b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14
  let q0 := (biasScaled0Int 87178291200 l0).2
  let q1 := (biasScaled1Int 87178291200 b1 negB l1).2
  let q2 := (biasScaled1Int 43589145600 b2 false l2).2
  let q3 := (biasScaled1Int 14529715200 b3 negB l3).2
  let q4 := (biasScaled1Int 3632428800 b4 false l4).2
  let q5 := (biasScaled1Int 726485760 b5 negB l5).2
  let q6 := (biasScaled1Int 121080960 b6 false l6).2
  let q7 := (biasScaled1Int 17297280 b7 negB l7).2
  let q8 := (biasScaled1Int 2162160 b8 false l8).2
  let q9 := (biasScaled1Int 240240 b9 negB l9).2
  let q10 := (biasScaled1Int 24024 b10 false l10).2
  let q11 := (biasScaled1Int 2184 b11 negB l11).2
  let q12 := (biasScaled1Int 182 b12 false l12).2
  let q13 := (biasScaled1Int 14 b13 negB l13).2
  let q14 := (biasScaled1Int 1 b14 false l14).2
  rcases Prod.mk.inj hpk with ⟨hbadE, hrest⟩
  rcases Prod.mk.inj hrest with ⟨hpvE, hrest⟩
  rcases Prod.mk.inj hrest with ⟨hserE, hrest⟩
  rcases Prod.mk.inj hrest with ⟨hw0E, hrest⟩
  rcases Prod.mk.inj hrest with ⟨hswE, hsAE⟩
  subst hpvE hserE hw0E hswE hsAE
  dsimp only [bad] at hbadE
  have hbd : ∀ {a b : ℕ}, Nat.add a b = 0 → a = 0 ∧ b = 0 := fun h => nat_add_zero2 h
  obtain ⟨hb0, hbadE⟩ := hbd hbadE; obtain ⟨hb1, hbadE⟩ := hbd hbadE
  obtain ⟨hb2, hbadE⟩ := hbd hbadE; obtain ⟨hb3, hbadE⟩ := hbd hbadE
  obtain ⟨hb4, hbadE⟩ := hbd hbadE; obtain ⟨hb5, hbadE⟩ := hbd hbadE
  obtain ⟨hb6, hbadE⟩ := hbd hbadE; obtain ⟨hb7, hbadE⟩ := hbd hbadE
  obtain ⟨hb8, hbadE⟩ := hbd hbadE; obtain ⟨hb9, hbadE⟩ := hbd hbadE
  obtain ⟨hb10, hbadE⟩ := hbd hbadE; obtain ⟨hb11, hbadE⟩ := hbd hbadE
  obtain ⟨hb12, hbadE⟩ := hbd hbadE; obtain ⟨hb13, hb14⟩ := hbd hbadE
  have hwi : ∀ k ≤ 14, 0 ≤ (([(l0, h0), (l1, h1), (l2, h2), (l3, h3), (l4, h4), (l5, h5), (l6, h6), (l7, h7),
      (l8, h8), (l9, h9), (l10, h10), (l11, h11), (l12, h12), (l13, h13), (l14, h14)].getD k ivZero).2 : ℝ) -
      (([(l0, h0), (l1, h1), (l2, h2), (l3, h3), (l4, h4), (l5, h5), (l6, h6), (l7, h7),
      (l8, h8), (l9, h9), (l10, h10), (l11, h11), (l12, h12), (l13, h13), (l14, h14)].getD k ivZero).1 : ℝ) := fun k hk => by
    rcases hMiv k hk with ⟨h1', h2'⟩; linarith
  have hw0nn : 0 ≤ (h0 : ℝ) - (l0 : ℝ) := by simpa using hwi 0 (by omega)
  have hw1nn : 0 ≤ (h1 : ℝ) - (l1 : ℝ) := by simpa using hwi 1 (by omega)
  have hw2nn : 0 ≤ (h2 : ℝ) - (l2 : ℝ) := by simpa using hwi 2 (by omega)
  have hw3nn : 0 ≤ (h3 : ℝ) - (l3 : ℝ) := by simpa using hwi 3 (by omega)
  have hw4nn : 0 ≤ (h4 : ℝ) - (l4 : ℝ) := by simpa using hwi 4 (by omega)
  have hw5nn : 0 ≤ (h5 : ℝ) - (l5 : ℝ) := by simpa using hwi 5 (by omega)
  have hw6nn : 0 ≤ (h6 : ℝ) - (l6 : ℝ) := by simpa using hwi 6 (by omega)
  have hw7nn : 0 ≤ (h7 : ℝ) - (l7 : ℝ) := by simpa using hwi 7 (by omega)
  have hw8nn : 0 ≤ (h8 : ℝ) - (l8 : ℝ) := by simpa using hwi 8 (by omega)
  have hw9nn : 0 ≤ (h9 : ℝ) - (l9 : ℝ) := by simpa using hwi 9 (by omega)
  have hw10nn : 0 ≤ (h10 : ℝ) - (l10 : ℝ) := by simpa using hwi 10 (by omega)
  have hw11nn : 0 ≤ (h11 : ℝ) - (l11 : ℝ) := by simpa using hwi 11 (by omega)
  have hw12nn : 0 ≤ (h12 : ℝ) - (l12 : ℝ) := by simpa using hwi 12 (by omega)
  have hw13nn : 0 ≤ (h13 : ℝ) - (l13 : ℝ) := by simpa using hwi 13 (by omega)
  have hw14nn : 0 ≤ (h14 : ℝ) - (l14 : ℝ) := by simpa using hwi 14 (by omega)
  have hswR : (sumWI : ℝ) = ((h0 : ℝ) - (l0 : ℝ)) + ((h1 : ℝ) - (l1 : ℝ)) + ((h2 : ℝ) - (l2 : ℝ)) +
      ((h3 : ℝ) - (l3 : ℝ)) + ((h4 : ℝ) - (l4 : ℝ)) + ((h5 : ℝ) - (l5 : ℝ)) + ((h6 : ℝ) - (l6 : ℝ)) +
      ((h7 : ℝ) - (l7 : ℝ)) + ((h8 : ℝ) - (l8 : ℝ)) + ((h9 : ℝ) - (l9 : ℝ)) + ((h10 : ℝ) - (l10 : ℝ)) +
      ((h11 : ℝ) - (l11 : ℝ)) + ((h12 : ℝ) - (l12 : ℝ)) + ((h13 : ℝ) - (l13 : ℝ)) + ((h14 : ℝ) - (l14 : ℝ)) := by
    dsimp [sumWI, w0_]
    have his : ∀ a b : Int, Int.sub a b = a - b := fun _ _ => rfl
    simp only [his, Int.cast_add, Int.cast_sub]; ring
  have hq0 := biasScaled0Int_spec hb0
  have hq1 := biasScaled1Int_spec hb1
  have hq2 := biasScaled1Int_spec hb2
  have hq3 := biasScaled1Int_spec hb3
  have hq4 := biasScaled1Int_spec hb4
  have hq5 := biasScaled1Int_spec hb5
  have hq6 := biasScaled1Int_spec hb6
  have hq7 := biasScaled1Int_spec hb7
  have hq8 := biasScaled1Int_spec hb8
  have hq9 := biasScaled1Int_spec hb9
  have hq10 := biasScaled1Int_spec hb10
  have hq11 := biasScaled1Int_spec hb11
  have hq12 := biasScaled1Int_spec hb12
  have hq13 := biasScaled1Int_spec hb13
  have hq14 := biasScaled1Int_spec hb14
  have h2m : ∀ k : ℕ, ((2 * k - 1 : ℕ) : ℝ) / S ≤ ((2 * k : ℕ) : ℝ) / S := fun k =>
    div_le_div_of_nonneg_right (by exact_mod_cast (show 2 * k - 1 ≤ 2 * k by omega)) Sr_pos.le
  have he0 : |(S : ℝ) * ((87178291200 : ℝ) * (β ^ 0 * fM 0)) - ((q0 : ℤ) - (MA_M2L : ℤ) : ℝ)| ≤ (87178291200 : ℝ) * eM := by
    rw [hq0.2, pow_zero, one_mul]
    rcases hMiv 0 (by omega) with ⟨h1', h2'⟩; simp only [List.getD_cons_zero] at h1' h2'
    have hd : |(S : ℝ) * fM 0 - (l0 : ℝ)| ≤ (sumWI : ℝ) := by
      rw [abs_of_nonneg (by linarith)]; linarith only [h2', hswR, hw0nn, hw1nn, hw2nn, hw3nn, hw4nn, hw5nn, hw6nn, hw7nn, hw8nn, hw9nn, hw10nn, hw11nn, hw12nn, hw13nn, hw14nn]
    have heq : (S : ℝ) * ((87178291200 : ℝ) * fM 0) - ((87178291200 : ℕ) : ℝ) * (l0 : ℝ) = 87178291200 * ((S : ℝ) * fM 0 - (l0 : ℝ)) := by push_cast; ring
    rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 87178291200)]
    have hle : (sumWI : ℝ) ≤ eM := by dsimp only [eM]; linarith [Nat.cast_nonneg (α := ℝ) wBNc]
    exact mul_le_mul_of_nonneg_left (hd.trans hle) (by norm_num)
  have he1 : |(S : ℝ) * ((87178291200 : ℝ) * (β ^ 1 * fM 1)) - ((q1 : ℤ) - (MA_M2L : ℤ) : ℝ)| ≤ (87178291200 : ℝ) * eM := by
    simpa only [Nat.cast_ofNat] using moment_approx_err (k := 1) (fk := 87178291200) (sumW := sumWI) (by omega) (by omega) (by simpa using hMiv 1 (by omega)) (hMabs 1 (by omega)) hβ0 hβ1 hbSign hp1.1 (hp1.2.trans (h2m 1)) (by simpa using hq1.2) (by linarith only [hswR, hw0nn, hw1nn, hw2nn, hw3nn, hw4nn, hw5nn, hw6nn, hw7nn, hw8nn, hw9nn, hw10nn, hw11nn, hw12nn, hw13nn, hw14nn])
  have he2 : |(S : ℝ) * ((43589145600 : ℝ) * (β ^ 2 * fM 2)) - ((q2 : ℤ) - (MA_M2L : ℤ) : ℝ)| ≤ (43589145600 : ℝ) * eM := by
    simpa only [Nat.cast_ofNat] using moment_approx_err (k := 2) (fk := 43589145600) (sumW := sumWI) (by omega) (by omega) (by simpa using hMiv 2 (by omega)) (hMabs 2 (by omega)) hβ0 hβ1 hbSign hp2.1 (hp2.2.trans (h2m 2)) (by simpa using hq2.2) (by linarith only [hswR, hw0nn, hw1nn, hw2nn, hw3nn, hw4nn, hw5nn, hw6nn, hw7nn, hw8nn, hw9nn, hw10nn, hw11nn, hw12nn, hw13nn, hw14nn])
  have he3 : |(S : ℝ) * ((14529715200 : ℝ) * (β ^ 3 * fM 3)) - ((q3 : ℤ) - (MA_M2L : ℤ) : ℝ)| ≤ (14529715200 : ℝ) * eM := by
    simpa only [Nat.cast_ofNat] using moment_approx_err (k := 3) (fk := 14529715200) (sumW := sumWI) (by omega) (by omega) (by simpa using hMiv 3 (by omega)) (hMabs 3 (by omega)) hβ0 hβ1 hbSign hp3.1 (hp3.2.trans (h2m 3)) (by simpa using hq3.2) (by linarith only [hswR, hw0nn, hw1nn, hw2nn, hw3nn, hw4nn, hw5nn, hw6nn, hw7nn, hw8nn, hw9nn, hw10nn, hw11nn, hw12nn, hw13nn, hw14nn])
  have he4 : |(S : ℝ) * ((3632428800 : ℝ) * (β ^ 4 * fM 4)) - ((q4 : ℤ) - (MA_M2L : ℤ) : ℝ)| ≤ (3632428800 : ℝ) * eM := by
    simpa only [Nat.cast_ofNat] using moment_approx_err (k := 4) (fk := 3632428800) (sumW := sumWI) (by omega) (by omega) (by simpa using hMiv 4 (by omega)) (hMabs 4 (by omega)) hβ0 hβ1 hbSign hp4.1 (hp4.2.trans (h2m 4)) (by simpa using hq4.2) (by linarith only [hswR, hw0nn, hw1nn, hw2nn, hw3nn, hw4nn, hw5nn, hw6nn, hw7nn, hw8nn, hw9nn, hw10nn, hw11nn, hw12nn, hw13nn, hw14nn])
  have he5 : |(S : ℝ) * ((726485760 : ℝ) * (β ^ 5 * fM 5)) - ((q5 : ℤ) - (MA_M2L : ℤ) : ℝ)| ≤ (726485760 : ℝ) * eM := by
    simpa only [Nat.cast_ofNat] using moment_approx_err (k := 5) (fk := 726485760) (sumW := sumWI) (by omega) (by omega) (by simpa using hMiv 5 (by omega)) (hMabs 5 (by omega)) hβ0 hβ1 hbSign hp5.1 (hp5.2.trans (h2m 5)) (by simpa using hq5.2) (by linarith only [hswR, hw0nn, hw1nn, hw2nn, hw3nn, hw4nn, hw5nn, hw6nn, hw7nn, hw8nn, hw9nn, hw10nn, hw11nn, hw12nn, hw13nn, hw14nn])
  have he6 : |(S : ℝ) * ((121080960 : ℝ) * (β ^ 6 * fM 6)) - ((q6 : ℤ) - (MA_M2L : ℤ) : ℝ)| ≤ (121080960 : ℝ) * eM := by
    simpa only [Nat.cast_ofNat] using moment_approx_err (k := 6) (fk := 121080960) (sumW := sumWI) (by omega) (by omega) (by simpa using hMiv 6 (by omega)) (hMabs 6 (by omega)) hβ0 hβ1 hbSign hp6.1 (hp6.2.trans (h2m 6)) (by simpa using hq6.2) (by linarith only [hswR, hw0nn, hw1nn, hw2nn, hw3nn, hw4nn, hw5nn, hw6nn, hw7nn, hw8nn, hw9nn, hw10nn, hw11nn, hw12nn, hw13nn, hw14nn])
  have he7 : |(S : ℝ) * ((17297280 : ℝ) * (β ^ 7 * fM 7)) - ((q7 : ℤ) - (MA_M2L : ℤ) : ℝ)| ≤ (17297280 : ℝ) * eM := by
    simpa only [Nat.cast_ofNat] using moment_approx_err (k := 7) (fk := 17297280) (sumW := sumWI) (by omega) (by omega) (by simpa using hMiv 7 (by omega)) (hMabs 7 (by omega)) hβ0 hβ1 hbSign hp7.1 (hp7.2.trans (h2m 7)) (by simpa using hq7.2) (by linarith only [hswR, hw0nn, hw1nn, hw2nn, hw3nn, hw4nn, hw5nn, hw6nn, hw7nn, hw8nn, hw9nn, hw10nn, hw11nn, hw12nn, hw13nn, hw14nn])
  have he8 : |(S : ℝ) * ((2162160 : ℝ) * (β ^ 8 * fM 8)) - ((q8 : ℤ) - (MA_M2L : ℤ) : ℝ)| ≤ (2162160 : ℝ) * eM := by
    simpa only [Nat.cast_ofNat] using moment_approx_err (k := 8) (fk := 2162160) (sumW := sumWI) (by omega) (by omega) (by simpa using hMiv 8 (by omega)) (hMabs 8 (by omega)) hβ0 hβ1 hbSign hp8.1 (hp8.2.trans (h2m 8)) (by simpa using hq8.2) (by linarith only [hswR, hw0nn, hw1nn, hw2nn, hw3nn, hw4nn, hw5nn, hw6nn, hw7nn, hw8nn, hw9nn, hw10nn, hw11nn, hw12nn, hw13nn, hw14nn])
  have he9 : |(S : ℝ) * ((240240 : ℝ) * (β ^ 9 * fM 9)) - ((q9 : ℤ) - (MA_M2L : ℤ) : ℝ)| ≤ (240240 : ℝ) * eM := by
    simpa only [Nat.cast_ofNat] using moment_approx_err (k := 9) (fk := 240240) (sumW := sumWI) (by omega) (by omega) (by simpa using hMiv 9 (by omega)) (hMabs 9 (by omega)) hβ0 hβ1 hbSign hp9.1 (hp9.2.trans (h2m 9)) (by simpa using hq9.2) (by linarith only [hswR, hw0nn, hw1nn, hw2nn, hw3nn, hw4nn, hw5nn, hw6nn, hw7nn, hw8nn, hw9nn, hw10nn, hw11nn, hw12nn, hw13nn, hw14nn])
  have he10 : |(S : ℝ) * ((24024 : ℝ) * (β ^ 10 * fM 10)) - ((q10 : ℤ) - (MA_M2L : ℤ) : ℝ)| ≤ (24024 : ℝ) * eM := by
    simpa only [Nat.cast_ofNat] using moment_approx_err (k := 10) (fk := 24024) (sumW := sumWI) (by omega) (by omega) (by simpa using hMiv 10 (by omega)) (hMabs 10 (by omega)) hβ0 hβ1 hbSign hp10.1 (hp10.2.trans (h2m 10)) (by simpa using hq10.2) (by linarith only [hswR, hw0nn, hw1nn, hw2nn, hw3nn, hw4nn, hw5nn, hw6nn, hw7nn, hw8nn, hw9nn, hw10nn, hw11nn, hw12nn, hw13nn, hw14nn])
  have he11 : |(S : ℝ) * ((2184 : ℝ) * (β ^ 11 * fM 11)) - ((q11 : ℤ) - (MA_M2L : ℤ) : ℝ)| ≤ (2184 : ℝ) * eM := by
    simpa only [Nat.cast_ofNat] using moment_approx_err (k := 11) (fk := 2184) (sumW := sumWI) (by omega) (by omega) (by simpa using hMiv 11 (by omega)) (hMabs 11 (by omega)) hβ0 hβ1 hbSign hp11.1 (hp11.2.trans (h2m 11)) (by simpa using hq11.2) (by linarith only [hswR, hw0nn, hw1nn, hw2nn, hw3nn, hw4nn, hw5nn, hw6nn, hw7nn, hw8nn, hw9nn, hw10nn, hw11nn, hw12nn, hw13nn, hw14nn])
  have he12 : |(S : ℝ) * ((182 : ℝ) * (β ^ 12 * fM 12)) - ((q12 : ℤ) - (MA_M2L : ℤ) : ℝ)| ≤ (182 : ℝ) * eM := by
    simpa only [Nat.cast_ofNat] using moment_approx_err (k := 12) (fk := 182) (sumW := sumWI) (by omega) (by omega) (by simpa using hMiv 12 (by omega)) (hMabs 12 (by omega)) hβ0 hβ1 hbSign hp12.1 (hp12.2.trans (h2m 12)) (by simpa using hq12.2) (by linarith only [hswR, hw0nn, hw1nn, hw2nn, hw3nn, hw4nn, hw5nn, hw6nn, hw7nn, hw8nn, hw9nn, hw10nn, hw11nn, hw12nn, hw13nn, hw14nn])
  have he13 : |(S : ℝ) * ((14 : ℝ) * (β ^ 13 * fM 13)) - ((q13 : ℤ) - (MA_M2L : ℤ) : ℝ)| ≤ (14 : ℝ) * eM := by
    simpa only [Nat.cast_ofNat] using moment_approx_err (k := 13) (fk := 14) (sumW := sumWI) (by omega) (by omega) (by simpa using hMiv 13 (by omega)) (hMabs 13 (by omega)) hβ0 hβ1 hbSign hp13.1 (hp13.2.trans (h2m 13)) (by simpa using hq13.2) (by linarith only [hswR, hw0nn, hw1nn, hw2nn, hw3nn, hw4nn, hw5nn, hw6nn, hw7nn, hw8nn, hw9nn, hw10nn, hw11nn, hw12nn, hw13nn, hw14nn])
  have he14 : |(S : ℝ) * ((1 : ℝ) * (β ^ 14 * fM 14)) - ((q14 : ℤ) - (MA_M2L : ℤ) : ℝ)| ≤ (1 : ℝ) * eM := by
    simpa only [Nat.cast_one] using moment_approx_err (k := 14) (fk := 1) (sumW := sumWI) (by omega) (by omega) (by simpa using hMiv 14 (by omega)) (hMabs 14 (by omega)) hβ0 hβ1 hbSign hp14.1 (hp14.2.trans (h2m 14)) (by simpa using hq14.2) (by linarith only [hswR, hw0nn, hw1nn, hw2nn, hw3nn, hw4nn, hw5nn, hw6nn, hw7nn, hw8nn, hw9nn, hw10nn, hw11nn, hw12nn, hw13nn, hw14nn])
  have heM0 : 0 ≤ eM := by dsimp [eM]; linarith only [hswR, hw0nn, hw1nn, hw2nn, hw3nn, hw4nn, hw5nn, hw6nn, hw7nn, hw8nn, hw9nn, hw10nn, hw11nn, hw12nn, hw13nn, hw14nn, Nat.cast_nonneg (α := ℝ) wBNc]
  refine ⟨[q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13], rfl, by dsimp only [pv']; exact packBase_horner14 B_M2L q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13, rfl, ?_, ?_, ?_, ?_, heM0, ?_⟩
  · intro m hm
    match m with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 =>
      simp only [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13,
        Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        List.getD_cons_zero, List.getD_cons_succ, nat_add_eq]; rfl
    | _ + 14 => omega
  · intro k hk
    match k with
    | 0 => exact ⟨hq0.1, by simpa [f14List] using he0⟩
    | 1 => exact ⟨hq1.1, by simpa [f14List] using he1⟩
    | 2 => exact ⟨hq2.1, by simpa [f14List] using he2⟩
    | 3 => exact ⟨hq3.1, by simpa [f14List] using he3⟩
    | 4 => exact ⟨hq4.1, by simpa [f14List] using he4⟩
    | 5 => exact ⟨hq5.1, by simpa [f14List] using he5⟩
    | 6 => exact ⟨hq6.1, by simpa [f14List] using he6⟩
    | 7 => exact ⟨hq7.1, by simpa [f14List] using he7⟩
    | 8 => exact ⟨hq8.1, by simpa [f14List] using he8⟩
    | 9 => exact ⟨hq9.1, by simpa [f14List] using he9⟩
    | 10 => exact ⟨hq10.1, by simpa [f14List] using he10⟩
    | 11 => exact ⟨hq11.1, by simpa [f14List] using he11⟩
    | 12 => exact ⟨hq12.1, by simpa [f14List] using he12⟩
    | 13 => exact ⟨hq13.1, by simpa [f14List] using he13⟩
    | _ + 14 => omega
  · dsimp only [w0_]; have his : ∀ a b : Int, Int.sub a b = a - b := fun _ _ => rfl
    simp only [his, Int.cast_sub]; exact hw0nn
  · dsimp only [w0_]; have his : ∀ a b : Int, Int.sub a b = a - b := fun _ _ => rfl
    simp [his]
  · exact pack14_c0Ser_err heM0 he1 he2 he3 he4 he5 he6 he7 he8 he9 he10 he11 he12 he13 he14

end Trace86.Fmm

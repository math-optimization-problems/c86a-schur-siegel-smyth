module

public import Trace86.FmmPoly1IntSound2
import Trace86.FmmEnergyStep3Sound3

@[expose] public section

open MeasureTheory Set Real AuxCore

namespace Trace86.Fmm

private lemma evalRealHTL_eq_foldl_zero (cs : List ℝ) (x : ℝ) :
    evalRealHTL cs x = cs.foldl (fun a c => a * x + c) 0 := by
  cases cs with
  | nil => rfl
  | cons c0 rest => simp [evalRealHTL]

private lemma log_cubic_err {y ρ : ℝ} (hρ1 : ρ < 1) (hy : |y| ≤ ρ) :
    |Real.log (1 + y) - (y - y ^ 2 / 2 + y ^ 3 / 3)| ≤ ρ ^ 4 / (4 * (1 - ρ)) := by
  have hρ0 : 0 ≤ ρ := le_trans (abs_nonneg y) hy
  have h1mPos : 0 < 1 - ρ := by linarith
  let H : ℝ → ℝ := fun t => Real.log (1 + t) - (t - t ^ 2 / 2 + t ^ 3 / 3)
  let G : ℝ → ℝ := fun t => -(t ^ 3) / (1 + t)
  have hH0 : H 0 = 0 := by dsimp only [H]; simp
  have hmem : ∀ t ∈ Set.uIcc (0 : ℝ) y, |t| ≤ ρ := by
    intro t ht; rw [Set.mem_uIcc] at ht; rw [abs_le] at hy ⊢
    rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
  have h1t : ∀ t ∈ Set.uIcc (0 : ℝ) y, 1 - ρ ≤ 1 + t := fun t ht => by
    have := (abs_le.mp (hmem t ht)).1; linarith
  have h1tPos : ∀ t ∈ Set.uIcc (0 : ℝ) y, 0 < 1 + t := fun t ht => lt_of_lt_of_le h1mPos (h1t t ht)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) y, HasDerivAt H (G t) t := by
    intro t ht
    have hpos := h1tPos t ht
    have hd1 : HasDerivAt (fun s => Real.log (1 + s)) (1 / (1 + t)) t := by
      have h := ((hasDerivAt_id t).const_add (1 : ℝ)).log hpos.ne'
      simpa only [id] using h
    have hd2 : HasDerivAt (fun s : ℝ => s - s ^ 2 / 2 + s ^ 3 / 3) (1 - t + t ^ 2) t := by
      have h1 := hasDerivAt_id t
      have h2 := (hasDerivAt_pow 2 t).div_const (2 : ℝ)
      have h3 := (hasDerivAt_pow 3 t).div_const (3 : ℝ)
      have h123 : HasDerivAt (fun s : ℝ => s - s ^ 2 / 2 + s ^ 3 / 3) (1 - (2 : ℕ) * t ^ (2 - 1) / 2 + (3 : ℕ) * t ^ (3 - 1) / 3) t :=
        (h1.sub h2).add h3
      convert h123 using 1; norm_num
    convert hd1.sub hd2 using 1; dsimp only [G]; field_simp [hpos.ne']; ring
  have hcontG : ContinuousOn G (Set.uIcc (0 : ℝ) y) := by
    refine ContinuousOn.div ?_ ?_ fun t ht => (h1tPos t ht).ne'
    · exact (continuous_pow 3).neg.continuousOn
    · exact (continuous_const.add continuous_id).continuousOn
  have hftc : ∫ t in (0 : ℝ)..y, G t = H y := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcontG.intervalIntegrable)
    rw [hH0, sub_zero] at h; exact h
  rw [← show H y = Real.log (1 + y) - (y - y ^ 2 / 2 + y ^ 3 / 3) from rfl, ← hftc]
  let B : ℝ → ℝ := fun t => |t| ^ 3 / (1 - ρ)
  have hGbnd : ∀ t ∈ Set.uIcc (0 : ℝ) y, |G t| ≤ B t := by
    intro t ht
    dsimp only [G, B]
    rw [abs_div, abs_neg, abs_pow, abs_of_pos (h1tPos t ht)]
    exact div_le_div_of_nonneg_left (by positivity) h1mPos (h1t t ht)
  have hBint : IntervalIntegrable B volume 0 y :=
    ((continuous_abs.pow 3).div_const _).intervalIntegrable 0 y
  have hBeval : ∀ s : ℝ, 0 ≤ s → s ≤ ρ → ∫ t in (0 : ℝ)..s, B t ≤ ρ ^ 4 / (4 * (1 - ρ)) := by
    intro s hs0 hsρ
    have hBeq : ∀ t ∈ Set.uIcc (0 : ℝ) s, B t = t ^ 3 / (1 - ρ) := fun t ht => by
      rw [Set.uIcc_of_le hs0] at ht; dsimp only [B]; rw [abs_of_nonneg ht.1]
    rw [intervalIntegral.integral_congr hBeq, intervalIntegral.integral_div, integral_pow]
    rw [zero_pow (by decide), sub_zero]
    have hsp : s ^ 4 ≤ ρ ^ 4 := pow_le_pow_left₀ hs0 hsρ 4
    have hrew : s ^ 4 / (↑(3 : ℕ) + 1) / (1 - ρ) = s ^ 4 / (4 * (1 - ρ)) := by
      rw [div_div]; congr 1; norm_num
    rw [hrew]
    exact div_le_div_of_nonneg_right hsp (by positivity)
  rcases le_total 0 y with hy0 | hy0
  · have h1 := intervalIntegral.abs_integral_le_integral_abs (f := G) (μ := volume) hy0
    have h2 : ∫ t in (0 : ℝ)..y, |G t| ≤ ∫ t in (0 : ℝ)..y, B t :=
      intervalIntegral.integral_mono_on hy0 (hcontG.abs.intervalIntegrable) hBint
        fun t ht => hGbnd t (by rwa [Set.uIcc_of_le hy0])
    exact (h1.trans h2).trans (hBeval y hy0 (by rwa [abs_of_nonneg hy0] at hy))
  · rw [intervalIntegral.integral_symm y 0, abs_neg]
    have h1 := intervalIntegral.abs_integral_le_integral_abs (f := G) (μ := volume) hy0
    have h2 : ∫ t in y..(0 : ℝ), |G t| ≤ ∫ t in y..(0 : ℝ), B t :=
      intervalIntegral.integral_mono_on hy0 (hcontG.abs.intervalIntegrable).symm hBint.symm
        fun t ht => hGbnd t (by rw [Set.uIcc_of_ge hy0]; exact ht)
    have hsymm : ∫ t in y..(0 : ℝ), B t = ∫ t in (0 : ℝ)..(-y), B t := by
      have h := intervalIntegral.integral_comp_neg (f := B) (a := 0) (b := -y)
      have hBeven : ∀ x, B (-x) = B x := fun x => by dsimp only [B]; simp [abs_neg]
      simp_rw [hBeven, neg_zero, neg_neg] at h
      exact h.symm
    rw [hsymm] at h2
    exact (h1.trans h2).trans (hBeval (-y) (by linarith) (by rwa [abs_of_nonpos hy0] at hy))

private lemma b0_sign_from_r0 {r0 : ℤ} {e0 : ℕ} {f0 : ℝ}
    (he0 : Nat.add e0 1 ≤ r0.natAbs)
    (herr : |(S : ℝ) * f0 - (r0 : ℝ)| ≤ (e0 : ℝ)) :
    let negB0 := match r0 with | Int.negSucc _ => true | Int.ofNat _ => false
    (if negB0 then (-1 : ℝ) else 1) * f0 = |f0| ∧
    ((Nat.sub r0.natAbs e0 : ℕ) : ℝ) ≤ (S : ℝ) * |f0| ∧
    |(S : ℝ) * |f0| - (r0.natAbs : ℝ)| ≤ (e0 : ℝ) := by
  have hlt : e0 < r0.natAbs := by change e0 + 1 ≤ r0.natAbs at he0; omega
  cases r0 with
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

private lemma hornerPure_err_const {mP : ℤ} {M pPass dLen : ℕ}
    (hM1 : 1 ≤ M) (hmBnd : |(mP : ℝ) / S| ≤ (M : ℝ))
    {pR : List ℝ} {pI : List ℤ} (hlen : pR.length = pI.length)
    (hlenLe : pR.length ≤ dLen)
    (herr : ∀ j < pR.length, |(S : ℝ) * pR.getD j 0 - (pI.getD j 0 : ℝ)| ≤
      (((Nat.choose (j + pPass) pPass - 1) * M ^ j : ℕ) : ℝ)) :
    let resR := realHorner ((mP : ℝ) / S) pR
    let resI := hornerPure mP pI
    resR.2.length = resI.2.length ∧
    resI.2.length = pR.length - 1 ∧
    |(S : ℝ) * resR.1 - (resI.1 : ℝ)| ≤
      (((Nat.choose (dLen + pPass) (pPass + 1) - 1) * M ^ (dLen - 1) : ℕ) : ℝ) ∧
    (∀ j < resI.2.length, |(S : ℝ) * resR.2.getD j 0 - (resI.2.getD j 0 : ℝ)| ≤
      (((Nat.choose (j + (pPass + 1)) (pPass + 1) - 1) * M ^ j : ℕ) : ℝ)) := by
  obtain ⟨h1, h2, hrem, hq⟩ := hornerPure_err hM1 hmBnd hlen herr
  refine ⟨h1, h2, ?_, hq⟩
  cases hlen0 : pR.length with
  | zero =>
    have hpR : pR = [] := List.eq_nil_of_length_eq_zero hlen0
    have hpI : pI = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hpR hpI; simp [realHorner, hornerPure]; positivity
  | succ k =>
    have hkLe : k ≤ dLen - 1 := by omega
    have hchLe : Nat.choose (k + (pPass + 1)) (pPass + 1) ≤ Nat.choose (dLen + pPass) (pPass + 1) :=
      Nat.choose_le_choose (pPass + 1) (by omega)
    have hpowLe : M ^ k ≤ M ^ (dLen - 1) := Nat.pow_le_pow_right hM1 hkLe
    have hnatLe : (Nat.choose (k + (pPass + 1)) (pPass + 1) - 1) * M ^ k ≤
        (Nat.choose (dLen + pPass) (pPass + 1) - 1) * M ^ (dLen - 1) :=
      Nat.mul_le_mul (Nat.sub_le_sub_right hchLe 1) hpowLe
    have hR : (((Nat.choose (k + (pPass + 1)) (pPass + 1) - 1) * M ^ k : ℕ) : ℝ) ≤
        (((Nat.choose (dLen + pPass) (pPass + 1) - 1) * M ^ (dLen - 1) : ℕ) : ℝ) := by
      exact_mod_cast hnatLe
    rw [hlen0, Nat.add_sub_cancel] at hrem
    exact hrem.trans hR

private theorem polyDeg3Lower1IntFinish_sound {wLo wHi b0Hi rem4Hi : ℕ} {a1 a2 a3 : ℤ} {ea1 ea2 ea3 : ℕ}
    {res : Poly3} {w r0R v1 v2 v3 δ u val : ℝ}
    (hwLe : wLo ≤ wHi) (hwNonneg : 0 ≤ w) (hwLoR : (wLo : ℝ) / S ≤ w) (hwHiR : w ≤ (wHi : ℝ) / S)
    (hb0HiPos : 0 < b0Hi) (hb0MaxLe : b0Hi ≤ S_LOG_MAX)
    (hr0Ne : r0R ≠ 0) (hr0Le : |r0R| ≤ (b0Hi : ℝ) / S)
    (hv1_err : |v1 - (a1 : ℝ) / S| ≤ (ea1 : ℝ) / S)
    (hv2_err : |v2 - (a2 : ℝ) / S| ≤ (ea2 : ℝ) / S)
    (hv3_err : |v3 - (a3 : ℝ) / S| ≤ (ea3 : ℝ) / S)
    (hδ_abs : |δ| ≤ (rem4Hi : ℝ) / S)
    (hu : |u| ≤ 1)
    (hPolyId : val / r0R = 1 + (v1 * u + v2 * u ^ 2 + v3 * u ^ 3) + δ * u ^ 4)
    (hstepEq : polyDeg3Lower1IntFinish wLo wHi b0Hi rem4Hi a1 a2 a3 ea1 ea2 ea3 = some res) :
    ∃ c0 c1 c2 c3 : ℝ, InIv c0 res.1 ∧ InIv c1 res.2.1 ∧ InIv c2 res.2.2.1 ∧ InIv c3 res.2.2.2 ∧
      c0 + c1 * u + c2 * u ^ 2 + c3 * u ^ 3 ≤ -(w * Real.log |val|) := by
  let a1h := Nat.add a1.natAbs ea1
  let a2h := Nat.add a2.natAbs ea2
  let a3h := Nat.add a3.natAbs ea3
  let rho3Hi := Nat.add a1h (Nat.add a2h a3h)
  let rhoHi := Nat.add rho3Hi rem4Hi
  delta polyDeg3Lower1IntFinish at hstepEq
  cases hrho : Nat.ble (Nat.mul 8 rhoHi) S with
  | false =>
    change (match Nat.ble (Nat.mul 8 rhoHi) S with | false => none | true => _) = some res at hstepEq
    rw [hrho] at hstepEq; cases hstepEq
  | true =>
    change (match Nat.ble (Nat.mul 8 rhoHi) S with | false => none | true => _) = some res at hstepEq
    rw [hrho] at hstepEq
    let a1_2 := intDivPos (Int.mul a1 a1) S
    let p1 := a1
    let p2 := Int.sub a2 (intDivPos a1_2 2)
    let p3 := Int.add (Int.sub a3 (intDivPos (Int.mul a1 a2) S)) (intDivPos (Int.mul a1 a1_2) S_3)
    let ep1 := ea1
    let ep2 := Nat.add ea2 (Nat.add 2 (mulCeilSP a1h ea1))
    let e12 := Nat.add 1 (Nat.add (mulCeilSP a1h ea2) (mulCeilSP a2h ea1))
    let e13 := Nat.add 2 (mulCeilSP (mulCeilSP a1h a1h) ea1)
    let ep3 := Nat.add ea3 (Nat.add e12 e13)
    let u2Rem := divCeilNat (Nat.add (Nat.mul 2 (mulCeilSP a1h a3h))
      (Nat.add (mulCeilSP a2h a2h) (Nat.add (Nat.mul 2 (mulCeilSP a2h a3h)) (mulCeilSP a3h a3h)))) 2
    let r3_2 := mulCeilSP rho3Hi rho3Hi
    let r3_3 := mulCeilSP r3_2 rho3Hi
    let d23 := Nat.add a2h a3h
    let u3Rem := divCeilNat (mulCeilSP d23 (Nat.add r3_2 (Nat.add (mulCeilSP rho3Hi a1h) (mulCeilSP a1h a1h)))) 3
    let r3_4 := mulCeilSP r3_3 rho3Hi
    let tLog3 := divCeilNat (Nat.mul r3_4 S) (Nat.mul 4 (Nat.sub S rho3Hi))
    let tRem4 := match Nat.beq rem4Hi 0 with
      | true => 0
      | false => divCeilNat (Nat.mul rem4Hi S) (Nat.sub S rhoHi)
    let lb0Hi := Int.sub (Int.ofNat (logDivBiased b0Hi S).2) LOG_BIAS_I
    let p0Hi := Int.add lb0Hi (Int.ofNat (Nat.add (Nat.add u2Rem u3Rem)
      (Nat.add (Nat.add tLog3 tRem4) (Nat.add ep1 (Nat.add ep2 ep3)))))
    let negWLo := Int.neg (Int.ofNat wLo)
    let dW := Nat.sub wHi wLo
    let c0 := intDivPos (Int.mul negWLo p0Hi) S
    let c1 := intDivPos (Int.mul negWLo p1) S
    let c2 := intDivPos (Int.mul negWLo p2) S
    let c3 := intDivPos (Int.mul negWLo p3) S
    let sumP := Nat.add p0Hi.natAbs (Nat.add p1.natAbs (Nat.add p2.natAbs p3.natAbs))
    let errW := Nat.add 4 (mulCeilSP dW sumP)
    let c0Lo := Int.sub c0 (Int.ofNat errW)
    have hrhoLt : rhoHi < S := by
      have h := Nat.ble_eq.mp hrho
      have hS8 : 8 ≤ S := by decide
      change 8 * rhoHi ≤ S at h; omega
    have hrho3Lt : rho3Hi < S := by change rho3Hi + rem4Hi < S at hrhoLt; omega
    have hresEq : ((c0Lo, c0Lo), (c1, c1), (c2, c2), (c3, c3)) = res := Option.some.inj hstepEq
    clear hstepEq
    rw [← hresEq]
    have hv1_abs : |v1| ≤ (a1h : ℝ) / S := by
      have h1 := abs_sub_abs_le_abs_sub v1 ((a1 : ℝ) / S)
      rw [abs_div, abs_of_pos Sr_pos, ← int_natAbs_cast_eq a1] at h1
      have hcast : (a1h : ℝ) / S = (a1.natAbs : ℝ) / S + (ea1 : ℝ) / S := by
        dsimp only [a1h]; change ((a1.natAbs + ea1 : ℕ) : ℝ) / S = _; push_cast; rw [add_div]
      linarith only [h1, hv1_err, hcast]
    have hv2_abs : |v2| ≤ (a2h : ℝ) / S := by
      have h1 := abs_sub_abs_le_abs_sub v2 ((a2 : ℝ) / S)
      rw [abs_div, abs_of_pos Sr_pos, ← int_natAbs_cast_eq a2] at h1
      have hcast : (a2h : ℝ) / S = (a2.natAbs : ℝ) / S + (ea2 : ℝ) / S := by
        dsimp only [a2h]; change ((a2.natAbs + ea2 : ℕ) : ℝ) / S = _; push_cast; rw [add_div]
      linarith only [h1, hv2_err, hcast]
    have hv3_abs : |v3| ≤ (a3h : ℝ) / S := by
      have h1 := abs_sub_abs_le_abs_sub v3 ((a3 : ℝ) / S)
      rw [abs_div, abs_of_pos Sr_pos, ← int_natAbs_cast_eq a3] at h1
      have hcast : (a3h : ℝ) / S = (a3.natAbs : ℝ) / S + (ea3 : ℝ) / S := by
        dsimp only [a3h]; change ((a3.natAbs + ea3 : ℕ) : ℝ) / S = _; push_cast; rw [add_div]
      linarith only [h1, hv3_err, hcast]
    have ha1_abs : |(a1 : ℝ) / S| ≤ (a1h : ℝ) / S := by
      rw [abs_div, abs_of_pos Sr_pos, ← int_natAbs_cast_eq a1]
      exact div_le_div_of_nonneg_right (by exact_mod_cast (Nat.le_add_right a1.natAbs ea1)) Sr_pos.le
    have ha2_abs : |(a2 : ℝ) / S| ≤ (a2h : ℝ) / S := by
      rw [abs_div, abs_of_pos Sr_pos, ← int_natAbs_cast_eq a2]
      exact div_le_div_of_nonneg_right (by exact_mod_cast (Nat.le_add_right a2.natAbs ea2)) Sr_pos.le
    set y := v1 * u + v2 * u ^ 2 + v3 * u ^ 3
    set z := y + δ * u ^ 4
    have hrho3R : (rho3Hi : ℝ) / S < 1 := (div_lt_one Sr_pos).mpr (by exact_mod_cast hrho3Lt)
    have hrhoR : (rhoHi : ℝ) / S < 1 := (div_lt_one Sr_pos).mpr (by exact_mod_cast hrhoLt)
    have hyBnd : |y| ≤ (rho3Hi : ℝ) / S := by
      have ht1 := abs_add_le (v1 * u + v2 * u ^ 2) (v3 * u ^ 3)
      have ht2 := abs_add_le (v1 * u) (v2 * u ^ 2)
      have hu1 : |v1 * u| ≤ (a1h : ℝ) / S := by rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) hu).trans hv1_abs
      have hu2 : |v2 * u ^ 2| ≤ (a2h : ℝ) / S := by rw [abs_mul, abs_pow]; exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg u) hu)).trans hv2_abs
      have hu3 : |v3 * u ^ 3| ≤ (a3h : ℝ) / S := by rw [abs_mul, abs_pow]; exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg u) hu)).trans hv3_abs
      have hcast : (rho3Hi : ℝ) / S = (a1h : ℝ) / S + (a2h : ℝ) / S + (a3h : ℝ) / S := by
        dsimp only [rho3Hi]; change ((a1h + (a2h + a3h) : ℕ) : ℝ) / S = _; push_cast; ring
      linarith only [ht1, ht2, hu1, hu2, hu3, hcast]
    have hzBnd : |z| ≤ (rhoHi : ℝ) / S := by
      have ht := abs_add_le y (δ * u ^ 4)
      have hu4 : |δ * u ^ 4| ≤ (rem4Hi : ℝ) / S := by
        rw [abs_mul, abs_pow]; exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg u) hu)).trans hδ_abs
      have hcast : (rhoHi : ℝ) / S = (rho3Hi : ℝ) / S + (rem4Hi : ℝ) / S := by
        dsimp only [rhoHi]; change ((rho3Hi + rem4Hi : ℕ) : ℝ) / S = _; push_cast; rw [add_div]
      linarith only [ht, hyBnd, hu4, hcast]
    have h1zPos : 0 < 1 + z := by linarith only [(abs_le.mp hzBnd).1, hrhoR]
    have hLogSplit : Real.log |val| = Real.log |r0R| + Real.log (1 + z) := by
      have hAbs : |val| = |r0R| * (1 + z) := by
        have h1 : val = r0R * (1 + z) := by
          have := hPolyId; dsimp only [z, y] at this ⊢; field_simp [hr0Ne] at this; linarith only [this]
        rw [h1, abs_mul, abs_of_pos h1zPos]
      rw [hAbs, Real.log_mul (abs_pos.mpr hr0Ne).ne' h1zPos.ne']
    have hLogR0 : Real.log |r0R| ≤ (lb0Hi : ℝ) / S := by
      have hmono := Real.log_le_log (abs_pos.mpr hr0Ne) hr0Le
      obtain ⟨_, _, _, _, _, _, hLBI, _, hSLog, hS128⟩ := ode_consts_ok
      have hlogS : logS = S := rfl
      have hb0HiLt : b0Hi < logS * 2 ^ 128 := by
        rw [hlogS]
        exact Nat.lt_of_le_of_lt hb0MaxLe (by rw [← hSLog]; exact Nat.lt_succ_self _)
      have hlg := AuxCommon.logDivBiased_sound hb0HiPos S_pos hb0HiLt (hS128.trans (Nat.le_mul_of_pos_left _ hb0HiPos))
      rw [hlogS] at hlg
      have hlbR : (lb0Hi : ℝ) = ((logDivBiased b0Hi S).2 : ℝ) - (LOG_BIAS : ℝ) := by
        dsimp only [lb0Hi]; rw [hLBI]
        change ((((logDivBiased b0Hi S).2 : ℤ) - (LOG_BIAS : ℤ) : ℤ) : ℝ) = _; push_cast; ring
      rw [hlbR]; exact hmono.trans ((le_div_iff₀ Sr_pos).mpr (by linarith only [hlg.2]))
    have hRem4Err : |Real.log (1 + z) - Real.log (1 + y)| ≤ (tRem4 : ℝ) / S := by
      cases hr4 : Nat.beq rem4Hi 0 with
      | true =>
        have h0 : rem4Hi = 0 := by cases h1 : rem4Hi <;> simp_all
        have hδ0 : δ = 0 := by rw [h0] at hδ_abs; simp at hδ_abs; exact hδ_abs
        have hzy : z = y := by dsimp only [z]; rw [hδ0]; ring
        rw [hzy, sub_self, abs_zero]; positivity
      | false =>
        dsimp only [tRem4]; rw [hr4]; dsimp only
        have h1mPos : 0 < 1 - (rhoHi : ℝ) / S := by linarith only [hrhoR]
        have h1y : 1 - (rhoHi : ℝ) / S ≤ 1 + y := by
          have hle : (rho3Hi : ℝ) / S ≤ (rhoHi : ℝ) / S := div_le_div_of_nonneg_right (by exact_mod_cast (Nat.le_add_right rho3Hi rem4Hi)) Sr_pos.le
          linarith only [(abs_le.mp hyBnd).1, hle]
        have h1z : 1 - (rhoHi : ℝ) / S ≤ 1 + z := by linarith only [(abs_le.mp hzBnd).1]
        have h1 := abs_log_sub_log_le_div h1mPos h1z h1y
        have hzy : |1 + z - (1 + y)| ≤ (rem4Hi : ℝ) / S := by
          rw [show 1 + z - (1 + y) = δ * u ^ 4 by dsimp only [z]; ring, abs_mul, abs_pow]
          exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg u) hu)).trans hδ_abs
        have hdenPos : 0 < Nat.sub S rhoHi := by change 0 < S - rhoHi; omega
        have h3 : ((rem4Hi : ℝ) / S) / (1 - (rhoHi : ℝ) / S) = ((Nat.mul rem4Hi S : ℕ) : ℝ) / ((Nat.sub S rhoHi : ℕ) : ℝ) / S := by
          have hsub : ((Nat.sub S rhoHi : ℕ) : ℝ) = (S : ℝ) - (rhoHi : ℝ) := by
            change ((S - rhoHi : ℕ) : ℝ) = _; rw [Nat.cast_sub hrhoLt.le]
          rw [hsub]; change _ = ((rem4Hi * S : ℕ) : ℝ) / _ / S
          push_cast; field_simp [Sr_pos.ne', h1mPos.ne']
        exact (h1.trans (div_le_div_of_nonneg_right hzy h1mPos.le)).trans
          (by rw [h3]; exact div_le_div_of_nonneg_right (divCeilNat_le hdenPos) Sr_pos.le)
    have hLog3Err : |Real.log (1 + y) - (y - y ^ 2 / 2 + y ^ 3 / 3)| ≤ (tLog3 : ℝ) / S := by
      have hc := log_cubic_err hrho3R hyBnd
      have hr2 : ((rho3Hi : ℝ) / S) ^ 2 ≤ (r3_2 : ℝ) / S := by
        rw [sq, show (rho3Hi : ℝ) / S * ((rho3Hi : ℝ) / S) = ((rho3Hi : ℝ) * (rho3Hi : ℝ)) / S / S by ring]
        exact div_le_div_of_nonneg_right (mulCeilSP_le rho3Hi rho3Hi) Sr_pos.le
      have hr3 : ((rho3Hi : ℝ) / S) ^ 3 ≤ (r3_3 : ℝ) / S := by
        have h1 : ((rho3Hi : ℝ) / S) ^ 3 = ((rho3Hi : ℝ) / S) ^ 2 * ((rho3Hi : ℝ) / S) := by ring
        rw [h1]
        have hm := mul_le_mul_of_nonneg_right hr2 (by positivity : (0 : ℝ) ≤ (rho3Hi : ℝ) / S)
        have h2 : (r3_2 : ℝ) / S * ((rho3Hi : ℝ) / S) = ((r3_2 : ℝ) * (rho3Hi : ℝ)) / S / S := by ring
        exact hm.trans (by rw [h2]; exact div_le_div_of_nonneg_right (mulCeilSP_le r3_2 rho3Hi) Sr_pos.le)
      have hr4 : ((rho3Hi : ℝ) / S) ^ 4 ≤ (r3_4 : ℝ) / S := by
        have h1 : ((rho3Hi : ℝ) / S) ^ 4 = ((rho3Hi : ℝ) / S) ^ 3 * ((rho3Hi : ℝ) / S) := by ring
        rw [h1]
        have hm := mul_le_mul_of_nonneg_right hr3 (by positivity : (0 : ℝ) ≤ (rho3Hi : ℝ) / S)
        have h2 : (r3_3 : ℝ) / S * ((rho3Hi : ℝ) / S) = ((r3_3 : ℝ) * (rho3Hi : ℝ)) / S / S := by ring
        exact hm.trans (by rw [h2]; exact div_le_div_of_nonneg_right (mulCeilSP_le r3_3 rho3Hi) Sr_pos.le)
      have h1mPos : 0 < 1 - (rho3Hi : ℝ) / S := by linarith only [hrho3R]
      have hdenPos : 0 < Nat.mul 4 (Nat.sub S rho3Hi) := by change 0 < 4 * (S - rho3Hi); omega
      have h3 : ((r3_4 : ℝ) / S) / (4 * (1 - (rho3Hi : ℝ) / S)) =
          ((Nat.mul r3_4 S : ℕ) : ℝ) / ((Nat.mul 4 (Nat.sub S rho3Hi) : ℕ) : ℝ) / S := by
        have hsub : ((Nat.sub S rho3Hi : ℕ) : ℝ) = (S : ℝ) - (rho3Hi : ℝ) := by
          change ((S - rho3Hi : ℕ) : ℝ) = _; rw [Nat.cast_sub hrho3Lt.le]
        change _ = ((r3_4 * S : ℕ) : ℝ) / ((4 * (Nat.sub S rho3Hi) : ℕ) : ℝ) / S
        push_cast; rw [hsub]; field_simp [Sr_pos.ne', h1mPos.ne']
      exact hc.trans ((div_le_div_of_nonneg_right hr4 (by positivity)).trans
        (by rw [h3]; exact div_le_div_of_nonneg_right (divCeilNat_le hdenPos) Sr_pos.le))
    have hu2Err : |y ^ 2 / 2 - ((v1 ^ 2 / 2) * u ^ 2 + (v1 * v2) * u ^ 3)| ≤ (u2Rem : ℝ) / S := by
      have hrew : y ^ 2 / 2 - ((v1 ^ 2 / 2) * u ^ 2 + (v1 * v2) * u ^ 3) =
          (2 * (v1 * v3) * u ^ 4 + (v2 * v2) * u ^ 4 + 2 * (v2 * v3) * u ^ 5 + (v3 * v3) * u ^ 6) / 2 := by
        dsimp only [y]; ring
      rw [hrew, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hmulB : ∀ (x1 x2 : ℝ) (n1 n2 : ℕ), |x1| ≤ (n1 : ℝ) / S → |x2| ≤ (n2 : ℝ) / S →
          |x1 * x2| ≤ (mulCeilSP n1 n2 : ℝ) / S := fun x1 x2 n1 n2 hx1 hx2 => by
        rw [abs_mul]
        have hm := mul_le_mul hx1 hx2 (abs_nonneg _) (by positivity)
        have h1 : (n1 : ℝ) / S * ((n2 : ℝ) / S) = ((n1 : ℝ) * (n2 : ℝ)) / S / S := by ring
        exact hm.trans (by rw [h1]; exact div_le_div_of_nonneg_right (mulCeilSP_le n1 n2) Sr_pos.le)
      have h13 := hmulB v1 v3 a1h a3h hv1_abs hv3_abs
      have h22 := hmulB v2 v2 a2h a2h hv2_abs hv2_abs
      have h23 := hmulB v2 v3 a2h a3h hv2_abs hv3_abs
      have h33 := hmulB v3 v3 a3h a3h hv3_abs hv3_abs
      have ht1 := abs_add_le (2 * (v1 * v3) * u ^ 4 + (v2 * v2) * u ^ 4 + 2 * (v2 * v3) * u ^ 5) ((v3 * v3) * u ^ 6)
      have ht2 := abs_add_le (2 * (v1 * v3) * u ^ 4 + (v2 * v2) * u ^ 4) (2 * (v2 * v3) * u ^ 5)
      have ht3 := abs_add_le (2 * (v1 * v3) * u ^ 4) ((v2 * v2) * u ^ 4)
      have hp4 : |u ^ 4| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg u) hu
      have hp5 : |u ^ 5| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg u) hu
      have hp6 : |u ^ 6| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg u) hu
      have hb1 : |2 * (v1 * v3) * u ^ 4| ≤ 2 * ((mulCeilSP a1h a3h : ℝ) / S) := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact (mul_le_of_le_one_right (by positivity) hp4).trans (by linarith only [h13])
      have hb2 : |(v2 * v2) * u ^ 4| ≤ (mulCeilSP a2h a2h : ℝ) / S := by
        rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) hp4).trans h22
      have hb3 : |2 * (v2 * v3) * u ^ 5| ≤ 2 * ((mulCeilSP a2h a3h : ℝ) / S) := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact (mul_le_of_le_one_right (by positivity) hp5).trans (by linarith only [h23])
      have hb4 : |(v3 * v3) * u ^ 6| ≤ (mulCeilSP a3h a3h : ℝ) / S := by
        rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) hp6).trans h33
      set numU2 := Nat.add (Nat.mul 2 (mulCeilSP a1h a3h))
        (Nat.add (mulCeilSP a2h a2h) (Nat.add (Nat.mul 2 (mulCeilSP a2h a3h)) (mulCeilSP a3h a3h)))
      have hnumCast : (numU2 : ℝ) / S = 2 * ((mulCeilSP a1h a3h : ℝ) / S) + (mulCeilSP a2h a2h : ℝ) / S +
          2 * ((mulCeilSP a2h a3h : ℝ) / S) + (mulCeilSP a3h a3h : ℝ) / S := by
        dsimp only [numU2]
        change ((2 * mulCeilSP a1h a3h + (mulCeilSP a2h a2h + (2 * mulCeilSP a2h a3h + mulCeilSP a3h a3h)) : ℕ) : ℝ) / S = _
        push_cast; ring
      have hnumLe : |2 * (v1 * v3) * u ^ 4 + (v2 * v2) * u ^ 4 + 2 * (v2 * v3) * u ^ 5 + (v3 * v3) * u ^ 6| ≤ (numU2 : ℝ) / S := by
        linarith only [ht1, ht2, ht3, hb1, hb2, hb3, hb4, hnumCast]
      have hc := div_le_div_of_nonneg_right (divCeilNat_le (num := numU2) (by decide : 0 < 2)) Sr_pos.le
      have hdiv2 : (numU2 : ℝ) / S / 2 = (numU2 : ℝ) / ((2 : ℕ) : ℝ) / S := by norm_num; ring
      exact (div_le_div_of_nonneg_right hnumLe (by norm_num)).trans (by rw [hdiv2]; exact hc)
    have hu3Err : |y ^ 3 / 3 - (v1 ^ 3 / 3) * u ^ 3| ≤ (u3Rem : ℝ) / S := by
      have hrew : y ^ 3 / 3 - (v1 ^ 3 / 3) * u ^ 3 =
          ((v2 * u ^ 2 + v3 * u ^ 3) * (y ^ 2 + y * (v1 * u) + (v1 * u) ^ 2)) / 3 := by
        dsimp only [y]; ring
      rw [hrew, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_mul]
      have hd23B : |v2 * u ^ 2 + v3 * u ^ 3| ≤ (d23 : ℝ) / S := by
        have ht := abs_add_le (v2 * u ^ 2) (v3 * u ^ 3)
        have h2 : |v2 * u ^ 2| ≤ (a2h : ℝ) / S := by rw [abs_mul, abs_pow]; exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg u) hu)).trans hv2_abs
        have h3 : |v3 * u ^ 3| ≤ (a3h : ℝ) / S := by rw [abs_mul, abs_pow]; exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg u) hu)).trans hv3_abs
        have hc : (d23 : ℝ) / S = (a2h : ℝ) / S + (a3h : ℝ) / S := by
          dsimp only [d23]; change ((a2h + a3h : ℕ) : ℝ) / S = _; push_cast; rw [add_div]
        linarith only [ht, h2, h3, hc]
      set quad3 := Nat.add r3_2 (Nat.add (mulCeilSP rho3Hi a1h) (mulCeilSP a1h a1h))
      have hq3B : |y ^ 2 + y * (v1 * u) + (v1 * u) ^ 2| ≤ (quad3 : ℝ) / S := by
        have ht1 := abs_add_le (y ^ 2 + y * (v1 * u)) ((v1 * u) ^ 2)
        have ht2 := abs_add_le (y ^ 2) (y * (v1 * u))
        have hv1u : |v1 * u| ≤ (a1h : ℝ) / S := by rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) hu).trans hv1_abs
        have hA : |y ^ 2| ≤ (r3_2 : ℝ) / S := by
          rw [abs_pow, sq]
          have hm := mul_le_mul hyBnd hyBnd (abs_nonneg _) (by positivity)
          have h1 : (rho3Hi : ℝ) / S * ((rho3Hi : ℝ) / S) = ((rho3Hi : ℝ) * (rho3Hi : ℝ)) / S / S := by ring
          exact hm.trans (by rw [h1]; exact div_le_div_of_nonneg_right (mulCeilSP_le rho3Hi rho3Hi) Sr_pos.le)
        have hB : |y * (v1 * u)| ≤ (mulCeilSP rho3Hi a1h : ℝ) / S := by
          rw [abs_mul]
          have hm := mul_le_mul hyBnd hv1u (abs_nonneg _) (by positivity)
          have h1 : (rho3Hi : ℝ) / S * ((a1h : ℝ) / S) = ((rho3Hi : ℝ) * (a1h : ℝ)) / S / S := by ring
          exact hm.trans (by rw [h1]; exact div_le_div_of_nonneg_right (mulCeilSP_le rho3Hi a1h) Sr_pos.le)
        have hC : |(v1 * u) ^ 2| ≤ (mulCeilSP a1h a1h : ℝ) / S := by
          rw [abs_pow, sq]
          have hm := mul_le_mul hv1u hv1u (abs_nonneg _) (by positivity)
          have h1 : (a1h : ℝ) / S * ((a1h : ℝ) / S) = ((a1h : ℝ) * (a1h : ℝ)) / S / S := by ring
          exact hm.trans (by rw [h1]; exact div_le_div_of_nonneg_right (mulCeilSP_le a1h a1h) Sr_pos.le)
        have hc : (quad3 : ℝ) / S = (r3_2 : ℝ) / S + (mulCeilSP rho3Hi a1h : ℝ) / S + (mulCeilSP a1h a1h : ℝ) / S := by
          dsimp only [quad3]; change ((r3_2 + (mulCeilSP rho3Hi a1h + mulCeilSP a1h a1h) : ℕ) : ℝ) / S = _; push_cast; ring
        linarith only [ht1, ht2, hA, hB, hC, hc]
      have hprod : |v2 * u ^ 2 + v3 * u ^ 3| * |y ^ 2 + y * (v1 * u) + (v1 * u) ^ 2| ≤ (mulCeilSP d23 quad3 : ℝ) / S := by
        have hm := mul_le_mul hd23B hq3B (abs_nonneg _) (by positivity)
        have h1 : (d23 : ℝ) / S * ((quad3 : ℝ) / S) = ((d23 : ℝ) * (quad3 : ℝ)) / S / S := by ring
        exact hm.trans (by rw [h1]; exact div_le_div_of_nonneg_right (mulCeilSP_le d23 quad3) Sr_pos.le)
      have hc := div_le_div_of_nonneg_right (divCeilNat_le (num := mulCeilSP d23 quad3) (by decide : 0 < 3)) Sr_pos.le
      have hdiv3 : (mulCeilSP d23 quad3 : ℝ) / S / 3 = (mulCeilSP d23 quad3 : ℝ) / ((3 : ℕ) : ℝ) / S := by norm_num; ring
      exact (div_le_div_of_nonneg_right hprod (by norm_num)).trans (by rw [hdiv3]; exact hc)
    have ha1_2_err : |((a1 : ℝ) / S) ^ 2 - (a1_2 : ℝ) / S| ≤ 1 / S := by
      have hd := intDivPos_abs_err (Int.mul a1 a1) S_pos
      have hrew : ((a1 : ℝ) / S) ^ 2 - (a1_2 : ℝ) / S = (((Int.mul a1 a1 : ℤ) : ℝ) / S - (a1_2 : ℝ)) / S := by
        change ((a1 : ℝ) / S) ^ 2 - (a1_2 : ℝ) / S = (((a1 * a1 : ℤ) : ℝ) / S - (a1_2 : ℝ)) / S
        push_cast; field_simp [Sr_pos.ne']
      rw [hrew, abs_div, abs_of_pos Sr_pos]; exact div_le_div_of_nonneg_right hd Sr_pos.le
    have hep2 : |(v2 - v1 ^ 2 / 2) - (p2 : ℝ) / S| ≤ (ep2 : ℝ) / S := by
      have hsq : |v1 ^ 2 / 2 - ((a1 : ℝ) / S) ^ 2 / 2| ≤ (mulCeilSP a1h ea1 : ℝ) / S := by
        have hrew : v1 ^ 2 / 2 - ((a1 : ℝ) / S) ^ 2 / 2 = ((v1 + (a1 : ℝ) / S) / 2) * (v1 - (a1 : ℝ) / S) := by ring
        rw [hrew, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hsum : |v1 + (a1 : ℝ) / S| / 2 ≤ (a1h : ℝ) / S := by
          have ht := abs_add_le v1 ((a1 : ℝ) / S); linarith only [ht, hv1_abs, ha1_abs]
        have hm := mul_le_mul hsum hv1_err (abs_nonneg _) (by positivity)
        have h1 : (a1h : ℝ) / S * ((ea1 : ℝ) / S) = ((a1h : ℝ) * (ea1 : ℝ)) / S / S := by ring
        exact hm.trans (by rw [h1]; exact div_le_div_of_nonneg_right (mulCeilSP_le a1h ea1) Sr_pos.le)
      have hdiv2 := intDivPos_abs_err a1_2 (by decide : 0 < 2)
      have hrnd : |((a1 : ℝ) / S) ^ 2 / 2 - (intDivPos a1_2 2 : ℝ) / S| ≤ (2 : ℝ) / S := by
        have hrew : ((a1 : ℝ) / S) ^ 2 / 2 - (intDivPos a1_2 2 : ℝ) / S =
            (((a1 : ℝ) / S) ^ 2 - (a1_2 : ℝ) / S) / 2 + ((a1_2 : ℝ) / ((2 : ℕ) : ℝ) - (intDivPos a1_2 2 : ℝ)) / S := by
          norm_num; ring
        rw [hrew]
        have ht := abs_add_le ((((a1 : ℝ) / S) ^ 2 - (a1_2 : ℝ) / S) / 2)
          (((a1_2 : ℝ) / ((2 : ℕ) : ℝ) - (intDivPos a1_2 2 : ℝ)) / S)
        have h1 : |(((a1 : ℝ) / S) ^ 2 - (a1_2 : ℝ) / S) / 2| ≤ (1 : ℝ) / (2 * S) := by
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          have h1' := div_le_div_of_nonneg_right ha1_2_err (by norm_num : (0 : ℝ) ≤ 2)
          linarith only [h1', show 1 / (S : ℝ) / 2 = 1 / (2 * (S : ℝ)) by ring]
        have h2 : |((a1_2 : ℝ) / ((2 : ℕ) : ℝ) - (intDivPos a1_2 2 : ℝ)) / S| ≤ (1 : ℝ) / S := by
          rw [abs_div, abs_of_pos Sr_pos]; exact div_le_div_of_nonneg_right hdiv2 Sr_pos.le
        have hle2 : 1 / (2 * (S : ℝ)) + 1 / (S : ℝ) ≤ 2 / (S : ℝ) := by
          rw [show 1 / (2 * (S : ℝ)) = (1 / 2) / (S : ℝ) by ring, ← add_div]
          exact div_le_div_of_nonneg_right (by norm_num) Sr_pos.le
        linarith only [ht, h1, h2, hle2]
      have hp2R : (p2 : ℝ) / S = (a2 : ℝ) / S - (intDivPos a1_2 2 : ℝ) / S := by
        dsimp only [p2]; change ((a2 - intDivPos a1_2 2 : ℤ) : ℝ) / S = _; push_cast; rw [sub_div]
      have hrew : (v2 - v1 ^ 2 / 2) - (p2 : ℝ) / S =
          (v2 - (a2 : ℝ) / S) - (v1 ^ 2 / 2 - ((a1 : ℝ) / S) ^ 2 / 2) - (((a1 : ℝ) / S) ^ 2 / 2 - (intDivPos a1_2 2 : ℝ) / S) := by
        rw [hp2R]; ring
      rw [hrew]
      have ht1 := abs_sub ((v2 - (a2 : ℝ) / S) - (v1 ^ 2 / 2 - ((a1 : ℝ) / S) ^ 2 / 2))
        (((a1 : ℝ) / S) ^ 2 / 2 - (intDivPos a1_2 2 : ℝ) / S)
      have ht2 := abs_sub (v2 - (a2 : ℝ) / S) (v1 ^ 2 / 2 - ((a1 : ℝ) / S) ^ 2 / 2)
      have hc : (ep2 : ℝ) / S = (ea2 : ℝ) / S + 2 / S + (mulCeilSP a1h ea1 : ℝ) / S := by
        dsimp only [ep2]; change ((ea2 + (2 + mulCeilSP a1h ea1) : ℕ) : ℝ) / S = _; push_cast; ring
      linarith only [ht1, ht2, hv2_err, hsq, hrnd, hc]
    have hep3 : |(v3 - v1 * v2 + v1 ^ 3 / 3) - (p3 : ℝ) / S| ≤ (ep3 : ℝ) / S := by
      have h12 : |v1 * v2 - (intDivPos (Int.mul a1 a2) S : ℝ) / S| ≤ (e12 : ℝ) / S := by
        have hrew : v1 * v2 - (intDivPos (Int.mul a1 a2) S : ℝ) / S =
            v1 * (v2 - (a2 : ℝ) / S) + ((a2 : ℝ) / S) * (v1 - (a1 : ℝ) / S) +
            (((Int.mul a1 a2 : ℤ) : ℝ) / S - (intDivPos (Int.mul a1 a2) S : ℝ)) / S := by
          change v1 * v2 - _ = _ + _ + (((a1 * a2 : ℤ) : ℝ) / S - _) / S
          push_cast; field_simp [Sr_pos.ne']; ring
        rw [hrew]
        have ht1 := abs_add_le (v1 * (v2 - (a2 : ℝ) / S) + ((a2 : ℝ) / S) * (v1 - (a1 : ℝ) / S))
          ((((Int.mul a1 a2 : ℤ) : ℝ) / S - (intDivPos (Int.mul a1 a2) S : ℝ)) / S)
        have ht2 := abs_add_le (v1 * (v2 - (a2 : ℝ) / S)) (((a2 : ℝ) / S) * (v1 - (a1 : ℝ) / S))
        have hA : |v1 * (v2 - (a2 : ℝ) / S)| ≤ (mulCeilSP a1h ea2 : ℝ) / S := by
          rw [abs_mul]
          have hm := mul_le_mul hv1_abs hv2_err (abs_nonneg _) (by positivity)
          have h1 : (a1h : ℝ) / S * ((ea2 : ℝ) / S) = ((a1h : ℝ) * (ea2 : ℝ)) / S / S := by ring
          exact hm.trans (by rw [h1]; exact div_le_div_of_nonneg_right (mulCeilSP_le a1h ea2) Sr_pos.le)
        have hB : |((a2 : ℝ) / S) * (v1 - (a1 : ℝ) / S)| ≤ (mulCeilSP a2h ea1 : ℝ) / S := by
          rw [abs_mul]
          have hm := mul_le_mul ha2_abs hv1_err (abs_nonneg _) (by positivity)
          have h1 : (a2h : ℝ) / S * ((ea1 : ℝ) / S) = ((a2h : ℝ) * (ea1 : ℝ)) / S / S := by ring
          exact hm.trans (by rw [h1]; exact div_le_div_of_nonneg_right (mulCeilSP_le a2h ea1) Sr_pos.le)
        have hC : |(((Int.mul a1 a2 : ℤ) : ℝ) / S - (intDivPos (Int.mul a1 a2) S : ℝ)) / S| ≤ 1 / S := by
          rw [abs_div, abs_of_pos Sr_pos]
          exact div_le_div_of_nonneg_right (intDivPos_abs_err (Int.mul a1 a2) S_pos) Sr_pos.le
        have hc : (e12 : ℝ) / S = 1 / S + (mulCeilSP a1h ea2 : ℝ) / S + (mulCeilSP a2h ea1 : ℝ) / S := by
          dsimp only [e12]; change ((1 + (mulCeilSP a1h ea2 + mulCeilSP a2h ea1) : ℕ) : ℝ) / S = _; push_cast; ring
        linarith only [ht1, ht2, hA, hB, hC, hc]
      have h13 : |v1 ^ 3 / 3 - (intDivPos (Int.mul a1 a1_2) S_3 : ℝ) / S| ≤ (e13 : ℝ) / S := by
        have hS3 : S_3 = 3 * S := by decide
        have hS3pos : 0 < S_3 := by rw [hS3]; have := S_pos; omega
        have ha1Lt1 : |(a1 : ℝ) / S| ≤ 1 := by
          have hle : (a1h : ℝ) / S ≤ (rho3Hi : ℝ) / S :=
            div_le_div_of_nonneg_right (by exact_mod_cast (Nat.le_add_right a1h (Nat.add a2h a3h))) Sr_pos.le
          linarith only [ha1_abs, hle, hrho3R]
        have hcub : |v1 ^ 3 / 3 - ((a1 : ℝ) / S) ^ 3 / 3| ≤ (mulCeilSP (mulCeilSP a1h a1h) ea1 : ℝ) / S := by
          have hrew : v1 ^ 3 / 3 - ((a1 : ℝ) / S) ^ 3 / 3 =
              ((v1 ^ 2 + v1 * ((a1 : ℝ) / S) + ((a1 : ℝ) / S) ^ 2) / 3) * (v1 - (a1 : ℝ) / S) := by ring
          rw [hrew, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
          have hq : |v1 ^ 2 + v1 * ((a1 : ℝ) / S) + ((a1 : ℝ) / S) ^ 2| / 3 ≤ (mulCeilSP a1h a1h : ℝ) / S := by
            have ht1 := abs_add_le (v1 ^ 2 + v1 * ((a1 : ℝ) / S)) (((a1 : ℝ) / S) ^ 2)
            have ht2 := abs_add_le (v1 ^ 2) (v1 * ((a1 : ℝ) / S))
            have hsq1 : |v1 ^ 2| ≤ ((a1h : ℝ) / S) ^ 2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hv1_abs 2
            have hsq2 : |v1 * ((a1 : ℝ) / S)| ≤ ((a1h : ℝ) / S) ^ 2 := by
              rw [abs_mul, sq]; exact mul_le_mul hv1_abs ha1_abs (abs_nonneg _) (by positivity)
            have hsq3 : |((a1 : ℝ) / S) ^ 2| ≤ ((a1h : ℝ) / S) ^ 2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) ha1_abs 2
            have hc := div_le_div_of_nonneg_right (mulCeilSP_le a1h a1h) Sr_pos.le
            have h1 : ((a1h : ℝ) / S) ^ 2 = ((a1h : ℝ) * (a1h : ℝ)) / S / S := by ring
            linarith only [ht1, ht2, hsq1, hsq2, hsq3, hc, h1]
          have hm := mul_le_mul hq hv1_err (abs_nonneg _) (by positivity)
          have h1 : (mulCeilSP a1h a1h : ℝ) / S * ((ea1 : ℝ) / S) = ((mulCeilSP a1h a1h : ℝ) * (ea1 : ℝ)) / S / S := by ring
          exact hm.trans (by rw [h1]; exact div_le_div_of_nonneg_right (mulCeilSP_le (mulCeilSP a1h a1h) ea1) Sr_pos.le)
        have hrnd : |((a1 : ℝ) / S) ^ 3 / 3 - (intDivPos (Int.mul a1 a1_2) S_3 : ℝ) / S| ≤ (2 : ℝ) / S := by
          have hrew : ((a1 : ℝ) / S) ^ 3 / 3 - (intDivPos (Int.mul a1 a1_2) S_3 : ℝ) / S =
              (((a1 : ℝ) / S) / 3) * (((a1 : ℝ) / S) ^ 2 - (a1_2 : ℝ) / S) +
              (((Int.mul a1 a1_2 : ℤ) : ℝ) / (S_3 : ℝ) - (intDivPos (Int.mul a1 a1_2) S_3 : ℝ)) / S := by
            rw [hS3]
            change _ = _ + (((a1 * a1_2 : ℤ) : ℝ) / ((3 * S : ℕ) : ℝ) - _) / S
            push_cast; field_simp [Sr_pos.ne']; ring
          rw [hrew]
          have ht := abs_add_le ((((a1 : ℝ) / S) / 3) * (((a1 : ℝ) / S) ^ 2 - (a1_2 : ℝ) / S))
            ((((Int.mul a1 a1_2 : ℤ) : ℝ) / (S_3 : ℝ) - (intDivPos (Int.mul a1 a1_2) S_3 : ℝ)) / S)
          have h1 : |(((a1 : ℝ) / S) / 3) * (((a1 : ℝ) / S) ^ 2 - (a1_2 : ℝ) / S)| ≤ (1 : ℝ) / S := by
            rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
            have hle3 : |(a1 : ℝ) / S| / 3 ≤ 1 := by linarith only [ha1Lt1]
            exact (mul_le_of_le_one_left (abs_nonneg _) hle3).trans ha1_2_err
          have h2 : |(((Int.mul a1 a1_2 : ℤ) : ℝ) / (S_3 : ℝ) - (intDivPos (Int.mul a1 a1_2) S_3 : ℝ)) / S| ≤ (1 : ℝ) / S := by
            rw [abs_div, abs_of_pos Sr_pos]
            exact div_le_div_of_nonneg_right (intDivPos_abs_err (Int.mul a1 a1_2) hS3pos) Sr_pos.le
          have h2S : (2 : ℝ) / S = 1 / S + 1 / S := by ring
          linarith only [ht, h1, h2, h2S]
        have htri := abs_sub_le (v1 ^ 3 / 3) (((a1 : ℝ) / S) ^ 3 / 3) ((intDivPos (Int.mul a1 a1_2) S_3 : ℝ) / S)
        have hc : (e13 : ℝ) / S = 2 / S + (mulCeilSP (mulCeilSP a1h a1h) ea1 : ℝ) / S := by
          dsimp only [e13]; change ((2 + mulCeilSP (mulCeilSP a1h a1h) ea1 : ℕ) : ℝ) / S = _; push_cast; rw [add_div]
        linarith only [htri, hcub, hrnd, hc]
      have hp3R : (p3 : ℝ) / S = (a3 : ℝ) / S - (intDivPos (Int.mul a1 a2) S : ℝ) / S + (intDivPos (Int.mul a1 a1_2) S_3 : ℝ) / S := by
        dsimp only [p3]
        change (((a3 - intDivPos (Int.mul a1 a2) S) + intDivPos (Int.mul a1 a1_2) S_3 : ℤ) : ℝ) / S = _
        push_cast; ring
      have hrew : (v3 - v1 * v2 + v1 ^ 3 / 3) - (p3 : ℝ) / S =
          (v3 - (a3 : ℝ) / S) - (v1 * v2 - (intDivPos (Int.mul a1 a2) S : ℝ) / S) +
          (v1 ^ 3 / 3 - (intDivPos (Int.mul a1 a1_2) S_3 : ℝ) / S) := by
        rw [hp3R]; ring
      rw [hrew]
      have ht1 := abs_add_le ((v3 - (a3 : ℝ) / S) - (v1 * v2 - (intDivPos (Int.mul a1 a2) S : ℝ) / S))
        (v1 ^ 3 / 3 - (intDivPos (Int.mul a1 a1_2) S_3 : ℝ) / S)
      have ht2 := abs_sub (v3 - (a3 : ℝ) / S) (v1 * v2 - (intDivPos (Int.mul a1 a2) S : ℝ) / S)
      have hc : (ep3 : ℝ) / S = (ea3 : ℝ) / S + (e12 : ℝ) / S + (e13 : ℝ) / S := by
        dsimp only [ep3]; change ((ea3 + (e12 + e13) : ℕ) : ℝ) / S = _; push_cast; ring
      linarith only [ht1, ht2, hv3_err, h12, h13, hc]
    set R_u := (p0Hi : ℝ) / S + ((p1 : ℝ) / S) * u + ((p2 : ℝ) / S) * u ^ 2 + ((p3 : ℝ) / S) * u ^ 3
    have hLogUb : Real.log |val| ≤ R_u := by
      have hp0R : (p0Hi : ℝ) / S = (lb0Hi : ℝ) / S + (u2Rem : ℝ) / S + (u3Rem : ℝ) / S +
          (tLog3 : ℝ) / S + (tRem4 : ℝ) / S + (ep1 : ℝ) / S + (ep2 : ℝ) / S + (ep3 : ℝ) / S := by
        dsimp only [p0Hi]
        change ((lb0Hi + ((((u2Rem + u3Rem) + ((tLog3 + tRem4) + (ep1 + (ep2 + ep3)))) : ℕ) : ℤ) : ℤ) : ℝ) / S = _
        push_cast; ring
      have hP1u : |(v1 - (p1 : ℝ) / S) * u| ≤ (ep1 : ℝ) / S := by
        rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) hu).trans hv1_err
      have hP2u : |((v2 - v1 ^ 2 / 2) - (p2 : ℝ) / S) * u ^ 2| ≤ (ep2 : ℝ) / S := by
        rw [abs_mul, abs_pow]; exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg u) hu)).trans hep2
      have hP3u : |((v3 - v1 * v2 + v1 ^ 3 / 3) - (p3 : ℝ) / S) * u ^ 3| ≤ (ep3 : ℝ) / S := by
        rw [abs_mul, abs_pow]; exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg u) hu)).trans hep3
      have hdiff : Real.log |val| - R_u =
          (Real.log |r0R| - (lb0Hi : ℝ) / S) +
          (Real.log (1 + z) - Real.log (1 + y)) +
          (Real.log (1 + y) - (y - y ^ 2 / 2 + y ^ 3 / 3)) -
          (y ^ 2 / 2 - ((v1 ^ 2 / 2) * u ^ 2 + (v1 * v2) * u ^ 3)) +
          (y ^ 3 / 3 - (v1 ^ 3 / 3) * u ^ 3) +
          (v1 - (p1 : ℝ) / S) * u +
          ((v2 - v1 ^ 2 / 2) - (p2 : ℝ) / S) * u ^ 2 +
          ((v3 - v1 * v2 + v1 ^ 3 / 3) - (p3 : ℝ) / S) * u ^ 3 -
          ((u2Rem : ℝ) / S + (u3Rem : ℝ) / S + (tLog3 : ℝ) / S + (tRem4 : ℝ) / S +
            (ep1 : ℝ) / S + (ep2 : ℝ) / S + (ep3 : ℝ) / S) := by
        rw [hLogSplit]; dsimp only [R_u, y]; rw [hp0R]; ring
      have h1 := (abs_le.mp hRem4Err).2
      have h2 := (abs_le.mp hLog3Err).2
      have h3 := (abs_le.mp hu2Err).1
      have h4 := (abs_le.mp hu3Err).2
      have h5 := (abs_le.mp hP1u).2
      have h6 := (abs_le.mp hP2u).2
      have h7 := (abs_le.mp hP3u).2
      linarith only [hdiff, hLogR0, h1, h2, h3, h4, h5, h6, h7]
    have hPtIv : ∀ (q : ℤ), InIv ((q : ℝ) / S) (q, q) := fun q => by
      rw [InIv, mul_div_cancel₀ _ Sr_pos.ne']; exact ⟨le_rfl, le_rfl⟩
    refine ⟨(c0Lo : ℝ) / S, (c1 : ℝ) / S, (c2 : ℝ) / S, (c3 : ℝ) / S,
      hPtIv c0Lo, hPtIv c1, hPtIv c2, hPtIv c3, ?_⟩
    have hnegWLoR : (negWLo : ℝ) = -(wLo : ℝ) := by
      dsimp only [negWLo]; change ((-(wLo : ℤ) : ℤ) : ℝ) = _; push_cast; ring
    have hRuBnd : |R_u| ≤ (sumP : ℝ) / S := by
      dsimp only [R_u]
      have ht1 := abs_add_le ((p0Hi : ℝ) / S + (p1 : ℝ) / S * u + (p2 : ℝ) / S * u ^ 2) ((p3 : ℝ) / S * u ^ 3)
      have ht2 := abs_add_le ((p0Hi : ℝ) / S + (p1 : ℝ) / S * u) ((p2 : ℝ) / S * u ^ 2)
      have ht3 := abs_add_le ((p0Hi : ℝ) / S) ((p1 : ℝ) / S * u)
      have h0 : |(p0Hi : ℝ) / S| = (p0Hi.natAbs : ℝ) / S := by rw [abs_div, abs_of_pos Sr_pos, int_natAbs_cast_eq]
      have h1 : |(p1 : ℝ) / S * u| ≤ (p1.natAbs : ℝ) / S := by
        rw [abs_mul, abs_div, abs_of_pos Sr_pos, int_natAbs_cast_eq]; exact mul_le_of_le_one_right (by positivity) hu
      have h2 : |(p2 : ℝ) / S * u ^ 2| ≤ (p2.natAbs : ℝ) / S := by
        rw [abs_mul, abs_div, abs_of_pos Sr_pos, int_natAbs_cast_eq, abs_pow]
        exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg u) hu)
      have h3 : |(p3 : ℝ) / S * u ^ 3| ≤ (p3.natAbs : ℝ) / S := by
        rw [abs_mul, abs_div, abs_of_pos Sr_pos, int_natAbs_cast_eq, abs_pow]
        exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg u) hu)
      have hc : (sumP : ℝ) / S = (p0Hi.natAbs : ℝ) / S + (p1.natAbs : ℝ) / S + (p2.natAbs : ℝ) / S + (p3.natAbs : ℝ) / S := by
        dsimp only [sumP]; change ((p0Hi.natAbs + (p1.natAbs + (p2.natAbs + p3.natAbs)) : ℕ) : ℝ) / S = _; push_cast; ring
      linarith only [ht1, ht2, ht3, h0, h1, h2, h3, hc]
    have hNegW : -w * R_u ≤ -(w * Real.log |val|) := by
      have hm := mul_le_mul_of_nonneg_left hLogUb hwNonneg; linarith only [hm]
    have hDwTerm : |(-(w - (wLo : ℝ) / S)) * R_u| ≤ (mulCeilSP dW sumP : ℝ) / S := by
      have hdWR : (dW : ℝ) / S = (wHi : ℝ) / S - (wLo : ℝ) / S := by
        dsimp only [dW]; change ((wHi - wLo : ℕ) : ℝ) / S = _; rw [Nat.cast_sub hwLe, sub_div]
      have hdwBnd : |w - (wLo : ℝ) / S| ≤ (dW : ℝ) / S := by rw [abs_of_nonneg (by linarith only [hwLoR])]; linarith only [hwHiR, hdWR]
      rw [abs_mul, abs_neg]
      have hm := mul_le_mul hdwBnd hRuBnd (abs_nonneg _) (by positivity)
      have hc := div_le_div_of_nonneg_right (mulCeilSP_le dW sumP) Sr_pos.le
      have h1 : (dW : ℝ) / S * ((sumP : ℝ) / S) = ((dW : ℝ) * (sumP : ℝ)) / S / S := by ring
      linarith only [hm, hc, h1]
    have hRnd : ∀ (q : ℤ), |(-(wLo : ℝ) / S) * ((q : ℝ) / S) - (intDivPos (Int.mul negWLo q) S : ℝ) / S| ≤ 1 / S := fun q => by
      have hd := intDivPos_abs_err (Int.mul negWLo q) S_pos
      have hrew : (-(wLo : ℝ) / S) * ((q : ℝ) / S) - (intDivPos (Int.mul negWLo q) S : ℝ) / S =
          (((Int.mul negWLo q : ℤ) : ℝ) / S - (intDivPos (Int.mul negWLo q) S : ℝ)) / S := by
        change _ = (((negWLo * q : ℤ) : ℝ) / S - _) / S
        push_cast; rw [hnegWLoR]; field_simp [Sr_pos.ne']
      rw [hrew, abs_div, abs_of_pos Sr_pos]; exact div_le_div_of_nonneg_right hd Sr_pos.le
    have hr0 : -(1 / (S : ℝ)) ≤ (-(wLo : ℝ) / S) * ((p0Hi : ℝ) / S) - (c0 : ℝ) / S := (abs_le.mp (hRnd p0Hi)).1
    have hr1 := (abs_le.mp (by rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) hu).trans (hRnd p1) :
      |((-(wLo : ℝ) / S) * ((p1 : ℝ) / S) - (c1 : ℝ) / S) * u| ≤ 1 / S)).1
    have hr2 := (abs_le.mp (by rw [abs_mul, abs_pow]; exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg u) hu)).trans (hRnd p2) :
      |((-(wLo : ℝ) / S) * ((p2 : ℝ) / S) - (c2 : ℝ) / S) * u ^ 2| ≤ 1 / S)).1
    have hr3 := (abs_le.mp (by rw [abs_mul, abs_pow]; exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg u) hu)).trans (hRnd p3) :
      |((-(wLo : ℝ) / S) * ((p3 : ℝ) / S) - (c3 : ℝ) / S) * u ^ 3| ≤ 1 / S)).1
    have hc0LoR : (c0Lo : ℝ) / S = (c0 : ℝ) / S - 4 / S - (mulCeilSP dW sumP : ℝ) / S := by
      dsimp only [c0Lo, errW]
      change ((c0 - ((4 + mulCeilSP dW sumP : ℕ) : ℤ) : ℤ) : ℝ) / S = _; push_cast; ring
    have hdw1 := (abs_le.mp hDwTerm).1
    have h4S : (4 : ℝ) / S = 1 / S + 1 / S + 1 / S + 1 / S := by ring
    have hid : (c0Lo : ℝ) / S + (c1 : ℝ) / S * u + (c2 : ℝ) / S * u ^ 2 + (c3 : ℝ) / S * u ^ 3 - (-w * R_u) =
        -((-(w - (wLo : ℝ) / S)) * R_u) -
        ((-(wLo : ℝ) / S) * ((p0Hi : ℝ) / S) - (c0 : ℝ) / S) -
        ((-(wLo : ℝ) / S) * ((p1 : ℝ) / S) - (c1 : ℝ) / S) * u -
        ((-(wLo : ℝ) / S) * ((p2 : ℝ) / S) - (c2 : ℝ) / S) * u ^ 2 -
        ((-(wLo : ℝ) / S) * ((p3 : ℝ) / S) - (c3 : ℝ) / S) * u ^ 3 -
        4 / S - (mulCeilSP dW sumP : ℝ) / S := by
      rw [hc0LoR]; dsimp only [R_u]; ring
    linarith only [hNegW, hid, hdw1, hr0, hr1, hr2, hr3, h4S]

theorem polyDeg3Lower1IntCore_sound {coeff : List ℤ} {w : ℝ} {wIv : Iv} {mP hP : ℤ} {res : Poly3}
    (hw : InIv w wIv)
    (hres : polyDeg3Lower1IntCore coeff wIv mP hP = some res) :
    Poly3LowerOn (fun x => evalHighToLow coeff x ≠ 0)
      (fun x => -(w * Real.log |evalHighToLow coeff x|))
      ((mP : ℝ) / S) ((hP : ℝ) / S) res := by
  delta polyDeg3Lower1IntCore at hres; dsimp (config := { zeta := false }) only at hres
  cases hw1 : wIv.1 with
  | negSucc _ => rw [hw1] at hres; cases hres
  | ofNat wLo =>
    cases hw2 : wIv.2 with
    | negSucc _ => rw [hw1, hw2] at hres; cases hres
    | ofNat wHi =>
      cases hh : hP with
      | negSucc _ => rw [hw1, hw2, hh] at hres; cases hres
      | ofNat hPN =>
        rw [hw1, hw2, hh] at hres; dsimp (config := { zeta := false }) only at hres
        cases hchk : (Nat.ble wLo wHi && Nat.ble hPN S && Nat.ble 1 coeff.length) with
        | false => rw [hchk] at hres; cases hres
        | true =>
          rw [hchk] at hres; dsimp only at hres
          let M := max1Nat (Nat.div (Nat.add Sm1 mP.natAbs) S)
          let d := Nat.sub coeff.length 1
          let cS := coeff.map (fun c => Int.mul c SI)
          generalize hr0Eq : hornerPure mP cS = rq0 at hres
          rcases rq0 with ⟨r0, q1⟩
          dsimp only at hres
          let e0 := Nat.mul d (natPowFast M d)
          let b0Abs := r0.natAbs
          simp only [Bool.and_eq_true, Nat.ble_eq] at hchk
          have hwLe : wLo ≤ wHi := hchk.1.1
          have hhLe : hPN ≤ S := hchk.1.2
          have hcPos : 1 ≤ coeff.length := hchk.2
          have hwLoR : (wLo : ℝ) / S ≤ w := (div_le_iff₀ Sr_pos).mpr (by
            have h := hw.1; rw [hw1] at h; change (wLo : ℝ) ≤ (S : ℝ) * w at h; linarith)
          have hwHiR : w ≤ (wHi : ℝ) / S := (le_div_iff₀ Sr_pos).mpr (by
            have h := hw.2; rw [hw2] at h; change (S : ℝ) * w ≤ (wHi : ℝ) at h; linarith)
          have hwNonneg : 0 ≤ w := le_trans (by positivity) hwLoR
          have hM1 : 1 ≤ M := (max1Nat_spec _).1
          have hmBnd : |(mP : ℝ) / S| ≤ (M : ℝ) := by
            rw [abs_div, abs_of_pos Sr_pos, ← int_natAbs_cast_eq mP]
            have hSm1 : Sm1 + 1 = S := by decide
            have hdm := Nat.div_add_mod (Sm1 + mP.natAbs) S
            have hlt := Nat.mod_lt (Sm1 + mP.natAbs) S_pos
            have hn : mP.natAbs ≤ ((Sm1 + mP.natAbs) / S) * S := by rw [Nat.mul_comm] at hdm; omega
            have hceil : (mP.natAbs : ℝ) / S ≤ ((Nat.div (Nat.add Sm1 mP.natAbs) S : ℕ) : ℝ) := by
              rw [div_le_iff₀ Sr_pos]; exact_mod_cast hn
            exact hceil.trans (by exact_mod_cast (max1Nat_spec _).2)
          set p0R := coeff.map (fun c : ℤ => (c : ℝ))
          have hp0Len : p0R.length = d + 1 := by simp [p0R, d]; omega
          have hp0Eq : p0R.length = cS.length := by simp [p0R, cS]
          have herr0 : ∀ j < p0R.length, |(S : ℝ) * p0R.getD j 0 - (cS.getD j 0 : ℝ)| ≤
              (((Nat.choose (j + 0) 0 - 1) * M ^ j : ℕ) : ℝ) := by
            intro j hj
            have hjc : j < coeff.length := by simpa [p0R] using hj
            have h1 : p0R.getD j 0 = (coeff.getD j 0 : ℝ) := by
              simp [p0R, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjc]
            have h2 : cS.getD j 0 = Int.mul (coeff.getD j 0) SI := by
              simp [cS, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjc]
            rw [h1, h2]; change |(S : ℝ) * (coeff.getD j 0 : ℝ) - ((coeff.getD j 0 * SI : ℤ) : ℝ)| ≤ _
            push_cast; rw [SI_cast, mul_comm (coeff.getD j 0 : ℝ) (S : ℝ), sub_self, abs_zero]; positivity
          set m := (mP : ℝ) / S
          set h := (hPN : ℝ) / S
          have hh0 : 0 ≤ h := by positivity
          have hh1 : h ≤ 1 := (div_le_one Sr_pos).mpr (by exact_mod_cast hhLe)
          have hP1 := hornerPure_err_const (dLen := d + 1) hM1 hmBnd hp0Eq (by omega) herr0
          rw [hr0Eq] at hP1; obtain ⟨hq1Eq, hq1Len, hr0Err, hq1Err⟩ := hP1
          set r0R := (realHorner m p0R).1; set q1R := (realHorner m p0R).2
          have he0Eq : e0 = (Nat.choose (d + 1 + 0) 1 - 1) * M ^ (d + 1 - 1) := by
            dsimp only [e0]; rw [natPowFast_eq]; simp [Nat.choose_one_right]
          rw [← he0Eq] at hr0Err
          cases hb0Chk : Nat.ble (Nat.add e0 1) b0Abs with
          | false =>
            change (match Nat.ble (Nat.add e0 1) b0Abs with | false => none | true => _) = some res at hres
            rw [hb0Chk] at hres; cases hres
          | true =>
            change (match Nat.ble (Nat.add e0 1) b0Abs with | false => none | true => _) = some res at hres
            rw [hb0Chk] at hres; dsimp (config := { zeta := false, zetaHave := false }) only at hres
            let b0Lo := Nat.sub b0Abs e0
            let b0Hi := Nat.add b0Abs e0
            have he0Le : Nat.add e0 1 ≤ r0.natAbs := Nat.ble_eq.mp hb0Chk
            have hb0LoPos : 0 < Nat.sub r0.natAbs e0 := by change e0 + 1 ≤ r0.natAbs at he0Le; change 0 < r0.natAbs - e0; omega
            have hb0AbsPos : 0 < r0.natAbs := by change e0 + 1 ≤ r0.natAbs at he0Le; omega
            cases hb0Max : Nat.ble b0Hi S_LOG_MAX with
            | false =>
              change (match Nat.ble b0Hi S_LOG_MAX with | false => none | true => _) = some res at hres
              rw [hb0Max] at hres; cases hres
            | true =>
              change (match Nat.ble b0Hi S_LOG_MAX with | false => none | true => _) = some res at hres
              rw [hb0Max] at hres; dsimp (config := { zeta := false, zetaHave := false }) only at hres
              have hb0MaxLe : r0.natAbs + e0 ≤ S_LOG_MAX := Nat.ble_eq.mp hb0Max
              obtain ⟨hsgn0, hf0Lo, hf0AbsErr⟩ := b0_sign_from_r0 he0Le hr0Err
              have ⟨negB0, hsgn, hres2⟩ : ∃ negB0 : Bool,
                  (if negB0 then (-1 : ℝ) else 1) * r0R = |r0R| ∧
                  polyDeg3Lower1IntStep2 wLo wHi hPN d M b0Abs b0Lo b0Hi e0 mP negB0 q1 = some res := by
                cases hr0Sign : r0 with
                | ofNat _ =>
                  refine ⟨false, ?_, ?_⟩
                  · rw [hr0Sign] at hsgn0; exact hsgn0
                  · dsimp only [b0Abs, b0Lo, b0Hi]; rw [hr0Sign] at hres ⊢; exact hres
                | negSucc _ =>
                  refine ⟨true, ?_, ?_⟩
                  · rw [hr0Sign] at hsgn0; exact hsgn0
                  · dsimp only [b0Abs, b0Lo, b0Hi]; rw [hr0Sign] at hres ⊢; exact hres
              unfold polyDeg3Lower1IntStep2 at hres2
              generalize hr1Eq : hornerPure mP q1 = rq1 at hres2; rcases rq1 with ⟨r1, q2⟩
              dsimp only at hres2
              generalize hr2Eq : hornerPure mP q2 = rq2 at hres2; rcases rq2 with ⟨r2, q3⟩
              dsimp only at hres2
              generalize hr3Eq : hornerPure mP q3 = rq3 at hres2; rcases rq3 with ⟨r3, q4⟩
              dsimp only at hres2
              let e1 := Nat.mul (Nat.sub (chooseUp (Nat.add d 1) 2) 1) (natPowFast M (Nat.sub d 1))
              let e2 := Nat.mul (Nat.sub (chooseUp (Nat.add d 1) 3) 1) (natPowFast M (Nat.sub d 2))
              let e3 := Nat.mul (Nat.sub (chooseUp (Nat.add d 1) 4) 1) (natPowFast M (Nat.sub d 3))
              let eQ4 := Nat.mul (Nat.sub (chooseUp d 4) 1) (natPowFast M (Nat.sub d 4))
              let h2 := Nat.div (Nat.mul hPN hPN) S
              let h3 := Nat.div (Nat.mul h2 hPN) S
              let h4Hi := mulCeilSP (Nat.add h2 1) (Nat.add h2 1)
              let b1 := intDivPos (Int.mul r1 (Int.ofNat hPN)) S
              let eb1 := Nat.add 1 e1
              let b2 := intDivPos (Int.mul r2 (Int.ofNat h2)) S
              let eb2 := Nat.add 1 (Nat.add e2 (mulCeilSP (Nat.add r2.natAbs e2) 1))
              let b3 := intDivPos (Int.mul r3 (Int.ofNat h3)) S
              let eb3 := Nat.add 1 (Nat.add e3 (mulCeilSP (Nat.add r3.natAbs e3) 2))
              let xHi := Nat.add mP.natAbs hPN
              let q4Bnd := hornerAbsBound xHi eQ4 q4 0
              let rem4B := mulCeilSP h4Hi q4Bnd
              let rem4Hi := divCeilNat (Nat.mul S rem4B) b0Lo
              have hstepEq : polyDeg3Lower1IntFinish wLo wHi b0Hi rem4Hi
                  (normPolyItem negB0 b0Abs b0Lo e0 (b1, eb1)).1
                  (normPolyItem negB0 b0Abs b0Lo e0 (b2, eb2)).1
                  (normPolyItem negB0 b0Abs b0Lo e0 (b3, eb3)).1
                  (normPolyItem negB0 b0Abs b0Lo e0 (b1, eb1)).2
                  (normPolyItem negB0 b0Abs b0Lo e0 (b2, eb2)).2
                  (normPolyItem negB0 b0Abs b0Lo e0 (b3, eb3)).2 = some res := hres2
              generalize hn1Eq : normPolyItem negB0 b0Abs b0Lo e0 (b1, eb1) = na1 at hstepEq; rcases na1 with ⟨a1, ea1⟩
              generalize hn2Eq : normPolyItem negB0 b0Abs b0Lo e0 (b2, eb2) = na2 at hstepEq; rcases na2 with ⟨a2, ea2⟩
              generalize hn3Eq : normPolyItem negB0 b0Abs b0Lo e0 (b3, eb3) = na3 at hstepEq; rcases na3 with ⟨a3, ea3⟩
              dsimp only at hstepEq
              have hr0Ne : r0R ≠ 0 := by
                intro h0; rw [h0, abs_zero, mul_zero] at hf0Lo
                have hpos : (0 : ℝ) < ((Nat.sub r0.natAbs e0 : ℕ) : ℝ) := by exact_mod_cast hb0LoPos
                linarith only [hf0Lo, hpos]
              -- Passes 2, 3, 4 of hornerPure
              have hq1LenR : q1R.length = d := by rw [hq1Eq, hq1Len, hp0Len]; omega
              have hP2 := hornerPure_err_const (dLen := d) hM1 hmBnd hq1Eq (by omega) (by intro j hj; exact hq1Err j (by omega))
              rw [hr1Eq] at hP2; obtain ⟨hq2Eq, hq2Len, hr1Err, hq2Err⟩ := hP2
              set r1R := (realHorner m q1R).1; set q2R := (realHorner m q1R).2
              have hq2LenR : q2R.length = d - 1 := by rw [hq2Eq, hq2Len, hq1LenR]
              have hP3 := hornerPure_err_const (dLen := d - 1) hM1 hmBnd hq2Eq (by omega) (by intro j hj; exact hq2Err j (by omega))
              rw [hr2Eq] at hP3; obtain ⟨hq3Eq, hq3Len, hr2Err, hq3Err⟩ := hP3
              set r2R := (realHorner m q2R).1; set q3R := (realHorner m q2R).2
              have hq3LenR : q3R.length = d - 2 := by rw [hq3Eq, hq3Len, hq2LenR]; omega
              have hP4 := hornerPure_err_const (dLen := d - 2) hM1 hmBnd hq3Eq (by omega) (by intro j hj; exact hq3Err j (by omega))
              rw [hr3Eq] at hP4; obtain ⟨hq4Eq, hq4Len, hr3Err, hq4Err⟩ := hP4
              set r3R := (realHorner m q3R).1; set q4R := (realHorner m q3R).2
              have hq4LenR : q4R.length = d - 3 := by rw [hq4Eq, hq4Len, hq3LenR]; omega
              have hr1Err' : |(S : ℝ) * r1R - (r1 : ℝ)| ≤ (e1 : ℝ) := by
                have hEq : e1 = (Nat.choose (d + 1) 2 - 1) * M ^ (d - 1) := by
                  dsimp only [e1]; rw [chooseUp_eq, natPowFast_eq]; rfl
                rw [hEq]; exact hr1Err
              have hr2Err' : |(S : ℝ) * r2R - (r2 : ℝ)| ≤ (e2 : ℝ) := by
                have hEq : e2 = (Nat.choose (d + 1) 3 - 1) * M ^ (d - 2) := by
                  dsimp only [e2]; rw [chooseUp_eq, natPowFast_eq]; rfl
                have hle : (Nat.choose (d - 1 + 2) 3 - 1) * M ^ (d - 1 - 1) ≤ (Nat.choose (d + 1) 3 - 1) * M ^ (d - 2) := by
                  cases d with
                  | zero => simp
                  | succ d' =>
                    have h1 : d' + 1 - 1 + 2 = d' + 1 + 1 := by omega
                    have h2 : d' + 1 - 1 - 1 = d' + 1 - 2 := by omega
                    rw [h1, h2]
                exact hr2Err.trans (by rw [hEq]; exact_mod_cast hle)
              have hr3Err' : |(S : ℝ) * r3R - (r3 : ℝ)| ≤ (e3 : ℝ) := by
                have hEq : e3 = (Nat.choose (d + 1) 4 - 1) * M ^ (d - 3) := by
                  dsimp only [e3]; rw [chooseUp_eq, natPowFast_eq]; rfl
                have hle : (Nat.choose (d - 2 + 3) 4 - 1) * M ^ (d - 2 - 1) ≤ (Nat.choose (d + 1) 4 - 1) * M ^ (d - 3) := by
                  by_cases hd2 : d ≥ 2
                  · have h1 : d - 2 + 3 = d + 1 := by omega
                    have h2 : d - 2 - 1 = d - 3 := by omega
                    rw [h1, h2]
                  · have hlt3 : d - 2 + 3 < 4 := by omega
                    rw [Nat.choose_eq_zero_of_lt hlt3]; simp
                exact hr3Err.trans (by rw [hEq]; exact_mod_cast hle)
              have hq4Err' : ∀ j < q4R.length, |(S : ℝ) * q4R.getD j 0 - (q4.getD j 0 : ℝ)| ≤ (eQ4 : ℝ) := by
                intro j hj
                have hEq : eQ4 = (Nat.choose d 4 - 1) * M ^ (d - 4) := by
                  dsimp only [eQ4]; rw [chooseUp_eq, natPowFast_eq]; rfl
                have hjLe : j ≤ d - 4 := by omega
                have hch : Nat.choose (j + 4) 4 ≤ Nat.choose d 4 := Nat.choose_le_choose 4 (by omega)
                have hpow : M ^ j ≤ M ^ (d - 4) := Nat.pow_le_pow_right hM1 hjLe
                have hnat : (Nat.choose (j + 4) 4 - 1) * M ^ j ≤ (Nat.choose d 4 - 1) * M ^ (d - 4) :=
                  Nat.mul_le_mul (Nat.sub_le_sub_right hch 1) hpow
                exact (hq4Err j (by omega)).trans (by rw [hEq]; exact_mod_cast hnat)
              -- Bounds on h2, h3, h4Hi
              have hh2_le : (h2 : ℝ) / S ≤ h ^ 2 := by
                have h1 : h2 * S ≤ hPN * hPN := Nat.div_mul_le_self (hPN * hPN) S
                have hR : (h2 : ℝ) * (S : ℝ) ≤ (hPN : ℝ) * (hPN : ℝ) := by exact_mod_cast h1
                dsimp only [h]; rw [sq, div_mul_div_comm, div_le_div_iff₀ Sr_pos (mul_pos Sr_pos Sr_pos)]
                nlinarith only [hR, Sr_pos]
              have hh2_hi : h ^ 2 ≤ ((Nat.add h2 1 : ℕ) : ℝ) / S := by
                have hdm := Nat.div_add_mod (hPN * hPN) S
                have hlt := Nat.mod_lt (hPN * hPN) S_pos
                have h1 : hPN * hPN ≤ (h2 + 1) * S := by
                  change hPN * hPN ≤ (hPN * hPN / S + 1) * S
                  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm _ S]; omega
                have hR : (hPN : ℝ) * (hPN : ℝ) ≤ ((Nat.add h2 1 : ℕ) : ℝ) * (S : ℝ) := by exact_mod_cast h1
                dsimp only [h]; rw [sq, div_mul_div_comm, div_le_div_iff₀ (mul_pos Sr_pos Sr_pos) Sr_pos]
                nlinarith only [hR, Sr_pos]
              have hh2_err : |h ^ 2 - (h2 : ℝ) / S| ≤ 1 / S := by
                rw [abs_of_nonneg (by linarith only [hh2_le])]
                have hcast : ((Nat.add h2 1 : ℕ) : ℝ) / S = (h2 : ℝ) / S + 1 / S := by
                  change ((h2 + 1 : ℕ) : ℝ) / S = _; push_cast; rw [add_div]
                linarith only [hh2_hi, hcast]
              have hh2_le1 : (h2 : ℝ) / S ≤ 1 := hh2_le.trans (by nlinarith only [hh0, hh1])
              have hh3_le : (h3 : ℝ) / S ≤ h ^ 3 := by
                have h1 : h3 * S ≤ h2 * hPN := Nat.div_mul_le_self (h2 * hPN) S
                have hR : (h3 : ℝ) * (S : ℝ) ≤ (h2 : ℝ) * (hPN : ℝ) := by exact_mod_cast h1
                have h23 : (h3 : ℝ) / S ≤ ((h2 : ℝ) / S) * h := by
                  dsimp only [h]; rw [div_mul_div_comm, div_le_div_iff₀ Sr_pos (mul_pos Sr_pos Sr_pos)]
                  nlinarith only [hR, Sr_pos]
                calc (h3 : ℝ) / S ≤ ((h2 : ℝ) / S) * h := h23
                  _ ≤ h ^ 2 * h := mul_le_mul_of_nonneg_right hh2_le hh0
                  _ = h ^ 3 := by ring
              have hh3_le1 : (h3 : ℝ) / S ≤ 1 := hh3_le.trans (by nlinarith only [hh0, hh1, pow_nonneg hh0 2])
              have hh3_err : |h ^ 3 - (h3 : ℝ) / S| ≤ 2 / S := by
                have hdm := Nat.div_add_mod (h2 * hPN) S
                have hlt := Nat.mod_lt (h2 * hPN) S_pos
                have h1 : h2 * hPN ≤ (h3 + 1) * S := by
                  change h2 * hPN ≤ (h2 * hPN / S + 1) * S
                  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm _ S]; omega
                have hR : ((h2 : ℝ) / S) * h ≤ (h3 : ℝ) / S + 1 / S := by
                  have h1R : (h2 : ℝ) * (hPN : ℝ) ≤ ((h3 : ℝ) + 1) * (S : ℝ) := by exact_mod_cast h1
                  dsimp only [h]; rw [← add_div, div_mul_div_comm, div_le_div_iff₀ (mul_pos Sr_pos Sr_pos) Sr_pos]
                  nlinarith only [h1R, Sr_pos]
                rw [abs_of_nonneg (by linarith only [hh3_le])]
                have hdiff : h ^ 3 - ((h2 : ℝ) / S) * h = h * (h ^ 2 - (h2 : ℝ) / S) := by ring
                have hstep : h * (h ^ 2 - (h2 : ℝ) / S) ≤ 1 / S :=
                  (mul_le_of_le_one_left (by linarith only [hh2_le]) hh1).trans (by linarith only [(abs_le.mp hh2_err).2])
                have h2S : (2 : ℝ) / S = 1 / S + 1 / S := by ring
                linarith only [hdiff, hstep, hR, h2S]
              have hh4_hi : h ^ 4 ≤ (h4Hi : ℝ) / S := by
                have h1 : h ^ 4 = h ^ 2 * h ^ 2 := by ring
                have h2' : h ^ 2 * h ^ 2 ≤ (((Nat.add h2 1 : ℕ) : ℝ) / S) * (((Nat.add h2 1 : ℕ) : ℝ) / S) :=
                  mul_le_mul hh2_hi hh2_hi (by positivity) (by positivity)
                have h3' : (((Nat.add h2 1 : ℕ) : ℝ) / S) * (((Nat.add h2 1 : ℕ) : ℝ) / S) =
                    (((Nat.add h2 1 : ℕ) : ℝ) * ((Nat.add h2 1 : ℕ) : ℝ)) / S / S := by ring
                have hc := div_le_div_of_nonneg_right (mulCeilSP_le (Nat.add h2 1) (Nat.add h2 1)) Sr_pos.le
                linarith only [h1, h2', h3', hc]
              -- Bounds on b1, b2, b3
              have hb1Err : |(S : ℝ) * (r1R * h) - (b1 : ℝ)| ≤ (eb1 : ℝ) := by
                have hd := intDivPos_abs_err (Int.mul r1 (Int.ofNat hPN)) S_pos
                have hrew : (S : ℝ) * (r1R * h) - (b1 : ℝ) =
                    h * ((S : ℝ) * r1R - (r1 : ℝ)) + (((Int.mul r1 (Int.ofNat hPN) : ℤ) : ℝ) / S - (b1 : ℝ)) := by
                  change (S : ℝ) * (r1R * ((hPN : ℝ) / S)) - (b1 : ℝ) =
                    ((hPN : ℝ) / S) * ((S : ℝ) * r1R - (r1 : ℝ)) + (((r1 * (hPN : ℤ) : ℤ) : ℝ) / S - (b1 : ℝ))
                  push_cast; field_simp [Sr_pos.ne']; ring
                rw [hrew]
                have ht := abs_add_le (h * ((S : ℝ) * r1R - (r1 : ℝ))) (((Int.mul r1 (Int.ofNat hPN) : ℤ) : ℝ) / S - (b1 : ℝ))
                have h1 : |h * ((S : ℝ) * r1R - (r1 : ℝ))| ≤ (e1 : ℝ) := by
                  rw [abs_mul, abs_of_nonneg hh0]; exact (mul_le_of_le_one_left (abs_nonneg _) hh1).trans hr1Err'
                change _ ≤ ((1 + e1 : ℕ) : ℝ); push_cast; linarith only [ht, h1, hd]
              have hb2Err : |(S : ℝ) * (r2R * h ^ 2) - (b2 : ℝ)| ≤ (eb2 : ℝ) := by
                have hd := intDivPos_abs_err (Int.mul r2 (Int.ofNat h2)) S_pos
                have hrew : (S : ℝ) * (r2R * h ^ 2) - (b2 : ℝ) =
                    ((S : ℝ) * r2R) * (h ^ 2 - (h2 : ℝ) / S) +
                    ((h2 : ℝ) / S) * ((S : ℝ) * r2R - (r2 : ℝ)) +
                    (((Int.mul r2 (Int.ofNat h2) : ℤ) : ℝ) / S - (b2 : ℝ)) := by
                  change (S : ℝ) * (r2R * h ^ 2) - (b2 : ℝ) = _ + _ + (((r2 * (h2 : ℤ) : ℤ) : ℝ) / S - (b2 : ℝ))
                  push_cast; field_simp [Sr_pos.ne']; ring
                rw [hrew]
                have hr2Abs : |(S : ℝ) * r2R| ≤ ((Nat.add r2.natAbs e2 : ℕ) : ℝ) := by
                  have h1 := abs_sub_abs_le_abs_sub ((S : ℝ) * r2R) (r2 : ℝ)
                  rw [← int_natAbs_cast_eq r2] at h1
                  change _ ≤ ((r2.natAbs + e2 : ℕ) : ℝ); push_cast; linarith only [h1, hr2Err']
                have hA : |((S : ℝ) * r2R) * (h ^ 2 - (h2 : ℝ) / S)| ≤ (mulCeilSP (Nat.add r2.natAbs e2) 1 : ℝ) := by
                  rw [abs_mul]
                  have hm := mul_le_mul hr2Abs hh2_err (abs_nonneg _) (by positivity)
                  have hc := mulCeilSP_le (Nat.add r2.natAbs e2) 1
                  have h1 : ((Nat.add r2.natAbs e2 : ℕ) : ℝ) * (1 / S) = (((Nat.add r2.natAbs e2 : ℕ) : ℝ) * ((1 : ℕ) : ℝ)) / S := by
                    push_cast; ring
                  linarith only [hm, hc, h1]
                have hB : |((h2 : ℝ) / S) * ((S : ℝ) * r2R - (r2 : ℝ))| ≤ (e2 : ℝ) := by
                  rw [abs_mul, abs_of_nonneg (by positivity)]
                  exact (mul_le_of_le_one_left (abs_nonneg _) hh2_le1).trans hr2Err'
                have ht1 := abs_add_le (((S : ℝ) * r2R) * (h ^ 2 - (h2 : ℝ) / S) + ((h2 : ℝ) / S) * ((S : ℝ) * r2R - (r2 : ℝ)))
                  (((Int.mul r2 (Int.ofNat h2) : ℤ) : ℝ) / S - (b2 : ℝ))
                have ht2 := abs_add_le (((S : ℝ) * r2R) * (h ^ 2 - (h2 : ℝ) / S)) (((h2 : ℝ) / S) * ((S : ℝ) * r2R - (r2 : ℝ)))
                change _ ≤ ((1 + (e2 + mulCeilSP (Nat.add r2.natAbs e2) 1) : ℕ) : ℝ); push_cast; linarith only [ht1, ht2, hA, hB, hd]
              have hb3Err : |(S : ℝ) * (r3R * h ^ 3) - (b3 : ℝ)| ≤ (eb3 : ℝ) := by
                have hd := intDivPos_abs_err (Int.mul r3 (Int.ofNat h3)) S_pos
                have hrew : (S : ℝ) * (r3R * h ^ 3) - (b3 : ℝ) =
                    ((S : ℝ) * r3R) * (h ^ 3 - (h3 : ℝ) / S) +
                    ((h3 : ℝ) / S) * ((S : ℝ) * r3R - (r3 : ℝ)) +
                    (((Int.mul r3 (Int.ofNat h3) : ℤ) : ℝ) / S - (b3 : ℝ)) := by
                  change (S : ℝ) * (r3R * h ^ 3) - (b3 : ℝ) = _ + _ + (((r3 * (h3 : ℤ) : ℤ) : ℝ) / S - (b3 : ℝ))
                  push_cast; field_simp [Sr_pos.ne']; ring
                rw [hrew]
                have hr3Abs : |(S : ℝ) * r3R| ≤ ((Nat.add r3.natAbs e3 : ℕ) : ℝ) := by
                  have h1 := abs_sub_abs_le_abs_sub ((S : ℝ) * r3R) (r3 : ℝ)
                  rw [← int_natAbs_cast_eq r3] at h1
                  change _ ≤ ((r3.natAbs + e3 : ℕ) : ℝ); push_cast; linarith only [h1, hr3Err']
                have hA : |((S : ℝ) * r3R) * (h ^ 3 - (h3 : ℝ) / S)| ≤ (mulCeilSP (Nat.add r3.natAbs e3) 2 : ℝ) := by
                  rw [abs_mul]
                  have hm := mul_le_mul hr3Abs hh3_err (abs_nonneg _) (by positivity)
                  have hc := mulCeilSP_le (Nat.add r3.natAbs e3) 2
                  have h1 : ((Nat.add r3.natAbs e3 : ℕ) : ℝ) * (2 / S) = (((Nat.add r3.natAbs e3 : ℕ) : ℝ) * ((2 : ℕ) : ℝ)) / S := by
                    push_cast; ring
                  linarith only [hm, hc, h1]
                have hB : |((h3 : ℝ) / S) * ((S : ℝ) * r3R - (r3 : ℝ))| ≤ (e3 : ℝ) := by
                  rw [abs_mul, abs_of_nonneg (by positivity)]
                  exact (mul_le_of_le_one_left (abs_nonneg _) hh3_le1).trans hr3Err'
                have ht1 := abs_add_le (((S : ℝ) * r3R) * (h ^ 3 - (h3 : ℝ) / S) + ((h3 : ℝ) / S) * ((S : ℝ) * r3R - (r3 : ℝ)))
                  (((Int.mul r3 (Int.ofNat h3) : ℤ) : ℝ) / S - (b3 : ℝ))
                have ht2 := abs_add_le (((S : ℝ) * r3R) * (h ^ 3 - (h3 : ℝ) / S)) (((h3 : ℝ) / S) * ((S : ℝ) * r3R - (r3 : ℝ)))
                change _ ≤ ((1 + (e3 + mulCeilSP (Nat.add r3.natAbs e3) 2) : ℕ) : ℝ); push_cast; linarith only [ht1, ht2, hA, hB, hd]
              have hn1 := normPolyItem_sound (ve := (b1, eb1)) hb0LoPos hb0AbsPos hsgn hf0Lo hf0AbsErr hb1Err
              rw [hn1Eq] at hn1
              have hn2 := normPolyItem_sound (ve := (b2, eb2)) hb0LoPos hb0AbsPos hsgn hf0Lo hf0AbsErr hb2Err
              rw [hn2Eq] at hn2
              have hn3 := normPolyItem_sound (ve := (b3, eb3)) hb0LoPos hb0AbsPos hsgn hf0Lo hf0AbsErr hb3Err
              rw [hn3Eq] at hn3
              have hb0HiPos : 0 < b0Hi := by change 0 < r0.natAbs + e0; omega
              have hr0Le : |r0R| ≤ (b0Hi : ℝ) / S := by
                have h1 : (S : ℝ) * |r0R| ≤ (b0Hi : ℝ) := by
                  have h2 := (abs_le.mp hf0AbsErr).2
                  change _ ≤ ((r0.natAbs + e0 : ℕ) : ℝ); push_cast; linarith only [h2]
                exact (le_div_iff₀ Sr_pos).mpr (by linarith only [h1])
              intro u hu _
              set v1 := (r1R * h) / r0R
              set v2 := (r2R * h ^ 2) / r0R
              set v3 := (r3R * h ^ 3) / r0R
              set δ := (h ^ 4 * evalRealHTL q4R (m + h * u)) / r0R
              have hPolyId : evalHighToLow coeff (m + h * u) / r0R =
                  1 + (v1 * u + v2 * u ^ 2 + v3 * u ^ 3) + δ * u ^ 4 := by
                have h0 := evalRealHTL_map_cast coeff (m + h * u)
                have hs0 := (realHorner_spec m (m + h * u) p0R).2
                have hs1 := (realHorner_spec m (m + h * u) q1R).2
                have hs2 := (realHorner_spec m (m + h * u) q2R).2
                have hs3 := (realHorner_spec m (m + h * u) q3R).2
                have hxm : m + h * u - m = h * u := by ring
                rw [hxm] at hs0 hs1 hs2 hs3
                have hfull : evalHighToLow coeff (m + h * u) =
                    r0R + (r1R * h) * u + (r2R * h ^ 2) * u ^ 2 + (r3R * h ^ 3) * u ^ 3 +
                    (h ^ 4 * evalRealHTL q4R (m + h * u)) * u ^ 4 := by
                  rw [← h0]; dsimp only [p0R, r0R, q1R, r1R, q2R, r2R, q3R, r3R, q4R] at hs0 hs1 hs2 hs3 ⊢
                  rw [hs0, hs1, hs2, hs3]; ring
                rw [hfull]; dsimp only [v1, v2, v3, δ]; field_simp [hr0Ne]; ring
              have hv1_err : |v1 - (a1 : ℝ) / S| ≤ (ea1 : ℝ) / S := by
                have hrew : v1 - (a1 : ℝ) / S = ((S : ℝ) * v1 - (a1 : ℝ)) / S := by field_simp [Sr_pos.ne']
                rw [hrew, abs_div, abs_of_pos Sr_pos]; exact div_le_div_of_nonneg_right hn1 Sr_pos.le
              have hv2_err : |v2 - (a2 : ℝ) / S| ≤ (ea2 : ℝ) / S := by
                have hrew : v2 - (a2 : ℝ) / S = ((S : ℝ) * v2 - (a2 : ℝ)) / S := by field_simp [Sr_pos.ne']
                rw [hrew, abs_div, abs_of_pos Sr_pos]; exact div_le_div_of_nonneg_right hn2 Sr_pos.le
              have hv3_err : |v3 - (a3 : ℝ) / S| ≤ (ea3 : ℝ) / S := by
                have hrew : v3 - (a3 : ℝ) / S = ((S : ℝ) * v3 - (a3 : ℝ)) / S := by field_simp [Sr_pos.ne']
                rw [hrew, abs_div, abs_of_pos Sr_pos]; exact div_le_div_of_nonneg_right hn3 Sr_pos.le
              have hδ_abs : |δ| ≤ (rem4Hi : ℝ) / S := by
                have hxBnd : |m + h * u| ≤ (xHi : ℝ) / S := by
                  have ht := abs_add_le m (h * u)
                  have h1 : |m| = (mP.natAbs : ℝ) / S := by
                    dsimp only [m]; rw [abs_div, abs_of_pos Sr_pos, int_natAbs_cast_eq]
                  have h2' : |h * u| ≤ (hPN : ℝ) / S := by
                    rw [abs_mul, abs_of_nonneg hh0]; exact mul_le_of_le_one_right hh0 hu
                  have hcast : (xHi : ℝ) / S = (mP.natAbs : ℝ) / S + (hPN : ℝ) / S := by
                    dsimp only [xHi]; change ((mP.natAbs + hPN : ℕ) : ℝ) / S = _; push_cast; rw [add_div]
                  linarith only [ht, h1, h2', hcast]
                have hq4B : (S : ℝ) * |evalRealHTL q4R (m + h * u)| ≤ (q4Bnd : ℝ) := by
                  rw [evalRealHTL_eq_foldl_zero]
                  exact hornerAbsBound_sound hxBnd q4R q4 0 0 hq4Eq (by simp) hq4Err'
                have hnum : (S : ℝ) * |h ^ 4 * evalRealHTL q4R (m + h * u)| ≤ (rem4B : ℝ) := by
                  rw [abs_mul, abs_of_nonneg (pow_nonneg hh0 4)]
                  have hm1 : (S : ℝ) * (h ^ 4 * |evalRealHTL q4R (m + h * u)|) =
                      h ^ 4 * ((S : ℝ) * |evalRealHTL q4R (m + h * u)|) := by ring
                  rw [hm1]
                  have hm2 := mul_le_mul hh4_hi hq4B (by positivity) (by positivity)
                  have hc := mulCeilSP_le h4Hi q4Bnd
                  have hrew : (h4Hi : ℝ) / S * (q4Bnd : ℝ) = ((h4Hi : ℝ) * (q4Bnd : ℝ)) / S := by ring
                  linarith only [hm2, hc, hrew]
                have hb0LoR : (0 : ℝ) < (b0Lo : ℝ) := by exact_mod_cast hb0LoPos
                have hdiv : (S : ℝ) * |δ| ≤ (rem4Hi : ℝ) := by
                  dsimp only [δ]; rw [abs_div]
                  have hrew : (S : ℝ) * (|h ^ 4 * evalRealHTL q4R (m + h * u)| / |r0R|) =
                      ((S : ℝ) * ((S : ℝ) * |h ^ 4 * evalRealHTL q4R (m + h * u)|)) / ((S : ℝ) * |r0R|) := by
                    field_simp [Sr_pos.ne']
                  rw [hrew]
                  have hle : ((S : ℝ) * ((S : ℝ) * |h ^ 4 * evalRealHTL q4R (m + h * u)|)) / ((S : ℝ) * |r0R|) ≤
                      ((Nat.mul S rem4B : ℕ) : ℝ) / (b0Lo : ℝ) := by
                    apply div_le_div₀ (by positivity) _ hb0LoR hf0Lo
                    change _ ≤ ((S * rem4B : ℕ) : ℝ); push_cast
                    exact mul_le_mul_of_nonneg_left hnum Sr_pos.le
                  exact hle.trans (divCeilNat_le hb0LoPos)
                exact (le_div_iff₀ Sr_pos).mpr (by linarith only [hdiv])
              exact polyDeg3Lower1IntFinish_sound hwLe hwNonneg hwLoR hwHiR hb0HiPos hb0MaxLe
                hr0Ne hr0Le hv1_err hv2_err hv3_err hδ_abs hu hPolyId hstepEq

theorem polyDeg3Lower1Int_sound {coeff : List ℤ} {w : ℝ} {wIv : Iv} {mP hP : ℤ}
    (hw0 : 0 ≤ w) (hw : InIv w wIv)
    (hLogOk : (polyShift coeff mP hP).foldl (fun a x => a + (ivAbsHi x).natAbs) 0 + 1 < S * 2 ^ 128) :
    Poly3LowerOn (fun x => evalHighToLow coeff x ≠ 0)
      (fun x => -(w * Real.log |evalHighToLow coeff x|))
      ((mP : ℝ) / S) ((hP : ℝ) / S)
      (polyDeg3Lower1Int coeff wIv mP hP) := by
  unfold polyDeg3Lower1Int
  cases hc : polyDeg3Lower1IntCore coeff wIv mP hP with
  | some r => exact polyDeg3Lower1IntCore_sound hw hc
  | none =>
    rw [polyDeg3LowerFast_eq]
    exact polyDeg3Lower_sound hw0 hw (fun _ h => le_of_lt h) hLogOk

theorem evalPolysLoop1Int_sound {mP hP : ℤ} {P : ℝ → Prop} :
    ∀ (polys : List (List ℤ × Iv)) (ws : List ℝ) (fAcc : ℝ → ℝ) (acc : Poly3),
      polys.length = ws.length →
      (∀ x, P x → ∀ i < polys.length, evalHighToLow (polys.getD i ([], ivZero)).1 x ≠ 0) →
      (∀ i < polys.length, 0 ≤ ws.getD i 0 ∧ InIv (ws.getD i 0) (polys.getD i ([], ivZero)).2) →
      (∀ i < polys.length, (polyShift (polys.getD i ([], ivZero)).1 mP hP).foldl (fun a x => a + (ivAbsHi x).natAbs) 0 + 1 < S * 2 ^ 128) →
      Poly3LowerOn P fAcc ((mP : ℝ) / S) ((hP : ℝ) / S) acc →
      Poly3LowerOn P
        (fun x => fAcc x - ∑ i ∈ Finset.range polys.length,
          ws.getD i 0 * Real.log |evalHighToLow (polys.getD i ([], ivZero)).1 x|)
        ((mP : ℝ) / S) ((hP : ℝ) / S)
        (evalPolysLoop1Int mP hP polys acc) := by
  intro polys
  induction polys with
  | nil => intro ws fAcc acc _ _ _ _ hacc; simpa [evalPolysLoop1Int] using hacc
  | cons p rest ih =>
    intro ws fAcc acc hlen hne hws hlog hacc
    cases ws with
    | nil => simp at hlen
    | cons w0 wsRest =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      dsimp only [evalPolysLoop1Int]
      have hw0 : 0 ≤ w0 ∧ InIv w0 p.2 := by simpa using hws 0 (Nat.succ_pos _)
      have hlog0 : (polyShift p.1 mP hP).foldl (fun a x => a + (ivAbsHi x).natAbs) 0 + 1 < S * 2 ^ 128 := by
        simpa using hlog 0 (Nat.succ_pos _)
      have hp0 : Poly3LowerOn P (fun x => -(w0 * Real.log |evalHighToLow p.1 x|))
          ((mP : ℝ) / S) ((hP : ℝ) / S) (polyDeg3Lower1Int p.1 p.2 mP hP) :=
        fun u hu hPx => polyDeg3Lower1Int_sound hw0.1 hw0.2 hlog0 u hu (by simpa using hne _ hPx 0 (Nat.succ_pos _))
      have hacc' := Poly3LowerOn_add hacc hp0
      have hrec := ih wsRest (fun x => fAcc x + -(w0 * Real.log |evalHighToLow p.1 x|))
        (poly3Add acc (polyDeg3Lower1Int p.1 p.2 mP hP)) hlen
        (fun x hPx i hi => by simpa using hne x hPx (i + 1) (Nat.succ_lt_succ hi))
        (fun i hi => by simpa using hws (i + 1) (Nat.succ_lt_succ hi))
        (fun i hi => by simpa using hlog (i + 1) (Nat.succ_lt_succ hi)) hacc'
      intro u hu hPx
      obtain ⟨c0, c1, c2, c3, h0, h1, h2, h3, hle⟩ := hrec u hu hPx
      refine ⟨c0, c1, c2, c3, h0, h1, h2, h3, hle.trans_eq ?_⟩
      simp only [List.length_cons, Finset.sum_range_succ', List.getD_cons_zero, List.getD_cons_succ]; ring

end Trace86.Fmm

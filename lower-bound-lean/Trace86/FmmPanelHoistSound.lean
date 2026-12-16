module

public import Trace86.FmmPanelHoist
public import Trace86.FmmPureNatSound2
public import Trace86.FmmPoly1IntSound3
import Trace86.FmmPanelDeg4Sound4

@[expose] public section

open MeasureTheory Set Real AuxCore

namespace Trace86.Fmm

private lemma int_negOfNat_cast (n : ℕ) : ((Int.negOfNat n : ℤ) : ℝ) = -(n : ℝ) := by
  cases n <;> simp [Int.negOfNat]

private lemma ivDivPow2H_sound {x : ℝ} {iv : Iv} {pw : ℕ}
    (hx : InIv x iv) (hpw : 0 < pw) :
    InIv (x / (pw : ℝ)) (ivDivPow2H iv pw) := by
  have hpwR : (0 : ℝ) < (pw : ℝ) := by exact_mod_cast hpw
  rcases hx with ⟨hlo, hhi⟩
  unfold ivDivPow2H; dsimp only [InIv]
  have hSx : (S : ℝ) * (x / (pw : ℝ)) = ((S : ℝ) * x) / (pw : ℝ) := by ring
  rw [hSx]
  constructor
  · rw [le_div_iff₀ hpwR]
    cases h1 : iv.1 with
    | ofNat a =>
      rw [h1] at hlo; dsimp only
      have hnat : (a / pw) * pw ≤ a := Nat.div_mul_le_self a pw
      have hR : ((Nat.div a pw : ℕ) : ℝ) * (pw : ℝ) ≤ (a : ℝ) := by exact_mod_cast hnat
      simpa using hR.trans hlo
    | negSucc a =>
      rw [h1] at hlo; dsimp only
      have hnat : a + 1 ≤ (a / pw + 1) * pw := by
        have hdm := Nat.div_add_mod a pw
        have hlt := Nat.mod_lt a hpw
        rw [Nat.mul_comm] at hdm; nlinarith
      have hR : ((a + 1 : ℕ) : ℝ) ≤ (((Nat.div a pw : ℕ) : ℝ) + 1) * (pw : ℝ) := by
        change ((a + 1 : ℕ) : ℝ) ≤ (((a / pw : ℕ) : ℝ) + 1) * (pw : ℝ); exact_mod_cast hnat
      simp only [Int.cast_negSucc] at hlo ⊢
      push_cast at hlo hR ⊢; linarith
  · rw [div_le_iff₀ hpwR]
    cases h2 : iv.2 with
    | ofNat a =>
      rw [h2] at hhi; dsimp only
      have hnat : a ≤ ((a + (pw - 1)) / pw) * pw := by
        have hdm := Nat.div_add_mod (a + (pw - 1)) pw
        have hlt := Nat.mod_lt (a + (pw - 1)) hpw
        rw [Nat.mul_comm] at hdm; omega
      have hR : (a : ℝ) ≤ ((Nat.div (Nat.add a (Nat.sub pw 1)) pw : ℕ) : ℝ) * (pw : ℝ) := by
        change (a : ℝ) ≤ (((a + (pw - 1)) / pw : ℕ) : ℝ) * (pw : ℝ); exact_mod_cast hnat
      simpa using hhi.trans hR
    | negSucc a =>
      rw [h2] at hhi; dsimp only; rw [int_negOfNat_cast]
      have hnat : ((a + 1) / pw) * pw ≤ a + 1 := Nat.div_mul_le_self (a + 1) pw
      have hR : ((Nat.div (Nat.add a 1) pw : ℕ) : ℝ) * (pw : ℝ) ≤ ((a + 1 : ℕ) : ℝ) := by
        change (((a + 1) / pw : ℕ) : ℝ) * (pw : ℝ) ≤ _; exact_mod_cast hnat
      simp only [Int.cast_negSucc] at hhi
      push_cast at hhi hR ⊢; linarith

private lemma ivMulDivPow2H_sound {x : ℝ} {iv : Iv} {c pw : ℕ}
    (hx : InIv x iv) (hc : 0 < c) (hpw : 0 < pw) :
    InIv (x * (c : ℝ) / (pw : ℝ)) (ivMulDivPow2H iv c pw) := by
  have hpwR : (0 : ℝ) < (pw : ℝ) := by exact_mod_cast hpw
  have hcR : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
  rcases hx with ⟨hlo, hhi⟩
  unfold ivMulDivPow2H; dsimp only [InIv]
  have hSx : (S : ℝ) * (x * (c : ℝ) / (pw : ℝ)) = (((S : ℝ) * x) * (c : ℝ)) / (pw : ℝ) := by ring
  rw [hSx]
  constructor
  · rw [le_div_iff₀ hpwR]
    cases h1 : iv.1 with
    | ofNat a =>
      rw [h1] at hlo; dsimp only
      have hnat : (a * c / pw) * pw ≤ a * c := Nat.div_mul_le_self (a * c) pw
      have hR : ((Nat.div (Nat.mul a c) pw : ℕ) : ℝ) * (pw : ℝ) ≤ (a : ℝ) * (c : ℝ) := by
        change (((a * c) / pw : ℕ) : ℝ) * (pw : ℝ) ≤ _; exact_mod_cast hnat
      have hmul := mul_le_mul_of_nonneg_right hlo hcR
      simpa using hR.trans hmul
    | negSucc a =>
      rw [h1] at hlo; dsimp only
      have hpos : 1 ≤ (a + 1) * c := Nat.mul_pos (Nat.succ_pos a) hc
      have hnat : (a + 1) * c ≤ (((a + 1) * c - 1) / pw + 1) * pw := by
        have hdm := Nat.div_add_mod ((a + 1) * c - 1) pw
        have hlt := Nat.mod_lt ((a + 1) * c - 1) hpw
        rw [Nat.mul_comm] at hdm
        have hexp : (((a + 1) * c - 1) / pw + 1) * pw = ((a + 1) * c - 1) / pw * pw + pw := by ring
        omega
      have hR : (((a + 1) * c : ℕ) : ℝ) ≤ (((Nat.div (Nat.sub (Nat.mul (Nat.add a 1) c) 1) pw : ℕ) : ℝ) + 1) * (pw : ℝ) := by
        change (((a + 1) * c : ℕ) : ℝ) ≤ ((((a + 1) * c - 1) / pw : ℕ) + 1 : ℝ) * (pw : ℝ)
        exact_mod_cast hnat
      have hmul := mul_le_mul_of_nonneg_right hlo hcR
      simp only [Int.cast_negSucc] at hmul ⊢
      push_cast at hmul hR ⊢; linarith
  · rw [div_le_iff₀ hpwR]
    cases h2 : iv.2 with
    | ofNat a =>
      rw [h2] at hhi; dsimp only
      have hnat : a * c ≤ ((a * c + (pw - 1)) / pw) * pw := by
        have hdm := Nat.div_add_mod (a * c + (pw - 1)) pw
        have hlt := Nat.mod_lt (a * c + (pw - 1)) hpw
        rw [Nat.mul_comm] at hdm; omega
      have hR : (a : ℝ) * (c : ℝ) ≤ ((Nat.div (Nat.add (Nat.mul a c) (Nat.sub pw 1)) pw : ℕ) : ℝ) * (pw : ℝ) := by
        change (a : ℝ) * (c : ℝ) ≤ (((a * c + (pw - 1)) / pw : ℕ) : ℝ) * (pw : ℝ)
        exact_mod_cast hnat
      have hmul := mul_le_mul_of_nonneg_right hhi hcR
      simpa using hmul.trans hR
    | negSucc a =>
      rw [h2] at hhi; dsimp only; rw [int_negOfNat_cast]
      have hnat : ((a + 1) * c / pw) * pw ≤ (a + 1) * c := Nat.div_mul_le_self ((a + 1) * c) pw
      have hR : ((Nat.div (Nat.mul (Nat.add a 1) c) pw : ℕ) : ℝ) * (pw : ℝ) ≤ (((a + 1) * c : ℕ) : ℝ) := by
        change (((a + 1) * c / pw : ℕ) : ℝ) * (pw : ℝ) ≤ _; exact_mod_cast hnat
      have hmul := mul_le_mul_of_nonneg_right hhi hcR
      simp only [Int.cast_negSucc] at hmul
      push_cast at hmul hR ⊢; linarith

theorem splitPoly3H_sound {f : ℝ → ℝ} {m h : ℝ} {p : Poly3}
    (hp : Poly3Encl f m h p) :
    Poly3Encl f (m - h / 2) (h / 2) (splitPoly3H p).1 ∧
    Poly3Encl f (m + h / 2) (h / 2) (splitPoly3H p).2 := by
  unfold splitPoly3H; dsimp only
  constructor
  · intro v hv
    have hu : |(v - 1) / 2| ≤ 1 := by
      have := abs_le.mp hv; exact abs_le.mpr ⟨by linarith, by linarith⟩
    obtain ⟨c0, c1, c2, c3, h0, h1, h2, h3, hfeq⟩ := hp ((v - 1) / 2) hu
    have hc1_2 := ivDivPow2H_sound h1 (by decide : 0 < 2)
    have hc2_2 := ivDivPow2H_sound h2 (by decide : 0 < 2)
    have hc2_4 := ivDivPow2H_sound h2 (by decide : 0 < 4)
    have hc3_8 := ivDivPow2H_sound h3 (by decide : 0 < 8)
    have hc3_38 := ivMulDivPow2H_sound h3 (by decide : 0 < 3) (by decide : 0 < 8)
    refine ⟨(c0 + c2 / 4) - (c1 / 2 + c3 / 8),
            (c1 / 2 + c3 * 3 / 8) - c2 / 2,
            c2 / 4 - c3 * 3 / 8,
            c3 / 8,
            InIv_sub (InIv_add h0 (by simpa using hc2_4)) (InIv_add (by simpa using hc1_2) (by simpa using hc3_8)),
            InIv_sub (InIv_add (by simpa using hc1_2) (by simpa using hc3_38)) (by simpa using hc2_2),
            InIv_sub (by simpa using hc2_4) (by simpa using hc3_38),
            by simpa using hc3_8, ?_⟩
    have hx : m - h / 2 + h / 2 * v = m + h * ((v - 1) / 2) := by ring
    rw [hx, hfeq]; ring
  · intro v hv
    have hu : |(v + 1) / 2| ≤ 1 := by
      have := abs_le.mp hv; exact abs_le.mpr ⟨by linarith, by linarith⟩
    obtain ⟨c0, c1, c2, c3, h0, h1, h2, h3, hfeq⟩ := hp ((v + 1) / 2) hu
    have hc1_2 := ivDivPow2H_sound h1 (by decide : 0 < 2)
    have hc2_2 := ivDivPow2H_sound h2 (by decide : 0 < 2)
    have hc2_4 := ivDivPow2H_sound h2 (by decide : 0 < 4)
    have hc3_8 := ivDivPow2H_sound h3 (by decide : 0 < 8)
    have hc3_38 := ivMulDivPow2H_sound h3 (by decide : 0 < 3) (by decide : 0 < 8)
    refine ⟨(c0 + c2 / 4) + (c1 / 2 + c3 / 8),
            (c1 / 2 + c3 * 3 / 8) + c2 / 2,
            c2 / 4 + c3 * 3 / 8,
            c3 / 8,
            InIv_add (InIv_add h0 (by simpa using hc2_4)) (InIv_add (by simpa using hc1_2) (by simpa using hc3_8)),
            InIv_add (InIv_add (by simpa using hc1_2) (by simpa using hc3_38)) (by simpa using hc2_2),
            InIv_add (by simpa using hc2_4) (by simpa using hc3_38),
            by simpa using hc3_8, ?_⟩
    have hx : m + h / 2 + h / 2 * v = m + h * ((v + 1) / 2) := by ring
    rw [hx, hfeq]; ring

def HkListValid : (ℝ → ℝ) → KnotList → Prop
  | f, [] => ∀ x, f x = 0
  | f, it :: rest =>
      0 ≤ it.1 ∧ it.1 ≤ 8 * (S : Int) ∧
      ∃ (w : ℝ) (fRest : ℝ → ℝ),
        InSNat w (it.2.1, it.2.2.1, it.2.2.2) ∧
        HkListValid fRest rest ∧
        ∀ x, f x = fRest x + w * Trace86.Hk ((it.1 : ℝ) / S - x)

def HdListValid : (ℝ → ℝ) → KnotList → Prop
  | f, [] => ∀ x, f x = 0
  | f, it :: rest =>
      0 ≤ it.1 ∧ it.1 ≤ 8 * (S : Int) ∧
      ∃ (w : ℝ) (fRest : ℝ → ℝ),
        InSNat w (it.2.1, it.2.2.1, it.2.2.2) ∧
        HdListValid fRest rest ∧
        ∀ x, f x = fRest x + w * Trace86.Hd ((it.1 : ℝ) / S - x)

private lemma extractRunHk_sound {N : ℕ} {e G : ℕ → ℝ} {getKnot : Nat → Int} {getHeight getSlope : Nat → Iv}
    {getKS : Nat → Int × Iv}
    (hD : DataValid N e G getKnot getHeight getSlope)
    (hKS : ∀ i ≤ N, (getKS i).1 = getKnot i ∧ (getKS i).2 = getSlope i)
    {r0 r1 : ℕ} (hr1N : r1 ≤ N) :
    ∀ (n i0 : ℕ) (sL : Iv) (fAcc : ℝ → ℝ) (acc res : KnotList),
      r0 ≤ i0 → i0 + n ≤ r1 + 1 →
      (0 < n → InIv (if r0 < i0 then slope e G (i0 - 1) else 0) sL) →
      HkListValid fAcc acc →
      extractRunHk getKS r1 n i0 sL acc = some res →
      HkListValid (fun x => fAcc x + ∑ i ∈ Finset.Ico i0 (i0 + n),
          (-2 : ℝ) * (((if i < r1 then slope e G i else 0) - (if r0 < i then slope e G (i - 1) else 0)) * Hk (x - e i))) res := by
  intro n
  induction n with
  | zero =>
    intro i0 sL fAcc acc res _ _ _ hacc hres
    simp only [extractRunHk, Option.some.injEq] at hres; subst hres
    have hEq : (fun x => fAcc x + ∑ i ∈ Finset.Ico i0 (i0 + 0),
        (-2 : ℝ) * (((if i < r1 then slope e G i else 0) - (if r0 < i then slope e G (i - 1) else 0)) * Hk (x - e i))) = fAcc := by
      funext x; simp
    rwa [hEq]
  | succ n ih =>
    intro i0 sL fAcc acc res hi0 hi1 hsL_hyp hacc hres
    have hi0N : i0 ≤ N := by omega
    obtain ⟨hkEq, hsEq⟩ := hKS i0 hi0N
    have hsL : InIv (if r0 < i0 then slope e G (i0 - 1) else 0) sL := hsL_hyp (Nat.succ_pos n)
    have hsR : InIv (if i0 < r1 then slope e G i0 else 0)
        (match Nat.ble (Nat.add i0 1) r1 with | true => (getKS i0).2 | false => ivZero) := by
      rw [hsEq]
      cases h1 : Nat.ble (Nat.add i0 1) r1 with
      | true =>
        have hlt : i0 < r1 := by have := Nat.le_of_ble_eq_true h1; change i0 + 1 ≤ r1 at this; omega
        simp only [hlt, ↓reduceIte]; exact hD.2.2.2.2.2.2.2 i0 (by omega)
      | false =>
        have hge : ¬(i0 < r1) := by intro hc; have := Nat.ble_eq.mpr (show Nat.add i0 1 ≤ r1 by change i0 + 1 ≤ r1; omega); rw [this] at h1; cases h1
        simp only [hge, ↓reduceIte]; exact InIv_zero
    have hkb := hD.2.2.2.2.2.1 i0 hi0N
    have hkb0 : 0 ≤ (getKS i0).1 := by rw [hkEq]; exact hkb.1
    have hkb8 : (getKS i0).1 ≤ 8 * (S : Int) := by rw [hkEq]; exact hkb.2
    unfold extractRunHk at hres; dsimp only at hres
    set sR_iv := match Nat.ble (Nat.add i0 1) r1 with | true => (getKS i0).2 | false => ivZero
    have hj := InIv_sub hsR hsL
    have hsNext : 0 < n → InIv (if r0 < i0 + 1 then slope e G (i0 + 1 - 1) else 0) sR_iv := fun hn => by
      have hi0lt : i0 < r1 := by omega
      have hr0lt : r0 < i0 + 1 := by omega
      simpa only [hi0lt, hr0lt, Nat.add_sub_cancel, ↓reduceIte] using hsR
    have hHkConv : ∀ x, (-2 : ℝ) * (((if i0 < r1 then slope e G i0 else 0) - (if r0 < i0 then slope e G (i0 - 1) else 0)) * Hk (x - e i0)) =
        ((-2 : ℝ) * ((if i0 < r1 then slope e G i0 else 0) - (if r0 < i0 then slope e G (i0 - 1) else 0))) *
          Trace86.Hk (((getKS i0).1 : ℝ) / S - x) := fun x => by
      rw [hkEq, hD.2.2.2.2.1 i0 hi0N, ← Hk_neg, neg_sub]; ring
    have hstepRes : ∀ (sR : Iv), sR = sR_iv →
        (match Int.sub sR.1 sL.2, Int.sub sR.2 sL.1 with
         | Int.ofNat a, Int.ofNat b =>
           extractRunHk getKS r1 n (Nat.add i0 1) sR (((getKS i0).1, true, Nat.mul 2 a, Nat.mul 2 b) :: acc)
         | Int.negSucc a, Int.negSucc b =>
           extractRunHk getKS r1 n (Nat.add i0 1) sR (((getKS i0).1, false, Nat.mul 2 (Nat.add b 1), Nat.mul 2 (Nat.add a 1)) :: acc)
         | _, _ => none) = some res →
        HkListValid (fun x => fAcc x + ∑ i ∈ Finset.Ico i0 (i0 + (n + 1)),
          (-2 : ℝ) * (((if i < r1 then slope e G i else 0) - (if r0 < i then slope e G (i - 1) else 0)) * Hk (x - e i))) res := by
      intro sR hsReq hres'
      rw [← hsReq] at hj hsNext
      cases hlo : Int.sub sR.1 sL.2 with
      | ofNat a =>
        cases hhi : Int.sub sR.2 sL.1 with
        | negSucc _ => rw [hlo, hhi] at hres'; cases hres'
        | ofNat b =>
          rw [hlo, hhi] at hres'; dsimp only at hres'
          have hwS : InSNat ((-2 : ℝ) * ((if i0 < r1 then slope e G i0 else 0) - (if r0 < i0 then slope e G (i0 - 1) else 0)))
              (true, Nat.mul 2 a, Nat.mul 2 b) := by
            rcases hj with ⟨h1, h2⟩
            change ((Int.sub sR.1 sL.2 : Int) : ℝ) ≤ _ at h1
            change _ ≤ ((Int.sub sR.2 sL.1 : Int) : ℝ) at h2
            rw [hlo] at h1; rw [hhi] at h2
            dsimp only [InSNat]; change -((2 * b : ℕ) : ℝ) ≤ _ ∧ _ ≤ -((2 * a : ℕ) : ℝ)
            simp only [Int.ofNat_eq_natCast, Int.cast_natCast] at h1 h2
            push_cast at h1 h2 ⊢; exact ⟨by linarith, by linarith⟩
          have hstep : HkListValid (fun x => fAcc x + (-2 : ℝ) * (((if i0 < r1 then slope e G i0 else 0) -
              (if r0 < i0 then slope e G (i0 - 1) else 0)) * Hk (x - e i0)))
              (((getKS i0).1, true, Nat.mul 2 a, Nat.mul 2 b) :: acc) :=
            ⟨hkb0, hkb8, _, fAcc, hwS, hacc, fun x => by dsimp only; rw [hHkConv x]⟩
          have hrec := ih (i0 + 1) sR _ _ res (by omega) (by omega) hsNext hstep hres'
          convert hrec using 1; funext x
          rw [show i0 + (n + 1) = (i0 + 1) + n by omega, Finset.sum_eq_sum_Ico_succ_bot (by omega : i0 < i0 + 1 + n)]; ring
      | negSucc a =>
        cases hhi : Int.sub sR.2 sL.1 with
        | ofNat _ => rw [hlo, hhi] at hres'; cases hres'
        | negSucc b =>
          rw [hlo, hhi] at hres'; dsimp only at hres'
          have hwS : InSNat ((-2 : ℝ) * ((if i0 < r1 then slope e G i0 else 0) - (if r0 < i0 then slope e G (i0 - 1) else 0)))
              (false, Nat.mul 2 (Nat.add b 1), Nat.mul 2 (Nat.add a 1)) := by
            rcases hj with ⟨h1, h2⟩
            change ((Int.sub sR.1 sL.2 : Int) : ℝ) ≤ _ at h1
            change _ ≤ ((Int.sub sR.2 sL.1 : Int) : ℝ) at h2
            rw [hlo] at h1; rw [hhi] at h2
            simp only [Int.cast_negSucc] at h1 h2
            dsimp only [InSNat]; change ((2 * (b + 1) : ℕ) : ℝ) ≤ _ ∧ _ ≤ ((2 * (a + 1) : ℕ) : ℝ)
            push_cast at h1 h2 ⊢; exact ⟨by linarith, by linarith⟩
          have hstep : HkListValid (fun x => fAcc x + (-2 : ℝ) * (((if i0 < r1 then slope e G i0 else 0) -
              (if r0 < i0 then slope e G (i0 - 1) else 0)) * Hk (x - e i0)))
              (((getKS i0).1, false, Nat.mul 2 (Nat.add b 1), Nat.mul 2 (Nat.add a 1)) :: acc) :=
            ⟨hkb0, hkb8, _, fAcc, hwS, hacc, fun x => by dsimp only; rw [hHkConv x]⟩
          have hrec := ih (i0 + 1) sR _ _ res (by omega) (by omega) hsNext hstep hres'
          convert hrec using 1; funext x
          rw [show i0 + (n + 1) = (i0 + 1) + n by omega, Finset.sum_eq_sum_Ico_succ_bot (by omega : i0 < i0 + 1 + n)]; ring
    exact hstepRes _ (by dsimp only [sR_iv]; cases Nat.ble (Nat.add i0 1) r1 <;> rfl) hres

theorem extractRunsItems_sound {N : ℕ} {e G : ℕ → ℝ} {getKnot : Nat → Int} {getHeight getSlope : Nat → Iv}
    {getKS : Nat → Int × Iv}
    (hD : DataValid N e G getKnot getHeight getSlope)
    (hKS : ∀ i ≤ N, (getKS i).1 = getKnot i ∧ (getKS i).2 = getSlope i) :
    ∀ (runs : List (Nat × Nat)) (fHk fHd : ℝ → ℝ) (hks hds resHk resHd : KnotList),
      HkListValid fHk hks → HdListValid fHd hds →
      extractRunsItems getKS getHeight N runs hks hds = some (resHk, resHd) →
      ∃ fHk' fHd' : ℝ → ℝ,
        (∀ x, fHk' x + fHd' x = fHk x + fHd x + runsNegTwoPot e G runs x) ∧
        HkListValid fHk' resHk ∧ HdListValid fHd' resHd := by
  intro runs
  induction runs with
  | nil =>
    intro fHk fHd hks hds resHk resHd hHk hHd hres
    simp only [extractRunsItems, Option.some.injEq, Prod.mk.injEq] at hres
    obtain ⟨rfl, rfl⟩ := hres
    exact ⟨fHk, fHd, fun x => by simp [runsNegTwoPot_nil], hHk, hHd⟩
  | cons r rest ih =>
    rcases r with ⟨r0, r1⟩
    intro fHk fHd hks hds resHk resHd hHk hHd hres
    unfold extractRunsItems at hres; dsimp only at hres
    cases hchk : (Nat.ble (Nat.add r0 1) r1 && Nat.ble r1 N) with
    | false => rw [hchk] at hres; cases hres
    | true =>
      rw [hchk] at hres; dsimp only at hres
      simp only [Bool.and_eq_true] at hchk
      have h01 : r0 < r1 := Nat.ble_eq.mp hchk.1
      have h1N : r1 ≤ N := Nat.ble_eq.mp hchk.2
      have hk0Eq : (getKS r0).1 = getKnot r0 := (hKS r0 (by omega)).1
      have hk1Eq : (getKS r1).1 = getKnot r1 := (hKS r1 h1N).1
      have hHd_neg : ∀ t : ℝ, Trace86.Hd (-t) = -Trace86.Hd t := fun t => by
        unfold Trace86.Hd; rw [Real.log_neg_eq_log]; ring
      have hstep1 : ∃ hds1' : KnotList,
          HdListValid (fun x => fHd x + 2 * G r1 * Trace86.Hd (x - e r1)) hds1' ∧
          (match (match Nat.ble 1 r0 with
            | false => some hds1'
            | true =>
              let h0 := getHeight r0
              match h0.1, h0.2 with
              | Int.ofNat a, Int.ofNat b => some (((getKS r0).1, false, Nat.mul 2 a, Nat.mul 2 b) :: hds1')
              | _, _ => none) with
          | none => none
          | some hds2' =>
            match extractRunHk getKS r1 (Nat.sub (Nat.add r1 1) r0) r0 ivZero hks with
            | none => none
            | some hks' => extractRunsItems getKS getHeight N rest hks' hds2') = some (resHk, resHd) := by
        cases hlt : Nat.ble (Nat.add r1 1) N with
        | false =>
          rw [hlt] at hres; dsimp only at hres
          have hr1N : r1 = N := by
            by_contra hc; have := Nat.ble_eq.mpr (show Nat.add r1 1 ≤ N by change r1 + 1 ≤ N; omega); rw [this] at hlt; cases hlt
          have hGN : G r1 = 0 := by rw [hr1N]; exact hD.2.2.2.1
          have hEq : (fun x => fHd x + 2 * G r1 * Trace86.Hd (x - e r1)) = fHd := by funext x; simp [hGN]
          exact ⟨hds, by rwa [hEq], hres⟩
        | true =>
          rw [hlt] at hres; dsimp only at hres
          have hkb := hD.2.2.2.2.2.1 r1 h1N
          have hG1 := hD.2.2.2.2.2.2.1 r1 h1N
          cases h1a : (getHeight r1).1 with
          | negSucc _ => rw [h1a] at hres; cases hres
          | ofNat a =>
            cases h1b : (getHeight r1).2 with
            | negSucc _ => rw [h1a, h1b] at hres; cases hres
            | ofNat b =>
              rw [h1a, h1b] at hres; dsimp only at hres
              have hwS : InSNat ((-2 : ℝ) * G r1) (true, Nat.mul 2 a, Nat.mul 2 b) := by
                rcases hG1 with ⟨g1, g2⟩; rw [h1a] at g1; rw [h1b] at g2
                dsimp only [InSNat]; change -((2 * b : ℕ) : ℝ) ≤ _ ∧ _ ≤ -((2 * a : ℕ) : ℝ)
                simp only [Int.ofNat_eq_natCast, Int.cast_natCast] at g1 g2
                push_cast at g1 g2 ⊢; exact ⟨by linarith, by linarith⟩
              refine ⟨((getKS r1).1, true, Nat.mul 2 a, Nat.mul 2 b) :: hds, ?_, hres⟩
              refine ⟨by rw [hk1Eq]; exact hkb.1, by rw [hk1Eq]; exact hkb.2, (-2 : ℝ) * G r1, fHd, hwS, hHd, fun x => ?_⟩
              rw [hk1Eq, hD.2.2.2.2.1 r1 h1N, show (getKnot r1 : ℝ) / S - x = -(x - (getKnot r1 : ℝ) / S) by ring, hHd_neg]; ring
      obtain ⟨hds1', hHd1, hres1⟩ := hstep1
      have hstep2 : ∃ hds2' : KnotList,
          HdListValid (fun x => fHd x + 2 * G r1 * Trace86.Hd (x - e r1) - 2 * G r0 * Trace86.Hd (x - e r0)) hds2' ∧
          (match extractRunHk getKS r1 (Nat.sub (Nat.add r1 1) r0) r0 ivZero hks with
          | none => none
          | some hks' => extractRunsItems getKS getHeight N rest hks' hds2') = some (resHk, resHd) := by
        cases hpos : Nat.ble 1 r0 with
        | false =>
          rw [hpos] at hres1; dsimp only at hres1
          have hr00 : r0 = 0 := by
            by_contra hc; have := Nat.ble_eq.mpr (show 1 ≤ r0 by omega); rw [this] at hpos; cases hpos
          have hG0 : G r0 = 0 := by rw [hr00]; exact hD.2.2.1
          have hEq : (fun x => fHd x + 2 * G r1 * Trace86.Hd (x - e r1) - 2 * G r0 * Trace86.Hd (x - e r0)) =
              (fun x => fHd x + 2 * G r1 * Trace86.Hd (x - e r1)) := by funext x; simp [hG0]
          exact ⟨hds1', by rwa [hEq], hres1⟩
        | true =>
          rw [hpos] at hres1; dsimp only at hres1
          have hkb := hD.2.2.2.2.2.1 r0 (by omega)
          have hG0 := hD.2.2.2.2.2.2.1 r0 (by omega)
          cases h0a : (getHeight r0).1 with
          | negSucc _ => rw [h0a] at hres1; cases hres1
          | ofNat a =>
            cases h0b : (getHeight r0).2 with
            | negSucc _ => rw [h0a, h0b] at hres1; cases hres1
            | ofNat b =>
              rw [h0a, h0b] at hres1; dsimp only at hres1
              have hwS : InSNat (2 * G r0) (false, Nat.mul 2 a, Nat.mul 2 b) := by
                rcases hG0 with ⟨g1, g2⟩; rw [h0a] at g1; rw [h0b] at g2
                dsimp only [InSNat]; change ((2 * a : ℕ) : ℝ) ≤ _ ∧ _ ≤ ((2 * b : ℕ) : ℝ)
                simp only [Int.ofNat_eq_natCast, Int.cast_natCast] at g1 g2
                push_cast at g1 g2 ⊢; exact ⟨by linarith, by linarith⟩
              refine ⟨((getKS r0).1, false, Nat.mul 2 a, Nat.mul 2 b) :: hds1', ?_, hres1⟩
              refine ⟨by rw [hk0Eq]; exact hkb.1, by rw [hk0Eq]; exact hkb.2, 2 * G r0, _, hwS, hHd1, fun x => ?_⟩
              rw [hk0Eq, hD.2.2.2.2.1 r0 (by omega), show (getKnot r0 : ℝ) / S - x = -(x - (getKnot r0 : ℝ) / S) by ring, hHd_neg]; ring
      obtain ⟨hds2', hHd2, hres2⟩ := hstep2
      cases hhks' : extractRunHk getKS r1 (Nat.sub (Nat.add r1 1) r0) r0 ivZero hks with
      | none => rw [hhks'] at hres2; cases hres2
      | some hks' =>
        rw [hhks'] at hres2; dsimp only at hres2
        have hHk1 := extractRunHk_sound hD hKS h1N (Nat.sub (Nat.add r1 1) r0) r0 ivZero fHk hks hks'
          le_rfl (by change r0 + (r1 + 1 - r0) ≤ r1 + 1; omega) (fun _ => by simp [InIv_zero]) hHk hhks'
        obtain ⟨fHk', fHd', hsum, hHk', hHd'⟩ := ih _ _ hks' hds2' resHk resHd hHk1 hHd2 hres2
        refine ⟨fHk', fHd', fun x => ?_, hHk', hHd'⟩
        rw [hsum x, runsNegTwoPot_cons]
        have hsubEq : r0 + Nat.sub (Nat.add r1 1) r0 = r1 + 1 := by change r0 + (r1 + 1 - r0) = r1 + 1; omega
        rw [hsubEq, sum_integral_log_mul_pwPiece_run hD.1 h01 h1N x, ← Finset.mul_sum]; ring

private lemma hoistHkList_sound {thrHk : ℕ} {mP : Int} {hPN h4 : ℕ}
    (hhPN : 0 < hPN) (hhHalf : 2 * hPN ≤ S) (hmPbnd : mP.natAbs ≤ 8 * S) :
    ∀ (xs : KnotList) (fXs fAcc fRem : ℝ → ℝ) (acc : HkAcc) (rem : KnotList),
      HkListValid fXs xs → HkAccValid fAcc ((mP : ℝ) / S) hPN acc → HkListValid fRem rem →
      let r := hoistHkList thrHk mP hPN h4 xs acc rem
      ∃ fAcc' fRem' : ℝ → ℝ,
        (∀ x, fAcc' x + fRem' x = fAcc x + fRem x + fXs x) ∧
        (r.1 = false → ∀ x, fAcc' x = fAcc x) ∧
        HkAccValid fAcc' ((mP : ℝ) / S) hPN r.2.1 ∧
        HkListValid fRem' r.2.2 := by
  intro xs
  induction xs with
  | nil =>
    intro fXs fAcc fRem acc rem hXs hAcc hRem
    exact ⟨fAcc, fRem, fun x => by rw [hXs x, add_zero], fun _ _ => rfl, hAcc, hRem⟩
  | cons it rest ih =>
    intro fXs fAcc fRem acc rem hXs hAcc hRem
    obtain ⟨he0, he8, w, fRest, hw, hRest, hfEq⟩ := hXs
    unfold hoistHkList; dsimp only
    cases hd2 : Nat.ble (Nat.mul 2 hPN) (Int.sub it.1 mP).natAbs with
    | false =>
      dsimp only
      have hRem1 : HkListValid (fun x => fRem x + w * Trace86.Hk ((it.1 : ℝ) / S - x)) (it :: rem) :=
        ⟨he0, he8, w, fRem, hw, hRem, fun _ => rfl⟩
      obtain ⟨fAcc', fRem', hsum, hno, hA', hR'⟩ := ih fRest fAcc _ acc (it :: rem) hRest hAcc hRem1
      exact ⟨fAcc', fRem', fun x => by rw [hsum x, hfEq x]; ring, hno, hA', hR'⟩
    | true =>
      dsimp only
      cases hthr : Nat.ble (Nat.mul it.2.2.2 h4)
          (Nat.mul thrHk (Nat.mul (Nat.sub (Int.sub it.1 mP).natAbs hPN) (Nat.sub (Int.sub it.1 mP).natAbs hPN))) with
      | true =>
        dsimp only
        have hbnd : (it.1 - mP).natAbs ≤ 16 * S := by omega
        have hAcc1 := hkFactStep_sound hAcc hw hhPN hhHalf hbnd
        obtain ⟨fAcc', fRem', hsum, _, hA', hR'⟩ := ih fRest _ fRem _ rem hRest hAcc1 hRem
        exact ⟨fAcc', fRem', fun x => by rw [hsum x, hfEq x]; ring, (fun hc => by cases hc), hA', hR'⟩
      | false =>
        dsimp only
        have hRem1 : HkListValid (fun x => fRem x + w * Trace86.Hk ((it.1 : ℝ) / S - x)) (it :: rem) :=
          ⟨he0, he8, w, fRem, hw, hRem, fun _ => rfl⟩
        obtain ⟨fAcc', fRem', hsum, hno, hA', hR'⟩ := ih fRest fAcc _ acc (it :: rem) hRest hAcc hRem1
        exact ⟨fAcc', fRem', fun x => by rw [hsum x, hfEq x]; ring, hno, hA', hR'⟩

private lemma hoistHdList_sound {thrHd : ℕ} {mP : Int} {hPN h4 : ℕ}
    (hhPN : 0 < hPN) (hhHalf : 2 * hPN ≤ S) (hmPbnd : mP.natAbs ≤ 8 * S) :
    ∀ (xs : KnotList) (fXs fAcc fRem : ℝ → ℝ) (acc : HdAcc) (rem : KnotList),
      HdListValid fXs xs → HdAccValid fAcc ((mP : ℝ) / S) hPN acc → HdListValid fRem rem →
      let r := hoistHdList thrHd mP hPN h4 xs acc rem
      ∃ fAcc' fRem' : ℝ → ℝ,
        (∀ x, fAcc' x + fRem' x = fAcc x + fRem x + fXs x) ∧
        (r.1 = false → ∀ x, fAcc' x = fAcc x) ∧
        HdAccValid fAcc' ((mP : ℝ) / S) hPN r.2.1 ∧
        HdListValid fRem' r.2.2 := by
  intro xs
  induction xs with
  | nil =>
    intro fXs fAcc fRem acc rem hXs hAcc hRem
    exact ⟨fAcc, fRem, fun x => by rw [hXs x, add_zero], fun _ _ => rfl, hAcc, hRem⟩
  | cons it rest ih =>
    intro fXs fAcc fRem acc rem hXs hAcc hRem
    obtain ⟨he0, he8, w, fRest, hw, hRest, hfEq⟩ := hXs
    unfold hoistHdList; dsimp only
    cases hd2 : Nat.ble (Nat.mul 2 hPN) (Int.sub it.1 mP).natAbs with
    | false =>
      dsimp only
      have hRem1 : HdListValid (fun x => fRem x + w * Trace86.Hd ((it.1 : ℝ) / S - x)) (it :: rem) :=
        ⟨he0, he8, w, fRem, hw, hRem, fun _ => rfl⟩
      obtain ⟨fAcc', fRem', hsum, hno, hA', hR'⟩ := ih fRest fAcc _ acc (it :: rem) hRest hAcc hRem1
      exact ⟨fAcc', fRem', fun x => by rw [hsum x, hfEq x]; ring, hno, hA', hR'⟩
    | true =>
      dsimp only
      cases hthr : Nat.ble (Nat.mul it.2.2.2 h4)
          (Nat.mul thrHd (Nat.mul (Nat.sub (Int.sub it.1 mP).natAbs hPN)
            (Nat.mul (Nat.sub (Int.sub it.1 mP).natAbs hPN) (Nat.sub (Int.sub it.1 mP).natAbs hPN)))) with
      | true =>
        dsimp only
        have h2le : 2 * hPN ≤ (it.1 - mP).natAbs := Nat.ble_eq.mp hd2
        have hsep : hPN < (it.1 - mP).natAbs := by omega
        have hbnd : (it.1 - mP).natAbs ≤ 16 * S := by omega
        have hAcc1 := hdFactStep_sound hAcc hw hhPN hhHalf hsep hbnd
        obtain ⟨fAcc', fRem', hsum, _, hA', hR'⟩ := ih fRest _ fRem _ rem hRest hAcc1 hRem
        exact ⟨fAcc', fRem', fun x => by rw [hsum x, hfEq x]; ring, (fun hc => by cases hc), hA', hR'⟩
      | false =>
        dsimp only
        have hRem1 : HdListValid (fun x => fRem x + w * Trace86.Hd ((it.1 : ℝ) / S - x)) (it :: rem) :=
          ⟨he0, he8, w, fRem, hw, hRem, fun _ => rfl⟩
        obtain ⟨fAcc', fRem', hsum, hno, hA', hR'⟩ := ih fRest fAcc _ acc (it :: rem) hRest hAcc hRem1
        exact ⟨fAcc', fRem', fun x => by rw [hsum x, hfEq x]; ring, hno, hA', hR'⟩

private lemma evalAllHkList_sound {mP : Int} {hPN : ℕ}
    (hhPN : 0 < hPN) (hhHalf : 2 * hPN ≤ S) (hmPbnd : mP.natAbs ≤ 8 * S) :
    ∀ (xs : KnotList) (fXs fAcc : ℝ → ℝ) (acc : HkAcc),
      HkListValid fXs xs → HkAccValid fAcc ((mP : ℝ) / S) hPN acc →
      HkAccValid (fun x => fAcc x + fXs x) ((mP : ℝ) / S) hPN (evalAllHkList mP hPN xs acc) := by
  intro xs
  induction xs with
  | nil =>
    intro fXs fAcc acc hXs hAcc
    have hEq : (fun x => fAcc x + fXs x) = fAcc := by funext x; rw [hXs x, add_zero]
    rw [hEq]; exact hAcc
  | cons it rest ih =>
    intro fXs fAcc acc hXs hAcc
    obtain ⟨he0, he8, w, fRest, hw, hRest, hfEq⟩ := hXs
    have hbnd : (it.1 - mP).natAbs ≤ 16 * S := by omega
    have hAcc1 := hkFactStep_sound hAcc hw hhPN hhHalf hbnd
    have hrec := ih fRest _ _ hRest hAcc1
    unfold evalAllHkList
    convert hrec using 1; funext x; rw [hfEq x]; ring

private lemma evalAllHdList_sound {mP : Int} {hPN : ℕ}
    (hhPN : 0 < hPN) (hhHalf : 2 * hPN ≤ S) (hmPbnd : mP.natAbs ≤ 8 * S) :
    ∀ (xs : KnotList) (fXs fAcc : ℝ → ℝ) (acc : HdAcc),
      HdListValid fXs xs → HdAccValid fAcc ((mP : ℝ) / S) hPN acc →
      (evalAllHdList mP hPN xs acc).1 = true →
      HdAccValid (fun x => fAcc x + fXs x) ((mP : ℝ) / S) hPN (evalAllHdList mP hPN xs acc).2 := by
  intro xs
  induction xs with
  | nil =>
    intro fXs fAcc acc hXs hAcc _
    have hEq : (fun x => fAcc x + fXs x) = fAcc := by funext x; rw [hXs x, add_zero]
    rw [hEq]; exact hAcc
  | cons it rest ih =>
    intro fXs fAcc acc hXs hAcc hok
    obtain ⟨he0, he8, w, fRest, hw, hRest, hfEq⟩ := hXs
    unfold evalAllHdList at hok ⊢
    cases hsepB : Nat.ble (Nat.add hPN 1) (Int.sub it.1 mP).natAbs with
    | false => rw [hsepB] at hok; cases hok
    | true =>
      rw [hsepB] at hok; dsimp only at hok ⊢
      have hsep : hPN < (it.1 - mP).natAbs := Nat.ble_eq.mp hsepB
      have hbnd : (it.1 - mP).natAbs ≤ 16 * S := by omega
      have hAcc1 := hdFactStep_sound hAcc hw hhPN hhHalf hsep hbnd
      have hrec := ih fRest _ _ hRest hAcc1 hok
      convert hrec using 1; funext x; rw [hfEq x]; ring

private lemma poly3Encl_add_h {f g : ℝ → ℝ} {m h : ℝ} {p q : Poly3}
    (hf : Poly3Encl f m h p) (hg : Poly3Encl g m h q) :
    Poly3Encl (fun x => f x + g x) m h (poly3Add p q) := fun u hu => by
  obtain ⟨a0, a1, a2, a3, ha0, ha1, ha2, ha3, hfeq⟩ := hf u hu
  obtain ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, hgeq⟩ := hg u hu
  exact ⟨a0 + b0, a1 + b1, a2 + b2, a3 + b3,
    InIv_add ha0 hb0, InIv_add ha1 hb1, InIv_add ha2 hb2, InIv_add ha3 hb3, by dsimp only; rw [hfeq, hgeq]; ring⟩

private lemma hkAccZero_valid_h (m : ℝ) (hPN : ℕ) : HkAccValid (fun _ => 0) m hPN hkAccZero := by
  refine ⟨fun _ => 0, fun _ => 0, fun _ => by ring, ?_, fun u _ => ⟨0, 0, 0, 0, by ring, ?_⟩⟩
  · intro u _; exact ⟨0, 0, 0, 0, InIv_zero, InIv_zero, InIv_zero, InIv_zero, by ring⟩
  · simp [hkAccZero, hkCZero, hkEZero, hkCVal, pairVal]

private lemma hdAccZero_valid_h (m : ℝ) (hPN : ℕ) : HdAccValid (fun _ => 0) m hPN hdAccZero := by
  refine ⟨fun _ => 0, fun _ => 0, fun _ => by ring, ?_, fun u _ => ⟨0, 0, 0, 0, by ring, ?_⟩⟩
  · intro u _; exact ⟨0, 0, 0, 0, InIv_zero, InIv_zero, InIv_zero, InIv_zero, by ring⟩
  · simp [hdAccZero, hkCZero, hkEZero, hkCVal, pairVal]

theorem poly3ZeroH_sound (m h : ℝ) : Poly3Encl (fun _ => 0) m h poly3ZeroH := fun _ _ =>
  ⟨0, 0, 0, 0, InIv_zero, InIv_zero, InIv_zero, InIv_zero, by ring⟩

theorem verifyHoistSub_sound {thrHk thrHd : ℕ}
    {polys : List (List Int × Iv)} {ws : List ℝ} {cBaseR : ℝ} {cBase : Iv}
    (hcBase : InIv cBaseR cBase)
    (hlen : polys.length = ws.length)
    (hws : ∀ i < polys.length, 0 ≤ ws.getD i 0 ∧ InIv (ws.getD i 0) (polys.getD i ([], ivZero)).2)
    (hlogAll : ∀ m h : Int, m.natAbs ≤ 8 * S → 0 < h → h ≤ 4 * SI →
      ∀ i < polys.length, (polyShift (polys.getD i ([], ivZero)).1 m h).foldl (fun a x => a + (ivAbsHi x).natAbs) 0 + 1 < S * 2 ^ 128) :
    ∀ (fuel : ℕ) (mP hP : Int) (fL fCarry fHk fHd : ℝ → ℝ)
      (L : LocalPoly) (pCarry : Poly3) (hks hds : KnotList) (cmds : List Nat),
      0 < hP → 0 ≤ mP - hP → mP + hP ≤ 8 * SI →
      ((L.length = 9 ∨ L.length = 15) ∨ cmds.head? = some 0) →
      LocalPolyEnclVar fL ((mP : ℝ) / S) ((hP : ℝ) / S) L →
      Poly3Encl fCarry ((mP : ℝ) / S) ((hP : ℝ) / S) pCarry →
      HkListValid fHk hks → HdListValid fHd hds →
      (verifyHoistSub thrHk thrHd polys cBase fuel mP hP L pCarry hks hds cmds).1 = true →
      ∀ x : ℝ, ((mP : ℝ) / S) - ((hP : ℝ) / S) ≤ x → x ≤ ((mP : ℝ) / S) + ((hP : ℝ) / S) →
        (∀ i < polys.length, evalHighToLow (polys.getD i ([], ivZero)).1 x ≠ 0) →
        0 < cBaseR + x + fL x + fCarry x + fHk x + fHd x -
          ∑ i ∈ Finset.range polys.length, ws.getD i 0 * Real.log |evalHighToLow (polys.getD i ([], ivZero)).1 x| := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h; simp [verifyHoistSub] at h
  | succ fuel ih =>
    intro mP hP fL fCarry fHk fHd L pCarry hks hds cmds hhP hmLo hmHi hLlen hL hCarry hHk hHd hok x hxLo hxHi hQne
    cases cmds with
    | nil => simp [verifyHoistSub] at hok
    | cons cmd rest =>
      cases hP with
      | negSucc _ => simp [verifyHoistSub] at hok
      | ofNat hPN =>
        unfold verifyHoistSub at hok; dsimp only at hok
        cases hhok : (Nat.ble 1 hPN && Nat.ble (Nat.mul 2 hPN) S) with
        | false => rw [hhok] at hok; cases hok
        | true =>
          rw [hhok] at hok; dsimp only at hok
          simp only [Bool.and_eq_true] at hhok
          have hhPN : 0 < hPN := Nat.ble_eq.mp hhok.1
          have hhHalf : 2 * hPN ≤ S := Nat.ble_eq.mp hhok.2
          have hCastH : ((Int.ofNat hPN : Int) : ℝ) = (hPN : ℝ) := by simp
          have hmPbnd : mP.natAbs ≤ 8 * S := by
            have hSI : SI = (S : Int) := rfl
            have hmHi' : mP + Int.ofNat hPN ≤ 8 * (S : Int) := by rwa [← hSI]
            have hnat : (mP.natAbs : Int) = mP := Int.natAbs_of_nonneg (by omega)
            have hZ : (mP.natAbs : Int) ≤ ((8 * S : Nat) : Int) := by rw [hnat]; push_cast; omega
            exact Int.ofNat_le.mp hZ
          have hhLe4 : Int.ofNat hPN ≤ 4 * SI := by omega
          cases hcmd0 : Nat.beq cmd 0 with
          | true =>
            rw [hcmd0] at hok; dsimp only at hok
            set p0Iv : Poly3 :=
              ((Int.sub (ivAdd (ivAdd cBase (mP, mP)) (L.getD 0 ivZero)).1 (sumAbsHi (L.drop 4)),
                Int.add (ivAdd (ivAdd cBase (mP, mP)) (L.getD 0 ivZero)).2 (sumAbsHi (L.drop 4))),
               ivAdd (Int.ofNat hPN, Int.ofNat hPN) (L.getD 1 ivZero), L.getD 2 ivZero, L.getD 3 ivZero)
            have hp0 : Poly3Encl (fun y => cBaseR + y + fL y) ((mP : ℝ) / S) ((hPN : ℝ) / S) p0Iv := by
              rw [← hCastH]; exact LocalPolyEnclVar_toPoly3 hcBase hL
            cases hhd : evalAllHdList mP hPN hds hdAccZero with
            | mk okHd hdA =>
              cases okHd with
              | false => rw [hhd] at hok; cases hok
              | true =>
                rw [hhd] at hok; dsimp only at hok
                set hSq := Nat.mul hPN hPN
                set h3 := Nat.mul hSq hPN
                set h4 := Nat.mul hSq hSq
                set hkA := evalAllHkList mP hPN hks hkAccZero
                set pRuns := poly3Add (poly3Add p0Iv pCarry)
                  (poly3Add (hdAccToPoly3 hPN hSq h3 h4 hdA) (hkAccToPoly3 hPN hSq h3 h4 hkA))
                have hposMin : 0 < cubicMinLo (evalPolysLoop1Int mP (Int.ofNat hPN) polys pRuns) := by
                  cases hc : cubicMinLo (evalPolysLoop1Int mP (Int.ofNat hPN) polys pRuns) with
                  | negSucc _ => dsimp only [pRuns, p0Iv, hSq, h3, h4, hkA] at hc; rw [hc] at hok; cases hok
                  | ofNat n =>
                    dsimp only [pRuns, p0Iv, hSq, h3, h4, hkA] at hc; rw [hc] at hok; dsimp only [intLeFast] at hok
                    have h1n : 1 ≤ n := Nat.ble_eq.mp hok
                    change 0 < (n : Int); omega
                have hHdA : HdAccValid (fun y => 0 + fHd y) ((mP : ℝ) / S) hPN hdA := by
                  have h := evalAllHdList_sound hhPN hhHalf hmPbnd hds fHd (fun _ => 0) hdAccZero hHd (hdAccZero_valid_h _ _) (by rw [hhd])
                  rw [hhd] at h; exact h
                have hHkA : HkAccValid (fun y => 0 + fHk y) ((mP : ℝ) / S) hPN hkA :=
                  evalAllHkList_sound hhPN hhHalf hmPbnd hks fHk (fun _ => 0) hkAccZero hHk (hkAccZero_valid_h _ _)
                have hP_hd := hdAccToPoly3_sound rfl rfl rfl hHdA
                have hP_hk := hkAccToPoly3_sound rfl rfl rfl hHkA
                have hCarry' : Poly3Encl fCarry ((mP : ℝ) / S) ((hPN : ℝ) / S) pCarry := by rwa [← hCastH]
                have hP_all : Poly3Encl (fun y => cBaseR + y + fL y + fCarry y + fHk y + fHd y)
                    ((mP : ℝ) / S) (((Int.ofNat hPN : Int) : ℝ) / S) pRuns := by
                  rw [hCastH]
                  convert poly3Encl_add_h (poly3Encl_add_h hp0 hCarry') (poly3Encl_add_h hP_hd hP_hk) using 1
                  funext y; ring
                have hpolys := evalPolysLoop1Int_sound (P := fun y => ∀ i < polys.length, evalHighToLow (polys.getD i ([], ivZero)).1 y ≠ 0)
                  polys ws _ _ hlen (fun _ h => h) hws (hlogAll mP (Int.ofNat hPN) hmPbnd hhP hhLe4) hP_all.toLowerOn
                exact cubicMinLo_sound (div_pos (by rw [hCastH]; exact_mod_cast hhPN) Sr_pos) hpolys hposMin x hxLo hxHi hQne
          | false =>
            rw [hcmd0] at hok; dsimp only at hok
            have hL915 : L.length = 9 ∨ L.length = 15 := by
              rcases hLlen with h | h
              · exact h
              · simp only [List.head?_cons, Option.some.injEq] at h; subst h; simp at hcmd0
            cases hmod : Nat.beq (Nat.mod hPN 2) 0 with
            | false => rw [hmod] at hok; cases hok
            | true =>
              rw [hmod] at hok; dsimp only at hok
              have heven : hPN % 2 = 0 := Nat.eq_of_beq_eq_true hmod
              have h2half : 2 * (hPN / 2) = hPN := by omega
              have hhalfPos : 0 < Int.ofNat (Nat.div hPN 2) := by change (0 : Int) < ((hPN / 2 : ℕ) : Int); omega
              have hhalfR : ((Int.ofNat (Nat.div hPN 2) : Int) : ℝ) / S = (((Int.ofNat hPN : Int) : ℝ) / S) / 2 := by
                have h2 : (2 : ℝ) * ((hPN / 2 : ℕ) : ℝ) = (hPN : ℝ) := by exact_mod_cast h2half
                change ((hPN / 2 : ℕ) : ℝ) / (S : ℝ) = ((hPN : ℝ) / (S : ℝ)) / 2
                rw [← h2]; ring
              set hSq := Nat.mul hPN hPN
              set h3 := Nat.mul hSq hPN
              set h4 := Nat.mul hSq hSq
              set rHk := hoistHkList thrHk mP hPN h4 hks hkAccZero []
              set rHd := hoistHdList thrHd mP hPN h4 hds hdAccZero []
              obtain ⟨fHkH, fHkRem, hHkSum, hHkNo, hHkH_v, hHkRem_v⟩ :=
                hoistHkList_sound hhPN hhHalf hmPbnd hks fHk (fun _ => 0) (fun _ => 0) hkAccZero [] hHk (hkAccZero_valid_h _ _) (fun _ => rfl)
              obtain ⟨fHdH, fHdRem, hHdSum, hHdNo, hHdH_v, hHdRem_v⟩ :=
                hoistHdList_sound hhPN hhHalf hmPbnd hds fHd (fun _ => 0) (fun _ => 0) hdAccZero [] hHd (hdAccZero_valid_h _ _) (fun _ => rfl)
              set pNew := match rHk.1 || rHd.1 with
                | false => pCarry
                | true =>
                  let p1 := match rHk.1 with | true => poly3Add pCarry (hkAccToPoly3 hPN hSq h3 h4 rHk.2.1) | false => pCarry
                  match rHd.1 with | true => poly3Add p1 (hdAccToPoly3 hPN hSq h3 h4 rHd.2.1) | false => p1
              have hpNew : Poly3Encl (fun y => fCarry y + fHkH y + fHdH y) ((mP : ℝ) / S) (((Int.ofNat hPN : Int) : ℝ) / S) pNew := by
                have hCarry' : Poly3Encl fCarry ((mP : ℝ) / S) ((hPN : ℝ) / S) pCarry := by rwa [← hCastH]
                rw [hCastH]
                dsimp only [pNew]
                cases h1 : rHk.1 with
                | false =>
                  have hHk0 := hHkNo h1
                  cases h2 : rHd.1 with
                  | false =>
                    have hHd0 := hHdNo h2
                    simp only [Bool.false_or]
                    convert hCarry' using 1; funext y; rw [hHk0 y, hHd0 y]; ring
                  | true =>
                    simp only [Bool.false_or]
                    convert poly3Encl_add_h hCarry' (hdAccToPoly3_sound rfl rfl rfl hHdH_v) using 1
                    funext y; rw [hHk0 y]; ring
                | true =>
                  cases h2 : rHd.1 with
                  | false =>
                    have hHd0 := hHdNo h2
                    simp only [Bool.true_or]
                    convert poly3Encl_add_h hCarry' (hkAccToPoly3_sound rfl rfl rfl hHkH_v) using 1
                    funext y; rw [hHd0 y]; ring
                  | true =>
                    simp only [Bool.true_or]
                    exact poly3Encl_add_h (poly3Encl_add_h hCarry' (hkAccToPoly3_sound rfl rfl rfl hHkH_v))
                      (hdAccToPoly3_sound rfl rfl rfl hHdH_v)
              have hSumEq : fCarry x + fHk x + fHd x = (fCarry x + fHkH x + fHdH x) + fHkRem x + fHdRem x := by
                have h1 := hHkSum x; have h2 := hHdSum x; linarith
              rw [show cBaseR + x + fL x + fCarry x + fHk x + fHd x =
                  cBaseR + x + fL x + (fCarry x + fHkH x + fHdH x) + fHkRem x + fHdRem x by linarith [hSumEq]]
              obtain ⟨hPL, hPR⟩ := splitPoly3H_sound hpNew
              obtain ⟨hLsLen0, hLs⟩ := shrinkLocalTo9_sound hL
              have hLsLen : (shrinkLocalTo9 L).length = 9 ∨ (shrinkLocalTo9 L).length = 15 := hLsLen0 hL915
              set hh := Int.ofNat (Nat.div hPN 2)
              have hmL_eq : ((Int.sub mP hh : Int) : ℝ) / S = (mP : ℝ) / S - (((Int.ofNat hPN : Int) : ℝ) / S) / 2 := by
                change ((mP - hh : Int) : ℝ) / S = _; push_cast; rw [sub_div, hhalfR]
              have hmR_eq : ((Int.add mP hh : Int) : ℝ) / S = (mP : ℝ) / S + (((Int.ofNat hPN : Int) : ℝ) / S) / 2 := by
                change ((mP + hh : Int) : ℝ) / S = _; push_cast; rw [add_div, hhalfR]
              have hPL' : Poly3Encl (fun y => fCarry y + fHkH y + fHdH y) (((Int.sub mP hh : Int) : ℝ) / S) ((hh : ℝ) / S) (splitPoly3H pNew).1 := by
                rw [hmL_eq, hhalfR]; exact hPL
              have hPR' : Poly3Encl (fun y => fCarry y + fHkH y + fHdH y) (((Int.add mP hh : Int) : ℝ) / S) ((hh : ℝ) / S) (splitPoly3H pNew).2 := by
                rw [hmR_eq, hhalfR]; exact hPR
              have h2I : 2 * hh = Int.ofNat hPN := by
                change 2 * ((hPN / 2 : ℕ) : ℤ) = (hPN : ℤ); exact_mod_cast h2half
              have hL_ge : 0 ≤ Int.sub mP hh - hh := by
                change 0 ≤ mP - hh - hh; omega
              have hL_le : Int.sub mP hh + hh ≤ 8 * SI := by
                change mP - hh + hh ≤ 8 * SI; omega
              have hR_ge : 0 ≤ Int.add mP hh - hh := by
                change 0 ≤ mP + hh - hh; omega
              have hR_le : Int.add mP hh + hh ≤ 8 * SI := by
                change mP + hh + hh ≤ 8 * SI; omega
              set lr := match rest with | 0 :: 0 :: _ => l2lDeg3Both9 (shrinkLocalTo9 L) | _ => l2lDeg8Both9 (shrinkLocalTo9 L)
              have hlrEncl : LocalPolyEnclVar fL (((Int.sub mP hh : Int) : ℝ) / S) ((hh : ℝ) / S) lr.1 ∧
                  LocalPolyEnclVar fL (((Int.add mP hh : Int) : ℝ) / S) ((hh : ℝ) / S) lr.2 ∧
                  ((lr.1.length = 9 ∨ lr.1.length = 15) ∨ rest.head? = some 0) ∧
                  ((lr.2.length = 9 ∨ lr.2.length = 15) ∨ ∃ rt, rest = 0 :: 0 :: rt) := by
                have hmL_l2l : ((Int.sub mP hh : Int) : ℝ) / S = (mP : ℝ) / S + (-1 : ℝ) * (((Int.ofNat hPN : Int) : ℝ) / S / 2) := by rw [hmL_eq]; ring
                have hmR_l2l : ((Int.add mP hh : Int) : ℝ) / S = (mP : ℝ) / S + (1 : ℝ) * (((Int.ofNat hPN : Int) : ℝ) / S / 2) := by rw [hmR_eq]; ring
                by_cases h00 : ∃ rt, rest = 0 :: 0 :: rt
                · obtain ⟨rt, hrtEq⟩ := h00
                  have hlrEq : lr = l2lDeg3Both9 (shrinkLocalTo9 L) := by dsimp only [lr]; rw [hrtEq]; rfl
                  obtain ⟨hLL, hLR⟩ := l2lDeg3Both9_sound hLsLen hLs
                  rw [hlrEq, hmL_l2l, hmR_l2l, hhalfR]
                  exact ⟨hLL, hLR, Or.inr (by rw [hrtEq]; rfl), Or.inr ⟨rt, hrtEq⟩⟩
                · have hlrEq : lr = l2lDeg8Both9 (shrinkLocalTo9 L) := by
                    dsimp only [lr]
                    cases rest with
                    | nil => rfl
                    | cons c1 rt1 =>
                      cases c1 with
                      | succ _ => rfl
                      | zero =>
                        cases rt1 with
                        | nil => rfl
                        | cons c2 rt2 =>
                          cases c2 with
                          | succ _ => rfl
                          | zero => exact absurd ⟨rt2, rfl⟩ h00
                  obtain ⟨hLenL, hLenR, hLL, hLR⟩ := l2lDeg8Both9_sound hLsLen hLs
                  rw [hlrEq, hmL_l2l, hmR_l2l, hhalfR]
                  exact ⟨hLL, hLR, Or.inl hLenL, Or.inl hLenR⟩
              obtain ⟨hLL_v, hLR_v, hLenL, hLenR⟩ := hlrEncl
              change (match verifyHoistSub thrHk thrHd polys cBase fuel (Int.sub mP hh) hh lr.1 (splitPoly3H pNew).1 rHk.2.2 rHd.2.2 rest with
                | (false, _) => (false, [])
                | (true, rest2) => verifyHoistSub thrHk thrHd polys cBase fuel (Int.add mP hh) hh lr.2 (splitPoly3H pNew).2 rHk.2.2 rHd.2.2 rest2).1 = true at hok
              cases hrL : verifyHoistSub thrHk thrHd polys cBase fuel (Int.sub mP hh) hh lr.1 (splitPoly3H pNew).1 rHk.2.2 rHd.2.2 rest with
              | mk okL rest2 =>
                cases okL with
                | false => rw [hrL] at hok; simp at hok
                | true =>
                  rw [hrL] at hok; dsimp only at hok
                  have hrL1 : (verifyHoistSub thrHk thrHd polys cBase fuel (Int.sub mP hh) hh lr.1 (splitPoly3H pNew).1 rHk.2.2 rHd.2.2 rest).1 = true := by rw [hrL]
                  rcases le_total x ((mP : ℝ) / S) with hxL | hxR
                  · exact ih (Int.sub mP hh) hh fL (fun y => fCarry y + fHkH y + fHdH y) fHkRem fHdRem
                      lr.1 (splitPoly3H pNew).1 rHk.2.2 rHd.2.2 rest hhalfPos hL_ge hL_le hLenL hLL_v hPL' hHkRem_v hHdRem_v hrL1 x
                      (by rw [hmL_eq, hhalfR]; linarith) (by rw [hmL_eq, hhalfR]; linarith) hQne
                  · have hLenR2 : (lr.2.length = 9 ∨ lr.2.length = 15) ∨ rest2.head? = some 0 := by
                      rcases hLenR with h | ⟨rt2, hrtEq⟩
                      · exact Or.inl h
                      · rw [hrtEq] at hrL
                        cases fuel with
                        | zero => simp [verifyHoistSub] at hrL
                        | succ f' =>
                          unfold verifyHoistSub at hrL; dsimp only [hh] at hrL
                          cases h1 : (Nat.ble 1 (Nat.div hPN 2) && Nat.ble (Nat.mul 2 (Nat.div hPN 2)) S) with
                          | false => rw [h1] at hrL; cases hrL
                          | true =>
                            rw [h1] at hrL; dsimp only at hrL
                            cases h2 : evalAllHdList (Int.sub mP (Int.ofNat (Nat.div hPN 2))) (Nat.div hPN 2) rHd.2.2 hdAccZero with
                            | mk ok2 hd2 =>
                              cases ok2 with
                              | false => rw [h2] at hrL; cases hrL
                              | true =>
                                rw [h2] at hrL; dsimp only at hrL
                                have hrest2Eq : rest2 = 0 :: rt2 := (Prod.mk.inj hrL).2.symm
                                rw [hrest2Eq]; exact Or.inr rfl
                    exact ih (Int.add mP hh) hh fL (fun y => fCarry y + fHkH y + fHdH y) fHkRem fHdRem
                      lr.2 (splitPoly3H pNew).2 rHk.2.2 rHd.2.2 rest2 hhalfPos hR_ge hR_le hLenR2 hLR_v hPR' hHkRem_v hHdRem_v hok x
                      (by rw [hmR_eq, hhalfR]; linarith) (by rw [hmR_eq, hhalfR]; linarith) hQne

end Trace86.Fmm

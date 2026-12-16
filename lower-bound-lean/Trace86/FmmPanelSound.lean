module

public import Trace86.FmmEnergySound3
import Trace86.Cert.DataCheck


@[expose] public section

open MeasureTheory Set Real Polynomial AuxCore

namespace Trace86.Fmm

def Poly3Encl (f : ℝ → ℝ) (m h : ℝ) (p : Poly3) : Prop :=
  ∀ u : ℝ, |u| ≤ 1 →
    ∃ c0 c1 c2 c3 : ℝ,
      InIv c0 p.1 ∧ InIv c1 p.2.1 ∧ InIv c2 p.2.2.1 ∧ InIv c3 p.2.2.2 ∧
      f (m + h * u) = c0 + c1 * u + c2 * u ^ 2 + c3 * u ^ 3

def Poly3LowerOn (P : ℝ → Prop) (f : ℝ → ℝ) (m h : ℝ) (p : Poly3) : Prop :=
  ∀ u : ℝ, |u| ≤ 1 → P (m + h * u) →
    ∃ c0 c1 c2 c3 : ℝ,
      InIv c0 p.1 ∧ InIv c1 p.2.1 ∧ InIv c2 p.2.2.1 ∧ InIv c3 p.2.2.2 ∧
      c0 + c1 * u + c2 * u ^ 2 + c3 * u ^ 3 ≤ f (m + h * u)

theorem Poly3Encl.toLowerOn {P : ℝ → Prop} {f : ℝ → ℝ} {m h : ℝ} {p : Poly3}
    (hE : Poly3Encl f m h p) : Poly3LowerOn P f m h p := fun u hu _ => by
  obtain ⟨c0, c1, c2, c3, h0, h1, h2, h3, heq⟩ := hE u hu
  exact ⟨c0, c1, c2, c3, h0, h1, h2, h3, heq.ge⟩

theorem Poly3LowerOn_add {P : ℝ → Prop} {f g : ℝ → ℝ} {m h : ℝ} {p q : Poly3}
    (hf : Poly3LowerOn P f m h p) (hg : Poly3LowerOn P g m h q) :
    Poly3LowerOn P (fun x => f x + g x) m h (poly3Add p q) := fun u hu hP => by
  obtain ⟨a0, a1, a2, a3, ha0, ha1, ha2, ha3, ha⟩ := hf u hu hP
  obtain ⟨b0, b1, b2, b3, hb0, hb1, hb2, hb3, hb⟩ := hg u hu hP
  exact ⟨a0 + b0, a1 + b1, a2 + b2, a3 + b3,
    InIv_add ha0 hb0, InIv_add ha1 hb1, InIv_add ha2 hb2, InIv_add ha3 hb3, by linarith⟩

theorem Poly3Encl_mulIv {f : ℝ → ℝ} {w m h : ℝ} {wIv : Iv} {p : Poly3}
    (hw : InIv w wIv) (hf : Poly3Encl f m h p) :
    Poly3Encl (fun x => w * f x) m h (poly3MulIv wIv p) := fun u hu => by
  obtain ⟨c0, c1, c2, c3, h0, h1, h2, h3, heq⟩ := hf u hu
  exact ⟨w * c0, w * c1, w * c2, w * c3,
    InIv_mul hw h0, InIv_mul hw h1, InIv_mul hw h2, InIv_mul hw h3, by dsimp only; rw [heq]; ring⟩

theorem cubicMinLo_sound {P : ℝ → Prop} {f : ℝ → ℝ} {m h : ℝ} {p : Poly3}
    (hh : 0 < h) (hf : Poly3LowerOn P f m h p) (hpos : 0 < cubicMinLo p) :
    ∀ x : ℝ, m - h ≤ x → x ≤ m + h → P x → 0 < f x := by
  intro x hlo hhi hPx
  set u := (x - m) / h
  have hu : |u| ≤ 1 := by
    rw [abs_div, abs_of_pos hh, div_le_one hh, abs_le]
    exact ⟨by linarith, by linarith⟩
  have hxu : m + h * u = x := by dsimp [u]; field_simp [hh.ne']; ring
  rw [← hxu] at hPx ⊢
  obtain ⟨c0, c1, c2, c3, h0, h1, h2, h3, hle⟩ := hf u hu hPx
  have hS_pos := Sr_pos
  have hc0 : (p.1.1 : ℝ) ≤ (S : ℝ) * c0 := h0.1
  have hc2 : (p.2.2.1.1 : ℝ) ≤ (S : ℝ) * c2 := h2.1
  have hc3 : -((ivAbsHi p.2.2.2 : Int) : ℝ) ≤ (S : ℝ) * c3 * u ^ 3 := by
    have ha := InIv_abs_le h3
    have hu3 : |u ^ 3| ≤ 1 := by
      rw [abs_pow]
      have : |u| ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ (abs_nonneg u) hu 3
      simpa using this
    have hmul : |(S : ℝ) * c3 * u ^ 3| ≤ (ivAbsHi p.2.2.2 : ℝ) := by
      rw [abs_mul, abs_mul, abs_of_pos hS_pos]
      exact (mul_le_of_le_one_right (mul_nonneg hS_pos.le (abs_nonneg c3)) hu3).trans ha
    exact (abs_le.mp hmul).1
  set c1Mid : Int := Int.ediv (p.2.1.1 + p.2.1.2) 2
  set c1Rad : Int := max (p.2.1.2 - c1Mid) (c1Mid - p.2.1.1)
  have hc1_dev : |(S : ℝ) * c1 - (c1Mid : ℝ)| ≤ (c1Rad : ℝ) := by
    rw [abs_le]
    have h1a : (p.2.1.1 : ℝ) ≤ (S : ℝ) * c1 := h1.1
    have h1b : (S : ℝ) * c1 ≤ (p.2.1.2 : ℝ) := h1.2
    have hr1 : ((p.2.1.2 - c1Mid : Int) : ℝ) ≤ (c1Rad : ℝ) := by exact_mod_cast le_max_left _ _
    have hr2 : ((c1Mid - p.2.1.1 : Int) : ℝ) ≤ (c1Rad : ℝ) := by exact_mod_cast le_max_right _ _
    push_cast at hr1 hr2
    exact ⟨by linarith, by linarith⟩
  have hc1u : (c1Mid : ℝ) * u - (c1Rad : ℝ) ≤ (S : ℝ) * c1 * u := by
    have hdiff : |((S : ℝ) * c1 - (c1Mid : ℝ)) * u| ≤ (c1Rad : ℝ) := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) hu).trans hc1_dev
    have := (abs_le.mp hdiff).1
    linarith
  have hc2u : (p.2.2.1.1 : ℝ) * u ^ 2 ≤ (S : ℝ) * c2 * u ^ 2 :=
    mul_le_mul_of_nonneg_right hc2 (sq_nonneg u)
  have hS_lower : ((p.1.1 - ivAbsHi p.2.2.2 - c1Rad : Int) : ℝ) + ((c1Mid : ℝ) * u + (p.2.2.1.1 : ℝ) * u ^ 2) ≤
      (S : ℝ) * (c0 + c1 * u + c2 * u ^ 2 + c3 * u ^ 3) := by
    push_cast; linarith
  have hcm_le : (cubicMinLo p : ℝ) ≤
      ((p.1.1 - ivAbsHi p.2.2.2 - c1Rad : Int) : ℝ) + ((c1Mid : ℝ) * u + (p.2.2.1.1 : ℝ) * u ^ 2) := by
    unfold cubicMinLo
    dsimp only
    split_ifs with hcase
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcase
      obtain ⟨hc2pos, hble⟩ := hcase
      have hc2R : (0 : ℝ) < (p.2.2.1.1 : ℝ) := by exact_mod_cast hc2pos
      have hv := quad_lower_vertex (b := (c1Mid : ℝ)) (c := (p.2.2.1.1 : ℝ)) (u := u) hc2R
      have hden_pos : 0 < 4 * p.2.2.1.1.natAbs := by omega
      have hcd := le_cdiv (a := c1Mid * c1Mid) hden_pos
      have hnat_eq : (p.2.2.1.1.natAbs : ℝ) = (p.2.2.1.1 : ℝ) := by
        have hZ : (p.2.2.1.1.natAbs : Int) = p.2.2.1.1 := by omega
        have hR := congrArg (Int.cast (R := ℝ)) hZ; rwa [Int.cast_natCast] at hR
      push_cast at hcd
      rw [hnat_eq] at hcd
      have hsq : (c1Mid : ℝ) ^ 2 / (4 * (p.2.2.1.1 : ℝ)) ≤ (cdiv (c1Mid * c1Mid) (4 * p.2.2.1.1.natAbs) : ℝ) := by
        simpa [sq, mul_assoc] using hcd
      rw [Int.cast_sub]
      change ((p.1.1 - ivAbsHi p.2.2.2 - c1Rad : Int) : ℝ) - (cdiv (c1Mid * c1Mid) (4 * p.2.2.1.1.natAbs) : ℝ) ≤
        ((p.1.1 - ivAbsHi p.2.2.2 - c1Rad : Int) : ℝ) + ((c1Mid : ℝ) * u + (p.2.2.1.1 : ℝ) * u ^ 2)
      linarith
    · have hcond : (p.2.2.1.1 : ℝ) ≤ 0 ∨ 2 * (p.2.2.1.1 : ℝ) < |(c1Mid : ℝ)| := by
        by_cases h1' : 0 < p.2.2.1.1
        · right
          have hnot : ¬ ((c1Mid.natAbs : Int) ≤ 2 * p.2.2.1.1) := by
            intro hle'; apply hcase
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨h1', hle'⟩
          have hgt : 2 * p.2.2.1.1 < (c1Mid.natAbs : Int) := by omega
          have hgtR : (2 : ℝ) * (p.2.2.1.1 : ℝ) < ((c1Mid.natAbs : Int) : ℝ) := by exact_mod_cast hgt
          simpa using hgtR
        · left; exact_mod_cast (show p.2.2.1.1 ≤ 0 by omega)
      have he := quad_lower_endpoints (b := (c1Mid : ℝ)) (c := (p.2.2.1.1 : ℝ)) hu hcond
      rw [Int.cast_add, Int.cast_min, Int.cast_add, Int.cast_add, Int.cast_neg]
      change ((p.1.1 - ivAbsHi p.2.2.2 - c1Rad : Int) : ℝ) + min (-(c1Mid : ℝ) + (p.2.2.1.1 : ℝ)) ((c1Mid : ℝ) + (p.2.2.1.1 : ℝ)) ≤
        ((p.1.1 - ivAbsHi p.2.2.2 - c1Rad : Int) : ℝ) + ((c1Mid : ℝ) * u + (p.2.2.1.1 : ℝ) * u ^ 2)
      linarith
  have hposR : (0 : ℝ) < (cubicMinLo p : ℝ) := by exact_mod_cast hpos
  have hSfx : 0 < (S : ℝ) * f (m + h * u) := by
    have hmul := mul_le_mul_of_nonneg_left hle hS_pos.le
    linarith
  exact pos_of_mul_pos_right hSfx hS_pos.le

theorem hdDeg3OnPanel_sound {eS mP hP : Int}
    (hh : 0 < hP) (hsep : hP.natAbs < (eS - mP).natAbs)
    (hbnd : (eS - mP).natAbs < S * 2 ^ 128) :
    Poly3Encl (fun x => Trace86.Hd ((eS : ℝ) / S - x)) ((mP : ℝ) / S) ((hP : ℝ) / S)
      (hdDeg3OnPanel eS mP hP) := by
  intro u hu
  set t0 : ℝ := ((eS - mP : Int) : ℝ) / S
  set h : ℝ := (hP : ℝ) / S
  have hh0 : 0 < h := div_pos (by exact_mod_cast hh) Sr_pos
  have ht0_abs : |t0| = ((eS - mP).natAbs : ℝ) / S := by
    dsimp [t0]; rw [abs_div, abs_of_pos Sr_pos]; simp
  have hP_nat : (hP.natAbs : ℝ) = (hP : ℝ) := by
    have hZ : (hP.natAbs : Int) = hP := by omega
    have hR := congrArg (Int.cast (R := ℝ)) hZ; rwa [Int.cast_natCast] at hR
  have ht_gt : h < |t0| := by
    rw [ht0_abs]; dsimp [h]; rw [← hP_nat]
    exact div_lt_div_of_pos_right (by exact_mod_cast hsep) Sr_pos
  have htay := Hd_deg3_taylor_bound hh0.le ht_gt hu
  have hsub_eq : (eS : ℝ) / S - ((mP : ℝ) / S + h * u) = t0 - h * u := by
    dsimp [t0, h]; push_cast; ring
  set err : ℝ := Trace86.Hd (t0 - h * u) -
    (Trace86.Hd t0 - h * Real.log |t0| * u + h ^ 2 / (2 * t0) * u ^ 2 + h ^ 3 / (6 * t0 ^ 2) * u ^ 3)
  refine ⟨Trace86.Hd t0 + err, -(h * Real.log |t0|), h ^ 2 / (2 * t0), h ^ 3 / (6 * t0 ^ 2), ?_, ?_, ?_, ?_, ?_⟩
  ·
    unfold hdDeg3OnPanel; dsimp only
    have hatPos : 0 < (eS - mP).natAbs := by omega
    have hS128 : S ≤ 2 ^ 128 := by decide
    have hlg : InIv (Real.log |t0|) (ivLogRat (eS - mP).natAbs S) := by
      rw [ht0_abs]; exact InIv_logRat hatPos S_pos hbnd (by nlinarith)
    have hc0 : InIv (Trace86.Hd t0) (ivMul (eS - mP, eS - mP) (ivSub (ivLogRat (eS - mP).natAbs S) ivOne)) := by
      have h1 := InIv_mul (InIv_pt (eS - mP)) (InIv_sub hlg InIv_one)
      dsimp [ivPt] at h1
      convert h1 using 1; unfold Trace86.Hd; rw [Real.log_abs]; dsimp [t0]; ring
    have hdenPos : 0 < (((eS - mP).natAbs : Int) - hP).natAbs := by omega
    have hden_eq : ((((eS - mP).natAbs : Int) - hP).natAbs : ℝ) = ((eS - mP).natAbs : ℝ) - (hP : ℝ) := by
      have hZ : ((((eS - mP).natAbs : Int) - hP).natAbs : Int) = ((eS - mP).natAbs : Int) - hP := by omega
      have hR := congrArg (Int.cast (R := ℝ)) hZ
      rwa [Int.cast_natCast, Int.cast_sub, Int.cast_natCast] at hR
    set q : ℝ := h / (|t0| - h)
    have hq0 : 0 ≤ q := div_nonneg hh0.le (by linarith)
    have hqHi : (S : ℝ) * q ≤ (cdiv (hP * SI) (((eS - mP).natAbs : Int) - hP).natAbs : ℝ) := by
      have heq : (S : ℝ) * q = ((hP * SI : Int) : ℝ) / ((((eS - mP).natAbs : Int) - hP).natAbs : ℝ) := by
        dsimp [q, h]; rw [ht0_abs, hden_eq, ← sub_div, div_div_div_cancel_right₀ Sr_pos.ne']
        push_cast; rw [SI_cast]; ring
      rw [heq]; exact le_cdiv hdenPos
    set qHi := cdiv (hP * SI) (((eS - mP).natAbs : Int) - hP).natAbs
    have hq2 : (S : ℝ) * (q * q) ≤ (cshrS (qHi * qHi) : ℝ) := by
      refine le_trans ?_ (le_cshrS _)
      rw [le_div_iff₀ Sr_pos, Int.cast_mul]
      have : (S : ℝ) * (q * q) * (S : ℝ) = ((S : ℝ) * q) * ((S : ℝ) * q) := by ring
      rw [this]; exact mul_le_mul hqHi hqHi (mul_nonneg Sr_pos.le hq0) (le_trans (mul_nonneg Sr_pos.le hq0) hqHi)
    have hq3 : (S : ℝ) * (q ^ 3) ≤ (cshrS (cshrS (qHi * qHi) * qHi) : ℝ) := by
      refine le_trans ?_ (le_cshrS _)
      rw [le_div_iff₀ Sr_pos, Int.cast_mul]
      have : (S : ℝ) * (q ^ 3) * (S : ℝ) = ((S : ℝ) * (q * q)) * ((S : ℝ) * q) := by ring
      rw [this]; exact mul_le_mul hq2 hqHi (mul_nonneg Sr_pos.le hq0) (le_trans (mul_nonneg Sr_pos.le (mul_nonneg hq0 hq0)) hq2)
    have hhq3 : (S : ℝ) * (h * q ^ 3) ≤ (cshrS (hP * cshrS (cshrS (qHi * qHi) * qHi)) : ℝ) := by
      refine le_trans ?_ (le_cshrS _)
      rw [le_div_iff₀ Sr_pos, Int.cast_mul]
      have : (S : ℝ) * (h * q ^ 3) * (S : ℝ) = (hP : ℝ) * ((S : ℝ) * q ^ 3) := by
        dsimp [h]; field_simp [Sr_pos.ne']
      rw [this]; exact mul_le_mul_of_nonneg_left hq3 (by exact_mod_cast hh.le)
    have htail_le : (S : ℝ) * (h ^ 4 / (12 * (|t0| - h) ^ 3)) ≤
        (cdiv (cshrS (hP * cshrS (cshrS (qHi * qHi) * qHi))) 12 : ℝ) := by
      have heq : (S : ℝ) * (h ^ 4 / (12 * (|t0| - h) ^ 3)) = ((S : ℝ) * (h * q ^ 3)) / 12 := by
        have hgen : ∀ a b : ℝ, (S : ℝ) * (a ^ 4 / (12 * b ^ 3)) = ((S : ℝ) * (a * (a / b) ^ 3)) / 12 := fun a b => by
          rw [div_pow, mul_comm 12 (b ^ 3), ← div_div]; ring
        exact hgen h (|t0| - h)
      rw [heq]
      exact (div_le_div_of_nonneg_right hhq3 (by norm_num)).trans (le_cdiv (by decide))
    have herrS : |(S : ℝ) * err| ≤ (cdiv (cshrS (hP * cshrS (cshrS (qHi * qHi) * qHi))) 12 : ℝ) := by
      rw [abs_mul, abs_of_pos Sr_pos]
      exact (mul_le_mul_of_nonneg_left htay Sr_pos.le).trans htail_le
    have habs := abs_le.mp herrS
    rcases hc0 with ⟨hc0a, hc0b⟩
    refine ⟨?_, ?_⟩ <;> (push_cast; linarith)
  ·
    unfold hdDeg3OnPanel; dsimp only
    have hatPos : 0 < (eS - mP).natAbs := by omega
    have hS128 : S ≤ 2 ^ 128 := by decide
    have hlg : InIv (Real.log |t0|) (ivLogRat (eS - mP).natAbs S) := by
      rw [ht0_abs]; exact InIv_logRat hatPos S_pos hbnd (by nlinarith)
    exact InIv_neg (InIv_mul (InIv_pt hP) hlg)
  ·
    unfold hdDeg3OnPanel; dsimp only
    have hatPos : 0 < (eS - mP).natAbs := by omega
    have hr : InIv (h / t0) (if 0 < eS - mP then (fdiv (hP * SI) (eS - mP).natAbs, cdiv (hP * SI) (eS - mP).natAbs)
        else (fdiv ((-hP) * SI) (eS - mP).natAbs, cdiv ((-hP) * SI) (eS - mP).natAbs)) := by
      split_ifs with hp
      · have hnat : ((eS - mP).natAbs : ℝ) = ((eS - mP : Int) : ℝ) := by
          have hZ : ((eS - mP).natAbs : Int) = eS - mP := by omega
          have hR := congrArg (Int.cast (R := ℝ)) hZ; rwa [Int.cast_natCast] at hR
        have heq : (S : ℝ) * (h / t0) = ((hP * SI : Int) : ℝ) / ((eS - mP).natAbs : ℝ) := by
          dsimp [h, t0]; rw [hnat]; push_cast; rw [SI_cast]; field_simp [Sr_pos.ne']
        exact ⟨by rw [heq]; exact fdiv_le hatPos, by rw [heq]; exact le_cdiv hatPos⟩
      · have hneg : eS - mP < 0 := by omega
        have hnat : ((eS - mP).natAbs : ℝ) = -((eS - mP : Int) : ℝ) := by
          have hZ : ((eS - mP).natAbs : Int) = -(eS - mP) := by omega
          have hR := congrArg (Int.cast (R := ℝ)) hZ; rwa [Int.cast_natCast, Int.cast_neg] at hR
        have heq : (S : ℝ) * (h / t0) = (((-hP) * SI : Int) : ℝ) / ((eS - mP).natAbs : ℝ) := by
          dsimp [h, t0]; rw [hnat]; push_cast; rw [SI_cast]; field_simp [Sr_pos.ne']
        exact ⟨by rw [heq]; exact fdiv_le hatPos, by rw [heq]; exact le_cdiv hatPos⟩
    have hres := InIv_scalePos (num := 1) (den := 2) (by decide) (InIv_mul (InIv_pt hP) hr)
    dsimp [ivPt] at hres
    convert hres using 1; ring
  ·
    unfold hdDeg3OnPanel; dsimp only
    have hatPos : 0 < (eS - mP).natAbs := by omega
    have hr : InIv (h / t0) (if 0 < eS - mP then (fdiv (hP * SI) (eS - mP).natAbs, cdiv (hP * SI) (eS - mP).natAbs)
        else (fdiv ((-hP) * SI) (eS - mP).natAbs, cdiv ((-hP) * SI) (eS - mP).natAbs)) := by
      split_ifs with hp
      · have hnat : ((eS - mP).natAbs : ℝ) = ((eS - mP : Int) : ℝ) := by
          have hZ : ((eS - mP).natAbs : Int) = eS - mP := by omega
          have hR := congrArg (Int.cast (R := ℝ)) hZ; rwa [Int.cast_natCast] at hR
        have heq : (S : ℝ) * (h / t0) = ((hP * SI : Int) : ℝ) / ((eS - mP).natAbs : ℝ) := by
          dsimp [h, t0]; rw [hnat]; push_cast; rw [SI_cast]; field_simp [Sr_pos.ne']
        exact ⟨by rw [heq]; exact fdiv_le hatPos, by rw [heq]; exact le_cdiv hatPos⟩
      · have hneg : eS - mP < 0 := by omega
        have hnat : ((eS - mP).natAbs : ℝ) = -((eS - mP : Int) : ℝ) := by
          have hZ : ((eS - mP).natAbs : Int) = -(eS - mP) := by omega
          have hR := congrArg (Int.cast (R := ℝ)) hZ; rwa [Int.cast_natCast, Int.cast_neg] at hR
        have heq : (S : ℝ) * (h / t0) = (((-hP) * SI : Int) : ℝ) / ((eS - mP).natAbs : ℝ) := by
          dsimp [h, t0]; rw [hnat]; push_cast; rw [SI_cast]; field_simp [Sr_pos.ne']
        exact ⟨by rw [heq]; exact fdiv_le hatPos, by rw [heq]; exact le_cdiv hatPos⟩
    have hres := InIv_scalePos (num := 1) (den := 6) (by decide) (InIv_mul (InIv_pt hP) (InIv_mul hr hr))
    dsimp [ivPt] at hres
    convert hres using 1; ring
  · dsimp only; rw [hsub_eq]; dsimp [err]; ring

end Trace86.Fmm
